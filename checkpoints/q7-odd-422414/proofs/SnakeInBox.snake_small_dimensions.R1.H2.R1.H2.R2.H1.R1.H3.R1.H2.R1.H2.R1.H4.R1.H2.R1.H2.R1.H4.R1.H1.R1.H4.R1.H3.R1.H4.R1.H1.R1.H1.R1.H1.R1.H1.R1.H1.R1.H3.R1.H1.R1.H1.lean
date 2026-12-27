import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2521806 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126457662455886) (lf 155655) (lf 155655)) (lf 1433647) (lf 62128917192783) (lf 66527500640313)) (node (lf 5570256915) (lf 7852204085) (lf 14430126230) (lf 3162407)) (node (lf 6107127827) (lf 33539064504349) (lf 778327) (lf 3539287)) (node (lf 1368103) (lf 7047094345) (lf 199018853187626) (lf 1490998))) (node (node (node (lf 10134610055) (lf 131956428636256) (lf 10134610055) (lf 10134610055)) (lf 96768768655502) (lf 1080987069898653896) (lf 7315628093)) (node (lf 117108257235091) (lf 1396146674501828630) (lf 66526426767385) (lf 3309875)) (node (lf 981886983818403978) (lf 864795044787617948) (lf 1859683) (lf 3162467)) (node (lf 127005338427527) (lf 6107521035) (lf 62129722499121) (lf 117657945423896))) (node (node (lf 11476770955) (lf 132504104607919) (lf 133605361377491) (lf 8657838145)) (node (lf 3691175943) (lf 35737953542169) (lf 1810525) (lf 3350935)) (node (lf 2214813711) (lf 106115489988768) (lf 1044962122311188646) (lf 3408241)) (node (lf 15637815465) (lf 14027432139) (lf 64329148424243) (lf 133051376877596))) (node (node (lf 3154239495) (lf 102816619602099) (lf 14832804051) (lf 3244303)) (node (lf 1253401) (lf 1414163272303001626) (lf 121510733455517) (lf 3342667)) (node (lf 53330676293661) (lf 12027736550504451858438) (lf 132506789404873) (lf 3187075)) (node (lf 1417261) (lf 12322848423588720590862) (lf 66528306159701) (lf 123157785346106)))) (node (node (node (node (lf 1204363) (lf 119861129461846) (lf 1204363) (lf 1204363)) (lf 25841409253391) (lf 12396716465226540220488) (lf 13872528070709319761976)) (node (lf 14161191059) (lf 12148170901) (lf 53332287348821) (lf 3162411)) (node (lf 50031738707987) (lf 4362575925) (lf 53332555800609) (lf 3473755)) (node (lf 30239724199943) (lf 13490512009) (lf 925805) (lf 1753174))) (node (node (node (lf 13355901063) (lf 133056342933606) (lf 13355901063) (lf 13355901063)) (lf 62125695688749) (lf 63228026200147) (lf 1711438234393477180)) (node (lf 117108525703317) (lf 100617260679318) (lf 50033349713947) (lf 3408183)) (node (lf 51131384569883) (lf 35738222010417) (lf 1982691) (lf 3408231)) (node (lf 1035927981128999046) (lf 120410282221707) (lf 13577380161132188794928) (lf 131951596797976))) (node (node (lf 13624270987) (lf 1080969475564863656) (lf 981902380739747986) (lf 3227907)) (node (lf 100615582834835) (lf 66524816023593) (lf 53332555816989) (lf 3506497)) (node (lf 1288081172622163990) (lf 1745097) (lf 1908841) (lf 3539313)) (node (lf 3154485291) (lf 14832771277) (lf 1666395090623021106) (lf 105565330604086))) (node (node (lf 113811198697611) (lf 102816619585683) (lf 14832803989) (lf 3490077)) (node (lf 720660063086346376) (lf 12685107379) (lf 1008927827197329612) (lf 3457359)) (node (lf 123708011454621) (lf 127008023109831) (lf 128108608430249) (lf 3416479)) (node (lf 4094042157) (lf 114912858267791) (lf 8121131093) (lf 136351925076026)))) (node (node (node (node (lf 2617368583) (lf 133055269191766) (lf 2617368583) (lf 2617368583)) (lf 1360112928808026126) (lf 132505178595529) (lf 16712106216)) (node (lf 12013756563) (lf 16443154581) (lf 53332287348761) (lf 3440943)) (node (lf 102814874558603) (lf 106115557187765) (lf 106390194929471084095471648) (lf 3342685)) (node (lf 10847144907794660253702) (lf 1044949476249747592) (lf 7584194637) (lf 1966192))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 62126769446957) (lf 63228026183699) (lf 1056881)) (node (lf 1237015) (lf 100617260679318) (lf 12765570287405265141786) (lf 3211577)) (node (lf 103914386137229) (lf 11806492703664571351088) (lf 1612345848116068390) (lf 3178857)) (node (lf 7046766631) (lf 1679437) (lf 132506789224625) (lf 102265050841116))) (node (node (lf 7453250302387237781643) (lf 63225878454323) (lf 1744981) (lf 3326211)) (node (lf 118209782161559) (lf 94300641405253634983526424) (lf 6510321749) (lf 3195205)) (node (lf 1318945) (lf 47834058006599) (lf 66527500755017) (lf 3506547)) (node (lf 3959775243) (lf 14832738445) (lf 134706483716275) (lf 123157516910646))) (node (node (lf 113261375774858) (lf 1089971177462849682) (lf 48934106587159) (lf 3473695)) (node (lf 87971199090824) (lf 12550824091) (lf 6510338139) (lf 3260753)) (node (lf 123158188531868) (lf 963883583378350214) (lf 136904835670185) (lf 3408255)) (node (lf 12684992683) (lf 114363102478478) (lf 136905641320629) (lf 123158187999296)))) (node (node (node (node (lf 4765048839) (lf 131956025983066) (lf 4765048839) (lf 4765048839)) (lf 96218744414351) (lf 1008921229322191048) (lf 1990843)) (node (lf 1220629) (lf 31339772796951) (lf 53332287332377) (lf 3178801)) (node (lf 120409073868939) (lf 103916399599773) (lf 15101296800) (lf 3440993)) (node (lf 100616656707719) (lf 6107537483) (lf 16108069036) (lf 100065759117336))) (node (node (lf 5033287691) (lf 106114751783085) (lf 120410953392339) (lf 8658034785)) (node (lf 5838675991) (lf 35737953558553) (lf 14832853147) (lf 3391803)) (node (lf 8117414157133615939732) (lf 106115557105825) (lf 128108608413863) (lf 3391851)) (node (lf 11879653543) (lf 6241787981) (lf 132506990543024) (lf 119857237147676))) (node (node (lf 112161730035853) (lf 63225878437907) (lf 6241853525) (lf 3514795)) (node (lf 963853893275631750) (lf 33539064487963) (lf 105180088500219139439820828) (lf 3342661)) (node (lf 4362346521) (lf 56630151012359) (lf 13282160193960348811304) (lf 3375481)) (node (lf 102816082649227) (lf 44535523106831) (lf 16309182643) (lf 105565599039546))) (node (node (lf 1812127763) (lf 3825639475) (lf 12617996333166656798742) (lf 3195173)) (node (lf 3959660571) (lf 35738222026805) (lf 6376087639) (lf 3359063)) (node (lf 1417385) (lf 5436416071) (lf 7315677259) (lf 3539327)) (node (lf 15906250925) (lf 53331750412365) (lf 136355885252788) (lf 136352327729216))))) (node (node (node (node (node (lf 141838208024582) (lf 131955220676686) (lf 141838208024582) (lf 141838208024582)) (lf 26941189349415) (lf 62128917192781) (lf 13872528070710125199448)) (node (lf 5570453523) (lf 7852236853) (lf 118211594469526) (lf 3211559)) (node (lf 3959644171) (lf 4094124085) (lf 778319) (lf 3211609)) (node (lf 30239724216359) (lf 7047159881) (lf 199018852991018) (lf 1523770))) (node (node (node (lf 11208351879) (lf 133055940280416) (lf 11208351879) (lf 11208351879)) (lf 96218677297294) (lf 1728595) (lf 1711438234930479196)) (node (lf 99516339626131) (lf 1396146674501730326) (lf 103972048106303450790821912) (lf 3326259)) (node (lf 1286173) (lf 851282596235411612) (lf 7718363235) (lf 3309923)) (node (lf 127005875298439) (lf 12175256455500821782538) (lf 62129454063665) (lf 119856968712216))) (node (node (lf 13624254603) (lf 132504104607917) (lf 120410953375891) (lf 3162371)) (node (lf 5838659591) (lf 66524816023605) (lf 53332555817045) (lf 3375425)) (node (lf 2214780943) (lf 12953452704) (lf 1044962122311188646) (lf 3441009)) (node (lf 15637749897) (lf 14832738507) (lf 1666395641519816786) (lf 136349911810076))) (node (node (lf 5301723143) (lf 100617462112403) (lf 16443416787) (lf 3211543)) (node (lf 88520954929301) (lf 1414163272302936090) (lf 121510733389981) (lf 3359055)) (node (lf 53330676293657) (lf 118211393167559) (lf 132506789404841) (lf 3219847)) (node (lf 3288703019) (lf 12322848423038629232654) (lf 66528306159669) (lf 126456320278586)))) (node (node (node (node (lf 9799024774) (lf 123159664394326) (lf 9799024774) (lf 9799024774)) (lf 1360113478899417126) (lf 123709085573325) (lf 16712106216)) (node (lf 10403111059) (lf 16443154611) (lf 66526426882133) (lf 3309867)) (node (lf 85232590957988797898440714) (lf 4362575917) (lf 53332287299617) (lf 3490139)) (node (lf 56628540203047) (lf 15638077641) (lf 7584194605) (lf 1785946))) (node (node (node (lf 13356032135) (lf 136354877866086) (lf 13356032135) (lf 13356032135)) (lf 35737416622121) (lf 63228026216531) (lf 1056863)) (node (lf 117110136348821) (lf 12282380454) (lf 12765570287955625001034) (lf 3424567)) (node (lf 85837127663781805736280084) (lf 35738222010401) (lf 1892455) (lf 3424615)) (node (lf 1035927981531652230) (lf 120410416439435) (lf 13577380161131920359472) (lf 133051108442136))) (node (node (lf 11476885643) (lf 1466419) (lf 1089988771796639890) (lf 3260675)) (node (lf 118207768879251) (lf 66524816023577) (lf 6241869909) (lf 3522881)) (node (lf 1288081172622163982) (lf 1745101) (lf 66528037642343) (lf 3359091)) (node (lf 3959791659) (lf 15906513101) (lf 16443662563) (lf 113261912113206))) (node (node (lf 113811198697607) (lf 133603213631667) (lf 16443416725) (lf 3359007)) (node (lf 87971199107220) (lf 12685107371) (lf 1008927827197329564) (lf 3490127)) (node (lf 123708011454617) (lf 118211393151111) (lf 136905372803273) (lf 3539325)) (node (lf 7315267629) (lf 113813078204559) (lf 8121131061) (lf 113262583201856)))) (node (node (node (node (lf 4764852231) (lf 136353804124246) (lf 4764852231) (lf 4764852231)) (lf 97318524510375) (lf 132506252353743) (lf 2040040)) (node (lf 14161240211) (lf 1098981675319574676) (lf 66526426882121) (lf 3457327)) (node (lf 120407060603019) (lf 106115557187757) (lf 106390194929471083827036192) (lf 3318163)) (node (lf 10847144912192706764806) (lf 1663051) (lf 7584194605) (lf 1982578))) (node (node (lf 1006739467) (lf 62126769446953) (lf 12470404365078758055954) (lf 1056865)) (node (lf 1677910035) (lf 35737953558581) (lf 121510733439179) (lf 3277113)) (node (lf 121508719730837) (lf 11806492703664571351072) (lf 1612345298024710182) (lf 3211625)) (node (lf 3825606697) (lf 5436448843) (lf 132506990739664) (lf 105563585773596))) (node (node (lf 95118293049483) (lf 32439284424723) (lf 5973385299) (lf 3350935)) (node (lf 118209782145171) (lf 94300641436780481642561560) (lf 6510321741) (lf 3227973)) (node (lf 2214830105) (lf 56630687899719) (lf 66527500754985) (lf 3309941)) (node (lf 10994520702001000833034) (lf 15906480269) (lf 134706483585203) (lf 126456051843126))) (node (node (lf 113261375774854) (lf 1089973376486105234) (lf 48934106488855) (lf 3490079)) (node (lf 1269787) (lf 12550758555) (lf 6510338135) (lf 3162451)) (node (lf 123158188531864) (lf 1035941177416278150) (lf 1080992019110232232) (lf 3441023)) (node (lf 15906218155) (lf 114363102445710) (lf 136905641074869) (lf 126456722931776)))) (node (node (node (node (lf 9597689991) (lf 133055537627226) (lf 9597689991) (lf 9597689991)) (lf 792729753094504590) (lf 1080978823360118984) (lf 1794235)) (node (lf 29139004497941) (lf 31339772698647) (lf 66526963769417) (lf 3211569)) (node (lf 837755303000948874) (lf 106115557138589) (lf 123709823778976) (lf 3490145)) (node (lf 127005875314855) (lf 6107553867) (lf 15906472108) (lf 102264782405656))) (node (node (lf 2885902347) (lf 132503030849709) (lf 133605092925651) (lf 8658034753)) (node (lf 47832447000599) (lf 66524816023607) (lf 14698569931) (lf 3473723)) (node (lf 8117414157133615939724) (lf 106115489988768) (lf 127008828350631) (lf 3457387)) (node (lf 11342766217) (lf 7315529805) (lf 132506722107568) (lf 123155772080156))) (node (node (lf 1171471) (lf 11289668611578937106450) (lf 7852466261) (lf 3547567)) (node (lf 963870386017198226) (lf 33539064422427) (lf 123709890978005) (lf 3162439)) (node (lf 6509830169) (lf 56630687883271) (lf 13282196222757367775272) (lf 3408249)) (node (lf 102266259734699) (lf 43435743043599) (lf 1099011914909499570) (lf 113262180548666))) (node (node (lf 3422740499) (lf 4094074931) (lf 12617996332616565440534) (lf 3260709)) (node (lf 6107144219) (lf 35738222026797) (lf 6376087631) (lf 3408215)) (node (lf 1482921) (lf 5973286983) (lf 7315480619) (lf 1245208)) (node (lf 12684992653) (lf 62127843434573) (lf 2039929) (lf 117661569302606))))) (node (node (node (node (node (lf 1138823) (lf 133054732320846) (lf 1138823) (lf 1138823)) (lf 26941189349391) (lf 62128917192777) (lf 13872528070710125199416)) (node (lf 10134659219) (lf 93091568025198314593337364) (lf 14430027926) (lf 3309863)) (node (lf 6107127819) (lf 4094124077) (lf 1843297) (lf 3359067)) (node (lf 56628003282983) (lf 14027399367) (lf 199018181902378) (lf 1572928))) (node (node (node (lf 13355835527) (lf 136354475212896) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 50033618231379) (lf 1711438234930479164)) (node (lf 117108525670547) (lf 1396146124410372118) (lf 1794139) (lf 3375413)) (node (lf 33537319477275) (lf 864795044384964764) (lf 194621209362531) (lf 3342691)) (node (lf 819750800968704134) (lf 120410416455883) (lf 13577380161132188991568) (lf 123155503644696))) (node (node (lf 10403045515) (lf 132504104607913) (lf 133605092909203) (lf 3187075)) (node (lf 5838921751) (lf 66524279119897) (lf 53332555817037) (lf 3408193)) (node (lf 1812127759) (lf 178126521466952) (lf 127558852591782) (lf 3457393)) (node (lf 1044931881915957384) (lf 15906480331) (lf 1666395641519816754) (lf 136351119769646))) (node (node (lf 5301985295) (lf 133602945179827) (lf 14295916693) (lf 3244315)) (node (lf 84122774184073) (lf 1414162721943142426) (lf 123709890928797) (lf 3408207)) (node (lf 106113677893785) (lf 127007486189767) (lf 136904835915977) (lf 3375485)) (node (lf 4094009387) (lf 114912858300615) (lf 7852679253) (lf 131953878499386)))) (node (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 1360113478899417102) (lf 132505178595533) (lf 16712106216)) (node (lf 12013723795) (lf 12685058197) (lf 53332287348809) (lf 3359023)) (node (lf 102814874558611) (lf 4362575901) (lf 106390194929471084095537232) (lf 3539291)) (node (lf 56628003266567) (lf 14027399305) (lf 893005) (lf 1835104))) (node (node (node (lf 110512261243017) (lf 133057014022256) (lf 110512261243017) (lf 110512261243017)) (lf 62125695688745) (lf 50033618214931) (lf 25636634718)) (node (lf 954862087250813074) (lf 12282380438) (lf 12765570287955625000986) (lf 3522871)) (node (lf 85837127663781805736280076) (lf 35738221944865) (lf 1612345848116297798) (lf 3457383)) (node (lf 3288670247) (lf 113263389532298) (lf 132507057856721) (lf 136349643374616))) (node (node (lf 13624369291) (lf 32439284441139) (lf 1089990970819895442) (lf 3285391)) (node (lf 100615582834823) (lf 66524279021593) (lf 6241869901) (lf 3547567)) (node (lf 1288081172622131214) (lf 14228750536) (lf 62129454243913) (lf 3391859)) (node (lf 3959808043) (lf 14027432077) (lf 16443662547) (lf 117659958689846))) (node (node (lf 95667109314694) (lf 133602945163411) (lf 1761367) (lf 3408159)) (node (lf 84122707067016) (lf 12685107355) (lf 1008927827197264028) (lf 3539279)) (node (lf 105563922071704) (lf 127007486173319) (lf 136905372803241) (lf 3359103)) (node (lf 7315365933) (lf 114363102478534) (lf 13724918087124272185396) (lf 117660629778496)))) (node (node (node (node (lf 2617434119) (lf 123159932829786) (lf 2617434119) (lf 2617434119)) (lf 97318524510351) (lf 132506252353741) (lf 16712106216)) (node (lf 14161436819) (lf 1499191) (lf 66526426882073) (lf 3506479)) (node (lf 120409073885339) (lf 106115557187741) (lf 123709890896033) (lf 3375457)) (node (lf 100617059377319) (lf 50033081294923) (lf 7315497005) (lf 2031736))) (node (node (lf 1812062219) (lf 11216124826914795126824) (lf 12470512451469814947858) (lf 1056833)) (node (lf 1677910023) (lf 66524279136309) (lf 14832853203) (lf 3309881)) (node (lf 6936696433977169445004) (lf 11806492703664571285536) (lf 128108608643271) (lf 3309929)) (node (lf 7046832169) (lf 6241755211) (lf 132506990739632) (lf 113260167282716))) (node (node (lf 112710479093899) (lf 63225878470707) (lf 6241820755) (lf 3449251)) (node (lf 118209782145159) (lf 1531963) (lf 6510321693) (lf 3260741)) (node (lf 4362346525) (lf 56630687948871) (lf 66528037642313) (lf 3342709)) (node (lf 102816082665643) (lf 1695823) (lf 16309313747) (lf 131953610063926))) (node (node (lf 1204243) (lf 1089973376620322962) (lf 12617996333166656897094) (lf 3522847)) (node (lf 1946378259) (lf 846779546229620890) (lf 6510338127) (lf 3277139)) (node (lf 368681) (lf 1035945575462789254) (lf 1117020816129196200) (lf 3473791)) (node (lf 12685025453) (lf 113813011087502) (lf 136355885498580) (lf 131954281152576)))) (node (node (node (node (lf 11208302727) (lf 136354072559706) (lf 11208302727) (lf 11208302727)) (lf 96768768688294) (lf 1080987069898670284) (lf 16242131130)) (node (lf 86321931657363) (lf 30239992635415) (lf 53332287234073) (lf 3162419)) (node (lf 981870491076804746) (lf 106115557073053) (lf 15101198496) (lf 3514795)) (node (lf 100617059360903) (lf 50033081278475) (lf 1974385) (lf 105563317338136))) (node (node (lf 5033385995) (lf 106114751783081) (lf 118211795902611) (lf 8657969249)) (node (lf 3691175955) (lf 66524279136297) (lf 14698504347) (lf 3506491)) (node (lf 8117414155484147122316) (lf 12953551024) (lf 127558852821190) (lf 3285391)) (node (lf 15637749927) (lf 5436448781) (lf 1990771) (lf 126454307012636))) (node (node (lf 3154239499) (lf 11289920813158069854226) (lf 7852499029) (lf 3383707)) (node (lf 963870386017198214) (lf 32439015923739) (lf 123709890977997) (lf 3211591)) (node (lf 6510092321) (lf 12027664488512367419398) (lf 13282196226605859799080) (lf 3424633)) (node (lf 95669055742090) (lf 12322848423588720623686) (lf 2007157) (lf 117660227125306))) (node (node (lf 5570224147) (lf 7852171315) (lf 118211661586583) (lf 3309861)) (node (lf 50031738724379) (lf 35738222026781) (lf 778331) (lf 3424599)) (node (lf 1482925) (lf 7047028807) (lf 6644391979) (lf 1277980)) (node (lf 15906349229) (lf 53331750412361) (lf 66528306077785) (lf 119860592590926))))) (node (node (node (node (node (lf 1204359) (lf 136353267253326) (lf 1204359) (lf 1204359)) (lf 26941189316623) (lf 12396644407632502292552) (lf 13872528070710125068344)) (node (lf 12013707411) (lf 12685058227) (lf 118211594469526) (lf 3326247)) (node (lf 6107389979) (lf 4094124061) (lf 53332555800657) (lf 3391835)) (node (lf 56628540153895) (lf 15638012103) (lf 1941613) (lf 1687630))) (node (node (node (lf 11208417415) (lf 131956831289446) (lf 11208417415) (lf 11208417415)) (lf 35737416622125) (lf 63227757764691) (lf 1711438234930348092)) (node (lf 99516339658901) (lf 100617327796375) (lf 51133398212635) (lf 3359031)) (node (lf 51129505521691) (lf 1581121) (lf 1884387) (lf 3359079)) (node (lf 1035923583082487942) (lf 113813212455051) (lf 13577380161132188991536) (lf 126454038577176))) (node (node (lf 11476787339) (lf 1080961229026328744) (lf 1089990970954121427) (lf 3195139)) (node (lf 84023517546404981246148614) (lf 35737953443865) (lf 6510321755) (lf 3440961)) (node (lf 1288047087359016974) (lf 1679561) (lf 127008761233574) (lf 3482023)) (node (lf 1400875) (lf 13758980237) (lf 1666395641519685682) (lf 102266795671606))) (node (node (lf 9961593105863866925062) (lf 102816485367955) (lf 16443482325) (lf 3391773)) (node (lf 720660063086346376) (lf 103916399648939) (lf 123709890863261) (lf 3440975)) (node (lf 123705863938201) (lf 127008023060679) (lf 136904835915945) (lf 3391869)) (node (lf 7315234859) (lf 114912858300559) (lf 7852679221) (lf 133053390143546)))) (node (node (node (node (lf 1543626759) (lf 131955757547606) (lf 1543626759) (lf 1543626759)) (lf 1360113478899384334) (lf 123709085573321) (lf 2040052)) (node (lf 14161207443) (lf 16443220149) (lf 66526963769431) (lf 3408175)) (node (lf 120407060603027) (lf 4094009373) (lf 106390194929471084095537184) (lf 3244381)) (node (lf 56628540137479) (lf 15638012041) (lf 892973) (lf 1884262))) (node (node (node (lf 109962438189190) (lf 136355548954736) (lf 109962438189190) (lf 109962438189190)) (lf 62126769446959) (lf 63227757748243) (lf 1056889)) (node (lf 954862087519248530) (lf 12282282134) (lf 12765570287955624935450) (lf 3178809)) (node (lf 103914386186389) (lf 35737953509409) (lf 1612345848116297766) (lf 3539303)) (node (lf 3825541159) (lf 119860459298954) (lf 132507057856689) (lf 100066027552796))) (node (node (lf 13624500363) (lf 63225610018867) (lf 1089990970954113170) (lf 3293443)) (node (lf 118207768879239) (lf 94298575369917379513745432) (lf 6241869853) (lf 3178821)) (node (lf 1288081172219478030) (lf 1630279) (lf 62129454243881) (lf 3424627)) (node (lf 3154468875) (lf 15906611405) (lf 16443662515) (lf 119858981978166))) (node (node (lf 113259295359110) (lf 837769598330101906) (lf 48934106587207) (lf 3440927)) (node (lf 87971199107208) (lf 12550824107) (lf 995415378645057692) (lf 3244369)) (node (lf 123156108116120) (lf 127008023044231) (lf 132506789159081) (lf 3383707)) (node (lf 11879686315) (lf 936862535504150670) (lf 136905641320661) (lf 119859653066816)))) (node (node (node (node (lf 4764917767) (lf 126458467762266) (lf 4764917767) (lf 4764917767)) (lf 97318524477583) (lf 132506252353737) (lf 1990875)) (node (lf 7748434236364146507923) (lf 31339772796967) (lf 66526963769429) (lf 3522863)) (node (lf 120409073868947) (lf 103916399665309) (lf 15101296848) (lf 3408225)) (node (lf 127005338443943) (lf 5302231115) (lf 132507057627309) (lf 85772107743256))) (node (node (lf 2885804043) (lf 11216124835161333661736) (lf 12470512453668838203410) (lf 8658034801)) (node (lf 3691192343) (lf 35737953558569) (lf 14832853195) (lf 3359035)) (node (lf 8117288054694580748428) (lf 11806492703664302850080) (lf 128108608643239) (lf 3342697)) (node (lf 7046897705) (lf 7315497035) (lf 1085497268139327664) (lf 117658213859356))) (node (node (lf 112161729912970) (lf 63225610002451) (lf 7852433491) (lf 3482023)) (node (lf 819738705199775878) (lf 33539064487979) (lf 6241820701) (lf 3293509)) (node (lf 6509830173) (lf 47834057990151) (lf 66528037642281) (lf 3252619)) (node (lf 96218878664843) (lf 44535523139599) (lf 16309313715) (lf 136351656640566))) (node (node (lf 1543675923) (lf 1482805) (lf 12617996333166656897046) (lf 3178789)) (node (lf 1946378251) (lf 1548349) (lf 794719) (lf 3342675)) (node (lf 160532187676712) (lf 1646665) (lf 1117024664621220008) (lf 3506559)) (node (lf 11879686285) (lf 1712209) (lf 134706416484532) (lf 133053792796736)))) (node (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 96768768688270) (lf 1080987069898670280) (lf 7852630109)) (node (lf 99516071190675) (lf 1396146674501828646) (lf 66526963769369) (lf 3277107)) (node (lf 981886983818403986) (lf 864795044787683484) (lf 123709823778976) (lf 3539297)) (node (lf 127005875364007) (lf 5302214667) (lf 62129722695729) (lf 113259898847256))) (node (node (lf 9597722763) (lf 132503030849705) (lf 133604958691475) (lf 8657969217)) (node (lf 5838659603) (lf 66524279136281) (lf 990912328639266970) (lf 3522875)) (node (lf 2214813719) (lf 12953551008) (lf 127558852821158) (lf 3375473)) (node (lf 11879653513) (lf 7315628109) (lf 64329148555315) (lf 131951865233436))) (node (node (lf 5301723147) (lf 11289920815357093109778) (lf 7852433429) (lf 3162383)) (node (lf 963870385950048390) (lf 1414163272303001642) (lf 123709890977949) (lf 3342663)) (node (lf 35736342732825) (lf 12027736546106405347334) (lf 136905372803303) (lf 3449251)) (node (lf 102266125508746) (lf 12322848423588720623630) (lf 8121131123) (lf 119859250413626))) (node (node (lf 3422773267) (lf 4094107701) (lf 14430126278) (lf 3326245)) (node (lf 3959644179) (lf 4362575931) (lf 6376054863) (lf 3490135)) (node (lf 12081004712) (lf 5973352521) (lf 199018853187658) (lf 1425454)) (node (lf 8707709976289488486540) (lf 62127843434569) (lf 66528305946681) (lf 123159127523406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ce3bf822f0f09 0x20d61fa838507e1 0x1c9a41bc0cf0015 0x1dbc33548398ede) (w 0x1a4241dc6c30cd7 0x209241ec72b0ebe 0x1e9a41fc81f0a96 0x210e2a58841893e)) (q (w 0x1ea2422c76f0d85 0x211e4178821093e 0x1b2a424c1070291 0x127c3bd46cb8cb6) (w 0x20ac420881e9097 0x21363af875c9083 0x212c3ca46c78d8e 0x1d743af87429097))) (q (q (w 0x213e08387e08e87 0x1c62428c76f0d19 0x144a3aec75d0ebe 0x152c301485389ee) (w 0x205c08387e290ab 0x2166010800a90af 0x53442dc66b0e29 0x19743b6862c90bb)) (q (w 0x1c52430c75910bf 0x1dbc3b648638ede 0x219e31688658e2a 0x1dbc35b48698a26) (w 0x1cb632b872c8d6f 0x218442a486b8a66 0x1a36422868c90db 0x15da437c38b0aed)))) (q (q (q (w 0x841f94871837a 0x21d6024800a90e7 0x1db443bc76f0e7d 0x21ee1d3834c90f3) (w 0x82a33ac65b0ce9 0x8bc19b487d8316 0x2186430860690ff 0x1964440c7770c59)) (q (w 0x1d1c33848838ce6 0xd3c1f948858d26 0x222605882ac910f 0x832445c1070295) (w 0x5743c6488d839a 0x224630085aa911f 0x1c5439f83370a26 0xda43c748938d86))) (q (q (w 0xda440b48958f12 0x1d8434e48979012 0x5dc12e86770d3b 0x226e15d829e9133) (w 0x22761c385390ae9 0x16d244fc2ff0661 0x1212450c5bb0796 0x21dc39348a3870a)) (q (w 0x152c29885a50e4f 0xd3243bc62f0b12 0x22961c28373081a 0x1b0a442c8850295) (w 0x1d5c36948a78d6e 0x13641a2870f1153 0x22ae0cf853e8e1f 0x22b63b387690e2d))))) (q (q (q (q (w 0x1d92457c4130a39 0x1c7438d465d8cba 0x1ba2364c6c91163 0x9141a146e98e8e) (w 0x22d620b851c9167 0x1aaa375c71d0dd5 0x216c28846ab8caa 0x1d9c3b486c490b7)) (q (w 0x2a45cc335116f 0x2a45dc10f0226 0x1c1245ec10d0222 0x230638a88bf8ede) (w 0x1ae2461c6590d79 0x231633686b98ed2 0x1f7a461c8c30e15 0x1d9245dc8bd1176))) (q (q (w 0x194c36c48c7917e 0xd32464c67f068a 0xda41f648cb881e 0x232e26e88ca919b) (w 0x18b2467c4430015 0x67c10e47738ee6 0x110423f48d18482 0x235632b869291a7)) (q (w 0x47e0908009023d 0x1fea090c40b0699 0x1a9a46bc5030a02 0x236636186a78ede) (w 0x19bc37ec75f0df9 0x1be63b786f891b7 0x1dd246ec6ab0cdd 0x237e31686930e8e)))) (q (q (q (w 0x196c34b48e1841e 0x238e11c83408d2f 0x1f5a472c19f0561 0x239e3e887cd091e) (w 0x1d9a474c6f90e29 0x196433948eb8ed2 0x23b60de817e8ce7 0x1f443f882bb1049)) (q (w 0x1ac43b1867891df 0x1c6c28846b182ee 0x8e40bf46598cb2 0x97c326869e8e37) (w 0x1b3c1a2464d8cf6 0x5dc329867e91e3 0x19fe11e871a8ca7 0x183c30985f111d9))) (q (q (w 0x23b636483348e37 0x1202479c1d90015 0x90419e48f58886 0x23e61d5800a91ef) (w 0x1c1a371c76f0dc5 0x1bee37d88fb8ed2 0x23f631a862f0ff1 0x14c247fc36907e5)) (q (w 0x9043e249018e56 0x240e318862f105e 0x209232ac6551201 0x5fa480c6330c5e) (w 0x183c309828f0382 0x90c1a0490583ea 0xcfc4828342920f 0x4cc057490582d6)))))) (q (q (q (q (q (w 0x532484c28d08d2 0x1a4e34986570ce2 0xfcc1f6804900d9 0x243614382aa9217) (w 0x142484c0851211 0x243e1e184dd023e 0x24460cf890d0cfd 0x244e28084fd1011)) (q (w 0x13c48ac19f0445 0x1a41f983f106ea 0x20a42158816922f 0xcd4422876c9233) (w 0x2476186891b8c5a 0x247e3f7842b0fed 0x14c2490c61b0c32 0x140c40349238a96))) (q (q (w 0xb4635882d0924b 0x2052493c289015d 0x87a494c7bb01f6 0x83a495c06903b2) (w 0x22942dd46938d26 0x24b621e8480914b 0x16e42da838b0ae9 0xa2c2e78272925f)) (q (w 0x65411e82209263 0x1f8c07c87bc9267 0x1dde38e8776926b 0x1d12441c8830299) (w 0x133c40a46578cae 0xd2c21047458f76 0x73417149378692 0x1d7c3a74939860e)))) (q (q (q (w 0xfd41e083ae8e9f 0x1dbc3a5493b87e6 0x16d41e5859a8edf 0x15d42dd493d8b76) (w 0x25061a383cb127f 0xd324a1c92f0b36 0x1da435449458872 0x19743a549478e9a)) (q (w 0x1d2e27b878c8cbb 0xfca4a4c7590c11 0x23ac3ad494b87ee 0x253636183328eb7) (w 0x190a4a7c8a705c1 0xc33b89518ec2 0x7240e7895382ee 0x1d363b4874c92ab))) (q (q (w 0x8424abc2250b71 0x1a40054959839a 0xcd24aec06b12b7 0xaa2346c20d0d1a) (w 0xa4afc1810496 0xdd2321c6450c86 0x23ac3a04645870a 0x25860f881de8e83)) (q (w 0x171a4b1c02907e5 0x19141f849658bbe 0x7bc0ef464587ea 0x5fa4b3c2230442) (w 0xaec3d64969862e 0x229c171496b8572 0x914191833c92db 0x1f124b7c17902f6))))) (q (q (q (q (w 0xd324b8c7e9039a 0x22c00549738822 0x196e32d86be92eb 0x1ee235fc5df0c4d) (w 0x62c2994977860e 0x25ee35b876492f3 0x88a4bec4d50c45 0x6e40d3497f838e)) (q (w 0x1cee3a3873a9303 0x7d410f46bb8d76 0x6e410f474783e2 0x261612a82e09307) (w 0x1ce24c3c1cd0b05 0x1aec2c047398ed2 0xa2c13846bb85c6 0x262e29185849313))) (q (q (w 0x16ca4c6c65b05bd 0x1d84379498f8b0e 0x232a4c8c6cf0de7 0x146428e88cb89b6) (w 0x265620985169327 0x265e1c483870389 0x1e424ccc22f0f21 0x1624314499b9066)) (q (w 0x267e12582ac933b 0x12124d0c2bf0ff1 0xf9424249a386c6 0x12041a684610a2e) (w 0x16242d449a59346 0x1cae3af872a934f 0xfd23afc2730559 0xd8c1a649a986d2)))) (q (q (q (w 0x26b626e834c9357 0xfb24d7c3070f65 0x5f412449b186c6 0x16e40e085749367) (w 0xdac24349b58b66 0x255e2c38956936f 0x26b24dcc4610699 0x148c3f949ad89b6)) (q (w 0x26f60e086129377 0x4824dfc73b0b05 0x104c1f64121881e 0x103c20589b89383) (w 0x271627d878a9387 0x5ec0be82470685 0x27164e28786938f 0xd1400189510d9d))) (q (q (w 0x9bc143833e8d9f 0x934129895284df 0x272614785f892a3 0x14624e5c4170699) (w 0x18324e6c51d0792 0x5da4e7c52f0a92 0x7d419f48c99192 0x265c1ba49d18686)) (q (w 0x23b6476850e93a7 0x13ae275834b09d9 0x2a276c04d07e9 0xcd24eac0450046) (w 0x19340bb49d7929e 0x276606a800a8c9b 0x276e28080b90291 0x19b24eec2630559))))))) (q (q (q (q (q (q (w 0x177c43049df8ed2 0x278e433850e93c3 0x12ac4f2c8fb0ee1 0x18cc26389e78c5a) (w 0xe7436749e989e2 0xe142a24395872a 0x2314171439d8716 0x27ae07c89db0a8b)) (q (w 0x27b615088dd0299 0x27be31a830d0665 0xd244f8c41b0a2d 0xf3c2cd49f38696) (w 0x27de2c4857e93eb 0x144a4fcc55f0b75 0xcfa474c47911d2 0x277c38349fb82ca))) (q (q (w 0x41c25788490e0f 0xd1445486ee93bf 0x10943674407880e 0x15242dd48a9885a) (w 0xb2c19b8609044a 0x272e20a89ca93fb 0x27fe1cd80fb095d 0x16ec2d981f913e9)) (q (w 0x280e07c81489403 0x12ba502c369090d 0x260c1114a07898e 0xfcc011890a9307) (w 0x13402283f09413 0x12b4460850e9417 0x153420285a49183 0x283e46e82a0941b)))) (q (q (q (w 0x28460cd85630a7d 0x143a509c3fd0a25 0x1ddc37f4a15893e 0x285e23c87778c5a) (w 0x278a50cc7710c59 0x131c4f14a1b89aa 0x287e18a89fa943b 0x18b43b387690ee1)) (q (w 0xd123b8c6230ecf 0x1d9431246d98db2 0x22de45b86289443 0x14363b688630a19) (w 0x1db62d287270a59 0x285a37fc71d0dfd 0x196c3bc4863818a 0x288e31682e5142f))) (q (q (w 0x1de4356c6cd0d59 0x1202366c62d0542 0xfb2512c47f0052 0xfd2513c3f1004a) (w 0x5ac19f4a298042 0x28b635682a49457 0x2894517c37308fd 0xfb451383749463)) (q (w 0xab401381a69467 0x3140a44a358556 0xf3c1e58516946f 0x21e643c862c9473) (w 0xab251dc54b0a59 0x159c3094a3d811e 0x29060cd853e947f 0x188a369c6d30689))))) (q (q (q (q (w 0xdc23a0c5a50e82 0x290e29e853f0056 0x151a1b6c36d0a8d 0x182a438c53d10e2) (w 0x8c1f94a458abe 0x292608382e4948f 0x15ca525c34f0905 0x41c2574a4d837a)) (q (w 0x1b5e36b8344949f 0x17b2528c4fd0c59 0x6c42ae47538ea6 0x18b2529c52d0a66) (w 0x10941ca450d8a1a 0x26464c88344884b 0x18b2385c71d0e15 0x21143824a17942e))) (q (q (w 0x21162a4852c8e0b 0x4f252ac0c50541 0xd2c20d4a5780ae 0x296e50b82e094b3) (w 0x144252ec24302fd 0x21962638a5110ca 0x1472528c2f70679 0x27942564a5f8836)) (q (w 0x23400549e58c5a 0x298e1b4847e94c3 0xaaa4f8c46113e1 0x249a532c2ad004e) (w 0x240c47e4927810e 0x266e193899a9207 0x21524e4c4671391 0x13f442448558c6e)))) (q (q (q (w 0x281e2788a069093 0x23a2487c4e7121d 0x190447644f389e6 0x23b62788a1c91d3) (w 0x2472460c4f11181 0x13dc432491d8c6a 0x224e31d889290cb 0xa327c64f0005)) (q (w 0x191c00146518ca2 0x192632480028c8f 0x5da001c64b0005 0x19e40bb464b8cee) (w 0x19e633d81768cef 0xa120bbc67d02ed 0x1b441a242858d4a 0xd1636a83448cf7))) (q (q (w 0x18b233ec7790c59 0x1da4333462d8eea 0x19a638e86688ccf 0x1b6a352c7610e41) (w 0x1d8432f46d18ec2 0x1a063b086808cbf 0x191a344c7610d11 0x1d8c33b46478ec6)) (q (w 0x19ee3b1867a8cef 0x1b4a324c7570c91 0x1cf437846d38eae 0xe39e80028dab) (w 0xd1233cc73d0cf1 0x1c4c32743458e7a 0x1b5e38986d68c9f 0x1a8a343c6c10d0d)))))) (q (q (q (q (q (w 0x1b0432846a38d82 0x1b060de889c8ca3 0x28da36dc635113d 0x13f44ef46f18a02) (w 0x1c761e8890e8e27 0x27aa390c005122d 0x18cc476473d82a6 0x1d8628088628eaf)) (q (w 0x1b5a3b1c63310c9 0x145a3b4c4930916 0x5141f147758786 0x1bf437484b108f6) (w 0x28643b9862d11f6 0x218e47d86e48ef3 0x166c0fc8179127d 0x181244ec9b510cb))) (q (q (w 0x1d642d386250652 0x286442f865711d6 0x7d40bf489f8c5a 0x243e17e833291db) (w 0x232248bc3cf0b71 0x154c464493f86fe 0x217c36149df8aa2 0x28de43c85a893d7)) (q (w 0x1a82533c24502fd 0x90c5334a698c9e 0x29b61d28a3294d7 0xeba537c0fb0de1) (w 0x29c61f983ed0092 0x16cc2dd81f90b35 0x30c05f865083f3 0x194a53ac14d14e7)))) (q (q (q (w 0x231c2574a778616 0xc1c26780fd0c52 0x29ee2f78a4494f3 0x27fa53ec8fb1431) (w 0x19443924a7f899e 0x27ac19b4a818a4a 0x10d432886f69507 0x72c4644a858996)) (q (w 0x2a262af8a00950f 0xaaa51bc589146d 0x19cc0a44a8b8372 0xbdc1a04a8d9102) (w 0xe52548c225151f 0x1d943134a938862 0x27ae4f58332952b 0x12ac2e185790c45))) (q (q (w 0x1ba41f14a9791d6 0x141ba83f29533 0x189a54dc3af0092 0x22e43134a9d8b82) (w 0x22e62ef84cf061a 0xe5254fc24b1111 0x170a550c35706a2 0x194439b4aa38bba)) (q (w 0x1cce3998558954b 0x16c4434aa78cee 0xbc076488788f2 0x19dc34d82349553) (w 0x19de18d817e846b 0x1a6e2c985911191 0xd0c19f81f5048d 0x90c18983409557))))) (q (q (q (q (w 0x2abe43c85a4955b 0x2ac632886df06bd 0x14b2559c4230901 0x133c2564ab586aa) (w 0x25451e4ab781f6 0x279e1cd89e6947b 0x14321b0c01306c1 0x194436f450d8802)) (q (w 0x2aee0b183329573 0x11fa55ec5890c45 0x12ac55fc34f0846 0x11fc047844c9583) (w 0x158429e4ac3890a 0x1cca563c367158b 0xe142d947338cf6 0xd841ee4ac9870e))) (q (q (w 0x344242436187be 0xee41da83dc9597 0xe40078650959b 0x10da567c3e107ba) (w 0x2b4623a847900fa 0x2b42569c3c50759 0xa6412d4ad19322 0x2b5e047800a95ab)) (q (w 0x17142e180830865 0x2b6e1a7848495b3 0x2b761df83b50afd 0x2af256fc6530e6d) (w 0x249c0764ae18bbe 0x2b96342819095c7 0x2b9e2a383870a7d 0x1212572c64f15c9)))) (q (q (q (w 0x216c0a44ae986de 0x2bae361833690b7 0x33c576c0cb0015 0x2bc64e5851a95df) (w 0x2bce11982c90db5 0x11d257ac2ff1235 0x17fc3134af786aa 0xb24119833095f3)) (q (w 0x189c2f585e90d36 0x24240784afb8c52 0x1692484c33f01de 0x2bfe1fd8afd8b22) (w 0x2c061a483851585 0x2c0e1a483671585 0x2c161a3856103f1 0x171a583c0b11565))) (q (q (w 0x2c2e1258b098846 0x138e27184e10699 0x2202586c2590b8d 0x22b431446598cb2) (w 0x13541838511115b 0x14f401581a4961f 0xd9c2424b118a7e 0x10bc05f847a9627)) (q (w 0x2c5e2b5834c962b 0x2ba258cc5650a79 0xa2c2fb4b1b81aa 0x2c7e2af8612963b) (w 0x183a590c56b0c25 0xbfc1994b238bee 0x2c9e17f8334964b 0x294a594c64f0d09)))))))) (q (q (q (q (q (q (q (w 0x123424486d70e6a 0x192c34481d29657 0x1dcc3a785c2965b 0xac2598c523165f) (w 0x15242984b3384d2 0x2cde14785f6966b 0x17da59cc0450015 0x2a4a59dc57302f6)) (q (w 0x9a40054a938852 0x2cfe130817e967b 0x10ac57b4b418336 0xfdc2dc47778eee) (w 0x2d0e2f8860e95ef 0x19da5a2c0b70291 0x2d264fd8b47863a 0x14f25a5c3130679))) (q (q (w 0x148c2964b4d86d2 0x2d462f9860e969f 0x21ce1b588730909 0x69a5a9c4630699) (w 0x18425aac56d0abe 0x5c1af4b578bba 0x2b0a1afc47708ea 0xfc25acc34906c6)) (q (w 0x34c5024b5b808e 0x2d7e050809696bb 0xd723aec75d0a1d 0x14bc33d80190dba) (w 0x1b74201867a96c3 0x8cc32946dd86ba 0x61c2974b638462 0x3140a64b658aa6)))) (q (q (q (w 0x2da613c889896cf 0x2dae08b81190015 0x14b25b6c39307e1 0x8942d34b6f869e) (w 0x2dc6306833d0a92 0x116c3a9c6d70ea5 0xe1c1f6445b8506 0x1114069848096e7)) (q (w 0x18a422d862296eb 0x2dde1e285b288b7 0x7e24b9c40d12e5 0x2de61a684110ad6) (w 0x16da4d8c4111361 0xd8c53845b78b0e 0x21961e2886496f7 0x26d25bbcb7703f1))) (q (q (w 0xf0c4dc486590ca 0x2dfe34f825a96fb 0x2e06324866100cd 0x7442c24b838186) (w 0x2e1e0d1836c970b 0xda4242808f14c5 0x24c0458a049713 0x1d4637f87509717)) (q (w 0x69258cc3651631 0x168c19b4b8d8372 0x213436185130c12 0x22043b9885f1162) (w 0x4e40fd80568b47 0x10ac23b41fb826e 0x2e462158474971f 0x11ea5c9c54b0b55))))) (q (q (q (q (w 0xb8a37dc4ab0df6 0x92c15548c39186 0x2e5e35186d8972b 0x2dc3894b9984b6) (w 0x2e7632d82e29737 0xcfc5cfc467166d 0x89419e4ba18c1e 0x22b6456850e9747)) (q (w 0x91a5d2c31102fd 0x1a6a5d3c17b02fa 0x2b5a5d4c5eb0bd2 0xdac2424ad7804e) (w 0xc3426a88e89757 0x2eb616587d691d3 0x1a6a5d7c3070c51 0x2c9a5d8c5550aae))) (q (q (w 0x1a41f848b7916e 0x25a618c89689767 0x2ed607f81030ca1 0x2ede16183090665) (w 0xc2419982810c4d 0x89c115864a9773 0xbfc4b68b269777 0x404082864e977b)) (q (w 0x139c272834c977f 0xcca5e1c5171783 0x5da5e2c2f90582 0x1eba5e3c2270456) (w 0x85c5c64bc9861a 0x8ec10f4b8d8046 0x2f3603483f49797 0x2f3e4c181a90445)))) (q (q (q (w 0x14fa5e8c02b0445 0xc6c19f4bd3832e 0x2f5e086813897ab 0x2f5a5ecc6411101) (w 0x6f40d44bd78146 0x2f760cb821c97b7 0x24e25efc3131749 0x13f40a54be181fa)) (q (w 0x22c59c4be381f6 0x2f9603683f09673 0xc1c49c897b1339 0x2f9e0c0820e92f7) (w 0x2cee3098b3b0c1d 0x12025f3c69717cd 0x2b5c242497592ea 0x8ec4974be988fe))) (q (q (w 0x5e40ef4beb82f2 0x12c4b38bcf0352 0x7cc0bf4bed979e 0x2fc62c7862497df) (w 0x12fa5f9c1e512a5 0x67c1574bf5875a 0x151c0de81a497ef 0x7343f04bf98a7a)) (q (w 0xda42a34bfb8c36 0x2fe61b48bf897fb 0xabc0d3817b0ebd 0x6340c289528ebf) (w 0x2ffe29185c2830b 0x1082600c3631675 0x1d342e34c038792 0x301e34b820a980b)))))) (q (q (q (q (q (w 0x1212604c255053d 0x90c5a54c0b86d2 0x303e1c38484981b 0x30463af8023055d) (w 0x304e01180250a8d 0x2dea60ac5df0c09 0x1e0a5bdc3471146 0x6045ca4c1785fe)) (q (w 0x1a5c32d820b05be 0x1d6e3ad8624972b 0x10440fc838707e5 0x306e2af853e9833) (w 0x307611281810415 0xb7a60fc587125d 0x482610c24d0606 0x1464611c51d09ca))) (q (q (w 0x309e1c38374984b 0x18920ffc1ff02fd 0x119c3074c298b12 0x30b629185c49857) (w 0x1e1a617c56b0b65 0xd541f04c3180ca 0x237e46f82109867 0x11da61ac0651105)) (q (w 0x223c3c24c37818a 0x1f6c07c87b4911f 0x1f9407c87be9873 0x1f8407c87ba9877) (w 0x30fe20083de987b 0x19f232ac6550dcd 0x263617f86e7931a 0x1a2a620c0650fd5)))) (q (q (q (w 0x872345c1d30c9e 0x275410e496192c2 0x186413849d5843e 0x8ec4ea4c4385ea) (w 0x1d763ae8606988b 0xba623cae706e1 0xd543f643898712 0xd3c2a34c498fe6)) (q (w 0x313623084489897 0x1dfa627c4850891 0x127c3cb4c5183aa 0x127c3d14c538f86) (w 0x272c2dd4c55903a 0x316618e817e98af 0x316e3f084c90f61 0x317632987250a49))) (q (q (w 0xf7a62fc39b07b9 0x2a643844c618736 0xac254cc4ab069e 0x13543dc4c63833a) (w 0x177c4024c65898e 0x31a62ef879298cf 0x31ae28c89cd09dd 0x31b617a808d1885)) (q (w 0xcfa637c5230fa5 0xbcc1114c718622 0xc4413382f498e7 0x85411c823d02fe) (w 0x31de1e8805698eb 0x31e61a3834909dd 0x35a3a2cc650e89 0x88263dc481144a))))) (q (q (q (q (w 0x14fa63ecc130342 0x88263fc6190a52 0x5fa640c021004e 0x321611f8c838476) (w 0x17dc1a48a4d0c25 0xee449f4c878c1e 0x16940f481b304fe 0x18c42d386250c46)) (q (w 0x10741a3841e927f 0x10661a58418883b 0x144220fc2130555 0x152c2d34c898802) (w 0x9e403d8ad49917 0xd244e58b0495ab 0x323e2af85b4991b 0x12ba648c9cb0a2d))) (q (q (w 0x118c0904c938736 0x2b0c0038372992b 0x16245574c97889a 0x7342c04aaf8c62) (w 0x326e2b3853e9933 0xc7e18f817d0641 0x28cc1ba83c314e1 0x18cc31a87f08643)) (q (w 0x190415c8a82993b 0x21ac3164c9f82c6 0x10ac37d486b8a46 0x1fa424a879a8df7) (w 0x328e0158be89943 0x329624784950f49 0x32943d684911049 0x202c24f87a0994f)))) (q (q (q (w 0x32ae11e83429953 0xa2c2e9809504e5 0x15cc2d8821e8ba7 0x32a44094cad8716) (w 0x12443fd4ca7994e 0xa2c1554caf8f3e 0x12042e982ac9963 0x34c0054cb38c1e)) (q (w 0x197632e8624996b 0x28c265bc19d01b1 0x87265cc47f070e 0x2341394cbb808e) (w 0x5fa65ec2af0556 0xfdc28b4cbf832a 0x330e1c6802e9983 0x8821c4c02b0711))) (q (q (w 0x104c6184cbb9976 0x32f417482aa998b 0x7040de8220998f 0x309c65683f29993) (w 0x30661a38c18995b 0x332e1a383af1069 0x2d12666c56d1279 0xe1c3094b4582a6)) (q (w 0xe240774ccf88fe 0x10043e54389890a 0x3e43d74cd18faa 0x33562f9834c99a7) (w 0x1f2a66bc0a701e1 0x17741494cd980ca 0xb8431380990496 0x199c35c88eb0256))))))) (q (q (q (q (q (q (w 0x1743284099860e 0x5945ea46678db2 0x32966528ca899b7 0x293a593c635164d) (w 0x18c44d34a4f89fa 0x2f5e18b8bd6934f 0x1afa617c411185d 0x18c44ce46bf8c5e)) (q (w 0x30de2808c36933b 0x318a5c7c4f9171d 0x13ec4ff4c6381aa 0x2ade27e8ab693ff) (w 0x222a53fc4fb14fd 0x140458a488b89fa 0x2ede3178bb6962b 0x2f625b3c50116cd))) (q (q (w 0x18f46444bd989ee 0x2aee3208aba9913 0x25ea3bbc4fb0eed 0x584474497b8c62) (w 0x23a60bc8ccc82c3 0x2782436c63710d9 0x18c43a049e18c5e 0x29b61a38a6c8e83)) (q (w 0x143245cc62f1171 0x18d45dc450d8c7a 0x29d62808a749773 0x227a3bcc5030ef1) (w 0x18ec4fe489f8c5e 0x1c4002807293fb 0x36c00380dc80e3 0x36e31e8a0c80e7)))) (q (q (q (w 0x2e4206ec63115fd 0x13d461f4a0d89f2 0x2e4627a8c8895ff 0x2ef2570c63715c1) (w 0x13d42864bbd8c6a 0x279e27d89e68a1b 0x2bd2587c633161d 0x18d44c64af58c6a)) (q (w 0x13e627c86fa931b 0xaba37dc9831959 0x1c08d4c3f833a 0x7b4464411b800a) (w 0x32a6291852e9913 0x32b6015853917b5 0x333626a88b10a1d 0x87465d81f303bd))) (q (q (w 0x337e61383ec99bb 0x14c2670c39b14f1 0x152449e4ce386aa 0x9cc00381a699cb) (w 0x33a61438cc719cf 0x151a675ccbb00dd 0xdcc2424ced87d2 0x67c0ca892e99df)) (q (w 0x33ce01082ae99e3 0x191267ac5890b01 0x87c3bf4cf7809e 0x33ee02589d499f3) (w 0x15de29f8ae70aed 0x27c61a4834b13e1 0x331a56fcadf0ab5 0x6e465e4cfd8372))))) (q (q (q (q (w 0x3406147860c99ff 0x340e306828b0559 0x1a6a682c3070d7d 0x20c2683c54f0a9a) (w 0x151a684c8290a96 0x2e3c4054c47988e 0x12c2685c823102a 0x176c3c94d0d8736)) (q (w 0x34462ef88109a1f 0x1ba689c39b0b09 0x34561108cbb0042 0x23da68bc1950555) (w 0x231c3134d1985ee 0x104c0b74d1b956e 0xfb425b89949a3b 0x34860ee82f49a3f))) (q (q (w 0x2322691c0090116 0x91419e42cd859a 0x349e06882ac9a4b 0x2d2a694c5df0f29) (w 0x118c2fb4d2b8472 0x34be2ef882c9a5b 0x34c63e184cf1039 0x2f7a699c4cf0f15)) (q (w 0x7945964d35832a 0x34e62ef87d69a6f 0x2ad269dc4671675 0xe2c5b94ab58a46) (w 0x152c3024b738ae6 0x34fe01583f29a7b 0x3d607b80f50ca1 0xab207bc029055d)))) (q (q (q (w 0x35060138199167e 0x2ce26a1cb630db1 0x32040054b398042 0x318c65a4d45811a) (w 0x351e0b7833e996b 0x184a679c02319e5 0x1d442e34d498716 0x9ac13085f68ea3)) (q (w 0xbd404582ac9a97 0x1d342e24d4d84d2 0x354606982ac9a9f 0xaba6a9c19f0555) (w 0x1afa5a0c2ad1682 0x184a6aac62f0ece 0x17743074d578ada 0x356e11e8bdc9ab3))) (q (q (w 0x2a526aec11713a9 0x6fc4844a9590be 0x24260b583430a32 0xa826afc16b0685) (w 0x19742e24d6184aa 0x17dc2318a248cbb 0x220437583e29ac7 0x2e265c4800a9acb)) (q (w 0x12ce23f84b307d9 0x359e400818b0f95 0x1e3a6b4c1cd0f05 0x35b63c08d6b8316) (w 0x1ee26b7c2630555 0x52c4458d7181f2 0x35d62af8b109ae7 0x35de35c81cd05bd)))))) (q (q (q (q (q (w 0x20526bcc523102d 0x35c26bdc7ff0736 0xe6c3894d71820e 0x26e64dc8a249afb) (w 0x1e8606280b70f41 0x21a26bfc6390cb1 0x146514d818c72 0x8c0ef821e9b07)) (q (w 0x3ec3d84d85800a 0x1e6c05c87dc9b0f 0x1e6405c87cc9b13 0x31843e547a18f42) (w 0x31860ad878c8f9b 0x82a6c5c6731115 0x301c33e4d8d839a 0x2e44032885c980f))) (q (q (w 0x3646318862c9b1f 0x2fca6c9c0c50545 0x3656107820b006e 0x5da6cbc22f0669) (w 0x1ffa6ccc1af0502 0x1943494d9b80ca 0x342e37f8d0a9b3b 0x7fe023803f03fd)) (q (w 0x20ce4cc88330fe9 0x367e31f863b105d 0x2a0a6d0c5891931 0x18d468d4a838576) (w 0x12ba68dc30d099e 0x134436b4da39186 0x36961658aba8daf 0x2bf253bc30914ed)))) (q (q (q (w 0x2d8c3aa4afd8806 0x134c26886d89b4f 0xa046d385ec9b53 0x36ae53b86249b4f) (w 0x1b5a509c49b1425 0x33415746d789a6 0x36be2de8cbc9b5b 0x31726d8c7230a49)) (q (w 0xdb262ec5df0bd6 0x6dc56f436d8342 0x834008819295bf 0x7840bf4db38416) (w 0x36de00a81909b6b 0x36e629f8cc90aed 0x36ee15e82b50ca5 0x36ce32586811b65))) (q (q (w 0x2db26dec0b10291 0x1cec2c04b6d80b6 0x3706034821e9b7f 0x1ac6e1c19d0441) (w 0x1d9457c89e29b8b 0x194c6d48af990be 0x1c545db83331426 0x2be44a64dc790be)) (q (w 0x1b0c6e3494d90be 0xeac56b4af990be 0x371e229843495af 0x326a6e4c1030c85) (w 0x2c44414c9b832e 0x18a44ab83349b97 0x323c0f9893c92af 0x2e765ce867c9b9b))))) (q (q (q (q (w 0x27aa6e7ca6d16f1 0x2de24f5c4f702ba 0x15ec2574dd189b6 0x16c1104dd38c52) (w 0x375e2058a6c9bab 0x5ba6ecc1810435 0x3043214ddb968e 0x377e1c7802e9bbb)) (q (w 0x1dc007837f0d9d 0x189c1de803308be 0x52c0a4850f0a22 0x22c43b2812d0256) (w 0x1af435b86690ce6 0xc1c07c84d505c2 0x216a019c63309ee 0x18cc27b8107098e))) (q (q (w 0x4ae14388f680ef 0x4b61c7838d0b75 0x3aa1c7c4031a85 0x8c5ed43bd851a) (w 0x13de090851688bf 0x2c22334c6810c95 0x15ac62b485b8bba 0x20d460183f09613)) (q (w 0x378631b8d3c9807 0x14bc299837d0ab9 0x3fc1298a229bc7 0x8440a282a49bcb) (w 0x6240c189529bcf 0x40c1828de71bd3 0x30846f28a2305be 0x19f432d86ad0d2e)))) (q (q (q (w 0x2f406089529bcb 0x372607f8dc89bd7 0x2f46ee4ded8c96 0x37be26386269bbb) (w 0x1472373c1cd0dcd 0x8941074df18242 0x18402e864e9be7 0x169c1c0855a9beb)) (q (w 0x156e0f481ed0b52 0x16ea6fbcdf502ed 0x18c5da4df98826 0x37f636b8bc69bf7) (w 0x128a6ffc39b149d 0x2c5a251c67b0e06 0x19ee2dc85bb0b2e 0xb8c16f807f16d1))) (q (q (w 0xaac65d8d448e07 0x321a58bc19f17ee 0x21a26a2c60f0516 0x148c2e44e0187ee) (w 0x32ec0ef821c9c07 0x381e064800a9c0b 0x1612704c39307dd 0x382e2918a190e72)) (q (w 0x194c706c7371bc5 0x38461178af49c1f 0x2f1a709c0651115 0xe6c4c34e159bea) (w 0x385e0ca8cbc930f 0xaba5b6cb6d0b05 0x90451a4e198162 0x177c3e04e1b8abe))))))))) (q (q (q (q (q (q (q (q (w 0x387e15d87ae9c3b 0x97a710c42b12c9 0x131c40e425f94d2 0x388e3ab878a94d3) (w 0x42e32486650215 0x882332c64f178d 0x8843bf4e2580d6 0x16c0c082071c4f)) (q (w 0x1fc12f4207844a 0x38a6062878084bf 0x1dfa715c4c70f15 0x283c3784e2d843a) (w 0xd544bc4a0f818a 0x38c6159864a9c5f 0x38ce02f80630215 0x323e0fe81f5191d))) (q (q (w 0xd4424683fd09e5 0x38d6035822289e7 0x3cc71bc6f10f01 0x38ee5ef88f69c73) (w 0x38f6287848f0f29 0x1df271fcc350f0d 0x1e4271ece3d09aa 0x1dfa720c7870802)) (q (w 0x30143364e438cfe 0x352a722cbe30856 0x2e7c3074e4788ce 0x23ce479877e9c93) (w 0x2a52725c6311041 0x2eb43cc4a95898e 0x26843ce479992d6 0x24543bf496b92d6)))) (q (q (q (w 0x2e4032814c9343 0x3936117891a975b 0x11c638584710959 0x238243cc8790b55) (w 0x1843334e4f8316 0x2f8c21884530766 0xdfc33a84ad095e 0x196433e89e311f6)) (q (w 0x199e07d84c91432 0x31e06386470cc5 0x2a32331c2bb0f29 0x11c64f1888108e2) (w 0x1962728ce4110d1 0xaec3c04e539c82 0xccc72bc7951cab 0x2b4e0278ad29cb3))) (q (q (w 0x1efa72dc46b124d 0x3ec40c4e5d861a 0x199c4164e5f8f7e 0xaba730c7bf1032) (w 0x19d45f14be797ce 0x39961868d549cc7 0x2a32733c10708e1 0x39ae3c58e69820e)) (q (w 0x19f4736c0b117cd 0x3ec2384e6f9106 0x38ac28744718f62 0x1ff407e87b49ce3) (w 0x39d60cd8cbc9ce7 0x2e7433982051115 0x41c17f888115ea 0x39e60c082ae9cef))))) (q (q (q (q (w 0x39ee40480c50f9d 0x2f8a73ec1010d9d 0xecc2574e7f8ce6 0x131450c865911f6) (w 0x3a0e59f8a349d03 0x47600280070239 0x20243db86671021 0x3a1e53b8da89d0b)) (q (w 0x183a744ce5b01e1 0x41c3c14cd599aa 0x3a3608387c69d17 0x4da747cb210699) (w 0x399a270c4e10152 0xe043a94e918992 0x18ec1178a828ea7 0x2eec34081929d27))) (q (q (w 0x39de31a8e769d2b 0x183a726c63f1c99 0x95452d4e979a96 0x3a6e618877e9d33) (w 0x12b274ec0cd1c0d 0x338a549c4af1526 0x123c3044e9f8316 0x184a750c6410576)) (q (w 0x16244014845908a 0x387e70f87c29d47 0x3a963e582bb100d 0x3a9e24683fd10d1) (w 0x3aa62da81fd1279 0x312a358c6b105a5 0x2a942ae4eab8302 0x2a9621386ce8abb)))) (q (q (q (w 0x2922756c1570f65 0x7f42da4a49839a 0x4141d084b08b6b 0x3ac60c58ca89d5f) (w 0x1722759c0c50f11 0x398c3864eb58952 0x1f9469e87e89cc7 0x35a41064d3d8fc6)) (q (w 0x3ae60ab877c9d6f 0x1fa43e18be11039 0x3aee07c893897c3 0x1df275ec7e90f86) (w 0x7343f24ebf9436 0x3b0e53383429d83 0x349a731ce6314fd 0x1f6a571c0d115c6))) (q (q (w 0x334c3e34ec580ca 0x3b1e31e879099a7 0x832764c0f90ef9 0x30e45464885910a) (w 0x3b2676487829d97 0x3162766c5231931 0x3a443c14c5999b6 0x399c2384e918efa)) (q (w 0x3b3e0588a8c88e3 0x1e72768cb491d71 0x1dea769c15d02b6 0x3e45464ed582b6) (w 0x56c0ab87969daf 0x1e7c24f88069db3 0x1e0c709878a9db7 0x1fa276ec71f0cea)))))) (q (q (q (q (q (w 0x212c2874edf893e 0x3b864ed877a9097 0x1414771c74513c5 0x3b7e76f879a9dcb) (w 0x1efa773c4d50f85 0x34742dc4ee989aa 0x3b6c20088469dd7 0x3bb6282850f0a22)) (q (w 0x18a2777c90d1979 0x34443134ef19d46 0x19b46de4ef39026 0x3bd607c8099055a) (w 0x4d409d84690159 0x38fe05c8e3e815b 0x1dcc44186fd110d 0xfdc77bc0b9110f))) (q (q (w 0x38fe0ad88691c7e 0x221e43483f7110d 0x3b2a77cc6190f25 0x124471f4ecb986a) (w 0x3bee18a816e9c7f 0xcc19e831d0f6d 0x3bf60bf87dd0486 0x21a277fcb470679)) (q (w 0x23ec6494f018802 0x41c2638e130cda 0x3c0e40487dd0ff6 0x4f2782c4c71b1d) (w 0x3c1e18e833d03ee 0xe4c3894f0982de 0x3c2e715884a8e27 0x1ae438a8a1517c1)))) (q (q (q (w 0x14143a2866d0cd6 0x30c442e8f0a942b 0xab45f0c0b110bb 0x3c2c76e87869e1b) (w 0x3c3e0ad80e11dbb 0x2e8a788c5cd0c1d 0x30c40b78693063a 0x184a789c2011556)) (q (w 0xaac23f8f158a72 0x173c3074f179e22 0x3c3278bcf171e33 0x2f82786c15b01c2) (w 0xcf25f0c15b01c2 0x12022dac2430b6a 0x3c5c78685d917c2 0x56c71f86171e06))) (q (q (w 0x3c3678c8a3497c3 0x185c7878be10402 0x2c478b885c97c3 0x183242ec19b055e) (w 0xabc24081bd0ba6 0x333c5174f1b855a 0x217478d80d51e22 0x3847818be11dba)) (q (w 0x217630b8e3f02b6 0x196c3c58a490f05 0x3c32517ce710e3e 0x1e52524c2011e2e) (w 0x56c5178be1893e 0x2ac1494edd8496 0x16c45a685cb12e6 0x3bfa2e5c31b067a))))) (q (q (q (q (w 0x1e0a2e5c5cb14ba 0x16c1fa878b0e26 0x14143a28a15029a 0x1754531471382b6) (w 0x1c4c2e5886f169a 0x28d415583691412 0x38fc30b87890402 0x1e245248edd10ba)) (q (w 0x172e05886171c7e 0x242a389c8490f15 0x2f847384a1590de 0x3bfe2ec8a049493) (w 0x3bfc0d385d9136d 0x1e242e582ad055e 0x172e42e8e3f0402 0x21c242ec3c909d1))) (q (q (w 0xda45bd8eff8baa 0x41c3c54b7b940a 0x185c76e82ac9e07 0x5e438d82aa9dbb) (w 0x3a2c3c5471b9e32 0x19d478dc1491e1b 0x2c438d8a490e3e 0x172e2e5861702b6)) (q (w 0x172c1568f191db9 0xc6c19e45cb8c32 0x5f4555824702de 0x804789817f048f) (w 0x28d42828b1f0e37 0x2c415581810402 0x91c49b8b229493 0x25ea76ec0271216)))) (q (q (q (w 0x3b72789c4d501f2 0x29243c48b1f06d2 0x141410082ab146a 0x172c71f815b01c2) (w 0x19c446a8eb69493 0x183a75bcc31029a 0x2341398edd8516 0xd0a524c5cb1492)) (q (w 0x1a4c112833d1bb6 0x56c07085051862 0x2d1c7754ddb8162 0x16c42d6833d0686) (w 0x1e241b48b4d1216 0x14a471f80e10402 0x6046ed80270b96 0x384282871a9bb7))) (q (q (w 0x1c6e0c080b102b6 0x1e241b48a151699 0x9c6ed871b0402 0x38fc10082ab146a) (w 0x1c6e2e585291492 0x28562948bfd0f11 0x376e058815b1d6d 0x219475bc113097d)) (q (w 0x242c1b1847d0016 0x143c28984c107ee 0x3544338be1011a 0x376c50a861d0f12) (w 0x38428282011a8e 0xcf41128e3f02b6 0x23413982a7121a 0x23413982470b96))))))) (q (q (q (q (q (q (w 0x14141008a490e36 0x17da289c5cb01c2 0x21c783860f08ce 0x5bc0bf82730122) (w 0x2461568aab048e 0x16c45048c3111c1 0x9cc143833d044a 0x8045aa80070056)) (q (w 0xabc30980910302 0x2462828201055a 0xa1c19e822511c1 0x30c41578181055a) (w 0x14e42da817e8e37 0x1c22181a7090e 0x3c3c38d82731dfa 0x56c71f80910402))) (q (q (w 0xabc156824b01c2 0x301a38dc5cb0a26 0x2d32470c7dd039a 0x2c1d588cd0b62) (w 0x2eac0d34a158346 0xcf411288e1142a 0x604100828704c6 0x28140d348e18a52)) (q (w 0x9cc77e80070886 0xabc100861d11c2 0x144c38d82ad0496 0x1c6e0ad8e3f0b96) (w 0x23863f480330f85 0x202250ac8671ce1 0x29262828ca70eae 0x39426a3c9e11059)))) (q (q (q (w 0x144c048871b17c2 0x302c070815b0b96 0x24671f85130f12 0xab4157824719cd) (w 0x172c07085130a0a 0x24604882010e36 0x91e70e88550f79 0x298c5818ad71199)) (q (w 0xda45a6887110de 0x34fc3af45138aee 0x39d238dc2af1822 0x177c3124ad782f6) (w 0x6f470085ba97c3 0x172c0bd815b197a 0x3b3269fc091048a 0x1e443c987830b12))) (q (q (w 0x34fc50c878f0e72 0x34fe04885cb15ae 0x32f40de86130f29 0x24469f849f02f6) (w 0x219c78540918b96 0x24458f861b02b6 0x3034741486781c2 0x376e61a88069a7f)) (q (w 0x380661a8c6710c1 0x24430d815b1429 0x351e6a3882e942b 0x14a430d85131491) (w 0x15cc1a48b229493 0x2c8e51a82610c26 0x1e3c3c88c6910a9 0x387642f87590f2a))))) (q (q (q (q (w 0xcf40bd819b198d 0x6f46634e51848a 0xecc01e86ce9ce3 0x12141a783e307c2) (w 0x2c405980b50296 0x56c76d8ddb00ca 0x1414653849d0932 0x34fa6edc49f01c2)) (q (w 0x219e048820110ce 0x32bc4048f05101d 0x17cc29c8ac2995f 0x184c59f817f0556) (w 0x44409e4e758c1e 0x7dc233846b02de 0xc4c5a585f7067e 0x34c0058e7502fa))) (q (q (w 0x2c430d8caf1636 0x3c225a5c60f0a0a 0x391c6a58aab08d6 0x2d2c1568b4105e2) (w 0x2d2e28282010c1e 0x363c263861b18a9 0x315401888ce995f 0x3bb426a84c70216)) (q (w 0x1b8c33a87150296 0x12141a783e10dda 0x2c405980b50902 0x2c6c0328401195e) (w 0x2d2c653882f1db6 0x172c0ad80e10a0a 0x285424f809105aa 0x1942059c8671c7e)))) (q (q (q (w 0x534080810500c2 0x100c33a86d90292 0x131c31187410ed6 0x233e404880f0b12) (w 0xda453184631585 0x68c29c890a9697 0x2c43a082af07ee 0x203c4678589098e)) (q (w 0x177430d8b4b1012 0x804309860f0a92 0x329c5248c0a8e83 0x38428280b30e82) (w 0x126404885cb02b6 0x219c71f8a15093a 0x14cc36e85a88167 0x16242c08209040a))) (q (q (w 0x2c444180610a46 0x1ce442f873f105e 0xf543b9872b1432 0xab41258e028dbb) (w 0x376c36e84810846 0x286433986eb0e9a 0x329c42088311102 0x219c0598b230dbb)) (q (w 0x56c07085050402 0x127424c80910b96 0x2ce71f8a15093e 0x376c31485871dd5) (w 0x19cc37587651dce 0x220442f82f7062a 0x355c122833d0686 0x285424f809101c2)))))) (q (q (q (q (q (w 0x14a45fe47418166 0x2c465788071063 0x28fc5a08ca7105e 0x219e0bc85050336) (w 0x26f46438cc70679 0x219c36e88cf82f6 0x127424f80b30e82 0x172c0488a150932)) (q (w 0x38fc0ad80e10a0a 0x2ce42f89488123 0x6e419e415b8a96 0x1f7a2e5c2ab146a) (w 0x333435e46dd98b6 0x219e2b1893c8e83 0x34fa4a4c179048a 0x2443bd4a159aae))) (q (q (w 0x1e0c789877c9493 0x316e4fd87911697 0x30ec3df87411271 0x2d2a3a0c7e518b2) (w 0x1d0662d874118b2 0x159c15585cf0c19 0x31643bd4b4b8336 0x316e0a8833f1d72)) (q (w 0x32be0bf831b1db1 0x32bc62c8b430645 0x54419f834303ea 0x185c7714b4b9696) (w 0x3b8a657c9fb0a0a 0x29246578505168e 0x185c5174caf8c2e 0x32bc0cd82ab0496)))) (q (q (q (w 0x1e0c12586e6945f 0x3b440cd8caf8556 0x54419f82f70ef6 0xcea517c091145e) (w 0x1df2666c165168e 0x363e12587830066 0x376e3d880fb0fbd 0x16d449e8c1d0a7d)) (q (w 0x1d6434b86030a92 0x1eb42ef885f0cfa 0x1e6c3d581cd163e 0x2d2475f4c1d8a52) (w 0x24460e8b491d72 0x1dea60eca2f15ae 0x2b5c0488c1d0e82 0x2e5433e4741945e))) (q (q (w 0x2e5617b8225039a 0x55c19f83430f62 0x1dec5a4874102a2 0x1d060488a2f15ae) (w 0x12024eec0c913b9 0x28be0688d270bb2 0x1e242478e911039 0x1dec5a48eb9145e)) (q (w 0x2c7c04886171292 0x3441c44a2f8e82 0xbc21c8ae2983b 0x34458d8ac70902) (w 0x285e50b8ebc9c7f 0x285c73ac48f0f11 0x18745248b491c7e 0x2c7c5178ad70a52))))) (q (q (q (q (w 0xa3c19e4a178e82 0xa240764a2f974e 0x249a71fc273005e 0x349c24080eb08ca) (w 0x11c43c5492781a2 0x2d2430b85050e8a 0x2445a58a3f0ef6 0x372a238cf170f12)) (q (w 0xbc50480ed1862 0x68c29c846b126e 0x316c5178cbd0bee 0x159430782010a0a) (w 0x285c51f877b0c26 0x2b8a238c4710122 0x30741b38165005e 0xabc242843b0336))) (q (q (w 0x1e240688b1b0902 0x2443ca848f0ef6 0x38fa50bc4710e82 0x12142408367012a) (w 0x1e240688d271636 0x2b5c3ca877b091e 0x2443a08471142e 0x11c66438cbc8123)) (q (w 0x1e223a0c02b034d 0x285e42f87151c7a 0x19e41a2859301b5 0x17a42f582cf0d66) (w 0x2bf43ac88550166 0xb3e42f873f0a96 0x32f243cc54b10f1 0x322a58dca3519ce)))) (q (q (q (w 0x1cfc5a5c7910b12 0x6e46574c1d90be 0x5944fd834305ee 0x28d262dca491692) (w 0x316c75c82011b1e 0x30744704caf8122 0x1e3c155824b0c26 0x89412281c10372)) (q (w 0x5ec0bc8323067a 0x316c0488eb9195e 0x20b46978c2c8123 0x20a42ef8c2891c3) (w 0x2d2c3c74c5b904e 0x339e5358342995f 0x97612e8df50d41 0x363e50188490f71))) (q (q (w 0x514058899f05c9 0x372e6b98d8f039a 0x1dc271ecb1f0f29 0x17747308e3f8b12) (w 0x287c30d87450c1e 0x38f43ca80910a0a 0x38f60488a490c32 0x2c8a730c6190121)) (q (w 0x2441008a15119e 0x233e71e8e610f2a 0xc4418989bd02fd 0x3a4619f83431c7b) (w 0x24446781510f2a 0xcf46188df2919f 0xabc17483690302 0x3a140688d27090a)))))))) (q (q (q (q (q (q (q (w 0x19f44f18697091e 0x186c3a288cf0c32 0x2445248a1f0a0a 0x66c0e0853e9be7) (w 0x3b4673a8e1c9d9b 0xba401589810679 0x3446938485055e 0x1d144f1848f1d0a)) (q (w 0x287c28282010c36 0x37cc73080911492 0x17ec76848cf919e 0x233c50f8eb89be7) (w 0x3b32048c0911492 0x267440c48cf8bae 0x1e6c24887dc9493 0x1e5c24887b69cc3))) (q (q (w 0x1dec24887889da3 0x3b6e2ef886c9db3 0x1ed2771c5d71825 0x241a4c3c7b9130e) (w 0x6c6614907863a 0x20ce10088328037 0x317a619c4ff1865 0x13f47574c5f89f6)) (q (w 0x348e0468d229d5f 0x21fa6cec5031b39 0x18c457e487f8c7e 0x13d627a8a1295fb) (w 0x386a4bec63312f9 0x18dc6454a138ada 0x2c261a48b089917 0x27aa27fc4ff1759)))) (q (q (q (w 0x55c01949eb8c82 0x5d60ba855a8067 0x30d22adc6331529 0x13ec6b24a958a06) (w 0x2bee31f8afa975b 0x13d2333c4f10ccd 0x18cc6f744f58c72 0x324e27d8c92986b)) (q (w 0x28da31dc63b1505 0x13c42ad4a378c62 0x13ee27d8a9289e3 0x10622adc1570ccd) (w 0xc4453344198692 0x199e556833f0686 0x238641788e1104d 0x33f2533c5890b4d))) (q (q (w 0xcfc1a18aab0622 0x3a9c1aa8ad09507 0xee43c4878f0f0e 0x220437f89e310d2) (w 0x180c5d886249527 0xb1442688eb09ae 0x27843b98a191aaa 0x2a5a568c5df060e)) (q (w 0x1e3254bc8fb0e9a 0x37d40a64bb18122 0xab412d80b10d42 0x1714217824b04f2) (w 0x19f433a8295165e 0x189267ec7730e9e 0x1df42c48ae10252 0x31a43c88ee11acb))))) (q (q (q (q (w 0x217c33e87650cea 0x37be3ca87890f26 0x83a70dc4950ef5 0x24f423c8225028a) (w 0x14f42da8181069e 0x14a4291878f0a7e 0x1dcc37e862d11aa 0x33f433e86751dc2)) (q (w 0x3bf605c877a99fb 0x1df477080f919f9 0x19d443086030a92 0x217c33e8c690eb2) (w 0x1e2470d87931bde 0x5a40b5879519fb 0x1e0a6f7c1511762 0x386c3ca4f058c32))) (q (q (w 0x3b8407c8f049c37 0x5ac440877d0ce6 0x5446f78bb102d2 0x3e43c14def8f12) (w 0x1e247648ee09e13 0x3b82787c8810ce6 0x22043be86731e12 0x3c4e05c8a029e13)) (q (w 0x1e2a660c4c11981 0x3b8407d8f198c36 0x54444086730efa 0x2ec46f7890502d2) (w 0x24140b481511e12 0x37be3c48bb11bde 0x3b865568c7102fd 0x33fa52fc9cd14bd)))) (q (q (q (w 0x2aaa67fcaab174e 0x195c6454f0995ae 0x3c7e02484be9e3b 0xcfa790c4db1395) (w 0x1d146aa4f239bde 0x2a0a792c8251046 0x33fa541cdef0402 0x2a0c6f783430402)) (q (w 0x33fe0a987be9507 0x3c9e3bd81530ef9 0x37bc4598b4719fa 0x37bc19f87951506) (w 0x33401780f099fb 0x22d4191828d077a 0x22cc1a181f5174a 0x33f419f80910f1a))) (q (q (w 0xcfc5a38def1506 0x2e966f78a831166 0x183267ec2011555 0x3ca6143828f1426) (w 0x3ca4309855f1635 0xd0c71e89bd1506 0x37bc1008ba5067e 0x2e3c1aa88169507)) (q (w 0x16246454ba588f2 0x2a0e7828a829c7b 0x3c8c6f78b950685 0x8f43bf4a839506) (w 0x37be0ca8cc6972b 0x2e5419e817b0efe 0x1d0c42a4f059506 0x1d6c42a47439916)))))) (q (q (q (q (q (w 0xaac65b82ac8eb7 0x32de59f841f1a9a 0x1d0e2c485df0e85 0x208440f873f1c79) (w 0xcf41128df310be 0x67c2bb4f238f2a 0x3c142948f231e53 0x1f82791ca830efe)) (q (w 0x3292795c7dd091e 0x390450b886902ca 0xc5bf4a1782a2 0x329611c8cb696ff) (w 0x32de05989e11a11 0x3cb640684950f4d 0x1dfc7828ca50679 0x32965418f2302d6))) (q (q (w 0x1f943f184950e85 0x1d0e3cd87dd0fce 0x91c71e830718b5 0x91c71e8f2c848f) (w 0x1ea461d89da848f 0x19cc1238c3b901e 0x220439f87590eca 0x91e5d1874310be)) (q (w 0x1fa43e180b91dad 0x91c3a1c8130f5a 0x5ac0b48151194a 0x31a443642479e46) (w 0x1e5c68287aa9747 0x1edc1838ef2994b 0x145c2608ca5092a 0x1cfc3b285ab07ee)))) (q (q (q (w 0x1dfa652c54b10be 0x91c2948d059e52 0x1f82123cf051506 0x20843d287bb15a2) (w 0x329c5ef8df31046 0x38f649f860495a3 0x177c2c484d710da 0x20843dd883f1aaa)) (q (w 0x1d9462d8df31046 0x2d1c42f873f0eb2 0x331a26bc79505ee 0x135c41fc19f121a) (w 0x91c7828a830efe 0x32842ef875a89af 0x1f9c3f287e30b12 0x11cc51d475b8fba))) (q (q (w 0x1e5c3d58a030a46 0x344461447dd892a 0x217c3b28ba30fba 0x220433987730e56) (w 0x1ea478987be8fbb 0x19cc62d87dd101e 0x1d6c42f88810eca 0x1fa23adc2f717be)) (q (w 0x1eb405c8bdf1dae 0x1d6e3ad88130f86 0x1d6c3eecb170efd 0xce426b816902d6) (w 0x5445418f05048e 0x135e47b877e848f 0x3bec62dca83048e 0xaa46408e069daf))))) (q (q (q (q (w 0x65410e8cbb05ce 0x3b5c19c877f17be 0x208a703cc5b1506 0x217c75f876517c2) (w 0x3b9c4564be18b0e 0x5442c38be1104a 0x329c19c82f7125e 0x91c62d8e0712de)) (q (w 0xc746f7817e915b 0x1dfc41f88ad0636 0xba456cc5b1506 0x7f44a1412d825a) (w 0x37be4b78be1925e 0x1dfc41f88ad02ca 0x2a0c62d83391c0e 0x347443248ad848e))) (q (q (w 0x32044e9806f1382 0x32ec2b782e70552 0x654499893d043a 0x23dc1898bdf107e) (w 0xaa6120816b02d2 0xaa462d883f1bdd 0x22b40b4877f0482 0xcfa123ca83048e)) (q (w 0x1dfc1a1823d17be 0x1e52154ca83048e 0x15be11e833f15a2 0x280a41fc911067d) (w 0x22043dd87e10ce6 0x3ae43c648ad9be6 0x244445687949223 0xcfc19183bd0162)))) (q (q (q (w 0xd0c11c883f0ade 0x15bc33b833e8adf 0xaa41a18239047a 0x15be1238a830efe) (w 0x146441684c10d7d 0x54c3de48ad994a 0x1d6c3bd8cff1746 0x1dfc41f833f047a)) (q (w 0x3bca3adc2471506 0x146426088ad1942 0x15bc3ad8f2d0ece 0x20fc19f82f7044a) (w 0x91c54182a90efe 0x8f419f8b470f2a 0x1d6e1238a830efe 0x1d9e28e8cc301e1))) (q (q (w 0xc8c14683bd019a 0x316419f8239047a 0xaa43bf823d0ade 0x91c3ad833f1506) (w 0xef665b8d468553 0xd0a2b7c5291e51 0xd0a154c2470552 0x22b63bf875b8482)) (q (w 0x91e54182470552 0x203440f8887142d 0x2c442f873f1696 0x54433f8265055a) (w 0x2a0c123877f044a 0x3072154c795194e 0x1d0c443c78f044a 0x18640a882a902d2))))))) (q (q (q (q (q (q (w 0x3bd43df42a9848e 0x1d142ee8e3f0fca 0xab407186170526 0x18640a88e4304ca) (w 0x5ac0b28a83048e 0x175c15540e38552 0x8f40718f29033e 0xce454182470efe)) (q (w 0x2abc660899c81c7 0x1d0e071833c8553 0x274e3f08a1b0f61 0x285e0a88ebf0f19) (w 0xfdc3c48ef70ef5 0x1e3443487571526 0x329c0a8886d0bd2 0x1d5c30b88188bd3))) (q (q (w 0x1e5250dc1511042 0x329c50d878f0bd2 0x5a478745e98b7a 0x91c0a886190bd2) (w 0x1e24247878c8bd3 0x5ac0b28a1702d6 0x20bc773899c942f 0x217c3b28a17104a)) (q (w 0xbdc2f4816502d6 0x1dfc0718b170e86 0x8e433b40e39506 0x17a61a1833f047a) (w 0xd0a33bc2250685 0x34c23a1c0e3110e 0x1f0c2c48baf0c2e 0x217c3b287430fd2)))) (q (q (q (w 0x1dfc2f482470c32 0x20ba443c0e31506 0x238a3a1c8870e86 0x32ec4b04887863a) (w 0x1d0c41f819f0682 0x2a0c30c877f01c6 0x37bc47b40e3848e 0x6f470247438482)) (q (w 0x258649e894311c7 0x25843a1831d11ed 0x2a0c30c877f0482 0xac2123c24701c6) (w 0x67c1108c811dc6 0x90458b4a178482 0x38c54182470efe 0x1cfc657879481c7))) (q (q (w 0x30a2123c22510be 0x217c3b2879118d2 0x91c19e82f70f2a 0xabc1308cbe848f) (w 0x14ca50dcd2b055a 0xfdc1a789a70e4e 0x1972393c3f107ea 0x1d1232ec5df0a46)) (q (w 0xbdc4ce854b0552 0x5a4715878c8553 0x185c17b899d0552 0x322c1128343067a) (w 0x217c39f87650b12 0x91e3c8878f048e 0x1df2154cc530f75 0x91c3ca4a83860e))))) (q (q (q (q (w 0x27444e38322848f 0x10ec51849c7867e 0x2a4e0bd8e1693a3 0x2b4618e82390679) (w 0x1e325d1c69b127d 0x6f42894baf82d2 0x144e5a68bfd1816 0x52c3c98c691ac9)) (q (w 0x19f442f86750eca 0x14a428981511862 0x1e4407182470efe 0x3ca47668b16983b) (w 0x30761238529183a 0x1eec3f083071e49 0x25ec30b87449853 0x314e3dd87e101f2))) (q (q (w 0xb824c3c589130d 0x316e1838c5981f2 0x242c2078eff14c5 0x185c1b48b7b01aa) (w 0x19b435c8eba96f7 0x19b439c89871ae6 0x1e0c5bd8c311ae6 0x2440a88c530c2e)) (q (w 0x91c60e86190efe 0x15da4c3c79101c6 0xaac58b85d7047a 0x30744c38b7b833e) (w 0xd9c52f4987848e 0x2aac0cd81c10a86 0x144c3bf8bb10686 0x261c07182470a52)))) (q (q (q (w 0x150c30c89c68a87 0x20fc1a14543930e 0x150e12389870a86 0x5a441fcbb10efd) (w 0x150c18a833f130f 0x2445d78542938f 0x271c78485438efe 0x2d1c19f49c7848e)) (q (w 0x66c46782aa9763 0x271c12383431556 0x8f458b45438a86 0x2dec2a182470ade) (w 0x91e3ca82470a86 0x150e2ef85231a9d 0x207c4118a190496 0x1dfc0b780911a4e))) (q (q (w 0x2c2c240456f81c6 0x220c05888cf855a 0x271e50c874d1862 0x9146928e710b75) (w 0x303468e8e8302f6 0x177c4e34b0b848e 0x5ac0a88b0b0f26 0x15be2b780e30efe)) (q (w 0x15ba4e3cd830561 0x15be1238667130e 0x1f9a2a1c5431431 0x1e3c2a187c118b6) (w 0x196c4b78a350496 0x3aec3f345438cfa 0x5a42a149878f82 0x20fe2b78247107e)))))) (q (q (q (q (q (w 0x150e2b78543048d 0x150c12388b31761 0x1ffa2a1c795107e 0x1c2c05889ff1816) (w 0x1d143dd8881151a 0x30c22b7c8151252 0x20fe02d8cc511fe 0x303444180b11681)) (q (w 0xda44e048ff82a2 0x20fc47f4b0b8726 0x24430d81510ade 0x2ebc07182470a86) (w 0x2e722b7c77f0122 0x3e43f08c2917f6 0x2443f087bb060e 0x14e42da48ff8efe))) (q (q (w 0xa1c2118323090e 0x894125833d0b8e 0x1d3473782ad055e 0x177c44180b11432) (w 0x261c41f8151090f 0x261a5bdc67d0cb6 0x3e40a5866d0d72 0x23fa4c3c7c10fce)) (q (w 0x91c2a180e316f6 0x2445d7856f0efe 0x2c2c403456f8efe 0x19b447d8a7f095e) (w 0x207469880fb17c6 0x3af2585c7c30c36 0x3e40a5866d0d72 0x1f0c41f8b0b0fd2)))) (q (q (q (w 0x1f14048882502d2 0x150c07181510ade 0x3944770456f848e 0x3c9c24389868f8b) (w 0x23fc3e28927107e 0x38c2a1856f0f8a 0x15bc7288bb1048e 0x1dfc3ca82470a86)) (q (w 0x196c6e58782890f 0x544440867d0ce6 0x121c30c877f0c2e 0x150e3bf8091175e) (w 0x35cc0a289390ef9 0x19cc32d8f1b0f06 0x3c9c2b7c8810cfa 0x150c30b877f124e))) (q (q (w 0x2ec407184870c32 0x121e12385431166 0x23dc5ef82e91a2d 0x1d0c2a1c247090e) (w 0x25823a1c247090e 0x150c3a1824115a2 0x1ba2a1c247090e 0x1d0e2948bfd1826)) (q (w 0x2c037844516b9 0x88465d8743142e 0x121c1208543033e 0x28d2071c0e3048e) (w 0x31843d242479516 0xbdc0e382de890f 0x1d0e55c835c8a87 0x20bc407848f1041))))) (q (q (q (q (w 0x20fe79587e88f8b 0x14b247fccab02fd 0x280c29180b115b6 0x14ca4c3c2a90f56) (w 0x108c1a785c912be 0x259a50bc481090a 0x9a46a84a8b8302 0x2b6e2918a169573)) (q (w 0x3052585c1951975 0x211c3ac87ab0a96 0xef442f849f1082 0x23d606988f4877b) (w 0x1fcc3fa8edb0fed 0x1e9c76d87aa96bb 0x2d765ae82cb0f52 0x36925bdc6170fbd))) (q (q (w 0x1fd43f287a905fe 0x14145ae83bc9763 0x211c2c4893e96bb 0x1d9430085ff092e) (w 0x217c1de8b5d0e7e 0x18641dec0e30a0a 0x1e8c165815a927f 0x185c26388170fde)) (q (w 0x217c4f186c31762 0x24fc1de80e31da6 0x2bd45db8b62877b 0x2bf457d86d90a12) (w 0x217c32b86c30eca 0x210c3ce8d9105fe 0x125c24d8edf108e 0x38c49f83bd093e)))) (q (q (q (w 0x141444743bd8a0a 0x29dc5e3891a9087 0x24fe4f18da90dae 0x1fb42ef80d1119d) (w 0x32242d348cf8fee 0x9fc20186010592 0x224e726889310fe 0x38f2467c48f119d)) (q (w 0x1fdc2a585df0b12 0x350c6454b5d8fe6 0x177c2c48afd1052 0x2ec624d84970bfa) (w 0x152c5fdc589113d 0x34245fd4c15901a 0x171c1258d2697f7 0x344240842317f6))) (q (q (w 0x123c5db8bb1182a 0x1d3442f873f0d86 0x34456d4bb19432 0x38c5d88b5c95b7) (w 0x1d943ac873f092e 0x5745ae4bb190be 0x1d943ac873f092e 0x2d760718bb110be)) (q (w 0x34424084231661 0x209c697882d0f8a 0xef42828e1d16ba 0x224a5d8c61916bb) (w 0x125c42f873f0d86 0x1f9a449c22f0936 0x17fc2ef833305fe 0x16ac2028ba897f7)))))))))) (q (q (q (q (q (q (w 0x1cfc2a5886d1916 0x2ea60ad82c910be 0x36442c481b31e39 0xb3e3f982cf02b6) (w 0x23225bdc75716f5 0x10141198231176e 0x2bd436184d309a2 0x2dec42f89e31b02)) (q (w 0x56c1978ba896f7 0xa541678b7b0f1e 0xef45d88b5d01c2 0x190a167c79101c6) (w 0x12b4478818d0212 0x1cb43858afd1246 0xc426388810cae 0x2c3f7854b1b22))) (q (q (w 0x1e3a084c7f30fb2 0x224c117850b10f2 0x126c24b877f0212 0x12141a7842316ea) (w 0x1e2406884810882 0x2ec45ae82cf091e 0x2eca084c0e3077a 0x2abc1c987eb07ee)) (q (w 0x152c26389e913ce 0x248a285c7f30fde 0x131c4ce48799cf2 0x1f8c40b82ff1127) (w 0x1dcc3b2872b10f2 0x344242834f10be 0x2c285848f0f12 0x11042118b750212)))) (q (q (q (w 0x123c3c480d10902 0xef45d88b5d059e 0x15e4296410981c6 0x1d9439585fd0c52) (w 0x27a442f877309e2 0x1f9440c82ff098e 0xd3c08487f5104e 0x120424284230882)) (q (w 0xb3c247878901a2 0x38c1de8bb116ba 0xb3e165877a8213 0x1e5c3d1855b0f55) (w 0x205c2ad8828877b 0x39a440b44f18f7a 0x2dd4005450b8fc6 0x1e222adc48f0f12))) (q (q (w 0x2bf624788798902 0x23c25aec0d10ef5 0x212462a465f8cbe 0x2dee05880d11dbe) (w 0x3ab232fc65f00cd 0x5743f54ba982ba 0x2ece0ae87f29763 0x30563f78d0d0fd5)) (q (w 0x19a421c0e31085 0x192436c86611d4e 0x307600780bf0ca2 0x12b2084c1090f29) (w 0x30a6440870b1566 0x317a629ca8d0162 0x11ac09e486390c6 0x31861aa880498ab))))) (q (q (q (q (w 0x3226226834919dd 0x30c05f83530d9d 0x2e62652cb8f141a 0x1dc42e284310776) (w 0x3bcc6888309152e 0x1d943b9874f1432 0x1d5a653c81110be 0x20c5cc4caf9cea)) (q (w 0x180c2e285c30aa2 0x2b745db84d10bbe 0x1b0c3ac874f0e72 0x148c3b98a1913c6) (w 0x205c16a829510be 0x1fbc40d8809091e 0x2e660718619195e 0x3ec1de8adb0f81))) (q (q (w 0x31944f18c53093e 0x1dcc278872b0e9e 0x103402c43bd8efe 0x13c60278b5a80b3) (w 0x1cac2918b5d142d 0x1e3c24f87730e9e 0x285e5cc87570f26 0x1fcc3fb8adb0f39)) (q (w 0x127c467879c95b7 0x1e2c30c8a16919f 0x1ee43a28e64942f 0x20342918ca696b7) (w 0x196424784970936 0x2d76282874513c6 0x19625cccab90015 0x20442638523194e)))) (q (q (q (w 0x10ac7014ca7901a 0x126c65387ec996f 0x329e3ab848f092e 0x32fe3f9886b0fed) (w 0x180c1648551127d 0x21342ef89e1176e 0x330642f86c30ee6 0x2e3c23c8c611051)) (q (w 0x330e73487d898c3 0x27f476781070f35 0x213405880d11986 0xfdc42f86c30ee6) (w 0x38c3af8cc39b02 0x1d7a677c0090212 0x19cc6578cef16f6 0x33be50b80091102))) (q (q (w 0x11dc1ad83791151 0x20a65c7882908f2 0x222a644cc890901 0x32943f38c1d983a) (w 0x130c44086ff0ce6 0x80401889e3098a 0x329460e87e2994b 0x1bfc26184c51052)) (q (w 0x22044f18d810ce6 0x1e2424782010062 0x1f0443587bc9053 0xab41398289027a) (w 0x89465f891b05ee 0xfcc10f8043069e 0x1a4278818107e2 0xfdc6618c89055e)))))) (q (q (q (q (w 0x278c6c084c10992 0x277a144c8290012 0xfdc13b8d7f098a 0x87c0eb84f102fe) (w 0x27ac19b822503d2 0x1dcc39585310c02 0x1a424b885f0d86 0x3a04007865e983b)) (q (w 0x1f8c28581071116 0xf540c08195183a 0x2b6c64482af069e 0x125c24d8b7b090a) (w 0x1cac3a78289093e 0x2444087730ce6 0x285c41482010062 0xa2667780e30212))) (q (q (w 0x2dec57e85d90559 0x22043398289195e 0x2c2a144c757142e 0x156c3ab450b847e) (w 0xd1c1e289b48ab7 0x190a32fca7107da 0x5c1bc88f11d5e 0x1d42158b8f141a)) (q (w 0x130c262800b0f26 0x278c43486ff0e16 0xa243c4848f1102 0x2bf404a8d509053) (w 0x20a400580d30eae 0xa26144855b0512 0x156e11f81950439 0x37f2144c2890f15)))) (w 0x2bd45db8d550936 0x217c36182ff1982 0x285e59887f29053 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(13,114910240563337),(25,53330273779741),(44,8892272009661121790093),(56,13825851535),(57,117659959230615),(59,3579078221850168524822),(72,7121267441558950232111),(76,8458230324886133988177809116471322),(86,465519862336850895076083253388),(89,4722911475605470642232),(99,25993897478173524536410118),(109,13577312604388663763017),(110,1657386792259280973),(113,1116998822741934174),(122,224852074258438),(123,109413689245831),(132,614090803521052000414520320094),(133,27202970889757340920266758),(141,102265051635847),(142,119857237680263),(143,119859250954395),(144,123709286916303),(149,1085473625216540847),(150,1085464278494945414),(173,38690090848697360352739384),(176,3579091737047499931677),(186,911232676960712175905661231149),(187,222104838832168),(194,31131758528153741401669642),(252,132506722107596),(253,66498447071048940483936394),(255,71333560143779537324466315),(259,3288653839),(282,4132304886632685076520),(291,1035928531555983534),(302,34456378341592113434738703),(303,34456525915544701768908806),(311,7121280982050149761170),(322,124523639335178673135697940),(324,337598327712468198286044555728667638743072),(340,9150593952648576835612),(358,299606879753503323454850826265),(359,83571004416057),(360,36269877760486248263516184),(399,105565801365660),(400,569519219266552935536223912070),(418,220457719136328),(431,6937391252185562137352696987500616),(432,6775131975356348764950071230414920),(438,1040455772629491847),(452,7932856648252465029270),(455,279803768429039432424491483185),(458,27506161805062804009533446),(462,127007620407462),(478,22107777147089688329048877211338959089422956191776),(515,3542153209056389070920),(524,123159598211278),(526,131956429430990),(527,824256600223375531),(530,225331384349031170059056332806),(557,7707632598309672750977353947643976),(559,1049465169229701263),(568,75264561576132708438302900),(579,123155503644705),(593,36271058496239748084465688),(601,8154447287109476278470),(619,132504104697902),(624,66196547657538609962229900),(625,121510733349021),(629,123160135155868),(630,932353984919879819),(632,114363102224523),(633,38689205287875036433350678),(634,12987052816778052313120),(635,123709823811791),(636,34760011924705551143452694),(637,856689267197407851383156326406),(639,10551929466763308433433),(645,1085468127255666827),(646,508960090381549647),(649,74962330121229603585056975),(673,1414234198319259698),(674,1292566082363932698),(685,1085468127255675049),(686,297139463225581012236298698758),(695,65893320060424626897281056),(699,9150666051479267508390),(721,2596448044912654372142095438118944),(730,132506721984685),(731,1085495067505197165),(741,8486371572000851640494),(745,134704335896755),(756,106114617442461),(790,28455207006),(797,4464535439940503601184),(801,213856219643910),(802,8486466158039661658246),(803,216055242899462),(804,218254266155014),(805,213308745809960),(806,34456525915544702910005266),(807,222652312666118),(808,224851335921670),(809,224853617901608),(810,1508763056686546982),(811,3481969),(812,4722803383716721328160),(813,3547451),(814,38690090857707308990300210),(815,74962293182698311858643142),(817,136343804387383),(818,19646963250823611354791942),(819,132504104689824),(820,162181455118376),(821,3383583),(825,3514655),(826,3547423),(827,12953321521),(828,220455571390504),(829,9187564032779745624237),(830,28992077918),(831,106114953126063),(832,3186983),(835,3350823),(836,3186987),(837,17531121683048928624328710),(838,316932297315451575566866841614),(841,28411527860064937077555214),(843,3547439),(845,4169455099202062680104),(846,3186995),(849,3350835),(850,3187043),(851,3383607),(853,3449143),(854,3547447),(856,36270136028414079079350296),(859,3383611),(860,3416379),(861,3984938105674054058010),(863,1711434386572542012),(864,136355079839911),(867,3088705),(868,2892097),(869,3547457),(870,4722789852024635015190),(871,3099395317538511470598),(872,3187015),(873,218258695880776),(874,3285329),(875,222657614946376),(876,224306009833544),(877,1441187618846343216),(878,8265123232005697019962),(881,3383631),(883,4722789854223926706223),(884,3481935),(885,3514703),(888,1288077325875019802),(889,3187027),(892,3383639),(893,576949579437753854169768378502),(894,3449175),(895,3514711),(897,6368958884011645846577117779017768),(898,2842945),(899,2842911),(901,3514715),(903,29017651170518961222123548),(905,1288149344155074582),(909,4908912639373555927299068930474130),(910,68010231737543660301041803),(912,64685206127272410331078795),(915,512568232257422252904391508006),(917,3449191),(918,3481959),(921,33853797224878442478633000),(924,3416427),(925,3481963),(926,3210003717241516040217),(928,1035937327380496551),(929,25994783138088232987738118),(930,123159933321309),(931,103915594293390),(933,1835103),(934,3416435),(935,3449203),(936,1544798451580682290),(937,297140974715045566830726447156),(939,53332421574688),(941,132504104591520),(942,2596448045819348736855267885908000),(943,599232499111764944048062873734),(944,576509136654090295),(945,53332421509152),(947,8301791525877895561350),(948,1824024375511933004),(950,316946806196426614562297086022),(951,3383667),(952,576524531226361948),(953,28186771550),(954,123709018448075),(955,38689869442725882091987023),(956,38688983926947801589170246),(972,1116992773347090489),(976,117659959230487),(994,9150666047630171045977),(998,827006212637382408263510179854),(1006,127005875372078),(1044,21270102388878038273166474912651927584),(1048,1089998117846769830),(1049,131954280636463),(1050,113813011112078),(1051,968358042658816138),(1052,3383655),(1053,2629919),(1054,2941231),(1055,9150593984536695742522),(1056,9150621011629736509529),(1057,9150409289667000909857),(1058,1612425562709311558),(1059,9150666047626010296409),(1060,1288079525166710806),(1061,871584746666110533030445285408),(1062,3449209),(1063,1008908577555570715),(1064,3383599),(1065,12987084341976047943712),(1066,13872496542763753201752),(1067,1035947773545725979),(1068,83022926962826),(1069,1666466566462398514),(1070,1008927827197329617),(1071,27717009502),(1072,4722911482202540408888),(1073,1562799103845982278),(1074,9150670554527931392200),(1075,1085494515601866921),(1076,4722803383716452892704),(1077,4722884453457950457894),(1078,4464634545523806421080),(1079,1117024664621293736),(1080,9150666051479267770566),(1081,118211460325511),(1082,111610229284998),(1083,4464621029225822470182),(1084,14094090326),(1085,954876934080757899),(1086,11142297321521979711530),(1087,11806425149669892284448),(1088,28723642462),(1089,576512431497592846),(1090,28411527860067136100843534),(1091,869290946961080477),(1092,12282380311),(1093,1288079525166710798),(1094,1360119526280519694),(1095,15033958433),(1096,911162559004888571988586995760),(1097,1711429987318063164),(1098,113812808974422),(1099,8043712770668483002454),(1100,34456378341592113233592338),(1101,11437526296992653131814),(1102,9150670554527931400392),(1103,36574286196933771651694657),(1104,132506722082992),(1105,118211527385238),(1106,72846340956976084891861126),(1107,2629947),(1108,27506272503542194532073478),(1109,1044962122311065775),(1110,132504104468526),(1111,132506252337312),(1112,3514721),(1113,132504104542368),(1114,132506252288160),(1115,316945294448680621889538097184),(1116,36574249204342789171839005),(1117,707150362641645626),(1118,102814874558598),(1119,3383643),(1120,316941969902793790644325449754),(1121,1562782060006162458),(1122,2580767),(1123,3121499),(1124,3099395317540793450536),(1125,1013431426891784399),(1126,1040449725382910154),(1127,916148776167642038053662040128),(1128,8892371081157080899754),(1129,133605361377478),(1130,3481903),(1131,14362984543),(1132,2629943),(1133,2810143),(1134,2547999),(1135,4722789847075960176654),(1136,111834788989416825252872242),(1137,8597020504648110669993),(1138,1040432131183337622),(1139,9150593984536427307062),(1140,136905372336297),(1141,3416445),(1142,103915929870504),(1143,9150593972441799458873),(1144,213310893555784),(1145,842267148361449518),(1146,120410953146515),(1147,132504104698031),(1148,986402131471908998),(1149,3416411),(1150,16644571265),(1151,869293695874465952),(1152,16644833409),(1153,136351321169966),(1154,136904298733721),(1155,1085473624679514269),(1156,123708011520153),(1157,936862535235518598),(1158,103916131229862),(1159,96718788228419618752167965),(1160,15033663521),(1161,14631485535),(1162,1040432130981970062),(1163,1085489020191482032),(1164,8929260079443331440723),(1165,4722789856972772868128),(1166,423374102322216989),(1167,8929206021953145167936),(1168,864793938631483456),(1169,13208413754460270542886),(1170,136353267253343),(1171,968374535937294489),(1172,1008926173768187931),(1173,932347939015483531),(1174,118211795402899),(1175,9150670557827942449320),(1176,134702658117778),(1177,869295345141883022),(1178,1035930179346415643),(1179,131956429463761),(1180,1414162721741709338),(1181,981898531508961418),(1182,132506721845420),(1183,21269615559049534588798958551150428192),(1184,74962293214230106118422696),(1185,9150670554525783654568),(1186,986406530055766216),(1187,3039543),(1188,132506654875817),(1189,113812742193233),(1190,316949223642192432153233948704),(1191,1445688469694595098),(1192,17833685210871661313736710),(1193,1918659564040838266886),(1194,1918673076490464280582),(1195,7708108003858232458303296078577696),(1196,1360119526213337102),(1197,932341339932188806),(1198,113811198722191),(1199,100615380688935),(1200,74962293182680717524852908),(1201,936862532081139847),(1202,1666398390298755122),(1203,837765749099577482),(1204,103916399558813),(1205,1116998270905163831),(1206,1445688469694529562),(1207,1085473625552003228),(1208,1116994973847191595),(1209,132505379938511),(1210,968389379008577670),(1211,981870486714032187),(1212,13208332681418425950255),(1213,4169378524262824124442),(1214,1711431637323751453),(1215,96218408665131),(1216,1035925232752582790),(1217,96218677321870),(1218,11585073225236054728730),(1219,2194747647783684557672015710393754045453588396680025473048),(1220,1103514961828012178),(1221,1630366293939535914),(1222,423374103060561962),(1223,132506722107501),(1224,186372858675272),(1225,123709756661920),(1226,132506252443855),(1227,905332938320978086),(1228,131945757810735),(1229,131953072807985),(1230,208914793332796),(1231,12282150963),(1232,1040432130646196270),(1233,118211393167510),(1234,8302003220902328230038),(1235,202317723467824),(1236,1040449725315760270),(1237,968390482010407111),(1238,123709890977992),(1239,864776894657568827),(1240,1085485721589465289),(1241,1080969475833340072),(1242,9150670557827942711496),(1243,968389382498336903),(1244,995413728840712327),(1245,1035933475129811008),(1246,16711557289),(1247,233653469265962),(1248,1085491219147604166),(1249,1013431426354913487),(1250,14631419999),(1251,968374537145204871),(1252,136355885326525),(1253,132506252378321),(1254,15101173920),(1255,13208990287230585815078),(1256,8966153565948933161160),(1257,554653358406423106844067577888),(1258,792729753094414482),(1259,316932297315501116812438011930),(1260,968374535333232778),(1261,1288077324331466777),(1262,100617461899411),(1263,36573880323514957748928556),(1264,544998783139381304),(1265,4722803383716721393696),(1266,4722789871818260496410),(1267,576511335945879631),(1268,53332421525578),(1269,53330676514872),(1270,28411823044005510519111694),(1271,1441187618644819997),(1272,1080987619922960590),(1273,1080987620392739022),(1274,15906611372),(1275,199019188731978),(1276,1121528813870252208),(1277,106115489833113),(1278,7626978365443625745080110658355225),(1279,1558296054712623133),(1280,132506722214096),(1281,10551960980964577091606),(1282,1040449725517127830),(1283,1558298803491651610),(1284,936862535235518631),(1285,114363102093451),(1286,12618090910408166268998),(1287,3209985700644520198170),(1288,1085494518957400233),(1289,75264524651099022461124785),(1290,75264524637588223847489710),(1291,569510451233505392308630732864),(1292,27918336094),(1293,869297544702058646),(1294,4722803383716654284832),(1295,106115422724249),(1296,1855553423006335036),(1297,4722789853673566847002),(1298,14430126215),(1299,114363102478471),(1300,932356186828890247),(1301,123708011675801),(1302,1950088878576943126),(1303,1103513863054598318),(1304,1035946125889749192),(1305,8486466158589753508040),(1306,1035928531555958952),(1307,62128715857968),(1308,15906644173),(1309,13208413754460270772294),(1310,14161469587),(1311,16711999657),(1312,1044962122311065769),(1313,8560329705974331457736),(1314,136905574195431),(1315,936862535235461255),(1316,14020606479782770327612),(1317,118211594076231),(1318,1080992019110232231),(1319,1558296054712582203),(1320,12953452605),(1321,891425031574052344718489616454),(1322,1396163716999209010),(1323,544755279439118144216222564490),(1324,1080981022584717512),(1325,4722789854223926706202),(1326,1085473625149415592),(1327,1080987619453108384),(1328,98416425255046),(1329,127008023134415),(1330,12282380423),(1331,1657395039200673840),(1332,1117012562409168989),(1333,132504104632497),(1334,8486488679886492393677),(1335,10551947485560401297437),(1336,981899081869263046),(1337,224855966539786),(1338,15090724729618744590346),(1339,224854490456104),(1340,38689611147776452572176413),(1341,1121529914053157077),(1342,23287824478),(1343,190221619159069),(1344,4206317070394803175430),(1345,10469482555),(1346,282278439840067519419345092614),(1347,25390246441298028774383656),(1348,1121528813870358736),(1349,837765747488931879),(1350,576512431497625622),(1351,106114684551229),(1352,106113609998385),(1353,1089973376687399081),(1354,576504186167099414),(1355,1032480682670397408140445048914),(1356,492728548786953075409384194062),(1357,569518312424587249826945130696),(1358,114852675747837181495312435),(1359,12281339927),(1360,27506272508047443628711954),(1361,1666466560019808338),(1362,284752506234715910802440798214),(1363,33853797224871843798024232),(1364,7379454318343925956742),(1365,1080970025119318176),(1366,1085473625619144864),(1367,62129387061328),(1368,30830486416546749686562822),(1369,14429634643),(1370,13208386727914704134223),(1371,190221619183645),(1372,118210050842771),(1373,11806353092076122865689),(1374,1711438234930520156),(1375,14429085767),(1376,104580015920006067334496327),(1377,1089990971021230278),(1378,1085494518957547718),(1379,1085494518957662409),(1380,132506990485703),(1381,118210789040281),(1382,12322848430735546228806),(1383,1012735900909727103666564030482),(1384,106114617548957),(1385,130305953980587),(1386,1378133375638200343),(1387,1089998115900416169),(1388,916177787583101432530488442964),(1390,199018182058061),(1391,36271648864101102483046444),(1392,1711434386572714076),(1393,7933054815431893917832),(1394,30829305680793252013359110),(1395,127008761258150),(1396,127008022642823),(1397,15200693613226860347424),(1398,968358042658750598),(1399,118207768879242),(1400,1085491220020101280),(1401,11806461204855794393129),(1402,423374103060545568),(1403,132506990280785),(1404,21270102344309476111585258308117004320),(1405,940931148387079202435282509884),(1406,945838393240854617),(1407,12322934001327489499150),(1408,1089990971021205705),(1409,1089998118048161993),(1410,132506654998729),(1411,14429085719),(1412,1121528813467541680),(1414,13651113095329265180691),(1415,32644576221327636767703069),(1416,8560329705972183711912),(1417,127008023060630),(1418,1540294300318351379),(1419,127005875372207),(1420,1121523315976560841),(1421,73148498426729119549341864),(1422,134706416484531),(1423,16712081639),(1424,16712081609),(1425,616567288431679148076333121704),(1426,11806492703664504242208),(1427,1441187618846277664),(1428,162179173138438),(1429,59485386977857125768675234441385836614),(1430,17531343052985563827470346),(1431,4722888963654916227154),(1433,842273746773524627),(1434,1612416766616059942),(1435,134706416484541),(1436,10403111055),(1437,9187568551774012473544),(1438,842273747645841542),(1439,842273747646120104),(1440,1040434330542112918),(1441,16712097973),(1442,10551960978765352484889),(1443,106115557032093),(1444,106114147655833),(1445,13577884572537664102448),(1446,1044962122311327951),(1447,1612351895497400390),(1448,16711852213),(1449,134704336044232),(1450,9187564044322335940742),(1451,16712007797),(1452,1089990971021189321),(1453,554663029812948510225348640833),(1454,12455253470817080974152952005330473397099838563602178729492512),(1455,64383048328715367900954771),(1456,59485062437019035034756677438475403335),(1457,1842034374364004401),(1458,13208413748962376736809),(1459,1288077325875019790),(1460,34456489031063754745643026),(1461,120409073868934),(1462,13356379571894910009359),(1463,1612398074985767010),(1464,911199133549191299052908453996),(1465,8855486620551492485288),(1466,133605092679827),(1467,132506722107595),(1468,1121528812595175628),(1469,47524931426699291824819364668900057120),(1470,121510196502728),(1471,17531416866987303042629638),(1472,2877899250978160459782),(1473,26297014475871911690756106),(1474,1630356946144419851),(1475,1040455772629557383),(1476,1040449725315235974),(1477,1040449725315375251),(1478,100067437764751),(1479,12618090910408166268950),(1480,12987016787981905813536),(1481,111225898316026437949849648),(1482,106114751733806),(1483,168780672630856),(1484,968376736503906438),(1485,27808651491856697866321945),(1486,4722789854223926640666),(1487,134706416558269),(1488,1121529362954854560),(1489,517290344560671890502310452308502714417192),(1490,6937153602757642903437406078885910),(1491,131953543487662),(1492,105563586043937),(1493,118211392749703),(1494,4722776353871411855374),(1495,106113677893728),(1496,927847082864787489),(1497,1035933474257379361),(1498,224854087524358),(1499,1441218405574549536),(1500,14020966698481915174944),(1501,1747432393037717551),(1502,2398342468351354470426),(1503,222657211752454),(1504,123709890822301),(1505,123709018407069),(1506,96718788228419618550841369),(1507,1819489987075645487),(1508,819740898450972726),(1509,1085463729074946190),(1510,932356186829086859),(1511,8486322025257252274310),(1512,896312544523829383),(1513,1044962122311000233),(1514,106115020095645),(1515,8117409665079062012051),(1516,28723388481),(1517,1049465169229701254),(1518,1040428282691272873),(1519,106115557187752),(1520,9150670554526656102568),(1521,1288079523354746894),(1522,7674777890848391643270),(1523,15975704609030874193934),(1524,118210788909194),(1525,9150670557827942441133),(1526,69520097636387947350704262),(1527,130304208887976),(1528,1711438234930085933),(1529,18438037404183536125165574),(1530,66499000698578074529382538),(1531,127005875363990),(1532,69823804979453883109982342),(1533,6490970292367322183279180171976736),(1534,1040455773166624934),(1535,1666395641519857746),(1536,616567288431679163471442337991),(1537,8855446083207043825806),(1538,1878064824006098994),(1539,4722789847626051567654),(1540,11437499272096421175334),(1541,127008023109782),(1542,132504104689837),(1543,128107534688406),(1544,599232499111764944048062873743),(1545,127008760782983),(1546,856720401243575448699555807258),(1547,12482781245),(1548,132505044328590),(1549,1121528813870399654),(1551,9150670554525783621741),(1552,1414162722278776874),(1553,1013431426086076573),(1554,123708950970525),(1555,1049465171377447046),(1556,64985297404020866530631706),(1557,16711917781),(1558,1666395641519857714),(1559,1121528814205788361),(1560,13824811023),(1561,12322888959833724805134),(1562,1711431636585504828),(1563,1540279456911474743),(1564,927843788289327131),(1565,708174245916458613843268861984),(1566,1008908581582143515),(1567,100617059221639),(1568,927847080649941007),(1569,56826413423925238221193362),(1570,8892118868581959295122),(1571,8523413693231168536710),(1572,8486466149785069477952),(1573,127008760971335),(1574,995415378779332754),(1575,8043735295270132564114),(1576,102815948431406),(1577,64984485594158136400543770),(1578,74054823978158554413744268),(1579,1085495068646342832),(1580,1414163272303001629),(1581,172627285393437),(1582,4464639043075850993704),(1583,1504252308690165830),(1584,6937183316948720518830955654995990),(1585,968374537145409671),(1586,119857237205085),(1587,1089984367642452046),(1588,16241336437),(1589,1013429777154179228),(1590,56826413423925238221193367),(1591,1035927977571672118),(1592,106115422920864),(1593,842269348727054478),(1594,58337570675922776699854991),(1595,121507578749066),(1596,121510666248348),(1597,968389380820631698),(1598,1040455770549117063),(1599,127558852501670),(1600,96768768532615),(1601,1085466478122492072),(1602,132503232192687),(1603,9187568551774012211367),(1604,599232500292500697545736077446),(1605,13577348635934797389872),(1606,132506655137993),(1607,1121528813870096557),(1608,132506252443860),(1609,1558296054712623130),(1610,1103505617925578959),(1611,599232500292500700848365093064),(1612,1630362445313171503),(1613,1121523315976298665),(1614,15033958529),(1615,3579091724402445123609),(1616,9150422813659485626426),(1617,118208708296839),(1619,22655974081893355748247466739681106761973687042080),(1620,1612351895497400358),(1621,106114617516192),(1622,128106460790951),(1624,134702456807590),(1625,1121514517198987414),(1626,7932924208295196156042),(1627,13651108585133172252722),(1628,1049465171444646094),(1629,96768768655499),(1630,1089973376687440038),(1632,21270102388878038273166487557438300192),(1634,1085491219280551951),(1635,1089975025954881702),(1636,128104850071694),(1637,981898531710288010),(1638,869291496381325465),(1639,136903627784393),(1640,8855364996965891448886),(1641,837769596718465051),(1642,136902889504949),(1643,815239504021627016),(1644,927841582420713487),(1645,106115020071065),(1646,1067455378080784550),(1647,70428415458710739180142726),(1648,38689611147776452907720733),(1649,13208337187767973437478),(1650,132502963716201),(1651,132504104632480),(1652,599232499222458924238951006376),(1653,7600851288121161146502),(1654,8523413690482456576143),(1656,74962293209700666021634215),(1657,12282093703),(1658,199019188731946),(1659,69521130766643865874161798),(1660,96768432914478),(1661,792729752087707787),(1662,1080970024716599343),(1664,136904768463029),(1665,1121523862846480534),(1666,74962256293718160435380270),(1667,4169455110749015408692),(1669,1062225701984066208323351543830),(1671,1099002567986659442),(1673,1630356947285434410),(1674,927838292006977687),(1676,132504104591421),(1677,522467590057500701),(1679,8892344073854645821638),(1680,56826413405907541311045770),(1681,6936818040514165268627),(1683,118209782366361),(1684,16643956851),(1685,106115422871725),(1686,134706416476340),(1687,1090003059340124272),(1689,14630494237),(1690,7121294495598079500455),(1691,18438258805648117498970122),(1692,1116992770998689846),(1693,75264672265609850461593800),(1694,7626800101776549144912080545464376),(1695,72846267003352858871840936),(1696,842273747176317063),(1698,9187568551774012203175),(1700,16711819465),(1701,1103498469489172659),(1702,846779546565165203),(1704,118209782366355),(1705,127005875388591),(1706,544998783139414076),(1707,16712081577),(1708,2039925),(1709,1040437628540108969),(1710,8080516174183870578843),(1711,123708011577497),(1712,11437499272096421175318),(1713,1103514964042612871),(1715,8486430115490425069607),(1716,12482633771),(1717,126447528566823),(1718,126456051392551),(1719,100617462005907),(1720,119857236893723),(1721,86446239585475346231984142),(1722,75264524642109965081100456),(1723,1878034033922162735),(1724,1035947768780972122),(1725,1008926177123631179),(1726,3394610780563317194774),(1728,4464548966684519170080),(1729,14429773959),(1730,6862981525173181931655),(1731,837755298705260571),(1732,963872585039691799),(1733,1932094271880691726),(1734,1360119526280519718),(1735,86446239585475346231984150),(1736,28455084126),(1737,1396163716999208998),(1738,6125438744705404038538038238920710),(1739,96718788444595699669393440),(1740,1819518574713471015),(1741,1008919572671488015),(1742,2914801762269296590870),(1743,136355549028417),(1744,1630365194092240943),(1745,232760536037143348928926007322),(1747,297140974715081595626671513649),(1748,224306882388040),(1749,123626685157616383599058984),(1750,100616455266439),(1751,837770148085809267),(1752,222109000056931),(1753,6125540256393235927987932551790632),(1754,12080971821),(1755,10847144907794660253719),(1756,74962256293718159898493070),(1757,1842038771873669164),(1758,1288112512864354330),(1759,233653469462570),(1760,932341891634380939),(1761,824255500577259655),(1762,932345739992227975),(1763,12470512453119216607250),(1764,213858971246598),(1766,9187564043776405405867),(1767,616566985831239838194300747983),(1768,75264524615085621021106380),(1769,7708172342583914874185374192984090),(1770,96768768655375),(1771,8486515704233438339277),(1772,792729753094307879),(1773,981886983817609243),(1774,213858702778378),(1775,128104380047494),(1776,13872496542763753201720),(1777,891425031574052344718489354278),(1778,38689094481296608926752810),(1779,767614100285683728870908674075),(1780,16624648692778191305195530),(1781,2029376059480614297610),(1782,2176950012070290743302),(1784,123709286899872),(1786,222654258888719),(1787,1918673077040220094479),(1788,1085495068646301872),(1789,1842015682263474191),(1791,1558296054712623163),(1792,40213325365821280930932423028040269846),(1794,837766299459616934),(1796,936862535235256395),(1797,4722884453457950490666),(1798,1010267275345448851108805279782),(1799,7261399777570449922909246547361830),(1800,4169387534761419202592),(1801,10551947481162623344672),(1802,2398310943704054120463),(1804,12282282007),(1805,136349643120727),(1807,9150404801458388541468),(1808,13651135613328006242354),(1809,119853277708320),(1810,932341891634348167),(1811,96768164479022),(1812,12214525975),(1813,14630527069),(1814,96768433111086),(1815,108202661326189092844003375),(1816,14314966166514163875880),(1817,27203745788116975902408719),(1818,932341341542989959),(1819,1288129554824822810),(1820,1288129559388676128),(1821,1085473625619161256),(1823,576524531561906268),(1824,131955220553809),(1825,106114953125934),(1826,287236849089221406438027665422),(1827,1103503417291497651),(1828,136905439813821),(1829,131956428775520),(1830,4169387534761486311456),(1831,38689426680315922522431502),(1833,72543149811950203743993888),(1834,100063678832697),(1835,136351656190009),(1836,96723215973956399202271264),(1837,134702188167317),(1838,1080949679992610877),(1839,1080983767806246939),(1840,7896044216647773003834),(1841,409870998947733518),(1843,316941969976585272188394233888),(1844,4722789871266356789270),(1845,8043356928570674118678),(1846,15975704552955713871886),(1849,8043708243427744768027),(1851,3468397749161574129696),(1853,981902378725490711),(1854,27506161791550352840015878),(1855,1932094270068727822),(1856,38689205319406831163146266),(1858,40213568967672790863403695985217888288),(1859,3579087224651779645480),(1860,9039710828422380069000),(1861,12482994203),(1862,837769592356388891),(1863,136905372631244),(1864,136902151200928),(1865,36574175430877293685628960),(1866,2068966728099994729561739118305286),(1867,1121512867998654643),(1868,38689869402176441069002778),(1869,13825851407),(1870,100615582834826),(1871,108202698242195238399959087),(1872,113643491624268673533354039),(1873,131955220652110),(1874,9150512902143969075257),(1876,132506721951920),(1877,127008760193063),(1879,190221619183627),(1880,13208386727914703872047),(1881,14361747479),(1882,111829881506892948152139803),(1883,8117553796212875042955),(1884,10469777441),(1886,11585672273262237646895),(1887,5755960665082306428960),(1888,1080966172666880043),(1889,1085473625149374624),(1890,927843781712404495),(1891,16107184225),(1892,12483526683),(1893,510087516992149416944947429398),(1894,1040455771018895529),(1895,680113918785617946),(1896,7895909108658951888924),(1898,10201341985),(1900,117657945514073),(1902,16711590067),(1903,9150422813660022513722),(1906,65892213129662372327915552),(1907,1116978477548707933),(1908,1080949679992873053),(1909,72846488427326089379152024),(1910,58491062446391488167112047417361137696),(1911,1089975026156232870),(1912,114856808228357050339016764),(1916,1532018),(1918,10201260055),(1920,38689795628729638756933664),(1921,14630215707),(1923,8117436682278578372756),(1925,871584749101188854193794564128),(1926,14631256091),(1928,16712098003),(1930,136904701436071),(1931,1121529913381937335),(1932,1531994),(1933,10552519497141520171030),(1935,8117553796209653702795),(1936,1085491220087267537),(1939,10470228001),(1940,74962256293718160435437736),(1942,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521806,get4 s2521806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11dc4068cc11021 0x2be657c8c6695b7 0x180c31285490b6d 0x2c2e30d82888b6f) (w 0xfdc2a4898f0b01 0x21a43018523039a 0x1d643a78739119e 0x217c2ef87731432)) (q (w 0x1dfc3f987d90fee 0x263e1658e00919f 0x1e9c414c8290f55 0x2c4068898f0f36) (w 0x1f8c5ff87e6931f 0x2cc65fd862705fe 0x2b6c23e83ed131d 0x108c51e875f0162))) (q (q (w 0x220437f877f097e 0x21a41fb89e30982 0xb241bb893e931f 0x2ddc2a480b310ca) (w 0x21a41fb898f176e 0x217c3618109119e 0x38c585877f0512 0x3b7c4148840927f)) (q (w 0x1e2447a875f01a2 0x233c49f848f093e 0x42428280e30efe 0x12fa414cb0b0512) (w 0x180c211854916ee 0x1d6426083f7165e 0x217c4f188690a46 0x285a467c5df0fe6)))) (q (q (q (w 0x1e740688afd0846 0x233c247849f0f12 0x36aa467c7f70bbe 0xe042d98da90b0e) (w 0x278430182c90a92 0x1d641fb87650bbe 0xfb457c45b390be 0x16dc0f08cdd0d82)) (q (w 0xb244b085b90b76 0xbfc57a8333044a 0x1d9436185b30fce 0x1d6443483f713c6) (w 0x72c32945b390be 0xddc3f38da90b06 0x2194164861f0bbe 0x2ddc2a480b30c06))) (q (q (w 0xfdc5db85b30726 0x21a436187590e72 0x16ce42f8a1913c6 0x19141f8843912e5) (w 0x16cc467493f80d2 0x4241448b0b1052 0x2bd43c145b381c6 0x124027821f044a)) (q (w 0x2bf40688ede931f 0x2cc4313842305fe 0x285e5fd848f0f12 0xd8417f85790c49) (w 0x1b4429187e31002 0x217c3b28b2f11e2 0x307a2bcc8810dd6 0xbfc57a8625044a))))) (q (q (q (q (w 0x108c49f85790fce 0x130428384d3097e 0x125c5fd898f142e 0x1d94361850b0936) (w 0x2c3b9874f10be 0x16cc247878911ea 0xa245858829119e 0x1d7a2bcc0e30212)) (q (w 0x17f459745b3947a 0x21043d589870a46 0x220433985051dbe 0x17f624f87730e56) (w 0x15e2414cc490fd5 0xfb2144c2890c2e 0x3b3c240457992e6 0x1dfc4f1848f1d0a))) (q (q (w 0x233e079811118ca 0x24fe005810d1dc9 0x1fb44048b5d1021 0x2e6449f848f117a) (w 0xb5414480e3052a 0x261e5ad881a9023 0x233c22783bd0fde 0x38c40880090222)) (q (w 0x1e221dec2890a0a 0x20462478afd16f6 0x1fbc40b8cc11035 0x2dec2d948cf8eae) (w 0x233c24788110f12 0xef43bf88810ce6 0xe644ef43bd81c6 0x9dc301830f0852)))) (q (q (q (w 0x177c35f88c1095e 0x1fdc3f7817f0f66 0x23ac38a88bf0fe6 0x143c38c884d0e2e) (w 0x143c4588bd918ca 0x4442858c4518ca 0x3cc07180090096 0xc3e08483bd0512)) (q (w 0x1fbc40d88bb16b5 0x1c5e16a8505194e 0xc3e144830f127d 0x123c3f6891d0f6d) (w 0xaa445c879c9023 0x120406887a30f56 0x4444ea82251022 0x141407180090096))) (q (q (w 0xc3c24f83bd0512 0xaa44ba87168553 0xaa614480e3052a 0x261a187cc530fdd) (w 0xc3c632850518a6 0x113c005811118ca 0x3cc07182a90126 0x1eca154c61d0512)) (q (w 0x44c75f430f89aa 0x22642ef85b6877b 0x9e411281b303c6 0x296c48d8b9d0666) (w 0x1d9418783f705fe 0x278c43486c30eb2 0x43c282885f13a6 0xa541de800b00ea)))))) (q (q (q (q (q (w 0x249a1decb6b01e6 0x2bf421185fd02e2 0x123c3c480f31d9e 0x2c08980e30a0a) (w 0xef4247878911ea 0x42407182a916d6 0x11432242a98512 0x186415443bd809a)) (q (w 0x1e242478a1c893f 0x131c61445b78f16 0x3cc33e867516f6 0x127c3c585b70512) (w 0xa2615486171c46 0xa220b1c1630ef5 0xaa63ca82899086 0xb8224fc42f1549))) (q (q (w 0x1e222dbc6bd133e 0x18ac4eb45018a02 0x137c0b4851a8bfb 0x1eae06a8baa8e2f) (w 0x1ac4b348118a02 0x200245cc19d1087 0x140c3c348bb8a06 0x200a408c8111183)) (q (w 0x14a42a348cf8a06 0x17f617f85fc924f 0x2a27ec4fd0f15 0x31e4526493f9022) (w 0x25d60b486130556 0xfca4c3c61709f9 0x17bc307498f8092 0x274e21d8480933f)))) (q (q (q (w 0x2afc5ff49d78242 0x1d9441c876f1476 0x201250bcae10a46 0x108c5ff45038a06) (w 0x28f621c8a30943b 0x60465d4a4d9676 0x285e2ef8a16954b 0x1dfa50eca1d08fd)) (q (w 0x1f9c3e0865b1272 0x60429187490446 0x162443b876d0b4a 0x21de30d854b0c56) (w 0x79c2c684a10599 0x1894301860504f2 0x23ac3ac8c5b05c6 0x1cbc39488390cb6))) (q (q (w 0xb36183862b0a5a 0x19e43b786f515b1 0x1aec12887650396 0x148c315865d0c4a) (w 0x2b643b782848943 0x1bcc16282510136 0x163c2c688f11192 0xb342a985510942)) (q (w 0x20b43f283070a46 0x21dc3df87a91a5e 0x3cc49f81130096 0xd3c1f283e9097e) (w 0x10e4240847f01a2 0x186c252898708a2 0xfdc28088f508da 0x145c090874b0a2e))))) (q (q (q (q (w 0x26ac23f409b8e96 0x1d2c26e84db096a 0xa1404d8794850b 0x287204dc78f0a02) (w 0x1db439f834f0ede 0x130428b83f70b4a 0x148c2ef8a170b12 0x233c28189250a96)) (q (w 0x18ac280809b1176 0x11c204dc9870e96 0x48430782858be6 0x186c4c3874b0a2e) (w 0x337c30942c58136 0x11fa166c74b0242 0x12d425b82cd1802 0x20443a582c509b6))) (q (q (w 0x32e2162c09b130e 0x35243098517096a 0x26c16288d7149a 0x266a04dc9870e96) (w 0x13f2162c225043e 0x352420d409b8136 0x7e46138d1e859b 0x104c408891314da)) (q (w 0x22720fcc09b0e96 0x197c1b189b5079e 0x12dc4d8834c879f 0x1d2c4ca84dd09b6) (w 0x13ba250c1f90136 0x28042b58bc31856 0x140e3a58413132a 0x183c50985cf1639)))) (q (q (q (w 0x16e40178ae302da 0x2f0c281834b1472 0xf3c500856d0ad6 0x128440881f90826) (w 0x1d2c04d8995115e 0x51a1e7c8d703f3 0x1f6c61c8939118a 0x145c3a541478f6a)) (q (w 0x12d465c8a008943 0x7e404d89c50942 0x28f44e544a1879e 0x105c1e781f9138a) (w 0x26e3a5809b0942 0x7e61f980491711 0x26c40888cd06d2 0x4821e7c8c10a02))) (q (q (w 0x1d2c53184a18872 0x13f4460809b079e 0x259c02584be8137 0x26e04d8500879f) (w 0x12d6004808b17e9 0x26c2fe82550f01 0x148c39345038f26 0x1f9c3f187e50316)) (q (w 0x1e1441985030f8e 0x2fb463d877f02d6 0xf9425f80f30116 0x298c240847f07d2) (w 0x26c0908439144a 0x230428b89950c36 0x14043a5851902a2 0x26e27e861709fa))))))) (q (q (q (q (q (q (w 0x23041a683630965 0x1d2c04d84dd09b6 0x2304465874a87cb 0x13f428083e50136) (w 0xf9669d860e8137 0x1e7a259c9ad0a2d 0x57c3be44dd892a 0x13f673982e282bf)) (q (w 0x183a280c30d1339 0x14043f24503966e 0x6e447445018f62 0x154e6ba855f0a7e) (w 0x176a2feca7b13a1 0x2f3a315c46108ce 0xebc1fa465d83b2 0x1c9e1c2847e8d77))) (q (q (w 0x368a394c903066d 0x1e0c1cd81cd05fe 0x87c3bf87870f16 0x1dea397c09b044a) (w 0x26c42f415f82be 0x1f6c4318c928e97 0x25ac3e4476d8fbe 0x1ebc4bd87d48edf)) (q (w 0x182c2e6847e8f7f 0x25b21c5c38b070a 0x1441128729038e 0x28e41e883c30b72) (w 0xf4617f851502a2 0x92c112894f0e51 0x14d4360862b1976 0xf44277846108fe)))) (q (q (q (w 0x31e41008cc90aea 0xbfc28a8a0102a2 0x3f453e8c9287a3 0x1fbc3d987eb0c5e) (w 0x173604d87f90fb2 0xcca394c1f70491 0x12b452447e78c6a 0x26c47588fb1023)) (q (w 0x20e66568be8905b 0x151c42fca391369 0x11fc23085d509de 0x73444245d598f2) (w 0x1dfc0a88c311ae2 0x16e43c182250136 0x14d431584ef1472 0x31e40148a6106e6))) (q (q (w 0x145450088390baa 0x2ba400545358c32 0x11842778a39136a 0x218e63c8481088a) (w 0xa429a806f12cd 0x20e430c85d510c6 0x28c229ac5151402 0x14d42eaca891e22)) (q (w 0x1df229ac51518f2 0x363c6b8866d0132 0x87c04d81511206 0x27242fc817d03be) (w 0x2c453085db0c56 0xdcc222853b0902 0x259c5f48d830016 0x186463c84c10402))))) (q (q (q (q (w 0x1e54317856e8133 0x18640a880990efe 0x18c453e40998136 0x1f6c3d887e514fe) (w 0x19e2222c09b0fbe 0x2ee40f186f50366 0x189c22b8435164e 0xb8c2b7c0830666)) (q (w 0x23ac41686c305c2 0x35cc336866b0d72 0x16f417f8d9f1ae2 0x176e04d8619088a) (w 0x218e01280210909 0x111404c887780de 0x338204cc5350c32 0x1fbc3f585890c62))) (q (q (w 0x111604d87f50f66 0xc1c3da8c930f71 0x19b435c88fb05c6 0x221604d8d711b1e) (w 0x18644b388390c25 0x221414e82e49073 0x1ae446a81cd0422 0x1efc6b9866d0ce2)) (q (w 0x35c441c877f1862 0xb823dfc09b02a2 0x18d4171882d0ade 0x1b0c47586b905fe) (w 0x35cc2b7c66d0cd6 0x1efa41cc09b1ae2 0x14d404c878310ee 0x1cba04cc6190982)))) (q (q (q (w 0x1b0c1718b27038e 0x14d6336866b0d72 0x30c43bf8e5707a1 0x47c26085351ae6) (w 0x54417f8d710c32 0x1c74277411f8136 0x9040ed43d1838e 0x28e438e85b903de)) (q (w 0x5ac63d846109de 0x17320f7c0090a2a 0x186426081ef023e 0x23ac3618956823f) (w 0x18d46b9866d0cd6 0x32ea0f7c09b05fe 0x1c42428241195a 0x24002816b01ae))) (q (q (w 0x1cbc0f785cc8e5f 0x1864260811f00b6 0x47e28a8a0102a2 0x1fa453f862f14f9) (w 0x47c3ef87db0f62 0x186428a8c790baa 0x396208fc09b0132 0x1204211882d0d8a)) (q (w 0x35c429a8d8f0162 0x54404d8d9f05fe 0x12b44bb41ef8c32 0x1cbe04d88fb105a) (w 0x1adc38587651021 0x1ade04d82e30d7a 0x13bc38e81c71506 0x5ac63d842308c2)))))) (q (q (q (q (q (w 0x186426081ef0b9a 0x31ea0f7cd710012 0x19b40b5872f0846 0x16c2ed8d730b9a) (w 0x13042368d7103de 0x26c00481510c32 0x32b44bf86b683df 0x2c424084850846)) (q (w 0x14d46188d8f0efe 0x14d604d82ff1ae2 0x108c23083d10d6d 0x20e429a861287a3) (w 0x5442de84c108da 0x31ea29ac1ef0c32 0x176e004816b1e22 0x111441c805b0a69))) (q (q (w 0x16f4260846d0bb6 0x47c3c181ef02a2 0xac204cc6190132 0x120424285d90d82) (w 0x2c2ec89c6823f 0x7be5ba89d90902 0x5b229ac1cd0efd 0x14d4285857511a2)) (q (w 0x2c40688885038e 0x14d60a881ef023e 0x14d42ecc5150ba9 0x26428a8c791402) (w 0x18c441745358982 0xf4424045db8c5e 0x16c2b78d8f0162 0x130423682ff1072)))) (q (q (q (w 0x26c6b886190b7a 0x26c2ed80e287a3 0x183c2e789748adf 0xf44222856f1e2e) (w 0x26429a815103de 0x26c6de811e83df 0x14540a88a010bb2 0x188c6ac856e823f)) (q (w 0x14042c486310fb2 0x19d43b2811f0fca 0x3ec4ff870d117e 0x7bc3ef87db0f62) (w 0x31e430c84c10132 0x47e0e688848133 0x1bc4b3853b0c55 0x3c20f7c61914c2))) (q (q (w 0x8945ee83d1825a 0x14ec65d4445964e 0x173413782410c56 0x19ac0e386c3088a) (w 0x2463d8d8f110a 0x130408f877f03de 0x28c44e689b908d2 0x17f430c84810162)) (q (w 0x31ac230847f18f2 0x1df20f7c09b0132 0x24243b3444582aa 0x7bc79384450b9a) (w 0x26e423486190982 0x31ac63c85fd139a 0x18c440141ef8132 0x27340f7841a8a03))))) (q (q (q (q (w 0x7be04c8c790a3a 0x1f7c3d880fb0ed9 0x1fbc62f87ea8a6b 0x1b0c1128241164e) (w 0x71c0cf821d0dd2 0x22143bf86710cd6 0xfdc29a811f1b1e 0x106c793809b0c32)) (q (w 0x2c429a81ef01a2 0x28c423f8481069e 0x273463583f708c2 0x130463c80990a3a) (w 0x26c73540998c32 0x26c08384ac823f 0x2c447e811e83df 0x28045e08c0f0ad6))) (q (q (w 0x14740a8851502d2 0x267208fc4e51396 0x1d943c8878505fe 0x120421181ef117e) (w 0x1e1c3c58d7d0162 0x47c260815102d2 0x29f40f744e58132 0x11fc2ed84230f16)) (q (w 0x26c20d83850716 0x139c26084e50a3a 0x18643c18099023e 0x47e20c885c8133) (w 0x1b8c45f8ac118bd 0x314a1c5c09b0736 0x13963c5809b020e 0x1392273c56b0ba9)))) (q (q (q (w 0x32740a884e58982 0x35ec5cd45158132 0x220229ac7d10f4a 0x212c458853b8136) (w 0x14d63c5809b0a6a 0x14d2273c4e71401 0x594273890101c6 0x13ac26081510a2a)) (q (w 0x139e04d8099023e 0x2644478c9d09c9 0x14565ea8a6a89cb 0x16e2243ced5090d) (w 0x139448389f50a2a 0x26408f84eb09ce 0x139e5d887fe823f 0x394a275c15d0fdd))) (q (q (w 0x130404d878d0c66 0x16a4548899c8a2b 0x14d62c4873f0eca 0x5443c884010716) (w 0x1e1c3c6878b0c66 0x47c27284c10a2a 0x26630c87830132 0x29f208fc09b15e9)) (q (w 0x5543dc438b8136 0x1ecc0a9879c89cb 0x3f41838da282a7 0x278a28ac39b0136) (w 0x37fc40c45cd8136 0x176611d877e8bab 0x13a61a3834909d1 0x25320b1c1630f19)))))))) (q (q (q (q (q (q (q (w 0x62c46f45db8136 0x13ac40a45fd8136 0x18ae1e4891689d7 0x19c608388c303dd) (w 0xd0235bc6330f19 0x61c15146e3844a 0x231c649470d857a 0x5a428e472f933a)) (q (w 0x1efe05b87ae8edb 0x1dfa408c9bd0685 0x1624410482d98c6 0x1ff420088189073) (w 0x336c44388fe9097 0x27da43bc16510bb 0x5543dd48818736 0x3a2442cba90fe2))) (q (q (w 0x1e1204ec09d0196 0x8bc19840e982c6 0xb9646282e482c7 0x246a45dc799066d) (w 0x1efc3cb48bf8136 0x230618687c28f7f 0x5b20a9c15f02a5 0x18d43c2415f9a4e)) (q (w 0x231655b87b49187 0x231e04d84ab0736 0x219a467c6310f21 0x108c525486782f2) (w 0x12142118a9891a3 0x151a46bc09b0902 0xf8a46fc36f0342 0x1dea47ec09b0736)))) (q (q (q (w 0x11845184903816e 0x245e3198e4a9227 0x19423b9c09b0ee5 0x11143c2491b817a) (w 0x24e60ae8824924b 0x325a49fc09b13c9 0x244e04c8a311226 0x37624a6cc67100d)) (q (w 0x534151822500b6 0x1b2c33a86ad066e 0x26c3ae494f8136 0x255e65a82b08ebb) (w 0x5320a4c09b0291 0x26c23a414d8136 0x143e04d850e88eb 0x53a0a5c09b0295))) (q (q (w 0x26c257414f8136 0x12b604d84ac895f 0x1442255c09b0955 0x26c23c45118136) (w 0x11ee04d847a88f3 0x12c223bc09b08ed 0x26c1ef44b18136 0xf8604d83e087bf)) (q (w 0xf8a1eec09b07b9 0x26c44143e38136 0x1a4e04d86929107 0x27b248ec09b1239) (w 0x26c4f0496b8136 0x25d604d8a0292db 0x2182366c09b0d99 0x26c44f48618136))))) (q (q (q (q (w 0x19f604d867c913f 0x18b24bbc09b1431 0x26c1b0462d8136 0x25fe04d8ace86c3) (w 0x2a324c3c09b1445 0x26c53c49ab8136 0x26e604d8acc936b 0xd7a4e2c09b161d)) (q (w 0x26c434435f8136 0x263604d898c90d3 0x2aba0b0c09b02c1 0x26c43549c78136) (w 0x272604d8b2e90d7 0x19624ecc09b193d 0x26c43646598136 0x278604d8b4490db))) (q (q (w 0x1dc23e6c09b0f99 0x26c6b947718136 0x279604d8d5493c7 0x18ea4f6c09b14b5) (w 0x26c6c0463b8136 0x280e04d8d9093ff 0x1b9a509c09b1ba5 0x26c51b46e78136)) (q (w 0x286604d8e10942f 0x382a50ec09b1bc9 0x26c6034a238136 0x28de04d8e66944b) (w 0x3a0251cc09b1c9d 0x26c5ce4a4b8136 0x296e04d8eec949b 0x3a4a530c09b1ced)))) (q (q (q (w 0x26c7264a6b8136 0x29e604d8e9894db 0x56a048c09b0121 0x26c71f415b8136) (w 0x29f604d8ba494f7 0x3c6a541c09b1b1d 0x26c7854a898136 0x2ce04d80b2951b)) (q (w 0x2a5a548c09b1d95 0x26c0714a978136 0xa2604d828881c7 0x318254cc09b1829) (w 0x26c0844aaf8136 0x2afe04d8f008213 0x39a22d1c09b0b45 0x26c1544ac18136))) (q (q (w 0xaa673f853a8137 0x2a6a566c38b14fd 0x104c2dc8a33078a 0x2b3e4d689129537) (w 0x2b660b58ba10a31 0x53256dc6ff08f1 0x9043bf4ae98cea 0x16c1f98c3095eb)) (q (w 0x3de01580f695f3 0x2bf63c9899f1921 0x1f8a585c8db08f5 0x5fa587c7bd060e) (w 0x2c763c98b431aae 0x18ac1a1816909dd 0x183c2f78b1d0486 0x26b43c98afd1186)))))) (q (q (q (q (q (w 0x28d257ecb2115fa 0x1a4a58ecd3f19d2 0x73439e46939ace 0x8c0d4473d8fc6) (w 0x2cc62d88612965f 0x2cc4259cb210965 0x30cc57486ec9663 0x1ef4587873c95d3)) (q (w 0x1e840a38ae90f4e 0xfdc6188a3d0f12 0x265428b815102d2 0x2c244d685191922) (w 0x2b6430d85531662 0x1dfc57e85bd0a52 0x28d41458b1a828f 0x186c0a38b1f0c1e))) (q (q (w 0x51e57e85bd1aae 0x2c2439ec9ad1329 0x1bc0228f1e95d3 0x32f43a38463033a) (w 0x882598c33d0c1e 0x2cde0d48cbb00de 0x12fc5a2c4630c1d 0x2cdc002811b075a)) (q (w 0xd2c5a8817f1662 0x26b428c8c9102d2 0x2bf42de8d570c36 0x51c1208ae91612) (w 0x120425a8c7a8237 0x290c4d68c570872 0x157c29f819f1142 0x9045848ae90236)))) (q (q (q (w 0x16f456c8529028e 0x75430e411b95fa 0x51c71d8d84828f 0x2c7c0d48023043e) (w 0x38ec0ef43ad91d2 0xeb465d821d028e 0x23ec256414791d2 0x117c10f43ad8cda)) (q (w 0x16f40a3445f843a 0x23120a3c11b15fa 0x12d63fd87fd0856 0x228640b8c331011) (w 0x205c4048e9f0f9d 0x10ac53f87b695b3 0x392428b48c7918e 0x2cc633a814a95d3))) (q (q (w 0x2bf42de811b0c39 0x5244248d86966f 0x2df447b8be496b7 0x140c00380091226) (w 0x118c22689cb1922 0x2c84309860f0abe 0x324431584ee8a07 0x244e2948d748c57)) (q (w 0x26541208c2b0c55 0x348c63d462b8236 0x140c6068ae90902 0x5a4209862b02d6) (w 0x46c57e85bd166e 0x18ac2818a308c57 0x16f4590811b163e 0x38ec50a450395fa))))) (q (q (q (q (w 0x2cdc6ab8503163e 0xc4447b8d228a07 0xaac6a080d902fe 0x30346ab8b3f055a) (w 0x1cac4638ad88c57 0x534336866f11f6 0x242c2608c310d26 0x15242d8877f0a2e)) (q (w 0x244c590861306ea 0x1e8408d816902a2 0x355c281816b0c56 0xcf41128afd0b7a) (w 0x4746904693966e 0x46c0b48693000a 0x5fa08dcb37181a 0x2cdc606811b1dba))) (q (q (w 0x2cdc6ab8bdf1aae 0x46c12081468237 0x5ac59b85030c56 0x126424e86d88237) (w 0x365c11287dc828f 0x32c43074499866a 0x140e1318d50893b 0x16a2349c0d31259)) (q (w 0x1c5439f8511077e 0x15ac5a948c78806 0xf82489c6130c1e 0x17cc0bf492d80ca) (w 0xfe4262851095b3 0x2d4e607857295d3 0x3625aec0f90295 0x1b3a5bdc0050012)))) (q (q (q (w 0x82a5ccc4550102 0x6bc5f94b9b835e 0x83403c803b002a 0x1a5c0a6814b041e) (w 0x28125cec27f0cea 0x2e6c6d94a058886 0xcdc5ce8334974b 0x19d433e4b9d8d96)) (q (w 0x184c0714ba9829e 0x1b2c3b28afa9763 0x18d417f867d0e96 0x2f56475897695f7) (w 0x13625f2c00919f5 0x7344c34bed8e22 0x19bc3558d9297e7 0x2fee5c787ee97eb))) (q (q (w 0x1fe24adce3512b5 0x1640284bff8512 0x67459e405987e2 0x151a600c2af055a) (w 0x10ac49f4c07833e 0x305638389e0981f 0x2832507c255141d 0x10ac2584c1d8dfe)) (q (w 0x30a611f877e983f 0x2d3a383c7070961 0x1a467b4c458e5a 0x31260ed81df000a) (w 0x29ba629c2550fc9 0x1dfa62bc0fb0e0e 0x88c3bf4c5b93aa 0x236e46d847698c3))))))) (q (q (q (q (q (q (w 0xb8a631c70b1925 0x1dba0f6c1ed03ce 0x32e4305476f8f32 0x1dfa3ccca450c17) (w 0x325c2234c79990a 0x2bae3a58aea98f7 0x325e29182550fa5 0x22343f18a390f8d)) (q (w 0x327e21584ac993b 0x1e0a652c05b1105 0x10ac23d4ca79ae2 0x196449489aa995f) (w 0x2a0c5ad87de9253 0xccc3a586c29507 0x1aee00286ba96b7 0x364a658cb550056))) (q (q (w 0xe1429e48d991b2 0x195c3164cb59486 0x330675287ea997f 0x330e24a80b908ed) (w 0x18b457586571121 0x337e37f847a9123 0xf7a670c22f15d5 0x30144bb4ce98736)) (q (w 0x12c47578e7c980b 0xd4447d84cd0996 0x1de44bb89e706ae 0x6546754cef8736) (w 0x10ac6774ceb9266 0x53c1ed847a99df 0x3ec4f04cf78962 0x26fe4df862c93c3)))) (q (q (q (w 0x22d467dcbc10a31 0x3426263850e99ff 0x18b2686c5630b75 0x1d2c5104d118e76) (w 0x872510c5890c62 0x9c2597c21f165e 0x9ec3264d17812a 0x347e20088529a3b)) (q (w 0x26ca690c1a11c69 0xfa42a049b382f6 0x88a2a0c2210b76 0x6d4553495b92b6) (w 0x348e0b38cfe954f 0xfca692c6eb0a75 0xe6c4df4b8d971a 0x247e48f8a98937f))) (q (q (w 0x10ac54cc39b0961 0x34ee3e787cb1a63 0xfb25eacbd50c51 0x23543164d3f8786) (w 0x351e6b482109a87 0x1fca1d1c3b30745 0x38d43bf4d4f9476 0x3c0e589529aab)) (q (w 0x26ac0a582e3006e 0x25dc35c853b0ce6 0x122424686d89acb 0x1b0c3ac89fc9ae7) (w 0xffc1fd86d893fb 0x18cc26a865887f7 0x2b6e56d853a9aeb 0xbfc5ea4d7f86aa))))) (q (q (q (q (w 0x36062ef877097ab 0x243a567cacf0a2d 0x92465d490f82aa 0x36160fa82489b07) (w 0x25da6c3c28f0c1d 0x55448e4d8f9186 0x139627287ee9b23 0x11e2688cd110b09)) (q (w 0x1f626cfca0d1cf6 0x83a6d1c7e90576 0x28aa6a1c1811a86 0x1f926d2c17f0622) (w 0x19f26d5c819020e 0x2cbc3bf4a2d945a 0x36f612a89869b67 0x2f726e5c22f0415))) (q (q (w 0x114c21b4dd3847e 0x17b221bc47908f6 0xbfc5ea862508ba 0x52a2f6c74b0eca) (w 0xacc15b82fb1bda 0x2bac45f86750182 0xc9c461867d1106 0xb8417c864a9bb3)) (q (w 0x38c26f2c1451bba 0x37944d586cd1b92 0x230c33e865b12a2 0x17c0318de5864e) (w 0x376417d82b71bdf 0x1d2c3618335066e 0xcca6ecc3271186 0x6b40d9829f05ae)))) (q (q (q (w 0xe4216bc3271186 0x1941f143338ad2 0x3145858b668ad3 0x37ce174833c9617) (w 0x202a6fec6130382 0x20543dd88231c8a 0x28ac48b877f0122 0x11ac5318f0701b2)) (q (w 0x352c6968b230c36 0x1c40a880451c8e 0xc4c6068aab00da 0x17746fe817f1a56) (w 0x9a4135824b0c1e 0x208e010805b04c2 0x230c02d80b11105 0x1e32591c823111e))) (q (q (w 0xd2474b4dfd9c82 0x8726ffc6130ae6 0x320e130855b1906 0x183c72389f31a95) (w 0x2c8c15381d91906 0x100450b49f380d2 0x380617782229647 0x220a3a8c75108ed)) (q (w 0x230c54a4e039862 0x200465b87fa9c0f 0x207a402c7fd100a 0x3cc4d54e0b8a46) (w 0x385e11789a69c23 0x201270ec6511ae5 0x381c3b9874f1276 0x381e46185290a8e)))))) (q (q (q (q (q (w 0x33cc15380b10496 0x9ac30d802901aa 0x38c659e80cd090e 0xa9c7188e010efd) (w 0xcf2718cb3d19e6 0xb9e33f821b05ce 0x1dfc3c68ec70121 0xb9c06680d50c56)) (q (w 0xa9c59e8cf31c62 0x249c6ff4e3184c2 0x9ac3158df3137a 0xa406a80cd054e) (w 0xd54657462b967a 0x14741e68056924f 0x5e40a88153015a 0x331c3bf8dff1c0e))) (q (q (w 0x186c700854705e2 0x2c413082690496 0x3540668cf3054e 0x2cf43158e310052) (w 0x1fb2056c26b0a52 0x33ec0a943cd97f6 0x38043bf8e0702a2 0x92c309856b0c36)) (q (w 0x33cc15380b104d6 0x18ac01480d5019a 0x2b671880ad167a 0x380a315c1d91905) (w 0xf440a94bfb8162 0x36443be43d182a2 0x206a657c2250f0a 0x30b43e0481b985a)))) (q (q (q (w 0x205a3e0c81b01f6 0x1d343e087bd01f6 0xf444618d8f1356 0x183c2ee8e5b195e) (w 0x15b400280b10496 0x9ac58f8a150c26 0x186c15380ad0c56 0x391c62a8d4a87a3)) (q (w 0x331c1e880530c1e 0x184c2b6817f05e2 0xa9c056826104d6 0xf46461853a80a7) (w 0x171e2e3842b1035 0x37fa315c4630899 0x27cc48a821b0382 0x76402982a70c26))) (q (q (w 0x206e3bf87c1815a 0x4ec02a82cd0a3d 0x183a02ac1111782 0x70c02a81531d12) (w 0x147a02ac1510ae2 0x183c6a58e4714b2 0x184c02a8dff0aca 0x54419f8053015a)) (q (w 0x1560a8833f111e 0x245c02a8bfb1035 0x397419a405580a6 0xb3428b45718fea) (w 0x352c1a58e4700a6 0x183a02ac0550c1e 0xba402a42cd8c56 0x20e43a2877080ab))))) (q (q (q (q (w 0x183c30d80910bba 0x27ec48289170efe 0x7046ff883101b2 0x9ac30982e9067a) (w 0xb9c02a8053000a 0x98415380ad1046 0x299c3c8405584d2 0x230c3a5873f1066)) (q (w 0x1543bf86130a92 0x19f2029c0530f82 0x2d046a240559662 0x9ac0bf8d57055e) (w 0x1d72056c05304c2 0x362c29d426b8c72 0x1d762638a3685cf 0x11e23e0c38115bd))) (q (q (w 0x1864633481b8176 0x27ce00283bc9047 0xef602589150779 0x2ec459d8b590df5) (w 0x38c013819f042e 0x29660cf877e942b 0x183c5fb85cf1a89 0x173e07182af055a)) (q (w 0xbdc30785dd1441 0x200c0718239067a 0x1ffc7208a1694cf 0x1f6c4ba87b502d2) (w 0x14ec33981511006 0xa3c19e833f044a 0x38c0ca860f02fe 0x2cc653385cf0162)))) (q (q (q (w 0x2d06071849d0cfd 0x390403b86170ff9 0x1f6c19181690ffe 0xcf44868eef02a2) (w 0x299c5988b410686 0x3812486c5cf0162 0x2cc60bf8a67832a 0x2d0c5988ca50e8d)) (q (w 0xcf41a181510162 0xa3c2384b4181c6 0x2c5c19e8b410c1e 0x1bec5d84b4181c6) (w 0x285447c8b7297f7 0x17cc5fd8d511762 0x183c109821708e2 0x38c01382a7033e))) (q (q (w 0x127465e48f9847a 0x19fa47cc0e311f2 0x2d0447c860f0be2 0x173e07185cf121a) (w 0xf061fa83c107e5 0x30ea2f8c60f01c5 0x14ec39f86730b56 0x5a44828a630e96)) (q (w 0xfdc1a6842108c6 0x159429c83f30782 0x5442f88bb10a92 0x6e40bf81f5067e) (w 0xa9c0718225048e 0x19cc76481488843 0xd0c0a888f98a76 0x5fc486c33d063a))))))))) (q (q (q (q (q (q (q (q (w 0x285621080b10336 0x2d060bc8baf0645 0xd0c19e8a15146a 0xa9c3bf80910842) (w 0x108451785f08843 0x28d45a083428843 0x1dfc04885cb1302 0x298a2f8c2a7004e)) (q (w 0x183c5bd88cd192a 0x1b4024878d120a 0xa3c2f8406d804e 0x24403685cb0c1e) (w 0x38c21082a70efe 0x1086498860e80db 0x5222f8c08d01c6 0x1e0c76481cd05ca))) (q (q (w 0x5a40a8824b0162 0x26063a2899c85cb 0xaac04882e50f19 0x2aaa036c77f00da) (w 0x1b6071806d1022 0x25ec26786170f15 0x1e0c76487910efa 0x36346bb868e85cb)) (q (w 0xb960b482e492f7 0xb941a181b911d9 0x23b665980e285cb 0x1e0c3be830712f5) (w 0xcf419f822502d2 0x7347648a4c92f7 0x7d418e890d1b12 0xb946a2819b02fe)))) (q (q (q (w 0x1dfc4bd82f7050e 0xab412582af0302 0x1b447680e3120a 0x1e1c3bf80910f1a) (w 0x1ada036c8cf0b9e 0x1e520cdc06d166e 0x66e0cd82e58c5e 0x66c15585f1055d)) (q (w 0x29142d8871a8337 0x98c132828b1a06 0x2ddc1f84263854e 0x91e58f82468b9f) (w 0x291451a426384c6 0x98c19e8287051e 0x185c2068cb084c7 0x2d5458e85b919e6))) (q (q (w 0x5fc2da8c8f03fa 0x98e1318a5d067a 0x19cc2f8cb5d0ef9 0x173a34ac20f0d2a) (w 0x1b043c1869500b6 0x22bc0a881691412 0x104c0c0877f044a 0x1a5613180e31202)) (q (w 0x1a546fc86c11411 0x98c07189010826 0x291a0cdc06d0336 0x1e22131c1a70e82) (w 0x240407146959c36 0x22cc0b488e90d83 0x1b40cd896f048a 0x2a7c4f6419b8f0e))))) (q (q (q (q (w 0x361c47b471b9356 0x17bc4b947418d82 0x22c07648b38c3a 0x2e7c25f846b13aa) (w 0x22cc30b8d2d0bee 0x3bac09683e70c1e 0x1d1c0fe806b0b72 0x1d040bf8ad103e2)) (q (w 0x9041a188f70d82 0x5ec0bc8b308117 0x299a045c2410116 0x183c4a1412d8482) (w 0x7f4096817f051e 0x2c5c04584130b72 0x66c120878711ee 0x26f46ff406d80da))) (q (q (w 0x184a045c33d0b96 0xc440bf82ab037a 0x4b6360831305d2 0x184c2a48cbf0b4d) (w 0x20e4096833d044a 0x245c3bf80911042 0xbd2096c06d0d82 0xc4419e82131c22)) (q (w 0x2c4155819502fe 0x4b46958a1b015a 0x1b0448b8e9102a2 0x333c59d412d80da) (w 0x186c6a682cd01b2 0xcf45a185f30426 0x6740cf817f0622 0x14c15581950c1e)))) (q (q (q (w 0x66e4828d2b1436 0xf9e096806d0ade 0x145c1fb89c70f21 0x17dc30984670a92) (w 0x15bc1f3860f145e 0x14c157412d825a 0x186409640538556 0x23dc123412d80da)) (q (w 0x355c0bf8311067a 0x4b40368c0d015a 0x38e17280e280db 0x108c23a406d80da) (w 0x1fdc65b87ee825b 0x2552123c7f30fda 0x123c28743e780c2 0x172e2b685ba8adf))) (q (q (w 0x3b02360c19d0efd 0x6641314741845e 0x46e08d88c28fef 0x365a459c6351649) (w 0x18cc68448ed8c7e 0x243631e8d1e9203 0x1452144c6390511 0x18f44634515899e)) (q (w 0x25ee4618bfe918f 0xef204ac0950901 0x1448543bd808a 0x14062808ef09217) (w 0x12624eac63114f5 0x11b46cf44998c7e 0x15c646185708c7f 0x14d22d1c6410b45)))))) (q (q (q (q (q (w 0x19042ed45358c62 0x18e631c8b4a8bb7 0xcd2320c8c31949 0x2902504c3271186) (w 0x17ec14445678ace 0x56e31b815a8513 0x360204ac08d0129 0x18d45ea462f8c5e)) (q (w 0xef600283bc8c6b 0x33aa31bc63d157d 0x157c49e463d847a 0x9ae247826a942b) (w 0x2fc250dc2251ba9 0x5a428c4a2f860a 0x291e0b4877c9483 0x29763e18a7f1039))) (q (q (w 0x532450cce91141 0x120433a8a678162 0x8e43a3834094f7 0x6560ca877e953f) (w 0x7d4555cd8702fd 0x2044071833f0686 0xc1c38d4abf81c6 0x5440b4877d01f2)) (q (w 0x2c763c188cf157e 0x30c40368e631e31 0x1b41ea877d0efe 0x67c55f816902a2) (w 0x2c960718b1d00a6 0x2c74071819b0115 0x1864643408b964a 0x14c592808b0622)))) (q (q (q (w 0x2712045c0e3163a 0x35d4768419b8b12 0x22c3c649c590d2 0x271c2a486128117) (w 0x1b41ea8e4101c6 0x24f2045c7910116 0x8045aa8d9d044a 0x14c0c08d4100da)) (q (w 0xab40588e9102a2 0x38c0458c0d015a 0x22c69a88f6963b 0x1dfa592c0e300a6) (w 0x285258ecb25163a 0x18cc0484a15991e 0x195461940918f1a 0x2b8c3c7878906aa))) (q (q (w 0xfdc00d841902de 0x8742dc85490302 0x7c40fe85b500b6 0xf540bc8ad10e8e) (w 0x2c5c1a188f700da 0x22c048877f0482 0x23dc6c383228037 0x38c58e80910efe)) (q (w 0x5fa0b7c01b0116 0x33cc0b7831b0c7a 0x1dfc47b806d07aa 0x5be00d808b0122) (w 0x6c0b789331555 0x22c048877f11ee 0x267c4e5401b81c6 0x9cc0bf81fd0b72))))) (q (q (q (q (w 0x2c9447b801b0256 0x246071808b0482 0x2b3c51884151225 0x2404882ad01b2) (w 0x2c2458b863d00de 0x22c03683d50482 0x38c679801b120a 0x1b40588a948123)) (q (w 0x1dfc071811b02a2 0x22c00d8abf0482 0x4ac6a182ae8257 0x894120877f1862) (w 0x38c08d806d07aa 0x1b6045801b157e 0x7c404580911795 0x2b2048c06d067a))) (q (q (w 0x2b6071808b181a 0x25bc58d826d0841 0x5a405683230122 0x1b4071833d050e) (w 0x323c045801b157e 0x22c14380ad0646 0xcf400d8abf02d2 0x38a00dc0e300da)) (q (w 0x15b455540ad8c26 0x1b419e808b015a 0x24451a40ad81c6 0x6c50a80ad02f2) (w 0x38c045806d067a 0x1b6434878c8037 0x30143a685c71231 0x2463398a888117)))) (q (q (q (w 0x131c3d140ad87a2 0x38e42985110922 0x4ae3d180b70f9d 0x5be3cd82cb0fd1) (w 0x6960d281b910cd 0x6e65e981c117b9 0x7c63fe81070fb5 0x20720fec1071531)) (q (w 0x376c0a54287857e 0x24037441593c6 0x1f343e74419800e 0x1ffc41c89be8843) (w 0x97a2b6c917102a 0x16d615282a304f2 0x190a2e3c8fb03f9 0x24e43fc463d8026))) (q (q (w 0x24166d187c68cab 0x1f543fa82bb105d 0x245e15d88b29227 0x1944014919903a) (w 0x24e606580969267 0x11d24b7c4c70ff9 0x100475149e386aa 0x244250ac5ab0b4e)) (q (w 0x22da54cc48719b6 0x3143e948b785fe 0x1fd420087ea9557 0x2b4602d83e2957f) (w 0x223a571c4010fc9 0x172a58dc1511956 0x266c45f45cb847e 0x214c1fe8da8963b))))))) (q (q (q (q (q (q (w 0x263c4d8450f8a1e 0x18724c7c36312e6 0x9946424b258132 0x1e1a59bcb171aa6) (w 0x2e4c3fc4b4187c2 0x2d2e46187f50fe6 0x28ea5b9c38b1925 0x5225c9c3550a46)) (q (w 0xe2c48f43ad875a 0x38a44d5438b9186 0x27f624a89fc923f 0x34325cfc1cd1499) (w 0x29444c24baf848a 0x2ec600d878094a3 0x1f3a5e9cd251141 0x33243bf4bd59d1a))) (q (q (w 0x2fc61ab843697bb 0x2fee5f18b670f5d 0x20744048b93102d 0x21cc0fc88cc97ff) (w 0x21ce5b0852c83f3 0x2b32466c1590ef5 0x1e425b0c78d0c66 0x2b34318c6310cce)) (q (w 0x3ec60a8a7e8ccf 0x2d84333816b0ef6 0xb92333c01b0f02 0x161c22f89b50abe) (w 0x33a41fb85b90b76 0x904374821f00b6 0x324c3bf87910e12 0x3f40e381cd0e5e)))) (q (q (q (w 0x199c3c18515060e 0x1456267839b0036 0x230c26780fd16e5 0xeec2bf45158a2a) (w 0x6bc29743b38766 0x2bc444743bb836e 0x18cc3b8466782a2 0x1c2629187e28c67)) (q (w 0x21f2397c48f10d1 0x8543bf49b5839a 0x2b3637583e294ff 0x20ca578c06b0efd) (w 0x70c6ef4b618826 0x564691877a8387 0x882606c78516e7 0x6c3c24c1599e2))) (q (q (w 0x30ee00d80e89867 0x12c25b7c54916dd 0x27da62ac42b020e 0x1ef2633c8211c16) (w 0x14a45c34c85861a 0x8945754c8f8c32 0x1e2c7108794992b 0x32be00d888e994b)) (q (w 0x1e3a045c08b12ed 0x1d343c4878b196e 0x323c00d88c312ee 0x186630c87930c36) (w 0x186630c824b14c9 0x299629d88691a15 0x140ce86191085 0xf241e18a269087))))) (q (q (q (q (w 0x183c235834c991f 0x98c1e080ed1a92 0x68c0118843019a 0x36b400e802b0332) (w 0x1f8450c8820803b 0x192c6e489da8047 0x1ea41158227178a 0x19f43658a6d117e)) (q (w 0xaac2e8860e8333 0x2e1c2948b870346 0x24c406682ac84c7 0x22e22e8c0070c1e) (w 0x2c2454d48b9800a 0xbfc5938199044a 0x1b2c1e88673001a 0x98c00d88c30cfa))) (q (q (w 0x1dfc2e88c330f12 0x362405641999172 0x2b62e8801b0332 0x2b40a88c2502a5) (w 0x2b63d585d10036 0x54e1128dc31335 0xd3430785ef0509 0xcd20ccc40b081e)) (q (w 0x145c26f8c17088a 0x30cc33e86cb0332 0x6c4618263015a 0x266a0ccc7ab0c32) (w 0x30cc0cc815300d6 0x26546eb8dd080d7 0x1eac30c80ad00d6 0x844b1406b84c6)))) (q (q (q (w 0x2b43fb82ae815b 0x2b63d5884304c6 0x30ec0368ed90f19 0x2b41fb87ab003a) (w 0x76035801b1186 0x1972035c0d5136d 0x872036c00500d2 0x2b60ce81d50476)) (q (w 0x18d20a9c01b1249 0x66608f86590b42 0x27fa131cc810efd 0x36e2142c22f1122) (w 0x189219acc130342 0x2e8a2d0c3310b3e 0x174616182c90c02 0x223443e8df51b61))) (q (q (w 0x17f42924601839a 0x192c0bb86a51bea 0x36843008229045a 0x16c45c64601839a) (w 0x19761b48b4d17fa 0x2ff45fc80271755 0xf061e0834c8d4b 0x105e4e5841713a1)) (q (w 0x28c23fbc34913a1 0xda41e047278e4e 0x1df21e0ca630876 0x24ea28ac78b0a2a) (w 0x210e5fe83690432 0x2c40628c0b0f11 0x16fc3aa85ec9123 0x30842c0898d16c6)))))) (q (q (q (q (q (w 0x196c501873b0b12 0x17b617f8a210cfa 0x17b42df87530b4d 0x195c6108581131a) (w 0x19f432d8a030e76 0xee417f8a2108ba 0x2a1a2f6c5890c6a 0xadc1dc85ed0702)) (q (w 0x195c36d8a170b4e 0x117433e86cb1406 0x162431a82ff1442 0x195e0e58c5c8bdb) (w 0x3b0a3a9c2f7067d 0x14623aac90719b6 0x2db245ac8b5135a 0x241e31688830e76))) (q (q (w 0x254145805304e5 0x2c7c51a860f034e 0x8ac1638aea84e7 0x26ac03e84b08517) (w 0xb1e29d870b0202 0x158c0cb823f0a81 0x24c6109893c8a83 0x35d24b1c2bf0545)) (q (w 0x125440d499b8802 0x26de0b585189037 0x33da471c17911c5 0x35ca4e8c42d017e) (w 0x13c49d49db9372 0xa045ad4a3587ea 0x2a1e5b18a771442 0x32aa54dc55f1b99)))) (q (q (q (w 0x4c5c04b4d82ca 0x2e361c08aa696db 0x6760ce819f0511 0x1c165938705140d) (w 0x27e42af83e90a79 0x2d6c16c86cc8abf 0xb6619388c31356 0x53a503c16b0a39)) (q (w 0x49435f4ba3820e 0x85c3bf4125824e 0x85e4b3877e824f 0x263a610c5df1441) (w 0xda40fc498f8692 0x30ee1258d5283f3 0x16aa62ecd2518bd 0x32ea640c605065e))) (q (q (w 0x1dbc5ad4cb1833e 0x2202659c79d1186 0xcb45124cbd8a46 0x13144784cbf949a) (w 0x9544c644c58986 0x28760e68a1c998f 0x95412682530c01 0x18b450e86970e76)) (q (w 0x185c3c946018cfa 0x1e8c24a881c8c2f 0x125623c847b0856 0x2552318c6311185) (w 0x35a2664c257049e 0x5ac3bd46318c62 0x33ae08d82e4999f 0x18c646786310d6e))))) (q (q (q (q (w 0x20f643e883d1d61 0x1202679c34f1c11 0xd0c46145d38ba6 0xfc267bc6b719d6) (w 0x154c6b64cfb8826 0x1adc57e85bd0a52 0x340e10088c30036 0xe6c1a789c10f95)) (q (w 0x161429987cf0726 0x6c3e98c6f116a 0xcfa299cafd1186 0x15240bf88c31a02) (w 0x14cc3c78afd107a 0x1a3c34887390e56 0x14a42a98d030416 0x80400d8afd0b7a))) (q (q (w 0x8946758243048a 0x18c44618cf70d6e 0x104432f420b85ca 0x1e3a121c575070e) (w 0x82c46744119d62 0xc0412882e08417 0x8a611489508603 0x315a299c0651745)) (q (w 0x1d6c46145758856 0x1ada105c20b0efe 0xb94467820b0236 0x279c30f89c88237) (w 0xe6c316873b0afe 0x31dc5eb420b8236 0x43418b80a3026a 0xd0c492413582fa)))) (q (q (q (w 0x1fd2172c151026a 0x1d9454e45859842 0x46c3a589ed127e 0x16ac19780b28c63) (w 0x1d2c39f855507fe 0x45f843ff8236 0x46c03280548003 0x1a3e2e5877e80ab)) (q (w 0x2a420b1c11b02c5 0x46c54a46918236 0x46c67788188d6f 0x220e08d8882907b) (w 0x10ac68d48c380b6 0x10ac2ef89c8919f 0xbfc17049518236 0x16443b84a91820e))) (q (q (w 0x274254ac11b099a 0x353c3fa49d18202 0x2a8655083de953b 0x3ada57ec1570335) (w 0x28b25ebc3ab09c6 0x46c6de82550412 0x11062208792945b 0x17d2132c2650f25)) (q (w 0x16f42fb45f58b7a 0x14a62de85288bef 0xcda2ebc5d70f25 0x46c19843378236) (w 0x9c62de82708663 0x214a226c5bd0899 0x46c30348538236 0x182608d86088c0f)))))))) (q (q (q (q (q (q (q (w 0x1812301c11b0c05 0x10ec3c946058236 0x10fe21f87928877 0x112a223c5bd088d) (w 0x16f4227444b8b7a 0x16a608d85a8889f 0x188a2d2c11b0b49 0x46c31446238236)) (q (w 0x169e08d85a68c53 0x1442312c11b0c49 0x46c31345118236 0x18762de861c8c4f) (w 0x1e4a13ac5bd04e9 0x9b43c945ef8bde 0x16ae08d85aa84db 0x1b322e6c11b0b99))) (q (q (w 0x46c3b046cd8236 0x2b0e2de8ac28ec3 0x1d2a3bcc11b0ef1 0x46c430474b8236) (w 0x19f608d867c90c3 0x25da3b9c11b0ee5 0x46c29d49778236 0x18b608d862c8a77)) (q (w 0x261a4f3c11b13cd 0x46c4d549878236 0x2c0e2de8b029357 0x1e4a22dc11b08b5) (w 0x16f458048d391a6 0x1dde08d87769603 0x2f125acc5bd16b1 0x16f45d04bc58236)))) (q (q (q (w 0x1a3608d868c9743 0x21a23afc5bd0ebd 0x16f459d48698236 0x2fc62de8c109677) (w 0x321a435c11b10d5 0x46c4e44c118b7a 0x315e2de8c689393 0x34ba32cc11b0cb1)) (q (w 0x16f46b14c698b7a 0x1dc608d877098ef 0x2eb24f6c11b13d9 0x46c5094bad8236) (w 0x1b9e08d86e69427 0x351245fc11b117d 0x46c0ba4c878b7a 0x288e08d8a2282eb))) (q (q (w 0x28da512c11b1449 0x46c51c4a378236 0x292e08d8a4a9473 0x13ca526c11b1499) (w 0x46c52d44f38236 0x33ae08d8d3c94b7 0x11c253cc11b14f1 0x16f428944718b7a)) (q (w 0x2a3608d8a8c8a27 0x2ca470c5bd11c1 0x46c54b40b38236 0x2a4e2de8a92952f) (w 0x1e4a557c5bd155d 0x46c084499f933e 0x16ce2de85b28213 0x1e4a560c11b1581))))) (q (q (q (q (w 0x16f464449d793ae 0x26e08d809a9913 0x1e4a56bc5bd15ad 0x46c2fe40998132) (w 0x22ee08d88ba8bfb 0x24fa4a7c11b129d 0x16f41f2493f8236 0x25362de894c87cb)) (q (w 0x2e72574c11b15d1 0x46c6074b9d8236 0x2bae08d8aea981f 0x31ea64ec11b1939) (w 0x2d0c3c94c7b8b7a 0x24a608d89289687 0x34b24c4c5bd1311 0x46c4874cf78b7a))) (q (q (w 0x340608d8dbc921f 0x3962681c11b1ac9 0x46c6bf4d098236 0x33be08d8cee9a17) (w 0x3442154c11b0551 0x46c4df4d0d8236 0x2dc608d8b70937f 0x2ea22b7c11b0add)) (q (w 0x46c56d4ba98236 0x1d7608d875c95b7 0x91a071c11b01c5 0x16f416642478b7a) (w 0x1c6e08d871a859b 0x2712402c5bd1009 0x46c60249c58236 0x20c62de8830980b)))) (q (q (q (w 0x28ba315c5bd0c55 0x46c5e94a2f8236 0x247e08d891e97a7 0x2c721c5c5bd0715) (w 0x46c5ad4b1d8236 0x22de08d88b696b7 0x2af25f9c11b17e5 0x46c1734abd8236)) (q (w 0x143e08d850e85cf 0x28525bacb750f25 0x46c64a4a158236 0xa2e08d828a992b) (w 0x33825cfc11b173d 0x46c0cc4ce18236 0x17b608d85ec8333 0x22a142c11b0509))) (q (q (w 0x1e4a045c5bd0236 0x46c2d04417882e 0xf061e087928b43 0x1e4a139c5bd04e5) (w 0x16f468b49d393a6 0x1fde3fb87929a23 0x16f608d85bd14c9 0xb1a483c11b120d)) (q (w 0x46c54342c78236 0x1e4e59b879294cb 0x3172397c11b0e5d 0x46c6404a878236) (w 0x317608d8cbe966f 0x180250ec11b1439 0x46c47c46018236 0x23e672b87848237)))))) (q (q (q (q (q (w 0x183c69380d10ba5 0x27c64f8844c8ba7 0x1fac640c5231a25 0x1d9265fc7f30fde) (w 0x318c29d4d178e96 0x33943024c63899e 0x346e15c8b5a99cb 0xb8a68fc74b0eb1)) (q (w 0x3f426783071426 0xc1e1fb851081fb 0x284e31685231b7d 0x35e42c04d259002) (w 0x34b6316873b137e 0x34be40a848f1039 0x34d60e385871a59 0x90465d8bdb1279))) (q (q (w 0x18925edc0050036 0x1fcc4c682ff0b7e 0x1604291870917b6 0x1d2c31687650e76) (w 0x186c0ef81db0b32 0x7cc0e385871a6a 0x16fe2c381c71a4a 0x3ca269acc7b1461)) (q (w 0x8845f785af093a 0x14a40cf88ab15ae 0x11e0f981db008e 0x2a6a69ec0a30279) (w 0x1f5a54dcc1b0426 0x1812663c7e9198e 0x1d943124d439a3e 0xc9c48282ff0e96)))) (q (q (q (w 0x24c6498853e9a8b 0x331c2ef8d451a85 0xb7c68c87f8998f 0x18926a1c25512ca) (w 0x34e43e48d459a32 0x196c3a787651a86 0x350e33e87730e96 0x1d2c2ef87651a89)) (q (w 0x331c6a187e90fb2 0x108c54d89310a92 0x27d42cc84bf008e 0x2b4c0e385870c3a) (w 0x76c02585bf0a52 0x26fc3ef404783e6 0x16bc29f4ad38fb6 0x3141524cc799ba))) (q (q (w 0x1f2a6a1c25519bb 0x23043144d45937e 0x1d2c3b287850c5e 0x35ea460c5170e8a) (w 0x29c0a88a8d0a2e 0x186c460813b027a 0x1cec2c1853b1162 0x16bc5f7833d0c5a)) (q (w 0x154c0d2853f0ac6 0x16fc29481c70b0e 0xbac020804b000a 0x166c1e589f503b2) (w 0x4ee0f980470b32 0x24f4108853915f1 0x289433e82250d2e 0x4ec155877f0302))))) (q (q (q (q (w 0x7642cd85990796 0x7cc0e3804705de 0x29744a640478b7e 0x1d146bd86330c5e) (w 0x160c28b853b0e16 0x71c2c3862d0e76 0x34f454d83cb0c36 0x2fbc2d78c7d0016)) (q (w 0x14a40ee89310ac6 0x166c1e985990b7e 0x77c17982eb13ea 0x2072023c1f3008e) (w 0x293209dc807137e 0x99420f45639ae2 0x142c3c98bef1286 0x166477c81db03be))) (q (q (w 0x8944b0441f83e6 0x2f6c3f786db0b7f 0x12143c446338fbe 0x182415187690162) (w 0x15240c08cad0e46 0x14ac4988cc70a4a 0x1cec2c085210c66 0x18b436187590d5a)) (q (w 0x161c3e7874b0cfa 0x16640ed81df038e 0x185c0f9859b0762 0x1486023841f1df2) (w 0x92c0588c4f1a1d 0x17746a2829f0546 0x185c33e86050d5a 0x60465685370012)))) (q (q (q (w 0x161c2a485af1976 0x77c2cc81db038e 0x7cc2cd834b1df2 0x1d642908047083e) (w 0x26fc36d87ea8a6f 0x89412085af95a6 0x161c3618537127a 0x3be40ed8617038e)) (q (w 0x148402381f30b32 0x16fc2d745378e96 0x14dc5ed867d0d96 0x77c0e385870a42) (w 0x185c0f9859903b6 0x3302290c0471df2 0x26fc27e4537937e 0x238c5f7831b15a6))) (q (q (w 0x76c0e38587127a 0x196c17b81f30b32 0x11c77c86170cfa 0x161c29b88f70482) (w 0x7cc2cc81db038e 0x11c290841f1df2 0x333417b85628637 0x2f6c1208baf11ee)) (q (w 0xaec15f87ef0f46 0x107c18d87df0f9e 0x77c30b81c70a42 0xf2c2cc8ef903b6) (w 0x4ec0f980470b36 0x11c30b81c70b0e 0x172c5a18bee8277 0x166c1e58ef903b6))))))) (q (q (q (q (q (q (w 0x11c0f985990276 0x225c622862c808f 0x2f8c3de413b869e 0x18b433a872d169e) (w 0x214240431b8cfa 0x199c18d813d0112 0xdd4236813b067a 0xd3c1e9834713ea)) (q (w 0x2c02d834b0af2 0x3be430d82f3144e 0x24f42a481df05d6 0x7741e283f1042a) (w 0x11c2cd840d09e2 0x23945fd413b83e6 0x2f8c0a687b70162 0x239428b87d0827b))) (q (q (w 0x283458580b1091e 0x188a18dc42b08f6 0xc6c3db85df099e 0x19b433788eb0dfa) (w 0x39ea09ecef9027a 0x1d1218dc0b111ca 0x19b447586230a2e 0x4f42ef831b029a)) (q (w 0x1e545f78d3d05ca 0x4ec4218a9b10ce 0x3be417582ef0a52 0x85400582f30c36) (w 0x77c0ee834f00b6 0x13c42bc83f1144e 0xd2c20683c507a6 0x7cc2c389f50b36)))) (q (q (q (w 0x21ac3de413b808e 0x77643587e2827b 0x4ee0f9813b0b31 0x32a20f9c16b1205) (w 0x1f042d342158a96 0x1bfc29d43478b52 0xf2e02d894a878b 0xf4e3f18eb10f8d)) (q (w 0x1f221c7c405071d 0x1f6a20fc7f31d62 0x13f63f287e10c6e 0x2fca290c2550d99) (w 0x18c0a7453784aa 0x16661e28b8e8ac7 0x4140a58039183d 0x17341bc84c50c86))) (q (q (w 0x166405f80c313fe 0x166e29d870b0ce6 0x16be0b48c231481 0x34d22dfc4df0131) (w 0x19643c646239602 0x199e5648ac48c67 0x26aa36dc42b1809 0x75c6e047b7818a)) (q (w 0x210e0c58a248f83 0x2cba44bc22b1c1d 0x1f9a0bcc17903aa 0x75615d86050d8e) (w 0x18a2075c46901d5 0x36dc14f45958b2a 0x2a6444746c78542 0x238e5168ba89183))))) (q (q (q (q (w 0x1e0a47bcb010a39 0x55c40a494b8a6e 0x236c0a649618f72 0xd7e215835e91b7) (w 0x335c09b84e9005d 0x1040eb817f014e 0xfdc4fc8dfc8083 0x27e6534882493eb)) (q (w 0x14ea4ffc2bb0fcd 0xd2c2fa4a2799be 0x1ecc26789e494bb 0x1b2c1984a998fde) (w 0x16143fc43318cfa 0x26be60b89ae8b0b 0x2672562c4cf193d 0x1b242b74ac99a2e))) (q (q (w 0x16245094ad393fe 0x2c2e06a8c3e95f3 0x3c9a597c38f0cb1 0x113a5a7c925140e) (w 0x15e2227cef90c36 0x230a43dc98f10f6 0x6c0588785119a 0x37c444748c381a2)) (q (w 0x4dc492498f82a2 0x230c1fa4baf82a2 0x1c1e08387069187 0x2f8e3c587831512) (w 0x255410282c1066d 0xb1c68680610d86 0x148c441874b0516 0xeac3c58be31df2)))) (q (q (q (w 0xe4c3bd800b0f1e 0xa2e00d87850846 0xf02466c8cd0f09 0x2d6a1cec831073a) (w 0xbdc16687950596 0x1dec5f18ef905ea 0x134619839d054e 0xa2c5c483ab009e)) (q (w 0x6c46683930846 0x1eac06888c307e6 0x1e12145c0b1011e 0xf0600d839d917e) (w 0x1e0c383c7071091 0x1e2c1e082f705ea 0x87c1128223054e 0x2c1d5804f009a))) (q (q (w 0xa2c3bf808f0f56 0xe4c00d80d1119a 0x21d405884231186 0xa2e46187ab011e) (w 0x1dcc37e869508ed 0x2c406c801d0f12 0x3a74145808f0846 0x246048853a81b3)) (q (w 0x223c1e0c4df0a31 0x20c60a8801b02a6 0x21d6022803f175d 0x10e021804d026d) (w 0x31340a88519195d 0x59c02148319062 0x20c422780909187 0x113e058808f0516)))))) (q (q (q (q (w 0x2e26441805b07e9 0x113c1d588310162 0x366145808f01b2 0xd3c145c423144d) (w 0x36423e80b10f12 0x113e0ae87f481b3 0x2d845a588f915d5 0x1d2c39f841307ee)) (q (w 0xa425d83f49063 0x36404780df0042 0x1046208878096c3 0x2ebe3f8872f0ff1) (w 0x1d2c5d786c31a11 0x26bc60b87d8975f 0x8401486ba935f 0x11241a580d901be))) (q (q (w 0x1442014c08f16c2 0x1e0a35dc78d1c56 0x25725b0c78b1746 0x2b043c54ba3811e) (w 0x2fbe715865897c7 0x2c06784871711 0xa423e808f0162 0x27245ab87949713)) (q (w 0x104429182150a92 0x1e040c587730e56 0x2fe45fdc7910f1e 0x2e240028bcd0efe) (w 0x11f406c84230af2 0xa422085290872 0x15e65fd877e8883 0x79e2bf81e70d15)))) (q (q (w 0x1f1a220c4bb0881 0x370225dc7cf0e0e 0x2fe432e8069146a 0xaec16c4b898a52) (w 0x1c1e383881d0fde 0x24143ec894f0cf9 0x2f3a25dc4bb0e0e 0x2e240d58069146a)) (w 0x9c538893717d2 0x11f4561834b01b2 0x88a383c4410052 0x5c4c069146a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,220453289410566),(13,1581239),(14,136903090692231),(17,72543814155945083973001248),(20,117661905838231),(25,53330273779741),(32,304929225773891109133986290313867987869830),(33,8117481711128026448011),(35,15906488491),(41,136901748514982),(42,43433863675930),(44,4888573282713417055802934101655691),(53,968389382498607239),(54,8486434621845811880075),(56,13825851535),(57,117659959230615),(59,3579078221850168524822),(69,8486484122404553154610),(72,119859249938454),(74,14429872275),(76,995415378846400626),(77,1117019163707097185),(78,7932820613957418115208),(86,8892172917275381571719),(89,66527433523256),(99,25993897478173524536410118),(108,116012369764503),(109,13577312604388663763017),(110,1657386792259280973),(113,106393515591103980252037152),(116,123158188458017),(117,995412626375909526),(122,224852074258438),(123,13356163207),(126,14021083914119762370589),(132,9150666050926625734753),(133,27202970889757340920266758),(141,102265050628118),(142,119857237680263),(143,35738087718944),(144,123709286916303),(146,14020070494798304485403),(147,97317987409966),(149,981884784526180375),(150,1540347076943732806),(154,6899897523071393882250),(157,1941675),(158,8486204898674880069660),(163,1837521980254421017),(164,157232310468630),(165,157232310468622),(166,157232310435854),(167,157231907782670),(169,12282200097),(173,544997684231733304),(175,7932964743440822968476),(176,436897546729029661),(177,11806425149670160793647),(183,9150422813657874776121),(186,111234457600773039487164461),(187,222104838832168),(188,8486344547104082747565),(194,31131758528153741401669642),(202,100616656707630),(204,4169401060404111040544),(205,4169401053806638399517),(206,824254950284402785),(210,8892371075109162901638),(220,1040455770481967273),(225,15637487750),(234,36574286156377732552253472),(238,8486340006663701348390),(243,7342474935136872320375198801018886),(246,1414190210337841178),(247,1558296054712647739),(248,981897980947316763),(249,1013416029835419671),(252,127008023118031),(253,66498447071048940483936394),(254,1558295504352829499),(255,71333560143779537324466315),(259,3288653839),(261,517967839324946511),(266,13208413755560453529638),(267,837760799686606894),(276,2292058378761886241077369967296518),(282,4132304886632685076520),(289,74962293196215708481609896),(291,916145150349553536621353631794),(302,34456378341592113434738703),(303,34456525915544701768908806),(305,96767157788718),(306,100617462112370),(309,36574286124867380379582496),(310,100617327632498),(311,7121280982050149761170),(312,819754100241612915),(313,616566985277675364403242909811),(314,837769598262722675),(322,36574175444396339576037408),(323,9150566894760553275417),(324,1035928528602734689),(325,116004315774998),(340,50029926785038),(354,1080957378587271217),(355,50032745381907),(358,1121516168143847539),(359,83571004416057),(360,36269877760486248263516184),(363,6491138615640113003696900110884896),(364,2398342472750273396758),(370,6899897531866815741985),(371,50031738748942),(384,11585073224685896048666),(387,1585381974309830688),(391,864776896872423488),(397,69823509827029160740732951),(399,105565801365660),(400,569519219266552935536223912070),(408,35738154893360),(409,8523332621290513440904),(410,9150666051479267565703),(411,1441187618644951072),(418,220457719136328),(419,7464223873909382567510261274902572),(431,6937391256114866212516770131591240),(432,827042477460455760500823244872),(438,1040455772629491847),(452,7932856648252465029270),(453,65894058092310014569480218),(455,34155733450810477121011761),(458,27506161805062804009533446),(462,105557143191584),(465,12175256457150223441930),(470,3394610782210772647958),(473,199018181959757),(477,1612345298024603689),(478,7896138809287613046923),(480,123709756276893),(482,343),(485,113812741693455),(486,846816881224440323224990384150),(487,4462672394016633341968360865579150),(488,3506368),(489,886434588225968631786351575087),(494,1504246261309063238),(495,1504246261309063182),(496,1504246261309030414),(497,1504245711217672206),(498,9187559539076595515507),(499,1918673076490464280591),(509,1837530776011939919),(511,36574175403863393710907425),(515,3542153209056389070920),(520,13208904684753610670127),(522,10552519497145680920590),(523,72846267147483441855578226),(524,13825630351),(526,131956429430990),(527,886434588447329560670866243631),(528,100953349646079257618071566),(530,225331384349031170059056332806),(539,846853145309220564801958363154),(541,118211795902578),(543,117112149532786),(544,1008926727215898775),(546,10469515297),(547,981902380739747955),(549,963886882650996851),(550,981901281160478835),(551,1080969471202172961),(557,940870701837821535947617566792),(559,8597218666330316988586),(568,75264487744096227869229171),(570,1540279456911474758),(571,1540279456911474710),(572,1540279456911376406),(573,1540278906820018198),(579,15033630753),(586,846825948315481241548315213846),(588,96722588789153246367678496),(590,136901480063142),(591,34759827421229969580310534),(592,8302021239699354034383),(593,36271058496239748084465688),(597,1558296054712647754),(598,1558296054712647706),(599,1558296054712582170),(600,1558295504352788506),(601,1121528813467689168),(602,104580127140965141401460814),(605,337596333343139307321521040723288814518294),(610,1747449987975569480),(619,132504104697902),(622,7600743172038122463310),(624,66196547657538609962229900),(625,121510733349021),(626,981890282352754721),(627,1008919579114192929),(628,123160135155913),(629,1008926176184057889),(630,932353984919879819),(632,114363102224523),(633,3579060206902842753046),(634,12987052816778052313120),(635,123709823811791),(636,34760011924705551143452694),(637,856689267197407851383156326406),(638,72543814246066556087255072),(639,10551929466763308433433),(640,14020606473185700462652),(641,118209782390931),(645,1085468127255666827),(646,508960090381549647),(647,15054128484548048707616),(648,1585320401323032608),(649,74962256293718162583183475),(650,119857237057595),(656,517946396499173398),(660,1859699),(665,10551947481162623344662),(666,15200986399433267314768),(667,517946396431999002),(669,428),(672,8892371099300633370793),(673,1414234198319259698),(674,1292566082363932698),(681,9187564043226314096814),(685,1085468127255675049),(686,297139463225581012236298698758),(687,75264524642109966758838415),(689,1288072925882269703),(691,1121523315976364201),(692,1504245711217672239),(694,8855446081557708406826),(695,12987052816778924843040),(696,96722920871102612439957536),(698,34759975013195857113907229),(699,9150666051479267508390),(700,8855473083362116001874),(706,9150666030031340830780),(714,1711418441103540269),(716,517963990832963606),(717,299616249703454173364455268384),(720,940931148202611768844542771256),(721,36574175444400737622622240),(722,1657386792527921232),(723,1657386792527921200),(724,1657386792527724592),(725,1657386792259289136),(727,123708951240861),(729,569516195771272647961903939699),(730,6287829244992428595538186706436102),(731,15791237168294584082458),(734,554663031952743786333545431062),(735,8302030246898272804978),(739,1878051077896134715),(741,1121528812326477993),(742,53332488683552),(743,1085495067505451150),(744,63145794026134200302842725932959539257),(745,1121514517198987417),(746,104580938815667101789446203),(747,15235178610),(748,132503030833198),(749,4464548965583463874592),(756,106114617442461),(758,36271943845365948663365680),(759,136905641074802),(760,1288115259294613518),(762,136355885252723),(763,134704402956403),(766,463901001343385614),(768,62126366842927),(769,1693419988130267224),(770,1693419988130267192),(771,1693419988130136120),(772,1693419987324829752),(773,9187577553474702426318),(779,1794162),(780,963884132261617799),(782,14631256179),(785,69521278376647797054750835),(786,208914994790460),(787,208914994659388),(788,208914457788476),(789,1103501769634365555),(790,424),(791,66528171884636),(792,4243165518150721036314),(793,123151476981792),(794,59379802447931),(795,508960090113040416),(796,13577884568688165396528),(797,544971292731113504),(798,1751939288917991434),(799,103371201177185291808202822),(800,105562713096214),(801,213856219643910),(802,8486466158039661658246),(803,216055242899462),(804,218254266155014),(805,213308745809960),(806,34456525915544702910005266),(807,222652312666118),(808,224851335921670),(809,224853617901608),(810,1117015865776078881),(811,36574323040877372347080744),(812,53332488618016),(813,3547451),(814,72846304045475188767637681),(815,74962293182698311858643142),(817,136343804387383),(818,19646963250823611354791942),(819,1085497268072366281),(820,162181455118376),(821,3383583),(824,3394610782212651966506),(825,3514655),(826,3547423),(827,12953321521),(828,220455571390504),(829,9187564032779745624237),(830,432),(831,106114953126063),(832,3186983),(835,3350823),(836,3186987),(837,17531121683048928624328710),(838,19647258394225192691040270),(839,1121528812326428718),(840,7600896313664087523350),(841,118211795673235),(842,136353804386393),(843,3547439),(845,4169455099202062680104),(846,3186995),(849,3350835),(850,8523413693780991590574),(851,3383607),(853,3449143),(854,3547447),(856,36270136028414079079350296),(859,43433863675926),(860,3416379),(861,1585390228767113248),(863,1711434386572542012),(864,100616522227758),(867,767611684168065468537604784168),(868,2892097),(869,3547457),(870,30790016974870),(871,3099395317538511470598),(872,3187015),(873,218258695880776),(874,3285329),(875,222657614946376),(876,224306009833544),(877,522480784801194034),(878,8265123232005697019962),(881,106115489857585),(883,32989308665903),(884,3481935),(885,3514703),(888,1288077325875019802),(889,3187027),(892,3383639),(893,576949579437753854169768378502),(894,3449175),(895,3514711),(897,6368958884011645846577117779017768),(898,240187873414170895467761893402),(899,8265091718353916190835),(900,1035930176594927674),(901,3514715),(902,11437526317883373985814),(903,29017651170518961222123548),(905,1288149344155074582),(907,1013430326641827997),(909,824191721117319194),(910,68010231737543660301041803),(912,64685206127272410331078795),(915,1035946125889773774),(916,1080969475564830861),(917,3449191),(918,3481959),(919,544988887064903712),(921,33853797224878442478633000),(924,3416427),(925,3481963),(926,1085491219952951496),(928,8855274860648692310059),(929,25994783138088232987738118),(930,123159933321309),(931,103915594293390),(933,413),(934,3416435),(935,3449203),(936,35063091916325800731099158),(937,12953321533),(938,1085473623807074457),(939,53332421574688),(941,132504104591520),(942,436899197472956448),(943,569508639874179046496250413171),(944,48384350666807),(945,53332421509152),(947,8301791525877895561350),(948,1824024375511933004),(950,123709018349725),(951,1116998272919207993),(952,7785513052),(953,420),(954,123709018448075),(955,4243215057748501389391),(956,3357699279667998572614),(969,1085494516071653490),(972,9187577559522016379086),(976,117659959230487),(981,118211393020039),(987,47832447057946),(991,819740904289173527),(992,932341891634405515),(994,9150666047630171045977),(998,100952906816085069752877070),(1006,127005875372078),(1011,1441187618913452064),(1019,1035946126091075698),(1026,916145150349553544317935140914),(1032,136902151053472),(1037,12618117929805699014681),(1041,927844335696650318),(1044,8486466157489234174016),(1046,968374537145081902),(1048,5030607102133474564761761782030368),(1049,131954280636463),(1050,113813011112078),(1051,968358042658816138),(1052,131956428611680),(1053,2629919),(1054,8855419003328787046479),(1055,9150593984536695742522),(1056,9150621011629736509529),(1057,463901001410535466),(1058,1612425562709311558),(1059,9150666047626010296409),(1060,1288079525166710806),(1061,8855419053355559501905),(1062,3449209),(1063,1008908577555570715),(1064,3383599),(1065,1585320401054597152),(1066,13872496542763753201752),(1067,1035947773545725979),(1068,83022926962826),(1069,1666466566462398514),(1070,869290946088640665),(1071,74962293182702160149323976),(1072,66528238829624),(1073,14429577351),(1074,9150670554527931392200),(1075,132506654736553),(1076,53332220182560),(1077,63228831383590),(1078,544999334170386520),(1079,1117024664621293736),(1080,9150666051479267770566),(1081,7261360160768925175141195976376392),(1082,8117432164934116007969),(1083,106114617417881),(1084,14094090326),(1085,8892299034010014236811),(1086,11142297321521979711530),(1087,11806425149669892284448),(1088,1630365194092503119),(1089,2147663886),(1090,123158188490785),(1091,869290946961080477),(1092,12282380311),(1093,1288079525166710798),(1094,1360119526280519694),(1095,15033958433),(1096,127007484993559),(1097,1711429987318063164),(1098,113812808974422),(1099,487304290122605574295806762269036482232358),(1100,34456378341592113233592338),(1101,11437526296992653131814),(1102,9150670554527931400392),(1103,4464634545524142047297),(1104,100953792421997814362005518),(1105,118211527385238),(1106,72846340956976084891861126),(1107,2629947),(1108,27506272503542194532073478),(1109,1044962122311065775),(1110,132504104468526),(1111,132506252337312),(1112,3514721),(1113,1441187618846343200),(1114,132506252435616),(1115,3984911086825068953632),(1116,932347389729431687),(1117,96723215973969593341706272),(1118,102814874558598),(1119,35738154827808),(1120,15033868321),(1121,68010194835032369567793291),(1122,12766074726298262585422),(1123,15200626076826045120544),(1124,3099395317540793450536),(1125,1013431426891784399),(1126,12886147105),(1127,4280162589091381649437),(1128,118207566995527),(1129,120410953269362),(1130,3481903),(1131,64985297241889629805297678),(1132,1445703312900284454),(1133,3247018815222586720270),(1134,2547999),(1135,1040455773166362759),(1136,111834788980404120722473010),(1137,4243016879570935824406),(1138,1040432131183337622),(1139,9150593984536427307062),(1140,136905372336297),(1141,3416445),(1142,11806425149670160719904),(1143,9150593972441799458873),(1144,213310893555784),(1145,842267148361449518),(1146,120410953146515),(1147,8302016736099055173747),(1148,136352328237113),(1149,3416411),(1150,1504252308622983182),(1151,869293695874465952),(1152,1585320401255989280),(1153,10200997911),(1154,9150449853955188408377),(1155,7674777839162485899286),(1156,123708011520153),(1157,936862535235518603),(1158,12987016787981637378080),(1159,1441187618846343197),(1160,15033663521),(1161,9150666030035837517881),(1162,1040432130981970062),(1163,11806461178467112640544),(1164,792356586586645258786186911776),(1165,1842002485707882502),(1166,35737349390365),(1167,100061396860954),(1168,864793938631483456),(1169,13208413754460270542886),(1170,12886179873),(1171,103367400792108542871592982),(1172,67707889381447495921696790),(1173,932347939015483531),(1174,1504246261309030447),(1175,9150670557827942449320),(1176,72846340961487379489980587),(1177,1080977167783157775),(1178,1035930179346415643),(1179,131956429463761),(1180,64987511238522682488291475),(1181,981898531508961418),(1182,132506721845420),(1183,50583642456090),(1184,74962293214230106118422696),(1185,9150670554525783654568),(1186,986406530055766216),(1187,3039543),(1188,132506654875817),(1189,837732756300881946),(1190,1117005965138223182),(1191,1072108970797933207916078432278),(1192,544998783407841367),(1193,1918659564040838266886),(1194,1918673076490464280582),(1195,7932924208295196278922),(1196,1360119526213337102),(1197,932341341542989970),(1198,113811198722191),(1199,100615380688935),(1200,1008926173768138785),(1201,11437526291493953937430),(1202,1666398390298755122),(1203,837765749099577482),(1204,103916399558813),(1205,2066283061724913516558),(1206,66528171720760),(1207,981897974974750798),(1208,1116994973847191595),(1209,132505379938511),(1210,1288061931168702486),(1211,416),(1212,13208332681418425950255),(1213,74961887183172657987985472),(1214,1711431637323751453),(1215,123624987840968476690931730),(1216,14020534422193027555388),(1217,96218677321870),(1218,11585073225236054728730),(1219,32438948806682),(1220,1103481976277581939),(1221,1630366293939535914),(1222,35738087735338),(1223,116562125652001),(1224,186372858675272),(1225,123709756661920),(1226,132506252443855),(1227,905332938320978086),(1228,131945757810735),(1229,508960089508675613),(1230,208914793332796),(1231,16711852146),(1232,1040432130646196270),(1233,118211393167510),(1234,8302003220902328230038),(1235,202317723467824),(1236,1040449725315760270),(1237,2147696662),(1238,123709890977992),(1239,105565599793213),(1240,1085485721589465289),(1241,131954281717937),(1242,11142297323721472737327),(1243,123709823656089),(1244,1504253408134668358),(1245,1035933475129811008),(1246,16711557289),(1247,59379735453738),(1248,1085491219147604166),(1249,1013431426354913487),(1250,7895909108658951815200),(1251,7584153680),(1252,63779392733266),(1253,132506252378321),(1254,15101173920),(1255,13208990287230585815078),(1256,104584702257691367991533587),(1257,118211795402866),(1258,7785554012),(1259,8302003222002040750194),(1260,436884901674221593),(1261,1010260020941895359852878356550),(1262,100617461899411),(1263,36573880323514957748928556),(1264,1288079524898250777),(1265,12618036865563303231567),(1266,66528171753532),(1267,50583642456143),(1268,53332421525578),(1269,53330676514872),(1270,32989308665882),(1271,1441187618644819997),(1272,72543851193611650849718387),(1273,1035945575932190859),(1274,9187519003380407468113),(1275,199019188731978),(1276,1117015867520909405),(1277,106115489833113),(1278,1020135437826175645975857856537),(1279,11806461178467179749408),(1280,132506722214096),(1281,3473521),(1282,8523382168583599734931),(1283,123709018349721),(1284,1441187618913386528),(1285,114363102093451),(1286,12618090910408166268998),(1287,34759827313132582266470426),(1288,1085494518957400233),(1289,63229167198250),(1290,111230030769504917283151920),(1291,7583957040),(1292,508942495980576800),(1293,96218407903247),(1294,32439284416559),(1295,106115422724249),(1296,7785553980),(1297,63228831416362),(1298,26391433527334),(1299,47834259308566),(1300,932356186828890247),(1301,123708011675801),(1302,34758794277445106273533967),(1303,208914994389037),(1304,1035946125889749192),(1305,8486466158589753508040),(1306,981898531509198990),(1307,3579082731498989117472),(1308,463901001410535438),(1309,13208413754460270772294),(1310,8486488680436583743688),(1311,16711999657),(1312,123709823656093),(1313,8560329705974331457736),(1314,136905574195431),(1315,123708011454492),(1316,14020606479782770327612),(1317,436899196801646618),(1318,32989308600346),(1319,1558296054712582203),(1320,94907798075657602397036570),(1321,891425031574052344718489616454),(1322,1396163716999209010),(1323,544755279439118144216222564490),(1324,127005875298350),(1325,871584749913088801011032358944),(1326,136355885195379),(1327,1080987619453108384),(1328,409863304178425888),(1329,127008023134415),(1330,15089945594789722652704),(1331,157240296472590),(1332,1117012562409168989),(1333,4464621008333423632416),(1334,508942496047685664),(1335,10551947485560401297437),(1336,981899081869263046),(1337,224855966539786),(1338,15090724729618744590346),(1339,224854490456104),(1340,517946946456313882),(1341,1950176850244534286),(1342,846820508149126327687409426454),(1343,97318255845422),(1344,4206317070394803175430),(1345,10552519497145680920598),(1346,282278439840067519419345092614),(1347,50033148420166),(1348,1288149352677900310),(1349,837765747488931879),(1350,12987624840456080990240),(1351,106114684551229),(1352,1414180315135959090),(1353,837770147750289523),(1354,63779258458189),(1355,15385107038258634383442),(1356,65893541421349664530628668),(1357,9187564043226314039467),(1358,886437612163876186140134916160),(1359,869290946961080462),(1360,6774550139004043850762386988482574),(1361,1666466560019808338),(1362,96768768434215),(1363,33853797224871843798065196),(1364,7379454318343925956742),(1365,1035927976699158551),(1366,1085473625619144864),(1367,846820507706404471567714803734),(1368,30830486416546749686562822),(1369,14429634643),(1370,13208386727914704134223),(1371,190221619183645),(1372,118210050842771),(1373,11806353092076122865689),(1374,208914994831452),(1375,8855365002463449587776),(1376,50031738748950),(1377,981902930495455347),(1378,12765664862997775097882),(1379,1085494518957662409),(1380,7584055356),(1381,118210789040281),(1382,1932087675817869326),(1383,8486515702034012422344),(1384,1504280895925338182),(1385,299610809352780439751368302624),(1386,1378133375638200343),(1387,1040433780786274419),(1388,1121531011685253288),(1389,48384350666774),(1390,199018182058061),(1391,36271648864101102483046444),(1392,1711434386572714076),(1393,8855274878243026100282),(1394,30829305680793252013359110),(1395,127008761258150),(1396,12986944727088460570656),(1397,35737886392352),(1398,968358042658750598),(1399,118207768879242),(1400,113809051148334),(1401,11806461204855794393129),(1402,132504104607790),(1403,132506990280785),(1404,63229502742570),(1405,4464621023177971605563),(1406,508960089576005661),(1407,12322934001327489499150),(1408,981902930294153331),(1409,1040451375120064627),(1410,132506654998729),(1411,14429085719),(1412,1121528813467541680),(1413,118209782341767),(1414,13651113095329265180691),(1415,1035930179346415677),(1416,8560329705972183711912),(1417,127008023060630),(1418,1540294300318351379),(1419,127005875372207),(1420,1121523315976560841),(1421,123157047746593),(1422,1080959572443103264),(1423,16712081639),(1424,16712081609),(1425,62128917176368),(1426,995415378846400698),(1427,1441187618846277664),(1428,162179173138438),(1429,59485386977857125768675234441385836614),(1430,17531343052985563827470346),(1431,279803768724200844553563283488),(1432,6863013053119621095596),(1433,842273746773524627),(1434,1612416766616059942),(1435,7627097171416228316218063256559649),(1436,10403111055),(1437,9187559539075991535731),(1438,842273747645841542),(1439,842273747646120104),(1440,1504315530608689166),(1441,16711590002),(1442,16711852243),(1443,106115557032093),(1444,106114147655833),(1445,911198831170329078187952701488),(1446,869290946692620441),(1447,123709018046497),(1448,16711852213),(1449,8855486620552029077654),(1450,9187564044322335940742),(1451,16712007797),(1452,981902930159935603),(1453,35738154893344),(1454,1288061931168702478),(1455,64383048328715367900954771),(1456,1288149352677818382),(1457,1842034374364004401),(1458,13208413748962376736809),(1459,1288077325875019790),(1460,34456489031063754745643026),(1461,120409073868934),(1462,2878011856362208878602),(1463,1612416773058781282),(1464,111230362982079015997546604),(1465,1085491215791038497),(1466,118209782112370),(1467,132506722107595),(1468,1121528812595175628),(1469,117657945956491),(1470,121510196502728),(1471,17531416866987303042629638),(1472,2877899250978160459782),(1473,26297014475871911690756106),(1474,1630356946144419851),(1475,1040455772629557383),(1476,8043712770123626758283),(1477,1040449725315375251),(1478,33853797224876791600390188),(1479,12618090910408166268950),(1480,12987016787981905813536),(1481,108203325485551235315195983),(1482,106114751733806),(1483,168780672630856),(1484,28110587807869520008265734),(1485,11142090152090762821673),(1486,15975173128199684227086),(1487,32989308641306),(1488,1121517816203444339),(1489,950373332573937807),(1490,6125540257300004097690147737665578),(1491,131953543487662),(1492,1745010702),(1493,118211392749703),(1494,409871001766641678),(1495,614085966415816462854523420704),(1496,1581110),(1497,1035933474257379361),(1498,224854087524358),(1499,1441218405574549536),(1500,14020966698481915174944),(1501,1747432393037717551),(1502,2398342468351354470426),(1503,222657211752454),(1504,123709890822301),(1505,123709018407069),(1506,11806208973589042167833),(1507,1819489987075645487),(1508,819740898450972726),(1509,1085463729074946190),(1510,932356186829086859),(1511,8486322025257252274310),(1512,896312544523829383),(1513,8486484176278274039822),(1514,981886985562406939),(1515,8080619774019407945867),(1516,28723388481),(1517,8892366577556916633739),(1518,128104447197230),(1519,106115557187752),(1520,9150670554526656102568),(1521,119850727112726),(1522,96768768565387),(1523,15975704609030874193934),(1524,118210788909194),(1525,9150670557827942441133),(1526,123313975794438577060413468),(1527,119853277642784),(1528,569508639874179046496250486899),(1529,32438948847642),(1530,1292580925569687590),(1531,127005875363990),(1532,69823804979453883109982342),(1534,1040455773166624934),(1535,7261716725888061932480330596040783),(1536,842273747377504394),(1537,8855446083207043825806),(1538,63779392602162),(1539,1040455772025577647),(1540,11437499272096421175334),(1541,127008023109782),(1542,1085491218140602401),(1543,517964540790104090),(1544,9187559539073843781747),(1545,127008760782983),(1546,74962293209700666021634190),(1547,12482781245),(1548,132505044328590),(1549,1121528813870399654),(1550,15827824379233628250182),(1551,12765664862997775466522),(1552,66528171925564),(1554,123708950970525),(1555,1049465171377447046),(1556,132503030800430),(1557,16711917781),(1558,1666395641519857714),(1559,1121528814205788361),(1560,13824811023),(1561,1499200),(1562,1711431636585504828),(1563,1540279456911474743),(1564,927843788289327131),(1565,127005875363891),(1566,1008908581582143515),(1568,927847080649941007),(1569,56826413423925238221193362),(1571,8523413693231168536710),(1572,8486466158038588162219),(1573,127008760971335),(1576,102815948431406),(1577,8855274888140710928435),(1578,12765664862997775466555),(1579,8121131123),(1580,1414163272303001629),(1581,792727003308638254),(1582,19647221496230696597069850),(1583,1504252308690165830),(1584,93469629595694),(1585,50033080901658),(1586,119857237205085),(1587,109416642148230388211515466),(1588,1080930438875078768),(1589,1013429777154179228),(1590,56826413423925238221193367),(1591,1035927977571672118),(1592,106115422920864),(1593,842269348727054478),(1594,58337570675922776699854991),(1595,1103500118286458995),(1596,132503232192558),(1597,69521278363136448215449715),(1598,1040455770549117063),(1599,127558852501670),(1600,13355960679953819361322),(1601,72844680538322124993282214),(1602,1035913683047817277),(1603,9187559539073776672883),(1604,569518312461471699435135221875),(1605,13577348635934797389872),(1606,132506655137993),(1607,121509928083591),(1608,132506252443860),(1609,1558296054712623130),(1610,97311141593120),(1611,8486321992267138031667),(1612,1630362445313171503),(1613,1121523315976298665),(1614,91282385720947998554710030),(1615,12765664863547799822362),(1616,9150422813659485626426),(1617,118208708296839),(1618,13651707627107141738546),(1619,119859250954267),(1620,1612351895497400358),(1621,106114617516192),(1622,128106460790951),(1623,15033884705),(1624,1040432131049119883),(1625,74960485185570012391538712),(1626,8560329705974331482318),(1627,13651108585133172252722),(1628,1049465171444646094),(1629,96768768655499),(1630,13355960685452182904911),(1631,896338109720951423425948680234),(1632,9150512907648506642489),(1633,1540297598853333017),(1634,1085491219280551951),(1636,34758646685478119228637190),(1637,981898531710288010),(1638,869291496381325465),(1639,123708011454488),(1640,8855364996965891448886),(1641,837769596718465051),(1642,136902889504949),(1644,927841582420713487),(1645,106115020071065),(1646,1396163716932059174),(1648,508942495779250208),(1649,13208337187767973437478),(1650,113647919167146770964578360),(1651,132504104632480),(1652,1504252308690165774),(1653,931005871798895159290219675704),(1654,8523413690482456576143),(1655,63228026216527),(1656,74962293209700666021634215),(1657,936862531476611143),(1658,199019188731946),(1659,134704335847539),(1660,96768432914478),(1661,1085491219147604110),(1662,1080970024716599343),(1663,132506251952285),(1664,517946396431958042),(1665,18136064244229308351201298),(1666,74962256293718160435380270),(1667,4169455110749015408692),(1668,11807033199941621612576),(1669,463919145969901590),(1670,6577274922),(1671,1099002567986659442),(1672,950359589014364275),(1673,1630356947285434410),(1674,927838292006977687),(1676,132504104591421),(1677,292766964819165209),(1678,34456636623030742931537938),(1679,377),(1680,1040445325121503367),(1681,132506251927705),(1682,8486430078658799058986),(1683,118209782366361),(1684,16643956851),(1685,106115422871725),(1686,8486484121854327513130),(1687,9150593986729276547159),(1688,12765664862997775507482),(1689,14630494237),(1690,69521278376647796853375091),(1691,18438258805648117498970122),(1692,1116992770998689846),(1693,856720401243530424248489656346),(1694,66497856869814173953056908),(1695,995409880751382726),(1696,842273747176317063),(1697,11437499287489785290790),(1699,1360189345201700878),(1700,16711819465),(1702,846779546565165203),(1704,118209782366355),(1705,127005875388591),(1706,932338592495231022),(1707,16712081577),(1708,2039925),(1709,1040437628540108969),(1710,8080516174183870578843),(1711,123708011577497),(1712,11437499272096421175318),(1715,8486430115490425069607),(1717,126447528566823),(1718,126456051392551),(1719,100617462005907),(1721,1837521980254511180),(1725,1008926177123631179),(1726,3394610780563317194774),(1729,72542633514826559015665803),(1730,1080969476370210984),(1731,16711655605),(1732,963872585039691799),(1735,3408064),(1736,4362469405),(1737,1396163716999208998),(1738,6125438744705404038538038238920710),(1740,1819518574713471015),(1741,1008919572671488015),(1746,8301904130713262031001),(1747,297140974715081595626671513649),(1748,224306882388040),(1749,1080983769819512859),(1751,837770148085809267),(1753,8486322025807008301102),(1754,12080971821),(1756,74962256293718159898493070),(1757,1842038771873669164),(1760,932341891634380939),(1762,932345739992227975),(1763,12470512453119216607250),(1764,213858971246598),(1765,11142342363015744405542),(1767,616566985831239838194300747983),(1769,1085494515534741673),(1772,2914878330061172637728),(1774,213858702778378),(1776,13872496542763753201720),(1777,891425031574052344718489354278),(1778,1318502717786347765770225310580742),(1779,767614100285683728870908674075),(1780,16624648692778191305195530),(1781,2029376059480614297610),(1782,2176950012070290743302),(1783,195614173428622344027323498511),(1786,222654258888719),(1787,1918673077040220094479),(1789,1842015682263474191),(1790,131956429406289),(1794,837766299459616934),(1797,1035951067315855456),(1798,1010267275345448851108805279782),(1799,7261399777570449922909246547361830),(1801,10551947481162623344672),(1802,2398310943704054120463),(1803,1657386790648553519),(1804,12282282007),(1806,29319735037954828017942534),(1807,9150404801458388541468),(1809,119853277708320),(1810,932341891634348167),(1811,96768164479022),(1812,12214525975),(1813,14630527069),(1814,96768433111086),(1815,108202661326189092844003375),(1817,27203745788116975902408719),(1819,1288129554824822810),(1820,1288129559388676128),(1825,106114953125934),(1834,100063678832697),(1835,136351656190009),(1839,1080983767806246939),(1840,7896044216647773003834),(1846,15975704552955713871886),(1853,981902378725490711),(1859,3579087224651779645480),(1861,12482994203),(1863,136905372631244),(1866,2068966728099994729561739118305286),(1869,13825851407),(1872,113643491624268673533354039),(1873,131955220652110),(1876,132506721951920),(1877,127008760193063),(1880,13208386727914703872047),(1881,14361747479),(1882,111829881506892948152139803),(1884,10469777441),(1886,11585672273262237646895),(1888,1080966172666880043),(1890,927843781712404495),(1894,1040455771018895529),(1902,16711590067),(1907,1116978477548707933),(1908,1080949679992873053),(1916,1532018),(1918,10201260055),(1921,14630215707),(1923,8117436682278578372756),(1926,14631256091),(1930,136904701436071),(1936,1085491220087267537),(1939,10470228001),(1940,74962256293718160435437736),(1942,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc021803f07e9 0x12b451686dc826f 0x4dc6538961029e 0x53e54481510f02) (w 0x1c2c0a7804509d9 0x2e243bf853b0ce6 0x118423284230162 0x1c1c220847d1586)) (q (w 0x2a022c0d90052 0x1141d7814f9452 0x11f4561834b011e 0x53a022c0290882) (w 0x2b0c1a583af011e 0x53e220802908fa 0x5444888111026d 0x24a41fb8a70895b))) (q (q (w 0x184447c44ed8e8a 0x10440b282a30a92 0x13b409b87811ada 0x1cac25689ab01e6) (w 0x1dfc33e87730d5a 0x53c002806d01ae 0x11843838bfd008a 0x18ac294834b08ca)) (q (w 0x36404780b11586 0x116014844108fa 0x1e040308d6d0b69 0xb54018806d0efe) (w 0x19f44d588830d5a 0x2440228ef8826f 0x1e0a0a7c4410162 0x13b63c884ad8c02)))) (q (q (q (w 0x10c6e080a70cfd 0x10e0348bcd146a 0x244402184ed0efd 0x10ec43d8441111e) (w 0x35c014847d008a 0x1e040a8808f000a 0x1e2a021c0d9029e 0x1c2c053c78303de)) (q (w 0x108c02184c10a76 0x10e0228ef90882 0x11f400580211275 0x23c01480430882) (w 0x10e25083f28043 0xa423e8ba31276 0x1dd41d740458042 0x15e2220c3ef029f))) (q (q (w 0x102c21d83af1352 0x10c22081210826 0x23c02288590846 0x84014847d01b2) (w 0x26dc4e1851c808b 0x2fe4418440b82d6 0x14640a8877f0a52 0x14090843b08c2)) (q (w 0x113409b811a8883 0x4dc3208042826f 0x145c0a8816708c2 0x2c422081f90a3a) (w 0x1406b840b08fa 0x8404780d9008a 0x11f448541378052 0x10ea0fcc029008a))))) (q (q (q (q (w 0x7e40908439059a 0x23c0108029026e 0x249446183f4826f 0x1b425d41f990ea) (w 0x14a40fc860f0a26 0x10ec2328463136e 0x103c090841316fa 0x10c1f98393009e)) (q (w 0x35c09b8069179a 0x11f40108045000a 0x108c05880d90052 0x112c30b4021811e) (w 0x3182021c4490053 0x2f3c3bf40458302 0x12c6558040811f 0x1400d8a63179e))) (q (q (w 0x1a42d7802102ca 0x9045a68ccc8083 0x20d45eb804081b3 0x1a45318bcf009e) (w 0x10601080050036 0x4de5eb836308fd 0x2ea20fcc02108fd 0x41c471440b820e)) (q (w 0x10ee3e988170fc6 0x184c3f289230fd1 0x14c4152854904aa 0x1aac21d87810316) (w 0x10ee00d87730e56 0x10ec220c5271a1d 0x17e418a801b04de 0x9140df80f10152)))) (q (q (q (w 0xc740bf83431022 0x7e41a78cdb13f6 0x1043bf81650162 0x8453180d7026e) (w 0x10600d800501be 0xd0a122cc311751 0x10ee078826f837e 0x9ba10dc21b0efd)) (q (w 0x6c00280d702ca 0x6c00280d71692 0x1406b816501e2 0x76c02840f18036) (w 0xf846b3820e83b7 0x14ec33e86eb0d2e 0x144fd80d684df 0xd3c13744498036))) (q (q (w 0x6c11281c10722 0x1cac20888d28383 0x14ec3398b610ee6 0x7044cb81c50a92) (w 0x14058801b0356 0xc543bf8c31168e 0x59428c8dfd083a 0x7041b383328383)) (q (w 0x59428c841d168e 0x7161d481da8383 0x1e1c33985330f15 0xd340e2853b0f06) (w 0x2c43bf80710382 0x37c6558315063a 0x2a4072804102ca 0x2d1c00d800501ae)))))) (q (q (q (q (q (w 0x3c422481310266 0x1c6122877e8083 0x5945a3812f0875 0x1406b804113f6) (w 0x35c0b287550036 0x20dc020c01b000a 0x35e2ef86048153 0x258a072c941125d)) (q (w 0x4144a940bb8176 0x22fc22e8da681e3 0x4be5108ac916b6 0x23fa098caa107c1) (w 0x3504029413399b6 0x71614d8aea8383 0x76e53180211815 0x3162110c23f0441))) (q (q (w 0x286c0a6426f85fa 0xc763658675066e 0x52a199c26d0015 0x3be21c8c05f020a) (w 0x65c11043a98a52 0x52441d87e68443 0xe2e1c587ec8823 0x107629688d10b91)) (q (w 0x10ee0a5883b066d 0x120221ec43d16bd 0x15140a44449928a 0x11765cc84768897) (w 0x1f42225c1070895 0x100c22d44bb8eae 0x14ce1968b2e8a4f 0xd3c1b487610f11)))) (q (q (q (w 0x15e60698a048a8b 0x1f5441789170fc9 0x330467045b58fea 0x1945ce45f99006) (w 0x18ec3c046118cfa 0x1f544cc863a8c83 0x2c460546dd905e 0xa0c36d47078f12)) (q (w 0x4c55846db84f6 0x289c24680350202 0x10ac2cc88831356 0x1dd60c789ce8eab) (w 0x1544296837b0c05 0x15466a9877e8a5b 0x19ea304c54b0c11 0x26e436748318476))) (q (q (w 0x2eb425584b1006a 0x10ac249848b072a 0x13141bd8a868d9f 0x12241ca45078a0e) (w 0x35bc6d74837891a 0xa8446e814890b3 0x24b437583d090eb 0x1f9c0d9870290f7)) (q (w 0x1c0e365865b1412 0x21a2461c7370ab1 0x193a1eccadb07b2 0x29541528d99031e) (w 0xfac4b348d1818a 0x28921f5cc07033e 0x18b446a89591c2a 0x237617b82de91a7))))) (q (q (q (q (w 0x87610e85430675 0x4c22a1c8b10b6d 0xfdc098c53b0dd6 0x27fc41d8b6691ff) (w 0x242e0b38c249077 0x21d2052c0a503f5 0x7ee3f28dab04aa 0x1bc433587151201)) (q (w 0x1bbc1c884088cd7 0x130c26286d31bba 0x24a6065848090eb 0x4d2020c0090081) (w 0x6940d541358012 0x6ae2ce8638834b 0xb9220bc413082d 0xb6c10642e58012))) (q (q (w 0x1a5c0a58a090c73 0xf4433e86730d96 0x32ec2d883f0925f 0x25060cf80691156) (w 0x543c4828b17ad 0x2ff4573877d0032 0x2f1c0c080f90c9e 0xc402d888d12b2)) (q (w 0x1b5a4a2c67d0d2e 0x19644348bc7091a 0x1e341fb888f1412 0xfd467d83f1112a) (w 0x1b0c1288259128a 0xbfc3a586e7173e 0x1dfc295801b0f0a 0xeac30b85291282)))) (q (q (q (w 0x53244ac61b0f06 0x6c4e08941911e 0x251629d867300b6 0xfa41ba83871401) (w 0x2c401084bf128a 0x27cc32280690ebe 0xeac004800508da 0x3034492475f8c2e)) (q (w 0x2fc24b0c88f128b 0x19cc4b0814d0162 0x2402d80690a76 0x258e44a86170036) (w 0x9ca4cbcc3d1355 0x22fc6ab822517ca 0x13041878ee7097e 0x6c00282890cb2))) (q (q (w 0x10e424080b1132e 0x2f5c442801b135e 0xfc41fb89730872 0x26c430b801b19f6) (w 0xeac44a875f0f12 0x1e42139c61b12c6 0x9cc187c78514da 0xe723afc01b135e)) (q (w 0x1d7c3bf8be5044a 0x6c492801b135e 0x1a4187877e873b 0x6c4d7815304e6) (w 0xfc41fb8a16861f 0x225600d875f9066 0x36e42b381d71b05 0x159e00d8915033e))))))) (q (q (q (q (q (q (w 0x258e00d8a930491 0x4f40ee80f91499 0x75c4b18cbb0302 0x370209ec34f038e) (w 0x4f402889830e52 0x6c1d58bcd0ace 0x1fd209ec6170a52 0x4f43bf8895163a)) (q (w 0x26bc0a982730756 0x4f61ce830f0036 0xc3e1d580050c89 0x13dc59d81090f19) (w 0xabc0cf830f0872 0x20d45eb84e30042 0x185c1d5800500d2 0x16ca1cec13d04e6))) (q (q (w 0x185c00281370042 0x2c44858940826f 0x16c5f8867316f6 0x2409b830f0a76) (w 0x14f209bc6170036 0xd9458c83ed10de 0x14f602d8d4686cb 0x60429e875f0efd)) (q (w 0xd945eb8021055e 0x2b5c3c8867d0d2e 0x185c00d83ab0a52 0x4f41ce81370efe) (w 0x1f2209bc61b04e6 0x4f645f87d914f2 0x26a4002804b179d 0x12e09b80690756)))) (q (q (q (w 0xc7c23384690525 0x10e40bf8bd7097e 0x20d44b9823f17b6 0x185c004827507e2) (w 0x12c5e781d700da 0x141d589a9026e 0xeac601423f80d2 0x66c3de427380d2)) (q (w 0x3ba477381ab0fc6 0x1cfc488878d0cb2 0x341c2d5419b8e96 0x116442388410b52) (w 0x9dc460865910a6 0x89433f8cdb0f1a 0x1d2c39f853b1162 0x263c4d385b484eb))) (q (q (w 0x10e459d819b04ea 0x1b2c39f8273097e 0x20d411f867d0e96 0x1b430b83f107ee) (w 0xeac02581371352 0x12fa0cdc22500d2 0x20d44d681210872 0x8fe1d5806907e2)) (q (w 0x32b449e893707e1 0x2f3c0eb8bcd1976 0x12c11f819b000a 0x4dc03483ab1352) (w 0x32cc3b78aba84e7 0x3b44d7878d0f0a 0x1b2c19180af067a 0x1b2c68440af8cfa))))) (q (q (q (q (w 0x1e1417f82758cfa 0x21ac42041dd83ba 0xd0c3c6816510a6 0x8458d80af03ba) (w 0x9cc1a683c9097e 0x24f4608853b1162 0x6a465681bb02f6 0x8fc0cd8cbb0302)) (q (w 0x12c30b8bcf03ae 0xd3c41a8009000a 0x1b41f883f7179a 0x4dc03483ab1352) (w 0x1ebc57e87d08097 0x26bc09e40af8f8e 0x46408980f3124a 0x2f9411281370c2e))) (q (q (w 0x3ba437880ae827b 0x1e3429d86590ce6 0x1e244d587a1136e 0x54428c88c0815f) (w 0x4f4120867f015e 0x44c08c84b917ca 0xfc41fb813701e6 0x2be02583ab00d2)) (q (w 0x24dc6018043097d 0x1a4089c3f10012 0x4f6057804b0756 0x26dc25f87a10515) (w 0xd3c41a813d135a 0x1a41d580af179a 0x66e09b804b0f12 0x1f040eeccad1279)))) (q (q (q (w 0x4dc0cd82411976 0x32ea0cdc3ab179a 0x364c3e441dd83ba 0x8fe36586ad066e) (w 0x11d423d80c511cd 0x1dba139c7890e02 0x2c7c139823f01da 0x2f5c05584230042)) (q (w 0x24c429f80590302 0x5fc0ee82250b62 0x4dc3c48bcd069e 0xfc44b986170a52) (w 0x12c3228221005e 0x33ec4478005106a 0x1a41d580af0336 0x16411d87c080b3))) (q (q (w 0x75c0fb805080b3 0x2ae0628a2680a3 0x12fc211819b8f02 0x2bc02c813d135a) (w 0x20d41a7804b0f12 0x4dc1d58069179a 0xfd41a7819a8097 0x12fc21184390f12)) (q (w 0x1661d5813709b6 0xeac02c812107e1 0x2be1d5811280b3 0x1e043c8861b0959) (w 0x44e02581370efe 0x4f60588659132d 0x1e241878a45175d 0x119c4d7813d0892)))))) (q (q (q (q (q (w 0x223c09b84c109c6 0x10341fb883500b2 0x44c1f889730c36 0x3b40b9413d8756) (w 0x2ebc17b89af0272 0xc3c29f8b1f0386 0x8423284390f12 0x694294813d097e)) (q (w 0xfdc4b9861b0c2e 0x14447811307e2 0x16402581370756 0x301464b87088227) (w 0x2cec3a78d290b86 0x26a421c89730ee6 0xeac41a83f10c36 0x4e621181370c2e))) (q (q (w 0x108c5138aa90f41 0xc3c4a484650f12 0x8409c80af0086 0xd3c0898009000a) (w 0x4dc1d5883507ea 0x2444319402180b2 0x8425f8bd70982 0x20d41f883f700b2)) (q (w 0x37c07740218756 0x121c0048005026e 0xb45a4404382a2 0x240148bd6805b) (w 0xa401680428053 0x223c243891109c2 0xa60a88021007e 0xa4016c1510781)))) (q (q (q (w 0x26dc4658a06807f 0xfc4928f270087 0x14a45fc40298052 0xfe0258137000a) (w 0x19f434b86771939 0x1dfc447861b007e 0x544010805b0096 0xfe09b80290c2e)) (q (w 0x16626f88cb169d 0x16425f84a10a35 0xeac0a88029007e 0xfe71488828053) (w 0x35b429e40598f12 0x14a45fc867d0d2e 0x1dfc09b80050c36 0x2be30b80210096))) (q (q (w 0xa4010805b007d 0x8609b80af0f12 0x1e02014c0c51105 0x4dc30b877f1296) (w 0x12c010811901e6 0xfe12b82a48043 0x21642a481811951 0x16c533404b8c26)) (q (w 0x37e1488cf6815f 0x44e1cd81e71a25 0x4de654872d0c59 0xaec30385c10541) (w 0xc2c164864a8273 0x1b0c5db88bf15d6 0x29843c5413d8e96 0xd5458a8e328337))))) (q (q (q (q (w 0xe7c5c241a5924e 0xb7c01d82e083cf 0x27b414c89aa83ef 0x74416b8de48443) (w 0x340417386c30d5a 0x8fe08f874b0cfa 0x206411f82fb16b5 0x1f946d581fb0182)) (q (w 0xc140f6862883f7 0x201c15f879e83db 0x9ce0ae87d8847f 0x26fa145c4c1181d) (w 0x20dc3bc42998b12 0xd543bb842b13a2 0x14ec38586ff0ce6 0xd54566853a857f))) (q (q (w 0xc7e62987d4861f 0x243413f838315bd 0x1b0c38a8a09066e 0x261445389fe8647) (w 0xe7635e8a5086cb 0x220a1d5caa70c09 0xed432c43c19862 0x14ec37583f907be)) (q (w 0x52c03184fa8793 0x8945e387dc8893 0x2e743a485aa88cb 0xd641f14467845e) (w 0x212c1f043e380c6 0x41c3ec446991fa 0x21d422444758fde 0x190c26244a19356)))) (q (q (q (w 0xf741ef801306f6 0xdee1c88101094e 0x222c4248063018d 0x131c31740c78722) (w 0xff420084a087bb 0x14ec385867307f2 0xbec0d682348943 0x27fc31d889b05f2)) (q (w 0x68c1b78546894f 0xdbe460817e8347 0x17a2256c75314f1 0x137c47b44b982a2) (w 0x16bc0a885bf1782 0x121c28c84871e4e 0x104005448782a2 0x27c405484828083))) (q (q (w 0x16fc1c2838d013a 0x14742d78d231782 0x14d204ec51909be 0x1304054c1510e96) (w 0x54428e851907ee 0x24246d243858f22 0x120e0a88487155a 0x3c8424188af1649)) (q (w 0x54428c83850a3a 0x238c7628ba8870b 0x136e0c082a48907 0x244424380cb0081) (w 0x7c0e14041870a 0x10200fc0ef090a 0x29a020c487019e 0x6fc5a340a79c56)))))))) (q (q (q (q (q (q (q (w 0xe144888343067e 0x121c0a8804101de 0x223a065c88f0083 0x33e02081510a3a) (w 0x1f821c2cbb3103d 0x54428c427384e6 0xb601680ca890f 0x2492270c0411249)) (q (w 0x2f02016c041005a 0x309428c80991602 0x14d617f89e489f7 0x54429ec9cd0835) (w 0xcac29045679146 0x26428c432b94f2 0x41c2b380b10656 0xb43c581510f06))) (q (q (w 0x10446689251a46 0x1b9204cc0410f0a 0x108c3c18c5f0b8e 0x3442428481069e) (w 0x1e2c3c380990f02 0xfdc0168041119a 0x2662278820805b 0xb6020802d111d)) (q (w 0x2492220c5ef0881 0x104227c8cd1216 0x7e2016c0cb005a 0x2f04020c9a306c6) (w 0xb406743638a3e 0x33e2ef8602805b 0x13ea2b3c5a10c09 0x54428e84e10c36)))) (q (q (q (w 0x1472016c0cb005a 0x2e7433e40cb89f6 0x24fa27dc22f09c3 0x18122d0c9ab160e) (w 0x16541a245b3857a 0xb4c35886b3060a 0x9fc1408626868b 0x12243a84281868a)) (q (w 0x214a1a2c4270bca 0x36a46b9847906f2 0x8f419d442789a6 0x16c54582a48b2b) (w 0x16fe33e88830d5a 0x90454d855f043d 0x170608089aa8abf 0x171e008801310d5))) (q (q (w 0x17a601d803d1a19 0x1ee43f781611029 0x17be0d98b9a82c3 0x18a605f847312fd) (w 0x16de38580b10b6d 0x346a056c0ad0efd 0x2e3c40e467785fe 0xf661ec88828cff)) (q (w 0xcda359c2fb1411 0xcd43bf46bd844a 0x1b263648498866b 0x1b9640e8cef100d) (w 0x1aac37e813908ed 0x166c60e4139909a 0xee422e447797b2 0x1bfc1bc8013006a))))) (q (q (q (q (w 0x2b6c4d588830b9a 0x16642de88150a76 0x11767438d1a8027 0xde41af86d10989) (w 0x173443486ff141a 0x2f2c3bf435f8a76 0x52c01e830e86f3 0xff44f1849f00be)) (q (w 0x19d437e86e91372 0x18b42e688690186 0xd54685867d0ee6 0x16f642788148b37) (w 0x19fa1d6c0fb0759 0x1bf41e686fd0272 0x19fe56b8f28879b 0x2b02374c48f08ed))) (q (q (w 0x29cc6b946fd818a 0x1c061af87551496 0x5e2394c0b11105 0x2aac3aa41798476) (w 0x26e424f423b902e 0x2e441aa8063144e 0x1d2c38a87c5100e 0x1234247853b0dd6)) (q (w 0x1d2644189ab006a 0x1d464008637104d 0x11cc31489db1721 0x1f143a488070802) (w 0x14ec375874b0e2a 0x231c24f4629891e 0x1d262028868893f 0x1dfc4198b9d0f09)))) (q (q (q (w 0x33bc3e747538cfa 0x4fc145851e8ebf 0x4fe2158151144e 0x4ba145c6f11a75) (w 0x1f16410851f85fe 0x201a41ac8f90fcd 0x1b1a41bcb910ade 0x2fd45b346698cd2)) (q (w 0x1c0e11387029083 0x1e0c17f8f030e35 0x213e5db8bba908f 0x83a1fdc65107f5) (w 0x2f023a0c2110e82 0xf5c257456b8ad6 0x2c45fb486f8cb2 0x129a445c9ab10eb))) (q (q (w 0xc2c1d544a784aa 0x225648b87d08757 0x178417c81d50325 0x1b645dd86830ab2) (w 0x194432186470e6e 0x1e020eac22b002a 0x2c45fb859d094e 0x1ab43ca87850efe)) (q (w 0x2b0433e80550d86 0x129e3c181070e96 0x1fe43eb82ff1309 0x129e4b084a69147) (w 0xc37a8e290869 0x7f464982c708aa 0x18c3bf8bf70736 0x2b041738e130162)))))) (q (q (q (q (q (w 0x19cc1c88783020e 0x129c6c7853b11f6 0x2a4221ac78b12c2 0x212433686b91876) (w 0x229e0d68668894f 0x129a1b2c2ff06c9 0x245c3e544a790ea 0x21d63f587db100e)) (q (w 0x23063f4890512d9 0x1e1a463c90b1941 0x129c3bf4435886a 0x29c2465ca61094f) (w 0x32ec19948e39a7e 0xcdc058822511ca 0xc760cf86cb063a 0xcce3f0883f1201))) (q (q (w 0x232e3c188cb0f09 0x1932472c1db0869 0xcdc52a8ea1036a 0x1b2c356884d0616) (w 0x1c6456981010bd6 0x131c335826b0e3e 0x1e243f0883f0666 0x238c4ca426b8fd2)) (q (w 0x26bc20843338826 0x1be440d4411994e 0x1044691879b13fa 0x9ac2098333069e) (w 0x1fa43e38905018a 0x1e2421a861d0fb2 0x1bf43c0426b9196 0x239413588cb0f12)))) (q (q (q (w 0x60402d895884d7 0x1e2a199c54707e6 0xd3c21b426b84d6 0x9ae4b0826a8823) (w 0x15421ac88b0efd 0xdc1198dea886f 0xb9c56082fb05f2 0x9544f689871bb2)) (q (w 0x193608387d7105e 0x3792335c26b0f21 0x222c74d46f98466 0x1bf63c1810705ce) (w 0x1bf43ea891303f5 0xbec37c41fb84d6 0x1be63c082750c76 0x7ec173805f00c6))) (q (q (w 0x9ac37e87830c9a 0x19360b3851883f7 0x7ec40383650f95 0x1e2c37e8783020e) (w 0xd960ed883e83f7 0x1c6617d81cd1749 0x21fc476822f0586 0x222c36586970efe)) (q (w 0x41c14a852b0cfa 0x1e0c13587950f22 0x168c3f0471f8f16 0x206e1b287e9120a) (w 0x76c3c48a0f0f01 0x7ec3c1810711f2 0x1e1a0fdc78b0e3e 0x10ac29d870b03fa))))) (q (q (q (q (w 0x7ec3c1802d0f12 0x223c0fd484d8f16 0x238e48588cc9197 0x232c42688e582a6) (w 0x251c652484d83f6 0xb43c488f91ac2 0x3143c1878104aa 0xb43c4884d0f02)) (q (w 0x224456041fb83f6 0x7ee0fd8784909b 0xc8e20083230b55 0x2ca237ec6fd0f15) (w 0x347436686c70182 0xe6c1188233058e 0x241431d89ff14d6 0x1ab436587e90f8e))) (q (q (w 0x232e33e86750722 0xb9c03186f90f29 0x19f433a83911196 0x19ac37e878b0f0e) (w 0x1f920fdc1fb0a56 0x21343c0466b9036 0x1e2c38f81fb0f06 0x195c51041fb8f0a)) (q (w 0xbfc4408af3149a 0x19f436581070f0e 0x1e542958d8f0e72 0x1e2c13587830f22) (w 0x113c44781fa84d7 0x7ee3c2826b03f6 0x9ae1fc84d30a21 0xb0432981470a1d)))) (q (q (q (w 0x944168814784d6 0x26bc26a89e487f3 0x213c08f44d58f62 0xeaa32bc0611b92) (w 0x2d6c3ac849b0612 0x177c482874b1182 0x1cfc19143ab8fd2 0x1f42f08b0c8647)) (q (w 0x372432186d91356 0xbec3a6864b0ca6 0x100c202806100ba 0x29b46c782c30592) (w 0x1786670828509f6 0x1742142c4010509 0x8cc33445ff8bfe 0x842334c2fb05f2))) (q (q (w 0x35ca01dc1930076 0x18c38a8bb504d6 0x220c1ec874b1356 0x8c41198dee8df3) (w 0xc8a37ecdd91106 0x13ea191c6c30d66 0x31409c46b380ca 0x1c7e12b8e328273)) (q (w 0x1e0a40dc2bb16b5 0x13543f0484d8a42 0x279475e44d58fd2 0x196c1128b170efe) (w 0x213e4d7867d117e 0x279445148cb8982 0x2d6c32d8e1f01f2 0x130426a89af0cfa))))))) (q (q (q (q (q (q (w 0x15bc3f044d59196 0x1944ac48a38fd2 0x366c4ac48cb900e 0x1a5c45188cb0ade) (w 0x1dfc3a5867d0e2a 0x2b9c3c488ab0302 0x228e2948ac70ac2 0x1be2455c83f1181)) (q (w 0x232e3eb8825018a 0x21d4465856f1129 0x22ac3a586c30e2a 0x14a456388a30f12) (w 0x8c5658a5a9147 0x8e1b38c070efe 0x20de2b78837105d 0x20dc4128ae11041))) (q (q (w 0x1c543b280230f12 0x2092011c5290e96 0x21d42da8b9115c2 0x1d2c36187150eca) (w 0x135427188a30046 0x1952011c4c103f6 0x130401182730a6a 0x11f623e82ae8047)) (q (w 0x135648a804f12cd 0x12fc26a804900dd 0x301c0ce80f308fa 0x12629481a31116) (w 0x234c29ac0151105 0x2eec12c86571b92 0x47c5db898d149a 0x1d2c36181cd05fe)))) (q (q (q (w 0xe4c56884d484b3 0xd3c23e87ff097e 0x301c0cf804901e6 0x1e5412c877f1116) (w 0x1bac0fd80230a52 0x35cc28740238a76 0x40c0a28a750093 0x209421b86f904d6)) (q (w 0x19cc3a58715100e 0x3dc1b848378a76 0x20dc12c877f180e 0x1e0c29480230f12) (w 0x158465a8b048047 0x8e2948023158e 0x1f5c3e1825504dd 0x72c11a40f78fd2))) (q (q (w 0x1b9c4c681b30566 0x9546ec82ff1166 0x21d42ce87e90fae 0x966011874b0d86) (w 0x1f843e383ab0c75 0x28bc164823486e3 0xeae2ef88b3176e 0xf2408180ff03a9)) (q (w 0x19435b895900aa 0x1c5436184f50756 0x19f434b874b0eca 0x9641b88895023e) (w 0x1b0c2ce852b10ea 0x832011c0230e96 0x194117832310a2 0x1fa4412882f12e2))))) (q (q (q (q (w 0x1f9212cc77f100e 0xa163ed87e1050a 0x3fc11781d512b1 0x13d449783c90206) (w 0x14ac03284370d6e 0x1d2c38a867d0d2e 0x7542f0880283ab 0x20846cd84fa83ab)) (q (w 0x1dfc12c828503aa 0x8c294852b0cfe 0x372402a86c683ab 0x3040d6864b0d02) (w 0xb6460482fb05f2 0x244c18f863b13fe 0x1d2c36188030faa 0x22ca12cc7730d56))) (q (q (w 0x2e4431b84590bfe 0x1cfc38a86c309ea 0x14ac12c874b0eca 0xcdc12a8668850b) (w 0x33043e585f913d6 0x1aac3a586c3050a 0xa1629582590ee6 0x95418fc66913fd)) (q (w 0x1f444778a6b0c76 0x1e543c18259050a 0x1d2c3b986c30d56 0x8e295802303aa) (w 0x1e0447780c50a41 0x8e447802283ab 0x13d436c84970a1d 0x6c4363425984d6)))) (q (q (q (w 0x1a1c6dd86051812 0x177c5178a1d04b2 0x30cc3e481b184aa 0x1d643b287730d56) (w 0x1fe43f5874b0e2a 0x8c3f8852b0fb2 0x1a140c94023911e 0xa160308df51b2a)) (q (w 0x180c16483810e65 0xee42ef896d09a2 0x1f841b285cd10d2 0x1d2c3ac859d0a56) (w 0x842bc800a8647 0xa1445f4371970e 0x4b425f4285925e 0x222c1f5834f01e6))) (q (q (w 0x14ec37f8021180e 0xa1474a88d2825b 0xa160e682c90586 0x2c5456d80c31166) (w 0x4b43bf8333069e 0x1cbc2b783f70982 0x1a5c365852b091e 0x1bfc3a587150cfa)) (q (w 0x1e5419182950a76 0x14a401183710f12 0x2e32096c78d03f6 0x218405981e90bc6) (w 0x2414434863b13fe 0x14ac3f083650f8e 0x123c09c87808167 0x1dcc0ed87890273)))))) (q (q (q (q (q (w 0x2cc0ed878903aa 0x1e5433e86cb025a 0x1e0a059c0230b3a 0x8bc536827f0e32) (w 0x19fc3c8877f19c2 0x19f434b852b052a 0x75629480b3025b 0x295209cc1390ee5)) (q (w 0x4e43e888ef04aa 0x1aac0ea866b0f2a 0x2cc28987890ee6 0x2a011c0230a52) (w 0x8a059c19f10b2 0x243a011c785111e 0x1b0c07c82fd0442 0x185c0fd41398e96))) (q (q (w 0x3040a640238046 0x40b1819083ab 0x2d8c32586f70d02 0x1b0c19882310466) (w 0x629d86ff0e96 0x58e4418dfb1355 0x58e0b180c11235 0x1ada16ec2dd0549)) (q (w 0x11943bf864f016a 0x2f1408f8225162e 0x3fc3e18d230f5a 0x201c21b80f90206) (w 0x2d63a586c30fd2 0x8c26084df109d 0x10e44e542fd83f6 0xc8e06885170902)))) (q (q (q (w 0x33140058cb10efd 0x10e424080b1029a 0x89428b88f51922 0xc8c3bd82cb15d6) (w 0x14ec33985290346 0x331460a877e8347 0x11cc5a0432380b6 0x16b42d883231106)) (q (w 0x14ec375851707ee 0x15243a58759019e 0xbf40d187891486 0x8c29480b5191a) (w 0x1acc41740b583f6 0x3b1427d40cf900e 0x195c4d541a38fca 0x19cc3a586c3029a))) (q (q (w 0x286449942fd8a76 0xa1400a89588663 0xcc40a580ff1166 0x1dfc06781a305fa) (w 0x19cc34b80b50cfe 0x1d2c29d867d0d86 0x30cc29482950a56 0x83a05ac1fb0c2e)) (q (w 0x33e3f28ec5045e 0x1d040a081cd18b9 0x33e33e8697019e 0x68e0c08ad70aed) (w 0x14a433f877f019e 0x1f640d18958819f 0x1dfc34b80cf1882 0x14a44b0867f0cfa))))) (q (q (q (q (w 0x2d60fd8617016a 0x2d4067cc8d0e79 0x4b205ac1fb0046 0x2d661980b50a52) (w 0x137c28d83f71c2d 0x5444b0879102a6 0x1dfc619874b0e7e 0x14a405a89610cfe)) (q (w 0x7ec30b81fb0046 0x47c17f8702816b 0x387c09c8780825b 0x26bc05a8b5b120a) (w 0x26ac38f87da8347 0x48c29086cd1106 0x348c3b78903050b 0x7ec25281a30f02))) (q (q (w 0x3da0d1c0b50046 0x240a07bc9af1842 0x1e5415d82850c9a 0x16d407b84df0f02) (w 0x1d2c33e86c30cb6 0x8c0fd84a50346 0x3de0fd8617016a 0x25d413c807b1a05)) (q (w 0x387c0d980f904de 0x19cc4d78b5b117e 0x68e33e865b0a76 0x7ea07bc0f70f09) (w 0x33e01180f7019e 0x1f92137c0b50f01 0x26bc09c87e91842 0x231c46042858efa)))) (q (q (q (w 0x3dc28987890046 0x33c13782850a52 0x198c16c4285816a 0x1e2413780c5050a) (w 0x3dc29480cf0a26 0x33e3c281fb0c2e 0x1e2406286631099 0x33c05a8781005a)) (q (w 0x4416d8ba881ef 0x1a041da81910b06 0x1c446a1864b09b2 0x36ec35582bd08aa) (w 0x1b344ea8c050e76 0x162418183050ee6 0x48c2ef86011406 0x24943fa858504aa))) (q (q (w 0x258407b87d90ff2 0x14140fd84a50a56 0xb43c480c50046 0x3de05a80cf0f02) (w 0x1e1c3c882ff0001 0x1e0c126802d0f12 0x1dcc36686ab1b26 0x198c06284a50a56)) (q (w 0x1e243c080f712c2 0x2d40fd80cf005a 0x8c067892511c6 0x34b469240018f0a) (w 0xaec535831e8047 0x209c3e982550c76 0x1dcc355874b0d86 0x29a40838630816b))))))))) (q (q (q (q (q (q (q (q (w 0x174430240cf903a 0x1d643b284970936 0x177c3a5886d0e7e 0x1fa43f287e30a96) (w 0x19642c6840881ef 0x1b5436b82590c5e 0x48e34f86a10d46 0x125c4ef83b30cb1)) (q (w 0x2304302830b1d0e 0xa5415d89ff16ca 0x1714041812304b6 0x1d3c39c8bb70a5a) (w 0x1b2c45887590e56 0x1d2c3b98d8f0b3a 0x19f42ef853b1392 0x1fa43f1870901ee))) (q (q (w 0x28bc1fc85c481ef 0x72c2c785808247 0x51c2f382d083f7 0x2e421341238246) (w 0x354416886530f12 0x1714313824b04a2 0x179c11a424d852a 0x8046e2800b049a)) (q (w 0x6cc11287730e9e 0x9440c288d2849b 0x2e7c373810301fe 0x93212cc77f12e2) (w 0xa5409188070042 0x2d6c0d987730e9e 0x8d2091c11f05fe 0x48c3eb824d8566)))) (q (q (q (w 0x6cc0fd82590402 0x1bfc45887650e72 0x363c08f80cf16b6 0x20ac29d874b0a46) (w 0x407b82ff0b3a 0x6745f58e04819f 0x67607f89528247 0x48c3bf8ded173d)) (q (w 0xb24312858703d6 0x2d6c3b282250586 0xa24006874b023e 0x14b4464412385fe) (w 0xb245178c6f0fa6 0x134c26882bb0586 0x2d6c3ac87650e56 0xbfc3a587730bb6))) (q (q (w 0x33c2ef81230bbe 0x36a2067c00101ee 0x29942c4812381b6 0x20ac417899d04df) (w 0xa163a587650e7e 0x209c46485230a59 0x134c26881eb1842 0x177c5db85db0c4a)) (q (w 0x47c45981b3050a 0x1d643b2872b05fe 0x33c3a587730d86 0x2322067c00101ee) (w 0x6cc56e80f788aa 0x27945db852d145e 0x1d94395873916b6 0x47c4e486c30eb2))))) (q (q (q (q (w 0x1d2c3b98d8f05fe 0x1f84412881f0bbe 0x33e00080cf1c16 0xa160e581eb0b01) (w 0x8d60d982c10469 0xa5407c830105a1 0x1eb469181a30f86 0xa1412c8201046a)) (q (w 0x2d6c0d9865b0e72 0x47c291867d1b1e 0x441587e905fe 0x19e212cc59d019e) (w 0x26bc34f86250b1e 0xaec1648d2304b6 0x2b7431742c182de 0xc2c22989df0b1a))) (q (q (w 0xb045ad896d0c0a 0x1ce45db85c50106 0x1b0c3ac87650e9e 0x1d2c3b98d8f1392) (w 0xb062ef87e30e12 0x19cc0d183230be1 0x1dec28b8d230a76 0xb2c26086250b0e)) (q (w 0x2d6c4f28765044a 0xbfc2ef874b023e 0x406782590582 0x248c4af8964819f) (w 0x2b2c240834f0846 0x5dc3b4878901a2 0x5bc16485910b26 0x181444f8bb7120a)))) (q (q (q (w 0x1b0c3ac872b0e9e 0x21b43a587730a96 0x5be2ef87e30fca 0x148c4e4852d01ed) (w 0xefc0f58589104e 0x1cac0d982c30c4a 0x2d6c4f287590eca 0x177c3a58773023e)) (q (w 0x33c3ca816f05fe 0x1eca067c7850002 0x2e4207bc79d1a46 0x61c44d416f86f6) (w 0x68e4b983f2830f 0xa2212cc0cf0c2d 0x8c46f242c181aa 0xb466ec805f0466))) (q (q (w 0x1dfa16cc91f0f11 0xc0600582fd9172 0x2da2182c09b1049 0x63c12f431f80f6) (w 0x1bc46c98a55020a 0x1f8c3ef87c7120a 0x12c20c7c0cf0002 0xe6c64982c7150a)) (q (w 0x52c007870b00be 0xc8e4d5853b0ce6 0x104c60c886519f5 0x1c3468e82a08663) (w 0x97c0c3864a8667 0x40419980c11bba 0x131c2d04187820a 0x59c4eb836284bf)))))) (q (q (q (q (q (w 0x21d43cd825f0fc2 0x26ac19180b1016e 0x27fc4d7830b030e 0x1f7c3e38905176e) (w 0x1dcc35587e90fc6 0x211c000874b0d86 0x2462067c0cf08da 0x1f3a0c3cbd5020e)) (q (w 0xdc0078b81018e 0x52c5cf822100f6 0x61c4d589ed149a 0xbfc459876f01c2) (w 0x14ec339846d019e 0x31e423874b0d86 0x33e3f48bb7031d 0x1e2406781871c6d))) (q (q (w 0x1b0c33986ab018e 0x211c3a5853b0ee6 0x190c5e3813c818f 0x1b0c5db805d1bea) (w 0x96406340cf8e96 0x4f602d814a818f 0x21ba063c0c70f09 0x1fac173853b0e16)) (q (w 0x249c06186ce830f 0x19cc3bb835513a2 0x14ec38586ff0dd6 0x96644780c6831f) (w 0x4fc22c814311fd 0x303c49389d10eee 0x20ac40e880706aa 0x1c2c37f86730f12)))) (q (q (q (w 0x1e3a09fc02d0a76 0x122c2e843238002 0x303c26084868667 0x3c343c5802d0f12) (w 0x22a21b1c259018e 0x18c02f8d0b0926 0x1e24258830f0286 0x324c1cd89b9005a)) (q (w 0x50e016878906aa 0x56c30f832f1915 0x124c1ff415b90aa 0x159a1b8c02d0f12) (w 0x11ea1bdc2c30bd6 0xc3e1aa830f0952 0x14ec38586eb0285 0xc8c3ca8e8b0f0e))) (q (q (w 0x1d8444c4143818e 0x7b41bd83530926 0xbfc5798a9115f6 0x1b0c49f842d0f06) (w 0x196c3a587650eb2 0x187c59b41ed8cfa 0x56c24984070b4a 0x1e240f684cd0996)) (q (w 0x1d2c3ac873f02ba 0x1e442a583d5005a 0x1e5474589610286 0x50e063832306c6) (w 0x2bec387845902b5 0x1d6439f837101ba 0x1e2a06ec54b0e96 0xccc43641438286))))) (q (q (q (q (w 0x1cfc3f28ceb06e2 0x1e243a587650eb2 0x3743c8415b805a 0x2584252815d02b6) (w 0x40a180c702aa 0x37619187950bbe 0xb0c249848b0d35 0x152c6f0886d113e)) (q (w 0x37440187db15e6 0x1b0c3c485df0646 0x2584016874b0eb2 0x50c30b8795018e) (w 0x31c12c892511c6 0x3764dd8a9c818f 0x2c7c063c0c70f09 0x50c6fe8bee8287))) (q (q (w 0x8cc19b415b8f1a 0x1f5417f8a7882bb 0x1f7a0f6cdab0fca 0x2b8c3ed42598ec6) (w 0x57615b815c8647 0x27a20eac06303a9 0x1e241eb8a310846 0x1bfc3b189271106)) (q (w 0x341ca43338a76 0x235c63d837308a2 0xafa1b1ca31090a 0x5141b187890186) (w 0x2c8408083330162 0x19cc38583fd0892 0x1f6c263853b0ec6 0x131c31842bf8fc6)))) (q (q (q (w 0x31c15f810705fe 0x172c418817e8667 0xdc6058848086c7 0x7343388b070895) (w 0x131c17f83630efe 0x150a1b9c7891686 0x1dc288837b8162 0x1e243fb837307ee)) (q (w 0x41c17f875d098e 0x31c0ad83330f06 0xdec03b43338f16 0x190a03bc4011722) (w 0x141c1ac82c70722 0x2a1c32c839b0ce6 0x1f6c191853b10d2 0x41c12f43738fc6))) (q (q (w 0xccc0ad837306f7 0x1d441a98a0c8703 0x2fc32886d91ae6 0x292c2618039001e) (w 0x28dc62a8ac105ce 0x1bfc3858373020e 0x56c1c087890a76 0x15245ab400f8666)) (q (w 0xd4e17f89c71442 0x3c3ef884b1032 0x1d8a007c333018e 0x16dc6be43738646) (w 0x131c03b81070baa 0x1de1b9810705fe 0x22cc424831f1521 0x8c436586750cb6))))))) (q (q (q (q (q (q (w 0x267445b876b0466 0x200c4b782ff1d46 0xccc1b9829500ee 0x3e3c6878b001e) (w 0x1f7a03bc13b0b71 0xc8c12c4233857e 0x8ce11980c684b3 0x41c145825f0f11)) (q (w 0xafe29d870b0ce6 0x108c3cc431f8466 0x1e2421788d08667 0x30b42e485dd0666) (w 0x95429181e7050a 0x205c3fe87cf1bb2 0x1d3c3558233063e 0x31c6c787390ee6))) (q (q (w 0x128c2a6841c83cf 0x2b740588e7b018a 0x1bf405b852308b2 0x2064434865904aa) (w 0x205c42587fd0f9e 0x1ce40f38259057e 0x1dcc6c7872b0e9e 0x3c0ad80c70bf6)) (q (w 0x1d5c6e389e883cf 0x35cc23c423388da 0x8cc3c48355018a 0x75400186510dea) (w 0x1bfc1638ae90722 0x14ec1cd87150ce6 0x1f8c3ed87c70e96 0x1e2215fc37b0467)))) (q (q (q (w 0x8cc15f831f8eba 0x355c6da8dec8467 0x88415b82b31686 0x1d2c36182ff1166) (w 0x1ff429d867303aa 0x8ce11987df0f9e 0xc7c119837b04b1 0x206215fc23304b2)) (q (w 0x8cc12c82bf0a3e 0x56c06385fb03ce 0x1b22007c78d001e 0x13042718b91135e) (w 0x79e032846682b7 0x10041f08a7b0dd9 0x245426a83ce8467 0x1e440ad823300b6))) (q (q (w 0x67c603834f08fa 0x56e06385650a52 0x3b0417f88330d19 0x50c0ad877f00ca) (w 0x79a0cfc00f0f06 0x56c3bf819f0802 0x184c0a1800f0a92 0x2ed4024415b818e)) (q (w 0x1be413580498186 0x79e17f8498833f 0x10dc3a58715033d 0x56e3c1815b0f12) (w 0x200c3a586c303cd 0x185c3c1814302b6 0x152409b415b801e 0x7ec0d98146833f))))) (q (q (q (q (w 0x1dec291811f1166 0x1b0c38a8d8f0e72 0x1e0c2e9878f0e96 0x52a0a3c0c702b6) (w 0x1c541e488830092 0x12629d86730e96 0xbfc37c81450e35 0x1e0c0a387890092)) (q (w 0x148c0fd82348093 0x1e1a0a3c11f1166 0x1e3400786170092 0x1946b689588093) (w 0x7ec0d9824c82b7 0x1e3c08f88b30a46 0x16743c0874b0d86 0x56c3bf41b38402))) (q (q (w 0x1e0c33e86970366 0x9546ac85c482b7 0x56c40087cb0a46 0x1ce43b9874f0f06) (w 0x12406381431b1e 0xb445da814a8287 0x56e29d867303aa 0x40c03082fb1bc9)) (q (w 0x57429b84fb14da 0x2a8a0d9c74b0d86 0x79e518860f0846 0x672119c0490f01) (w 0x7dc15b82b303c6 0xbfc459898d14f2 0x196c3a586c31bb2 0x14ec33981d50cfa)))) (q (q (q (w 0x8cc3c1819d84aa 0xacc1c7835283ef 0x66408f88b309a2 0x1b0c0fb87db1006) (w 0x31c0a182330e96 0x116422e84a28287 0xddc51e8b3a83ef 0x9ac0ae8b9103ee)) (q (w 0x1b0c2fd84fd0fca 0x1e04236874b0e2a 0x48a0fbc781033a 0x574137423594ca) (w 0x1f6c4018199023e 0x1b0c3c081f71002 0x3a0fbc74b0e7e 0x7cc541424d8c2e))) (q (q (w 0x13ba12cc5191482 0x14644e680cb08c2 0x9be05881f30902 0x9bc54181690195) (w 0x242065c53b0ce6 0x32c15fc789018a 0x26b2065c01b0f02 0x7cc242851906ce)) (q (w 0x6bc57242d18162 0xa9402f80ff0667 0xf0444189ab1ac2 0x1aac12a852b05a2) (w 0x14ec33981d50ee6 0x137c52043538196 0xd4c16889ab1872 0x642168c7830196)))))) (q (q (q (q (q (w 0x64632386831862 0x3fc6a18011035e 0x220c4d586ab006a 0x31412a86cd0ee6) (w 0x14ac16887890f06 0x32c30b801b0f02 0x3f607e87b48197 0xb4642989011095)) (q (w 0x108c0fe80a71029 0x2c429d870b0902 0x1ffc26381ee814f 0x120405384230ffa) (w 0x14ec3858be30162 0x3872053c0cb0f06 0xf640ea85c115d2 0xd438a86730fbe))) (q (q (w 0x14ec5f185bd03e2 0x31444189ab0e96 0x2ec406580a70f12 0x7be065878c814f) (w 0x1d6438a81b10f29 0x1dcc355874b0eca 0x180411b41b18a56 0x2564446818303d2)) (q (w 0x1546e486990dce 0x6c43c141e980ca 0x2acc4b241b183de 0x1d3c3ed8255100e) (w 0x95450e41ef8ee6 0x3140f7878883fb 0x6420f7c1b10162 0xd407f82bd0022)))) (q (q (q (w 0x220c4d586cd054a 0x9543b986ab03de 0x14ac0d888070fb6 0x12020c8c0a70c2e) (w 0x9540d8c60f10b6 0x21dc3bd41ef8fc2 0xce019879686a7 0x183c24080df1551)) (q (w 0x14a446f83530066 0x1dfa019cb13147e 0xc9c12a803303d2 0x19cc0ea867d0d2e) (w 0x7bc3c187890a76 0x2c406280b70f12 0x6443b9874f0196 0x3fc19982a48067))) (q (q (w 0x1e0c065c2551ac2 0x220c4d586b700be 0x19cc29581d50066 0xce3b986ab0a76) (w 0x2c406281b10f11 0x32a06fc7db04aa 0xa9401a80111862 0x95406f88831356)) (q (w 0x1aac3a780330fb6 0xce0c8852b0ee6 0x37e3f088391931 0x2ec405380330c2d) (w 0x244053c8910067 0x220c1e588688323 0x7a60ed80328363 0x1fa405d80430f35))))) (q (q (q (q (w 0x16fc4b382550302 0x220c355805b0f1a 0x2ee3c480210ee6 0xd940d8c5450361) (w 0x141401085bf04aa 0x6440f480330176 0x5ac34a40bb814e 0x104c27641ef9326)) (q (w 0x1e340f7854507e6 0x7a4019888300b6 0x2ec3bf80a70322 0x9fc35a82d283df) (w 0x73437385ef1bea 0x124412a8d6101fe 0x14143c4883f091e 0x26ac35586970362))) (q (q (w 0xc9c3b9867d1106 0x1dfc05381e90066 0x46a05dc1ef0176 0x7a601980a70b5e) (w 0x21dc2ee897d0f61 0x1f942c48e610c1e 0x1d942df855f04aa 0x14a40ed80210e96)) (q (w 0x6440f4878d0362 0x64601980bb014e 0x9fc32186af05a5 0x3fc6a186e7035e) (w 0x1843c182551ac2 0x6c424881910efe 0x76c3c481e90f1a 0x29c44189ab006a)))) (q (q (q (w 0x2ec2fd87730d56 0x185c5d88033064e 0x7345408d0c814f 0x29c15f8bb08177) (w 0x22d2019c03303b6 0x137440340a782d6 0x6c6209876c8323 0x23ac47d86b901f9)) (q (w 0x8940a0888c81fb 0x1a5c0a88343095a 0x7a600d87810cfa 0x1dfc0f7c0330f06) (w 0x8f411c836e857f 0xcc169c1510686 0x264a15fc2bf0667 0xd4e01982bf02a2))) (q (q (w 0x1e0c25685af194d 0x1e040a88353057e 0xcea15fc0330036 0x2234112820311ba) (w 0x1aac34b865b1a86 0x120c3b9867d0282 0x1e04062815104aa 0xcc01687890036)) (q (w 0xed45cc4203857e 0x14341a88357186e 0xf429d86ff0ec2 0x95c2ee8c048677) (w 0x11bc1ab810b0c1e 0xf419d892d107e 0x120c29d86eb15fe 0x3b143f0840102ae)))))))) (q (q (q (q (q (q (w 0x31410187db0fca 0xb43c4801b0f02 0x4c20abc2bf0066 0xc8c2cc81010912) (w 0x120c3ed8ec50fc2 0x1e04062820302ae 0xcc01687890036 0xccc3bf4131857e)) (q (w 0x2d1c3da41318262 0x8f428e83f707c2 0x32c1a1833f0032 0x50407c81031a86) (w 0x1dcc25686eb0d56 0x1e2406281510a76 0x6c3c0877f005a 0x4c415f80330a56))) (q (q (w 0x18e200cc78303de 0x90410e41318282 0x350c0c081e90efe 0x1dcc33e86ab0cb6) (w 0x954016878902a2 0xcc0abc01b0f02 0x185c00cc7830032 0x7be3008daa83d3)) (q (w 0x32642a283b71ae5 0xe4c29283f501be 0x37d432880bb0e46 0x1ce42958bf304a6) (w 0x174030805b12ee 0x1e0206fc0c51752 0x37c101c01b03de 0x7a401687890f02)))) (q (q (q (w 0xcc00d80190efe 0x80c03840df8666 0x6c3c080c503d2 0x37c019802d0f12) (w 0xfd206fc3330efe 0xc1c986f50822 0x18402e82530176 0x3145d48bf300b6)) (q (w 0x1e32101c53b0dfe 0xe641fa85451ae6 0x94c05d86510726 0x80c02d806100ba) (w 0x3142958ba917e6 0xb43c481e91e06 0x1dfc00c801b0f02 0x149414240bb8066))) (q (q (w 0x2ed434c8725046e 0x25640d681891b92 0x1a5c0a0888d0313 0x9144bb87390cfa) (w 0x31429583270176 0xb43c4801b0f02 0x37c2ce80190066 0x2ee3c183330efe)) (q (w 0x6c3bf84ed0f01 0x88c0d0876681bf 0xbdc14682e3038e 0x16c54f817f1456) (w 0x32ac42e8ca71752 0x6430b80c502a2 0xb43c4867d0cb6 0x2ec00d80330f02))))) (q (q (q (q (w 0x3c9c25c8032835b 0x6b601980df035a 0x1e2a07ec0fd0ff9 0x31428e8cc50816) (w 0x185c0a8802d0f12 0x6401987810efe 0x1d6c05d801b035a 0x1e0c0d6803302a2)) (q (w 0x14dc6b58de68033 0x1aac0e68bb104aa 0x6433e86970ee6 0x2ee11682288067) (w 0xce3bf80330c2d 0x17f40d6c601104d 0x1b8c4da41e9839a 0x2e7c17b81ad0407))) (q (q (w 0x19f434b81e90282 0x6b600d878102a2 0x2ee0e680bb1449 0x20840f4c25f1031) (w 0x30414e805d0176 0x26ac5f9814b0f12 0x14ec33981ef0de2 0x6b4019877f1762)) (q (w 0x2f3a019c0190efe 0x254a05dc3f517a2 0x107403e82830a9e 0x1cac17085c90b8a) (w 0x19f432d87730e9e 0x7c30941ef8162 0x24d443b87a6803f 0x115c219421d8032)))) (q (q (q (w 0x148c114c5c90b8a 0x2dc5da86f7043a 0x1dcc3a780c50182 0x87612a80ff020e) (w 0x36642c581cb1425 0x193c06585230b8a 0x220c6b082a50022 0x1d3c3558201043a)) (q (w 0x95407f81030ee6 0x1bd43ba8002843b 0x23442ee84570866 0x148c0fd85c90b8a) (w 0x95410e882711c2 0x1dcc3a7872b0d56 0x41c00c89770e72 0xcc30b80ff0206))) (q (q (w 0x134c4c8421d9762 0x115c468899d0866 0x30b42e481fb05b6 0x1d9412a852315f2) (w 0x1ce43b9874f0d56 0x41c07f810312ee 0x1d2c39f858901b6 0xb6c1d18582845b)) (q (w 0x36a452486591722 0x1d2c3b287150dc2 0x8de2c489770e72 0x8dc5da80c10e25) (w 0x215c6d5858901b6 0x1e340838103043a 0x14ec339874b0e7e 0x184a10ec0191762)))))) (q (q (w 0x8f6415823796a6 0x8f42ef85570b65 0xc0c0b2864b0b2a 0xbdc3c48b0f0f4e) (w 0x1bd41148523104e 0x7940e886430006 0x185c53c82551a02 0x1d3c3a58759094a)) (w 0x38ee6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945564858),(1,179610332723452310452784863793540985112676344856199174),(7,67707889606682459985420320),(9,554663031952743786334015193110),(12,15503728826),(13,1581239),(14,136903090692231),(15,1121514515453911190),(16,14698537099),(17,8486484171882576576554),(20,47832447057934),(22,1761313),(25,8855446067812471521339),(29,50184320121860138040179832348880232454),(31,11437499269896189689875),(32,14430101705),(33,1013430326574719129),(34,93468018196519),(35,15906488491),(36,67707446821770997436784672),(37,108208048171828164363706471),(40,61057284826165919385501835),(41,136901748514982),(42,43433863675930),(44,117659958247438),(53,968389382498607239),(54,8486434621845811880075),(56,113261374816278),(57,117659959230615),(59,132505111232683),(69,8486484122404553154610),(71,8486322022506594091054),(72,119859249938454),(74,14429872275),(76,1080987068757049377),(77,1117019163707097185),(78,8302003213202793668761),(82,544758000112454044295042850954),(83,1085491219952836761),(84,869256856664145953),(85,47834259308599),(86,8892172917275247042606),(87,157240297381920),(89,69822329095795203130835059),(90,4868347812305061599175295669592096),(93,69520872489714885332385934),(99,16644571322),(101,51509917566327511716527197915302674438),(103,36572404331758890657112070),(107,1693419988063158328),(108,1085473624813707417),(109,13577312604388663763017),(110,886437612163876186141275766848),(111,131954348867758),(113,106393515591103980252037152),(114,9150670554527729844392),(116,123158188458017),(117,995412626375909526),(120,27504981055796855166877702),(122,224852074258438),(123,8892344059001573703704),(126,15385566455452700098619),(132,9150666050926625734753),(133,27202970889757340920266758),(137,7342474940275581871033313390575622),(141,102265050628118),(142,119857237680263),(143,35738087718944),(144,123709286916303),(145,123324010913296564483792989),(146,14020070494798304485403),(147,97317987409966),(149,981884784526180375),(150,1072090530805340806644345684000),(151,4427732050174582161440),(152,91276150149420264703926299),(153,7121231436955415453849),(154,842272646859301011),(155,63228898762790),(156,292766415063351325),(157,1941675),(158,157239759601690),(159,5030607102133806601611902011580442),(161,554659404363947973620892442656),(163,60154057465100674542341651040414466073),(164,157232310468630),(165,157232310468622),(166,157232310435854),(167,1013429776886096010),(169,12282200097),(171,1085473620786372641),(173,123616834375576600122417184),(174,11806425149669825126432),(175,7932964743440822968476),(176,67707889543612267550670896),(177,15089792469104259760138),(183,479173073694554327207190252340262643957787),(186,111234457600773039487164461),(187,222104838832168),(188,8892366574258851537069),(194,31131758528153741401669642),(195,4178651776647175429785769495232538),(196,4036845960977054104651601944136799474359164942),(199,4464630036425815547983),(200,9150512885652033036366),(202,100616656707630),(204,4169401060404111040544),(205,981820456854478880),(206,4243106957061846917152),(207,128100822999078),(209,1085484072321990798),(210,56826829551951518652948248394123624463),(213,13577348635934461796400),(214,8855473089401711878177),(216,1085491219147530397),(217,34760786570847662194941984),(220,1040455770481967273),(224,1121499123834781831),(225,15637487750),(226,2398324453952643661847),(234,1288072927828508679),(237,15503909071),(238,72845123255674645127725195),(243,916150893189923075180876161122),(244,72543592925629386892509210),(246,72543592795063481814351937),(247,2397486657508260390713476894095488478921965574),(248,981897980947316763),(249,1013416029835419671),(251,22747295633483000732847273209237072761528487780384),(252,118211393142935),(253,199018181779501),(254,63225878470703),(255,71333560143779537324466315),(257,747774121335862496180729995311),(259,3288653839),(261,517967839324946511),(266,13208413755560453529638),(267,837760799686606894),(269,792727004046802990),(270,72543814187519758985068571),(272,2213875032562933694490),(276,916177787546131378791088799762),(278,34760786742005339024449563),(281,67707446821770989517848608),(282,61146779985817524696917467694165721120),(283,9187559539076192600214),(285,4665494005707380626330798604795936),(287,9150512885651294593079),(289,74962293196215708481609896),(291,916145150349553536621353631794),(294,67707446821770992806273056),(300,708169712666140123399700537376),(302,34456378341592113434738703),(303,968327252305772570),(305,96767157788718),(306,100617462112370),(309,1585320400450592800),(310,100617327632498),(311,8302016736098517442583),(312,819754100241612915),(313,1008911882129981473),(314,1116992767508578336),(320,63140763916742299490722996257324072984),(323,9150566894760553275417),(324,1035928528602734689),(325,7018421890460007251477009539530778),(332,62128514523178),(340,50029926785038),(352,8486470648441726771297),(354,1080957378587271217),(355,50032745381907),(358,1121516168143847539),(359,83571004416057),(360,106394327545140722933628960),(361,123158255755297),(363,6491138615640113003696900110884896),(364,117659958247450),(366,93693927983656080322551830),(370,842272647932960801),(371,50031738748942),(382,932347389729103918),(384,7637789816661558247470),(386,9150621011631817146488),(387,1585381974309830688),(391,846782120068754462747490697230),(397,69823509827029160740732951),(398,8782855341994136350596272881074208),(399,963823652678623264),(400,569519219266552935536223912070),(405,34759015656392787813941270),(408,9150670554529072275598),(410,9150666051479267237934),(411,1441187618644951072),(418,4243188033951512281110),(419,7464223873909382567510261274902572),(431,284757040223115862520848039968),(432,827042477460455760500823244872),(433,9187564032779745657007),(438,1040455772629491847),(440,14430126103),(444,1085462629361762350),(450,1035951072483262497),(452,7932856648252465029270),(453,65894353303307921782210586),(455,34155733450810477121011761),(456,1288079526508888075),(462,129362183934674533876162586),(468,1859771),(470,3394610782210772672534),(473,199018181959757),(477,1612345298024603689),(478,7896138809287613046923),(480,113252852039702),(482,343),(486,69955653855569445169670854628402978838),(488,3506368),(489,886434588225968631786351575087),(494,544998784078979163),(495,1504246261309063182),(497,1504258905692782599),(498,9187559539076595515507),(499,1918673076490464280591),(509,34155253821952659124469766),(522,10552519497145680920590),(523,8892366595151787335794),(524,13825630351),(526,7505377983404543734616880419979314),(527,886434588447329560670866243631),(528,100953349646079257618071566),(530,225331384349031170059056332806),(538,1040432122323795994),(541,2398328957551801221134),(542,64987621918987124745617555),(543,117112149532786),(544,9187514493733734596722),(546,10469515297),(547,981902380739747955),(550,981901281160478835),(551,123708951232545),(557,940870701837821535947617566792),(559,8597218666330316988586),(564,827016489835519112375316299790),(568,75264487744096227869229171),(570,981890284365807643),(571,299616249703454173364455219232),(573,1540278906820018198),(586,846825948315481241548315213846),(588,96722588789153246367678496),(590,136901480063142),(591,560804450630298467830773527373399300587526),(592,284755528844435374403641147418),(593,36271058496239748084465688),(595,69822218000939116713590816),(597,1558296054712647754),(598,7121163851618144673818),(599,1558296054712582170),(600,1558295504352788506),(601,1121528813467689168),(602,104580127140965141401460814),(605,8264961050187745640480),(610,1747449987975569480),(619,132504104697902),(621,1396207697397170198),(624,292760367212527630),(625,121510733349021),(626,981890282352754721),(627,1008919579114192929),(628,123160135155913),(629,1008926176184057889),(632,114363102224523),(633,3579060206902842753046),(634,12987052816778052313120),(635,123709823811791),(636,34760011924705551143452694),(637,508942495175147534),(639,10551929466763308433433),(640,14020606473185700462652),(641,118209782390931),(643,14315110301495865319503),(645,1085468127255666827),(648,1585320401323032608),(649,74962256293718162583183475),(650,119857237057595),(655,4427732050174582153248),(659,63140763971220427259786144653282779208),(660,1859699),(662,113652235457531251960594505),(665,279803768724200844554167287857),(666,21442624339975),(667,517946396431999002),(669,428),(670,8855450580209534304416),(672,8892371099300633370793),(680,127005875388462),(681,9187564043226314096814),(685,1085468127255675049),(686,297139463225581012236298698758),(689,1288072925882269703),(692,1504245711217672239),(693,9187564044325758935197),(694,8855446081557708406826),(695,12987052816778924843040),(696,96722920871102612439957536),(698,34759975013195857113907229),(699,9150666051479267508390),(706,9150666030031340830780),(717,34760417780097321146114080),(721,36574175444400737622622240),(723,1657386792527921200),(724,1657386792527724592),(725,1657386792259289136),(727,123708951240861),(735,56221507594033043469500438),(736,50029926727699),(739,63228830932999),(743,1085495067505451150),(745,1121514517198987417),(747,15235178610),(748,132503030833198),(756,6576889867),(758,36271943845365948663365680),(762,136355885252723),(763,134704402956403),(764,5030631855191235327246594361122848),(766,463901001343385614),(768,62126366842927),(770,1693419988130267192),(771,1693419988130136120),(772,13872496541113814548536),(773,9187577553474702426318),(776,355820107911782432),(779,1794162),(780,963884132261617799),(782,14631256179),(785,69521278376647797054750835),(786,208914994790460),(788,337599989369234155050565967720413190086688),(789,1103501769634365555),(790,424),(791,66528171884636),(793,123151476981792),(794,59379802447931),(795,508960090113040416),(797,544971292731113504),(798,1751939288917991434),(799,103371201177185291808202822),(800,819721656997380128),(801,213856219643910),(802,8486466158039661658246),(804,218254266155014),(807,222652312666118),(808,224851335921670),(810,1117015865776078881),(813,3547451),(814,72846304045475188767637681),(815,74962293182698311858643142),(818,19646963250823611354791942),(819,1085497268072366281),(825,3514655),(826,3547423),(827,292766415063351321),(829,9187564032779745624237),(830,432),(832,3186983),(836,3186987),(837,17531121683048928624328710),(839,1121528812326428718),(840,7600896313664087523350),(841,118211795673235),(843,3547439),(846,3186995),(850,8523413693780991590574),(851,3383607),(853,3449143),(854,3547447),(856,36270136028414079079350296),(857,508950192964624416),(859,43433863675926),(861,1585390228767113248),(862,1441249191900151840),(863,1711434386572542012),(864,100616522227758),(869,3547457),(872,3187015),(873,218258695880776),(876,224306009833544),(877,517963990765641781),(878,74962256072979098611605536),(882,9150566958536456036439),(883,32989308665903),(884,36574249231378683204739104),(885,3514703),(888,1288077325875019802),(889,3187027),(893,576949579437753854169768378502),(894,34155069282443335357956118),(895,3514711),(896,2332729673507765141262236626665482),(898,240187873414170895467761893402),(899,127007485247511),(900,1035930176594927674),(901,3514715),(907,1013430326641827997),(909,824191721117319194),(910,68010231737543660301041803),(912,64685206127272410331078795),(915,1035946125889773774),(916,10133700622),(917,3449191),(918,3481959),(924,3416427),(925,3481963),(928,91282754655765151248334862),(929,25994783138088232987738118),(930,123159933321309),(931,103915594293390),(932,508960090112991264),(933,413),(934,3416435),(935,3449203),(936,72544035606949261717733408),(937,1080969475362390030),(938,284757040223115861970487869462),(939,53332421574688),(941,132504104591520),(942,436899197472956448),(943,8043600134497303650358),(944,48384350666807),(945,53332421509152),(951,1116998272919207993),(952,7785513052),(953,420),(956,3357699279667998572614),(969,1085494516071653490),(976,117659959230487),(981,118211393020039),(987,47832447057946),(991,819740904289173527),(992,932341891634405515),(994,594278923130612992014096490528),(998,100952906816085069752877070),(1006,127005875372078),(1011,1441187618913452064),(1026,916145150349553544317935140914),(1032,136902151053472),(1037,544971293066715168),(1041,927844335696650318),(1044,8486466157489234174016),(1046,968374537145081902),(1050,96723216019022082289926176),(1052,131956428611680),(1053,36573216069578322816008206),(1054,8855419003328787046479),(1056,3209985700643714891790),(1057,463901001410535466),(1058,1612425562709311558),(1067,1035947773545725979),(1069,1666466566462398514),(1071,74962293182702160149323976),(1073,14429577351),(1075,132506654736553),(1076,53332220182560),(1077,63228831383590),(1080,9150666051479267770566),(1081,7261360160768925175141195976376392),(1083,106114617417881),(1084,14094090326),(1085,864735114222420015),(1086,11142297321521979711530),(1087,11806425149669892284448),(1088,1630365194092503119),(1089,2147663886),(1090,123158188490785),(1091,869290946961080477),(1092,12282380311),(1095,15033958433),(1097,1711429987318063164),(1099,487304290122605574295806762269036482232358),(1101,11437526296992653131814),(1102,9150670554527931400392),(1103,4464634545524142047297),(1104,100953792421997814362005518),(1106,72846340956976084891861126),(1107,51509653781110971594074648733632790567),(1110,132504104468526),(1111,132506252337312),(1112,3514721),(1113,1441187618846343200),(1115,3984911086825068953632),(1117,96723215973969593341706272),(1118,102814874558598),(1119,35738154827808),(1121,15053047625036465766440),(1122,12766074726298262585422),(1126,12886147105),(1127,4280162589091381649437),(1128,6287836686234260446678971253407754),(1129,19647221518751443781468178),(1130,3481903),(1131,64985297241889629805297678),(1132,1445703312900284454),(1133,3247018815222586720270),(1135,1040455773166362759),(1136,111834788980404120722473010),(1137,1013423728498024481),(1138,1013423728498237473),(1139,9150593984536427307062),(1140,136905372336297),(1141,3416445),(1143,9150593972441799458873),(1144,213310893555784),(1145,842267148361449518),(1146,120410953146515),(1149,3416411),(1152,1585320401255989280),(1153,10200997911),(1155,7674777839162485899286),(1157,123708950945945),(1161,9150666030035837517881),(1166,35737349390365),(1168,864793938631483456),(1169,13208413754460270542886),(1170,12886179873),(1172,118211594100883),(1173,932347939015483531),(1178,1035930179346415643),(1180,64987511238522682488291475),(1181,981898531508961418),(1182,132506721845420),(1183,50583642456090),(1185,9150670554525783654568),(1186,132506252214305),(1188,132506654875817),(1190,1117005965138223182),(1191,1072108970797933207916078432278),(1192,544998783407841367),(1193,1918659564040838266886),(1194,1918673076490464280582),(1195,7932924208295196278922),(1197,932341341542989970),(1198,113811198722191),(1200,16174809121),(1201,72542412189929220768890995),(1202,1666398390298755122),(1204,103916399558813),(1205,2066283061724913516558),(1206,66528171720760),(1207,981897974974750798),(1209,132505379938511),(1211,416),(1212,13208332681418425950255),(1213,74961887183172657987985472),(1216,14020534422193027555388),(1217,96218677321870),(1219,32438948806682),(1220,1103481976277581939),(1221,1630366293939535914),(1222,35738087735338),(1225,123709756661920),(1226,132506252443855),(1229,508960089508675613),(1230,208914793332796),(1231,16711852146),(1232,1040432130646196270),(1234,8302003220902328230038),(1237,2147696662),(1239,105565599793213),(1241,131954281717937),(1242,11142297323721472737327),(1243,123709823656089),(1245,1035933475129811008),(1246,16711557289),(1250,7895909108658951815200),(1251,7584153680),(1252,63779392733266),(1253,132506252378321),(1254,15101173920),(1256,104584702257691367991533587),(1257,118211795402866),(1258,7785554012),(1260,436884901674221593),(1262,100617461899411),(1264,1288079524898250777),(1266,66528171753532),(1267,50583642456143),(1268,53332421525578),(1271,1441187618644819997),(1272,72543851193611650849718387),(1274,9187519003380407468113),(1275,199019188731978),(1276,1117015867520909405),(1279,11806461178467179749408),(1280,132506722214096),(1284,1441187618913386528),(1285,114363102093451),(1288,1085494518957400233),(1289,63229167198250),(1290,111230030769504917283151920),(1292,508942495980576800),(1295,106115422724249),(1296,7785553980),(1297,63228831416362),(1298,26391433527334),(1299,47834259308566),(1301,123708011675801),(1304,1035946125889749192),(1305,8486466158589753508040),(1306,981898531509198990),(1308,463901001410535438),(1309,13208413754460270772294),(1311,16711999657),(1312,123709823656093),(1313,8560329705974331457736),(1315,123708011454492),(1318,32989308600346),(1319,1558296054712582203),(1321,891425031574052344718489616454),(1322,1396163716999209010),(1323,544755279439118144216222564490),(1324,127005875298350),(1326,136355885195379),(1327,1080987619453108384),(1331,157240296472590),(1333,4464621008333423632416),(1334,508942496047685664),(1335,10551947485560401297437),(1338,15090724729618744590346),(1339,224854490456104),(1340,517946946456313882),(1342,846820508149126327687409426454),(1343,97318255845422),(1347,50033148420166),(1350,12987624840456080990240),(1351,106114684551229),(1352,1414180315135959090),(1353,837770147750289523),(1354,63779258458189),(1355,15385107038258634383442),(1356,65893541421349664530628668),(1359,869290946961080462),(1362,96768768434215),(1367,846820507706404471567714803734),(1370,13208386727914704134223),(1371,190221619183645),(1372,118210050842771),(1374,208914994831452),(1375,8855365002463449587776),(1377,981902930495455347),(1378,12765664862997775097882),(1380,7584055356),(1383,8486515702034012422344),(1386,1378133375638200343),(1388,1121531011685253288),(1392,1711434386572714076),(1395,127008761258150),(1396,12986944727088460570656),(1397,35737886392352),(1398,968358042658750598),(1399,118207768879242),(1400,113809051148334),(1402,132504104607790),(1403,132506990280785),(1404,63229502742570),(1407,12322934001327489499150),(1409,1040451375120064627),(1412,1121528813467541680),(1413,118209782341767),(1416,8560329705972183711912),(1418,1540294300318351379),(1423,16712081639),(1424,16712081609),(1425,62128917176368),(1427,1441187618846277664),(1429,59485386977857125768675234441385836614),(1430,17531343052985563827470346),(1432,6863013053119621095596),(1433,842273746773524627),(1434,1612416766616059942),(1436,10403111055),(1437,9187559539075991535731),(1438,842273747645841542),(1439,842273747646120104),(1441,16711590002),(1442,16711852243),(1445,911198831170329078187952701488),(1447,123709018046497),(1448,16711852213),(1450,9187564044322335940742),(1452,981902930159935603),(1453,35738154893344),(1454,1288061931168702478),(1458,13208413748962376736809),(1459,1288077325875019790),(1461,120409073868934),(1462,2878011856362208878602),(1463,1612416773058781282),(1464,111230362982079015997546604),(1465,1085491215791038497),(1466,118209782112370),(1467,132506722107595),(1468,1121528812595175628),(1471,17531416866987303042629638),(1472,2877899250978160459782),(1473,26297014475871911690756106),(1477,1040449725315375251),(1480,12987016787981905813536),(1481,108203325485551235315195983),(1482,106114751733806),(1483,168780672630856),(1484,28110587807869520008265734),(1486,15975173128199684227086),(1487,32989308641306),(1488,1121517816203444339),(1491,131953543487662),(1492,1745010702),(1493,118211392749703),(1494,409871001766641678),(1496,1581110),(1498,224854087524358),(1499,1441218405574549536),(1500,14020966698481915174944),(1501,1747432393037717551),(1502,2398342468351354470426),(1503,222657211752454),(1504,123709890822301),(1505,123709018407069),(1507,1819489987075645487),(1508,819740898450972726),(1510,932356186829086859),(1513,8486484176278274039822),(1518,128104447197230),(1519,106115557187752),(1520,9150670554526656102568),(1521,119850727112726),(1523,15975704609030874193934),(1524,118210788909194),(1526,123313975794438577060413468),(1529,32438948847642),(1531,127005875363990),(1534,1040455773166624934),(1535,7261716725888061932480330596040783),(1536,842273747377504394),(1538,63779392602162),(1540,11437499272096421175334),(1543,517964540790104090),(1544,9187559539073843781747),(1545,127008760782983),(1547,12482781245),(1548,132505044328590),(1549,1121528813870399654),(1551,12765664862997775466522),(1552,66528171925564),(1554,123708950970525),(1555,1049465171377447046),(1556,132503030800430),(1557,16711917781),(1558,1666395641519857714),(1559,1121528814205788361),(1560,13824811023),(1561,1499200),(1562,1711431636585504828),(1564,927843788289327131),(1569,56826413423925238221193362),(1571,8523413693231168536710),(1572,8486466158038588162219),(1573,127008760971335),(1576,102815948431406),(1579,8121131123),(1581,792727003308638254),(1583,1504252308690165830),(1584,93469629595694),(1585,50033080901658),(1586,119857237205085),(1587,109416642148230388211515466),(1588,1080930438875078768),(1589,1013429777154179228),(1590,56826413423925238221193367),(1591,1035927977571672118),(1592,106115422920864),(1593,842269348727054478),(1594,58337570675922776699854991),(1595,1103500118286458995),(1596,132503232192558),(1598,1040455770549117063),(1599,127558852501670),(1600,13355960679953819361322),(1601,72844680538322124993282214),(1602,1035913683047817277),(1603,9187559539073776672883),(1604,569518312461471699435135221875),(1607,121509928083591),(1608,132506252443860),(1610,97311141593120),(1612,1630362445313171503),(1613,1121523315976298665),(1615,12765664863547799822362),(1617,118208708296839),(1618,13651707627107141738546),(1619,119859250954267),(1621,106114617516192),(1623,15033884705),(1626,8560329705974331482318),(1627,13651108585133172252722),(1628,1049465171444646094),(1630,13355960685452182904911),(1631,896338109720951423425948680234),(1632,9150512907648506642489),(1633,1540297598853333017),(1634,1085491219280551951),(1636,34758646685478119228637190),(1637,981898531710288010),(1639,123708011454488),(1640,8855364996965891448886),(1641,837769596718465051),(1642,136902889504949),(1644,927841582420713487),(1646,1396163716932059174),(1648,508942495779250208),(1649,13208337187767973437478),(1650,113647919167146770964578360),(1651,132504104632480),(1652,1504252308690165774),(1654,8523413690482456576143),(1655,63228026216527),(1656,74962293209700666021634215),(1657,936862531476611143),(1658,199019188731946),(1660,96768432914478),(1661,1085491219147604110),(1662,1080970024716599343),(1663,132506251952285),(1664,517946396431958042),(1666,74962256293718160435380270),(1670,6577274922),(1672,950359589014364275),(1674,927838292006977687),(1676,132504104591421),(1679,377),(1680,1040445325121503367),(1681,132506251927705),(1682,8486430078658799058986),(1683,118209782366361),(1684,16643956851),(1685,106115422871725),(1687,9150593986729276547159),(1688,12765664862997775507482),(1689,14630494237),(1690,69521278376647796853375091),(1691,18438258805648117498970122),(1692,1116992770998689846),(1694,66497856869814173953056908),(1697,11437499287489785290790),(1700,16711819465),(1702,846779546565165203),(1706,932338592495231022),(1707,16712081577),(1708,2039925),(1709,1040437628540108969),(1710,8080516174183870578843),(1711,123708011577497),(1718,126456051392551),(1721,1837521980254511180),(1725,1008926177123631179),(1730,1080969476370210984),(1731,16711655605),(1732,963872585039691799),(1735,3408064),(1736,4362469405),(1737,1396163716999208998),(1738,6125438744705404038538038238920710),(1748,224306882388040),(1749,1080983769819512859),(1751,837770148085809267),(1753,8486322025807008301102),(1756,74962256293718159898493070),(1760,932341891634380939),(1764,213858971246598),(1765,11142342363015744405542),(1767,616566985831239838194300747983),(1769,1085494515534741673),(1774,213858702778378),(1777,891425031574052344718489354278),(1778,1318502717786347765770225310580742),(1779,767614100285683728870908674075),(1780,16624648692778191305195530),(1786,222654258888719),(1787,1918673077040220094479),(1790,131956429406289),(1797,1035951067315855456),(1798,1010267275345448851108805279782),(1799,7261399777570449922909246547361830),(1803,1657386790648553519),(1804,12282282007),(1807,9150404801458388541468),(1809,119853277708320),(1810,932341891634348167),(1811,96768164479022),(1813,14630527069),(1814,96768433111086),(1815,108202661326189092844003375),(1820,1288129559388676128),(1825,106114953125934),(1834,100063678832697),(1835,136351656190009),(1839,1080983767806246939),(1840,7896044216647773003834),(1846,15975704552955713871886),(1853,981902378725490711),(1859,3579087224651779645480),(1863,136905372631244),(1873,131955220652110),(1876,132506721951920),(1877,127008760193063),(1880,13208386727914703872047),(1881,14361747479),(1882,111829881506892948152139803),(1884,10469777441),(1888,1080966172666880043),(1894,1040455771018895529),(1902,16711590067),(1916,1532018),(1918,10201260055),(1923,8117436682278578372756),(1930,136904701436071),(1939,10470228001),(1942,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ba11ec25f102d 0x340429181e503a2 0x26ac0608a7904aa 0x36a45c8806683a3) (w 0x19e32486510cc2 0x19c01c80370b05 0x1cfc38a858901b6 0x52c4bb87390e96)) (q (w 0x1e34100853b0ce6 0x7a44d580c1017a 0x30405b8003047a 0x26ac3c480b1017a) (w 0xcc3c6821d0de2 0x645d8853b0ce6 0x1d22001c03305a6 0xb742fe40338936))) (q (q (w 0x3140a080678316 0x29320f4c02d0f12 0x7be10f81c7151e 0x148c49a80d90f4d) (w 0x2dc5da86f70452 0x95400c80c50182 0xa9206cc0ff020e 0x1d3c06c85bf154a)) (q (w 0x95412087730d56 0x71c4c340d98006 0x19cc0a5805b043e 0x90412a80d9073a) (w 0x36600d87810006 0x36410ec6170f15 0x346452640d9820e 0x52c02d821f038e)))) (q (q (q (w 0x364120853b0ce6 0x41c10e40d98006 0x229210ec77f03fa 0x8944e9834f166a) (w 0x1e2451284851756 0xa743c787870162 0x2fcc02a89ab0de2 0x14ec33981cd043a)) (q (w 0x7f400c87730e56 0xc0c37341fd8efe 0x9740a5421d84a2 0x26ac339807b04f6) (w 0x87e29d8bf3173e 0x6c06c81fd0f01 0xc0ab80d98006 0x7a40c4820c82af))) (q (q (w 0x7343c083270282 0x19f434b87730d56 0x62600d89770e72 0x2e7c17b82030f1d) (w 0x1dfc33e86970312 0x544001859d05a6 0x36400d87810032 0x95c5c0400382ae)) (q (w 0x17a410080210b7e 0x1f8c44185c70e12 0xc3c140d987aa 0x30405e87428007) (w 0x1846644157818a 0x1dcc3558883054a 0x52c01e8afe8313 0x3ac635403d80be))))) (q (q (q (q (w 0x242c4db899300bf 0xc058890303e6 0xc021890281d7 0xe3407740438f02) (w 0x7cc28e89cd0836 0x7a605880031206 0xb7c17b8a47067d 0xa940c08223038e)) (q (w 0x196c3b986ab04aa 0x16c4d580f90cfa 0x64430441fd9106 0x200c4008807047e) (w 0x24fc2128a4e8407 0x27441bb84c10ac6 0x80c52f8519020e 0x1e2406281510f16))) (q (q (w 0x1c2c37f8673005a 0x80e3a587590a76 0x7a60f481fd0c2d 0x3ac2df82550c2d) (w 0x1e0c00d87810042 0x1e0c0f4800283fb 0x7a600d878103fa 0x1e445a783f70151)) (q (w 0x54428c84c109be 0xa054c00303d2 0x10c08d41e98b5e 0x37a021c1e90036) (w 0x3c9c02140a98152 0x2a405384130e2e 0x5a467f40438006 0x52a06fc0030152)))) (q (q (q (w 0x1a44618890319a6 0x2a4053875b0efe 0x6c021853b0ce6 0x2ec2021c0df0006) (w 0xc021811b03e6 0x29c06f8f2701be 0x26aa021c0030152 0x329c00d878101d6)) (q (w 0x2ea053c04303d2 0x12bc54f83931892 0x26dc0d684c10efe 0x1c2c3c58f270f06) (w 0x3145d4853b00b6 0x54401687890f02 0x6c0f48ca7014e 0x29e00c80430006))) (q (q (w 0x240c062809d0f11 0xc0b4801b0f02 0x215a04ec0430122 0x1dfc0388c3100ce) (w 0x5fa033c67d0d5a 0x41c25688111686 0x221c43b878b0406 0x1e24062878300ce)) (q (w 0x1e040b4809d005a 0x6402180030036 0x7cc4d54067814e 0x3f2038c7810006) (w 0x19c4bb87830a2a 0x7c2033c043014e 0x1e240a08857061e 0x7bc3c1409d805a)))))) (q (q (q (q (q (w 0x16c618877f0482 0x1e2c04e80a79752 0x6c429d86ff0122 0x1e040b48d231206) (w 0x10c001801b0032 0x17c12c401980ce 0x14ec05889030ce6 0x10c00c8ca71356)) (q (w 0x17e00d87810006 0x1e243c080c5014d 0x6c457805f005a 0x6465380670006) (w 0x6c03840038086 0x5440218019194e 0x2ddc1f640038006 0x1f8c4bc8549069e))) (q (q (w 0x24a200cc70907a6 0x177c61640438886 0xd8202fc801100e 0x12ca033c5070da2) (w 0x242c3be40718826 0x2760d0877e8123 0x1dfa053c1d90efd 0x1a43bf40a98432)) (q (w 0x2ee0cb877e80d3 0x1dfa06fc2130efd 0x75c3bf40eb8472 0x65e495877e81fb) (w 0x1dfa0d0c201034d 0x1d1c3bf41a78e42 0x75e4c1877e835b 0x1dfa0ecc2011621)))) (q (q (q (w 0x31d43bf41e998e6 0x7c6695877e83df 0x1dfa0fec95d0efd 0x8045aa420399e2) (w 0x84e37d877e841b 0x2e9a10ccd5d0efd 0x221c3bf42238402 0x8fe5e6877e8473)) (q (w 0x1dfa120c55b0efd 0x8042a942458a16 0x94e4a7877e84a3 0x1dfa12ccc9b0efd) (w 0x255c3bf425d91be 0xa3622f877e850b 0x1dfa15fcc010efd 0x34843bf42db9ba6))) (q (q (w 0xb7e1de877e85bb 0x1dfa170cdc10efd 0x320c3bf42e39662 0xc3e4ad877e8607) (w 0x1a920dcc1b90efd 0x15043bf43238402 0xcee63e877e8667 0x1dfa036c06d0efd)) (q (w 0x1e4c3bf43519c4a 0xc6e18d877e86a7 0x1dfa1abcdb90efd 0x5e43bf436186da) (w 0xd963e0877e82f3 0x1dfa1b3c9630efd 0x1443bf41dd83ba 0x806100875280a3))))) (q (q (q (q (w 0x1dfa1b6cd5b0efd 0x2fdc3bf40d981b2 0xdce549877e86df 0x1dfa18ec31d0efd) (w 0x2cc3bf43779a2a 0x4ce099877e8167 0x1dfa169c2d30efd 0xd8c3bf437b9616)) (q (w 0xe06655877e86c7 0x4ca1c6c02d0f11 0xc06341338472 0xe5600187848473) (w 0x9d21cec2251c4d 0x2dcc4924275852a 0x183c42d8cb88747 0xc44743ab8c26))) (q (q (w 0x14646a483e4876b 0x118c59d43b78a3a 0x113a1dcc4810c1e 0x1d8c3f743bd8006) (w 0x11d412f43c9957e 0xe4c1fa43cb8fde 0xf4e4cf8e8e879f 0xf660b6856b0c25)) (q (w 0x142424681af0501 0x1d846a18a55068a 0x3841c687f1018a 0x1ab43a5876501d2) (w 0x61a140c2550cfa 0x1fc43f78475098e 0x38bc3ed41878006 0x123c1af43458fc6)))) (q (q (q (w 0xd7e3fc87f10fde 0x302417d82f9114d 0x19f43568b5b15d6 0x8bc2d343e184aa) (w 0x1f640a187e087d7 0x9ce00182730006 0x1fc21f6cb5102fd 0xf40b143c98792)) (q (w 0x14ec375867d0cea 0x31406c86f082c7 0x3663c4867d0cea 0x7e65d5836b03f1) (w 0x18d43d382350f49 0x5742c48677023e 0x1e143a5873f0d86 0x1e0c00587910086))) (q (q (w 0x10e010800303f2 0x72c4c540d981b2 0x19146f280cb0726 0x350c02d81030022) (w 0x19d40628b670de2 0x25dc39c867d0d5a 0x1e140ae81cb8f12 0x7e63a586c30f22)) (q (w 0x32c6f2852303f5 0x3145b386f10206 0x1ce433e86ad0cea 0x1b0c0ae823592ee) (w 0xb5c11a43f58e96 0x1b0c3c2811f131a 0x95433e86ad0e96 0xb5c00681f885af))))))) (q (q (q (q (q (q (w 0xc021878901b2 0x58c0918b908087 0x1fc43fa87eb0b12 0x1d2c39f87150fe6) (w 0xe5c22a8bec81b3 0x319c31a815b0b92 0x20e441087ff1c16 0x1ce414a81f70272)) (q (w 0x1d3c12a84a512ee 0x9cc06c82390ee6 0x1bf43ff415b8006 0xc0a180c51042) (w 0x9cc06c815b0f12 0x8d2021c0030086 0x1e245b38d430022 0x11d40e8824681b3))) (q (q (w 0x1d3c00187f30fea 0x7420a1c2550ee6 0x215c11e415b845a 0x2a4440a415b82b6) (w 0x72c00683f482c7 0x5740b1815b0f12 0x1b0c14a814303da 0x10c33e865b0e96)) (q (w 0x61a0a1c78304aa 0x10c0a18273001e 0x40c195400f8006 0x29540d788d10d62) (w 0x19f435680c51a86 0x7ec2f38255071a 0x17144bb87390bbe 0x1d3c29185c9085e)))) (q (q (q (w 0x10e1c682550ee6 0xe143c180e901c2 0x20aa007c003001e 0xc2469b40b5816a) (w 0x3a6291882681c3 0x4e43d3890b0f79 0x1dea0a1c3e10572 0x183c41a415b8cee)) (q (w 0xa54001890b135e 0x17740ad874b0d86 0x1dcc3a785230b8a 0xe54007814304aa) (w 0xeac759400f8f06 0x148c40080b50dfa 0x1d3c12a829501d2 0x182c06c40b58ee6))) (q (q (w 0x19d43a586c302ba 0x1724211867d0d5a 0x1e1405a85c50bba 0x2d612a87730e9e) (w 0x8e405a819d1005 0x3c3c180030f0a 0x1fac65e87ee801f 0x10a05ac7f30fea)) (q (w 0x1e0c3c2878f02b2 0x3262007c003001e 0x26ec20f89b50b3e 0x1f6414a87f30fea) (w 0x1cac33e86970006 0x3c4bb87390ee6 0x16c1f787da8087 0xd3c1c983db07ee))))) (q (q (q (q (w 0x25e44fb8e170e82 0x1f8c38487e50316 0x19f434b874b0e7e 0x25dc39c87730e56) (w 0x263206cc043001e 0x3640a1c255039a 0x32a007c00f0086 0x1bc4008c1030022)) (q (w 0x10e6a180c516ce 0x1e22000c0030001 0x444d540438086 0x1ab412a82a51106) (w 0x108c24080b10cfa 0x95430785dd180a 0x14ac3c180010086 0x19f43568675001e))) (q (q (w 0x60462582808003 0xc0638d430bf6 0x19f4356838d0a52 0x1e4461087948023) (w 0x31e3c182ff0087 0x179c2f6832f14a9 0x19f4356838d1442 0x17ec04c825505fe)) (q (w 0x3c0018011018e 0x271a008c0010f06 0x14741fb8cb50a92 0xc3fa892511c6) (w 0x146204cc02d02a2 0x31e17f899d0982 0x1e0c00880990f22 0x40a8800f0a52)))) (q (q (q (w 0x1fd2000c74b0eca 0x400187d90c02 0xbe417d8de8801f 0x1b9c6f3810301fe) (w 0x9540d98ec10a6e 0x1a5c00786ad0f06 0xd1a007c0010cfa 0x4c2008c5890616)) (q (w 0x95429b86e7065a 0x19f434b83950f06 0xf2a000c00f0002 0x147a007c0030c2e) (w 0x8e43c880998bf6 0x63c183950002 0x352429e40cb876a 0x1e44063878481b3))) (q (q (w 0x1e0c0018d8f11d6 0x600081510196 0x21f2063c6c30d79 0x16e2065c1c9044e) (w 0x284c2c38621060e 0x8944748db3038e 0x1c5436187e715d6 0x23a46d940ff8e96)) (q (w 0x47c4c68225038e 0xa543c18255072a 0x225a098c2390002 0x1b0c3f38aeb0612) (w 0x5663b9872b0e96 0xacc0adc2b71c1d 0x1f8c0c580cb02b2 0x167400187d90e12)))))) (q (q (q (q (q (w 0x1cac33e86970002 0x50c3c241638ee6 0x17ec09881630287 0xed40b1c0030472) (w 0x6be0018960833b 0x62098c1310002 0xa5438483450826 0x1dcc3958001033a)) (q (w 0x50c0b1838d0262 0x19ea00cc0030262 0x1dc6d941318bb2 0x2cd45bb41438d1e) (w 0x25cc0d183f1069e 0x1d7430b87ee82c7 0xc3f8800f0f12 0x5fa007c7830032))) (q (q (w 0x3564312419d8262 0xf4c20685b90b0e 0xc126874b0eca 0x47c11280190002) (w 0x3c11c878305fe 0x6600c8616801f 0x643dc8d230f45 0x19dc4598221020e)) (q (w 0x1b0c000813905fe 0x3c3c183950e96 0x664b98dce801f 0xe8a083c3b5001d) (w 0x3c1ca80010006 0x29dc461400f820e 0x4e61d283f0820f 0x8e40078b1f0001)))) (q (q (q (w 0x3e58f82388003 0xc7a0d1c0010f01 0x1f643f7847504be 0xb9c3c541b38006) (w 0x23d400541cb80b6 0x68c11c801d0042 0x26ec4fb41d18c3a 0x77c0be847083db)) (q (w 0x7b408f822519f2 0x1ce400180210f22 0x19141c9861d12ee 0x8e40d18783003a) (w 0x48c0cc41df83a2 0x29d43c2878f0b12 0x52c081874b0e7e 0x1e343c8867d0cea))) (q (q (w 0x7443c481df00b6 0x1fc2081c7830006 0x149a091c0030366 0x131c3b1875701b6) (w 0x1f8c3f087df0b12 0x1d2c3b2873f0fca 0x6ce1b282e28333 0x1b1447588930f15)) (q (w 0xc3c28b2705fe 0x2ef42bd88b683a3 0x20646d584c70e0a 0x1e3400181d10fea) (w 0x2c0d982250f06 0x7430b8b4316ea 0x7460d182390206 0x1e2428f875d1031))))) (q (q (q (q (w 0x7440cc81230f8a 0x8e408185fb0c2e 0x389c07e83668207 0x66652c89a1042e) (w 0x2ce0cc80690165 0x8e408181a3003a 0x5fc2eb82588333 0x85c07e855104ca)) (q (w 0x40c0d18a591342 0x154207ec2390332 0x66407e81fd04da 0x3f61da81030346) (w 0x40e5ac86931675 0x35240ccc5730c25 0x23d432284b70a2e 0xbf430e80210016))) (q (q (w 0x1e3a0e8c0fd06e6 0x7f43b9872b0096 0x12e0d1823903a2 0x4841a684f10e39) (w 0x267c020800b09ee 0x68c02582fd16ea 0xdd2020c0fd0472 0x184a090c93b1996)) (q (w 0x1914090804f0426 0x8e430b82fd0082 0x2a020c1a30096 0x1a417e804f96ea) (w 0x10544858d8883a3 0x72c33e86751106 0x185c020805b03a2 0x10607e81a30096)))) (q (q (q (w 0x19f43658a210ae1 0xc22780408097 0xbf4059404181fa 0xd1a059c0410346) (w 0x1cfc18583090652 0x1d2c2c4812f063a 0x30cc29587e50cfa 0x30cc253878a825f)) (q (w 0x17ec0598617025e 0x68c17e80410472 0x1041de80fc8083 0x2ce5908cd48083) (w 0x3f659086930699 0x17dc0e180a101d9 0x183c4ee80c90c26 0x1f8473088688143))) (q (q (w 0x1eec07c871a8193 0x32405289af138a 0xfcc1fb80a102e6 0x19141ba84b7097a) (w 0x30640018b7901fa 0x8e430e80210016 0x3260d182fd0082 0x1874064840d0271)) (q (w 0x138c05240c98082 0xc02052c349021e 0x43e0d1861d0042 0x1e5a097cd891105) (w 0x220c33980b916ba 0x1e24052812f0a76 0x2de405080fd02e6 0x5fa052c0210006)))))))) (q (q (q (q (q (q (q (w 0x103400c81310a06 0x16c08780a50696 0x18741b982fd0192 0x1c40d180410472) (w 0x6602082390c3a 0x9140bf85d90365 0x13c09040a58082 0x2e621f8440809f)) (q (w 0x9b405c897306c5 0x29402781fd1686 0x8e400e86171686 0x660d180410032) (w 0x10411c85291835 0xd4c0d1801914b2 0x6602081a30032 0xc020c44f111d))) (q (q (w 0x33ca00cc019009f 0x26c3c640a587ee 0x21c420783f28137 0x1f6423a821e8173) (w 0x32600c80010006 0x1d52008c27f0021 0xe52087c701028a 0x1e443c180191432)) (q (w 0x4bc1de83b5025f 0x37d429a8dc8825f 0x2f1c4698bbb173e 0x1d410e811f05fe) (w 0x1e0c0e687850016 0x8e40d1801d0006 0x2a5a08fc0210032 0x1bbc36984530bca)))) (q (q (q (w 0x131c1bf83b30812 0x1c243ef87630eae 0x66c39c83d50fc2 0x4bc2ce80031b1e) (w 0x3c00c811f0246 0x734096400f825e 0x185c00080c90cfa 0x3e3c18019001e)) (q (w 0x3c038819b0729 0x1e0c00c8239025e 0xe4c6178a32801f 0x665098a230b0e) (w 0xfc2007c04f001d 0x1241ca404f874e 0x12600780030346 0x2e4c4a68ea3113d))) (q (q (w 0x326316872d0a96 0x2aba08fc00f0f0d 0x145a091c7fd0322 0x1dcc3a781e71a92) (w 0x4b426f811a825b 0xdcc11b80b10a46 0x8e4024800f0346 0x604435411b8f1e)) (q (w 0x68c24282af069e 0x27c465c8612825b 0x4b4069800f0092 0x1e3c08d82390346) (w 0x1cb4291884481a7 0x3c3c383550c5a 0x1e3c11c80d30f12 0xe5404c878281a7))))) (q (q (q (q (w 0x2663c880d30472 0x264069cc310401 0x36ba04cc00f0006 0xc1b783771366) (w 0x2640d18a59001e 0x1b0c60b84988237 0x2640d18c330e96 0x36ac08d8616825b)) (q (w 0x4b40d18099086a 0x26400180d28133 0x13fc3bd4099801e 0x33436082ae81a7) (w 0x223c06c851c819b 0x8e40a8800f0006 0x12746d740998132 0x184c2a485310302))) (q (q (w 0x61a06cc62d0e5a 0x174c41480d90c2e 0xc3ec87c90fe6 0x8ca06cc00f0002) (w 0x36400780010006 0x3e44d7871a81b3 0xc3ec87c90f66 0x604c8d230002)) (q (w 0x6041038729055d 0x1f6c67187e281f3 0x338c49a411b801e 0x3e408d871b1872) (w 0x3c31688bf0e5a 0x174c2a489af0f12 0x348c00181a30c26 0x8e406c80010132)))) (q (q (q (w 0x3c5908ace8003 0x2c464440d98132 0x1a4c1bd878317c6 0x272c20b87270872) (w 0x68c04c800f01b2 0x1e3a07cc2390092 0x1d2c361877b028e 0x1ce404c859d0f06)) (q (w 0x2f8a08dc0031b1e 0x46c30b87831dfa 0x3e43c483950002 0x21ec1fb80d881f3) (w 0x12141a78003023e 0x3e400783c10162 0x34a024c2390092 0xc3c383d10ce6))) (q (q (w 0x1e2400080f9001e 0x26411c8b1f0092 0x40d780988003 0x29f41aa8f2c8003) (w 0x2001c123092a 0x186c000400f85aa 0x20bc57c882a8093 0x207c41c8a128133)) (q (w 0x38b411281aa81a7 0x206cc2150302 0x99c00040f984c2 0x47e18880008237) (w 0x2091c3170001 0x464000412d85e2 0x45e08b80008233 0x208ac1150001)))))) (q (q (q (q (q (w 0x444000412f85da 0x4e617980008223 0x20a3c3150001 0xbd4000410d821a) (w 0x61e007825a82e7 0x20c8c00f03a5 0xbac000419b9df2 0x6ae62880008347)) (q (w 0x2053c0a70001 0xbbc00041af8626 0x70e13480008367 0x20e5c2e90001) (w 0x65c00041cd8632 0x7464908000832f 0x1a2a0e9cbdf0001 0x2ccc00041df801e))) (q (q (w 0x7a60f4800083cf 0x20fbcc6d0001 0x3c56a41f99886 0x7f663f800083f7) (w 0x20f7c1ef0001 0x2cfc00041f183e2 0x81e50f80008403 0x34da109c00f1659)) (q (w 0x35340004217801e 0x86610c8000843b 0x2085c00f0215 0x22f4000421f96d6) (w 0x8b64b480008443 0x2119cab90001 0x14c0004235857e 0x8de181800080a7)))) (q (q (q (w 0x211cc8230001 0x3c5bf406d80da 0x91e30c8000848b 0x2056c0ad0001) (w 0x31c40004135826a 0x9561728000849b 0x212dc8f30001 0x2cf4000417982f2)) (q (w 0x7060e0800084c3 0x44a000c3a90001 0x3c0d24113801e 0x3e00780e0834b) (w 0x2afa070c1d702fd 0x78c0f285a9117e 0x75e3a5873f0b16 0x1ec03e8c6f0b91))) (q (q (w 0x75c0ef4265817a 0x99e169888e83af 0x4f2134c7ab048d 0x14a136c67d0cea) (w 0x34e42e14273832a 0x2bd44a1428198de 0xafe291882a855f 0xaec21d42d58bbe)) (q (w 0xb8e456888e85af 0x24ea04dc2690135 0x2bc41a882e58056 0xba672b833685cf) (w 0xbae4318ca31c4d 0x1f52176cc650d7d 0x1f4a177cc2113fe 0x2b82178c2151136))))) (q (q (q (q (w 0x1d9404c87911c56 0x34e0e380d30e96 0xbce40b858907b9 0x34a17acaf90fa5) (w 0x59454640d38092 0x36606c82f282cb 0x30d412582f702e5 0x36440c8c6911c2)) (q (w 0x1dcc3a787950f1a 0x1cfc3b2862d0e5a 0x66c02480d30e96 0x33443b187ce81a7) (w 0xbe60e3856c85e7 0x388a069c13901a5 0x3643c842fb891e 0x1d2c316873f0e5a))) (q (q (w 0x124069819b0f2a 0x1f3c64087ca81a7 0x320440140d98fa6 0x206217ec8271032) (w 0x10ac17fc7fd17fe 0x34e069878c8603 0x26ac3858c1f1cf5 0x2062181c7890a76)) (q (w 0x894513842b093e 0x24ec00682e7069e 0x16c01a848d0242 0x1d2c0628b670026) (w 0x2e0a009c67d0cea 0x5240a58039017e 0x19f433a87890606 0x10040b786368293)))) (q (q (q (w 0x1d2c38a867d0cea 0x77a0b7c53b0dd6 0x131c57c8ac903ca 0x41408088830182) (w 0x77c2e38b8083bf 0x1e2c082810107aa 0x294a0efc78f0f02 0x37740ab83038e62)) (q (w 0x190c1a78302860f 0x220c02d85c71276 0x1d8c3ab837f060e 0x77c41387d501d2) (w 0xf542fd8101020a 0x1e2c316872d00da 0x2e5a0efc78b04be 0x122413e81870732))) (q (q (w 0x32dc4fb85c3091a 0x4043ea8c6f0976 0x52411d842b0026 0xf543c581df0f12) (w 0x1d3c316873b00da 0x66c06980490ee6 0x52616381128027 0x78c47886890321)) (q (w 0x162459184d101b6 0x9ac5c8803d15f2 0x19d43fe8819102e 0x1d2c39f87150cfa) (w 0x34920c8c53b0dd6 0x100417e41df9d46 0x153c43941e383be 0xa0c2f282130477))))))) (q (q (q (q (q (q (w 0x14043b8852303ca 0x5bc20188011d46 0x18b4396874b0eca 0x79608284c70ec6) (w 0x3a440181d50225 0x97c080810503ca 0x1cec33e867508da 0xf5c5b6427d8c5a)) (q (w 0x40408284ab08f6 0xa2c21580c516ce 0xdfc0f1827d0f12 0xb440c88763098e) (w 0x1c5437f870b0e76 0x14ec31682f30cea 0x116a0f1c67d0e96 0xdfc20084031d46))) (q (q (w 0x1e2c4808763098e 0x1d9438a85fb0f22 0x12400981e30e96 0x4e3c6826701a6) (w 0xbdc0a382ed0f29 0x34e3a5876509ae 0x89449e854901ad 0x1d643c282bb0c76)) (q (w 0x84a0f1c1790e96 0x78c3ca427d8b1e 0xa3449e40d381a6 0x34c00941e382f2) (w 0x34e0cd87810092 0x23a4141c1d309ad 0x10a4251428d95ea 0xebc4f483b10856)))) (q (q (q (w 0x30407842d18726 0x16c441814b04ca 0xc2c15b82d107e2 0x89445f8aeb13b2) (w 0x2ee41fb837f0286 0x1b43ab84c70ec6 0x19f433a86cb0bf6 0x1dcc3a7874b0eca)) (q (w 0xa3402487850f16 0x66c3c0801301a6 0x54417140f18f1a 0x3c600980f10287) (w 0x1e32168c4310225 0x3d439b40d381a6 0x148c27981a514a6 0x39ec5b381d506aa))) (q (q (w 0x1bfc3e787fd102e 0x1e24145862d0e5a 0x14ec385867d0cea 0x183c56c8d3481eb) (w 0x167407a8b211aae 0x3d60bc819b0bf6 0xe440ea82d10415 0x19f433a87eb1376)) (q (w 0x34d20d2c62d0e76 0x1e242518b2108a2 0x1942105c19b0bf6 0x35cc2f481010b8e) (w 0xae4105828b16ce 0x1d8c07f837f0766 0x19d440085230eae 0x1cec29d870b0cfa))))) (q (q (q (q (w 0xa3407a81a50c5a 0x10a44f3420b8336 0x40432886d90573 0x131c3b183fd0942) (w 0x82c1c88ae903aa 0x1d2c38a867d0cea 0x9f2080c0f50336 0x131c1dd857f1772)) (q (w 0x36407f839b0722 0x1f4c63787cb0f92 0x19d436580f50202 0x1cb43a587650cfa) (w 0xa340cd862d0e76 0x7546bd814881b3 0x20543ff8e0b0722 0x19d439d80d90fa2))) (q (q (w 0x34c0cd867d0c5a 0x50c07880130092 0x26e04d80138026 0xb04416824b0839) (w 0x205c5ff85230a96 0x18b439687fd103a 0x4243c887730e9e 0x366160848481a7)) (q (w 0x1fac3fd862908ed 0xf416381d681e3 0x364078839b1902 0x6c2918a3b069e) (w 0x14ec375867d0cea 0x1e44316873b0e5a 0x19a06cc109001a 0xe6c5c88401091e)))) (q (q (q (w 0xcc06c88010ea2 0x1e4429d86eb0e2a 0xf40a440678e96 0x19c40382bf0736) (w 0x14ec375867d0cea 0x343c8862d0e76 0x1952033c0d30212 0xe341c284e71726)) (q (w 0x1cb400d879100ce 0x1ba43fd40678c5a 0x131415c40d38fd6 0xb1c32886430db2) (w 0xe6c574839109ea 0x19f433a878b01a6 0x802069c74b0e2a 0x1441682eb1852))) (q (q (w 0x340698005815a 0x2a006c01b0512 0x223c00640ad821a 0x6c02480670f2a) (w 0x2eb2006c09b0026 0xe44089806306b2 0x1ffc0c7838d058e 0x20544128e0b1af6)) (q (w 0x19d439d800d103e 0x12404d867d0c5a 0x179411d400d8336 0xe642028785001e) (w 0x2be45648abd0742 0x1d9426389f70ec6 0x18b439d872d0e96 0x3cc0b9400f8a46)))))) (q (q (q (q (q (w 0x24fc033c1c705ee 0x131c57c8ac90496 0xf540078cb70856 0x1e443c587730e9e) (w 0xd1c575400f8036 0x2ee418585e5071e 0x1d8c2c48ac9157a 0x1e2c00787f3098e)) (q (w 0x1d2c365873f0eca 0x1e442fd801b0cfa 0x140c349819c801f 0x1034098409b84e6) (w 0x140c07e817f0696 0x103402740d384e6 0x9cc1bc817f0166 0x2c12d804f80d2))) (q (q (w 0x14a059c01d01a6 0x2dbc1f940d38152 0x3a06cc5230b9e 0xb8400540b38166) (w 0xfb405081ab0bb2 0x9cc1fb897301c6 0x98444440a1803a 0x36402d80691106)) (q (w 0x1c5400e88090142 0x286316872d0e96 0x604093819f1d51 0x2c407982b102e6) (w 0x19f433a88830296 0x71c034826100b6 0x1d8c1fb801901b2 0x1cb4007801d0142)))) (q (q (q (w 0x32bc3c780b30c5a 0x1e340248013001a 0x6ac0e0825a801f 0x97c06d81e48033) (w 0x1cfc2368ea303be 0x1cec29188810e96 0x8f2050c1910c5a 0x644050880102de)) (q (w 0x14040338c9e8143 0x20144b781df0496 0xb1c31e40678ff6 0xe445c88ce90a0e) (w 0x100431b839b150e 0x1bac385874f00ce 0x64433a87150eca 0x1d2c29d87730142))) (q (q (w 0x3c02487910cfa 0x26c1668a3080cf 0x1e2c590876307ee 0x148c1f181128137) (w 0x2cac2cd40a18736 0x2024291826b06aa 0x1d2c38a87fd102e 0x2722059c62d0e5a)) (q (w 0x1fec291842b1ab2 0x33bc40640d99002 0xe441cd82c70142 0x1cec04d80b301b2) (w 0x14ec31686750dd6 0x19c2ce85fb0cfa 0x3c009800d0092 0x10ac1cd8778801b))))) (q (q (q (q (w 0xe1427584e706aa 0xe440504067871a 0x19cc375873b0137 0x1ffc29d82c70c5a) (w 0x3440f88151af6 0x6c024800f00ce 0x303a006c19b0026 0xe040bf400f8992)) (q (w 0x19e17785848027 0x7cc4f082870545 0x534154812a8167 0x205a06cc53b0ce6) (w 0x9bc3c040db95f2 0x16bc3be80fb1356 0x16c5b3828081c7 0x19cc3c481210856))) (q (q (w 0x3c63b9874f0a76 0x18b439682150f1d 0x6041ce863a81eb 0x28d41a780f501ba) (w 0xbd404c862d0e5a 0x24448140f5838e 0x3d402d814d0552 0x14ec33980e305ea)) (q (w 0x71c006879101b6 0x38e02d82a88123 0x1e4406d809101e1 0x24602480a7038e) (w 0x3c63c487a10929 0x390c07ac11f1455 0x26432080dc81fb 0xd3c1b580f101fa)))) (q (q (q (w 0x2bc41738a35044a 0x18b437f872d0122 0x71c00680490a76 0x29fc03b4091814e) (w 0x3404884130662 0x1cec65e878e80ef 0x1dc0ef80918c5a 0x1240e3879101b6)) (q (w 0x24f40378bdc81bb 0x389a07fcaf5055e 0x40649e8943037a 0x46c149843d0be9) (w 0x5fc577809f05ee 0x89461488bb117e 0x1d2c36180a70356 0x44e20c81008213))) (q (q (w 0x32fc089822505d1 0x71c12d80dd01fe 0x1d2c36180a70356 0x12403b862d0e76) (w 0x36e06d881881bb 0x18b439d809105f9 0x2460e380db03be 0x19cc0a680d90f7d)) (q (w 0x40402d80d98a76 0x22b457a816b02d2 0x44e48e8e1e81ff 0x1b0c45d83371a46) (w 0x18b439d8cbf0e96 0xfdc06287cc824f 0x12142dc87891cf6 0x16c012814d008e))))))))) (q (q (q (q (q (q (q (q (w 0x49c112810104c6 0x1bac06e809101fe 0x6ac03b853b0ce6 0x960068049038e) (w 0x357c1a1816901b1 0x23c02d800d008f 0x2460f7800a80ef 0x1de036808f00ee)) (q (w 0x2bc406ec2e51aa9 0x318203bc06d00ee 0x3fe67c8b950352 0x12040bf80f50f41) (w 0x7bc0758b9513e2 0x16c0a680b1008e 0x3ae29d867301fe 0x12143c487a10005))) (q (q (w 0x33e4013802b01fa 0x3f43d0402798c2 0x16c431814d008e 0x1e5403b80eb004e) (w 0x14ec37f8673004a 0x44a013c049001a 0x89445d83371216 0x1e1417881811c5a)) (q (w 0xbdc0b9824b11c2 0x1b0c3ca800d00ce 0x1cb433e86ad0e96 0x943b9874f0c5a) (w 0x32f43e7402b804e 0x38b4112863b0fa6 0x238402f82f10302 0x19c17b81730496)))) (q (q (q (w 0x1d3c013802b016a 0x1b0c356872d0e76 0x1d2c33e862d0ee6 0x9e01287950092) (w 0x2652015caf503c5 0x19e12180479402 0x6943f740778826 0x1dc3c080f58c76)) (q (w 0xac0f182251852 0x340128795004e 0x1f52012c19b0092 0x4e4012402785ea) (w 0x2bc41b583f280ef 0x1e4457c878e81ff 0x24e049862a8227 0x49e3eb8c210fa9))) (q (q (w 0x23e03680dd011d 0x1dc01280f304da 0xb1407a40dd8092 0x16c3ca826f016a) (w 0x1e044d5814b0f12 0x94079800d0516 0x14ec385867300ee 0x12406e862d0e76)) (q (w 0x6a4691811c81bb 0x33e43c08c291206 0x26ac0a5805b18c2 0x14ec33980f3001a) (w 0x9403b804901ba 0x6fc0dd8e2c804b 0x37671c878880ef 0x316a012c0250335))))) (q (q (q (q (w 0x39c46640f58832 0x11ec1a7893a81cf 0x3142158a7f023b 0x71c0d180db0682) (w 0x4ae456853b0dfe 0x2ea40928c250ef9 0x1d940a8838d018a 0x1e54047805b0e96)) (q (w 0x1e041c681510256 0x34012804900da 0x66c0068025089e 0x2ffc0a08c0e824b) (w 0x4cc25a883d1142 0x13041fb87950006 0x31402485190a3a 0xe340a8800d115a))) (q (q (w 0x1bac012802d0f02 0x1cb429d870b0dfe 0x2002001c1250c5a 0x2d4064881719de) (w 0x18b439d838d0f22 0x25143ca8049024a 0xe00680250006 0x66a012c1151249)) (q (w 0x3f479340038006 0x6ac12680128193 0x3ec57c87bc8027 0x9c0f989ab1cbe) (w 0x4c0b4828d01b6 0x3f6001800d038e 0x23c6d98af10121 0x6bc0fc409180da)))) (q (q (q (w 0x244075800702fe 0x1e015824d0702 0x318419c8c8702e5 0x5ac06c805b19f2) (w 0x3f4015800702d2 0x1e00680030092 0x16c3c084db0435 0xae33e86ad1106)) (q (w 0x7a003c0070335 0xb64058890303e6 0x3cc00687811356 0x162003c003000e) (w 0x16c08e401f80b6 0x9c2158059018a 0x1b429d86ff01b6 0x295c0b640918f12))) (q (q (w 0xd2c231825b1272 0xf942f9846b18ee 0x2d641db860f1676 0x6ac0d981a30122) (w 0x124003806d038e 0xee2048c00d0006 0x1644418b590162 0xc048808f00b6)) (q (w 0x2d1431140918092 0xe1c56140d98e4e 0x36456783490c26 0x36c67781de81b3) (w 0xadc10b8a0881d7 0x33e412982250566 0xd402d80eb038e 0x1e0416c8059018a)))))) (q (q (q (q (q (w 0x1ce405a867d0d96 0xc04880d90f12 0x1240038d8f001a 0x23c1f4847e8123) (w 0xf9409c80930a2e 0x19cc06e8b590c1e 0x36416c408f8a76 0x3404880f3011e)) (q (w 0x3b2047c0490006 0x1204230844d0112 0xf64017806d15da 0x2d6428b851d01fe) (w 0x104c3478049000e 0x2260478003001a 0xc845198c8f075d 0x1242098b21132a))) (q (q (w 0x34001806d0123 0x34d2036c089011e 0x2265908a31168a 0x16c40bf85f30c29) (w 0x23a41f640d99852 0x5e400689cb01b2 0x152455a878e81b3 0x3645e18613096a)) (q (w 0x23ec316872d1642 0x2243c480071b1e 0x340018049011e 0x2af472f400780da) (w 0x1e003819a80db 0x2512044c151076d 0xc0038089051a 0x1eca001c19b001a)))) (q (q (q (w 0x1e3f587ef18c6 0xaaa047c05b1c4d 0x5fc0cb819504c2 0x7342c288bf044a) (w 0x9a400d82f70246 0x8cc12d40d98336 0x79a06ec00304d2 0x16c054814d0162)) (q (w 0x29c12d80dd0242 0x9a429d86730092 0xb3c19b40dd8006 0x9843c28197044a) (w 0x242c06e879502e6 0x9a400d800d01b2 0x366001867d0d96 0xaa402d82330241))) (q (q (w 0x71c053825b01b6 0x3643be804904d2 0x1dea06ec0030336 0x16145ad82cb1a4e) (w 0x3b600d817305ee 0x38402883a71349 0xc3c0cb8069054e 0x3b407c81c304c2)) (q (w 0xc0cd8269001a 0x2bc67c40518f2a 0x2be45f8225055a 0x6c0b982f70b0a) (w 0x3f629d86730336 0x321416482131445 0xcdc0f0839304fe 0x8940708645117e))))) (q (q (q (q (w 0x1e14018819700d2 0x14407e80f904c2 0x1b2c06c80dd0f2a 0x66c134801b0cfa) (w 0x40c09040518006 0x9a4053825b01a6 0x66206cc0030336 0x376139819b16b2)) (q (w 0x16c0a680b10469 0x14ec33982690242 0xc028804901ba 0x3746c2819681bb) (w 0x364139801b02e6 0x37600180510092 0x3740e18c87061d 0xc0cd805101b2))) (q (q (w 0x6c00688e50092 0x2a419840518006 0x29c130800d050a 0x16ea06cc00304d2) (w 0x3640908c2714fe 0x197c0018269014e 0x19a06cc00d0826 0xc02480d90482)) (q (w 0x482033c00d0826 0x96c069817f0a06 0x9cc13481ab014e 0x9840af40d38006) (w 0x2d64027851d1786 0x34c20982690036 0xc0cd800d00e2 0x1c6048800c809f)))) (q (q (q (w 0x1c40348c19034d 0x1442098067009e 0x3012027c003001a 0x14612585c905aa) (w 0x66c033c1c70225 0x246652878880e3 0x242069c6c10015 0x34464440d98496)) (q (w 0x336165877b019a 0x38b436082a71911 0x70c0668aeb044a 0x2d43ca802d01da) (w 0x6c0cd862d0e76 0x33e4071877c819b 0x22fc0ca8225045a 0xaaa068c2f70556))) (q (q (w 0x48c0e6817f032a 0x5cc06881550efa 0x66c316873b016a 0x33417f80d90036) (w 0x18b43b9872d0e9e 0x13c02480710336 0x26c40640718006 0x1cec07580db071a)) (q (w 0x18b402486730dd6 0x66c28181df0a76 0x6ac00c817f00ea 0x26e0018273038e) (w 0xaac307828f1821 0x226044800c819b 0x3360cd80cd02e5 0x66c0668c8700a5))))))) (q (q (q (q (q (q (w 0x13c00180710136 0x65406f894280e3 0x161c011409b8356 0x20145e983f70b72) (w 0x984080800500b6 0xaac12580f918f2 0x6ac05380490136 0x66c3b9874f038e)) (q (w 0x16027800300e2 0xe6c1c882c70141 0x19cc3f987eb0fde 0x18b439d853b0dd6) (w 0x22fc1128be08047 0x1304317409b85ee 0xfdc44e83491922 0x161c02d880517a6))) (q (q (w 0x80c0728cf91912 0x8dc63c86c1054e 0x5cc12580f90386 0x90402480230136) (w 0x1dcc3a780050f2a 0x66c00d8945009e 0x16001800d00e2 0x16e414985f31395)) (q (w 0x14c15680df010a 0x5fc09d81b30346 0x9cc00681ab0032 0x19cc05740198006) (w 0x5cc17b853b0046 0x66c00d8945009e 0x64001800d0092 0x145a011c071000a)))) (q (q (q (w 0x165c2d6834d1856 0x33e4309800b03fe 0x8040e586c11612 0x3e40e1823718f2) (w 0x1413980190046 0x16001800d00e2 0x4f467c40198272 0x19cc2c288bf044a)) (q (w 0x2ce40f440238a76 0x248c642404f8562 0x8fc1fb834f1696 0x2c02681111416) (w 0x1e4400d8c5b044a 0x6043ca800304d2 0xbdc027821d009b 0x14079801b0046))) (q (q (w 0x18b4396874b0e7e 0x54a038c0190006 0x1c401682df015a 0x1c6001800504d2) (w 0x26e07988891355 0x2b600180a1800a 0x43408880d3009d 0x2d405681550efa)) (q (w 0x1400d804900e2 0x13e001862d0e76 0x13416f802d0045 0x6c134830f04c2) (w 0x1cfc00c800501e6 0x70c316872d0e96 0x26aa011c003009e 0x12d2026c6c11c32))))) (q (q (q (q (w 0x1df464482ff18c6 0x13413081190222 0x1c2c07989ab0162 0x70c316872d0a76) (w 0xc0278023000a 0xc044b2813e809b 0x134016838d004a 0x1d3c027824b0046)) (q (w 0x3431687730e5a 0x1407980030036 0x251405040238336 0x34001801b0046) (w 0x70c63c8c5a804b 0x64011802501f2 0x2b200cc0050006 0x4b40cd80190112))) (q (q (w 0x4b404d4019800a 0x340028019128a 0x23a001c0030036 0x5fc5b380bb172a) (w 0xbdc0d5811f024e 0xd5c06f833c800b 0x29fc19e400d8a52 0x1e243398005001a)) (q (w 0x1629d85290a26 0x34bc473842b0155 0x14ec37f87890c7e 0x28d40548546801b) (w 0x14a4289800d069e 0xa00cc0030092 0x27fc40e4005800a 0x8e093858514de)))) (q (q (q (w 0xc343e48a6f0fdd 0xa8a011c77d0046 0x1e843b780f11d56 0x1ab401187811216) (w 0x19f433986ff0d96 0xc28987890a76 0x6400280490a52 0x5440d1833e800b)) (q (w 0x66c00c8005089e 0x18142348238800b 0x7f41ab854900b6 0x14ca00cc0490006) (w 0x2ec0bf82771d0e 0x2c0c438834f0032 0x57401985a3092e 0x14ec37585290006))) (q (q (w 0x1d2c3ac867d0d96 0x6631d82bb0092 0x1243c382990f15 0x1600281c70f22) (w 0x161413a822d0889 0xbdc0dc812703a6 0x140b980010336 0x1bc71340058006)) (q (w 0x960d980048047 0x2e41a783c501e1 0x1a417d878d1456 0x140e580490016) (w 0x144c3c48795066a 0x5fa019c0030a52 0xdb4019811b03e2 0xce00280250006)))))) (q (q (q (q (q (w 0x37f428881650e89 0x2cc3c0404d8f1a 0x1340b4877d199e 0x14ec4588673067e) (w 0x124019867d0d5a 0x15dc0c080050396 0x94001836d0a52 0xcc0a8833e8067)) (q (w 0x1fba019c0050396 0x1d34048404f81f6 0x1e2406282a50d52 0x6043c085290a26) (w 0xc02481b90aee 0x14a401280050496 0x144400c89f880e3 0x3304489840105e6))) (q (q (w 0x22c445f833711de 0xf2433e86cb0a76 0x37f444d84208033 0x89467c805b0f2a) (w 0x14ec37583c90032 0x15dc0c0867d0d5a 0xdc200cc5290006 0x644d9802b13e2)) (q (w 0x254125827102fa 0x1e2466e87808033 0xc2bb81810032 0x14a401980050496) (w 0x19f435680250092 0x1064630401980e2 0x640bd80bb04e2 0x94002800300e2)))) (q (q (q (w 0x15dc0c08cdc8033 0xc294867d0d5a 0x1e041c680050496 0x234073402b8032) (w 0x5ec03b8271010e 0xcc00c81510056 0x160cd8025000a 0x1400189490505)) (q (w 0x9646c87e68033 0xda45fe80a91469 0x389c29c8a348057 0xcc0548cec8067) (w 0x1c60d5893d0b72 0x1e8203bcd2f02c1 0x1dc27c80b101de 0x32443c481710e8a))) (q (q (w 0xf1c1a583c31a7a 0x16c41f88393075e 0x37c51a81fd069e 0xbc038822514fe) (w 0x4ec0d186670056 0x5fc00c80a70092 0xd8412d81ab0666 0xbe00180050a52)) (q (w 0x2a62038cc2910cd 0x1d7c3e540779036 0xa4c52e80568113 0x15e0518bc11a7a) (w 0x1d2c084875919c9 0xc12e825b0356 0x1e1415d85df0a52 0x1d8a046c019000a))))) (q (q (q (q (w 0x1f44047c10915ee 0xc12e825b0f9e 0x23c40e40958a52 0x1e1404a808d104a) (w 0x5fc00c80a700ae 0x68c02481ab00e2 0x96c002813b0cce 0x15e294800304ba)) (q (w 0x13e3d9804f000d 0x1ebc038c0fb18c5 0x1f0a047c7cb0f9e 0x234403881d00e2) (w 0x1240178057011e 0x1fbc67787ea80af 0xaec68f80d680e3 0x1b943c4808900e2))) (q (q (w 0x15c3c48a430a92 0xc024813b0cce 0xbc00c8529000a 0x22b44b040198366) (w 0x6402bc151005f 0x76c0014019800a 0x8b403b808e811b 0x74c046879505ee)) (q (w 0xeb203bc00305b6 0x1ecc3f781d1099e 0x16c02240958092 0x25415d883b004a) (w 0x34e44674025818a 0x943e487cf0f5e 0x8b43ca80258092 0xbdc0e980770f12)))) (q (q (q (w 0x1416d81730092 0xa0a022c0190006 0x64001800505b6 0x24037837880ef) (w 0xc16d827102fe 0x1214058896a80df 0x325467c81dd00b6 0x1e543c287810576)) (q (w 0x1bc0be811b0016 0x1dc046825d0496 0x14a402280030032 0x123c46d406f800a) (w 0x1f243f881d1018a 0x28615d88408137 0x1f3c054c6e90fa1 0x26e3c4809b0142))) (q (q (w 0x348c3c0876f1081 0x38b402d81810136 0xb6c0bf8c7906f2 0x26e3ca87890006) (w 0xcda050c1d112c9 0x1d3436180a10576 0x31415286a90d4e 0x2a605487888143)) (q (w 0x60411280a10f01 0x46c005830f032e 0xb743c4824b0136 0x25204dc7950006) (w 0x33e204ac7c9018a 0xa8402d86a7018e 0x28606282bb12d6 0x9601280951792)))))))) (q (q (q (q (q (q (w 0x1e2412587950136 0x1c405080888137 0x1bc3c4809b0dca 0x11412580770092) (w 0x1402b8019000a 0x133c60740058336 0x11647d8ac48033 0x1df43db80190f9d)) (q (w 0x15e12e82d88033 0x1f42037c1390009 0x31418d87af001e 0x34ba007c7891356) (w 0x19bc1e688fb193e 0x1de37880c50cda 0x1f5c3e780a90f91 0x1de3c4874500ee))) (q (q (w 0x2a04dc2dd0015 0xc08b811900ae 0x15e294800501e6 0x26e08681110135) (w 0x1f3c2c484cf0c5d 0x26c3be87b70faa 0xc3ca85130f12 0x14a4037800501e6)) (q (w 0xe24546409b80ae 0x1e04137878d009a 0x136058853b1162 0x8843be8d91000d) (w 0x33e40dc8225009a 0x1e2402d825d18c2 0xc4d5828b0296 0x14a4037800501e6)))) (q (q (q (w 0x14ec385867300ae 0xb7410f404d8136 0x1143d7409b8006 0x52c420866d0f9e) (w 0x11472a8094808b 0x135c022c7890f2a 0x60402d8b8b025e 0x38b467c8c5b0442)) (q (w 0x26c00182dd01e6 0x286002806f009a 0x31841f985390b9d 0x10ec14b87808153) (w 0x1e540128095008a 0x104c054805b0f12 0x2bd432e822100ee 0xb7404d80a1044a))) (q (q (w 0x1bc026800501e6 0x33e2012c5290006 0x94037800501ea 0x201c63187c2808b) (w 0x23c003863b103a 0x1e5416b8088800f 0x31843c4838b00b6 0x444005809d04ba)) (q (w 0x89457a8007021a 0x14a40128057008a 0x140798003009a 0x133c4ea400780de) (w 0x1df43c58c570f22 0xb743ca809b0442 0x96002806f0006 0x882022c2211249))))) (q (q (q (q (w 0x1e2a026c003066a 0xb407984b51a62 0x15e29d870b071a 0x1e3402b80c90431) (w 0x14a4037804d1d72 0x960028007004a 0x14a401283350089 0xbc00380050006)) (q (w 0x160cd800702a2 0x46828ecd0fb9 0x1542003c003000a 0x6ac2948a110402) (w 0x960018005000e 0x296401282370aa1 0x66c0018005000e 0x1240198612800b))) (q (q (w 0x111a003c003000a 0x46c14980970be6 0x2c43d0809f004b 0xac003805b1106) (w 0x9640bf81a30092 0x140d580030a52 0x94148860e800f 0x14a412c817f090a)) (q (w 0x140d180490356 0xc0028f150006 0x59c4fa86ba8057 0xbe29d88b1026a) (w 0x5dc0ba82310095 0x18c328864f0e6e 0xadc0178e5f096a 0x1ab439f80350546)))) (q (q (q (w 0x2244d588830e16 0x1c429d867d0e96 0x14ac561878900e6 0x12403a82770bf6) (w 0x2c400381a3067a 0x9640bf85f30bba 0x140d580030a52 0xac04282931e2a)) (q (w 0x9640bf81a30236 0x140d580030a52 0x29c00380230302 0x81c4d9400784b6) (w 0x124051802500e6 0x177403640238346 0x1d2c00787650c1e 0xfc2007c0490e8a))) (q (q (w 0x1cfc2d583f7029e 0x8c00787910e96 0x96c08d80a70092 0x8940d5825902fe) (w 0x14a406f853f0a92 0x1c53f800503b6 0x37f462f400f8006 0x1cfc50a88031032)) (q (w 0x14ec3a582f90dd6 0x29041244023844a 0x27843c540259782 0x14744d98ccf0efa) (w 0x19cc39f85ab07ee 0x89429d874b011e 0x1240118791004a 0x151c2a4834f001e)))))) (q (q (w 0x1c06f853f15ce 0x14294825902fe 0x169a003c1ab0006 0x289c21588190b12) (w 0x1d2c39f8089018a 0x1e241128549069e 0xcec29f85470092 0xc04e836104ba)) (q (w 0x37c12a400f8a52 0xb40098041188e 0x3c12d800702a2 0x14294825902fe) (w 0x1e09c81ab0006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,227),(1,1884206),(2,2031662),(3,1080963977603604526),(6,74961665939354409436602438),(8,911160140858051884759569080368),(12,65893172486464889925402650),(13,1581239),(14,136903090692231),(15,117659959156768),(16,14698537099),(19,8855473083358156079146),(20,47832447057934),(22,1761313),(29,50184320121860138040179832348880232454),(30,100955857984391787460165643),(31,11437499269896189689875),(33,136355548913724),(35,1085495068646310095),(36,219),(39,981897981350608960),(40,13651707633708506701906),(41,16711606438),(42,43433863675930),(44,117659958247438),(47,111834788935354930308956210),(51,131956831772787),(52,113809051181102),(53,968389382498607239),(68,8043708257723879186486),(69,8486484122404553154610),(70,14430101550),(71,981897980679520310),(72,13651707627113785745458),(73,1103501769634439283),(76,9150666050922397720618),(78,127004801294382),(82,932323193627697223),(92,614090803558139193378997846158),(101,11142297327020007612461),(103,36572404331758890657112070),(116,1080990362124550243),(123,8892344059001573703704),(131,33853797224871844670578728),(133,3320540048901900681222),(135,2332729673507765141262236626575370),(137,131956831313962),(143,12953559221),(155,63228898762790),(163,12953559197),(165,157232310468622),(171,2878016373708214689802),(172,19940691821694616254342440043199905824),(173,487304290122605574295806784790333489512486),(174,11806425149669825126432),(177,108207753141029769126404134),(183,4169401059855294529563),(185,103366039781530),(187,222104838832168),(194,31131758528153741401669642),(195,1378131176279400466),(196,284742833499844784083408519190),(203,113811265773614),(205,114),(208,1035920284480225327),(214,103915459821614),(216,1085491219147530397),(220,1040455770146414638),(226,2398324453952643661847),(230,12684992669),(233,12953559208),(236,8560329705972183662639),(237,15503909071),(246,109416273042152204662292544),(251,6936795525814429106327),(252,6936795525814429106322),(253,168229104672791),(259,12953297049),(262,9187564044321865908271),(266,13208413755560453529638),(271,14698111110),(272,10537361542),(273,131953543487535),(276,916177787546131378791088799762),(278,12684951709),(281,14429905043),(290,1992482575180009390086),(291,117661637206151),(294,12953493664),(296,9187564043226314096687),(306,13651626542522639245331),(307,15032762401),(311,8302016736098517442583),(320,111834788935341736169455670),(324,1035928528602734689),(351,1117019159479083107),(361,123158254698529),(386,9150621011631817146488),(387,59485386977857125768589656700469043210),(401,8523413693780991590447),(408,9150670554529072275598),(431,41210611668883499845170837058562293792),(440,14430126103),(454,704545),(477,1612345298024603689),(487,113812742193227),(495,1504246261309063182),(499,1918673076490464280591),(501,13577312604388730609711),(509,34155253821952659124469766),(527,886434588447329560670866243631),(546,10469515297),(551,123708951232545),(600,1558295504352788506),(602,104580127140965141401460814),(624,292760367212527630),(626,981890282352754721),(628,123160135155913),(637,508942495175147534),(649,74962256293718162583183475),(660,1859699),(662,113652235457531251960594505),(669,428),(686,297139463225581012236298698758),(692,1504245711217672239),(694,8855446081557708406826),(695,12987052816778924843040),(698,34759975013195857113907229),(706,9150666030031340830780),(723,1657386792527921200),(727,123708951240861),(736,50029926727699),(739,63228830932999),(743,1085495067505451150),(756,6576889867),(763,134704402956403),(764,5030631855191235327246594361122848),(766,463901001343385614),(770,1693419988130267192),(771,1693419988130136120),(776,355820107911782432),(786,208914994790460),(790,424),(791,66528171884636),(793,123151476981792),(801,213856219643910),(807,222652312666118),(808,224851335921670),(815,74962293182698311858643142),(818,19646963250823611354791942),(825,3514655),(826,3547423),(830,432),(832,3186983),(843,3547439),(846,3186995),(853,3449143),(854,3547447),(857,508950192964624416),(859,43433863675926),(861,1585390228767113248),(869,3547457),(877,517963990765641781),(878,74962256072979098611605536),(885,3514703),(888,1288077325875019802),(889,3187027),(895,3514711),(899,127007485247511),(901,3514715),(917,3449191),(918,3481959),(924,3416427),(925,3481963),(930,123159933321309),(933,413),(934,3416435),(935,3449203),(953,420),(976,117659959230487),(981,118211393020039),(1057,463901001410535466),(1071,74962293182702160149323976),(1077,63228831383590),(1084,14094090326),(1086,11142297321521979711530),(1087,11806425149669892284448),(1089,2147663886),(1090,123158188490785),(1095,15033958433),(1102,9150670554527931400392),(1112,3514721),(1122,12766074726298262585422),(1130,3481903),(1131,64985297241889629805297678),(1137,1013423728498024481),(1140,136905372336297),(1144,213310893555784),(1155,7674777839162485899286),(1170,12886179873),(1181,981898531508961418),(1188,132506654875817),(1190,1117005965138223182),(1192,544998783407841367),(1193,1918659564040838266886),(1194,1918673076490464280582),(1200,16174809121),(1202,1666398390298755122),(1206,66528171720760),(1211,416),(1212,13208332681418425950255),(1213,74961887183172657987985472),(1216,14020534422193027555388),(1220,1103481976277581939),(1229,508960089508675613),(1237,2147696662),(1243,123709823656089),(1245,1035933475129811008),(1246,16711557289),(1251,7584153680),(1252,63779392733266),(1266,66528171753532),(1271,1441187618644819997),(1272,72543851193611650849718387),(1274,9187519003380407468113),(1275,199019188731978),(1276,1117015867520909405),(1279,11806461178467179749408),(1289,63229167198250),(1298,26391433527334),(1299,47834259308566),(1301,123708011675801),(1308,463901001410535438),(1311,16711999657),(1324,127005875298350),(1331,157240296472590),(1333,4464621008333423632416),(1334,508942496047685664),(1354,63779258458189),(1371,190221619183645),(1374,208914994831452),(1380,7584055356),(1392,1711434386572714076),(1404,63229502742570),(1418,1540294300318351379),(1423,16712081639),(1452,981902930159935603),(1453,35738154893344),(1458,13208413748962376736809),(1459,1288077325875019790),(1464,111230362982079015997546604),(1484,28110587807869520008265734),(1486,15975173128199684227086),(1488,1121517816203444339),(1492,1745010702),(1499,1441218405574549536),(1501,1747432393037717551),(1503,222657211752454),(1507,1819489987075645487),(1523,15975704609030874193934),(1524,118210788909194),(1538,63779392602162),(1544,9187559539073843781747),(1545,127008760782983),(1548,132505044328590),(1555,1049465171377447046),(1557,16711917781),(1560,13824811023),(1561,1499200),(1571,8523413693231168536710),(1579,8121131123),(1584,93469629595694),(1588,1080930438875078768),(1591,1035927977571672118),(1630,13355960685452182904911),(1633,1540297598853333017),(1634,1085491219280551951),(1636,34758646685478119228637190),(1644,927841582420713487),(1646,1396163716932059174),(1648,508942495779250208),(1651,132504104632480),(1655,63228026216527),(1658,199019188731946),(1660,96768432914478),(1661,1085491219147604110),(1662,1080970024716599343),(1670,6577274922),(1672,950359589014364275),(1684,16643956851),(1688,12765664862997775507482),(1689,14630494237),(1692,1116992770998689846),(1718,126456051392551),(1725,1008926177123631179),(1731,16711655605),(1735,3408064),(1737,1396163716999208998),(1738,6125438744705404038538038238920710),(1748,224306882388040),(1765,11142342363015744405542),(1774,213858702778378),(1777,891425031574052344718489354278),(1787,1918673077040220094479),(1797,1035951067315855456),(1798,1010267275345448851108805279782),(1803,1657386790648553519),(1814,96768433111086),(1839,1080983767806246939),(1846,15975704552955713871886),(1859,3579087224651779645480),(1873,131955220652110),(1880,13208386727914703872047),(1882,111829881506892948152139803),(1902,16711590067),(1923,8117436682278578372756),(1930,136904701436071),(1939,10470228001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521806 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x5fc0d680690015 0x1c00081b903f2 0x2624307400f8006 0x65c124811f02e6) (w 0x6e4007817d0016 0x1c00180050002 0x318478a893a801f 0x8e00f8cf88027)) (q (w 0x14046801f0025 0x2402480070006 0x3374044400f801e 0x60433e86ad0027) (w 0x34442408789188e 0x7340b981f70496 0xc29481b902fe 0x7e0078049000e))) (q (q (w 0xc940fa89f50c65 0xc002874503a6 0x7dc6888480804b 0x7c012802b82e6) (w 0x1c00185290372 0x220a012c049001e 0x6b402d89f106e2 0x2fa2017c1d3064a)) (q (w 0x5fc0fa8e2d1e2a 0x14a40dc802f0012 0x9401580050006 0x7c0078049000e) (w 0x5cc0fa80228013 0x14a40dc800902fe 0x4a00fc0070006 0x60400f80138496)))) (q (q (q (w 0x243568789188e 0x12400185290cfa 0x3b740b94009801e 0x1c00280091b0e) (w 0x1e22007c2210013 0x87c00781db0032 0x3e00480f30006 0x2c424080930c1d)) (q (w 0x1bc43c480f31356 0x3cc047853b0ce6 0x24007821f0442 0x46094009800a) (w 0x26da000c09d18c2 0x113c2d78f271742 0x3e0a8800504ce 0x604116801302e5))) (q (q (w 0x4e1c6867d0d5a 0x3c9a00cc2d31109 0x13a00fc1d31456 0x4c00c801f088a) (w 0x6e4024800f188e 0x4004802d0a52 0x1392009c003000e 0x12d400c8d31003e)) (q (w 0x6e429d870b0442 0x3cc10f8529001e 0x241c6802d0026 0x66c00180070002) (w 0x60018005163e 0x140008a5900a5 0xbdc02140018006 0x34a404588788007))))) (q (q (q (q (w 0x5cc0fb824b1a22 0xe03380490006 0x16415282090225 0x2b22002c7a10f02) (w 0x51c17b877d1a66 0x26f419e40078f22 0x15cc2fb860c8013 0x3c1c0b484e91856)) (q (w 0x17745b8400f99fa 0x28ac3a28589157a 0x3c9c24080048027 0x1e42002c7730d56) (w 0x5fc00780050026 0x92c68880870012 0x1c0b981f903ee 0x1d2c39f87650092))) (q (q (w 0x1600080670006 0x1fca003c6dd0fe9 0x9c0038a6b15f2 0x1bdc11440098132) (w 0x25543288cbd049e 0x99406080c502ae 0x15342a781cf0312 0x26ec0c58af910d6)) (q (w 0x18b439687f3083e 0x71c03a81f8801f 0x440c5887d1b2a 0x2e7417b82b300c2) (w 0x8bc5368ce102ba 0x1cfc361867d001e 0x6631688d50e96 0x21ac02d80a519b1)))) (q (q (q (w 0x13ec70b89f70412 0x1f4c3e48c6f004e 0x363c3a687390032 0x662fd874b0e7e) (w 0x7e12782b3053d 0x3a4065815b02b1 0x400c87908047 0x2001c003000a)) (q (w 0xd6c66440199ada 0x2be4435854f054a 0x963f9841f0316 0x83c15b825707cd) (w 0x364c00f8dcb054a 0x314012822f0032 0x23543c0838d0002 0x1dcc355862d0e5a))) (q (q (w 0x1400187910033 0x181c1c181068007 0x1b0c3ac89ff0c0a 0xad414f40058576) (w 0x2d940bb401f849e 0x73c0e485230c9e 0x220c2fe82650182 0x7c3a7862d0e5a)) (q (w 0x963b986ab0316 0x22741fb80490d75 0x58c60c83310696 0x18b4396853b1162) (w 0x28940f58df6804f 0x95c5b289551426 0x194013805f0a46 0x7c012805b00c2)))))) (q (q (q (q (q (w 0x1d3c355862d0e5a 0x96000818b0ee6 0x6d40e786511c19 0x28e42fe82650182) (w 0x14bc3b9874f1106 0x9e316872d0316 0x10ca012c0250f29 0x1cc439a86f3177e)) (q (w 0x301422983830ab2 0xa6c14e896d0c0a 0x177c3a587590306 0x6d4302402b8182) (w 0x83c1088955057a 0x1e3a016c02b003e 0xe44a94025804a 0x284c68685c70b1e))) (q (q (w 0xefc5cc402f8bfa 0x91413d89e50c4a 0x5c43540338106 0x52c2f48033031a) (w 0x1d9429d86731106 0x14b43b9874f0b8a 0x1d2c3ac862d0e5a 0x9ec6d489e48067)) (q (w 0xcc412286510fa2 0x16c030805d19b2 0x171429680830066 0xa0463787d71a72) (w 0x1cb43a780250fa6 0x1d2c31687730eb2 0x364a01ac0030002 0x378c1be835d036e)))) (q (q (q (w 0xe60c589790a5e 0x1061fb8cc50d75 0x148c013404387e6 0xe62918038804f) (w 0x9e41dd8955005d 0x26ac15182a500fe 0x3ac4435837d060e 0x184032805d0a46)) (q (w 0x17ec2ce818b004e 0x1dcc355862d0e5a 0xc01a878f0002 0xdf40da855c805f) (w 0x21ac09b820f002e 0xbe0178780806b 0xc0a88ce712c1 0x88c19e4003805e))) (q (q (w 0xdf40ab402f823e 0x1acc0ab8188808b 0x1d3c39d800f0a9e 0x3ac41be81cf0ee6) (w 0x62c435862d0e5a 0x1e00480070097 0x2354007804b1b95 0x1dcc3a7862d0e76)) (q (w 0x8c3fa40098316 0x62c00385fb0012 0x18b439688d504ee 0x21fc15d8010800f) (w 0x209c3f9822f14da 0x1cfc361802f000e 0xc00087810e96 0x2605e803e800f))))) (q (q (q (q (w 0xe2007c11f0679 0x19432886df0e6e 0x62c2ce800900c2 0x210c51c80370bf6) (w 0x1dcc355862d0e5a 0x1c01280010f1e 0x17433287848047 0x9dc004802700c2)) (q (w 0x62c3b986ab0b3a 0x17ec0118225001e 0x1e3c0038003004a 0x932003c7810002) (w 0xc003896102a2 0x54412680188013 0x243c880070006 0x162ef80048007))) (q (q (w 0x21aa003c0cf0f29 0x18b43968eb1008a 0x52c02e878f0316 0x19d407989ab00aa) (w 0x1e0400180010cfa 0x26ac37887068007 0x83a004c67d0cea 0xa43c4400f838a)) (q (w 0x8ac002882e8033 0x17e43a58611045e 0xacc4f74023864e 0xe6c6ee810b1776) (w 0x12141a78569073e 0x30405e80b1001e 0x4c17b8980804b 0x1d9439f877b040e)))) (q (q (q (w 0x81c3d440138e96 0x12413780131cbe 0x1b2c37580250f0a 0x19cc5b387890296) (w 0x1a5c44180b70a76 0x1ff2009c0010cfa 0x81c0248423118a 0x1e7c27d87eb0902)) (q (w 0x2dc3c480131006 0x19cc4418b670162 0x30c4000853b0e16 0xf408540138002) (w 0x1bac339899b02de 0x132c1fd40258a76 0x205457081cf07be 0x9bc412856d1af6))) (q (q (w 0x1d9437580250092 0x220c06080bd0e96 0x429d86730296 0x20bc634802c804b) (w 0x1d643568785004a 0x1a5c29580230e96 0x220c06080bd0cfa 0x19cc0a58b670f12)) (q (w 0x1ed2012c0010a76 0x18bc3128129040e 0x253440387eb0f3e 0x52c05b80251d46) (w 0x1d9429d86731106 0x429580230e96 0x400180131862 0x1fe42ef802c8027))))))) (q (q (q (q (q (q (w 0x1a5c3a587590d5a 0x8e06080bd0cfa 0x1e52012c9550421 0x14ac007822b000a) (w 0x1a5c00088830e96 0xe6c46b40058cfa 0x2552007c81d13f2 0x1814108801f057a)) (q (w 0x9bc00785df0056 0x25240ec85490092 0x1ab429580050046 0x9442ce874b0eb2) (w 0x19f434b80010296 0x220c06080bd0162 0x14ec3398b670f12 0xb440340058a52))) (q (q (w 0x2f40608005129a 0x14ac4418b670296 0x1ab434b853b0ce6 0x16743a587590cfa) (w 0x30c4000852904a2 0x1600080030026 0x241a007c1db0031 0x271c2d383f7040a)) (q (w 0x4e3a5873f0b12 0x28fc0ec85490f22 0x190c26588f08033 0x95c5708555152a) (w 0x2443ca8c570f16 0x18402e80130092 0x1dcc3a7874b0eca 0x76c00481450032)))) (q (q (q (w 0xc002800f0a52 0x1a004c7910002 0x1243c2878b0b82 0x24128888300c2) (w 0x14a41918789018a 0x3e0008003000a 0x1c5402d834f0085 0x9443a58883001a)) (q (w 0x14a41918789018a 0xe4c2ba878a801b 0xa402d8cfb0efa 0x3c024800d0362) (w 0x2429483230f12 0x1e0400180050002 0x155c743856e8007 0x29b41f584050022))) (q (q (w 0x22c41178e1710fe 0x1cfc33e86cb0a76 0x1ada002c5890e96 0x26032867d1cda) (w 0x1382006cc330005 0x1e44000822f1862 0x2f9a007c0031866 0x2722009c67514ce)) (q (w 0x2c7c00740198066 0x1a040c98024803f 0x14a011c22b1776 0x148c2f480350302) (w 0x15434b80790f1e 0x1942fd867d0d6e 0x7c3c380010b3a 0xea00fc00f0006))))) (q (q (q (q (w 0x2f1c5dd864f0d02 0x15f42e240258456 0x540c385690422 0x2eec011869d002e) (w 0x5e00f8794802b 0x1d3c29d86eb0029 0x19433e86970ee6 0x5c5db85df002b)) (q (w 0x15400486cb00f2 0x14ac14a867d0d6e 0x1e1c00680030002 0x20403f89648013) (w 0x26ac4418061019e 0x301200bc7730e9e 0x33a011c07b00fa 0x7ec5ad402780c2))) (q (q (w 0x179c18486a10b8a 0xd40c681850c9e 0xafc5ce85e9044e 0x1943b9874f1056) (w 0x15403c867d0d2e 0x545ce40298d6e 0x15403c867d00ca 0x148c00c40158d6e)) (q (w 0x2edc00a80198bbe 0x1b2c03280290bbe 0x8c01340158cfa 0x201c4a68019002e) (w 0x2400680151002 0xc14a8001003e 0x2062004c00f0b3a 0x1fba007c821021e)))) (q (q (q (w 0xab4024824b1d6a 0x6c441814b0162 0x1dcc3a7853b0ce6 0x7e05f85c0802b) (w 0x3384536822f0021 0x43a5873f0bf6 0x3458f852b0f22 0x6840bd8c10801b)) (q (w 0x4600e800100a6 0x89447481a100a5 0x4e33e80010026 0x1042e7820d00a5) (w 0x44024801300b6 0x429d88b1001a 0x360018009003a 0x16144b286db0489))) (q (q (w 0x1fbc061842b020a 0x52c03c87f90fda 0x1d3c441853b0ce6 0x1b6c5ad40118ee6) (w 0x30c5df81770586 0x203c40c82270456 0x4427d84e1105e 0xa54441814b0092)) (q (w 0x400d853b0ce6 0x5c01180ce8023 0x4e03088130bbe 0x242002c0051029) (w 0x7628987730e9e 0x1400e801f0489 0x3c6708a6d04fe 0x18402e83d5052a)))))) (q (q (q (q (w 0x4402487850026 0x14a4289801b0a56 0x91404840058002 0xa546708a6d04fe) (w 0xd3c58a806100ba 0x1bfc02d80050172 0x1243c280130a76 0x6c00887730e9e)) (q (w 0x3e00085290a26 0x2c5400780cf105d 0x4c00280b9069e 0x4402d80610f0a) (w 0x14a4289853b0dfe 0xc004801b0002 0x82400a4005801a 0x26ec10a81ed19ea))) (q (q (w 0x6c3fc87f30fea 0x25dc39c87730e56 0x315c01185c0801f 0x18400387950f16) (w 0x124000800f09f6 0xc00680050f22 0x52c01284e0800b 0x5c05f80c3019e)) (q (w 0x2edc34b853b0ce6 0x3da003c67d0d96 0x1fbc2158ab71986 0x1fe43f6804906be) (w 0x1bfc29583d50036 0x3e0ed853b0e16 0x3c3ca80070f11 0x14ac14a800103b6)))) (q (q (q (w 0x24002800d0006 0x108c02882ac800f 0x84005806b01aa 0x25ec3f8400f8466) (w 0x9142e240118036 0x177c00b80610046 0x382c40f8019176e 0xc400883050512)) (q (w 0x19f436582950016 0x2e11987730e9e 0x104c5ac885f1139 0x400787ab0016) (w 0x1c3b9874f000a 0x60018009001a 0x382c40a89511015 0x2e12383050512))) (q (q (w 0x104c32f8c27008d 0x412380490016 0x240018005000e 0x33bc3c54001801a) (w 0x1e1c0008049071a 0x1649280008007 0x12003c88f0001 0x1c001800111c6)) (q (w 0x12c402d83ce800b 0xd3c29d870b1752 0x1e2c21580fb144e 0xe3400d8781018a) (w 0x1df40a3833e800f 0xc0248151000e 0xcd8001000a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h8 h31 h55 h59 h61 h72 h79 h92 h95 h108 h117 h123 h125 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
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
  have u62 := (R (R (R Z3917 u8 8) u72 72) u126 126)
  have good : Claims4 f s2521806 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4108,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1129,Z2019,Z3091⟩,⟨(R u1 Z424 1),(R u18 Z1303 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3498⟩,⟨(R u15 Z631 15),Z1506,(R u63 (R u15 Z2401 15) 63),Z3724⟩,⟨Z917,(R u34 Z1811 34),(R (R (R u53 Z2722 53) u55 55) u61 61),(R (R Z3901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4137,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1180 u95 95) u119 119),(R Z2063 u72 72),(R u62 Z3197 62)⟩,⟨Z489,(R (R Z1364 u31 31) u59 59),Z2243,Z3560⟩,⟨(R Z668 u79 79),(R Z1550 u126 126),Z2488,Z3765⟩,⟨Z962,(R u53 Z1872 53),Z2875,Z3929⟩⟩,⟨⟨(R u65 Z226 65),Z1217,Z2102,(R u63 Z3274 63)⟩,⟨(R u15 Z529 15),Z1406,Z2329,Z3613⟩,⟨(R u15 Z726 15),(R (R Z1656 u95 95) u128 128),(R Z2643 u119 119),Z3827⟩,⟨(R u82 Z1009 82),(R u98 Z1932 98),Z2922,Z3958⟩⟩,⟨⟨(R u15 Z317 15),Z1262,(R u98 Z2148 98),Z3385⟩,⟨Z565,(R (R Z1470 u31 31) u61 61),Z2362,Z3670⟩,⟨Z793,(R Z1770 u33 33),Z2679,Z3866⟩,⟨Z1076,(R Z1983 u55 55),Z2968,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1141,(R Z2034 u8 8),(R Z3096 u59 59)⟩,⟨(R u65 Z441 65),(R u82 Z1322 82),Z2224,Z3517⟩,⟨Z637,(R u62 Z1513 62),Z2448,Z3738⟩,⟨Z934,(R u98 Z1829 98),(R u62 (R u53 Z2755 53) 62),(R (R Z3907 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4155,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1186,Z2070,(R u62 (R Z3201 u61 61) 62)⟩,⟨Z498,(R (R Z1388 u92 92) u95 95),Z2294,Z3574⟩,⟨Z681,Z1617,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3786⟩,⟨(R Z967 u81 81),Z1887,(R Z2883 u55 55),Z3936⟩⟩,⟨⟨(R u65 Z233 65),(R Z1234 u72 72),(R Z2112 u97 97),Z3321⟩,⟨Z541,Z1412,Z2333,Z3618⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1736 98),Z2647,Z3832⟩,⟨(R u53 Z1027 53),(R u98 Z1942 98),(R (R Z2938 u59 59) u61 61),Z4035⟩⟩,⟨⟨Z342,Z1273,(R u98 Z2161 98),Z3456⟩,⟨(R Z613 u108 108),(R u125 Z1480 125),(R Z2376 u126 126),Z3684⟩,⟨Z819,Z1789,Z2683,Z3875⟩,⟨(R u18 Z1087 18),Z1991,(R u62 Z2977 62),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4121,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1155 u31 31) u55 55),Z2043,(R (R (R Z3121 u92 92) u108 108) u123 123)⟩,⟨(R u65 Z449 65),(R u82 Z1334 82),Z2230,Z3539⟩,⟨Z652,Z1527,Z2459,Z3749⟩,⟨(R Z940 u17 17),(R Z1850 u108 108),(R u62 Z2767 62),(R (R Z3914 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,Z1197,Z2083,(R u63 (R u62 Z3266 62) 63)⟩,⟨Z512,(R (R Z1393 u95 95) u123 123),(R Z2302 u61 61),Z3582⟩,⟨Z714,(R Z1628 u31 31),(R (R Z2619 u55 55) u59 59),Z3793⟩,⟨(R u18 Z974 18),Z1905,Z2904,Z3945⟩⟩,⟨⟨Z244,Z1242,Z2117,Z3327⟩,⟨Z548,Z1418,(R u62 Z2341 62),Z3633⟩,⟨Z777,Z1751,Z2655,Z3840⟩,⟨(R u53 Z1043 53),(R u98 Z1949 98),Z2947,Z4041⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R Z1285 u81 81),Z2174,Z3464⟩,⟨(R (R Z617 u92 92) u108 108),(R u125 Z1492 125),(R u63 Z2385 63),Z3692⟩,⟨(R (R Z827 u72 72) u79 79),(R Z1794 u97 97),Z2693,Z3882⟩,⟨(R u82 Z1107 82),(R (R Z2008 u111 111) u119 119),Z2995,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4129,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1167,(R Z2059 u72 72),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z459,Z1344,Z2236,Z3545⟩,⟨Z664,Z1534,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3760⟩,⟨Z951,(R u53 Z1860 53),(R (R (R Z2801 u114 114) u117 117) u126 126),Z3923⟩⟩,⟨⟨(R u1 Z207 1),Z1210,Z2091,(R u63 Z3270 63)⟩,⟨(R u15 Z519 15),Z1400,(R u125 Z2312 125),Z3591⟩,⟨Z720,Z1646,Z2630,Z3803⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128),Z3951⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),Z1254,(R u34 Z2128 34),Z3337⟩,⟨(R Z560 u79 79),Z1453,Z2351,Z3641⟩,⟨(R u15 Z783 15),Z1765,(R Z2670 u50 50),Z3858⟩,⟨Z1063,Z1965,(R u125 Z2957 125),Z4050⟩⟩,⟨⟨(R u1 Z417 1),(R u18 Z1290 18),(R Z2195 u59 59),Z3489⟩,⟨(R u15 Z621 15),Z1501,(R u63 Z2394 63),Z3716⟩,⟨(R u82 Z906 82),(R u34 Z1800 34),(R u53 Z2706 53),Z3886⟩,⟨(R u82 Z1115 82),Z2013,(R (R Z3017 u114 114) u126 126),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4110,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1130,Z2025,(R Z3092 u59 59)⟩,⟨(R u1 Z426 1),(R u18 Z1306 18),(R (R Z2220 u108 108) u123 123),Z3500⟩,⟨(R u15 Z632 15),(R u62 Z1507 62),(R u63 (R u15 Z2402 15) 63),Z3726⟩,⟨Z922,(R u34 Z1813 34),(R (R (R u53 Z2724 53) u55 55) u61 61),(R (R Z3902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4138,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1181 u95 95) u119 119),Z2064,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z491,(R (R Z1366 u31 31) u59 59),Z2247,Z3561⟩,⟨Z671,(R Z1551 u126 126),(R u53 Z2499 53),Z3773⟩,⟨Z963,(R Z1874 u33 33),Z2878,Z3930⟩⟩,⟨⟨(R u65 Z227 65),Z1223,Z2103,Z3317⟩,⟨(R u15 Z530 15),Z1407,Z2330,Z3614⟩,⟨(R u15 Z729 15),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2644 u123 123),Z3828⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61),Z3959⟩⟩,⟨⟨(R u15 Z318 15),Z1264,(R u98 Z2151 98),Z3424⟩,⟨Z592,(R (R Z1471 u31 31) u61 61),Z2364,Z3680⟩,⟨Z796,Z1777,Z2680,Z3868⟩,⟨(R u18 Z1077 18),(R Z1984 u55 55),Z2969,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4115,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1151 u31 31) u55 55),Z2039,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨(R u65 Z443 65),(R u82 Z1323 82),Z2226,Z3524⟩,⟨Z643,(R u62 Z1515 62),Z2453,Z3739⟩,⟨Z935,(R u98 Z1837 98),(R u53 Z2757 53),(R (R Z3908 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1187,Z2076,(R u63 Z3235 63)⟩,⟨Z504,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2297 u61 61),Z3575⟩,⟨Z694,Z1618,Z2594,Z3787⟩,⟨(R Z969 u81 81),Z1893,(R Z2884 u55 55),Z3937⟩⟩,⟨⟨(R u65 Z237 65),Z1235,(R Z2114 u97 97),Z3323⟩,⟨Z542,Z1413,(R u62 Z2335 62),Z3619⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1739 98),Z2652,Z3833⟩,⟨(R u53 Z1032 53),(R u98 Z1943 98),(R u125 Z2943 125),Z4038⟩⟩,⟨⟨Z345,Z1274,(R u98 Z2163 98),Z3460⟩,⟨(R (R Z614 u92 92) u108 108),(R u125 Z1482 125),(R Z2378 u126 126),Z3686⟩,⟨Z822,Z1790,Z2690,Z3879⟩,⟨(R u18 Z1089 18),Z1997,(R u62 Z2978 62),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4122,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1156,Z2045,(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128)⟩,⟨(R u65 Z450 65),(R Z1337 u92 92),Z2231,Z3540⟩,⟨Z653,Z1528,Z2460,Z3756⟩,⟨(R Z941 u17 17),Z1852,(R u62 Z2768 62),(R (R Z3915 u8 8) u72 72)⟩⟩,⟨⟨(R u1 Z195 1),Z1200,(R Z2086 u33 33),(R u63 (R u62 Z3267 62) 63)⟩,⟨(R u15 Z513 15),Z1395,Z2307,Z3585⟩,⟨Z716,(R Z1629 u31 31),(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128),Z3946⟩⟩,⟨⟨Z281,Z1247,(R u34 Z2119 34),Z3328⟩,⟨Z554,Z1420,(R u62 Z2343 62),Z3635⟩,⟨(R u15 Z778 15),Z1754,Z2656,Z3848⟩,⟨(R Z1044 u17 17),(R u98 Z1950 98),Z2948,Z4044⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),(R Z1286 u81 81),Z2179,Z3465⟩,⟨Z618,(R u125 Z1493 125),(R u63 Z2388 63),Z3697⟩,⟨(R (R Z828 u72 72) u79 79),(R Z1795 u97 97),(R Z2696 u114 114),Z3883⟩,⟨(R u82 Z1109 82),(R (R Z2009 u111 111) u119 119),Z3007,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4130,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1176 u95 95),(R Z2060 u72 72),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z471,Z1349,Z2240,Z3546⟩,⟨(R Z665 u79 79),Z1538,(R (R Z2485 u111 111) u128 128),Z3762⟩,⟨Z952,(R u53 Z1866 53),(R (R (R Z2804 u114 114) u117 117) u126 126),Z3924⟩⟩,⟨⟨(R u1 Z211 1),Z1212,Z2093,(R u63 Z3271 63)⟩,⟨Z522,Z1401,(R u125 Z2319 125),Z3594⟩,⟨Z721,(R (R Z1653 u92 92) u95 95),Z2636,Z3806⟩,⟨(R u82 Z999 82),(R u34 Z1917 34),(R (R Z2910 u119 119) u128 128),Z3952⟩⟩,⟨⟨Z300,(R Z1256 u17 17),(R u34 Z2131 34),Z3339⟩,⟨(R Z561 u79 79),Z1455,Z2356,Z3642⟩,⟨(R u15 Z784 15),Z1766,(R Z2671 u50 50),Z3859⟩,⟨(R (R Z1071 u81 81) u117 117),Z1971,(R Z2962 u123 123),Z4053⟩⟩,⟨⟨(R u1 Z420 1),(R u18 Z1293 18),(R Z2196 u59 59),Z3493⟩,⟨(R u15 Z622 15),Z1502,(R u63 Z2396 63),Z3718⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),(R u53 Z2710 53),(R (R Z3895 u8 8) u72 72)⟩,⟨(R u82 Z1119 82),Z2014,Z3071,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4111,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1132,Z2028,(R Z3093 u59 59)⟩,⟨(R u65 Z434 65),Z1311,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3505⟩,⟨(R u15 Z633 15),(R u62 Z1509 62),Z2435,Z3733⟩,⟨Z924,(R u98 Z1826 98),(R (R (R u53 Z2726 53) u55 55) u61 61),(R (R Z3903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4139,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,Z2065,(R u62 (R Z3199 u61 61) 62)⟩,⟨Z492,(R (R Z1367 u31 31) u59 59),Z2276,Z3563⟩,⟨Z674,(R Z1552 u126 126),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3774⟩,⟨(R Z964 u81 81),Z1880,(R Z2880 u55 55),Z3931⟩⟩,⟨⟨(R u65 Z231 65),Z1226,Z2106,Z3318⟩,⟨(R u15 Z531 15),Z1410,Z2331,Z3615⟩,⟨(R u15 Z735 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2645 u119 119) u123 123),Z3829⟩,⟨(R Z1021 u92 92),(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61),Z4032⟩⟩,⟨⟨(R u15 Z320 15),Z1265,(R u98 Z2152 98),Z3445⟩,⟨Z593,(R (R Z1473 u31 31) u61 61),Z2368,Z3682⟩,⟨Z815,Z1778,Z2681,Z3873⟩,⟨(R u18 Z1081 18),Z1985,(R u62 Z2971 62),Z4061⟩⟩⟩,⟨⟨⟨⟨Z88,Z4118,Z88,Z88⟩,(R (R Z1153 u31 31) u55 55),Z2040,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z446 65),(R u82 Z1331 82),Z2228,Z3536⟩,⟨Z650,(R u62 Z1516 62),Z2456,Z3741⟩,⟨Z936,(R u98 Z1838 98),(R u62 (R u53 Z2761 53) 62),(R (R Z3909 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z4162,Z187,Z187⟩,Z1189,Z2077,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z509 u66 66),(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2299 u61 61),Z3579⟩,⟨Z695,Z1620,(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨(R u18 Z971 18),(R (R Z1901 u97 97) u117 117),Z2897,Z3938⟩⟩,⟨⟨(R u65 Z238 65),Z1236,(R Z2115 u97 97),Z3324⟩,⟨Z546,Z1414,(R u62 Z2337 62),Z3620⟩,⟨(R (R u15 Z749 15) u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2653,Z3835⟩,⟨(R u53 Z1038 53),(R u98 Z1944 98),(R u125 Z2944 125),Z4039⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1277,Z2170,Z3462⟩,⟨(R (R Z615 u92 92) u108 108),(R u125 Z1483 125),(R Z2379 u126 126),Z3688⟩,⟨(R (R Z824 u72 72) u79 79),Z1791,Z2691,Z3880⟩,⟨(R u18 Z1094 18),(R (R Z2005 u111 111) u119 119),(R Z2989 u50 50),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4124,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1158,Z2051,(R (R (R Z3123 u92 92) u108 108) u128 128)⟩,⟨(R u65 Z452 65),Z1341,Z2233,Z3542⟩,⟨Z654,Z1529,Z2476,Z3758⟩,⟨Z948,Z1854,(R u62 Z2773 62),(R (R Z3916 u8 8) u72 72)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1205 u8 8),(R Z2088 u33 33),(R u63 (R u62 Z3268 62) 63)⟩,⟨(R u15 Z517 15),Z1398,(R u125 Z2308 125),Z3586⟩,⟨Z718,(R Z1630 u31 31),Z2623,Z3799⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),(R (R Z2907 u119 119) u128 128),Z3949⟩⟩,⟨⟨Z282,Z1248,(R u34 Z2122 34),Z3333⟩,⟨Z558,Z1447,(R u62 Z2345 62),Z3637⟩,⟨(R u15 Z780 15),Z1763,Z2664,Z3849⟩,⟨Z1051,Z1958,(R u125 Z2955 125),Z4046⟩⟩,⟨⟨Z406,(R Z1287 u81 81),(R Z2191 u59 59),Z3467⟩,⟨(R u15 Z619 15),(R Z1494 u95 95),(R u63 Z2390 63),Z3703⟩,⟨(R u18 Z890 18),(R Z1796 u97 97),(R Z2697 u114 114),Z3884⟩,⟨(R u82 Z1113 82),(R (R Z2010 u111 111) u119 119),(R (R Z3012 u114 114) u126 126),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4131,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2061 u72 72),(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨Z486,Z1355,Z2241,Z3553⟩,⟨(R Z666 u79 79),Z1540,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3763⟩,⟨Z960,Z1867,Z2859,Z3925⟩⟩,⟨⟨(R u1 Z212 1),Z1213,Z2094,(R u63 Z3272 63)⟩,⟨(R u15 Z524 15),Z1403,(R u125 Z2322 125),Z3595⟩,⟨Z722,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2641 u119 119) u123 123),Z3823⟩,⟨(R u82 Z1000 82),(R u34 Z1918 34),Z2912,Z3955⟩⟩,⟨⟨(R u15 Z314 15),(R Z1259 u17 17),(R u34 Z2134 34),Z3341⟩,⟨(R Z563 u79 79),Z1464,Z2357,Z3644⟩,⟨(R u15 Z787 15),(R Z1768 u33 33),(R Z2673 u50 50),Z3860⟩,⟨(R (R Z1072 u81 81) u117 117),(R Z1979 u55 55),Z2965,Z4054⟩⟩,⟨⟨(R u1 Z421 1),(R u18 Z1297 18),Z2211,Z3495⟩,⟨Z628,Z1503,(R u63 (R u15 Z2398 15) 63),Z3719⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R u53 Z2719 53),(R (R Z3896 u8 8) u72 72)⟩,⟨(R u82 Z1120 82),Z2016,Z3085,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1135,(R Z2033 u8 8),(R Z3094 u59 59)⟩,⟨(R u65 Z440 65),(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3506⟩,⟨(R u15 Z634 15),(R u62 Z1510 62),Z2446,Z3735⟩,⟨Z926,(R u98 Z1828 98),Z2753,(R (R Z3906 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4154,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1184,Z2067,(R u62 (R Z3200 u61 61) 62)⟩,⟨Z497,Z1381,Z2285,Z3572⟩,⟨Z675,Z1606,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3784⟩,⟨(R Z966 u81 81),Z1882,(R Z2881 u55 55),Z3934⟩⟩,⟨⟨(R u65 Z232 65),(R Z1231 u72 72),(R Z2111 u97 97),Z3319⟩,⟨Z536,Z1411,(R u62 Z2332 62),Z3616⟩,⟨(R (R u15 Z745 15) u31 31),(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z3830⟩,⟨Z1023,(R u98 Z1938 98),(R (R Z2935 u59 59) u61 61),Z4034⟩⟩,⟨⟨(R Z323 u8 8),Z1267,(R u98 Z2160 98),Z3452⟩,⟨(R Z612 u92 92),Z1478,Z2370,Z3683⟩,⟨Z816,Z1780,Z2682,Z3874⟩,⟨(R u18 Z1083 18),Z1988,(R u62 Z2972 62),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4120,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1154 u31 31) u55 55),Z2042,(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128)⟩,⟨(R u65 Z447 65),(R u82 Z1332 82),Z2229,Z3538⟩,⟨Z651,(R u62 Z1520 62),Z2458,Z3745⟩,⟨Z937,(R u98 Z1841 98),(R u62 (R u53 Z2762 53) 62),(R (R Z3912 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4163,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,Z1191,Z2080,(R u63 (R u62 Z3265 62) 63)⟩,⟨(R Z510 u66 66),(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2300 u61 61),Z3581⟩,⟨Z703,Z1623,(R (R Z2616 u55 55) u59 59),Z3792⟩,⟨(R u18 Z972 18),(R (R Z1903 u97 97) u117 117),Z2898,Z3944⟩⟩,⟨⟨(R u65 Z239 65),Z1239,(R Z2116 u97 97),Z3325⟩,⟨Z547,Z1415,(R u62 Z2339 62),Z3632⟩,⟨(R (R u15 Z750 15) u31 31),Z1746,Z2654,Z3837⟩,⟨(R u53 Z1039 53),(R u98 Z1948 98),(R u125 Z2945 125),Z4040⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z1282 u81 81),Z2172,Z3463⟩,⟨(R (R Z616 u92 92) u108 108),(R u125 Z1491 125),(R Z2380 u126 126),Z3691⟩,⟨(R (R Z825 u72 72) u79 79),Z1792,Z2692,Z3881⟩,⟨(R u82 Z1103 82),(R Z2006 u111 111),Z2994,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4127,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1161,Z2054,(R u127 (R u125 Z3162 125) 127)⟩,⟨Z455,Z1343,Z2235,Z3543⟩,⟨Z663,Z1532,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3759⟩,⟨Z950,(R u53 Z1855 53),Z2795,Z3918⟩⟩,⟨⟨(R u1 Z206 1),(R Z1208 u8 8),(R Z2089 u33 33),(R u63 Z3269 63)⟩,⟨(R u15 Z518 15),Z1399,(R u125 Z2310 125),Z3589⟩,⟨Z719,(R Z1631 u31 31),Z2624,Z3800⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),(R Z2908 u119 119),Z3950⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1251,(R u34 Z2125 34),Z3335⟩,⟨(R Z559 u79 79),Z1452,(R u62 Z2348 62),Z3639⟩,⟨(R u15 Z781 15),Z1764,Z2665,Z3854⟩,⟨Z1052,Z1962,(R u125 Z2956 125),Z4048⟩⟩,⟨⟨(R u1 Z408 1),Z1288,(R Z2193 u59 59),Z3488⟩,⟨(R u15 Z620 15),Z1500,(R u63 (R u15 Z2392 15) 63),Z3706⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1799,(R Z2699 u114 114),Z3885⟩,⟨(R u82 Z1114 82),Z2011,(R (R Z3016 u114 114) u126 126),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4135,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1179 u95 95) u119 119),(R Z2062 u72 72),(R u62 Z3194 62)⟩,⟨Z488,(R (R Z1363 u31 31) u59 59),Z2242,Z3559⟩,⟨(R Z667 u79 79),(R Z1549 u126 126),(R (R Z2487 u108 108) u128 128),Z3764⟩,⟨Z961,(R u53 Z1868 53),Z2872,Z3928⟩⟩,⟨⟨(R u65 Z221 65),Z1215,Z2100,(R u63 Z3273 63)⟩,⟨(R u15 Z525 15),Z1404,(R Z2324 u111 111),Z3596⟩,⟨(R u15 Z725 15),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z2642 u119 119) u123 123),Z3826⟩,⟨(R u82 Z1008 82),(R u34 Z1922 34),Z2921,Z3957⟩⟩,⟨⟨(R u15 Z315 15),(R Z1260 u17 17),(R u34 Z2137 34),Z3382⟩,⟨(R Z564 u79 79),(R (R Z1469 u31 31) u61 61),Z2359,Z3651⟩,⟨Z789,(R Z1769 u33 33),Z2678,Z3861⟩,⟨(R (R Z1074 u81 81) u117 117),(R Z1982 u55 55),(R u62 Z2966 62),Z4055⟩⟩,⟨⟨(R u1 Z423 1),(R u18 Z1299 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3496⟩,⟨(R u15 Z630 15),(R u62 Z1504 62),(R u63 Z2399 63),Z3722⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1810 34),(R (R (R u53 Z2721 53) u55 55) u61 61),(R (R Z3900 u8 8) u72 72)⟩,⟨Z1126,Z2017,Z3087,Z4105⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
