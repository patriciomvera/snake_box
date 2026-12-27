import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2577777 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4353710855362368126998) (lf 576512435256164384) (lf 131951059927056)) (node (lf 114910844559501) (lf 4362592311) (lf 62129722712141) (lf 1876131)) (node (lf 8117414157133615939732) (lf 1663051) (lf 2039929) (lf 1597530)) (node (lf 90068884478223274941366282) (lf 14832836821) (lf 1056881) (lf 90068884478223274941366282))) (node (node (lf 13355786375) (lf 66524279136281) (lf 1941733) (lf 131951596797976)) (node (lf 14161436819) (lf 106115557171377) (lf 1974385) (lf 113261375242286)) (node (lf 35736342732825) (lf 15906513101) (lf 136905574121656) (lf 131955220676686)) (node (lf 4058562945784431853582) (lf 122060287819926) (lf 3326247) (lf 4058562945784431853582))) (node (node (lf 13624254603) (lf 67623924949019) (lf 62129454243913) (lf 133051376877596)) (node (lf 12282175639) (lf 1679555) (lf 1990771) (lf 128655075131446)) (node (lf 352291) (lf 1712209) (lf 16846315707) (lf 16107044965)) (node (lf 62126769446959) (lf 1117012018828214424) (lf 3342675) (lf 62126769446959))) (node (node (lf 43433863553039) (lf 1548349) (lf 1925227) (lf 16107044894)) (node (lf 50029859659787) (lf 13893165191) (lf 1126034063570387122) (lf 136351925076026)) (node (lf 100617059360903) (lf 132505178546321) (lf 974959) (lf 15704490090)) (node (lf 92484965266054652776169490) (lf 14832795852) (lf 85771570872336) (lf 92484965266054652776169490)))) (node (node (node (lf 1597575) (lf 101717107957911) (lf 106994141352965631956762658) (lf 85772107743256)) (node (lf 7674638256168252833928) (lf 4228341807) (lf 130307833233612) (lf 16107044899)) (node (lf 3468267126628559306766) (lf 129206375243915) (lf 66528440295513) (lf 15705071722)) (node (lf 129204361715851) (lf 16443416725) (lf 3187075) (lf 129204361715851))) (node (node (lf 11208417415) (lf 66524816023577) (lf 4353927054535982596166) (lf 10469228572)) (node (lf 116558434312338) (lf 106115489988768) (lf 4722875450107926216784) (lf 128654538260526)) (node (lf 35736342700049) (lf 61028331806795) (lf 2056315) (lf 827482)) (node (lf 97318524510351) (lf 5973385241) (lf 3162419) (lf 97318524510351))) (node (node (lf 11476885643) (lf 4501284810151336165402) (lf 66528037642313) (lf 1335326)) (node (lf 1253401) (lf 1876169) (lf 4501537041969656250418) (lf 12214829110)) (node (lf 1400995) (lf 5436465169) (lf 68727732019261) (lf 16643981413)) (node (lf 62126769446953) (lf 4501428942933745877018) (lf 3309923) (lf 62126769446953))) (node (node (lf 43432789794823) (lf 68723839311931) (lf 4501501008774590709802) (lf 11678277678)) (node (lf 102814874558603) (lf 7047028807) (lf 68727597867123) (lf 12885639232)) (node (lf 819750800901554310) (lf 63228026200147) (lf 909375) (lf 136355683172466)) (node (lf 133602945163411) (lf 778331) (lf 95667175669776) (lf 133602945163411)))) (node (node (node (lf 1335443) (lf 101167352135830) (lf 8929260084949279064226) (lf 102264782405656)) (node (lf 5570224147) (lf 4228243487) (lf 7584211023) (lf 16643981347)) (node (lf 18144022470673) (lf 1679437) (lf 4722911483303528562744) (lf 16644595832)) (node (lf 1053944578863022218) (lf 14967054487) (lf 3350935) (lf 1053944578863022218))) (node (node (lf 84122371432583) (lf 136901614297241) (lf 128108608643271) (lf 105563585773596)) (node (lf 17044108140551) (lf 680003) (lf 132507057856689) (lf 105565330604086)) (node (lf 88521223381137) (lf 4058707078566841466894) (lf 8389615675) (lf 16107044954)) (node (lf 96768768688270) (lf 12691900403601361141784) (lf 3178821) (lf 96768768688270))) (node (node (lf 86321394720907) (lf 138001394393259) (lf 108807751488355205353373736) (lf 12885426206)) (node (lf 7969822190145161576584) (lf 1026937276964864194) (lf 134706483716275) (lf 113262180548666)) (node (lf 10773348927599370633250) (lf 7583965201) (lf 4722929499901061201980) (lf 128658296356966)) (node (lf 132503030849681) (lf 6241869909) (lf 3342697) (lf 132503030849681))) (node (node (lf 96216999387271) (lf 68723839311925) (lf 138004481532075) (lf 12483584058)) (node (lf 102264984453258) (lf 14027399367) (lf 134706416615636) (lf 128655746220096)) (node (lf 3825541159) (lf 16309182611) (lf 2048222) (lf 3825541159)) (node (lf 1089973376418857106) (lf 6376087583) (lf 9664225296) (lf 1089973376418857106)))) (node (node (node (lf 2617434119) (lf 1515577) (lf 893029) (lf 10201284632)) (node (lf 12013723795) (lf 4722659250934311747632) (lf 7449960495) (lf 100067235512366)) (node (lf 2214846489) (lf 14832738507) (lf 136905641238713) (lf 13825253454)) (node (lf 1433647) (lf 14161600663) (lf 3227941) (lf 1433647))) (node (node (lf 2885804043) (lf 136352328261784) (lf 127558852591782) (lf 15369207836)) (node (lf 100615582834835) (lf 1728707) (lf 132506990739632) (lf 12214550582)) (node (lf 88521156264080) (lf 936862535504150670) (lf 8255266907) (lf 15435874405)) (node (lf 35737416622125) (lf 14564270233) (lf 3342661) (lf 35737416622125))) (node (node (lf 1171471) (lf 1126003273486450858) (lf 136905372803273) (lf 827422)) (node (lf 50031738724379) (lf 13893181639) (lf 138005018468531) (lf 126456320278586)) (node (lf 56628540203047) (lf 132505178595529) (lf 1056831) (lf 15436054630)) (node (lf 131954281685136) (lf 68725718605853) (lf 3252619) (lf 131954281685136))) (node (node (lf 113811198697607) (lf 12886450362) (lf 1126029664986939562) (lf 13825064995)) (node (lf 121508719730843) (lf 14564335817) (lf 8121147447) (lf 12885917760)) (node (lf 1400875) (lf 14564368595) (lf 8658067521) (lf 1400875)) (node (lf 65424767508519) (lf 5973352481) (lf 9664503824) (lf 65424767508519))))) (node (node (node (node (lf 1138823) (lf 4353710855362368028694) (lf 1859683) (lf 133050571571216)) (node (lf 114910844559497) (lf 4362592303) (lf 110016382146554406048989228) (lf 15435874339)) (node (lf 8117414157133615939724) (lf 58829979639883) (lf 66528440393833) (lf 1876163)) (node (lf 90068884532266470469812234) (lf 16443449557) (lf 8657969217) (lf 90068884532266470469812234))) (node (node (lf 10134610055) (lf 35737953542169) (lf 2007269) (lf 133051108442136)) (node (lf 7748434236364146507923) (lf 106115557105825) (lf 62129856946257) (lf 11677679662)) (node (lf 35736342732817) (lf 15906611405) (lf 136905573990584) (lf 133054732320846)) (node (lf 4058562945784431820814) (lf 122059885166742) (lf 3162411) (lf 4058562945784431820814))) (node (node (lf 10403045515) (lf 67623924883483) (lf 62129454243881) (lf 136349911810076)) (node (lf 12282159251) (lf 1745091) (lf 4501537042520553046098) (lf 131953610063926)) (node (lf 417827) (lf 5436465229) (lf 16846250171) (lf 16108003440)) (node (lf 62125695688721) (lf 67626206978123) (lf 3211609) (lf 62125695688721))) (node (node (lf 25840603750411) (lf 35738222026805) (lf 61030211084363) (lf 16241279006)) (node (lf 50031738740763) (lf 127007486173319) (lf 1099011914909499570) (lf 12483264570)) (node (lf 127005875364007) (lf 941365585509941392) (lf 974943) (lf 133057014022256)) (node (lf 92487031301390908245950482) (lf 14832795804) (lf 9663922192) (lf 92487031301390908245950482)))) (node (node (node (lf 1204363) (lf 101717107859607) (lf 106994141370980030466244642) (lf 10200793112)) (node (lf 1204243) (lf 4228341791) (lf 131957302001868) (lf 16107462768)) (node (lf 3468267126628559273998) (lf 129206509461643) (lf 66528440164409) (lf 16107724912)) (node (lf 129205167022219) (lf 14967054547) (lf 3227907) (lf 129205167022219))) (node (node (lf 13355901063) (lf 94300641405253634983526424) (lf 4353927054535982596134) (lf 10940022812)) (node (lf 116558702747794) (lf 106115221553312) (lf 4722875450107926216752) (lf 131953073193006)) (node (lf 2214797329) (lf 44535523139599) (lf 8389615731) (lf 1876058)) (node (lf 97318524477583) (lf 8120901705) (lf 3309875) (lf 97318524477583))) (node (node (lf 13624369291) (lf 4501284809600976371738) (lf 66528037642281) (lf 11677319198)) (node (lf 119309428007061) (lf 1745101) (lf 138005152948435) (lf 105565599039546)) (node (lf 1466531) (lf 62127843434513) (lf 68727731888189) (lf 16644874360)) (node (lf 62126769446929) (lf 4501428942933745811482) (lf 3342691) (lf 62126769446929))) (node (node (lf 43433863667727) (lf 68723570860085) (lf 130307900334283) (lf 12214255651)) (node (lf 85772310036618) (lf 5973352521) (lf 68727597867061) (lf 12885729344)) (node (lf 1035923583015338118) (lf 12470512450370236071954) (lf 778303) (lf 16241361010)) (node (lf 133603213598867) (lf 778319) (lf 100065222246416) (lf 133603213598867)))) (node (node (node (lf 1597587) (lf 828762948696850582) (lf 8929278099347788546210) (lf 105563317338136)) (node (lf 5570453523) (lf 1581121) (lf 7584210991) (lf 16644333688)) (node (lf 35736342749213) (lf 7315529805) (lf 4722911483303528431672) (lf 1015875)) (node (lf 3288703019) (lf 14564253847) (lf 3244315) (lf 3288703019))) (node (node (lf 109960827576454) (lf 136902151184537) (lf 128108608413863) (lf 13087506460)) (node (lf 30238650343447) (lf 811075) (lf 132507057660081) (lf 12214362166)) (node (lf 106113677893785) (lf 4058707078016750108686) (lf 8255332459) (lf 16241279066)) (node (lf 96768768655502) (lf 16711885013) (lf 3195205) (lf 96768768655502))) (node (node (lf 112709673787531) (lf 138001394393243) (lf 136905372803303) (lf 1597470)) (node (lf 1269787) (lf 1630279) (lf 134706483585203) (lf 12482986042)) (node (lf 1867938) (lf 101553901283135817486237712) (lf 4722929499900524331068) (lf 131956831289446)) (node (lf 132504104607889) (lf 6241869901) (lf 3244397) (lf 132504104607889))) (node (node (lf 113809185431687) (lf 68723839311917) (lf 1126029664987136202) (lf 12885426211)) (node (lf 1286173) (lf 14564270279) (lf 136355885383892) (lf 131954281152576)) (node (lf 7046766631) (lf 1089987672217763986) (lf 8658067577) (lf 7046766631)) (node (lf 4094107701) (lf 6375989279) (lf 13087408144) (lf 4094107701)))) (node (node (node (lf 4764917767) (lf 35737953558569) (lf 958565) (lf 15369175064)) (node (lf 14161207443) (lf 4722659250934311747616) (lf 7449927759) (lf 102266258800686)) (node (lf 35736342749201) (lf 15906480331) (lf 136905641107641) (lf 15369617486)) (node (lf 26941189349391) (lf 122060287918278) (lf 3309861) (lf 26941189349391))) (node (node (lf 2885902347) (lf 1531963) (lf 127008761233574) (lf 126454307012636)) (node (lf 10268893331) (lf 1859779) (lf 132506990543024) (lf 12214640694)) (node (lf 105563922071696) (lf 999913480378728590) (lf 8255266875) (lf 15436914790)) (node (lf 35737416622121) (lf 16711884953) (lf 3162439) (lf 35737416622121))) (node (node (lf 17043571204107) (lf 1126003273486450842) (lf 1080992019110461640) (lf 1875998)) (node (lf 32437673615379) (lf 127007486189767) (lf 133605898215603) (lf 128655343566906)) (node (lf 56628003266567) (lf 114912858284177) (lf 1007735) (lf 131957099724906)) (node (lf 1466419) (lf 8389369941) (lf 3187075) (lf 1466419))) (node (node (lf 783705509597364358) (lf 12685099164) (lf 1126029114627145898) (lf 13825761358)) (node (lf 121508719763613) (lf 15638077641) (lf 7986896999) (lf 13825065027)) (node (lf 58827831894059) (lf 14832804051) (lf 8658034801) (lf 58827831894059)) (node (lf 65424767508503) (lf 576512435524665424) (lf 15369109520) (lf 65424767508503))))) (node (node (node (node (lf 1204359) (lf 4353710854812276670486) (lf 63229100089443) (lf 136349106503696)) (node (lf 114910844690577) (lf 4362592287) (lf 110016824868412175078228012) (lf 15436374118)) (node (lf 17044242358287) (lf 129206509478091) (lf 66528440393817) (lf 15435874371)) (node (lf 102816082649227) (lf 16443482325) (lf 1056833) (lf 102816082649227))) (node (node (lf 11208351879) (lf 66524816023605) (lf 1892455) (lf 136349643374616)) (node (lf 86321931657363) (lf 106115490054320) (lf 62129856946225) (lf 15369355310)) (node (lf 2214830097) (lf 14832738445) (lf 1121530463204868280) (lf 136353267253326)) (node (lf 4058562945234340462606) (lf 1777753) (lf 3244331) (lf 4058562945234340462606))) (node (node (lf 11476787339) (lf 4501284810151336230954) (lf 66527500755017) (lf 10469998620)) (node (lf 12282159239) (lf 1679561) (lf 4501537042520553046066) (lf 133053121708086)) (node (lf 811043) (lf 5436465225) (lf 138004951548090) (lf 16241279077)) (node (lf 62126769446957) (lf 51133398212635) (lf 3318163) (lf 62126769446957))) (node (node (lf 43432789794827) (lf 35738222026797) (lf 4501501009324950700106) (lf 16643981342)) (node (lf 85232590957988797898440714) (lf 15503777927) (lf 1126033512673722546) (lf 13087801408)) (node (lf 127005338427527) (lf 1080978823225868432) (lf 974911) (lf 136355548954736)) (node (lf 102816619585683) (lf 14832730268) (lf 9663963152) (lf 102816619585683)))) (node (node (node (lf 1335435) (lf 100617327796375) (lf 133606435250403) (lf 10939990040)) (node (lf 1812127763) (lf 4228309039) (lf 7584211051) (lf 16241279011)) (node (lf 1318945) (lf 927853687049044106) (lf 66528305946681) (lf 16241279043)) (node (lf 837765199679471754) (lf 14564352199) (lf 3293443) (lf 837765199679471754))) (node (node (lf 13356032135) (lf 106115288719513) (lf 4353927054535982366758) (lf 100066027552796)) (node (lf 1237015) (lf 581699) (lf 4722875450107926020144) (lf 136351119769646)) (node (lf 4362346521) (lf 4058707078566841499718) (lf 8389615723) (lf 15435874394)) (node (lf 96218744414351) (lf 5973286937) (lf 3211577) (lf 96218744414351))) (node (node (lf 13624500363) (lf 103916399648939) (lf 108807456308923179341512744) (lf 12214255646)) (node (lf 7969822190145161576596) (lf 1876173) (lf 138005152948403) (lf 12482797626)) (node (lf 1859747) (lf 5436448785) (lf 4722929499901061333084) (lf 1015909)) (node (lf 106114751783057) (lf 4501428942383386017818) (lf 3211625) (lf 106114751783057))) (node (node (lf 96216999387275) (lf 68723570860077) (lf 138004481728715) (lf 12215148598)) (node (lf 102265051635858) (lf 7047094345) (lf 112434528969722038816768052) (lf 15369502784)) (node (lf 1035927981061849222) (lf 16309199059) (lf 4722915986902753198142) (lf 16644014200)) (node (lf 837769598262853778) (lf 778271) (lf 102264245534736) (lf 837769598262853778)))) (node (node (node (lf 873787397950750854) (lf 101167352037526) (lf 827491) (lf 13087473688)) (node (lf 12013707411) (lf 35738356260921) (lf 7449960551) (lf 1015843)) (node (lf 2214846493) (lf 7315628109) (lf 4722911483302723125304) (lf 1597564)) (node (lf 4094009387) (lf 14967005383) (lf 3178789) (lf 4094009387))) (node (node (lf 109961364447366) (lf 105565532897432) (lf 127558852821190) (lf 113260167282716)) (node (lf 30238650327059) (lf 1630403) (lf 132506789224625) (lf 13087719478)) (node (lf 106113677893777) (lf 114912858300615) (lf 8255332443) (lf 16643981402)) (node (lf 96218677297294) (lf 14564368537) (lf 3227973) (lf 96218677297294))) (node (node (lf 112710479126669) (lf 138001260044443) (lf 132506789404873) (lf 13825064990)) (node (lf 32437673631771) (lf 56630151012359) (lf 138005018599635) (lf 12483076154)) (node (lf 1368103) (lf 132505178595533) (lf 1056887) (lf 133056342933606)) (node (lf 105564995960976) (lf 8389369947) (lf 3309933) (lf 105564995960976))) (node (node (lf 113811198713999) (lf 68723839311901) (lf 1126029664987136170) (lf 12886237248)) (node (lf 103914654638235) (lf 15638012103) (lf 8121147507) (lf 133053792796736)) (node (lf 7046832169) (lf 6241853525) (lf 8658067569) (lf 7046832169)) (node (lf 7852204085) (lf 1827023) (lf 113259361976336) (lf 7852204085)))) (node (node (node (lf 9597689991) (lf 35737953558553) (lf 1876195) (lf 126454038577176)) (node (lf 12013756563) (lf 4722659250934311682080) (lf 7449927727) (lf 105564793733166)) (node (lf 2214846481) (lf 13758980237) (lf 136904835801273) (lf 126457662455886)) (node (lf 61026184060943) (lf 122060287918230) (lf 3326245) (lf 61026184060943))) (node (node (lf 9597722763) (lf 33539064422427) (lf 1908841) (lf 128653330300956)) (node (lf 100615582834823) (lf 11953940565911115726914) (lf 132506722107568) (lf 15369420854)) (node (lf 105563922038928) (lf 999913480378695822) (lf 8255135803) (lf 15704342629)) (node (lf 62125695688745) (lf 136903762026649) (lf 3244369) (lf 62125695688745))) (node (node (lf 25840603766799) (lf 1126003273486385306) (lf 1117020816129425608) (lf 15435874334)) (node (lf 50029859659795) (lf 15503794375) (lf 1126034063570518226) (lf 131953878499386)) (node (lf 88859811084653856798556166) (lf 132505178595473) (lf 1007727) (lf 133056611369066)) (node (lf 32439284441139) (lf 8389369933) (lf 3219847) (lf 32439284441139))) (node (node (lf 927820697673220230) (lf 12886450332) (lf 1941613) (lf 737315)) (node (lf 6936696433977169445004) (lf 15638143177) (lf 7986896951) (lf 13826023502)) (node (lf 58827026554891) (lf 16443416787) (lf 1056889) (lf 58827026554891)) (node (lf 65424633159703) (lf 576512435524665376) (lf 126453501706256) (lf 65424633159703))))) (node (node (node (node (lf 1335431) (lf 101717107957927) (lf 106993846205060452603936802) (lf 9664692240)) (node (lf 7674638256168252850316) (lf 4228341815) (lf 132507057873101) (lf 15704809578)) (node (lf 3468267126628559306774) (lf 113813212455051) (lf 66528440393785) (lf 15436636262)) (node (lf 129205167055019) (lf 14832803989) (lf 3162371) (lf 129205167055019))) (node (node (lf 13355835527) (lf 35737953443865) (lf 65427989127207) (lf 10201563160)) (node (lf 117108525703317) (lf 106115490054304) (lf 62129856716849) (lf 126455514972206)) (node (lf 4362346525) (lf 1695823) (lf 136904768684216) (lf 13825441870)) (node (lf 97318524510375) (lf 8120901717) (lf 3326251) (lf 97318524510375))) (node (node (lf 13624270987) (lf 4501284810151336230938) (lf 66527500754985) (lf 286750)) (node (lf 819738705199775878) (lf 1745097) (lf 4501537042520552914994) (lf 136351656640566)) (node (lf 1368227) (lf 7583965263) (lf 68727732084797) (lf 16242221170)) (node (lf 35737416572945) (lf 4501428942933745877066) (lf 3162467) (lf 35737416572945))) (node (node (lf 25840603750407) (lf 35738222026781) (lf 4501501009324950503466) (lf 1015838)) (node (lf 102814874558611) (lf 8486430125394151096454) (lf 2007157) (lf 113262583201856)) (node (lf 127005875298439) (lf 1728595) (lf 909407) (lf 16107143280)) (node (lf 133603213631667) (lf 1826911) (lf 10939924496) (lf 133603213631667)))) (node (node (node (lf 1597579) (lf 101167352135846) (lf 8634112179769926238370) (lf 100065759117336)) (node (lf 3422740499) (lf 4228309023) (lf 7584211047) (lf 16241680498)) (node (lf 18144022470681) (lf 1053954476615417994) (lf 4722911483303528562776) (lf 16241942642)) (node (lf 1053937981793255562) (lf 14564352151) (lf 3326211) (lf 1053937981793255562))) (node (node (lf 7305658333200028598407) (lf 136902151184567) (lf 4353927053985891008550) (lf 102265050841116)) (node (lf 17044108140563) (lf 614467) (lf 4722875450107657584688) (lf 102266795671606)) (node (lf 4362346513) (lf 4058707078566841499662) (lf 8389615707) (lf 15704342618)) (node (lf 96768768688294) (lf 8120901657) (lf 3350935) (lf 96768768688294))) (node (node (lf 7453250302387237781643) (lf 103916399583387) (lf 108807751456828358694338600) (lf 12482723870)) (node (lf 7969822186296669536392) (lf 1876181) (lf 134706483716307) (lf 13087752250)) (node (lf 368681) (lf 7583965257) (lf 4722929499901061333052) (lf 1876092)) (node (lf 132504104607919) (lf 1810525) (lf 3309929) (lf 132504104607919))) (node (node (lf 113809185431691) (lf 68723570860061) (lf 138004481728683) (lf 12482723875)) (node (lf 102265051635850) (lf 7047159881) (lf 136905641320661) (lf 126456722931776)) (node (lf 3288670247) (lf 14295916691) (lf 2056415) (lf 3288670247)) (node (lf 1089971177395601554) (lf 6376087631) (lf 105562780467216) (lf 1089971177395601554)))) (node (node (node (lf 1543626759) (lf 100617260679318) (lf 860261) (lf 113259898847256)) (node (lf 10403111059) (lf 35738222010417) (lf 7449960527) (lf 1335420)) (node (lf 35736342749209) (lf 14027432139) (lf 136905641238745) (lf 13825163342)) (node (lf 7315365933) (lf 14967005335) (lf 3195173) (lf 7315365933))) (node (node (lf 1138699) (lf 136351858475160) (lf 127558852821158) (lf 10469720092)) (node (lf 30238650327047) (lf 1663171) (lf 132506990739664) (lf 113261912113206)) (node (lf 106113677861009) (lf 999913480378728646) (lf 8255332411) (lf 1015898)) (node (lf 1450033) (lf 16711885001) (lf 3293509) (lf 1450033))) (node (node (lf 112159850864778) (lf 846779546229620890) (lf 136904835915977) (lf 737310)) (node (lf 50029859676187) (lf 12027736542807803314182) (lf 138005018599603) (lf 15369453626)) (node (lf 56628003282983) (lf 114912858316945) (lf 1056879) (lf 136354877866086)) (node (lf 131953275027600) (lf 6241869853) (lf 3309941) (lf 131953275027600))) (node (node (lf 113811198697611) (lf 106115557187741) (lf 1062978719843958954) (lf 1597603)) (node (lf 121506840682651) (lf 13490512009) (lf 8121147495) (lf 136352327729216)) (node (lf 7046897705) (lf 7852466261) (lf 1056893) (lf 7046897705)) (node (lf 1499191) (lf 6241787937) (lf 9664413712) (lf 1499191)))) (node (node (node (lf 11208302727) (lf 66524816023607) (lf 1908965) (lf 128653061865496)) (node (lf 14161240211) (lf 4722659250934043246624) (lf 7449731119) (lf 13087653934)) (node (lf 4362346527) (lf 14832771277) (lf 136905574121688) (lf 128656685744206)) (node (lf 4058562945784431853606) (lf 118761350283414) (lf 3162407) (lf 4058562945784431853606))) (node (node (lf 11476770955) (lf 67624059232283) (lf 66528037642343) (lf 131951865233436)) (node (lf 10268893319) (lf 1646787) (lf 1085497268139327664) (lf 126456051843126)) (node (lf 319523) (lf 999912930287337614) (lf 16846315755) (lf 15705350250)) (node (lf 35737416622097) (lf 136903761928345) (lf 3162451) (lf 35737416622097))) (node (node (lf 43432789811215) (lf 1126002723126591642) (lf 1117024664621449416) (lf 15704342558)) (node (lf 32437673615371) (lf 15503843527) (lf 1126034063570518194) (lf 133053390143546)) (node (lf 88859811120682653817520134) (lf 132505178579089) (lf 1007679) (lf 136355146301546)) (node (lf 63225878470707) (lf 8389369885) (lf 83572547584016) (lf 63225878470707))) (node (node (lf 1187857) (lf 4362592315) (lf 68727060930667) (lf 1335386)) (node (lf 8117288054694580748428) (lf 15638012041) (lf 7986798647) (lf 737347)) (node (lf 90067113590792198824411146) (lf 14295916693) (lf 8658034753) (lf 90067113590792198824411146)) (node (lf 4353710855362368127014) (lf 576512435524599840) (lf 128652524994576) (lf 4353710855362368127014))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dbe0e181cb0d39 0x1dbc2f481c10bdd 0x12441f5832c8bd3 0x124438e476f868e) (w 0xbe41684771891e 0xcfc178833a8ee7 0x1d4c24986a68eeb 0x123c24e86aa8d4f)) (q (w 0x6fc14f46a78d4e 0x1de61d7861c8eef 0x47c14280e3020d 0x1cd433286e107d2) (w 0x1d941d786208ef7 0x1dfe1ab833a8efb 0x1de43ab478180ea 0x1e0e17c83c08ef3))) (q (q (w 0xb423c2c40d0869 0xa0434c43b98772 0xfb420047878506 0x38c36c4789823e) (w 0x14f42b6478b8e5a 0x1e3e142810a8f1b 0x1e463a983510bf9 0x13dc3c9c48f0ad9)) (q (w 0xa0410f81fe8f2b 0x1e6610c82108f2f 0x1dca3cdc0230679 0x1e7e19e879d862e) (w 0x1e861ab835b05a1 0x12142da85d90ba5 0x61c0da4485857a 0x2f40b082148ba7)))) (q (q (q (w 0x1e961a084008f47 0x18fa3d3c1c1053d 0xa2434e47a984ce 0x1ac414786508f57) (w 0x1ebe05f83a08f5b 0x1ec629c853b0da5 0x1ece24684950ea5 0x47c3dac0e30211)) (q (w 0x1e7e3cf833e8f6f 0x1ee627b84f90d7d 0x1ee436384ff0ead 0xfa41f686568f73) (w 0x1ef60bd81a08f77 0x1efe141827f0d35 0x1f060a581eb0029 0x11722d4c5db0b51))) (q (q (w 0xa623e1c2f50866 0x7040cf47c584d2 0x13ac135854e8f8f 0xbe41d044eb8ae6) (w 0x10fc21647c985e2 0xb42216c4f7092a 0x1f2e17882e706aa 0x4643e6c0b30215)) (q (w 0x9a414d47cf851e 0x1f4e2bb811f0fa3 0x149a3eac163086d 0xa1414e47d78776) (w 0x1f6e13f829c8fb3 0x1b8a143c2870c9d 0x1f7e36987dd8a5e 0x19fe380867f0029))))) (q (q (q (q (w 0x1f8636980e701d2 0x1f8e34b87150029 0x19d637286750029 0x19c636786710029) (w 0x167415e85910b71 0x1f9e16f83368fcb 0x3b21dcc3b50771 0x52076c0ef0016)) (q (w 0x1a0616880ef8d02 0x1ada3f4c1db048d 0x523f5c72509f2 0x85a3f6c6b50cda) (w 0xeec29147ef82c6 0x16b42ee85968fe3 0x19b40a945ad82a2 0x1a5c0a9466d8d7a))) (q (q (w 0x14ac2a846978e9e 0x1fd62d882bc8fe7 0x19343fbc4f90cc9 0x198424886548ff3) (w 0x1bcc24886e68ff7 0x5442c8859c8ffb 0x1676140864c8b23 0x1ffe20e842309bd)) (q (w 0x200612d804904b1 0x200e0a3814b042d 0x201615a82b90745 0x1bd2403c28d0d39) (w 0x1bda404c6f709ea 0x11d2405c6b109f2 0x114c3b3480d881a 0xb6419e480f8eb2)))) (q (q (q (w 0x16142be86f69023 0x51c0a5820e9027 0xcdc023807a902b 0x14f43974817867a) (w 0x1a6a40cc7b10db6 0x193a34dc64b0516 0xa2634d82910512 0x197a34dc81502a5)) (q (w 0x6d240ac661091a 0x126c32a481b82c6 0x99c322481d8cba 0x14ac2b6481f84d2) (w 0x18f413a87609043 0x1a7424f86e69047 0x1944141864a904b 0xa14148869c904f))) (q (q (w 0xaec21d469d904e 0x16b41154827856a 0x201440180148457 0x1bf433d80148b5b) (w 0x107421184dc8cf7 0x20a614881a29007 0xe723e5c7cb0979 0x20b61da882b86de)) (q (w 0x1d6a0b5c14702d5 0x1d92417c495091e 0x1482418c5810afa 0x842419c41f0846) (w 0x12f241ac0b903ca 0xd9241bc2f905fa 0xcf419f82f9062e 0x1d6c24c86aa9073)))))) (q (q (q (q (q (w 0x124c24686a89077 0xc8424546a99076 0xb2c1b2483b8842 0x13a4289483d858e) (w 0x2106171833c907f 0x91a421c2750535 0x564396484583be 0xebc28948478d72)) (q (w 0x212e23f854c9093 0x1222426c1b70341 0x5e40d2484f8842 0x214e0bd81a490a3) (w 0x42ca85db0b0d 0x13a4332485582a2 0x9bc3f948578cce 0x16242c3800090b3))) (q (q (w 0x162611088488b0f 0xcf242dc47f0aa5 0x5e4124485d8056 0x6dc14e485f8362) (w 0x218e0db829e90c3 0x219610e821f0c49 0xb42101c1590405 0x1074208486786b2)) (q (w 0x87c14f4411829a 0x21ae0e084ac90d3 0x1942436c1df03fd 0x5640d1486f843e) (w 0x21ce059820090e3 0xd9c26448758442 0x16c42ed85be8993 0x16fe27487268b63)))) (q (q (q (w 0x1aae35581bf0c01 0x1aaa43bc1990382 0x11fc25646ab8bd2 0x21ee16f833e90f3) (w 0xe8a43ec26f0c61 0xb4243fc029005a 0xb41d048818702 0x117425b48838052)) (q (w 0x221e17083a2910b 0xb42444c17b0d95 0x13c428f488b86f6 0x223e21f84aa911b) (w 0x11ca448c45b0a3d 0x5ac10b48938a86 0x18543068014912b 0x8de11b82a68c1b))) (q (q (w 0x185628f84231119 0x12ba44bc1e7042d 0x79c12f4899887e 0x1f963f281509137) (w 0x154a44ec4e70aa1 0x1074207489f87b2 0x15dc2c286f8881f 0xf8c16583e49143)) (q (w 0xf961a8840087c7 0x13723d7c3b90f5d 0x14f439848a3870a 0x162627c8588914b) (w 0x229e2a081e709c9 0x22a61458269048d 0x15b2455c4f50ad9 0x22be1f488ad8aee))))) (q (q (q (q (w 0x22c617d82f10871 0xa6a421c5791085 0xc8c24448b38afe 0x12441a3832e8913) (w 0x123423f8464916b 0x114c25e44658a5a 0x38c1458106916f 0x22ee09982a69173)) (q (w 0xf2a45ec0e30795 0x22fe29c830301ae 0x422460c489096d 0x35408348c380be) (w 0xebc28a48c58516 0x15042b848c7887e 0x21c00e80349193 0xb7c1d1401d8112))) (q (q (w 0xf541e5403587ea 0x9440b48cb8a5e 0x10c19d48cd867a 0x13dc2b648cf8096) (w 0x234e0f384de91a3 0x1106220834f0951 0x137246ac3470951 0xd2419748d789e6)) (q (w 0x42a46dc05f11b3 0x62c44d48dd80be 0xd1420048df8a7e 0x238e1d783fc91c3) (w 0x1532472c3d507f9 0x19a40a948e787aa 0x9dc45d46698d4a 0x16e62dc82bc91d3)))) (q (q (q (w 0x1a62475c5310ad9 0x14fc2b84699851e 0x21ce147887291db 0x23be134812d0535) (w 0xfea478c34107fd 0x14bc2b648f387aa 0xe6c015839c91eb 0x22a607188a88057)) (q (w 0x23de19d8027066d 0xe6a47cc023067d 0x153247dc02b05ce 0xd1c25648fd89ce) (w 0x844014816a91ff 0x160446a4901841e 0x240e1f483c691ab 0x842482c34707f5))) (q (q (w 0x16d415e49078136 0x2426171843a8b6b 0x147a485c45f0869 0xf54481490d88a6) (w 0x244606983c8921f 0x92a479c3e911e5 0x116c293491381c6 0xe8c06083c0922b)) (q (w 0x16dc15e49178736 0x14bc1f8856c8b6f 0x13dc2bd850e9233 0xd7c25d491b887e) (w 0x247e08c83fc923b 0xffa490c05f065d 0xf0c197492387aa 0x24961d283fc8787))))))) (q (q (q (q (q (q (w 0x22f22d8c5b10579 0x13418648bd8a7a 0x192a493c47508e6 0xb7c1cd464b8d32) (w 0x1dba494c3f50d33 0x8a4459476f85a6 0x24b616983309257 0x83a497c21d053d)) (q (w 0x148a498c2110052 0xaec2084933845e 0x25604a80aa8823 0x7c2055c14d081d) (w 0x51c0b441f18296 0x103e21184f082d3 0x7ba209c14d0825 0xae41b941ef8296))) (q (q (w 0x6360a4818c86e7 0x63a0c8c1490321 0xadc186418f8292 0x5b60a3816c861b) (w 0xb9a278c41f0f85 0x52c0f642e7856a 0x13ce21184f283db 0x1e72187c2b7061d)) (q (w 0x107c22d479d856e 0x117e20f845e8f87 0x1172245c4210915 0xfd43f3445d883e) (w 0x1aae14986aa8fcf 0x602406c53f1019 0x105c22641818282 0x1e262c28788889b)))) (q (q (q (w 0xb5a275c53109d5 0x5040c142ad855a 0xb5e20b844e8307 0x13b2227c41708a1) (w 0x50c0f144518836 0x50e0a181e083c7 0xdaa0f0c4190905 0x5040bf436b8562)) (q (w 0x57e09f815e82ff 0x10220aec13f02b9 0x5142034409828a 0x5160a2840a880f) (w 0x20b2205c3ed0f9d 0xfd444344838176 0x16262be858889db 0x232a3e7c3f11171))) (q (q (w 0x9fc3e2482d87d2 0xf962c083e48f8b 0x22ba3dbc3ed0f6d 0x5240a948878a5e) (w 0x1f4e14287d2915f 0xf1a43ac28f10e9 0x16141fe48b98a5e 0x230e1f988c29197)) (q (w 0x41a49ac3e911c9 0x1604254493787da 0x24ee1f483c89273 0x231a3e5c2b50f95) (w 0x9fc47748c78afa 0x16362c6800091df 0x22c7c58f0001 0x16540a840018b16))))) (q (q (q (q (w 0x16562cb81508b17 0x5422cbc59902a1 0x16cc15e41518b36 0x16662ed85c6857b) (w 0x167a2cdc5db0b75 0x176c2d1459f8bb6 0x16562ee85948b47 0x215ec5dd0579)) (q (w 0x17642cb40018bb2 0x16ce2ec85b48b2f 0x16da2c6c5c50b19 0x16bc2d045b58b8a) (w 0x169e2d785a68b43 0x522c7c5af0b1d 0x53400a4147828e 0x5260a48014829b))) (q (q (w 0x520a5c14b0029 0x1a1400a45af8c92 0x16ee34780148b6f 0x522e2c68b0029) (w 0x1a4c00a45c78c56 0x176e34380148bb3 0x54a00ac5e70029 0x340a94007800e)) (q (w 0x460088152801b 0x10220a9c67702a5 0xacc20344098566 0x5161598144880f) (w 0x101a159c4150811 0x10540a24407882a 0x3be38180ee828b 0x104a055c2bb0155)))) (q (q (q (w 0xaec0a64409883a 0x54e3818152829b 0x16da209c6530b5d 0x1c3c2dd44158e0e) (w 0x16de38585c48b5f 0x17622ddc6330b8d 0x1c242ed45c58e22 0x562f980148b8f)) (q (w 0x1e5a2ecc5790f89 0xa2c3db45db89f2 0x179e1f588b48bbb 0x230a2f9c3f11179) (w 0x15dc49a462b823a 0x19262bb89188c67 0x15b233bc4f7118d 0x8240f64685892a))) (q (q (w 0x34003814a8d0f 0x1a3e29c856c8d17 0x12ea349c303078d 0x111c3f2470f8646) (w 0x63c12f4447888a 0x1ede11e84668f2f 0x228a3e2c2690fb5 0xdf427248a386f6)) (q (w 0x125c34748b589be 0x22f624b856c8d1f 0xcdc463c047061d 0x213c25b4919867a) (w 0x24f61398590909f 0x243244fc26f113d 0xf6445f493f89de 0x24861a589209283)))))) (q (q (q (q (q (w 0x8524a1c40309c9 0x34c081494582ce 0x218e43184ba928f 0x13824a4c4f90ad9) (w 0xd9c4a1494b86ce 0x114c460494383b6 0x253e0ed8798929b 0x218622988610979)) (q (w 0x22e24a8c52d0ad9 0x11f425d48b98606 0x14d42b649538aa6 0xf6413a855092ab) (w 0x15b24abc4e90a6a 0x940a349598922 0x257629a88aa92b7 0x7860f085b50ba9))) (q (q (w 0x17342264197832e 0x13a448d444d8b2a 0x1756299856c8b2b 0x15b248dc219053d) (w 0xc0c196495f8a6e 0xf6442c432d892e 0x25860eb82aa90b3 0x148a4b1c3670739)) (q (w 0x8b445d496589ce 0x9c1d1496784ee 0x16c62d8836a92d3 0xf1a4b5c3670d25) (w 0xd9c1cd496d86ce 0xdca4b7c3c705a6 0x25c61d0839b0136 0x115616e84550869)))) (q (q (q (w 0x10d24b9c3670791 0xbec25c497585ba 0x103423949778976 0x25ee2c885d092f3) (w 0x212a4bec11f0535 0x14a42b8497f89d2 0x260e04a80ce9303 0x261621d82f5086d)) (q (w 0xa6a4c3c3470801 0xc6449349898432 0xe82493c40d12f2 0x7bc12f497985ca) (w 0x2636074825c9317 0x150c2b8498f8316 0x143628685509323 0x264e16382dd12e1))) (q (q (w 0x42a263c367098d 0x79c1074995815a 0x2666181832e932f 0x21824cdc1d30555) (w 0x16940c0486191e2 0xd1c1ff41818b2e 0x16960e984ba8b2f 0x10dc21a802d02d1)) (q (w 0x26760f8821691e3 0x11ca3cec3790f39 0xecc168499f890e 0x115c21a49a1876e) (w 0x115e22b89749347 0xb424bac0c512f1 0xaaa1dec3bf077a 0xc7c3b943bf8466))))) (q (q (q (q (w 0x116444647738702 0x103c291488d858e 0x269e1198526934b 0x96412e809d03dd) (w 0x26a60f2821683df 0x8541be8433073d 0x8c406085270a46 0x26b607188c29357)) (q (w 0xd1c49cc47f1271 0x26c61348860935f 0x24da4d9c0e31059 0x2f44a249b5815a) (w 0x25160f3825a817b 0x115a4dbc1e71201 0x13fc2b64457881a 0x26ee16f84349373))) (q (q (w 0x1e6e170879b0741 0x23c24dec06f067d 0x1a124dfc5270462 0xb644b849c18a66) (w 0x11419d49c3858e 0x267e182899e938b 0x16423f9c4e90fe5 0x15320e2c1c50392)) (q (w 0x72627483fb0946 0xa9a251c02502d1 0x175c22849c7845e 0xc6444044518b6a) (w 0x22064b183c88baf 0xe724e4c2f5066d 0x1dfa4e5c3710186 0xc6c25b477f860a)))) (q (q (q (w 0x27361aa84530fce 0x219a4e7c305066d 0x1164427486786aa 0xcf222cc2d106b2) (w 0x231e16f87e7118e 0x213a4e8c2d91231 0xb1429f891905ea 0xc64445435986b2)) (q (w 0x26fe22989be9117 0x59c48449d3881a 0x59c17184389213 0x275e1bc837293ab) (w 0xfd41d0809b0d31 0x25c01a469985be 0x82c29149d9813e 0x10d417e890a93b7))) (q (q (w 0xb6e16d89a293bb 0x268e16c83710735 0x10d24efc7c104b5 0xe0c20749e188a6) (w 0xbf422f49e38a42 0x25964b2855093cb 0x51a4f3c40d1215 0xe824f4c0290136)) (q (w 0x125c35b49eb85c2 0xf5446549ed8d82 0x27be47286c89197 0x6824f8c2df0f71) (w 0x8a436349f382f2 0x27de0c3825e93eb 0x18ca496c92d0741 0xd5c18749f9875e)))))))) (q (q (q (q (q (q (q (w 0xde43cf49fb867e 0x27f627682e10742 0x216a43cc48d10f1 0x1ac084485b8a5a) (w 0x28060e0829c93ff 0x280e11282710535 0x28160dc81bb0b15 0x1632503c0750361)) (q (w 0xa6a504c0dd01c2 0x542505c2630446 0x257a506c1b90376 0xc143c0495f89f6) (w 0x940d581688f03 0x284624d86b6941f 0x284e1c1837909b9 0x6c250ac0710365))) (q (q (w 0x6fc3e24a1783a2 0x286e25981b09433 0x1aba50ec40d1425 0x1dc19f4a1f8f9e) (w 0x288e0b681b49443 0x6d2512c3f50ae1 0x6440da4a27805a 0x28ae0e881b29453)) (q (w 0xc32516c317061d 0x28be23d84750636 0x15b20f5c1eb04b5 0x72518c2850b0a) (w 0xfea00ec08905fe 0x2261a383eb0b02 0x3fa17fc3231109 0xc0c1e5405780ae)))) (q (q (q (w 0x35c1f88108910b 0x28d609286289467 0x28de17080730679 0xe8251cc1550345) (w 0xe8251dc39b13d2 0x2640a54a3d93ae 0x29060f684e4947f 0xe82516ca2d0679)) (q (w 0xb9a3cec33d0f3a 0x290e1d1839d05e6 0x852522c1cb0f89 0x13a42c44a4782c6) (w 0x5240a381b48b13 0x5a60b4843a9493 0xb8427683790741 0x2936172843a9497))) (q (q (w 0x5a2527c2df0875 0x5ac4ce4a5185be 0x56c0ab885494a7 0x56e0e185ec82af) (w 0x1cea42ac8330e95 0x295620e841f1376 0xb7c43d879d0069 0xde41c6879e8f3b)) (q (w 0x295e202842a871b 0x75252cc2df0871 0xbd41d04a5b86ba 0x5ec1224a5d85fa) (w 0x94013843a848b 0x297e0aa81a4804b 0x1f2616287c913a1 0xc3a4e8c453086d))))) (q (q (q (q (w 0x10cc0b54a6188da 0x299620284c494c7 0x299e23a831b08f5 0x178a475c57511d5) (w 0x17d2534c06100d6 0x29a6534865500ba 0x29ae39386330e2d 0x1e1e3c388070d61)) (q (w 0x201e148828d0c99 0x1ba2536c06b0215 0x16044c34a6f8c66 0x194408e85ee930f) (w 0x195406a863494e3 0x235624888d494e7 0x221a53ac5830ecd 0x15d42544a7789fe))) (q (q (w 0x299c245847494f3 0x1b9c03586508917 0x3400385ae94cf 0x196c0084a7b8e8e) (w 0x34003867094fb 0x1c33f4a7f8dae 0xa1c3264a81801a 0x5240a381ae850f)) (q (w 0x2a0e0a9800d000e 0x2a16209865b0019 0x29f4542865b000d 0x19b4542c28f14fb) (w 0x6bc021895a950f 0x8b4543495b8362 0xa3c14586ae9513 0x29fe0088a7e851f)))) (q (q (q (w 0x192a143c28f050d 0x44541428f900e 0x1eb4142859c8c97 0xd2e1a588788b3b) (w 0x1c00680110ce9 0x15641a547ad8dda 0x137c45a84f28697 0x29f414287ac900f)) (q (w 0xffa541ca89116b 0x1eac3654a898692 0x2a2e181882c8f57 0xcca546c2d30875) (w 0xd443904a8f8606 0xf5c3224a918692 0x51c10b4a9387aa 0x190c1d78608952b))) (q (q (w 0x1cd41d78618952f 0x1eae3df87aa9533 0x1b7222eca5d08b9 0x184437086d90cee) (w 0x29761b88a428f7f 0x1ae254dc161042d 0x238a54ec6a3051a 0x15040f54a9f87be)) (q (w 0x18dc1ef873683d7 0x16fc3914aa19526 0x2a8e55083fc8b7f 0x2a962b285590a25) (w 0x248a553c543031d 0x61c23d4aa986a2 0x252e273894a9557 0x2ab635c82810dd1)))))) (q (q (q (q (q (w 0x11fc2af85590a9d 0x15ac2ac8a9e955f 0x8c01481b28ad7 0x14fc2084ab1947e) (w 0x116a559c47908ee 0x116e290852305fa 0x103c1c182c71229 0x124c257491588b6)) (q (w 0x2ade1658362956b 0x2ae603780730825 0x12e255dc4d10821 0xfbc4ae4abd88a6) (w 0x24be2c2892e957f 0x15b2560ca690341 0x114c32e4ac38ff2 0x10a627d8428958b))) (q (q (w 0x2792465c7bb1195 0xf5432b4ac78a3a 0xbf417987849593 0x193c29886668f0b) (w 0x15dc2be876c9597 0x2b3e117820e959b 0x149a497c12d125d 0x2840f84ad1845e)) (q (w 0x23ea56ac4d315a7 0x6ba56bc39b05ea 0x2640f84045808a 0x29f256cc215041e) (w 0x30410a4adb8516 0x11602281b295bb 0x19343fc84ff1589 0xb141878774958b)))) (q (q (q (w 0x2b7e09387c48eeb 0x2b861198277054d 0x34401682f70065 0x4bc2f142f78742) (w 0xd1c35b4ae3823e 0x4740844ae58d86 0x2ba62c08ab495cf 0x9be13780d5048d)) (q (w 0x15b2575c06b0d6d 0x12643de4aed8932 0x102615d840895df 0x12224f4c2b913d1) (w 0x14fc50e44898842 0x21ee1fa887a943b 0x29c2578c22d0cd9 0xadc2eb4a7195c6))) (q (q (w 0x222e15c888a8baf 0x263a570c13315c1 0x15e43e2498f8a86 0x2b8e2ba88788f8b) (w 0x1a2a51bc3f5146d 0xfd4525468b8022 0x1fce2b987f29497 0x2a6a42dc57510b5)) (q (w 0xfbc45f4a9b818a 0x11062478440917f 0x1ed24a0c3ef1281 0xfd43cd43f187e2) (w 0x1ed6164888c8f37 0x280a446c3f51385 0x9fc50549c38ae6 0xd662b783589407))))) (q (q (q (q (w 0x165a1f6c3ed1461 0x243d745978b02 0x235e40188d68f5f 0x16c2477c57711dd) (w 0x14c444f45b18562 0x25fe299897e913f 0x1142463c3f5118d 0x160c52244518836)) (q (w 0x1f261fa87c89417 0xe323cec3f50f39 0x20cc22d438d8572 0x29162b988aa88b7) (w 0x25624abc57312ad 0xfcc49049598b02 0x26ae1d989aa9243 0x1542493c53f124d))) (q (q (w 0xfa41ff4af38af2 0x2bde14181a095eb 0x55a4fec00913f9 0x105c223413f827e) (w 0x111e246893882af 0x24ba49cc57d0801 0xa0c3d3492f8502 0x7262b381c88f4f)) (q (w 0x26c22b3c57f10c5 0x134186427f84fe 0x1a2a186c47308ea 0x1604220468b82a6) (w 0xa2e14583f08883 0x22321f8c3f51345 0xfac2cb4863876e 0x25fe2bd897e8b2f)))) (q (q (q (w 0x261a4d1c497135d 0x15e450c498787d6 0xe361c5838c9363 0x256250cc52b1489) (w 0xfbc347495987d6 0x248624889208d1f 0x27f2495c12d1255 0x13ec4e049fd87ea)) (q (w 0x29162c28ade9383 0x7223d3c5830f4d 0x161413f41c98aae 0x21862c2886084ff) (w 0x25a253fc6d714fd 0x5844ce49698046 0x2be6142856c95bf 0x2bee016843302d9))) (q (q (w 0x2bf639383490c0d 0x2bfe0d780450321 0x10aa580c4710361 0x10841864b03887a) (w 0x2c1e20e8b05859a 0x7c60f8800502d5 0x12e620f84210971 0x116a584c2e70741)) (q (w 0x54c0a34b0b82c6 0x2c2c10a4b0d801a 0x11be23784089617 0x261621b898508bd) (w 0x11d4239804d0319 0x25ee4bd82d6831b 0x104a587c4530a41 0x2922588c07900ee))))))) (q (q (q (q (q (q (w 0x2c4e003800d0022 0x4420a4b1582a6 0x171258bc007001a 0x1c0068b198022) (w 0x12cc2394b1b8e96 0x2c761d78aa48967 0x2c7e0e784b90c95 0x29fa590c09701d5)) (q (w 0xa443344b2395b6 0x2c9e58f8b2594fa 0x25c12b8aa704b5 0x3041084aa78016) (w 0x2cae1ec87f29653 0x201a596c54104b1 0x13a43a74b2f83ce 0x29ea598c74b0e8e))) (q (q (w 0x442e287e309d2 0x2cce5988007001a 0x53252bc43f14ad 0x1074003800d0022) (w 0x2cde0b18984966b 0x3459cc011028d 0xdf42074b3b82a6 0x1d9c2748762967b)) (q (w 0x190c1ec8734967f 0x15942af8a649683 0x1f0c17d89c88abf 0x29961ea885a9393) (w 0x26425a1c0b10b1d 0x196c3454b4587ea 0x2a0c5944b479652 0x2d2e2cb86609693)))) (q (q (q (w 0x3045a6c68b0421 0x2d46345825e969f 0x842596c1e71659 0x10c2094b538186) (w 0x11d25aac023012e 0xb9421c4b578a86 0x79c2074b598156 0x2d6e0f28b52881f)) (q (w 0x2aba5aec0c10c15 0x70c2f14aaf89d2 0x2d860b1820e96bf 0x195a5b1c3f50675) (w 0x252c2a84b658c66 0x278c56843c98792 0x2d9e29584c49297 0x18325b4c2350a45))) (q (q (w 0x1c30d800d0022 0x1c2e34b6b8c36 0x2db639f8011001a 0x1c5a5b7cb35100d) (w 0x1c33d4b7187ea 0x2dce38d8011001a 0x1d425bacadb0491 0x18da5bbc49d0932)) (q (w 0x4241458b7981aa 0x2df622988f096f7 0x9225bfc05d1051 0xa343574b818a76) (w 0x14dc4224b8395b6 0x2de60718b78908b 0x19c25c2c3030be5 0x14cc36d4b87808a))))) (q (q (q (q (w 0x13fc3aa4b898a6e 0x77c27e82009717 0x2e3e2be856c971b 0x1eec308857d11c5) (w 0x16ec092801491c7 0x4960068011000e 0x21b656d84fd10d9 0x18a2441c56f1105)) (q (w 0x18ba06cc0d901c6 0xa2c33f4b9181ae 0x2e5656d81a09727 0x2c5a5cbc00d0029) (w 0x4453d4b178e76 0x2e660ac882894f7 0x2e525cdc05d1465 0x1eec2b64b9d80ba))) (q (q (w 0x38c02e8ae6973f 0x12640bd8b9c95cf 0x2e861ae84bc973b 0x23aa1f9c3f30665) (w 0x9a442d48eb95b6 0x91e56d82469747 0xb5a5d2c38309e5 0x5220b9c42702e6)) (q (w 0x20a25d3c0bb017e 0x15b25d4c49f00d6 0x1eec5364bab893a 0x2ebe02e878e975b) (w 0x29f25d8c28514f9 0x107c28f4bb38522 0x17a43794bb58846 0x29d414c45e990ee)))) (q (q (q (w 0x126438f45d98bb2 0x7341544877893e 0x2ee60f384e0976f 0xa625ddc53d0795) (w 0x15942aa8263044a 0x38c02e8108977b 0x2f0602c828a977f 0x1f125e1c3db0b69)) (q (w 0x9c449e4bc5825e 0xfde1fb885a927b 0x2f1e1ee83db0b71 0x2f0a470c3ab11c1) (w 0x130456c4bc387ba 0x12a417784009793 0xd3e2b18561069e 0x17ca0aec01902b9))) (q (q (w 0x8643d344a98602 0x210603988408ac7 0x6c218ac3150909 0x1dc0d844858312) (w 0x235621e88d49797 0x6ca514c0791451 0xa6a5e6c07902c2 0x156c2a845078a0e)) (q (w 0xf7c42d45078a0e 0x37e06f8586979f 0x23aa5e8c1b70f89 0x2b6c14d4bd3891e) (w 0x15b25eac2690af2 0x38c1234bd795b6 0x2f6e10f8bd497b3 0x2aa242fcadb10bd)))))) (q (q (q (q (q (w 0x2dc2c34aa98aea 0x2f7e0fd829a97bb 0xd841de893f05a1 0x9ba1afc8b706be) (w 0xa72137c53115b6 0x2b6c3c64be18b0a 0x167e2cf858a97c7 0x1f12422cadb1089)) (q (w 0xba42274be58382 0xcea174c42b085e 0xc8c168442b860a 0x2e82217c4bb106e) (w 0x36c06f444f83a6 0x37e05a8bdc81b7 0x2bb241bc14505d1 0x18c2c64aed95b6))) (q (q (w 0x2840f64ba180ce 0x10be1c0842e97bb 0x14c41ea80e30791 0x2f9e2c2897c8793) (w 0x6ca5f4c3d50fe5 0x2fae5e0816317a2 0x2fa25f6c5070ad9 0x1fa41e44bef84d2)) (q (w 0xf262988adb01c6 0xec615e85c30761 0x291c10780451561 0x2b6c4af45c382c6) (w 0x42400d80da8fd3 0x2b6c3c9495f8216 0x2fc6035828a9563 0x2efa5f9c06115ed)))) (q (q (q (w 0xa042b64bbf95b6 0x1ecc417875097eb 0x20be10f829a8f67 0x2fde296852f0e5d) (w 0x1cca537ca6f0df1 0xf5439a4bf98a56 0x7c0674bfb8eda 0x1db4319873497fb)) (q (w 0x30060df886897ff 0x2632601c8690d91 0x3454a498d830a 0x1a2c0a98011000e) (w 0x15bc13e825a952b 0x42c980e484fb 0x3964e0875e8003 0x15422c9c1bf15ed))) (q (q (w 0x2fe2602c3d50a5e 0x9d431a4bf98a5e 0x30262738af2980f 0xffa605ca890bd5) (w 0x14d439b4c0d9542 0x299c0854c0f8ed6 0x6d2608c6510cd2 0x12343984c1380f2)) (q (w 0x125c2468720982b 0x30663d9856c982f 0x306e35f84530d85 0x2a442fa83470c01) (w 0x303e5fc8c0e9523 0x127438e4c1d83ce 0x15bc4004c1f893e 0x30860338a089003))))) (q (q (q (q (w 0x15bc07d80f704b5 0x309624b83ec9847 0x10041ea83490e2d 0x2bac3264c2787fa) (w 0x21944fa860e95d7 0x219643b856c8c1f 0xe0c20749f58cd2 0xe0e2298b0f0a4e)) (q (w 0x3aa293c3490bed 0x1d72587c011001a 0x15b2614c5350a72 0x12744384c2b96ee) (w 0x199460085e2985b 0x200c3a34c2f8c9a 0x964400818e9863 0x1d1c53d4c338ade))) (q (q (w 0x2cd4457847494f7 0x70447f44758ade 0x30d61e7892491ff 0x17d25f9c1bf17e5) (w 0x1c8261bc7251802 0x83a61cc49f0926 0x13fc3244c3b828e 0x30fe347865e987b)) (q (w 0x1cc257ac3d515e9 0x17da620c76707aa 0x28ca621c60707aa 0xe2404a4c4580d6) (w 0x299c5198630988f 0x199a624c6510dd2 0x35c3984ac99592 0x22bc12f463f8c7e)))) (q (q (q (w 0x15b2626c68b1897 0x3d412f4c4f958a 0x2ed434588af04b2 0x3d609d856f0776) (w 0x9f2628c2e7073d 0xeec5da8b0f0d16 0x3d607a813104fb 0x30de35b8c370dcd)) (q (w 0xe9c13885b51419 0x87c319897d10d2 0x17942fc86050bee 0xd241a283430be2) (w 0x17c627c86488bcb 0x179660585e507fd 0x1db43648c010c0d 0x19222f2cc2f0bca))) (q (q (w 0x1be432886e91016 0x1cd460086b88bf3 0x300c3b64c0187aa 0x179462181bf1802) (w 0x43461b849f0bf2 0x87c42145e59142 0x1b9c39286350bf3 0x18da421c7270d6e)) (q (w 0x190a2fcc7350bf2 0x17e42f8806b1466 0x9d45f645f1893e 0x1b1c600c52f0bf3) (w 0x127c2f886b90c5a 0x1cdc51986448be3 0x18a22f8c06b0be2 0x199c33286571802))))))))) (q (q (q (q (q (q (q (q (w 0x17c624f85f10c8b 0x1be4374880b11e9 0x2a84421849f0be2 0x3d42f281311142) (w 0x1e1c33483f5021a 0xf0e1e1856c81eb 0x19842f2c63f13fd 0x22bc587825e8be3)) (q (w 0x28cc39a463f8ade 0x2ff40b548438c86 0x8541dd89ab014e 0x148c20782310182) (w 0x8c459483bb0276 0xdcc1cf40a781ea 0x5ac4d5813b8866 0x85462380cf0062))) (q (q (w 0x3043eb81e70a46 0x29c0988b290776 0x29e07a8231106a 0x15bc0f3840d100d) (w 0x9c40498142819f 0x13a414e84c50986 0x1c7420380cf0e46 0x158443b849d0932)) (q (w 0x1c9c39281f70476 0x15b4285829e8127 0x1fd42cc85a90126 0xffc1d383ab069a) (w 0x6fc29783d5184e 0x1c642fa8b710e4e 0x248a049c7250df6 0x1db430287350692)))) (q (q (q (w 0x303c285856c8287 0x86459481e707fa 0x5e452f434d853e 0x180a203cb2d112e) (w 0x2fb413084071156 0x6fc2fb86070a5e 0x127c53480c1069a 0x30742b6434d8cd2)) (q (w 0xa7c10c850b1652 0x310c1a481bf0802 0x50c334849f069a 0x101a049c6690126) (w 0x43404941438182 0xfd4053881301ea 0x43449140938d3a 0xd2437c86e9069b))) (q (q (w 0xfd404986e70bde 0x1c8a049c0a71026 0x127438e80cf12ae 0x9d42978bed10ee) (w 0x1c945b886350e4e 0x9844c440cf9542 0x101e0f381431652 0x103e31b85f90e6d)) (q (w 0x9d432084f50c91 0x1daa261c49f17da 0x127c20784c312ba 0x1ac4218407181e) (w 0x191424f8aa11026 0x204c55080cf093e 0x1a7433483f5021a 0x24c09880f5014e))))) (q (q (q (q (w 0x19a404981311892 0x24e08683f50d3a 0x1b8a053c0d50211 0x14c439b40cf8c66) (w 0xa2c0ce87c481ab 0x101e29e856d01eb 0x85211fc23f0211 0x16141a6440f9472)) (q (w 0x1b4c2f683490dc6 0x2dc21a6c3f50da2 0x131624f84c38bba 0x130e1fa8a690985) (w 0x2fc40df87c50e6d 0x16a65f885f68b33 0x166633484c30b32 0x13161fa8a690989))) (q (q (w 0x4243ed823d0341 0x130c2d481bf0b0a 0x1eac086834d098a 0x24c33483f514d2) (w 0x1b4c622862e847b 0x3d4393434d8da2 0x3d61fa849f16e2 0x9263ed819b0491)) (q (w 0x29cc31a853d04ce 0x16141fa806b16e2 0x13e4321426796f6 0x76c59444c38c5a) (w 0x99c1a644c58432 0x24c3d58669021a 0x29f411e813107ea 0x99e14586e8847b)))) (q (q (q (w 0xd36365865114ce 0x24c33483f5047a 0x1aec1154093821a 0x8f629786c88457) (w 0x1f622d4c17915ed 0x65a2fcc11f0b0a 0x65e2a685510626 0x180e15d82b50869)) (q (w 0x47c2c28285053d 0x1bee297876c8c8b 0x30a439785330e65 0xb0616083e08fb3) (w 0x144a31fc68b0c7d 0xa5e2c282970a8e 0x151e0038011172d 0x204e001800501e1))) (q (q (w 0x210e353840d0d51 0x2cd40068b7d0829 0x1aba491c0070022 0x6fc5ce49ab81c6) (w 0x297e0a58c3a93ff 0x8fa539c53d01a9 0x2dca11fc11f050a 0xfd43348b0f893e)) (q (w 0x2e5e297872696fb 0x2ea25fec3f516e5 0x1614142829f03f2 0x5c45d441f9823e) (w 0x9c4139829f0456 0x47c2c282850192 0xa741f681f90cd6 0x5c608f8585050a)))))) (q (q (q (q (q (w 0x1cb40a2815905d1 0x24f44e985cb0ba2 0xa7c47f821b0e62 0x19a408f85850a92) (w 0x2fe4295855b050a 0x14b4397867d0e52 0x14bc35c829d0a5e 0x19a408f858502e2)) (q (w 0x7e43644145850a 0xd1c1e1859682e3 0x1ac08f8585050a 0x1b24438880e8457) (w 0xa7c10c87d70456 0x1ac08f8585050a 0xeec0a281710e6e 0xaec1af41458cd2))) (q (q (w 0x1cb43998171937e 0x8ae5da84ff09fa 0x1ae439885f707da 0x972174c3bb16fa) (w 0x4240fe80d310a2 0x47c142856f0216 0xd7e130806b07da 0x282412e801910a1)) (q (w 0x2834085810901a6 0x1aec33586b30787 0x15bc130827106be 0xd7e035811f050a) (w 0x16141428bdf0215 0xe7a2a4c06b023e 0x174605682b9056a 0xfb41af85490cd9)))) (q (q (q (w 0x19a40fe81a486bf 0x1b242b7825d02f2 0x1ac085810901a6 0x13fc40745498cd2) (w 0x9844c487d70d92 0xba41af83ed0a92 0x7040db811f0b0a 0x2df45fe8145037e)) (q (w 0x972174c2850cd2 0xec0d2435f915e 0x9f2000c1590002 0x2d405b800101e6) (w 0x274c396810b0212 0x47c2968bf90e5e 0xba403583bb0476 0x1cc435c86ff0cfa))) (q (q (w 0x2df45fe81450382 0x639b82850cd2 0x28242e485cf106d 0x5640858109016e) (w 0x303c3b089d30eb2 0xeec36486950e26 0xa1433481bb0382 0x14d429c852f0ab6)) (q (w 0xba4000852f0ece 0x2df408f81450382 0x63348bfd00d6 0x79c1c4813b02d5) (w 0x148c06880cd003e 0x85410888350fae 0xeec00080c10462 0x28c2000cb1b0126))))) (q (q (q (q (w 0x87c32240f389f2 0x5165cb80f28277 0x2a5213ec4f50e45 0x1adc06083f50e36) (w 0x5161fa8b71028a 0xe9c2da834307fd 0x152c14b8a0d0756 0x1ca408f858504e2)) (q (w 0x4ec27c86ff0cfa 0x1ae427c8a310e6e 0x2df40008669028a 0x47c2c286b9105e) (w 0x27ba09dc2850002 0xa7c10f83ed0a16 0x8f42c2811f050a 0x47c2c2829f043e))) (q (q (w 0x10345264297850a 0x6940aa81590ea6 0x9740f581790b6e 0x1d8c4c7810901a6) (w 0xa142b785e50eb6 0xba6130806b023e 0x15bc08480d306bd 0x984035811f050a)) (q (w 0x14e429a82e90972 0xa5c0db81c101e6 0x433481450276 0x9c41e140f396fa) (w 0x1ac08f82850ade 0xad40b442e984c2 0x1b221c4c2bb0012 0x1acc33586bb05d2)))) (q (q (q (w 0x51409d829701e6 0x3ce3348b7d0002 0x47c2c28285105d 0x16141ea8bec852f) (w 0xa5c08f86c90787 0x2df4000813b01e6 0x3cc14b823d050a 0xfb2079c0010276)) (q (w 0x4ee39984f5181e 0x257410c87471699 0x47c2c28285053e 0x1c343a282e8847b) (w 0x4ec11e83ed09ea 0x1ac06082610286 0x1daa09dc2850cd2 0x50c09d83ed09ea))) (q (q (w 0xa14334806b04c2 0x1a3427a83ec8277 0x1ac13081430276 0x50c60782850cd2) (w 0xa14334806b04c2 0x3cc0608a948277 0x1d3c54a41438e56 0x47c1e1823d8182)) (q (w 0xa140a280f30276 0x60a18b7d0002 0x50c000852f0479 0x3d4368400181e6) (w 0xfd408f8669093e 0x704115873081e7 0x16641f681f9036e 0x2dc4369811f0cd2))))))) (q (q (q (q (q (q (w 0x1b4c35c80d50776 0x7c531839e81ab 0x148c10a80d115aa 0x7e11887d71652) (w 0x1cd41dd80d50182 0x9a439340d581e6 0x1614142824881eb 0x1774071853d023e)) (q (w 0xfd433486d101ea 0x47c2cc85ec8277 0x1b7c0b886dc8287 0x50c5f88bb50db2) (w 0x13f40db81c1037e 0x47c33481f909fe 0x2fc435741438776 0x4ec08f83ed0286))) (q (q (w 0x24c00080f301aa 0x2fc437040f38cd2 0x35409d811f01e6 0x3ce33480930002) (w 0x7a09dc53d0fb9 0x1c9200fc0c10776 0x3cc00f86e117e2 0x19a404980d50276)) (q (w 0x7e00083f5023e 0x127c049c4f907d9 0x1b4206acb710d72 0x1aba079c3f501ea) (w 0x24e5f8849f0126 0x3ce06a811f01e6 0xa1435b821f12f9 0x35407980930b0a)))) (q (q (q (w 0x8fa049c3f5023e 0x1ae44178b7100d6 0x24c08f85850da6 0x24c09d82850cd2) (w 0x9a439b40938cd2 0xd144af833081ab 0x16141428bed178e 0x1cdc035849f023e)) (q (w 0x6e41128a050b22 0x19f437f85f90376 0xa6c5b880d50e52 0x161414286d301aa) (w 0x86420740d5823e 0xfd4368849f0182 0x47c2c28285053e 0x3ce1fa86d100d6))) (q (q (w 0x127c0d28a8f0305 0x2824070801b0032 0x2834084810b0b46 0x47c1428271140a) (w 0x3cc37181b900d6 0x19bc36686d50da2 0x19a404980d507ea 0x9a41fa87268037)) (q (w 0x35408f801b17e2 0x6e3348001003e 0x1b4424f83c30dc5 0x19a406a83f5023e) (w 0x131412340f3850a 0x38c2c2828512fa 0x19a406a801b01e6 0x6e000801f0126))))) (q (q (q (q (w 0x6c00fca730fbd 0x24c40a440018002 0x6e2b782591002 0x24e1428579080d) (w 0x28ba06ac34710f1 0x15bc0f740f38ade 0x60008a7c8277 0x1d620a1c4871239)) (q (w 0x14e43b0414587aa 0x1c820b8cbf70e6e 0x1c920c1c71f08fe 0x2c6a0f7c6b7043e) (w 0x16ea0fcc66d043e 0x89600680070022 0x1972115c2830539 0x16da11ec66509ee))) (q (q (w 0x8fe00680070022 0x1ca433e86ff0fc9 0xa5e55d845a8493 0x137a174c56f0319) (w 0x15bc1e1c4dd17ba 0x1316405856c88b7 0x15b226fc3bb137d 0x1274468450b8f56)) (q (w 0x152608a86308a5b 0x244a053c115014d 0xf5c45f454b82f6 0x600087ac8b33) (w 0x20b22d1c5370d95 0x13f42d745bb8602 0x19b4003800d0022 0x179627e864c8b93)))) (q (q (q (w 0x17e627e84fb0d7d 0x19162fc8b8b0d89 0x14ec5b6466b93ea 0x1b7c29d875c8d1b) (w 0x278c4d346b39712 0x14ac29987608d77 0x1d744a8876a8a67 0x1b34299866a8d9b)) (q (w 0x19ae322866910ee 0x5642028b030d75 0x1b243ac876b0ec2 0x8cc32288770aee) (w 0x19a4000866b159a 0x19ae35989f48c8b 0x306a35dc06b14f9 0x8cc3eb843d135e))) (q (q (w 0x1d8427e88208d9b 0x22ba386c8770d82 0x4ee478813b083e 0x19a443b85d50e19) (w 0x4ee13b813a8bab 0x1b1c35b86cd0d91 0x21dc2ea84f509fa 0x1914334870d084a)) (q (w 0x213415245d58002 0x1ac0718b7504c2 0x1da433187330466 0x1b7c0bd866b09f2) (w 0x19a443b80010d66 0x17543ae87230d8a 0x198c2cc87328cd7 0x1d74335813b0c82)))))) (q (q (q (q (q (w 0x102400085d50e46 0x8cc3eb413b8c8a 0x2b3426f87668b33 0x191420485770b02) (w 0x1ac053413b8276 0x1b6c38f865f0c7a 0x1ac08a8b7a814f 0x1b4c38b86570c6e)) (q (w 0x175627c8b1a89bf 0x13e435c464595e2 0x130c51986638e6a 0x130e53488650ff2) (w 0x19ae370853b0ebd 0x1ace08a811d0bc1 0x1b363af85390e69 0x1982386c68b1865))) (q (q (w 0x4dc154473396be 0x248c5348c2c8e8b 0x74c0db86690cda 0x1d8e1198833077e) (w 0x20645b68aed14fd 0x201a3efc7b90fbb 0x15bc478841f0d16 0x1d8c33487df166a)) (q (w 0x248a3b1c0010276 0x6dc334866d185a 0x29a4099827b054a 0x8cc4198669026e) (w 0x130a3efc0010ec6 0x4cc09b87df1032 0x19a40008763021a 0x1d8e2bb86968987)))) (q (q (q (w 0x1aec57744c38986 0x19a453f8b7316da 0x1aee00083bf036e 0x1f7e2c085770ecd) (w 0x1f7c33685d50fb9 0x1b740bd875a8fbb 0x19a435d87dc8fcb 0xa2c33346bb8986)) (q (w 0x1f7c60647dd8dc6 0x43409981371522 0x426186bb101f 0x107c1b1884e8987) (w 0x74c35dc2c9059a 0x20be13b82a90e1a 0x2dcc1ef8a890029 0x4940088007001a))) (q (q (w 0x1a5c1df81d3044a 0x441782331066 0x20be3458b6e824b 0x1a2a41ac56f0972) (w 0x74c59a88070d76 0x49241ac56f106a 0x441a86970aee 0x20d625c863e824b)) (q (w 0x15b2417c56f105d 0x13e43b6483782e2 0x4cc41a484d8d92 0xa8c35d870c906b) (w 0x40928137106a 0x1d0a092c4c30276 0x25445b640d581aa 0xefc15586970c8a))))) (q (q (q (q (w 0x2b8431f48358fbe 0x20ba428c2331066 0x2dcc5b6869701aa 0x21dc41a81b70fbe) (w 0x4ec261812510a2 0x49440780010cd2 0x260c59440d58002 0x30420741258182)) (q (w 0x130e09b899a8277 0xaac152813304f5 0x9ee00080d5045a 0x1ace3598a350bc5) (w 0x19a453488770275 0x8b4261827b036e 0x2b8a09dc00101aa 0x1a5c3a1827b868e))) (q (q (w 0x6dc34d8b7316da 0x203e11681370556 0x20d6368806b0c9d 0x4ec000880f01a9) (w 0x199c5718660901f 0x8b4099896090a3 0x214c0ad86dc90e3 0x1ccc4ca821502aa)) (q (w 0x2654207415b94d2 0x29a4548815b10a2 0x21c435980a710ee 0x203c00080d5045a) (w 0x1a6a053c6690276 0x35411684c30d76 0x2f3c3a1413b8002 0x1a6c34b8b6d0c72)))) (q (q (q (w 0x23a409b82a704c2 0x13ec3a8415b845a 0x70c2fd8b4c881f 0x17d22f8c6b30be2) (w 0x68c2f887210386 0x21dc060821502aa 0x8b4474815b14d2 0x35433480a70276)) (q (w 0xba2053cb250002 0x23c420a40d58842 0x30b40038011001a 0x2cd417484210962) (w 0x6dc14786690cda 0xaac33484c314d2 0x1b4a09dc001014e 0x1084457415b9466))) (q (q (w 0x2cd4174848b0be3 0x4542cb42e98ade 0xba405346bb87be 0x56c317413b8276) (w 0x43453e8b7b02b7 0x4cc09b866914d2 0x4ee000828f0276 0xba611986450ad9)) (q (w 0x203e29b85310ed5 0x203c371852b0dbd 0x2b3400f82e8901f 0x4147813b0466) (w 0x15b209dc669161e 0x13e437042e98cc6 0x13e43c648518d5e 0x9dc09982a88f1b)))))))) (q (q (q (q (q (q (q (w 0x18fa438c4b90c7e 0x18fe59a856f160a 0x29c09d887991d2 0x2c1445748bf8002) (w 0x3ce59a856f01e6 0xa8431f8913931e 0x40538871117e 0x1aec31c48718276)) (q (w 0x1a5c24588af0e86 0x15bc53e8b73166a 0x4ec438891304ee 0x29c31f8001014e) (w 0x354345413b8276 0x4ec1168b29166a 0x18d206ac001014e 0x18d6368872704de))) (q (q (w 0x8b4053887901a9 0x61fa80010276 0x184a053c11d177d 0x182a06ac11f0232) (w 0x1d9209dc11f025a 0x1aba31fc6c309f2 0x2a0235dc6b90a7a 0x4645b548718022)) (q (w 0x2004590821090f3 0x20062b7868b04b6 0x1c9211fc743047d 0x221245fc617075e) (w 0x1cac43848858a72 0x1b82489c28b10e3 0xebc2ef491d875e 0xffc45f83490c0a)))) (q (q (q (w 0x17ec2a3492387fa 0xff41ea86968a8f 0x189c1d7876c9263 0x2c6c1d78b6a92a3) (w 0x6640008931045e 0x227e44f8a9692bf 0x1df248ec91d0c21 0x165c23e83410b4a)) (q (w 0x22fc44f892307fe 0x664000891d07ea 0x2a840cc800112a2 0x227e4af88708b4b) (w 0x29f226fc3f509bd 0x444f887990f2 0xfd457e495f8332 0x258620083fd07aa))) (q (q (w 0x25441fa83d51245 0x25860cc800112c2 0x10041fe83d515f9 0x260e419869a92fb) (w 0x149c5b8496192c2 0x100415381350a4f 0x4340cc80011532 0x4d44b08983054e)) (q (w 0x25864af82a7021a 0xe942d28bb50d35 0x258426f8a9307fa 0x137e4af82a7021a) (w 0xff462183e51881 0x10044c18a988b4b 0x149e0cc80010a4e 0x257e15381351545))))) (q (q (q (q (w 0xe9454c8bb51001 0x4293813512be 0x149e15384df0332 0x257e49183d512a1) (w 0x664000897d1306 0x1c6c2cb874292c3 0x4d40e98a931002 0xa9c26f852712c2)) (q (w 0x8fa26fc3f5054a 0x2d043b6452783a6 0x257e4af897c9003 0x443c889f09bd) (w 0x1ac48944df8332 0xfd453e8a7f16e6 0x18e454f8854913f 0x9dc34d869716d6))) (q (q (w 0x137c0cc8001113e 0x29ec55087f29227 0x1a5c59a8b1b165e 0x244c117889f04ee) (w 0x21e426f82610ade 0x182a26fc1990002 0x177a095c11d0256 0x4ae09585e30232)) (q (w 0x227e43886330d2d 0x244e38b80610bed 0x29ea4b0c1830e4d 0x60c2a9498f9432) (w 0x2ecc26f49958e4e 0xe1c05444df8f5a 0x1a2a07ec0fd0206 0x4d44cd438790aa)))) (q (q (q (w 0x26be5d9856c9337 0x1b444dfc7cf0e2d 0xa4c26f857093a7 0x2ecc53689d293c7) (w 0xa4c26f88ec93a7 0x27d63ec856c93df 0x2b8a502c35115c5 0x165a0e1c3510386)) (q (w 0x26cc53f4a0d87aa 0x2a624d9c8710d2e 0x26ca50cc91d0f9e 0x21c45b98b6d0606) (w 0x1cdc54c8c269367 0x248e491895f1886 0xf544afc0e31275 0x7c438869714fe))) (q (q (w 0x1f763ee8736945f 0x28c61e082cf0d15 0x26ce4f1853f1365 0x24024f1c367145d) (w 0x28be280822f070e 0x1f3a290cad50a41 0x38c39b4a338232 0x70c3024a358dc6)) (q (w 0x25441d7877d0ebe 0x169608c80c90b4a 0x2b44388a3314fd 0xc6e18d84ba949b) (w 0x74c463c8c70fce 0x29545864a6386ba 0x15c426c803494e7 0x13b426c85709503)))))) (q (q (q (q (q (w 0x84410a8a8102d6 0xa4c26f8199149a 0xc7c1f04a819366 0x2a4e4f18034951f) (w 0x278e44a89e309d9 0xf0416587a5109d 0x278c26c839d074a 0x15c41ac8a9308ba)) (q (w 0x23b408c80c90332 0x29344d9829309be 0x242a1acca81045e 0xb7c52a87c909aa) (w 0x23b42128571006a 0x1b6427b86e08f4b 0x220c3ba83c093c7 0x201c0018a4b00e6))) (q (q (w 0x2a4e0558217112a 0x1f2426c8a310739 0x169454988ed0ae2 0x23b452683590f4a) (w 0x32414984df0332 0xd66540822f1366 0x1742fb80e30bd9 0x532083c10b020e)) (q (w 0xd622d2c0c3018a 0xd6614984df1192 0x19fc33d8a0d0b6d 0xe4c56847a58fc6) (w 0x2c6a3e4c45313c2 0x1d524c7c697131e 0x29ca4d9c4f509ee 0x278621280290186)))) (q (q (q (w 0x293a539c5450ae1 0x13ec3b44a818812 0x2a5627a86049527 0x84454fc8330d15) (w 0xbcc5184abb845e 0x85c05083a3073a 0x2aec14984df133a 0xbce0648359149a)) (q (w 0x23341d0837910cd 0x109401a82df14aa 0x292c1b948cd900a 0x23340b5800510fe) (w 0x32491c1991246 0x59c59c81d30972 0x28c60e984b9100a 0x12e4518800702d5))) (q (q (w 0x664179892303a6 0x293455d829309be 0x248e064811906b2 0x190a43fca3d10fd) (w 0x28c6370876d04de 0x2aec4918c39131d 0x2bbe5d98359149a 0xde423687830fcd)) (q (w 0xb7c52a83a113ba 0x10942b88aef006a 0x293455d829309be 0x21fa236c9230192) (w 0x11b40b58005005a 0xa4c26f819905e6 0x1d82179c359149a 0x263a236c6e302f6))))) (q (q (q (q (w 0x2aec49182f30d52 0xd645d98199149a 0x1e0e18589bc85e7 0x29544ee89931215) (w 0x84243fc42505be 0xe0e11783830f92 0x10241c18bb3131d 0xa4c26f83591322)) (q (w 0x2784540438385e6 0xa4c26f83591322 0x233410a47c985e6 0x1f244668a4e9247) (w 0x10241c1887714c6 0xa4c26f81991322 0x1d5a1c1c2f306b2 0x227a3e4c9b31526))) (q (q (w 0x107c21a489f8232 0x2644204887e931f 0xb1c17e89a49367 0xbf6117894b0f86) (w 0x1c924a5c7c90ad9 0x13ec3a9427d84fa 0x1c7427d8722934b 0x1f245d587568e47)) (q (w 0x6644c08383145e 0xd645d9829309be 0x321c1c89f075e 0x30c3d2822f1066) (w 0xe9414984df12ea 0x1e961178833169a 0xd1c53680ad1259 0x1e943b288bf00d6)))) (q (q (q (w 0x2ecc14984df1872 0xebc1d281190192 0x239a3d2c383113e 0xdf44b848e788fe) (w 0x8bc29182df1252 0xe82496c29309be 0x24b44d949bd85be 0xd6414984df0f4a)) (q (w 0xe0c44f83a505e6 0x1da43e4882085e7 0xbcc35382fd12a2 0x3245d981990706) (w 0xbce44f83af06b2 0x340a980071671 0xd66071893685fb 0x1e7a1c1c8a50db9))) (q (q (w 0xb7c43d879f856e 0x20865b286668f4b 0x2b3a179c2f314f9 0x1a2c0038011028e) (w 0x21c244fc00d02a6 0x4742a348a59262 0x1a5c1fb8ae2925b 0x6dc1308b6d047e)) (q (w 0x74c08682a70556 0x229408682ab125a 0xfde14984df11da 0x2daa137c1db04dd) (w 0x1e7c19f493185e6 0x26ce419889e8f3f 0x2dac261892d1149 0x124c45548a585e6))))))) (q (q (q (q (q (q (w 0x229411f8b1b14f6 0xfdc4078bb31366 0x2296455862487ef 0x29ec58d84991155) (w 0x9bc32048ab96da 0x1dac27a8b290dbe 0x76c518426f89ea 0x2b42137c26f1652)) (q (w 0x13641ce464188a6 0x2dac4f0c0c11652 0xa4c26f857105e6 0x2a5a518c3f7074a) (w 0x2b9c2ef899b10b2 0x188c312861909d2 0x21665d986110c4e 0x2b6417bc0c105ed))) (q (q (w 0x26ba4cdc3a50266 0xa4c26f85710a52 0x23340ed8634949b 0x127c0608b29042a) (w 0x130c4cd826f149a 0x137c179819910b2 0xfdc1d286410526 0x186c44f426f9462)) (q (w 0x2ecc4f78623114a 0x124c30886270a62 0x18d6179826f0c42 0x3045948ad30739) (w 0x18d41d2829309be 0x25231ac9ef07ee 0x2ca41ce80cd06fe 0x70c2ef40958182)))) (q (q (q (w 0x190631386210c3e 0xb7409980330249 0x8541d0836d05ee 0x19040608975073a) (w 0x14142a74033874a 0x8fc58d847f0ada 0x22ec1308b6d0d2e 0x2540cc86a91032)) (q (w 0x137c0198931026e 0xe941798bb30526 0x26cc31a826f07ee 0x18d440c89b31156) (w 0x20cc48a40339766 0xb6016816a812b 0x252a092c3a1042a 0x7c456c4137901e))) (q (q (w 0xcc0cc89ef1202 0x1cec27b8aec83e3 0x2db458d868b14fe 0x20640cc89b31202) (w 0x178a019c1f10066 0xcc53e41f1940a 0x9be42d86608067 0xbcc019822d16d5)) (q (w 0x23143e786368067 0x8b442a8b4e85bb 0x23b405542f79262 0x13d43a38b4e87ef) (w 0xbdc498822d1192 0x293414984df0066 0x130c060892285ef 0x264417b86a910ee))))) (q (q (q (q (w 0xcc14984df0332 0x26ba17bc931045a 0x30409244c38f92 0x66455083fd074a) (w 0x8b4474829309be 0x49617b80331262 0x89217bc52b0d2d 0x4544b382258c72)) (q (w 0xce0198931024a 0xbcc305822d168d 0x13dc39d40338066 0xbce42d8730824b) (w 0x1fca282c8d10eb1 0x238c37043df87be 0x2c6c5998b1c8c6b 0xf9c000463796d6))) (q (q (w 0xf9e2a08bb88003 0x19122f4c1990bd1 0x2b6c12546418466 0x19162a088d28497) (w 0xcb242ccadb1701 0x264553432d87de 0xfae1f588e0913f 0x2aa22bdc57b111d)) (q (w 0xa0c3bb488f87d2 0x91629d82448eef 0x2cba3d2c3f50f49 0x105c4bd48a58a82) (w 0x78620c81e09157 0x2dea1a7c581069d 0x2b6c2ec458195b6 0x29e1f480a68bb3)))) (q (q (q (w 0x23fa18ac4190629 0xa3461648c5893e 0x234e24f8bf2919b 0x152a470c11b175d) (w 0x12e43e5454b8a72 0x144e2be85128f97 0x812140c28110d1 0x13dc28a428d851a)) (q (w 0x141e2aa85068a2b 0xf22434c3f510fd 0x2b6c5c643c987d2 0xfae2be83ea87d3) (w 0x30122bdc48f0af5 0xfbc442487f8aee 0x91656d824487df 0x152a442c5831189))) (q (q (w 0x15740e4454b95b6 0xa062bf82808393 0x10ba2bfc28517cd 0xa445d6442f8972) (w 0x141e2b28506918b 0x2ada1e4c5770791 0x9c51e48e3858e 0x18446c48e992d2)) (q (w 0x17da46cc5ed0da2 0x15ea47fc5ed0a7a 0x2f5c36e457b88fe 0x24565eb86e29203) (w 0x1b6a491c9910d51 0x1cea498c6e310b6 0x1a2c59887470abe 0x157e345873f03b6)))))) (q (q (q (q (q (w 0x1dc43a9849b0e41 0x122a3b8c56d0e8f 0x170a4b3c543030e 0x1d52413c163104e) (w 0x1d623aec75d092a 0x20fc4b4c761092a 0x1c9a41fc56d0eba 0x2cd459b497b8936)) (q (w 0x259c2bd8b6c9337 0x8fc0db8411162e 0x259e58f86688af7 0x15b44d7c8ed0f65) (w 0x27be0b18afe9367 0x1b62502cb270ad9 0x18f2518c6db092a 0x1cba31dc63b092a))) (q (q (w 0x130a31ec72d092a 0x264433489230fb2 0x248e05588068987 0x130a51ec54103ce) (w 0xb0c48b44c39192 0x27a43ba8a4d856a 0x69c12b80e914be 0x8445a9820f0356)) (q (w 0xa8c09c855f1536 0x281c09c4775839a 0x1dd4152827704a2 0xf544bf42518ae2) (w 0x171c3f185af0b6e 0x69c12b80e90fc2 0x157c54d8b53041e 0xd2c302455f8476)))) (q (q (q (w 0x1db43b2875f0e4a 0x73415181390abe 0x89209cc251036e 0x9dc34b8b6b0ad6) (w 0x1d7c400885a84a3 0x9dc128876d0eca 0x130c09c82a504c2 0x10145b34139821a)) (q (w 0x15ec58d425189d2 0x130c09c82ab0d2e 0x4e410c86368273 0x1f243ec87b30ada) (w 0x1cea09cc9911192 0x29ec11f868b14ae 0x5543d98b1b16da 0x79c3e480c1042a))) (q (q (w 0x264409c822d1652 0x310a151cb230273 0xa8c2b6434b86a2 0xa8e09c88190f66) (w 0x15341368bc302a1 0x140c22584490a9e 0x13dc39c87050d06 0x13dc36c84ab09d6)) (q (w 0x13dc3a881b708fe 0x112e1ea872c8893 0x1124152826110b6 0xa8c27b87590ea2) (w 0xa8e09c88190f66 0x11263a984f71201 0x4e440c87b30546 0x130e27b8b168547))))) (q (q (q (q (w 0xa8c11682190f7d 0x24543d988eb0272 0x130c09c88190f66 0x130e27b8bd68547) (w 0x20643d982a30891 0x17b2151cb1b0272 0x6a419d4449911e 0x123c3f441a99566)) (q (w 0x1d9c3ac86e30ed6 0x153e1ea81c889d7 0x123c3aa87790e5a 0x29fc5e98b168abf) (w 0x1cc22b5c1390f92 0x15ac11f457b8c66 0xa8c476813909d6 0xa8e01986688273))) (q (q (w 0x18bc2f68b9b0da5 0x15ae4cd82a289d7 0x30ac33441398272 0x1c1605688c48c6f) (w 0x19223aac4970e39 0x25ec3ac47758936 0xa8e58f82a28f7f 0x1ec19f41398272)) (q (w 0x2415a800f056e 0x1b6429e872c9003 0x1b7424786d89203 0x30c1058b86922b) (w 0x13ac327497b818a 0x83c0d3825889d7 0xafc15c8a4c92ff 0x2936345897e940f)))) (q (q (q (w 0x295e3b2848f0ead 0x1b7436c85950dbd 0x7a45a94a638dc6 0x121603684849503) (w 0x1df2549c1490915 0x19423bec779091e 0x1bd206ac0d50276 0x1bbc37986f90b2a)) (q (w 0x4e453e8285154f 0x2ade134887e9553 0x248a55dcb3f0e62 0x248e0f3854111be) (w 0x19da0b5c16b112d 0x1b7436c86110452 0x19de09c8adb0d96 0x1be437a83af0b29))) (q (q (w 0xa1430986ef0de6 0x22522cac13914fa 0x2b4e0f28ad18186 0x26443e487b313e9) (w 0x3a455145958b2a 0x1656464859493eb 0x2b6c56ccbb10d95 0xcea576c13915cf)) (q (w 0xc2c03b8ab31076 0x123c20a483b8312 0x157c3ac4aef8b6e 0x9a4495455f891e) (w 0x157c3b386211607 0x203c4a58a63154e 0x1df44438a988abf 0x1f24576855f12a2)))))))))) (q (q (q (q (q (q (w 0x2c0c30e455f8272 0x278c27b87590dde 0x298e1c284e08efb 0x4e44c0877d1365) (w 0x157e2ca855f0cee 0x10a22cacbb10de5 0xe8421f840505a6 0x1bbc37a86f10182)) (q (w 0x15a44c88a7d050a 0x4e455483a50b2a 0x264460c44058abe 0x15a606085ac8853) (w 0x101421489910fb1 0x53445244058f92 0x101646484048853 0x1f2409c86a70a15))) (q (q (w 0x2672285c405101e 0x16b22cac2170142 0x123c41d873b0022 0x2b9c09b87b30e8e) (w 0x101409c855f0182 0x2aec36e41378a16 0x4e409b86f30ece 0x23443774137880a)) (q (w 0x19de31986d28a17 0x15b427b844b0a0d 0x197233bc67704d2 0x14123bec11f0f2a) (w 0x26bc285877d0cee 0x101409b8ae71302 0x47c330450b8272 0x1bcc3b3857b0cef)))) (q (q (q (w 0x10b2285c1390a16 0x23b410a86db02aa 0x2b6c54186dd0db2 0x10b606083a105a6) (w 0x1be437484f7110d 0xfe453c457b8dde 0x1d441ea847f0a0e 0x13dc28482690e5a)) (q (w 0x15ec282856d13c6 0x10b400f88ed135e 0x101409b850b074a 0x221a1fcc1390abe) (w 0x1d4c39884f7135e 0xe9421683f90ece 0x157c20281370a16 0xebc5a48612826f))) (q (q (w 0x10162d4825e87f3 0x7042b685091569 0x19c429e867e885b 0x142e2a486508a0b) (w 0x22540bd81db0495 0x157e1d2839c8a93 0x15ee04b80c10c19 0x2b40608a190c15)) (q (w 0x15a62b4860c8b53 0x1df60c381e504bd 0x129e20084a7053d 0x15a452f80c90471) (w 0x129c2b640c9940e 0x49c08f8628894f 0x47c20941278a16 0x1b9c08f86548a17))))) (q (q (q (q (w 0x1bbc08f865c8f2b 0x142e2858674912b 0x163c02d83530801 0x11142d985b90b7a) (w 0x17743e780170a2a 0xff41e883d30452 0xb444e5888c86a7 0x111624180130772)) (q (w 0x1d5c24789231295 0x16ce35687650506 0x16ce2d98ad30b89 0x1bdc3708be50ed9) (w 0x16cc3b286ad0272 0x16ce09b81390dee 0x15b437b82850cc9 0x1d943ab848f0272))) (q (q (w 0x150444d45bd826e 0x6142de87c9111b 0x4dc3a58b190b66 0xe944da88808b67) (w 0x19940718adb07fa 0x1db22dec7350dc2 0x26be2de889b87aa 0x16ce09b87350b66)) (q (w 0x272c05180cb0471 0x30c0f483711502 0x4dc37d87348147 0x237c3b440cb8b66) (w 0x1b3429e85350dc2 0x14f439a45b38e6a 0x25cc45346fb8dc2 0x25cc4c880aa92e7)))) (q (q (q (w 0xa141eb856d0f92 0x3a433286430e6a 0x1d5c24781390dee 0x32c06981370eca) (w 0x1cd444d81370b7a 0x23243e44643826e 0x1bdc33282850ada 0x1d943ab848f0272)) (q (w 0x2e94271489b826e 0x2ac43e483f712e7 0x2743ab8765073a 0x190c2e2809f012e) (w 0x4dc44d86e10196 0x32c4c886cc8197 0x4dc06586fb026e 0xfde08f86648197))) (q (q (w 0x4e409b86f70196 0xb1c1bc8b088197 0xf544b4413786e6 0x18f42b6464387fa) (w 0x1bbc24a86f08d9b 0x226e02689c48df7 0x1be2036c06d142d 0x1f2409c863315f2)) (q (w 0x30430d800c9367 0xdcc167800c938b 0xe941d789c5073a 0x26ce53e800b1366) (w 0x2c5c24a873f0019 0x23244c889b3138b 0x1ba41428baa9367 0x1cb427b8a7d0272)))))) (q (q (q (q (w 0x13dc57c4a199366 0x11ec18587169507 0x2a0c31e849b0a86 0x104450c86a3030a) (w 0x1cb409c86e914fa 0x237c3664a199366 0x1cb414284f71432 0x4e453e89b30dd2)) (q (w 0x237e1fc83fc850b 0xa1409c8ad30191 0x7941ea88de9367 0x4e45d886750df2) (w 0xadc0a548df850a 0x1df40c3825f08f6 0x190c2b6477d8a86 0x105424a85c68c87))) (q (q (w 0x1bd44e086f09433 0x6dc3e549c18dde 0xe841b789c1053e 0x30c41f83a5073a) (w 0x30c22e8b5b0432 0x26cc3be88df0192 0x32c09c84110f92 0x1cb21b7c8c9050a)) (q (w 0x1df4366445d91a2 0x2ec427b84111366 0x4e437482850e5a 0x290a142c8c906de) (w 0x24c32e4137826e 0x1bbc36c86690eb2 0xdbe334894b093a 0xa1457687c90272)))) (q (q (q (w 0x1f24576856c8d9b 0x11da3e5c9c5050a 0xc2c03b833b1436 0x2fbc311483f8312) (w 0x24741d789510c26 0x20fc09b80c112fa 0x1b343e5818900da 0xa1406581390822)) (q (w 0x28cc30e46cd8016 0x1f2e05680c1047a 0xf5446fc2690a0d 0x28c456c856c9367) (w 0x25a42b649c18272 0x190e56d8642938b 0x286e3bc84950c3d 0x1974440c0e31101))) (q (q (w 0x220432f4a33892a 0x2f5c50d80c11466 0x27141d783a507aa 0x190e4e08adb0c86) (w 0x13dc37789b30eb1 0xa1409c864313c6 0x2b42321c6cd11da 0xa5455246cd83d2)) (q (w 0x1b7c37184e910fe 0x15b414acadb0d96 0x21fe5f789688dbf 0x19c42d78bef0fc5) (w 0x5af8cea 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14966702233),(3,1867911),(6,1867915),(8,1867923),(10,657604719695413264),(13,552179897360348958132444479634),(14,70427603630808318149271692),(15,1523835),(18,127008760782983),(21,122060287918215),(22,126457193283751),(25,869295341987151919),(26,127007687565462),(34,96768768655499),(43,544755278406032920444406988938),(54,1085463728873414795),(68,62128581705807),(73,2535593382718844513869897874538527),(74,1121529364230226104),(81,74962366933631514348568723),(83,409860004838105105),(85,15705358563),(94,1040432681274515591),(100,74961592035267479440801926),(101,614090803521227667738425557086),(103,837719564376031264),(106,12886147105),(108,85768014356507),(109,117570471193471488694116358),(111,117570471175457090184601610),(114,614088986368903050210447179838),(118,12483526811),(119,125903880405126),(121,129207583228042),(122,927784408554381371),(126,56825417187140972361957516),(131,460557219411934723787727298582),(146,126459206115447),(147,12886179873),(149,10201727009),(155,73148498588871348504903814),(156,9150584965792367902814),(157,10201079841),(159,2089335797133173826439968242941962),(161,1085496716571312273),(162,126450683060315),(163,873790146729820294),(164,873792345753075846),(165,873796743799586950),(166,124804368777350),(168,14905419600110310195234),(169,195),(171,2454431560583041301546289728946210),(173,56220806275486318885855246),(174,10847144907794660253719),(175,10847144912192706764806),(180,8523413684433464967302),(181,73450729886136376067539078),(182,126456052375686),(184,1917051),(185,13282196230454150496295),(191,10994520702001000833034),(192,2150183021712667094620374800023562),(193,8855491110951476633678),(198,9224435015574619635886),(199,128654538793098),(200,128655344099466),(203,1427417854162500322854617336213607913999630402),(212,4787230567801684267853193982386351),(225,563012083009314833),(226,123616834470152191827386402),(228,37783396492999086425473112),(240,277331515939597768003812868140),(241,11289920813158069854226),(245,1094478076094660755),(246,102266796662930),(247,9150512902143969075257),(248,5313225305311360188446),(252,136351656190009),(257,35667111987164711735386134),(274,1277980),(277,4722659249833994739744),(283,9150454358654328242328),(286,136354877857822),(287,1966192),(290,481918149437308975),(291,549472143847866394),(292,27203930336646697224339496),(293,549471593488007194),(296,37783396506510984550866994),(307,7083837987118360289294),(311,8855000164164052680734),(317,563012083009577008),(318,1117025762320244814),(319,5050916748228279681007576045543456),(320,544971292731113504),(322,2765605501285234679696716672705441533365305376),(323,12483739711),(324,12483674175),(325,409860003831472142),(326,4353679326865904680982),(327,12215238719),(330,73147096474145426789564479),(331,9187559539076998037683),(337,1085473625350340702),(342,1468229558448218118),(345,194621209362531),(350,14499591248083033849922),(352,14832795843),(363,13282196222757367775272),(365,1121523315976560841),(366,5755807521800093687830),(371,1035941177416278150),(372,614073270333257064481047658558),(377,8855000164164052926524),(379,1007731),(382,1867943),(383,614091105752709613889171071176),(390,9224435015574619799756),(391,128656552321162),(394,307042076882487431396084695084),(397,1085481873164558512),(406,481935193277063238),(421,79172421263441),(422,7600923351755667136544),(423,535990485312413728),(425,52662222755393532849636390146709566294508950686147770052174356498),(428,3357586677029776121878),(431,1126025263786188954),(437,1522279351851835410),(439,22655974081889700249678493199277483351494200115232),(441,133055135768722),(449,131953878589552),(451,12349497464),(452,127006680727726),(454,1026940026213752974),(472,297135835857880420980431011864),(476,1026940025743884441),(478,9187505488733100589209),(479,1121502421899804825),(481,9224471048769685110966),(484,75566829406534131488612383),(495,563016481592803357),(497,1810588),(498,508958440845213713),(499,1099011913835569335),(500,517946396499173398),(501,66525755678752),(502,549504033107746847),(503,481935743771074586),(504,1094493470600011923),(505,4058639521273291726862),(507,136347495440417),(508,58035191651540438180429887),(514,5071065444290491403667022270554126),(515,174245343444511726067505434725850502397983),(516,16242262243),(517,30238650343438),(519,1053968764628787306),(520,16242229475),(521,80273610948638),(522,1035908187906162790),(532,74962366776000577105117318),(533,8670969628123868012686),(534,174244845044907582999968627454990570995759),(535,8892326058356624605360),(544,62129655570505),(546,68916963004759875333070995),(547,563012083009781840),(548,56220363837385566910365728),(549,126452226637917),(550,2271889873848535090615370251567138),(551,1085495067438227601),(552,297140974714950986839901093940),(554,132506655146185),(555,1121529913650503881),(556,616566985978854322080776290498),(557,9003105606939492958390),(558,569491108199053144606678663230),(559,136355549880520),(562,563012083009732682),(566,1053944575707963435),(567,138004951490731),(570,129758144528607),(577,122060086124691),(578,1058442681200550027),(580,15906717917),(581,1126031864010391722),(593,100067236438159),(595,21270122678718304364390731042414592032),(596,914281307998478367),(601,75566756115028022696427697),(604,16175112368),(609,38690127778218153685532731),(610,5030513005691547559612610664464446),(611,7785075503138941591602),(612,7785075503138874343474),(623,8228072085981321756719),(629,56220806644783689098453024),(630,115462613680263),(632,136355079839911),(633,16645005524),(642,837749804301860987),(643,37783396511001936975593504),(645,864771402066083873),(646,316950433490470847659435851833),(649,545000433883217976),(650,4722911475606074622008),(656,9187523499831867146419),(659,106114751537264),(662,38690127778214304790593583),(665,15704481907),(675,1179664),(676,38219016990622272935496829325522886682),(677,3948013091778883608607),(679,37783396492999086425464920),(687,122059884773465),(689,833228057832972320),(691,596758433233301061579059953696),(692,8191178607732460666904),(693,74962256293700018493194334),(701,6752206471942328336408),(703,35738154893343),(704,5755807521800093687822),(707,14351864145614343323654),(708,563016481592762393),(709,14315123789751604543522),(710,14942159955973048975366),(711,15089733908562725388294),(712,15089887040847405711394),(713,4058576456033222402062),(714,8929174493463661822102),(715,62128581632032),(716,136904768495769),(717,3187015),(718,12886392895),(719,10884029392041627942946),(720,3350823),(721,864793391291850816),(722,124806851911818),(723,3350827),(724,74960263829144179694632984),(726,8191178609932020826246),(727,599221014316311952092407210075),(728,34458075586179676921987090),(729,9150409303963470880888),(730,14942313105852063088706),(731,1080944184179867760),(732,15052993570294320398402),(733,111608819572762),(734,5030587283302830502049231344992288),(735,1089984367642452046),(737,8523269561548874842287),(738,1116972981198831736),(739,1053922586415644778),(740,133056209272951),(744,14497112087),(745,1058448728514674830),(746,16643973175),(747,1026942225639629000),(748,8854729922345672572976),(749,544971292731129894),(750,409863304178294798),(754,100063545024542),(755,62127709175822),(756,1080969473349263407),(760,1941675),(761,414381198463688735),(764,126456051982451),(769,15571148995),(774,684627416971264024),(775,1116992773347090489),(778,1121529363693240532),(789,355818457503318033),(793,68725584363552),(794,9150422813659686715424),(795,579425458040229275311692038206),(797,1053968767111782428),(798,128658296397914),(799,1117024661198004336),(800,106115288473719),(801,22655840266527977293850593817789521435081180930080),(802,1099011914909311159),(804,4612217503662664564767),(805,15302262959),(817,136351656632410),(820,1425454),(821,1117021362931589240),(822,1490998),(824,837749804301860922),(826,864771402066083904),(827,131948912058401),(829,927821796849270862),(831,80273610948698),(832,64080595611984007657504902),(834,38690127764705705535979582),(835,837771247530205330),(837,1867955),(838,15704481851),(839,4722897966455654572094),(841,36876185524866912287866959),(843,124),(844,127008090218643),(845,15302328503),(846,12886327359),(851,131956831797359),(852,131957100232815),(853,1080959577744744497),(857,10470162465),(861,102266796204086),(870,8966153548354129387654),(879,329425236424212406419466209365224290213976),(893,1053968769527701568),(898,680086977596620831),(902,8634103169819275124910),(903,1085489020191482032),(913,1089997567486255182),(921,1080943078694838302),(930,869298093987930257),(931,131956832059503),(938,1035941171442835558),(942,1089999768120082543),(945,129),(951,109408990912586),(952,594280739692245459327892832318),(953,1026942225639678146),(954,37783285758479351864082463),(955,4722659247634904252433),(956,1117019161626460249),(957,1116994970222862358),(958,581900129672843494267743715462),(959,8670969627573977489550),(960,8670969627573977735313),(961,8670969627573507727499),(962,1094503917571219657),(963,105565331505215),(964,48383880863775),(965,1035930175721955355),(966,316949224121807777519725142071),(967,3468280637427441385486),(968,1080990364070625361),(969,38690127764709004070862910),(970,113262583201825),(971,75566497644411818020651146),(972,100617260548153),(973,118761216139399),(974,1040456872140914830),(975,68916963049800271264268430),(976,8412670175645416308881),(977,828762948495417479),(978,8523422702080093708430),(979,508942495779250208),(980,8855139778499468304443),(981,105565599940671),(982,1572928),(983,8412715208892306628743),(984,12483256427),(985,131957100691567),(986,1121529364297220297),(987,302090619030650835145106874395),(988,136354878374007),(989,95),(990,33249407921889691860066318),(991,126457662636143),(992,8965991420966902775942),(993,131957033582792),(994,562985691509030944),(995,34156212980577554080808998),(996,136355684073591),(997,614087779472364897476727758907),(998,28412044404924499361996814),(999,409860003831472150),(1000,38690238206454625577926688),(1001,562985691509096479),(1002,1044962122311065775),(1003,136904768422041),(1004,16242262139),(1005,4722659249834732945440),(1006,102262903144462),(1007,1966209),(1008,707150362641645626),(1009,80273610948732),(1010,8855491099955487432747),(1011,127007553347786),(1012,4722884457306845331515),(1013,1117005969500332110),(1014,819735405792378934),(1015,1040432131183337622),(1016,136905573728409),(1017,563016481593065532),(1018,14315123807345938333762),(1019,136347428249630),(1020,136351656632350),(1021,131955220668446),(1022,1080977173152391232),(1023,137455262802098),(1024,999912929817378960),(1025,137455262802130),(1026,14899765398),(1027,1126036262593773746),(1028,1117025761380720704),(1029,1116998272918937664),(1030,1094504467595583658),(1031,16241868923),(1032,999913480378720398),(1033,12483518599),(1034,131957099716638),(1035,67103057766500568564629638),(1036,15704998011),(1037,1040432130981970062),(1038,126457662529566),(1039,85766269542459),(1040,5905842206),(1041,1053928081825734717),(1042,927847088032440384),(1043,1040432681274704047),(1044,4058499894839288782862),(1045,999917878827466899),(1046,68725584248858),(1047,136355751166175),(1048,16644964481),(1049,16711983288),(1050,927843781712404495),(1051,8633652752126942363710),(1052,72543740508641409404895374),(1053,72544220182542367950495883),(1054,131955691233424),(1055,72846451619431626734690443),(1056,8523395675534191108231),(1057,1094506666081501295),(1058,517946946456313882),(1059,1035927975893524519),(1060,4722911483303528169497),(1061,38690238463189494776291420),(1062,136351656673399),(1063,1085496168627699916),(1064,1116994974384054330),(1065,33249407921889691792883726),(1066,15369437304),(1067,136347294523422),(1068,481918149437243418),(1069,563012083009683516),(1070,8191291231259122057351),(1071,53199193063047703353057306),(1072,5050916748227135973852963190308896),(1073,136905439699145),(1074,579418202788184108956966699055),(1075,8892357580805304344770),(1076,9150675063626660593871),(1077,38689795687284129957158959),(1078,517946396499173414),(1079,864757652734271518),(1080,90),(1081,4353683833214512390169),(1082,4464643520833666670617),(1083,128656685785135),(1084,1245217),(1085,127007486197902),(1086,7084252354570109820987),(1087,579425456084815850654197620795),(1089,138003206168711),(1090,508966136822898735),(1091,563014831990071358),(1092,7084387452663326171179),(1093,1026942225236975816),(1094,1094477526070542490),(1095,563012081935450129),(1096,75264635363109006095352008),(1097,1062978719843958971),(1098,126456722931745),(1099,1094477526070509718),(1100,38690090848701209247350832),(1101,999913480378474635),(1102,9039481125597648486460),(1103,846779545961029779),(1104,1572993),(1105,1126033512673812693),(1106,1117026313418793143),(1107,1094498968359362743),(1108,37783433278374451018612767),(1109,297137347494716228791800496162),(1110,4612235522460495888446),(1111,1867947),(1112,127007620407462),(1113,4464404833902378024992),(1114,1572927),(1115,1121528813870252208),(1116,37782879889577884168896591),(1117,869298094524833945),(1118,38690127764705704931876926),(1119,1117005967486820430),(1120,8892384613399460028624),(1121,2914864804417272758289),(1122,355810211233259542),(1123,8892384612848361922736),(1124,16309272763),(1125,562999987106488352),(1126,463901001410535438),(1127,999913480378343563),(1128,38690127778218153685532734),(1129,355820107844632593),(1130,128100688822351),(1131,9224489063168194805970),(1132,510087516549346494384437674031),(1133,4058707078016749789201),(1134,28412671625748202878320657),(1135,37783396511001936975585312),(1136,3468280645673778593809),(1137,117112015798416),(1138,4722929484506220658720),(1139,38690238463189494776291419),(1140,8929224013265870381191),(1141,4612217505313207337019),(1142,16309379294),(1143,562985691509096473),(1144,1044962122311057582),(1145,576529477887787088),(1146,38690238445171796456726590),(1147,999913480378728583),(1148,8191286724913869807751),(1149,69521425955102886645530818),(1150,9039481125597648617564),(1151,102264246067216),(1152,126456320450662),(1153,549489738181656650),(1154,4722875441310759321679),(1155,950360688727310483),(1156,1040455772629557383),(1157,74962256293719262832951494),(1158,1121530463808970968),(1159,563017029738184778),(1160,5719040153687721467986),(1161,927820694115704847),(1162,1080990366889271354),(1163,74961592125354319019557047),(1164,8634076139976448901318),(1165,6825871803763126566944),(1166,1116994972370542650),(1167,4722789871818058752025),(1168,508950193568473105),(1169,74962366969657562588463243),(1170,977351494192562208),(1171,73450951463264434129584322),(1172,127008090243279),(1173,544971293200973849),(1174,9663946783),(1175,35737819283481),(1176,8633913958155342544954),(1177,1121530462130938039),(1178,576529477887787040),(1179,279240771163602966),(1180,544987237864570912),(1181,549489738181656602),(1182,123617277192009961460531234),(1183,9187573055923462799573),(1184,4612167953620597465117),(1185,1126033504149856307),(1186,9224466514930870706330),(1187,8117414157133615824923),(1188,38690127778218153081290807),(1189,614091407983714103151324545086),(1190,75264524655623515829674192),(1191,100615380738099),(1192,136349643407449),(1193,596749969572003696644192960572),(1194,38689980177243965640892478),(1195,4612231017210325770269),(1196,549504033309188158),(1197,7158129430352400441490),(1198,38690090857708407898202174),(1199,4501419935184131153951),(1200,1080992567254687822),(1201,122060287426643),(1202,616559428347356915480281186364),(1203,16174817326),(1204,128658296504431),(1205,63775338472162517446254671),(1206,7785075489943191248970),(1207,549710663938396974964391100487),(1208,1089993170111594694),(1209,9150679559528766914738),(1210,1040453574210281607),(1211,132506990485680),(1212,1040453574210011271),(1213,56221876731643029735268410),(1214,62264992948959066305789984),(1215,619026846056123071536842547375),(1216,1818747),(1217,16711614647),(1218,1117024664487215270),(1219,62128313196576),(1220,6825871803763126665248),(1221,75566792792319196128297106),(1222,9224218816400803995787),(1223,127008962789574),(1224,15772401851),(1225,1089998118316605641),(1226,594281948618065073955322576956),(1227,1094477526137757862),(1228,33249408066022474269712398),(1229,1117024664486863023),(1230,8929061901822569136274),(1231,9224457533572756660429),(1232,1121521666105114818),(1233,563012083009781839),(1234,1080990362393010288),(1235,1121523865061171353),(1236,842273746773524627),(1237,6863008500583537827867),(1238,27505977261052074471448593),(1239,5030587283302830502049231344984096),(1240,4611978784841914384401),(1241,37783396511001387219771424),(1242,680077630741143578),(1243,8966153550553824026798),(1244,38690127728674708889518135),(1245,127558852821199),(1246,1040453574210478230),(1247,7600409871577010921494),(1249,4612230989720588820512),(1251,1121502422705299616),(1252,8855486620552499159242),(1253,1094496769738727571),(1254,1121528813870244045),(1255,8670969628123868012742),(1256,1121528813870399654),(1257,62266542322313028094386198),(1258,1044962121035997319),(1259,133055471313042),(1260,127007485812883),(1261,9187577545775973195927),(1262,74962256293719262833090758),(1263,619043469044415206315850285190),(1264,75869061298355680436478105),(1265,1117019163908300858),(1266,136355549880537),(1267,614091710584585833374241325254),(1268,116009685147786),(1269,999917878424813703),(1270,1053955574717079606),(1271,8634116660276856488111),(1272,1117006520397512823),(1273,6309281903255759478798),(1274,56523001183717487136145440),(1275,9224430485583491883162),(1276,563016479981961241),(1277,579423041480217957366827696266),(1278,1026934524561440903),(1279,3947895998188370518033),(1280,38689795484596856615723040),(1281,4722659249284574347289),(1282,72844901651521690095435870),(1283,136354341609655),(1284,122407096840658888262115334),(1285,4612194960923368357905),(1286,563012081935835168),(1287,100067437764751),(1288,927841586246377526),(1289,1126033512673779925),(1290,792729752825897095),(1291,1085463728873414798),(1292,8634112134683976319087),(1294,1094503917571219669),(1295,56221765636780341953028118),(1296,8191286724913870004363),(1297,8486322025257252274310),(1298,2048207),(1299,896312544523829383),(1300,70729798237268071574225031),(1301,1085463728604979342),(1302,70730351734181270345859210),(1303,1121522764005957806),(1304,1053968769125048378),(1306,102262903136283),(1307,114363102011527),(1308,6161707950666083065870),(1309,8191327255111224582282),(1310,9150679563927685652663),(1311,873796744135131270),(1312,75566829861463123251609746),(1313,8486502188486216564870),(1314,562985691509030941),(1315,1040432681274695830),(1316,7158124910807975280774),(1317,117111881121927),(1318,619038935351226217324982182063),(1319,127008761307302),(1320,8523413689381267292294),(1321,599232499111764944048062873734),(1322,15369625702),(1323,1117024664419237999),(1324,127558852665510),(1325,8892272009662464139438),(1326,73450730043775005798588550),(1327,7158165463545855164550),(1328,1130528314731618442),(1329,9224466533074557616306),(1330,563012083009675324),(1331,927847080649941007),(1332,113259361722383),(1333,113255603879968),(1334,28412671625756449282711574),(1335,105559022370848),(1336,12886081569),(1337,133056612253882),(1338,131950053392449),(1339,4612181471017354903607),(1340,4612194985665668907088),(1341,1982578),(1342,30),(1343,1523770),(1344,133603012305043),(1346,516151),(1347,1491007),(1348,4722789871817454780433),(1349,563008783400951834),(1350,127008760971335),(1351,14832795857),(1352,131955220938833),(1353,619042563862854650021746393222),(1354,1116971880411979792),(1355,1116978479696125980),(1356,136349643128921),(1357,100617260753031),(1358,100067235807295),(1359,16711614643),(1360,1278045),(1361,702631916922929184),(1365,9224430507025579335855),(1366,105565330817087),(1367,37783396492999086156800060),(1369,1062978720112394410),(1371,563013731203162171),(1372,932325396946477086),(1374,1121528814205984944),(1375,38690090857708407696777278),(1376,62264992867876677941059626),(1377,614073270333257064481047429150),(1378,1085495615515713566),(1379,131957033476281),(1380,761886),(1381,12483256350),(1382,2031745),(1383,1121502422369714342),(1386,134704335896755),(1387,70428415494743934446977218),(1389,516155),(1390,101167352037529),(1391,73146875099735434166681735),(1392,1121502422637977753),(1393,563012083009585200),(1394,1080977172481056822),(1395,12886425663),(1396,508963937866612783),(1397,927841582420713487),(1399,8855473063568490938479),(1400,106115288473654),(1401,4612235521359776063548),(1402,576529477887721504),(1403,4058576456583313965070),(1405,128106460790951),(1406,113259362353233),(1407,1053944579198673062),(1408,9261323982526869790862),(1409,4612230989720588869657),(1411,137454725931214),(1413,75264635363083714307678358),(1416,932341339932188702),(1417,125357346119822),(1418,15302254734),(1419,1884262),(1421,2031736),(1422,544999330814558233),(1423,16174817455),(1425,1523775),(1426,1425471),(1427,16174817343),(1428,101167352135833),(1429,4612231017210325729309),(1430,1094478076094898346),(1433,16644980853),(1434,227),(1435,9150666051479267631279),(1437,15302189190),(1438,16443654355),(1441,1012654900665982928595003260938),(1442,15772278971),(1445,1080914493405659166),(1446,125356675096726),(1448,1126025263718940826),(1449,101167352135827),(1450,85222285762590),(1451,1062978719843836074),(1452,1053969871388590215),(1453,102816686727315),(1454,100615447625752),(1456,1040432681274720431),(1457,114363102478478),(1460,9187577545776577298584),(1461,1245208),(1462,1917034),(1464,14966014030),(1465,1687630),(1466,549472143847800858),(1467,128658296397871),(1468,85765866643483),(1471,4058499894839288782865),(1473,102266795712559),(1474,3948017612972643278879),(1479,4501550554418611208254),(1480,6862891406993494630427),(1481,44130884320813096521424910),(1482,4058549434985549742094),(1484,33249260316405857410867214),(1486,3947868970543292342289),(1487,576527830432464958),(1488,122406174417886809864421391),(1489,4612194984015327404091),(1490,16645005529),(1491,873792346222944394),(1494,2914864812663677116438),(1496,532543),(1497,516143),(1498,16711983320),(1499,869298093920878737),(1501,3468402267055859392538),(1502,4464648029931456340016),(1504,644064778452729887),(1506,562985691509030929),(1507,15053106169082238533698),(1508,837770698042949747),(1509,932341891634380939),(1510,932345739992227975),(1512,797205857883873312),(1514,562985691509096480),(1515,4722915986902753198139),(1516,4501415414540529975327),(1517,4612230989720387510304),(1518,116010960470195),(1520,292768064666468384),(1521,4722897968105123438651),(1522,4612194960923368480800),(1524,563016481593057340),(1525,4685689757393031021134186086137887),(1528,3357663238224448061471),(1530,38690127764707354199203895),(1533,16643981405),(1534,1826894),(1535,136347495628832),(1539,7600761188634916823101),(1540,9039467613147485446204),(1543,1982587),(1544,510089331044808486663254966294),(1545,932341341542989959),(1546,131948845293658),(1547,131955220668523),(1551,126457662529583),(1552,1002758937318736161087940681743),(1553,8228243255208392794269),(1554,4501537037570334531615),(1560,137454323122290),(1562,995414823251197984),(1564,131955220668463),(1566,37782990610574171370348575),(1567,70726883345413465476415518),(1569,9664438288),(1573,1126025263719006362),(1574,137454255825050),(1575,4888637649549207267827521633632286),(1576,69521204567150204940370054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577777,get4 s2577777 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577777 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9c2df8ab70dcd 0x1f2409c86de8b7f 0x21fe43f86fa8dbf 0x120c22288670855) (w 0x1f741a980590c4e 0x1d3c3a6808b0942 0x2b24045c7130d2a 0x1d6437c849b0b7e)) (q (w 0x281c43f83fd07aa 0x33e36f8139019e 0x33c37a88cb0ed5 0x32406582850272) (w 0x2bca067c1390c86 0xd4e1ea84e904d2 0x10ae09c87ad0d2e 0x10ac37a87d10ed5))) (q (q (w 0x29fc56d82190272 0x33c2af80a116a6 0xa1409c80c90186 0x239437c40cf8c86) (w 0x28e05180c88857 0x33e09c8643019e 0x111656d852d0e59 0x1c5a22ecadb08b9)) (q (w 0x14b631e849b107e 0x111636984450cd1 0x1cb433f852d08b9 0x2d3222ec0cb0822) (w 0x2b6c39588b30432 0x1b4c39b82690186 0x4e4222845d0dd2 0x14b614280cf0da6)))) (q (q (q (w 0x1cb426188ed0c79 0xa14067852d0da6 0x1bec2b640cf9302 0x1b6424d86d0850b) (w 0x28605089068a5b 0x1d622dfc9230851 0x278c27b86ef11be 0x1b7e3aa87508c87)) (q (w 0x2a8a37ac867066d 0x27d4067475581ce 0x1f443aa80c88fa3 0x184a3aac0cf0272) (w 0x25443118a9712ae 0x3a41ce80c10c32 0xebc1d280cf0272 0x15ec1ce46238eaa))) (q (q (w 0xebc1d280cf0c46 0x2ec41fc46238eaa 0x25a44ab863a87f3 0xa142b6863d0eba) (w 0xb3c074868b07f2 0x188c04f83730ad2 0x33c09c8755075e 0x1b4a142c7d90f92)) (q (w 0x4da14acadb052a 0xa1453941378b52 0xfe62d7867e850b 0x11122b4c9910509) (w 0xa5440787c906de 0x1f821b7c1390ad2 0x20fc076897d08ba 0x15a4407836f00da))))) (q (q (q (q (w 0xa1406580490016 0x1de2076c0cf0822 0x294c4a580c1093a 0x2b9c005880f0cd2) (w 0xdbe09c856901da 0xebc1b7883f026d 0xa14208800b01da 0x22ca076c5690196)) (q (w 0x1cdc36982690f32 0x22c33341378dd2 0x10ac46587590dc6 0xc9c00982850196) (w 0xfe404f80971486 0x33c09c856901da 0xfe404e8097026e 0x15a40678139052a))) (q (q (w 0x27c064408b81da 0x22c1d7857b0abe 0x22e067813901da 0x1b7c24a849b0e3d) (w 0x197424a865e812f 0x2ac452808a81db 0x1eac40c8636826f 0x1522142c139026e)) (q (w 0x278c27b87510f96 0x19a406780d3050a 0xa1609b8819088a 0x13dc32181450e59) (w 0x28c43e286fa828b 0x6dc57386970ada 0x32402180490362 0xa140a28819019e)))) (q (q (q (w 0x272a064c139026e 0x32404e809f12e6 0x23b4055808b019e 0x4b42ef408b8116) (w 0xfbc32a409d825e 0x47c3d6409f8cbe 0x228c1f040c994fa 0x22c09c80c8819f)) (q (w 0x196c08f86ec8117 0x17142d9894a826f 0x127409c86f70506 0xa1604587570d5a) (w 0x26ba14ac01f17ad 0xdbe39a8665023e 0xdba1fcc2690791 0x4e437b85b30b7e))) (q (q (w 0xa16142808b0b8a 0xdbe41f86850ebd 0x1db41b787750e49 0x2ec43ab85b30e6a) (w 0x171409c86f70cca 0x1f2420880cb050a 0x47c2de40cb8116 0x14c439a83d50cca)) (q (w 0x4e437b86e10eda 0x32e06588c90116 0x1bdc5d889550e69 0x1d5c356849d0272) (w 0x1b3404587690f92 0x1df407242858196 0x253c12340e58016 0x1db4134836f8536)))))) (q (q (q (q (q (w 0x30c07286e101c6 0x199408f8bb10eae 0xa1406581390dee 0x1cd43b485350822) (w 0x2c09c80a30116 0x8a43bb40a38196 0x3960b08a288197 0x13b2142c8af0369)) (q (w 0x10ae0028a4b06e6 0x17da222c00511d1 0x2b1c109445d8eee 0x84e52784db0872) (w 0xcf2298c05915ed 0xdc42724549808e 0xadc19b456983d2 0xad41cd457b856a))) (q (q (w 0x108425b45a98572 0x122425d45af883e 0xbd617a82e68b67 0x293a2dec98f13b9) (w 0xb7c34c8a3b029a 0x177e05983e88b7f 0x1d0a311c47f11f9 0x53454946378f4e)) (q (w 0x190e307829e8c77 0x138a342cc090a3d 0x1a66277836d03da 0x138a11ac2351065) (w 0xb42356c37b070a 0x2dd2366c7430e16 0x4c52046df82f6 0x1b023aac2bb0572)))) (q (q (q (w 0x1eec4a4475d89f2 0x1c9c1f787368eeb 0x12443ad47778ec2 0xbcc3974779982e) (w 0x1df657d8a3a85e7 0x9e01380230741 0xb72342c5290d09 0x2e1439b42dd8f76)) (q (w 0x1e6633387610e4e 0xe8426c84f1042d 0x19fa278c56f073a 0x104c2e3867b170a) (w 0x220c10b47ab818a 0x1eac1ce85ad09b2 0x13662b789cb0a7e 0x1eae2b985750ec9))) (q (q (w 0x195c32a832d0cbd 0x44c2f047cb8a7e 0x264356411b8236 0x150428f84310d32) (w 0x15bc1bd839d0736 0x178646186068863 0x195234cca0b0ca1 0x1a3a3e8c657187e)) (q (w 0x13dc38e47dd89f2 0xd9c4af483f8e4a 0xc8c5e884ba90ff 0xdec1f0831f1103) (w 0x1c94342827f15ae 0x1b9c30b82691256 0x1eec56d856f079e 0x1bdc4fc86128d0b))))) (q (q (q (q (w 0x1d7c581861e9107 0x1a4a465cadb0de2 0x1f1437846938f76 0x238c54748df8d26) (w 0x1eec29483c691c7 0x23a627f868e91cb 0x2392483c1d30b65 0x25bc19648e58606)) (q (w 0x1eec18185290ade 0x9a40f7857e9247 0x25c4dc871c83df 0x14a435b81ef129a) (w 0x7be3dd85af15b6 0x3044f0823109e1 0x7bc37344f18ade 0x29f20f7c8a10caa))) (q (q (w 0x17fa495c3030be6 0x2b6c495865f135a 0x198c45e872e9257 0x2b6c294892b117b) (w 0x1f14374492b8f76 0x12ec0db88df1293 0xd9c1bd83e10646 0x7bc495894d15ae)) (q (w 0x2304294856f079e 0x29c445088e30b5e 0x1994581860a91bf 0x1942495cadb0ca2) (w 0x3426c494b8f8a 0x16bc1e788df09b3 0x17d246fc53f11c6 0x253e32a871f173a)))) (q (q (q (w 0x6dc5b6817b1729 0x73c3348a6910ee 0x25564968a7c92a3 0x237c24489510975) (w 0x236a46fc53f11c6 0x181c4abc4970606 0x199c3b087270e6e 0x237e3dd853f11be)) (q (w 0x1b40e8877d035d 0x2dd420381790cd2 0x1bc43af826909f2 0x15bc0718b850d82) (w 0x1eec4508adb0a52 0x1ba410f87d280db 0x29f403686b90e6a 0x2394438406d8a7e))) (q (q (w 0x253456b836716da 0x16bc46081ef00da 0x237c29f856f079e 0x26fc3e788bc80db) (w 0xb4c05684310f96 0xe141cd839d11f6 0xc7c1b083e106f6 0x14a42b7806d0682)) (q (w 0x228446f8adb0a7e 0x47c378406d8f76 0x101e08f86e883df 0x14fc53e81ef170a) (w 0x1b603683cf0f2a 0x1cd43748b030c31 0x16bc1e784d88863 0x2b6c21844d980da))))))) (q (q (q (q (q (q (w 0x2e143ca86848863 0x2434465892b0862 0xe141ce88fb0182 0xc7c1b083e106f6) (w 0x15bc1e7806d09b2 0x1a02036c8df0a7e 0x25dc345831f0d5a 0x440038b35001a)) (q (w 0x74c25c8489120e 0x1b43cc43618a7e 0x14fc1e788df06c2 0x1b9c134899480db) (w 0xd1c49144319142 0x1a065c2866089b3 0x1942342c923068e 0x101c32b46ad8be6))) (q (q (w 0x1df60f7865e880f 0x2dcc5b6868510e1 0x1b6036853f079e 0xff2342c3491245) (w 0xf1c06e85b10752 0x1b5429484c107de 0x248c1a283430606 0x1b4436d864f023e)) (q (w 0xf3c37185770da6 0x150403686110a7e 0x1b42a086cb0f76 0x1b644a686e08b63) (w 0x1f2e36b84ff09f2 0x1f2c35784f10b61 0x248c1a088c10d1e 0x1b4c36b83cf15ce)))) (q (q (q (w 0x15dc29f86db0da2 0x13c62a0806d0dc6 0x13c41b086850bd9 0x1b6c36886d3079e) (w 0x13c62a0806d0a7e 0x1b6c27884d90db9 0xf3c03686d30da2 0x1942036c5410a7e)) (q (w 0x43e3188613021e 0xba226cc1170c11 0x1eec47544f195b6 0x18263dd83fc8b63) (w 0x1a16374826905e5 0xe9445080c90c11 0x1c9a3e5c06d079e 0x47c13744318862))) (q (q (w 0x1df418186ad04d2 0x1d7a137c6850c12 0x1eec09c86ad8eba 0xd844a8842e8ebb) (w 0xe041f0831f0a7e 0x1cc21b0c7cb00da 0x1edc1f7477d8d02 0x4d404347b78606)) (q (w 0x1eec61a4087839a 0x1eec482877c917b 0x187c1dd875c9197 0x197c3ad811912b2) (w 0x15bc1e788bd1196 0x2dcc56d83a50a52 0x14fc3e583610fbe 0x47c2cb436180da))))) (q (q (q (q (w 0x74c46d85ec917b 0xc0c36b8773085e 0x14fc36d84970da6 0x1b436887cb0c9e) (w 0x232e3dd83610a82 0x17c33480870bd9 0xc942f38059106a 0x232c36e83e307c2)) (q (w 0x1dcc18187cb0c9e 0x1b5c36986d10db6 0x14fc036838106c2 0xb0c160406d8a82) (w 0x23d2036c06d010f 0x234a160c7bb15b6 0x1cbc37485f702f6 0x1eec2bc84f086c3))) (q (q (w 0x234c07185e289e3 0x1eec0bd83031776 0x1f2c14586508f97 0x1bc44d885fe8f97) (w 0xd861b08a690f96 0x15c23e5c0b30f9d 0xb1c1f048cb80da 0x250c1e348d3858a)) (q (w 0xc0c0bd824508d2 0x1eec54443c78f76 0x1c9c474875888d3 0x2396426868e91bf) (w 0x253a475c3cf10fd 0xd8437385f5037e 0x125c378436194e2 0x125c38b48f58dce)))) (q (q (q (w 0x141c39249078e5e 0x1bdc4058b8e9247 0xfe4278492b8f76 0x13c656d8a7d1256) (w 0x19443778c3d0d61 0x25245388adb0f8a 0xf8419184bb036e 0x13c44a680ab1146)) (q (w 0x29c42d7823b003e 0x2f4457f44f191c6 0x250e538823b02c6 0x2ac451888107c1) (w 0x19a44718a711286 0x1b427883cf06c2 0x19444d685ee86c3 0x29c456d83610dce))) (q (q (w 0x2dc454485f686c3 0xfe447a44f18f76 0x13c41b0888194fa 0x1b41e78a711196) (w 0x6dc4a943619142 0x8ec00f83cf0f8a 0x2f62278c2691142 0xe142708a7d03b6)) (q (w 0x13c418f83e106f6 0x1b4134823b003e 0x193427f87d089e3 0x14342bf47d18cba) (w 0x1f4a286c7bb07fa 0xd141bb845103ea 0x9a41ff83fd0aa2 0x228c1f083110f76)))))) (q (q (q (q (q (w 0x143439a827f0156 0x13c437f86570e2e 0x1b426083cf04d2 0x1eec450823b003e) (w 0xc465c286f083eb 0x1ba437383778ca2 0x23020fac3cf03ea 0x11463dd865b189e)) (q (w 0xc7c1f0893f1585 0x8ec00f8adb08a2 0x7a40a444518f76 0x114038c21700e2) (w 0x3040b181b3035e 0x19a2228c1d108a2 0x197c06a8451078e 0x8ec00f806d079e))) (q (q (w 0x7d43ca83611142 0x2e140f743c784d2 0x42b84451879e 0xc8c25d81d10aa3) (w 0x2ac45183e1063e 0x1b422883c701aa 0xd860fa879506c2 0xe84068802105cd)) (q (w 0xf3c1b083768043 0x7d420381f50f2a 0x7d4440890683eb 0xc8c06741f580da) (w 0x1382067c927081a 0xf841bd83850d16 0x820a1c1d10286 0x50c11880c10002)))) (q (q (q (w 0x13c408f8a7c8043 0xdde3dd8bd686c3 0x50c1e3cbf10cd1 0x2b6c46185ef0287) (w 0x1b40fa86e70dda 0x11461b0865101c6 0x1eec11d801f0985 0xa5611d82948987)) (q (w 0x8435844f18f76 0x130c37b84f109fe 0x11440868a7101aa 0x234c1b086ed0dde) (w 0x1b40fa80cf1142 0x15fc10c89648043 0x114618f870e86c3 0x9a428683610e69))) (q (q (w 0x8432b86e9080e 0x228411d801f079e 0x1b9c24d86ee8043 0x1c5c24d872c86c3) (w 0x20741b083f90e1f 0x1b40fa80cf0042 0x7d64b6839c8043 0xcc33481cf13dd)) (q (w 0x253449f8a8e86c3 0x1eec56d878c9103 0x1e341b086b68f1b 0x1e363dd823b0e4a) (w 0x1d7607183ef0eb9 0x19b2493c74b105d 0x1d7449384f906c2 0x7c1e7878d06ee))))) (q (q (q (q (w 0x235a1b0c7bb0476 0xd8405588a310fe 0x8ec00f806d079e 0x73c4a7866886c3) (w 0x1d7622881b703a6 0x17fc334806b0f79 0x2b6c0db81d3039e 0x2b6c3ae88c308a2)) (q (w 0x74c496475d81c6 0x2ac45183e108a2 0x2ac45183e10eba 0x29f41b08bb51102) (w 0xd862bb802100da 0xa8a17fc31f05fd 0x13fc58b42a38f76 0x1e36151866d0ebb))) (q (q (w 0x8411d801f06ee 0xd860368361019e 0x1ef61918b3508e5 0x228a1b0c57706c1) (w 0x114443fc3e1166a 0x24b643b8669039e 0x250e002809918a1 0x13844a182a303d9)) (q (w 0x11441f0837b070a 0x33c60f8669039e 0x234c0368557125a 0x12fc1df801c8547) (w 0xc8c18f81d3026a 0x13fc35c401d864a 0x21c21dfc56d064b 0x8ec01082a306c2)))) (q (q (q (w 0xd861e787988043 0x47c46186070286 0x1d3c56d806d0df2 0x1cdc33380e30e4e) (w 0xf3c3bb41438042 0x1dde4a181ec897f 0x12fc06784c30eb1 0x38c0368acd0eda)) (q (w 0xa8c01087370cce 0x1782151c23b0286 0x130e071872715b6 0xe1427089330eed) (w 0x47426145e186f6 0x17841f0801d0c0e 0x50c15184bf019e 0x8439b866701c6))) (q (q (w 0x8ec03683e311a6 0x50e3dd88b88043 0xa8e37b84f70ddd 0x12fe60b87790e3d) (w 0x12fc14ac7ab0529 0x7c21847778f76 0x2e1435647998476 0x142453c47f98ff2)) (q (w 0x199423f83471173 0x9bc1fc865f0cc2 0x1ddc25f87ab0f32 0x9ba3ccc3cf00da) (w 0x1bc41a3847f1172 0x1e6437386f30dee 0x12fc3d583cf0eee 0x9be01083cf0d0a)))))))) (q (q (q (q (q (q (q (w 0x1faa342c99b0cd1 0x1eec3d5883f0ad6 0x1e6623f87b68ad7 0x11fc2a685031345) (w 0x15ac00f87ab0efa 0x17cc33245038476 0x140e2b583030a06 0x13dc334899b0ea1)) (q (w 0x1fe4281875f0066 0x1eac1e787770ad6 0x140e3dd826f0042 0x13dc01986850e59) (w 0x1cc439a89590cc6 0x2b6c13785030e2e 0x843d5823b003e 0x1d1c5eb426f8f76))) (q (q (w 0x22540a245038f76 0x8ec00f850309ee 0xfe433241458f56 0x1b406781450dee) (w 0x201a0a2c26f0042 0x1d1c14a4503883a 0x84036826f019e 0x13dc49342958f76)) (q (w 0xa543dc8139162e 0x1eac0368145019e 0x5163dd826f0042 0xa522b5c06d019d) (w 0x1cd42b5872d09ee 0xb020a2c26f028a 0x1b40678021097e 0x8ec00f8adb0ee2)))) (q (q (q (w 0x1bc2137c7bb0042 0x9a437386f30f32 0xb0642d877c852b 0x1d6c37888bd0cbd) (w 0x33c14a84310582 0x8ec00f806d079e 0xa5613785610042 0xb0638e84ff0d6d)) (q (w 0x10c63a884ff0d81 0x195204cc0990d0d 0x2ca21fcc6e707f2 0x7c44e456b8462) (w 0x2242343c3cf0476 0x5143438751976a 0x1a1e01088d3052a 0xc4632883cf0621))) (q (q (w 0x62417385a5073d 0x11cc33484d11536 0x23ac47d84df08f2 0xe141f083230632) (w 0x234c11d801f00da 0x1ac418887510f76 0x9a432886ef09fe 0xa5446983f90d0e)) (q (w 0x514010806d04de 0x15d42bc86f284df 0x9be010826f052b 0x116a173c1190b2d) (w 0xc4611d8933166a 0x2db20c1c1830a99 0x60c53e80e307de 0x232c18884e70307))))) (q (q (q (q (w 0x7c03683cf019e 0x51413780210476 0x1c8444785f48623 0x257c0868b4a87f3) (w 0xfe6086813507f2 0x1f4442d8261138d 0x1b0a22dc6610cbe 0x116a268c75309fe)) (q (w 0x11cc56d83f912be 0x1d4447d8367099e 0x8ec00f818287f3 0xfe423a875109ce) (w 0x178416883230632 0xf3c18883e311a6 0x8411d801f00da 0x15dc0a2826f176a))) (q (q (w 0x26e4364402190e2 0x860108696828b 0x2192089c11309b1 0x3541fe41838fd6) (w 0xc463f5856c84df 0x1952030c0610029 0xf3c1fcc617123e 0x116e3dd8577074a)) (q (w 0x1eec2bb890509a1 0x136648f865688eb 0x137e38b83470e61 0xfe22f0c2c10ad9) (w 0x46433043f98f76 0x1eec1fe89590c42 0x1b459a88d68d0f 0x841c088cb0716)))) (q (q (q (w 0x2ac28b84dc8ea7 0x145e401894d096e 0x1d6a3b8c77d0eb5 0x1a063dd89050d02) (w 0x1eec1e784d90c31 0xc8c28b845b0d02 0x200c3b9838107c2 0xeec1e783a50716)) (q (w 0x1b401088cb0ea6 0xf3c137445b8aee 0x9ba26cc7bb074a 0xeec1d283cf1142) (w 0x9be3dd80210ea6 0x73c3348c1f1581 0x2b6c00e842f036e 0x8bc14b8210885f))) (q (q (w 0xc96192872c852f 0x15dc1fc84750d0d 0x5e4137842f052e 0x116c067847308f2) (w 0x175c19187530776 0xf8c46983e10ee6 0x232c1c583911006 0x7c56d806d079e)) (q (w 0x841c083a50476 0x10be426856c87f3 0x1b2222dc4ff0d91 0x13c427f878d052e) (w 0x130a14bc7590936 0x46414b87df003a 0x15c41c884730cce 0xeec3138361019e)))))) (q (q (q (q (q (w 0x175c191826f0ea6 0x1cdc1f188d307c2 0xe041fc874f0e4e 0xff2010c06d0042) (w 0x23c2137c7bb1532 0x291a14bc41d083e 0xe5421a43619312 0xe4620e841f1006)) (q (w 0x19821fcc7bb17c5 0x1d2a23ac655068e 0x14f44af4125824a 0x2562278c3670987) (w 0x4d45db45178cc6 0x1c6c347873e8baf 0x1d4e3d486f28d03 0x10c4160896b09b9))) (q (q (w 0x823bbc7bb0156 0x13cc3224021810e 0x182c090862889e7 0x1c9a087c10f0226) (w 0xa0c5004113980e 0x1d8446f86c88243 0x1cdc2bc86e88efb 0x11fc2ba854c8f1b)) (q (w 0x1b4423485ec8f33 0xf84166894c8f53 0x1ede46983810782 0x1fe62b8868b1845) (w 0x1b6c32789570bd9 0x238c2d787f90da2 0x1fe431a48078f76 0x201c09881d10972)))) (q (q (q (w 0x277a31ac10d079e 0x1b431a47f9931a 0x220231ac3e30042 0x1c3fc4807976a) (w 0x1b431a872b0da6 0x201c07b80fb0042 0x7542d9463587c6 0x24741fe45b391c6)) (q (w 0x6dc321483f8f76 0xdec5314643821a 0x190e321845105a2 0x190a432c7bb1585) (w 0x43414b88830d16 0x2514098869d1142 0xf3c2d98131107e 0x3ec086802100da))) (q (q (w 0x201c45088d301ee 0x117214bc63507c6 0x1ae4137821f0262 0x1b4c3748735128a) (w 0x201c31a8669052e 0x434010806d079e 0xf8c45080f701f6 0x4341e783fc81ef)) (q (w 0x1eec07b83a51142 0x3ee1d2863281ef 0x236a07bc0f70d2d 0x25ec038426f8f76) (w 0x170c0d781b3008a 0x3092022c1d102c6 0x11444d0407189f2 0x1abc03886e11102))))) (q (q (q (q (w 0x9bc2f681d1008a 0x1b2c36b81710c9e 0x1b4436d8303092e 0x1eec18840458042) (w 0x117623485e2852f 0x9bc32483030d59 0x181403885ea8b67 0xa5c22e85b30bfe)) (q (w 0x17fa038c59d1256 0x2dcc3dd84971512 0x22840b883cf00e2 0x16ce59a88a4852f) (w 0x1db44268497171d 0x167414b87270ec2 0x1eec02281710b66 0x18d62d7894c852f))) (q (q (w 0x285214bc8e3052e 0x5244ad464382ca 0x1eb2440c0e901ce 0x1a5c58d8a7d0a1a) (w 0x1fe413088a1079e 0x122455e88919102 0x5c414b81d10c86 0x11603683e3008a)) (q (w 0x29c40e881370c95 0x16cc1744045808a 0x22840b888e3129a 0x125c01086d30e56) (w 0xa5e3dd87170e5e 0x22443fc826110c1 0xa5c0e886431102 0x1b4c37484071762)))) (q (q (q (w 0x8403683cf008a 0x1163dd817107c6 0x1b8c36585790f51 0x1c42174297879e) (w 0x2cb2038c7bb1142 0x248c0df826113e6 0x422217ca690bea 0x141c30241098f76)) (q (w 0x25142028261037e 0x10bc22e810901a6 0x10be0f38a6910ee 0x117637384690bdd) (w 0x10bc39384690c0d 0x21dc0388b9f08ba 0x18d4450869d0cd2 0x1b41e7829711c6))) (q (q (w 0x1c602281710042 0x1b41e78551107d 0x1b2c3718579008a 0x1dcc40342978042) (w 0x1b5c14b842f929a 0x1f043cb42978042 0x1a740c1866888bb 0x5c443241838f76)) (q (w 0x146028818e88d3 0x974028855101f9 0x34c286826103d6 0x19a403581710212) (w 0x1eec0fa4051879e 0x1894000892503eb 0x1b1c536840b015a 0x2e7c356830300a2))))))) (q (q (q (q (q (q (w 0x21dc0c1846900d6 0x3dc038869d0cd2 0x11414b88a100da 0x1eec1e7817107c6) (w 0x2b41d281f480a3 0x3044000830307fa 0x14437388830de2 0x1a744508171079e)) (q (w 0x1d82028c7bb008a 0x2284028872711ca 0x225a028c0450d3a 0x522038c167018a) (w 0x2cb44a2804901ce 0x12407c8c4a8093 0x3de0f3850300e2 0xa5c1f1806d00a2))) (q (q (w 0xf8418f87b680a3 0x60e40383810776 0xa0c174405180a2 0x143432b42978f76) (w 0xa5c038804904c2 0x1cbc24b86d30e6a 0x1ba43c6842f0d46 0x14439587170e6e)) (q (w 0xf8c010806d079e 0x193a028c04502e2 0x2b0a14bc6cb023e 0x21dc26287bb023e) (w 0x5c445087870cd2 0x3dc3dd804500a2 0xf8c028806d052e 0xbfa022c1830042)))) (q (q (q (w 0x228c46983e1059a 0x14602280ab00da 0x44006807d1491 0xb3422881d1000e) (w 0x11405588a307c2 0x8453f40f780da 0x228404b85e085d3 0x25c41b42ff8f76)) (q (w 0x249447d43fd8f76 0x10c4181890306ce 0xbfc1fe840b8f76 0xbfe34e88a102e2) (w 0x1b9c35b892f0c2d 0xff645083fc885f 0x424069868b0809 0x10bc1fe8ac500d6))) (q (q (w 0x1ac21fec1b7012e 0xff453386ef119a 0x425d88c1036e 0xb3446983cf05fe) (w 0xba41f08323063e 0x1b402280ab1146 0xbfe07b869d0cd2 0x47c0f788e90d61)) (q (w 0x1e5434e88950fa2 0x11445080f705fe 0x26dc28c88c083df 0xb3418f81ef0c8a) (w 0x14407b82e907c2 0x1b402280ab1146 0x24fc417404590e2 0xf8445183810156))))) (q (q (q (q (w 0x15c40e784b908a2 0x13e4443405180da 0x19a401986af1706 0x1b6c24b804500a2) (w 0x8437185730da2 0x3de01086e10f76 0x15c40f7c391105d 0x1ee45668a0485ff)) (q (w 0x3dc17f8097147a 0x1eec022817100da 0xf8400e88d881ef 0x1b6c33484970606) (w 0x185a1fec7bb0da2 0x1eec32a86b70f9a 0x10142058b9e880b 0x10160958a69012e))) (q (q (w 0x2662205c5770e4d 0x102c2bb876115fa 0x2c9c3348a69080a 0x2b8404b8171079e) (w 0xff41f0801d11a6 0x1440c180ab1146 0xf8c07b806d0042 0x1c3200ec7bb008a)) (q (w 0x28bc00e4405859a 0xff413b83e1080a 0x3dc0c180ab1146 0xf8c010806d00a2) (w 0x11441f0401d808a 0x244c4664051839e 0xc8c25d81b703a6 0x28f435c83e1063e)))) (q (q (q (w 0x1cb445180510d46 0x1b4c03682ff0156 0x3de0228021003a 0x15dc0198a9d077d) (w 0x1cb445180510d46 0x125c07b81830156 0x7438b87370e5e 0x1eec0b8806d008a)) (q (w 0x11625f8310803b 0x2e7a028c45f16b1 0x225a07bc5970c7e 0xd1c3ad4183872e) (w 0xbfe03682fe8623 0xacc2e581c515c5 0x216c1a3827108ca 0x1b8c36586dd0606))) (q (q (w 0x19bc36886db0daa 0x59421d41c5884a 0x52412c431f85ca 0x1fe41dfc7c101ce) (w 0x3e462643fd931a 0xf84166831f07fa 0xf3c0e28b351146 0xf8c00e80210982)) (q (w 0xc0c18841c580da 0xc463dd83330662 0xcce3ad82e70c3d 0x10163dd83cf1221) (w 0x27e1f78333013d 0x1b7433481c104f5 0x1b4436d86e30d96 0x3a4073867a84f7)))))) (q (q (q (q (q (w 0xfbe03880488667 0x2da21dfc0e9077d 0xefc1af440b89a6 0x96a1afc27b059a) (w 0xd9c05f84050816 0x9ec1af802b12f2 0xffa1afc27b07de 0x3422e43ef8f76)) (q (w 0xb341af80f9000e 0xefc22e435f84f6 0x101620287968817 0xa41cf836709a6) (w 0xb94038843b16d2 0x3e4205407184f6 0x4006807108ba 0x1c613d82cd06be))) (q (q (w 0x1c41dd88a109b1 0x71459a88a307c2 0xf8c010806d05fe 0x10e2038c01d02e2) (w 0xff4172816511aa 0x71413082f2838b 0x716398872f08fe 0x11fc0e288850d45)) (q (w 0x1b4c374872f0e62 0xf3c03887170e6e 0x741f1802100da 0x1abc5c187dc80e3) (w 0x1b4436d86e10cd2 0x190434041c59062 0xefc22e8237001a 0x8de13b82a7150e)))) (q (q (q (w 0x169c338803702fd 0x235c18f85cb06e2 0x100c15981951146 0x11fc42d846508ce) (w 0x1b6c37186dd0606 0x12fc26083cf0da2 0x10e20bfc199084a 0xff4172816508be)) (q (w 0x7120bfc17f04ee 0x1eec41886690066 0x1eec4188044832b 0x3de08680f6808b) (w 0x3dc13b8049046d 0x20c425f83cf008a 0x65413b8049051e 0x5c400e88d302fe))) (q (q (w 0xf8c038806d0042 0xe0405f83c0808b 0x244207bc02b0746 0x3dc1b383cf02e2) (w 0x7163dd88d305ca 0x71412d84db1215 0x1b4010819504ee 0xb3446982e501ee)) (q (w 0x5fc07b837b07c2 0x7403883e311a6 0xb94036802102e2 0x63c12e4045808a) (w 0x1b40f7804481ef 0x594028831e808b 0x145a028c27707fa 0x1443518033153a))))) (q (q (q (q (w 0x1c5c369873111a6 0x840368831008a 0x1c400e817107c6 0x9bc2f640458f76) (w 0x216c130864f0bae 0x20d42f340518606 0xc0c02886690da2 0x1b4436d86e30dba)) (q (w 0xe440034051897e 0x5fe13b857107fa 0x4d454887df07dd 0x7ac01f80fd021a) (w 0x9dc1df840b04ba 0x1c6c003403f95c2 0x27c06980f681fb 0xf3c01f800301fa))) (q (q (w 0x5fc01fcae104ee 0x195a028c3cf00a2 0x27e570861905ce 0x14438b86d30e62) (w 0x1b41e78071008a 0x11600e83e30042 0x1b4436d81430dc5 0x2fd435b4051879e)) (q (w 0x1ee4543856c80e3 0x5c4010805109e6 0xd9c00e8831097e 0x2ac03688a311ae) (w 0x268a028c7bb008a 0x1cc439a872d087e 0x14438b87370e5e 0x1c2028c045003a)))) (q (q (q (w 0x29d437c40718582 0x6140a440f7852a 0x12fc03886e681fb 0x1dda038c7bb01ee) (w 0x134423f88fd02e2 0x3dc25f8171173e 0x10c434341358b3a 0x5fe27f89588287)) (q (w 0x4d43ac87670d92 0x5c41d283bb0286 0x192209ac59d01ee 0xd9c3e886930862) (w 0x167409a88fb0efa 0x1c407b88d3097e 0x74022805100da 0x134209ac3cf02e2))) (q (q (w 0x63e2ce868f1096 0x63c21886490cbd 0x1d620c7c59d097e 0x1eec2ce80f7028a) (w 0x1d44273818e828b 0x137431184d0831f 0xeec1c58143173e 0x16740a2818f074a)) (q (w 0x3dc46984bf026a 0x14403680ab00e2 0xf3c0b8801d008a 0x3e407e825e80e3) (w 0x1260f38a9b0092 0xe5c0b580030809 0x229c1b380491192 0x29fc03881e70ad2))))))))) (q (q (q (q (q (q (q (q (w 0x2ac01083e302e2 0xff2038c06d008a 0xfc07bc277000e 0x29fc1f082cd00e2) (w 0x228c00e83e30042 0x14403680450156 0x2ab40bf86b8807f 0x1c42b4804880e3)) (q (w 0x1b40b883e301ee 0x7439887170e56 0x8401f86d30e5a 0x1ba2022c0450156) (w 0x1cdc23f8717110a 0x1cc402286a3013e 0xfc38b86d30e5e 0x841e7801d00a2))) (q (q (w 0xb3c1f0401d87c6 0xe141f3403f859a 0x13fc456404586f6 0x7c29686d90d5e) (w 0x7406780210dc6 0x863dd8a8700da 0xc8c18c8b351125 0x1b400e802110fe)) (q (w 0xf8418c87bc8043 0x1b400e82e9008a 0x48c2f1401d8042 0x72010c11b0c52) (w 0x13f43b4401d810e 0x13d4363404589f2 0x1d7a022c0450d8a 0x1d82024c725092e)))) (q (q (q (w 0xffa028c727092e 0x1eec1e587bb0652 0x2a6c061814880db 0x1eec0854071842e) (w 0x27e3dd8400810f 0xfea067c7bb0795 0x1eec1e640f78f76 0x3f63dd832e81f3)) (q (w 0x1e3a085c7bb0661 0x1eec1f2411b8f76 0x4d63dd895c8247 0x1fa20a1c7bb04fd) (w 0x1eec49c41458f76 0x5fe3dd858082d7 0x23820c7c7bb1775 0x1eec46e41958f76))) (q (q (w 0x24e3dd8092838b 0xca0f5c7bb11a1 0x1eec3c940338f76 0x41e3dd810683df) (w 0x4e211bc7bb13a5 0x1eec04541398f76 0x96e3dd84a68117 0x28a13dc7bb0859)) (q (w 0x56414640a38f76 0xa360bf815a84ff 0xa3e49b87cf1721 0x192a14ac05d010d) (w 0x26842df42b39066 0x1f9c1fa835700de 0x8c22242e590f6 0xba6059811a85cf))))) (q (q (q (q (w 0x9e1fa80270b7d 0x2432179c1551051 0xb4c19642ff967a 0xc7e10c85d88633) (w 0xc8e1d483ad0b71 0x8640db85c30cd1 0xcbe02c80868653 0xa7409083290535)) (q (w 0xa7602c811a8243 0x85a194c37d06e5 0x1bc19e43318d16 0x66e0cd8b7486bf) (w 0x27aa1c0c0c31055 0x42a1c2c3f5018a 0x2b408d43bf80d6 0xf2e52380948783))) (q (q (w 0x46a1e6c0af0b1d 0xec2c743cf81aa 0x68c0d0808d0032 0x660358bad0212) (w 0x27a01dc3f51379 0x15842b2855504f6 0x5dc455408d8ab6 0x9ee2498b9e8343)) (q (w 0x2e7a1f0c49f173d 0x303c5cf43e38922 0xf9e03583f287cb 0x52e60980770295) (w 0x18c21fdca2d067d 0x27da1fec6e91656 0x58c21d43ff8a86 0x3e618180f88803)))) (q (q (q (w 0x180a202c1b50cd1 0x1f54334440b88a6 0xfa610e83e8885b 0x10be00780130029) (w 0x2e7a21fc05d0211 0xa3c36944459142 0xa0c5cf428f85ba 0x2b6c29b8b9e85bb)) (q (w 0x1c842ba872688a3 0x228445a8b9e88bb 0x15bc52682a488bf 0x119e1ae84ba88cb) (w 0x9be181849704dd 0x1132234c1651825 0x884289417582ea 0x122610f88b2889b))) (q (q (w 0x2e7a253ca0f0679 0x118c06744c58932 0xa4c22240cf8aa6 0x14a44b1893a888b) (w 0x134e08b808688c7 0x58c4f480ab114d 0x13660c28187132e 0x137606180c50b6d)) (q (w 0x13ce370821f0d95 0x140e39880e30db9 0xd9228bc57503dd 0x13ec53d42f985f2) (w 0x154610e88728a33 0x261a2b2c0010741 0xa440434569874a 0x15d61048a9e8adb)))))) (q (q (q (q (q (w 0x18722bcc6a7173d 0x2b8a2c0c65d0232 0xca4291459d8382 0xc2c204432993ae) (w 0xca2d3ca4f10f6 0x123c44c45b3959a 0x151c59b83510e76 0x73411f841d0e96)) (q (w 0x2b342d9866908ca 0x19a2232c2a5036e 0x11940e785b98066 0x19a2232cacd054a) (w 0x172e58f85c38b66 0x13d439d825116d9 0x2cd41c38b370916 0x15bc345869714f6))) (q (q (w 0x172c2dc81e703b6 0x9365668465049a 0x1cfc128c18716ad 0x2dac27a884888cb) (w 0x8b453d8b1b1666 0x79c566824d0432 0x14041178386849b 0x8bc4c1424d849a)) (q (w 0x9dc1ef86388b97 0x10743228a7b04c2 0xf7e3a584230e9e 0x1a941ef897f0549) (w 0x1a6c3a5857d0066 0xf7e2e5824d0ade 0x7ba2ebc1cf0971 0x1cec2eb8743163a)))) (q (q (q (w 0x303c33484f50faa 0x15f40198a7b1666 0x107c3a5861b0c8a 0x8642e5841d0846) (w 0x9620f7c3df045a 0x15bc32588af0542 0xa8627a8b9e845b 0x7bc2e5822d0b85)) (q (w 0x29fa0f7c3df049a 0x13dc24786970b62 0x2cd411f8b37162e 0x7bc58d866912ce) (w 0x1b8c22486d283df 0x172c0f7422d8dba 0x172c2d941ef8332 0x682126c1ef0cd2))) (q (q (w 0x58c33441a185da 0x15bc09c809505db 0x96612c8b2d07bf 0x2c940f7c1ef0ae1) (w 0xa442ac825904a6 0x82c53e88b5164e 0xf7c12f4253841a 0xa442ac8253111a)) (q (w 0x83453e88b5164e 0x2abc58d42538416 0x25434b8a7b16da 0x8fc0b183ff09b2) (w 0x2c9c130824f164a 0x94c105820d116a 0x6c042889a849f 0x1a7c44f81d714be))))) (q (q (q (q (w 0xa9c15281a70d42 0x8341058253049e 0x22d459382910052 0x93409c401b94fa) (w 0x22d42ac8acf034f 0x15642ba81a683af 0x6c0eb41a7916a 0x6e5438b23034e)) (q (w 0x150409c822f0795 0x6c59381ef0ade 0x19a42ac88b5150e 0x2520d3ca7d0522) (w 0x2c2c5238211099a 0x7bc2b78139045e 0x6c54381a70512 0x6e2ac88b5164e))) (q (q (w 0x8bc1594095973e 0x6ac58a41a78272 0x14040d38387159e 0x69e09c822f1066) (w 0x6ae15a82b7067d 0x75e19f83170679 0x69e3ef81a70b71 0x2b3a0f7c1db0489)) (q (w 0x2b34280822f070e 0xa459d40338066 0x20cc28083870422 0x2b3409c420d845e) (w 0x2c7c3348033041a 0x852019c24d034e 0x152437a41398aea 0x24a41b681a790ce)))) (q (q (q (w 0x30c1d1420d85be 0x17ba117c2df06e2 0x4e4107424d852a 0x83e1af88168273) (w 0x17ba127c1c10fc9 0x8431886510222 0x44659388b48043 0xe42129c3270ef1)) (q (w 0x150c55542598ade 0xa5624f83be8513 0x28ea153c49f07cd 0x15f404542b38b52) (w 0xba608b82e88117 0x23ea141c2830f8d 0x16a456b43878b52 0x41e14881068723))) (q (q (w 0x91a1dfc3f50b7d 0x94c18842478a6e 0x5060a0818084a7 0x9fa0bac41702e9) (w 0xc107418189fe 0x9fe22e8994841f 0x96a090c5830241 0x84c01a425b8b0a)) (q (w 0x1b62ab806c8427 0x62188cbb309d5 0xfd41064019893e 0xf2e2c2850c841b) (w 0xd821b7cadb06dd 0x1404045436195b6 0xa0e24982828117 0x62109c2df0425))))))) (q (q (q (q (q (q (w 0x3c10640198522 0xa460358668841b 0xf7e38085390e11 0x28da1f3c86f0c99) (w 0x1641fd44178f42 0xc3d282b28893 0x2944527802505be 0xe6e267839a88bb)) (q (w 0x15bc0798b070019 0x133651c866881e7 0x2a1a04cc09909c1 0x3ca267c8b50066) (w 0x125c5b680f387ea 0x1ae226cc3f516e6 0x2e12275c6190166 0x9e4080450d87aa))) (q (q (w 0x184411486e08203 0x152612c868a8a73 0x13941ca82fd0875 0x96612c856f0a92) (w 0xe56327894b0ccd 0x195438b80e30da1 0x3e607180f88877 0x229a2a4c91d130d)) (q (w 0x200c34541838306 0x156610b856f0aaf 0x15641c58bb50d15 0x2bfc0004559842e) (w 0xcc07985590472 0x1f12079c2150306 0x1a5c53f87ad026e 0x85c07981b70d16)))) (q (q (q (w 0x1392079c1830066 0x3cc2b783970aae 0x15bc3ff82fc81e7 0x494443418381e6) (w 0x148c345869710e2 0x22d426c838b15aa 0x60c2ab82070066 0x60e079856f04b2)) (q (w 0x60c322842305f9 0x2c03e40f381e6 0x29dc438407d800a 0x13643368697162e) (w 0x3ce0798a8704b2 0x1bda0c1c45b0eb1 0x13cc357420787ee 0x1bcc10f87648473))) (q (q (w 0x261c3b242598d86 0x13fc36c438b8e4a 0x2c8c14643978d5e 0x182c10e88ee851b) (w 0x299436043f78ca2 0x1f2c309445b8d72 0x247431944f38dd2 0x178a2abc5010da6)) (q (w 0x72e32886610396 0x2cd40794395872a 0x15661ea872681e7 0x15d6330806b0e41) (w 0x1b8a0b6c16d0365 0x15f640f862f04ea 0x1c5a2bfc21d0afd 0x126c3ab45598ab2))))) (q (q (q (q (w 0x150451245838e4a 0x52e0a581b48b0b 0x15609880550205 0x12bc255834712c1) (w 0x28fc0c4814a8207 0x291c5b081630172 0x11cc2f8847a8173 0x1bcc24786ee8297)) (q (w 0x16ce247875888e7 0x77c3b545b98ece 0x16fe5ba824b04d2 0x269a19ac3350965) (w 0xd1c36e43bd877a 0x27c1a28bc68967 0x64c0a043458c12 0x182c11486648b87))) (q (q (w 0xa863ec82a08453 0x138a2e5cbd10ccd 0x272c0f48a810a36 0x5ec2c9451b8ade) (w 0x2c4455c86690bc6 0x25ca2c9c65100b2 0x8bc05584e50a36 0x3cc4e581e906e2)) (q (w 0x19a424c85928a37 0x194432782931622 0x3cc01988c90a36 0x123c39d45938cbe) (w 0x178624d86168bb3 0x179e36e848d0db5 0x1b4c06b80d90c5d 0x26ac35c40d796f2)))) (q (q (q (w 0xcf402383be81b3 0x29722fac79b0fce 0x1ed2301c00501e6 0x3cc2b846238982) (w 0x2af419088b68c5f 0x5ce28481728643 0x3cc1b683b50739 0x15362bb854c8a13)) (q (w 0x303a318c0f311d9 0xc2c510463581e6 0x28743c282d08c87 0x1a0601980d48c93) (w 0xcc2343c3d50df1 0x2f943ac4331883e 0x1a4e22989d48d1f 0x16944bc82130855))) (q (q (w 0x24240b3800307ea 0x1456f41678d26 0x1a4e02e86068427 0xfe234dc02310b9) (w 0x1a763ac8737093a 0x1a7e32e80930e59 0x3fc188817f0b25 0x275c46488130152)) (q (w 0x273c18e86810cd2 0x222c02c8079027a 0x23dc4d083bb076e 0x13b452589fd146e) (w 0xfd41c280c505c2 0xcc00480050b5e 0xeec340809e800b 0xcc4508385074a)))))) (q (q (q (q (q (w 0xe12002c0050682 0xcc450809f074a 0x5fe0b380050f22 0x84610887c30a41) (w 0x2284193801b1235 0x84401980050d56 0xe1406284ed076e 0x140b385190b0a)) (q (w 0x15e20bfc17f0332 0x6c0bf83f51302 0x66401988a1064e 0x1a0b3c167000a) (w 0x5fe00282190c6e 0x20cc03980c513f9 0xcf20b3c16702fe 0xb8441c802f0106))) (q (q (w 0x6cc1fa8385018a 0xbe002807902c2 0x20e01781670cd1 0x105c2f78351013d) (w 0xe140628a4b074a 0x2404186ed0de6 0x1600280331142 0x1434083bb0709)) (q (w 0x303c0798980800b 0x39600180e48107 0x15920b0c1c115d1 0x226c027402d805a) (w 0x1bc467830700a6 0x14e04682dc809f 0x154a0b3c4c70739 0x19820bfc577094a)))) (q (q (q (w 0x1982108c667088e 0xe6c22a42dd8d32 0x3cc42782d105e2 0x24fc48682d108ae) (w 0x102c25c83211342 0x2cd44e842f188a6 0x2ed418ec2fd0623 0x114c59a88f08643)) (q (w 0x8d418e439b83ee 0xc841dd839b039e 0x13f453d81f705e2 0x293c25a84a68643) (w 0x27f21cdc2df1376 0x293c52884a30052 0x115619085d4888f 0xcf222bc1d705a1))) (q (q (w 0x26429144a39782 0x1296261865c8133 0xdb427780990739 0x11543ae409981e6) (w 0xecc1b6838688ab 0x1292253c0f3058e 0x13fc3ac832507aa 0xef444a44a583ee)) (q (w 0xb1432e87cf0b02 0xe741c38391015a 0x1cec07984a506ce 0x13f453d83250e0e) (w 0xe1e27f81f70f72 0xd1c1d288f30649 0x155438e845509a2 0xe1e27f81f7070e))))) (q (q (q (q (w 0x1ee41dd84ff0b01 0xe1c0c1439183ee 0xc2c31d438783ee 0xbec05589c90f36) (w 0x1d441e1851f07e2 0x8ec27e8a7b01e6 0x1c1c0fb87b908aa 0x18221dec38709fe)) (q (w 0xf541de83a50722 0x1d640fb83250aaa 0xe4449a43bd89fe 0x1d641928555074a) (w 0x24621c8c1f709fe 0x147c16282d905f6 0xef429f83910ea2 0x115427e8a7b01e6))) (q (q (w 0xb661c381f70f72 0x13442ad855511cd 0x1d640fb832508aa 0x10c427f82d909ce) (w 0x13f453d81f70a7e 0xe1e3178a7a85b3 0x19d216cc2d909fa 0xe463f185b717ca)) (q (w 0xef616f8a5508ad 0xef21e1ca0d0dd1 0xfc6079892906da 0x2b6c25087ab173d) (w 0x1b843af848d0cd6 0x1bdc450836e88af 0x2b43af853b0066 0xcc45a8665126e)))) (q (q (q (w 0x1bdc134876c894b 0x38c39a44c78066 0x134426384a489a3 0x133c5cf44a58cca) (w 0x32e09680ca898f 0x174a096c3af04b5 0xfea1d7c0290046 0xc8a1fdc33f009a)) (q (w 0x58c4d443cd879a 0x6cc57d833c89a3 0xcc3d644bd897a 0x14663458b6089db) (w 0xcc06280c30ce9 0x13a42b9850e8a43 0xa861508a7a8a77 0x17d22aac8ed14f5))) (q (q (w 0xf4c3fa456585be 0x178430e457387a2 0xf261e48a7a8aef 0x1606302805f0e49) (w 0xa2615d82b70511 0x29ea101c203162d 0x232453d45418a82 0x164e56a839c8b0b)) (q (w 0x119a272c4e514f5 0x18c453d446783a6 0x174e50f86b88b5f 0x131a2eac763173d) (w 0x5c426345e18ec6 0x180e3018a7a898f 0x19a2067c763019d 0x1d8c1f043ff87fe)))))))) (q (q (q (q (q (q (q (w 0x1c5c04986d087c3 0x18be00f83e10e4e 0xb72263c763098d 0x199c2f1864f0252) (w 0xf8a094c60b0ca2 0x9a442242dd899e 0xb763b182dc87c7 0x29ea030c0610cf5)) (q (w 0x1d8c2284631901a 0x2563b1809488a3 0x29ea31bc7630ee9 0x138c53d44e189c2) (w 0x14fe29f8a7a89c7 0x1022206c40d14f5 0x136c53d44098982 0x135626a8a7a89b7))) (q (q (w 0xa7a26bc4d714f5 0x1d8c14c429f8ec6 0xdce26083728533 0x182204fc763013d) (w 0x1d8c28746098ec6 0x14463b185108a1f 0x29ea1b6c36d14f5 0x132c53d437186e2)) (q (w 0x12b63b184ac8997 0x12aa2a9c7630aa5 0x1d8c1f744ab8ec6 0x3de3b180f687df) (w 0x29ea2a2c4c10a89 0x13bc53d41e783ce 0x7a60f48a7a89df 0x12ba14dc7630535)))) (q (q (q (w 0x1d8c3ed44af8ec6 0x19ae26088088c77 0x1852208c4c10821 0x229c53d46158982) (w 0x1a6626089708d03 0x4d21bbc76306ed 0x13044c941358ec6 0x5163b181448d43)) (q (w 0x29ea351c9e714f5 0x130443146a59426 0x1ab63b18a028d57 0x29ea362c4c11339) (w 0x130459946ed8f0a 0x19163228a7a8e13 0x2afa237c4c108dd 0x1d8c1fc470d8ec6))) (q (q (w 0x65e3b1819687f3 0x8aa3aec84314f5 0x13042e4422b8ec6 0x14563b185148b93) (w 0x1f220f5c76303d5 0x130443447698982 0x1c8e26087228ed7 0x203a13ec4c104f9)) (q (w 0x1d8c1b747738982 0xb9e26082e686df 0x10aa2cac4c10b29 0x10a453d442b8982) (w 0x28e3b180a28853 0x1121b0c76306c1 0x7453d40458982 0x1d563aa8a7a803b))))) (q (q (q (q (w 0x29ea17fc4c105fd 0x13041944775911a 0x8361068a7a8653 0x275a3bbc4c11315) (w 0x13042d347798982 0x1df63ff8a7a8b4f 0x16fa117c22f14f5 0x3cc53d45bf8982)) (q (w 0xd163b1834481e7 0x40a28dc51b14f5 0x1d8c34e41038ec6 0x1e163b18af48d3b) (w 0x32a324c64914f5 0x1d8c13d40cb8ec6 0x15e63b1857884f7 0x14a262c7630989))) (q (q (w 0x130410940538ec6 0xfc61f88a7a8427 0x29ea04cc09914f5 0x1d8c43545098a12) (w 0xbc61788a7a8f0f 0xf92253c4a714f5 0xa821f2c7630982 0x3ca150c4c10ec6)) (q (w 0x1d4c36e44c18ed2 0x1b342ec82d08ea7 0x1ecc3a3814b060a 0x3041dd85928bb3) (w 0x15bc11887f10ad6 0x1b3627d85d48b27 0x17823b1c4fd0ba9 0x13fc2ea478d892e)))) (q (q (q (w 0x154a3c8c4150f1f 0xd041f7447d88fa 0x1b4424b86da8f27 0x1ea61dd80c68f2f) (w 0x1cba3d5c4990cd1 0x123436147b5982a 0x68425547b78d82 0x13ec1fc41a1895a)) (q (w 0x25619380948f77 0x17523dec01f0ba9 0x12742ea47c196ee 0x8040ae81fe8f8f) (w 0x24007850a82bb 0x1f2608e80148a17 0x9ea3b1ca850ec5 0x19a23e6c53709fa))) (q (q (w 0xd0404f47d184f6 0x1f6e24886dc8fb3 0x17523eec4910d85 0xff437c47df891a) (w 0x15f443e86f887fb 0x1fe63ea873a8fd3 0x127439f82510cd1 0x1ffe210841d092a)) (q (w 0x7e610c883303f1 0x1d3e395852f0e9d 0x13ec3e3445f88be 0x17ec097829e9007) (w 0x22d43d681b703a2 0x1eb40fb81f90972 0x13ec3ff888683f3 0x7e435e87d5162e)))))) (q (q (q (q (q (w 0x1a5c45a841f083a 0x150c19a41f98e56 0x1cec39f871b086a 0x1eac24f84b70972) (w 0x108420f841d0ffe 0x4ec31943358cd2 0x215430a8231074a 0x13f427a86bd0e96)) (q (w 0x107c167833508be 0x7e439586970f5a 0x7e62a083868277 0x394045413b8276) (w 0x1df45ee8c30870f 0x7445e285fa8fff 0x1a5c3d684b9036e 0x1c6a403c13b0dae))) (q (q (w 0x127c25b84b914b6 0x201c3348421083e 0x13d4443872a9013 0x203634b88b50e96) (w 0x203441982190531 0x1a5c3d68269116a 0x63c4a386388533 0x1cfc1ea8a450606)) (q (w 0xa6429f872b007e 0x1df201fc6970f5a 0x19a43d6826903de 0xfc0c6873f0532) (w 0xd7404280810e36 0x12dc25c81b703aa 0x9e4210841f083a 0x201c34b813b0dae)))) (q (q (q (w 0x124c216403f9012 0xb3c164841d0bb2 0xfc3a18703083e 0x21606282128103) (w 0x4ee5da83bb0469 0x1af2062c0c50855 0x63e27e84fb0ff2 0x1d0c58b848f0289)) (q (w 0x1c6a0a2c6d7007e 0x1d0c22f849114aa 0x5160a28425007e 0x1d0c3a788b50fbd) (w 0x2042ea41d5807e 0x75439f853f0ffe 0x2063a788b5028a 0x108420e853f0319))) (q (q (w 0x13d418f8854828b 0x1d0c33481c1028a 0x1eb434b8269007e 0x63a0a2c0810dae) (w 0xc320c6c41f083a 0x62409280ef005e 0x1df424587d503d2 0x5140c6853f0ffe)) (q (w 0x108420f82cd083a 0x1caa017c081007e 0x9a401f874314ca 0x1cfc36b87ad0d2e) (w 0x8c43eb402f805e 0x108c2b185248103 0xfc3a187ad083e 0x26ec38d81370ad2))))) (q (q (q (q (w 0x13d427d874b0e76 0x107c211841d0c8a 0x3be01f8743005e 0x1af427c813b0e95) (w 0x3be33480ef024b 0x3bc0c686450249 0x3be0178423083a 0x1cfc53e848d07d9)) (q (w 0x1eb4210841d04a2 0xbc01f87430e9e 0xfc3a187d101de 0xbe3a788b501de) (w 0xf543a183a50111 0x1cac1908bb50e36 0x13fc3a5873b14aa 0xbc01986bd09f2))) (q (q (w 0x127458b403f8d2e 0x107433488f10113 0x3be0178033083e 0x1c6a092c5d7005d) (w 0x123c248873b1376 0x107407781250e86 0xcc14385d5083e 0x4de01f8529005e)) (q (w 0xfc0928335110d 0x1a5c09b872b099e 0x18cc08c865a807f 0x20cc11983a50c36) (w 0x1d0c3cc8709176a 0x1cac39f83d5007e 0x14a409b85410a86 0x119201fc697005e)))) (q (q (q (w 0x108420e80ef091a 0x4643a785d48233 0xe9407b41198e86 0x1cac5da834707aa) (w 0x13fc3a58a550e36 0xbc01986bd09f2 0x133c08c40f78d2e 0x256208cc74301ee)) (q (w 0x7c143874301ee 0x3de01781190066 0xfc07b8bfd0ae1 0x12e40e98362807f) (w 0x107c16682c9096e 0xc9c017803f0842 0x5645bf8a7c81ef 0x19a447880ef162e))) (q (q (w 0x12e42fd81b7039e 0xfc07b871b089e 0xcc35e841f083a 0x9dc154402f805e) (w 0xdb437a8394807f 0xae41cc88030b0a 0x19a420980470106 0x178c09783270036)) (q (w 0xfd432e80330ca2 0xbc011809b1622 0xbfc41e869881df 0x2d74065866505be) (w 0x104c02387e70bc6 0xfd41c786690ca2 0x26c58880ef0046 0x8341ca40cb8066))))))) (q (q (q (q (q (w 0x3bc1c780cb0b0a 0x178c0198651025e 0x26c01183f50826 0x20c04a40cb805e) (w 0x3be4ed85a6812b 0x1594486836500de 0x13ec27a865d0cca 0x3bc3a840f787ea)) (q (w 0x4b208cc06f01df 0x3ba092c6650452 0x198409281190196 0x194404183270036) (w 0x30401980d516ba 0xb2c1b6837d01ee 0x26c1c28413058e 0xfba07bc2b9071e))) (q (q (w 0xd0407f862907ae 0xcfc19e80410096 0xe641fa80cb027a 0x26c1c783850826) (w 0xdfc060803301aa 0xd7a020c65706f6 0xe641fa804106ba 0x26c1c783850826)) (q (w 0xfd40d3404181ee 0x1e841af40f7805e 0x1dd4094802f07ea 0xcc026804b06e6) (w 0x104c02080f70182 0xe6404d838f070a 0x32c19f40f78572 0x32e1cc83f501ee)))) (q (q (q (w 0x32c03787a10671 0xe64209804101ee 0x26c15c838f070a 0xfd419f4041805e) (w 0x19d4269860c8197 0x6c065805900de 0xcc04d80ad064e 0x3de060838f070a)) (q (w 0x27a40a481d9035d 0xcc04d82b900ee 0x15b208cc38f070a 0x1bd408c866914e2) (w 0xfd401982b9015a 0xbc02c804101ee 0x43407f80208233 0x6c021803d010e))) (q (q (w 0x3dc01980ad064e 0xdec1bf80590082 0x27408d40218232 0x2b402c80210cea) (w 0xe3c1c280330136 0xcfc02080f70182 0x1b342c2402187ea 0x6c2fe849d020e)) (q (w 0xfd40ca8083064e 0xcc193801b049a 0xc9c00d824c813b 0x2b4020803314e2) (w 0x169c45883f081ef 0x2a542ea4119884a 0x17fc2c287ab0652 0x4640ca820b020e))))) (q (q (q (w 0x2741df830b01ee 0xae4193801b0332 0xcf40198a710106 0x1041c783850042) (w 0x2761fa80ad0136 0x28a07bc02f05f9 0x3dc0da41258a4a 0xe1415c8a49009a)) (q (w 0x274334809b071e 0x46c33a409d8042 0x29c404e8059008e 0x104019809b015a) (w 0x11e010838f070a 0x137404ec4fb04f5 0x1e841ae866906da 0xc9c00d833d1492))) (q (w 0xefc20a83f50106 0x26c1c783850572 0x183408b829d005e 0xcc04d80ad0cea) (w 0x3041c783850082 0x41808e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14966702233),(2,136903090692231),(3,1867911),(6,1867915),(8,1867923),(10,657604719695413264),(12,1012658830855564870146263875615),(13,639039),(14,14832746610),(15,1523835),(16,7785458355292259934359),(18,127008760782983),(19,8523368653385798639754),(21,122060287918215),(22,8486475147094625820822),(23,229),(25,1581239),(26,127007687565462),(29,127008090218646),(31,869297544232173725),(32,7785458353092229783690),(34,136351656632435),(35,7785458353092229783696),(36,1117021364273741935),(39,8191291231262745960587),(40,128656685891695),(41,302093943761135730210118164512),(42,66498484090637877469454481),(43,544755278406032920444406988938),(48,62265066808017147323080719),(54,36876333089811752148008986),(56,58639654561377445085495434),(62,113259563843727),(64,136904768413849),(65,123),(66,837770147750010995),(67,279240771163570190),(68,15435948079),(69,1035949972367917177),(70,36574396877382818128584736),(73,309520676490623888115099762719),(74,13892501614),(75,128658297176175),(76,9224493551923542573170),(78,4501523530071597891631),(79,5906235424),(80,116010826260627),(81,9150621010532305682566),(83,409860004838105105),(85,15705358563),(92,4766938247725361725835215040094342),(94,1040432681274515591),(98,113811735502963),(100,1572897),(101,113813011087502),(103,309521886154502435021900972058),(106,12886147105),(107,102265050619931),(108,837769589873172507),(109,117570471193471488694116358),(111,117570471175457090184601610),(114,8634008573885799587975),(118,128658296397854),(119,338961783775439307086307548071774498414707),(121,1826930),(122,927784408554381371),(123,167),(124,36876185511350615042121759),(125,119305400967200),(126,495439944778072078),(128,66498004466286411235147924),(129,72544183180907899580645424),(131,6862837339606965542934),(132,279240771163602958),(133,495439944778039310),(135,105563586494497),(136,1974335),(137,927827290380312637),(140,571993587855776251576056922251),(141,292751570045681678),(144,571986937804114269992246542368),(145,62128312811537),(146,4949482416990661954979273957916806),(147,12886179873),(149,10201727009),(154,544998784213147710),(156,136901547188390),(159,2089335797133173826439968242941962),(160,262473513392659557448776220682),(161,616566985867709920896671506464),(163,873790146729820294),(164,873792345753075846),(165,137454725906634),(166,124804368777350),(168,14905419600110310195234),(169,195),(171,2454431560583041301546289728946210),(173,56220806275486318885855246),(174,5963320608152758503055371069145128),(175,10847144912192706764806),(176,508963937866752047),(179,549710664971540758177021583410),(180,8523413684433464967302),(181,66526359715872),(182,8486322025807343632518),(184,1917051),(185,13282191719156867989543),(186,277330306866150144393750085666),(191,37783433377478933802876977),(192,463901001544753174),(193,126456052023415),(200,128655344099466),(203,170161456540441796331366764112777616883778),(205,36874451373274354178801679),(208,19940712121438404135620792215157440546),(212,4787230567801684267853193982386351),(213,122059683815566),(225,563012083009314833),(226,2914864804417272725521),(228,37783396492999086425473112),(229,1080969473349263390),(235,999912930488664206),(240,277331515939597768003812868140),(241,11289920813158069854226),(243,102816619585650),(245,549505682375499838),(246,102266796662930),(248,5313225305311360188446),(250,67103352657658782212120650),(252,1532018),(257,69517588338696539913707542),(259,136352327729185),(263,8191291231262276436107),(264,1080922741420982302),(274,1277980),(277,292766964349526048),(278,1080966174814453792),(279,8523395674982824697970),(283,7600896253739697168406),(284,9150449853955188408377),(286,136354877857822),(287,1966192),(290,481918149437308975),(291,517946946456272922),(292,27203930336646697224339496),(293,549471593488007194),(295,72544183090809514660061227),(297,8855491047726470709262),(300,9150666030035837517881),(301,302093037066671931799896522784),(307,7083837987118360289294),(311,481935193209561105),(317,549504033309048879),(318,1117005965272440910),(319,72544183180912846174797884),(320,544971292731113504),(321,508942495175229478),(322,125356070977678),(323,12483739711),(324,129205704024239),(325,409860003831472142),(326,837755294745616398),(327,6862891391048831197206),(328,95662813470735),(330,360331405596942367),(331,105565598990369),(333,292768064666533920),(334,644050482989621270),(335,292768064398032928),(336,1053908840976597054),(337,1117019164310954048),(339,355825057190502431),(342,1468229558448218118),(345,999917877820973194),(350,14499591248083033849922),(352,1035941176207663182),(363,13282196222757367775272),(364,126451823632439),(365,1121523315976560841),(366,67078129066063),(370,616563963442849775532719087750),(371,122055388356723),(372,292764214429425678),(374,127005875298350),(376,1121528813869990002),(377,6161707942969434431502),(378,1049465170840576134),(379,1007731),(380,1080983221607956624),(382,1867943),(391,128656552321162),(392,136905372786854),(394,307042076882487431396084695084),(396,896275155826376783),(397,1085481873164558512),(398,136905372786916),(401,15052993573043099418649),(402,126456051982426),(404,1121512318041210995),(406,481935193277063238),(407,644048833722179606),(408,128105386918038),(409,7600900817820719300686),(418,123315045737118949758746656),(421,79172421263441),(422,7600923351755667136544),(423,535990485312413728),(425,37783433413509929778028603),(428,3357586677029776121878),(432,571983612963129057768741756960),(437,1522279351851835410),(438,14295916658),(439,453131393597983050157349142554),(440,14161174642),(443,67078129041467),(448,999917878827737235),(449,131953878589552),(450,118761148833927),(451,579425459811472525947106091129),(452,127006680727726),(453,9150666037728257966112),(454,1026940026213752974),(456,594269252683394874094970593312),(458,8855301948773285232670),(459,1035930181091385402),(461,72846304045479037058334897),(471,1058448728514551943),(472,297135835857880420980431011864),(476,1026940025743884441),(478,571995401355186141262490222694),(480,680079280008585230),(481,7084112736385598226464),(483,6419876808651683659807),(484,75562475925393140133355551),(485,309521886523369747656193867807),(486,16617155269953007911884985071055224838),(487,7084234307184036593678),(495,15705071739),(496,549504031027347503),(497,4612203968122623287322),(498,64878904459326),(499,864791192133902366),(500,4243043903368260165654),(501,66525755678752),(502,549504033107746847),(503,6174670880),(505,4058639521273291726862),(507,7084234340171264745502),(508,64878568759355),(509,8634076139426088837262),(510,7084252352374509142076),(511,1058448728715903022),(512,1040455772025577647),(514,93469629595694),(515,12885639201),(516,15705333875),(517,136905372786883),(518,129208120270962),(519,1053968764628787306),(520,15436898419),(521,80273610948638),(522,1035908187906162790),(523,8412670174545031864455),(532,74960300722629581623836786),(533,113809520910451),(534,1044962122311065646),(535,107212048482320),(536,1053968768856678506),(541,113262180548635),(543,2287607951916737445905),(544,62129655570505),(546,549504033107746878),(547,8523422707027560284334),(548,8634076139426088566799),(549,126452226637917),(550,4464643554371321651225),(552,64878904459323),(554,16174211127),(555,74962034730071763123617905),(556,616566985978854322080776290498),(557,8633895950355312115766),(558,571997215260491957862472794286),(561,75868286508046696812601370),(563,1085497266461483153),(564,1040445325121503367),(566,1053944575707963435),(567,138003944398963),(569,1080990367291924544),(570,131955220422686),(574,1067421839351578684),(577,122060086124691),(578,1058442681200550027),(580,4464404833902378016800),(593,549708249223172612046008352799),(594,9150639003486109786144),(595,1121522765348323442),(596,914281307998478367),(597,508967238281003056),(598,508967238280806448),(599,508967238012370992),(601,1080966170586767418),(606,596754201993319784273983955086),(607,131957100494959),(608,136354878709879),(609,414381199000559647),(610,549504032906395695),(611,15704440942),(612,7785075503138874343474),(613,138005152686194),(614,6420219099265995505678),(615,63),(616,8523238035801190350995),(618,138003944726642),(619,138003944464498),(620,1826927),(621,124808731189362),(623,131955220496465),(624,1126034061355532402),(625,1099002567986659442),(626,1126024165750882418),(629,819738701105192983),(630,1499200),(631,136905641074802),(632,950310105017442335),(633,58034047439963423525568543),(641,1080966172666748955),(642,837749804301860987),(643,37783396511001936975593504),(644,117108257243250),(645,107215269806113),(646,4612167953620597694495),(647,545000433883349080),(648,545000433883349048),(649,545000433883217976),(650,544992736429408312),(651,4612235522460697288766),(652,1040456870597681327),(653,1053956124540297330),(656,100615448510528),(659,106114751537264),(662,1035941176476033082),(664,5276264236777292029994),(665,15704481907),(668,9150422813657874776121),(669,4612231018861204144216),(671,16846250098),(672,16845856882),(674,138004414283891),(675,1179664),(676,74960263689511699854344224),(677,3948013091778883608607),(678,563017031416119388),(679,37783396492999086425464920),(680,4353724365611158724633),(681,563017030879117372),(682,15772401778),(683,6862873411290910900256),(684,13825187918),(687,122059884773465),(691,596758433233301061579059953696),(693,136901480038553),(697,14315123812294747291714),(698,1080977167783157775),(699,1035941174194331672),(700,8855473078960579854398),(701,122059751022787),(702,102265050898493),(703,292766964819157017),(704,9150512881256066441231),(705,1117019165250486383),(707,14351864145614343323654),(708,563016481592762393),(709,14315123789751604543522),(710,14942159955973048975366),(711,15089733908562725388294),(712,15089887040847405711394),(713,1130540408151400601),(714,7785363769252576936051),(715,62128581632032),(716,136904768495769),(717,3187015),(718,4612194984014522097711),(719,10884029392041627942946),(720,3350823),(721,864793391291850816),(722,124806851911818),(724,14899937475),(726,8191178609932020826246),(727,1925234),(728,563014832191553595),(729,126452159619183),(730,14942313105852063088706),(731,1080944184179867760),(732,131956831387759),(733,111608819572762),(734,9150666051479267909830),(735,36876480542149558088843290),(737,262473513392673069347169959946),(738,1116972981198831736),(739,1053922586415644778),(740,125356540354675),(741,797172872132165662),(744,14497112087),(745,6863008480241096318998),(746,67078129041470),(749,544971292731129894),(750,409863304178294798),(751,4243016880121228550169),(752,8188248174),(754,100063545024542),(755,1080992565912526906),(756,1080969473349263407),(760,1941675),(761,414381198463688735),(762,69823657410005444494672066),(764,126456051982451),(769,1035941174060408946),(772,6174736416),(774,684627416971264024),(775,1116992773347090489),(778,1121523865061326963),(785,1121528812863561843),(789,355818457503318033),(791,510087515589913122974311120927),(792,1062978720179241074),(793,68725584363552),(794,1826939),(795,549505682375163959),(797,292766965087731744),(798,128658296397914),(799,1117024661198004336),(800,106115288473719),(801,8670969627573507973259),(804,71032915325061543570718834),(805,15302262959),(817,136351656632410),(820,1425454),(821,1116998268691046464),(822,1490998),(824,837749804301860922),(826,864771402066083904),(827,131948912058401),(829,927821796849270862),(831,80273610948698),(832,1017928977057505394),(834,1117024664486862894),(835,105559358136384),(837,1867955),(838,15704481851),(839,69517404051404735983771680),(841,648586519216644111),(843,124),(844,999917878760751219),(845,999913480378310791),(846,1035896091935465519),(847,569490201357028887910840393760),(848,1040453574210429043),(849,614090803705735665615608791154),(850,1126024166220931186),(851,131956831797359),(852,131957100232815),(853,136903090839667),(854,292766414929133593),(857,10470162465),(861,102266796204086),(866,6863013045421294633075),(870,549502383840616510),(879,4501487472134567878682),(886,1058472920589344882),(890,596756015898580572025390678210),(893,1053968769527701568),(898,680086977596620831),(902,4464630040274106179646),(903,126457662529626),(913,1035941171979771982),(921,1080943078694838302),(930,869298093987930257),(931,131956832059503),(936,9187577558973267247304),(937,8855301948774091194429),(938,1126007121710071922),(942,1080988716816547951),(945,67077927714871),(948,136354877857907),(949,9150666051479267827827),(951,109408990912586),(952,8855491059272215289915),(953,12483256435),(954,842273747041992818),(955,75564763627946491797192819),(956,119311172780147),(957,1116994970222862358),(959,8670969627573977489550),(960,8670969627573977735313),(961,8670969627573507727499),(962,68725584298016),(963,4169459615996366561327),(964,48383880863775),(965,1035930175721955355),(966,67078129016911),(967,549499634591449143),(968,569496548955595774189969588279),(969,14026506272),(970,113262583201825),(971,1053955574985515066),(973,118761216139399),(974,1040456872140914830),(975,68916963049800271264268430),(976,8412670175645416308881),(977,828762948495417479),(978,8523422702080093708430),(979,508942495779250208),(980,9187455929892188864646),(981,11677851755),(982,1572928),(983,8412715208892306628743),(984,12483256427),(985,131957100691567),(986,131957099716698),(987,1080992565644091446),(988,136354878374007),(989,517974437200093243),(990,102262501130302),(991,126457662636143),(992,8634112121488494018607),(993,131957033582792),(994,562985691509030944),(995,549504032637960239),(996,5387097863744825597983),(997,3357573164031870754841),(998,4243260077799910072367),(999,409860003831472150),(1001,562985691509096479),(1003,136904768422041),(1004,14026473504),(1005,1080966172600033338),(1006,1080963973576777782),(1008,707150362641645626),(1009,80273610948732),(1010,8855491099955487432747),(1011,127007553347786),(1012,864793393506000955),(1013,1117005969500332110),(1014,819735405792378934),(1015,1040432131183337622),(1016,136905573728409),(1017,563016481593065532),(1018,14315123807345938333762),(1019,136347428249630),(1021,131955220668446),(1022,1080977173152391232),(1024,999912929817378960),(1026,14899765398),(1029,1116998272918937664),(1032,999913480378720398),(1034,131957099716638),(1036,15704998011),(1037,1040432130981970062),(1038,126457662529566),(1040,5905842206),(1041,1053928081825734717),(1042,927847088032440384),(1043,1040432681274704047),(1046,68725584248858),(1052,72543740508641409404895374),(1053,72544220182542367950495883),(1054,131955691233424),(1056,8523395675534191108231),(1058,517946946456313882),(1059,1035927975893524519),(1062,136351656673399),(1064,1116994974384054330),(1065,33249407921889691792883726),(1067,136347294523422),(1068,481918149437243418),(1069,563012083009683516),(1071,53199193063047703353057306),(1075,8892357580805304344770),(1078,517946396499173414),(1080,90),(1082,4464643520833666670617),(1083,128656685785135),(1084,1245217),(1085,127007486197902),(1088,58639802126322834567553158),(1090,508966136822898735),(1091,563014831990071358),(1092,7084387452663326171179),(1095,563012081935450129),(1098,126456722931745),(1108,37783433278374451018612767),(1111,1867947),(1112,127007620407462),(1113,4464404833902378024992),(1114,1572927),(1117,869298094524833945),(1119,1117005967486820430),(1122,355810211233259542),(1123,8892384612848361922736),(1126,463901001410535438),(1146,1053955575388168256),(1148,8191286724913869807751),(1151,102264246067216),(1152,126456320450662),(1155,128656685785178),(1157,74962256293719262832951494),(1159,563017029738184778),(1162,1080990366889271354),(1163,74961592125354319019557047),(1166,1116994972370542650),(1168,508950193568473105),(1172,127008090243279),(1176,8633913958155342544954),(1179,279240771163602966),(1181,549489738181656602),(1182,123617277192009961460531234),(1184,4612167953620597465117),(1194,1179681),(1197,7158129430352400441490),(1203,16174817326),(1204,128658296504431),(1210,1040453574210281607),(1212,1040453574210011271),(1216,1818747),(1218,1117024664487215270),(1219,62128313196576),(1224,15772401851),(1231,9224457533572756660429),(1232,1121521666105114818),(1234,1080990362393010288),(1235,1121523865061171353),(1241,37783396511001387219771424),(1242,680077630741143578),(1245,127558852821199),(1249,4612230989720588820512),(1254,1121528813870244045),(1255,8670969628123868012742),(1260,127007485812883),(1265,1117019163908300858),(1266,136355549880537),(1268,116009685147786),(1270,1053955574717079606),(1272,1117006520397512823),(1277,579423041480217957366827696266),(1278,1026934524561440903),(1279,3947895998188370518033),(1284,122407096840658888262115334),(1286,563012081935835168),(1288,927841586246377526),(1291,1085463728873414798),(1292,8634112134683976319087),(1297,8486322025257252274310),(1299,896312544523829383),(1301,1085463728604979342),(1302,70730351734181270345859210),(1304,1053968769125048378),(1306,102262903136283),(1307,114363102011527),(1316,7158124910807975280774),(1319,127008761307302),(1320,8523413689381267292294),(1323,1117024664419237999),(1324,127558852665510),(1327,7158165463545855164550),(1328,1130528314731618442),(1330,563012083009675324),(1331,927847080649941007),(1333,113255603879968),(1335,105559022370848),(1336,12886081569),(1342,30),(1343,1523770),(1349,563008783400951834),(1350,127008760971335),(1356,136349643128921),(1357,100617260753031),(1360,1278045),(1369,1062978720112394410),(1372,932325396946477086),(1379,131957033476281),(1380,761886),(1381,12483256350),(1390,101167352037529),(1392,1121502422637977753),(1394,1080977172481056822),(1396,508963937866612783),(1397,927841582420713487),(1399,8855473063568490938479),(1400,106115288473654),(1401,4612235521359776063548),(1403,4058576456583313965070),(1407,1053944579198673062),(1408,9261323982526869790862),(1416,932341339932188702),(1417,125357346119822),(1419,1884262),(1421,2031736),(1423,16174817455),(1434,227),(1435,9150666051479267631279),(1441,1012654900665982928595003260938),(1442,15772278971),(1448,1126025263718940826),(1450,85222285762590),(1453,102816686727315),(1454,100615447625752),(1456,1040432681274720431),(1457,114363102478478),(1462,1917034),(1465,1687630),(1466,549472143847800858),(1467,128658296397871),(1474,3948017612972643278879),(1481,44130884320813096521424910),(1484,33249260316405857410867214),(1488,122406174417886809864421391),(1489,4612194984015327404091),(1490,16645005529),(1491,873792346222944394),(1502,4464648029931456340016),(1504,644064778452729887),(1508,837770698042949747),(1509,932341891634380939),(1510,932345739992227975),(1514,562985691509096480),(1517,4612230989720387510304),(1520,292768064666468384),(1522,4612194960923368480800),(1524,563016481593057340),(1525,4685689757393031021134186086137887),(1528,3357663238224448061471),(1533,16643981405),(1534,1826894),(1535,136347495628832),(1545,932341341542989959),(1551,126457662529583),(1552,1002758937318736161087940681743),(1564,131955220668463),(1569,9664438288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577777 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27636e809d0db1 0x4641be87510145 0xcf43d0835d06b6 0xe3c1c283f50572) (w 0x12c023806f0416 0x10601780210082 0x1daa051c7c30249 0xe141fa80a301de)) (q (w 0xdb4204837d071e 0xcf43d0835d06b6 0x1bc02083f50572 0x84025830b008e) (w 0xe140208a5f005e 0x8604d82b9071e 0x1f1a020c7c10cd1 0x11e04183270036))) (q (q (w 0x82051c69f0d39 0x15f436540218732 0x123c39640ef8fd2 0x1dec37b41198e62) (w 0x4a63c9869a824b 0x4b62b881cf1601 0x193430583e90c9d 0x4f402b828f0ca2)) (q (w 0x2b41d780f1025a 0x31c01180030256 0x2b2409440578136 0x3c4056810681e3) (w 0x26c01080c70256 0x15c334899107ea 0x8c3cd833f107a 0x84193801b018e)))) (q (q (q (w 0xdec1bf82cb0136 0xe3c1cc85af0d32 0x4cc07f405787ea 0x190c1ac867081e3) (w 0x6c5a281070cd2 0xcfa07fc3f5064e 0x3fc33f830b065e 0x3fe1fa83270036)) (q (w 0x104c1858793066d 0x3fe1fa80ff1592 0xcfc021803d01e1 0x1f24209403d8616) (w 0x3fc53886b3007a 0x26c0568057017e 0x16bc34c837b06fe 0xf61fa838f0732))) (q (q (w 0x264418085f30ce1 0x19c202bc14d08f6 0xf5402b85430986 0x2e9c209867f0fc6) (w 0xfd41b382b9017e 0x293c2bc40578136 0x6c53084711826 0x15c427e82f7064e)) (q (w 0x28dc1ae8023067e 0x26c01e8057018e 0xb2c4f480210cda 0xfd41c783990d32) (w 0xfd401e87830b5e 0x28642ea40238732 0x19343c7865c807b 0x8c0b880ed0042))))) (q (q (q (q (w 0xef202bc3270036 0x10944f480271162 0xae41cc838f0bea 0x97c1ca402787ea) (w 0x17543fb89a714e2 0xbec4dd84d509b6 0x21ec1de804d0096 0x10941fa83270036)) (q (w 0xae41b687a110ce 0x10f4257404b805e 0x19a439984cd0872 0x31c02580591622) (w 0x205433080270006 0x6c1b688670f42 0x19340b8809b064e 0x17d41a080230042))) (q (q (w 0xae402b8399071e 0x197a025c02f07ea 0x2f2a026c3410422 0x2c441fd804d0736) (w 0xacc014843d14a2 0x12c2048a4f086a 0x26c15c80570bea 0xe641c783f50042)) (q (w 0xbc00640298046 0xe3c1cc82b30097 0xfec0da404d87ea 0xc9c00d804100ee) (w 0x17e41fa839902e2 0x8c204804d149e 0x23e401e40418042 0x17e40b883270036)))) (q (q (q (w 0x84204804d149e 0xe6434c82cb061e 0x10401183f5071e 0xb641cb403d8136) (w 0x1f2405f812a8083 0x6c2248086809b 0x26c056804d064e 0xa4011839907ea)) (q (w 0xdb415c84170096 0x1e42014c02f007a 0x6c01487ed1432 0x5c4010809b064e) (w 0xdb402580270046 0xed43cf401b807a 0x8601783f50726 0x8e35c83f90d5d))) (q (q (w 0x9e29f80ab09c5 0xa62a387c90389 0x127c15482770f79 0x19ec09981110cd2) (w 0x1fb411985c509f2 0xbc325403d8066 0x12c05f803c809b 0xa45b9403d809a)) (q (w 0xf40e98a7d000e 0xbc088804b015a 0x2c5c24e8b988053 0xbf459a805d149e) (w 0x19b453e86690a8e 0xcc0db81cf03a6 0x293c101403d805e 0x190457882fd166a)))))) (q (q (q (q (q (w 0x19a40178219015a 0x444014803d009a 0xf61ea854c8053 0x233202bc02f115d) (w 0x4458b800700c2 0x74c334802f0cda 0xc5c25d81b7039e 0x15c5598309060a)) (q (w 0x1c32030c4870066 0x12ec0e78669093e 0x11dc182831716e6 0x1c58d86310cfe) (w 0x340088287166a 0xbc2438033115e 0x1552006c0611322 0x18400684530c2a))) (q (q (w 0xbc168400d8596 0x26e01783b880c3 0x242a055c02f0f5d 0xbc3cf40f1805e) (w 0x46017801081ff 0x1162003c02f000d 0xbc4d04107805e 0x4a601786a28223)) (q (w 0x1e72095c02f13f9 0xbc345412d805e 0x4ce017838c825f 0x2d4209bc02f10cd) (w 0xbc2e4413b805e 0x56601787a4828b 0xa120c6c02f0de9 0xbc589418f805e)))) (q (q (q (w 0x69e01782e4832b 0x11720dac02f0f41 0xbc32441d3805e 0x7a6017844683ab) (w 0x14620f7c02f0639 0x9c270402f805e 0x24a400d803a804f 0x2734105c1110407)) (q (w 0x84602c82e8841b 0x7520cec19d053d 0xbdc29f840d133e 0xabc48741d58406) (w 0xfd40d442138562 0x80c35281d28353 0x74e1fa853f081a 0x8a603c82e101fd))) (q (q (w 0x1c4a095c0790255 0xf2a109c6ff0426 0x20c109423587aa 0xa2434081688427) (w 0x2415c82b507be 0x38408441698576 0x2bc5a1424d80ca 0x150c20442518426)) (q (w 0x45c4da425f8a82 0x15ac079860d0b5a 0x34c20986750852 0xcc45a80e901ce) (w 0xa4208bc00703ce 0x16433d84131492 0xb9c1ae807a83cf 0x9e61fa887b0fce))))) (q (q (q (q (w 0x1752142c35d146d 0x15e2143c4cf122a 0x1f644e742898332 0xb7c1d2809b051f) (w 0x2cc31080010076 0x1b0c3858199015a 0x1754354819d010e 0xa2414982590332)) (q (w 0x21c61089368077 0x23d42f0419d8426 0xa4626788868513 0x21ea100c4cf0401) (w 0xb7c2de4299945a 0xabe33b86f28553 0xac610183bb0ed5 0x1aa2159c21d0bbd))) (q (q (w 0x26942f042c78b5e 0xb2e26784888593 0x15fa166c5af097d 0x802167c6dd04d2) (w 0xb4627e86dd03be 0x24da16cc5450ae1 0x133c0d142e5899e 0x67e267819e8347)) (q (w 0xa7a0d2c4cf0349 0x133c5f0429f899e 0x21e267808685d3 0xa6a084c4cf0211) (w 0x133c0ff429b899e 0x816267820483ff 0x18aa17dc4cf1165 0x133c2b342fd899e)))) (q (q (q (w 0xc26109858c85ff 0x16d2186c2130b1d 0x84c3fa430f8426 0xaf610982bc862f) (w 0x4d218ec2130b0d 0x84c5044135899e 0xc8626789c2863f 0x55a09fc213027d)) (q (w 0x84c0f041578426 0xcbe1098ba083c3 0x36a06fc21301bd 0x84c18a40db8426) (w 0x65e1098196862b 0x7aa0e2c4cf0389 0x133c12d41eb899e 0x486267812084b7))) (q (q (w 0x62191c2130645 0x133c22240198426 0x56e267815a866b 0xec219cc4cf087d) (w 0x133c28b43598426 0xd7e267863686b7 0x9ea1a2c2130689 0x133c262427b899e)) (q (w 0xd9626783e486c7 0xf821b9c4cf0c5d 0x84c2b9437b899e 0x84e10983cc86fb) (w 0x1b32150c4cf0541 0x133c429437f899e 0x576267815c870b 0x2721c6c4cf0f99))))))) (q (q (q (q (q (q (w 0x133c126409d899e 0xe3e26787bc849b 0x67201dc4cf0075 0x45c3ba419d899e) (w 0xe4e25f85e0822f 0x19a21ccc0ad05c9 0x16dc03b86610076 0x18fc096803506e2)) (q (w 0xebe03b85b686e3 0x8ba020c1f70081 0x4740e2422f87ea 0x7161fa839a823b) (w 0xd21cdc56f08c5 0x1b721d8c2030ef2 0xcc0ec43b99262 0xf363b485e0877f))) (q (q (w 0x1d7a1ebc5f90bc1 0x1b0437886db17b6 0x20642f043df8ec2 0xf96056808687c3) (w 0xfa63ac87bf06fd 0xdfa1f8c53f09c9 0x86414d441785ee 0x107e18785ce883b)) (q (w 0x12443b3442185ae 0x10a602c81088847 0x10d631388a90c31 0xdea21cc8770bc1) (w 0x1dcc2f0443f85ee 0x29401885b6888b 0xc609880cd01a2 0x29610e80b305a1)))) (q (q (q (w 0x4b2066c4090561 0x1b72068c2d1015a 0x1802098c503108a 0xeec01b805b0062) (w 0x42417280ad01be 0x86c12c858b0d12 0x7dc34487410432 0x98c05286210a06)) (q (w 0x4c4149875304ca 0x222437840318dba 0x19ec24885b6814b 0x5260a9814881bf) (w 0x1c020a9c52b0bc1 0x126c20b421b8516 0x2a6c00981488527 0x13ec148407180e2))) (q (q (w 0x38c03686e685a3 0x1244398444784d2 0x108c39344498e2e 0x1efc24d844a889f) (w 0x108c2ac444b8ab2 0x1b2211c44907aa 0x10a440d44598d0e 0x77c43a445d80ae)) (q (w 0xbee13482fa88bf 0x7fa231c0e310e1 0xa940d7821902aa 0x2114125826102f2) (w 0xb2c1fe41ff83be 0xa9609780708497 0x1b8448e844d0c21 0xa7c0ba851087fb))))) (q (q (q (q (w 0x113613e85e082eb 0x1c72232c6350bc1 0x37418e4471882e 0x119626c8464863b) (w 0x13ec3ac81ef0ed9 0x18cc3b380f309ea 0x11de5fe898708ca 0x3f41f783c50211)) (q (w 0xc5425643c5868e 0xb5c2574315865a 0x17341568315029e 0xf4c1be82bd0b36) (w 0xd1c1d683a907aa 0xd1c1f783c500d2 0x84e10982e4829f 0x6dc0d98163162d))) (q (q (w 0x1640358669029e 0x53e27a84fb078a 0x42c1e980650425 0x84c070831c8427) (w 0xeb41be859b055a 0x1a405880868427 0x2ff423284fb0426 0x11dc0798a7d09b2)) (q (w 0x84e1f783d50d2a 0xc8c126825105c9 0x2ff423b82130686 0x1a4043424d94fa) (w 0x38406e8251061a 0xd0c1918a7d049a 0x37623b8bfd0426 0x1a2434181ef0d21)))) (q (q (q (w 0x29f423b814f01ba 0x13d427d8bfd09b2 0x13f433680f308ca 0x4e206ec0f308ca) (w 0x37443840e182c6 0x1ca401e874c81bb 0x18d406e841b0832 0x411880e081bb)) (q (w 0x28340f7862081c3 0x2ff407086190c4e 0x105c30e40e181ba 0xe7c0508328829f) (w 0x1e8c3eb83bb05ea 0x53c00080c10462 0x13641fa80f301c2 0x137c08540a181ba))) (q (q (w 0x38c36540e184a6 0x13042f0410b8dd2 0x53e05084d90c6a 0x4060812f0fdd) (w 0x4d4312414f829e 0x3cc050814f0c32 0x1d8c33680dd09b2 0x28626c863501e6)) (q (w 0x255206ec1c10cd1 0x324000804d039a 0x21e405040018142 0x2b2c2f040018002) (w 0x2661d980988143 0x19b2079c4fd06c9 0xd7a0a7c033071a 0x9ec33442138926)))))) (q (q (q (q (q (w 0x94e079866c849b 0x1782156c52f0ec5 0x13f422242bd8fee 0xbd600085a885af) (w 0x15c218ac0df0bc1 0xf54438431d8002 0x1d1443c43298d2e 0x6e00d8314865b)) (q (w 0x171c00d884507e1 0x1904014823f10b6 0x38c1558007166a 0x130c53f401b94fe) (w 0x2c6c3f984e28053 0xd9c1ce83bb174a 0x7c59a801b0052 0x4443881ed0d2e))) (q (q (w 0xcb41308a7d0096 0x19b408680010652 0x43401f88790066 0x1a5c29782128037) (w 0x19b429388711636 0x6c0e686690066 0x139201fc87915c2 0x19041b1410d89e2)) (q (w 0x43429f88bb16da 0x4bc59a869707aa 0x444388505029e 0x149c53e804b000e) (w 0x19a443c803f14fe 0x2db201fc01b039a 0xa41b383f10dbe 0x21c407183d5029e)))) (q (q (q (w 0x7c53f8527166a 0x29f400881ed0d2e 0x19a401f826104ee 0x6e019801b039a) (w 0x6c112811514f9 0x4b401082028037 0x4c3e486528043 0x2552014c009001e)) (q (w 0x4173401b8036 0x4364f185e0807f 0x80a08ac0410bc1 0x115c3b6414f874a) (w 0x84e248813483db 0xabc112c48f0bc1 0xdb42778026847f 0x9de03a8668804f))) (q (q (w 0xa4e3ca82931129 0x19a200dc01b0191 0x4cc1d140c983a2 0x27ea099c0010742) (w 0xe001884105c6 0x820b3c4e702cd 0x20c2f042ab9782 0xb9e299837e85c7)) (q (w 0x178217dc2fb0ccd 0xdcc412431593da 0x2f52194c5610cd2 0x9a4090421d843a) (w 0x58621e8160865b 0xd7e35b89410c59 0x8120bfc17f05d1 0x284435f420582aa))))) (q (q (q (q (w 0xadc0a4847a85d3 0x89433041498026 0x12543af43638cba 0x125436043738eae) (w 0xe363da85e086fb 0xe7e361848f0d7d 0xdba1d1c5e70bc1 0xa44371436f815a)) (q (w 0x1d9c24687608753 0x5762cf815c875b 0x68a1e2c1b10cd1 0x63a127c1a5049e) (w 0x1640ad43f182c6 0xb9405683f106c2 0x1b1a0adc0d709da 0x56c40586c90796))) (q (q (w 0x49c2ad8aa101de 0x1ac14640ef88aa 0xe3c09380ef0cd2 0x164515858081df) (w 0xf1c19381630516 0x11439a82070dc2 0x49e17b85e109ea 0x9bc2f681d115fd)) (q (w 0x3640b185af0db6 0x28aa0adc45501c6 0xbf42f6810900b2 0x2132103c85102c6) (w 0xa3640586c71366 0x28ac2ff8c431709 0x16bc084805900be 0x56c103828d02c6)))) (q (q (q (w 0x26a0adc455024e 0x9bc0fa85ed00aa 0x3042d786db0606 0x141c2ab801d04c2) (w 0x28d436786e107aa 0x34c08580e301b2 0x424000855b064e 0x11540ad866900d6)) (q (w 0x6c1c7812701de 0x9a420e802e80ab 0x922077c7370da6 0x6ec0dc83eb0642) (w 0x16bc397817b15ee 0xf74077866900d6 0x1cdc134850707b6 0xe3c39a86d30cc6))) (q (q (w 0x49c02a84070dd2 0x3be09a86e080ab 0x1bdc36383e30ed9 0x121415281ae824f) (w 0x1b120adc16303a2 0x47405683f100fa 0x56c0b183270bda 0x16542af407d8db6)) (q (w 0x1b20adc0ad023b 0x11720fac55d17f6 0x19a403e820781c6 0x5d203ec497093e) (w 0x144c13882730756 0x1b8c27483d515e6 0x19bc36586e10472 0x15842ae84a1084a)))))))) (q (q (q (q (q (q (q (w 0x21b40b7815c82eb 0x21141328263053e 0x1d3436481df043e 0x157403683d50d2a) (w 0x576071849f0ac2 0x5d407181f508b2 0x1542ae842500fa 0x38c093407d8036)) (q (w 0x1e5c5f58050824f 0x5be33484ed0b5e 0xc9c0b785af07bd 0x1f402a849f092e) (w 0xb2c35c40558036 0x154438407d84d2 0x5be17b844d00ab 0x1db407dc0fb0405))) (q (q (w 0xfe41d4417589ea 0x1c9a0b7c16f02ea 0x1b4439286b717b6 0x2cc31241758dce) (w 0x7d638882e50136 0x9a45f588450d6d 0x1b4421d87270652 0x3ec37142498dce)) (q (w 0x1540b7824901f7 0x24c5f5866884df 0xd743498108851b 0xa965f58696853f) (w 0x19a4049829f0945 0x416f80e3054a 0x924137856109da 0x273a14fc05502de)))) (q (q (q (w 0x26e1da809b026e 0xa9600087150c4e 0xf8c372809b0c25 0xb7c336845f054a) (w 0x26e00085610406 0x10f42ed853b0df1 0x77c52789bb02aa 0x26c1d2866d0812)) (q (w 0x9bc07181270406 0x5bc2b08249053e 0x51c527409b80aa 0x15ec1ae880082df) (w 0x1564283426f8002 0x9a4392828d0e4e 0x1b440ba86e70e4e 0xfec40d405580aa))) (q (q (w 0x3ec02a417580ee 0x10040ba814c81f7 0x128a072c00101ca 0xd20bac00105be) (w 0x5d409b836d0732 0x29c2f7429f81c6 0x26c14f80548643 0x2f040d5409b81f6)) (q (w 0x402a809b0d9e 0xb7c11780e480ab 0x6c02a88708137 0x1b8410986dc80ab) (w 0x14a072c6d30da2 0x13d416e40fb9872 0x3040b1811c8427 0x261c07d8a990cd2))))) (q (q (q (q (w 0x1c5c39a8731068e 0x1d9a08ec00105ee 0x19a45f5876d0426 0x1782109c2f717e2) (w 0x154109827d0492 0x154072811d05ee 0x1b4416e86dc81cb 0x12441bb411d808a)) (q (w 0x4d2109c0450eca 0x154212821302ba 0xf8c393413585ee 0x47407181350d6e) (w 0x47602a82f701ca 0x178209ac4910669 0x394022811d0892 0x2e2072c2f700aa))) (q (q (w 0x96c10c8539017a 0x124c2f38669029e 0x13d436e86cf01de 0x76441340b98dc2) (w 0x15405c86d2817b 0x20e205cc0e505ee 0x1692077c0010852 0x2f04096887b0616)) (q (w 0x13d439a876b0812 0x47605c80e500aa 0x96a0aec28d0ecd 0x86405e41d9829e) (w 0x11bc2b840bd83b2 0x2f4109c0751036 0xd942498669166e 0x39417b805502ba)))) (q (q (q (w 0x2e6000811d0172 0x96a05ec11d06c9 0x2f2410c811b02b6 0x46e00082f700b2) (w 0x1cc408d83bf0365 0x19a459b821302c6 0x2e439880bd0926 0x40728055023a)) (q (w 0x9645e080d08173 0x39402a86c30dba 0x8e412d40bd8172 0x11405e8127029e) (w 0x34617b80e50172 0x1140ec821f0cd9 0x39417b80bd01a2 0x87c0ec40bd8172))) (q (q (w 0x2f439a87310d72 0x11407282f700aa 0x1bc2db40b98172 0x2e600d80b8817b) (w 0x34617b82dd0dcd 0x117c30984290041 0x1b2c08584ed0d62 0x19ac379801b01a2)) (q (w 0x2e602a80b90dee 0x1784068c555097d 0x2fac3b340e58002 0x18fc08dcbf10cd2) (w 0xe0c39882cd0bc2 0x2e402a87210dba 0x261426b8570823b 0x40b181278fde)))))) (q (q (q (q (q (w 0x56c060854882b7 0x1b841a380fb0cd2 0xfc20adc55b0da2 0x2fc407e866900b2) (w 0x16bc3af41b38606 0x158439283470366 0x19a45f587608427 0x15841a380fb0366)) (q (w 0x56c10985af0ab6 0x78c18485aa8493 0x18c2a58bbd011e 0x1c7c1f886690382) (w 0x1f3c02c80170b5e 0x84c12486790516 0x214200bc1f702b6 0xdac07c40638f9e))) (q (q (w 0xf44032830d0b82 0x1d7c18185f301fa 0x18c2d780b7016a 0x156c2b086910d8e) (w 0x18e42887eb068e 0x2b41d2876f0741 0xc0c4c380010f9e 0x18c27c85af0d82)) (q (w 0x5e00b87eb10a2 0x49a031c29d07e1 0x19a40b18063015a 0x1cd433184df01f6) (w 0x5e000855b002e 0x394031c5af1031 0x15405c811d002e 0x1b4407a8120802f)))) (q (q (q (w 0x2b409940658dfa 0xb7c14582e500b2 0x19c2047c6dd0a06 0xcf410785ed00e6) (w 0x19a4029834106a2 0x8bc2de840d0136 0x20c370820305be 0x16ba05ac0010ac2)) (q (w 0xaa410140b78172 0x2b402c812c81cb 0x23c05a81250bba 0x3d602a80b9002e) (w 0x5d433483410119 0x2d405b80f50136 0x5c05c8055011e 0x17dc039867e811f))) (q (q (w 0xd041a8820f067a 0x26c000866900a6 0xb7c11785bd081a 0x23c39a87310406) (w 0x20c05c80550ac2 0x57436e4073802e 0x16bc04d824c811f 0x20c05c8055011e)) (q (w 0x1782047c073002e 0x16bc1c6409b875a 0x23c03980830172 0x2c063407380aa) (w 0xc09680210532 0x3ba001c00100ea 0x7d4363402193e2 0x5d41a08357011a))))) (q (q (q (q (w 0x18fc01080030cd2 0x198c071820313e2 0x27c410185bd081a 0x5c05c805510a2) (w 0x1541d1402180e6 0x23605b88190042 0x20e4056807906e1 0x80c16f80030f9e)) (q (w 0x154000803b0cd2 0x8403980170172 0xee04680b71032 0xe9412d82ab0c1d) (w 0x1cc00b803b0406 0x23405b88190042 0x1ce03c83ae8077 0xcd203cc40d01c9))) (q (q (w 0xec03c88190f6a 0x2e402a80170042 0x11e200bc01b0f5a 0xf741f7402188fa) (w 0xc8c1a2403b8686 0xec111859100ab 0x2363ee86b680f3 0x422047c4010cd1)) (q (w 0x21442f040b580d6 0x96410f81ec816f 0x1b8451882a08173 0x3d600b83cc81df) (w 0x1afa07cc001070d 0x1da414340fb86fa 0x4042808a823b 0x3d617b80f4810b)))) (q (q (q (w 0x1efc13487f30b05 0x5c07a844b0a5a 0x1f140db885e824b 0x38c145805904d2) (w 0x1b843b687730e6a 0x5c3ab849d0cd2 0x12840cb83ee824f 0xf5428983ab074e)) (q (w 0x1b543b480850472 0x1b6424e866909d2 0x1dcc00b86e30da6 0x4ce07a812708c2) (w 0xe6c23d81790b7d 0x17cc3048301074a 0x1d4142816c82b7 0xc3c0a881c70c0e))) (q (q (w 0xf440ab85150756 0xa040db815b07a6 0x8041318265015a 0x1b240ef821f108a) (w 0x1a5424e8669010a 0x1cdc3ac8a350e9a 0x1dcc00b87690822 0x4cc09280f5024e)) (q (w 0x4062808a82af 0x3141a9807c818b 0x49c3b9801702ae 0x1f6099812501ea) (w 0x1d9a062c7730239 0x1dcc3b48759044a 0x1da452b85e081eb 0x49608c85e0823b))))))) (q (q (q (q (q (q (w 0x5c08e876906a6 0x1dcc00b80c501ea 0x25a4150407d80fa 0x31600b807d0eda) (w 0x1f43ab837305cd 0x3e433440f5802e 0x178407cc09716ee 0x3ee5ed80fa823b)) (q (w 0x31407a811d0bc2 0x1f407787730ed2 0xe42e1407d802e 0x5c2d183cc8073) (w 0x1f437c40c580fa 0x3d603e810a81df 0x182418982eb03c1 0x9b41b4803d07de))) (q (q (w 0x1ac40ef82471276 0x168c36583d5010a 0x19a4247849509d2 0x3d437486ef093a) (w 0x1f406286f701de 0x5c086403d802e 0x2160f5872c80fb 0x2064062c03d0b5d)) (q (w 0x3d62aa881881df 0x40da881100c1 0x1f6077807c823b 0x3be00085550949) (w 0x3bc093c7b90bc1 0x1f603e803d002e 0x5c03e81eb0eb1 0x1f3a031c03d00c6)))) (q (q (q (w 0x9a400f807d86de 0x1b8439a80e300c6 0x3be00b801f024e 0x212086c01f0219) (w 0x21600f810d01c6 0x13dc396826900f9 0x21400f810d0bc2 0x49c00b806301de)) (q (w 0x19a2031c01f002e 0xf42aa407d979a 0x403180171462 0x18c2d78968810b) (w 0xf2201ec017007a 0x127434f40ef84d2 0xf2435c410d8ac2 0xdcc07c80fa824f))) (q (q (w 0xf40318017018a 0x1bec1fc403d810a 0xa8c36586e9018a 0xf600d8017007a) (w 0x5142f0406383de 0x31627e8334810b 0xf1a07cc76315c9 0x1d9c36e80fb97d6)) (q (w 0x1943904133868e 0x4ce26f813300cb 0x1b4c0a2c7850dc5 0x46e08d873082af) (w 0x1cda0adc207078d 0x46c0ad8701065a 0x196099806502ae 0x1b4c37182ad0d5d))))) (q (q (q (q (w 0x55e3b186c88237 0x55c3c280c50d71 0x18c00f806501f2 0x31625986d080cb) (w 0x2fac33485750bb9 0x3ec3b040f98ece 0x1f1207dc5af0366 0x1c9a06ecbeb01ba)) (q (w 0x51407c80dd01f6 0x1cdc196873081bb 0x4cc06e86d30e02 0x20b206ec06300ca) (w 0xd1c3b385dd0656 0x16bc13f40f981c6 0x3e42ac872704d2 0x1b02062c4df018a))) (q (q (w 0x9a41ea885b0b5e 0x1f3a07cc6c90d86 0x3ee1488bd503f6 0x189c1dd83190741) (w 0x2b42d780b30ec2 0x1c9c00080fb0f9e 0x3140a280f901f6 0xd3c1ac40f9803e)) (q (w 0xf6c3c482690afe 0x1cbc23f83ef07ba 0x7c28081350b5e 0x1b4c3988729007a) (w 0x3e438b87370d72 0x18c032801f018a 0x1782031c0dd007a 0x65433440658e46)))) (q (q (q (w 0x151c0e8804c818b 0x38c17e83c7009b 0x1cb206eca7f16e6 0x37403180f9882e) (w 0x4ce1a4804c81f7 0x35a061c0c30c05 0x2a408480d30202 0x13403f805f027a)) (q (w 0x401e85710b26 0xeec0168214809b 0x86403c86190182 0x6e45ea87290cfa) (w 0x1ac0bd8af70376 0x129c061804d0cd2 0x1b4c39b8717003a 0x18c07d85af0e5e))) (q (q (w 0xfa200ec0dd007a 0x165c4d2404d803e 0x7c02683d50bc2 0x3e400e806308e2) (w 0x2834371404d80c6 0x2a602685ae80ff 0x1fe368807f0db9 0x1a5c1ea85970ee1)) (q (w 0x15645d140c380fe 0x30c38f87210e4e 0x1fe00e80a900fe 0xc5a054c36f05c9) (w 0x382061c0db0882 0x2a2034c06905aa 0xf741ed80690186 0x1cdc13483ef08fe)))))) (q (q (q (q (q (w 0x137c38b87310da6 0x7c396867d0e52 0x13403f85af0e5e 0xf5a00ec063003a) (w 0x13600e8063003e 0x7c034c3970bc1 0x2a619285e080ff 0x14fc1fc80ef0305)) (q (w 0x7c02680a900fe 0x60a026c01d00c6 0xfe421882c10a1a 0x7c02680a900fe) (w 0x188a00ec01d00c6 0x1ea42d4404d876e 0x40048013100a 0x18e3e788708027))) (q (q (w 0x13aa03fc06b0709 0x10cc119818f1782 0x15c4265851f0a46 0xe741d0807f0cd2) (w 0x45b680ad0066 0x13ac286862680ff 0x2db4019807f0776 0x16bc05981fd16e6)) (q (w 0x7c53f85e100c6 0x6c4025819080c7 0x1640358669039a 0xc0c49080fd0c0a) (w 0x18fc1a385af0ebe 0x115427c87eb0cc6 0x1782031c0630066 0x18e000806301ea)))) (q (q (q (w 0x1b2203fc0330ba5 0x16bc3608303105a 0x18c06c86b70d72 0x8a031c0f30066) (w 0xcc33640238066 0x1fc2031c0630153 0x185c11983bb02ce 0x13f400f80ad0166)) (q (w 0x30e00086d103be 0x184206bc14d02dd 0xeec02c84eb0516 0x2b40598203025a) (w 0x80c1d983bc81b7 0x37600081ab084a 0x5d2070c03304a5 0x80c1d2809f0682))) (q (q (w 0x4b406c842881df 0x1fc0198063015a 0x754376812880ff 0xcc29481710eaa) (w 0x1784079c2df0406 0x198a07ac06301c2 0x18c07a803301de 0x18c01980f3016e)) (q (w 0x36c03f40b781c2 0x21c03180b70066 0x4c10581d700b2 0x18c16f80b70066) (w 0x1f6c36840638002 0x1574264803480ff 0x2fc06b40b78ac2 0x1d417c40bf8176))))) (q (q (q (q (w 0x35e101887b0fce 0x2b44f2820514b1 0x19b420181df016e 0x158401982030ed6) (w 0x153c37140b780c6 0x1b84369814f0dba 0x1ca05bc063016e 0xc24688390022)) (q (w 0x394206875d16da 0x18c019820305be 0x231a05bc001016e 0x10240e280db8fb2) (w 0x3860198203074a 0x1ec0c6846b08cd 0x10ac1bc800b14a2 0xcc09680350762))) (q (q (w 0xd600082df0406 0x1cd430c85890e6d 0xf5411082a481df 0x3bc2f9820117f6) (w 0x12c13c80bf0602 0x15841378035015a 0x19b40ef80e105be 0x2dc03180330406)) (q (w 0x2fa070c0b7163e 0x1b8c27483fd0096 0x15843d58b6d006a 0x18c019866d016e) (w 0x2c7c07086e10d9e 0x74c5b64035816e 0x36a05fc0330f56 0xe9405f81cf0aaa)))) (q (q (q (w 0x18c05b80350406 0x127c53540358002 0x2de01a80630cd2 0x120c05fc04b0cf5) (w 0x437e800d00c2 0x2dc1d286a112f2 0x117c30b8237015a 0x21dc36886b70e4a)) (q (w 0xcc334849f1872 0x401a80630ac2 0x1c840e48726801b 0x15741c5842300da) (w 0x18c01a844901c6 0xac05d80be816f 0x22fc49d8367073a 0x2dc1d2842300da))) (q (q (w 0xd4224855d01c6 0x18c03f800100c6 0x360068b1f006a 0xb32015c5af10ed) (w 0x340158669163e 0x3c2006c063006a 0xae15d82bf056a 0x188201ac00105b1)) (q (w 0x1edc24680cd0f96 0x18c3da8b6d0bce 0xe9414740b78066 0x80c16f80130416) (w 0x40068033016e 0x1b406182e4816f 0xcc046855d0846 0x18c05b844901c6))))))))) (q (q (q (q (q (q (q (q (w 0x18c05b807f001a 0x2ee205820c816f 0x185a05fc00d016e 0x1adc11b80b30b32) (w 0x2fc4b38033093e 0x3403180b708a6 0x2de03182c70167 0x1dc24680110b6d)) (q (w 0xecc0ac8b6d0452 0x18c05b85550406 0x34400080b3001a 0x2de00080b300c6) (w 0x21da05fc00d0176 0x30e00086690aaa 0x2fc06181cf05e1 0x18c00680b3016e))) (q (q (w 0x73c0ff400d8036 0xcfc5138a2280c7 0x45405440b38002 0x2de346800d0f66) (w 0xcc05fc5f908a1 0x405b8555001a 0x3407181190187 0x4ac0088aee819b)) (q (w 0x20ec1728747015a 0x2dc06680010e8e 0x452061c00d0186 0x3408a40cd8d4e) (w 0x36e3bf811c81a3 0x33600680c30199 0xcc00686a7017d 0x1ae4575828a817f)))) (q (q (q (w 0x17ac02c80da81c3 0x26407083390212 0x14fc35a80230f72 0x1a9c05f866901b2) (w 0x33405b80c3001a 0x692011c0010066 0x240204cc105108e 0x90412180990302)) (q (w 0x2d438b40998a7a 0x17406d88fe816b 0x142405a810900b2 0x14dc056880509d6) (w 0x1a9c01180990a7a 0x3405b80c30cd2 0x26417280010066 0x30c35386690066))) (q (q (w 0x8c35d8023001a 0x362011c01b0066 0x2c7c011405d8066 0xd7403a84bc8133) (w 0x1eac06840758002 0x17aa02ec05d016b 0xcea053c669014e 0x164575835d0b76)) (q (w 0x1b24053828b0002 0x19a405a805d0d72 0x8c0198b6d0132 0x104031802280bb) (w 0x1742aa8463001a 0x1782011c0a90002 0x10433480638112 0xf5a04cc00d0046))))) (q (q (q (q (w 0x155433486bf093a 0xcc00680230132 0x260400d800100ba 0xe5c14340238002) (w 0x1760118033001a 0xcc011800d00d1 0x19a458f805c80d3 0x3436c8069093a)) (q (w 0x3600089810046 0x26004800f0291 0x1ecc011c8190229 0x360068a7c80bb) (w 0x17b2034cac90b2d 0xa4435c40998386 0x2a635580dc814f 0xe8205ac01f0229))) (q (q (w 0x419b40b78002 0x30e000839c817f 0x16b2066c0010905 0x440240d18002) (w 0x2ae00080aa81b3 0x3fa06dc001122d 0x44ba40e18002 0x3c6000878081df)) (q (w 0x22a079c0011321 0x441d408b8002 0x3e6000838081eb 0x75a07dc0010355) (w 0x402740fd8002 0x600083fa809f 0x197424780410141 0x62433440a18cc2)))) (q (q (q (w 0x4060c3866881ff 0x1ea082c1650cd1 0x6bc334407b8332 0x4760e78668822b) (w 0x1a9a094c1850cd1 0x6b4334412b8332 0x1de03b8668825b 0x19a209ac1990d51)) (q (w 0x292433440f181e2 0x5164ad8668827b 0x19a20a4cb110cd1 0x206c334414d942e) (w 0x5660d4866882af 0x19a207ac0f50cd1 0x1c4334415b9102 0x576234866880e3))) (q (q (w 0x7a20b1cb610cd1 0x66401641658332 0x59e2688668805b 0x19a2017c02f0cd1) (w 0x664194416d831e 0x4ce099866882df 0xe220b8c19904dd 0x1d433441758332)) (q (w 0x1ce039866880eb 0x19a2001c0030cd1 0x2cc33440d781ae 0x2615d80088167) (w 0x286006803d0141 0x5e6006803d14f9 0x19820c0c00d0f59 0x22520c1c65d091e)))))) (q (q (q (q (q (w 0xd6c3714185847e 0x1b7402086d9003e 0x11cc5ea8758830f 0x1f4c3b34189801a) (w 0x11cc0c38189091e 0x62605a8183001a 0x10409283d502fd 0x16cc006847304d2)) (q (w 0x11cc0c181890062 0x61c00f800d016a 0x19845f286668063 0x1040068184824b) (w 0xc62d78031003e 0x2ca055c2e10155 0x2ce185807701fe 0xd5418281590975))) (q (q (w 0x2ac3f140ff890e 0x15443134159819a 0x3437c866702b2 0x60e159843482b3) (w 0x4f42098bc10cfd 0x13ca055c0cd0156 0x77c00f8183001a 0x1840ac80ab07ee)) (q (w 0x1040068013009a 0xc407f8a7f03be 0xc60fb80b302f2 0xc424e80a30ddd) (w 0x2d4020800d14fe 0x32403a40318b5e 0xc600d803080eb 0x28e24e810d0ddd)))) (q (q (q (w 0x1b2c327852d0039 0x22a43df40ab801a 0x6042f0881d0e1e 0x7c02080ab03be) (w 0xc400682930062 0xf9c17d40318b5e 0x10632881f70cca 0xc4006801714f9)) (q (w 0x1b2c00e864e802f 0x3414b80ab801a 0x82c15b80d68167 0x46a066c031002e) (w 0x5fc09840d780fe 0x1ff43fd8423088e 0x3416b8449089e 0x35e0fb80d7003e))) (q (q (w 0x47c3fd410d819a 0x33408682d70ffa 0x341ca40cd801a 0x1f9c1d287d8821b) (w 0x33418280310406 0x33400680f114e2 0x33400d80d6819b 0x1b7424982d6819b)) (q (w 0x1cc4049866081af 0xb5c24986f30ece 0x24e27e800d01ae 0x343b18493055d) (w 0x24e0668093003e 0x24c00b81ef0061 0xc61ea8142802f 0x24e368849f0165))))) (q (q (q (q (w 0x34365807f0039 0x5e00b85ae8167 0x3361d282d3016d 0x35e379848d0de1) (w 0x3c623f82730341 0x1b6a08dc0170745 0x46e08d80170f62 0xecc07082110c21)) (q (w 0x2cc10182df0776 0xe5c428800d0d96 0x6c32781f70236 0x3401e82bc8167) (w 0x3425f801c81c3 0x47e1dd82028237 0x4c6006814f14dd 0x1fdc00b881903b1))) (q (q (w 0x1ed20a1c00d007a 0x1d9c070814f0c66 0x7dc09880b90286 0xf43fb80171032) (w 0x20641c980a1001a 0x3401e87f7002e 0x35c01140a18036 0x13ca05cc00d002e)) (q (w 0x42c54540d7823e 0x194406b86e70dd2 0x1bc405080b30172 0x6c00686f9002e) (w 0x17600b805c8173 0x26e00b88190135 0x187a06bc01707c1 0x123425f811f043a)))) (q (q (q (w 0x2e402e809b01ae 0x38600b80b30142 0x12fc02e811f0141 0x1882098c01701ae) (w 0x2e40988143859e 0x38433080e10136 0x1f9c25485f68137 0x27c1a083510696)) (q (w 0xb7c1018003074a 0x2e400b800d003a 0x26c0fb856100ba 0xc08640e18166) (w 0x7dc02e801705be 0xc03486548007 0x47c0a1400381c2 0xc3b38661003a))) (q (q (w 0x3402e809b0ac2 0x8a001c0b90142 0x8e00b8003026a 0x3f202ec13507c1) (w 0xb7c31386670422 0x1a638a811f0416 0xdd4141841f02e5 0x261c2cb848105de)) (q (w 0x1a43938103110a 0x2843b0874d08da 0x7040118017026a 0x1f1404d80030172) (w 0xc05c80b30382 0x188416786608007 0x1d9c05c80a1023e 0x1a408d866080d3))))))) (q (q (q (q (q (q (w 0x5c05c80230006 0x341a640038036 0x3401e864e8047 0x50402d85dc80d3) (w 0x2dd43e28193038e 0x18f445480e303ba 0x9a440c873d0bfe 0x3437d8a3112d2)) (q (w 0x2ddc0fb809700ea 0x16e0018017016a 0x18f43c583d5019d 0x9a440c805b092a) (w 0x2d437d8a3112d2 0x2d4076800d002e 0x25c03a8955002e 0x5c0fb80b516ee))) (q (q (w 0x115406b405b8006 0x2f5433340758006 0x3401e80408137 0x195a020c01b00d2) (w 0x102034c6670062 0x28602d80030176 0x23d43cb8031120d 0x5c00680a100a2)) (q (w 0x10403a805b0006 0x5e33680038036 0x19341cf85f907d9 0x7c001800d0d62) (w 0x13ec00884148063 0x6dc02b83c48083 0x46414580590f8a 0xe3c48a84730b72)))) (q (q (q (w 0x7c006804106c6 0xc40bc80f5000a 0xc43d9838e8063 0x1cb41ea85528083) (w 0x1d64134847f003e 0x13ec00686ef0db2 0xc4020840f134a 0xc429f81268063)) (q (w 0x1abc36482690c9a 0x116c001800d0d62 0x1abc36482690d86 0x106001800d0d62) (w 0x4f202dc0310b5d 0x1407d851b0096 0x1040bc803100b6 0x1f8c447801480eb))) (q (q (w 0x1dc13b80730cfe 0x1d402d851b002b 0x5e40188041000a 0x10602b81568063) (w 0x1402080110029 0x560bc8031002e 0xc610582c501b9 0xdfa00ac01b0029)) (q (w 0xa2c3384041803e 0x1f202dc67f0292 0x199400b808b0b96 0x3401e864f0ca2) (w 0x1d636780c480e7 0x13408880f900c1 0x1d403b8671009b 0x1cc07f80050d9e))))) (q (q (q (q (w 0x312030c017002a 0x2e4c0a4407581f6 0x1dc02c8005009a 0x1de10d8652809b) (w 0x1dc00b804d0029 0x1cc03a805901fe 0xd601a8061002a 0x13607d851b0279)) (q (w 0x13402c801100b5 0x1cc00285af0096 0x193a01ac017006a 0xbc10c84ed0136) (w 0xd400b800d007a 0x5c01a82ed0622 0x29200ac01b002a 0x11c32e402f801a))) (q (q (w 0x3401e8015047a 0xd40a78820806b 0xd600d800d007a 0xf600a801f0139) (w 0x34023c37f0ddd 0x54095801f009b 0x54095838e80b7 0x269427d868e80c3)) (q (w 0xf402d801500c2 0x16e037822c807b 0x2a2030c03d0b5d 0x1b2c32886e91782) (w 0x1ce0308035001a 0xc1402d81a700f5 0x54367820b0152 0x18401a8017000a)))) (q (q (q (w 0x2c1e083b080b7 0x82c18281a700f6 0x54054805900ee 0x18401a8017000a) (w 0x16c092805b00e6 0x82a005c01500e6 0x1034004814b060a 0xd4030800b0a7e)) (q (w 0x17400a40098036 0x16e1bf865c8017 0x67c19781bd02a1 0x130a02ec13f070a) (w 0x3437486cb0122 0x174006810b05ca 0xf542a9826d04d6 0x19d401b86f908fe))) (q (q (w 0x1bc401786e90a36 0x19cc37586f30dde 0x1400f800d0d96 0xf400a8135006a) (w 0x24ea017c0170012 0xc7c197819d0122 0x110c0a8824f00ce 0x9cc13884ab084e)) (q (w 0x1b8c23f83d50772 0x1b7436c86d30382 0x7c33786d50db6 0x2e0058015026a) (w 0x2b72030c7c50ec1 0x2bc17240678462 0x1740aa80670c4e 0x1d3434a80370506)))))) (q (q (q (q (q (w 0x18ec131826502f6 0x540e08035146a 0x14006839117ca 0x146c00a8135006a) (w 0x540e080610d1e 0x2401e802f0016 0x9a442c4037802e 0x1f943ad85030ece)) (q (w 0x54017800b006e 0x494328400b8012 0x34005802f8c9e 0x164018400b802a) (w 0x1b94374828b006f 0x2c01a800d0d96 0x1760f980f0807b 0x3740aa8059049d))) (q (q (w 0xd420482db149e 0x2c01e8015026a 0x1bc33840618012 0x1b8c04c822f0062) (w 0x5c00286cf0db6 0x1840058009006a 0x10a40184009802a 0x19c5f28a3480cf)) (q (w 0x140068391001e 0xf40048015006a 0x5c11780170016 0x19a004c0610016) (w 0x2438580350a06 0x54006802f0016 0x127416840098036 0x5436c86d30dc6)))) (q (q (q (w 0x1d6424e87ba8017 0x1f12007c0150e6e 0x1e2c396828b0336 0x134134838f09f6) (w 0x34005800f0146 0xd405d801f002a 0x3e2d7800b8012 0x9c1b682090185)) (q (w 0x41c08884ef0a46 0x27fc0278606805f 0xf637c87e30ec2 0x1ba433a804f0641) (w 0x29fc28d802f06aa 0x24005800f02e2 0x5401a8017000a 0xc6c5b1404d801a))) (q (q (w 0x4243e28059036e 0xf4026846306aa 0x29fc28d802f06aa 0x5c002800d001e) (w 0x2400a8171006a 0xd400480bb0016 0x197424e80408017 0x16bc007c0150016)) (q (w 0x2d8c0df8530807b 0x104c02783070bc6 0x9c28d802f026e 0x199c134824503b6) (w 0xf432f817b001e 0x5c002865d093a 0xd4004801502e2 0x2c00686510c9e))))) (q (q (q (q (w 0x2c327865100d2 0x6c0048035001a 0x1934046801c8013 0x24001800d0d62) (w 0x1972007c4ed0017 0x9a42d884fb0242 0x7432986610cce 0x2c004800d0156)) (q (w 0xa342244015801e 0x113c03f87fb0e8e 0x2c00780150ac2 0x1be2005c5af0012) (w 0x1bcc373800f8786 0x2c25f800d003a 0x299432b40158012 0x1944327866704d2))) (q (q (w 0x1984005865f001a 0x24011400b802a 0x2e00d800a802b 0xc7200bc1550345) (w 0x3435880238b26 0x3400e40278006 0xc174401d8012 0x9c00e80230012)) (q (w 0xb410a402382f2 0xe2013c2310776 0x1f145ba8719044e 0x38c03686ad17aa) (w 0x9a4387844b0516 0x14b42bb84610f7e 0x240c0801d012e 0x5200fc023003e)))) (q (q (q (w 0x2400f8c1f003a 0x2b2409983ee802b 0x5400580090caa 0x182c5ae8026803f) (w 0x1e40dc87c48047 0x19643238bd5044e 0x34328864f0cce 0x7c01180090caa)) (q (w 0x5e400a80030c9a 0x19b459a842c802b 0xe00584530006 0x15200fc00d04cd) (w 0x299c00f40238076 0x540018093001a 0x7200fc00902f2 0x34001801f02de))) (q (q (w 0xe00a81790012 0x5e400a80690015 0xc00686510c9e 0x2611d80038036) (w 0xa005c5430005 0x404001400d8316 0x760748002802b 0xa00fc2550005)) (q (w 0x974001402d81ce 0xd612b8002805f 0xa01cc1290005 0x243f0403d83ca) (w 0x10634080028013 0xa026c1f90005 0x4ec001404f81e6 0x1865ad800280ab)))))))) (q (q (q (q (q (q (q (w 0xa033c3330005 0x1dd4001406982b6 0x1ce1ff800280db 0xa03ac7770005) (w 0x5a4001407782ce 0x1f612f800280f7 0x2c5a001c1170005 0x13c5b6407f89f6)) (q (w 0xd9424a8b168117 0x1fe026807f0116 0x131a00fc01f0639 0x1dac03f408b808a) (w 0x54045408d8812 0xe4c027808c8117 0x236022804f0a66 0x24e4b38091809a))) (q (q (w 0xb7c527812d0001 0x1fc00a8409002a 0x25e02485e08003 0x26637c8be90dd1) (w 0x8d435c409b8596 0x14cc04c809b0d92 0x11402885e08133 0x241a028c0150a66)) (q (w 0xbfc1a0808b0f0a 0xa2410f8051002a 0x24c00080910be2 0x14602280150a66) (w 0x11436489ed014d 0xa4439a408b802a 0x22c028876d0092 0x600a8001008a)))) (q (q (q (w 0x92c411878d0225 0x600d8000802b 0x293a024c12f00e5 0x14603f840901ee) (w 0x29f404b82610131 0x259c299804500a2 0x18a41ec8af280a3 0x194432b866710ae)) (q (w 0x244028803480e7 0x609780490002 0x199c314827500e5 0x6c00040358ca2) (w 0x7e00f8001809a 0x1644b381090069 0x14cc06983c500d2 0x23403f815d009e))) (q (q (w 0x2340e28001003e 0xd6027840900fe 0x14cc4b380150511 0x2c6c18a8145005a) (w 0x234022801f0002 0x601a804f0a66 0xc541448281012d 0x6dc08e8533008a)) (q (w 0x23402780350002 0x1a14000c04d0036 0x4bc038401580fe 0x1fc00082ed0072) (w 0x12d425882fe803f 0x29c410c8b35086e 0x4bc58d80c902c6 0x13b4019801f022a))))) (q (q (q (q (w 0x1fc000801505da 0x1b241af86b88003 0x5627e85e50d82 0x7e1d882b1018d) (w 0x15c03f807500fa 0x72c0f8865e806b 0xd201cc6610cce 0x12fc04240358022)) (q (w 0xd601a82f70092 0x7a00ac0150bc1 0x1fc027840913b2 0x2a341f9401f806a) (w 0x104c2e381e70606 0x740048067028e 0x12fc00a807f005a 0xbdc00f804f0812))) (q (q (w 0x2cd40124009806a 0x15c0048105080a 0x1fa004c04d00fe 0x26000800903de) (w 0x10b200ac00b00a9 0x1b400a84090662 0x2403f82ed00ae 0x2b41e78a7c802b)) (q (w 0x8c42768033002a 0xbb409c816d00b2 0x56004807f0002 0x164084803f0825) (w 0xcc001802d01aa 0x10c06980570462 0x409c816d002a 0xe03f800905da)))) (q (q (q (w 0x4245aa807701d5 0x34c0218003021e 0x1641188033002a 0xbb4000813902da) (w 0x18c000c07f0012 0x1daa001c2f70bf2 0x231400040098062 0x13f421c8000802b)) (q (w 0x59200ec04f0a66 0x74000804f0812 0x9ea001c66d0006 0x2b4066401d84fa) (w 0xd1c4628987052a 0x86400b8138803f 0x3dc10b40178f4e 0x7e00f86e6804b))) (q (q (w 0xbbc210402d8de6 0x2ba41ba848102ee 0x1e9c04f83ef0f0e 0x13d43af8749068e) (w 0x10940e085330bc2 0xcc007401d803a 0x7040358016801f 0x8ac02e87a6802f)) (q (w 0x5c00740358382 0x30e401a400f9872 0xcc373871f006b 0x140421286790e4e) (w 0x4001800f0002 0xd43ac400f809e 0x178420784fb0d06 0x3c01685331872)))))) (q (q (q (q (q (w 0x400180330a02 0x7400f400f809e 0xf342998c390066 0x461c8003001e) (w 0x4e2007c04f0a66 0x2dc11880810866 0xd1419183a50c42 0xa6c379401d8e82)) (q (w 0x304310401f8066 0x1d041a28323003a 0x24f400f401d8076 0x1d9c3448741003a) (w 0x401986f30376 0x10cc05b401f8e42 0xb61dd80810182 0x4e401680790c41))) (q (q (w 0x6e40dd801f0432 0x1c8434487410002 0x7e01986f30ece 0x400f80190039) (w 0xb243b387210d12 0x7629980011872 0x3c00e82a10ec9 0x13c0008c390006)) (q (w 0x11d42ce8666801f 0xcc328804f0cbe 0x400786610006 0xcc023400f83de) (w 0x69200ec8770a66 0x1684128815f02fa 0x23140dd80230162 0x64011401f80d6)))) (q (q (q (w 0x1c14013861d003e 0x13ec34187390eb2 0x13c0fb8365081e 0x21dc299801d00ca) (w 0xc000800f009e 0x6621f8000801f 0xbc18082610041 0x344169800d054e)) (q (w 0x18241d280ef016e 0x34c012803d17f6 0x2c4628109015a 0x1db42ad800100d6) (w 0xc0c153400b89ea 0xe9405b82d30e6a 0x540568bfb0c12 0x6427a800b0ebe))) (q (q (w 0x2e0008003001e 0x402788770541 0x2e005800f0e4a 0x1c9c0008769087d) (w 0x1da40a9800b001e 0x4007800b183e 0x3604a800b94fa 0x48c33a806f0bdd)) (q (w 0x1bcc1d28ac700c2 0x2ec10180311376 0x13ec00280330dde 0x41798a4e801f) (w 0x3c00081c1002b 0x18405e400f8812 0x26ec00a8ac70bd2 0x400782030062))))) (q (q (q (q (w 0xdc20480050066 0xc005804f001a 0x13ec58b800b0176 0x13c09a4005801a) (w 0x2c05d80050002 0x1600080050112 0x13d410183a517fd 0xf340058005012a)) (q (w 0x143a006c083000a 0x80c274843d074a 0x2ddc3af87611376 0x14005804f0812) (w 0x400684990ac2 0x14740308ab8800b 0x3944dd80090072 0x102400280330406))) (q (q (w 0xe0058003009e 0x2ec33284f50129 0x13c32f84990016 0x16c0018001000a) (w 0x14027865f0932 0x13400d80010106 0xe1d2816a8003 0x2002c2bf0001)) (q (w 0xad400040098572 0x3616180008017 0xaa007c2b70001 0x2cd4000808f0026) (w 0x14d403d40158016 0x1c4200cc0010e02 0x6c00982f50006 0xe000834703ee)))) (q (q (q (w 0x1b9402980170e21 0xc35a80330a16 0x37c2db86fd068e 0x4400080190ca6) (w 0xe00a80070096 0x13ec27f80410d69 0x4e0008b350012 0x1c1c00980df05c5)) (q (w 0x44003804b0006 0x36c0ba40038002 0x1400580010816 0x10ba002c009001a) (w 0x4c1bd4009829a 0xc37e80050e0e 0x362002c0010106 0x400d865307ca))) (q (q (w 0x16402f8008801b 0x1c00080030dfa 0x194c002800d00ae 0x5c400040038002) (w 0x58429040058006 0x1f9c0b289bb0682 0x9ec00980d90e0e 0x12c00285b70106)) (q (w 0x40078b350006 0xa002c0070022 0x1e007800b0196 0x3c001800b017d) (w 0x2e02c80068013 0x1c001800504ed 0x161a080088007 0x27c04383a50ba1))))))) (w 0x2c53e80010052 0x3000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h48 h79 h84 h86 h90 h95 h107 h109 h112 h119 h123 h126 h128 h136
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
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
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577777 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1364 u155 155),(R (R u48 Z2460 48) u176 176),Z3914⟩,⟨Z395,(R u63 Z1560 63),Z2756,Z4004⟩,⟨Z720,Z1852,Z3071,(R Z4084 u109 109)⟩,⟨Z1046,(R u98 Z2154 98),(R u63 (R u48 Z3272 48) 63),Z1046⟩⟩,⟨⟨(R u65 Z118 65),Z1404,(R u98 (R u82 Z2586 82) 98),Z3936⟩,⟨(R u65 Z452 65),Z1643,Z2859,Z4022⟩,⟨Z789,(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),Z4110⟩,⟨(R Z1153 u151 151),(R (R u107 Z2221 107) u123 123),Z3506,(R Z1153 u151 151)⟩⟩,⟨⟨(R u65 Z227 65),Z1466,Z2653,Z3958⟩,⟨(R u107 Z548 107),(R u98 Z1731 98),Z2912,Z4045⟩,⟨(R u18 (R u1 Z836 1) 18),Z2011,(R u127 Z3163 127),Z4145⟩,⟨Z1191,(R Z2275 u112 112),Z3706,Z1191⟩⟩,⟨⟨Z310,Z1500,Z2700,(R Z3977 u79 79)⟩,⟨Z633,(R u107 Z1790 107),(R Z2961 u123 123),Z4063⟩,⟨Z960,Z2056,(R u63 Z3241 63),(R Z4161 u126 126)⟩,⟨Z1256,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3896,Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1370,Z2512,Z3918⟩,⟨Z405,(R u63 Z1568 63),(R (R Z2804 u86 86) u126 126),Z4009⟩,⟨(R Z748 u143 143),Z1888,Z3079,Z4094⟩,⟨Z1065,(R u98 Z2163 98),Z3318,Z1065⟩⟩,⟨⟨(R u65 Z128 65),Z1413,(R Z2615 u179 179),(R Z3940 u79 79)⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1656 u95 95) u128 128),(R Z2880 u184 184),Z4029⟩,⟨Z794,Z1961,Z3124,(R Z4125 u109 109)⟩,⟨Z1158,(R u48 Z2236 48),Z3553,Z1158⟩⟩,⟨⟨(R u65 Z237 65),(R Z1471 u157 157),Z2664,(R Z3962 u79 79)⟩,⟨Z565,(R u98 Z1737 98),(R Z2938 u185 185),(R Z4049 u126 126)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 Z2020 48),Z3186,Z4149⟩,⟨Z1200,(R Z2299 u173 173),Z3773,Z1200⟩⟩,⟨⟨Z318,Z1504,(R Z2726 u181 181),Z3982⟩,⟨Z652,(R u34 Z1802 34),Z2966,(R Z4069 u109 109)⟩,⟨(R Z964 u84 84),Z2070,(R u63 Z3245 63),Z4165⟩,⟨Z1277,(R u63 (R u48 Z2385 48) 63),Z3900,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1390 u95 95) u123 123),Z2538,Z3924⟩,⟨(R u1 Z421 1),(R u63 Z1573 63),(R u63 Z2814 63),Z4013⟩,⟨Z779,Z1905,(R Z3093 u188 188),Z4100⟩,⟨(R Z1074 u86 86),(R u107 Z2203 107),Z3328,(R Z1074 u86 86)⟩⟩,⟨⟨Z172,Z1430,Z2623,Z3946⟩,⟨Z517,(R u34 (R u1 Z1668 1) 34),Z2898,Z4035⟩,⟨Z814,(R Z1983 u167 167),(R u63 Z3128 63),(R Z4129 u109 109)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2247 u43 43),Z3632,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z275,Z1482,Z2673,(R Z3966 u79 79)⟩,⟨Z616,(R u98 (R Z1745 u66 66) 98),Z2947,Z4053⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 Z2031 48),(R Z3200 u190 190),Z4153⟩,⟨Z1218,(R u48 Z2330 48),Z3800,Z1218⟩⟩,⟨⟨Z332,Z1513,Z2746,Z3986⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1826 98),(R (R Z3016 u90 90) u126 126),Z4074⟩,⟨(R u18 Z972 18),(R u107 Z2106 107),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u18 Z972 18)⟩,⟨(R Z1286 u90 90),(R u63 Z2398 63),Z3904,(R Z1286 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1394,(R u34 (R u18 Z2560 18) 34),(R Z3930 u109 109)⟩,⟨(R u65 Z446 65),(R Z1628 u160 160),(R u63 Z2821 63),Z4017⟩,⟨(R u48 Z784 48),(R u98 Z1936 98),Z3112,Z4106⟩,⟨Z1129,(R u107 Z2211 107),Z3491,Z1129⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1446 u84 84) u90 90),(R (R Z2645 u119 119) u123 123),Z3954⟩,⟨Z541,(R u98 (R u65 Z1694 65) 98),(R (R Z2907 u119 119) u128 128),(R Z4040 u109 109)⟩,⟨(R (R Z825 u79 79) u112 112),(R Z2007 u119 119),(R u63 Z3138 63),Z4141⟩,⟨Z1184,(R u107 Z2258 107),Z3641,Z1184⟩⟩,⟨⟨Z300,(R Z1495 u95 95),Z2690,(R Z3973 u79 79)⟩,⟨Z628,(R u107 Z1777 107),Z2957,Z4059⟩,⟨Z935,Z2043,(R u63 Z3236 63),(R Z4157 u126 126)⟩,⟨(R (R Z1234 u84 84) u86 86),Z2339,Z3854,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨Z345,(R (R (R Z1548 u86 86) u90 90) u126 126),(R Z2750 u119 119),Z3993⟩,⟨Z707,(R u98 Z1836 98),(R u63 Z3025 63),(R Z4078 u126 126)⟩,⟨Z1023,(R u98 Z2145 98),(R u63 Z3268 63),Z1023⟩,⟨Z1350,(R u48 Z2453 48),Z3910,Z1350⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1366 u155 155),Z2488,Z3915⟩,⟨Z398,(R u63 Z1562 63),Z2776,Z4005⟩,⟨Z721,Z1866,Z3073,Z4090⟩,⟨Z1048,(R u98 Z2157 98),(R u63 Z3273 63),Z1048⟩⟩,⟨⟨(R u65 Z125 65),Z1406,(R u98 (R u82 Z2587 82) 98),Z3937⟩,⟨Z455,Z1646,Z2862,(R Z4024 u109 109)⟩,⟨Z791,(R u98 Z1948 98),(R (R Z3120 u123 123) u128 128),Z4111⟩,⟨(R Z1154 u151 151),(R (R u107 Z2222 107) u123 123),Z3517,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z231 65),Z1467,Z2654,Z3959⟩,⟨(R u107 Z554 107),(R u98 Z1732 98),(R Z2933 u185 185),Z4046⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2013 48),(R u127 Z3165 127),Z4146⟩,⟨Z1192,Z2284,Z3726,Z1192⟩⟩,⟨⟨Z314,Z1501,Z2703,(R Z3978 u79 79)⟩,⟨Z634,Z1791,(R Z2962 u123 123),(R Z4064 u126 126)⟩,⟨Z961,(R Z2059 u112 112),(R u63 Z3242 63),Z4162⟩,⟨Z1259,(R (R (R Z2378 u109 109) u112 112) u126 126),(R Z3897 u79 79),Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1375,Z2513,(R Z3919 u79 79)⟩,⟨Z406,(R u63 Z1569 63),(R (R Z2805 u86 86) u126 126),Z4010⟩,⟨(R Z749 u143 143),Z1894,Z3081,Z4096⟩,⟨Z1069,(R u107 Z2197 107),Z3321,Z1069⟩⟩,⟨⟨(R u65 Z129 65),Z1418,(R Z2616 u179 179),Z3942⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1657 u95 95) u128 128),(R Z2881 u184 184),Z4030⟩,⟨(R u48 Z795 48),Z1962,(R u63 Z3125 63),(R Z4126 u109 109)⟩,⟨Z1161,(R u48 Z2240 48),Z3560,Z1161⟩⟩,⟨⟨(R u65 Z238 65),(R Z1473 u157 157),Z2665,(R Z3963 u79 79)⟩,⟨Z607,(R u98 Z1739 98),Z2944,Z4050⟩,⟨(R u82 (R u65 Z864 65) 82),Z2021,Z3187,Z4150⟩,⟨Z1202,(R Z2300 u173 173),Z3774,Z1202⟩⟩,⟨⟨Z320,Z1507,Z2732,Z3983⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1810 34),Z2978,Z4071⟩,⟨(R Z966 u84 84),(R Z2088 u43 43),(R u63 Z3246 63),(R Z4166 u126 126)⟩,⟨Z1280,(R u63 (R u48 Z2390 48) 63),Z3901,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1391 u123 123),Z2539,Z3925⟩,⟨(R u1 Z426 1),Z1606,(R u63 Z2815 63),Z4014⟩,⟨Z780,(R u34 Z1917 34),(R Z3094 u188 188),(R Z4101 u126 126)⟩,⟨(R u18 Z1077 18),(R u107 Z2205 107),Z3445,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1439,Z2630,Z3948⟩,⟨Z518,(R u34 (R u1 Z1669 1) 34),Z2901,Z4036⟩,⟨Z815,(R Z1984 u167 167),(R u63 Z3135 63),(R Z4130 u109 109)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u107 Z2252 107),Z3633,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z277,Z1483,Z2678,(R Z3968 u79 79)⟩,⟨Z618,Z1746,Z2948,(R Z4055 u109 109)⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),Z2034,(R Z3201 u190 190),Z4154⟩,⟨Z1228,(R u48 Z2331 48),Z3813,Z1228⟩⟩,⟨⟨Z333,Z1515,(R Z2747 u119 119),Z3987⟩,⟨Z671,(R u98 Z1827 98),(R (R Z3017 u90 90) u126 126),Z4075⟩,⟨(R u18 Z974 18),(R Z2115 u109 109),(R u63 Z3265 63),(R u18 Z974 18)⟩,⟨(R u18 Z1299 18),(R u63 Z2402 63),Z3905,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1399,(R u34 (R u18 Z2561 18) 34),Z3933⟩,⟨(R u65 Z447 65),(R Z1629 u160 160),(R u63 Z2823 63),Z4018⟩,⟨Z785,(R u98 Z1937 98),Z3113,Z4107⟩,⟨Z1132,(R (R u107 Z2217 107) u123 123),Z3495,Z1132⟩⟩,⟨⟨(R u1 Z211 1),Z1447,(R (R Z2646 u119 119) u123 123),Z3955⟩,⟨(R u107 Z542 107),(R u98 (R u65 Z1695 65) 98),(R (R Z2909 u119 119) u128 128),Z4042⟩,⟨(R (R Z827 u79 79) u112 112),(R Z2008 u119 119),(R u63 Z3139 63),Z4142⟩,⟨Z1187,(R u107 Z2259 107),Z3642,Z1187⟩⟩,⟨⟨Z302,(R Z1496 u95 95),(R Z2696 u84 84),(R Z3974 u79 79)⟩,⟨Z630,Z1778,Z2958,Z4060⟩,⟨Z936,Z2044,(R u63 Z3237 63),Z4158⟩,⟨Z1235,(R u48 Z2341 48),Z3866,Z1235⟩⟩,⟨⟨(R Z347 u79 79),(R (R (R Z1551 u86 86) u90 90) u126 126),(R Z2752 u119 119),Z3994⟩,⟨Z713,(R u98 Z1837 98),(R u63 Z3029 63),Z4079⟩,⟨Z1038,(R u98 Z2148 98),(R u63 Z3269 63),Z1038⟩,⟨Z1351,(R (R u48 Z2456 48) u176 176),Z3911,Z1351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1367 u155 155),Z2499,Z3916⟩,⟨Z399,(R u63 Z1563 63),Z2778,Z4006⟩,⟨Z735,Z1881,Z3074,Z4091⟩,⟨Z1063,(R u98 Z2160 98),(R u63 (R u48 Z3274 48) 63),Z1063⟩⟩,⟨⟨(R u65 Z126 65),Z1407,Z2594,Z3938⟩,⟨Z486,(R (R Z1654 u95 95) u128 128),Z2863,Z4027⟩,⟨(R u48 Z792 48),(R u98 Z1949 98),(R Z3121 u123 123),Z4112⟩,⟨(R Z1155 u151 151),Z2223,Z3521,(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1469 u157 157),Z2655,(R Z3960 u126 126)⟩,⟨(R u107 Z558 107),(R u98 Z1735 98),(R Z2934 u185 185),Z4047⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2016 48),(R (R Z3175 u109 109) u126 126),Z4147⟩,⟨Z1197,Z2285,Z3756,Z1197⟩⟩,⟨⟨Z315,Z1502,(R Z2721 u181 181),(R Z3979 u79 79)⟩,⟨Z643,(R u107 Z1792 107),(R Z2964 u123 123),Z4066⟩,⟨Z962,(R Z2063 u112 112),(R u63 Z3243 63),Z4163⟩,⟨Z1273,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3898,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1381,Z2525,Z3921⟩,⟨(R u1 Z417 1),(R u63 Z1571 63),(R u63 Z2808 63),Z4011⟩,⟨Z777,(R Z1900 u109 109),Z3087,Z4097⟩,⟨(R Z1070 u86 86),(R u107 Z2198 107),Z3325,(R Z1070 u86 86)⟩⟩,⟨⟨(R u65 Z130 65),Z1426,(R Z2619 u179 179),Z3944⟩,⟨Z512,(R u34 (R u1 Z1663 1) 34),(R Z2883 u184 184),Z4032⟩,⟨(R u48 Z796 48),(R Z1979 u167 167),(R u63 Z3126 63),(R Z4127 u109 109)⟩,⟨Z1167,(R u48 Z2241 48),Z3582,Z1167⟩⟩,⟨⟨(R u65 Z239 65),Z1478,Z2670,(R Z3964 u79 79)⟩,⟨Z614,(R u98 Z1740 98),Z2945,Z4051⟩,⟨(R u82 (R u65 Z866 65) 82),(R u48 Z2026 48),(R Z3198 u190 190),(R Z4151 u126 126)⟩,⟨Z1216,(R Z2302 u173 173),Z3794,Z1216⟩⟩,⟨⟨Z329,Z1509,Z2743,Z3984⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1811 34),Z2989,Z4072⟩,⟨(R Z967 u84 84),(R u107 Z2093 107),(R (R u63 Z3247 63) u191 191),(R Z4167 u126 126)⟩,⟨(R Z1282 u90 90),(R u63 (R u48 Z2392 48) 63),Z3902,(R Z1282 u90 90)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3927⟩,⟨(R u65 Z440 65),Z1607,(R u63 Z2817 63),(R Z4015 u126 126)⟩,⟨(R u48 Z781 48),(R u34 Z1922 34),(R Z3096 u188 188),(R Z4102 u126 126)⟩,⟨(R u18 Z1081 18),(R u107 Z2207 107),Z3488,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z2641 u119 119) u123 123),Z3949⟩,⟨Z524,(R u98 (R u65 Z1689 65) 98),Z2904,Z4037⟩,⟨Z817,Z1985,(R u63 Z3136 63),(R Z4131 u109 109)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u107 Z2253 107),Z3635,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z288,Z1493,Z2679,(R Z3969 u79 79)⟩,⟨Z621,Z1765,Z2955,Z4057⟩,⟨Z917,Z2040,(R u63 Z3233 63),Z4155⟩,⟨(R (R Z1229 u84 84) u86 86),(R u48 Z2332 48),Z3816,(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨Z336,Z1516,(R Z2748 u119 119),Z3988⟩,⟨Z700,(R u98 Z1828 98),(R u63 Z3019 63),Z4076⟩,⟨(R u18 Z983 18),(R u34 Z2128 34),(R u63 Z3266 63),(R u18 Z983 18)⟩,⟨(R u18 Z1303 18),(R u127 (R u107 Z2425 107) 127),Z3906,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1400,(R u98 (R u82 Z2577 82) 98),Z3934⟩,⟨(R u65 Z449 65),(R Z1630 u160 160),(R u63 Z2824 63),Z4019⟩,⟨(R u48 Z786 48),(R u98 Z1938 98),Z3117,Z4108⟩,⟨Z1139,(R (R u107 Z2219 107) u123 123),Z3496,Z1139⟩⟩,⟨⟨(R u65 Z221 65),Z1455,Z2647,Z3956⟩,⟨Z546,(R u34 (R Z1729 u2 2) 34),(R (R Z2910 u119 119) u128 128),Z4043⟩,⟨(R (R Z828 u79 79) u112 112),(R Z2009 u119 119),(R u63 Z3140 63),Z4143⟩,⟨Z1189,Z2265,Z3691,Z1189⟩⟩,⟨⟨Z308,(R Z1497 u95 95),(R Z2697 u84 84),(R Z3975 u79 79)⟩,⟨Z631,(R u107 Z1780 107),(R Z2959 u123 123),Z4061⟩,⟨Z940,Z2047,(R u63 Z3238 63),Z4159⟩,⟨Z1236,(R u48 Z2343 48),Z3868,Z1236⟩⟩,⟨⟨(R Z348 u79 79),(R (R (R Z1552 u86 86) u90 90) u126 126),Z2753,(R Z3997 u109 109)⟩,⟨Z718,(R u98 Z1839 98),(R u63 Z3031 63),Z4080⟩,⟨Z1039,(R u98 Z2151 98),(R u63 (R u48 Z3270 48) 63),Z1039⟩,⟨Z1361,(R (R u48 Z2458 48) u176 176),Z3912,Z1361⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1369,Z2511,(R Z3917 u126 126)⟩,⟨Z403,(R u63 Z1566 63),Z2782,Z4008⟩,⟨(R Z747 u143 143),Z1882,Z3075,Z4092⟩,⟨Z1064,(R u98 Z2161 98),Z3317,Z1064⟩⟩,⟨⟨(R u65 Z127 65),Z1411,Z2603,(R Z3939 u126 126)⟩,⟨Z498,(R (R Z1655 u95 95) u128 128),Z2869,Z4028⟩,⟨(R u48 Z793 48),Z1958,(R (R Z3122 u123 123) u128 128),(R Z4113 u126 126)⟩,⟨Z1156,(R u48 Z2235 48),Z3525,Z1156⟩⟩,⟨⟨(R u65 Z233 65),(R Z1470 u157 157),Z2656,(R Z3961 u79 79)⟩,⟨(R Z559 u79 79),(R u98 Z1736 98),(R Z2935 u185 185),Z4048⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2019 48),Z3184,Z4148⟩,⟨Z1199,(R Z2297 u173 173),Z3765,Z1199⟩⟩,⟨⟨Z317,Z1503,(R Z2724 u181 181),(R (R Z3980 u79 79) u126 126)⟩,⟨Z650,Z1795,Z2965,Z4067⟩,⟨Z963,Z2064,(R u63 Z3244 63),(R Z4164 u126 126)⟩,⟨Z1274,Z2382,Z3899,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1389 u95 95) u123 123),Z2537,Z3923⟩,⟨(R u1 Z420 1),(R u63 Z1572 63),(R u63 Z2811 63),Z4012⟩,⟨Z778,(R Z1903 u109 109),(R Z3092 u188 188),Z4098⟩,⟨(R Z1072 u86 86),(R u107 Z2200 107),Z3327,(R Z1072 u86 86)⟩⟩,⟨⟨Z139,Z1427,(R Z2620 u179 179),Z3945⟩,⟨Z513,(R u34 (R u1 Z1666 1) 34),(R Z2884 u184 184),Z4034⟩,⟨(R u48 Z797 48),(R Z1982 u167 167),(R u63 Z3127 63),(R Z4128 u109 109)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u48 Z2242 48),Z3613,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z244,Z1481,Z2671,(R Z3965 u79 79)⟩,⟨Z615,(R u98 Z1742 98),Z2946,Z4052⟩,⟨(R u18 Z890 18),(R u48 Z2028 48),(R Z3199 u190 190),(R Z4152 u126 126)⟩,⟨Z1217,Z2329,Z3799,Z1217⟩⟩,⟨⟨Z330,Z1510,Z2744,Z3985⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1813 34),Z2994,Z4073⟩,⟨(R u18 Z971 18),(R u107 Z2094 107),(R u127 Z3255 127),(R u18 Z971 18)⟩,⟨(R Z1285 u90 90),(R u63 Z2396 63),Z3903,(R Z1285 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3928⟩,⟨(R u65 Z443 65),Z1617,(R u63 Z2820 63),(R Z4016 u126 126)⟩,⟨Z783,(R u98 Z1932 98),Z3111,(R Z4104 u109 109)⟩,⟨(R u18 Z1094 18),(R u107 Z2209 107),Z3489,(R u18 Z1094 18)⟩⟩,⟨⟨Z194,(R (R Z1444 u84 84) u90 90),(R (R Z2642 u119 119) u123 123),(R Z3951 u109 109)⟩,⟨Z529,(R u98 (R u65 Z1692 65) 98),(R (R Z2906 u119 119) u128 128),Z4038⟩,⟨Z820,(R Z2005 u119 119),(R u63 Z3137 63),(R (R Z4132 u109 109) u126 126)⟩,⟨Z1182,(R u107 Z2257 107),Z3639,Z1182⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z1494 u95 95),Z2681,(R (R Z3971 u79 79) u109 109)⟩,⟨Z622,(R Z1770 u43 43),Z2956,Z4058⟩,⟨Z924,Z2041,(R u63 Z3234 63),Z4156⟩,⟨(R (R Z1231 u84 84) u86 86),(R u48 Z2333 48),Z3848,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨Z342,Z1529,(R Z2749 u119 119),Z3992⟩,⟨Z701,(R u98 Z1829 98),(R u63 Z3023 63),Z4077⟩,⟨(R u18 Z985 18),(R u34 Z2131 34),(R u63 (R u48 Z3267 48) 63),(R u18 Z985 18)⟩,⟨Z1341,(R u48 Z2450 48),(R Z3908 u109 109),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1401,(R u98 (R u82 Z2583 82) 98),Z3935⟩,⟨(R u65 Z450 65),(R Z1631 u160 160),(R u63 Z2826 63),Z4021⟩,⟨(R u48 Z787 48),(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128),Z4109⟩,⟨(R Z1151 u151 151),(R (R u107 Z2220 107) u123 123),Z3498,(R Z1151 u151 151)⟩⟩,⟨⟨(R u65 Z226 65),Z1457,Z2652,Z3957⟩,⟨(R u107 Z547 107),(R u98 Z1730 98),(R Z2911 u128 128),Z4044⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2010 u119 119),(R u127 Z3161 127),Z4144⟩,⟨Z1190,Z2269,Z3697,Z1190⟩⟩,⟨⟨Z309,(R Z1499 u95 95),(R Z2699 u84 84),(R Z3976 u79 79)⟩,⟨Z632,(R u107 Z1789 107),(R Z2960 u123 123),Z4062⟩,⟨Z941,Z2053,(R u63 Z3240 63),Z4160⟩,⟨Z1248,(R u48 Z2345 48),Z3895,Z1248⟩⟩,⟨⟨Z353,(R u63 Z1557 63),Z2755,(R Z3998 u109 109)⟩,⟨Z719,(R u98 Z1841 98),(R u63 Z3036 63),(R Z4083 u109 109)⟩,⟨Z1044,(R u98 Z2152 98),(R u63 Z3271 63),Z1044⟩,⟨(R Z1363 u155 155),(R (R u48 Z2459 48) u176 176),Z3913,(R Z1363 u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
