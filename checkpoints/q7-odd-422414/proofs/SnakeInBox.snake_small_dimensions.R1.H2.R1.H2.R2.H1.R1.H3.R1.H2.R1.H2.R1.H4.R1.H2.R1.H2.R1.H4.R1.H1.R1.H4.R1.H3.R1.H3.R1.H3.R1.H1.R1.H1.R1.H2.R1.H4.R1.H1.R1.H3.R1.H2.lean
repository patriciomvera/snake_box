import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s2521677 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 26941189349415) (lf 1585320401054597152) (lf 12885426204)) (node (lf 6420178585566483398790) (lf 35737953558581) (lf 132507057660081) (lf 15369453626)) (node (lf 85231410240267290920763402) (lf 125358554317000) (lf 3178789) (lf 85231410240267290920763402)) (node (lf 1466531) (lf 132506252353681) (lf 3309933) (lf 1466531))) (node (node (lf 11208417415) (lf 35737416622121) (lf 1908965) (lf 123155906297886)) (node (lf 10403094675) (lf 846779546229620890) (lf 139104664330421) (lf 16912449603)) (node (lf 88521357615247) (lf 15638077641) (lf 3522871) (lf 88521357615247)) (node (lf 30239724199943) (lf 48934106587159) (lf 3424633) (lf 30239724199943))) (node (node (lf 5033385995) (lf 132503030833297) (lf 1080992018976014504) (lf 15033172003)) (node (lf 30238650327047) (lf 106115557187757) (lf 139104127525053) (lf 16107110512)) (node (lf 53328528793617) (lf 14027432139) (lf 3195205) (lf 53328528793617)) (node (lf 11879653513) (lf 123709622395033) (lf 10939924496) (lf 11879653513))) (node (node (lf 25840603750411) (lf 12416622771) (lf 16175177901) (lf 11677925422)) (node (lf 7969822190145161576596) (lf 106115490054320) (lf 3547567) (lf 7969822190145161576596)) (node (lf 123705863954577) (lf 53331750363153) (lf 3539291) (lf 123705863954577)) (node (lf 6862972516324592599178) (lf 8389369933) (lf 10200989720) (lf 6862972516324592599178)))) (node (node (node (lf 1204363) (lf 3154468903) (lf 123709823844560) (lf 1875996)) (node (lf 97317584773263) (lf 66524816023607) (lf 132506990543024) (lf 12885450816)) (node (lf 102264984453258) (lf 13490512007) (lf 3326245) (lf 102264984453258)) (node (lf 1384611) (lf 1744981) (lf 3285391) (lf 1384611))) (node (node (lf 84122371432583) (lf 62126769446929) (lf 15638225095) (lf 138549069316126)) (node (lf 12013756563) (lf 102816283967642) (lf 66528305946681) (lf 16107044950)) (node (lf 87971601793166) (lf 15638012041) (lf 3473723) (lf 87971601793166)) (node (lf 11745435815) (lf 1540278906820018198) (lf 3219847) (lf 11745435815))) (node (node (lf 10403045515) (lf 132504104607889) (lf 15235375275) (lf 983075)) (node (lf 87421443301523) (lf 139101174472885) (lf 139104060407996) (lf 87421443301523)) (node (lf 53328528777241) (lf 15906513101) (lf 3342663) (lf 53328528777241)) (node (lf 15637749897) (lf 123159866572952) (lf 105562780467216) (lf 15637749897))) (node (node (lf 87420906365063) (lf 12685090997) (lf 139104396091565) (lf 548918)) (node (lf 1269787) (lf 581699) (lf 3277077) (lf 1269787)) (node (lf 123708011454617) (lf 14027432081) (lf 3440993) (lf 123708011454617)) (node (lf 3288702989) (lf 68725987057693) (lf 10201251864) (lf 3288702989)))) (node (node (node (lf 2617368583) (lf 97318524510351) (lf 1013430876934635680) (lf 10603487262)) (node (lf 7674638256168252850316) (lf 106115288703129) (lf 203417436569682) (lf 15369502784)) (node (lf 51131384569877) (lf 5973286983) (lf 3309867) (lf 51131384569877)) (node (lf 1482921) (lf 5973385237) (lf 3391859) (lf 1482921))) (node (node (lf 110512261243017) (lf 106114751783081) (lf 1859751) (lf 1335350)) (node (lf 116560313360530) (lf 35738222026781) (lf 1693419987324829752) (lf 131956428636256)) (node (lf 18144022470681) (lf 1663115) (lf 3375425) (lf 18144022470681)) (node (lf 3825541159) (lf 66526963769431) (lf 3441021) (lf 3825541159))) (node (node (lf 13624500363) (lf 1466419) (lf 15839346858) (lf 11677384750)) (node (lf 1253401) (lf 1581121) (lf 3227907) (lf 1253401)) (node (lf 35736342700049) (lf 13960298694) (lf 3408215) (lf 35736342700049)) (node (lf 10994466657705893576714) (lf 190221686226970) (lf 131951059927056) (lf 10994466657705893576714))) (node (node (lf 11745239183) (lf 16443154581) (lf 1974385) (lf 1876022)) (node (lf 32437539397643) (lf 630857) (lf 3391773) (lf 32437539397643)) (node (lf 1008911880453079184) (lf 15101206673) (lf 3162467) (lf 1008911880453079184)) (node (lf 11611234445) (lf 138553499295956) (lf 10201530392) (lf 11611234445)))) (node (node (node (lf 9597689991) (lf 96768768655502) (lf 860261) (lf 102265185058846)) (node (lf 5570207763) (lf 1414163272303001642) (lf 2007157) (lf 704579)) (node (lf 1288047087694594070) (lf 7047159881) (lf 3359031) (lf 1288047087694594070)) (node (lf 1876149) (lf 14564368533) (lf 3342709) (lf 1876149))) (node (node (lf 2885787659) (lf 132504104607919) (lf 1908841) (lf 12886237248)) (node (lf 47832447000599) (lf 68723570860077) (lf 1711436585663037500) (lf 16108003440)) (node (lf 18144022437905) (lf 6241787981) (lf 3506497) (lf 18144022437905)) (node (lf 12416524455) (lf 66526963769429) (lf 83572547584016) (lf 12416524455))) (node (node (lf 1171471) (lf 98968060313746) (lf 68726792233005) (lf 11677646894)) (node (lf 84628054252200188107210772) (lf 1441187618913386528) (lf 3416479) (lf 84628054252200188107210772)) (node (lf 88521357598865) (lf 13557612686) (lf 3359067) (lf 88521357598865)) (node (lf 102816082649227) (lf 6510321741) (lf 86871619387416) (lf 102816082649227))) (node (node (lf 96217938911367) (lf 1396146674501828630) (lf 7584161873) (lf 105565599039546)) (node (lf 2080595987) (lf 1876169) (lf 3408159) (lf 2080595987)) (node (lf 352291) (lf 132505178579089) (lf 3342691) (lf 352291)) (node (lf 15906250925) (lf 1585320401323098192) (lf 1335324) (lf 15906250925))))) (node (node (node (node (lf 1138823) (lf 3288719403) (lf 12986944727638820388896) (lf 548892)) (node (lf 82209907429036952849072136) (lf 66524279136309) (lf 132506789224625) (lf 131953878499386)) (node (lf 102815008776339) (lf 1630279) (lf 3227941) (lf 102815008776339)) (node (lf 1859747) (lf 8855446076609772716176) (lf 3342701) (lf 1859747))) (node (node (lf 13355901063) (lf 35737416622097) (lf 1941733) (lf 15369224222)) (node (lf 12013707411) (lf 103366643826858) (lf 138554908639444) (lf 15033172054)) (node (lf 88521357582479) (lf 14027399305) (lf 3359035) (lf 88521357582479)) (node (lf 10846892702916925472774) (lf 1540279456911474758) (lf 3449251) (lf 10846892702916925472774))) (node (node (lf 5033517067) (lf 106114751733905) (lf 15906660555) (lf 15033720928)) (node (lf 47830836371463) (lf 139101174472891) (lf 139104597410012) (lf 138554572243056)) (node (lf 53330676293663) (lf 14832738507) (lf 3293509) (lf 53330676293663)) (node (lf 15637815465) (lf 123159866671304) (lf 95667175669776) (lf 15637815465))) (node (node (lf 25840603750407) (lf 12685058227) (lf 16980484301) (lf 138550143057966)) (node (lf 7969822186296669536392) (lf 106115490054304) (lf 3383707) (lf 7969822186296669536392)) (node (lf 123708011454623) (lf 62128917192721) (lf 3318163) (lf 123708011454623)) (node (lf 3288703019) (lf 6241755165) (lf 102264782405656) (lf 3288703019)))) (node (node (node (lf 1335435) (lf 3154468879) (lf 123709823844512) (lf 16107044892)) (node (lf 114910844690577) (lf 66524279136297) (lf 132506722107568) (lf 12885606464)) (node (lf 33537319477275) (lf 13490512007) (lf 3309863) (lf 33537319477275)) (node (lf 1417379) (lf 5973385299) (lf 3309935) (lf 1417379))) (node (node (lf 92919001325703) (lf 106114751783085) (lf 15638225063) (lf 11677319203)) (node (lf 14161436819) (lf 1548349) (lf 1693419988130267224) (lf 983126)) (node (lf 87971601760398) (lf 1663051) (lf 3506491) (lf 87971601760398)) (node (lf 11745419399) (lf 1777753) (lf 3375485) (lf 11745419399))) (node (node (lf 11476787339) (lf 7084346957107568115856) (lf 15839543498) (lf 1335416)) (node (lf 87421443301511) (lf 139101174472877) (lf 3162371) (lf 87421443301511)) (node (lf 35736342732817) (lf 14027432077) (lf 3162443) (lf 35736342732817)) (node (lf 1400875) (lf 6241804315) (lf 9664380944) (lf 1400875))) (node (node (lf 96216999387271) (lf 16443187381) (lf 9298240007367613317292) (lf 704566)) (node (lf 32437673631771) (lf 614467) (lf 3490073) (lf 32437673631771)) (node (lf 123708011454609) (lf 15101206729) (lf 3490145) (lf 123708011454609)) (node (lf 7315267629) (lf 139103322218709) (lf 123155503644696) (lf 7315267629)))) (node (node (node (lf 2617434119) (lf 97318524477583) (lf 1859683) (lf 10940039198)) (node (lf 7674638256168252850312) (lf 106115288604825) (lf 203417436569650) (lf 131954281152576)) (node (lf 85837127663781805736280084) (lf 7047028807) (lf 3326251) (lf 85837127663781805736280084)) (node (lf 1876137) (lf 6241820693) (lf 3424627) (lf 1876137))) (node (node (lf 900812294115631238) (lf 97318524493969) (lf 15235342503) (lf 12482723875)) (node (lf 1237015) (lf 68723839311931) (lf 2072701) (lf 15033368672)) (node (lf 18144022470673) (lf 5436448843) (lf 3408193) (lf 18144022470673)) (node (lf 3825606697) (lf 53332287348761) (lf 3506557) (lf 3825606697))) (node (node (lf 42333143965709) (lf 3959873587) (lf 15168258218) (lf 102266258800686)) (node (lf 48932092846103) (lf 35738222010417) (lf 3293443) (lf 48932092846103)) (node (lf 53328528744465) (lf 114362766901390) (lf 3424599) (lf 53328528744465)) (node (lf 102816082665643) (lf 190221015138330) (lf 9664659472) (lf 102816082665643))) (node (node (lf 96217938911371) (lf 31339772796967) (lf 7584194665) (lf 16107044918)) (node (lf 1946378251) (lf 11953940565911115726914) (lf 3490077) (lf 1946378251)) (node (lf 1008911880453030032) (lf 16174948497) (lf 3195235) (lf 1008911880453030032)) (node (lf 15906218155) (lf 138553499295948) (lf 138548666662936) (lf 15906218155)))) (node (node (node (lf 10134610055) (lf 96218677297294) (lf 893029) (lf 105563719991326)) (node (lf 1812127763) (lf 1414163272303001626) (lf 8389599349) (lf 15033172035)) (node (lf 1288047087694594062) (lf 14027399367) (lf 3408183) (lf 1288047087694594062)) (node (lf 1026919682631073954) (lf 16443482325) (lf 3252619) (lf 1026919682631073954))) (node (node (lf 2885804043) (lf 132503030849681) (lf 13282160193960214593576) (lf 1335363)) (node (lf 30238650327059) (lf 68723570860061) (lf 1711436585662906428) (lf 983141)) (node (lf 35736342749209) (lf 7315529805) (lf 3522881) (lf 35736342749209)) (node (lf 11342766217) (lf 66526963769417) (lf 9663905808) (lf 11342766217))) (node (node (lf 17043571204107) (lf 1482805) (lf 13429734148748914294828) (lf 123156980039726)) (node (lf 84628054252200188107210760) (lf 1441187618644951072) (lf 3449251) (lf 84628054252200188107210760)) (node (lf 106113677910169) (lf 1712209) (lf 3391835) (lf 106113677910169)) (node (lf 12550791339) (lf 8389402717) (lf 10200834072) (lf 12550791339))) (node (node (lf 10671480967) (lf 1396146674501730326) (lf 7584161841) (lf 12482797626)) (node (lf 32437673615371) (lf 1745101) (lf 3440927) (lf 32437673615371)) (node (lf 811043) (lf 132506252353737) (lf 3178857) (lf 811043)) (node (lf 12684992653) (lf 12986944727638820388896) (lf 11677319196) (lf 12684992653))))) (node (node (node (node (lf 1204359) (lf 3288719399) (lf 123709890896033) (lf 704540)) (node (lf 82209907429036952849055752) (lf 35737953558569) (lf 132506990739664) (lf 12483231802)) (node (lf 102815008776331) (lf 1468213065706651654) (lf 3260709) (lf 102815008776331)) (node (lf 368681) (lf 712787) (lf 3211631) (lf 368681))) (node (node (lf 13356032135) (lf 62126769446959) (lf 2007269) (lf 131951999451166)) (node (lf 10403111059) (lf 103366643826842) (lf 138554908639412) (lf 827478)) (node (lf 720663361889681550) (lf 15638143177) (lf 3391803) (lf 720663361889681550)) (node (lf 10846928731713944436742) (lf 1540279456911474710) (lf 3539321) (lf 10846928731713944436742))) (node (node (lf 9597722763) (lf 132504104607913) (lf 15906660523) (lf 16107044899)) (node (lf 47832447049751) (lf 139100906021045) (lf 139104597409980) (lf 16912449656)) (node (lf 18143888220177) (lf 15906480331) (lf 3162439) (lf 18143888220177)) (node (lf 12416524425) (lf 123159866671256) (lf 9664118800) (lf 12416524425))) (node (node (lf 87420906365067) (lf 12148170901) (lf 16980484269) (lf 12482723894)) (node (lf 7969822190145161576584) (lf 106115489988768) (lf 3457297) (lf 7969822190145161576584)) (node (lf 106113677861009) (lf 15101206733) (lf 3375457) (lf 106113677861009)) (node (lf 4094009387) (lf 8389369885) (lf 105563317338136) (lf 4094009387)))) (node (node (node (lf 1335443) (lf 3154436111) (lf 123709823778976) (lf 983068)) (node (lf 6493974569610265067656) (lf 66524279136281) (lf 1085497268139327664) (lf 123158187999296)) (node (lf 51129505521691) (lf 1630343) (lf 3326247) (lf 51129505521691)) (node (lf 1482915) (lf 7852433491) (lf 3482023) (lf 1482915))) (node (node (lf 92919001391241) (lf 97318524526737) (lf 1908935) (lf 11678277678)) (node (lf 10182981059645284720658) (lf 35738222026805) (lf 1693419988130267192) (lf 16912449622)) (node (lf 87421510402190) (lf 1486229663507824650) (lf 3522875) (lf 87421510402190)) (node (lf 783718705347707014) (lf 53332287348821) (lf 3391869) (lf 783718705347707014))) (node (node (lf 11476885643) (lf 8855234388183685070992) (lf 15839543466) (lf 16912449571)) (node (lf 83573018345606) (lf 1135011022429913260) (lf 3187075) (lf 83573018345606)) (node (lf 53328528777233) (lf 15906611405) (lf 3342667) (lf 53328528777233)) (node (lf 32438747504683) (lf 190221686292554) (lf 123154966773776) (lf 32438747504683))) (node (node (lf 96217938927759) (lf 12685058197) (lf 925743) (lf 15033172022)) (node (lf 2080612379) (lf 680003) (lf 3522841) (lf 2080612379)) (node (lf 864779649745617040) (lf 16174948553) (lf 3514795) (lf 864779649745617040)) (node (lf 11879686315) (lf 139103322218701) (lf 15369175064) (lf 11879686315)))) (node (node (node (lf 4764917767) (lf 96768768688294) (lf 1594329250314862626) (lf 95668115193886)) (node (lf 7674638256168252833928) (lf 101716906541208) (lf 203417436438578) (lf 12885884992)) (node (lf 85837127663781805736280076) (lf 5973352521) (lf 3359023) (lf 85837127663781805736280076)) (node (lf 1482925) (lf 14832836821) (lf 3506547) (lf 1482925))) (node (node (lf 900812294652502150) (lf 132503030849705) (lf 1630375) (lf 12483584058)) (node (lf 30238650343447) (lf 68723570860085) (lf 68727329235005) (lf 138553498501216)) (node (lf 35736342749213) (lf 6241755211) (lf 3440961) (lf 35736342749213)) (node (lf 7046832169) (lf 66526426882121) (lf 3539325) (lf 7046832169))) (node (node (lf 112711552868493) (lf 3691405331) (lf 1941613) (lf 105564793733166)) (node (lf 48932092846101) (lf 1441187618913452080) (lf 3326211) (lf 48932092846101)) (node (lf 53330676293657) (lf 13960298638) (lf 3490135) (lf 53330676293657)) (node (lf 11745468587) (lf 1810525) (lf 138548129792016) (lf 11745468587))) (node (node (lf 10671480971) (lf 31339772698647) (lf 7584194641) (lf 983094)) (node (lf 3959660571) (lf 1679561) (lf 3522845) (lf 3959660571)) (node (lf 1335331) (lf 132506252353741) (lf 3228003) (lf 1335331)) (node (lf 12685025453) (lf 138553297895628) (lf 10603446300) (lf 12685025453)))) (node (node (node (lf 11208351879) (lf 1450033) (lf 958565) (lf 10603749406)) (node (lf 3422740499) (lf 1414163272302936090) (lf 8121131093) (lf 16107044931)) (node (lf 1288047087694561294) (lf 14564270279) (lf 3424567) (lf 1288047087694561294)) (node (lf 1368103) (lf 14832803989) (lf 3375481) (lf 1368103))) (node (node (lf 5033287691) (lf 106114751766673) (lf 16175145161) (lf 704547)) (node (lf 47830836371475) (lf 68723839311901) (lf 1711436585126035516) (lf 1876088)) (node (lf 53328528793625) (lf 5436448781) (lf 3547567) (lf 53328528793625)) (node (lf 15637749927) (lf 66526963769369) (lf 86871082516496) (lf 15637749927))) (node (node (lf 17043571204103) (lf 4094107701) (lf 16980517101) (lf 15369355310)) (node (lf 6789122479188201341064) (lf 106115557105825) (lf 3482023) (lf 6789122479188201341064)) (node (lf 123705863954585) (lf 62128917192781) (lf 3440987) (lf 123705863954585)) (node (lf 11745452171) (lf 6510321693) (lf 10939990040) (lf 11745452171))) (node (node (lf 11745222791) (lf 1396146124410372118) (lf 7583965233) (lf 12482953274)) (node (lf 2080595979) (lf 1876173) (lf 3490079) (lf 2080595979)) (node (lf 1368227) (lf 123709085524113) (lf 3309929) (lf 1368227)) (node (lf 15906349229) (lf 1585320401323098144) (lf 442396) (lf 15906349229))))) (node (node (node (node (lf 1335431) (lf 3288719375) (lf 123709622460577) (lf 15033171996)) (node (lf 114908697059465) (lf 35737953558553) (lf 132506990739632) (lf 138550948364346)) (node (lf 86871821664394) (lf 1646791) (lf 3309861) (lf 86871821664394)) (node (lf 10773348927599370633250) (lf 1728658) (lf 3244399) (lf 10773348927599370633250))) (node (node (lf 1122313) (lf 62125695688721) (lf 1908963) (lf 10604183582)) (node (lf 12013723795) (lf 103366643761306) (lf 134705476960436) (lf 1876054)) (node (lf 87971601793174) (lf 14564270217) (lf 3440955) (lf 87971601793174)) (node (lf 96218610196615) (lf 1540279456911376406) (lf 3187075) (lf 96218610196615))) (node (node (lf 10403029131) (lf 132503030800529) (lf 15906463915) (lf 16107462768)) (node (lf 47832446984199) (lf 139100906021037) (lf 139104597278908) (lf 47832446984199)) (node (lf 35736342732825) (lf 14832771277) (lf 3211591) (lf 35736342732825)) (node (lf 15637881001) (lf 119311240331416) (lf 102264245534736) (lf 15637881001))) (node (node (lf 9731956875) (lf 16443154611) (lf 139104396091597) (lf 12885426230)) (node (lf 7969822190145161560200) (lf 106115221553312) (lf 3522833) (lf 7969822190145161560200)) (node (lf 123705863905425) (lf 16174948557) (lf 3408225) (lf 123705863905425)) (node (lf 3020251149) (lf 68725987057741) (lf 10201096216) (lf 3020251149)))) (node (node (node (lf 89070240874630) (lf 11142049619144025096206) (lf 123709555343520) (lf 16912449564)) (node (lf 7674566190327676371080) (lf 66524816023577) (lf 7852417075) (lf 12885729344)) (node (lf 51129237069845) (lf 1646665) (lf 3244331) (lf 51129237069845)) (node (lf 1417385) (lf 6241853525) (lf 3359091) (lf 1417385))) (node (node (lf 110511187435657) (lf 132503030849709) (lf 1859783) (lf 442403)) (node (lf 117108257235091) (lf 35738222026797) (lf 1693419988130136120) (lf 15369764960)) (node (lf 1318945) (lf 1679563) (lf 3350935) (lf 1318945)) (node (lf 1384489) (lf 53332287348809) (lf 3416479) (lf 1384489))) (node (node (lf 13624369291) (lf 8855301943827363070096) (lf 129757540335786) (lf 16912769148)) (node (lf 86871553228934) (lf 1135012671898681516) (lf 3195139) (lf 86871553228934)) (node (lf 53330676293661) (lf 14027415695) (lf 3359063) (lf 53330676293661)) (node (lf 32438747488267) (lf 190221686292506) (lf 15369109520) (lf 32438747488267))) (node (node (lf 10671497359) (lf 16443220149) (lf 24562761774) (lf 827446)) (node (lf 32437539397651) (lf 811075) (lf 3244315) (lf 32437539397651)) (node (lf 1008894837821472912) (lf 16175079633) (lf 3539297) (lf 1008894837821472912)) (node (lf 12684992683) (lf 123160135106764) (lf 131951596797976) (lf 12684992683)))) (node (node (node (lf 4765048839) (lf 96768768688270) (lf 827491) (lf 10603642910)) (node (lf 1812111379) (lf 1531963) (lf 203416228479026) (lf 138551351017536)) (node (lf 1302559) (lf 5436416009) (lf 3457327) (lf 1302559)) (node (lf 1876141) (lf 16443449557) (lf 3539315) (lf 1876141))) (node (node (lf 1006739467) (lf 106114751783057) (lf 127558517047462) (lf 12885426211)) (node (lf 47830836387863) (lf 33539064438813) (lf 1711436585663037532) (lf 16107044965)) (node (lf 53328528793629) (lf 5167996941) (lf 3473729) (lf 53328528793629)) (node (lf 11879653543) (lf 66526426882073) (lf 3383707) (lf 11879653543))) (node (node (lf 112161729912970) (lf 102816485367955) (lf 68727060930637) (lf 11677491246)) (node (lf 48932092911641) (lf 1441187618913452064) (lf 3350935) (lf 48932092911641)) (node (lf 53330676293649) (lf 13960265870) (lf 3539287) (lf 53330676293649)) (node (lf 12550774955) (lf 6510321749) (lf 10200776728) (lf 12550774955))) (node (node (lf 11745222795) (lf 1396146674501828646) (lf 7584194609) (lf 16912449590)) (node (lf 32437673615379) (lf 1745097) (lf 3359007) (lf 32437673615379)) (node (lf 319523) (lf 123709085556881) (lf 3309923) (lf 319523)) (node (lf 11879686285) (lf 1843297) (lf 286748) (lf 11879686285)))) (node (node (node (lf 13355835527) (lf 35737416622125) (lf 1876195) (lf 10603905054)) (node (lf 10134659219) (lf 1414162721943142426) (lf 112434676557187076642734132) (lf 983107)) (node (lf 1288046537603203086) (lf 14564335817) (lf 3506487) (lf 1288046537603203086)) (node (lf 30239724216359) (lf 9003002018649834406036) (lf 3408249) (lf 30239724216359))) (node (node (lf 2885902347) (lf 132504104607917) (lf 16175145129) (lf 1335382)) (node (lf 47832446984211) (lf 106115557187765) (lf 139104664527069) (lf 16913309820)) (node (lf 35736342749201) (lf 7315628109) (lf 3178821) (lf 35736342749201)) (node (lf 12416589993) (lf 123709622493337) (lf 9663963152) (lf 12416589993))) (node (node (lf 25840603766799) (lf 3825639445) (lf 16175177933) (lf 131953073193006)) (node (lf 7969714099905612644488) (lf 869298094524989600) (lf 3514795) (lf 7969714099905612644488)) (node (lf 106113677910161) (lf 53331750395921) (lf 3490139) (lf 106113677910161)) (node (lf 12550758539) (lf 6241820701) (lf 95667712540696) (lf 12550758539))) (node (node (lf 11745353871) (lf 1515577) (lf 132507057856689) (lf 123157785346106)) (node (lf 3959676955) (lf 1876181) (lf 3522847) (lf 3959676955)) (node (lf 1400995) (lf 132505178546321) (lf 3342697) (lf 1400995)) (node (lf 1433647) (lf 1585320401323032608) (lf 12482723868) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89e11382290ca9 0x89c2e182250b91 0x1b1e18f8300844f 0xc6e1ac831b06a9) (w 0x14c427bc5b709ed 0x14c2365c1190d93 0xef42f746cd8b6e 0x462367c6c10d62)) (q (w 0x12c04046d181fe 0x1b561b483548da7 0x14e229dc4e10a75 0x1b5e27e82db09be) (w 0x14d436cc5a30b41 0xb6c36ec4ad0db7 0x1b8607f867e8dbf 0x13fc25784e10b49))) (q (q (w 0x14562db85148dc7 0x1684372c5a30ad1 0x1ba625784010dcf 0x1672375c4f70ac9) (w 0x16dc29146ed8b6e 0x16f2377c5650a47 0x1462378c62506c6 0xd0436346ed8dda)) (q (w 0x13fa37ac3570de7 0x76c10d44ff89c2 0x1be61ee860a8def 0x182a37dc0c50da1) (w 0x40c15246fd8562 0x18540ed86188dff 0x1c0e065812a8e03 0xd62382c0ff0235)))) (q (q (q (w 0x4fc2e646f58dea 0xf7430247078286 0x4bc20083ff0762 0x1c2e1b883568e13) (w 0x9da386c1610255 0xacc16a470f8512 0x4f405a811c8e23 0x1c5629185308e27)) (q (w 0x58c09547178532 0x1c6e22e84848e33 0x1c7616c86c90239 0x103a38fc2910335) (w 0x16bc2b347218782 0xdbc20747238b5a 0x1c9e03f81288e4b 0x1942394c63f001d))) (q (q (w 0x138c2d5472b80fe 0x15ae2b6856a8e5b 0x1cc61ff872f8a72 0x103a399c24505cd) (w 0x136c28e473586f6 0xffa39bc27b0a3b 0x16bc29947398dd6 0x1cf616c873b8b5a)) (q (w 0x15942acc5b70ab1 0x1d0626f852a8e7f 0x13e4292c5af0a49 0x1d063a0855e8e87) (w 0xb623a2c5590b55 0x18e400747318e62 0x190e321800e8c73 0x141231ac635001d))))) (q (q (q (q (w 0x2b40c384e90b12 0xfac1b58300815b 0x102c20784e987da 0xfb41b2840c8a0b) (w 0x14141e083bf0602 0xfb41f583008b13 0x1d260fc82e48e8f 0xb6238fc2930e3d)) (q (w 0x137428b474b8e5e 0x145e03a864289bb 0x14623a6c3650601 0x1b6c257474f8b6e) (w 0x1d4e3a785308ea3 0x137c28f475584f6 0x1d6627e827b0eaf 0x1d6e21184250985))) (q (q (w 0x13ec3aec5a30aa5 0x153a3b0c3a70ebf 0x1d962ce87638b6e 0x9f23b3c51d09f5) (w 0x33a3b4c4fd0eae 0x18c400740cf814a 0xb2c11582e48c63 0x19ac14486aa8ed7)) (q (w 0x94c13e476d8d16 0x19ac1d886748edf 0x15923b9c66d0ee3 0x16bc2d647758ec6) (w 0x137e26f84fc8eef 0x1aca27ec6cd0a9d 0x153e336868d0512 0x196415f82310335)))) (q (q (q (w 0x7d433e86a70c7e 0x41403a81288d9b 0x19c42c486768ef3 0x1afc327871e8ef7) (w 0x85a3bec2c10586 0x18fc0cd477f80fe 0x14fc179463f8d4e 0x5fc0c082a28f03)) (q (w 0x108c21284c48f07 0x1c7e3c1871f0f0b 0x193e35f864f0335 0x1afe14882930e3e) (w 0x10ea3c1c46d0d85 0x135c284478788da 0x32409344d7830e 0xb0c15245098206))) (q (q (w 0x1e2e16182a68f13 0x11423c6c1db0429 0x1fc096478f83b6 0x1e4e292851a8f23) (w 0x1e5e13e87958536 0x1d1a3ccc2530535 0x16bc2ad479b86f6 0xf3c3cfc5510f3b)) (q (w 0x18a43cd86248f43 0xe141e7479b8c46 0x1e961b786c28f47 0x1e9e165823f05c9) (w 0x9b43d4c39d0161 0xd441a183008f57 0x1ebe1b287ad881a 0x183a3d5c09f0f55)))))) (q (q (q (q (q (w 0x198a3d8c2b30562 0x4723d9c5fb057a 0x18b400746d78dae 0x1ea605087a88c5b) (w 0x122a3dac0ed0c0d 0x11423dbc31f064a 0xec433047b9809e 0xf9435a47bb8cb2)) (q (w 0x7f422847bd8c0e 0xd2423547bf83de 0xbec1c147c18846 0xc341ab47c385ee) (w 0x63c0ca82948f8b 0x1f2611182da8f8f 0x149c2c9c5a30b25 0x16de2db858e8b47))) (q (q (w 0x16b43e5c49b0975 0xb5c29984d989b2 0x1f360df824a8b5b 0x12ec3e7c73b05ad) (w 0x1f4e39d84ba8fa3 0x16443eac5af0a35 0x1f6612882a28faf 0x100a396c72d0b1d)) (q (w 0x9a416644038dce 0x12ec26d85b08fb7 0x9a415244db8b42 0x1ddc2cf45a184c2) (w 0xb5c38a829a8fbb 0x169c26547df84a6 0x61c00085010fc3 0x1f961de84ae8fc7)))) (q (q (q (w 0x16423f3c49b0c4d 0x126c35545918b5e 0x163c24947e98d5a 0x1fae128858f89c6) (w 0xe6405847ed8a62 0x1fbe19380328733 0x23f3c7e70c51 0xd5a265c4cd0996)) (q (w 0x126c24a44cd8046 0xa643c9827c8fe3 0x1fd612982788fe7 0x138e29884e30a32) (w 0x17c228cc2b305ae 0xa723fbc2870512 0xa2432a47f98e2a 0xdb418047fb8ca2))) (q (q (w 0x1386270852c8ffb 0x100c296c28d0fc9 0x148c2d54403877a 0x1ffe03d812a8fcb) (w 0x2006026804f08a5 0x153c146815b0bd5 0xa2416d48038d66 0x201e22e844c900b)) (q (w 0x2026264839b07dd 0x1312405c1db042d 0xaac26348099012 0x1174261480d8932) (w 0x2046144861a901f 0x4a2409c253092d 0xa6240ac04d0096 0x7e410b47938f26))))) (q (q (q (q (w 0x7d410b481783e6 0x6dc10b481983de 0xa340ad85e89037 0xdb41ab481d8eda) (w 0x208621e8484903f 0x1322411c4550909 0x126425748258736 0x20a60b18126904f)) (q (w 0x18b2415c36f0811 0x1c0a416c07b00fe 0xb0c263470380f6 0x197c11185d0905f) (w 0x1a52418c1ff044a 0x840964833851a 0xaec300483580f6 0x20e61ca8300906f))) (q (q (w 0x93a41dc07f06a9 0x1f542ad483d832a 0x20fe1db84ae8fab 0x77410d48418936) (w 0x1d361b5874c9087 0x1d263e081fd0e91 0xd42422c07f06b1 0x1774007484786de)) (q (w 0xb9c13482e48bbb 0x43f0853e9093 0x62400747e185e6 0xb8c0df82948313) (w 0xdec180484b85ca 0x103c1a3840a86f7 0xbd417d83c7109b 0x4a40528718909f)))) (q (q (q (w 0x103418f840a90a3 0x215615584c890a7 0x181242bc3970985 0x584094485981ea) (w 0x1d2c1fe485b80ca 0xfc417d83f28e97 0xfce1b1840087e3 0x171242ec15d0a11)) (q (w 0x2186328885f80be 0x462375c6eb07f9 0x16bc27c4863816e 0xf3c3ea827890cb) (w 0x4723eac38504a6 0xb5a433c2790ece 0x1d4416b4869857a 0x21ae12284868ea3))) (q (q (w 0xcb22adc8650ab5 0xbcc29f85a70a96 0xf041df83008a7f 0x87421c848a8a97) (w 0xa3c16d84b110cb 0xdd61ba837a90db 0xdee133826f0545 0x175a437c0eb0231)) (q (w 0xd2438c5b90266 0x21ce04a80910032 0x86a43ac3db07a1 0x1241aa481b9036) (w 0x1cfc1fe4877809e 0x15b42ca4879879e 0x12b243dc55f0922 0x14bc2a6487d88f6))))))) (q (q (q (q (q (q (w 0x21fe000832d09aa 0x1552440c1590255 0x220e13c87578eae 0x4643b3c76704f1) (w 0x154c37283fc910b 0xe943af811c8aa7 0x1d863b081188dcb 0x5242fd4887818a)) (q (w 0x222e1ee85fa9113 0xffa39dc73b0979 0x5a42c4488d86b6 0x15562b68554911f) (w 0x1852290c53d0a41 0x7c1a8489181da 0xaec14d401f86aa 0x122c0e382e69127))) (q (q (w 0x5a41714895848a 0x2266290827c912f 0x46244dc73f07fd 0xd24204489d818a) (w 0x1d741d2489f869a 0xa340b485de9143 0xf42451c6510ff6 0x1dd41fc48a581fe)) (q (w 0x150c17948a7874e 0x22a60b1884c8a87 0x157a455c14f0bf5 0x31413c455f8ada) (w 0x22be15582e0915b 0x22c62068395081d 0x1002459c4390955 0x4c443148b586b6)))) (q (q (q (w 0x6b60be81ac916f 0x129a251c4250945 0x60412c44a7884a 0x7860bf81e084b3) (w 0x1102252c4250949 0x108c23544418842 0x20b603a882c88d7 0x10ea0e8c17903a1)) (q (w 0xbac196443b8832 0x127e20e849e865b 0x69220dc41b08b5 0x5dc0d141a582ee) (w 0xc1617483048347 0x1e1a20ac17b0829 0x1cc42144198832 0x116e3be86be80e7))) (q (q (w 0x21fa35fc81d0d55 0xbd43d7477d85d6 0x134e26980008f0f 0x226ac4d50001) (w 0x134400044cf899e 0x134628081868003 0x61a280c503030d 0x150417941878a0e)) (q (w 0x140e2c3846e85e7 0x11ba283c58508dd 0x16bc278446f8b16 0x13962c684e489e3) (w 0x13ca275c56d09d5 0x14f427344f38ada 0x13b629e84ec89cf 0x15c227ac53d09e9))))) (q (q (q (q (w 0x169c2a2453d8b4e 0x15162d485728a83 0xbca267c5a9099d 0x166c2ba42f38b52) (w 0x62cd80008adb 0x134a280c59b0a01 0x158c2a144d38ac6 0x1436297850c8a87)) (q (w 0x1352289c52f0a25 0x5f400744d58a5e 0x6360c6800e82fb 0x3a0c1c183001d) (w 0x5fc007417582ea 0x6060c0800e82ff 0x3a0c5c18b001d 0x184c007452f8c76))) (q (q (w 0x15c6323800e8ac7 0x3a2b9c5f9001d 0x170400745758c96 0x1e003819a801f) (w 0x66a005c00b0335 0xbbc20a400d801a 0xb0c38f419b882e 0x161617e8786882b)) (q (w 0x5f22c3c30306a1 0x3d4449458b804a 0x2c00381808b1b 0x169e15882d68b37) (w 0x46a2d4c28f10d1 0x220c1d245af8ab6 0x12bc3b283a48b83 0x194445180c50bf3)))) (q (q (q (w 0x18ee076889c8c27 0xf42323c0e90251 0x15e2325c4bd0e8a 0x1b6c258471f89aa) (w 0x87421c878785b6 0x18b23d7c489090a 0x18b6005800d000e 0xb941498291047e)) (q (w 0x42240ec65d05c6 0x3b4431487f800a 0x5a42ef85fb1107 0xedc4504893825e) (w 0xb0c26448a189f6 0x22be13f88ae9173 0xcac1a7864707a1 0x22441e846478896))) (q (q (w 0x191e225832b0c8e 0xf3a448c455096d 0x1e7c1d248bb8e8a 0x2dc45fc3cf117b) (w 0x962460c385076e 0x7b43e382a310ba 0x6fc1b8824d032a 0x230e23984ac8f8f)) (q (w 0x3b41e7855d0db2 0x194c13f87c70c2a 0xaac15d82e305ca 0x17ec1ea84b70976) (w 0x126c32f8659070a 0xc041f586610cc6 0x191a3e3c4050cba 0x15642db84910826)))))) (q (q (q (q (q (w 0xf543a487c70b56 0x19641c284050bf6 0xfac33086630936 0xb52323c65d0602) (w 0x16c429d86d910fa 0x1fec3d984bb0b6a 0x126c1ea86470caa 0xc041f586630cc2)) (q (w 0x184a323c65f0cba 0x5a430a85df076e 0x1f4c434461382c6 0xe1430986550f66) (w 0x22c432c88a3025e 0x198c24d85fb07aa 0x1984323861387d6 0x17e2323c65d0602))) (q (q (w 0xdbc30945f98172 0x197418086610c8e 0x191e2ad83ce8c27 0x18542ef80ed10c6) (w 0x1f1e097816302d2 0xaec07a88bb0975 0x21f624783ce8ff7 0x230245dc4bb0b1a)) (q (w 0x59c30a85df01da 0x16c3be48c582c2 0x116e22d82e2918f 0x12ea464c2531109) (w 0x126c1f282bd0e7a 0x177a465c14b0e7b 0x16d40b3853b0b52 0xaf439e84bb044e)))) (q (q (q (w 0x4bc24d865507ca 0x224c05b88a08b53 0x177c0b18615070a 0x228632c889382d2) (w 0xedc466c0b90749 0x18ec30a815d0bbe 0xb6c29884f70ec6 0xdc411386511146)) (q (w 0x195409783850bf6 0x102c32c865f1142 0x233e33086130812 0x17e2468c01d02f9) (w 0x234e32885f9851a 0xa3405c82530b81 0x198c16186530ca2 0x17061c288d30936))) (q (q (w 0x89c1d284fd05a9 0xa3c32883710172 0x131c15585c10caa 0x22c4469849b0cc6) (w 0xeac32f86610c26 0xe141df85df072e 0x197418088cf0cb2 0x136e26d84ae89fb)) (q (w 0x17061d280b90ca1 0xaac16b85310ec6 0x1954331828f098e 0x4bc2fd88a10b52) (w 0x19642ef838509fa 0x233c1d583bf072e 0x184c32e83010cbe 0x4e437244fd8cc2))))) (q (q (q (q (w 0x20aa450c3b7016e 0xdbc45846138c26 0x233e27e865d0602 0x167416b880d095d) (w 0x23562ab87630a76 0x160620d85430b01 0x1f4a38fc71f0335 0x234a3e9c86907ca)) (q (w 0x117433148d38936 0x195414787af11a6 0x19642ef83851126 0x184c1d583bf080e) (w 0xc0427e88cf025e 0x4aa27ec6610cba 0x123c257461380d2 0xcc071448f84f2))) (q (q (w 0x1fee1f287fa919f 0x9fc25c82ab05c5 0x16ac25584af08e6 0xb0417248d38b3a) (w 0x118424348d7847e 0xf9407a88ba91b3 0x3b41f283ce9177 0x237613784c891b7)) (q (w 0xf32137c26f094d 0x9bc264487b90f6 0x1974316426f8986 0xb2417382930987) (w 0x215e1ca88568c5b 0x92417248df84de 0x1224190848691c3 0x924316881c91c7)))) (q (q (q (w 0x53c0a686550b86 0x18b644485df025e 0x207616482430985 0xff2472c24905cd) (w 0xff2473c4bb0e46 0x962474c2d70e5e 0x23b615388eb84c6 0x1ce408c48ef8552)) (q (w 0xc7c192871a8e73 0x23ce128827891e3 0x39a47ac3750819 0x1eae17180e50f56) (w 0x23de16081d7054d 0x394073809f0161 0x140428781d0813f 0xffc39184bc8163))) (q (q (w 0x143e22f844a8a03 0x1b1e1ca83470d8d 0xb5a391c45f0909 0xacc16c48f98566) (w 0x119416384c891f7 0xa9c054825891fb 0x10e438d48ff8546 0xbdc17d84fc9203)) (q (w 0x240e1ba871a89fb 0x1c8a482c73f07a1 0x15641e6472386ea 0x242605a8118920f) (w 0x208a485c56b0801 0x16ac1fc84b706b6 0x1312411c3db0aca 0xcac2c3490d88d2)))))))) (q (q (q (q (q (q (q (w 0x22ee15d88ba8b0f 0x15641d185870799 0x1bc09445878ec6 0x24461978300921f) (w 0x1df42a482f10609 0x54020809b09aa 0xe941d183cd079e 0x1526455865485e3)) (q (w 0x2332455c4650989 0x5418248cd8766 0x12da489c3a50746 0x245624d84ab08e6) (w 0x245e180846304dd 0x208a178c38505e1 0x12c1aa48239166 0xf0a48cc33108a6))) (q (q (w 0x246e22e88f110ae 0x2452411c59d1045 0x159c2b487770db2 0x11ec16d491587f2) (w 0xcbc287491d8962 0x1b9e37383fc8a1f 0x207248fc2c90985 0x207617382e3047a)) (q (w 0xfba48fc2cb123d 0x2244331492185ee 0x20760b2881c9123 0xa4448f88ab0985) (w 0x116a261c81d0526 0x1f74255445b8586 0x245423a8479096e 0x156417844758936)))) (q (q (q (w 0x24562b2881d8ec6 0x1eec48fc62b0cae 0x1672491c65b0cb2 0xfe423c84ab103a) (w 0x196431586571246 0x196c33087bb0cbe 0x249e062811c924b 0x1522494c3850b0d)) (q (w 0x170c44485df0986 0x248c1fe83f906c6 0x11d433189250932 0x196c3dd86610cbe) (w 0x1c6c44884848987 0xfe4255835b0872 0x15262b2859d0b56 0x1d8c315865705e1))) (q (q (w 0x17ea178c5490ab2 0xd6c24481f50c5a 0x131448f83fd07f2 0x126424d866308ba) (w 0x196433084c305e2 0x6b2178c65b0f76 0xd0c41c44c3803a 0x170e19883548a93)) (q (w 0xd42315c32f0da9 0xd9c3fe462d865e 0x23c442b83008dab 0xbec1e147bb88ba) (w 0x13c09443c385ea 0x21aa444c3590ffb 0x24541fe486b887e 0x16be2d783ce9123))))) (q (q (q (q (w 0x100248ac3330ef9 0xc341ac491f8762 0x113419881e09247 0x222c32d49258896) (w 0x150448942f185e2 0x15542ca45418f02 0xbec233826e9117 0x24ae0db81ac84df)) (q (w 0xe8a496c3850749 0x126c3a8492f870a 0x2dc1c286e48ea3 0xf343cf83a89263) (w 0x20b442e884e9267 0x22ec46d86530c2a 0x155c2a884e10f3a 0xe142c3892f0b56))) (q (q (w 0xd0c18183550cb2 0x10341d583f50b0a 0xbc427e874d081e 0x17ec33183e50cba) (w 0x12ec24d86608b0b 0x161c32a85ab0f66 0xeac32c83850f8e 0x197417884fd0e9a)) (q (w 0x16142fd866307ca 0x194e3a0829c8b0f 0x1f1c32f85a90cc1 0x198c1f28585070a) (w 0x16a617886590bf6 0x1224330821d0e79 0xe143e386550b52 0x10241fa889f0cb2)))) (q (q (q (w 0xf942c2812f0b0e 0x197417884fd0e9a 0x245a2c2c6630bf6 0x23542e045878e8e) (w 0x4bc4498655051e 0x19841d58585081a 0x19641c283c10bbe 0x197417884fd0e9a)) (q (w 0x15743ae85c08b53 0xcac2d483d5079a 0x19642ef8351070a 0x1d342c383c1063a) (w 0xbc42c2865d09fa 0x228c16d45a98756 0xcac1e685610a76 0x1954113830706a2))) (q (q (w 0x19641c28893118a 0xf54207812f0cc2 0x16a420485fb0e8e 0xbc432e84fd0e9a) (w 0x240a2e0c65f0b0a 0x16a42048747087a 0x19742c284fd0e9a 0x24c2178c5c105e2)) (q (w 0xd3424244fd8272 0x2e43ea45858602 0xe14323889c8b53 0xff426c85668b83) (w 0xfa40a688e689b3 0x1976037812a8cab 0x17f232fc0f5079d 0x774228466187ba)))))) (q (q (q (q (q (w 0x19ac1ed88908cc7 0x26405647b38cee 0x7a406a839104be 0x45408983cf0366) (w 0x13d42ac82d705b2 0xac42b785650a76 0xaf41f4874a8133 0x3561c28878815b)) (q (w 0x19d20f4c46d0e55 0x76c154425f851e 0x1cae026817e89eb 0x23ea3a5c1cb042d) (w 0x77c154473b8e76 0xef414788e88f8f 0x3dc07d84d4905b 0x87c11084d081ef))) (q (q (w 0x224e09b85fc81f7 0x61e10f8221030d 0x87e15382630551 0x19c4006800b0c61) (w 0x227e0f483568443 0x1502451c49b0921 0xf5c1ec83f30eea 0x185c2e28141070a)) (q (w 0x1bd444f866b00e2 0xeac33786690ce2 0x194418f830f05ee 0x19dc478867308da) (w 0x24aa3bac31d07b6 0x19ca00ec01d0426 0x19dc2a0871b06ba 0x66c43d849b093a)))) (q (q (q (w 0x1d7448985470a8a 0x15941e683f90aba 0x19ac1958929070a 0x19bc33483510cea) (w 0xc74192830f0756 0x10da187c775063e 0x121400e835d8886 0x1712221c3510916)) (q (w 0x194430b807109fa 0x110c339846d03d2 0x178433586f500b2 0xc7c187866d0782) (w 0x19c417b8325063a 0xaec32a430f8756 0x110e1ee8878863f 0x16aa110c0070441))) (q (q (w 0x17f224ec4b71252 0x127624e84fd87ca 0x117433b849b0cd6 0xf322a0c3ab08aa) (w 0x104c225832b09fa 0x16dc33583850922 0x126c255859d0ab2 0x150424284390756)) (q (w 0x1d1c48d44fd8cea 0x13f433b87bb04de 0xd5a27ec30f0ce2 0x1984448401d803a) (w 0x152c33681410a83 0x19ac1c288a10bc2 0x1c430b85c50cea 0x18b41ab889f00b2))))) (q (q (q (q (w 0x19441d5862f0cd2 0x19c427e867308da 0x151611d821689fb 0x208a32ac1db054d) (w 0xf6c335849b103a 0x19a440786770cea 0x1b1c1d5866f8c5e 0xc041cb836f0cda)) (q (w 0x19c418784fd06ce 0x15941c289068eeb 0xeac33083f90cd6 0x13f4330c35b0656) (w 0x1dd433981e906b2 0x2cc45e83d2903b 0x4a4095838501d2 0x207433684070cd6))) (q (q (w 0x19cc0f483590656 0x7a627e83ab0eea 0x155c27f88830bf9 0x4e405b8385074a) (w 0x17141df866b0bc2 0x13f41d583710e9a 0x1dd60f486170ce2 0x17140a0880f0f65)) (q (w 0x1ece317866906e6 0xe0c23680710ca1 0x19841ac87b30ce6 0x13f4363830f0756) (w 0x19b40f486170ce2 0x19861cb82fb0eea 0x199438280590de9 0x19442b7878f09fe)))) (q (q (q (w 0x1714236814107e6 0xd9c1a483690ce6 0xeac33883010de6 0x7a430b84fd061e) (w 0x7a63ba866d0cc2 0xd621a4c46d0ca1 0x10cc229436780ee 0xfe61ed83f889fb)) (q (w 0x234c257828f0ccd 0x19cc33a85e10936 0x19b41b78407077e 0x15941d5835b07f2) (w 0x22ec2fe428f8b3a 0x1e743bb855709c2 0xc0c1d5892f0aa2 0x10bc22543f983d2))) (q (q (w 0x24bc1c287a0880f 0x19d424d849c8cc3 0x101c22a84630cee 0x7a41d5866b065e) (w 0x101c3a683c2880f 0x1782203c67105f6 0xf74336854b116e 0x13fc2fe80ed0cc2)) (q (w 0xeac335892f0aae 0x19c420381e90606 0xa7407a85fc893b 0xfe433b84c70556) (w 0x86c0e581db0cca 0xe5c1ca807f086a 0x19ac497855709c2 0x101c180849d0c2e))))))) (q (q (q (q (q (q (w 0xc0c1d58671061e 0x21b433343f983d2 0x152c0b1812f0bc2 0xa3c33a866d081a) (w 0x14ec1cb83950cde 0x24bc3b1859d0aae 0xc0424e86170cd6 0x7a418183ab061e)) (q (w 0x11b433987bb0cee 0x19c420383f90ca2 0xa3e159875083d3 0xf32187c07f06ad) (w 0xe8a1fcc3fd0e7e 0x18c2203c3d30f3e 0xf2224ec1050206 0x8821e2c3c505ee))) (q (q (w 0xdc420642218ce2 0x194614982e68793 0x1dc4453466f8486 0xd641ad83dd0606) (w 0x19ac318804f10ee 0x4a409580b30192 0x4dc2f0861700de 0x1bce09785fd0292)) (q (w 0x185a37ac29105c5 0x1bcc09787031126 0xd261a486728de7 0x5242fe473f846e) (w 0x1bce37985e10ee3 0xdc43bac1e9081d 0x4bc379866d0f43 0x1ece1de86748de7)))) (q (q (q (w 0x21ca40ec0710431 0x72604a81c90652 0xb9a194c0230199 0x6a410a482382be) (w 0xa9c05482a290db 0x21ee0fa848890e7 0x220e2b287631259 0xa4c11043fb87f6)) (q (w 0x3b408d48938522 0x22860a685f4913f 0xd4245bc2530925 0x99c12c48bb86da) (w 0x29c00d8180917b 0x234e3fc82d8918b 0x7d446ac263059d 0x240e053818091cf))) (q (q (w 0x86a483c1d911dd 0x222248bc17f02fa 0x94c13b488980ea 0xac40a582d89257) (w 0x1ac41b985cc926b 0x172a112c2250446 0xd341f7493786c6 0x125249cc4c7098a)) (q (w 0xd1c1c1493b84a6 0xbbc20b87e2927b 0x14c43a782768fc7 0xc00480cc927f) (w 0x1f763ee84b89283 0x1f12184c309103d 0x1524206481f80f6 0x11341a284529287))))) (q (q (q (q (w 0x251606283a4868b 0x1a3430d81410b91 0x25261f483fc928f 0x219a4a5c4610899) (w 0x8ac003494d818a 0x1c31a494f8462 0x4aa31ac6810016 0x8524a8c0cb00f2)) (q (w 0x2c003817f02fa 0x85402488d092a7 0x3431a48d1842e 0x255612c82a48c6b) (w 0x19da4abc2590541 0x25661ea83e50992 0x254a4adc87311a1 0x256c1534953801a))) (q (q (w 0x1c005856292b7 0x2576311800d0c46 0x257e262839b094d 0x1f7425649618992) (w 0x2c00686388fbb 0x4b24b1c691000e 0x1fea4b2c0c90206 0x1b9c25747fb8936)) (q (w 0x40c08286388dcf 0x25a613482a292cf 0x25ae0df81b90429 0xb1c232895f11f9) (w 0x184e0ac861291fb 0x129a4afc2c711fd 0x20641534825904a 0x9844b4496d83a6)))) (q (q (q (w 0x209641284a492d3 0x25be1ed83dd0c1d 0x19fc08281030c85 0x25ce0ae812a92e3) (w 0x25d62fd81490bbd 0x25de33f83dd0bfd 0x25524bcc45d090d 0x126c2ea49558b42)) (q (w 0x4a402582a692f7 0x21341fa404b820a 0x2314152484d8816 0x29c4ab48c58252) (w 0x154c49649578542 0x24c1a580568aa7 0x12c462434b811a 0x3941cc80dc8097))) (q (q (w 0x25a2015c0cb0056 0x95c15040e583b6 0x8ac118800d057e 0x76c22942a18422) (w 0xafc4b589528733 0xbdc1fa48c58582 0x25bc3de497d85ea 0x214e4be88528f7b)) (q (w 0x39615f80e505c5 0xb524bfc1ab0431 0xdf4180493f927e 0x8410c498186ee) (w 0x1d1c1f749838036 0x252a4c2c39b068e 0xb0c170494b83aa 0x117446e880e930f)))))) (q (q (q (q (q (w 0x13144c284c891bb 0x262622e84c4930b 0xdfc180498b8556 0x263e1928440931b) (w 0x17e24c8c3db07f9 0x10f418045f9876e 0x1c41aa499388be 0x58c207499586e2)) (q (w 0x1a141db85e2932f 0x19d41db85e09333 0x267619084409337 0x267e1d883b70bd5) (w 0x267c2f883b30d65 0x1a8c1de85e8933f 0x268e1c283d29343 0x267e4cf89a10d55))) (q (q (w 0xca396c72d0971 0x152c39a49a18646 0x8fc4ae49a585ea 0x222c24b49a7848a) (w 0x862445c385125a 0x24220dec1c3037a 0x144c2a649098262 0x16f40ab86208a27)) (q (w 0x8fc110454d8e0e 0x90c1104707848a 0x53c39849a9847a 0x32c31847318562) (w 0x15344a349ab8192 0x19be0b2866e8a9b 0x184a2cdc00d0b35 0x5ec3f146138196)))) (q (q (q (w 0x1f8e0ca88fc82f7 0x14fa47ec4231325 0x53c056453f85d6 0xae0c8802a815b) (w 0xaa483c009120d 0x554416402b800a 0x26607a8098905b 0x251e35a81370c1d)) (q (w 0x1f4231ac6810c69 0x840954993857a 0xf7407a80d4935b 0x21fe001887e935f) (w 0x121a4d8c56b07f9 0x101a4d9c4210846 0x101e1aa83030656 0x23424dac1490c01))) (q (q (w 0xb244ae49b7809a 0xc2603d83089373 0x158a386c06d0e19 0x13324ddc07d00ee) (w 0xaec3e549bd80fa 0x11341a2846a937f 0x11ae0068916868b 0x1c005800d0ae9)) (q (w 0x24b435149c18d7a 0x271624d86ac9387 0x41a4e3c1db12b5 0x75410a49c9814a) (w 0x236c3a284ba9397 0xb0415f89528e8b 0x273e05282a4939b 0x12424e8c45d1171))))) (q (q (q (q (w 0x209448649d3870a 0xf94460490d88d2 0x340c149d581da 0x275e20f80070016) (w 0x1b0a4ecc00d02f9 0x13c08349db8936 0x19aa4eec873054e 0x1f449149df9336)) (q (w 0x1f0421983529247 0xafc121895c8f83 0x16f417182e70582 0x53c30d812f029a) (w 0x1ae035821a93c3 0x23fa4f1c3b71259 0xd8c37449e592d2 0xaa4024881893cf))) (q (q (w 0x7e422649e98546 0x1d8c4f149eb868a 0x27be118886c93db 0x189423687010c2a) (w 0x278414985d893e3 0xafc4ae85f50292 0xd6c28049e18582 0x10fc243848b08aa)) (q (w 0xa5c4f089f1048a 0xb0415f895d0556 0xb0c314862107d2 0x7043d545018bea) (w 0x27860b482e70816 0xb9a4f8c1db13dd 0x124a4f9c29302d2 0x25ac4eb472d8e5a)))) (q (q (q (w 0x342ee49f592d2 0x17b400385ed0016 0x27e60e9887293ef 0x27ee006800702fd) (w 0xa8a4fec59309f5 0xb0c26249ff8586 0x6740e582149403 0x2e41d983fa9407)) (q (w 0x31405a85e887f7 0x15cc1ee8642940b 0x281e005800d000e 0x2c00680070c85) (w 0x15cc0a6800e9413 0x5340a485b89417 0x3d407f85f4941b 0x284607685fe941f))) (q (q (w 0x28142f080b70cd5 0x4e409e85cc9427 0x3e005800e942b 0x122a504c6af1411) (w 0x1b8c4844a1786e6 0x2866062827a8dc7 0xb92484c0eb1211 0xfc0e84a1b82be)) (q (w 0xfba50ec2990536 0x156c46d4a1f8686 0x24ee1c2893a9443 0x288e25186d50e35) (w 0xc0428784290c59 0x1b54511845d1042 0xf2c25d4a238946 0x16443bb829b092a))))))))) (q (q (q (q (q (q (q (q (w 0x21c01943cb8a4a 0x89c34940878646 0x8dc17242279062 0xaf41f287449063) (w 0x289603685448e8b 0x265a513c23d05c9 0x1c824cbc30f063a 0x194c1e8472182ba)) (q (w 0x19ac50988c88ca7 0x28a602f811a9193 0x187a515c1630251 0x12c0934a2d80be) (w 0x28740c281a28097 0x1fd4129892b0026 0x68a517c5230e9e 0xa0c26b41a38026))) (q (q (w 0x7644f44a318516 0x1b6446184b893d3 0xb1431f48c38eee 0x271445b4a33858e) (w 0x28d60368128916f 0x85a51bc1ab0e51 0x1dc3944a3980ee 0x124c2d182989477)) (q (w 0x28fe1ed87d0947b 0x18fa520c0eb0c09 0x1142521c235045e 0x18fa522c45f065e) (w 0xe042454a4788c2 0x66c07b85789493 0x1fd414d88b70026 0x1d3c29185b70e1e)))) (q (q (q (w 0xacc259863d0d32 0x11dc2c04a4b84a6 0x7ac1c78319067e 0x12bc25687cb0972) (w 0x14c42ce85ab0e22 0x1aac3b689c51496 0xacc25986a50d32 0x28ba0f5c66b0d16)) (q (w 0xfc269850b0a22 0x148c520829a867f 0x16061b8840e88ef 0x20aa0f5c1eb0c3d) (w 0x1f44517c3ab07aa 0x1d4625989c50ea2 0x18120f5c1eb0cf9 0x3a43c84a41826a))) (q (q (w 0x148c3fa829b0166 0x5f2525c2530e9e 0x4a410c8983014a 0x1c44097821d0256) (w 0xacc525853105ae 0x5742074a4d80fe 0x4c19f4a4f86de 0x24ac14d82990136)) (q (w 0x14c43a785230fea 0x1a643b6825305ae 0x1a2c159866b0c7a 0x1cc2188800867f) (w 0x1fc526812914a3 0x19ac19f876d025e 0x181219fc68b03fe 0x1343944a4d8296))))) (q (q (q (q (w 0x29561ea840894a7 0x19f252bc19d04f9 0x294a0f5c1eb067e 0xcfe05282171306) (w 0x292e16b8a4b0a61 0x46c14e80590e95 0x294e0dc863e8e97 0x1d2a52cc19d0429)) (q (w 0x24523a5c4ff09c2 0xffc05d80c1007a 0x15ac368870510ea 0xa6c29584df0abe) (w 0x181248ac3db01fe 0x18f448a8a5b8576 0x1f6a48ac66b04a6 0x297617282e71032))) (q (q (w 0x8640e5819d0fe5 0x5a452e47f3842e 0x1df252eca1300b2 0xf9445284bd08ae) (w 0x2ec060805b0c0a 0x157c2d586d10e0a 0xa6c295852309be 0x8dc35485cb01fe)) (q (w 0x297e335863d0472 0x137c3688a5d0e09 0x245414d86a30a56 0x19ac12984b301fe) (w 0x94c30f8a5f0cfa 0x19f452d867d0cd6 0x9dc0f78a58922b 0xb94173827f0fb6)))) (q (q (q (w 0x245648a81ea8fb7 0x47a52cc1370c09 0x18123a1c29d0e86 0x297611b85cb0266) (w 0x18143ed80eb0f29 0xb94155867d0966 0x297433e866b04a6 0x7ac48a812f0c3e)) (q (w 0x1ca40ce80728f2b 0x2cc06482bb0f2e 0x1c0c095860501d2 0x1f6e03f815b0e4e) (w 0x2456351899f13cd 0x86c4ce8449086d 0x8440f89239246 0x214438c80cd0652))) (q (q (w 0x17a4146891502c6 0x19ac35587e90fb6 0x1e54354807f0966 0x8c411b85cb0472) (w 0x19f4335825303d6 0xff4069892a93cf 0x14ac293856b0a3a 0x1fcc0e5819d0532)) (q (w 0xaec03f82170432 0x1a8c30285e907d2 0x34e129816302b6 0x1fc10c881914a5) (w 0x1fce17282e71092 0x7ac335867d01a6 0x26f2069c9e70f2a 0x33419480211246)))))) (q (q (q (q (q (w 0x4a409587db014a 0x19ac11c823100fe 0x19ac33e82530fe6 0x34c097879503d6) (w 0x7ae4a0810881a7 0x132a3cac06d0b95 0xd942a547db8182 0x8ac130863e86cb)) (q (w 0x98617282e30462 0x12b23f9c43f12f1 0x197a0dac59d036a 0xe3424f492387ba) (w 0x127e2238358871b 0x148c298876d05ad 0x3ac33582530536 0x19f434586050562))) (q (q (w 0xac430249e78c3e 0x30401b84ca94a7 0x3ac437811b0176 0xa7c3a088a4806f) (w 0x304265803b007a 0x3fc08c811b0176 0x187c52089e68077 0xcfc09444cb8d16)) (q (w 0x21be03f833f8256 0x279e12988590535 0x2602520c0e90f31 0x297e205840d077e) (w 0x1db45254a618d46 0x1a2c30282b10996 0xa62525c67d0cd6 0x17a2501c92b1406)))) (q (q (q (w 0x51c0a785cb14c2 0x1a9c525812f149a 0x7aa525c6050d16 0xdf409480a50e42) (w 0x1a9c3a381610e1a 0x1b452580d30d5a 0x13843cc41eb8996 0x21640a783ff0ade)) (q (w 0x238c1ad87470d46 0x18141ea86a70912 0x1fc0ac833e8e1b 0x15ac1ff83630b96) (w 0x20b416b85e90a72 0xcfe34586ab0eda 0xf42390c45d11c5 0xd54195867d10b2))) (q (q (w 0x1cc41ad84cb00fe 0x14c42ac8a4b07aa 0xac4351814f05b2 0x874345867d0c0a) (w 0x14c42918798905b 0x21642e5893511c7 0x19ac10e882d03d6 0x1a2c33e86050562)) (q (w 0x1aa422e870c905b 0x19ac351814f067e 0xf5426580d30d5a 0x19f430282b11496) (w 0x1f7a19fc82d0d16 0x7ac42c85cb0296 0xac4335876d067e 0x7ae345867d0c0a))))) (q (q (q (q (w 0x1e0219fc8e305b1 0xec1e88085066e 0x13fc2738559004e 0x2cc2b7856501c6) (w 0x3ac1ee873907fe 0xeac1dd83b904a6 0x9c413586e9122a 0x1a9434c84c70932)) (q (w 0x1a8c1b186ab0c7a 0xadc26840858d52 0x159427f84770076 0x1a641ee83ff0ade) (w 0xa2c129863d0d4a 0x8743358605010a 0x18fc164825b0d56 0xd8c52e822b0462))) (q (q (w 0x1aa411b85cb0d46 0x24f41aa403b8472 0xcac45240858636 0x3ac08d8059010a) (w 0x159427f85590c0a 0xec1ea83ff0ade 0x8dc2e586a306c6 0xee52e82390d52)) (q (w 0xa3417181690bd1 0xa4444b427184fe 0x9c442c88c9056f 0x19ac30f8a5d0076) (w 0x8c431f82c90d56 0x1afc48a403b8456 0x126413582e302b6 0x1aac302814d098e)))) (q (q (q (w 0xc6e2e586a30592 0xf44195807f0109 0xffc2b2855910b2 0xd8c1ea8605029a) (w 0x21635186a90b96 0x8ac118863f0636 0xc6e11c86a9046e 0x131c3a3836b132d)) (q (w 0xc6c0b182e304d6 0x8ac31f82c90076 0x19ac33e86a70462 0xee0f580d30d5a) (w 0x131a18dc1c712f1 0xc6c35489150932 0x9fc14888c8866f 0x12221b5c2c905c2))) (q (q (w 0x1d2c22e856f111a 0x296433e80eb07ba 0xffa1dcc2ab0d46 0x6a42b7881d126e) (w 0x3ac35183dd0e96 0x3ac1b582cb0c7e 0x1aa43518a590556 0x7ac01d86050772)) (q (w 0xee633e80d30d5a 0x1b8a23bc4650c7d 0x11dc14985e9133e 0x19ac26384c90932) (w 0x1814075836b0d56 0x34c35686a314b2 0x7ac170827f0cfa 0x131a1b5c03b0772))))))) (q (q (q (q (q (q (w 0x131e16482e104d6 0x26c2265c15b0ca1 0x5244f3852b07ba 0x181426585e9133e) (w 0x19f415582cb0c7e 0xdac30f84c70d46 0x34c35681eb0076 0xcdc14a44e78cd6)) (q (w 0x4bc0ad86bf0b96 0x139c17282e11436 0x19ac1b5861f098e 0x1aac0f580d30d5a) (w 0x3ac46442958076 0xa3430281310cfa 0xb2c31f89f30bd2 0xec06986ad0592))) (q (q (w 0x19ac35581eb052a 0x9c446443378c3e 0x5a4097866b0d56 0xcdc172860501d6) (w 0x187c14a81eb0076 0x1fc10c43378cfa 0xb2c31f81b906d7 0x58c42482e705ca)) (q (w 0x34c3568295066e 0x181214ac03b03d6 0xff42b784ff1212 0xf5433585e9133e) (w 0x11dc4b043378d46 0xb8419b82910526 0x1ab433e8a590772 0xa5401d81eb01a6)))) (q (q (q (w 0x6a41b543378d46 0xdae16482cb0c7e 0x12c421c89790109 0x267c1fe85690db2) (w 0x286c097815b0d7e 0xcdc30f836b05ca 0x1ab4335867d0d46 0xec35581eb01a6)) (q (w 0x2322042c29507aa 0xa562f4861f0262 0xa3414a816310dd 0xb2c31f89f30bd2) (w 0x1aac0f5866b0592 0x19f442c86050076 0x34e06986ad010a 0x9c40b181690529))) (q (q (w 0x181442c80d305ca 0x19ac33e803b010a 0x18fa01dc6ab03d6 0xc543c040858596) (w 0xffc1c88037067a 0x15ac089811507fa 0xde07584f309be 0x28fa069c14f0c09)) (q (w 0xacc35186ad138a 0x1a8c069867d0d5a 0x34e34586ab0eda 0x10341d583d509b5) (w 0x27143a8812f081e 0x1ab434586ab0eda 0x196423686a906de 0x1edc1a683008227))))) (q (q (q (q (w 0x72424641eb8912 0xacc08980d28393 0x19f4356803b0d16 0xa7401b852a81a7) (w 0x9da01bc0eb07d2 0x19ac12981138f26 0xa561dd841884e3 0x14f425784ad0af6)) (q (w 0x28f4293819b0db2 0x67c3f482530532 0x1a8c33e866b04e2 0x9c6355803b0cb2) (w 0x94c49583cb0a35 0x82435586ad138a 0x196433e866b04e2 0xdc30242718076))) (q (q (w 0x18f43528699025e 0x2ec26940378d46 0x83c13e806100c6 0x149c2bb84dd0a3a) (w 0x28f414c819b0a52 0x18f434c89c504a6 0xec32c867d0cd6 0x66c45b40638d56)) (q (w 0x149c07b85930af2 0x9cc13a82990e86 0x1a6403181a1041a 0xec32c867d0c7a) (w 0x19ac355861f04e2 0x16ac1f384ba80c7 0x94c39685b70836 0x160c0cd89c5116e)))) (q (q (q (w 0x18c0e68a310af2 0x19ac31e86a504e2 0x11b435686a30cfa 0x18e355803b0cb2) (w 0x167425782950959 0x15fc0cd88b70b6e 0x18f435284d70af2 0x271435682b50572)) (q (w 0x1ab452d806281ef 0x30438f40638cfa 0x164408f88b70176 0x1a6428f851b09be) (w 0x296c01b41a18c7a 0x3da01bc6ad0cd6 0x24ac089874f036a 0x94c4e282050406))) (q (q (w 0x9fc01b82e6836b 0x18c10e8203036a 0x34c33e866b0d56 0xec32c86a30c3e) (w 0x18e1248a16806f 0x67e145819f04ed 0x20ac24283ab1165 0x1f2c25c83d508aa)) (q (w 0x149c29186d90b56 0x5ea0dac36f0532 0x30445b82830516 0x1e5c2c9892b0176) (w 0x73c0e685270342 0x6d43cc820b0412 0x271430282bb01d6 0x1aa430f86ad0d56)))))) (q (q (q (q (q (w 0x19ac129865908da 0x2ee05d87da8183 0xec33e80c1006d 0x18144cf831e806f) (w 0x1a8c0af815b0b96 0x14b437687f48183 0x1ca406485e9051a 0x4a4059801b00ea)) (q (w 0x28c407b417b824e 0x15e41ed87cb0572 0x16ac0cf88b70336 0x149c291851d0b26) (w 0x94c356863d0d4a 0x3dc52d879881ef 0x304351817b01d2 0x19ac35686ab138a))) (q (q (w 0xdc33e803b0cb2 0x14f40cd40c181a6 0x67c45b84d101ef 0x18fc29085b704b6) (w 0x91411f85b50b56 0x7341ea81eb0f96 0x1c940da88b1081a 0x1a9423686a906de)) (q (w 0x1ab4129863d0d4e 0x1aac3358163138a 0x5ec52d86ac82f7 0x19f406980370182) (w 0x44a01bc03b0cb2 0x19f4129893f0406 0x30601d86590cd6 0x814104871705a9)))) (q (q (q (w 0x19ac33e80c104a6 0x1a2c3b6803b0cb2 0x124c1c684968183 0x14f4069c5990336) (w 0x302089c4d109ae 0x306345867d14a6 0x288a042c2c90109 0x21426484c50736)) (q (w 0x11b4354845d10d6 0xdc01d86590d4e 0x11b432c40378182 0x2162bc80d28077) (w 0x1032060c45d0911 0x187a069c1610702 0x5ac1e4417b9426 0x6861ca81ea833f))) (q (q (w 0x122a0dac3ab0811 0x1d1c20541cd86de 0x7ae1bc898c839f 0x90612382410c7d) (w 0xc6a134c2690989 0x9ac1344271846a 0x9ce1ee83fe84d3 0x122a13ac37f1041)) (q (w 0x297a141c43d06fe 0xa2416b428b82ce 0xad614485fc852b 0x1b1215cc3850fe1) (w 0x88c402431587b6 0xc7e1c284948637 0x86a19bc0410a7d 0x10fc50b433d80fa))))) (q (q (q (q (w 0xde60ce86f686d7 0xa9415481ef059d 0x150c19d84bc86ff 0x46a0c3c281030e) (w 0xbb41d4411b8d92 0x76c178433b85d2 0xe4603e897e871b 0x22721dcc21505e1)) (q (w 0x17021ddc0c50ece 0x1dc40d43cb87b6 0x10663de87a287cf 0x1aa20dc96d05e1) (w 0xe1446d406b83b6 0xbc2246c60d08ef 0x11b4312449588da 0x1b0226dc615098f))) (q (q (w 0xffc1fe83630762 0x13763c682f086c7 0x85a273c3db0aa5 0x11b42f744f3845a) (w 0x17844a685d88a4f 0x1fdc12f85e08a53 0x1fdc41985e484bf 0x284c05c85d88af7)) (q (w 0x160e00589fa8aff 0x13ec2ccc75d1259 0x18ec1ee86ea8b83 0x3400581068c2b) (w 0x1946488844a8c7b 0x2822364c46d0d25 0xc12371c2c7058a 0x117431243058a8e)))) (q (q (q (w 0xf7444846e988da 0x150633485408dd7 0x1bb62e982890b89 0x88e16c82d70446) (w 0xf5442a470d8556 0xbfc1f7875a8e2f 0xf6c2ea472d85fa 0x1d2e1ed86288e73)) (q (w 0x182a3a8c049020d 0x160c154476781da 0x3fc1e5478d8b36 0x1e4e1d585988797) (w 0x14c414e820305b1 0x80e27c84f70a4a 0x168e3cc85a31275 0x23a23cbc35b0f5d))) (q (q (w 0x1e623dbc3b10512 0x240434947db8556 0x20163a98a188fbf 0xb6a416c8990aad) (w 0x20ce0a18805900a 0x1b5c27d82050e6d 0xec44484205823a 0xc00281068daf)) (q (w 0x1c006800e8e6f 0x215607f8664801f 0xdaa19bc333066d 0x13bc0804247848e) (w 0x55c2dd40018002 0xe7406f4101829e 0xad430640df872a 0x88414489c082af)))))))) (q (q (q (q (q (q (q (w 0x1c0068572856b 0xe1424b436b8016 0x104c42cc25309df 0x148c2d587ca90df) (w 0x22661b98488912f 0x1802452c1370c01 0x7f424348b387ba 0x23260f68582916f)) (q (w 0x275a471c1370bfd 0x16ea474c2cb0592 0x18a2480c1370282 0xb2437a4909928e) (w 0x6440ca824c8deb 0x23960b288e49223 0x228648088a10b79 0x1852480c1330c0d))) (q (q (w 0xb045134615826e 0x24de23686b0922b 0x24f60a1813d0bc9 0x24fe0a181550bb1) (w 0x251e09e81370bad 0x251c2ec81490be9 0x25fe22e886a928f 0x286a4c6c3bd0d09)) (q (w 0x160c4ff4997847a 0x3e2e7800e9363 0x28342eb81530b75 0x27dc0a4836a93cf) (w 0x265e165899693e7 0x187a4c6c98d0bc5 0x17624fdc5cb1452 0x16e20a0c14102a6)))) (q (q (q (w 0x5060a085bd027a 0x27fe2f781490c15 0x27cc4fb81490c11 0x1aac4e284ba93e7) (w 0x117449244bb8d5a 0x24b43af86d0924b 0x17c07f85c693ef 0x1b02506c11d0232)) (q (w 0x1c4ec4a1788da 0xb2c45549d98016 0xb2c23288251157 0xdae304836a88cb) (w 0x20962eb83b30c09 0x1ff20f0c81503c1 0x22dc172406580ca 0xc8c01a47fd847e))) (q (q (w 0x21a01ac08d0122 0x1fc4dd40198032 0x89e0ff8226810f 0x1c8a191c19508c9) (w 0x29c4e7446585fa 0x205614989e08e47 0x214245bc1951219 0xbe44d2485182c6)) (q (w 0x6864d981a0921b 0x2696174892f0d31 0x17762b981490bb9 0x160a4ddc3dd0b75) (w 0x166c4d841f383e6 0x110e07a84429363 0x273e2e983b70b71 0x278620788b1078d))))) (q (q (q (q (w 0x183a4ccc9990cf9 0xf942ff4a2381ea 0x28a61b789e0944f 0x1762518c1390b75) (w 0x4c4305487190e2 0xafc4e04a3d8c4a 0x152c2074a3f8582 0x21c40988a309497)) (q (w 0x102c1df88f49463 0x293619d869891eb 0x19fa529c1fd0689 0x188233ec67d0762) (w 0x240645085cd1202 0x268620789a101cd 0x296635a83b10d59 0x181a51eca3d0bdd))) (q (q (w 0xf6c23a4a5b8262 0x26fe1f289be94bb 0x17fc2e3805f113d 0x17d40a285bc94bf) (w 0x2822438ca3110e2 0x28c631f89c10762 0x1b0435483b10d61 0x2dc3ae89e294c3)) (q (w 0x19f434240b789f6 0x299611882e694c7 0xd1252fca5f0c31 0x7c401a434582fe) (w 0x24fc30d4035842e 0x1b444041f1927a 0x24fe1ee85529103 0x186a533c06f0259)))) (q (q (q (w 0x259e4b388a5914a 0x170a534c1030ae5 0xb4005406780ce 0x14ec36c891c94d7) (w 0x1e1a2b4c56f0ad2 0x15a4200847d08f2 0x53c0a185f48ad3 0x1fbc06e4787914a)) (q (w 0x4142ba47ef81c2 0xe141fc48a58206 0x201c0f788b687f3 0x1b541a8491d924a) (w 0x1a5c1f48600924b 0x29be1d884d894db 0x29b4538c2bb09b1 0x29a2539c6970c02))) (q (q (w 0x259e4b38105029e 0x15ca033c37300cd 0x172253ac639029e 0x4060808601029a) (w 0x24d22a2c0710a89 0x1fc48b4a778ff2 0x29e62db87f0922f 0x108621084230909)) (q (w 0x12e22e1c0750b85 0x15fc0bd47cf8f9e 0x846108808082f7 0x114a2bfc23f0b05) (w 0x16e2108c9190422 0x5442dd4a7b8296 0x29ec2eb4a7d828e 0x17440a885ee94f7)))))) (q (q (q (q (q (w 0xd160c5834494ff 0xd122d6c2bd0b59 0x7dc02b43458306 0x102a0fbc08f0126) (w 0x4142b84a8182ba 0x33438c4a838206 0x8421b40cd90a2 0x216e082885a950b)) (q (w 0x1c7a543c07b0259 0x29f453d4a8985de 0x15ee2bd866694f7 0x29f609f81350b75) (w 0x156c545c0ff079d 0x28543104a8d8da2 0x186a0a0c1410bd6 0x285630085e50262))) (q (q (w 0x194a547c13b0bad 0x212215dc0f50576 0x7bc0f04a918492 0x2a3e09a8a8e9527) (w 0x103a532c29314c9 0x59c2074a9586fa 0x4d43104a9786fa 0x2a663c3868d0c0e)) (q (w 0xa0a3acc7590231 0xbd449042838476 0x24860b58a9485eb 0xb6a37ec6fd0d25) (w 0x51c2fa4a9584be 0x285650a8a8f0bb2 0x17fc30c8a2114bd 0xaac4ad4a218d0e)))) (q (q (q (w 0x103a52fc2d7043a 0x16f21bec37d02c2 0xb6a54dc5f50296 0x53c3584a5f94be) (w 0x50c3134a9d8c16 0x9142bf4a9f8d66 0x29f653e8a9a8aff 0x1f964df87e50b19)) (q (w 0x185a44bc8970535 0xdd20bdca1302f6 0xf9415d4375883e 0x194e07a86528577) (w 0x197a3afc75f0751 0x1b4450849bf8e82 0x28b42e54a118232 0x18f631e878c9427))) (q (q (w 0x1e360ed89dd08a5 0x46e075811b1269 0x25e1c980970fc1 0x264a1c9c46910f5) (w 0x9140d047e187d2 0x1f1e08287c690f7 0x11424dbc009136d 0x56c0934a2d88c6)) (q (w 0x2a861de83fc9537 0x602516c32f1459 0x20fa551c33d00ee 0x20fe4f1849b0eca) (w 0x2a962a8879d0799 0xeea553c75f023d 0x156c1e94aa984a6 0x2c003846a8ab7))))) (q (q (q (q (w 0x2aae07483ce88d7 0x18ea556c2530d05 0xbc2557c0ed0ab6 0x2e43334ab18436) (w 0x2e433a4ab38bca 0x97c2bd4ab58be2 0x9be1f6826e84bf 0x73a2bdc3850751)) (q (w 0x73a55bc16106fa 0x20843a341cf8e6a 0x15ea25fc409097e 0x11744c247358eba) (w 0x297e0ed8a5e9573 0x74255dc55513c5 0xcd40e8c32d0a26 0x2a2c1e981e50086))) (q (q (w 0x13842af829f0536 0x3fc24b85970b2a 0xcb60ea84f28087 0x192a279c3d5079d) (w 0x113422984550656 0x1ab407483e50862 0x11ac13182c50552 0xaac35381b70426)) (q (w 0x187a109c1f503b6 0x144e09a814b0f2a 0x13dc44f807f0c3d 0x16428982d90a62) (w 0x76c15582130436 0x7fc366868b043a 0x23141734213852e 0x144e0ed823912b6)))) (q (q (q (w 0x11341a784310435 0x11b417881db0f1e 0xfac20287490d52 0x8a446586aa880b) (w 0x101434583710b96 0xfac35686050d52 0x84c302440586de 0x1e560ed82a30c97)) (q (w 0x91c1208a471131 0xd6c1ff86a28483 0x275a462c48b039a 0x1a2c46282c1048a) (w 0x172c33584270636 0x236431f48c58482 0x290c10a886d0856 0x22544eb442b83b6))) (q (q (w 0x1a2c35182c106de 0x9042e5814b029a 0x10ac32c88c5025e 0x34c43d840e8483) (w 0x4c4351861f0702 0x181414985e90292 0x245442482e70c7e 0x34e01b812f0492)) (q (w 0x2174309885b0e51 0x4d442dc6a30c3e 0x34c3458037029e 0x1a2c30281470bd2) (w 0x8dc01d40d381a6 0x4bc06986a91092 0x187c0378a2a81a7 0x18140a486a30262))))))) (q (q (q (q (q (q (w 0x90c17382930bd2 0xdc48a80d30c7e 0x1a4046487b825e 0x41408180570e52) (w 0x1a8c30f884f10f6 0x18142f481490262 0x90c1738293038a 0xdc48a80d30c7e)) (q (w 0x216c2f4408d825e 0xdc0a3814f026a 0x236302808d0d16 0x181409987030c3d) (w 0x34e04685cb025e 0x34c2f481450c09 0x1ca2069c08d0b96 0x187c2f485090ef2))) (q (q (w 0xdc3028133028a 0x34c04685cb025e 0x34e21f848a811b 0x256a0e2c3730125) (w 0x213e0e982c10456 0xb0615f82c10c7d 0x2a5a42dc15d0b11 0xa2c3a3887b8782)) (q (w 0x231615e8604912b 0x1d3c13b81db0fb1 0x2342988a5e8fb3 0xdc01d868b0eda) (w 0x76c109886c91b3 0x1f6416382c50c7e 0xec335860511b2 0xcf2109c76d006e)))) (q (q (q (w 0x21f44c947d98356 0x13d4074860507ca 0x1d3c2ac827704a2 0x1ab40468a5f0a62) (w 0x19ac345876d0426 0xb02109c0370076 0x28dc10d487d93e2 0x1bda46cc1050242)) (q (w 0x1d444ee84530862 0x98432a887311b2 0x84c43e81db0546 0x1ca2109c0370076) (w 0x19544398049067a 0x76c37b82150d9a 0xdc01d81ff052e 0x852130c213033a))) (q (q (w 0x67401b81db0c96 0x93a325c03b0426 0x1ca40c8819500d6 0x195443988ff0092) (w 0x85437b826108e2 0x84c0ce803703b6 0xa8a01dc64b0076 0x1c3c394825103b2)) (q (w 0x28ea035c19d0356 0x13120ecc21b067a 0x201a109c2c506f6 0x9a44b0426183b6) (w 0x1aa413080368c97 0x1db43ee42618076 0x11fc4ad82ab0582 0xec35480370872))))) (q (q (q (q (w 0xd3c40546cd88aa 0x76c22684530902 0x21cc03581d88fbb 0x1d3c3bb84b90556) (w 0x1db416d85310a66 0x23410e82390d16 0x76c22684550cd6 0x1ae01d86a9006e)) (q (w 0x21b436687dd0915 0xdc0ed844d00d6 0x21a2035c03b0d52 0x234345876d0dba) (w 0x1aac4e2806a83b3 0x1e52035c2610d5a 0x1a2c3b682db0fda 0x1aa4046821d0472))) (q (q (w 0x98601b84130076 0x1a2c3b687d30c09 0x9844ad82ab0582 0x64404686ad138a) (w 0xec354842b0d56 0x98601b806b03b6 0x76c130845d0425 0x1aa401b806b0856)) (q (w 0xf8c1e8406b8076 0xe2c154854301d2 0x15f4249849104a2 0x12bc25683190876) (w 0x98619586990d4a 0xffc351840506e9 0x98424c880f07aa 0x1b642b586ab0eda)))) (q (q (q (w 0x14d429c85590b6e 0x18141ad82d90a62 0xaac38d821d0d16 0x6bc21f87f310d6) (w 0x84c4af863f11fe 0xdc2288413011a 0x98601d86a908ba 0x26140f5824b0e41)) (q (w 0x87421c86de8633 0xc641bac489090a 0x1a9c04686ab0eda 0x13241cd84990d16) (w 0xec354845d098a 0x64422e89608633 0xdbc13986a28717 0xb6430285390ad6))) (q (q (w 0x1c6c1ad838b0556 0x874345808d087e 0x18fc162831884e7 0x9cc3f94319806e) (w 0xec354806b0632 0x98601b826103ae 0x1212139c6a70da9 0xe6c1398319884e)) (q (w 0x117413088b91402 0x98601d86a9006e 0x16aa139c28d0dcd 0x111425b82a30fd6) (w 0x1aa21c5c41308aa 0x1ef218cc03b0632 0x165c27f89fb02c6 0x1aac4e284930716)))))) (q (q (q (q (q (w 0xb8c07482510492 0x279415382a305c2 0xec354808d088a 0x1ab4209806b0cb2) (w 0x1a8a1c5c03704c2 0x3a44fd440587b6 0xb8c128815b054a 0x16dc14888e50926)) (q (w 0x15bc2b285e909fe 0x1a8c20283ff0806 0x1ab404689c506de 0xe2c18c86ab06b6) (w 0x104c03586590cd6 0xdc130803b0d52 0x1114435863e8633 0x1aa418c88ff03ae))) (q (q (w 0x1a8a18cc0370076 0x15ac12081cd07d2 0x12e42da85b30a76 0x181422a86ab138a) (w 0xafc21f886b048a 0xdc18c82ab0582 0x984356803b0d52 0xa244e287ce8483)) (q (w 0x181218cc6ad011a 0x2341b786a30fc2 0xa24356803b0d52 0x2714120868b0cd6) (w 0x231418c438b84c2 0x27141c5837508aa 0x19ac04686ab0eda 0x984356803b0d52)))) (q (q (q (w 0x12da120c2410d16 0x1ddc35684550fd2 0xd6c04683ff0ace 0xec354836f0d46) (w 0x2cc35f88f284c3 0x187c025812d054a 0xd3c1e880e901da 0x112c29085590656)) (q (w 0xffc130856f0aca 0x2ae4356860507d2 0x904353866b011a 0xdbc351836d06b6) (w 0x98601b803b0d52 0x12ec18d82c30d15 0x159c29d87770d56 0x2341ee83ff0ade))) (q (q (w 0x19ac01b86050556 0x1a8c1b985cb06b6 0x196401d86a906de 0x10da130c26100d6) (w 0x8441aa401d803a 0x21cc15284470206 0x74186872904ae 0x91431f82c11232)) (q (w 0x12140fc824100c6 0xdc01d86a90916 0xeac4158404803b 0x1b6425b84af07aa) (w 0xb6c29985350eee 0x23435589c50eda 0x1a2c356803b0d52 0x115410e871b003a))))) (q (q (q (q (w 0xec35484850916 0x28cc262401d84c2 0x2341ba8499138a 0x27140ec860483f3) (w 0x1db40fc845d0d5a 0x10e413080370d16 0x1aa400e86ab087e 0x58c4fd41d98076)) (q (w 0xf6c07486a302d6 0x12dc230863f0b42 0x16942cf84ff0eee 0x23435689c5095a) (w 0x1aac21c806b0cb2 0x984244845505ca 0x10fc16082e104fe 0xdc01d86a9003a))) (q (q (w 0xec354848908ba 0x1284500421184c2 0x27ec09083568633 0x21d42b084ff085a) (w 0x112c152832b01d2 0x9ac41582e30d46 0x234133839b072e 0x1ab421f82c10cb2)) (q (w 0x95c37f438b8632 0x18121cbc81f0e52 0xfc2201c08d113e 0xeac2f4839f056e) (w 0x1b6425684ab051a 0x9941c3840309f6 0xdc33582a504ae 0x28bc3514265938a)))) (q (q (q (w 0x1b6443a83d10956 0x27ec27c84fb0f3a 0x187c509826501d2 0x112c1958331072e) (w 0xb0421c8659011a 0x1aac4e2838b0d5a 0x10fc11f863f0632 0x764108847f0492)) (q (w 0x1ac1208261003a 0x1ae01b803b0d52 0x1a9c108847f0ca1 0x1aa400e843d0482) (w 0x7e20ecc06b0076 0x764345876d11fa 0xdc21f86ab00d6 0x74130803b0d52))) (q (w 0xee0378356803b 0x1362035c45d04d1 0x19d4336877307d2 0x24ea0ecc5fd0cee) (w 0x3144a287f50952 0x164c3ae85610a42 0x240a0fcc3850aba 0x84637b84f50042)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782645162543749576811622776838),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(12,114910240563337),(14,86),(15,13960298631),(21,6789163015433742393479),(26,3570137421548684402711922130141318),(27,1523798),(29,114362498146449),(33,3615931166055465336863),(37,846779545021571226),(49,132506721984657),(50,914318695957930123),(51,16174424203),(53,139104395665589),(57,96218408804491),(66,15054209564186895614002),(67,96217066496030),(70,704545),(75,16617236399593237087901235419493253126),(76,7159938205905474400056364501303325),(79,65289816507438526505361544),(86,4612122915974116933661),(88,247603725590029681966163705866),(91,1292599619347537945),(93,117570471175457090184601610),(96,139104395854000),(102,8301904115318756851846),(103,86871821705350),(105,132505111232681),(106,3579082729849721454618),(111,8154420235271450837128),(114,869297544567840928),(123,3186787),(125,117269494144196338226946082),(128,105562780737569),(137,7504798598752325002636946477219874),(141,160950038533970314825782403086),(160,1008893188151312417),(171,4362543132),(186,80273610948643),(189,10604445719),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(195,2329486767356351424437063343924869841002446768916767563810),(196,92918531571846),(197,95117554827398),(198,99515601338502),(205,2900067),(207,123709823656081),(208,1085489020795486384),(209,1324083581899038743),(210,1324087979945549830),(214,95668787273862),(218,123709823778905),(222,128104850071694),(226,8892123365033083256968),(228,596758433233548811791408177292),(230,132506722246832),(231,9335137994166656237728),(232,2804242894467625213962),(236,1135030255426650144),(240,6862972516324592582815),(244,1777718),(245,1085492868750647441),(248,864778000075071521),(249,1067478468093370536),(251,62871669612198455084662920),(252,12802585370542056333343),(257,86742825904327641916506138),(258,160949132097927575430135726094),(264,6899870498174692081802),(265,1139540460647653546),(271,102816485294234),(272,98967590600758),(273,11806564761258609205280),(274,8265082650124920168495),(275,1080969473349263407),(291,16174620817),(300,12081062034),(303,12886147129),(308,139104060121269),(311,139104395993293),(312,1139543209292456105),(313,299616551934913580619228512281),(314,132506990485649),(321,132504641462417),(325,1026944424863801489),(327,37783396371375504717447200),(330,11806461178467179749408),(336,564558995484809328130700501135),(346,810742502201499705),(347,1013416031648391321),(348,1666400589724704818),(349,562990639311306781),(376,1425454),(377,14499591248083033849922),(378,15034196169),(386,215509111463942),(388,132504641331335),(391,114362498277535),(394,138546518958173),(396,9335115467920034455733),(397,96718529974000387191210001),(399,203417436479538),(401,16980123821),(404,109411608748178),(406,96218878451854),(411,3689727161645864124443),(413,188022327369750),(414,96218677297287),(415,19647258443769187041280026),(418,1135039057291722886),(420,16107552822),(421,53199082463660704275710088),(430,1067480668660351142),(433,106394327000142495187468305),(434,1026944424662933657),(435,111063963394187),(437,98967590600732),(442,596758433233301089616807788576),(444,102816082411559),(445,134702725243050),(446,1013428676904345745),(447,9298023807094487400602),(454,12550758446),(456,11812593799),(457,1139543210836074669),(460,124258371461295),(476,96768433111086),(477,26296202859679909463449626),(481,15034163405),(482,15034163352),(484,123709823385745),(485,37782510923153068228083743),(499,96218677321867),(504,16913268957),(505,12987016787981636993041),(508,3579082729849721798688),(509,29319845718421471781715993),(515,62871485063661584923639834),(522,9334921798841869369497),(524,1558384024568389658),(525,842268248410013742),(528,16175112400),(544,131957033337000),(545,3579064712150798041117),(557,76471679376105446244032636),(562,1085495068646342861),(565,8412526041763293757582),(567,27112898606),(570,4612231016111217016920),(571,1558314196385652765),(582,1558314198600704031),(583,931024605758134528723592339478),(586,1425521),(590,842260551895662646),(591,130305416847502),(593,16913440980),(594,16913440948),(595,16443408564),(607,76473598080714282603577552),(609,95668787273871),(611,131951998918686),(613,869291496448450713),(614,114359343890567),(615,14499438098204019736582),(616,14315123789751604543522),(617,14942159955973048975366),(618,15089733908562725388294),(619,15089887040847405711394),(620,37783396411922746716946464),(621,131953073569822),(622,102816149717038),(623,3514655),(624,3547451),(625,1445687919737495574),(626,3481873),(627,4612122915975593197590),(628,1139536065151606993),(629,3514649),(630,3547417),(631,203416228519986),(632,3416349),(633,190230343335962),(634,102816284008602),(635,3383583),(638,111064030462119),(639,3547423),(640,8265010643666361106462),(641,26576027694),(642,1139536065151565984),(643,26307592238),(644,842261101920067731),(646,3350823),(647,16175087821),(649,8892357570358467223712),(650,3383599),(651,8264857497636577525856),(652,37781330205429911982964758),(654,3449143),(656,3547447),(657,3383611),(658,3416379),(659,131951596265496),(660,391234994805311220671295193102),(662,13872496542762679066649),(663,80273610948675),(669,3547457),(670,3187043),(671,3689727158897085054986),(672,3579064714899241582624),(673,14942313105852063088706),(674,132502896590993),(676,1026942225639629000),(677,1026944424662892697),(678,1008911880251637793),(679,123158187999289),(681,3579082729849721454614),(682,3514711),(684,3383643),(685,157785422118938),(687,3514715),(689,711649014735487006),(692,36574175444400737622622240),(693,3514721),(694,3252579),(696,1080944184179867760),(697,80273610948636),(698,80273610948728),(701,188022327394326),(703,8892357570357997478059),(704,123709554950289),(705,1026919682631098536),(706,72846340947973834312122568),(707,1139536065151533256),(708,1139536065151107225),(709,109412615340170),(710,1414199006430904349),(711,227056936566834),(712,3416435),(713,3449203),(716,231453103939606),(717,1026919683100868776),(720,102816753819802),(721,4280036471257505914906),(723,11806208973589243494429),(724,27808503850348464511860761),(726,37783396389389903025405981),(727,3394570222326268510222),(731,3383667),(736,157785824878614),(737,13959946379),(750,5608467799828595482657),(764,4464634531228745654297),(777,87421443252359),(778,3579064714899308666909),(789,13758505102),(790,13960323270),(792,80273610948662),(794,837768498281513018),(796,864771402066083904),(797,10551929453568162258973),(798,8412557569709464420510),(799,98967590600790),(801,1008886590141939808),(803,157786093273114),(805,139104060145849),(807,1135006073687965820),(808,1062974871553343688),(809,3394534208924291514397),(810,103366643802266),(814,87971601760401),(815,1558296054108479517),(816,414379550068752410),(817,129755929501835),(823,106114214731921),(830,1008908579233275962),(867,125359158403281),(868,131954280759343),(869,1445673074652561430),(871,1080987066072694873),(872,1288061931168718870),(873,6420237140058287759494),(874,132506453704913),(875,36573585126071831091232800),(876,3449209),(877,3088705),(880,1008908577555079195),(881,9335061411529963667552),(882,26599578134303431016497166),(884,1139541008456212510),(885,29319698144461184114622493),(886,79169199742992),(887,2892091),(888,8855148803293056737310),(889,9731227681),(890,1139516820744831129),(891,102816082608270),(892,131948912320605),(893,10551929455768729026591),(894,1080969471201878075),(896,770202401591640094),(897,87971601784967),(898,1288061931168718862),(899,1085473625149415478),(900,1585355587641417808),(901,123708346867854),(902,11806767466672885719072),(903,11437526296992653131814),(904,11806479192865622130736),(905,10551974489564368805902),(906,2629947),(907,139104059367485),(908,1013416029701980302),(909,139104396050640),(910,19647258394216945615552526),(911,3652752582862803386374),(912,139104395796656),(913,103366643605651),(914,132506252411040),(915,96218006151322),(916,80273610948694),(917,94018647244934),(918,16980418784),(919,2892097),(920,29319845686888028321480733),(921,1085473625417785504),(922,231453036691478),(923,10604470407),(924,1134986277444886544),(925,309517654212968340240143351840),(926,4612230989719649124381),(927,1080970025320456246),(928,2842939),(929,18136064199188363872485390),(930,4612208481068501950493),(931,1139536065151606984),(932,9298240007366338158752),(933,1134993974026280990),(934,125359426797777),(935,3383607),(936,86871821664399),(937,2629943),(938,1445686270402805782),(939,2810167),(940,16926990787607296603275286),(941,16980418780),(942,3449175),(943,1292580927314640918),(944,26599578080260235488083990),(945,3383639),(946,3088727),(947,131948911779867),(948,1292563332980850710),(949,1139516820342284448),(951,1396148323769171990),(952,53329938096153),(953,15033114678),(954,123709018079286),(955,3416445),(956,102815075917963),(957,1013397887357255734),(958,2804242887868810346502),(959,96768768688287),(960,14315123807345938333762),(961,138554572242991),(962,16980418748),(963,105563720261665),(964,1139516821147631770),(965,1139516821147566234),(966,1017916882429534366),(967,129755929600175),(968,96217939001494),(969,231461760983062),(971,596758430023418982762189094944),(972,1414163272303042586),(973,68010231755542662560481310),(974,3416411),(975,2842967),(976,123705796730934),(977,190221686333466),(978,1135030815182258288),(979,1139543209829310624),(980,121508115734677),(981,66801121396443998319747208),(982,68917073707744515891708064),(983,596758433233301074223644999712),(984,138542827675707),(985,53332287078425),(986,123151745015835),(987,299610809352780439751368302624),(988,129753781854347),(989,1139543212178481356),(990,16913268829),(991,13557538989),(992,623994324093787655415600046222),(993,1080987070167130256),(994,13959807111),(995,102816283877515),(996,11806208971939372072977),(997,1711436585998450748),(998,7084382987553988771984),(999,37783211994006760236449824),(1000,37783211921949166198521888),(1001,37783211800349227211816989),(1002,27808503850348464511860758),(1003,3039543),(1004,11745443975),(1005,1414234190803034138),(1007,9334989355580159500352),(1009,16980074669),(1010,563016477834625053),(1011,138549069258782),(1015,455612715245090992391564951686),(1016,1666400589724663858),(1017,139104395591849),(1018,1396148323836420118),(1019,83567246254135),(1020,1445688469694529562),(1021,563016479378202653),(1022,1085495066498539680),(1023,87971601760391),(1024,15167873163),(1025,8264866511979503099959),(1026,215421213946507966182341214239),(1027,139104396001450),(1028,1139540463130869948),(1029,102816149790862),(1030,139102985822269),(1031,139104597450972),(1032,7084261359569871495198),(1033,1666385743700254775),(1034,1013428676367556761),(1035,130303873360014),(1036,103915594293390),(1037,96218677321870),(1038,96768768655505),(1039,13959946375),(1040,132506990543049),(1041,869295894964723857),(1042,83569393999900),(1043,1693488158186602552),(1044,1013416029702013078),(1045,132506252443864),(1046,1544764912113598486),(1047,1139544860908855483),(1048,869298093920878737),(1049,240186664156269352916145717279),(1050,91819892490375),(1051,864759852227338299),(1052,1026942225639637192),(1053,114362766712991),(1054,8855301946026721869968),(1055,4612231001814813843478),(1056,13872514559909296537625),(1057,96218408665227),(1058,111063963394207),(1059,132506252296390),(1060,106115020226720),(1061,869298094256423064),(1062,1135030815652741280),(1063,106115422871725),(1064,1013416029701955726),(1065,138553566240928),(1066,102258205515803),(1067,139104060383445),(1068,1666385744035799095),(1069,1139536065151099033),(1070,1013412731167121555),(1071,648548036309671951),(1072,783705503623798799),(1073,10551929440923711389721),(1074,132505110650929),(1075,16926990841650492131688462),(1077,132506990420137),(1078,96768768688297),(1079,1666456662535790647),(1080,86871620321313),(1081,103366643761299),(1083,13959913611),(1084,3579082729849385910298),(1085,123708548259985),(1087,12483518599),(1088,788217356233130129),(1089,194069708595222),(1090,16926990841650492131721238),(1091,26599578080272879938953242),(1092,108862389870731),(1093,441401147832811542),(1094,1585381974309830688),(1095,1139536065151377561),(1096,29319845722928920437997600),(1097,869296444452053046),(1098,1139536065151049873),(1099,37783396389387154447810586),(1100,132506990280849),(1101,1562802403186180128),(1102,10551929453568162258970),(1104,86871083065377),(1105,1666400589724794962),(1106,842260551895662712),(1107,29319845722928921377816598),(1108,1013428677173059743),(1109,139104597057709),(1110,11437373169657520209951),(1111,106114683740217),(1112,123709354016928),(1113,105559626588224),(1114,1585381974309797920),(1115,139104395690157),(1116,1139540462862344379),(1117,132504708784326),(1118,16443138194),(1119,3394597274164025049110),(1120,4464526444834265972761),(1121,1042471548207216034318083653688),(1123,188189554585013794579136241670),(1124,1026919682966642856),(1125,4612230989719649099793),(1126,12618009843415447429145),(1127,4381495706021261461097490666356870),(1128,792729753094414482),(1129,19647258443765338347929626),(1130,1135012671898673324),(1131,1085473625619144864),(1133,1558314196050108445),(1134,139104395952309),(1135,139104060408025),(1136,1085473625686147217),(1137,837722860897443871),(1138,1085473625417654417),(1139,1135012671898673329),(1140,1139535513248047272),(1141,12685041810),(1142,842271548018737298),(1143,102815746965650),(1144,139104395927753),(1146,8892357587952867737753),(1147,106115422855322),(1148,11806479192865622130720),(1149,11806479192865622065184),(1151,103366643843242),(1152,123155906691105),(1153,98416425255046),(1154,194069976924186),(1155,102816082509963),(1156,1135030262003892257),(1157,1932097572362125344),(1158,1085491218744606873),(1159,87971601793169),(1160,1080963428250927248),(1161,12619041168280206852168),(1162,869297544030847121),(1163,788217355763269766),(1165,139104395985113),(1166,1139543212044009646),(1167,12987052816778589241376),(1168,1013428676904624273),(1169,1558298802887548957),(1170,1085492868750590150),(1171,10551929453568162258958),(1172,1860101001488040023),(1173,1396148323836420134),(1174,188022394642454),(1175,188022394642502),(1176,3247018787734728941582),(1177,3394592767815082098710),(1178,11806208973588706598929),(1179,131956428505135),(1180,1139544861177446588),(1181,1666395639640449079),(1182,864774697848676383),(1183,3579064714897765146646),(1184,10201784459),(1185,68917073730262514229903520),(1186,12617969311018801094687),(1187,86871619936289),(1188,12987070831177165439005),(1189,132506319184045),(1190,26296202859679909463449614),(1191,8412584591307564245127),(1192,788217906391621767),(1193,8412526042313250930856),(1194,846779546699251858),(1195,6936818043812565958807),(1196,1062952872394014749),(1198,810742502202261534),(1199,1139513522142945450),(1200,139104060145844),(1201,864790096045736000),(1202,842260551761551502),(1203,58035339139943329654644769),(1204,102816753819818),(1205,101716571013289),(1206,842269349196808334),(1207,16912228445),(1208,8264857502583775559738),(1209,1013397337601654926),(1210,783709904556113953),(1211,123157785321530),(1212,139104396050608),(1213,1134986279055695888),(1214,16913244361),(1215,139104395731113),(1216,1026944424327389329),(1217,96768768532615),(1218,9335115476167445512380),(1219,1139516821147680944),(1220,139104597450940),(1221,139104597450813),(1222,837753100084912186),(1223,131957033476264),(1224,1585335794821431328),(1225,37783211921949165929889821),(1226,123708615549073),(1227,1139516820207952017),(1228,102264782659642),(1229,83568857112630),(1230,131957033410728),(1231,15033630809),(1232,4564077006535383658608659358941318),(1233,190221350682650),(1234,22951952451),(1235,8892199937224012447774),(1236,869293696008462390),(1237,716156463526002742),(1238,752189109372567687),(1239,3579064714899577110557),(1240,76472970675220451356410024),(1241,16175112368),(1242,864744459064320025),(1243,96768768565387),(1244,76471679385112646035685406),(1245,79171347521552),(1246,114360954577031),(1247,1418684465659994141),(1248,98967590600824),(1249,1540354224306192406),(1251,103366643810479),(1252,86871821705354),(1253,96768768712870),(1254,68915893012529460567990440),(1255,684626314170916880),(1256,1139543211641413819),(1257,203417436569687),(1258,4612231001813136154649),(1259,124806650757288),(1260,1026919682631073959),(1261,1135039055613829232),(1262,914334090999971998),(1263,10201276470),(1264,1013424278790733976),(1265,1540297598852866070),(1266,103366643884202),(1267,83572548182049),(1268,842270998598623371),(1269,1135039062660751530),(1270,1860053172396171286),(1271,106114617524393),(1272,106115422871721),(1273,6641602578040524382241),(1274,8375664084311025746090),(1275,3247018802578203074582),(1276,846779546028318867),(1278,3039519),(1279,1080947480969617441),(1281,6369444191570174142607773384761394),(1282,83566574952471),(1283,8412724202895677128797),(1284,1008905284121591904),(1285,5387097863744826122273),(1286,86445058939785592957034518),(1287,10603683867),(1288,1288131750157082646),(1289,711647911733485583),(1290,105563720712225),(1291,16107110447),(1292,11437373169657520111647),(1293,869298093987979409),(1294,94911671369464737698267180),(1295,123160135106763),(1296,623978000680263429528211546144),(1297,138546787082267),(1298,1085463728873529489),(1299,102262970753082),(1300,1085491218677498008),(1301,1013416029702013070),(1302,16980222122),(1304,1008905284121591897),(1306,788217906391629969),(1308,96768768688267),(1310,1080950782188978209),(1311,869298644482064504),(1312,1414215499172503607),(1314,16174915754),(1316,1085495068646047889),(1317,8412728721890614706329),(1318,22951780374),(1319,1085491219751231641),(1320,96217939009675),(1321,9298240007367478976682),(1322,123709555343453),(1323,1396207697397170198),(1324,1135030259722166361),(1325,1008859095303970841),(1326,563016481458888792),(1327,11806758476516061282336),(1328,131956428636249),(1329,123157785288762),(1330,869290946692645017),(1331,87421510402193),(1332,6899798441129537486876),(1333,68915413320603656676008073),(1334,1135012665723953216),(1335,37783396411922746649837600),(1336,309521583406471141105158324253),(1337,623979812703722124133918007328),(1338,7084207325725359611937),(1339,160950341171325651746038169617),(1340,1860055373701595186),(1341,83572547919905),(1342,86871082803233),(1343,8855121781696299016225),(1344,1013430876934234265),(1345,8855279415932480438384),(1346,1044959371652685959),(1347,87421510402183),(1348,445875056015392774),(1349,1558296054108479519),(1350,3394570237169742635030),(1351,83567246057503),(1352,1085473625216385169),(1353,6973707025061889966239),(1354,1441235448004739104),(1356,123158188507169),(1357,869282149592932502),(1358,1080987063387955233),(1359,1008893186003181601),(1360,12987052816778924392473),(1361,6604722601792438943887),(1362,188572418850890),(1363,26297162157915291007500302),(1364,26296313544650700127199258),(1365,190225914232914),(1366,1080966172666945587),(1367,26297162175942884059242525),(1368,93469629595694),(1369,864774697177841687),(1370,83570937487383),(1371,9335079445721628532881),(1372,9335137994165582364860),(1373,1932110766434099222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521677,get4 s2521677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9417181bf1191 0x84422e89108483 0x96445e8987098a 0xb0c15280a712aa) (w 0x964028835884b3 0x1e2c15280a70652 0x56c0af81230586 0x2cc2a9801c80a3)) (q (w 0xfa409785e10f66 0x19dc2fe81630cda 0xf42028c15b00a2 0xc0c1ac832b01ea) (w 0x19943b18559074e 0x9863d983fc84b3 0x48c05982590039 0x159402887b30bfa))) (q (q (w 0x19b40ad85e104c2 0x842028c12f02c6 0x1fc24e8791120e 0x120c0de824e8247) (w 0x1fc108879084b3 0xecc44184008423 0x1444ac85fc84c3 0x96421b405185ba)) (q (w 0x22c224844700a2 0x26f419e835903da 0x4a441a80231306 0x2672028c07f0f22) (w 0x7b621b8483037a 0x1400181db0211 0x8412cc33d00a2 0xb061588a7684cb)))) (q (q (q (w 0x10c41f7882f13d5 0x8e44a787c306f6 0x57c08481db1016 0x14001867102c6) (w 0xe1e48283fe867b 0x4bc074866d07ba 0x17f41ac835b0656 0x964012830f00a2)) (q (w 0xe2e03f82650256 0x93c0ca881911fd 0x202c045838b06de 0xcbc19e81a703b6) (w 0x964012830f06b2 0x1fc02882650256 0x14400280030212 0x1fc21a821a8007))) (q (q (w 0x69e428866c80a3 0x22c2f0824f04c2 0x4a405989ab025e 0xd6c00e881b0f22) (w 0x10c42268481102e 0x18c43bf830f0436 0x1fc02883590662 0x1c240d342598006)) (q (w 0x15640458565049e 0x3a405283d30256 0x1204318838504b2 0xcac198835b102e) (w 0xc3c33a801d089a 0x206c028843106b2 0xc03f877f0436 0xf74097889a80a3))))) (q (q (q (q (w 0x3a400e83dd0f46 0x18c4052812b0bfa 0x1fc001805103ba 0x199c11482c0834f) (w 0xdbc38c85c50ce6 0x4ac0d3866d02c2 0x1fc07480a50bfa 0x18c40e581230cca)) (q (w 0xd6c001805103ba 0x24d407a87f8834f 0x19cc33382290562 0xdbc51585c50bfa) (w 0x178212cc66502c2 0x19b409780b304c2 0x4a44d5801d04b2 0x1fc1ad81a70f22))) (q (q (w 0x1440ee81cb0246 0xaac40441a78006 0xf7415d86530cee 0x48c332866d0bfa) (w 0xcbc19580030396 0x1fc0d38355088e 0x7a452a425980a2 0x199c2fe82b10ca6)) (q (w 0xd54195825910a2 0x72c0ee8631034e 0xc091866500a2 0x684206400380fe) (w 0x48e0f4840a80a3 0x15220d3c45d0f1d 0x9661aa8357063a 0x244a132c2ab0e85)))) (q (q (q (w 0x30c07e84cf0a8e 0xc4c1c283a5017a 0x1b2c16b40c3925e 0x1c412c85808577) (w 0xe1455242c186e2 0xb042064313925e 0xa2433c42c186e2 0xf044a1433d8d0a)) (q (w 0x1cf21c5c58106e2 0x1a4c30586c1026a 0x113a1cbc6250d86 0x11b41cb44038852) (w 0x18b4328842908ca 0x22c443d821d0b12 0x16042a5834d06e2 0xb0403782f10516))) (q (q (w 0xd361c5837106aa 0xe5e31e82bf056d 0x11b431287670cc1 0xd5403783510606) (w 0xf541d5801d05e2 0xd340cf82490b02 0xb061b882c10716 0x1a321a6c0ff0d05)) (q (w 0x13d41784405927a 0x1f1c0ef88ec8853 0x10d611a886c8857 0x244221dc7570fe9) (w 0x114a21fc84901ca 0x15a227c33103ba 0x70c38d4045808a 0x6dc37b44518182)))))) (q (q (q (q (q (w 0x1d42232c1db042e 0xc9c41c40a98152 0x161a070c0dd01c2 0x2521dfc3bf0782) (w 0x1d7c493409582ca 0x1b1c0d0447f818a 0x101609d84048343 0x12060f885eb0c42)) (q (w 0x196a245c74b0c41 0x76c226449d92ea 0x151e23b86068977 0x5022b3c3b11291) (w 0xb9a2bec12f1522 0x2e41d34587846e 0x1c9c052812a8bd3 0x10bc49240a580fe))) (q (q (w 0xbee17d850f065e 0x57c11b89b70e4d 0x18b616189dc8a1f 0xd061ac834106ad) (w 0x1972318c46d0d05 0x273c509465182be 0x23c43a3465980be 0xdbc2108505081a)) (q (w 0x10861b784208cbb 0x4b2330c19512bd 0x108c0f9412d8e46 0x186c09985c883e7) (w 0x29a2335ca7d0c02 0x34420246a7820a 0xb060b382c0880b 0x26120d0c9b30341)))) (q (q (q (w 0x5e405846ad8f0a 0x46e09a811a8163 0x19620bcc2fd05f5 0x2421542fb822e) (w 0xd60c780348857 0x61a25fc425097d 0x1bc1aa418785a6 0x8b401a465986e2)) (q (w 0xa4c1488006806b 0x8b63bf82f0800f 0x1afe16382c513ad 0x20ba365c8110c2d) (w 0x3d430346cd8932 0x8ac40c82e48dbb 0x7ec0fe81c88dbf 0xb0c3c289b08393))) (q (q (w 0x1b9e15c862683f7 0x1bfe4a38a5b0bd5 0x1c263108aa10c4d 0x189a38cca9f0d29) (w 0xcf433247238d96 0x1a4c14486c0867b 0xa2447c47438ce6 0x1d4615586548e97)) (q (w 0xaf4343475781d2 0x86a3b6c7b10bfe 0xacc39d477f9546 0xcce199853e8e77) (w 0x5404e80410ef9 0x112c0f984528a7f 0x19644a1858083e7 0xa7a229c85306e2))))) (q (q (q (q (w 0xe1412983d30e82 0x1bdc34581cb0cf2 0xcac31c80210436 0x3a405288451112) (w 0x1fc09586670252 0x13427e80728d17 0x1a2c0118639009e 0x1fc0958129014a)) (q (w 0x1bdc081858a8c73 0xc6018809e8b17 0x27e1ca86c70b09 0x181c346814b0b99) (w 0x78c05841018202 0x78e14d8299007e 0x26522c2c9470c41 0x2924312438b8716))) (q (q (w 0x10e410e847b14fa 0xb5625682d505ae 0x1f9223dc7410f31 0x2aac27a468b84a6) (w 0x11b42d582f10ab2 0x11b438047418f96 0x18643a082ab0546 0x1d5c3e54701870a)) (q (w 0x157c2d582f1079e 0x1b9c2ca85b708da 0x187c1c2870104a2 0xf54313868b0c32) (w 0x1d1c31486170bea 0x1762380c6250c46 0x5a43a0c3850bf2 0x186c39287578c3e)))) (q (q (q (w 0x1f9c25782d50756 0x1b642da853b0c2e 0x189c1ea87cb0b62 0x188c3a386290e02) (w 0xb8c15f89a685ab 0xa342ec816905ce 0x189c30b827f0e46 0x269c1488a288f1f)) (q (w 0x17e23cac2e305ca 0x1d5c3ca47b3870a 0xb5415582bd0c36 0x1f9c34586190f1e) (w 0x18a430b87010c4e 0xb5631185f50e8e 0x1822380c78d05e1 0x162431185cf0266))) (q (q (w 0xb2415b45cf90e2 0x152c01887468eaf 0xfac0c881930526 0x2a4151403187da) (w 0x4d416d40a9854e 0x3b450785fe8f1b 0x1e5634887468f1f 0x24a3e3c6090e8d)) (q (w 0x191c08c4045808a 0x34e12280d28127 0x14943fa88af0f31 0x191e27d851d09f2) (w 0x14943cc880d1275 0x155449647dd8b22 0x1fa611a87f28fc3 0x1fae31281350c15))))))) (q (q (q (q (q (q (w 0x1fb64c7899d081d 0x1fe631383b70bb1 0x17f2404c1691219 0x17f2405c7f104a6) (w 0x1e7c32f480d851a 0x175a408c385125a 0x53c2f2480d901a 0x181a40bc5d70bd6)) (q (w 0xeec3104839828e 0xde433c48518cda 0x1c4c368827b00b2 0x12c21bcc4ff0a42) (w 0x15bc2d2840108f2 0x1a54333825f06f2 0x21a623682f10bca 0x21a41ad87df0d2d))) (q (q (w 0x169420089910962 0x1a541de83790ade 0x2d41fb840504be 0x1a4a1bcc5e50cce) (w 0x10e434b871b08f2 0x169429684b10936 0x25a23cc35b077a 0x9ec0088061062e)) (q (w 0x1c4c08c80db01b2 0x11e427f84ed0a42 0x1a3c20083fd0672 0x10141de86370d12) (w 0x9ea008c0b507ee 0x13fc2908713041a 0xde417880110ade 0x199c34a85e5016a)))) (q (q (q (w 0x324395401184be 0x220451a8a2512a2 0x304228824a80c3 0xe140fc8a8a812f) (w 0xc5e198836681b7 0x1c6a19cc49b1275 0x4430d43679572 0xe1407f83d28023)) (q (w 0x105c4e986a486f3 0xae42ea43bd883a 0x17c31242b98ba6 0x4ec31344058ba2) (w 0xd0c00f441d8be2 0x6c266401f868e 0x1336198866288f3 0x182223bc4770c01))) (q (q (w 0x13b63488623026a 0x1824097838b0929 0xb4454c8a8f14fa 0x235432a452d8bea) (w 0x76c3ec466389ea 0x20f2347c46d05e2 0xaac46146a58322 0x297c43985330a6a)) (q (w 0xe8453c471383b6 0x1ef2395c5190a62 0xec430247df8966 0x1f7c23a86070c1a) (w 0x223ac60d0c0e 0x10404e80150186 0x24b449783cf1016 0x181418f8385079a))))) (q (q (q (q (w 0x16ac3b185590b6e 0x17dc2558473096e 0xf3a000c49b0c06 0xf34496892f0a7e) (w 0x17dc302831f070a 0x16dc3bb84b708ae 0x16742cf87630ab2 0x6306849b0002)) (q (w 0x17fc54581f90bf9 0x1c4c07488ee802b 0x45c29681570126 0x31423685fb03b6) (w 0x126c30280150bfa 0x213c1cb40418c1a 0x540208601102a 0x11b42fd8609022e))) (q (q (w 0xeac30283b70bae 0x56000860d08ea 0x26842ff827f0fa9 0x3a435381dd07ce) (w 0x2cc2b985fd073a 0x32c064840b0252 0x17d403f815d12e6 0x18241b8874d002a)) (q (w 0xedc2eb846d0bf6 0x183423a83ab0c0a 0x542fa40418002 0x175c020840f02ba) (w 0x11d41d58605076e 0x18141c280010c1a 0x203442085d68003 0x180414488ac802b)))) (q (q (q (w 0x540ae81690bea 0x165c2db85210b3a 0x27619c86048083 0x102c20683650029) (w 0x2742db80410b3a 0x17f4302860904a6 0x10c43bf409d8bfe 0x271c43989eb0187)) (q (w 0x25121cbc1db0546 0xf3e2aa840b0756 0x21742ca80410bea 0x126c12888eb063e) (w 0xf3a22bc3850bfa 0x126c18f85950082 0x1744634041870a 0x13fc2af811f1346))) (q (q (w 0x11321e7c5970b2a 0xf3c248447394a6 0x17d4062804104aa 0x115c27a80e90d4e) (w 0xe142eb828b0b76 0x17dc30483e10f66 0x104c2fe83d50936 0x76c347839708e6)) (q (w 0x11b42fd8605013a 0x11c423a800107aa 0x102a000c4b30c1a 0x2732020c40d06ca) (w 0x237418a409d85ba 0x27ac4e3425587aa 0x211a16ec1db08e6 0x1443924365888e)))))) (q (q (q (q (q (w 0x160416081a080a3 0x22da0d0c1670516 0x7b204bc0970726 0x1f643e283590892) (w 0x1f41c8830d0356 0x76c316839883db 0xe4e218894a8723 0x79c01c805303a1)) (q (w 0x1e7408a829d07a2 0x17a201cc4f10a4a 0x76c1bd4053876e 0x1060b48040822b) (w 0x2ae20e8c259081d 0xa2441941e78e42 0xa760f380c084b3 0x22ea1bdc4fd1089))) (q (q (w 0x5a45254397860e 0xf3e0b183908733 0x128a1e8c0f50c01 0xdbc41584bf0736) (w 0x43408587ca87c3 0x23c442b83c68217 0x1384501410d88ba 0x1e021e3c2530a42)) (q (w 0xa621ebc3d707b2 0x806129892b0402 0x238441885270bbd 0x1f0c2c5835687b3) (w 0xf3c1c881211272 0xe4616186551002 0x21cc1c881db0185 0x8dc16181db0546)))) (q (q (q (w 0x8e411881fb01ca 0x30e11881fb022a 0x30c17081db13c9 0x74c33040c38586) (w 0xc2c0bf40c38186 0x2794488898681cb 0x212a08ac2c311fe 0x22e20e9c2e51222)) (q (w 0xd041c1844705ea 0xa8c090835706b2 0x4860af82c3054a 0x8c62f780b90ce5) (w 0xb840e3806b03f5 0xc2e161824900c6 0x17f21c8c3d50d99 0x54c00e899b127e))) (q (q (w 0xd220a9c5e10b8a 0x30c3f181530616 0x212c32e843e82a7 0xc2e161812f0de6) (w 0x24c21e7c46d0ce5 0x19740b1861710c2 0x744cd80c30692 0x54c336830b0bc2)) (q (w 0xc2c0b587a08617 0x10fa0a9c1530cda 0xb0c171884b00d6 0x58c375866c8617) (w 0x19442e281450616 0x54c059817b0bfa 0x744cd86690c5e 0x227437441538bc2))))) (q (q (q (q (w 0x9e412882a501d2 0xe9c2ab84ff0a42 0x192c22284370606 0x9fc0dc81c713ca) (w 0xbc4161824305c2 0x17642b28708838f 0xc2e1d388870ec6 0x147c2ec856b0e11)) (q (w 0xd421d3c27b0eb2 0xe9c0ce8437133a 0x11141ea830b0606 0x9a4074882f088e) (w 0x9fc2d0826b12d2 0x5ac0fd815f025e 0xe9e223862c8617 0xd4e3b0830306a5))) (q (q (w 0x741a9846d0ecd 0xd4e06182f1133e 0xe9c45c8319143d 0x22c04483528633) (w 0x7ec18c830b130e 0x4bc4cf817b038e 0x1f8c00e80c302a6 0x17d2044c16b02be)) (q (w 0x5ec0448621127e 0x4bc0b5815f133e 0x1ac1704089803a 0x71c0fd80890492) (w 0x5ac0af899f02f6 0x1f8c06182c3003a 0x154a044c12f02a6 0x5ba045c7b30722)))) (q (q (q (w 0x22c30641c78112 0x24fc2eb408b927e 0x13cc4e8408b8116 0x9e412882a501d2) (w 0x15441c285210f3a 0x22c40189c30aae 0x4bc0a982c3003a 0x352045c1c7133e)) (q (w 0xf5413382a501d2 0x25fc0fd89d11312 0x267c04580b90bd6 0x54c3f182c3003a) (w 0xf844c4408b825e 0x22c161810d038f 0x219c1db86268117 0x249c374410d8a52))) (q (q (w 0xc0c2bd855709fe 0x70c4b08445086e 0xc2e488824d036e 0x9e408687e10a3d) (w 0xb0c18582e104fe 0x11b4202410d822a 0x1f8c00e8251021a 0x54c0458089025e)) (q (w 0x58c0bd80c305e2 0xbee17d892c821b 0xc2c170849f0c95 0x15ec040830305f6) (w 0xbc404580890e6e 0xa8c0ef816302f6 0x13ec3ae80c30fc6 0x43415280e9113a)))))))) (q (q (q (q (q (q (q (w 0x54c097801d0586 0x30c0b182f1098e 0x26ec1fe410d8116 0x2e44e141df87e6) (w 0x77c37c42fb8bd6 0x15542b582fb07fa 0x4841868a828617 0xb0c15282f108da)) (q (w 0x8c437c85528243 0x3cc38f43538d62 0x31c05f85db0bae 0x26944668879092e) (w 0x267c00e8385125a 0xe4624c831e81e7 0x1d8c07983d5105e 0xc2c2ca81df0aca))) (q (q (w 0x267c1a981530112 0x74097808b021a 0xc2e236865a81e7 0x484128835301e6) (w 0x4bc061801d09b6 0x22e045810d133e 0x434045811702dd 0x12c435940898112)) (q (w 0x1b642b2843907fa 0x13ec27b819d086e 0x221c44e87590606 0xca4542408b8dfe) (w 0x11040bf80690256 0x74c0df810305ea 0xb94222882f00d6 0x25a413585a1009a)))) (q (q (q (w 0xb0c171884b04d2 0x5ec04586e880d3 0x54c00e899f00d2 0x1114074827f05e2) (w 0x9a44b485a10186 0x212c135882f07aa 0x1a6161808905c6 0x6b43a38307086d)) (q (w 0x168422287850e6e 0x9ac417826912d2 0x1ac17281bf0fda 0xb0c04482e31096) (w 0x1d1a045c0690186 0x26b40d640e581ca 0x40c07284370986 0x111403487ed0116))) (q (q (w 0x1684134804d105e 0x25a40df806b04d6 0x22417182e51096 0x1a606182c30f0a) (w 0x7ec22e83190895 0x56c0b48987048a 0xb0c3f1841505c6 0xe0c1aa406b80d2)) (q (w 0x23fc23184470da6 0xbdc25389388113 0x56c39b89110112 0x1ac4c3816902ca) (w 0xb0c3f1841505c6 0xc02035c0690186 0xe6c225834305ea 0x1e1403588b9098a))))) (q (q (q (q (w 0x1f8c20a82e302d2 0x2492035c0690586 0x25841cd89110632 0x261c3c288b9098a) (w 0xb8c0ad816502d2 0x30c16187e3082a 0x111408a408980d2 0x1ac217808908ba)) (q (w 0x1f8c20a82e302ca 0x1ae03480c30586 0x13dc2b286f906c5 0x174420280c5023a) (w 0x24dc17884950ce6 0x2622044c2f1098e 0x1e24044857f04ce 0x5940ad806b0f16))) (q (q (w 0x261c171812f02d2 0x30c3f18069082a 0x1ae00e82c30f0a 0x142044c3ab0e49) (w 0xdbc1aa408b86de 0x39632381188187 0x1ad2079c16911e9 0xe14557410d87f6)) (q (w 0xbf417f83f4822b 0x1dfa090c453033e 0xa8c439825114ae 0x147433a89f1147e) (w 0x174a0a9c1db09f6 0x4cc2f886b30716 0x1af40978131026e 0xb144a9416f8c1a)))) (q (q (q (w 0x87436287bf10da 0x268c16c88db0656 0x1af443982ab070a 0x54c3ce85310d2a) (w 0x31444e84f909ee 0x18340b786ab0cea 0x54e07481030c4e 0x31444e873509f5)) (q (w 0x5bc1ac86750606 0x189c03b804f0d56 0x3a43ec88a50aea 0x15ac3de888c837f) (w 0x14e416283570d66 0xb6415a802502ba 0x7d4452821b12a2 0x23443138087043a))) (q (q (w 0xaac07481530232 0x9651f825f0d2a 0x16403f811d0c4d 0x9ec01284f4810f) (w 0x98c29884f70e9e 0x8740ce89c105b2 0xaac10b821b1032 0x9633a8a3f0d2a)) (q (w 0x67413e82510551 0x1c7428e821d042a 0x15d431384fb02a6 0x1dc03f807d010e) (w 0xaac33a802500b2 0x9632a8a3f0d2a 0x94043c153037d 0x1643a8871c804b)))))) (q (q (q (q (q (w 0xa8434a813f043a 0x15d435e8153042a 0x1fc31383e700fa 0x6fe40d80710ba6) (w 0x19d40e9c0c50d55 0x206c03f8627037e 0x74c01241bf8352 0x19d43c8862702de)) (q (w 0x240a982a91206 0x62a012c1bf000a 0x7d440c8a3900fa 0x6fc10f82a71382) (w 0x76c012c087004a 0x13b41c5866a80fb 0x285423682f1025e 0x13b40d040879532))) (q (q (w 0x2a6450a81538cd6 0x6fc0438692837f 0x243416a828a837f 0x85608b86fe83a7) (w 0x16e210bc3ab0749 0x1762131c5bd0276 0x4fe1318151027e 0x78a131c0010c15)) (q (w 0x6ce0d982530502 0x17220f1c22f1395 0x1bf4341422f8dda 0x9a6037810084cf) (w 0x1aca135c12f0256 0xa242d6427d87ba 0xa9e4df858c8543 0xf74221809907fd)))) (q (q (q (w 0x192435986950c1a 0x183204cc6850d76 0x47a15ac6b31246 0x2dc43142f78ed2) (w 0xbf61f683c2816f 0x97a17fc8950b89 0x86218cc16302ba 0xca60d4823300da)) (q (w 0x1d1c2fe81490cd9 0x7a41be43438ce2 0x51409885c50c2e 0xd0c3b8866d0bfa) (w 0xb244d443438bc2 0x265c449882305c6 0x5343bd866c86c7 0x12cc09783630b8a))) (q (q (w 0xbfc33643a78686 0x19c40a7814b05ff 0x4dc09982fe8787 0xe9c30b42ff8ce2) (w 0xd0c1e1866705fe 0xd8c30b43438bfa 0x17f41e182ff0cce 0x7a455b42ff825e)) (q (w 0x4c40a486170cda 0xbfc2f086710bfa 0x19b40f48a8085ff 0x4cc0a685e10c2e) (w 0xbfc2e285fd028a 0x7a445442ff8686 0xddc0f484108687 0xd0c30b81330b8a))))) (q (q (q (q (w 0x1cfa1a1c5fd025e 0x2421b1c82311ca 0x224c4d4805500de 0x4dc30b83630522) (w 0x5242f0814d0b8a 0x4bc2fe83430cda 0x19b40a685c506d2 0xd8a02ac5fd0686)) (q (w 0x8b211ec23d1126 0xdcc339422d88da 0x286c44981ef045a 0xd0e097823d05ce) (w 0x1224116c22d0ce5 0x286c44981ef03fa 0x8f41a1812f05ce 0x19b40978122847b))) (q (q (w 0x17f411e85e10292 0x19b42a58a808247 0x17140a2814d0bc2 0x1542fe86710246) (w 0x19b414585c480ab 0x4c409b81330bc2 0x17f433880550c2e 0x15417f83f080ab)) (q (w 0xbfc09781208247 0x8ac1a441218246 0x134116422b8e0e 0xa44449822b0e4a) (w 0x1b1c40a80330f56 0x25f4065812f0ce2 0x5142f089731356 0x48c51581210b8a)))) (q (q (q (w 0x1dd42fe805505fe 0x48a019c12f0246 0x26aa115c12f0eea 0xbfc42680df00ea) (w 0x1b1c01988150032 0x5142f086710456 0x15409181210b8a 0x171200cc12f0bfa)) (q (w 0x4bc09181330b02 0x7a400c86170bfa 0x4d422986168033 0x52c2e2812f05fe) (w 0x64333814f0cda 0x113200cc6710bfa 0x7d40f78979084e 0xc02019c469116e))) (q (q (w 0x185430c405587da 0x742ff867f0cfa 0xe141d884428243 0x53e07a860c8247) (w 0x9da0f7c2390539 0x23820d1c2790346 0xa4c006422b8592 0x1822070c0e10522)) (q (w 0x8b63578623026e 0x7ac180802f0129 0x36c2ff40958492 0xf54306860500d6) (w 0x119c1a38488847b 0x36c09042778492 0x4dc359808d00d6 0x2a6417f83d5047a))))))) (q (q (q (q (q (q (w 0x4841d88810847b 0x384059808d00d6 0x17d44a38095015e 0x15c11e86270c42) (w 0xbfc019822d04ee 0x4bc0048a991202 0xa407340e187aa 0xa4c0054007800e)) (q (w 0xb24535423d8522 0x158c11e82df01ce 0x1e1ca839d000e 0xc0404a802f0089) (w 0x18844a3800703d6 0x9dc124822d01c2 0x2a64019812f1202 0xbe11e82e6800f))) (q (q (w 0x11632181370ae5 0x25406f801b0695 0xbc02b80450052 0x9dc01980070dfe) (w 0x2a64480822d0492 0x1832003c0e1025e 0x178a014c5ff01b6 0xeac01481311022)) (q (w 0xbfc50288711242 0x2854035808d0dfe 0x1bfc1ea8747022e 0x4c43044029822e) (w 0x245a014c0290bda 0x294444802f83da 0x17bc23682f1060e 0x25614182f0808b)))) (q (q (q (w 0x1a3206fc1551071 0x37e40b80df136a 0xdf44c0831d0075 0x17943ca81450b92) (w 0xfac50a86910c02 0x11c09240e181be 0x1bc0fb808f1282 0x17b40a3860881cf)) (q (w 0x23c0238128824b 0x2604097806f03ee 0x28540928ab7064e 0x4943a38a7b01be) (w 0x37c1f583ed01c2 0x260419380e6808f 0xfac0978747156e 0x35c408408f87da))) (q (q (w 0x35e07a80b90b52 0x18240fd8635011a 0xf540cc81930bda 0x23c023899705fe) (w 0x1ac06b85c6811f 0xf540a282ff011a 0xa3430640e1808e 0x15544f1860c81cf)) (q (w 0x17fc07387f50a3e 0x384046806b0172 0x23e047804705fe 0x17b43a3865d0089) (w 0x1862022c12f011e 0x17d4046806b01ae 0xa41ea80450bb2 0x1272022c04705fe))))) (q (q (q (q (w 0x8ac41889ff08da 0x208a047c12f0592 0x27cc3fa824304fe 0x24b42ab808f0a42) (w 0x1ac41280b90bfe 0x265c17f8149011a 0x11c01480450b0a 0x1ac06b867e8053)) (q (w 0x11c17f83d5011a 0xa602280290c0e 0x15841ec84e10fb5 0x178c1c2865f01ea) (w 0xa42eb808d00d6 0x11c17f83d5025e 0x17ac0a286068053 0xa4023c9e70b9a))) (q (q (w 0x1b7433f4029808a 0xa44504404580d6 0x126417188ab0526 0x164c3cc831f0556) (w 0x197c2b0855d09c2 0x19fc1298045070a 0xf54097808d00d6 0x11630382ff0052)) (q (w 0x23e007814d06d5 0x37406487b91415 0x282a06bc12f0f52 0x2a6c09480c900ea) (w 0x29940e081e101ae 0x1304164808f0056 0xb8c17382cb0586 0x24040228029025e)))) (q (q (q (w 0x5342e3402b8202 0xc8c04740d78bfe 0x11401582930522 0x932015c0290202) (w 0xc8c0ff865d0062 0xc609780290056 0x1c9c22780a50211 0xc41788a6513ae)) (q (w 0xa401587570646 0xe140464031825e 0xa6c295855f0cbe 0xdac31a825301ea) (w 0xc417284cb0556 0xbfc3ab832307aa 0x116c09780290056 0xa409784b30646))) (q (q (w 0x3c0a5836a8063 0xf04282400f92c6 0x4bc007819300aa 0xc401583eb0052) (w 0x6640978588801f 0x3e014802b001e 0x4bc00781970b11 0x173a007c02b0052)) (q (w 0x3e015800f025e 0x2822015c385117d 0x20c43b58a650592 0x4bc09b86b10616) (w 0x2994164836a8063 0x11b417888310ed6 0xc609780310c16 0x20c43b58a651371)))))) (q (q (q (q (q (w 0x174c0a5860c808b 0x3860de846a80ab 0x1acc073c49b0bf1 0x19fc05c87f48213) (w 0x1f5c42c41258cda 0x41448341319256 0x1a0c221860a828f 0x24b4129882c837b)) (q (w 0x86a0f5c3ab03d2 0x248a03cc0790356 0x182c339826708f6 0x148409241f78d06) (w 0x15ac1fe82fa824b 0xc5435941fb8aaa 0x40c10f89d88437 0x76c25d817d0846))) (q (q (w 0x51c0d481ab0862 0x51c03f86f6828f 0x120c0e1899c828f 0x5f640f830d086e) (w 0x39a0a3c14705e1 0x20dc34b422b870a 0x1a2c304422d8eda 0xbc433884bb0d02)) (q (w 0x1af4211841f08da 0x6640cb81930c9e 0x8f421086b8847b 0x1a0425d8494847b) (w 0x72c21086530d72 0x6640f9844d0656 0xbe43e38193083e 0x108c21284c50556)))) (q (q (q (w 0x8f611e875b07aa 0x28c452e42438e5a 0x193c11e86af0d72 0x1af40cc81970326) (w 0xcac4b783f8849b 0x28c431f841f03e6 0x1abc0c981970332 0x23a0f9c243047a)) (q (w 0x65c0c981990492 0x99e4d9823d0d5e 0x99c4b180ad0c11 0x93451889b3043a) (w 0x90c327823d0d5e 0x7cc0cc81970326 0xa241d88568815b 0x65e05688948327))) (q (q (w 0x2b4335839910e1 0xe943b284b08333 0x1b4407f855a83e7 0x90e52c86c4847b) (w 0x8b6116876d0cf1 0x9362e6873907fd 0x99e30c813d0bc5 0x90a13bc2930e65)) (q (w 0x9e625684b10936 0x109c4eb823f090d 0x2b4180428390d6 0xb2e05685888527) (w 0x1d1a17cc0ad0a09 0x2b43d642ff815a 0xc2e056854a8603 0x2a006c0ad0019))))) (q (q (q (q (w 0x2b43dd400b815a 0xc9e056859a8647 0x1b521a1c0ad111d 0x2b42a44347815a) (w 0xd2e05689528693 0xa2a1b1c0ad140d 0x2b42c1428b815a 0xdde056846a86d3)) (q (w 0x2ae21bec0ad0c79 0x2b40e74395815a 0xb0605682c0839f 0x144a1cec0ad10b5) (w 0x2b412043a7815a 0xefe05683be8483 0xe2a04fc0ad013d 0x2b40e8438b815a))) (q (q (w 0x79e05681e683a3 0x2721b3c0ad06cd 0x2b40d0409d815a 0x10605680408343) (w 0x74a079c0ad01e5 0x2b414e41d3815a 0xe660568398853b 0x7ba1e0c0ad09d1)) (q (w 0x2b407041ef815a 0x187c0bd8260815b 0x31452640e18bb2 0xbbc45143c38d32) (w 0xaac14e43d985da 0xa2416d8295043a 0xbb4177881287c3 0xfb6123800c87d7)))) (q (q (q (w 0x1e741e980ed0c05 0xbac0628a4d0aa2 0x197a1f9c69905da 0xbb4540860307aa) (w 0x1a6c1d8869e87eb 0xeac05c85e707ea 0xbb417483a30676 0x157c2aa83f30c3a)) (q (w 0xcee34c83eb0b2a 0x117419182fd11bd 0x15442c883d90d42 0xbb417483ab0746) (w 0xc4a17ec6990d3e 0xf5434c82eb05d2 0x1a6c0ae865c8627 0xfd61db83b10bce))) (q (q (w 0x1d8c407859d104d 0xa241fa83a30626 0xbb4174806b0d12 0xfcc30e86990d3e) (w 0xf32189c33b0cf6 0xec434d8a8107aa 0x179c2aa855f0746 0x1a841ec80e70b2a)) (q (w 0x1a7c34c82fd0626 0x187417682eb05d2 0x11b432b42e987e6 0xfaa17ec2e90d3a) (w 0x1e7c4d143138b2a 0x40c30e86990786 0x94427a80e905d6 0xbb41778595092e))))))))) (q (q (q (q (q (q (q (q (w 0xcee17e83130cf6 0xf9c37b86bf0f81 0x27a4266844f0662 0xa8c19d852f00ee) (w 0x76c3ec849704a2 0xbbc2ca83130cf6 0x1de17e82e905da 0x2cc3c880e907a5)) (q (w 0xbac1e18a4d0c3a 0x157c2aa82fd05da 0x8d410c407780ee 0x1de03b866885d3) (w 0xbae35a806b0d19 0xbb6183832f0525 0xdda174c1a905d1 0x76c232896d043e))) (q (q (w 0x5460a887c883b7 0x19cc360874b0d05 0x72177c6c30d26 0xb6c298874f1432) (w 0x7217ec20d040e 0xbf41028673018a 0xbf616887430ce6 0x169a189c3e914e1)) (q (w 0x3d40fb432f89c6 0xa5c0ae860b0d62 0x298444841f7824e 0x217413586b10df2) (w 0x1dc35480c90c8a 0x9ac0fb868284d7 0x1aa40648a9b070a 0x1b0c1ce86b083ef)))) (q (q (q (w 0x9ae30583e50df2 0x1a0c1298385054d 0x57416586c30d52 0x7dc30580051506) (w 0x1742135c26b0ce6 0x2a740a686930ca2 0x6f2198c6b10c16 0x1aa419dc38514c2)) (q (w 0x1454180c90662 0x7de13586b103ee 0xbb20a8c28702a1 0xdc432c803b1162) (w 0x40c533426b82c2 0x27fc2a981bd0166 0x9ac35886cf0df2 0x9ae354838503ee))) (q (q (w 0x51435486cf06a5 0x182c0fb85ef0ba2 0xa1e143832e8663 0xf542aa82170815) (w 0xe143fa85a90a3e 0x85c14686c0842f 0x3d4143869302c6 0x3d633985d1028a)) (q (w 0x1a436180e70d81 0x3d434183850ce6 0x182c13583310462 0x1a60fb85ef0d52) (w 0x54429889ed0d81 0x1a4349821105e2 0x19cc11880f50d06 0x1aa40fb85ef0012))))) (q (q (q (q (w 0x9ac19885d10c16 0x19cc05c80f480d3 0xcc40348a830d06 0x14354860b04d6) (w 0x24ea034c1f70bde 0x76c17840f58b22 0x2040ff846e82a3 0x10242a1837106b2)) (q (w 0xcac1d583030622 0xea41ea83df07c6 0xe143d189a3125a 0x182c35b8009000a) (w 0x13ec3ae84f90f3a 0x1a431287670232 0x1aa2004c6a900ee 0xf942c083ab0056))) (q (q (w 0x4cc2e881970d86 0x182c004812f147a 0x2603486250ece 0x189400480c50d51) (w 0x466339800980d2 0x13520edc07709a5 0x1dc2a141f780ee 0x85e03b82f28423)) (q (w 0x2242135c077099d 0x1dc05d428780ee 0x61e03b81868177 0x1b5a179c07707ad) (w 0xa5c01b407780ee 0xe8e08b878e8663 0x1e1a1e1c2150b09 0xe4c0f143d392ce)))) (q (q (q (w 0xbee17d86a283c7 0x2a64335838b1429 0x1d7c44e438b825e 0xfa43e84393818a) (w 0xf66144848e87af 0x1e941efc1d10819 0xa6401f829a87cf 0xfae3f58692807f)) (q (w 0x94c1f9c3bb006d 0x2ea1fac34d0d06 0x21241a540bb80b6 0xfee06889e687f3) (w 0x143c3288021122d 0x5240978601014a 0x18e2010c3fb02aa 0x4bc0368219046e))) (q (q (w 0x3440aa802113ce 0x1b611b881c8043 0x6ac0d4803507f1 0x1b411b807101a2) (w 0x4bc01084810282 0x2572010c0d107ee 0x226412384610afa 0x12040a086250492)) (q (w 0xd6178846d01a2 0x18ac04881c900ad 0xdcc12488e100ce 0x34409789ff00de) (w 0x8401a82f108da 0x34406f83f7027a 0x8606889e707ee 0xd62e9868b0ba9)))))) (q (q (q (q (q (w 0xbc202bc7a70b76 0xf1c49582990412 0x12b42d2852109c2 0x183430782530936) (w 0x35c1558057029a 0x1ff446b82e50872 0xa4404787a7047e 0x279c13b801904fe)) (q (w 0xc0c4534057825e 0x22241d887bd06b6 0x324505801d0b86 0x1c0c3f7860d0166) (w 0x279c45083f7025e 0x1b40a6803480db 0xb2415f826d01ae 0xb9c171823f011e))) (q (q (w 0x64097827700ae 0xdec421403593ce 0x1c9c505804f009a 0xbc403f8703014a) (w 0x4bc2e8804d88da 0x13e01a88a113ce 0x13c0a6804d0c15 0x4bc45089e7006a)) (q (w 0x11b431c82f0806b 0xd4080404d8d26 0x1941bd404f87ee 0xddc0c6807303ba) (w 0x294196832912a2 0x13454e846d05e2 0xfdc0108817025e 0x4aa02bc04f00de)))) (q (q (q (w 0x4bc0338a750192 0x207c1fb8021102e 0x13c02b837300de 0x1862032c78700af) (w 0x1a5a033c6790286 0xba036c6290286 0xb40e2402f814a 0x4bc0f883f70a9a)) (q (w 0x1c42a6402d846a 0x19ca016c02d07ee 0x13242454073955a 0x2d4442408f87aa) (w 0xa52048c253051a 0x178a05ac7990e2a 0x346342898d04e6 0x186206bc0ff0cf1))) (q (q (w 0x161c178412b91c6 0x63458000827b 0x28220a0c2630c1d 0x5261b5895d026e) (w 0x1ac431281370c15 0x9020a6c46d026f 0x51430041559526 0x19fa0a2ca7b0b92)) (q (w 0x1b435a406780ce 0x26004857080db 0xbc20d4c54505e1 0x107434a41ab80e2) (w 0x72611d82f0838b 0x1e620eec15b0e05 0x149406c810f0222 0x1fd428f851b09d6))))) (q (q (q (q (w 0x43e32a82f081b3 0x44637d89fd0671 0x1a320f8c2110aed 0x10ec49640118022) (w 0x155c1758124846b 0x2da092c9c3107e 0x8ee30b8665141e 0xe9211fc3db050d)) (q (w 0x1b6428e875d07b2 0x14e41ad890a8483 0x9b6273868684c7 0x24a0d9c2d30365) (w 0xe1407f86bb05e6 0x1dcc1d883af018a 0x3144fb42738662 0x17f2148c33104ef))) (q (q (w 0xb8e1c282d38886 0x1dba179c8dd12b9 0xf2c3134329818a 0xcc63b983b10486) (w 0x189c39185690c49 0x9ac182436b8c36 0x1fec05a85fc84d7 0x126c2d143058566)) (q (w 0x17d4091862686f7 0xe961d8823e8247 0x48633281210d09 0x1e621e5c2b10169) (w 0x1a5433a86c50566 0xfee51382a087b3 0x19fc5318977050d 0x80a207c0370c66)))) (q (q (q (w 0x3fc38285af0e2e 0xe6c31583ee8407 0xac44c484c90b76 0x82c02f88d30556) (w 0x11741018059040e 0x2842101c0ff05e2 0xf84062853109ee 0xdc33c86850cca)) (q (w 0x19b43b982d28823 0x15b40cd804304a6 0xe1423881ff0a06 0xa461d8829085a7) (w 0x80c333868d0d2a 0x20aa101c38505a6 0x9bc410832305fe 0xdc208820306de))) (q (q (w 0xa24428420388ba 0xb4e3b983b104a6 0x8fa203c40706ad 0xdc319867f14c6) (w 0xe143a285fe8823 0x1a1c342849b006e 0xda20ac2030cf2 0xf6429584df0df6)) (q (w 0xeea1ecc0ff0cea 0xc1433b82530512 0x1a5a20ec38501fe 0xdc20e86670222) (w 0x446101841507b2 0x10e447d86db0955 0x126c2448485043a 0x23ec43284aa8407))))))) (q (q (q (q (q (q (w 0x16d42d8853b0db2 0xacc10184550972 0x237450442038936 0xcc32e8247000e) (w 0x50c08b866b025e 0xacc1bd44158222 0x19c38c806d0dc2 0x1b60a1808d022e)) (q (w 0x178c0a1c3d501b5 0x1b40d0840d038a 0x234097813b082a 0x6408b866b06e6) (w 0xc0c553406d8222 0xcac1aa835100b2 0x19e434a81f91346 0xdcc1c2806d01ae))) (q (q (w 0x6406281170cd6 0xda036c111011a 0xe2417641118762 0x19cc3a183f48277) (w 0x15a433f41c580da 0x7e65318685067a 0x13fc38280bb0da1 0x94c26881130b2e)) (q (w 0x2ec14283f28177 0x8a419f82af055a 0x9ca05dc25301fe 0xe1413b804301ee) (w 0x19d412986b3006e 0x7140fc846d01ef 0x9ce3b982e28227 0xab6144854f006e)))) (q (q (q (w 0xb4c13b85690cd9 0x3fc08982ad006e 0x44e08b81c503f2 0x1a1432486bb0175) (w 0x281444240bb8cea 0x2ec2e9819704be 0xf6407f82530966 0x9aa05dc6850cea)) (q (w 0x3e41d48017076a 0x31450c894501fa 0x1d8c01b8385113a 0xb6c29884f70e9e) (w 0xe4a00bc6330452 0xc0c01b83850746 0x171c1b8807106ae 0xcf423682f1002e))) (q (q (w 0x44c0e280bb0cca 0xf8c05e877c802f 0x156401c86d11346 0x16c298853309ee) (w 0xac408d893500ba 0x18bc11485fd006e 0x3fc05d8289045e 0xf8c3be40f988da)) (q (w 0x2f42ac80391346 0x17402d85310a66 0xac408d878d0576 0x18bc2e285fd0452) (w 0x3e401b8aa901fe 0x19da01cc0ff08da 0xe4c182899b032e 0xdc1818385080e))))) (q (q (q (q (w 0x11b417880710e16 0x5c07f803906e2 0x5e08981c50176 0x1b408b852d0fd5) (w 0x3d200bc017026a 0x1bec1dd84f90952 0x199c129803704ee 0x1a540df867901ae)) (q (w 0x19da00bc117002e 0xe61d884d90f6e 0x1a0a02dc46d05f9 0xc2c071405d83f2) (w 0x2ee0da820280db 0x54a05ec68b0c01 0x1bd41a540d7822e 0x594532876b046e))) (q (q (w 0x3e61fb827281eb 0x3da089c2910d81 0x44c23682770762 0x3de1fb803701f2) (w 0x3e61fb81170241 0x3e2089ca5d0d0d 0x9cc33240f781ee 0x39207cc03707ee)) (q (w 0x39606282390746 0x24744bf825513ad 0xe141988a8d0066 0x45c07282770762) (w 0x3dc07c80c507ee 0x237431a40e5806e 0x1594200835b01a6 0x154c019876307aa)))) (q (q (q (w 0x394531826d125a 0xfdc01b80f9018a 0x82c14f40e581ee 0xdc0a1804081ef) (w 0x1a0c36080910bde 0x3943588673069a 0x1782048c2f108da 0xdc1ea81691182)) (q (w 0x19b442a882b0e4a 0x1ad208dc1e90cea 0x20ac3cc893b096a 0x13e41ea85250b22) (w 0x9dc37d8a8d0756 0x48606280ff070a 0x92424989fd1419 0x23a4262829d0932))) (q (q (w 0x11744bf891d0826 0x94c17880c50242 0x48607280910236 0x1acc35a868b0c0d) (w 0x4860908036826b 0x39c2f181a11441 0x23720a1c3850d0e 0x117431a882105fe)) (q (w 0x34c01b81430066 0x484342867f06de 0x39408b80910236 0xd0c33b409185e2) (w 0x17f41c285e10ff6 0x19d433680370476 0xe3c0f8411b8cca 0xc4420b819b066a)))))) (q (q (q (q (q (w 0xe4c021823d151a 0x31407f838504ee 0x2440ff803704a6 0x10e08b80e50236) (w 0x1041ea83a30125 0x178c1d180b68123 0xdc06283850122 0x46c02186850cfe)) (q (w 0x1b0a021c11701ca 0x24b41ed85510fba 0x2461ea8a610d62 0x1042e881390bdd) (w 0x36c1ea8091033e 0x11b434186c1069a 0x10c0468019018a 0xf9415340b785e2))) (q (q (w 0xb9c11b890081cb 0x4484411b825e 0x240409b816f0062 0xc600c81170786) (w 0x99c01a80f50225 0x1a1453186830cfe 0x2dc02181170062 0x67c1b881d08063)) (q (w 0x794058403580e2 0xde401e81b104ba 0x47c3fa8799053e 0x13fc29084e10f3a) (w 0x222c2ab8551082e 0x3141d581eb125a 0x3fc00c8253011a 0xf5406d816e807b)))) (q (q (q (w 0x234097803d0816 0x17fa01ec1ff0032 0xf4058c5c70266 0xc409780b7006a) (w 0x3dc08f40318086 0x147c28d84df0a4a 0x83413282de806b 0x1fd4194827f0412)) (q (w 0x234062812f006a 0x9241d1801904a6 0xd6021803105e2 0xd402181171201) (w 0x10e413c860c806b 0x27bc1a580330ffa 0x1e6414c80eb0396 0xf1c28d85a50a4a))) (q (q (w 0x212413f82ab0fea 0xd411c811b05ca 0x314097811704a6 0xc4021808d0032) (w 0xd4095867e806b 0xaa01ac043022e 0x10341d583d501fe 0x314097836f0e4a)) (q (w 0xc40218019011a 0x924045403d806a 0xf409780b1016f 0xc60218031006a) (w 0xd60638a8910b1 0x4f442481b906ed 0x1c411b8219065a 0x29941b1403d83fe))))) (q (q (q (q (w 0xec407082870dea 0x1dac31380370de2 0x189423682f1007a 0xf601886210c22) (w 0xb9c42482710695 0x1da021c91d0472 0x25fc4748037011e 0x117431086110086)) (q (w 0xf401980310c4e 0x1c634585f4807b 0x18a431380310c32 0xba01ec03d0062) (w 0x1ac2017c72714a2 0xbc178846d0676 0xf601e8077806e 0x1c6c164836d0729))) (q (q (w 0x117402184270506 0xf601e80438066 0x245c2e187490999 0xfe2047c0a503da) (w 0x1fc11c86df05d2 0x90c4b78286814b 0x5d41d240b18c9a 0x17dc1d240db8aea)) (q (w 0x104412982a70c1a 0x2c401b87bd070a 0x4d433f40b1806e 0x185a01ec03d0162) (w 0xa1a03bc03100ee 0x10c33b83db0ee6 0xdc03b866d0c5e 0x6540f0403d807a)))) (q (q (q (w 0xec4189407782aa 0x186409180368163 0xe1401b40e18062 0x38431040eb854e) (w 0xa1c01b40e18062 0x3d63198977131a 0xe1446689230bad 0x77c2b287630ab2)) (q (w 0x56c07a8037133e 0xda07ac03d02be 0x56c07a86cf06a6 0x17dc14340f5807a) (w 0x3d607a80e081ef 0x1acc40180b90249 0x17ac1688037133e 0xf407080f502b6))) (q (q (w 0x3d641d82f081c3 0x12642b284130b1d 0x26241ea83fd123a 0xb2446e83b103de) (w 0x25fc129895d006e 0x186407080330c4e 0x1c431440ff8062 0x44e1d9828680e3)) (q (w 0x94c2fa83e901d5 0xc430c80ff0c52 0x25e403f80ac81ff 0x24740f782390592) (w 0xfa424d80d0815b 0x34634385ff0d0a 0x109c26482f506cd 0x11744bf80ad11d2)))))))) (q (q (q (q (q (q (w 0x26bc07b40ad8066 0x56c0688037133e 0x3fc01e80ad12de 0x5430640d181c2) (w 0xc40568620802b 0x1ad43de80ea815b 0x19fc3038253015a 0xbc2056c0e101a2)) (q (w 0x21fc06640d1846e 0xa3411a40cd9456 0x17641d5803702f6 0xc430c834305f2) (w 0x18a2070c0310c4e 0x189430c80e10002 0x16a2000c0310c4e 0xdc0bd87f901b2))) (q (q (w 0x189c2ec828d0c32 0x5a42fa8a0f0062 0xc430c80ad0002 0xbc42368008806f) (w 0x334017807500f6 0x502004c1630686 0x1b0403986c30fca 0x23c178846d0d06)) (q (w 0x6b2004c1630012 0x754178407383fe 0x2060ff808080eb 0xbc2047c1ff0495) (w 0x8cc178407f80fe 0x3860ff87cc819b 0xbc2075c81905e1 0x21b417840ff9036)))) (q (q (q (w 0x47e4b582f0822f 0xbc2090c79105e1 0x27e41784123861e 0x4ae4fa82f0824b) (w 0xbc209bc1ff1239 0xddc17841399062 0x50e1d382f0827b 0xbc2001c00305e1)) (q (w 0x10d41784153834e 0x5963ec82f082ab 0xbc20b4c77f05e1 0x274178416f83c6) (w 0x25e0ff8096813b 0xbc2030c06105e1 0x198c178417585ba 0x1f603e82f0833f))) (q (q (w 0xbc2012c02505e1 0x11417841a7878e 0x6b618b82f0808b 0xbc203cc07905e1) (w 0x27bc17841b18716 0xb601682f0836b 0xbc20dcc7e905e1 0x7fc03b40a5814a)) (q (w 0x46e08d82f080ef 0xb32017c02f05e1 0x2384424848903fa 0x225a0dfc3730492) (w 0x18a42da810b07d2 0xaac02281a70bea 0x8406881390bb2 0x189c129812f009e))))) (q (q (q (q (w 0x1864310811b04fe 0xba010c0ad0062 0x12ba022c0ad025e 0x82068c1a70b4a) (w 0x10c2634021808a 0xc401080ad025e 0x42e0df804e808b 0x4bc022846d0c4a)) (q (w 0xc43108021015a 0x2cc048802a808b 0x13c487865101d2 0x4bc34186b114c2) (w 0x11b402280ad011a 0x42c33f40218042 0x13c09a4045825e 0x840218045037e))) (q (q (w 0x72010c0ad025e 0x56c2f0862f0226 0xf42fe866d07ba 0x8401886170032) (w 0xdc09780008043 0x601080090042 0xc8c3cd84bf1311 0x257413788dd0592)) (q (w 0xc4259803312fe 0x1c400084710042 0x2601886270c32 0xd24180845f0805) (w 0x1c94486830b013e 0xde1b788b1081a 0xe5c410830706b9 0x1cc01b89e1087a)))) (q (q (q (w 0x29440f80d300ee 0x86010816306de 0xa000c0090002 0x430b867308da) (w 0xc430b80210062 0x3a409040018002 0x1e5c48f40098166 0x2f434b40218762)) (q (w 0xcbc00480b48063 0x26144860f0f62 0xf63d887bd0f6d 0x37c09780610201) (w 0xdbc03f83de8087 0xdc41ef4045825e 0x148c520812080e3 0x23e428c85310166))) (q (q (w 0x40d840738566 0x24607e833280ef 0x164181832b06b1 0x156408e83a9079a) (w 0x15bc2b284ff0ec6 0x1860ac8060813f 0x176000805d0cf1 0x189c31083b106d5)) (q (w 0xec44598286814b 0x2b631b86950d1a 0x264158847d067d 0x444530860d029e) (w 0x26600e83850002 0x6f422181930c19 0x26600e83850132 0x1acc30386dd0795)))))) (q (q (q (q (q (w 0x17400e80ad0132 0xf2c2fa405d8002 0x189c30c861b141e 0x2a5204cc001002e) (w 0x171c2cc82290a6a 0x26642f181610172 0x19e400e839d005e 0x17404c86830002)) (q (w 0x2f61fd8686815b 0x19e434285ff015a 0x36440840ad8002 0x17945598601076e) (w 0x1a54026815d0632 0x3a41e5404d803a 0x2cc05c81210bae 0x147c55d85d681b3))) (q (q (w 0xe7406c87f5065e 0x17c2004c0730012 0x18341ce832f0172 0x2603980090d8a) (w 0xe740ab80e50d89 0x243fb8289070a 0x2640568253009a 0x2600e805d0002)) (q (w 0x3c540404d80ee 0x132007c3bf032e 0x26004812f005e 0x74017c72f0041) (w 0xf82026c45d07c2 0xa3c314845d005e 0x189c365801d0762 0xbca017c6210c36)))) (q (q (q (w 0x342003c033000e 0x1c31487e70566 0x153401683b10392 0x1b2c310802f011a) (w 0x2872016c61b0c4e 0x142c28881a3030a 0x1c3c009802f83b6 0x3c4077874f0a46)) (q (w 0x169c19780b50a62 0x184431385f50562 0x2544f0407784a6 0x256097813f0702) (w 0x4bc04a81d30cd5 0x186430d802d00ee 0x400b86270d96 0xf5c2ff402d8012))) (q (q (w 0x134343849b045a 0x19fc3428679067a 0xa6a03bc0090002 0x25600082ab07a2) (w 0x16dc04a83911311 0xff42b7856509c2 0x7446e83b107aa 0x401981b912c6)) (q (w 0x2c400e409584a6 0x1a3430080950d2e 0x1dc00480010d2a 0x266395828e812b) (w 0xfc06380bf005d 0x1d3c29182b1065e 0x14c400e86410c0e 0xa2412983e1009a))))) (q (q (q (w 0x4c04d802e809b 0x24ac3fa803f02ee 0x2d4298874f0a46 0x134116802f852a) (w 0x94c00480010512 0x212026c09500ee 0x148c2db803f03ee 0xcbc29880c7017e)) (q (w 0x216158825305ae 0xf540a7847b0f45 0x6e44e086ab11ba 0x26e30682b10066) (w 0x1cc41ff86ef0365 0x48c09d8216815b 0xd7c1b0850701ea 0x1842e980ad06b6))) (q (q (w 0x1b1418a80730fee 0x1aec359860d0136 0x11c403b8095009a 0x1a32026c02d0012) (w 0x10c026406180ae 0x10e01680090002 0xf541e089991251 0x740e788dd02ba)) (q (w 0xf8419186350a62 0x24019826f0372 0x19e43428043005a 0x19e42ff80bd0002) (w 0x26c0010d0a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581242),(1,10670751790),(3,76473450430167509415239710),(4,131953878032430),(5,98967590600843),(6,98967590600851),(7,1139534411454423073),(8,1008911880251703360),(10,1693437031164338204),(11,12886425631),(12,442401),(14,86),(15,14832738439),(16,7140004938915411448747889822990368),(18,102815746687022),(20,139103053217825),(21,414379550068391958),(22,102265185034286),(23,2454332512383023482985308697772064),(24,9298023770802818080823),(25,16980517037),(26,916101925384721538980375576586),(27,1085491216664232089),(28,623958353384957730380182945824),(29,114362498146449),(30,5111721853831405900739599988613152),(31,1414163272303001611),(32,123709823656089),(33,123157785010222),(34,1085491215925100577),(35,123155504037921),(37,846779545021571226),(38,837701420219482144),(39,9664471073),(40,1085491219214500000),(41,12618117929805699014681),(42,79172890796065),(43,105563787370529),(45,1080899647851200543),(46,1080987068353929248),(48,1008911880318091297),(49,132506721984657),(50,12885696545),(51,8265006138415519318049),(52,131952066846832),(53,16980123835),(54,68009604453651418717520008),(56,123705796731022),(58,11611234350),(60,93469159776302),(62,12550340654),(63,10671480878),(64,5829819724262903169071),(66,168799994177452837172451911089813872443421),(67,105563720392737),(68,132506251952217),(69,132506252083360),(70,704545),(71,7084346956007787855919),(72,30226244908202918907469851),(73,3394570222326268510230),(75,9335137983169324777519),(76,53337808931677991901049369160571043872),(78,7121294495597072752686),(79,106691098173758836931026966),(82,72543814183000768073957406),(84,846779545692651663),(90,36572404390320531703070746),(91,1085491218207735953),(93,4888617853996325480650738185494560),(96,139104395854000),(97,132506252296334),(102,97318121644078),(103,86871821705350),(105,132505111371945),(106,3579082729849721454618),(107,8892344059007546433567),(108,26421489642092744069848722215318847511),(109,44130884320849384767676448),(111,123158188458017),(112,7084382987553854324783),(114,562995037357883421),(115,4612231001816558919705),(117,103915459821614),(121,1085491220019945625),(123,3579082729849721454620),(124,102261091385376),(125,117269494144196338226946082),(127,93469830922286),(128,123158188392481),(132,67704458016831059658203161),(134,5111721854737915798018080842711065),(135,103366643630126),(136,102262702350425),(138,3210066765436604899357),(139,96768433135662),(140,131956496031856),(143,101716235460654),(144,87421510402094),(146,846779545893888046),(149,8375664084310824402990),(150,6936818032266620067982),(152,3615953684054004916262),(155,1139543212044009519),(158,810742502202130478),(160,16913399836),(161,1085473625619038254),(162,864774701002792985),(163,102815881224238),(164,8264952087524081385505),(166,1080987066474815521),(168,102814673125422),(169,1139543210433404974),(170,132502561038382),(178,11409612846),(180,806237802928947246),(183,16174653486),(186,1135039062660833326),(188,1974477),(189,10604445719),(190,1017910833706164359),(191,94018043199622),(192,98416089710726),(193,124804368777350),(195,34712057819312087065533747433459632737751801389090),(196,92918531571846),(197,95117554827398),(198,99515601338502),(203,139103321661585),(204,8301971694052581703713),(205,2900067),(207,9298023807093950332974),(208,132506251894929),(210,1324087979945549830),(212,132502560841774),(213,9731956782),(214,13288693806),(218,106114281971758),(220,139104395534382),(227,1139543211977146556),(228,132503030603822),(230,132506722246832),(231,1139543211977146528),(236,1135030255426650144),(238,106113543643271),(243,1139543210903175344),(244,1777718),(249,36573843362474465589395478),(253,1062220259160979273055004450848),(256,777520038636113978410867761199),(258,160949132097927575430135726094),(264,1824012830304206920),(265,1139540460647653546),(266,123155503128607),(269,138553498468445),(271,102816485294234),(272,98967590600758),(273,11806564761258609205280),(274,8265082650124920168495),(275,1080969473349263407),(277,563016479713714201),(278,138551351525437),(280,1080947480969535511),(282,3247018802579813883926),(287,4612122915975593213984),(288,127243907022870158676254742),(289,138553498501209),(291,16174620817),(294,106394770293986003725320208),(300,299610809168213914324107051039),(303,12886147129),(304,3579060207449847046166),(305,1445770385861312544),(308,1008911880318738465),(311,139104395993293),(314,132506990485649),(318,123153356136477),(323,3579082729849721471008),(325,123709823328401),(327,37783396371375504717447200),(329,14228750536),(330,11806461178467179749408),(336,37783396389389902958297117),(346,1558368624426238011),(347,1013416031648391321),(348,13651725600821841641488),(349,19647258430245742634549270),(352,123706937647249),(357,139103321718937),(362,1013431425616298014),(373,1008909129190473792),(375,96723363809152959758860320),(379,16624574865262352122691598),(380,139103322177696),(381,12618581836303191179319),(382,8854941594276132552735),(383,139103322218696),(388,132504641331335),(389,123709622419609),(396,123705863954489),(397,96718529974000387191210001),(399,203417436479538),(401,139104395927756),(403,98968060395688),(407,19647221536770239666298902),(411,3689727161645864124443),(412,13651153631024781942839),(414,105565598990393),(416,13758939278),(418,1135039057291722886),(419,16174973137),(434,1085497817425297579),(436,98967590625448),(442,596758433233301089616807788576),(446,842272097908883614),(447,9298023807094487400602),(451,3579082725450802528282),(454,12550758446),(458,1139543210903273660),(460,1013424279059439769),(462,139103321710745),(466,4612231007314452430880),(476,96768433111086),(478,3031141),(482,15034163352),(484,123709823385745),(487,16106569775),(489,7084391982655930638369),(495,123709018079374),(496,96723400707105666021908512),(499,9298172411036233072752),(501,1080969474289303585),(502,1085466477786718353),(504,16913268957),(514,8855148803294063091727),(519,123157785034784),(524,1558384024568389658),(525,842268248410013742),(532,102816283836462),(533,102815008768139),(552,139104395853993),(569,1135039062660849834),(571,12766011658860780584991),(572,13959880839),(575,26297162157928485549760526),(582,1558314198600704031),(594,16913440948),(611,131951998918686),(619,15089887040847405711394),(622,102816149717038),(624,3547451),(626,3481873),(631,203416228519986),(635,3383583),(639,3547423),(640,8265010643666361106462),(644,842261101920067731),(646,3350823),(650,3383599),(651,8264857497636577525856),(652,37781330205429911982964758),(656,3547447),(657,3383611),(669,3547457),(670,3187043),(672,3579064714899241582624),(675,12766155774049460609055),(678,1008911880251637793),(679,123158187999289),(681,3579082729849721454614),(684,3383643),(687,3514715),(691,106390084357094681826557981),(693,3514721),(696,1080944184179867760),(701,188022327394326),(704,123709554950289),(712,3416435),(716,231453103939606),(720,102816753819802),(727,3394570222326268510222),(731,3383667),(736,157785824878614),(750,5608467799828595482657),(764,4464634531228745654297),(777,87421443252359),(789,13758505102),(792,131953878057007),(797,10551929453568162258973),(807,1135006073687965820),(814,139104395993248),(816,139100771688618),(821,105563720646689),(823,106114214731921),(850,1080969475833340048),(854,1139540462124204220),(868,131954280759343),(869,864777997994369054),(876,3449209),(878,123151745245211),(881,9335061411529963667552),(882,26599578134303431016497166),(883,13651302252011508351006),(892,131948912320605),(896,1017916882429394990),(897,87971601784967),(902,11806767466672885719072),(903,11437526296992653131814),(904,11806479192865622130736),(910,19647258394216945615552526),(913,105563719933982),(914,132506252411040),(916,80273610948694),(925,37782916774043986778521632),(926,4612230989719649124381),(928,47758178229975592529747998),(935,3383607),(937,2629943),(938,1445686270402805782),(942,3449175),(945,3383639),(947,131948911779867),(953,15033114678),(956,102815075917963),(961,138554572242991),(969,231461760983062),(974,3416411),(983,596758433233301074223644999712),(985,544999332425162777),(986,123151745015835),(990,16913268829),(994,13959807111),(999,37783211994006760236449824),(1000,37783211921949166198521888),(1001,37783211800349227211816989),(1009,16980074669),(1010,563016477834625053),(1011,138549069258782),(1016,1666400589724663858),(1017,139104395591849),(1018,1396148323836420118),(1019,83567246254135),(1020,711652309981650974),(1023,87971601760391),(1026,215421213946507966182341214239),(1027,139104396001450),(1028,1085491218744877209),(1039,13959946375),(1044,1013416029702013078),(1045,132506252443864),(1050,91819892490375),(1055,4612231001814813843478),(1059,132506252296390),(1060,106115020226720),(1065,138553566240928),(1068,1666385744035799095),(1070,1013412731167121555),(1071,648548036309671951),(1077,132506990420137),(1079,1666456662535790647),(1080,86871620321313),(1081,103366643761299),(1083,13959913611),(1085,123708548259985),(1102,10551929453568162258970),(1113,105559626588224),(1114,1585381974309797920),(1117,132504708784326),(1125,4612230989719649099793),(1127,4381495706021261461097490666356870),(1130,1135012671898673324),(1131,1085473625619144864),(1133,1558314196050108445),(1134,139104395952309),(1136,1085473625686147217),(1139,1135012671898673329),(1143,102815746965650),(1147,106115422855322),(1148,11806479192865622130720),(1149,11806479192865622065184),(1151,103366643843242),(1152,123155906691105),(1153,98416425255046),(1159,87971601793169),(1162,869297544030847121),(1165,139104395985113),(1171,10551929453568162258958),(1172,1860101001488040023),(1174,188022394642454),(1177,3394592767815082098710),(1179,131956428505135),(1190,26296202859679909463449614),(1195,6936818043812565958807),(1201,864790096045736000),(1202,842260551761551502),(1204,102816753819818),(1207,16912228445),(1208,8264857502583775559738),(1213,1134986279055695888),(1214,16913244361),(1220,139104597450940),(1221,139104597450813),(1225,37783211921949165929889821),(1231,15033630809),(1233,190221350682650),(1248,98967590600824),(1252,86871821705354),(1258,4612231001813136154649),(1259,124806650757288),(1261,1135039055613829232),(1262,914334090999971998),(1263,10201276470),(1264,1013424278790733976),(1265,1540297598852866070),(1285,5387097863744826122273),(1290,105563720712225),(1291,16107110447),(1297,138546787082267),(1300,1085491218677498008),(1301,1013416029702013070),(1302,16980222122),(1314,16174915754),(1319,1085491219751231641),(1328,131956428636249),(1334,1135012665723953216),(1335,37783396411922746649837600),(1337,623979812703722124133918007328),(1341,83572547919905),(1343,8855121781696299016225),(1345,8855279415932480438384),(1347,87421510402183),(1354,1441235448004739104),(1356,123158188507169),(1357,869282149592932502),(1367,26297162175942884059242525),(1368,93469629595694),(1369,864774697177841687),(1370,83570937487383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521677 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x179455983b70469 0x1d3c06c87f480e7 0xc6403983e10a62 0xc8c00e81cf02ba) (w 0xa24017407784de 0x94c03b822d0062 0x240168043009a 0xc64042402f8002)) (q (w 0x270400e81cf04b6 0xcc13781b90646 0x1aaa03bc6490966 0x1dc36280e5070a) (w 0x94c01786950c1a 0xb40048001009a 0x52c2ea402f8086 0x114017404d8c1e))) (q (q (w 0x26004802d0086 0x1b24004402d8c62 0xe74118402f8002 0x11b4144860b065e) (w 0x1b0c04c82ee8087 0xa24236801d0086 0x400b8009098e 0xbc02e802d04a6)) (q (w 0x24da021c009142e 0x5c00484c700ae 0xf22022c0430002 0x4bc0078a7f0052) (w 0x13841008710801f 0xa6159853b0a42 0x276c0148597063d 0x94c236800f0d86)))) (q (q (q (w 0x131c1448045005a 0x23400080170012 0x2450b802f0086 0x114446e8962801f) (w 0xf542b588b50066 0x104c42c82870b2a 0x431b8679026e 0x44400e8a730222)) (q (w 0x19e400780090d1a 0x1ca016c0010d2a 0xbe34a839d04be 0xbc34b87e50c01) (w 0x186c129802d003a 0x400b86790d2a 0x12644c58298805b 0x16dc38784930412))) (q (q (w 0xf84298874f0a46 0x157c15a402f84a6 0x741c288590b2a 0xb409b8413005e) (w 0x10e004800f081e 0x1ad201dc3730075 0x1fc201ec01d007a 0x146401483a10b2e)) (q (w 0xa2400e803d051e 0xd201ec00904a6 0x2fc2cb8523007e 0x23e428c80290a62) (w 0x1cea01ac2b304a6 0x84426b80fb08b2 0xfe2bb85790a7a 0x16ac47d818707fd))))) (q (q (q (q (w 0x16542db853b0ad6 0xfc0cd88590b2e 0xebc01a82850502 0x7410d8287075a) (w 0x192435d86b30d8a 0xb42078043007a 0x58404b40358012 0x293a01ec36f0cba)) (q (w 0xdd42f1845f0616 0xf4343849b01ce 0x18641b7801d070a 0xd40048001002e) (w 0xfe0168289001e 0xbe09b8413005d 0x41168a230169 0x2ec1ea87d08087))) (q (q (w 0xdbc021849b0566 0x24144803f005e 0xb601a802d001e 0x1b141c280e50c19) (w 0x189c129803d003a 0x5c01a802d0d0a 0xb600780090002 0x403380570cfd)) (q (w 0xd6030861a805f 0x1e2a68247000d 0x4c410486dd053d 0x165c270854f04a6) (w 0x104c003805710de 0xbc0468009026e 0x400b800f005a 0xa42cb8338800f)))) (q (q (q (w 0xa2454c80570d6a 0xbc0038035011a 0x400b802d0012 0x189c02b86b2800f) (w 0xb40008017000e 0x12bc494859c800f 0x1a1c1d583d50936 0xdbc01e8725081a)) (q (w 0x5c342833d0c32 0x23409780090002 0xbe0078007005a 0x18a401485970dcd) (w 0xd612986cb0c36 0x11c41f3806f0099 0x224257403f825e 0xfc24d80290b4a))) (q (q (w 0x23401a80310512 0x152014c12f0cba 0x189c1b783df00de 0x1c01780290d2a) (w 0x5c007802d025e 0x1022003c0090002 0x21c1f5400985fe 0xe040e48050801f)) (q (w 0xb600386168053 0x400b80030c2d 0x2bc0714003800e 0xc61b783de805f) (w 0x5e00080170059 0xb609782cb1429 0x1c336800701f1 0x19dc4ef828e806b)))))) (q (q (q (q (q (w 0x1c9401e8a4f0632 0xc0f4846d0ce6 0x19940008667002e 0x1c33a8007006a) (w 0x400380188003 0xe23680688003 0x1e43d82d50515 0x179200bca7f0d25)) (q (w 0x179201aca7b028a 0xa5c000403f93c6 0x11612b80008087 0x2026c2bf0001) (w 0x75c0004051858a 0x15e1c6800080ab 0x202ec1050001 0xa8c00040618206))) (q (q (w 0x1ce152800080cf 0x203bc2a90001 0xb1c00040858586 0x2262848000810f) (w 0x204ac85d0001 0x23dc000409991ae 0x2b626e80008137 0x2058c8730001)) (q (w 0x10c4b8404b8096 0x2d64b280008087 0x205cc9570001 0x106c00040bb8fc6) (w 0x2fe2d08000817b 0x2063c9690001 0x140400040d193ba 0x396092800081b3)))) (q (q (q (w 0x2077c12b0001 0x245400040f18dc6 0x3e61bf800081eb 0x207dca830001) (w 0x1c0400040fd86fa 0x41608780008207 0x2085c4290001 0x50c000410f8426)) (q (w 0x44e0a980008223 0x208dc42b0001 0x23bc000411d825a 0x49633080008247) (w 0x2054c0a90001 0x274000412b91fe 0x4b60ba8000813b 0x2098c19f0001))) (q (q (w 0x1f4000406b80d6 0x4d610f800080fb 0x2012c0250001 0x1de4000413787a6) (w 0x4ee0a380008273 0x209fc2eb0001 0x3fc09e400182a2 0x16409a80bd01ff)) (q (w 0x2f644e892701d2 0x19d433b85670bf9 0x199c44e861a827b 0x50e29d84ff05b2) (w 0x275c07f834f08a1 0x201c22e8113021e 0x21c072410f80ae 0x4dc0214087801a))))) (q (q (q (q (w 0x44e02682b681cb 0x4de0e081bb0771 0xb20a2c6a5059d 0xa4335402d80d6) (w 0x25f44674029825e 0x3f420480a1018e 0xc2c0d089c9020e 0xae42e540c786de)) (q (w 0x52e31d8666828f 0x4b404d813513ad 0x53e02b806b036a 0x46008817b0e39) (w 0x74052817101ba 0x186c29a829481bb 0xeac0f4894d0b32 0x97c0b6817b05f2))) (q (q (w 0x28b400e80dd00da 0x47c09b821d019a 0x53c1288087022e 0xaac000805900fa) (w 0x29c0518135020a 0x21e08580570246 0x7a405e80c50b81 0x4dc00880e30756)) (q (w 0x8740fa824f01de 0xaac0528431015a 0xbda008c01d025a 0x1cf2052c0c501da) (w 0x199c33b85c50452 0x1f9c1f28992815b 0x29430d87230c52 0x5041dc819d015a)))) (q (q (q (w 0x4c2052c00d03ea 0x4408c80a5031e 0x1f412881ab003a 0x4d4082800100b2) (w 0x21c09180a70146 0x460a780570216 0x53c00081ab0cd5 0x4f433640018022)) (q (w 0x1a345368a6e8023 0x10b41ab407d8d2e 0xa243da82ba810f 0x3143de807d0072) (w 0x4d40b783268073 0x15c00081550216 0x7401c81d88003 0x1f9c3e985f48073))) (q (q (w 0x1f630d87230c52 0x296035802d1531 0x62410e80a101b9 0x6ac08b811f026e) (w 0x3fc07e80590092 0x49403582ab00a2 0x15c0b28001019e 0x5a42198358814f)) (q (w 0x19c05880a901a2 0x1e4c29a40a98206 0x5b401f8a9505f2 0x50c036855702f6) (w 0x874050801d014e 0x47c09b81891392 0x3f402481ab022e 0x494516805101fe))))))) (q (q (q (q (q (q (w 0xaac01280e900d6 0x15c00081650152 0x6d4026800c807f 0x6ac0fa8107028a) (w 0x10bc55883b9035a 0xfc024c4730862 0xfe02b80010152 0x442036c125021d)) (q (w 0x214c4f0409d813a 0x5bc43b80c702da 0x29140d4815506de 0x286000805702ca) (w 0x274050803900f9 0x9403680a90556 0x9602b803f02aa 0x405280490151))) (q (q (w 0x2a62000c02500ae 0x4bc00081110052 0x3ac05c4001804a 0x62a012c07f0242) (w 0x18402e807500f2 0x65403a80250002 0x1c2000c0010276 0xdcc126402582d6)) (q (w 0xb82014c35b06de 0x4aa01cc04d017e 0xb043fc403f88e6 0xdbc06080970f5e) (w 0x430f80210c42 0x15ac22e806b0c36 0x189c39183e10a72 0x4263806b0c36)))) (q (q (q (w 0x79c02889c08043 0x2024c7f30182 0x25a02bc06b0d92 0x1a34036c36f032e) (w 0x41db83b10bca 0x52c30040758d2a 0x15c03a859909f6 0x8400e80c500d6)) (q (w 0x8402d800080af 0x211c13e405b80ae 0x2abc18180930656 0xe14306847f01da) (w 0x249c27b853107c2 0x1d4c54a4079818a 0x1fdc106820704f6 0x144250898880fb))) (q (q (w 0x91c13a89c10526 0x1fe22e85d30c56 0x1fc144875507c1 0x1e402c805f041a) (w 0x31402b805b0066 0x860008021003a 0x3040f380510441 0x11b400040338fe6)) (q (w 0xaac0e3877280af 0x1ac333871d0dca 0x1dcc2a0405b803a 0x1e600e862f0cda) (w 0x87402d817b00da 0x19cc05d8033070a 0x185c035800100ae 0xce01081e9003a))))) (q (q (q (q (w 0xdcc13a800900f1 0x217c02b867308ba 0x840f486170066 0x202416a40098002) (w 0x1e0c000402181e6 0xf3404883fe8067 0x15e1ed83ad0126 0x1e741c288db0c15)) (q (w 0x11b400e892709f2 0x1a4a02dc0330002 0x1b6000846d05fa 0x1ac400e8a61047d) (w 0x11b43228405004a 0x16c02c80330002 0x812012c00900da 0xce34b86c50512))) (q (q (w 0x11dc10282890919 0x249c27c879d0066 0x24000801d018a 0x1ad412c86c48067) (w 0xe9434a405b8d2e 0x24ca036c6370d1a 0xd541ab832b0606 0x17c02c809f0052)) (q (w 0x86c14488048053 0x16c03683850052 0x2abc3004029818a 0x4542dd405b870a) (w 0xcac02d807d02ce 0x31401480c30062 0x17c1068207003a 0x94000803300b2)))) (q (q (q (w 0x90c49640298012 0xebc1c280568067 0x13dc2b284f90f3a 0x151c27d875d125a) (w 0x2406283bd0066 0x1d7427c85910f3a 0xce00e892709f6 0x15e36289e30be5)) (q (w 0x15c1c288db0029 0x1d74019836f0732 0x13e427d879d0db2 0x3140bc8009124e) (w 0x560148025003a 0x90c35a87bd0aa5 0xdcc04380628067 0xcc1d285cc80af))) (q (q (w 0x16e2019c5d30b7e 0xcc2fc836f0732 0x15c2e9897b070a 0x31400a805900be) (w 0x40148179003a 0x200ac0250012 0xa600a8025898e 0x184431083a50c4d)) (q (w 0x5430f80090c52 0x115415e87ce8067 0x189c30d872306ea 0x1ecc2ec85f50042) (w 0xcc1b787e70c4e 0x2431480290c3e 0xf3c0004015802a 0xe9433a4029802a)))))) (q (q (q (q (q (w 0x7433b862f0cda 0x16bc0d0885e8067 0x275407683850bc2 0x20ac33a85fd07aa) (w 0x7433b80010066 0x5430b802903d2 0x1b434b40098012 0x240407a8148802b)) (q (w 0x9243378849025e 0xa60978901042a 0x2019ca990011 0x2202dc009029a) (w 0x16042e8400f801e 0x1d9c01581330756 0x17bc02083d50282 0x1b0c1c286c101ce))) (q (q (w 0x3c00c80c508da 0x4bc000805b005a 0x2852007c009011a 0x3c004803301ae) (w 0x44c0058080805b 0x40cc8871003e 0x2dc122812f081a 0xa4045836f0062)) (q (w 0x4bc007802d0132 0x3e012800b8012 0xcc50a80070cd5 0x2382003c00b0012) (w 0x11b4312804f01b2 0x1c010812f0c42 0x3c00080090016 0x6431387e70e82)))) (q (q (q (w 0x234005800700d6 0x5fc09140078012 0x11b403286b08013 0x3e23680fa8017) (w 0x2cc06582610bdd 0x7440f8a8706b6 0x1c091811b02fe 0xcac1c340198d62)) (q (w 0xc3440f835906b6 0x3a407d86f900f6 0x11b403486b10032 0x400580070002) (w 0x1c08d80088017 0x1ab41b9870c8013 0xc24000845d0f8a 0xa1a00cc00700f6))) (q (q (w 0x18dc34688b300ea 0xbc1a3401f8016 0x25c04780e10382 0x32404481590092) (w 0x2ec000899f0762 0x88a010c00b000e 0xaac123845104c6 0x117446e84c9001a)) (q (w 0x1441f68222804b 0x15bc4c4853b0556 0xf541f783fd0736 0x5e405d8021004a) (w 0x860058001003e 0x9c3f980e101c5 0x89404180af01e2 0xd6c1b68347072a))))) (q (q (q (q (w 0x56402c80970b9a 0x406480b50112 0x9600580070176 0x1394012899f05f5) (w 0xf8429885370ec6 0x7c010866d0d66 0x86005801d1236 0x10641e6833707fd)) (q (w 0x14c429c85590ad6 0x18341c282bd0446 0x90c04481590d76 0xebc4cf83b1075a) (w 0x964b7801d002a 0xff42b283731251 0xaf43268286804f 0x15bc29d80270446))) (q (q (w 0x25bc01283fd01ee 0x181a012c01d002a 0x1acc35a87bd0542 0x8400a80250cda) (w 0x74000800b000e 0xec0b940218012 0x2a1c09480cb0046 0x2c003802100f6)) (q (w 0x193c06d87288043 0x6240c6818b100e 0x174021818302fe 0x268a012c00700c2) (w 0x7c00c85310ab2 0xc341ac832b01d2 0x2c012801d00f6 0x1aca00cc0070042)))) (q (q (q (w 0x4412683ff0636 0x15842ac853b0aca 0x643de80150832 0x1f141ad8373003a) (w 0x84012807b01d2 0x2e003800b0002 0x4609782690251 0x40406f861301c9)) (q (w 0x2e003800b0022 0x2a6a008c15f121d 0xe7c1a340158192 0x28c19384a501a6) (w 0x17ca00cc0450156 0xd6c2d984bd021a 0x21ac069845503f6 0xaac02681d9001a))) (q (q (w 0x11b4034801900e6 0x74000899f078a 0x1ac3de83f10136 0x24003800b002a) (w 0x21ac01c8368801b 0x10dc0be83210706 0x11e441a809b0022 0xd6422384490682)) (q (w 0x48c03d8a870046 0x2c003800d000a 0x11b40128570801b 0x34030805d0002) (w 0x267c06a4015800e 0xe140844019803a 0x6409f866d0bd6 0x1ac3de801d05a2)))))))) (q (q (q (q (q (w 0x34074801503ba 0x145a006c00b000e 0x4402380c91416 0x49c094801b0272) (w 0x34097800b000e 0x1742ee80428023 0x267c015401580c2 0x4bc00a87ff0166)) (q (w 0x1ac3de80e9011a 0x1c005800d0022 0x282c0378056802b 0x543818043068a) (w 0x44030805d025e 0x2c006806b000e 0x360b0890e8017 0x113401f846111a9))) (q (q (w 0x4609a80770256 0x2c1b780970001 0x2acc41f8694802b 0x6612f85e50d2e) (w 0x4447384270399 0x4609a80770256 0x734244842d06c9 0x232c2eb401f86de)) (q (w 0x14340d280530be6 0x2ad4277819b0af2 0xc0c107857b0026 0x47421b814700b2) (w 0x14543b185b704a2 0x14c407c82cf088a 0x6440d781b7090a 0x87404781c3152a)))) (q (q (q (w 0x440e58055003e 0x1a41b780150032 0x34000801d08da 0x3600480070016) (w 0x17bc1c283b703e5 0x10dc21c846d0d82 0x11e41ac836f0892 0x20d454380b30046)) (q (w 0x1c000812300f6 0x7400680050016 0x32c004400584be 0x1404a815d024e) (w 0xa002c00b000e 0x21442989e106de 0x58c00080090096 0x1c4148a2b0036))) (q (q (w 0x25400440038016 0x20a4515801b0006 0x243a001c00b000e 0x1c0018005025e) (w 0x3623680168013 0xc9445d84470909 0xdbc39289e1063a 0x1dc0bf8089001a)) (q (w 0x2c00081391206 0x4bc09381290036 0x240038003000a 0x63416780668007) (w 0x1740c0818b02fe 0x16003800300c2 0x902004c16100e1 0x7429a83b70462))))) (q (q (q (w 0x1b0433985ef152a 0xd4113846d0d26 0x3c004c07b0012 0x2c0018001007a) (w 0xd12006c06b000e 0x17400580010012 0x34003800300c2 0x1c40f80048013)) (q (w 0x2c004836f001a 0x1b0c1158672800b 0x7423686c10bde 0x28a2004c00d0002) (w 0x14006816310a6 0x1600480070016 0x5fc23680370ae1 0x184002815d0e06))) (w 0x1c005800300ba 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h57 h59 h61 h78 h95 h97 h103 h109 h115 h117 h123 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u115 Z3049 115) 123) 127)
  have u107 := (R u127 (R u123 (R u115 Z3061 115) 123) 127)
  have u91 := (R u127 (R u123 (R u115 Z3062 115) 123) 127)
  have good : Claims4 f s2521677 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1130,(R (R Z2460 u47 47) u64 64),(R Z3946 u78 78)⟩,⟨Z347,Z1395,Z2901,Z4058⟩,⟨Z639,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3488,Z639⟩,⟨(R u82 (R u65 Z864 65) 82),Z2057,Z3816,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1187,(R u98 (R u82 Z2583 82) 98),Z3972⟩,⟨(R u65 Z437 65),(R Z1494 u95 95),Z3010,Z4101⟩,⟨Z752,(R u98 Z1837 98),Z3579,Z752⟩,⟨Z934,Z2174,Z3860,Z934⟩⟩,⟨⟨(R u1 Z212 1),Z1224,(R Z2699 u124 124),Z3999⟩,⟨Z529,Z1528,Z3223,(R Z4163 u124 124)⟩,⟨Z786,(R u98 Z1932 98),Z3633,Z786⟩,⟨(R u82 Z1008 82),Z2267,Z3899,(R u82 Z1008 82)⟩⟩,⟨⟨Z314,(R u82 Z1316 82),(R u117 Z2783 117),(R Z4032 u124 124)⟩,⟨Z614,(R (R Z1654 u95 95) u128 128),Z3339,Z614⟩,⟨Z812,Z2029,Z3741,Z812⟩,⟨Z1070,(R u45 Z2337 45),(R Z3923 u91 91),Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u55 Z1142 55),(R (R Z2482 u111 111) u128 128),(R Z3954 u78 78)⟩,⟨Z387,Z1401,(R (R Z2909 u119 119) u128 128),Z4065⟩,⟨(R (R Z669 u78 78) u109 109),(R u103 Z1779 103),Z3496,(R (R Z669 u78 78) u109 109)⟩,⟨(R u82 Z901 82),Z2117,Z3823,(R u82 Z901 82)⟩⟩,⟨⟨Z172,Z1202,(R u115 Z2623 115),Z3980⟩,⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),Z3087,(R Z4120 u107 107)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1841 98),Z3594,(R (R Z774 u95 95) u111 111)⟩,⟨(R u115 Z950 115),(R (R Z2196 u47 47) u59 59),Z3868,(R u115 Z950 115)⟩⟩,⟨⟨(R u65 Z231 65),Z1228,(R u117 Z2745 117),(R Z4013 u124 124)⟩,⟨Z539,Z1539,(R (R Z3227 u125 125) u128 128),Z539⟩,⟨Z790,(R u98 Z1943 98),Z3651,Z790⟩,⟨(R u82 Z1012 82),(R (R Z2274 u107 107) u124 124),Z3903,(R u82 Z1012 82)⟩⟩,⟨⟨Z331,(R u82 Z1325 82),Z2794,(R Z4036 u91 91)⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),Z3417,Z618⟩,⟨Z822,(R u103 Z2041 103),Z3760,Z822⟩,⟨(R u18 Z1088 18),Z2345,(R Z3929 u107 107),(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1158,(R Z2487 u128 128),Z3961⟩,⟨Z403,Z1432,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4072⟩,⟨Z690,(R u34 Z1801 34),Z3524,Z690⟩,⟨(R u82 Z907 82),(R u34 Z2132 34),Z3835,(R u82 Z907 82)⟩⟩,⟨⟨Z187,Z1213,(R u123 (R u115 Z2635 115) 123),(R Z3984 u91 91)⟩,⟨(R (R Z510 u66 66) u78 78),Z1503,(R (R Z3096 u59 59) u64 64),Z4137⟩,⟨Z778,(R u117 (R u103 Z1894 103) 117),Z3614,Z778⟩,⟨(R u18 Z972 18),Z2229,Z3876,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1235,(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z4017 u91 91)⟩,⟨Z565,Z1606,Z3321,Z565⟩,⟨Z794,(R (R (R u103 Z2005 103) u111 111) u119 119),Z3718,Z794⟩,⟨(R Z1046 u53 53),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3914,(R Z1046 u53 53)⟩⟩,⟨⟨(R u103 Z336 103),(R u82 Z1334 82),Z2859,(R Z4043 u91 91)⟩,⟨Z626,(R u34 Z1719 34),Z3452,Z626⟩,⟨(R Z827 u78 78),(R u103 Z2046 103),Z3765,(R Z827 u78 78)⟩,⟨(R u82 Z1108 82),(R (R Z2378 u78 78) u109 109),(R Z3938 u124 124),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1180 u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),Z3965⟩,⟨(R u1 Z415 1),(R (R Z1469 u31 31) u61 61),Z2965,(R Z4081 u107 107)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1813 34),Z3572,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z914 82),(R u98 Z2158 98),Z3849,(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1217,Z2647,Z3988⟩,⟨Z522,Z1509,(R (R Z3199 u61 61) u64 64),Z4146⟩,⟨Z782,(R u34 Z1916 34),Z3618,Z782⟩,⟨(R u82 Z998 82),Z2235,Z3895,(R u82 Z998 82)⟩⟩,⟨⟨Z300,(R (R Z1285 u91 91) u121 121),Z2773,(R Z4023 u107 107)⟩,⟨Z588,(R (R Z1630 u31 31) u64 64),Z3331,Z588⟩,⟨Z808,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3733,Z808⟩,⟨Z1063,(R u45 Z2331 45),Z3919,Z1063⟩⟩,⟨⟨Z343,(R (R Z1364 u31 31) u59 59),(R u55 Z2865 55),Z4050⟩,⟨(R u45 Z631 45),(R u98 Z1737 98),Z3462,(R u45 Z631 45)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2053,Z3774,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1115 82),(R (R Z2456 u47 47) u64 64),(R Z3942 u78 78),(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u55 Z1133 55),(R Z2461 u64 64),(R Z3947 u78 78)⟩,⟨Z378,Z1398,Z2904,Z4061⟩,⟨Z656,Z1746,Z3491,Z656⟩,⟨(R u82 (R u65 Z866 65) 82),Z2063,Z3817,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1190,(R u98 (R u82 Z2586 82) 98),Z3974⟩,⟨(R u65 Z440 65),(R (R Z1495 u95 95) u125 125),(R (R Z3012 u121 121) u124 124),(R Z4115 u107 107)⟩,⟨Z755,(R u98 Z1838 98),Z3589,Z755⟩,⟨(R Z940 u51 51),(R (R Z2191 u47 47) u59 59),Z3861,(R Z940 u51 51)⟩⟩,⟨⟨(R u1 Z213 1),Z1225,(R u117 Z2732 117),Z4000⟩,⟨Z530,Z1530,(R (R Z3224 u125 125) u128 128),Z4164⟩,⟨Z787,(R u98 Z1936 98),Z3639,Z787⟩,⟨(R u82 Z1009 82),(R (R Z2270 u107 107) u124 124),Z3900,(R u82 Z1009 82)⟩⟩,⟨⟨Z317,(R u82 Z1319 82),(R u117 Z2787 117),Z4033⟩,⟨Z615,(R (R Z1655 u95 95) u128 128),Z3341,Z615⟩,⟨Z813,Z2031,Z3756,Z813⟩,⟨(R u18 Z1077 18),(R u45 Z2338 45),Z3924,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u55 Z1145 55),(R (R Z2484 u111 111) u128 128),(R Z3957 u78 78)⟩,⟨Z399,Z1403,(R (R Z2910 u119 119) u128 128),(R Z4068 u107 107)⟩,⟨Z674,(R u115 Z1782 115),Z3505,Z674⟩,⟨(R u82 Z902 82),(R u34 Z2119 34),Z3824,(R u82 Z902 82)⟩⟩,⟨⟨Z175,Z1210,(R u115 Z2624 115),Z3981⟩,⟨(R u65 Z452 65),Z1500,(R (R Z3092 u59 59) u64 64),(R (R Z4122 u107 107) u124 124)⟩,⟨(R (R Z775 u95 95) u111 111),Z1852,Z3595,(R (R Z775 u95 95) u111 111)⟩,⟨(R u115 Z962 115),Z2223,Z3873,(R u115 Z962 115)⟩⟩,⟨⟨(R u65 Z232 65),Z1229,(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z4014 u124 124)⟩,⟨Z543,Z1541,Z3317,Z543⟩,⟨Z791,(R u98 Z1944 98),Z3661,Z791⟩,⟨Z1023,(R u45 Z2283 45),(R Z3907 u107 107),Z1023⟩⟩,⟨⟨Z332,(R u82 Z1329 82),Z2805,(R (R Z4039 u91 91) u107 107)⟩,⟨Z621,(R u34 (R u1 Z1666 1) 34),Z3437,Z621⟩,⟨Z823,(R u103 Z2042 103),Z3762,Z823⟩,⟨(R u18 Z1089 18),Z2367,Z3931,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1161,Z2488,Z3962⟩,⟨Z404,Z1437,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4075⟩,⟨Z694,(R u34 Z1802 34),Z3525,Z694⟩,⟨(R u82 Z909 82),(R u34 Z2135 34),Z3837,(R u82 Z909 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1214,(R u115 Z2636 115),Z3985⟩,⟨Z512,Z1504,Z3177,(R Z4139 u124 124)⟩,⟨Z779,(R u34 Z1906 34),Z3615,Z779⟩,⟨(R u18 Z981 18),Z2230,Z3878,(R u18 Z981 18)⟩⟩,⟨⟨Z262,(R u57 Z1248 57),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4018⟩,⟨Z575,Z1617,Z3325,Z575⟩,⟨Z795,(R (R u103 Z2007 103) u119 119),Z3719,Z795⟩,⟨Z1051,(R (R (R u45 Z2302 45) u47 47) u61 61),(R Z3916 u124 124),Z1051⟩⟩,⟨⟨Z340,Z1343,(R u55 Z2860 55),(R Z4046 u91 91)⟩,⟨(R u45 Z627 45),(R u34 (R Z1729 u2 2) 34),Z3456,(R u45 Z627 45)⟩,⟨(R Z829 u78 78),(R u103 Z2047 103),Z3767,(R Z829 u78 78)⟩,⟨(R u82 Z1109 82),(R (R Z2379 u78 78) u109 109),Z3939,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2560 18) 34),Z3966⟩,⟨(R u1 Z417 1),(R (R Z1470 u31 31) u61 61),(R u57 Z2966 57),Z4085⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1826 98),Z3574,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2160 98),Z3854,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1218,(R Z2670 u51 51),Z3991⟩,⟨Z524,Z1510,(R (R Z3200 u61 61) u64 64),(R Z4149 u124 124)⟩,⟨Z783,(R u34 Z1917 34),Z3619,Z783⟩,⟨(R u82 Z999 82),Z2240,(R Z3896 u78 78),(R u82 Z999 82)⟩⟩,⟨⟨Z302,Z1288,(R Z2776 u53 53),Z4025⟩,⟨Z590,(R (R Z1631 u31 31) u64 64),Z3333,Z590⟩,⟨Z809,Z2011,Z3735,Z809⟩,⟨(R u117 Z1064 117),(R u45 Z2332 45),Z3920,(R u117 Z1064 117)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z1366 u31 31) u59 59),(R u55 Z2866 55),Z4051⟩,⟨Z632,(R u98 Z1739 98),Z3463,Z632⟩,⟨(R u18 (R u1 Z840 1) 18),Z2054,Z3793,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1119 82),(R Z2457 u47 47),(R Z3943 u78 78),(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u55 Z1136 55),Z2476,(R (R Z3950 u78 78) u107 107)⟩,⟨Z379,Z1399,(R (R Z2906 u119 119) u128 128),(R Z4063 u124 124)⟩,⟨Z658,(R (R Z1769 u39 39) u51 51),Z3493,Z658⟩,⟨(R u18 Z890 18),(R u57 (R u45 Z2076 45) 57),Z3820,(R u18 Z890 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1191,(R u98 (R u82 Z2587 82) 98),Z3977⟩,⟨(R u65 Z443 65),(R (R Z1496 u95 95) u125 125),(R (R Z3013 u121 121) u124 124),(R Z4116 u107 107)⟩,⟨(R Z772 u111 111),(R u98 Z1839 98),Z3591,(R Z772 u111 111)⟩,⟨(R Z941 u51 51),(R (R Z2193 u47 47) u59 59),Z3864,(R Z941 u51 51)⟩⟩,⟨⟨(R u65 Z221 65),Z1226,(R u117 Z2733 117),Z4009⟩,⟨Z531,Z1533,(R (R Z3225 u125 125) u128 128),(R Z4167 u124 124)⟩,⟨Z788,(R u98 Z1937 98),Z3642,Z788⟩,⟨(R u82 Z1010 82),(R (R Z2272 u107 107) u124 124),(R Z3901 u91 91),(R u82 Z1010 82)⟩⟩,⟨⟨Z328,(R u82 Z1322 82),(R u117 Z2788 117),(R Z4034 u91 91)⟩,⟨Z616,(R (R Z1656 u95 95) u128 128),Z3395,Z616⟩,⟨Z820,(R u103 Z2039 103),Z3758,Z820⟩,⟨(R u18 Z1081 18),(R u45 Z2339 45),Z3925,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u55 Z1148 55),(R (R Z2485 u111 111) u128 128),(R (R Z3959 u78 78) u124 124)⟩,⟨Z400,Z1404,(R Z2911 u128 128),Z4070⟩,⟨Z675,(R u115 (R u103 Z1791 103) 115),Z3506,Z675⟩,⟨(R u82 Z903 82),(R u34 Z2125 34),Z3830,(R u82 Z903 82)⟩⟩,⟨⟨Z184,Z1211,(R u123 (R u115 Z2628 115) 123),Z3982⟩,⟨(R Z483 u2 2),Z1501,(R (R Z3093 u59 59) u64 64),(R Z4123 u107 107)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1875 u39 39) u53 53),Z3596,(R (R Z776 u95 95) u111 111)⟩,⟨(R Z964 u91 91),Z2224,Z3874,(R Z964 u91 91)⟩⟩,⟨⟨(R u65 Z237 65),Z1231,(R (R (R u117 Z2748 117) u119 119) u125 125),Z4015⟩,⟨(R (R Z562 u91 91) u107 107),(R Z1551 u78 78),Z3318,(R (R Z562 u91 91) u107 107)⟩,⟨Z792,(R u98 Z1948 98),Z3670,Z792⟩,⟨Z1025,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3909,Z1025⟩⟩,⟨⟨Z334,(R u82 Z1331 82),(R u63 (R u55 Z2815 55) 63),(R Z4041 u91 91)⟩,⟨(R u45 Z622 45),(R u34 (R u1 Z1668 1) 34),Z3439,(R u45 Z622 45)⟩,⟨(R Z824 u78 78),(R u103 Z2043 103),Z3763,(R Z824 u78 78)⟩,⟨(R u82 Z1103 82),Z2369,Z3933,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1177 u95 95) u119 119),(R (R Z2511 u51 51) u53 53),Z3963⟩,⟨Z405,(R (R Z1444 u91 91) u124 124),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z4077 u124 124)⟩,⟨Z695,(R u34 Z1810 34),Z3536,Z695⟩,⟨(R u82 Z910 82),(R u98 Z2154 98),Z3840,(R u82 Z910 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1215,(R u123 (R u115 Z2640 115) 123),Z3986⟩,⟨Z518,Z1507,Z3196,Z4140⟩,⟨Z780,(R u34 Z1910 34),Z3616,Z780⟩,⟨(R u18 Z983 18),Z2231,Z3879,(R u18 Z983 18)⟩⟩,⟨⟨Z289,(R u57 Z1251 57),Z2753,Z4019⟩,⟨Z581,(R (R Z1628 u31 31) u64 64),Z3327,Z581⟩,⟨Z796,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3722,Z796⟩,⟨(R u117 Z1053 117),Z2329,Z3917,(R u117 Z1053 117)⟩⟩,⟨⟨(R u103 Z341 103),Z1349,(R u55 Z2862 55),(R (R Z4048 u91 91) u124 124)⟩,⟨(R u45 Z628 45),(R u98 Z1735 98),Z3458,(R u45 Z628 45)⟩,⟨Z830,Z2051,Z3769,Z830⟩,⟨(R u82 Z1113 82),(R (R Z2380 u78 78) u109 109),(R Z3940 u78 78),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1182,(R u34 (R u18 Z2561 18) 34),Z3967⟩,⟨(R u1 Z420 1),(R (R Z1471 u31 31) u61 61),(R u57 Z2968 57),Z4095⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1827 98),Z3575,(R (R Z749 u31 31) u47 47)⟩,⟨Z917,(R u98 Z2161 98),Z3858,Z917⟩⟩,⟨⟨(R u1 Z207 1),Z1222,(R u115 Z2679 115),(R Z3995 u107 107)⟩,⟨Z525,Z1516,(R (R Z3201 u61 61) u64 64),(R Z4150 u124 124)⟩,⟨Z784,(R u34 Z1918 34),Z3620,Z784⟩,⟨(R u82 Z1000 82),Z2242,Z3897,(R u82 Z1000 82)⟩⟩,⟨⟨Z305,(R u18 Z1299 18),(R u117 Z2781 117),Z4027⟩,⟨Z612,Z1646,Z3335,Z612⟩,⟨Z810,Z2025,Z3737,Z810⟩,⟨(R u117 Z1065 117),(R u45 Z2333 45),Z3921,(R u117 Z1065 117)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z1367 u31 31) u59 59),(R u55 Z2869 55),(R Z4054 u107 107)⟩,⟨(R u45 Z633 45),(R u98 Z1740 98),Z3465,(R u45 Z633 45)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2055,Z3799,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1120 82),(R (R Z2458 u47 47) u64 64),(R (R Z3944 u78 78) u91 91),(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u55 Z1139 55),Z2479,(R Z3952 u78 78)⟩,⟨Z386,Z1400,(R (R Z2907 u119 119) u128 128),Z4064⟩,⟨(R (R Z666 u78 78) u109 109),(R u115 (R u103 Z1778 103) 115),Z3495,(R (R Z666 u78 78) u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R (R Z2116 u97 97) u107 107) u109 109) u121 121),Z3821,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z141,Z1192,(R u123 (R u115 Z2622 115) 123),(R Z3979 u124 124)⟩,⟨(R u65 Z446 65),(R (R Z1497 u95 95) u125 125),(R (R Z3015 u121 121) u124 124),(R Z4117 u107 107)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1840 98),Z3593,(R (R Z773 u95 95) u111 111)⟩,⟨Z949,(R (R Z2195 u47 47) u59 59),Z3866,Z949⟩⟩,⟨⟨(R u65 Z225 65),Z1227,(R u117 Z2736 117),Z4010⟩,⟨Z532,Z1535,(R (R Z3226 u125 125) u128 128),Z532⟩,⟨Z789,(R u98 Z1942 98),Z3644,Z789⟩,⟨(R u82 Z1011 82),(R (R Z2273 u107 107) u124 124),Z3902,(R u82 Z1011 82)⟩⟩,⟨⟨(R u103 Z330 103),(R u82 Z1323 82),Z2793,(R Z4035 u91 91)⟩,⟨Z617,(R (R Z1657 u95 95) u128 128),Z3399,Z617⟩,⟨Z821,(R u103 Z2040 103),Z3759,Z821⟩,⟨(R u18 Z1082 18),Z2343,Z3926,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1150 u31 31),(R (R Z2486 u111 111) u128 128),(R Z3960 u78 78)⟩,⟨Z401,Z1413,(R u57 Z2922 57),Z4071⟩,⟨Z678,Z1799,Z3521,Z678⟩,⟨(R u82 Z906 82),(R u34 Z2128 34),Z3833,(R u82 Z906 82)⟩⟩,⟨⟨Z185,Z1212,(R u123 (R u115 Z2634 115) 123),(R Z3983 u91 91)⟩,⟨Z489,Z1502,(R (R Z3094 u59 59) u64 64),Z4134⟩,⟨Z777,(R u117 (R u103 Z1881 103) 117),Z3613,Z777⟩,⟨Z970,Z2228,Z3875,Z970⟩⟩,⟨⟨(R u65 Z238 65),Z1234,(R (R u117 Z2749 117) u119 119),Z4016⟩,⟨(R (R Z564 u91 91) u107 107),(R Z1552 u78 78),Z3319,(R (R Z564 u91 91) u107 107)⟩,⟨Z793,(R u103 Z1988 103),Z3716,Z793⟩,⟨Z1037,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3911,Z1037⟩⟩,⟨⟨(R u103 Z335 103),(R u82 Z1332 82),(R u55 (R (R (R Z2829 u39 39) u51 51) u53 53) 55),(R Z4042 u91 91)⟩,⟨Z624,(R u34 (R u1 Z1669 1) 34),Z3445,Z624⟩,⟨(R Z825 u78 78),(R u103 Z2045 103),Z3764,(R Z825 u78 78)⟩,⟨(R u82 Z1107 82),(R (R Z2377 u78 78) u109 109),Z3936,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1179 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),(R Z3964 u91 91)⟩,⟨(R u1 Z411 1),Z1447,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4078⟩,⟨Z724,(R u34 Z1812 34),Z3540,Z724⟩,⟨(R u82 Z912 82),(R u98 Z2157 98),Z3841,(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1216,(R (R u115 Z2643 115) u119 119),Z3987⟩,⟨Z519,Z1508,(R (R Z3198 u61 61) u64 64),Z4145⟩,⟨Z781,(R u34 Z1912 34),Z3617,Z781⟩,⟨(R u82 Z997 82),Z2233,Z3881,(R u82 Z997 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),Z1267,Z2767,Z4020⟩,⟨Z584,(R (R Z1629 u31 31) u64 64),Z3328,Z584⟩,⟨Z797,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3724,Z797⟩,⟨(R u117 Z1058 117),(R u45 Z2330 45),(R Z3918 u78 78),(R u117 Z1058 117)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z1363 u31 31) u59 59),(R u55 Z2863 55),(R Z4049 u91 91)⟩,⟨Z630,(R u98 Z1736 98),Z3460,Z630⟩,⟨(R u18 (R u1 Z833 1) 18),Z2052,Z3773,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1114 82),Z2435,(R Z3941 u78 78),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1184,(R u98 (R u82 Z2577 82) 98),(R Z3970 u107 107)⟩,⟨(R u65 Z434 65),(R (R Z1473 u31 31) u61 61),Z2991,(R Z4099 u124 124)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1836 98),Z3578,(R (R Z750 u31 31) u47 47)⟩,⟨Z922,Z2166,Z3859,Z922⟩⟩,⟨⟨(R u1 Z211 1),Z1223,(R u115 Z2680 115),(R Z3996 u107 107)⟩,⟨Z528,Z1527,Z3220,Z4152⟩,⟨Z785,(R u34 Z1922 34),Z3632,Z785⟩,⟨(R u82 Z1007 82),Z2262,Z3898,(R u82 Z1007 82)⟩⟩,⟨⟨Z308,(R u18 Z1302 18),(R u117 Z2782 117),Z4030⟩,⟨Z613,(R Z1653 u95 95),Z3337,Z613⟩,⟨Z811,Z2026,Z3739,Z811⟩,⟨(R u117 Z1069 117),(R u45 Z2336 45),Z3922,(R u117 Z1069 117)⟩⟩,⟨⟨(R u103 Z346 103),Z1394,Z2898,Z4056⟩,⟨(R u45 Z634 45),(R u98 Z1742 98),Z3467,(R u45 Z634 45)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2056,Z3800,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1129,(R (R Z2459 u47 47) u64 64),(R Z3945 u78 78),Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
