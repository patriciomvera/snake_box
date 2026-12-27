import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1319549 : Store4 := (node (node (node (node (node (lf 1138823) (lf 16645005524) (lf 1138823) (lf 1138823)) (node (lf 6509830169) (lf 15436562534) (lf 6509830169) (lf 6509830169)) (lf 136351858475160) (lf 122060287918278)) (node (node (lf 10403045515) (lf 2048222) (lf 10403045515) (lf 10403045515)) (node (lf 3825541159) (lf 13826023502) (lf 3825541159) (lf 3825541159)) (lf 106115489988768) (lf 1827023)) (node (node (lf 927837190414786694) (lf 12215091228) (lf 927837190414786694) (lf 927837190414786694)) (lf 97318524477583) (lf 14564270279) (lf 136905372803303)) (node (node (lf 100615582834823) (lf 16644423800) (lf 100615582834823) (lf 100615582834823)) (lf 133053122240658) (lf 62128917192783) (lf 132507057856721))) (node (node (node (lf 1597587) (lf 136905574121688) (lf 1597587) (lf 1597587)) (node (lf 106113677893785) (lf 16644522104) (lf 106113677893785) (lf 106113677893785)) (lf 1126003273486450858) (lf 122059885166742)) (node (node (lf 13624369291) (lf 85771570872336) (lf 13624369291) (lf 13624369291)) (node (lf 15772115115) (lf 1597564) (lf 15772115115) (lf 15772115115)) (lf 1728707) (lf 1859683)) (node (node (lf 7674638256168252833928) (lf 131951865233436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 96768768655502) (lf 14027399305) (lf 136355549880520)) (node (node (lf 819738705199775878) (lf 1597622) (lf 819738705199775878) (lf 819738705199775878)) (lf 101717107957911) (lf 132505178595529) (lf 132506722107568))) (node (node (node (lf 10134610055) (lf 16846315755) (lf 10134610055) (lf 10134610055)) (node (lf 105563922071704) (lf 1572954) (lf 105563922071704) (lf 105563922071704)) (lf 1548349) (lf 1117012018828214424)) (node (node (lf 96216999387271) (lf 12886081552) (lf 96216999387271) (lf 96216999387271)) (node (lf 1450155) (lf 15704342624) (lf 1450155) (lf 1450155)) (lf 1745097) (lf 133056612294850)) (node (node (lf 14161207443) (lf 1597614) (lf 14161207443) (lf 14161207443)) (lf 16174686383) (lf 1053954476615417994) (lf 138004481728683)) (node (node (lf 1269787) (lf 15704965226) (lf 1269787) (lf 1269787)) (lf 101167352135830) (lf 14295916691) (lf 138005018468531))) (node (node (node (lf 109960827576454) (lf 68727262249020) (lf 109960827576454) (lf 109960827576454)) (node (lf 100617059360903) (lf 16107700336) (lf 100617059360903) (lf 100617059360903)) (lf 12953559197) (lf 68725987057755)) (node (node (lf 113811198697607) (lf 12483493912) (lf 113811198697607) (lf 113811198697607)) (node (lf 1941681) (lf 16107143280) (lf 1941681) (lf 1941681)) (lf 15503843527) (lf 127558852821158)) (node (node (lf 116558702747794) (lf 15436464230) (lf 116558702747794) (lf 116558702747794)) (lf 16174817457) (lf 999913480378728646) (lf 68727060930667)) (node (node (lf 17593931055118) (lf 1597626) (lf 17593931055118) (lf 17593931055118)) (lf 106115288719513) (lf 14564368595) (lf 1126033512673722546)))) (node (node (node (node (lf 1204359) (lf 66528238960696) (lf 1204359) (lf 1204359)) (node (lf 6509830161) (lf 15704997994) (lf 6509830161) (lf 6509830161)) (lf 138001394393243) (lf 122060287918230)) (node (node (lf 11476787339) (lf 3178789) (lf 11476787339) (lf 11476787339)) (node (lf 163830118498314) (lf 1597530) (lf 163830118498314) (lf 163830118498314)) (lf 106115221553312) (lf 53332488683552)) (node (node (lf 88520417992845) (lf 12483526684) (lf 88520417992845) (lf 88520417992845)) (lf 792729753094504590) (lf 15638012103) (lf 136905372803273)) (node (node (lf 12282175639) (lf 1425532) (lf 12282175639) (lf 12282175639)) (lf 133053390676114) (lf 53331750412305) (lf 132506990739664))) (node (node (node (lf 106662426919046) (lf 136905574121656) (lf 106662426919046) (lf 106662426919046)) (node (lf 106113677893777) (lf 1523836) (lf 106113677893777) (lf 106113677893777)) (lf 1126003273486450842) (lf 1777753)) (node (node (lf 1171471) (lf 11678122000) (lf 1171471) (lf 1171471)) (node (lf 102816082649227) (lf 13825212494) (lf 102816082649227) (lf 102816082649227)) (lf 1859779) (lf 63229100089443)) (node (node (lf 12013707411) (lf 1491118) (lf 12013707411) (lf 12013707411)) (lf 96218677297294) (lf 15638143177) (lf 1925227)) (node (node (lf 101715631349911) (lf 13825917006) (lf 101715631349911) (lf 101715631349911)) (lf 101717107859607) (lf 132505178595473) (lf 63779392733234))) (node (node (node (lf 11208351879) (lf 16846315707) (lf 11208351879) (lf 11208351879)) (node (lf 352291) (lf 1572960) (lf 352291) (lf 352291)) (lf 12953559227) (lf 50583642456090)) (node (node (lf 113809185431687) (lf 9664462864) (lf 113809185431687) (lf 113809185431687)) (node (lf 1548459) (lf 16107044960) (lf 1548459) (lf 1548459)) (lf 1745101) (lf 57181517660198)) (node (node (lf 12013756563) (lf 1425498) (lf 12013756563) (lf 12013756563)) (lf 106114751783057) (lf 1695823) (lf 1126029664987136170)) (node (node (lf 6107144219) (lf 16107618416) (lf 6107144219) (lf 6107144219)) (lf 101167352037526) (lf 133604958691475) (lf 1126034063570518194))) (node (node (node (lf 109961364447366) (lf 68727262117948) (lf 109961364447366) (lf 109961364447366)) (node (lf 127005875364007) (lf 16241918066) (lf 127005875364007) (lf 127005875364007)) (lf 106115288670369) (lf 53332555816989)) (node (node (lf 783705509597364358) (lf 12886147096) (lf 783705509597364358) (lf 783705509597364358)) (lf 1548429) (lf 13893165191) (lf 127008761233574)) (node (node (lf 1237015) (lf 15704899690) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 999913480378695822) (lf 16175177963)) (node (node (lf 1318945) (lf 13825949774) (lf 1318945) (lf 1318945)) (lf 136902151184567) (lf 16443416787) (lf 2007157)))) (node (node (node (node (lf 1597575) (lf 66528238829624) (lf 1597575) (lf 1597575)) (node (lf 53328528777241) (lf 16107651184) (lf 53328528777241) (lf 53328528777241)) (lf 138001260109979) (lf 118761350283414)) (node (node (lf 13624270987) (lf 3162411) (lf 13624270987) (lf 13624270987)) (node (lf 12550791339) (lf 1597536) (lf 12550791339) (lf 12550791339)) (lf 1630403) (lf 53332488618016)) (node (node (lf 114908697059465) (lf 12886179868) (lf 114908697059465) (lf 114908697059465)) (lf 96768768688294) (lf 13490512009) (lf 131957033582792)) (node (node (lf 12282159251) (lf 1523894) (lf 12282159251) (lf 12282159251)) (lf 4094107701) (lf 62127843434513) (lf 132506990739632))) (node (node (node (lf 9597689991) (lf 136905573990584) (lf 9597689991) (lf 9597689991)) (node (lf 106113677861009) (lf 1597632) (lf 106113677861009) (lf 106113677861009)) (lf 1126003273486385306) (lf 66526963769369)) (node (node (lf 5301739535) (lf 12214992912) (lf 5301739535) (lf 5301739535)) (node (lf 129205167055019) (lf 786522) (lf 129205167055019) (lf 129205167055019)) (lf 1646787) (lf 128658297348290)) (node (node (lf 10403111059) (lf 1523886) (lf 10403111059) (lf 10403111059)) (lf 12953460911) (lf 1663051) (lf 59380809351242)) (node (node (lf 119309428072601) (lf 1491034) (lf 119309428072601) (lf 119309428072601)) (lf 100617327796375) (lf 941365585509941392) (lf 138005152948403))) (node (node (node (lf 13355835527) (lf 16846250171) (lf 13355835527) (lf 13355835527)) (node (lf 1315106070263562274) (lf 15436611686) (lf 1315106070263562274) (lf 1315106070263562274)) (lf 106115557187741) (lf 50583642390554)) (node (node (lf 113811198713999) (lf 85772107743256) (lf 113811198713999) (lf 113811198713999)) (node (lf 1941675) (lf 133057014022256) (lf 1941675) (lf 1941675)) (lf 116561924391106) (lf 56631426072614)) (node (node (lf 14161240211) (lf 1425504) (lf 14161240211) (lf 14161240211)) (lf 132504104607919) (lf 43985767317518) (lf 1126029664986939562)) (node (node (lf 102814874558611) (lf 1491068) (lf 102814874558611) (lf 102814874558611)) (lf 100617260679318) (lf 16309182611) (lf 1126034063570387122))) (node (node (node (lf 5033517067) (lf 68726725247036) (lf 5033517067) (lf 5033517067)) (node (lf 126455515504774) (lf 16644571256) (lf 126455515504774) (lf 126455515504774)) (lf 106115490054320) (lf 68725718605853)) (node (node (lf 927820697673220230) (lf 131951596797976) (lf 927820697673220230) (lf 927820697673220230)) (lf 1941693) (lf 8486430125394151096454) (lf 1908841)) (node (node (lf 100615582834835) (lf 16107552880) (lf 100615582834835) (lf 100615582834835)) (lf 102816619585683) (lf 999912930287337614) (lf 16175177933)) (node (node (lf 2214830105) (lf 1523802) (lf 2214830105) (lf 2214830105)) (lf 136901614297241) (lf 16443449557) (lf 68727597867123)))) (node (node (node (node (lf 1204363) (lf 66527433523256) (lf 1204363) (lf 1204363)) (node (lf 53328528744465) (lf 16241868914) (lf 53328528744465) (lf 53328528744465)) (lf 846779546229620890) (lf 122060287819926)) (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 11745452171) (lf 16107724912) (lf 11745452171) (lf 11745452171)) (lf 1663171) (lf 53332220182560)) (node (node (lf 114909770817679) (lf 13087506460) (lf 114909770817679) (lf 114909770817679)) (lf 96768768688270) (lf 15638077641) (lf 136355080093896)) (node (node (lf 12282159239) (lf 1573046) (lf 12282159239) (lf 12282159239)) (lf 101717107957927) (lf 62128917192721) (lf 132506990543024))) (node (node (node (lf 13355786375) (lf 136904768684216) (lf 13355786375) (lf 13355786375)) (node (lf 88521156264080) (lf 13825998926) (lf 88521156264080) (lf 88521156264080)) (lf 1126002723126591642) (lf 16711884953)) (node (node (lf 96216999387275) (lf 12483428368) (lf 96216999387275) (lf 96216999387275)) (node (lf 129204361715851) (lf 16107044954) (lf 129204361715851) (lf 129204361715851)) (lf 1679561) (lf 133056343859394)) (node (node (lf 12013723795) (lf 1573038) (lf 12013723795) (lf 12013723795)) (lf 11879702673) (lf 58829979639883) (lf 59380809351210)) (node (node (lf 7969822186296669536392) (lf 1491040) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101167352135846) (lf 1728595) (lf 138005018599603))) (node (node (node (lf 11208417415) (lf 68727262249052) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 15705047146) (lf 1368103) (lf 1368103)) (lf 12685107357) (lf 50033282596890)) (node (node (lf 113811198697611) (lf 11678187544) (lf 113811198697611) (lf 113811198697611)) (node (lf 1548465) (lf 136355548954736) (lf 1548465) (lf 1548465)) (lf 1630279) (lf 128108608413863)) (node (node (lf 14161436819) (lf 1425509) (lf 14161436819) (lf 14161436819)) (lf 12953460881) (lf 114912858267791) (lf 1126029114627145898)) (node (node (lf 102814874558603) (lf 1573050) (lf 102814874558603) (lf 102814874558603)) (lf 1515577) (lf 1089987672217763986) (lf 1099011914909499570))) (node (node (node (lf 9597722763) (lf 2056415) (lf 9597722763) (lf 9597722763)) (node (lf 126456052375686) (lf 1572988) (lf 126456052375686) (lf 126456052375686)) (lf 106115490054304) (lf 68725987057693)) (node (node (lf 927837190414786698) (lf 11678220316) (lf 927837190414786698) (lf 927837190414786698)) (lf 1062952877965000844) (lf 14027399367) (lf 66528037642343)) (node (node (lf 10268893331) (lf 16241770610) (lf 10268893331) (lf 10268893331)) (lf 133603213631667) (lf 1712209) (lf 131957302051020)) (node (node (lf 6509830173) (lf 1523808) (lf 6509830173) (lf 6509830173)) (lf 136902151184537) (lf 14564253847) (lf 16443654356)))))
set_option maxRecDepth 65536 in
private def p1319549 : Prog := (q (q (q (q (q (q (q (q (w 0xadc159818d0479 0x3bc04b81b2847b 0xaee05680ca856f 0xaf6030809901e5) (w 0x69a15fc15f034d 0x71a160c167010e 0x7520dbc143036e 0x2a161c0c7004a)) (q (w 0xa3400542a98552 0xb1e152800a858b 0x48a164c2790015 0xb3608f82cb816e) (w 0x2a167c09b0189 0x29c06342d184d2 0xb4e0668120814f 0x2c16ac0210195))) (q (q (w 0x434084805301ce 0x4a40c442d7814a 0x2b40ea42d9824a 0x35408e42db842a) (w 0xb7e04d80ca85bb 0xb86092812b0375 0x87c05582d50219 0x946128800a85ab)) (q (w 0x31a16cc2d90015 0x71a171c0370156 0x51e0f381e5028e 0x75a172c1d9042d) (w 0x31a173c0270052 0x81a174c0b3016e 0x6fc10142eb837a 0xbbe0e381e285db)))) (q (q (q (w 0x43a104c1ff0411 0x7ec10d42f181be 0xbd60b381a685e7 0x3e00781450035) (w 0x65200dc089023d 0x78a0a2c14f00e6 0x81a0f1c1e90172 0xbde0df8207831a)) (q (w 0x62217cc2130441 0x55217dc1a10272 0x68a17ec02d02c6 0x6640d142ff8336) (w 0x58e0b181a68603 0x8820d3c19f0345 0x5c04e43038422 0x3ca182c0ef01e2))) (q (q (w 0x714107430781f6 0x94e0cc8252841f 0x692184c02d02a9 0x44408e430b8332) (w 0xc3e09c8180861b 0x6ba188c0fb0419 0x12c02c41af8256 0x16609481768097)) (q (w 0x542092c1250279 0x24c0514127824e 0x25611180948147 0x6b2094c2270449) (w 0x4ac005413d8256 0x5de153800a82a3 0x7a20d6c2470015 0x88e17780b9038e))))) (q (q (q (q (w 0x7e20cbc14f032d 0x49a0fcc1f302f6 0x49e0ad8159004a 0x7d20a2c19d0289) (w 0x3e411b415982de 0x89e009800a844b 0x364123c1130241 0xc4e0fd820c85df)) (q (w 0x92c08a80f90035 0x62200dc24f049a 0x540c44315826e 0x6040288058862f) (w 0x6a40f54319830e 0x12e025806e8353 0x1be0dd81430371 0x43218dc2150441))) (q (q (w 0x552054c1130152 0x67c0d24155829e 0xc7e0b081a4863b 0x4d2190c0fb0239) (w 0x4a405141c38386 0x37407a4095812a 0x4a606f810a8147 0x86a191c1130239)) (q (w 0x5cc09a432583fa 0x5ce07d811e826b 0x844093814303c5 0x1620b4c169025e) (w 0x14418741e382f2 0x4e609c81a1030e 0x652108c2f50455 0x69c11f41958336)))) (q (q (q (w 0xca60cf821a864f 0x842195c0fb0495 0xc9c108c07b0116 0x35c115432780f6) (w 0x6c11b82c1065b 0x6e090825d0316 0x8fc0cf807f0345 0x6e0c5801b0583)) (q (w 0x6a160c1190581 0x98c12e82c1064e 0x92a00dc18b04aa 0xb060408225844a) (w 0x8ac193c1670349 0xcc603d81a2865f 0xcb2199c255059a 0xcb603d81a502ce))) (q (q (w 0x63411b808d065d 0xcb408e432f84c2 0x444189821a865b 0x974199832f065a) (w 0x95400d82cd00f6 0x954131825304c6 0xb0616081a28037 0xb02189c1130499)) (q (w 0x21c0d242c184a6 0x35c11b822b02ce 0x3e4125408781fe 0x9840c6822481ff) (w 0x4841298086844b 0x97416082250626 0x95400d8331010f 0x84411f422584c6)))))) (q (q (q (q (q (w 0x21c12e8225033e 0x21e13182550036 0x21c0c6832b04c1 0x95400d80ff046e) (w 0x5c028800a8037 0x21e055810c80a3 0x9b2108c18d05e9 0x2f40f342258332)) (q (w 0x8fe06880c68457 0x94e06480b10195 0x14e08680530211 0xce09d803302b5) (w 0x1460c08051030d 0x61a09dc0d1028d 0x13c005415b83c6 0x60c0a081248303))) (q (q (w 0x70404f41418312 0x70604d80f28313 0xc8a09bc1370369 0x50c0c341e381b2) (w 0x540dd41438296 0x15c0c142c18026 0xcae0c8818285eb 0xaca0f5c1ab03d5)) (q (w 0x312157c2af0602 0x8411343018166 0x294113c0c7018a 0x87c0c1426984d2) (w 0x294134805300aa 0x84c17a80e084d3 0x9a40868107043e 0x294090806b00da)))) (q (q (q (w 0x99407f80f90226 0x53c0ca406b81f2 0x1ae066806a80db 0x434083821301c1) (w 0x3e4035824a81c3 0x434029822680d7 0x5560b2815481ff 0x89a0cac1a90581)) (q (w 0x65416b41a981a2 0xa6417682950196 0x39c14d81fd0352 0x42408680db01be) (w 0x3f414e828d01ee 0x99c1278277014a 0x3d20cac06b053e 0x85a030c09900c2))) (q (q (w 0xb1403b8245033a 0x7f4148810500c2 0xa5c0ec82130536 0xdc1624061842a) (w 0x8c40aa828f0072 0x31406580cf0056 0xa74030810701ce 0x99c12780a501fa)) (q (w 0xa4410a8297053e 0x1860358277032a 0x41606280e7020d 0x18414c80d10352) (w 0x93c13b80a5051a 0x6d2030c06b04ce 0x26c14a81ab062a 0x3d414b829b012e))))) (q (q (q (q (w 0x87c10a821300aa 0x17406e8053020e 0x93c13b80a500c2 0xa6202ec06b04ce) (w 0x7f414a814705da 0x84c062829b0136 0x4ec14c4061853a 0xa5414e81fd05da)) (q (w 0x7cc0fc8200832b 0x72c09e81950536 0xbca0cac29f01ee 0x15414881f5033a) (w 0xa5c0e98227035e 0x26c073810f032a 0x184062829f051a 0x2dc08b80bd048a))) (q (q (w 0x29414f805d0222 0x93c13380fd04ee 0xbb202ec06b01ee 0x58c13d406183fa) (w 0x9fc17b828480d7 0x58e11c82890502 0x3820cac09901e9 0xcaa02bc10700ae)) (q (w 0x6d6097813300b2 0x72e06983270459 0x5620e9c1670615 0x76410c415983f6) (w 0x334123826683eb 0x3220fcc2670496 0x60400bc011002e 0x85e07980ef0403)))) (q (q (q (w 0x82c106814b0389 0x5f4098820e8297 0x5b20bec14b03fe 0x2e4062416d8266) (w 0xe40c0420b816a 0x32407780f3006e 0x83e07d8322841b 0x312113c0fb01dd)) (q (w 0x13c07142478046 0xb0a134c0f301de 0x91c06440af815e 0x4740528104848f) (w 0x4ae09581b0820b 0x2a20d8c1f904c9 0x68418740a9842a 0xce0d080328583))) (q (q (w 0x5a20cac0670329 0x40204169843e 0x4418b403f807e 0x30e05980c28083) (w 0x51a0b4c16903e5 0x31c05a82e90642 0x2720f9c0c90136 0x61a04ec0e30006)) (q (w 0xb3c09d40e3824a 0x51a059c0bd0166 0x4407941478136 0xb0e04d814a830f) (w 0x1bc0e442cf81e6 0x594155406f8372 0x62406241658466 0x382080c0a50202))))))) (q (q (q (q (q (q (w 0x1400180a50352 0x9b4039806c800b 0x31c13580ad04e2 0x994047804702d6) (w 0x35402f826f0482 0x44c16e406d80ca 0x7a402f81010313 0x99406a801700da)) (q (w 0x294083405f80ca 0x194132805f022a 0x2ca02fc04f009a 0x48c09081b101f6) (w 0x294164406d81aa 0x5c07580c5048e 0xc7413f40b381aa 0x57c121807b0203))) (q (q (w 0x44c08c822b0516 0x17c05982dd01aa 0x1cc13640b380da 0x8b4120802d00f2) (w 0xb8c046808904d6 0x2cc13282d100d2 0x35402d801700be 0x622016c06d00f6)) (q (w 0x1202dc26500ba 0x23a002c2650226 0x294132405f82d6 0x9d40a2826c80d3) (w 0x38203cc24104d6 0x2ce13280070042 0xf403a805705f5 0x22c04f80b305a2)))) (q (q (q (w 0x994016806d022a 0x35406380c5000a 0x2ce01a808e80af 0x1a4063805700f2) (w 0x16c03680d504e2 0xb44089805280d3 0x31c10a8005005e 0x3541328069015a)) (q (w 0x1a40568057011e 0x1602d806d04ca 0x49a02bc0d50455 0x4bc0ed82d7043e) (w 0xb740e381b7025a 0x3540f380570642 0xf202dc09b0132 0x15c02d81050042))) (q (q (w 0x15e04c80d503c2 0x87c02f807505b1 0x39c0108109007a 0x1b416e810500ba) (w 0x51c02b81e90132 0x314063802d041e 0x50a02bc0d5000a 0x4240f48223043e)) (q (w 0xb7402b80e7008e 0x31c04d820f0226 0xb403680d5018a 0x40202bc0a5000a) (w 0x8ac145824302be 0x1ec06a82dd0232 0x9f202dc05700da 0x90c059827b028a))))) (q (q (q (q (w 0x17e141828b00ba 0x1a60c6806b045d 0xa1c0fb81690269 0x2414581fb03fa) (w 0x1a401b82c9040a 0x17c045827f031a 0xa240ed81dd027a 0x39c11c81f30276)) (q (w 0x16c07b805d01f6 0x1ec06a80990136 0x17e02b800500da 0x7940de820704fd) (w 0x3dc02e8239016a 0x31402b828900b6 0x17c18380d500be 0x83a002c02d000a))) (q (q (w 0x934125802d81b2 0x18c0784057800a 0x14177824c80b7 0x1a617581e880bf) (w 0x1a2035c2130211 0x1ec12a818d057e 0x17411b826101ee 0x17c06c8057000a)) (q (w 0x364002824d0646 0x15e04d806e800b 0x7fa02fc0cd0645 0x7f415a406982f6) (w 0x8940d2406d8572 0x8b40b381f900f6 0x9bc045800504e6 0x9940fc82670482)))) (q (q (q (w 0x1e40ce826c80f3 0x7e403d831e80f3 0x99c002827304ca 0x27a059c26f00f2) (w 0x32401982d10272 0x57c0b3822d006a 0xb8c0d181a50316 0x9940fc807b0396)) (q (w 0x1e4133800504e6 0x92c059826b04de 0x1e616f81ae8067 0xca204fc1170219) (w 0x37c03540b383f6 0x45403a810680d7 0x4e0098186816b 0x326087802105d1))) (q (q (w 0x32a042c085034d 0x32408440d98132 0x38605b82468193 0x3c2080c1fd03e9) (w 0x26c077410580ca 0x64c0ac821a821b 0x49e0888324822b 0xab2029c0a500a5)) (q (w 0x62096c2ab029e 0x2fa00cc149008a 0x31200fc023003e 0x82a011c10901ce) (w 0x2ac06440458136 0x2c405c81d48193 0x7a40ee81c28173 0x91c100413583ce)))))) (q (q (q (q (q (w 0x4e604d81c101de 0x2e209dc247042d 0xcc13a4025804a 0x29406780c68067) (w 0x4f60cd831e8173 0xa0414282ed0511 0x1fc0418228828f 0x18c025805a8107)) (q (w 0x47e089811e8097 0x1fe040807f0469 0x9ea040c18d0511 0x20411c41498342) (w 0x19403381508103 0x56607d817c82a3 0x57e03d82cb02e5 0x18c02d81f10305))) (q (q (w 0xc1404e826880c7 0x360068018813b 0x5b200cc0930129 0x540ad40938262) (w 0x67412140158082 0x37405a404184fa 0x96c0808262812b 0x2d612f825d04c2)) (q (w 0x4e20adc0dd0015 0x48a09cc09b05c2 0x4641694167819a 0x26c180812082d3) (w 0x36c15b416b819a 0x6fc0fe81ab03d6 0x96412f825b02db 0x46c12e826104c6)))) (q (q (q (w 0x74072801882e7 0x73c10c82030142 0x6ac0fe81b3039a 0x97c12d81bf03b2) (w 0x95c130826304b2 0xc3405a401984ba 0xbe418d8018803b 0x28609b815c8033)) (q (w 0xb6205ac05f0031 0xb8c01c80c501d6 0xf40ef801e8073 0x31404c80eb036a) (w 0x48404780950072 0xc6200fc0a5018e 0x4bc09981250322 0x10c01880bf03be))) (q (q (w 0x294063801f006a 0x2d408980cd0242 0x6618d82f90032 0x37c00e8173023d) (w 0x17c00c80f900b6 0x6618d801901f2 0xa14141816d0501 0xa2400c828b050e)) (q (w 0x184140401d8032 0x641458287050a 0x64144801d01ee 0x464020821c803b) (w 0x764066811d0222 0x64126828b0506 0xe6066824c803f 0x62c11e80630441))))) (q (q (q (q (w 0x1ec15c82b3034e 0x8f415740438492 0x1ec02180618112 0x7c15c80390246) (w 0x58a00ec01d0032 0x6400e80f901ee 0x7e0e9822e803b 0x49c08e403981a6)) (q (w 0x67c126827d0072 0x90c03d827f050e 0xc0c1668019050a 0xe600c828b003a) (w 0x3dc14381fd028d 0x6414580390032 0x8ba01cc01d0606 0x10e11c827f0422))) (q (q (w 0x18e08c80cd0239 0x1ec04580890085 0x10c0b4824c8087 0x182021c0190072) (w 0x59c04e406180f6 0x812030c01900c2 0x18407c80f7047a 0xa2c01c804300da)) (q (w 0x7600e83030032 0x6600e80190511 0xc6c09580570035 0xe6126801d8032) (w 0x744062811b04d1 0x26c11080570256 0x7600c801d049a 0x74021c2f90499)))) (q (q (q (w 0x3bc0f7806e80c3 0x54407a406d8136 0x46c02b824703de 0x184110809b00da) (w 0xe200ec019003a 0x6400e816b0086 0x3740824019800a 0xe60578282803b)) (q (w 0x16a021c117020d 0x15e0c6823b00ba 0x28a02dc15b0215 0x65c147406180ca) (w 0x1be10982f080db 0x164098817901c5 0x21c02d40598282 0x21e05280ca80b7))) (q (q (w 0x29a001c0030029 0x3f40254015819a 0x2260a782fc8097 0x1f6122807d0475) (w 0x9e094802700d5 0x65404ac0650015 0x4406c409d81ea 0x29e07082d48147)) (q (w 0x5f205ac12b0375 0x55c09a40bf8382 0x3660a181c4818f 0x684029803d05d1) (w 0x362029c183043e 0x824028803d018e 0x41c10f82e9016e 0x5d402a8171021e)))))))) (q (q (q (q (q (q (w 0x29406e809b00a6 0x9dc14680990016 0x1b2028c267049e 0x91401a816f00e6) (w 0xba40c18291052e 0x41c10f8215022e 0x2c05280dd021e 0x93c13b828d0132)) (q (w 0x12201ac05104ce 0x24409280bb027e 0x3c10f81a101fe 0x1d402a81850306) (w 0x29402880cf006a 0x2c00e805d0136 0x99c146824f0132 0x15c149400f84ee))) (q (q (w 0x3740c5800f053a 0xa3412780990016 0x912007c27704ce 0x41c1498117010a) (w 0x8ec06e829f014a 0x264005801d00ba 0x9dc133828d049e 0xbfc1494035801e)) (q (w 0x174148824500fa 0x3c01a801d00ea 0x26413b828d0016 0x6ba007c267049e) (w 0x75c05e804500d6 0x53c14b80ad05b6 0xbf401ac21f029a 0x32c16280310462)))) (q (q (q (w 0xa3c1338061014e 0x9dc12780a50342 0x8c401780b88063 0x9dc01a800f05fa) (w 0x6841478267049e 0x32400540358062 0x26401a806501da 0x93c13b828d0062)) (q (w 0xa4c148821f04ce 0x1dc0a282448063 0xba4083403584ee 0x2ac13380cb01da) (w 0xa62022c24f04ee 0x314024c0d102aa 0x91408b810701da 0xac0178231028a))) (q (q (w 0xa7c1488035008a 0x93c13b80ab04ce 0x9dc03b8042806b 0x31401280ca8087) (w 0x9610a80ab01da 0x43c010807905cd 0xd414b8215004a 0x93c13b80ab04ce)) (q (w 0xa5c0a28290804b 0x91405b80bd015e 0x940e08058806b 0x40a9803104ce) (w 0x452012c24f000e 0x91414f8291033a 0x43c088804300e2 0x94109802701be))))) (q (q (q (q (w 0x99c12782770156 0x26400e82c4804b 0x94133824f04ee 0x7403382c4804f) (w 0x9400ec26704ee 0x9401380f2804b 0x5f414e402584ce 0xa7c14d82990202)) (q (w 0xc411040278222 0x2840148106808b 0x6ac04b8277004e 0x84c06882950536) (w 0x3b418d8297008a 0xb8c01b80cb05be 0x93c13b801d0156 0x94147803104ce))) (q (q (w 0xa740fe81ea803b 0xc6c14b829f02fa 0xa6c07880db047e 0x70414a803105f2) (w 0xa3c01b8267003a 0x9412782770156 0x3c404c815a804b 0xa3400e802501e6)) (q (w 0x76133824f04ee 0x3e133800f01e9 0x7400780e7010d 0xc13b824f04ce) (w 0x3c06f80dd0016 0xc41338277051a 0x16c04f80348007 0xdc1478001051a)))) (q (q (q (w 0x99c12780ab053e 0x2e13b80030042 0x124123809b00b1 0x2c10a8291052e) (w 0xbc147823100de 0x99c01580370042 0x2ac00380010062 0x612782770006)) (q (w 0x6ac0a280a1051d 0x1ac083829b0052 0xb7c14a803105d2 0xa7c0218245012e) (w 0x413380cb01ce 0x9dc00180ab003a 0x322003c291049e 0xa5c10a82bb01ce))) (q (q (w 0x9dc0018001000e 0x600e8267049e 0x2b408480b70189 0x3ac1278277042a) (w 0x74133800101d2 0x9140a2828e8007 0xa7c1278043006e 0x74133800101d2)) (q (w 0x13405b8106800f 0x3141488007058a 0x93c13b80a30196 0x99c00080e901d6) (w 0xe0018297003a 0xa3400180ab0139 0x3a4075824f04ee 0x600e82670002)))))) (q (q (q (q (q (w 0xa94151813d0359 0xe00482a70542 0x8a003c1130001 0x17c06680a50226) (w 0xb040ac4009843e 0x78c06b803f00d2 0x37c188832300be 0x2d40ac400b81d2)) (q (w 0xec01080a902fe 0xc8c02f81e301ae 0x3a400880ed01be 0x942005c0010016) (w 0x2c076825301ba 0xb4000400f80ce 0x2ac07680ca8023 0x6a005c00b001e))) (q (q (w 0x2e005824f0022 0x24007c0050035 0x48c06980828013 0x5a403f807b01f2) (w 0xe2008c24d00f6 0xba4117803d0112 0x48c08e808d017a 0x52407c82bd0342)) (q (w 0x24066821f0102 0x4414581990346 0x9f2008c009049a 0xb0a008c0110012) (w 0xa2c12180050166 0xc84031813b0222 0x2413c801101f6 0x46004827f019a)))) (q (q (q (w 0xa14145801f04f9 0x44004824c803b 0x5f404d801a8013 0x424035821f0032) (w 0x860078000803f 0x84011c0110441 0x4002801f0206 0xc4a00fc0ed01d6)) (q (w 0x87c00c817d0136 0x7c037810f020e 0x3ac0768001000a 0x1c058811c803f) (w 0x1e00080eb003e 0x89c00fc0090031 0x2c00f40218002 0x1c010400b8002))) (q (q (w 0x33410640078016 0x1c126827b04f2 0x2e000801901f6 0xc0c141804105c9) (w 0x7ec031828b02fa 0x3ec005809b0586 0x93400282850032 0x9340088001000e)) (q (w 0x1e0198001000e 0x84c00c80fb017d 0x1c0028023043e 0x400780010066) (w 0x3c40f6817c8017 0x6407d82cf0382 0x2c1268023043e 0x400280070066))))) (q (q (q (q (w 0x1e0c7804a800b 0xb840c0801304a5 0x3ec04d810d0382 0x33400b400b803e) (w 0x7c07d80f30036 0x7c0618320801f 0xf404581ac8027 0x48c009807b063a)) (q (w 0xaa40bb8161019a 0x3cc027800f058e 0x3ec0028153044e 0x252007c01b003e) (w 0x18c0f680f10006 0x884091807b02fa 0x26400281530182 0x2c07d800f0296))) (q (q (w 0xe00f801b0022 0x7c06682e90641 0x7a001c0030036 0x4b4184400b82b2) (w 0x2c18182b102a6 0x54c159823302ca 0x26004801d000a 0x3ec004805f0035)) (q (w 0xbc00a4009803e 0x57c00d80090006 0x4e2001c01f01f6 0x7c07d801b019a) (w 0x7c01680038006 0x24c003808e8013 0x2f40f38047001a 0x140a9806305d2)))) (w 0x93406a812305ba 0xc00f80fb0012 0x10066 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1319549 : (runProg 5 (evenMask 217) (s1319549,get4 s1319549 0) p1319549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h31 h79 h84 h86 h95 h107 h109 h112 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have u23 := (R u63 (R u31 (R u15 Z1573 15) 31) 63)
  have u143 := (R Z3460 u205 205)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s1319549 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3017 u90 90) u114 114) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z784 15),(R Z4059 u29 29),(R u15 Z784 15),(R u15 Z784 15)⟩,(R (R Z1444 u84 84) u90 90),(R (R u107 Z2217 107) u123 123)⟩,⟨⟨(R u65 Z231 65),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u18 Z972 18),Z4080,(R u18 Z972 18),(R u18 Z972 18)⟩,(R (R Z1656 u95 95) u128 128),(R u127 (R u107 Z2425 107) 127)⟩,⟨⟨(R Z351 u79 79),(R Z3944 u27 27),(R Z351 u79 79),(R Z351 u79 79)⟩,Z1161,(R u98 Z1827 98),Z2678⟩,⟨⟨Z546,(R Z4032 u23 23),Z546,Z546⟩,(R (R Z1285 u81 81) u90 90),Z2019,Z2897⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3118 u123 123) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z815,(R Z4063 u29 29),Z815,Z815⟩,(R Z1495 u95 95),(R (R u107 Z2222 107) u123 123)⟩,⟨⟨(R u65 Z238 65),Z3896,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1058 86),(R Z4102 u126 126),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u98 (R u65 Z1694 65) 98),Z2488⟩,⟨⟨Z405,Z3957,Z405,Z405⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z1838 98),(R (R Z2699 u84 84) u114 114)⟩,⟨⟨(R Z559 u79 79),(R Z4037 u27 27),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1370,Z2043,(R (R Z2910 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u127 Z3161 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z4069 u32 32) u109 109),(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,Z1500,(R Z2275 u112 112)⟩,⟨⟨Z332,(R Z3903 u32 32),Z332,Z332⟩,⟨(R u86 (R u82 Z1103 82) 86),(R Z4136 u112 112),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,(R u98 Z1736 98),(R (R Z2539 u81 81) u114 114)⟩,⟨⟨(R u65 Z447 65),(R Z4021 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u86 Z1212 86),(R Z1903 u109 109),Z2744⟩,⟨⟨Z618,(R Z4045 u27 27),Z618,Z618⟩,(R (R Z1390 u95 95) u123 123),(R u107 Z2094 107),Z2957⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R (R Z3199 u61 61) u64 64) u190 190),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z960,(R Z4075 u32 32),Z960,Z960⟩,(R u86 Z1540 86),Z2332⟩,⟨⟨Z345,(R Z3924 u29 29),Z345,Z345⟩,⟨(R u86 (R u82 Z1115 82) 86),(R Z4164 u126 126),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,(R u107 Z1789 107),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z4028 u23 23),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,(R u86 Z1223 86),(R Z2005 u119 119),Z2755⟩,⟨⟨(R (R (R u15 Z746 15) u47 47) u143 143),(R Z4052 u29 29),(R (R (R u15 Z746 15) u47 47) u143 143),(R (R (R u15 Z746 15) u47 47) u143 143)⟩,Z1426,(R u98 Z2145 98),(R Z2964 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z786 15),(R Z4060 u29 29),(R u15 Z786 15),(R u15 Z786 15)⟩,Z1483,(R (R u107 Z2219 107) u123 123)⟩,⟨⟨(R u65 Z232 65),Z3488,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1044 u22 22) u23 23) u29 29),(R Z4084 u109 109),(R (R (R Z1044 u22 22) u23 23) u29 29),(R (R (R Z1044 u22 22) u23 23) u29 29)⟩,(R (R Z1657 u95 95) u128 128),(R (R (R Z2458 u47 47) u64 64) u176 176)⟩,⟨⟨Z381,(R Z3945 u29 29),Z381,Z381⟩,(R Z1176 u95 95),(R u98 Z1828 98),Z2690⟩,⟨⟨(R u107 Z548 107),(R (R Z4033 u23 23) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,(R (R Z1286 u81 81) u90 90),Z2020,(R (R Z2906 u119 119) u128 128)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z3119 u123 123) u128 128),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z817,(R (R Z4064 u29 29) u126 126),Z817,Z817⟩,(R Z1496 u95 95),Z2223⟩,⟨⟨Z300,(R Z3900 u23 23),Z300,Z300⟩,⟨Z1063,(R Z4105 u112 112),Z1063,Z1063⟩,(R u98 (R u65 Z1695 65) 98),Z2499⟩,⟨⟨(R u65 Z440 65),(R (R Z4017 u23 23) u27 27),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z1839 98),Z2700⟩,⟨⟨Z597,(R Z4038 u27 27),Z597,Z597⟩,Z1375,Z2047,(R (R (R Z2934 u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3163 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z4070 u32 32) u112 112),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u86 Z1528 86),(R (R (R Z2299 u47 47) u61 61) u173 173)⟩,⟨⟨Z333,(R Z3909 u112 112),Z333,Z333⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z4137 u112 112),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,(R u98 Z1739 98),(R (R (R Z2616 u55 55) u59 59) u179 179)⟩,⟨⟨(R u65 Z449 65),(R (R Z4024 u23 23) u109 109),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1216,Z1958,(R Z2748 u119 119)⟩,⟨⟨(R u15 Z622 15),(R Z4046 u27 27),(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R Z1392 u95 95) u123 123),Z2100,(R Z2960 u123 123)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R (R Z3200 u61 61) u64 64) u190 190),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z961,(R Z4076 u32 32),Z961,Z961⟩,Z1649,Z2333⟩,⟨⟨(R Z347 u79 79),(R Z3925 u32 32),(R Z347 u79 79),(R Z347 u79 79)⟩,(R u86 (R u82 Z1119 82) 86),(R u107 Z1790 107),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z512,(R Z4029 u23 23),Z512,Z512⟩,Z1235,(R Z2009 u119 119),(R u86 Z2783 86)⟩,⟨⟨Z777,(R Z4053 u29 29),Z777,Z777⟩,Z1427,(R u98 Z2151 98),Z2965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z790,(R Z4061 u29 29),Z790,Z790⟩,Z1492,(R (R u107 Z2220 107) u123 123)⟩,⟨⟨(R u65 Z233 65),Z3517,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1051 86),(R Z4086 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R u98 (R u65 Z1689 65) 98),(R (R (R Z2459 u47 47) u64 64) u176 176)⟩,⟨⟨Z386,(R Z3946 u32 32),Z386,Z386⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z1829 98),(R (R Z2696 u84 84) u114 114)⟩,⟨⟨(R u107 Z554 107),(R (R Z4034 u27 27) u29 29),(R u107 Z554 107),(R u107 Z554 107)⟩,(R u18 Z1299 18),Z2021,(R (R Z2907 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3120 u123 123) u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z820,(R Z4066 u32 32),Z820,Z820⟩,(R Z1497 u95 95),Z2242⟩,⟨⟨(R u15 Z309 15),(R Z3901 u27 27),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1064,(R (R Z4124 u109 109) u112 112),Z1064,Z1064⟩,(R u98 Z1730 98),(R (R Z2537 u81 81) u114 114)⟩,⟨⟨(R u65 Z443 65),(R (R Z4018 u23 23) u29 29),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u86 Z1210 86),Z1852,(R (R (R Z2721 u55 55) u61 61) u181 181)⟩,⟨⟨Z610,(R (R Z4040 u27 27) u109 109),Z610,Z610⟩,Z1381,(R Z2059 u112 112),Z2945⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3165 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R Z4073 u32 32),(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,Z1529,(R (R (R Z2300 u47 47) u61 61) u173 173)⟩,⟨⟨Z336,Z3918,Z336,Z336⟩,⟨(R u86 (R u82 Z1109 82) 86),Z4162,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R (R Z2620 u55 55) u59 59) u179 179)⟩,⟨⟨(R u65 Z450 65),(R (R Z4025 u23 23) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1217,(R (R (R Z1982 u47 47) u55 55) u167 167),(R Z2750 u119 119)⟩,⟨⟨Z650,(R (R Z4049 u27 27) u126 126),Z650,Z650⟩,(R (R Z1393 u95 95) u123 123),(R u107 Z2106 107),(R Z2961 u123 123)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4077 u32 32),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R (R Z1654 u95 95) u128 128),Z2339⟩,⟨⟨(R Z348 u79 79),Z3936,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u86 (R u82 Z1120 82) 86),Z1795,Z2647⟩,⟨⟨Z541,(R Z4030 u23 23),Z541,Z541⟩,Z1273,(R Z2010 u119 119),(R u86 Z2795 86)⟩,⟨⟨(R u15 Z778 15),(R (R Z4055 u29 29) u109 109),(R u15 Z778 15),(R u15 Z778 15)⟩,Z1430,(R u98 Z2157 98),Z2966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z795,(R Z4062 u29 29),Z795,Z795⟩,(R Z1494 u95 95),(R (R u107 Z2221 107) u123 123)⟩,⟨⟨(R u65 Z237 65),Z3866,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1052 86),Z4096,(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R u98 (R u65 Z1692 65) 98),(R (R (R Z2460 u47 47) u64 64) u176 176)⟩,⟨⟨Z388,Z3948,Z388,Z388⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z1837 98),(R (R Z2697 u84 84) u114 114)⟩,⟨⟨(R u107 Z558 107),(R (R Z4035 u27 27) u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1369,Z2031,(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3122 u123 123) u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R Z4067 u32 32),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,(R Z1499 u95 95),(R u107 Z2259 107)⟩,⟨⟨Z329,(R Z3902 u29 29),Z329,Z329⟩,⟨Z1065,(R Z4129 u109 109),Z1065,Z1065⟩,(R u98 Z1735 98),(R (R Z2538 u81 81) u114 114)⟩,⟨⟨(R u65 Z446 65),(R (R Z4019 u23 23) u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u86 Z1211 86),Z1866,(R (R (R Z2722 u55 55) u61 61) u181 181)⟩,⟨⟨Z615,(R (R Z4041 u27 27) u112 112),Z615,Z615⟩,(R (R Z1389 u95 95) u123 123),Z2064,Z2956⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z917,(R Z4074 u32 32),Z917,Z917⟩,(R u86 Z1534 86),(R (R (R Z2302 u47 47) u61 61) u173 173)⟩,⟨⟨Z342,(R Z3922 u23 23),Z342,Z342⟩,⟨(R u86 (R u82 Z1113 82) 86),Z4163,(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,Z1746,Z2630⟩,⟨⟨(R u65 Z452 65),(R Z4026 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u86 Z1222 86),Z1991,(R Z2752 u119 119)⟩,⟨⟨Z652,(R (R Z4050 u29 29) u32 32),Z652,Z652⟩,Z1394,(R Z2115 u109 109),(R Z2962 u123 123)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u127 Z3255 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z4078 u32 32) u126 126),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R (R Z1655 u95 95) u128 128),Z2345⟩,⟨⟨(R Z350 u79 79),(R Z3943 u23 23),(R Z350 u79 79),(R Z350 u79 79)⟩,(R u86 Z1126 86),(R u98 Z1826 98),Z2652⟩,⟨⟨(R u107 Z542 107),(R Z4031 u23 23),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1274,Z2011,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u15 Z781 15),(R (R Z4056 u29 29) u112 112),(R u15 Z781 15),(R u15 Z781 15)⟩,Z1439,(R u107 Z2205 107),(R (R (R Z3016 u90 90) u114 114) u126 126)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1319549 ok1319549)
