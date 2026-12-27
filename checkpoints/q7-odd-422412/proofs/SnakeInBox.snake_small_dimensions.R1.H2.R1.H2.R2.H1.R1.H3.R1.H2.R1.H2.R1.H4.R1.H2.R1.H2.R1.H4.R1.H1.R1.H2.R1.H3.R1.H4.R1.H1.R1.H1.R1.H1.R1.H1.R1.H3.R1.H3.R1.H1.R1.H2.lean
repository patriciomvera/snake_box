import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2570460 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11745452199) (lf 1761367) (lf 3227973)) (node (lf 5570224147) (lf 30790016876566) (lf 761941) (lf 119859250413626)) (node (lf 102814874558603) (lf 4094124077) (lf 1925227) (lf 102814874558603)) (node (lf 127004935774343) (lf 129207314768011) (lf 66528306077785) (lf 127004935774343))) (node (node (lf 11208351879) (lf 16174817449) (lf 999917878962176198) (lf 3342691)) (node (lf 954862087519248530) (lf 66524279136297) (lf 6174670880) (lf 1884262)) (node (lf 121506572230805) (lf 4362567736) (lf 7315742765) (lf 121506572230805)) (node (lf 1515689) (lf 14832771277) (lf 1153058410180968664) (lf 1515689))) (node (node (lf 5033385995) (lf 102816485367955) (lf 136903762043093) (lf 1245208)) (node (lf 118209782161559) (lf 136901614297241) (lf 56631426072614) (lf 128658296356966)) (node (lf 1745010702) (lf 14228750536) (lf 17248952557) (lf 1745010702)) (node (lf 102815948431499) (lf 63228026183699) (lf 17248952513) (lf 102815948431499))) (node (node (lf 112711552966797) (lf 12416622771) (lf 122610379350171) (lf 131951865233436)) (node (lf 7969822190145161576584) (lf 32989308600346) (lf 66528037642313) (lf 7969822190145161576584)) (node (lf 160532187676712) (lf 5436416009) (lf 133605831098546) (lf 160532187676712)) (node (lf 1417387) (lf 6241820755) (lf 3326245) (lf 1417387)))) (node (node (node (lf 9799024774) (lf 1433773) (lf 48384350666774) (lf 3342663)) (node (lf 10403094675) (lf 101717107859607) (lf 121510733389981) (lf 133053390143546)) (node (lf 120409073868939) (lf 4362575901) (lf 59380809351242) (lf 120409073868939)) (node (lf 127005875298439) (lf 1679437) (lf 66528238960696) (lf 127005875298439))) (node (node (lf 13356032135) (lf 1466419) (lf 999917328870719638) (lf 3342697)) (node (lf 3691192343) (lf 35737953443865) (lf 194620672491619) (lf 2031736)) (node (lf 121508719730829) (lf 12953559225) (lf 132507057873101) (lf 121508719730829)) (node (lf 15637749897) (lf 15906480269) (lf 1153058409375531192) (lf 15637749897))) (node (node (lf 10403045515) (lf 133603213631667) (lf 136903762043033) (lf 128653061865496)) (node (lf 963853893275631750) (lf 106115288604825) (lf 127008828350631) (lf 131957099724906)) (node (lf 270365) (lf 1468220762355195910) (lf 64329148424243) (lf 270365)) (node (lf 129205167055019) (lf 120410953392339) (lf 3195139) (lf 129205167055019))) (node (node (lf 1215997189164187654) (lf 12685090997) (lf 120410684874907) (lf 136351119769646)) (node (lf 1946378251) (lf 102816351084699) (lf 136905372803303) (lf 1946378251)) (node (lf 12081004712) (lf 14564335817) (lf 7852679253) (lf 12081004712)) (node (lf 1548461) (lf 6241820693) (lf 3162411) (lf 1548461)))) (node (node (node (lf 2617368583) (lf 16174669993) (lf 119311441748119) (lf 3342673)) (node (lf 14161207443) (lf 101167352037526) (lf 121510263619740) (lf 119859653066816)) (node (lf 981886983818403978) (lf 103916399665309) (lf 129207851638955) (lf 981886983818403978)) (node (lf 1384489) (lf 6241787981) (lf 141303956283577) (lf 1384489))) (node (node (lf 13490135177) (lf 32439284424723) (lf 8120901719) (lf 3342709)) (node (lf 5838659603) (lf 106115288719541) (lf 16242229475) (lf 131955757547606)) (node (lf 8117414157133615939724) (lf 17248559289) (lf 130307833036972) (lf 8117414157133615939724)) (node (lf 32438747488267) (lf 7583965257) (lf 7785513052) (lf 32438747488267))) (node (node (lf 13624369291) (lf 1089971177462849682) (lf 977398781112287384) (lf 100066027552796)) (node (lf 3246879176145877778440) (lf 7084382990303170461848) (lf 127558852591782) (lf 136355548954736)) (node (lf 4362346525) (lf 127007083520135) (lf 63228495937586) (lf 4362346525)) (node (lf 1053944579064430763) (lf 120410953375891) (lf 3350935) (lf 1053944579064430763))) (node (node (lf 1155209) (lf 16443154581) (lf 990912328639266970) (lf 117659958689846)) (node (lf 3959644179) (lf 846779546229620890) (lf 136904835915945) (lf 3959644179)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 136905641320661) (lf 56628540203047)) (node (lf 15906349229) (lf 16443416787) (lf 3309875) (lf 15906349229)))) (node (node (node (lf 10134560903) (lf 1581229) (lf 122609976631495) (lf 3342681)) (node (lf 86321931657363) (lf 66524279136309) (lf 6241787937) (lf 133053792796736)) (node (lf 3394471143134332141588) (lf 864795044787683500) (lf 1062978719843958954) (lf 3394471143134332141588)) (node (lf 1384615) (lf 14027432139) (lf 141303956185305) (lf 1384615))) (node (node (lf 1812062219) (lf 11289920815357093109778) (lf 8120901705) (lf 85772107743256)) (node (lf 100615582834835) (lf 106115288719513) (lf 56631493189671) (lf 128657491050586)) (node (lf 1812127759) (lf 178126521466952) (lf 62129655578704) (lf 1812127759)) (node (lf 10994736881380184383498) (lf 63227757764691) (lf 2105567) (lf 10994736881380184383498))) (node (node (lf 112710479093899) (lf 3825639475) (lf 50583642456138) (lf 117658213859356)) (node (lf 6789122479188201341064) (lf 1531963) (lf 62129454243913) (lf 6789122479188201341064)) (node (lf 12953329821) (lf 5436416071) (lf 133605898215603) (lf 12953329821)) (node (lf 4094009387) (lf 1089988771796639890) (lf 3326235) (lf 4094009387))) (node (node (lf 1204243) (lf 31339772796951) (lf 6241869901) (lf 136351656640566)) (node (lf 6107389979) (lf 35738222026797) (lf 136904835670185) (lf 6107389979)) (node (lf 100617059377319) (lf 1486246156249423882) (lf 136355885498580) (lf 100617059377319)) (node (lf 3154460710) (lf 14564368533) (lf 3309881) (lf 3154460710))))) (node (node (node (node (lf 1138823) (lf 96218744414351) (lf 48934106587159) (lf 3293509)) (node (lf 3422773267) (lf 30239925518358) (lf 761933) (lf 126456320278586)) (node (lf 120407060603019) (lf 4094124061) (lf 59930565173323) (lf 120407060603019)) (node (lf 100617059360903) (lf 119860459298954) (lf 66528306077753) (lf 100617059360903))) (node (node (lf 13355835527) (lf 1974441) (lf 999917878962176150) (lf 3178857)) (node (lf 1237015) (lf 66524279136281) (lf 5906235424) (lf 1917034)) (node (lf 121508719730843) (lf 35738154893344) (lf 7584194637) (lf 121508719730843)) (node (lf 1384585) (lf 15906513101) (lf 1153058410180968632) (lf 1384585))) (node (node (lf 10403029131) (lf 133603213615283) (lf 119311441764505) (lf 117657945423896)) (node (lf 118209782145171) (lf 106115288703129) (lf 128108608643271) (lf 131956831289446)) (node (lf 1318945) (lf 1630279) (lf 1153054011597586640) (lf 1318945)) (node (lf 129205167038635) (lf 12470404365078758055954) (lf 141303889133760) (lf 129205167038635))) (node (node (lf 1171471) (lf 12685058227) (lf 122610245066955) (lf 133051376877596)) (node (lf 7969822190145161560200) (lf 32438948806682) (lf 66528037642281) (lf 7969822190145161560200)) (node (lf 1417385) (lf 14564270279) (lf 2007157) (lf 1417385)) (node (lf 12684992683) (lf 7852433491) (lf 3162407) (lf 12684992683)))) (node (node (node (lf 1105927) (lf 16174669997) (lf 47834259308566) (lf 3244363)) (node (lf 12013707411) (lf 100617327796375) (lf 121510666338508) (lf 136351925076026)) (node (lf 837755303000948874) (lf 106115557187765) (lf 59380809351210) (lf 837755303000948874)) (node (lf 819750800968704134) (lf 5436448843) (lf 66528238829624) (lf 819750800968704134))) (node (node (lf 10268778631) (lf 32439284441139) (lf 1777753) (lf 3309933)) (node (lf 5838675991) (lf 66524816023593) (lf 194621209362531) (lf 119861129461846)) (node (lf 6936696433977169445004) (lf 141300197728441) (lf 132507057873069) (lf 6936696433977169445004)) (node (lf 1400875) (lf 8707854109071898132620) (lf 7852630109) (lf 1400875))) (node (node (lf 11476787339) (lf 133602945163411) (lf 136903762026649) (lf 131951596797976)) (node (lf 963870385950048390) (lf 136902151184553) (lf 127558852821190) (lf 133056611369066)) (node (lf 4362346521) (lf 1468229558448218118) (lf 63779392733266) (lf 4362346521)) (node (lf 129204361715851) (lf 133605092925651) (lf 3227907) (lf 129204361715851))) (node (node (lf 11745222795) (lf 16443187381) (lf 999920078253867210) (lf 102266795671606)) (node (lf 3959660571) (lf 103366643826858) (lf 132506789404873) (lf 3959660571)) (node (lf 1368103) (lf 15638143177) (lf 8121131093) (lf 1368103)) (node (lf 1417357) (lf 7852433429) (lf 3244331) (lf 1417357)))) (node (node (node (lf 4764852231) (lf 1581231) (lf 122610110881991) (lf 3162451)) (node (lf 12013756563) (lf 100617260679318) (lf 14967070935) (lf 126456722931776)) (node (lf 981886983751221386) (lf 103916399599773) (lf 129758144512202) (lf 981886983751221386)) (node (lf 3825541159) (lf 7315529805) (lf 136905641238745) (lf 3825541159))) (node (node (lf 13490266249) (lf 63225878470707) (lf 5973401625) (lf 3252619)) (node (lf 3691175943) (lf 101717107974297) (lf 16242262243) (lf 133055269191766)) (node (lf 8117414155484147122316) (lf 141300197695649) (lf 131957301805228) (lf 8117414155484147122316)) (node (lf 58827831894059) (lf 1513271052884082760) (lf 7785513020) (lf 58827831894059))) (node (node (lf 13624500363) (lf 1089973376486105234) (lf 1117012018828214424) (lf 102265050841116)) (node (lf 84122774184073) (lf 9150449853405433594024) (lf 127008761233574) (lf 136355683172466)) (node (lf 4362346521) (lf 127008023044231) (lf 134706483716307) (lf 4362346521)) (node (lf 1053937981860438154) (lf 133605092909203) (lf 3244303) (lf 1053937981860438154))) (node (node (lf 1319049) (lf 9002857885867424759956) (lf 999919527894007962) (lf 119858981978166)) (node (lf 6107127827) (lf 102816283967642) (lf 136905372803273) (lf 6107127827)) (node (lf 56628540137479) (lf 1663051) (lf 136905641320629) (lf 56628540137479)) (node (lf 15906218125) (lf 14295916693) (lf 3326259) (lf 15906218125)))) (node (node (node (lf 11208302727) (lf 16174817453) (lf 122609976631447) (lf 3318163)) (node (lf 99516339658901) (lf 35737953558569) (lf 5973352481) (lf 136352327729216)) (node (lf 3394471143134332141580) (lf 851282596235411612) (lf 129207784521898) (lf 3394471143134332141580)) (node (lf 12416524455) (lf 14832738507) (lf 141303956185273) (lf 12416524455))) (node (node (lf 2885804043) (lf 102816619602099) (lf 5973286937) (lf 100065759117336)) (node (lf 118207768879251) (lf 136902151184567) (lf 57181517660230) (lf 131956025983066)) (node (lf 2147696662) (lf 1679561) (lf 7584186472) (lf 2147696662)) (node (lf 102816082665643) (lf 63228026200147) (lf 2097374) (lf 102816082665643))) (node (node (lf 112711552835723) (lf 4094107701) (lf 50583642456090) (lf 119857237147676)) (node (lf 7969714099905612644488) (lf 32439015923739) (lf 62129454243881) (lf 7969714099905612644488)) (node (lf 12953329817) (lf 5973286983) (lf 134156727894226) (lf 12953329817)) (node (lf 7315234859) (lf 1089990970819895442) (lf 3178789) (lf 7315234859))) (node (node (lf 1812111379) (lf 31339772698647) (lf 761947) (lf 105565599039546)) (node (lf 85232590957988797898440714) (lf 35738222026781) (lf 1080992019110232232) (lf 85232590957988797898440714)) (node (lf 127005338443943) (lf 129207314784459) (lf 134706416484532) (lf 127005338443943)) (node (lf 3154460686) (lf 16443482325) (lf 3350935) (lf 3154460686))))) (node (node (node (node (lf 1204359) (lf 96218677297294) (lf 48384350765126) (lf 3342661)) (node (lf 5570256915) (lf 101717107957927) (lf 761885) (lf 128655343566906)) (node (lf 120409073885339) (lf 4362575925) (lf 59930564976683) (lf 120409073885339)) (node (lf 127005875364007) (lf 128656552321162) (lf 66528305946681) (lf 127005875364007))) (node (node (lf 11208417415) (lf 1974465) (lf 972895731106496662) (lf 3228009)) (node (lf 1677910035) (lf 35737953542169) (lf 1859683) (lf 1966192)) (node (lf 121508719763613) (lf 4362567712) (lf 7584194605) (lf 121508719763613)) (node (lf 1908905) (lf 15906611405) (lf 1153058410180837560) (lf 1908905))) (node (node (lf 11476770955) (lf 133602810945683) (lf 136903762043081) (lf 119856968712216)) (node (lf 118209782145159) (lf 136902151184565) (lf 128108608643239) (lf 133056342933606)) (node (lf 2214830105) (lf 56630687899719) (lf 1990771) (lf 2214830105)) (node (lf 129204227498123) (lf 12470512451469814947858) (lf 3162371) (lf 129204227498123))) (node (node (lf 3154239499) (lf 12148170901) (lf 122610245066907) (lf 136349911810076)) (node (lf 1269787) (lf 103916399648939) (lf 13282196222757367775272) (lf 1269787)) (node (lf 1482921) (lf 15638012103) (lf 8121131123) (lf 1482921)) (node (lf 11611234445) (lf 7852466261) (lf 3211559) (lf 11611234445)))) (node (node (node (lf 1006706695) (lf 12953444521) (lf 122610110882003) (lf 3260747)) (node (lf 10403111059) (lf 101167352135846) (lf 121510666338460) (lf 1572928)) (node (lf 981870491076804746) (lf 106115557187757) (lf 59380809154602) (lf 981870491076804746)) (node (lf 1035923583082487942) (lf 6241755211) (lf 66527433523256) (lf 1035923583082487942))) (node (node (lf 92919001325703) (lf 63225610018867) (lf 5973401685) (lf 3285391)) (node (lf 47832447000599) (lf 66524816023577) (lf 133606435250403) (lf 126458199326806)) (node (lf 8117288054694580748428) (lf 17248559293) (lf 130307900154029) (lf 8117288054694580748428)) (node (lf 32438747504683) (lf 1712209) (lf 7852630077) (lf 32438747504683))) (node (node (lf 13624270987) (lf 133603213598867) (lf 136903761928345) (lf 133051108442136)) (node (lf 1253401) (lf 136902151184537) (lf 127558852821158) (lf 136355146301546)) (node (lf 270361) (lf 127008023060679) (lf 63779392733234) (lf 270361)) (node (lf 129205167022219) (lf 133605361361107) (lf 3293443) (lf 129205167022219))) (node (node (lf 11745222791) (lf 12685058197) (lf 999920078253867162) (lf 105565330604086)) (node (lf 6107144219) (lf 103366643826842) (lf 132506789404841) (lf 6107144219)) (node (lf 30239724216359) (lf 14564270217) (lf 8121131061) (lf 30239724216359)) (node (lf 1941677) (lf 14564368595) (lf 3260715) (lf 1941677)))) (node (node (node (lf 2617434119) (lf 16174817455) (lf 122610110881943) (lf 3227987)) (node (lf 14161240211) (lf 1515577) (lf 14967062742) (lf 128655746220096)) (node (lf 1286173) (lf 106115557138589) (lf 129758144512170) (lf 1286173)) (node (lf 7046766631) (lf 7315628109) (lf 136905641238713) (lf 7046766631))) (node (node (lf 900812294652502150) (lf 63225610002451) (lf 8120901717) (lf 3187075)) (node (lf 5838659591) (lf 136901614297269) (lf 1892455) (lf 136353804124246)) (node (lf 8117414157133615890572) (lf 1153027620096901280) (lf 1974385) (lf 8117414157133615890572)) (node (lf 58827026554891) (lf 16174948553) (lf 7785381948) (lf 58827026554891))) (node (node (lf 10537246859) (lf 1089973376620322962) (lf 1794139) (lf 105563585773596)) (node (lf 119307280507029) (lf 9150418326558640242840) (lf 1908841) (lf 119307280507029)) (node (lf 10805813401) (lf 117661167575174) (lf 134706483716275) (lf 10805813401)) (node (lf 1053944578930204810) (lf 133605361344659) (lf 3244315) (lf 1053944578930204810))) (node (node (lf 1712265) (lf 1499191) (lf 1810525) (lf 126456051843126)) (node (lf 3959644171) (lf 1548349) (lf 136905372803241) (lf 3959644171)) (node (lf 10847144907794660253702) (lf 58829979607051) (lf 134706483601589) (lf 10847144907794660253702)) (node (lf 1433647) (lf 14832836821) (lf 3178809) (lf 1433647)))) (node (node (node (lf 13355786375) (lf 1974445) (lf 118211661586583) (lf 3162467)) (node (lf 117108525703317) (lf 35737953558553) (lf 6174736464) (lf 1753174)) (node (lf 121506840682651) (lf 864795044384964764) (lf 1941613) (lf 121506840682651)) (node (lf 11342766217) (lf 15906480331) (lf 141303956054201) (lf 11342766217))) (node (node (lf 5033287691) (lf 100617462112403) (lf 8120901657) (lf 102264782405656)) (node (lf 100615582834823) (lf 101717107875993) (lf 57181517660198) (lf 133055537627226)) (node (lf 2147696654) (lf 1745097) (lf 7584186448) (lf 2147696654)) (node (lf 96218878664843) (lf 63228026216531) (lf 17249018097) (lf 96218878664843))) (node (node (lf 11611119757) (lf 7852204085) (lf 50583642390554) (lf 126454307012636)) (node (lf 7969822190145161576596) (lf 32989308665898) (lf 66527500755017) (lf 7969822190145161576596)) (node (lf 105563922071704) (lf 7047028807) (lf 134156727894194) (lf 105563922071704)) (node (lf 7315365933) (lf 1089990970954113170) (lf 3260709) (lf 7315365933))) (node (node (lf 1812127763) (lf 30790016974886) (lf 6241869853) (lf 1523770)) (node (lf 102814874558611) (lf 4362575931) (lf 1117020816129196200) (lf 102814874558611)) (node (lf 100616656707719) (lf 120410282221707) (lf 136355885252788) (lf 100616656707719)) (node (lf 3154427918) (lf 14832803989) (lf 3178821) (lf 3154427918))))) (node (node (node (node (lf 1204363) (lf 12953444525) (lf 48384350765078) (lf 3211591)) (node (lf 5570453523) (lf 101717107957911) (lf 121510733455517) (lf 131953878499386)) (node (lf 120409073868947) (lf 4362575917) (lf 58830516477995) (lf 120409073868947)) (node (lf 127005338427527) (lf 128657491845258) (lf 66528238960728) (lf 127005338427527))) (node (node (lf 13355901063) (lf 1080969475363537064) (lf 999917878962077846) (lf 3309929)) (node (lf 1677910023) (lf 66524816023605) (lf 63229100089443) (lf 1982578)) (node (lf 121508719730837) (lf 4362534944) (lf 13429734148749316948012) (lf 121508719730837)) (node (lf 15637881001) (lf 14832738445) (lf 1121530463204868280) (lf 15637881001))) (node (node (lf 13624254603) (lf 102816619585683) (lf 119311441666201) (lf 126454038577176)) (node (lf 819738705199775878) (lf 136901614280857) (lf 128108608413863) (lf 136354877866086)) (node (lf 4362346525) (lf 56630687883271) (lf 64329148555347) (lf 4362346525)) (node (lf 102816082649227) (lf 12470512453668838203410) (lf 3187075) (lf 102816082649227))) (node (node (lf 3154239495) (lf 16443154611) (lf 122610245001371) (lf 1425454)) (node (lf 1946378259) (lf 103916399648923) (lf 13282196226605859799080) (lf 1946378259)) (node (lf 1482925) (lf 13490512009) (lf 66528306159669) (lf 1482925)) (node (lf 15906218155) (lf 7852499029) (lf 3309863) (lf 15906218155)))) (node (node (node (lf 1543626759) (lf 1433769) (lf 119311441748167) (lf 3342667)) (node (lf 12013723795) (lf 101167352135830) (lf 121510666272924) (lf 117660629778496)) (node (lf 981886983818403986) (lf 106115557187741) (lf 58830449360938) (lf 981886983818403986)) (node (lf 1035927981128999046) (lf 7315497035) (lf 141303956283609) (lf 1035927981128999046))) (node (node (lf 11342651529) (lf 63225878454323) (lf 5973401673) (lf 3309941)) (node (lf 3691175955) (lf 94298575369917379513745432) (lf 15705358563) (lf 128657222615126)) (node (lf 8117414157133615939732) (lf 12953526433) (lf 131957302050988) (lf 8117414157133615939732)) (node (lf 58827026571307) (lf 7583965261) (lf 7852499005) (lf 58827026571307))) (node (node (lf 11476885643) (lf 837769598330101906) (lf 1117012018962530504) (lf 136349643374616)) (node (lf 3246879176145877778452) (lf 136901614182553) (lf 1044962122311188646) (lf 133057014022256)) (node (lf 532513) (lf 118210990497927) (lf 63779392602162) (lf 532513)) (node (lf 837765199746654346) (lf 133605361377491) (lf 3326211) (lf 837765199746654346))) (node (node (lf 10805698697) (lf 16443220149) (lf 999920078253801626) (lf 1490998)) (node (lf 50031738724379) (lf 103366643761306) (lf 136904835915977) (lf 50031738724379)) (node (lf 30239724199943) (lf 15638012041) (lf 13724918087124272185396) (lf 30239724199943)) (node (lf 12684992653) (lf 14832804051) (lf 3309867) (lf 12684992653)))) (node (node (node (lf 4765048839) (lf 1974447) (lf 119311441649815) (lf 3342675)) (node (lf 14161436819) (lf 35737953558581) (lf 6241853473) (lf 131954281152576)) (node (lf 51131384569883) (lf 106115557073053) (lf 129758144315562) (lf 51131384569883)) (node (lf 7046897705) (lf 7315496973) (lf 136905641107641) (lf 7046897705))) (node (node (lf 1138699) (lf 11289668611578937106450) (lf 5973385241) (lf 3219847)) (node (lf 5838921751) (lf 106115288719529) (lf 57731273482311) (lf 126458467762266)) (node (lf 2214813711) (lf 630857) (lf 62129722695761) (lf 2214813711)) (node (lf 10994520702001000833034) (lf 1728595) (lf 7248511036) (lf 10994520702001000833034))) (node (node (lf 95118293049483) (lf 1482805) (lf 51133398278171) (lf 1277980)) (node (lf 119307280507017) (lf 9150449853405299277976) (lf 66528037642343) (lf 119307280507017)) (node (lf 106113677893785) (lf 126457260597382) (lf 134706483585203) (lf 106113677893785)) (node (lf 1417261) (lf 981902380739747986) (lf 3277083) (lf 1417261))) (node (node (lf 936836692953890952) (lf 31339772796967) (lf 6241869909) (lf 128655075131446)) (node (lf 6107127819) (lf 35738222026805) (lf 132506789159081) (lf 6107127819)) (node (lf 10847144912192706764806) (lf 1486237360156401674) (lf 136905641074869) (lf 10847144912192706764806)) (node (lf 25841409253391) (lf 16443449557) (lf 3277113) (lf 25841409253391)))) (node (node (node (lf 10134610055) (lf 1581225) (lf 122609976533143) (lf 3309923)) (node (lf 954862087250813074) (lf 66524816023607) (lf 6174736416) (lf 1785946)) (node (lf 103914386186389) (lf 1581121) (lf 7584194667) (lf 103914386186389)) (node (lf 15637749927) (lf 13758980237) (lf 136904835801273) (lf 15637749927))) (node (node (lf 2885902347) (lf 133602945179827) (lf 103972048106303450790821912) (lf 105563317338136)) (node (lf 118207768879239) (lf 136901614297257) (lf 57181517430822) (lf 136354072559706)) (node (lf 2147663886) (lf 1745101) (lf 7584153680) (lf 2147663886)) (node (lf 129204361732267) (lf 63227757748243) (lf 17249018049) (lf 129204361732267))) (node (node (lf 13758603405) (lf 7852236853) (lf 122610379350227) (lf 128653330300956)) (node (lf 7969822186296669536392) (lf 32989308665882) (lf 66527500754985) (lf 7969822186296669536392)) (node (lf 434221) (lf 5973352521) (lf 134156727763122) (lf 434221)) (node (lf 7315234829) (lf 5973385299) (lf 3309861) (lf 7315234829))) (node (node (lf 3422740499) (lf 30790016974870) (lf 6241869853) (lf 117660227125306)) (node (lf 120407060603027) (lf 4094124085) (lf 1117024664621220008) (lf 120407060603027)) (node (lf 127005875314855) (lf 129206375243915) (lf 2039929) (lf 127005875314855)) (node (lf 25841342136334) (lf 16443416725) (lf 3195205) (lf 25841342136334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4ea36ac43d0c8d 0x1b5436346d781f2 0xda61b484528dab 0xd0236cc4ad0995) (w 0x53c2514447888e 0x1b7626b85868db7 0x1b7e35b80f90d05 0x13fa370c295051d)) (q (w 0x92c14746e3833e 0x72410246e58172 0x1ba60b881f88dcf 0x394375c1ab05dd) (w 0x1bbe124828e8ddb 0x1bc605e81830521 0x4f2379c0a3051d 0x6cc0fd46f581f2))) (q (q (w 0x1be60c384d08def 0x156a37dc24d0011 0x16e41e5842307ee 0x1bfe135857c8dfb) (w 0x1c062b682ff0b65 0x4fa381c4d70b19 0x93a382c14d0152 0xbf4191470784c2)) (q (w 0x1c2e0c284cc8e13 0x5a2386c4490b51 0x40c004470f8586 0x1c4e340871181fe) (w 0x1c5607e81010011 0x174430247138e26 0x1c3a38bc5e10672 0x110c22347198592)))) (q (q (q (w 0x111e1e784208887 0x43e0888007021d 0xa4a088c22905bd 0x11242d2471b830a) (w 0x1c7e0cf81688e3b 0x1c62390c20702d1 0xce2335c66b061a 0x17442f047238bfa)) (q (w 0x12410245d182c2 0x24c14280090bc3 0x1c960dd82ef05d6 0x1c7a390c20d0e41) (w 0x1c7e2d285a90ae6 0x1c9e176804f05d5 0x145a394c3d10845 0x12b428a472b8392))) (q (q (w 0xff409380a08e5b 0x61410243fd84da 0x1cc618483248e5f 0x12fa399c1c70409) (w 0x1784177473589ae 0x99405045e1838e 0xc2c11d82ea8143 0x2e4123828e8e6f)) (q (w 0x13ae27583708e73 0x1cee0f181f10a2d 0xb8239ec3a30a65 0xb5239fc3030366) (w 0x1ada3a0c16302ce 0xbb23a1c67302e2 0x17123a2c26104d2 0x42ed87478c6a))))) (q (q (q (q (w 0x6bc0da874982c2 0x6d621e858a835f 0x23a5c2f505d9 0x153a2e2c5c70b8a) (w 0x7840ea45c78aca 0xa7414f864e83ab 0x1a2c0d986688e9b 0x1bae17a86ea8cd3)) (q (w 0x146a0dac2a30369 0x146a3a7c04f00a2 0xc9a3a8c04b009a 0x6ac1024753853e) (w 0x41c1e884728eab 0x1d6611982de8eaf 0x184a3adc17104f9 0x16da309c5fd0c6a))) (q (q (w 0xa8c34d475d8a3e 0x1d861e784728ebf 0x19523b1c51f0a79 0xa421447658606) (w 0xfd41a04767804a 0x150c0d284fc8ed3 0xfdc1b6834089fb 0x1db611482928ed7)) (q (w 0xb423b7c3ef0681 0x69c27d477184c2 0x16a23b9c5a10b4a 0x66c0c64775834a) (w 0xa4c3bcc28f0eef 0x43a385fc8ef7 0x9bc2be45fd8672 0x15c18b812a8e8f)))) (q (q (q (w 0xcd40d082d48efb 0x1dfe124829285ab 0xbba3c0c24905e5 0x1c5c0b04783861a) (w 0xce01983408e2f 0x123a3c2c36306a9 0x108a246c48d067e 0xfec2ad448f879e)) (q (w 0x1e261e6846d0f0f 0x1e2e2d081a70b49 0x1e3606180c50011 0xfac1cb81df0e2d) (w 0x16d42db82a70556 0x46619181190236 0x11b208dc0e50275 0x15820efc4730736))) (q (q (w 0x8f414743978492 0x1e3e2b2858a87d7 0x116a3c8c47b08b1 0x3b408c4793877a) (w 0x156a08cc1470612 0x1441c24795895a 0xc8a3cbc46d08d6 0xe9429847998612)) (q (w 0x1e6e28f85088a63 0x11723cec1570669 0x7b4298479f81f2 0x6f40b445318a86) (w 0x6f60c3817b0012 0x1e86133826f05d5 0x11723d1c0eb0275 0x17ec30747a588f6)))))) (q (q (q (q (q (w 0x1e9e00083790b9e 0x14e23d4c2490ab9 0x15f226cc4d90762 0x1eae2ad856104ce) (w 0x1eb613582610abd 0x4ea3d7c52b02d1 0x7343c047b1816e 0x1ed623d849e8f67)) (q (w 0x6323dbc475093d 0x121424f47b98332 0x73a3dec1490f77 0xd5c21247bf83ce) (w 0x1f0e23d85b08f83 0x1f160be82bd0521 0xce23e3c30f0f39 0xac06c46058c0a))) (q (q (w 0x1f2e05b84088f93 0x16ea3e6c14f0f69 0x16f42dd47cf8b7e 0x1f4e0e686fa8fa3) (w 0x1f561278007039d 0xb7a3ebc3570841 0x9c21147d98606 0x54c24f47db8842)) (q (w 0x1f5e3ed87d68fbb 0xa3c3efc0250319 0x5943ef47e1851a 0xa423efc28d051e) (w 0xadc14647e38342 0x13340cd85a88fcb 0x5fc26647e789e2 0x8fc2ae47e989e2)))) (q (q (q (w 0x180419c47eb8ae6 0x133401483548c03 0x134a3f7c4cb0fdb 0x1682371c4cb0dc6) (w 0xa3a3f8c4e90b7a 0x3e417145978b2e 0x1c7e20a871e8fe7 0x16d23fac19f09f5)) (q (w 0x180c19c47f78ac6 0x1fe61bd846a8c07 0x12ec260819509cd 0x139e3098338832b) (w 0x11ca309c3f508d5 0x2dc13f47fb8212 0x144c02983828ffb 0xfdc3eb47ff8a2a))) (q (q (w 0x200e23d84a09003 0x73a402c30f05d9 0x150a403c2e503c6 0xa74193480989d2) (w 0xa3c012828c9017 0x203e0288382901b 0x282408c2bb0b49 0x124c3b040a18116)) (q (w 0x204e1fd87468ec3 0x1f12335c2b90cd5 0x173400047c5817a 0x173e2e780008b9b) (w 0x22e4c5c90001 0x176c0b040018b96 0x176e2ee81608b97 0xce20b0c5df02c1))))) (q (q (q (q (w 0x18d430e43398bfe 0x177e31a85e28bbb 0x17222f1c6350bd1 0x18dc19c45c98c6e) (w 0x17a631986148673 0x22ffc6330c49 0x18cc30040018c66 0x17b631685ec8c03)) (q (w 0x176a306c62d0c19 0x186c2e645db8c5a 0x180e30d86028b9b 0x17ca2ecc5fb0bb1) (w 0x17ec2e745f38bf6 0x14e62d585388b9f 0x1c5a2d5c0ef0fb1 0x74a26fc4dd09be))) (q (q (w 0x2443bd45fb809e 0x78c0e94615800a 0x25430dc2f305da 0x17342f8461d800e) (w 0x18961f787868be3 0x18b62ae83f10ac1 0x4fc05a80b10b9d 0x18d618385d08c67)) (q (w 0xf5a31bc5710fe1 0x25c1eb47878122 0x20562be855e8fb3 0x14c240bc3b70abd) (w 0x8a4370481989d2 0x3941db846c9037 0xd4c214481d880e 0x152c28185b0903f)))) (q (q (q (w 0x152422d482188b2 0x14ca2d5c5b50b56 0x209628d882383ce 0x18aa413c0ad080d) (w 0x7760ee85270c06 0x1c5a293c51f0b65 0xd2a291c5250a46 0x108a315c5cf0c12)) (q (w 0x3bc2d54829876e 0x11fc22d45ab88fe 0x25c30a482b81da 0x20b611482ec8c2b) (w 0x8c214482f81ca 0xf1627383c49063 0x16c2273c1530645 0x147c2d848338aca))) (q (q (w 0x20de1db845a906b 0x1eaa41cc34d0995 0x12b4289483b895a 0x20fe0bf8290907b) (w 0x2106294837b0a25 0x1da421c31502d1 0x31440f4845873e 0xe541c68508903f)) (q (w 0x18a62e88628871b 0x11ba423c5651069 0x1332424c1090702 0x1f7a425c4d306ca) (w 0x1ffa3efc57d0dfe 0x2136256883d0736 0x942427c353084d 0x214617982ef04c6))))))) (q (q (q (q (q (q (w 0x734429c10105dd 0x215e17e832490ab 0x46242cc5850b69 0x25c30e411988fe) (w 0xc340e182ee8c3b 0x2176051882890b7 0x8a442fc3b70a9d 0x218e1c2846e90c3)) (q (w 0xd02432c2490519 0x208a433c489090e 0x208e289851b074a 0x133426580290315) (w 0xa44130825290d3 0x16f440c486b8526 0xa5421585a49033 0x102a436c323093e))) (q (q (w 0xd02437c3bf0162 0x20e2438c4450882 0xd8c3f7483989de 0x112c1a048738996) (w 0xb342d44875889a 0x56419a48778b7e 0xbbc049825090f3 0x178c0db487b85d6)) (q (w 0x129c2a5487d8b96 0x2206123829290ff 0x220e2d084d5097d 0xa441f884c70849) (w 0xb0406085a90b4a 0x221e15a85a4910b 0xbb2444c3b70849 0x15ea445c3110476)))) (q (q (q (w 0xafc2d4488d84de 0x382448c4f1111f 0x104c2654893805e 0x165e2cb855c912b) (w 0xbaa443c573110d 0x158244bc2490386 0x2a409d489987aa 0x227623a85b69137)) (q (w 0x157a44fc24905d9 0x1572450c5730486 0x1f823ecc55b0fb2 0xc06348a38492) (w 0x16ae18185aa914b 0x18ca413c433104d 0xbb2319c13d01d2 0x22a613388a784de))) (q (q (w 0x16d2455c86708dd 0xce430348ad8aca 0x22be05b813e8673 0x15ba458c2bb0669) (w 0x1da2317c6030c5e 0xf9431748b38736 0x4243d943e584be 0x22d62b8855a8c5f)) (q (w 0xf942d848b78796 0x41c23943e58b6e 0xcfc22748b987aa 0x98c127444f8676) (w 0x916122855e9177 0x16a23b7c39b0edd 0x101a45ec4f1059e 0xef420248bf877a))))) (q (q (q (q (w 0x230e37d82ec9183 0x1812462c2290519 0x16a211bc2370be6 0xfec44645f38596) (w 0x23261fb857a918f 0x15ac29148cb8b46 0x3bc22d48cd8ada 0x233e25686e281df)) (q (w 0x23462be81670a65 0x234e01280910011 0xbba46ac5410a2d 0xab433c48d7838e) (w 0x236e0e482f291b3 0x19e246ec4ad0a35 0x138c29148df887a 0xab4191452389c2))) (q (q (w 0x3c407a85ce91c3 0xa9c182832291c7 0xc8c12e85b491cb 0x3dc2e648e7860a) (w 0xa9419148e981e6 0x98c17942a585ee 0xfb42ad42f785de 0x72417748eb87ee)) (q (w 0x23be25688ea91db 0x20220eac1d50409 0x5ec26648098b7a 0x1e1e1f6878691e3) (w 0xe0a479c24305d5 0x146c47ac515073a 0x23e6161833491ef 0xcd247dc24d05d9)))) (q (q (q (w 0xc5c42148fd862a 0x4c4044813491ff 0x20f425688248113 0x24061b58340904b) (w 0x240e25688ef10e6 0x241612185730ab9 0x5a22c0c5810b61 0xbaa483c30d0616)) (q (w 0x4f2484c2ef0126 0x158c2d3490b81da 0x243e1338250921b 0x244621088d3084d) (w 0x244e269816b0501 0x24560f482630639 0x93a48bc08f0011 0x24662b0855b04ce))) (q (q (w 0x10a4211836306ad 0x24761e785609237 0xf3c2ad82670ac1 0x24860ec8748923f) (w 0xf3c48f824f0ac1 0x24960e388509247 0x62a493c1850521 0x24a626584d3033e)) (q (w 0xbbc179830b04a1 0x24b61d285329257 0x1efe28d87bf0a25 0xa3a497c34d0681) (w 0x6340b2819b04a6 0x178c2e5493190d6 0xce619c83488bc7 0x14ca499c23304f9)))))) (q (q (q (q (q (w 0x8c269493583e2 0xd3421349378042 0x24ee21584269273 0x11ba49ec02709a5) (w 0x24fe3fd83d907de 0x7e416e816b1189 0x25061f783d8918b 0x7e24a1c0910abd)) (q (w 0xbfc16e494582d6 0x5ac3b6422b8456 0x251e253854c8edb 0x240638389010b45) (w 0x146a4a4c4630b75 0x1f624a5c515073a 0x1eea4a6c5bb081a 0x1a3432b894f829e))) (q (q (w 0x254e3da869e92a3 0x13ea4aac17103fd 0x101a4abc36b034a 0x11ec22d4959816e) (w 0x14b40e1851892b7 0xdec22882cf02d2 0x1c1c1a082610676 0x209c3204519812e)) (q (w 0x1464226866f0d3a 0x168c47583b7079e 0x14662ae855b12ae 0x5a2413c14d0c89) (w 0x14644a649578596 0x24a228cc8eb0ab6 0x25360e780030f0a 0x257633e80eb0cad)))) (q (q (q (w 0x257e34380eb0cc1 0x50c4b0c7bb0cad 0x134c013801d01b2 0x25340e58009030e) (w 0x98c12182650266 0x167c278845102d2 0x21cc1d4852d0676 0x117c41e88250a36)) (q (w 0x10343ec846308ca 0x15742ad80970b76 0x146628c88eb0856 0x13e42cfc1a10b45) (w 0x24140e181690682 0x210423189010a36 0x14643e8840d0fb2 0x15742ad809711d6))) (q (q (w 0x1466295851489f3 0x146c407c80f05dd 0xd041e6851503e2 0x9840b481c31296) (w 0x25c2d287070f16 0x21ce2ad84f90aba 0x1f662ad89490fb1 0xcf43ec83cf101d)) (q (w 0x146c28a81f110e6 0x5a438381c31296 0x13e43c585a504c2 0x13e62ae855b012e) (w 0x252c28a893505dd 0x6dc2e685ee8e0f 0x1f660dd81688bdf 0x203e0c180bd0525))))) (q (q (q (q (w 0x21ce2ae862d0dfd 0x240617981e305d9 0x66c130828505a5 0x252604b8472926b) (w 0x134a1aac84b06a9 0x12b4266494d895a 0x259613482ea92c7 0x259e0dd81e905dd)) (q (w 0x18e24b2c26112c9 0x19124b4c665087a 0xa4a4b5c6bf087a 0xf4c48d496d84c2) (w 0x11cc0ef838492df 0x255e162895692e3 0x25ce23d84850cb5 0x1b2a4bac5650d4d))) (q (q (w 0x129c33a49778aca 0x25ee185833492f3 0x205a4bec1c911ed 0x1f6c06348178ac6) (w 0x6fc28c497f8846 0x16941b587f49303 0x1fd42d449838b46 0x260c2bd83f7067a)) (q (w 0x14540298512930b 0x262602782ec930f 0x262e133826f0f42 0x42a4c6c4d70a75) (w 0x1054148498f80a2 0x264e082846c9323 0x1b624cac1b30a15 0x13324cbc36b06c6)))) (q (q (q (w 0x54c405499989e2 0x266e25384c09017 0x193a4cec2bb0b51 0x190a4cfc4310866) (w 0x25c12949a1887a 0x1ad24d1c2670aae 0x1a724d0c99f1342 0x269e32089a58866)) (q (w 0x94a4d4c2670519 0x26ae148828d011e 0xb601680bf01c1 0x25ca4d6c1451135) (w 0xcd24d7c47508da 0x26c6166830f0b7e 0x5a22bbc5770681 0x26d610c89b3843e))) (q (q (w 0x173a4dbc09b01c5 0xc924dcc60500ca 0x1e1a0a8c2fb02a2 0x124c22347878822) (w 0x26762df899c888f 0x16ea4d8c1571361 0x110444249bb8b82 0x20462df8810910b)) (q (w 0x2382492c0071249 0x174c03448e182a6 0x15f42ae40698002 0x7c41845d38c5a) (w 0xc002810a9063 0x26f623a846c8217 0x1fb636c84ad0fd9 0x5a24dfc4a70979)))))))) (q (q (q (q (q (q (q (w 0x6324e0c2b70562 0x109a4e1c253000a 0x7c14849c586ae 0x27260c28982938f) (w 0xa424e5c51f0a15 0x212c27f49cd9392 0x156425849cf899a 0x144c02981ce93a3)) (q (w 0x18a427249d38a2a 0x14544a5853289cb 0xd561aa84d28c53 0x4324eac5650d65) (w 0xdbc01a49d7811a 0x276e04682ec93b3 0x1cdc2fdc5fb05d9 0xa3a4eec30b02ce))) (q (q (w 0x92443949df8182 0x174c0bf84ae90e7 0x16ea4f0c24910ca 0x66443249e38926) (w 0x8ec0b449e59146 0x27a61f8857a93cf 0x9ca4f5c5650d9d 0x4321f8c3f307e2)) (q (w 0x242648482ef00a2 0x2526083894905d9 0x1f6a4f6c3cf0ab5 0x39c2e749ef879e) (w 0x29c2e740e781d2 0x27c60ad833481d3 0x279a4f9c3810ff5 0x27d617982ef0626)))) (q (q (q (w 0x27de10c821f13cd 0xa3a4fcc24905d5 0x27ee1248865004a 0x940be89e7051d) (w 0x10a41b1876893fb 0xbd417543638846 0x27fe1a984d08ed3 0x844e34a01895e)) (q (w 0x280e0358204938f 0x2816124823b0af5 0xbaa503c1830409 0x7b428a4a0983d2) (w 0x30c1474a0b8c52 0x26f61db89bc941b 0xa3c148817f13cd 0x28460bf8354941f))) (q (q (w 0x205e22d88170b69 0x16a2465c8cb1339 0x13c44cec5a31192 0x8cc13f4a138596) (w 0x285e15f8168942b 0x229c3d44a19856a 0x13c0298760914f 0xaf40bc82909437)) (q (w 0x287e249869e943b 0x288635081710cdd 0x196a511c23d0519 0x4f437a8a2581d6) (w 0x28a62748868944f 0x190a512c0f91449 0x194a321c0b70152 0x2ac3384a2b81da))))) (q (q (q (q (w 0x191a321c6430c76 0x24ca338c1710152 0xd8c2364a2d82e2 0xd8e24983cf03be) (w 0x2482517c0b70501 0x28c60fe81f90076 0xbca519c9170845 0x4240e6851b13a2)) (q (w 0xe5a4e8c5b90ff6 0x22e41ea82f30a22 0x1ea245cc5b9020e 0x139a51ac8730b22) (w 0x15045054a37853a 0x27f414845418a2a 0x92c4a1828e9473 0x250e48b89429477))) (q (q (w 0x58251ec3a90a65 0xa3251fc19304ba 0x2fc0044a418576 0x13c42f94a438176) (w 0x276c00445f38b7e 0x15e2522c26f1316 0x17c2454a4787ee 0x89a524c12f0256)) (q (w 0x147c4ca4a4b8342 0x1dc0d18226949b 0xc340e089f88347 0xb1c1678168844f) (w 0x2946124855e949f 0x25c529c08f0845 0x16e42474a558b72 0x29660b589ce94af)))) (q (q (q (w 0x18d252dc4810c05 0x93444c4635860a 0x29760a783229133 0x5a252fc03b0371) (w 0x12043024a61841e 0xe0428d4a638906 0x7e452f81fc94cb 0x234c0e687a094bf)) (q (w 0xe5c37788650ba6 0x1bbe43987a90492 0xa4252dc48314b5 0x26aa533c189017a) (w 0x187c2554a698a8a 0xec40cb84e48957 0x440bb44e58a76 0xbb20bbc1f903f6))) (q (q (w 0x1272535c0fd0482 0xa642e845818b02 0x71c50445d18542 0x29be07e800894db) (w 0x174a538c0550255 0x173c5314a738f42 0x1fbe27f87ee94eb 0x224e8c38113a1)) (q (w 0x216424f4a778e4e 0x13a42d148598646 0x26660bd899894f3 0xd0253dc20b02d1) (w 0x6640c74a7d8062 0x29fe0b58282831f 0x1e72540c31702d1 0xc6a541c3150586)))))) (q (q (q (q (q (w 0xb142d24a8584de 0x2cc2e24a878ae6 0xc0c07582de9513 0x20de41b855e9517) (w 0x217a546c8750b51 0x5b413e485f8ac6 0x8c41714a8f8542 0x4e41414a9181e2)) (q (w 0x1d2254ac1ff1527 0xc0454a816f02da 0x2a4417182dd01ea 0x147c29d422b8456) (w 0x2a260578a889523 0x16d254bc2c50669 0x6cc16e4a9988f6 0x172c2ee84a885bb))) (q (q (w 0x12a42b3854c8bbb 0x17322b3c61f02c2 0x93a54dc06700ca 0x3e440b4a9d812e) (w 0x2a7e07c811108f6 0x2a860f081ed0a2d 0x88c10ec21d02d1 0x1fde3fb886c9547)) (q (w 0x272a436c2950645 0x99c4c24aa5894e 0x129c2a84aa79306 0x2aae05c80089553) (w 0x2ab613182690519 0x5a2557c1791355 0x15943314ab18432 0x8e62f882389567)))) (q (q (q (w 0xa0a2f8c47b0d7d 0xc4c0b44ab58452 0x1bac0fd4ab78622 0x71c42946eb864a) (w 0x2ae614a832690a7 0x1eea55dc2f50649 0x2af634d86550862 0x2afe00085d501f5)) (q (w 0x2582560c7310cc9 0x5545608ac38862 0x5540a18abd0286 0x3ec2ec8616957b) (w 0x1fda1e3c085078e 0x20c11c45d98b72 0x12841c985b08473 0x10bc2168a630c0a))) (q (q (w 0x11409947f78c6a 0x14b629685169583 0x195a562c0a30275 0xc242ec4ac78612) (w 0xc2424285d89593 0x2b2e0e380088bb3 0x10ac24f4acd8cce 0x2b2432b4acf8b4a)) (q (w 0x2b4624286569593 0x2af40aa81431592 0x2b2611d831c957b 0x1a32296c1c30a59) (w 0x28c08d4abd957a 0x2b564b985b495a7 0x5a256bc1e10f05 0xef44154ad99316))))) (q (q (q (q (w 0x2af60ad8abc95b7 0xbb256ec4f109a1 0x1aa256fc125023a 0xfec5024ae19586) (w 0xfd41b5845095c7 0x1a32572c5a50b46 0x10cc2514ae7864a 0x1d3446c863a95d3)) (q (w 0x1d343af863e91b3 0x1d7e0e185188e9b 0x1f8a575c085157d 0x39c3024aed82f2) (w 0x100e201845a81cf 0x7f2577c78b02d1 0x2a243914af182e2 0x242c1ef838b00ca))) (q (q (w 0x127c1af845b08ba 0x3b423e813b0942 0xe2c03389b895e7 0x117448583c107be) (w 0x128424f835f08b6 0x212a4dcc0ed08fa 0x88c0b44af58302 0x1b2c4dc865e95ef)) (q (w 0xaf415981688d97 0x127c201813a95f3 0x2be657c828e8807 0x127c09d8457080d) (w 0x17ee2fd82ea88af 0x19bc57dc7530d51 0xb0405e8a3895fb 0x19bc57986569473)))) (q (q (q (w 0x5540a18aff943e 0x1a72580c4950cce 0x2af45808b038926 0x2c161ff80a09603) (w 0x2162583c0490219 0xa7c52e4b098612 0x1a3c0a185d89617 0x2c3655e81550cb2)) (q (w 0x221426383db0849 0x2c1406f802b031a 0x9242d28291033e 0x277c22480c10e1a) (w 0x1ce40aa8b0d0926 0x221658085b90582 0x1ad4184848510b1 0x50c34781550cb2))) (q (q (w 0x195a580c885157a 0x25cc3548b099612 0xc244564b0d8926 0x2be64f38af8961f) (w 0x2c0444281431619 0x100a442c68d02aa 0x1bcc3d1440381f2 0x5fc4d546f38452)) (q (w 0xc9417d86569603 0x22140a1867d02aa 0x13a42d442fb8d1a 0x1aac05b8672910b) (w 0x16d41c981dc961b 0xbd437641dd8b62 0x53c192813b03f2 0x4ec57589588ddb))))))) (q (q (q (q (q (q (w 0x15bc43785cc92b3 0x182431881610696 0x11722b7c635060e 0x18c623c84a10716) (w 0x5c4192856f0fed 0x2564376842f085a 0x19c05b82d9029e 0x115414d829700ca)) (q (w 0xc9a2b7c1150afe 0x53c09f856f029e 0x17622b7c69d016e 0x15bc2ecc657029e) (w 0x2bf433384950cde 0x704177456f829e 0xc002810c8fef 0x19644dc86b290df))) (q (q (w 0x7844fa49598d56 0x28e63e28a3915d7 0xc4c588c19902d1 0x222c124886505da) (w 0x27d40e081689627 0x6942d14b159116 0xffc0714b178b72 0xbc58b88c90af6)) (q (w 0x28e40048b13162a 0x15ee39c81051116 0x222c3e28aeb02d1 0x11d455d81309473) (w 0x28e40048055093e 0x1ce42bd86a90862 0x4c22bdc1050d3a 0x10c40f181e50f6e)))) (q (q (q (w 0xaf435489f502d2 0x222c34e857b0582 0x41c004457b820a 0x176251cc1091117) (w 0x53c2b784950af6 0x1a742bd8ae105f6 0x125417d814f0ade 0xbbc0f2812a8adf)) (q (w 0xc4c3fb41e58626 0x1766218878e8af7 0x5a23fbc63514c5 0x215c33e4ae184ce) (w 0x15bc589c14f15d7 0x2c5e27a85a88adf 0x100e35f847b0805 0xde2334c6690d99))) (q (q (w 0x1e4422d851f0082 0x10fc1c983df0766 0x183c30886190b62 0xa6c2d286350ac6) (w 0x200c1af8327052a 0x53c06685b90f6a 0x11ec33784490802 0x53c192856f143e)) (q (w 0x240808b148767 0x16940cf801b160a 0x38406e87390e1a 0x3041608291051e) (w 0x112417d85b90766 0x39437542fb8ade 0x1aa21d9c14f027a 0x53c3a942fb85f6))))) (q (q (q (q (w 0x4e4040895a887f 0xa440b586ed1462 0xc9c14a82a70556 0x19c0608a1f029e) (w 0xa9e0a783250766 0x19ba1d9c2bd1125 0xbec333843f054e 0x277a153cb130ade)) (q (w 0x37217dc2b3047e 0xecc0b482b30136 0x15be15e883e887f 0x1846393880d0011) (w 0x169230cc4ad1421 0x66c26646eb940a 0x1da41fc1a70ddb 0xb3c58b4893874e))) (q (q (w 0x15cc2d24a118b72 0xbb2589c2c7160b 0x147c3524b158486 0xc440b44b178d46) (w 0xa7c3544b198cae 0x11dc3024b1b8cde 0x11ec35c447788f2 0xc640f7812c963b)) (q (w 0x156c54e855c83df 0x2c7e2dc871c953b 0x7fa590c1f10a29 0x11d423845078a0e) (w 0x174413f4b2386e6 0x1f4c4a545d18452 0x2c9619d88ce8fa7 0x1952593c3b90bf9)))) (q (q (q (w 0x6cc3f94b298292 0x2cae14a878e8fe7 0x5a2153c2a70d19 0x2cbe0d28b2d83c2) (w 0x26fa3f9c2330fe5 0x28b43604b3182e2 0x19f2516c6850cee 0x2cce33781711266)) (q (w 0x2ccc34187f30ce9 0x2c0a3f9c6a7145a 0xa043408a2d816e 0x2c0e33781711266) (w 0x2852599c0b70d39 0x1a0c33a86b7145a 0x1fce3f986a71606 0x12f4516c4a70d45))) (q (q (w 0x1c3459ac4d51607 0x5c42dc8455092a 0x124c5998282966f 0x2cce34286b90466) (w 0x158c2a682330cf9 0x129c25e84d50b46 0x16e40b88b371666 0x197259bc6a70cde)) (q (w 0xb7417a83030f3a 0x19d436086c50466 0x1e7216ec5b90d06 0x16ac54c865f05ea) (w 0x1b342b28b330b72 0x2a4c17143038d0a 0x19f40d9823303fe 0x1a9c33781710606)))))) (q (q (q (q (q (w 0x17ea16ec2dd166e 0x2324446816704ce 0x16e443b85a30896 0x19bc0b88b028607) (w 0xc0c26a86a70d42 0x16e43e343038cce 0x19d60a486568b57 0x223624a887795fe)) (q (w 0x1ef2464c5ab08aa 0x1a7435486570862 0xc0c2d588c9143e 0xb7633382a705ba) (w 0xc3c43d81e10bf5 0x1a742ec86a88607 0x9f4114830310ee 0xb3416187f302e2))) (q (q (w 0xa9c33382dd052a 0x19ac0f0887a8607 0xb6416183030e32 0xa9c16e82950fe6) (w 0xb7635386a10cce 0x1e74181c1e91365 0x8aa2ecc5b91506 0x1a8c33e81b30466)) (q (w 0x21ea335c66f0cce 0xcd416482c3165a 0xc3c0ab87bd8b72 0x1fcc44686668fe7) (w 0x21de22a82a70cd6 0xc343548a1302d1 0x127c3de84310616 0x1a742428149157a)))) (q (q (q (w 0x1fcc2dc8a1f0cae 0xb743358877054e 0x52457942dd8d4e 0x273a335c66f0cae) (w 0x9bc2ae47bd8316 0x103406e47f384c6 0x89415348778836 0x2326075873e911b)) (q (w 0x1a7a549c68b0cca 0xc0c19a4abd9216 0x19ba181c5b9059a 0x2a0c1814af3816e) (w 0xeaa181c2a70b72 0x101a57fc07500e2 0x117c57f80d90146 0xedc43a849508c6))) (q (q (w 0x16942af869d0856 0x15cc131826d163e 0x14bc16e83030636 0x16e4166833503d2) (w 0xa9a181c88d054e 0x118409a44638bb2 0x117c09844618256 0x264127881508ca)) (q (w 0xca40f58461013a 0x2a0c23182c902d2 0xca624a82a70b72 0x6cc1708a4d12bd) (w 0x129433386a30cfa 0x117e17a831b0fe6 0x86422f870f0669 0xa9c2dc8329043e))))) (q (q (q (q (w 0xb76446830305ba 0xc0e34381b30d91 0x2a0c2ec82c91561 0x19ac34f42c98b72) (w 0xa9c16e84930592 0xb26153815b0cce 0x26cc2dc830b11f1 0xca619a830d05bb)) (q (w 0x86415382dd0591 0xb26153815b054e 0x1a8c33e81b31189 0x16e40ad833505ea) (w 0xa9c16482b90cce 0x16e40ad832885bb 0xa9c16482dd0572 0xb760a487a28593))) (q (q (w 0x195c194ca831365 0x117e2dc80b705ba 0x3e43ac8a9f0d4d 0x19bc22f869d143e) (w 0xcd40f482f50cfa 0x194a22fc2a70b72 0x117a230ca27157a 0x26d222fc2a702b6)) (q (w 0x117e153845f0586 0xa9c2dc890713e1 0x864387445f88be 0x2a8222fc2a708be) (w 0x2a82231c1c31212 0x87c22f446588ce 0x257409d445f854e 0xa3c051867508cf)))) (q (q (q (w 0x16e40b48a8304c6 0x7a4153845f0572 0x19ae54586568bb3 0xae42dc85d913e1) (w 0x5a22ecc2a708be 0x12544ef823b08c6 0x203451c82ec88c7 0x279c232885a8e1f)) (q (w 0x16ac48384630e1e 0x117c15c82c90bb2 0xe0400442c9854e 0xa9c10f82c888bf) (w 0xbb4393810c854f 0x53c0a6863e8593 0x16e444a87e688c7 0x10cc055845688cb))) (q (q (w 0x176610c89c088af 0xbb439389d7051d 0x52431c47f393ee 0x27dc3874815829a) (w 0x190421e86a88e1f 0x225621e868a911b 0x127a462c2b11561 0x225431e48f992e6)) (q (w 0x7d4153888c912b 0x257e50f869c9213 0x26864d0849312d5 0x21e62dc88c510f1) (w 0x7d415389a712c1 0x19f24f8c95f0802 0x99c14780a30dae 0x10ac484881102d2))))))))) (q (q (q (q (q (q (q (q (w 0x8644f8847b093e 0x231419a814310f2 0x1fca43cc21f0b72 0xcd443c81590e1e) (w 0x22343da470f8b72 0x87c462870e8fe7 0x11c44e983848e1f 0xfb4003808d0a66)) (q (w 0x12540648ae5067e 0x29e4277841508a2 0x203440885a3098a 0x9bc556828f0fc2) (w 0xe162dc816704c6 0xe14406c1e902d1 0xe1638781f5054e 0x7d415389a112c1))) (q (q (w 0x11ec484849e9023 0x1c3c18a88119022 0x5a418b881090f3 0x1c3c1c288791023) (w 0x20421c2c70f120e 0x1c3c1c282b10576 0xe1447f8814870b 0x87c38781f5054e)) (q (w 0x1c3e5538290870b 0x25cc408c88d093d 0x16de58b85b690f3 0x1ad635a89d50b69) (w 0x29d21c2c3850d19 0xec4032806701e2 0x2316352813f0276 0x2076055881d0275)))) (q (q (q (w 0x14f20bbc1ad02ed 0x22c2483c53f0a46 0x14dc2c348b18b7e 0x1b5c34f45378b62) (w 0x11d440e49098cfa 0x2076219814d093e 0x225a377c4ad0ddd 0x5344a949f1861a)) (q (w 0xe1440e4a1f8866 0x208a40eca1f063e 0x287e23784730ab2 0x20ec37e828b1239) (w 0x1bf61e784ad139e 0xa4421480291235 0x29e608d8a1e944f 0x31453c8381122d))) (q (q (w 0x1bf43f08a270146 0x2ab608d847294f3 0x1dc0ac83f50921 0xfdc3cb876b06d2) (w 0x111c1be804d008e 0x28c2648009155a 0x283414685610abe 0xe141e7881f051e)) (q (w 0x11d4408404d863e 0x24556837d0f2e 0xda612583cf103e 0x13241fbc8eb0f55) (w 0x28c1488a570852 0xc7c1c2804d06d2 0x2002026c5bf079e 0x4d21b4c6ff067a))))) (q (q (q (q (w 0x219c1fc876b80ba 0x246c085834f08a6 0xa1c52b83630852 0xf3c1b4855f02d2) (w 0xcfc1fd87968217 0xe142dd434f8dfe 0xf3c53c4369863e 0x1e240288aac87f3)) (q (w 0x1eac05180c5122e 0x12bc3f08a271003 0x16fc1e783f9009a 0x7d44dd83690d3a) (w 0x534066831f070a 0xe144dd43f9903a 0x1bf40854a57863e 0xac42dd83330656))) (q (q (w 0x184c229410b8576 0x108c004834d00a2 0xa1c40f83630852 0x156c2af84af0496) (w 0x1a741e7810b069e 0xe141fc82bb14ae 0x42e40e80cd063e 0x2ab2158c81d0d39)) (q (w 0x28c06280c308be 0x286c314432b944e 0x12b43f28291122e 0xadc0b1817f103e) (w 0xf3c15b832b079e 0x289c40085608657 0xda42df804d095e 0x88415883cf0656)))) (q (q (q (w 0xc7c1c2810b056e 0x23e2026c14d019a 0x7ac099410b82b2 0x3e422d41eb862e) (w 0xcae33e869f0563 0x2c94468433392e6 0xf2c147855d083a 0x28c484434f895a)) (q (w 0x2ac2309c28f07f3 0x5340268613047e 0xa42309c3690662 0x184c15b83f90332) (w 0x25a2026c04d029a 0xcd216ec89505ba 0x184e10c81591086 0x279237ec3a10915))) (q (q (w 0x27042dd85bf0dde 0xf4c00446ef93e2 0x1dfc26481890852 0x12bc0b482270f1a) (w 0x16ec34e85bf0ba6 0x89e12486ef13ba 0x89c15b87cf13c1 0x13412486ef13ba)) (q (w 0x207418f838503ea 0x89e39f8656809b 0x1b3215bc11b03bd 0x2a2c33246ef9526) (w 0x1e3c36747e58d16 0x19ae335867c9003 0x197240fc78f0d4d 0x19f2468cab30dba)))))) (q (q (q (q (q (w 0x231624f84a3118a 0x28c0a686a9087a 0x19a455286d09383 0x1b4e36986c70d9a) (w 0xda42df85c11381 0x1a941d88a749383 0x27c624f84a313cb 0x289e43581890011)) (q (w 0x26bc0ac832d025d 0xa3c04b80930116 0x29d624f84750662 0x7fe0ff803f0279) (w 0x27c401b8a75144d 0x53446280a5014e 0x13418f83851382 0x33444683690b82))) (q (q (w 0x7fa4f8c3690b7e 0x2cac34441ff80ca 0x4f40b580f50522 0x29c4f2806503fe) (w 0x2314251849f014a 0x16fc026814d0d52 0x29e1b485c11382 0x185443580291261)) (q (w 0x29c2158423084e 0x7d434e89c113e2 0x13440e831f070a 0x18560b28b00814f) (w 0x26aa435c5650b65 0xa5440f48c58332 0x277611d89dc9383 0x279618f83850f9d)))) (q (q (q (w 0x2240fc81f0d51 0x8ec39b830b1312 0x5a408d885a8e6f 0x30c06287370146) (w 0x5a41868a769313 0x12cc4ee89cf0516 0x30c06281f51312 0xa3c11d8ab09313)) (q (w 0x277414a881e93bb 0x295c4f2869d1312 0x53440e804d014e 0x26264fb8a40903f) (w 0x7d44eec9f70fc1 0x26244e0c6a91382 0x207434e80c5031a 0x7d440f804d014e))) (q (q (w 0xaec38787e0903b 0x207c053804d1382 0xaee40e81f514ae 0x29c15d85bf1381) (w 0x13610f881f009a 0x13406689e51119 0x29e0e6851a809b 0x33633e80f90d3d)) (q (w 0x21ca15dc5370939 0x2a0229bc897095e 0x1eec32f470f9506 0x1c3e2df870e903b) (w 0x1e1601384170f09 0x251240fc04d0c81 0xd3c06449898366 0x73c1478561000e))))) (q (q (q (q (w 0x5a431489d3047e 0xd3e25689cf0312 0x8fc32489890519 0x18f40fa8169069e) (w 0x87c10c804d0b82 0x1fba1a7c36913ca 0x14cc0b4833b05f6 0x1edc09a47ef895a)) (q (w 0x2404d831500aa 0x119a4c4c16902b6 0x5a411f828f0146 0xd3c53386e51312) (w 0x1eec32944678432 0x261c0f687ee9313 0x1b942e084ad0012 0x129452c47ef94ce))) (q (q (w 0x261e0d989cb03f2 0x5a411f89450519 0x8640fa8669128b 0x170418189449383) (w 0x158c23a82ba8607 0x8fc04d8273026a 0x2402a832d02d2 0x86437289c10606)) (q (w 0x1982181ca670fde 0xc0c32f8653130e 0x119c0a181490fde 0x27941b4834f0b82) (w 0x2a043ce4303843e 0x184c31c432d9506 0x119e31e86491192 0x159a309c70f0f39)))) (q (q (q (w 0x57c380822f0a3e 0x138c52d85f9055e 0x1e3c15d858709c2 0x192c326864f0aca) (w 0x2b1406c415f8c7a 0x4d4097807101ca 0x159e2df86a8845f 0x17dc2ef81770bb5)) (q (w 0x161c0cb82af0bea 0x5de343880113d6 0x1540388aab01b1 0x176e4ba82ba855f) (w 0x176a1f5c0b907d5 0x5dc157813508ea 0x299c12b809b0ace 0x12d40af815711fe))) (q (q (w 0x16fc13a831f009a 0xc0c30a83690b82 0xc0c30a821902d2 0x241a0bbc96102bf) (w 0xaec12b84990902 0x19843328ab302d2 0x185410c81770292 0xda42e085bf02be)) (q (w 0x304148415f8606 0x299c3f7817f0c32 0x184a0bbc5bb0b7e 0x219c20143038b7e) (w 0x30434e822f0062 0x5a421f809b136e 0xc0c10c88ff0d16 0xc7c1c281770c2a))))))) (q (q (q (q (q (q (w 0x26c129436982ae 0x3044ef80dd14aa 0x14f428e851684a7 0x4ac004804f00a2) (w 0x26c1f5849b055e 0x10c4368816906d2 0x299c47f82530d3a 0x185418182190b76)) (q (w 0xc7c1c2815702ee 0x7a454241778856 0x1694157c15b1162 0x207c0bb842b0b7e) (w 0x1f921b4c15f14ae 0x100e34586650de6 0x108c06e83f30141 0x100a050c0c113be))) (q (q (w 0x1a7421886650292 0x5dc1b4815b0142 0x10ac18f8385103e 0xaba0bbca5702be) (w 0x17cc2d284670606 0x57c215804d0b7e 0x86419442af82ee 0xca617d81688607)) (q (w 0x8644e084310d3a 0x100e21886a886d3 0xda41d980c10d3a 0x19fa1b4c15b0856) (w 0x10c435786591192 0xd3a050c0a10dde 0xabc0bb815f06d2 0x192c4c38648869f)))) (q (q (q (w 0x19a40fc43698c7a 0x1a744e7843102d6 0x7d4215832d04a6 0x2840ad84b30c2a) (w 0xd3c30a836902b6 0x10ac52b8177055e 0x13418f838502be 0x16fc0d286128143)) (q (w 0x57e2df8a831196 0x22c20bbc9851355 0x8640ac8169062a 0x1f841148a8b0c72) (w 0x1f82129c63d043e 0x864387831b04c6 0x94c0ad88b1043e 0x94e050804d03ea))) (q (q (w 0xa4401480971261 0x3044ef84270846 0xa44014818c855f 0x10c434e80c1084e) (w 0x10ac3f082290fca 0x1f8411f8168831b 0x274a18dc219043e 0x12c426b853b0a3a)) (q (w 0x89410c831b0c96 0x1340fa864f0c8e 0xc6a129c2530142 0x26aa18dc0a103ea) (w 0x4aa1a7c7e11386 0x18a40e78045009e 0xd3a1b4c3150136 0x89410c8369043e))))) (q (q (q (q (w 0xb8a1b4c4b102b6 0x15040d5867d12ba 0xd3c1148263066a 0x12c41b4821f0fc2) (w 0x7d4129815b0636 0x89432542538142 0xc6c32684a71396 0x18f432486470366)) (q (w 0x1360508253009a 0x1a0c36088c90cb9 0x11d424c822e86d3 0x1b1436088470ec6) (w 0xabc34e422f8d86 0x251a157c42b0862 0x10fe36786c913d6 0x263436e851f12ed))) (q (q (w 0x1b4c11782af087e 0x8a418a809b0b82 0x7d43f0834f065a 0x57c0ab831f070a) (w 0x8be2b2852682bf 0x94c0af81651189 0x57e18d804d0142 0x23420c6c18d12c1)) (q (w 0x14fc0c681490936 0x1f941b4843f09ae 0x8a413188b1044a 0x56c10f87e1069e) (w 0x7d4026831b02be 0x284129831f070a 0x1b5c32d404d8bb2 0x29bc17640a18f46)))) (q (q (q (w 0x2afa0c6c72702bf 0x6942664253877e 0x1cdc55842af82fe 0x207c15c8a670e72) (w 0x2218dc21f009a 0xae44ee432d839a 0x7d4026881f043e 0x10cc358404d8636)) (q (w 0x1d7435d42b98c96 0xd3e40a849e8637 0x28f21b4c1a913b1 0x124c4f741f383e6) (w 0x119e1888a6a887f 0x119224cc1010af5 0x23c4ed446589e2 0x15ee0b28a128acf))) (q (q (w 0x22e22ecc23b114d 0x144a145db849a 0x17ce0b289e08bbf 0x26e22bdc5bf0af5) (w 0xcfc43145f58292 0x17de4b883d907de 0x263a0f3c1e702d1 0x1584236846b0496)) (q (w 0x184e1db89928bf3 0x1856187810505dd 0x2230cc20d0ccd 0x84c3334647848e) (w 0x1b72334c04d0c93 0xbd4456467f8862 0x1a2e02686668d0f 0x5e25e80170671)))))) (q (q (q (q (q (w 0x20a219cc165155d 0x18943d546b18856 0x13022fcc3cf0bf2 0xedc1a185510eda) (w 0x2832360c423084e 0x23400446c9848e 0x1b02367c2ed0e4e 0x10ac4b046d3894e)) (q (w 0x1bbe1258a0c8dcb 0xc9a379c0c30e51 0x17642e94701855a 0x9243d9870f895e) (w 0x9243bc877e8e53 0x1db62e185ba8e6f 0xbf447047798cd2 0x91c061877a8f47))) (q (q (w 0x1ce43bb88808f67 0x18d419247398172 0x1fbe24f8a630fc3 0x30421188610ef5) (w 0x10ac34c868f0aca 0x30436948018862 0xc8c17e86888da7 0x233240fc5850aca)) (q (w 0x1b744c6853f0762 0x1c5432a482989ae 0x17d432648478292 0x1b12430c6390c8a) (w 0x17d632e86b70bea 0x11ba362c64705d9 0x55406c48638f6e 0x108c34e40998132)))) (q (q (q (w 0xb72453c42b0862 0x25aa16ec0a30182 0x28c06088950dae 0x22e60e58a649163) (w 0x23160e4824705e5 0x1a32464c14f1651 0x53c34948cb829e 0x211e0a7884691a3)) (q (w 0x116a483c2650265 0x28c358c49f0d62 0x28c40d49318276 0xb7e09d8a5d05be) (w 0x271240dc3ff0265 0x250e1ed833d07da 0xbcc17785191591 0x11f424f4519839a))) (q (q (w 0x251634786550862 0x10c421c81190cb1 0x19a44a28973093e 0x173c1a284768233) (w 0x2d405888c1093e 0x1a643478431117e 0xe4c11b43458d26 0x20842d8854d0782)) (q (w 0x1acc35a89d5060a 0x129c23d880308ef 0x196635686b30d5e 0x1ed421884350872) (w 0xb6413a83451183 0xd163948669006e 0x1ed4218847b0d69 0x4641a2885505ea))))) (q (q (q (q (w 0x1eec32d41198e52 0xd1608c86ab0862 0x152c26e8087046d 0x12042b285870a9a) (w 0x129c24f838d11ca 0x1adc16c82750d72 0x21aa043c6ab0862 0x145442a851d05ea)) (q (w 0x1af41a28087039a 0x1ca425881190d22 0x1b4c33140878cd2 0x10ac21e80ed10c2) (w 0x1b2c4b9849f1262 0x197a08cc6670bea 0x18e432e86630da6 0x24c4215843d01da))) (q (q (w 0x12c428c8973093e 0xd1604387790cd2 0x223228cc8010c7d 0x10ac25386c10182) (w 0x12842b281dc8beb 0x10d429a85f5163a 0xfbc09945f58872 0x279c1ed83f30626)) (q (w 0x5543bd84230766 0x19341d9c0550182 0xecc36a43db800e 0x10ac21e83db0bea) (w 0x21c00387790f6a 0x85c3bc4087868a 0x10f428c4087810e 0x7342a085ba868b)))) (q (q (q (w 0x1a7c39480870962 0x196c4b98b0e810f 0x1abc25384768767 0x10c421a84390d5a) (w 0xf6e4b9849f0942 0x1ed21f9c7b30011 0x19a413a88c1068a 0x14661de8aa888ef)) (q (w 0x21c1f982d908ed 0x11ec0ee84a088ef 0x10d421c854193aa 0x11dc28087b50862) (w 0x21c1f987790a6a 0x17d6462800888ef 0x10d421c86590d1d 0x19a413a87b50862))) (q (q (w 0x21c23b85f505b2 0x1a644cd86948c9b 0xbd436246598d26 0x109c1a186590646) (w 0x22040b587b50856 0x2436482950186 0x19a423b85f50c9a 0x72438740c3810e)) (q (w 0x2a6223bc24905e6 0x1cdc00485df0ac6 0x92417682f508ee 0x1fba061c0870186) (w 0x1e3c2c382ab09ba 0x1aac218864d8aca 0x1a4404386b707e6 0x196606186bd0cd2)))))))) (q (q (q (q (q (q (q (w 0x161c2a684dd046d 0xe342b288e50902 0x1e416c8275093e 0x1b0211bc6b7094e) (w 0x10c44b586ab1556 0x1ae425382370856 0x1adc35e86590bea 0x19a434880870012)) (q (w 0x238432242378186 0x11dc47d873905ea 0x30c3488009046e 0x1ed2043c669010e) (w 0x250c48d40c38862 0xe3600383f9046f 0x1ac211bc8b1046d 0x1ed423d88b101f2))) (q (q (w 0x21c33e80c30d3a 0x11de42b869087f3 0xfe426ec6810cd2 0x11dc3404087810e) (w 0x14c003893e87f3 0x196646b86c488ef 0x152c32a84750c25 0x129c309c7bb093e)) (q (w 0x19a434c86930d2a 0xedc25b84048cbf 0x195423a89930b0e 0x1a3c3dd849f0c26) (w 0xfca309c6990aca 0x184c4f189d10bea 0x159434980870cbe 0x1a522fac6690d32)))) (q (q (q (w 0x16ea309c69310fe 0xf44004861313a2 0x18fc0608423076e 0x10ac218843d0d1e) (w 0x19a434c85650bea 0x2aec17745f5810e 0x11dc177461380a6 0x197e55d84778d8a)) (q (w 0x11ba331c5f5010e 0xfcc24f84750c26 0x184e33185f5010e 0x17d43098abb0cb1) (w 0x70411d8af68c27 0x19663bc82ef05da 0xbcc114854f0d4d 0x11b423783b700a6))) (q (q (w 0xc8c2c285b508ea 0x197c1f9865905ea 0x85c30985f5010e 0xf4400445858ef2) (w 0x1a5420283810d3a 0xedc2a584a7096e 0x161c23a846d08de 0x1a641a28565093e)) (q (w 0x16bc2c543458d26 0x101624f82ad11c2 0x1a2225bc8570d05 0x12dc32685af90ae) (w 0x21c3348585068a 0x129c42b86848beb 0x207c2d784b70a96 0x22b417e8894896f))))) (q (q (q (q (w 0x11b445384750182 0x1a742d784b7076e 0x117c23945af8862 0x10ac218869d0de6) (w 0x11d440f85b088bf 0xe04289846f0a3a 0x1a7437985af0012 0x12c42fa842b0862)) (q (w 0x19a40438585068a 0x221a2c779042e 0x2bac34645858e52 0x19a423683d50b0a) (w 0x29422d7c087068a 0x161417683d51026 0x121c3d543d58492 0x108c22f82dd095e))) (q (q (w 0x10ac218869d079e 0x21c1a283d5093e 0xdc2043c5af08ea 0x108a019c4f70066) (w 0x10ac2188959158a 0x4044b98667093e 0x3f447c42dd81ca 0xf6c35940fd8012)) (q (w 0x10c438a868f0d56 0x19a413a83f301fa 0x1af213ac2d9010e 0xf7408c86910766) (w 0x9d4003810105ba 0x1a7208cc0870cd2 0x9d621888a71162 0x1a4435b864d0d79)))) (q (q (q (w 0x25411b42dd8f6a 0xb7421882750d3a 0x85c04386690232 0x1ed41fc41198ef2) (w 0x42400442378cd2 0xb76242865484eb 0xbf417081b31039 0xb864c4849f05ba)) (q (w 0xb841a2c2170ccd 0xb72170c0e50206 0x3fc4c4849f10ae 0x28e417082dd8012) (w 0x1a5439f865486e3 0xedc1a284b70cf6 0x19a40728ac5114e 0x1a7437980090206))) (q (q (w 0x28e41b8842b0862 0x21c3bc86690232 0x1d3c4be83f28233 0x12c43a780fc86e3) (w 0x10e42a086aa81fb 0xdc407e8431086a 0x4643bc85010a6a 0x127a07ec0870962)) (q (w 0x222c07e43718862 0x46425880870e9e 0x1a7406184dc81fb 0xe321d9c0fd0187) (w 0xeca1c6c3b301fa 0x2404a808d1236 0xb721c6c087071a 0x2216ec4b10e9e)))))) (q (q (q (q (q (w 0x10ac218869d0de6 0x3f41c6874f05ba 0x12c404386690232 0x240278a7281fb) (w 0x9241cb87a9012a 0x46625780fd010e 0x46411b42dd8186 0x22c423d86b0846f)) (q (w 0xb74043838d81ca 0x46611b811909ba 0x8de08c8275010d 0x1a7421882e10011) (w 0x19a40438119046e 0x2542b042378ef2 0x40c2fc42758126 0x8dc1e783970012))) (q (q (w 0x3f4257811904ea 0x25944514119810e 0x1c9c39d831d02ca 0x24028804f0202) (w 0x19a406182378492 0x30e07e8119010e 0x23445386e10b15 0x24c04a855f0ac6)) (q (w 0x3f404380c305bb 0x8de3d982368187 0x8dc26e838d0f69 0x21c07e81190186) (w 0x13c46a40c38cd2 0xe0c28b423780a2 0xcfc0b4852b037e 0x157c13586ff02f2)))) (q (q (q (w 0x23404a828f0526 0x16ec11b80090126 0x4643bc80870186 0x2b0c34e40c381fa) (w 0xb861fa87d6846f 0xf3c2358491067a 0x40c28b8529046e 0x21c0048051009e)) (q (w 0x30c07e81190ef2 0x232c07e808705ba 0xdf445540878cd2 0x3f6312848a8187) (w 0x12743d2838b09bd 0x162c2c6856d0ad6 0xefc593411988f6 0xb7617e8a9e846f))) (q (q (w 0x1f621c6c87313f5 0x109a1d9c2050342 0xc2432943bf8052 0x71c17943d585fa) (w 0xf761e9856087b7 0x42449f424b8496 0xdf423543f9800e 0xdf4084846e88bf)) (q (w 0x117e22f879686fb 0x11ae0d587690b65 0x18943d5876f1045 0xc26184875c896f) (w 0x157226ec92f088d 0x137e2d2878b0ee2 0x13a42a0c1990999 0x255c19a456d9452))))) (q (q (q (q (w 0x16be3a6866c8b0b 0x17d633b873f0ca1 0x109a18dc31b0d71 0x2a5a2fcc023003e) (w 0x51431f4613862a 0x52c31c41458caa 0x1a4417e831a8c73 0x193621587b68637)) (q (w 0x19340a683030c81 0xa8c4894303891a 0x44608888168c9b 0x194e19d833d0915) (w 0xbf423a80f90221 0x1f5c1db82b08cb3 0x1a3432c869e8cbf 0x12b41d280fc8cc7))) (q (q (w 0x196434640fd909a 0x206431b86fc8cb3 0xe841d284fc8c6f 0x1a1611286628d07) (w 0x86c1978b0502d1 0x1f02197c5c10442 0x223a344c005011e 0x196418d469989ea)) (q (w 0x192218dc68508ea 0xedc2ad84a5132a 0x1a8c2d885630562 0xc6c3428475162e) (w 0x11d432f431b8d3e 0x197e18d80fd0ca6 0x2a840d087ad02d1 0xedc1b98159066a)))) (q (q (q (w 0x44422d845d05ea 0x16e407c848d08ea 0x1a7c18d86590cbe 0x1684261855a8637) (w 0x16fc16587748cb3 0x18e60a386388597 0x127a16ec2dd0d19 0x2a242e8465f88c6)) (q (w 0xec439186050abe 0x158c2b58375076e 0xaec3cf82b1093a 0x89408886a50602) (w 0x1aa4351866f01f2 0xfd4334848b0712 0x11d418d842b0cc6 0x16fc18142b18d3e))) (q (q (w 0xc0e0a6849e8577 0x198c18d82bb0561 0x89441486a48563 0x44418081190542) (w 0x1aa4350866f01f2 0x44621586690d3e 0x112408cc3030c81 0x3f408884750856)) (q (w 0x198c15884750636 0xac64b5849e8223 0x127a15dc7dd0c81 0x18e40a243039192) (w 0x1dfc1df8736828b 0xefe07689ac8637 0x15ae32786650cf2 0x195a2e8c82b0cad))))))) (q (q (q (q (q (q (w 0x2c5c2d846399216 0xfd440c84528cc7 0x90c3ec46858ca6 0x1abe529897e8d5b) (w 0x197a358c8531185 0x44433e465f911a 0xbbc35682ec8d67 0x1ad637d861a8d5b)) (q (w 0x74a360c4350789 0x1a32365c05500ba 0x3143bf46d395fa 0x13c53746d58312) (w 0x2bda370c9f9113e 0x1b5437083110626 0x1bce359848d0da6 0x112424583a10d09))) (q (q (w 0x232c379863707ea 0xbb41218aa28c6f 0x24c442c80e505ea 0x19f42dc868d0d52) (w 0xe8432983a509fa 0x12bc31281110916 0x13f646584750c6e 0x255454a80130471)) (q (w 0x1e4428185050982 0xf9447387d7076e 0x127c250842b06be 0x19bc51081ff1262) (w 0x151434686a30d42 0x19020ffc6670afe 0x140e346866f1016 0x11d40ff8685854e)))) (q (q (q (w 0x122c1c486530222 0x18dc257862509fa 0x165a0ffc8cb042e 0x16f434c45978f0e) (w 0x228c2ca85308d33 0xe5c3d485970d32 0x122c1d081ff0492 0x13f42de82170d66)) (q (w 0x1a7c31b84af0c4a 0x17ec121816883ff 0x7fe11281fe89fb 0x14c64298a6f0d61) (w 0x1b4a2cbc31314c1 0x7fc3b646379196 0x1ac620d877e8d33 0x204c0b48a5102fe))) (q (q (w 0x1b5437083110626 0x123433e86990c6e 0xbd42db46998222 0x1bf63ed85310de7) (w 0x166c278827302d1 0xd4c37c81210376 0x1c3e29882ed05d6 0x1bf42ac85530de6)) (q (w 0x1bf623a867d0b76 0xb3c391c02f01c5 0x154c2ac870e8e53 0x13c450080088e1f) (w 0xbcc0b481c7037a 0x1c3c09183110626 0x1be20dec3d30ab2 0x165c29846f986a6))))) (q (q (q (q (w 0x228437e85990df2 0x6f633e85bb037a 0x7c27887d90409 0xd4c0c3842509a2) (w 0x1bf60d085a88b2f 0x14c4189816909e2 0x165e2dc88a10b2e 0x1c3e3518b170a15)) (q (w 0xbb439cc0e508b5 0x15642a9878b156e 0x16e423a8597076e 0x165e10481688aa7) (w 0x14c40c38a0109e2 0x1cfe0bd8adc8e77 0x1cfc0b483130e75 0x154c20684131142))) (q (q (w 0x134a0dec67d037a 0x5a22a9c353030e 0x154c29883131332 0x44433e81bd120a) (w 0x6f6246869903fe 0xbac17781010df5 0x169c167897e8e77 0x159c0e987270aaa)) (q (w 0x1da621188a102d2 0x1da40e086fb02bd 0x130c3ed86e10e76 0x12340de867d0842) (w 0x140a0afc6990222 0x1cee22484c38dc2 0x140a3b4c11d00ed 0x112439d876f8daa)))) (q (q (q (w 0x1a6433e815f0e77 0xbb20afc111091a 0x213c2fc80190ed2 0x17e622485028033) (w 0xe9c53b86d50032 0xfbc2ac848b0742 0x1a6433e815f07a6 0x224a00cc111091a)) (q (w 0x1dbc261415f8742 0x6f433e8019054e 0x186a00cc111091a 0x130e4bf86af000e) (w 0xe84025c04b0345 0x1564004848b05e6 0x19f426183d307de 0xa32261c7290222))) (q (q (w 0x1abe1248a1902fe 0x130c2dc8a4b0b51 0x44433e86af09e2 0x49c09481230bf2) (w 0xc440b486af024a 0x123433e80190626 0x6f434c811103fe 0xd4c0c084d08253)) (q (w 0xc4c0b484f10252 0x44433e80190622 0x169a00cc48d0d32 0x13c44bf85570dda) (w 0x5a427885408253 0xbb417786fb0382 0x130e33e89050e2a 0xc1a9891109a5)))))) (q (q (q (q (q (w 0x1ca409444c38986 0x5a4025800705e6 0x12e18989050d6a 0x241402587e902d1) (w 0x13c4267404b8626 0xc1a981691222 0x49c18981250096 0xe9c1d084c30246)) (q (w 0x5a2025c67d120a 0x1c5435a41238932 0x155c3b4861a824f 0x137c012801b084a) (w 0xd4c36a893709a6 0x119409181270cfa 0xe8402585b9054e 0x12e33e8905074e))) (q (q (w 0x19f402586f30e75 0x6f400c86250916 0x123408884750d32 0x13fa00cc69f03fe) (w 0xd4c0c384d1041a 0x12e33e830f0a62 0x49c17781c11365 0xc3c38a82ed0486)) (q (w 0x7fc329804b0cfa 0x49e24680190222 0x10a41fa80bf08a5 0x11d439c41298fb6) (w 0x194c1a98129076e 0xbb42ac86e2837b 0x44433e830f037a 0x123432983530252)))) (q (q (q (w 0x6f609381ff0032 0xcd40d0874109f9 0x2b5c0e9420d8b72 0xa9c106811d05de) (w 0x49c00186d5037a 0x194c025867d061e 0x640ff848d0222 0x8642c2404b8d3e)) (q (w 0x49e18785bf02b2 0x44400c804b0cfa 0x26343504019891a 0x1aa4025cb170d4a) (w 0x8360ff8019037b 0xf94261c8cb093d 0x2c5c35286a109b2 0x8342bf854508ea))) (q (q (w 0x12bc312848b0712 0x19f409381ff0032 0x66106848d0222 0x49e1d2839b0e55) (w 0x157c12187210c6d 0x122c1f783fb14a2 0x7fe3598019024e 0x2362106c3ef05c1)) (q (w 0x5a41908295005a 0xbd418881250d1a 0x116c00480e505da 0x1f5c1db83d30ab2) (w 0x1f34346402d88ea 0x144c0e6802d0856 0xe941cd852d0a2e 0x1acc246820d0916))))) (q (q (q (q (w 0xb600c80fd0ca6 0xb8613f867104f9 0xb8431d88df0fb9 0x16bc3ad42e191b2) (w 0x8a417086930cda 0x122c1f783fb0abe 0xb42dc82a70d06 0x194c0ff84750cce)) (q (w 0xb52170c01901fa 0x157c267c24302b2 0xa9c24583ef07f6 0xc3c2e089bb0d06) (w 0x7fc359848d05c2 0xb8600c80fd0ca6 0x11d401682a70cbd 0x105c06c402d83fe))) (q (q (w 0x4a422986ff003a 0x116c1db87d70abe 0x39408e81210e2a 0x834187847505da) (w 0x740ab8076823b 0x1f5c418812908a6 0xe8410684b70ab2 0xc3c42a86fb074e)) (q (w 0x194c106848b023a 0xb400c80fd05c2 0x20da08ec48d0d66 0xb5419a80e504d6) (w 0xc3c23a8adf05da 0x16e418784cf0b72 0x1234016811d054e 0xca2016c1ff0d66)))) (q (q (q (w 0xc6c3bf845302fa 0x145c0e683f30f1a 0x122c1d2839b0a5a 0x6407e8653041a) (w 0xfbc1fd8a50823b 0x1dfc01081a28243 0x1a0c296841b0e6e 0x123408e85b915be)) (q (w 0xe6c1d383a10ca6 0x4843ef8a510916 0x1a2c124801901fa 0x8635981ff005a) (w 0x199c016ca2103f1 0x47609385170356 0x122c1cd83a50d66 0x194c00c80fd041a))) (q (q (w 0x7fe16581688253 0xfec450878b14f5 0x49c245887107de 0x4a433e86850b72) (w 0x49e08880190042 0x122c43883fb0ee5 0x6ac016420d8ca6 0xe941cd811c8597)) (q (w 0x44433e8127041a 0x16e400c80fd0042 0x2a5c0b441118252 0xe6c296832f0442) (w 0xfec4508aee823b 0x47608e848b07de 0x1034450822102d1 0xc3c2dc821b023a)))))))))) (q (w 0x1dcc2b981fe823b 0xe6c29681190856 0x1acc4d8811d041a 0x11d409485b90222) (w 0x3f43298021091a 0xfd8032 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(11,257522661627163368079881732167),(12,1094503367144325335),(16,9150679556780054995035),(22,126456051392554),(25,596752388752168830615831494825),(37,131957100691577),(38,12953509935),(52,207175479470407686),(67,9150621010532305518713),(68,8117414157133615882380),(76,6789108968389319221384),(80,981870484633419798),(83,1058470170803527819),(97,67103463585864089290883211),(102,14631256091),(115,3099395317539249807366),(116,1841985993033531402),(119,414381199000559645),(126,8966113035201688289371),(133,981890832444096544),(135,119859250954395),(141,10402136086),(144,1094496219781619895),(145,842272097640358027),(162,105563586494497),(168,4362559517),(175,995408228329308296),(176,222104838832168),(187,5192913425823259307678022973710516),(198,846779546229514374),(199,126456052375686),(202,108807751488354105707528262),(209,594274090083935937877033205900),(215,32340684347767820887670790),(218,66528238559257),(222,136355549888742),(234,8633913992245169733770),(238,35062981316928900679999560),(239,999919527894032538),(242,6899861494274374975636),(243,130304208887976),(245,8117436682278578372756),(247,4462605538907061055616509398958228),(249,16108069005),(270,16174710952),(275,702620369701691418),(277,265742617940451370),(279,544998784414605372),(283,34759827421229969580310534),(284,34456525915544701768908806),(290,1099011913835520147),(293,1094498968694874259),(297,2332699959924212464562009437978630),(314,133605830647955),(338,292766414929133593),(339,14966702233),(343,127008761110697),(344,9150566928847762833440),(347,8191340772507913551894),(348,1080981568514555993),(349,83569058447425),(356,8043627195683594010770),(357,126456052408367),(362,633900260636220797006654996632),(366,133603548422203),(367,6751801097942783492122),(379,102816485294234),(381,1094492919233421465),(385,105563586003032),(388,508965587939500061),(405,119859250430034),(406,1058448728246075526),(409,119859250954322),(412,8929061902373466005673),(418,1974318),(423,85772108267608),(426,1040455773099180166),(433,1094495120403939478),(436,128103306305670),(440,66526628208672),(446,8191345281055344517259),(450,122607827943471),(454,9150679559526753427591),(459,1094498968359362743),(473,6899915548466227757198),(479,50031470288921),(482,34457559077345613054541842),(483,282277532887434866873424109578),(490,102265050898493),(493,842270998598467723),(494,1094498968694833299),(498,36271980932527024283156552),(501,828762948898070675),(504,7859263338288086687922),(507,1117026313419038930),(508,73148203427459771806474379),(510,121508719665298),(513,16643727447),(514,544983937785790489),(543,1094495120471548039),(545,119311441690777),(547,1094495120471548102),(551,136354006221005),(555,50033617797145),(559,8634076146574324023435),(560,981886983817396238),(561,12886147105),(562,9187519004481060266153),(563,102816485187731),(565,842270994638667819),(571,4908892835657731628581331590660230),(583,8966117539351138853014),(588,102815948316811),(597,222109000056931),(609,12885655640),(620,62129655570505),(622,73450766923757856256327884),(626,297139765567851510867276759084),(627,35738154893337),(629,72846304000435343800713352),(636,77380440032896890051510454),(641,12886392984),(643,3948049129371794194446),(652,4243233078744281964594),(657,4464621032526035189812),(659,63779258589244),(662,1058458625931436205),(664,8965964399368870273158),(667,614091710215439258525422248109),(668,526983285789401168),(681,1040455773166362759),(691,103366643605651),(693,9150404801464227528795),(694,9187564043226314096814),(695,1040432130579177622),(699,1121531011081502901),(701,1121529363625943209),(704,544994935586914384),(715,12081029288),(719,1153058410180968617),(725,8228117154419229040793),(727,9150449851754151936057),(731,131957099561020),(738,213856219643910),(739,66528171671602),(740,216055242899462),(741,213308745809960),(742,222652312666118),(743,224851335921670),(744,10469728338),(745,1117026313418735794),(748,8966135536155247419546),(749,77682450086326068823122067),(750,3911169165217732329512),(751,1099011909875818634),(752,846779546028261515),(753,164380478373928),(756,3252563),(758,3285291),(759,17531121683048928624328710),(760,136354072559709),(761,74962366987671961165291689),(762,70728875764892618084179994),(763,599233709365912283561411625098),(765,8633923006042299809964),(766,3099395317538511470598),(767,3252585),(768,218258695880776),(769,222656742391880),(770,224306009833544),(774,3285323),(776,6936818046012461826194),(777,9445854468161525776541),(778,986394433816969373),(780,12953395246),(782,1053958323832209555),(786,133605831188693),(788,1080993118353195178),(789,3763460089243790032902),(790,133605831123122),(791,8966176086144348250251),(792,50032946708506),(793,1842020078498062350),(794,224854490456104),(796,85768014135310),(801,117659959230487),(803,842273747645841542),(804,1581102),(806,69823804902845401920643094),(812,633900564749491321102279524551),(817,131957099757660),(820,1581239),(821,12483526706),(826,1277985),(831,544999334170386519),(834,122608432890030),(835,103911969939548),(836,69521204589670402100715667),(837,12953510062),(854,8965964399368870363290),(856,73450471757835527735664806),(857,1094496220117393594),(864,299615947176828843780154654738),(866,6936818045460759527558),(868,968376736571383955),(869,1053937981793214605),(871,846779546229465222),(873,136352328237088),(874,8966158069546815512711),(875,50031738748950),(876,1094503917638443206),(877,5906235457),(878,544999334170386520),(879,1035947773545725979),(880,8965964399369407144070),(882,14563901472),(883,1058448728514674830),(884,56628540203050),(885,633900563716334017194692632755),(887,1094492919300546707),(888,828762948495417479),(890,50031738748942),(891,58827831894030),(892,1044962121572802695),(893,1094477525801844870),(894,1153058409375531177),(896,66524815818777),(897,544997684231733304),(898,3691192334),(899,8855495625550381531290),(900,35738087784480),(901,1044962122311065775),(902,9445854489604284416153),(903,131957099610154),(904,120407060603014),(905,707150362641645626),(906,102814874558598),(907,3099395317540793450536),(908,106115288629401),(909,1040432131183337622),(910,9445854496201354182809),(911,5192913426124863505728079415009431),(912,12953485487),(913,7969822195093433688212),(914,56826413437437686706446470),(915,103366643826827),(918,1094504467595583658),(919,1040432130981970062),(920,4362338333),(921,842269348726947979),(922,544997684231585830),(924,85218325913682),(926,131957301846188),(927,1121523314097250473),(929,8486484158686758821927),(930,102816753819802),(931,136355885252797),(932,1918659564040838266886),(933,102816283836477),(934,1116998270905163831),(935,129207784136843),(936,129207784038539),(937,66524816007200),(938,96218408665131),(939,8191340775256492564627),(940,517946946456313882),(942,62129588371516),(943,1085496717980688557),(944,1094495120404332698),(945,7584178256),(946,864776894657568827),(947,999917328870465671),(949,8117414164280642871444),(950,136355549790400),(954,1153058408301527209),(955,1035929630799093894),(956,136355549790391),(958,58337054090517623562469515),(959,1094477526070509718),(960,1094477526070542490),(961,869297544030929050),(962,14564253847),(964,8966135555399117086874),(965,1153058410180837545),(966,118209782145162),(967,66528171720760),(968,6107578442),(969,517964540790104090),(970,1099011915513651410),(971,8634076146574324023500),(972,35737886261277),(973,62129588420682),(974,9445602263833815261337),(975,50583642390587),(976,134702725243050),(977,66524816039961),(978,6107512858),(979,3911052058430999183366),(980,1099011914909311159),(981,1117026313418997970),(983,1085497818096238760),(984,47832447057946),(985,69521167570066619963170950),(986,6107627552),(988,126455515504774),(989,5905842205),(990,614090803558139169737283010694),(991,8670987639222433071242),(993,7785513051),(994,100616656593031),(995,9445602263284059447449),(996,6789122479188201341063),(997,48384350666807),(999,16711925953),(1000,16712081630),(1001,73450914529229594131062918),(1002,56221766037669437796352171),(1005,999917878962176135),(1007,74962440756647601322213550),(1008,224854490284064),(1009,100616656699542),(1010,1116994972639232050),(1011,9445854489055267061929),(1012,1121523315976364201),(1013,1121529913046130869),(1014,8966176093294126874824),(1016,1121530463808970968),(1017,136349643137056),(1018,1080992019110232231),(1019,418874352126631976),(1020,8670969634721743126733),(1021,8191340772507713495179),(1022,47832514355250),(1023,1062978719844090060),(1025,6107562016),(1026,869297544366366874),(1027,851278747542053002),(1028,1121528814205984976),(1029,4362526745),(1030,12685050024),(1031,824256600088977543),(1032,136349643145248),(1034,10470228001),(1037,74054823978158554413744268),(1040,4280162597887810429010),(1041,1080993118353596618),(1042,8966198612941531087050),(1043,119856968712225),(1046,103366643630131),(1047,103366642786331),(1048,999917328870269063),(1049,66528171884636),(1050,63779258589276),(1052,1121523315976626377),(1053,9150679564477508780242),(1054,1094504467595583690),(1055,127008761127081),(1056,1085496717980950733),(1057,869298643475431581),(1058,7674768884197953224840),(1059,864793943195303969),(1060,8670969634721742938251),(1061,127008761258150),(1063,8523395679932774531207),(1064,8929066404872709161106),(1065,846779546028187787),(1066,1058449279075721355),(1067,4362559520),(1068,544986136809275424),(1069,1058452027854921882),(1070,999917878961135639),(1071,134704335314994),(1073,8191340768106444947488),(1074,1094477526137757862),(1075,121510733349021),(1076,8560329705972183711912),(1078,101709188136992),(1079,119857237680263),(1080,136903762043084),(1082,136903761952921),(1083,67405547493827958780666004),(1084,1117012564825538592),(1085,8929070911221921120426),(1086,17531343052985563827470346),(1089,77380440032882037784887334),(1090,9445854494553160745144),(1091,9445854495651665469621),(1092,972895730300797011),(1096,9445854489054595702953),(1099,8966176069101918019757),(1100,1094498968963342483),(1101,30238717460505),(1102,14831943740),(1103,1094478076094898330),(1104,1121529911972421813),(1106,819738705199775883),(1108,134702725243034),(1110,66528171753532),(1111,47832447057934),(1113,121510599155912),(1114,1121529913046376658),(1115,1121529913046393045),(1116,1058470171944280203),(1117,851282596369686674),(1118,9445854489054595588249),(1119,517963990832963606),(1123,134706416558269),(1124,12886179873),(1125,1572897),(1126,4464639049123836264488),(1127,74962367014719950362837190),(1128,126456722931745),(1129,116009685147786),(1132,1116992773347090489),(1133,1058448728716075162),(1134,1094503917571096746),(1136,66524816048153),(1137,224854087524358),(1138,66524815990816),(1140,222657211752454),(1141,133605831155925),(1142,1058449279075868826),(1143,1094503917571219669),(1144,1044962122311000233),(1145,1094478076094881962),(1146,8670987648019666911370),(1147,1058470171877130378),(1149,1094478076094660755),(1150,9445602261634590703773),(1151,106115557032093),(1152,102816283992218),(1153,8966176092743431536844),(1154,1121529913046163637),(1155,66497856869826268782346380),(1156,119859249938454),(1158,1121523865061097589),(1159,1103514961828012178),(1160,8191327264457341853834),(1162,105565801308316),(1163,98416425255046),(1164,8966135548799832473746),(1166,1094498968963571890),(1167,1094498968963571893),(1168,18438037404183536125165574),(1169,73450582456316567458594962),(1170,8929066404873044705419),(1171,1040432681274695830),(1172,8523413684433464967302),(1173,73147133372170714242826386),(1174,131957301944492),(1175,1040449725651321031),(1177,517946396499173414),(1178,1116998273120755879),(1179,127008760782983),(1180,8523395679932774949014),(1181,999917328065019993),(1182,1040455769877831815),(1184,1089992620221554834),(1188,8191340768108727459987),(1189,129207784546474),(1190,1094503917571063974),(1191,5906112541),(1192,12886179928),(1193,14630453280),(1194,463901001343385614),(1197,6107578394),(1198,12483526683),(1199,14966014038),(1200,10469703712),(1201,1094503917638443174),(1202,102816753819818),(1203,102816082665626),(1204,1116978479696125980),(1206,833266548525547670),(1207,73450730043779953600913542),(1208,8634076146023963771018),(1209,14631010397),(1210,16241336437),(1212,8486321992267675230262),(1213,9445602263284059644064),(1214,8670987648018593210506),(1216,1085496717980590253),(1217,77380440032895240448180391),(1218,633900564675690833456655663271),(1221,134702725243019),(1224,8228225256203448934566),(1227,1094503917571219657),(1228,1121523315976298665),(1229,517972787932479526),(1230,9445854495102983405748),(1231,136349643120727),(1232,1117015313335664729),(1233,134704335896755),(1234,14362026009),(1235,14362542169),(1236,1103483076057931942),(1239,999914576467411037),(1240,1121502422637977753),(1241,12953485484),(1242,1581236),(1243,65288783476248604570755208),(1245,16175055041),(1246,999919524135018579),(1247,517972787999858726),(1251,101167351849095),(1252,633900564749477784462659281063),(1253,62129588420650),(1254,633900564749477784462659281046),(1255,9150666051479267508390),(1256,9482684926257677164683),(1259,981870491076845706),(1263,968375087236792473),(1265,17181663447),(1267,842273747646120104),(1268,134706416476340),(1270,1099011914909573335),(1273,8670969634171383144587),(1274,6899906535768945041562),(1275,106115422937267),(1276,1094478076094898346),(1277,1094477526137757831),(1278,6899911046515666509959),(1279,1044962121572728967),(1281,96218677297291),(1282,1103498469489172659),(1283,824254950485901447),(1284,102816283992234),(1285,131957167767722),(1286,968375087236792467),(1287,8523238036351483216022),(1288,9187564038827596390553),(1290,517946396499173398),(1291,1121498024323219628),(1292,136901614297260),(1293,1094495120404078731),(1294,824254950418882710),(1295,601711403312841325522302951578),(1296,126456051392551),(1297,828762948898177171),(1298,119857236893723),(1301,837755298705260571),(1302,128650578813027),(1303,47832514355238),(1304,18438037422197935976890374),(1305,67103352950441142341681286),(1306,9482720952853525373111),(1307,35738154885145),(1308,120409073868934),(1309,1099011912090706067),(1311,1819518574713471015),(1313,118207768879242),(1314,9039746868765747503238),(1315,136355885498585),(1316,65894279435249244284600468),(1318,508965588342104111),(1319,136901614207129),(1320,1099011913835569335),(1327,10994736881380385718310),(1329,27381178440),(1331,1040432681274515591),(1332,6863017558368784269427),(1334,842270998598623371),(1336,6936696433977169445003),(1341,132503232176296),(1342,116561924006025),(1343,91812912316438),(1345,1153027619626918041),(1347,9445854495651665551541),(1348,213858702778378),(1350,9445854489603546218649),(1351,544965794837422121),(1352,7584178280),(1356,7785373756),(1357,222654258888719),(1358,9003105606937009897652),(1361,1974452),(1362,517976086736068650),(1363,633900564675690833456655655079),(1368,12953485480),(1370,98409981984790),(1371,103916399558813),(1372,12415672352),(1375,27202970889757340920266758),(1376,66497856824778177679360139),(1378,10133700634),(1379,10469515325),(1381,842269349062525062),(1382,842267148361449518),(1383,9445854496199273054240),(1384,1278045),(1385,10403110944),(1386,119857237360700),(1388,1103484724587069579),(1389,63228026216477),(1392,134702188298408),(1393,1103503417291497651),(1394,77380440032884794013974680),(1395,12885393440),(1396,47834124779545),(1397,12482781216),(1398,100617059377302),(1400,56628540203022),(1401,12214525975),(1402,1040455772226789511),(1403,16174710956),(1404,6899906536868456636566),(1405,136343804370976),(1406,136351656189984),(1407,1062970472097464457),(1411,981870491076804751),(1412,702628068497825824),(1413,66524816048183),(1414,981902378725490711),(1416,12081004711),(1417,9445854495651665453209),(1418,1094478076094881946),(1419,16108044397),(1420,851283145454321692),(1421,136351656190009),(1422,128657491050589),(1423,9187577549626411516057),(1424,1058470169930997930),(1425,986403777450582091),(1430,12080996520),(1431,15637840043),(1432,4243233079294842822703),(1434,1053970413627695142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570460,get4 s2570460 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570460 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28644fd86c90659 0xe941cd85170a5a 0x8435981210916 0x6634f80fd0032) (w 0x8644f804f13f1 0x281a07ec9750d51 0x7a42f0401f803e 0x4ec36b8a2a8223)) (q (w 0x4762de88848233 0x1812090c0550259 0xb42093c4370876 0x26a42d2412984d6) (w 0x8f450641ff856a 0x12841ca853c841b 0x11d43ae4221875e 0xb8605285ce847b))) (q (q (w 0xc6e1f080850bf9 0xca61f4807b0bf9 0xfc00a81931241 0x4f40fe81fb00fa) (w 0xc9c192825b027e 0x33c03d813a802b 0x10c424e407b814a 0xcb61d1851680fb)) (q (w 0x180a197c16509fd 0x1a421cac3b1075e 0x23417943a3917e 0x2444b8408d848e) (w 0xbd411e4091820e 0xe9615f828e847b 0x167a1d3c1070929 0x21d450843e989ea)))) (q (q (q (w 0xfce4b2887a87df 0xfe60e9805307f1 0x74220bc8d90b5d 0x46434041d187f2) (w 0xe643ff40a18142 0x2c6c34641198a26 0x2c5c235870e87f3 0x9bc131855e88a7)) (q (w 0x9be0df8b2084c7 0x11ae10c8a8302d1 0x22245c30f05dd 0x1142246c8a1012a) (w 0x4a42d44451854e 0x25c12841298b42 0x3944168282893b 0xa7c19144b78276))) (q (q (w 0x137e031813c899f 0x2041ef803d0bf9 0x3c31880ef0f3e 0xd7c075813b027a) (w 0x1812075c4a1093e 0x2cb2077c42d085e 0x13f619a81a18342 0x4ea296c4ad11ed)) (q (w 0x12bc1cb4147828e 0x724432818511a6 0x8cc1714541838e 0x15661cc884485c7) (w 0x1c083861d12e1 0x167e05486d68b0b 0x2c1a2d0c1990dcd 0x98427e45af8126))))) (q (q (q (q (w 0x1bc06e45f9866a 0xdac375406f81be 0x9244ce84fb067a 0x1054228461b8476) (w 0x18de1078b2c88a3 0x7e323823b003e 0x1a7231dc73d0231 0x1a9c35186a10a32)) (q (w 0x27dc23145198d3e 0x19412984068ca7 0x94e3dd813f0276 0x11544af86a7134e) (w 0x194c00580a305b2 0x191c12480c5017a 0x197e32380c5092a 0x1914355843304a5))) (q (q (w 0x7c32f866684a7 0x197e5718ae4803f 0x27a41ec83ed0b49 0x3943298ac487db) (w 0x91c11d83ed08da 0x2f4062865f0492 0xfb600f82870c8e 0x197e24f89bd080d)) (q (w 0x118c09d80e5134e 0x28c1f685bf0d3a 0x191c00f80c5017a 0x12cc269851887db) (w 0x173c07746718dce 0x1af2077c0f30f6a 0xebc077425384a6 0x94c40187b50572)))) (q (q (q (w 0x118c09f80650276 0x16f434e86710cce 0xa2c05182d90452 0x2f414389c70016) (w 0x9241f68027018a 0x7e00f85bb0c8e 0x8ec00f87210d15 0x3be1d1868e803f)) (q (w 0x322129c3990659 0x16ea15cc87110ea 0x13d410e432d88a2 0x16f4124823b133a) (w 0x206c5024399850e 0x83c30d43a395c6 0x7c0e382870e5e 0x199c00f806b0732))) (q (q (w 0x27406a86ea87db 0x232408080550256 0x7c0a183350ca6 0x10443fd409d850e) (w 0x1046001810908ee 0x8ec14381a51339 0x107c26944518492 0x46c177447786aa)) (q (w 0x11440b481c10146 0x27604e801f0476 0x114632b87310d19 0x168c1fa836b0659) (w 0x322196c8c70b4a 0x16921b5c2a70926 0xdf423682b913d2 0xc7215cc00306d6)))))) (q (q (q (q (q (w 0x11dc30d8163009a 0x16ec001828b0966 0xa1c1f6809d0476 0xdae1cc8249003e) (w 0x1c1c25888911019 0x27417382e506d6 0xdae124823b0732 0x25cc1b5842b0605)) (q (w 0x274173832d0572 0x91c00f83ed03ea 0x13411d82870492 0xa9c2dd404d87da) (w 0x1341878ae70ca6 0xfb40fa809d05ea 0xbbc02283a2809b 0x1a3457382f5158e))) (q (q (w 0x13400f85bf15a6 0x23240808120813b 0xbd457341218286 0x1a7a173c2ef0573) (w 0x118c573430388f6 0xd3a196c2ef05ea 0xcb4084810112e6 0xcb621585bf0182)) (q (w 0x12c4084874f0a31 0x11b445987fa869f 0xf641a787070a32 0xcb4064844b089a) (w 0xc3c284d10962 0xffc09040c98b72 0x7c5718a05013a 0x27d204ec04d0b7e)))) (q (q (q (w 0xcb64648101034a 0x7c02685bf05ce 0x7c051832d0236 0x169a173c04d0b7e) (w 0x92411482e70192 0x7c1458287048e 0x32604e804d0732 0x254c0a18a491191)) (q (w 0x14640608441013e 0x169c266842b0822 0x6940b442e78966 0x73402982e7065b) (w 0x32417282e90382 0x1342dc85bf013a 0x8ec12382490452 0x7e00f828b050e))) (q (q (w 0x136084810112e5 0x2760e6874f0e0d 0x87415f84f51339 0xa42064c23b0492) (w 0x8ee00f823b142e 0x8ec1428a0f154d 0x114211dc01f0492 0x8ec24c89f71192)) (q (w 0xc9c1c240c98192 0x16e44f180188477 0x3ae23d80ea848f 0xb9e38d8a6d13ad) (w 0x5a21a7c2090ccd 0x10221b5c19b0e8a 0x1f0a1bec433015a 0x131c3fa43998a3e))))) (q (q (q (q (w 0xf6600f82908747 0x174c1c68a390bb1 0x14c43143ed8492 0xfac18880091192) (w 0x1a74218866904d2 0x1e042dd85bd0d52 0x17ca1faca39113e 0x78c1fa8169057a)) (q (w 0x28e42568781113e 0x16f41f686a9010e 0xc4c29b43ed8b76 0x253c0b481890cae) (w 0x27ec05e82b30526 0x9241f683f58f8a 0x1a7421886690d1a 0xfb62dd85bd0d52))) (q (q (w 0x19a4346824907e9 0x195c18986e087eb 0x1a3415e894f02d2 0x19a426144118cd2) (w 0x11ec354869d0862 0x16ec2de83ed0d3e 0x1b8417a88e087db 0x1904219c94f0cae)) (q (w 0x1aa434e843107da 0x19a434685bb0b7a 0x1e0428888628883 0x12bc22b869f020a) (w 0x69c3bf802709a2 0x19a4346815302fa 0x256c34f415393f6 0x414226c3b70897)))) (q (q (q (w 0x9ac3a28a5101ca 0x27ec1c6815305ae 0x19044a786570882 0x1a3434e843107da) (w 0x16ec2de86a90cd2 0xfd423d82ba82a7 0x24441e7842b0d3e 0x31414980290ece)) (q (w 0x1a342de82490006 0xaee0a985bb0cd2 0x19a4346843d0865 0x1044264893a871b) (w 0x277c06085d30526 0x21c1c6864105f6 0x92435481530576 0xa4a043c5bb0b7a))) (q (q (w 0x9242ef8a3b06d6 0x25444f878103c6 0x9c3bf415394a2 0x52c19340278052) (w 0xa543bf80bd0c82 0x52e334868d13f6 0xaee4b281ab03f1 0x5a429b82f50641)) (q (w 0x19a434682950576 0xc8618986568577 0x24444d3894f112e 0xad42ce82c102d2) (w 0x27ec01380030576 0x199c0be816b0d1a 0x19a40a581890306 0x9c2578a34804f))))))) (q (q (q (q (q (q (w 0x9e4fd814b0312 0x220a5c0870ef1 0x16440b48a6d02a6 0x9243bb814b056a) (w 0xc820a5c19b004e 0x244d38021129e 0x12b4264861d084e 0xb040b487a914a2)) (q (w 0x9c15a859d0b22 0x9240a5871b0336 0x52e334868d0512 0x21c0a586690b85) (w 0x2340f185668297 0x1cb42528452811b 0x840e081f10ba6 0x21c0b3808d0012))) (q (q (w 0x9240a5828f004e 0x29140b441538ac6 0x52c147802702a6 0x1d720a9c17f0492) (w 0xa2651c869f08fe 0x2c640fc81ab05e6 0xaee17a86a30d4a 0xc4c17982890cad)) (q (w 0x8417a82bb0382 0x294425688d30d46 0x5ac35282490f52 0xa260c2866702fe) (w 0xbd418988c915cd 0x5a404680090042 0x5fc14481530ae6 0xa3c01380870cd2)))) (q (q (q (w 0x195a010c2490296 0xbcc0728715028e 0x28c334868d0492 0x21c2a087b8810f) (w 0x9240a5828f004e 0x139c34640218042 0x92436782f50cd2 0x78c0b482bd0c82)) (q (w 0xa543678269010e 0x924010877f10ca 0x78c1b54021804e 0xa3c149889f0f02) (w 0x842dd40278492 0x21e2e8869e8043 0xa32046c4310945 0x5f415f814787b2))) (q (q (w 0x54e2df8a868297 0x1eca0bec2b307d5 0x16e41f441e3800a 0x24600380908513) (w 0xca04bc0970d11 0x10fa019c3b5067a 0x4241ed42bb8892 0x17c22180da8643)) (q (w 0x2a0c0ab84fc81b7 0xd961b283a286d7 0x25f21c6c5710cb1 0x14cc3ff43a3813a) (w 0x4645978542876b 0x1a7a08cc94b0a52 0x156c2b184930f86 0x124c3ff851d0796))))) (q (q (q (q (w 0x4bc0a243d9867e 0x2a433941458286 0x6d433943db8c8a 0xfa623d86450d7e) (w 0x8c01483b301bd 0x7605f8425003a 0x1a420c7c18f0bc1 0x2a6435f86730ea6)) (q (w 0x2b5417a830f0242 0x74004818f05ea 0x762498097054e 0x48617a83e90b69) (w 0x20440a182d508c5 0x246400e812107d2 0x158c45b82470b72 0x124c1e5855b07fe))) (q (q (w 0x23ac19e862d012e 0x1a44156858a803b 0x17c423d86451342 0x75204bc4631022) (w 0xd5c01180290006 0x25c15380c1084a 0xcf400e86690492 0x158c31688b711d6)) (q (w 0x124c1ec83cb0ab6 0x15bc53d89ce803b 0xa9c45b80c1030a 0x69c1694029803a) (w 0x1be26681d500de 0x1f9434683d510b1 0x3740a1815512e6 0x1c047806f126a)))) (q (q (q (w 0x23ac15380291232 0xffc45b862d0452 0x124c1ec83cb0ab6 0xfa44084029803a) (w 0xf2c2ad8563116e 0x1be01484630926 0x44c08780430269 0x43e0f7812e812f)) (q (w 0xa423188b71021 0x19143d186808243 0xb5a0c7c38508f6 0x61423b8927034a) (w 0x63c33385530e16 0xa403781210be2 0xa600e88b70926 0x5a40c5821b139d))) (q (q (w 0x7445b8213043e 0xa43348919000a 0x84c15340298796 0x17840bd859680df) (w 0x1bec54c82f50243 0x25cc10881228317 0xbd429385b50d76 0x1bec0c586b90242)) (q (w 0xf2c2ad85630aa6 0xa400e849307b2 0xc3c16a401d8c5a 0x4860a18463102a) (w 0x20420c5cac70d19 0x7415383e90242 0x156c2b180290492 0x16e41e5862d116e)))))) (q (q (q (q (q (w 0x48c43c401d8926 0x1064269892902f6 0x7424987ab0df6 0xa62dc82490242) (w 0x10920c7c1a511e1 0x16920d3c55b0b26 0xb440d3840d0aae 0x16e42658929040e)) (q (w 0x924063846502d2 0xeb43b141d5849a 0xbbc2d780770d46 0xae40ae86a50382) (w 0x7be27489b5102a 0x7bc43482070251 0x1f4c02d81d50826 0xd437d83410246))) (q (q (w 0xa4232883902d2 0x92400e84930b72 0xd610482a68053 0xa9c0c7802902d2) (w 0xc4c09940298052 0x2a455a405b80ba 0x92433784d302d6 0x154c15383530c82)) (q (w 0x39422540298052 0x124c1db89010247 0x134c0cf81690ac2 0xa42b084190996) (w 0x50c09688148053 0xedc066844a83ab 0x7be24980290ac2 0x25cc4648b090fc9)))) (q (q (q (w 0x124c3348667070a 0x4d40a18aea8437 0x15c3338385048e 0x238432040578436) (w 0x169402b82f50d52 0x27c1c285b9081a 0x6241428009003a 0x268c333817f02d2)) (q (w 0x93c2698185054e 0x7bc114841907a6 0x107c14840578052 0x86e26684d30b2a) (w 0x16e420984c70b51 0xab40d384ca855b 0x156c10d828b050a 0x156c0f7801d0afa))) (q (q (w 0x89c35141a780ae 0x86e249867d144a 0x4cc17a814315cd 0x18409681eb044f) (w 0x91c10486670436 0x1840f0852c80c3 0x119441c81690682 0x1c13a808b0f56)) (q (w 0x7bc02b81a71232 0xa600e84930052 0x13ec19d81ed0ffd 0x7cc3ff405782c6) (w 0x11ec1ed406180be 0x124c02b832c825b 0x18dc50540578052 0x7ae401869e834f))))) (q (q (q (q (w 0x7be1d4839f0a25 0x127a0f9c1a11415 0x27c099897303aa 0x1f5412682e505d2) (w 0x16a4215840d0ac2 0x18a41da81ef03e6 0x91c24985b902c6 0x7560d382a7003a)) (q (w 0x246409983b70665 0x1d3c02381f1013e 0x146c28a8007013a 0x7540b48b2d11ee) (w 0x91c02b81a7054e 0x21e2023c493003a 0xed409081ef0266 0xa9c0e182e9013e))) (q (q (w 0x2741d188f7100e 0x15f43d58a9d07a6 0x124c2dc80470ba6 0x5a2023c01d048e) (w 0x1f7c0e180578296 0x9243d488f70012 0x5740d14121813a 0x7bc3a787510266)) (q (w 0x18ec1da81cf0632 0xa9c04f8669048e 0xa4023824b0242 0x282c0f08493003a) (w 0x68e0df8a0a8243 0x28c57681a782d2 0x4841d180470142 0x1d3c08941bf8926)))) (q (q (q (w 0x73e13783188227 0x6fa030c0610265 0x91c04f8061028a 0x73c1258113003a) (w 0x19a409084930746 0x28740d34061808e 0x11c09080610182 0xf4c1268560808f)) (q (w 0x103420c803280c3 0x14ac0b4801d0682 0x124c2dc81190ffe 0x21c437e4033808e) (w 0xd0427b80330f56 0x1ffc2958169003a 0x124c02385b90232 0x11e0cc87e28067))) (q (q (w 0x44e33e88cb10ad 0x4860a180970289 0x51633381130709 0x1dd20d3c6b1072d) (w 0x106c2b087ab050e 0x11c00e85b9082a 0x82411d8666837f 0x91c249809f0242)) (q (w 0x5a401a81e90cd2 0x92c00e8291052a 0x24220e7c1a7037e 0x91c0f486690242) (w 0x27c05181a70926 0x740df81690496 0x1582060c1cf0182 0x1a32090c28b0836)))))))) (q (q (q (q (q (q (q (w 0xa5433481a7864e 0x5a41048144839f 0x48a0a2c1bf0cd2 0x5141cb8027076e) (w 0x30624980c10242 0xa9a089c1130d19 0x167c3204121840e 0x1c8433385f50d3e)) (q (w 0x48440a867d144a 0x30401984930226 0x27c04583dc8243 0x9d42268918813f) (w 0x48e060849301ca 0x1740918227021d 0x86410482a7013e 0x17600e82470242))) (q (q (w 0x12da02dc05b02b9 0x19bc51086410152 0x1e0c18681bb0cce 0xa4123814300b6) (w 0x7404f805d0182 0x1e0c18684fc80b7 0x784177410f8b72 0x16c0f2810f122a)) (q (w 0x7404f805d1202 0x4a43a6832680b7 0xdb41b4866f0d1a 0x7b41d5834100ee) (w 0x21bc02880490086 0x30400e8247021a 0x18402d83ad02c6 0x118c2dc849300ba)))) (q (q (q (w 0x91c0f4876b0432 0x7aa00ec01d013e 0x124c00e821908c6 0x19bc44d8640803b) (w 0x39400e814300bb 0x7601a80c100b6 0x740b4820f054d 0x27e382864080b7)) (q (w 0xa04087c2590471 0x2a409d81218506 0x1940338641029a 0x1a840b88545013e) (w 0xb6410786670cde 0x30400e805b02d2 0x136435b405b8052 0x1a0418082ff0e2e))) (q (q (w 0x1204241851f0a4e 0x6443318b1d08f6 0x2bdc24981690d4a 0x7402d8a9d0ac6) (w 0x7601480330182 0xa60a181311191 0x118a019c14f0d35 0x165c153805d0432)) (q (w 0x9240b482ef01ca 0xc4c48a405b965a 0x16e0b4805b061a 0x5a402d81c31411) (w 0x3060dd8a08813f 0x16e418684fd05d5 0x48c01a84628247 0xa9c02e40358286))))) (q (q (q (q (w 0x240407280350182 0xc9201ac16900b6 0x199c1c2805d958e 0x1b5438a88c905ce) (w 0x124c48080350cd2 0x27c257816900b6 0x2c2c35f4035803a 0x1a7c16e867c80b7)) (q (w 0x27a060c493013f 0xd624980351562 0xd204cc0bb0131 0x88c01a409f841e) (w 0x16e40d285428247 0x5163f9869e8253 0x1aa20aec49308c6 0x1a120c8c6410e02))) (q (q (w 0x260c4c841bf813e 0xa320eac5b90f16 0x7542aa83a50e3e 0x58c00e85b91432) (w 0x118c0c84163806a 0x27c33382a7070a 0x12b409181bf02c6 0x11c01a409f803a)) (q (w 0x107c0d284d0808f 0x12bc01a817f008e 0x760df801d013e 0x7600e821f0069) (w 0x2a6201ac14d0c81 0xac06d404785ea 0x91c1888531026a 0x55400e809b054e)))) (q (q (q (w 0x19040a68144813f 0xcd40a1810a81b7 0xb14215840d04c6 0x124c2dc80db02a6) (w 0x2041e240db803a 0x4e4318845b07be 0x12841af80a108c2 0x1bc06d410b8f6a)) (q (w 0x25cc464810a81b7 0x10042a2849301b6 0x48e57f84428217 0x1a4432d81510d01) (w 0x42e06d84930216 0x546134826d10ed 0x36429783870245 0x1e8452181c901ba))) (q (q (w 0x124c13582711316 0x85c00e8167048e 0x5441644123854e 0x90c091855f07a6) (w 0x48e00e84930216 0xb24134826d01bd 0x157c206841b07a6 0x42c00e84930486)) (q (w 0x25cc0c585b481bf 0x48c03980df0ac6 0x38a039c0db0926 0x38206fc0d9082a) (w 0x9942af840d0836 0x37e00e80df04e2 0x42e00e83d30489 0x1e642b5843d0c7d)))))) (q (q (q (q (q (w 0xac420b849f12d2 0x25cc03980db1192 0x21b42d241238926 0x23242dc855f081a) (w 0x48c00e857301b6 0x5441308ace82a3 0x15cc06d88c90b72 0x124c0918973003a)) (q (w 0xf5412182c882a3 0x42c249815105ea 0x42e00e81230ae6 0x1a4431f83bf0ca9) (w 0x124c039810b0cda 0x16c339407381b6 0x90c06d80c080b7 0x25c09740c1803a))) (q (q (w 0x116c05786c0812f 0x1a7c33786a90c62 0x127c250835f0276 0x4b2091c4010217) (w 0x48c09d80a3013e 0x30418882ed01ca 0x124c00e80730a8a 0xf6c181845a8247)) (q (w 0x10342d282c70276 0x48c2b988a1076e 0x30418882ed01ca 0x124c00e80730b72) (w 0x15cc58f86448247 0x1c2402d8a37052a 0x19cc348868105fa 0x48c249801d01b6)))) (q (q (q (w 0x157c1db832a80b7 0x19f407c810a825b 0x11ec09685450ae6 0x74060840100b6) (w 0x37a02dc1230926 0x15d4135805f14fa 0x304131855f026a 0x16c231809b0286)) (q (w 0x91c00e807301b6 0x27c13480968183 0x30420d83d310ee 0x16c0a184630136) (w 0x91c24980db00e6 0xbec0ae405b803a 0x16c20688870cd2 0x4ca039c5b9003a))) (q (q (w 0x1e3405080550236 0x1bbc14786110146 0x98c2af826b04e2 0x8fc17d846300e6) (w 0x91c00e805b0cd2 0x2c5c29d401d8926 0x11bc4a0847280b7 0x144c0f3851a80e7)) (q (w 0x5f43788008813f 0x1fac27c40a18566 0x72c50140c18ae6 0x19dc3a986cc81b7) (w 0x20bc2a740df8d2a 0x12ea085c3bd0f26 0x1d8400c4017802e 0x1400e896e8247))))) (q (q (q (q (w 0x4ce50e8af8825b 0x5461c583930a11 0x5560cb81930979 0x212a0aec4ad04e9) (w 0x741a689971222 0x23ac5194163895a 0x5f61e5801d0c5a 0x19da08cc8410231)) (q (w 0x6cc374418b92f2 0x65e1b083288323 0x69624983cf1061 0x2c520dfc6fb11b5) (w 0xc2c47941d58616 0x23bc4cb834083c3 0x79e242830883cb 0x1f6a0f4c59b028d))) (q (q (w 0x9449e41eb87ee 0xdbc0d484fe83db 0x7ce05e800883df 0x1bdc3748a9b0955) (w 0x1e5210dca4d0366 0x241a111c5bb0b1e 0x1082113c24f1176 0x744388341071a)) (q (w 0x8ee0e48a0a8473 0xc9a122c1051009 0x80412942478552 0x2a32125c5291012) (w 0x9ca129c5b9058e 0x7243d04263858e 0x98e04d826284d3 0x1c6a136c2c1051d)))) (q (q (q (w 0xb84093426184c2 0xa16334868c84df 0x6ac237823d05dd 0x147c3cd850b06e6) (w 0xa1e4a686a6847b 0x86a0d9c1b30455 0x86e0d982330462 0x1224243887109b9)) (q (w 0xa2e48e86a68463 0x125c21a85230b01 0x15943c785890936 0x8643098168851f) (w 0x1a9a154c5bf043e 0xedc20342ad8ac2 0x1d74591879a8563 0xb464b381688593))) (q (q (w 0xb4e0e482f70b42 0x23ea096c12d0d4d 0x9d42ae862d0e8e 0x8bc34b424d849a) (w 0xb3c3ba42d78d2a 0x50c154881485bb 0x20ec2ba87948553 0x8cc0fb828285c3)) (q (w 0x12b406042e585c6 0xb142df897a8183 0xb142df88fc85cf 0x19f4119866a858b) (w 0x19a417382c50cde 0x10ec11080e6858b 0x2a43dd813b086e 0x1a94073c6570c82))))))) (q (q (q (q (q (q (w 0x50c0ac815b00ce 0x19a4112866f058a 0xbee1e786a6858b 0x1a9a11fc23f0d4d) (w 0x15cc35342438486 0xbfe2ae86a685fb 0x1a9a180c55f0d4d 0x15142bc4309895a)) (q (w 0xc3637d86a68617 0x94218cc5450965 0xf2c35342518a8a 0xcae1e686a68653) (w 0x952196c3d30d4d 0x92435342558a8a 0xcce2a284b08493 0x1a9a1a6c7890d4d))) (q (q (w 0x20ec35343578f56 0xda636c86a686c3 0x1a9a1b6c6250d4d 0x111c353436f907a) (w 0xe4e46786a6871b 0x1a9a1cbc9230d4d 0x13e4353439f923e 0xe9641286a68747)) (q (w 0x24aa1d4c9050d4d 0x151449243b38a8a 0xf2e48186a6878b 0x1a9a1e6c5451309) (w 0x1fb435343cf8ba6 0xf6621f86a687a7 0x1a9a1eec9ed0d4d 0x15142bd43df93f6)))) (q (q (q (w 0xfae45086a687d3 0x1a9a1f6c9190d4d 0x225c35343f59436 0xd8e1b186a687ef) (w 0x1a9a1ffc5db0d4d 0x1fac353440d9132 0x105646e86a68823 0x1a9a0bbc54502ed)) (q (w 0x151419c4417943e 0x9d613a86a68673 0x1a9a00cc0190d4d 0x137435344198d5a) (w 0x3f62a280fc8837 0x17da0e8c54503a1 0x15141f9441f8a8a 0x10862a2887a87e7))) (q (q (w 0x243a0a9c1530d4d 0x15144f444258a8a 0x10fe24686a68867 0x1a9a220c9630d4d) (w 0x151452340218042 0x112e2a28518888f 0x2142013c0270d4d 0xaec353444d8a8a)) (q (w 0x114645a86a68577 0x1a9a039c54500e5 0x7435341238246 0x18603086a6803b) (w 0x1a9a0b1c1630d4d 0x78435341d583aa 0x5760ae86a683c3 0x1a9a0f2c1e50d4d))))) (q (q (q (q (w 0x6fc35342398472 0x5f60be86a6837f 0x1a9a229c62f0d4d 0x151424e4457891e) (w 0x7ae0f586a688c3 0x1a9a111c2230d4d 0x8c435341a5834a 0x93612686a68463)) (q (w 0x1a9a232cb130d4d 0x30435342e185c2 0x172c17c83248183 0x25c223fc29b052e) (w 0x13c560448585f6 0x1236253850a8913 0x123e051871b1619 0x14f224bc4d7137d))) (q (q (w 0x8a4180449989ca 0x126e184823a8603 0x50224ec4310e05 0x52432d414185ca) (w 0x9d4047836285cb 0xc02047c3970516 0xf9c2a542758ac6 0x22c12843018772)) (q (w 0x22e176812f04ca 0x241aa81cb0631 0x1fc4135816884a3 0x846108820b023a) (w 0x6e2135c3d50ec9 0x3e43ac439783b6 0xf9e28e853a8773 0x9ae13583d50cf5)))) (q (q (q (w 0xe8410f8843012d 0x12402c821900ee 0x110c0ab81010206 0xc5418b89b28743) (w 0x1641d0812b07ab 0x32c06a80d70886 0x19a400180c702ae 0xc01780c680b3)) (q (w 0x23fc538402f8cd2 0xc0638157005e 0x1df438c402f8cd2 0x31c0ab802f01c6) (w 0xbe02c86690006 0x31c017809b1369 0x1c8a017c6690006 0xc5c47f811f0e32))) (q (q (w 0xfec18540d582ae 0x25c00c825504e6 0x86419880d302d2 0x10c024815700ee) (w 0x40c08080d5043e 0x32c0638059005e 0xbe2df86690006 0x86403a89b702d1)) (q (w 0x87c017833102ae 0x19a400180c700b2 0xc063821f08d6 0x13d4386402f8cd2) (w 0x33c0cb80d08087 0x27f40a340598722 0xc9a03ac167056a 0x3fc097407784f6)))))) (q (q (q (q (q (w 0x212c1a0409790ce 0x33e570826c8197 0x15a069c8550d89 0xf5c1b0405780ea) (w 0x59411f886881ab 0x5fc12740d78612 0xc2422080d7013e 0x3fe248879681af)) (q (w 0x3a208fc6690cdd 0x18342eb40e9814a 0xe3c02080fb06ee 0x1252097c48d0a1e) (w 0xcb4004417f803a 0x9ee18d8406832f 0xa0c5178039021d 0x1102087c7b1115e))) (q (q (w 0x15941cc430b89e2 0xc5e34d86910d2a 0x159441a814f01bd 0x138c38b40df862e) (w 0xc1c182853b0872 0x8bc28f829f0f1e 0x120c23d8b1d0ce6 0x37e18b80df0902)) (q (w 0x8be14d8033064d 0x8bc0b083950ec5 0x20d418383050ad2 0x17c433c86cd0eba) (w 0x24e206fc31701be 0x8be00e834103ca 0x74211884f032d 0x19cc14f858c832f)))) (q (q (q (w 0xc5e3da86bf0d22 0x26ec18b81430ab1 0x13541c9852906de 0x16641d1431786d2) (w 0x6c17d83170b26 0xda414384290312 0x24dc0b1842b03ca 0x74001884f06a6)) (q (w 0x11f434f401b8612 0x5f41b04163893e 0x5f61848007065a 0x35e127832f01ad) (w 0x35c1e781650f79 0xcec4a5839d0396 0xc241f68329045e 0x35e00d817d0012))) (q (q (w 0x79411783290845 0x29c06b422f803a 0xc242948009073a 0x35e00d817d045e) (w 0x93e18482af02d1 0x1224135c26b15cd 0xbfc3a382710052 0x35c334824f047e)) (q (w 0x7341b780450246 0x240278053038a 0x252c19f801b02fa 0x5a2014c309045e) (w 0x13e18487e90822 0x14e0b481990615 0xbfc11388c904d5 0x103c029815305fa))))) (q (q (q (q (w 0x48c027892907da 0xdfc0e581c5039a 0x6c003874f008a 0xa4184822f1296) (w 0x65c1968222808b 0x7401480450012 0x4c31540298036 0x102c217803901e6)) (q (w 0xef445f813f0276 0x25f43a783c4808b 0x18c07282d2809f 0xa1a029c8af0f62) (w 0x6e00d802506a6 0x742d5836b07e5 0x7618786690b72 0x1082012c14f0d2d))) (q (q (w 0x1c1a06bc3130386 0x73420a830900a2 0x48e0a4866080a3 0x27320bec4930909) (w 0x65e2dc82a70582 0xa0c51f81730b99 0x108a0ccc0b70ffa 0x9d413f41c58176)) (q (w 0x170434642238b16 0x8be2498456844f 0x10a017c007005d 0x124c3ab40438b7a) (w 0x93e33483b2847f 0x35a064c5b90191 0x19a416a40d782ce 0x3ae0a480ea84d7)))) (q (q (q (w 0x1b6c2508479024d 0x9d617d846c84e3 0xc6a047c061011d 0x4c143c3590722) (w 0x1ec4574849f0072 0x2b4203814d0e0a 0x162c2a4827e815b 0xaac2e542af853e)) (q (w 0x23941928327060e 0xbfe09387b485ab 0x34403d800d157d 0x3dc02c407b8072) (w 0x1c1424f84a3001a 0x2a40a680d10276 0x1aa41518640801b 0x34618483ec80b3))) (q (q (w 0x38e167887501c5 0x1344265824b0631 0x5fc108841310e2 0x249a108c4e90926) (w 0x92e0c2847704c2 0x195a06dc0db0f19 0x1b4a0c6cb19031a 0x124c1814261840e)) (q (w 0x18141dd88208547 0x5542d286350ac6 0x5441928327052a 0x200c24f842b06be) (w 0x16e410886a1094e 0xa8c351849302fe 0x10044af82150d1a 0x5a40508b1a82a3))))))))) (q (q (q (q (q (q (q (q (w 0x82c4298129064e 0xeb417a8ac70a3a 0x200c0a288ad1066 0x85434681510d52) (w 0x257c249817f0546 0x1ce447641298802 0x2a640ee82f50776 0x25940b441518a02)) (q (w 0x158c07e82890b4a 0x1ed4215835f02a2 0x72429a83031006 0x5fc09485b90416) (w 0x4a6200895f0926 0x116c01e83c10f4d 0x3c0a8c3030f4a 0x140437a86d70c62))) (q (q (w 0x19f4200895f02fe 0x82e2498129019a 0xdd41dd83c10bf9 0x1ed43d2845b06be) (w 0x3c31883031006 0x257c0bf86f50dae 0x4a4066867d0802 0x4a610586a30926)) (q (w 0x61418c80db124d 0x2ae4249817f0666 0x2baa06dc6690d1a 0x249c41f81690e4a) (w 0x154c17a824b08ee 0x19a43468185064a 0x2ae4346420b81b6 0x5fc2dc83cc8423)))) (q (q (q (w 0x29a210ac1670926 0x124c0bf8215028e 0x4443c6421582ce 0x124c0bf829114d2) (w 0x68c351411182ce 0x1aa4088816b092e 0x124c0bf81cf042a 0x1a8406d81290d4a)) (q (w 0xf9c28a41118416 0x135c24b86a30396 0x272456c8aea8347 0x83400481a30d52) (w 0x5ac0bc818302d2 0x1a94249817f0b72 0x36c334868d0252 0x36e088820b0d42))) (q (q (w 0x4ec03187330199 0x28c0628917027e 0x124c06d8291051a 0x316334868d1572) (w 0x259416181c901bd 0x66c352826102d2 0x36c16681a681b7 0xa0433e80a90c82)) (q (w 0x5ac33782951266 0x6ec023842081b7 0x22242a7404782ce 0x19f436b82330146) (w 0x11241b28563008e 0x257c2dc870d0e3a 0x4a406280db0cde 0x37e200849302fe))))) (q (q (q (q (w 0x19f409d80e51201 0x37c320859f0152 0x314337840112be 0x60e402868c8223) (w 0xa0432b80e5053a 0x66e05483bf0276 0x5a413483030cc5 0x1c3438e819f0ac6)) (q (w 0x257c2dc819b0c82 0x31406d816b0cde 0x1004249817f0252 0x11fc34641118222) (w 0xbd401d85c50f3a 0x3c32b80af0c82 0x1b5c2cf875905c6 0x33449986f501d6))) (q (q (w 0xf403440eb8cfa 0x195c23e81a388ba 0x7d409e86d3003a 0x3ac0cd86410222) (w 0x16e4249817f01b6 0x10044af812902d6 0x31433780af0166 0x1f1c26782d6834f)) (q (w 0x236c176865705ea 0x4ea0e5c0e501da 0x190435481cb034e 0x36c075819b0222) (w 0x4a4062866f02d6 0x124c0bf840112be 0x3b40d141118b72 0x66e32b863908fa)))) (q (q (q (w 0x1c7406f819f15c1 0x66c3e383f90e1a 0x2cc05780a90c82 0x444114828304fa) (w 0x16e40b580db01d6 0x10044af849302fe 0x314337812903ea 0x5a40d4809881b7)) (q (w 0x158c1338425008e 0xa541fc870d0e3a 0x257c249817f0b72 0xc9c06fc01d0802) (w 0x2bc0cd801d0d1a 0x7d4062866f0166 0x632075c40112be 0x26fc3508553117a))) (q (q (w 0x1534252804f0d46 0x112426a8563008e 0x9e41fc870d0e3a 0x3ac03b8327052a) (w 0x66c08a801d0d1a 0x5fc2dc80b3015e 0x7d4200895f0926 0x1d2a023c0c50cde)) (q (w 0x1a34193832501be 0x3940768657003a 0x10044af80470276 0x84c346401d818a) (w 0x19bc00e86411016 0x18c3aa401d818a 0x19f406686f505c6 0x31433780db003a)))))) (q (q (q (q (q (w 0x10044af849302fe 0xbe41238160803b 0x17341c282df054a 0x19c03280a50cde) (w 0x33437a86d70b3e 0x10044af84930cfa 0x7415386410cce 0x240648610808f)) (q (w 0xa540a386c90312 0x11c192832705ea 0x13e00e8667070a 0x127c09d863104dd) (w 0x11f4076806700ca 0xbfa052c6570c72 0x31609d863101d2 0x11642a384a703b9))) (q (q (w 0xd241d7838b032a 0x127c21b843b024e 0x189c30482710606 0x31407988e90b9e) (w 0x542bf806700ca 0x124c0bf804f0d42 0xa9c320840112be 0x51400e8667070a)) (q (w 0x13e00e82a70926 0x9fc114880b0305 0xc3c0ac85f8818b 0xa74346848b100a) (w 0x29409d80e5018a 0x11c027866f0152 0x7433382a70c82 0x762dc840112be)))) (q (q (q (w 0x232a023c96d0521 0x13e00e82a70426 0x18f2052c14d0c9d 0x31617a830f0772) (w 0x192c14a8257051d 0x314112833504d6 0x209c40a81430b72 0x124c0bf86690cde)) (q (w 0x53423182a9014a 0x1d2200ec04f003a 0x1c9a027c1ad0362 0xc5402a812b04ca) (w 0x3162e48606814b 0x1f22064c1410cf9 0x40405240db817e 0xb0c04d80db0012))) (q (q (w 0xd410f81431562 0x2942338168814b 0x62052c219043e 0x4ac0498273088e) (w 0x1c422480970112 0x2ec04c80dd0062 0x111c13940718136 0x1124081801904aa)) (q (w 0x15406e812b026a 0x36c0388009005e 0x5a433482c30136 0x87c0a18035014a) (w 0x87c10c88430432 0x1532017c1490cae 0x232a01aca8f0bba 0x684102402f805e))))) (q (q (q (q (w 0x1c60b9806880ab 0x14ea044c0bb0259 0x14e403e4093919a 0xa842c380930762) (w 0x116a03ec4310b1a 0x24e00e813b10ba 0x266a04bc0ad0f95 0xdda04cc0110026)) (q (w 0x76c0ca8509066e 0xf0c0db82c9068e 0x17b4306856505ea 0x175c17785e90bfe) (w 0x2afc07d81ab0baa 0x1a7c0728115025e 0x15341f183b70cfa 0x2962538551010a))) (q (q (w 0xdcc282889d08e1 0x1a7c0d582ef05ea 0x4fc33488c8815b 0xf0c0cc80b50cde) (w 0x6dc04c85eb0bd2 0x2b428481db0bde 0xf8c1db80e50cfa 0x129c2a68551010a)) (q (w 0x10bc20440a5814a 0x430080b5068e 0xddc239860b12be 0x1234287838f06e6) (w 0xedc34f80e5014a 0x1544042854d07c6 0x10428740a5894e 0x5cc08f403f807e)))) (q (q (q (w 0xd1c31984c11192 0x264565823f0d3a 0x182c30780010016 0xe3c1b9811506ee) (w 0x6ac246850f025e 0x294114808305e6 0x199c07284a7007e 0xa0a005c67d0d3e)) (q (w 0x8cc141403f816e 0x196c4a786908083 0x2b600e8494814b 0x199a05ac2070ccd) (w 0x7434e40bb8376 0x190400e89a481b7 0x37e4b3866681bb 0x16e43a288a90b49))) (q (q (w 0x3ae39f866681d3 0x101207dc8bf0d7d 0x19a4354868d01ba 0x1c2080c66908c6) (w 0x199a038c0f501e2 0xac4111405380a6 0x406080866e81eb 0x1a72088c2d30ccd)) (q (w 0x40400e80dd012e 0x4061578406812f 0x1902093c49b0ccd 0xe4413d4097812e) (w 0x127c1ac80130072 0x128c204813b027e 0x127c14384a28253 0x4ec09f80390026))))))) (q (q (q (q (q (q (w 0x2ac094412b880e 0x1142055c0dd01b6 0x4c03440dd8656 0x4be23180aa825b) (w 0x2ac09782a9012d 0x2e412840978c82 0xa543978a67124e 0x7409f832700c6)) (q (w 0x36a031c185012e 0x2ae449340ab8806 0xa9c14280630146 0x2bcc0944063812e) (w 0x36c0558063025f 0x5d42e685e68157 0xa0c14d8011026b 0x19f411980f1142a))) (q (q (w 0xe425a81f50cde 0x506346813b027e 0x504074c0e905a1 0x16e445e813b01ca) (w 0x7434e8af3012e 0x2ac03182a70856 0x4a434e40ab812e 0x1a7457980ab003a)) (q (w 0x18e465801d00c6 0x2ae077810101f5 0xa9a020c0b70081 0x19fa077c097042e) (w 0x1a9435086a901fa 0x18c07780fb8d3a 0x13cc2bb4101803a 0x5a452782530b4a)))) (q (q (q (w 0x25c2dc83ef10ea 0xa9c08089811082 0xccc00e8495012e 0x2840bb414180c6) (w 0x28604b85b90582 0x1ec445780710081 0x7d433e86a10cde 0x4040a080a10d3a)) (q (w 0xccc00e84951172 0x8ec04b82a700c6 0xccc04b82a70282 0xaf419c407180c6) (w 0xc8400440a1812e 0x125421886a9003e 0x28c05c80bd0252 0x7404b82a70266))) (q (q (w 0x406579813e817b 0x3a609d80e501d1 0x16a4099c16b1669 0x5a4159840303fe) (w 0x50621580970b72 0x1a82023c16b008d 0x18c03880db0282 0x50604b82a70142)) (q (w 0x1a940b48047092d 0x65a023c6a10d46 0x28c02386a9019e 0x3bc06d81410252) (w 0xa9c050806300e2 0xb040bb4047812e 0x59c04b85b90d8e 0x16a40998a688143))))) (q (q (q (q (w 0x10c405084030582 0x3bc04b85b90856 0x2860b3807100c6 0x1b741808603147d) (w 0x129c24b83b1093a 0xe4435086a30d4a 0x1532067c49f0946 0x9b42b18229145a)) (q (w 0x33c35482c1139a 0x28409486a10146 0x1c407780db0b72 0x75c04b82a700c6) (w 0x82405e4047808e 0x25c15380db008e 0xe41108236808f 0x1ec402081730aa2))) (q (q (w 0x19f42538233115e 0x10bc35286a30cde 0x18c07786a1025e 0x74023869d00e2) (w 0x2f61d884a28143 0x1a8c337800b0f61 0x7d405684550d42 0x1c40318097054e)) (q (w 0xb6400e80470d3a 0xb74074400b8142 0x11e04b85b9016e 0x2a031c7cb0856) (w 0x19ba005c2131196 0x2c15340718f62 0x1bc04b400b812e 0x28626b807c80df)))) (q (q (q (w 0x1aa2067cafb0d19 0x100c09440db86e2 0x9a074c69d15e6 0x203c00480b9074e) (w 0x2c00e82490642 0x9e0568097054e 0xfe421880b701e9 0x1a7400586a90cde)) (q (w 0x2e0898027003a 0x1a7404b8047054d 0x4ac0314047803a 0x1a7405b8097054e) (w 0x19bc023842b003a 0x232c089800b004e 0x173c310400b80de 0x9e005876c803b))) (q (q (w 0xd34195815d01a1 0x13aa023c00b0612 0x36c34e406386a2 0x11d4072827480df) (w 0x25e005849f0276 0x16ea056c45f0011 0xd8c34e40b98016 0x4ec072865e81df)) (q (w 0x10e40ee40f58016 0x11ec40187b5086a 0x28c05b80ee8253 0x2b600580ac81df) (w 0x24a036c06d0ccd 0x4ae23d87b50856 0x4be03285c505a9 0x7943ff87e70f5d)))))) (q (q (q (q (q (w 0x16f406083090232 0xbf416385a28183 0x50614d83268267 0x4aa0a2c00b0fa1) (w 0x4ac34e415d81f2 0x1a7c33e80f900e2 0x5de0c489fe82e7 0x106a0bfc82308dd)) (q (w 0x60e19d833d088a 0x30e00581030185 0xf6a081c1930269 0x4d621584490f6a) (w 0xf6a0b9c66902e5 0x158c2d282cd02ba 0x4d421183b70a9e 0x2c05185bf0cd2))) (q (q (w 0x57600587f8826b 0x108c21383c9125d 0x1c440ef418d8016 0x129421185530886) (w 0x19ac2e3854d076e 0x19f411986a901fa 0x6c400e41938016 0x6cc115854d0952)) (q (w 0x199c00ec23301fa 0x2a434e86410326 0x28c05b80af0166 0x64e33e8173096a) (w 0x17242f2801d02e9 0xe407882a10022 0x4fc09d827f0506 0x1aa433e82330326)))) (q (q (q (w 0x1c444b0401d896a 0x8bc214842b06a6 0x2dc34e82fb06c6 0x2c0b9801d0146) (w 0x64e21880f482eb 0x77c21584870835 0x1a7417d809704ea 0x4ec072895d0326)) (q (w 0x740ba86a90016 0x217c211401d82e6 0x25e16684490e3a 0x285407881030505) (w 0x25c32041038466 0x28c05b80a90d3a 0x2c33e82330b7e 0x87c1628168812f))) (q (q (w 0xe400881030432 0x25c09f813b0506 0x7425a867d0466 0x1904224822e8023) (w 0x28c05b80a90d3a 0x60c15b8238812f 0x40e00585bf05f6 0x269c0a988bd1561)) (q (w 0x40c34e80f50856 0x742df8011012e 0x46334866f02e6 0x63200ec33b0185) (w 0xdc2e740978886 0xe241e886050012 0x2cc04b884f0846 0xde00580a3015e))))) (q (q (q (q (w 0x7ea04bc44f03c9 0x9742a640c3809e 0x188437b80c30952 0x1040b7816d11c6) (w 0x32413f813701e2 0x19bc05b84b50466 0x44017869d0cd2 0x1a92020c6490cfa)) (q (w 0x19bc33386a30436 0x2c0bf40c38cd2 0xab446980e08193 0xa0c1408229052a) (w 0xd04425803102d6 0xc241c0837b0796 0xe9400e87be8063 0x53432b86410062))) (q (q (w 0xc2405b81430292 0x11c337802f0d3a 0x19a402080c30022 0x1efc00380d08023) (w 0x1e9422d8373076e 0x33434f83090606 0x4402080c30cd2 0x19f400589bb0426)) (q (w 0x461db8222800f 0x19bc0c8821b0d85 0x199c35180070cd2 0x15341f183c2803b) (w 0x84c00e40318aa2 0xf401d850c803b 0x10609e851f00d2 0x1a7a023c2330269)))) (q (q (q (w 0x33634e80c38256 0x12a2068ca210505 0x188430b803115e2 0x1404078813911c6) (w 0x34405b80b308aa 0x84c3338233003a 0x1aa2018c669000e 0x8645478169058a)) (q (w 0x24cc10f825b0b96 0x288403281ad1512 0xc409e875905c6 0x84c333866901a2) (w 0x2bc2018c233000e 0x1d0c14180f18272 0x199c33480f90dbe 0x1e92081c233000e))) (q (q (w 0x1b4435f822106f2 0x4d4547804e826b 0x24cc305825b008e 0x19434e81f70002) (w 0x1d6417180af0166 0x40c09d813d0f62 0x7428082330062 0x1ba2018c2130cce)) (q (w 0x344350804785b6 0x1902027c0e501de 0x127c23a815d0886 0x1a7411782fb0856) (w 0x4ec3d880a30152 0x3c436f404f809e 0x11c14140d1800e 0x3e436f874301a2)))))))) (q (q (q (q (q (q (q (w 0x332023c0070cd2 0xc402780470f62 0x84c333801d0cd2 0x10e405e401d800e) (w 0x7600e811e8063 0xbc34e80a10d51 0x1a8435286690cde 0x28434e40478f9e)) (q (w 0x1c023801c809f 0xbc02740078016 0x11e00589ba803b 0xd22003c67d000e) (w 0x2dc05980af018a 0x5c40338120809f 0x28609d813f0072 0x1aa402c899f0e05))) (q (q (w 0x4a205ec6a50d42 0x10c44a940c58aca 0x712066c0db0be2 0x109a068c00b07a2) (w 0x2c21140db8016 0x40e00581de81f3 0x1f6a08fc00b0699 0x2c42441218016)) (q (w 0x4d6005884e8253 0x25c209bc00b0ff5 0x2c4f9414d8016 0x5b6005894882a7) (w 0x105a0b7c00b135d 0x2c3bc41738016 0x5fe005845e82eb 0x107a0c6c00b03a1)))) (q (q (q (w 0x2c04841918016 0x64e00585848123 0x1f3a0cbc00b0cbd 0x2c01041998016) (w 0x1ce00580728043 0x8f20cdc00b03d5 0x2c07f419f8016 0x2e005827481ff)) (q (w 0x199a0bcc1790ccd 0x61c33341a18392 0x68e0fa81d2830f 0x199a0d3c2050ccd) (w 0x61433341a9838e 0x6b61018666830b 0x199a035c06b0ccd 0x83c333417b82f6))) (q (q (w 0x6ce10086668363 0x21a20dbc1f50c39 0xf1433341bb83ea 0x71e0fa8928838b) (w 0x78a0e4c7210ccd 0x7d42b641cb83ea 0x74620c8666839f 0x199a0e9c9990ccd)) (q (w 0x7d436541d78aa6 0x77e37c866683bb 0x64a0c6c1f50319 0xc84333419383ea) (w 0x63e0c7866683c7 0x199a0dfc1bf0ccd 0x7d42fd41e58476 0x7d6247866683d7))))) (q (q (q (q (w 0x1a7202ac0550ccd 0x1c08941f7805e 0x153c26a890c800f 0x3e41a183b7097e) (w 0x44e14180a301b6 0x6ea0ffc8f50829 0xc240f78441033a 0x34622480d0833b)) (q (w 0x147c0ddc3070931 0xc9414b81ba83df 0x4720ddc753064e 0x7ba08ec2950856) (w 0x4e402241ef84b6 0x80616c8006808b 0x80e003833303c9 0x784102c61902d1))) (q (q (w 0x1a3400381a1016a 0xc7c01340b58406 0x1b40df40b5816a 0x81e00381bf8222) (w 0x82600389d1037d 0x1a34104810500b9 0x80c05a81990172 0x4140df405d800e)) (q (w 0x2e44e8805d1192 0x1c05a82030332 0x6fe55286a080bb 0x6ac101c6a30d4a) (w 0x82e30a80068413 0x8220dec05d0379 0x11840a6420980ba 0x1c17b82f3038a)))) (q (q (q (w 0x8361208006838b 0x1a107c243000d 0x70c00342138622 0x7360e680068387) (w 0x1a0d0c1a1000d 0x4240034215861a 0x41e08380068213 0x1a082c105000d)) (q (w 0xbac003421785d2 0x88e17780068437 0x1a115c2f1000d 0xbcc003422f85da) (w 0x6e610081b88467 0x1a11bc249000d 0x6a400340bb8176 0x7060e080068353))) (q (q (w 0x1c4a11dc313000d 0x4a4003423d8402 0x6de0db80068253 0x1a11fc855000d) (w 0x1c1c003424190b6 0x4de09b80068487 0x1a123c3a9000d 0x8042f74249849e)) (q (w 0x93e3c180068497 0x1a06fc0df000d 0x279c003425192ca 0x54e0a9800684a7) (w 0x21f212ac9b1000d 0x5b400342578402 0x96e1008a5e82db 0x1a12ec3eb000d)))))) (q (q (q (q (q (w 0xfdc003426193a2 0x99e233800684cb 0x1a134c3ff000d 0x28e4003426b881a) (w 0x9c610083c684df 0x1a0e5c1cb000d 0x1b140034273908e 0x9ee38a800684eb)) (q (w 0x1a0e8c1d1000d 0x108400340a7814e 0x2460488006850f 0x1a144c43f000d) (w 0x122c003428d956e 0xa464028006851f 0x1a0c9c193000d 0x78c00340218042))) (q (q (w 0x52e0a5800683c7 0x1a0a3c147000d 0x1134003401f803e 0x1360268006853b) (w 0x1a150c75f000d 0x42c003406180c2 0x7560ea80068217 0x1a0f0c1e1000d)) (q (w 0x79400342a388a6 0x916122800683cb 0x1a0f4c1e9000d 0xb9c003419f833e) (w 0x9361268006854b 0x1a153c2f7000d 0x7ac00342a987be 0xabe566800683d7)))) (q (q (q (w 0xe5a045c08b000d 0x1d400342b18402 0x49e093800680eb 0x1a02bc057000d) (w 0x80408741118222 0x34e0698006821f 0x1a029c053000d 0x14400340d781ae)) (q (w 0x1e04e800680a3 0x28203dc20100f5 0x764573409d8402 0x2040c585508143) (w 0x92a0c5c0af00fe 0x1a8c0df803b0142 0x4ec0c5813d001e 0x198201dc1c501ca))) (q (q (w 0x41401d86970e62 0x1743248209038a 0x414253819e8077 0x9435188c911a2) (w 0x9602e86490076 0xee145821702f9 0x1a8c0cf84b90d41 0x102c3528013021e)) (q (w 0x22bc072814d076e 0x1a7433780b70f62 0x17425781a90076 0x66c004403b804a) (w 0x5fa050c2fb011e 0xbec050857d06da 0x38a050c39f07ba 0x4941c6816906ce))))) (q (q (q (q (w 0x3fc43883410476 0x40c00180c707fa 0x88c0be83630016 0x1b941ec40e385f6) (w 0x38c0828109042a 0xa2c1cf80a101ba 0x9402e84af011e 0x72415c408f8076)) (q (w 0x1cc432840a18446 0x43e3d880ff8cda 0x28407281050c92 0x23c07482470d3a) (w 0x9402e84af0076 0x2ec0ea82048077 0x23c0828656811f 0x232c012803b0292))) (q (q (w 0x7432e40a18076 0x82c0a481230cca 0x1a3414f827e8247 0x41411980b70452) (w 0x28409180331192 0xce01d866f03ee 0x2ec050c1b102d1 0x282092c2470247)) (q (w 0x232408282230476 0xcc12381250c92 0x17425780250076 0x195c0f386a2804b) (w 0xafc0bc81468067 0xad40d98a228077 0x2ec02b82af02d2 0x17601281bd0076)))) (q (q (q (w 0x41c004834f00ad 0x6f402e823303c6 0xd3c129405d804a 0x6f401d805d024b) (w 0x195a012c345004a 0x794025405d851e 0x9a025c6a90666 0x7da013c04b011e)) (q (w 0xa9c0e4404b817a 0x133c346408f804e 0xbd4354866f011e 0x232a047c0270446) (w 0x9c047814900ba 0x2cc0578040804f 0x1a9433786a30276 0x9e01380e5016a))) (q (q (w 0x1aa4352801d0d41 0x9c020c66f003b 0x13c3118194804f 0x136c00b405d9512) (w 0x76412f856904ae 0x1a8c2db85b1094e 0x7941d786a1162e 0x3dc23d88030666)) (q (w 0x100409586a5002f 0x3dc096840a811f 0xef405b88af01e6 0x80c047869d00e2) (w 0x254c34f880306be 0x23e19981e50cde 0x394088806b040d 0x94047869f0256))))))) (q (q (q (q (w 0x2cc029869c8167 0x2c5c1f240538cde 0x200c23d835f075e 0x15fc352869f0f6a) (w 0x9c012808f00a6 0x9c32488ca804f 0x14e3a9868c804f 0x5d2013c345004d)) (q (w 0x792047c027068a 0x39411540b3828a 0x51a05ac1ab05ea 0x2ec0d68169056a) (w 0x136400b403b8076 0x100458b82030256 0x1e4a00bc6a10d3e 0x80c11485b7016a))) (q (q (w 0x1a7c34e844b0606 0x2cc01286a5002e 0x232c1a2808f0666 0x9c01080270cd2) (w 0x9623e8792802f 0x68415783d10299 0x37c58881a6804f 0xa94102408f854e)) (q (w 0x6c409240b38176 0x4f4007813a816b 0x2f64e58694801f 0x5c15781d70321) (w 0x37e0d083190352 0x2dc0fa80250ca1 0x19d2012c69d0276 0x19242e140f3820a)))) (q (q (q (w 0x69a07bc3450172 0x3fa036c18700da 0xe403440ff816e 0x3fc205813b0026) (w 0x9c1db869d0202 0x16fc03c81a9029a 0x5a415780b904ce 0x5c07b831903a6)) (q (w 0x24a009c1a10176 0x9e34f842b01da 0x3b434f406982c6 0x4c4b98069004a) (w 0xabc10682670cae 0x68418c81d302d2 0x4e05d801701ee 0x16e0d0805b0d49))) (q (q (w 0xef435c8a910d75 0xd0c33780b70816 0x134c06f869d09aa 0x140c381d7099a) (w 0x160d08319002e 0x74c0b482671191 0x2ec00b81a10632 0x4c07b81430166)) (w 0x2c005055e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(2,8855256904531346087982),(3,131957167767691),(5,990912328974418034),(6,409875948360884249),(7,2147696647),(8,36574212297353739012333590),(10,35737282281486),(11,1884206),(12,121510666362994),(13,1058472920454586482),(14,1117024664418705441),(15,136901480046743),(16,1499250),(18,38385880473476391400928587658125639706),(19,8043748740640756989981),(20,1058472920454709362),(22,126456051392554),(23,1761313),(24,66528037380128),(25,128653330358337),(26,20106926480519125504680028174729732140),(27,4685778901470669912730818713149463),(29,1121496924005982254),(31,47832447205414),(32,1117024664419745825),(33,9187564034427402395801),(34,34760380859587022515560463),(35,1974465),(37,9150666050924544712737),(38,10403012701),(39,324298209524637706),(40,1080993118688469106),(41,105561236889632),(42,833264898251276334),(43,136901479989383),(44,136349642858551),(45,131952871800878),(46,297139463151911147126441304074),(48,124259243548786),(49,72846304000435343800205447),(52,981902922441031709),(53,9597706286),(54,127005002620974),(55,136353803894816),(56,100061396860954),(57,8080637785666051260531),(58,136901480063111),(59,292764214966353943),(61,1825634758701706757424795370045455),(62,544997684298833975),(67,14631010386),(68,1035946122064060530),(69,66497856874319423049252979),(70,66526292607008),(71,93468824289326),(72,128657558528147),(75,9150643533480527052914),(76,517972787932028935),(78,4206321549807121072150),(79,1058470170803470504),(80,12081004590),(82,981890282352754776),(83,129207784521867),(85,5030577388247358108008081149845526),(86,8634067138824708964486),(90,12282388526),(92,256),(93,11611234350),(94,8633940979753509453866),(96,9187564045425673191538),(97,119861196095514),(98,4464630041374624538656),(100,8855495625552529277082),(101,1040455772965273766),(102,136354072289312),(103,136352327196704),(104,1121516718168154259),(105,8670816491989286207622),(106,614089292400828640248531665010),(107,1058445979601313907),(109,118761685827734),(110,1121520566727778418),(113,338960121814511499895195946880787280969842),(115,5756068760266838638598),(116,136353804632096),(117,1121523314097201198),(119,986372988440338455),(120,463901001343262743),(121,14698111009),(122,986336702744494102),(123,2031662),(124,118761685926038),(125,1117024664420008051),(126,16643956851),(129,120410617782426),(130,14698127515),(131,14698111123),(132,14698111115),(133,6936498252499659743319),(135,7084369465204394950682),(137,5050854846392788943917650935169062),(140,9445818462457271263412),(141,10402136086),(142,1121528813869277241),(143,1017933926604423282),(144,118761685926023),(145,12080996398),(147,1080993118688264238),(148,129207382007947),(149,118203607154714),(151,36572404331758890657112070),(153,9445854489602002460786),(154,1040450275608019079),(155,120410617757835),(160,35737819226144),(162,2040049),(163,136901547188390),(165,136901479964807),(168,539776617656859333420493430790),(169,129207314825355),(170,56631425966121),(174,1058466873409683661),(175,995408228329308296),(176,222104838832168),(182,120410080772243),(183,115459191160925),(185,72544220132991775053922418),(186,16644964535),(187,1044962121572868231),(189,127004935774254),(190,8634062633022300176498),(193,9187519000632232583282),(194,127005875298350),(195,127004801294382),(198,70730241085224981237751855),(199,127008760995886),(200,70730241085215083955568755),(201,128657558495279),(203,8080367507011749019670),(204,2040001),(206,614090803705735640322612805679),(208,15771983918),(209,1053936882281431087),(210,986406525491798130),(211,93469629595694),(215,32340684347767820887670790),(216,1384494),(218,66528238559257),(219,128657021624367),(220,1342130966025822218),(221,4169450605497570222112),(224,11611234443),(225,15772000427),(227,8523413684433464639535),(229,1035946124077326383),(230,15771984011),(231,9187564043226314096687),(232,846769099258085422),(233,1121523315976249390),(234,106115020046450),(235,1040455773166034990),(238,1053936331586117679),(239,1044962121572474926),(240,106115020177522),(244,1157562009069740198),(245,1053945678844493871),(246,127008760848519),(247,36271944034540773184086073),(249,824242854582960266),(251,704545),(255,71032915316054891789631602),(257,1080992568865349674),(261,120409476645021),(263,12148170866),(264,12886417440),(265,12685058205),(266,98415552807026),(267,12013887643),(269,12617924778),(270,16174710952),(272,7583932448),(273,12617859226),(275,17248952384),(277,103366039781530),(279,12617924762),(280,75264155662188648540119154),(281,11946770586),(283,12282388594),(284,633900564269749862850587328626),(286,86322065752154),(287,129205234016395),(288,129205569691802),(289,1080993118353178778),(290,120409476710557),(291,136904365744242),(292,869288196906827891),(294,136354609651826),(295,106114483306650),(296,12416622762),(298,136902150955161),(301,1342130966227157030),(302,136903292002418),(304,1157554312287314059),(305,75264635128894884081279129),(306,1058449278807416946),(308,9482684920207946965106),(309,124259511984242),(310,1121496924475826326),(311,14698111110),(312,34457706651298199509360650),(313,105563519238177),(314,846777345595490438),(317,10537361542),(322,1499200),(323,846776797584769139),(324,9187293785461324038258),(325,1017933926738837618),(326,12684951709),(327,106114281873562),(328,106114818744474),(334,819748601005752435),(336,132506923581613),(337,1058466321237368946),(338,136902151151776),(339,12148097178),(340,101167351783538),(342,124258908258418),(343,94018043166766),(344,1342132619454013450),(349,9187464955233519591538),(354,9187347842948959428623),(357,126456052408367),(368,9150643533480057020530),(370,119857237147681),(381,120410953375858),(382,136905640812658),(385,1785949),(388,129208120270962),(396,15705333875),(404,118211795902578),(405,120410819158130),(409,15436898419),(423,1417262),(426,1040455773099180166),(427,1117016966630621298),(433,986406526230118514),(446,47833453879321),(474,8855495625552462184620),(479,50031470288921),(489,8671014676764995158130),(490,12953559197),(492,986407080079450226),(500,1121523313761656947),(504,7859263338288086687922),(506,986406527370879090),(537,134704335847539),(544,1058473471284396146),(545,119311441690777),(561,12886147105),(562,9445854480805909438578),(582,517973337956999210),(623,9596829722),(641,12886392984),(643,3948049129371794194446),(739,66528171671602),(743,224851335921670),(744,10469728338),(753,164380478373928),(769,222656742391880),(770,224306009833544),(794,224854490456104),(801,117659959230487),(804,1581102),(806,69823804902845401920643094),(820,1581239),(826,1277985),(835,103911969939548),(873,136352328237088),(878,544999334170386520),(884,56628540203050),(920,4362338333),(922,544997684231585830),(932,1918659564040838266886),(937,66524816007200),(942,62129588371516),(945,7584178256),(967,66528171720760),(968,6107578442),(984,47832447057946),(989,5905842205),(994,100616656593031),(1008,224854490284064),(1019,418874352126631976),(1030,12685050024),(1034,10470228001),(1049,66528171884636),(1050,63779258589276),(1056,1085496717980950733),(1061,127008761258150),(1075,121510733349021),(1080,136903762043084),(1089,77380440032882037784887334),(1106,819738705199775883),(1111,47832447057934),(1124,12886179873),(1125,1572897),(1174,131957301944492),(1189,129207784546474),(1192,12886179928),(1194,463901001343385614),(1200,10469703712),(1209,14631010397),(1229,517972787932479526),(1235,14362542169),(1241,12953485484),(1242,1581236),(1296,126456051392551),(1304,18438037422197935976890374),(1319,136901614207129),(1329,27381178440),(1343,91812912316438),(1357,222654258888719),(1361,1974452),(1368,12953485480),(1379,10469515325),(1384,1278045),(1389,63228026216477),(1402,1040455772226789511),(1405,136343804370976),(1406,136351656189984),(1419,16108044397),(1432,4243233079294842822703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570460 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x75c009c10f0d39 0xc640828107055e 0x2e42df80e50342 0x1e607b8017000a) (w 0x61c26684d500b5 0x9202dc1a10632 0x9ec32b897300d2 0x85c072807900b6)) (q (w 0x362012c017000a 0x293c015809b03da 0x50c464846304f6 0x1405c85bf004a) (w 0x2ec18c81d302d2 0x1607b80170342 0xa9c0d8834f02d1 0x35c0504025800a))) (q (q (w 0xfe01f866e80b7 0x30a034c1090011 0x1ec434e807981ca 0x9413780e50cde) (w 0x66402d88c8804b 0x8ac114803e80b7 0xfe0fb816b051a 0xfc049c6491191)) (q (w 0x16c18c818f06aa 0x140368025005e 0x9ca01fc01701ee 0x1403680250332) (w 0x24a02dc01701ee 0x1b4012803f04f6 0xa9a012c017000a 0x16012800500b6)))) (q (q (q (w 0x23c119806b0429 0x2032012c0050246 0x23c012802301d6 0x5c07b81230446) (w 0x1240bd81a68047 0xc7410d821502d2 0x66413d834f002e 0x14091802301ee)) (q (w 0x8e00b812300da 0x49c19280bd0d2d 0xa9c0d581d105ea 0x129400b81650332) (w 0x1407b8023048e 0x10ac22d80a4804b 0x9440d384c50b4e 0xabc1378049009a))) (q (q (w 0x5c0cc828904f6 0x3941db82fd048e 0x14fa01fc25d012a 0xd0402f83ab075a) (w 0xca400c84d509de 0xe1c07b86a503be 0xfc2024c0170006 0x41402483d70422)) (q (w 0x59c297820f0426 0x49c012803f012a 0x3dc0cc802304ba 0x4a024c005002e) (w 0xc024810d05f6 0x940728095007e 0x3dc011825d0332 0x84c1314013800a))))) (q (q (q (q (w 0xbf4009867508c6 0x140cc8023041e 0x1607b814501ee 0x5c0c280b50525) (w 0x118c1924013800a 0x4c00f822b05ea 0xec16082850cd2 0x6140a382b500aa)) (q (w 0x4e002801701ee 0xb04334846309bd 0xad402a801301ca 0x140c280f7028e) (w 0x70c4d94005802e 0x26ca009c1ab0406 0x1d7435240178482 0x6dc17a86a302de))) (q (q (w 0x5c1478287053a 0x2aa009c0050026 0x1a6c3368431016e 0x3c409e40178d3a) (w 0x6ac111401f827e 0x7642f1825a8047 0x76c2f182b0804b 0xfe51883248077)) (q (w 0xc9417a80230059 0xa5c13e40238d1a 0x8c0024049845a 0x6ac11940238026) (w 0x5c414182290dd2 0x7dc0a780b70d26 0x4c01180050cde 0x8e16780428027)))) (q (q (q (w 0x1aa402980470025 0xf43a440438cde 0x123428780990a42 0x21c4089403d92aa) (w 0xa0c14a80b70d3a 0x136002817104fa 0x36c21983431105 0x2dc34e887101f2)) (q (w 0x14e00281710146 0x664346829b007d 0x8b411a801f00ce 0x16f40298281009a) (w 0x464350800502e2 0xccc00980430b7a 0x5540d7803c807f 0xa04141808304b2))) (q (q (w 0x266c1ae805d0276 0x19435184a71662 0x14d40b8801f00ce 0xfc35080050afe) (w 0xf633780130086 0xf400982251195 0xf841c886028027 0x14ec419861f09c2)) (q (w 0x153429284a90a7a 0xd62b285c7006a 0x1400982cb054d 0xa6c01281f88027) (w 0x13a012c325064e 0xd6c027403d86ba 0x3f435486dd0e6a 0x1a840b882c50d4a)))))) (q (q (q (q (q (w 0x11c09e80650276 0x19bc002801301ca 0x514354403f936a 0x3c00f868d025e) (w 0x394002813b015e 0x19bc01f80130d42 0x504182803a803f 0x1b0c19281bb005a)) (q (w 0x28c2016c5010d26 0x1a3402483250282 0x2bc032802d02e2 0x39409d800f027a) (w 0x1400f803f0026 0xf44cd400f8cde 0x1a840b886a31662 0x3c09e80650276))) (q (q (w 0x19bc002801301ca 0x1dc14b8a30801f 0x1a3419383250282 0x4e033813b015e) (w 0x145a00fc07703f9 0x1a32016c381039a 0x22bc34e403b8332 0x1400f813e807b)) (q (w 0x2201dc03b003f 0x3e41e88249039a 0x9e401a403f826a 0x1a94021c78f0532) (w 0x1a3401f842b0d52 0x4fc051813d01ca 0xf40028501096a 0xa4201ec00f0076)))) (q (q (q (w 0x1aa42e385d10452 0xfe07c83b70d3e 0xfc21580430d51 0x39409f80a30a02) (w 0x31435d403f827a 0x1a74346803f0da2 0x12d401e813f016e 0x3c01d80050a02)) (q (w 0x1a3201dc03b15fa 0x7e00f803b008e 0x2a6c13b80850a9d 0xa5c2d68161004a) (w 0xc9c19285250536 0x12d435280130376 0x6640a280138d1a 0x3c0028501003e))) (q (q (w 0x8bc5688686804b 0xa6401a403b8522 0x39401d822904fe 0x1a7a01ac5010276) (w 0x4ac2158435006e 0x190401a81390086 0x140425a8031036a 0x1a7405b8034806f)) (q (w 0x12d43528013006e 0x1aa407e8501001e 0x4e00f8005004a 0x9400fc047019d) (w 0x6ac0fd40138026 0x21a012c1930492 0x3e412a8025076e 0x190400a84490d1a))))) (q (q (q (q (w 0x28c054869d01ca 0x1409f88af027a 0xa944da40258026 0x56c0ac80e6806b) (w 0x2c5c0dd868d006a 0x12d401280670d4a 0x960098005001e 0xde09881dd0445)) (q (w 0xbd432b81570115 0x20cc2d98475022e 0x3f4354868d0c82 0x4f405480e5162e) (w 0x22a01dcafd027e 0x39408b865702b2 0x298a01ec2f508ea 0x4ec05785cf0062))) (q (q (w 0x1a940338065007a 0x20cc07e85b3019e 0x9401d86a9162e 0x7a012c0050026) (w 0xc640078025039e 0x3e3378013000a 0x24b2009c27b01a5 0x734016822303e2)) (q (w 0x5da00fc1290212 0x9605c818903d2 0x4140a3818904e9 0xc9432b829505ea) (w 0x19a43468731064e 0x19a42e1801f001e 0x2b1a00fc00f0172 0x1a3419282f50026)))) (q (q (q (w 0x19a42e180250cd2 0x542009c00f0172 0x88434f8067008a 0x1a7434686a5002a) (w 0x14334801f0026 0x4e00784b50a02 0x21c41c184690241 0x27c0e182431296)) (q (w 0x240a5807500ae 0x4c0e58333000e 0x3c0ba800f000a 0x4058813a800f) (w 0x6e411185eb01ca 0x19c0fc81ab03b2 0x1a7400a816b00ca 0xc9414a82f5028e))) (q (q (w 0x19a43468501064e 0x3ec003800f000a 0xc92000c013000e 0x1e351832703de) (w 0x3c33484b50d1a 0x1812009c57f0002 0x1fdc31a88350ad2 0x129c11083b102aa)) (q (w 0x1a8c19383250ec6 0x19a4009868d0d42 0x1fda009c001001e 0xc9401888350556) (w 0x1aa407e86a3064e 0x3c00986690d1a 0x60a286a50002 0x4bc04280830b8d))))))) (q (q (q (q (q (q (w 0x4e09f813b00ce 0x7e03f80810a9d 0x7c00a8067025d 0x19a434680050026) (w 0x3c00086a90aca 0x40cc88ca8003 0x14440b68072801f 0xa0c433816b1096)) (q (w 0x82c1ea82290116 0xbc0a18105048a 0x2dc34686750cde 0x4e00081f70cde) (w 0x195a00ac02f002d 0x5e0fb82e515b6 0x3f434f83030215 0x5400b83d503ee))) (q (q (w 0x3c0008013002b 0x2ac2007c001029e 0x50c34682a507d2 0x7040c640138002) (w 0x64c082820b0322 0x3c017868d0cea 0x2ac2007c0050002 0x5200bc143054a)) (q (w 0x53c000800f0026 0x232c000400f8002 0x50c01a801c8027 0x89400780010cde) (w 0x40a782850026 0x3e10f80168003 0xc240148061018d 0x401040138036)))) (q (q (q (w 0x5a427683d2802b 0xa841ab82e1067a 0x2a404e40178612 0x5f404888a4803b) (w 0x54281401f86c6 0x19341a1837c804b 0x2bd40b4402d8612 0xdec0e180090682)) (q (w 0x90c123826b023e 0x418480510192 0xcec27883d28063 0x91c0e183b502d2) (w 0xc2402881ff0612 0xf6078812a8077 0x4002809d0d41 0x19bc000802c807f))) (q (q (w 0x1a7432186a90c82 0x19a400081990026 0x400e4013804a 0x4c3508641000a) (w 0x4e01286690cde 0x19a4000811b003d 0x195a009c013004a 0x1a7c01a8159077e)) (q (w 0x1a744d380f4803b 0x2a4012801d0026 0x94334866f0c82 0x4ec3dd807a8027) (w 0x2a421e800d027e 0x4c32086a900b2 0x3601286690cde 0x12009c1e102d1))))) (q (q (q (q (w 0x8e200ec001013a 0x40c182fb0206 0xb60e0824e803f 0x47c1bd81810195) (w 0x414107817302d2 0x41848025048a 0xed419f80d48087 0xc2412680090086)) (q (w 0x8fc006802f0002 0x19bc025802507aa 0x3c10c82250cd2 0x3e012800d102a) (w 0x3c0f5820f1365 0x8641ea8001000a 0x36012800d102a 0xa2c00d81530429))) (q (q (w 0x3e000830905f6 0xbec06881530011 0x96000800d0576 0xbec0a983d90011) (w 0x2dc01f402f8002 0x1c2022c69d0087 0x9434e803101ca 0x126022866e8063)) (q (w 0x2e42e18031004a 0x1a342de8afa804b 0x29a018c0b9004a 0x18c1a0404b8702) (w 0x2400b802b0656 0x19e404683ad0096 0x9ac420869d0062 0x4184800f012e)))) (q (q (q (w 0x2e401285bd001a 0x10ac0828950802f 0x2405f812106c6 0x3400082fb0112) (w 0x5c07480b904c2 0x5e05c80250b7a 0x8dc00681f304d9 0x89a012c5c30002)) (q (w 0x5a413282f50646 0xaa43e282950566 0x9a415180250012 0x3400080b9002e) (w 0xfc07880c2802f 0x9633780050d42 0x18400440318092 0x12e00083090036))) (q (q (w 0x5c00080510076 0xec00b80248077 0x9401d8048804b 0xf400e40258da6) (w 0x7600286c70d7e 0x302012c0150049 0x119410e403b8002 0x400684490046)) (q (w 0xec02280250b7a 0x8e3378017004a 0x8a42768a7f0881 0x107417082ad02d2) (w 0xa400d80a3038e 0x418482a1000a 0xa6066869c8037 0x8c01280170036)))))) (q (q (q (q (q (w 0x1d4c00e401b8cde 0x5c346866f008a 0x401080230036 0x1a400f40179196) (w 0x400682bb01a2 0x8c4005401b8b7a 0x1a92005c1050002 0x47407a401d8066)) (q (w 0x6c34e80b7064e 0x1f84304401b803a 0x9c4033840b0696 0x10bc216829b0072) (w 0x65c193813b027e 0x45425a84550002 0x4140778005020a 0x6c005869d0002))) (q (q (w 0x4dc1cd84908017 0x3441458215015a 0x37400682bb05f6 0xfd4071401b8002) (w 0xa2c00d823d042a 0x115400682bb01a2 0x425780dd048e 0x5c346800b008a)) (q (w 0x13a40998aa28017 0x6e00680010b7a 0x1a92005c00b0cdd 0x5c25a857f000e) (w 0x141a003c01b0d1a 0x288426087910272 0x1a8434f86a30186 0x36c07c8343076e)))) (q (q (q (w 0x34224803f0146 0x2c0038017000a 0x33c3378007008a 0x1e46580150cde) (w 0x7dc03e85831069 0x56c19880e08017 0x11c0ce80b9001a 0x1c33480050002)) (q (w 0x56004809703da 0x144007819904d6 0x400380470612 0x1c0ad8034801f) (w 0x7540b44017801a 0x6e00380010212 0x86400d81a30025 0x4e0008005043e))) (q (q (w 0x424016821f0035 0x1a00dc0070012 0x7544da401d8432 0x26ca00fc0070002) (w 0xc00e81a303c2 0x3c0c980010036 0x572001c007000a 0x694015844302be)) (q (w 0x2240a98009005e 0x56c001800105f6 0x1a004c00d000e 0x412081d51366) (w 0x10c337400f800e 0x19a4004869d0006 0x3cc0074003800e 0xe00380130006))))) (q (q (q (w 0x664126804b0029 0x4023830900a2 0x9c4b04009800e 0xc018400f92e6) (w 0x10400386690012 0x1c3348009002e 0x3a004c007008e 0x25cc32b806f0006)) (q (w 0x12007c003002e 0xf54006815b006e 0x400c8079000e 0xc00480170052) (w 0x11c0034005801e 0x2c008845a801b 0x1a7c0fb83030862 0x7c07286a50d52))) (q (w 0x7dc3518001016e 0x19a400680050cde 0x1c0018009002e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h31 h39 h48 h55 h59 h61 h62 h72 h79 h88 h95 h97 h103 h112 h119 h123 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2570460 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u88 Z1156 88),Z2170,Z3635⟩,⟨(R u1 Z421 1),(R (R (R Z1366 u31 31) u59 59) u155 155),(R u62 (R u48 Z2341 48) 62),Z4055⟩,⟨Z652,(R u62 Z1509 62),Z2700,Z652⟩,⟨Z953,Z1898,Z3085,Z953⟩⟩,⟨⟨(R u65 Z126 65),(R u88 Z1226 88),(R Z2217 u123 123),Z3774⟩,⟨(R Z510 u66 66),Z1403,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),(R (R Z4108 u39 39) u103 103)⟩,⟨Z704,(R (R (R (R Z1628 u24 24) u31 31) u64 64) u160 160),(R u62 Z2762 62),Z704⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u98 Z1942 98),(R Z3118 u123 123),(R u88 (R u82 Z1007 82) 88)⟩⟩,⟨⟨(R u1 Z212 1),Z1267,Z2252,(R (R Z3928 u39 39) u103 103)⟩,⟨Z548,Z1430,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4153⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u88 Z2900 88),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1057,Z2083,(R u127 Z3299 127),Z1057⟩⟩,⟨⟨Z293,(R u82 Z1316 82),Z2306,Z3957⟩,⟨Z616,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2664,Z616⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1812 34),(R (R Z2964 u123 123) u125 125),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R u34 Z2122 34),Z3496,(R u88 (R u82 Z1103 82) 88)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u88 (R u72 Z1211 72) 88),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3651⟩,⟨(R u65 Z437 65),Z1375,Z2364,Z4062⟩,⟨Z664,(R u62 Z1516 62),(R (R (R Z2721 u55 55) u61 61) u181 181),Z664⟩,⟨Z963,Z1905,(R (R (R Z3093 u59 59) u64 64) u188 188),Z963⟩⟩,⟨⟨(R u65 Z130 65),Z1235,(R Z2222 u123 123),Z3800⟩,⟨(R u15 Z518 15),Z1411,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4112 u39 39) u103 103)⟩,⟨Z717,(R u88 Z1643 88),Z2782,Z717⟩,⟨(R u82 Z1012 82),(R u98 Z1950 98),(R Z3122 u123 123),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1274,Z2259,Z3935⟩,⟨(R Z560 u79 79),Z1437,Z2636,Z4158⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R Z1768 u33 33) u39 39),Z2922,(R u48 (R u15 Z781 15) 48)⟩,⟨Z1064,Z2091,Z3319,Z1064⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R u82 Z1325 82),Z2320,Z4032⟩,⟨(R u15 Z620 15),Z1490,Z2678,(R u15 Z620 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1836 98),(R u62 Z2971 62),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u88 (R u82 Z1113 82) 88),(R u34 Z2135 34),Z3517,(R u88 (R u82 Z1113 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u88 Z1215 88),Z2200,Z3696⟩,⟨(R u65 Z447 65),(R (R Z1392 u95 95) u123 123),(R (R Z2381 u112 112) u126 126),Z4069⟩,⟨(R Z668 u79 79),Z1532,Z2745,(R Z668 u79 79)⟩,⟨Z970,(R u34 Z1916 34),Z3110,Z970⟩⟩,⟨⟨(R u72 Z185 72),Z1247,(R u48 Z2229 48),Z3849⟩,⟨(R u15 Z525 15),Z1421,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4120⟩,⟨Z721,(R u88 Z1650 88),(R (R Z2804 u114 114) u126 126),Z721⟩,⟨Z1037,(R u48 Z2028 48),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),Z1037⟩⟩,⟨⟨(R u65 Z238 65),(R Z1285 u81 81),(R Z2271 u112 112),Z3944⟩,⟨(R Z590 u140 140),Z1441,(R (R Z2645 u119 119) u123 123),Z4163⟩,⟨(R u48 Z793 48),Z1782,(R (R (R Z2938 u59 59) u61 61) u185 185),(R u48 Z793 48)⟩,⟨(R Z1071 u81 81),Z2103,Z3328,(R Z1071 u81 81)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R u82 Z1334 82),(R Z2327 u125 125),Z4039⟩,⟨(R u15 Z630 15),(R Z1498 u125 125),Z2682,(R u15 Z630 15)⟩,⟨Z935,Z1850,Z2994,Z935⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3560,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u88 (R u72 Z1222 72) 88),Z2207,Z3732⟩,⟨Z486,Z1398,(R u48 Z2450 48),Z4076⟩,⟨(R Z694 u142 142),(R Z1548 u126 126),(R Z2751 u125 125),(R Z694 u142 142)⟩,⟨(R u88 (R u82 Z997 82) 88),(R u98 Z1932 98),Z3114,(R u88 (R u82 Z997 82) 88)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1260 u17 17),(R u48 Z2240 48),Z3918⟩,⟨Z541,Z1426,Z2610,Z4128⟩,⟨(R u15 Z735 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u15 Z735 15)⟩,⟨(R Z1048 u17 17),Z2067,(R u127 Z3251 127),(R Z1048 u17 17)⟩⟩,⟨⟨Z282,(R u18 Z1290 18),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3950⟩,⟨Z612,Z1447,Z2653,Z612⟩,⟨(R u72 Z817 72),(R u34 Z1800 34),Z2958,(R u72 Z817 72)⟩,⟨(R u18 Z1081 18),(R Z2114 u97 97),Z3449,(R u18 Z1081 18)⟩⟩,⟨⟨Z406,Z1344,(R u48 Z2331 48),Z4048⟩,⟨(R u15 Z634 15),Z1502,Z2693,(R u15 Z634 15)⟩,⟨Z948,(R (R Z1875 u33 33) u39 39),(R (R Z3012 u114 114) u126 126),Z948⟩,⟨(R (R (R (R Z1151 u24 24) u31 31) u55 55) u151 151),(R u98 Z2158 98),Z3586,(R (R (R (R Z1151 u24 24) u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1167,Z2174,Z3639⟩,⟨(R u1 Z423 1),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u62 (R u48 Z2343 48) 62),Z4059⟩,⟨Z653,(R u62 Z1510 62),Z2706,Z653⟩,⟨Z960,(R (R Z1900 u97 97) u103 103),Z3086,Z960⟩⟩,⟨⟨(R u65 Z127 65),(R u88 (R u72 Z1227 72) 88),(R Z2219 u123 123),Z3793⟩,⟨Z512,Z1404,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),(R (R Z4109 u39 39) u103 103)⟩,⟨Z707,(R (R (R Z1629 u31 31) u64 64) u160 160),(R u62 Z2767 62),Z707⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u98 Z1943 98),(R Z3119 u123 123),(R u88 (R u82 Z1008 82) 88)⟩⟩,⟨⟨(R u65 Z225 65),Z1268,Z2253,Z3929⟩,⟨Z554,Z1432,Z2623,Z4154⟩,⟨Z777,Z1746,(R Z2906 u119 119),Z777⟩,⟨Z1058,(R Z2086 u33 33),(R (R Z3316 u112 112) u126 126),Z1058⟩⟩,⟨⟨Z300,(R u82 Z1319 82),Z2313,Z3958⟩,⟨Z617,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2665,Z617⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),Z2965,(R u82 Z906 82)⟩,⟨(R u82 Z1107 82),(R u34 Z2125 34),Z3498,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z88,(R u88 Z1212 88),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3665⟩,⟨(R u65 Z440 65),Z1381,(R (R Z2376 u112 112) u126 126),Z4063⟩,⟨(R Z665 u79 79),Z1527,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z665 u79 79)⟩,⟨(R Z964 u81 81),(R u34 Z1906 34),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z964 u81 81)⟩⟩,⟨⟨(R u72 Z172 72),Z1236,Z2223,Z3816⟩,⟨(R u15 Z519 15),Z1412,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4114⟩,⟨Z718,Z1645,Z2783,Z718⟩,⟨Z1023,Z1955,(R u62 Z3194 62),Z1023⟩⟩,⟨⟨(R u65 Z232 65),Z1277,Z2265,Z3936⟩,⟨(R Z564 u79 79),Z1438,(R (R Z2641 u119 119) u123 123),Z4159⟩,⟨(R u15 Z783 15),(R (R Z1769 u33 33) u39 39),(R (R (R Z2933 u59 59) u61 61) u185 185),(R u15 Z783 15)⟩,⟨Z1065,Z2093,Z3321,Z1065⟩⟩,⟨⟨(R u72 Z329 72),(R u82 Z1329 82),(R Z2323 u125 125),Z4034⟩,⟨(R u15 Z621 15),(R (R Z1495 u95 95) u125 125),Z2679,(R u15 Z621 15)⟩,⟨Z917,(R u98 Z1839 98),(R u62 Z2977 62),Z917⟩,⟨(R u88 (R u82 Z1114 82) 88),(R u34 Z2137 34),Z3521,(R u88 (R u82 Z1114 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u88 (R u72 Z1216 72) 88),Z2201,Z3697⟩,⟨(R u65 Z449 65),(R (R Z1393 u95 95) u123 123),(R u127 Z2420 127),Z4073⟩,⟨(R Z670 u79 79),Z1534,(R (R Z2747 u119 119) u125 125),(R Z670 u79 79)⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),Z3111,(R u18 Z972 18)⟩⟩,⟨⟨(R u72 Z186 72),Z1248,(R u48 Z2230 48),Z3854⟩,⟨(R u15 Z529 15),Z1423,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4121⟩,⟨Z722,Z1651,(R (R Z2805 u114 114) u126 126),Z722⟩,⟨Z1038,(R (R Z2034 u8 8) u39 39),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z1038⟩⟩,⟨⟨(R u65 Z239 65),(R Z1286 u81 81),(R Z2275 u112 112),Z3945⟩,⟨Z593,Z1442,(R (R Z2646 u119 119) u123 123),Z4165⟩,⟨(R u48 Z796 48),Z1792,Z2946,(R u48 Z796 48)⟩,⟨(R Z1072 u81 81),Z2106,Z3385,(R Z1072 u81 81)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z1337,(R Z2328 u125 125),Z4040⟩,⟨(R u15 Z631 15),(R (R Z1499 u95 95) u125 125),Z2690,(R u15 Z631 15)⟩,⟨Z937,Z1852,Z2995,Z937⟩,⟨(R u82 Z1121 82),(R u98 Z2152 98),Z3561,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u88 Z1223 88),Z2209,Z3756⟩,⟨Z497,Z1399,(R u48 Z2453 48),Z4077⟩,⟨(R Z695 u142 142),(R Z1551 u126 126),(R (R Z2752 u119 119) u125 125),(R Z695 u142 142)⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),Z3115,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1262,(R u48 Z2241 48),Z3923⟩,⟨Z542,Z1427,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4129⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u98 Z1735 98),(R (R (R (R Z2881 u24 24) u55 55) u64 64) u184 184),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨Z1051,Z2070,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),Z1051⟩⟩,⟨⟨Z283,(R u18 Z1299 18),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3951⟩,⟨Z613,Z1464,Z2654,Z613⟩,⟨(R u72 Z820 72),(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),(R u72 Z820 72)⟩,⟨(R u18 Z1083 18),(R Z2115 u97 97),Z3488,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z411 1),Z1349,(R u62 (R u48 Z2332 48) 62),Z4050⟩,⟨Z643,Z1503,(R Z2696 u114 114),Z643⟩,⟨Z950,Z1886,(R (R Z3016 u114 114) u126 126),Z950⟩,⟨(R (R (R (R Z1153 u24 24) u31 31) u55 55) u151 151),(R u98 Z2160 98),Z3613,(R (R (R (R Z1153 u24 24) u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1181 u95 95) u119 119),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3641⟩,⟨(R u1 Z424 1),Z1369,(R u62 (R u48 Z2345 48) 62),Z4060⟩,⟨Z654,(R u62 Z1513 62),Z2710,Z654⟩,⟨Z961,(R (R Z1901 u97 97) u103 103),Z3087,Z961⟩⟩,⟨⟨(R u65 Z128 65),(R u88 (R u72 Z1228 72) 88),(R Z2220 u123 123),Z3795⟩,⟨(R u15 Z513 15),Z1406,Z2488,(R (R Z4110 u39 39) u103 103)⟩,⟨Z713,(R (R (R (R Z1630 u24 24) u31 31) u64 64) u160 160),(R u62 Z2768 62),Z713⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u98 Z1948 98),(R Z3120 u123 123),(R u88 (R u82 Z1009 82) 88)⟩⟩,⟨⟨(R u65 Z226 65),Z1271,Z2257,Z3930⟩,⟨Z558,Z1433,Z2624,Z4155⟩,⟨(R u15 Z778 15),Z1754,Z2912,(R u15 Z778 15)⟩,⟨Z1059,(R Z2088 u33 33),Z3317,Z1059⟩⟩,⟨⟨(R u15 Z314 15),(R u82 Z1322 82),Z2315,Z3959⟩,⟨Z618,Z1478,(R Z2671 u50 50),Z618⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R u62 Z2966 62),(R u82 Z907 82)⟩,⟨(R u82 Z1108 82),(R u34 Z2131 34),Z3500,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u88 Z1213 88),Z2197,Z3666⟩,⟨(R u65 Z443 65),(R (R Z1389 u95 95) u123 123),(R (R Z2378 u112 112) u126 126),(R (R Z4067 u39 39) u103 103)⟩,⟨(R Z666 u79 79),Z1528,(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z666 u79 79)⟩,⟨(R Z966 u81 81),(R u34 Z1910 34),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z966 u81 81)⟩⟩,⟨⟨Z175,Z1239,(R u48 Z2224 48),Z3823⟩,⟨Z522,Z1413,Z2525,Z4118⟩,⟨Z719,(R u88 Z1647 88),Z2789,Z719⟩,⟨Z1025,Z2011,(R u62 Z3195 62),Z1025⟩⟩,⟨⟨(R u65 Z233 65),Z1280,Z2269,Z3937⟩,⟨Z565,Z1439,(R (R Z2642 u119 119) u123 123),Z4160⟩,⟨(R u48 (R u15 Z784 15) 48),Z1780,(R (R (R Z2934 u59 59) u61 61) u185 185),(R u48 (R u15 Z784 15) 48)⟩,⟨Z1069,Z2096,Z3325,Z1069⟩⟩,⟨⟨(R u72 Z332 72),(R u82 Z1331 82),(R Z2325 u125 125),Z4035⟩,⟨(R u15 Z622 15),(R (R Z1496 u95 95) u125 125),Z2680,(R u15 Z622 15)⟩,⟨Z922,(R u98 Z1840 98),(R u62 Z2978 62),Z922⟩,⟨(R u88 (R u82 Z1115 82) 88),(R u98 Z2145 98),Z3522,(R u88 (R u82 Z1115 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u88 Z1217 88),Z2203,Z3701⟩,⟨(R u65 Z450 65),Z1394,(R (R (R Z2430 u79 79) u103 103) u112 112),Z4074⟩,⟨Z671,Z1538,(R (R Z2748 u119 119) u125 125),Z671⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),Z3112,(R u18 Z974 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1251,(R u48 Z2235 48),Z3866⟩,⟨(R u15 Z530 15),Z1424,Z2594,Z4122⟩,⟨Z723,(R Z1655 u95 95),Z2859,Z723⟩,⟨Z1039,(R u72 Z2056 72),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),Z1039⟩⟩,⟨⟨(R u72 Z275 72),(R Z1287 u81 81),Z2276,Z3946⟩,⟨Z595,Z1444,Z2647,Z595⟩,⟨(R u72 Z814 72),(R (R Z1794 u97 97) u103 103),Z2947,(R u72 Z814 72)⟩,⟨(R Z1074 u81 81),Z2109,Z3445,(R Z1074 u81 81)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z1341,Z2329,Z4044⟩,⟨(R u15 Z632 15),Z1500,Z2691,(R u15 Z632 15)⟩,⟨(R Z940 u17 17),Z1872,Z3001,(R Z940 u17 17)⟩,⟨Z1129,(R u98 Z2154 98),Z3581,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u88 (R u72 Z1224 72) 88),Z2211,Z3765⟩,⟨Z498,Z1400,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R (R Z4103 u39 39) u103 103)⟩,⟨Z701,(R Z1552 u126 126),Z2753,Z701⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),Z3116,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1264,(R u48 Z2242 48),Z3924⟩,⟨Z546,Z1428,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4130⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u98 Z1736 98),(R (R (R (R Z2883 u24 24) u55 55) u64 64) u184 184),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1052,Z2076,(R u127 Z3295 127),Z1052⟩⟩,⟨⟨(R u72 Z287 72),(R u18 Z1303 18),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3955⟩,⟨Z614,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2655,Z614⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),(R (R Z826 u79 79) u112 112)⟩,⟨(R u18 Z1094 18),(R Z2116 u97 97),Z3493,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u48 Z2333 48),(R (R Z4053 u39 39) u103 103)⟩,⟨Z650,(R u62 Z1504 62),(R Z2697 u114 114),Z650⟩,⟨Z951,Z1887,(R (R Z3017 u114 114) u126 126),Z951⟩,⟨(R (R (R (R Z1154 u24 24) u31 31) u55 55) u151 151),(R u98 Z2161 98),Z3632,(R (R (R (R Z1154 u24 24) u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u88 Z1210 88),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3644⟩,⟨(R u1 Z426 1),Z1370,Z2362,Z4061⟩,⟨Z663,(R u62 Z1515 62),Z2719,Z663⟩,⟨Z962,(R (R Z1904 u97 97) u103 103),(R (R (R Z3092 u59 59) u64 64) u188 188),Z962⟩⟩,⟨⟨(R u65 Z129 65),(R u88 Z1230 88),(R Z2221 u123 123),Z3799⟩,⟨(R u15 Z517 15),Z1407,Z2499,(R (R Z4111 u39 39) u103 103)⟩,⟨Z716,(R (R (R (R Z1631 u24 24) u31 31) u64 64) u160 160),(R Z2776 u50 50),Z716⟩,⟨(R u82 Z1011 82),(R u98 Z1949 98),(R Z3121 u123 123),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1273,Z2258,Z3934⟩,⟨(R Z559 u79 79),Z1436,Z2630,Z4156⟩,⟨(R u15 Z780 15),Z1766,Z2920,(R u15 Z780 15)⟩,⟨Z1063,(R Z2089 u33 33),Z3318,Z1063⟩⟩,⟨⟨(R u15 Z317 15),(R u82 Z1323 82),Z2317,(R (R Z4022 u39 39) u103 103)⟩,⟨(R u15 Z619 15),Z1479,(R Z2673 u50 50),(R u15 Z619 15)⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),Z2969,(R u82 Z910 82)⟩,⟨(R u82 Z1109 82),(R u34 Z2134 34),Z3505,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u88 (R u72 Z1214 72) 88),Z2198,Z3670⟩,⟨(R u65 Z446 65),(R (R Z1390 u95 95) u123 123),(R (R Z2379 u112 112) u126 126),Z4068⟩,⟨(R Z667 u79 79),Z1529,(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z667 u79 79)⟩,⟨(R Z967 u81 81),(R u34 Z1911 34),Z3109,(R Z967 u81 81)⟩⟩,⟨⟨(R u72 Z184 72),Z1242,(R u48 Z2228 48),Z3848⟩,⟨(R u15 Z524 15),Z1415,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4119⟩,⟨Z720,(R u88 Z1649 88),(R (R Z2801 u114 114) u126 126),Z720⟩,⟨Z1027,(R u48 Z2025 48),(R u62 Z3196 62),Z1027⟩⟩,⟨⟨(R u65 Z237 65),(R Z1282 u81 81),(R Z2270 u112 112),Z3938⟩,⟨(R Z588 u140 140),Z1440,(R Z2644 u123 123),Z4162⟩,⟨(R u48 (R u15 Z787 15) 48),Z1781,(R (R (R Z2935 u59 59) u61 61) u185 185),(R u48 (R u15 Z787 15) 48)⟩,⟨(R Z1070 u81 81),Z2102,Z3327,(R Z1070 u81 81)⟩⟩,⟨⟨(R u72 Z384 72),(R u82 Z1332 82),(R Z2326 u125 125),(R (R Z4038 u39 39) u103 103)⟩,⟨Z628,(R (R Z1497 u95 95) u125 125),Z2681,Z628⟩,⟨Z934,(R u98 Z1841 98),(R Z2989 u50 50),Z934⟩,⟨(R u82 Z1119 82),(R u98 Z2148 98),Z3524,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u88 (R u72 Z1218 72) 88),Z2205,Z3706⟩,⟨(R u65 Z452 65),Z1395,(R u48 Z2448 48),Z4075⟩,⟨Z681,Z1540,(R (R Z2750 u119 119) u125 125),Z681⟩,⟨(R u18 Z985 18),(R u34 Z1924 34),Z3113,(R u18 Z985 18)⟩⟩,⟨⟨Z194,(R Z1256 u17 17),(R u48 Z2236 48),Z3868⟩,⟨(R u15 Z531 15),Z1425,Z2597,Z4127⟩,⟨(R u15 Z726 15),(R u34 Z1719 34),Z2871,(R u15 Z726 15)⟩,⟨(R Z1044 u17 17),Z2064,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R Z1044 u17 17)⟩⟩,⟨⟨Z281,Z1288,Z2283,(R (R Z3949 u39 39) u103 103)⟩,⟨Z600,Z1446,Z2652,Z600⟩,⟨Z815,(R (R Z1795 u97 97) u103 103),Z2948,Z815⟩,⟨Z1076,(R Z2112 u97 97),Z3446,Z1076⟩⟩,⟨⟨(R u72 Z401 72),Z1343,(R u48 Z2330 48),Z4045⟩,⟨(R u15 Z633 15),Z1501,Z2692,(R u15 Z633 15)⟩,⟨(R Z941 u17 17),(R (R Z1874 u33 33) u39 39),Z3007,(R Z941 u17 17)⟩,⟨Z1141,(R u98 Z2157 98),Z3585,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u88 (R u72 Z1225 72) 88),Z2214,Z3773⟩,⟨(R Z509 u66 66),Z1401,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),(R (R Z4104 u39 39) u103 103)⟩,⟨Z703,Z1606,(R u62 Z2755 62),Z703⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),Z3117,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1265,Z2247,Z3925⟩,⟨Z547,Z1429,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4131⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u98 Z1739 98),(R (R (R (R Z2884 u24 24) u55 55) u64 64) u184 184),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨Z1053,Z2080,(R u127 Z3297 127),Z1053⟩⟩,⟨⟨(R u72 Z288 72),(R u18 Z1306 18),Z2303,Z3956⟩,⟨Z615,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2656,Z615⟩,⟨(R u18 Z894 18),(R u34 Z1810 34),(R (R Z2961 u123 123) u125 125),(R u18 Z894 18)⟩,⟨(R u18 Z1095 18),(R u34 Z2119 34),Z3495,(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u62 Z2339 62),Z4054⟩,⟨Z651,(R u62 Z1507 62),(R Z2699 u114 114),Z651⟩,⟨Z952,Z1888,Z3071,Z952⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2163 98),Z3633,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
