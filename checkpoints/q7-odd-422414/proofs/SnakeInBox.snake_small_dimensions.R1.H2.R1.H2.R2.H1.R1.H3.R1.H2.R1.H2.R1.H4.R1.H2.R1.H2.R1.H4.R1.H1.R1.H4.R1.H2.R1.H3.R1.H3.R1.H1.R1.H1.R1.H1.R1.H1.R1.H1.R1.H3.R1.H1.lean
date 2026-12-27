import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2076017 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132503030833297) (lf 128108608643271) (lf 133050571571216)) (node (lf 114910844690577) (lf 136901614297257) (lf 132506990739664) (lf 114910844690577)) (node (lf 102814874558603) (lf 1486246156249423882) (lf 8658067577) (lf 102814874558603)) (node (lf 11879653543) (lf 16443416725) (lf 3408215) (lf 11879653543))) (node (node (lf 11208417415) (lf 133603213631667) (lf 136904835915977) (lf 128655075131446)) (node (lf 12013756563) (lf 103366643826858) (lf 133605831098546) (lf 12013756563)) (node (lf 8117414157133615939724) (lf 15906513101) (lf 3514795) (lf 8117414157133615939724)) (node (lf 96218878664843) (lf 136903761928345) (lf 3309923) (lf 96218878664843))) (node (node (lf 11476770955) (lf 16443154611) (lf 129758144512202) (lf 2064508)) (node (lf 3691175943) (lf 139100905906333) (lf 139104933028053) (lf 3691175943)) (node (lf 270353) (lf 7583965201) (lf 3326245) (lf 270353)) (node (lf 4094042157) (lf 8389369933) (lf 3506545) (lf 4094042157))) (node (node (lf 1171471) (lf 100617327796375) (lf 130307900154029) (lf 1171471)) (node (lf 119309428072601) (lf 1646665) (lf 136905573990584) (lf 119309428072601)) (node (lf 96218610196615) (lf 133604958691475) (lf 3440955) (lf 96218610196615)) (node (lf 97318524510351) (lf 1585337443753263136) (lf 3416479) (lf 97318524510351)))) (node (node (node (lf 9799024774) (lf 1466419) (lf 127558852821158) (lf 100066027552796)) (node (lf 7674638256168252850316) (lf 833265998702641304) (lf 1990771) (lf 7674638256168252850316)) (node (lf 102264984453258) (lf 128656552321162) (lf 1056889) (lf 102264984453258)) (node (lf 12416589993) (lf 5570617367) (lf 3539287) (lf 12416589993))) (node (node (lf 92919001391241) (lf 1089973376620331187) (lf 136904835670185) (lf 138550679928886)) (node (lf 86321931657363) (lf 1548349) (lf 66528306159669) (lf 86321931657363)) (node (lf 2214813711) (lf 1712331) (lf 3424537) (lf 2214813711)) (node (lf 129204227498123) (lf 5570650139) (lf 3506535) (lf 129204227498123))) (node (node (lf 13624270987) (lf 16443220149) (lf 1941613) (lf 136355146301546)) (node (lf 100615582834823) (lf 1679561) (lf 1135041812513849524) (lf 100615582834823)) (node (lf 10805805200) (lf 14027399313) (lf 3522863) (lf 10805805200)) (node (lf 11611234445) (lf 138553297895628) (lf 3506547) (lf 11611234445))) (node (node (lf 3154239499) (lf 101167352037526) (lf 139104127393965) (lf 3154239499)) (node (lf 7969822190145161576584) (lf 5973352521) (lf 68727329366109) (lf 7969822190145161576584)) (node (lf 127004935774343) (lf 7852433491) (lf 3350935) (lf 127004935774343)) (node (lf 96768768688270) (lf 194620672491619) (lf 3408255) (lf 96768768688270)))) (node (node (node (lf 4764917767) (lf 63225610002451) (lf 66528037642343) (lf 131951865233436)) (node (lf 3422773267) (lf 32439015923739) (lf 1666395641519685682) (lf 3422773267)) (node (lf 121506840682651) (lf 7315497035) (lf 3195139) (lf 121506840682651)) (node (lf 1400875) (lf 188021991850006) (lf 3490139) (lf 1400875))) (node (node (lf 1138699) (lf 1482805) (lf 1925227) (lf 131953878499386)) (node (lf 954862087250813074) (lf 68723570810909) (lf 13724936101522781667380) (lf 954862087250813074)) (node (lf 157232310468622) (lf 1663119) (lf 3440927) (lf 157232310468622)) (node (lf 129205167022219) (lf 190221015138330) (lf 3441003) (lf 129205167022219))) (node (node (lf 7453250302387237781643) (lf 30239992635415) (lf 68727060930605) (lf 138555109113976)) (node (lf 100065692762246) (lf 1630279) (lf 13872528070710125199448) (lf 100065692762246)) (node (lf 1482921) (lf 1080978823225868432) (lf 3424567) (lf 1482921)) (node (lf 15906349229) (lf 6241853521) (lf 3252619) (lf 15906349229))) (node (node (lf 9731956875) (lf 66524279136309) (lf 13577380161132188991568) (lf 9731956875)) (node (lf 237595) (lf 14564335817) (lf 14020102025498824769596) (lf 237595)) (node (lf 127005875298439) (lf 14832804051) (lf 3293509) (lf 127005875298439)) (node (lf 62125695688749) (lf 16242229475) (lf 3539327) (lf 62125695688749)))) (node (node (node (lf 11208302727) (lf 133602945179827) (lf 13282196226605859799080) (lf 1425454)) (node (lf 14161191059) (lf 1414162721943142426) (lf 134156727894226) (lf 14161191059)) (node (lf 121508719763613) (lf 14832738507) (lf 3326211) (lf 121508719763613)) (node (lf 58827831894059) (lf 991321) (lf 3408225) (lf 58827831894059))) (node (node (lf 5033287691) (lf 7852236853) (lf 130307900334283) (lf 1917034)) (node (lf 204823) (lf 103916399599773) (lf 136905641320629) (lf 204823)) (node (lf 2214830105) (lf 7583965261) (lf 3178789) (lf 2214830105)) (node (lf 1417261) (lf 1024093) (lf 3285391) (lf 1417261))) (node (node (lf 95118293082253) (lf 1396146124410372118) (lf 132507057873101) (lf 95118293082253)) (node (lf 101715631349911) (lf 15503794375) (lf 136905641238713) (lf 101715631349911)) (node (lf 30239724199943) (lf 942163) (lf 3211577) (lf 30239724199943)) (node (lf 1360113478899417126) (lf 8657772577) (lf 3187075) (lf 1360113478899417126))) (node (node (lf 11745222795) (lf 11511308765289616048152) (lf 132507057856721) (lf 11745222795)) (node (lf 3959644171) (lf 15638012041) (lf 139104597278908) (lf 3959644171)) (node (lf 3825541159) (lf 16443449557) (lf 3342663) (lf 3825541159)) (node (lf 132503030849709) (lf 1612345848116297798) (lf 102264245534736) (lf 132503030849709))))) (node (node (node (node (lf 1138823) (lf 132503030800529) (lf 128108608643239) (lf 138548129792016)) (node (lf 6493974569610265067656) (lf 136901614297241) (lf 132506990739632) (lf 6493974569610265067656)) (node (lf 85772310036618) (lf 15772262603) (lf 8658067569) (lf 85772310036618)) (node (lf 12416524455) (lf 5973368903) (lf 3424599) (lf 12416524455))) (node (node (lf 13355901063) (lf 133602945163411) (lf 136904835915945) (lf 131953610063926)) (node (lf 14161240211) (lf 103366643826842) (lf 2007157) (lf 14161240211)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 3547567) (lf 8117414155484147122316)) (node (lf 129204361732267) (lf 119311240331416) (lf 3342691) (lf 129204361732267))) (node (node (lf 13624254603) (lf 12685090997) (lf 129758144512170) (lf 128658296356966)) (node (lf 188423) (lf 851282596235411612) (lf 139104933028021) (lf 188423)) (node (lf 2214830105) (lf 16174948557) (lf 3326251) (lf 2214830105)) (node (lf 7315365933) (lf 8389369885) (lf 3359091) (lf 7315365933))) (node (node (lf 1140973579) (lf 828762948696850582) (lf 139104396091597) (lf 1140973579)) (node (lf 6789122479188201341064) (lf 5436416071) (lf 1121530463204868280) (lf 6789122479188201341064)) (node (lf 127005338443943) (lf 14228807826) (lf 3473723) (lf 127005338443943)) (node (lf 97318524477583) (lf 1585337443484827680) (lf 3506557) (lf 97318524477583)))) (node (node (node (lf 1105927) (lf 32439284441139) (lf 127558852591782) (lf 102265050841116)) (node (lf 7674638256168252850312) (lf 1116994424628740264) (lf 64329148555315) (lf 7674638256168252850312)) (node (lf 85837127663781805736280084) (lf 1679437) (lf 1056881) (lf 85837127663781805736280084)) (node (lf 15637815465) (lf 188022394601542) (lf 3359067) (lf 15637815465))) (node (node (lf 110511187435657) (lf 1089971177462849682) (lf 1080992019110232232) (lf 1523770)) (node (lf 99516071190675) (lf 68723570860085) (lf 68727597867093) (lf 99516071190675)) (node (lf 2214780943) (lf 1712327) (lf 3490077) (lf 2214780943)) (node (lf 102816082649227) (lf 190221686292554) (lf 3309929) (lf 102816082649227))) (node (node (lf 11476885643) (lf 16443154581) (lf 68727060930667) (lf 138554169589866)) (node (lf 83573018345606) (lf 1745097) (lf 1135043461982617780) (lf 83573018345606)) (node (lf 10805772432) (lf 16174948497) (lf 3309873) (lf 10805772432)) (node (lf 15906218155) (lf 121510263619740) (lf 3539315) (lf 15906218155))) (node (node (lf 3154239495) (lf 100617260679318) (lf 1080994218401956012) (lf 3154239495)) (node (lf 7969822190145161560200) (lf 7047094345) (lf 68727329366077) (lf 7969822190145161560200)) (node (lf 100617059360903) (lf 7852499029) (lf 3547567) (lf 100617059360903)) (node (lf 96768768655502) (lf 194621209395299) (lf 3441023) (lf 96768768655502)))) (node (node (node (lf 4765048839) (lf 11289668611578937106450) (lf 66527500755017) (lf 133051376877596)) (node (lf 10134659219) (lf 1414163272303001642) (lf 1666395090623021106) (lf 10134659219)) (node (lf 121506572230805) (lf 6241787981) (lf 3227907) (lf 121506572230805)) (node (lf 32438747504683) (lf 1777753) (lf 3539291) (lf 32438747504683))) (node (node (lf 1006739467) (lf 3825639475) (lf 1630362445917470794) (lf 136351925076026)) (node (lf 954862087519248530) (lf 68723570745373) (lf 13724936103172250435636) (lf 954862087519248530)) (node (lf 157232310435854) (lf 1630351) (lf 3473695) (lf 157232310435854)) (node (lf 837765199746654346) (lf 1810525) (lf 3457387) (lf 837765199746654346))) (node (node (lf 86321394720907) (lf 1396146674501828646) (lf 13429734148749316948012) (lf 86321394720907)) (node (lf 1253401) (lf 6912811079) (lf 13872528070710125068344) (lf 1253401)) (node (lf 1482925) (lf 1728595) (lf 3473719) (lf 1482925)) (node (lf 15906218125) (lf 8657805401) (lf 3375481) (lf 15906218125))) (node (node (lf 96216999387271) (lf 31339772715033) (lf 13577380161132188991536) (lf 96216999387271)) (node (lf 3959660571) (lf 15638077641) (lf 14020102025498287898684) (lf 3959660571)) (node (lf 819750800968704134) (lf 16443416787) (lf 3342661) (lf 819750800968704134)) (node (lf 62125695688721) (lf 16242262243) (lf 83572547584016) (lf 62125695688721)))) (node (node (node (lf 10134610055) (lf 102816485367955) (lf 136905372803303) (lf 102266795671606)) (node (lf 10403111059) (lf 103916399648939) (lf 134156727894194) (lf 10403111059)) (node (lf 6936696433977169445004) (lf 15906480331) (lf 3350935) (lf 6936696433977169445004)) (node (lf 58827026554891) (lf 729113) (lf 3440993) (lf 58827026554891))) (node (node (lf 5033385995) (lf 12416622771) (lf 130307900334251) (lf 1966192)) (node (lf 3691192343) (lf 139100906021037) (lf 139104664576213) (lf 3691192343)) (node (lf 270365) (lf 5436448785) (lf 3195173) (lf 270365)) (node (lf 3288703019) (lf 761885) (lf 3375473) (lf 3288703019))) (node (node (lf 112710479126669) (lf 101717107957927) (lf 132507057873069) (lf 112710479126669)) (node (lf 119307817394327) (lf 13490512007) (lf 136904835801273) (lf 119307817394327)) (node (lf 56628540203047) (lf 679955) (lf 3277113) (lf 56628540203047)) (node (lf 1360113478899417102) (lf 1585337443753328720) (lf 3219847) (lf 1360113478899417102))) (node (node (lf 11745222791) (lf 101717107974297) (lf 132507057856689) (lf 11745222791)) (node (lf 221195) (lf 1663051) (lf 139104060407996) (lf 221195)) (node (lf 3825606697) (lf 14564368533) (lf 3162443) (lf 3825606697)) (node (lf 97318524493969) (lf 1612345848116297766) (lf 1179664) (lf 97318524493969))))) (node (node (node (node (lf 1204359) (lf 797232803100295312) (lf 128108608413863) (lf 100065759117336)) (node (lf 7674566190327676371080) (lf 136901614280857) (lf 132506990543024) (lf 7674566190327676371080)) (node (lf 102265051635858) (lf 13758980235) (lf 1056893) (lf 102265051635858)) (node (lf 11342766217) (lf 5973368855) (lf 3473751) (lf 11342766217))) (node (node (lf 13356032135) (lf 133603213598867) (lf 136905372803273) (lf 133053121708086)) (node (lf 14161436819) (lf 103366643761306) (lf 68727597867123) (lf 14161436819)) (node (lf 8117414157133615890572) (lf 14832738445) (lf 3383707) (lf 8117414157133615890572)) (node (lf 102815948431499) (lf 6241804315) (lf 3424615) (lf 102815948431499))) (node (node (lf 10403045515) (lf 12416622741) (lf 129758144315562) (lf 131956831289446)) (node (lf 450583) (lf 1135011022027194524) (lf 136905641074869) (lf 450583)) (node (lf 88521223381137) (lf 14027432081) (lf 3457327) (lf 88521223381137)) (node (lf 11879686315) (lf 139103053717661) (lf 3391859) (lf 11879686315))) (node (node (lf 1140973575) (lf 101167352135846) (lf 139104396091565) (lf 1140973575)) (node (lf 7969822190145161576596) (lf 5973286983) (lf 136904768684216) (lf 7969822190145161576596)) (node (lf 100616656707719) (lf 16242073746) (lf 3506491) (lf 100616656707719)) (node (lf 792729753094504590) (lf 1859683) (lf 3359103) (lf 792729753094504590)))) (node (node (node (lf 1543626759) (lf 32439284424723) (lf 127008761233574) (lf 1277980)) (node (lf 7674638256168252833928) (lf 1116994424494424216) (lf 1666395641519816786) (lf 7674638256168252833928)) (node (lf 85837127663781805736280076) (lf 5436448843) (lf 3162371) (lf 85837127663781805736280076)) (node (lf 15637881001) (lf 188022394601494) (lf 3391835) (lf 15637881001))) (node (node (lf 900812294115631238) (lf 1089973376486105234) (lf 1117020816129196200) (lf 126456320278586)) (node (lf 99516339658901) (lf 68723570860077) (lf 68727597867061) (lf 99516339658901)) (node (lf 1812127759) (lf 14027382927) (lf 3359007) (lf 1812127759)) (node (lf 129205167055019) (lf 190221686292506) (lf 3342697) (lf 129205167055019))) (node (node (lf 13624369291) (lf 9002857885867424759956) (lf 68726792478765) (lf 136355548954736)) (node (lf 100065759912082) (lf 1745101) (lf 2039929) (lf 100065759912082)) (node (lf 160532187676712) (lf 132505178579089) (lf 3277107) (lf 160532187676712)) (node (lf 12685025453) (lf 138553297895580) (lf 3309941) (lf 12685025453))) (node (node (lf 9961448974183116652550) (lf 1515577) (lf 1135037413930401964) (lf 9961448974183116652550)) (node (lf 1269787) (lf 5436416009) (lf 14020102025498824900700) (lf 1269787)) (node (lf 127005875364007) (lf 7852433429) (lf 3178821) (lf 127005875364007)) (node (lf 96218677297294) (lf 133606435250403) (lf 3473791) (lf 96218677297294)))) (node (node (node (lf 9597689991) (lf 102816619602099) (lf 66527500754985) (lf 136349911810076)) (node (lf 10403094675) (lf 1414163272303001626) (lf 134706483716275) (lf 10403094675)) (node (lf 121506572230797) (lf 7315529805) (lf 3260675) (lf 121506572230797)) (node (lf 58827026571307) (lf 729173) (lf 3318163) (lf 58827026571307))) (node (node (lf 1812062219) (lf 7852171315) (lf 1630362445917470762) (lf 138550948364346)) (node (lf 1237015) (lf 103916399665309) (lf 139104933028083) (lf 1237015)) (node (lf 157231907782670) (lf 114362766901390) (lf 3490079) (lf 157231907782670)) (node (lf 1053937981860438154) (lf 761941) (lf 3309933) (lf 1053937981860438154))) (node (node (lf 112709673787531) (lf 1396146674501828630) (lf 13429788193594314162220) (lf 112709673787531)) (node (lf 84628054252200188107210760) (lf 6912794631) (lf 13872528070709319761976) (lf 84628054252200188107210760)) (node (lf 12081004712) (lf 696403) (lf 3506487) (lf 12081004712)) (node (lf 1433647) (lf 6241853473) (lf 3424633) (lf 1433647))) (node (node (lf 9731956871) (lf 66524279136297) (lf 13577380161132188794928) (lf 9731956871)) (node (lf 3959644179) (lf 15638143177) (lf 139104597410012) (lf 3959644179)) (node (lf 1035923583082487942) (lf 14295916693) (lf 3162439) (lf 1035923583082487942)) (node (lf 11216124826914660876304) (lf 1892455) (lf 85771570872336) (lf 11216124826914660876304)))) (node (node (node (lf 11208351879) (lf 133603213615283) (lf 132506789404873) (lf 1490998)) (node (lf 12013723795) (lf 103916399648923) (lf 134156727763122) (lf 12013723795)) (node (lf 8117288054694580748428) (lf 13758980237) (lf 3449251) (lf 8117288054694580748428)) (node (lf 10994736874783114616842) (lf 8120901657) (lf 3490145) (lf 10994736874783114616842))) (node (node (lf 5033517067) (lf 12685058227) (lf 130307900137643) (lf 1982578)) (node (lf 3691175955) (lf 139100906021021) (lf 139104664576181) (lf 3691175955)) (node (lf 2214797329) (lf 7583965257) (lf 3260709) (lf 2214797329)) (node (lf 4094009387) (lf 8389369885) (lf 3457393) (lf 4094009387))) (node (node (lf 918828891648401546) (lf 101717107957911) (lf 139104127639757) (lf 918828891648401546)) (node (lf 119307280507017) (lf 15503777927) (lf 136905574121688) (lf 119307280507017)) (node (lf 56628540137479) (lf 7718199315) (lf 3359035) (lf 56628540137479)) (node (lf 1360113478899384334) (lf 1585317652275527712) (lf 3375485) (lf 1360113478899384334))) (node (node (lf 114910844559501) (lf 136901614297269) (lf 132507057660081) (lf 114910844559501)) (node (lf 483355) (lf 7181279307) (lf 1139544861982818492) (lf 483355)) (node (lf 7046832169) (lf 16443482325) (lf 3342667) (lf 7046832169)) (node (lf 132503030849705) (lf 1612345848116068390) (lf 126453501706256) (lf 132503030849705))))) (node (node (node (node (lf 1204363) (lf 1080961228892078224) (lf 127558852821190) (lf 1245208)) (node (lf 7674638247921714299016) (lf 136901614182553) (lf 132506722107568) (lf 7674638247921714299016)) (node (lf 102265051635850) (lf 15772246155) (lf 8658034801) (lf 102265051635850)) (node (lf 15637749927) (lf 5973270551) (lf 3490135) (lf 15637749927))) (node (node (lf 84122371432583) (lf 837769598330101906) (lf 136905372803241) (lf 136351656640566)) (node (lf 7748434236364146507923) (lf 102816283967642) (lf 66528306159701) (lf 7748434236364146507923)) (node (lf 2214813719) (lf 15906480269) (lf 3244303) (lf 2214813719)) (node (lf 129205167038635) (lf 6241738779) (lf 3457383) (lf 129205167038635))) (node (node (lf 11476787339) (lf 16443187381) (lf 129207784521898) (lf 131957099724906)) (node (lf 100615582834835) (lf 178126521466952) (lf 1117027414004367540) (lf 100615582834835)) (node (lf 10805805208) (lf 16174948553) (lf 3506479) (lf 10805805208)) (node (lf 12684992683) (lf 139103053652125) (lf 3424627) (lf 12684992683))) (node (node (lf 3154255887) (lf 101167352135830) (lf 132507057627309) (lf 3154255887)) (node (lf 7969822186296669536392) (lf 7047028807) (lf 2072701) (lf 7969822186296669536392)) (node (lf 127005875314855) (lf 5973385299) (lf 3522875) (lf 127005875314855)) (node (lf 96768768688294) (lf 63229100089443) (lf 3383707) (lf 96768768688294)))) (node (node (node (lf 4764852231) (lf 63225878470707) (lf 1908841) (lf 128653330300956)) (node (lf 1543675923) (lf 1531963) (lf 1666395641519816754) (lf 1543675923)) (node (lf 103914654638235) (lf 6241755211) (lf 3187075) (lf 103914654638235)) (node (lf 15637749897) (lf 188022394503190) (lf 3440987) (lf 15637749897))) (node (node (lf 900812294652502150) (lf 1089973376620322962) (lf 1117024664621220008) (lf 128655343566906)) (node (lf 117108525703317) (lf 68723570860061) (lf 13724918087124272185396) (lf 117108525703317)) (node (lf 157232310468630) (lf 1712271) (lf 3408159) (lf 157232310468630)) (node (lf 129204361715851) (lf 190221686226970) (lf 3391851) (lf 129204361715851))) (node (node (lf 13624500363) (lf 1499191) (lf 68727060930637) (lf 138554572243056)) (node (lf 100065759912070) (lf 14228750536) (lf 66528306077753) (lf 100065759912070)) (node (lf 1417385) (lf 132505178546321) (lf 3408183) (lf 1417385)) (node (lf 15906250925) (lf 138553297830044) (lf 3342709) (lf 15906250925))) (node (node (lf 96216999387275) (lf 31339772813337) (lf 1135039063399170220) (lf 96216999387275)) (node (lf 3959660571) (lf 15638012103) (lf 14020102025498824900668) (lf 3959660571)) (node (lf 127005338427527) (lf 14564368595) (lf 3195205) (lf 127005338427527)) (node (lf 1450033) (lf 15705358563) (lf 3506559) (lf 1450033)))) (node (node (node (lf 10134560903) (lf 100617462112403) (lf 13282196222757367775272) (lf 138548935098396)) (node (lf 12013707411) (lf 1414163272302936090) (lf 134706483585203) (lf 12013707411)) (node (lf 103914654638221) (lf 5436448781) (lf 3293443) (lf 103914654638221)) (node (lf 32438747488267) (lf 729161) (lf 3375457) (lf 32438747488267))) (node (node (lf 2885804043) (lf 7852204085) (lf 1630361895557480490) (lf 1884262)) (node (lf 3691192343) (lf 139100906021045) (lf 136905641320661) (lf 3691192343)) (node (lf 1318945) (lf 1712209) (lf 3522847) (lf 1318945)) (node (lf 1053944578930204810) (lf 761933) (lf 3342701) (lf 1053944578930204810))) (node (node (lf 112711552835723) (lf 1396146674501730326) (lf 139104396091627) (lf 112711552835723)) (node (lf 88520954929301) (lf 1468229558448218118) (lf 136905641238745) (lf 88520954929301)) (node (lf 1368103) (lf 7718215763) (lf 3522871) (lf 1368103)) (node (lf 25841409253391) (lf 6241787937) (lf 3449251) (lf 25841409253391))) (node (node (lf 11745239183) (lf 11511025036863824265240) (lf 13577380161131920359472) (lf 11745239183)) (node (lf 221203) (lf 14564270217) (lf 139104597409980) (lf 221203)) (node (lf 1035927981128999046) (lf 14832836821) (lf 3211591) (lf 1035927981128999046)) (node (lf 97318524526737) (lf 57731273482311) (lf 100065222246416) (lf 97318524526737)))) (node (node (node (lf 13355835527) (lf 102816619585683) (lf 132506789404841) (lf 126456051843126)) (node (lf 14161207443) (lf 102816351084699) (lf 1099011914909499570) (lf 14161207443)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 3482023) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 136903762026649) (lf 3514795) (lf 102816082665643))) (node (node (lf 10403029131) (lf 12148170901) (lf 129207851638955) (lf 2031736)) (node (lf 188435) (lf 139100905971869) (lf 134706483601589) (lf 188435)) (node (lf 270361) (lf 5436416017) (lf 3309861) (lf 270361)) (node (lf 7315234859) (lf 8389369941) (lf 3482023) (lf 7315234859))) (node (node (lf 918828892453707914) (lf 101717107859607) (lf 139104127639725) (lf 918828892453707914)) (node (lf 119307817394325) (lf 126457260597382) (lf 136905574121656) (lf 119307817394325)) (node (lf 100617059377319) (lf 7718199315) (lf 3391803) (lf 100617059377319)) (node (lf 1360112928808026126) (lf 1585337443753328672) (lf 3391869) (lf 1360112928808026126))) (node (node (lf 114910844559497) (lf 101717107875993) (lf 132506789224625) (lf 114910844559497)) (node (lf 102814874558611) (lf 7181262859) (lf 3129472) (lf 102814874558611)) (node (lf 7046897705) (lf 14832803989) (lf 3359063) (lf 7046897705)) (node (lf 132503030849681) (lf 1612345298024710182) (lf 131951059927056) (lf 132503030849681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ce2fd81f30c31 0x14b2329c2f1059d 0x3f4097452d8bce 0x195e1f684068cab) (w 0x175432cc5d70b35 0x196e20884d08bab 0x13fa32ec52d0b2d 0x14d4290865f8bde)) (q (w 0x13fa331c1330cc3 0x174c292c5250bca 0x165c2f385e48ccb 0x19a61f1866789fe) (w 0x17f22aec5e70ab9 0x14fa2fec6450682 0xb1c0a685710b2a 0x19b633284d28cd7))) (q (q (w 0xffc2d3c51f0b4d 0x19c60c182668cdf 0x16ea339c6650cb5 0x13fc23b85e50bce) (w 0x1796164830888ef 0xd261a28349059d 0x7b229bc5230a6d 0x6441524675835a)) (q (w 0x3240b582688cef 0x19ee11082a08cf3 0x17c2308c3bb0c21 0x14ca33ec4ff0a46) (w 0x99a33fc5450b7e 0x17ac27f4681816a 0x1a0e07e81308bd7 0x22342c19903b5)))) (q (q (q (w 0x10142164687844a 0x8ec113440585de 0x71c0e584f68d13 0x1a3622b84808d17) (w 0x1272347c16d0811 0x115c2204691896a 0x190415e862a8d27 0x177c2f085988d2b)) (q (w 0xb3c21284dc8b33 0x18f41e383c5096a 0x1a5e320863b0c7e 0x96234cc59f0b39) (w 0x14742a842918522 0x154632e83e08a3b 0x1a6e07f81010011 0x162e2cb85e70b15))) (q (q (w 0x14bc34ec5e10abd 0x1a8628286408d3f 0x151233ec67d0aad 0x1c082451f8a3e) (w 0x82414a4105820e 0x1a8e2908554820f 0x160a352c53504ae 0x1aa629886a78bae)) (q (w 0x179c2bf46ab871e 0x1ab628e85308aff 0x17b2357c09b01a1 0x77427f85450b7e) (w 0x152629185488a8b 0x189a358c16d04d5 0x15fc2cb46b38732 0x1ade2f085de8d6b))))) (q (q (q (q (w 0x552290c5210a69 0x176c29d4535830e 0x99a35cc14d0ab2 0x15b416346bb8506) (w 0x53428d85408d7b 0x150602281ec8a37 0x14d235fc4b509c1 0x14d627084e50972)) (q (w 0x1b06151804b0541 0x126a361c1ad03cd 0xfb422146c5896a 0x1b262f0858c8d8f) (w 0xfb425046cb8b02 0x1b3e1ac83ac8d9b 0x18fa368c4b509b9 0x107c20546d38a12))) (q (q (w 0x9b427046d582c6 0x1b660b6840a8daf 0xa9236dc16d03d9 0x2ca2a0c1ab0a82) (w 0x6ac0f446dd847e 0x120c179842c8dbf 0x167c2f746e1890a 0x31c10f82668bdf)) (q (w 0xbc417a84868dc7 0x71c0e884448dcb 0x1ba6190846e8dcf 0xd4616582cd06a1) (w 0x170a375c5d70b8d 0x112424145c38bce 0x1bb62e984d48bcf 0x1bbe11d82430545)))) (q (q (q (w 0x14e4378c5d90a19 0x66c29cc14d0002 0x17842e24195832a 0x17160f784848337) (w 0x2379c2f70059 0x6da286c50f0a1a 0xaa433b450f838a 0x1bd61a382ce8cef)) (q (w 0x1bb2291c5230acd 0x115c22145678822 0x1bde0c881ec8ddb 0x124a37cc45709e9) (w 0x128c27c46fb841e 0x16ce2df85b28dfb 0x92427a46ff8ac6 0x7340f4470189f6))) (q (q (w 0x6040f44703838e 0x1c1e10782948e0b 0x153c2d7c5e10b5d 0x171c2eb85b08e13) (w 0x15ee2ec857a8b63 0x101a2e3c44b09e5 0x112c23a470b85b2 0x16962eb85a48e1b)) (q (w 0xb3a338c67102e9 0x137431f470f86ee 0x81a388c4a3094a 0x62c216471382a6) (w 0xa3238ac481090a 0x6643154717829e 0x139412384c88e33 0xa8c315471b89ba)))))) (q (q (q (q (q (w 0x13840c6842a8e3b 0x19c4135471f89ba 0x4378856c8ce3 0x83429c456d858e) (w 0x884135420d8416 0x1c8611082a68de3 0xf3a391c37909e9 0xf8a1e6c3cd059a)) (q (w 0x167c2e043cf8682 0x1c961be84988b83 0x1c9e26e818d09c1 0x4bc394c65d07bd) (w 0x1cb605c812e8e57 0x99a397c2210941 0x17842974731842e 0x1cd6252866c8e67))) (q (q (w 0x17a239bc66707bd 0x13fc1d587398d92 0x126239dc5050772 0x1ab4099473d87da) (w 0x106c243473f84aa 0x1636399858c8e83 0x1cce07e83af0caa 0x1d0e1ad83550ad9)) (q (w 0x16fc2f6c5ed09fd 0x240d081548b7f 0x1d1e0b781630e8b 0x1d2612082490541) (w 0x1aaa3a5c0ef025d 0x1d3639680b90736 0x2340448015005d 0x1d3e1dc83ae802b)))) (q (q (q (w 0x13fa382c70503d9 0x162c1ef45e98bd2 0x15a42be458b875a 0x1d4600083010a32) (w 0x1d4e181845d0881 0x1672332c66509a9 0x19f412a459d8b82 0x19f635185868b83)) (q (w 0x952351c661025d 0x19641ef46ad8d5a 0x1aa409945838b06 0x1aac0974659871a) (w 0x1423aac0c50d57 0x6c4390475780a6 0x1d6e0c081748eb3 0x177c2f0c5e10bd1))) (q (q (w 0x13fc2f785868bbf 0x19523aec38f0bdf 0x72c0d9475f8cc2 0x1d8e2ef84ec8ec3) (w 0x1d960b2827f04d1 0xb1a3b3c3b90e6d 0x11e426e45738ae6 0x16f62df85bc88f3)) (q (w 0x167c2c345bf88e2 0x1da6062875c8b0f 0x13fc14c85230be1 0x155e2b585568ed7) (w 0x1d8a2b5c28309c1 0xb7c19a476d8946 0x99c010817485bf 0x3f43b5476f84ca))))) (q (q (q (q (w 0x1dce062812e8ee3 0xe323bac18904d1 0x99a2cdc59b0d4e 0x60c2724777813e) (w 0x10223bcc4230812 0x1df6211877b82ce 0x1dfe25c82190935 0x5a43c0c2dd0819)) (q (w 0x157e2f0855e82d3 0x92415145e1852e 0x1e1620d84dc8f07 0xa623c3c4b509e9) (w 0x61c215478981fa 0x12e410c849c8f17 0x1e3e07e83ae8f1b 0x132a2b8c571058d))) (q (q (w 0x1e4624c84a10482 0xf823c9c42702a9 0x167c2c847958cce 0x157e2af82948b23) (w 0xeb23cbc3b90f29 0xb3a39cc4ff0e72 0x106c24047998606 0x99c01082648f37)) (q (w 0x1b7604b86dc8f3b 0x1d9232dc5070cb5 0x142c1e747658192 0x145e28b8000879f) (w 0x228cc5190001 0x144c00045118a22 0x628a80008a27 0x53228ac53b0299)))) (q (q (q (w 0x14fc0a6453b8a7a 0xb1e2b782c6829b 0x14a227fc5f109fd 0x167c29545298bae) (w 0x14f62ec85748a57 0x1452288c5db0a21 0x176c16345158bb6 0x144e2e88512858f)) (q (w 0x14ea000c5b90001 0x165428b453b8b72 0x14fe2ca85708a2f 0x14622a1c5690a85) (w 0x61c20245198ad2 0x15a62828766880b 0x1e5a2b7c13f0e99 0x1a7414a45718a0a))) (q (q (w 0x165619184848aeb 0x167e1b180a50935 0x16e6002809f0ce1 0x6d22e8c1c70589) (w 0x28c15382a3038e 0x16f423a45d7800e 0x176607887728b7b 0x12822edc3710e49)) (q (w 0x11aa2f8c49b06e6 0x1462338c4f903a2 0x1e12392c0c3017e 0x27c1b1474d896e) (w 0x1e5e36081b48ecf 0x12723cfc5190b45 0x3c439647a186a6 0x137c20182648f47))))))) (q (q (q (q (q (q (w 0x16f622585bc8f4b 0x13c23d3c4a30931 0x1b2c1c647a98bbe 0xd641ce80b9075a) (w 0xb4405a83908d97 0x1eb62c683ac8f57 0x223d7c4490881 0x82434047b1803a)) (q (w 0x1ece251848c8d03 0x19622d5c53f0b55 0x1ed61ce80b9027a 0x70c229853f0b69) (w 0x16d609e872c88a7 0x1146228844f0cd5 0x15e628c857905ad 0x19c6260867109e9))) (q (q (w 0xeb23dbc45b0905 0x16e21dec0f1077a 0x92427d45b9814a 0xf141e382ce8f73) (w 0x16da3dec4fb0f77 0xddc39145b78a36 0x1efe12082a28e47 0x1f0624282f30905)) (q (w 0x12c23c8c3ed0f21 0x12c626884d5046e 0x101a3e1c4bd0935 0x146c2d647c585a2) (w 0x103417784088b5b 0x166e2cd83de85df 0xa8c3e3c49509ed 0xa9411e822a8f93)))) (q (q (q (w 0x154409747cb854e 0xbc417a868c8aa3 0x1f3e08082a48f9b 0x2942eb41b18362) (w 0x113e22784708baf 0x5523e8c22104c9 0x7bc2f347d38576 0x1f5625184de8bcf)) (q (w 0x1024203802502e5 0x9a411d822c8faf 0xe4c27047d984d6 0xe423eec26d0fb7) (w 0x11021aec35d017e 0x109416747df88b2 0x1f8e21084068fc3 0x1f961d0839f059d))) (q (q (w 0x194a3f3c3930e6d 0x1c6a329c377063e 0xb3a38dc2cb084a 0xaec27d47e988ba) (w 0xadc27c47eb88be 0x8aa3f7c4c30fdb 0xa843f8c2a50142 0x17ac375848c8fe7)) (q (w 0x1fde13e84e08feb 0x1fe615a82150545 0x13923fdc0ed0d45 0x62427247fd8502) (w 0x1ffe22b84270906 0x9a2400c4c302a9 0x1fd226dc4db0806 0x12e43fb480387ca))))) (q (q (q (q (w 0x8840d382a08fef 0x201e3bc87d6900b 0xa8a404c1d109f1 0x87424e480b8442) (w 0xa140aa480d8972 0x204602c8082901f 0x1262409c46509ed 0x8843b7459f8b3e)) (q (w 0x205e0c5842a902b 0xb3a40cc1270759 0x118c3f2481b88b2 0x207e0388008903b) (w 0x15ee35e857b0601 0x2086213841b02e9 0x201a411c4c1059d 0xb3a403c4e50506))) (q (q (w 0x9043c146718ce2 0x20962ce84748f07 0xe341c5801105ad 0x1f7e18187de904f) (w 0x15da2eac5d507bd 0xb2c1e542c7858e 0x20ae06281329053 0x1bd2416c3190e1d)) (q (w 0x1c8c16746f58686 0x121a391c4570f9a 0x20be26f87cd8312 0x89a418c0c50ca9) (w 0x128c24e4833847a 0x107620e870a906b 0x84a385c225054d 0x106c40342138a9a)))) (q (q (q (w 0x201e29f85cc8a9b 0x110422183070365 0x20de2c385c88367 0x55241cc4a30921) (w 0xa1c272483b88ca 0xb643f1483d8846 0x20fe19b86688fc7 0xe2a420c3590719)) (q (w 0x1a1c151484386b2 0x2e41ac8658908b 0x159e29285668cb3 0x1372423c4c309c1) (w 0x13da424c4f50ca6 0x135c27a484b897a 0x173226bc4630902 0x73c27b484d8a2e))) (q (q (w 0x137c1bc84c8909f 0xd0441283ce90a3 0x214e0c88434904b 0x114625684ab08a1) (w 0x1112256c0f30759 0x6b41534855835e 0x21661f6844690af 0x3d607a80f90a31)) (q (w 0x3e607b80fb0a2d 0x216e152823d054d 0x21761bc836f0931 0x14242fc07303d5) (w 0x6b41524051835e 0x218e0fc81e890c3 0x7b2432c36f06c5 0x13e2433c70502ee)))))) (q (q (q (q (q (w 0xe43a84869847a 0x7ac28781ec8073 0x21ae0b184088a1f 0x12c23b3c36f0ecd) (w 0x8941514807900e 0x21be03b81ea90db 0x2340c782f90029 0x2360c38176802b)) (q (w 0xa82438c16303cd 0x1212439c2a50142 0x3c40984875839a 0x53c0fc86e090ef) (w 0x21ee04e800890f3 0x128424c8241044d 0x113622684ee90fb 0x120a43fc16d04d1))) (q (q (w 0x61c0b948818396 0x11ba0b9c407081a 0x1d8422048838646 0xc8c1e54761888e) (w 0x1242442c4f909ee 0x66c2484887841e 0x222e2a481d89113 0x7e00e801f0819)) (q (w 0x82e10582ab0525 0x206a446c46909f5 0x1094240481b8dca 0x224625a859e911f) (w 0xaec27b489390ba 0x1a2411d815508be 0x29444984e10e4e 0x224e25a849b0932)))) (q (q (q (w 0x2256221831b088d 0xe3244bc85d0b3d 0x5042fd4899818a 0x227622d84429137) (w 0xd4c449873b0c81 0x5540d3844705f6 0x138434487270476 0x126444b849b014a)) (q (w 0x1cfe062873e912f 0x7a40f380450f61 0x67c3d8c2a510e6 0x13dc1be84c6913f) (w 0x22860cf8154898f 0x228e0b580c904d5 0x121c190c32108d9 0x1754269446d8906))) (q (q (w 0xa9c0e382a289a7 0x22961f6840c8bab 0xa82453c3ed0811 0x28c24e48a98486) (w 0x6240c181e69157 0x117c26387ea915b 0x128431e44c78576 0xaec3f947eb86a6)) (q (w 0x22c61b88362915f 0x143a404c80909e9 0x21e2459c1ed0346 0x117c22148b588ca) (w 0xa9245cc1a3116f 0x22a245dc19f0e06 0xeec30b48a98476 0x8ec13546178772))))) (q (q (q (q (w 0x22fe22b8482917b 0xa8a460c3b90c51 0x13da461c6ef0456 0x160c42048c5896a) (w 0x231e1f3861e8b07 0x111a464c32308d5 0x128c3d048cb835a 0x22ae455886c8f43)) (q (w 0x232627b88c909f1 0x7c466c16f03d5 0x217e0b0885e919f 0x234600d802103d5) (w 0x9a413288d390f6 0x1eec18f83ca91ab 0x68c44e48d786fa 0x138417a878a913b))) (q (q (w 0x1e2c27248d989be 0x236426483790596 0x1d2402582a28f17 0x79a46dc2410492) (w 0x6da46ec1cb039e 0x1be246fc1eb008e 0x13ea37cc4570f72 0x120a3dcc4f711ae)) (q (w 0xadc27b48d78836 0x130437a48e18986 0x23961a782ce91c7 0x16fe281844b0b7d) (w 0x10ba473c2bf09f1 0x66421a48e985ea 0x23b6211840891d7 0xf72477c3b309f5)))) (q (q (q (w 0xe6c1dd87a30cba 0xf9c33785ec91e3 0x23ce179842e8cdf 0x90424b80a50459) (w 0x23d61208264892f 0x8b247bc04703cd 0x23e61348265013a 0x7aa47dc3990c7d)) (q (w 0xc9c02e48f791ee 0x137c1bc881a864f 0x124a40dc4e508da 0x20de1ac8841106e) (w 0x23f60c5818703d5 0xa8a236c42708d9 0x58c0aa421b8436 0x6ac43d48ff87de))) (q (q (w 0x15f2480c2a3054a 0x6b43a445438a86 0x15cc03485188afb 0x1c36281870c9207) (w 0x171a1a3c347111d 0x68c43145c78a06 0x1e8e09c87a2920b 0x23c2263c153098d)) (q (w 0x53c23648f18272 0x19ce283867288db 0x2092280c5010e69 0x1406747358a16) (w 0x89445540cd819a 0x11ae0e5846a819f 0x1b6289852700d9 0x126a289c04d0611)))))))) (q (q (q (q (q (q (q (w 0x1f62265c5f10996 0xf9c1fd452782d6 0x22ae0e581b6904b 0x22aa483c43d009e) (w 0x99a455c1e711ee 0x140ba4909847a 0x5b446c4175845a 0x243605184a09217)) (q (w 0x1d1610c82230e89 0x10ba485c90b04d1 0x1b62177c40905de 0x9da36cc40f05a2) (w 0x105a13bc5150ab2 0xb4c3a144178b5a 0x137c12082668a2b 0x110c44a846e8ab3))) (q (q (w 0xbe17c802e88df 0x13ea2d6c077010d 0xd64246489588ca 0x24460e582a0921f) (w 0x244e40a81810fa1 0x40a48ac21502a9 0x13643982a5009a 0xa923d8c1ad0f61)) (q (w 0x7a248bc9150572 0x245c153491983fe 0x1f440108266922f 0xaa4150491b8442) (w 0x13041bb84e0923b 0x7400d8268923f 0xbcc17884e49243 0xb6e16d833485e3)))) (q (q (q (w 0xbce11082150991 0x11ca491c16b03d9 0x73c22149258b76 0x5b4132492788de) (w 0xeb43d084f09253 0x22a445681548f43 0x9f414081549257 0x24be15b82a2925b)) (q (w 0x24c613f815f04d1 0x123a499c19f10e5 0x83c1f388eb0b62 0x1f5e20d87d68b63) (w 0x137a3eac40f0fa9 0x1c241294935896a 0x83c1f3815b11d6 0xc441b485aa8e13))) (q (q (w 0x123c173817d0832 0xfec1ff84370926 0xf9c0cc870903b2 0x154c2d985a70a3e) (w 0x83c129854f0336 0xfc02e425382b6 0x19a220cc125023e 0x3c4305454f8a12)) (q (w 0x31405c86048aa7 0x181644584fe8b57 0x95a305c5030bd9 0x8743e14257818a) (w 0x1f0e0d388b68e13 0x8de0bc82370299 0x222e35084c30da5 0x47c08d805b0791))))) (q (q (q (q (w 0x221e1ac88868793 0xf7c3edc4a30fb5 0x7cc31d48b789e2 0x18840ad864283e7) (w 0x23aa49bc1dd0d0a 0x88424e49398896 0x1c5e0a987169277 0x4c249ec16103d5)) (q (w 0x113a49fc0fd00ce 0x175c250444f8672 0x25060fd81548baf 0xefc2b9494383ee) (w 0x32413443bf8782 0x122447c43c182e2 0x251e0b78780928b 0xbba4a4c0ff0435))) (q (q (w 0x146a4a5c40911fa 0x10d228dc27504e2 0x3fc00446f78dee 0x253e0d781e8929b) (w 0x10d236fc06f0dbd 0xee41f049518b66 0x255603c81e892a7 0x137a4abc07b0a1d)) (q (w 0x58c47649598836 0x254430548ed87da 0x7e40aa460b8896 0x11124adc1fd12a3) (w 0x257e22c895d8606 0x258625085f106c5 0x1e824b1c15704b1 0x21c23d0c6b70d92)))) (q (q (q (w 0x1a7c09a496591be 0xd044a9469f852e 0x30428649538a06 0x1f943a682ce8183) (w 0xd3e3a0834d069e 0x23c00682e90ad9 0x13c418b803306da 0x4c409783df07c2)) (q (w 0x1a642ee810d0216 0x15942ae852b0a42 0xabc07783c3052a 0x1f043dd400d8a0a) (w 0x1032019c46509f6 0x23ba047c1eb0666 0x7404640ef8892 0x42e1dd84ac811b))) (q (q (w 0x932086c3690965 0x1f9427242af815a 0xa1c2318427062f 0x13f40a2832686d3) (w 0x54c120811f0246 0x8a400380a1012e 0x74c1934229845e 0x25c08f8123028a)) (q (w 0x125c43e80070142 0x8a427c84fb092a 0x74e25a84f8812f 0x12143728323059d) (w 0x2f605e80c08453 0x306247810d0925 0x224a086c5cf07d2 0x443cf422f87da)))))) (q (q (q (q (q (w 0xc9e1fd83fd07d6 0x19c21b6c1ef03b9 0xfae16582cd0bb6 0x125e03580690a2d) (w 0x64e0e0819303b1 0x13e20ecc0a5044d 0x168c08644ad8976 0x12ce22b8484821b)) (q (w 0x41c1dc80fd0f41 0x68c222410781fa 0x7140e7844489fb 0x121c23387e08a57) (w 0xd344724467890a 0x16404445a388ce 0x99447b88d28b9f 0x1e2a338c16d10fe))) (q (q (w 0x13da3cfc8d90482 0x23523d0c2470486 0xf9c24947e191ee 0x234e3e087b890fb) (w 0x1c0a46ac0c70011 0xbd440b48e58662 0x1eea40bc6bf126a 0x1afc49a81d305ea)) (q (w 0x1dee0c6877a91df 0x11524b3c15707f9 0xbec19a44558b6e 0x10841d084e48b6f) (w 0x16bc21b49698506 0x25b61f3896b8bd2 0x9924b7c3b309e9 0x167a4b8c23d0486)))) (q (q (q (w 0x57c47c497387d6 0x25de154855e92eb 0x190240dc81b0905 0xe9444c49798ad2) (w 0x25f61dc865092f7 0x25fe15a82b902a9 0x25e24c0c3590921 0x261609b898391f6)) (q (w 0x1f3a4c3c16b0fc1 0x2d442047cf8356 0x262e03d81ec9313 0xae448b81c90245) (w 0x26361cc85688393 0x174615185d1054d 0x184133829f03d1 0x3b40978131016a))) (q (q (w 0x4cc33f81de931f 0xa9c0ab80b50322 0xa9233fc26504ce 0x1ec0f549918396) (w 0x14bc35b88b69327 0x233245bc52d0b2e 0x31433148cd80f6 0x17f40ad8618932b)) (q (w 0x139441e842711fa 0x15c42ab839304b2 0xcd22fec4ff0ad2 0xcfc1df499785a2) (w 0x1dca1dfc3df07c6 0xb5a356c0c50d5a 0x7e448a42c7858e 0x263c43f815f0f3e))))) (q (q (q (q (w 0x19c05a861904d2 0x8840768131025e 0x266603c8704931f 0x9a40c381c91229) (w 0x138426f80db01be 0x7240aa40df8506 0x48a4cdc7650393 0x13c24cec2a50082)) (q (w 0x1184222499f8772 0x80c213881a88c3 0xd4c1c9859a9343 0x166e25c880d09c2) (w 0x268e167842909c9 0x26960e881cd11ad 0x163c27086eb1071 0xd642c583ad0726))) (q (q (w 0x92406d84e08b1f 0xa0c2e882a304ce 0x163e078858e9073 0x269e450807b0bf9) (w 0x18644d4c0670cc5 0x187406285fb134e 0x11c2fe8154934f 0xa944d38009034a)) (q (w 0x3142cd82090ff6 0x1862023c2250c3a 0x20ac03080670e0a 0xae414d88b702aa) (w 0x17ec2cd80470552 0xb2023c61d018a 0x1404e80e7031e 0x132411582cb015e)))) (q (q (q (w 0xe4c27084e50482 0x1a84023863d0b06 0x11e30e80c50c82 0x18403388bb0c31) (w 0xa14143873f02aa 0x11c264c61d04da 0x187406287fb0412 0x19041dc85fb0d42)) (q (w 0x13c42cc83be808f 0x139428c84a30726 0x186447e80f709be 0x184033806300ca) (w 0x187445b89950ee6 0xae40aa83b9050e 0x11c15182a9056a 0x17ec30e80c50ff6))) (q (q (w 0x4dc0a286a10c82 0x5e41cb866a808f 0xacc1588355061a 0xef41d7825907be) (w 0x1b2428e8597116e 0x14bc298852d04da 0x3c42ec85510d5a 0x4dc10480c50786)) (q (w 0x1382031c6410c1a 0xa1412480658fce 0x1a8c07685d10546 0x18341e1813700c6) (w 0x187402380c50c82 0x263a023c9850d42 0x2672031c0ed0f5a 0x177400484f10552))))))) (q (q (q (q (q (q (w 0x124405785c31336 0x18c06f84a305e6 0x88410a863d06b2 0x1b8c32081370412) (w 0x236c0e440638506 0x138400481870202 0x36c06b80c909ca 0xa0c371826704ca)) (q (w 0x19041dc806281af 0x2614350814901ae 0x18f2031c5fb008e 0x4dc10482210b1e) (w 0x51430683c30506 0x247445b40d78c82 0x3b4004812f0096 0x99c41c80b50192))) (q (q (w 0xa0c371813701ae 0x19040a2860d0786 0x2614350804700c6 0x35e06289a880c7) (w 0x1bac1c687db0921 0x197c2f5826d0b0e 0x8244b140df8b82 0x256424a840882f3)) (q (w 0xac646d81548393 0x1932159c0f10e55 0xf841ef83410732 0x72620d81c8877f) (w 0x13921e1c4230815 0x444151455190a2 0xdf417941198232 0x4dc14180648b07)))) (q (q (q (w 0x11c2c186a10766 0xe6439b404780c6 0x1a841d981370c7e 0xf32023c04700c6) (w 0x11e03180470232 0x137c1bb82f50745 0xee43d4406389c2 0x109c101848680cb)) (q (w 0x7dc0f443778696 0x7a22c1c19f079b 0x57c0f5459980de 0x74c115459b83f6) (w 0xaf407f81110fde 0x66c4c0860081ff 0x130c14284e08b87 0x1b7404e80e68ba3))) (q (q (w 0x1c9c35f84c10456 0x2762e88029050e 0x66c30987430921 0x17a407880fb00d6) (w 0x18922fec6a30cc6 0x66c06283850922 0x128c30c85e90bfa 0x13ec1e5830b096a)) (q (w 0x55434584c10396 0x26022fec209054a 0x128c31e86018336 0x20ac27086bf0a5e) (w 0x18742fd80670992 0x186409b814501fe 0x1ab2309c3930412 0x8ac30e86bf04da))))) (q (q (q (q (w 0xaec2fe80ed0142 0x184c0a4809d02aa 0x17441cb8209026e 0x257204ec393008e) (w 0x108c1f787e508ba 0xe7c25a89350b3e 0x18f41d981d28bfb 0x1a9c2cb884107be)) (q (w 0x19c41585310a5a 0x4dc15e81450bf6 0xeec3944613818a 0x184c30686258bb2) (w 0x274309c1370c3a 0x268a04ec0470c32 0x55422e87e5050e 0x13e40e584c1036a))) (q (q (w 0xa8436087ef09f6 0x39a326c2bd0232 0xeb2335c029050e 0xecc36ec591070a) (w 0x72c27d865f0d46 0x26c04a866b02aa 0xa8436080ed0206 0x19ae1c985d10546)) (q (w 0x12d4394c72702a9 0x1cfe3cc84408e57 0x1cac36486cf0c79 0xeec07882bb0a5e) (w 0x1874306866b0bb2 0x1862335c3930ba2 0x19340a4866b0c26 0x2760238137013a)))) (q (q (q (w 0xaf423283470f79 0x18ec1a084768c27 0x103c30981f30bf6 0x19c2fd447789ca) (w 0x61c13480b50cc6 0x186409b8477122a 0x11de14184e5028a 0x19ae04e80470726)) (q (w 0x19a42f483410b85 0x1e6603381dc8b87 0x7cc27f85490bf6 0x17fa309c6130c32) (w 0x13fc2e185490f32 0x121a2e1c61903e6 0x137c25185c3107e 0x184c48a81870302))) (q (q (w 0x11dc06d826902ae 0x8240a28283026e 0x274023866b0442 0x170e360800888ef) (w 0xaf423b85ff8f3a 0x27414186e3008e 0x804232848488ef 0x18f41dd858e8c27)) (q (w 0x163e11082090c1a 0x163a335c7e90e7d 0x27423b81370506 0x163e3e986c088ef) (w 0x174427281870012 0x99c132879d01b6 0x27414186e308ee 0x238c3a0409d808e)))))) (q (q (q (q (q (w 0x56c0f7863712b2 0x147428f825903b6 0x132441585310a66 0x17ec31d80c500ce) (w 0xa940c8850b0c3a 0x514104813701fe 0x13ea07fc047057a 0x10943dd82cf08c6)) (q (w 0x11de27084e50982 0x1f943dd86f509ad 0x18ec23b83a1073e 0x3fc23bc2830a16) (w 0x18da07fc047057a 0x55c0ad863d0392 0x14741d6825906b2 0x14bc298826d0d92))) (q (q (w 0x82406285d90d5a 0x184c48a41c981e2 0xd2c1bb81c90c3a 0x142c306863b0776) (w 0x11c09b80ff0292 0xd64348863c81ff 0x2d435d44c986a6 0x14dc2ec812f0c3a)) (q (w 0x3c426483ad0b26 0x193426bc60d0776 0x4dc023809d01fe 0x56c2a2409d8c32) (w 0x1a405e86bc81ff 0xebc43b8367061a 0x1b241748537075a 0x17a43ca84ff0e6e)))) (q (q (q (w 0x2f607883bb0d46 0xd9c186806b1205 0xeb41d7887706be 0x1cdc36482e90a6e) (w 0xeec2f4879509fe 0xcfc16342e981e2 0x5640ad83550676 0x9641c6838f07c6)) (q (w 0x14b428e86a70b2e 0x19c062882b0a62 0x18fc2fd861d0732 0x8243698619026e) (w 0x1892163c09d028a 0x18fc306861d0732 0x4dc16386d30677 0x1bf424842c7813a))) (q (q (w 0x17ac39b86eb0766 0x18fc31e839906b2 0x210a19fc137057a 0xba431e436785a2) (w 0xcfc30c81370c1a 0x11c10482c70442 0x1cd2163c09d0da6 0x18fc2fd863b0732)) (q (w 0x72c0da845703e6 0x13ec15086c10892 0x4dc0a28119057a 0x1b4c09b833b0233) (w 0x7ce1638047013a 0x9fc19dc27b02a9 0x14ce15d8910867f 0x1cdc32f86dd0d45))))) (q (q (q (q (w 0xcfe19f82668a8b 0xe32159c3bb0565 0x1cdc3518587074a 0xecc26946138cbe) (w 0x14cc27b84fb0946 0x99c19f826d0576 0x18341cc82b3016a 0xb1c0f981190c7e)) (q (w 0x11c04e86d3026e 0x27619c856c808f 0x4660a981cb0fe1 0x8ac00381b510e5) (w 0x7ce08c88c90986 0x120a163c7970541 0x2642101c4270406 0x174411544d38576))) (q (q (w 0x6d423180070fca 0x6d626982a503e6 0x71426088d308cd 0xaec26982a51026) (w 0x8ae15d889483e7 0x2ca101c3690405 0x180a04ac0950702 0x11408140b38772)) (q (w 0x15b615a87be88cf 0xf2a0d3c1a702a9 0x8042608485069a 0xaec115881308ca) (w 0xf2e48a833e869b 0x1a32301c0fd0a89 0xeec2a246258696 0x35c30e464d81fa)))) (q (q (q (w 0x25a06bc619026e 0xeb41ac84c90d2e 0x1414284839307a6 0x38434b40978a16) (w 0x210431e81d311de 0x142c2828509012e 0xa1c2fe872a812f 0x1c1c0aa81910c7a)) (q (w 0xaa416082bf0d3e 0x1a7436486a7012e 0x314033852f0a62 0x4dc0a480fd1062) (w 0x1a842fd862b0c3a 0x17440aa40978da6 0x204c19183690fca 0x35a070c4f909ee))) (q (q (w 0x11c30c85fb012e 0x183405e861c812f 0x135c1dd81c8817b 0x35e285863b0c1a) (w 0x51405e86a10da6 0x186409b861d012e 0x2f61608894812f 0x23e20e4c18b0409)) (q (w 0x2084272420582ce 0x99c132879d01b6 0x198449f40db8506 0x183226bc1370bf6) (w 0x4dc26b81450c9a 0x135e023862b0c32 0x11dc29782a90ae9 0x4dc2fd8149127e))))))))) (q (q (q (q (q (q (q (q (w 0x11de07e86d30d42 0x5540d9821907e1 0x115c259879b0402 0x12644ac83ee8aeb) (w 0xd4c1ac863d096a 0xa642b285910216 0x18342ba86390332 0x11dc0a283770696)) (q (w 0x11c315861901fa 0x36c10482830d42 0x135c369850b0c76 0x246c2e14047812e) (w 0x219449d40978442 0x114a06dc4b50d7e 0x114e27684f1062a 0x55223bc53302a9))) (q (q (w 0x74c27d84770232 0x1e5407b809c8233 0x2761ca83970a8a 0x1f9223bc2010b9d) (w 0x47c08d84e1064a 0x2b414282b50ada 0xd1402d8084864b 0x16e014883d0fca)) (q (w 0x1a8c39b86a712f5 0xeba1a2c0c50bd6 0x1e5436484d7861a 0x22299c3b70bd2) (w 0x604041456d9236 0xae40aa80530052 0x1f4404b856d056a 0x11dc0aa45758dc6)))) (q (q (q (w 0xa922e1c34b06ee 0x1408145cf834a 0x245449745fd8006 0x714041464d82aa) (w 0x24840aa891700b2 0x1a463fc80270eca 0x4622e7c2b90b9d 0xadc3e941198fde)) (q (w 0x11de1a584768d2f 0x186a34fc2010f6d 0x109427246ad81fa 0x139236ec7e5059e) (w 0x11416f46fd884e 0x12140e48480808b 0x1cae21481548393 0xbe43b7826101d1))) (q (q (w 0x138426082cf12d2 0x1cfe14187e509ca 0xf1e16083c71119 0x1394270872b1045) (w 0x1cae14187e50ba2 0xcfa3b2c0bf0d45 0x2b4072433f8442 0x125c07c87648f2f)) (q (w 0x9ec3b7476580d6 0x25823ccc151042a 0x4d23d4c267018e 0x197c290855f0d02) (w 0xbce17984e08abf 0x1f941f2878512e5 0x74c2248323086a 0xa8a3d6c4b5118a))))) (q (q (q (q (w 0xcfa0dac4fb036a 0xa1c37e433f900a 0xa1425c84e08dfb 0x13841c080e48f6f) (w 0xe0614187e50dba 0x137a3dec2b502a9 0x1efe25a82870846 0x2be1cf80af01c9)) (q (w 0x192a3edc4590f35 0x71c0d9464b8772 0x29434441b38886 0x126a344c4990936) (w 0x12620ecc49903b2 0x15404147e790ca 0x167a02ac0dd0fca 0x138426f839f0806))) (q (q (w 0x110418c84fa8107 0x1f1c15041b38366 0x10dc21981910892 0xcfa3e3c3e507e6) (w 0x76219fc4c70576 0x12d436280e1047a 0x3844d281548fd3 0x24d425a8285050e)) (q (w 0xaec3df81548fe3 0x11241f988e10f8e 0x1a323dfc3e50866 0x1f1e20d84571092) (w 0xeec27c86950c19 0x8323fcc4e70766 0x9640bd85e10326 0x1a4062825701fa)))) (q (q (q (w 0x66430281df00d6 0x13fc2ab854902b6 0x138425187f4841b 0x226431e839307ce) (w 0x197c2c384c90d8a 0x226442087ea8993 0x824264863f0732 0x31412b825904da)) (q (w 0x155c32f858702b6 0x103c38844c989fe 0x21041fd87f50726 0x197c2c3835907ce) (w 0x2582302c5ed0b4e 0x824302863d0bae 0x155c0ad80c504b2 0x18e4106862b09fe))) (q (q (w 0x186426486410c32 0x83631b83ef0c72 0x19aa264c7df0db9 0x13043e181550852) (w 0x18fc2e884e509c2 0x210431583930732 0xe641c64429841e 0x224c250863f06a6)) (q (w 0x82430e84290c7a 0x18ec312889a8853 0x18fc1cc8411068a 0xfc41fd840f126a) (w 0x197c2c3842907ca 0x31412c85ed0b4e 0x13fc2ab825704da 0x1db21a2c61d0c6e)))))) (q (q (q (q (q (w 0xec2bd84e10622 0xeb41c98397072a 0x161c1ac88410e76 0xee1dc865f0b22) (w 0x27c1c6839301c9 0x12844b083530132 0x210401d88fa8133 0x14ea214c65f0b0e)) (q (w 0x156c27684f10386 0x133426f82790946 0xd5422941c384da 0x1044267889907b6) (w 0xb9c0e1863f0732 0xfec1ff840f02fe 0x10a431e809907ca 0x8cc1a286410772))) (q (q (w 0x95c12c826d0412 0x10c40ad80d3018a 0x155c32f86990b0e 0x169c29285dd09fe) (w 0x26631b861d0bda 0x3b430682bd0f91 0x5fe09981350276 0x186402380990419)) (q (w 0x16dc1d540998c3a 0x21041c883d305a2 0x70e2c8858706b2 0x1fa407087090fa5) (w 0x9b43ea40e1896a 0x172412b83fb091a 0xf9c0e185550b52 0xd2c070863d06b2)))) (q (q (q (w 0x18403385fb0406 0x314285863b02b6 0x38431e41c38c3a 0x226c1ec82031082) (w 0x1a8429085871056 0x314285863b0da6 0x1ae413c40e18c3a 0x9640dd817b0466)) (q (w 0x15540ee81df04ae 0x3140e180e10a8e 0x56c069863907de 0x1b4c350861d0c6e) (w 0x7140aa40e18a12 0x12cc2e887ff02b7 0x11043ef83290fca 0x35a0e1c4570dda))) (q (q (w 0x1e1c3dd860d0276 0x115c1a381c307e2 0x1b4c285863b01c2 0x187430c80990d42) (w 0x55c1b6808a8133 0x5cc206801f0032 0xe5c108857881af 0xd6442080df0722)) (q (w 0xfaa070c65f0b0e 0x167c05288650a9a 0x80e25a86c50932 0x1702106c3770fad) (w 0x82405288650dae 0x1d8c251849b0932 0xee4106863b0896 0x38431e82030c82))))) (q (q (q (q (w 0x19c03580690bf6 0x1874062861907ea 0x1eec0da42338c72 0x14e20dac203057a) (w 0x76c0bd815903e2 0x8240c885c104b2 0xaa411c82a3054a 0xee422585c70ec6)) (q (w 0x18ac31d81b50c82 0x3ec07b860d041a 0x4ec44d80ed01fa 0x1f8c1198663026a) (w 0x148430e80c50132 0x13fc2ab85490cbe 0x186431c85250bba 0x6d6104825882b3))) (q (q (w 0x18f420681790941 0xe3442082d106a6 0x56431f83990ed2 0x161c30e80c50132) (w 0x56627f85570cbe 0xd2c3c2881d0901 0xaa42f041798836 0x16cc0cc80fd0f5a)) (q (w 0x27439b41db8bda 0x46417087ba813b 0xeb402d82bd0e86 0x27409d81290c1a) (w 0x18ac3fc87bf05fa 0x12d40bc863b03b6 0x17b42d9865f0b22 0x1ac03083f30c72)))) (q (q (q (w 0x16e03385fb00d2 0x55414284b909bd 0x106c1a783770402 0x75c0da82a08233) (w 0x18ac21a82a90322 0x18ec49c844b0b8e 0x16c32083b90232 0x187406280670bf6)) (q (w 0x14942ee84ff0aae 0xf9431c85ed0b66 0x134c464405b87e6 0xfcc0bf84b5057a) (w 0x10d20bcc13501da 0xee422585c70cee 0x18ac31d81790c82 0x3b407e860d0232))) (q (q (w 0x198c09a813b1136 0x148430e80c500b6 0x16cc29285dd0cbe 0xfcc1f286390bda) (w 0xf6c1dc84b080b7 0x15dc16b82e305ce 0x1a424b85110b9a 0x146c2e0417980d6)) (q (w 0xb8c15385730412 0xf6c18a81bf0322 0xe943158433086e 0x4d407680fd0752) (w 0xe341aa835b02f2 0x16c31f83990ed2 0x5641f283f30912 0x161c34c85d30b66))))))) (q (q (q (q (q (q (w 0x197c29285ed0a42 0x18640238639018a 0x16e04c83f50c3a 0x18720acc7c302a9) (w 0x1eba070c3f501c2 0xee416787630606 0x19043f184a3096e 0x18f411783ed112e)) (q (w 0x2102070c0e102ff 0xd540bc41b58bde 0x1a642e9838d06b6 0x197c29287690b0e) (w 0xe640da8399018a 0x3141fa80e10c7e 0x1864034806b0c3a 0xc9441e81a681c3))) (q (q (w 0x18ac0768393054e 0x83c09a838d0c1a 0x14842c3813b0412 0x31432f866301be) (w 0x16c070861d06b2 0x16c0bf80470132 0x3140da40df8132 0x37c31f83990c3a)) (q (w 0x5a41a588f282ff 0xb4432b817301ae 0x198c3b485491136 0x18f41f680c509fe) (w 0x37c31f839902fe 0x1864023805b01c2 0x1fc202dc0990c3a 0x60446b40d78836)))) (q (q (q (w 0x106c3eb840906d2 0x1f1c471868c81bf 0x106c06b80df07e6 0x1a84369850b0c76) (w 0x236202dc09900b6 0x99426f876f084e 0x14cc2b940998506 0x1ac095812d0a32)) (q (w 0x10540ca40d780d2 0x35c16a84d503be 0x99c135826d02ae 0x210416980b5017e) (w 0x18fc1cc84a71086 0x128c10482350132 0xf9c1ac87f50926 0x17b428f85250ba6))) (q (q (w 0x18642f586eb0d4e 0x6643b840d78c6e 0x37e10482210c56 0x37c25085b912c1) (w 0x18e41f780d70c7a 0x18ea06bc61900b6 0xb4c1ae40e18d3e 0xed41db857b0ea2)) (q (w 0x5a61ac83ad0762 0x1a4437181b10011 0x10c4141803b0d2a 0x183442088fb0c56) (w 0x3b407880fd025a 0x19c03585fb02d2 0x17ac353843100d2 0x1d820b9c5e90d92))))) (q (q (q (q (w 0x30c17d81690062 0xa3c07e81350762 0x1caa0b4c3590862 0x1e7a0bfc7c30ea6) (w 0x99c13480af0992 0xec1de80b50c1a 0x10c4141817f0c82 0x5cc0b4862b06b2)) (q (w 0x17a4364865f0a42 0xfc430c85eb0d4e 0x9da057c6370c7a 0x12a40dd84d502f6) (w 0x12440ee81df07ee 0x9a410481570926 0x19020bdc24f04ce 0x9fc2808155067e))) (q (q (w 0x210405a817b04da 0x2bc31f83991086 0x5cc0b4862b0f32 0x1a9c37586c90a42) (w 0x17a432f85d30a3e 0xd6429285ed0bd6 0x1864069863d07e2 0x25dc46240af8c6e)) (q (w 0x1f9404c845d0412 0x5a614186bf096a 0x173418884af0ec5 0xd6c1aa84970ea2) (w 0x41c3a783ad0556 0x3f40b486410772 0x1ac03484890862 0x17a4364869d099a)))) (q (q (q (w 0x15429a41078c32 0x1f44133856d029e 0x88437188151226 0x41c31540558506) (w 0x19c2fd806100aa 0xc341ed40558c32 0xe3a083c3b70f1e 0x12c20b9c38d0a2a)) (q (w 0xed42e685730826 0x15a439b87650a32 0x1a40b9812b017e 0x14942e9839900d6) (w 0x135a034c5eb0d4e 0xedc39b83db0252 0x17a42cb86c900d2 0x15431f83990a4a))) (q (q (w 0x15624486370c32 0xe140cb81070ea1 0x1d3c10483ad0ed6 0x2fc32082670772) (w 0x4d40b480b50186 0x14942cb843101fa 0x197c29085e90d92 0x1902034c2830c32)) (q (w 0x36c15484a300ca 0x88437180970132 0x19614180690c56 0x152c208841503e9) (w 0x64c0cb8517064e 0x8240ab876b03ba 0x147c2af826704d2 0x4d405a85ed0b4e)))))) (q (q (q (q (q (w 0x382034c65f0a42 0x13540aa840f0822 0x1a4136827f04f6 0x50444d80c3017e) (w 0x10c407e8683026a 0x197c29085250ba6 0x3b43ac40698732 0x1b8c05a856d026a)) (q (w 0x1b82035c22104ce 0x201431d81d1039a 0x9fc26a81550822 0x18ac3cc806b04da) (w 0x19431f839900d2 0x149432f85d30a42 0x15424486370c32 0x11c02d80d7015e))) (q (q (w 0x19609d860c80ab 0xddc1b486f50391 0x2643b784c1029e 0x6643c440698506) (w 0x170c1a6891480d7 0x18403385fb06ee 0x20dc1ec8132812f 0xd6424985cb0a6e)) (q (w 0xd0c2e281dc8133 0x9a41c0815708c6 0x1e6404b8099016a 0x1524291806b0c56) (w 0xf9c1ac84930b96 0x11c14186190c6e 0x142c31d80690412 0x16c02a86a10da6)))) (q (q (q (w 0x12d411187e6812f 0xfbc04b863d0d7e 0x18ec03482830c72 0x15435086d30a16) (w 0x14ac161409780b6 0x1eec416891f0452 0x1afc11082190ca6 0xfc41a38787118a)) (q (w 0x1a404b81c308ae 0x1b4c28582830c76 0x15602d80550d42 0x124c25182090f49) (w 0x101c1c9836680d3 0x9a204bc41b0a9a 0x242204cc40d0f56 0x174446483931312))) (q (q (w 0x2be14181530986 0xf1c306813b05d1 0x26439f80af02aa 0x1df42f586a7012e) (w 0xa0c31e83f306b2 0x4ec15940978c32 0x1e340aa83c70c1a 0x136c3b38423016a)) (q (w 0x24d410183930fca 0x25e14180970d7e 0x245c00481a502a9 0x3f431586e3064a) (w 0xef41d6860d01da 0xd643be85e90d92 0xa0c1e0863d07e6 0xd4c3d384ec815f))))) (q (q (q (q (w 0x177431d83ad0896 0x15942ae81190b22 0x3f4301806b1136 0x1ea410482210c56) (w 0x19fa06bc3b90506 0x1514033862b01da 0x226c2fd84950c06 0x36e141811912b2)) (q (w 0x82403586ff1271 0x3863e882650c56 0x226c19b80710109 0x241ef83db00ae) (w 0x3742f180c70d32 0xb3c0aa82670726 0x12e424a84e509da 0x20c20184a3096e))) (q (q (w 0x18ec22580e102ce 0x2bc06b83e501b6 0x25a404b86410772 0x16c02a82830782) (w 0x15e31c8619008e 0x1f9437a84630f35 0x106c4ac84e50982 0xa0c350850b0c76)) (q (w 0x1cfc22e81b28107 0x1df42f586a70132 0x18f41ac828302fe 0x1fd43758068812f) (w 0xd6404b83e50bd6 0x167a034c2830c7a 0xfb435f84b5073e 0x272034c28300d2)))) (q (q (q (w 0x1b241d680fb024e 0xee401d85e90186 0x1bd43ed403b86b2 0x106c272839f0fca) (w 0xec31e40978506 0xc1c0d488588077 0x1ea40aa82230012 0xec1f6877d0efe)) (q (w 0x1a432080970c76 0xf0404180570862 0x15402d80470506 0x103c12d84088077) (w 0x174c25184d50936 0x15e13685250cda 0x1a1447585e70c75 0x206439b40699272))) (q (q (w 0x134403584a30ff2 0x101c133840f0412 0x210c42082d1016a 0xe6431e83f306b2) (w 0x17ac35385250ba6 0x18e42f486c90d3a 0x77c2c7871880d7 0xd5424e8179097a)) (q (w 0xe3c004835306b6 0x31c0ab8167071a 0x37c1338265016a 0xe641fa806b0912) (w 0x1a9c29285d30b2e 0x18e427f85490bd6 0x2064420406b8782 0x1a4315408386b2)))))))) (q (q (q (q (q (q (q (w 0xd5403881790aea 0xe341c7800906b6 0x2d406383e50806 0x37c13387a904ca) (w 0x226c30680830c7a 0x19041dc85690276 0xe641fa83c100d6 0x1a9c29285d30b2e)) (q (w 0x17a42d786c90bd6 0x1a631c84ff0a92 0x18f41f987c51085 0x3ec17f83b080d7) (w 0x20c17385788107 0xe341c580c3017e 0x1ac06f849d06a6 0x19b426a84a3081e))) (q (q (w 0x1a9c364806904da 0x14942f585e90ba6 0x186402386390732 0x1b4c02a83f500b6) (w 0x77a023c03b0c7e 0x145c24b83b1007a 0x124c1f485a101f2 0x2d405f82670412)) (q (w 0x210c42081570022 0x1bac36485490132 0x17ac2f484ff0d4e 0x1864008c35907ea) (w 0x1a0424940698862 0xd6435386eb1082 0xe6403483e50bd6 0xeb2034c63d0c7e)))) (q (q (q (w 0x19b436484a312de 0x117c31580fd0bd2 0x9fc13d8155098e 0x18fc1cc806904da) (w 0x42034c63d06b2 0x10c430c83591006 0x4413685008023 0x18f40348641094a)) (q (w 0x15402383990da6 0x4601d863f00b6 0xc1c42c81910ed5 0x88c315800901fa) (w 0xf043d482090442 0xfb41cc805707da 0x1b4c31f80470022 0x4602d80550076))) (q (q (w 0xee11e82490935 0x2352023c6830c69 0x232202ac2670f3a 0x40a02bc153097a) (w 0x181a02dc2a30d82 0x2e43094069827e 0x181c034806b8736 0x75404cc011012f)) (q (w 0x2be13e8846813b 0x35e0a0813f0be5 0x2c206dc97111f1 0x2c608d812106fe) (w 0x195206ec36b100d 0x18d206fc8410d52 0x3f42fc40e181fa 0x3e6099812f00ce))))) (q (q (q (q (w 0x18cc328800d0c29 0x40e0a88204801b 0x2362083c84f1191 0x9041164119896a) (w 0xce419e80dc8243 0x153c39b86730ba6 0x1cc206ec4110a4a 0x5d447c4127818e)) (q (w 0x112c3b141298ede 0x59c0c584088257 0x59e18c85128283 0x252017c18f005d) (w 0xad44a440958496 0x40608085ce82d3 0x113a0b9c27d0ab1 0x53c4d041758a06))) (q (q (w 0x5ee282899e82f3 0x168a0bfc5030b79 0xb0401941938402 0x6561dd85f48067) (w 0x17e20cbc1cb02a9 0x2e43a541999352 0x6a60af86c2834f 0x84a0d8c21f0011)) (q (w 0xd0405940018002 0x6ce0a889748167 0xfe20dac8df03cd 0xe6431941bb870e) (w 0x70e04d8900837f 0x253a0e4c15f11ed 0x14c0a341d780de 0x265a043c08b010e)))) (q (q (q (w 0xaec32641db866e 0x69432641dd854a 0x1a6c30641a583ba 0x514071413b8276) (w 0x51408d41dd8152 0x39437980e283bf 0xae015808483e3 0x2462091c23f0245)) (q (w 0xd6443e41f580de 0x7260fe81c88407 0x8160fe815f03cd 0x1dda106c27b04cd) (w 0x90443440a5814a 0x8a60a584188427 0x143a117c0a11219 0x5c43c042338036))) (q (q (w 0x8e60b5895682e3 0x7ac0f681891141 0x40e3bd81028483 0x92e1b8837d093d) (w 0x121212bc1ab10cd 0x3f41d642599156 0x9de32a858d04b7 0x4e630681390c0d)) (q (w 0xc64295831f0b29 0x15942c8810a84f3 0x7aa14bc29706a6 0x1a9409742a783fe) (w 0xace16488288557 0x228216bc50b0c75 0x1f3c42242e1843a 0xa9417082a285d3)))))) (q (q (q (q (q (w 0xc360b183c285c3 0xba63e7894d05d1 0x22080c10102a9 0x62440b43118356) (w 0xc7e2138480862b 0x13d2192c01b1245 0x4f42fd432788f2 0xcfe35483908673)) (q (w 0x7a21a1c01d02ed 0x154a1a2c1e7011a 0x111a1a3c12f0caa 0x1382026c1ad009a) (w 0x6ca1a6c27d11ea 0x23d44ac434f8312 0x1c065435584fa 0x119443a435b8006))) (q (q (w 0xd9e260878486bb 0xda63cd81cf0e81 0x14241cc866707b5 0x21608a808486db) (w 0x19d208ac33303d5 0x91c120437d82d6 0xe9603785828703 0x262c1d4c0790011)) (q (w 0xf0e1f38636877b 0x1ce21e9c16d0819 0x256436943d986b2 0x7e409443db85ae) (w 0x120421384d902aa 0x4a626184850f36 0x55414481f90021 0x1ee43e082f10312)))) (q (q (q (w 0x1152178c4f70986 0x9be303826f04e6 0x231416b86f50251 0x1b4c35084f70982) (w 0x9ce47184f68253 0x1e6c18f83f102b1 0x13dc26188c504e6 0x17242c886ce82b3)) (q (w 0xa840768209091e 0xf9c0aa81c503e6 0x1e6c2408637084e 0x128c462863d090a) (w 0x13ec1d984f70986 0xb5c09481590c72 0xb5c37a86d30d42 0x1b4c35084f70982))) (q (q (w 0x94c13785b08253 0x186400886390c56 0x7140fc82790fe6 0xb3c0aa830b0372) (w 0x12044478637084e 0x187417884850f36 0x128c26184c10252 0x231427b84fb0c7a)) (q (w 0x1a8427386d3099a 0x2132094c2d70a16 0x3040ae835f05fe 0x1bac1fd810b075e) (w 0x15942b085a70b22 0x83c38383e70ac6 0x18e41f7803b0c7a 0xaa427386d3099a))))) (q (q (q (q (w 0x183407982310c6e 0x1272060c6a1057e 0x11141f88191052e 0x20b407980c10882) (w 0x1c04270860d0766 0x92412182bf047a 0xd74207842702aa 0x1b4c3cd8481111e)) (q (w 0x4a415482d70d42 0x1c0432984e08183 0x2122079c2490486 0x1a84369842711c6) (w 0x238c369415985ae 0x79a0aec2d70d42 0xa240088863011a 0x57427a865309c2))) (q (q (w 0x71c0a780f3049e 0xb5c4d281cd0906 0x23635081290da6 0x138414188f10c0d) (w 0x1b4c19b84f50ca6 0x1a8409482c10c1a 0xb5c471808d0c3a 0x552046c6d30d42)) (q (w 0x1b4c079808d02b2 0xb7a046c1290d42 0x25c43ce876f03c6 0x1384060882d0c3a) (w 0x90c11e87010c56 0x109c0aa82b70492 0x1e6c240888f06ba 0xb5c094808d090a)))) (q (q (q (w 0x20ba046c6a10da6 0xbb43a140c1884e 0x3541ee82fd05fe 0x14a42cb83af075a) (w 0x14c429680130d92 0x1cb4155856f0a5e 0x1c72009c39b016e 0x18e400980ed01fa)) (q (w 0x1a8404682d708ae 0x1a435084f90766 0xa14303823b04da 0x90c369827d0c3a) (w 0x14dc0d340139116 0x50c1ac810b0b26 0xafc315863d0c1a 0xb3c27c87ef10ba))) (q (q (w 0x10941f7860700c6 0x138426f83db0fca 0x118c369888b0026 0x1a8404682d708ae) (w 0x95433e838e8027 0x1274205820905a2 0xb3c42e836f07de 0x1c9c30e86e50176)) (q (w 0x9b40c481830502 0x115c2318935096a 0x11940098155084e 0x1b4c16b808d0d42) (w 0x1a5420c40b78736 0x1c9c30683b306f6 0x2e43d1865507ba 0x1bd4034814b0982))))))) (q (q (q (q (q (q (w 0x139c369833706ee 0x1194009815508c6 0x34c04686a105ae 0x15fc2cb85890a6e) (w 0xe6c05b863d1086 0x123420483c28177 0x30424384a30302 0x210c2c0819b0176)) (q (w 0x4c0aa84270c72 0xfcc1cd86d308ca 0x1a8404682d708ae 0x2ee05b863d06b2) (w 0x18642d988530e09 0x210403080670b0a 0x1a42fd80b90cb2 0x101c31b837707ce))) (q (q (w 0x18f41f980bb05a2 0x1124069839b016e 0x55421384570c72 0x23435084650026) (w 0x1bf205bc6d305ae 0x2dc30340bb8fca 0x118c00981550176 0x1a8404682d708ca)) (q (w 0xd641d840138da6 0x138412184f8811b 0x1e8427040b78986 0x16341d840c18986) (w 0x3ce482815481ab 0x4a60fc888110c5 0x18f20a1c59f0c79 0xa1c40741599122)))) (q (q (q (w 0x69e21387cc82bb 0x18c20f1c4d909ed 0x1aa41c641f3841e 0x95626c88f884a7) (w 0x1b443bc87ff07e5 0x354341426f884e 0xda40aa40d581fa 0xd9c13784c30dea)) (q (w 0x69c400426f8f0a 0x120427284dd08ca 0x69c213883a834f 0x9e63c981a684e7) (w 0xa9411581670089 0x17b428f86850c56 0x18642fd863900ce 0x69c21280130012))) (q (q (w 0x1bb40fc820103de 0x7141ae88c507e2 0x116139848504f2 0x21cc462825509ed) (w 0x186a0b3c4850eb6 0x3fe49b862d01fe 0x1304167831905bd 0x3fc03084f709f6)) (q (w 0x109400985ed0a3e 0x1140b3861903de 0xfc437681f9034e 0x9e40e2835d118a) (w 0x59c4578273090a 0x7e40e281a7008a 0x9e41ae88c5090a 0x16ac07c404584e6))))) (q (q (q (q (w 0x148430c801101ae 0x80400987f30cbe 0x231424281c503f2 0x35e139827906ba) (w 0x3e61ae81e30f39 0xa9427d87bb0bf9 0x1406b80f9045a 0xd740e288c5008a)) (q (w 0x1094139848504f2 0x17f44614045834e 0x18433140d7800a 0xb1c0f585ab0272) (w 0x92c06b81770026 0x115c23d888507de 0x10943f788e10f76 0x17440a981a7084e))) (q (q (w 0x138413e82430476 0x17e206bc0450986 0x19c07e8009010e 0x198c35180a700c2) (w 0xdc430c8139020a 0x9642d580cd0f76 0x4c0bb802f016e 0x91411d85d1084e)) (q (w 0x11426184e104fa 0x109423182cf08f6 0xbe06b8457034e 0x1a8c00a80fd0331) (w 0x18640a3813900be 0x2dc1a285ab0f76 0x17440d384250026 0x6dc26184e104fa)))) (q (q (q (w 0xc022815301ae 0x118c22b847b005e 0x560d380450182 0x52017c0130cc5) (w 0x4c3ca401584de 0xd2c19b889b008b 0x4c292405f802a 0xecc471832680cf)) (q (w 0x227a00ac01500be 0x22a4270405f83f2 0x29e0af87e0810f 0x68c0aa40b78502) (w 0x35e16983f88183 0xc3c18085430339 0x96c1d881bd007a 0x148c2c88299052a))) (q (q (w 0x3f424985cb0b92 0x3e6009876a807b 0x197a07fc0130bd1 0x4c2e041478026) (w 0x66609e866282cf 0xe420cec1a30799 0x177c27741a78b0e 0x78e00987f4837b)) (q (w 0x17a2100c587028d 0x8f424e422b9112 0xd2c242423d8492 0x1cc013808a848b) (w 0x92e1dc83de8493 0x4bc12ac521028d 0x96e009873684b3 0x6f622585030379)))))) (q (q (q (q (w 0x12842f880a306c5 0x9be10e803b0546 0x9ce0e881cf0f61 0x79a13cc07b1279) (w 0x1afa14ac1e90686 0xd041f042978fca 0xb060b7898a8557 0xb1e202832b090d)) (q (w 0x33c10e88b10939 0xa840d683ee85af 0xbc600984fe85db 0xc061ca83970ae5) (w 0x17aa185c0130cd1 0x1d0c1c5430f8026 0xc7e1f387f48633 0x552193c01f0db5))) (q (q (w 0x1bc103432b84fe 0x18721a1c8f703da 0x4c4b5435d818a 0xd9e2d780fe86bf) (w 0x1a0a1b7c7230029 0x6bc22343778cc2 0x62c346437b860e 0x60433a438b8966)) (q (w 0x119a1cac1ad03d2 0xbdc38740a18142 0x212071c0e301ca 0x10f419a40858222) (w 0x31419f882a81cb 0xb2c17a82f285ef 0x85411085510856 0x8144a881e685e7)))) (q (q (w 0xacc27d4205842a 0x174235814b0162 0x15441bc83a30592 0x62c0fe84e509be) (w 0xa6c14f819f0b36 0x19d44c3832502b6 0x98410a821f0442 0x9740d880c91242)) (w 0x163 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,76171477058537498595442720),(8,1425561),(9,129),(10,139104932995288),(15,127008760782983),(21,62871558931738411075223692),(23,2147663886),(25,1139543208688459933),(28,3911052058430999224326),(29,133605830926517),(30,34760528465062062616625198),(34,6174670880),(35,10552672619530864033806),(38,8670987631525918793884),(40,71031845175179849388621963),(42,828762948696744074),(43,9335147007963584495797),(45,846779546229506194),(47,1085470876840091821),(49,1121530462466408600),(50,1277985),(51,413),(52,1245217),(53,8590196761),(54,1697181528371671154694),(65,190222692925451),(66,66800826086393288456257672),(67,9187577545776241746090),(70,190223229730842),(71,1040455770549117094),(74,134700644655253),(75,1245312),(76,1425536),(78,1048623),(80,98416760938639),(82,116010826260627),(83,828762948562706601),(87,1139547609419407541),(88,75262532177551383342538890),(89,1134986278518628433),(91,1121496924341788841),(93,1121528812057993369),(94,1139543211641249949),(96,1058444880224018600),(102,12215058583),(103,1099011912359174291),(106,369335855334293518),(107,1612345848116297801),(109,8929075414271926919334),(110,316950131222090942203143323680),(111,517962339618914326),(112,138550948364315),(113,66800678634040638034854036),(114,8744815151213257777294),(119,139100838273117),(121,8892389088408227872910),(122,224854087524358),(124,32438948806682),(127,416),(128,842272097640358027),(129,8929264587446643253417),(130,12483526811),(131,9335151511563211866289),(133,190221015015453),(134,8276139231400080858977336694308914),(138,109413219557542),(140,76473745663680668939780263),(144,1103514962096447634),(145,66497856869826268782346380),(147,828762948898070675),(148,1085495065290580110),(149,4722929496602325114972),(156,10470228001),(157,102814740168737),(160,1040455771018895529),(161,134155586928754),(163,428),(166,222104838832168),(172,1139547610090733682),(173,98967926169768),(174,136901614207129),(179,30790016974870),(180,102816485187731),(184,127008761110663),(185,1121523862846480534),(186,1657393389933232205),(188,9298280541960329830545),(189,208915598835772),(191,563012083009585200),(201,1121528812594897041),(202,85771571404816),(203,130304208887976),(204,576474497675304974),(205,3416435),(206,1058442131310518414),(210,9334894775043940892811),(211,235850747658262),(212,8670811988390934077609),(217,8929061902373466005673),(218,8633913992795529773222),(221,13208337187768711716887),(222,563013732679901244),(223,136351924822074),(225,6936818041062511763590),(228,1085468127255666827),(233,1139547611231649980),(235,1058442681200550027),(236,9003105606937009897652),(237,111060204527687),(238,55616380669045303061651592),(239,56825306493165181198278796),(241,63779392733266),(248,455612715245090992391564951686),(249,8855274888140710928435),(250,1085463728873414795),(256,343),(257,1666395091227172914),(258,72844680538322124993282214),(261,11585118260682304167978),(262,824258249557745814),(265,139102986346675),(269,846779546430816403),(276,544755279439118144216088346768),(277,576524531696025650),(279,133605830647955),(281,70729023424472431063023751),(283,1819518574713471015),(284,8633913996643820191879),(286,133604757184693),(288,6899915548466227757198),(290,132506990280849),(292,62870636662092568835793031),(293,1585337445967921184),(297,157785824837654),(298,287),(299,69520134529876093897367686),(300,2147696662),(301,6174736416),(311,133605830910133),(313,1067482316853862573),(315,414376249654509590),(316,96768768680071),(328,93693927983656080322551830),(330,8486322025807343861928),(331,9335174031208602861721),(339,1085463728604979342),(341,12987084350772409008145),(343,73751411801025943633633433),(344,1103484724587069579),(345,14832705692),(352,127005338452103),(355,1117025212095135911),(363,9003105604188365086901),(365,936859786657513607),(367,8486439133692984148102),(368,8965964399368870363290),(372,8965964399368870273158),(374,8486524694388450672815),(375,9150666051479267508390),(376,432),(377,5111783786803820587637561634480296),(379,369333656042602510),(384,27381145676),(389,5906235424),(390,1121523314097250473),(391,420),(392,842269349062525062),(394,76473745663680668939722921),(395,1121523864255791257),(396,103366404546320926114922502),(399,4722888963655520280658),(400,1135037413930442924),(402,824254950485975175),(403,8523413676186657964167),(405,833266548458487961),(412,9663946777),(413,833266547921584281),(417,72542006312016154497171595),(418,8597218666330316988586),(419,1288131758478589974),(420,14228791441),(422,1121515066753458342),(423,8929061901823307538601),(424,131955691233424),(426,9187564043223428407462),(429,10201784459),(430,1490967),(431,58830449360938),(435,363),(436,1121528813870252205),(438,8120926288),(439,1139547611097555148),(443,70372703862798),(445,129207784300683),(446,8670811988390866698375),(448,9039746870964569555086),(453,1139543212648169641),(458,1058448728514699406),(466,842269349196734603),(468,96217066496134),(478,788223404419465359),(479,106394622792082212799119377),(480,1040432681274515591),(483,139101979648157),(484,623985859804967667872587481233),(485,6899906536868456636566),(487,1585329197147226129),(489,1040455772025577647),(492,70376462450714),(523,36271648864101102147436584),(526,132506655146185),(550,114852675792886373519163437),(552,37783396502006285545832488),(560,1058458625931321514),(566,9298280541963685331113),(567,9298240006267967209642),(571,8892109854235006476430),(598,1139544311153205436),(601,1139543212648169648),(613,9298276039463032750258),(638,1062978718233125037),(639,3539072),(646,213856219643910),(647,8633913992245169733770),(652,224851335921670),(654,3449143),(656,3514655),(657,3547451),(658,3383424),(659,73146875099735434166681735),(661,129206173704365),(665,70373911822362),(666,9187573042176412975271),(667,3547423),(670,3187015),(671,222656742391880),(672,846779546028261515),(674,70374918455322),(679,66526359715872),(680,9298280542513306992820),(691,4722911480553876947000),(692,8389328928),(693,1121530462130856089),(696,8389263392),(700,3763460089243790032902),(702,1103511113872875695),(705,842269349196734606),(707,3514711),(709,4722780862419378110490),(712,3514715),(716,792729753094332555),(717,824254950418817166),(718,3023201),(719,134156727894228),(722,3449191),(723,3481959),(726,7674638264414590042248),(727,3416427),(729,3481963),(730,157231907807249),(735,563012083009781840),(739,14020088508102268911676),(744,1139547609419391129),(746,102816283992218),(748,157233854021661),(749,133605831188693),(752,576493741612023834),(754,128656485195914),(756,3408000),(757,3440768),(758,3473536),(760,133605831123122),(766,10470252679),(767,6936818046012461826194),(768,229255959961650),(769,70374918676512),(773,563012083009732650),(776,131951865233501),(779,16912711773),(805,138554169442397),(810,157234122457110),(813,13872496542763753201752),(814,2892063),(815,3506304),(817,70370891841550),(818,576527279736946744),(820,70374650413088),(822,576527280542253112),(823,4722884455657577693222),(824,1040432681274704047),(825,544999334170386520),(826,1058448728514674830),(828,828762948495417479),(829,1094478076094898346),(833,157234122457102),(835,1094477525801844870),(836,9003105606937009922230),(837,139104596893867),(838,1139543212648366288),(839,1044962122311065775),(841,1139543212648317130),(842,103914385932346),(843,139100906021032),(845,102814874558598),(846,3416379),(851,3449175),(853,396355252263272470),(854,102266795638811),(855,100065961238662),(856,1040432131183337622),(857,136351656386614),(858,2892119),(859,3416445),(861,1121496924475826326),(862,213310893555784),(863,1139547611231617208),(865,1058448728581857446),(867,1094504467595583658),(869,544998783004655641),(870,1094503917571162290),(872,1139547611231748312),(874,1085494517078286505),(876,1040432130981437511),(877,1040432130981970062),(879,842269899086766219),(880,9150670557827942449320),(881,842274297670213779),(883,129206173802669),(884,1135039063399211180),(885,3449203),(887,102816753819802),(888,1094477526070509718),(890,16174973137),(891,109414243783225349371682914),(892,1139543212648267957),(893,13651108582383788974135),(894,1121528812863299737),(896,139104060407989),(897,103915594293390),(898,96218677321870),(900,1139544311555645621),(901,1094477525197996179),(902,13577366650333239574576),(905,1080963428250878096),(906,9150670557827942711496),(907,136351858401432),(909,9298280542513911234761),(911,9187577558973267247304),(912,1094477526070542490),(913,1139543212648243404),(914,27447713802),(915,136905573990569),(916,1121530462130831532),(919,1094498968359362743),(921,414371851607998486),(922,4169450597799847788561),(926,1099011915513651410),(928,1121528813870252208),(930,73448995856160252103032966),(931,8523206506205483950226),(932,134702725243050),(934,9187573055923462799573),(938,396355253806825498),(939,61057026490673648194666635),(942,70374650331158),(943,70372703862806),(945,576529479565672540),(948,70374650331191),(949,576493191252230170),(952,70372704010282),(953,157233854021658),(954,824256049930616982),(957,1040455771153162409),(959,1121529913046130869),(961,134702725243034),(963,1139547611231781084),(965,623997044361407791257462669479),(966,1121529911972389045),(968,76171477315286115515269330),(971,65288783476248604570755222),(976,139104060121269),(980,8966135534505979953305),(984,1058449279075877039),(985,1666466560019808338),(986,544980636566429710),(987,1121529912375025817),(989,139103053611165),(990,851283145454321821),(993,1139539913509134509),(997,8929066404872709161106),(999,846779546028187787),(1000,1094477526137757862),(1002,136901546647657),(1004,8929061901822569136274),(1006,136905572950073),(1007,132506923581645),(1010,136903761952921),(1014,1139544860908806325),(1019,1121529912375042229),(1022,1121523865061089449),(1028,139104597278893),(1029,1094478076094898330),(1030,1121529911972421813),(1032,53199119357155448965939336),(1037,76171514199765411257778348),(1039,80274080784518),(1042,13208386729564038815782),(1043,12619041175976855355464),(1045,157233854021646),(1046,121510599155912),(1048,157234122645536),(1049,851282596369686674),(1050,133604757094517),(1051,517967839123357718),(1054,1121523315305160857),(1056,188024206589974),(1057,188024206590022),(1061,1139544312226742453),(1066,1062978718233125003),(1067,1058448728716075162),(1069,102816485294234),(1070,133605831155925),(1071,792729753027223687),(1072,1058449279075868826),(1073,1085463729074946190),(1074,14564352146),(1075,8486322025257252274310),(1077,1044962122311000233),(1078,1094478076094660755),(1079,96768768655505),(1080,1040428282691272873),(1081,103366643761299),(1083,157232310493198),(1084,9150670557827942441133),(1085,98416425255046),(1087,1040432681274695830),(1089,1135039063399309484),(1091,1666395641519497271),(1099,9187577560622870315190),(1100,188022394601527),(1101,1179681),(1102,1085496717980590253),(1103,846779546095444141),(1104,842272098110234792),(1105,824256600088977543),(1106,1094503917571063974),(1107,1094503917638443174),(1108,102816753819818),(1109,8744810635517526139046),(1110,101716571013289),(1112,14832787602),(1113,6862977020473640075402),(1114,9335169526511208620205),(1116,1139539913509036205),(1117,842269349196808334),(1118,833266548525547670),(1119,1139543212648366256),(1120,138550679674934),(1122,1139547611231781052),(1123,8486321992267675230262),(1125,1058470170803527855),(1126,127005405601927),(1127,1040455770549117063),(1128,96768768532615),(1131,1121528814205984944),(1134,130303873360038),(1138,111613115228333),(1139,1139544860908757149),(1140,1117024664621359272),(1142,9187573052624927580329),(1145,1117024664621293736),(1147,96768768655499),(1148,8929061902373466046630),(1149,2031705),(1150,128104850071694),(1151,8634098642579275219111),(1152,6936818041062713122950),(1155,130305752514731),(1157,75264635363083714307678358),(1159,203417436708962),(1162,842273747646120104),(1164,1085463728873414798),(1165,1094477526137757831),(1170,15200693639618629533744),(1171,9298240006267967250602),(1172,1040432681274720431),(1173,842274846889312426),(1174,136901614297260),(1176,824254950418882710),(1177,846779546028318867),(1178,1139547611231748280),(1181,1099011913835569335),(1184,810745251451207825),(1185,98967926202513),(1186,6863017558368784269427),(1187,127008761045127),(1189,74962256293718159898493070),(1193,1585335795894714385),(1194,96768768688267),(1195,8633913992245169700999),(1196,1121530463808970936),(1197,132503232192687),(1199,132506923409578),(1200,133605830836370),(1202,579425760714622238660811366566),(1203,1612380482799722566),(1206,4722884455657577725994),(1208,103916131229862),(1212,16912154656),(1214,138555109081181),(1215,103916399558813),(1217,16913465376),(1221,96218677297287),(1222,8389599264),(1225,96768768655495),(1227,114362766442567),(1228,96218677321867)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076017,get4 s2076017 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076017 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c404cc0130131 0x276009809c8163 0x8120a5c8410c79 0x4406541b18356) (w 0x6c4001821f040b 0xbca0d8c2610162 0x1e436d81e50316 0x97410a82210aa2)) (q (w 0x2c40d581b104c2 0xc2a082048363 0x79610f80b104c2 0xa740d289990409) (w 0x2c400181e50536 0x6c410241a5843e 0x87c0588003034a 0x6960d684428163))) (q (q (w 0x8320d8c5db0b3d 0xee430141e58432 0x25641cf8288840b 0x54c0c984b70e9a) (w 0x1bbc0aa4215829e 0x12e44ac41838306 0xb9c238425d84fa 0x57c0da429d85c6)) (q (w 0x2c413442c982aa 0xb9e1ce86648163 0x202c39081c70305 0x60e110826704d6) (w 0x18e431b82030c79 0xcfe1cc865a85e7 0x9921bcc39907bd 0x109c24340b18162)))) (q (q (q (w 0x59413f82628747 0x14dc09a41658192 0x9ec09343ad8b12 0xaae28582aa824f) (w 0x692125c5050495 0x4fc03541a584e6 0x4ae281812a80d7 0xc8209fc5070acd)) (q (w 0x85646b8741042a 0xb3c27c83231189 0x12d421184210d2e 0xc8634b84f884e7) (w 0x552156c2ad0899 0x47c09c42138426 0xfc092411f826e 0xba201fc109020a))) (q (q (w 0x62c4384105857a 0x44146413990d6 0x1dd215ec6b104ce 0x6840f643238302) (w 0x1cc2c143af8a1e 0x4ec034889b0022 0x7443c3413b8baa 0x7ec42f41d383a6)) (q (w 0x121c21d83448763 0x6243e84345890a 0x25920d4c15f0352 0xf0e0a783ef11fe) (w 0x91c12180cf00b5 0x12f4473405b843a 0x90e1de81ec819f 0x5b4063887b035e))))) (q (q (q (q (w 0x221dec87f1252 0xf3613d81270cf2 0xe8a1edc0c50c3d 0x1dfc44b43a383fa) (w 0x103c4b343dd8972 0xd0e0d7834287bf 0x2042053c1fd014d 0x21021f0c073004e)) (q (w 0x1adc07f42018402 0x169c00985ec87d3 0xa9405082a087d7 0xfe625a87268143) (w 0xffe00285fd0f95 0x101643b882b0c11 0x101e32382030c89 0xbce2f586eb05e5))) (q (q (w 0xf2a1e0c2830781 0x122438d44139262 0x10661f6822e882b 0x1382211c3c50959) (w 0x14143b144278d12 0x18bc1f3862c8853 0x10de46386208867 0x4221ec3990cd1)) (q (w 0x1a1c42b4441852a 0x111600981988887 0x18a12ac2550269 0x153a031c4b5052e) (w 0x217c34342978732 0x56c1e68096889b 0x5ac4c581eb0b36 0x1d4009809d0c32)))) (q (q (q (w 0x9ec0ad40758012 0x824064816504c6 0x148c2da82990c0e 0x4c27f81910a6e) (w 0x1ec0f5862b0bf6 0x3f4004816b1316 0xdf204bc0990c56 0x25c004809900f6)) (q (w 0x13d4320416580ea 0x11241ec83b309d2 0x16cc00084350122 0x18dc4b685ed05fe) (w 0x18f41f9848b02e2 0xa3c0058013049e 0x24611a84a30c72 0x16c4b882cd0451))) (q (q (w 0x9041b1837106ea 0x246c02dc93b1146 0x64403d82090122 0x128c0b5898b033e) (w 0x246c110805a8123 0x5ac4c5819f00f6 0xfcc0b882f280b7 0x4c251809100b6)) (q (w 0x5c418f86368123 0x18e4009863d07e6 0x246c1c0805a82e3 0x5c202dc16b00f6) (w 0x16c31e83590122 0x1d404b81650132 0x18042f4405b8012 0x9ac0c6891480eb)))))) (q (q (q (q (q (w 0x1402d409184d2 0x161c1c640978006 0x5ae00285268133 0x5c62fd83cf0c75) (w 0x60a114c0030471 0x1cbc4b080a3013e 0xc1c42a40a38442 0xc03c82568307)) (q (w 0x8e60a88712846b 0x7e00f816f1295 0x93e204818d05dd 0x95e17c818f085d) (w 0x5aa09fc399027d 0x694237416b8192 0x89c419812284c7 0x89e10c89608247))) (q (q (w 0x19d2131c1ad04c5 0xc5a135c0210036 0x61c0da4299850a 0x4c2f042f3829e) (w 0x7a4198844685ff 0xc7e23e86e8862f 0x1c47b816d01a1 0x7344954371919a)) (q (w 0x5b40f389290542 0x5b410f8242839b 0x7360d681cd035a 0x55410fc27b06b5) (w 0x5b40f386b10a56 0x1b6c0248929115a 0xd6406a40498012 0x17ec363813d0c7a)))) (q (q (q (w 0x14ac0fb81cf05f6 0x3f41d640d580c2 0x12741ce82a18296 0x55413e82470c7e) (w 0x27c063860701aa 0x79c45680610092 0x734315816d0db6 0x12635880b51252)) (q (w 0x18ac1cd86cd0541 0x181c04f80b5039a 0x1240d78009018e 0x195206ac0610d62) (w 0x1b2c29b83b3023e 0xe740a580fd0b12 0x18fc39e863d0c0e 0x55413e824712e2))) (q (q (w 0x24c06a81eb0312 0x2404f809b018e 0x5b402481a3035e 0x1ac405a81cd0c56) (w 0x4f409940499252 0x24b4173863e81ab 0x22cc2058607081e 0xc011801b0192)) (q (w 0x1ac4494826d0092 0x1260e6816d0026 0x20da064c0130cc9 0x23e4146877b07ca) (w 0x8240e6816d042e 0x2e4069863d0092 0x1f641ad8164823f 0x34c0e6816d023e))))) (q (q (q (q (w 0x2e415040d3899a 0xa040aa88b300c2 0x5b4003821711f2 0x18fc0e680490c56) (w 0x13ac247411f81a6 0x66c08684730526 0x17a407a85bb0a46 0xf943b5852509fe)) (q (w 0x102c2068191081e 0x240058023064a 0x19c431d834303de 0x54c118827d06aa) (w 0x47c11687d902a2 0xfd400980d30c7e 0x824315843102da 0xe6c0e6863d0092))) (q (q (w 0xf941ac803c8017 0x23e44ad8283049e 0x18ac218816d042e 0x73431e80490412) (w 0x9ec1de403d8c32 0x5ac024803d045a 0x18640e6800b0c0e 0x8ec13f80c0807b)) (q (w 0x181c01e867103ce 0x1864024816d0016 0x233c0c687448017 0xf60b6867103ce) (w 0x56c0aa81cf0d8d 0xfb410c803d0316 0x2c024816d114e 0xcb4242400b8c32)))) (q (q (q (w 0x19c40b6824f07a6 0xf630c800b07e6 0x1dc2fd80b901a9 0xa0c30384ff0a6e) (w 0x19c40308013007a 0x5b40f088ab0c32 0xd3201ec6190016 0xb44009875d0726)) (q (w 0x5b400583f307a6 0x1aaa024c0b50c32 0x226c07e80c18732 0x18fc17780d383fe) (w 0x1c3ec80b50092 0xf40f5850f02b6 0xb440b6862b0206 0x186400583f307a6))) (q (q (w 0x24040a088d0807b 0xa6c14f89150122 0x1a3c0b6803d033e 0xf630c800b07e6) (w 0x228400489710385 0x31c38b40498356 0x23da048c1b70012 0x18fc127809101a6)) (q (w 0x1dec024862b016a 0xf435889290046 0x2c1f983d305a2 0xce2024c61902da) (w 0x184048c66300ee 0x9f4303815b03d6 0x2d40b680130506 0xf4494877b0d62))))))) (q (q (q (q (q (q (w 0x12430c800b07e6 0x31c0488606807b 0xea405a80610026 0x1b6c00583f3064e) (w 0x662024c619007a 0x17ec14186070172 0x5544ad81f7049e 0x12443f86b10476)) (q (w 0x1b6c0f3813900c2 0x5b400983f3007a 0x181a01ec00b0c32 0x1ac405a80c7088a) (w 0x1ec03c80090446 0xe3a024c619007a 0x8644ad40918db2 0x17ea05cc9290ce2))) (q (q (w 0x112c39a40498092 0x24d427186410726 0xd0444d843d0c7e 0x24a424a85fb0026) (w 0x81c0a0818b0312 0xf400586390c76 0x7ac0f786db038a 0x34e30c816d0092)) (q (w 0x864358821f0171 0x71406981fd02aa 0x5b402481eb0db6 0x1ed206ac619007a) (w 0x354287893b06a6 0x91c13d863f0c0e 0x2e40fe815504ba 0x1b6c0f581c501a6)))) (q (q (q (w 0x2c30c816d0092 0x16a024c5fb007a 0x1bc412086ef0136 0x26e030850f0fa2) (w 0x1dc2069c1890675 0x32c06989290412 0x7ac0e281910026 0x6ac31580070006)) (q (w 0x1b6c0b6803d0136 0x2c30c804900c2 0x1ac419187448197 0x5b40f586db007a) (w 0x26c00180cb0c32 0x124030803d0016 0x242005c61902da 0xe7432f86650b0e))) (q (q (w 0x34c13e86070c7e 0x1ac449480b504da 0x7dc0fd81550432 0x2c01e86190026) (w 0xf40b6886e807b 0x952005c6190016 0xbcc243403d81fa 0x246452863c8093)) (q (w 0x26e1da83b70d79 0x262065c50907c5 0x1c2c31e409986a6 0x10bc0c680ea81a7) (w 0x3c42a240d584ae 0xf2a078c0130776 0x19407840f58b06 0x23f427240f18c1a))))) (q (q (q (q (w 0x441444103850e 0x73c234889f00c6 0x55434b832109ee 0x47e4a0889a821b) (w 0x226c0aa86df0899 0x1a1a08fc21d023e 0x1941d281f707c2 0x4dc08f80691136)) (q (w 0x4ce0088068823f 0x27c41a411f823e 0x2415481dd037a 0x5e436f82e90c76) (w 0xa1c0fd80290762 0x4ec31c864102aa 0x4ee08f889b00ca 0x12e403282b5055d))) (q (q (w 0x1a408f813b050a 0x1664004411f8266 0x2dc3d482230e8a 0x2c1f782830cf2) (w 0xfbc3bf894303aa 0x1a409981d50016 0x1494492413b9136 0x18e4320863b0896)) (q (w 0x12e426f840f0026 0x7bc0ff8943050a 0x4f609980691136 0x12e425b819302a9) (w 0xd4c1c9838c8283 0x5040a5c499084e 0x11b41f785eb0d4e 0x4d20a0c013042a)))) (q (q (q (w 0x79c03081570522 0x105a09ac19103d2 0x1da40be83f7053a 0xf5c1ea817f0b7e) (w 0x52c25182ad0256 0x4d4105860b07ca 0x1a7435b85bb0a3a 0x14942f585210b0e)) (q (w 0x18ec32f844b01fe 0x190431580c50282 0x133409e86390c3a 0x4cc44d813b023e) (w 0x1dc008411f8026 0x1e4425f873c8267 0x29e13f80a6826b 0xf72037c06f0ead))) (q (q (w 0x86431e413b87da 0x50610e863c827b 0x18f20a5c4b90c79 0x126c31e4165897a) (w 0x5e624e863c82d7 0x18f20bec3ed0c79 0x12241f9417f8d0e 0x64e00983e2831b)) (q (w 0x18f20ccc4b50c79 0x4c26841ab8976 0x7361b0863c8387 0x11d20eec48906c9) (w 0x4c238420b8026 0x85e00984f2842b 0x18f210cc01308e5 0x12dc31e421d8442)))))) (q (q (q (q (q (w 0x886112863c843f 0x18f2111c2230c79 0x12241f842258a6a 0x8ee378863c845b) (w 0x162a123c78d0c79 0x4c3b4424f8026 0x976009866c84af 0x18f2144c5f10c79)) (q (w 0x217431e428d8fee 0xa4e009866e8523 0x18f214ec4890f15 0x132c31e429f90da) (w 0xab633d863c8543 0x18f2157c7d10c79 0x203431e42e7926a 0xc8e384863c85df))) (q (q (w 0x18f2192c6bf0c79 0x23b431e432792c2 0xce60098602865b 0xefa19dc0130a65) (w 0x4c03543438026 0xd56344863c80d7 0x18f20ecc1d90c79 0x15c31e403b8076)) (q (w 0x37600980dc80af 0x36a1b0c73d0c79 0x46431e40db8912 0x6ce24481b28233) (w 0x18f21b2c0130ebd 0xba431e422f845e 0xb86170863c85d3 0xd3a18ac3150c79)))) (q (q (q (w 0x1b4431e434f8912 0x9be137863c86fb 0x18f21c0c8a70c79 0x8f431e42d785ae) (w 0xde60098378847b 0x18f2102c0130409 0x9cc31e41b18362 0x8ae009822a84e7)) (q (w 0x18f20e9c1d30c79 0x12241ff4105820a 0x33e067863c871f 0x18f21bbc01306ed) (w 0x6a431e439b87f2 0xe76211863c8353 0x18f2031c0630c79 0x106431e4227844e))) (q (q (w 0x4e0098074874b 0x48203ac4430c79 0x109c31e41218912 0x28e051863c875b) (w 0x18f205cc0b90c79 0x1edc31e43b59096 0x7960f2863c877b 0x18f2086c10d0c79)) (q (w 0x4d431e411f823e 0x4ee09d863c826b 0xa9614f83110549 0xc46033859702e1) (w 0x38a1dfc4111049 0x5e21bfc2cd06fe 0x5f40d843cb8412 0xf664bf886087a7))))) (q (q (q (q (w 0x1bda1eec17d04c5 0x1cc00f816f07ca 0x1ce1f583fa803f 0x11414b83bb0c29) (w 0xeee0d08954852f 0xf8e0a7819f0529 0xa9a1f6c3770c35 0xdf21f8c0110266)) (q (w 0x128c1e5437d8842 0xd5c1b581e28797 0x35e17580d686af 0x26c29e8359104d) (w 0x224029800885d7 0x552029c1ff0492 0x6b40c6424991fa 0xdae35a80ca831b))) (q (q (w 0x51a04ec09d0015 0x6344a341a7834e 0xfa42e3418d8582 0xfce40f889a87d3) (w 0xfde03883490669 0x16a1fcc0b5005d 0x9ec075405b813e 0x89a03fc94300fe)) (q (w 0x75c1b8815507de 0x1e42cd807f0776 0xeba03fc35b0022 0x97c120815501e6) (w 0x72401680eb04f6 0x2194001807f06a2 0x7741b183750596 0xd6c0088079013e)))) (q (q (q (w 0x43c028407f80b6 0x89c12683ef022e 0x10b40948155027a 0xd440a481c90172) (w 0xfbc19340518596 0x75c33880b984c2 0x1384028808111ee 0x219419a807f01b2)) (q (w 0x7741b1837306ea 0xd6c0088079013e 0x2e40f6405180b6 0x144183804f0db6) (w 0x16c1ad801100f2 0x69a028c09f03ba 0x14405a82d106a6 0x16e1cc865080a3))) (q (q (w 0x1fe1cc836b0719 0x94a05cc3510669 0x48c00683470732 0xa2427a889b0412) (w 0x10fc483810900ba 0x23444c5826b038a 0xc2404880110e3e 0x3341a980b50172)) (q (w 0x6c01180210006 0x22c4432805101a2 0xdcc16682cb03ba 0x1c52006c09f06c6) (w 0xcd421f8907075a 0x8c01080910036 0x1fe03f863e80bb 0x17419b847f09ba)))))))) (q (q (q (q (q (q (q (w 0x2d4468898b1136 0xd4c008826b0042 0x3443282cb019a 0x3440ee836306e6) (w 0x9ba02ec051013e 0x56c20580b987de 0x262c4ab81fd08fe 0xc2419a801111a2)) (q (w 0x6c01180210006 0x344066800d00ba 0xd8c16681dd00a2 0x841f8400d813e) (w 0xc05c895680bb 0x3ac0a280f08173 0x47403240d986aa 0xcdc03e808100fe))) (q (q (w 0xef406c843f066a 0x9ac08480111286 0xef4217840b0172 0x23441d8898b1286) (w 0xdcc006805d0022 0xd8c0ee82cb06ea 0x5c00d88651162 0x33400180210046)) (q (w 0x27c1a980b501a2 0xee4070400d80a2 0xb3a00bc04504b2 0xfdc18280430056) (w 0x254a00dc34900e2 0x8e1a0870d0b3a 0x552021c27307dd 0x6b419187c30272)))) (q (q (q (w 0x13f2028c17d07ba 0x7f40f5405d88b6 0x1f6148814280e3 0x2203fc69b0589) (w 0x27e14480818446 0x7141c0813b0491 0xb8205cc1ed03d6 0xd4c47e8249047a)) (q (w 0x161c16888990816 0x7ac0e2814704ae 0x31401e40cd83da 0xf6030809d0c3a) (w 0x190408f844b003d 0x18e415a805705d2 0x7ac33a863b1286 0x95444d806107e2))) (q (q (w 0x187406280f1025e 0x1ac3038011013a 0x3fc2d782f10a6e 0xef441e8154803f) (w 0x3341c983990c7e 0x4404e861d1176 0x1dc44d802e819b 0x7c07680cd00c2)) (q (w 0x4404e861d018a 0x7e315806b0c0e 0x106025804103bd 0x2e416c88e901a9) (w 0x10428780910702 0x7ec17f80ad0552 0x7b40f581911286 0x1a444d801107e2))))) (q (q (q (q (w 0x3c41b280fd026e 0xa3c04e861d018a 0x86a00fc01f007a 0xae4499403d856a) (w 0x1f7201ec03d02aa 0x8ac0b382010946 0x246199840a8097 0x24420f81bd0c75)) (q (w 0xd7c1d382548123 0x226c17b40b987d2 0x2e431d86d505a2 0x128c0bc8353018a) (w 0x1a540b181910122 0x5fc01e80d30552 0x1e4004869b054a 0xa3c030807700f6))) (q (q (w 0xf940ea800b0c3a 0x1c201ec17d0c72 0x1974125407182c6 0xed41cc87730c82) (w 0x106c23d889b0c7e 0xba407682dd0816 0x22840a082b50546 0x18740f681eb054e)) (q (w 0x2e03881d50016 0x1a6c15288bb0f79 0x1c4005816f0123 0x5bc00f400b807a) (w 0x6441b38434803f 0x24434a87050896 0x18ec00f869b054a 0xf94147803d0016)))) (q (q (q (w 0xb3a005c17d0c72 0xe540bb401f898a 0x216c0aa403d8cea 0x2460d683951176) (w 0xfca05cc1cd059d 0x24c00881eb11a2 0x63c0c580eb01d2 0x4dc0a7822509ca)) (q (w 0x22a049c069050e 0x7ec01480770692 0x22e00881371136 0x1a60348093073e) (w 0x50c0c5804305e5 0xe6c0cc82e7073e 0x2cc3274043850e 0x64c049c56904b6))) (q (q (w 0xc42059c0670b2e 0x62c272839300d2 0xc32066c1fd03f6 0xb22069c163022a) (w 0x5440af8265043a 0x5ec31440d5829e 0xa7c25182a91056 0x5fc004816b045e)) (q (w 0x13941c9817081b3 0x362070c0670b2e 0xbcc47b899300c2 0x1774070818711fa) (w 0x11b40a3852100ce 0x35403480d307de 0xc742d640d5819a 0x1dc1a482df0fca)))))) (q (q (q (q (q (w 0x139406cc3a1073e 0xa41d8807711fa 0x35400880d3050e 0x441438043019a) (w 0x36440d80b28053 0xb9c0c281610726 0x53c47e81eb09ca 0xa4196828700d2)) (q (w 0x1fc03a40438022 0x1fe0a781510f62 0x20ac34180b70c35 0x1a403f81470a42) (w 0x1e403d80610052 0xb0a03fc0110086 0x10ec27b84f50f76 0xe840f386c302b2))) (q (q (w 0xe6c0cc8119073e 0x10c19783a300fe 0xcb4143814f02a2 0x2ca021c0110052) (w 0x62c18a84e50726 0xcb402181fd03f6 0xa1c03480110052 0x10e03586068053)) (q (w 0x1a64c180298052 0x1ae0aa83310729 0x1fe13788cb034a 0x3dc007c00f0af1) (w 0x9640d38397006a 0x2de1ac8201005e 0xfbc17a882d08c1 0xb9c192868b00c6)))) (q (q (q (w 0x18e0cc81d30362 0x33609a816506c1 0x68c02e833110c5 0x1ff40c380b080bb) (w 0x3b404840d38502 0x246415877300c2 0xe4206ac65d06f1 0xce206cc29304a2)) (q (w 0xd2401540e18766 0xae03b814500b2 0x3ae12e83cb02cd 0x76012801d0669) (w 0xfba012c1510785 0x55c41240f3868a 0x9f405288648213 0x2092052c28d048e))) (q (q (w 0x1bc103410f87d6 0x13d2037c1af0a56 0x7cc31141158876 0x46645e8268822f) (w 0x18aa08ec94303d5 0xf840aa412381fa 0x226c00489430762 0x4d6008813700ca)) (q (w 0x7ac0f6818902b5 0xf5c0e082168273 0x14fc10a8219029a 0x50e255817508a2) (w 0xcf41b684e90429 0x9d413881c30286 0x32435b85bb0ba6 0x3261cc80ff00ce))))) (q (q (q (q (w 0x50e0c0818b0815 0x138207bc0f704b1 0x21a0a6c6ef0f06 0x23f2043c1ad0afa) (w 0x12cc45f86e1065e 0x264075415988ae 0xecc0e94099828e 0xd641dc827681d7)) (q (w 0x7e40fb80b282b7 0x1ae03588ca82c3 0x161c42182e305d5 0x59e0a3825b0616) (w 0x26c0b5c0830a19 0xd4172800e82e3 0x20ac3b981a701ee 0xfd404e86b3018a))) (q (q (w 0x3e1ac81470a42 0x3e00783f502cd 0x81c11f8041068d 0x148412181a112b2) (w 0x4841a7894501b6 0x51c05a80c710f6 0x21fc49486710162 0x44141816d0782)) (q (w 0x55201ac00f0086 0x2da020c14d1176 0xe409840db87ea 0x1644290833b011a) (w 0xf642024039828e 0xe4076812d0d5a 0x2fc0a385210862 0xeaa046c0c50186)))) (q (q (q (w 0xc0404d812185fa 0x188404185190a1a 0x2fc0618397011a 0x20f406d8385018a) (w 0x3c02180110726 0x59c01a81470b22 0xa143cb400f87ea 0x226404e861c806b)) (q (w 0x51c2c3863f0732 0x63434d408d86b2 0x83c41e862b0082 0x31444c804b0726) (w 0x194046809d0c3a 0x4403b81470b0e 0x3c1ac889b0086 0xf540908300801f))) (q (q (w 0x10c1958944811b 0x14c4353884081b7 0x37a048c0c50122 0xcc42954121818a) (w 0x4b60d181e703da 0x4c645c8927062d 0x3920a6c8e50dcd 0xfc41228919058e)) (q (w 0x4403b81ff0696 0x57c06d40e58086 0x29c0aa40db82aa 0x7a0afc043079a) (w 0xa1414c84e1084a 0x10c05d87e502aa 0x2ee37c8154803f 0x8b444e837b02bd))))))) (q (q (q (q (q (q (w 0x57e0218011001e 0x39c05a87330c55 0xecc15987a1015a 0x1c5405d815505f2) (w 0x1c8c1b7838b0d1a 0x115c34982fb0652 0x3c116889d0fbe 0x56a05dc0430022)) (q (w 0x5d6359805b018a 0x3f409088c1049d 0x57c315835902ea 0x31402540bb8176) (w 0x5d61ac8629041e 0x56e0ba835d02b5 0x22743ef801f0175 0x10c008800f045a))) (q (q (w 0x2ee0628364803f 0x39c1c980910c39 0xe3c1358019015a 0x22a4198803d0cea) (w 0x7c0d688cb00d6 0x10c008889d02be 0x6ca00fc00f045a 0x4c2048c04304fe)) (q (w 0x1ac06d41318346 0x36e1bd8043079a 0xe20afc0bb0d65 0x3f406f80bf0186) (w 0x36c218862b02be 0x3c116801f0262 0xaaa01cc0430022 0x3ec286806d0136)))) (q (q (q (w 0x3dc01782e505aa 0x161c1c8820104b2 0x19c0a380c50b2e 0x754318862d0c36) (w 0x1b61ac80430022 0xddc27280610491 0x17440218155050e 0x7c09880db02b6)) (q (w 0x10c008800f045a 0xe4c090861c81bf 0x4c406d806d01be 0x44007822d003e) (w 0x21201cc0390086 0xf43f6804d004e 0x216c3a482b7040e 0xc5c198832902a2))) (q (q (w 0x6b4465806b04c6 0x7c09880db0072 0x3c11680430022 0x13941ef834c803f) (w 0x15aa013c0430506 0x10c1c983830f66 0xcec39283008073 0x25e201ec167016e)) (q (w 0x80405a820d0426 0x24447d825b0766 0xce2026c0430022 0xe41f384330c96) (w 0x66c1c98027015e 0x9e18785a501fe 0xe620788250c95 0x4640b9821302ae))))) (q (q (q (q (w 0x96c05a83b3041a 0x55402680270402 0x24431b830f0b4a 0x3c00f80430022) (w 0xf42c88082804f 0x190c31680fd028e 0x7c007803d86b2 0x43c4c68648809b)) (q (w 0xcbc0238487081e 0x72c0ab886300c2 0x7e445a887911ba 0x51c29080430022) (w 0x152023c01f001e 0x10c31782030412 0xce4019864a80ab 0x1f5424640338c1e))) (q (q (w 0x42c01983e7104a 0x51c2c8835900aa 0xc3c2d280ff0336 0x10c141894502ae) (w 0xeec00f804702a6 0x10c008802703f2 0xcbc2424033809a 0x67c02f81e903a2)) (q (w 0xac4004404783f2 0xe6431f86fd0ad6 0x10c20980c70726 0x25c20980b50402) (w 0x4402380430022 0x8ca019c0330086 0x7f402440478042 0x6d423f82de8093)))) (q (q (q (w 0x540bb84e5082a 0xe4c47d86fd02ba 0x1e4433804f003e 0xc0218011001e) (w 0x76c421404d8066 0x219c027804d0616 0x10c008800300f2 0x3c0a385870066)) (q (w 0x2ac1fc80e68007 0xb40308009050a 0x10c008886702aa 0xb600f81b7001e) (w 0x3a407380ad0291 0x5540238019050a 0x10540ff802d12ae 0x23ec37e8015052a))) (q (q (w 0xcc02180110726 0x7c00181b7001e 0xf9c37d83ec802b 0x18400f862b0c72) (w 0xf6c07f819b10ce 0x51c2c388430712 0x3c01980150402 0x4400f8003036e)) (q (w 0xe424040198086 0x74184831b0e02 0x644ab815502ae 0xf6c1d983370092) (w 0x54100825b0616 0x4418785a50006 0xcc00f800f0086 0xebc08483da8007)))))) (q (q (q (q (q (w 0x13ec197864b002e 0x103c19b80450766 0x72c0e38483090a 0x16940a781f90882) (w 0x10c008830f0006 0xe019801f001e 0xbc07680610081 0x560a38521025e)) (q (w 0x2da00bc1f907c5 0x8c4000401987b6 0x18840aa82030106 0xe1406280bf0186) (w 0x4431f86fd002a 0x51c2c8828f0086 0xe641c980ff0336 0x2fc0b886208003))) (q (q (w 0xe242c885871132 0x96c42182d305aa 0x64000801d8402 0xcc0218011002e) (w 0x3c0a385870006 0x30c0b54001803e 0xd92001c09b017e 0x1cc1fe8433070e)) (q (w 0x13944a2840f02ae 0x10c1c988fb0506 0x7c01e830f0b4a 0xb60138153001e) (w 0xd641f384a303c5 0xecc4be86491012 0x19cc11b83be805f 0x35c29f863b027e)))) (q (q (q (w 0x169431c83e706ae 0x96c1858313061e 0x128c10480128067 0xe6141890b0d76) (w 0x96c05a8033005e 0x9c0dc802d0402 0x40218011007a 0x52013c00f003e)) (q (w 0xe4c1cc863f01a6 0x4420980b50402 0x8242ff402d8086 0xa7425182bb0026) (w 0xa0c058856b0dc6 0x10c1c983990c7e 0xe431f401382a6 0x80405a81670066))) (q (q (w 0x9c01681b90026 0x3c00080430022 0x45c2034013803e 0xd92013c0ff0336) (w 0xd6403683390006 0x4c0a385910c72 0xe007801f0002 0xc1cb833d0615)) (q (w 0x7c0078001004e 0x18408140018026 0x10c062882b002a 0x52001c1470a42) (w 0x1374393840f0376 0x561c9830f0b4a 0x10dc00a84a3121d 0x10c008863f0006))))) (q (q (q (q (w 0xe641c980ff0336 0x4c00f80190002 0x161c00c801d001e 0x4c00f800f028e) (w 0x36c44e81308003 0x3c11680430022 0x14c00381b68027 0x10c48c834b08ee)) (q (w 0xe642b5863e800f 0x18ea00ac0430726 0x9b409f80f5000e 0x2d435d82670c7e) (w 0x166c25180150402 0xf9c09981e30412 0x19444d83590406 0x66c00986390c6e))) (q (q (w 0x3c021801101fe 0x2262009c001026e 0x5630e863f0732 0x6602180350e51) (w 0x210c1a48303132d 0x761c9839f0fca 0x12c25180b50031 0x661ac820f110e)) (q (w 0x64315808700d5 0x6741ac8015003a 0x44032889b00ee 0x187409b822d0086) (w 0x51c2c380010026 0x5600780ff0336 0x226404185190119 0x80c10880d905aa)))) (q (q (q (w 0x4c30e863706b2 0x161c00080150c72 0x3fc0cd81470b22 0x8c2fb4001801e) (w 0x9ec09e8264801f 0x4e000804302da 0x10c142814b12b1 0xcbc09440158002)) (q (w 0x10a00cc3690836 0x204150401d814e 0x7e41f782290776 0x740aa805d116a) (w 0x81406e401d8002 0x31c15e401f8732 0xebc03c80090446 0x40aa812d0452))) (q (q (w 0x10c008816d0026 0x48c060863e8047 0xb4418f8334804f 0x25540bc8165004e) (w 0x60c03c8307035e 0x2405a800d07de 0x79409e82270cf2 0x40a9827b024e)) (q (w 0x372013c0430022 0x18cc0df863b0ad2 0x2ca016c0010c5a 0x7dc0e784fb00b6) (w 0x18ea017c0430022 0xb431b863f003e 0x10c0088027003a 0x121200ec001013a))))))))) (q (q (q (q (q (q (w 0xac2fc401f83f2 0x7c31d842b12a6 0x128c10f84290892 0xcdc1c984e109ca) (w 0x165c1dc85710ad2 0x4403180670c6a 0xa40aa80430506 0x58200fc001014a)) (q (w 0xdc1dd85190602 0x82411180f90012 0x2d405f80c30d76 0xedc0e9837706ca) (w 0x10c00883390766 0x2940148155012e 0x27400e801f01fa 0x33a00ec00101e2))) (q (q (w 0x81419c86290766 0x43158365018a 0xc419e8318803f 0xe04287862305a2) (w 0x9240b180710816 0x7a2013c00102aa 0x2f427d802f032e 0x32c013814f0e06)) (q (w 0x1acc31386290766 0x81419c85970b0e 0xcec03080c50186 0xddc1b28067028e) (w 0x10c008862b01fa 0x2e4004401f803e 0xdec3ef8947083a 0x9e000817d019a)))) (q (q (q (w 0xafc0b283d300ad 0x20c2015c001019e 0x187431f83b901aa 0xccc36a402d8c82) (w 0x62c047402f80e2 0x4c40aa816310d6 0x7a018c00102fa 0x33a00fc0f1003a)) (q (w 0x1bd2019c00101c2 0x9402481d90356 0x22d40aa81fd02b2 0x37431340258002) (w 0x57c31d80bb0c3e 0xb42738033004a 0x407880430022 0x7e00e862b003e))) (q (q (w 0xa400a801902a9 0x6c28740158002 0x6d411c81450266 0x1f426f84010806) (w 0x52c142813b073e 0x400a8153077a 0x18a200cc0430022 0x6e102833901d6)) (q (w 0xf1c3dd87e506f9 0x96000804303a6 0x55400080bb0035 0x18ac01480190037) (w 0x4078801d003e 0x48c3aa861c805b 0x12140f0833505a2 0x257c18184590dea))))) (q (q (q (q (w 0x1f426f83ef0856 0xe4c1d0839f0fca 0x441de814b050a 0x6c00080290086) (w 0x7c014862b005a 0x220a00dc001003a 0x8f40bc803f02ca 0x6bc0fa81d700de)) (q (w 0x341f78183060e 0x4f411380ad079a 0x10c0a9812703ca 0x27c1a4400d8002) (w 0xeec00ec08907de 0x5544a18059033a 0x25c2cd8023001a 0x403281370022))) (q (q (w 0x36021889b0266 0xf2200fc027000d 0xdec00483a5039a 0x5f406689470076) (w 0x10c05680110002 0x133c04c40238056 0x18ec1dc812b0192 0x18e406280010732)) (q (w 0x7c01586410046 0x4cc03281370022 0x187431f80431136 0xd2200fc01b001a) (w 0x49404486af06fe 0xa2c02c87030236 0x1d1c0b181550152 0x250c46681e903d6)))) (q (q (q (w 0x19409b8011003e 0x34021889b0266 0x394003401f8036 0x219a003c0430022) (w 0xd2421c82db0876 0xe741da87bb0362 0x406782bf02ca 0x18ec20880c88047)) (q (w 0x9e31b861d0c7e 0x415f802300ad 0xf1408a81d88047 0x68c0aa808b0356) (w 0x250c0f4800100ca 0x10c44d81330022 0x174c19f863a8057 0xfbc0ec80670946))) (q (q (w 0x9c32080230056 0x3400f8637000e 0x19409b80110c7e 0x10c44d81330002) (w 0x9408f40078036 0x5400c803102aa 0x6c02180650022 0x3600080070052)) (q (w 0xd2421581ff01e5 0xe841cf807d09be 0x2941de814b050a 0x5600080290086) (w 0x6741dd801d02ed 0x5540f583e100b2 0xa400680151286 0x19444d8133000e)))))) (q (q (q (q (q (w 0x10c008801b026e 0x31c1d440078002 0x25c157823b0272 0x4021816d0026) (w 0x59416b8320801b 0x7a2009c001056e 0x67c0fc82bb0142 0x56017801302aa)) (q (w 0xe6429b85d90c29 0x6612d82f10d66 0x194006801b8c2e 0x10c0088007002a) (w 0x544009801a802b 0x10c0088007001a 0x2540a481f08027 0xb840688583020e))) (q (q (w 0xb0443980a103d2 0xa2c0aa819f0576 0x4003800d00a2 0x47200ec0430022) (w 0x7e02180110266 0x18441e883cf0329 0x19c14b80190b2e 0x10c0088007001a)) (q (w 0x58c00f8065002a 0x19400980430022 0x6400e801a8033 0x3403280150026) (w 0x360218011000e 0x34003800b04dd 0x2e02180110002 0x2c0aa82b900bd)))) (q (q (q (w 0x10c0088007005e 0x179419a400b801a 0x5bc20588f3085e 0x1f3c17482dd00f6) (w 0x40288151056a 0xae416082e88027 0x40aa8015833e 0x50c13c40198026)) (q (w 0x4144c1401b85ba 0x58c00f889b0036 0x3400580130032 0x1c02180110002) (w 0xa40cc810c8017 0x21941de400d8002 0x402182ef02d2 0x10c00a80108027))) (q (q (w 0x1c078801302aa 0x2e000800b0052 0x28c156814d07dd 0xfba009c19f0002) (w 0x5600080a30352 0x9bc0a082b505d9 0x24c2a740198002 0x44c08880e28037)) (q (w 0xae402183c709f6 0x2412180210036 0xb8431f828b0732 0xae44998135002e) (w 0xa540e781f70202 0x640aa819f0026 0x44003800b01e2 0x187200dc0010086))))) (q (q (q (w 0x24cc08081350006 0xa5429583030fca 0x67c15c83ef0026 0x2c078801902aa) (w 0x6c00380430022 0x18a400786228007 0x51c29087730c42 0x6c006800300fe)) (q (w 0x3b409a81ef03ee 0xb844998017052a 0x5540cf82b90026 0x2c07880190202) (w 0x40218011000e 0x1ec34d80748007 0x82a006c3ef072a 0x17ec1a0834301de))) (q (q (w 0x19c31d85970b76 0x1c1414d806903de 0x9e403d83b103fa 0x6419381350012) (w 0x5411a800d0052 0x1c00580f10006 0x2602180110002 0x1411081050541)) (w 0x5411a800d0012 0x6400080030052 0x44003800b01e2 0x86))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h79 h95 h96 h97 h103 h119 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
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
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u48 := (R (R (R Z4070 u32 32) u96 96) u112 112)
  have good : Claims4 f s2076017 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1224,Z2623,Z3915⟩,⟨Z399,Z1429,(R (R Z2906 u119 119) u128 128),Z399⟩,⟨Z652,(R (R Z1875 u33 33) u39 39),(R u63 Z3265 63),Z652⟩,⟨(R u82 Z997 82),(R u98 Z2163 98),Z3718,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1274,Z2681,Z4045⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),(R u65 Z449 65)⟩,⟨Z721,(R u98 Z1943 98),Z3337,Z721⟩,⟨Z1052,Z2269,Z3773,Z1052⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1323 82),(R (R Z2747 u119 119) u125 125),(R (R Z4078 u32 32) u96 96)⟩,⟨(R u15 Z529 15),Z1546,Z3003,(R u15 Z529 15)⟩,⟨(R u48 (R u15 Z786 15) 48),(R u48 Z2031 48),Z3496,(R u48 (R u15 Z786 15) 48)⟩,⟨(R u18 Z1087 18),(R u48 Z2343 48),Z3831,(R u18 Z1087 18)⟩⟩,⟨⟨Z300,Z1381,Z2789,Z300⟩,⟨Z610,Z1799,(R (R Z3120 u123 123) u128 128),Z610⟩,⟨Z949,Z2100,Z3593,Z949⟩,⟨Z1158,(R u48 (R Z2459 u47 47) 48),Z3875,Z1158⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1235,(R (R Z2642 u119 119) u123 123),Z3944⟩,⟨Z403,(R Z1441 u96 96),Z2912,Z403⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1903 u97 97) u109 109),(R u63 (R u48 Z3270 48) 63),(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z1007 82),(R u43 Z2185 43),Z3724,(R u82 Z1007 82)⟩⟩,⟨⟨Z184,(R Z1283 u81 81),Z2693,Z4049⟩,⟨Z486,Z1500,Z2969,Z486⟩,⟨(R u15 Z726 15),(R u111 (R u103 Z1986 103) 111),Z3434,(R u15 Z726 15)⟩,⟨Z1059,(R u45 Z2294 45),Z3791,Z1059⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1332 82),Z2753,Z4160⟩,⟨Z546,(R u98 Z1735 98),(R Z3016 u114 114),Z546⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u103 Z2044 103),Z3543,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1108 82),(R (R Z2376 u109 109) u112 112),Z3840,(R u82 Z1108 82)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1392 u95 95) u123 123),Z2799,(R u15 Z314 15)⟩,⟨Z616,(R u34 Z1810 34),Z3194,Z616⟩,⟨Z953,(R u34 Z2125 34),Z3613,Z953⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3882,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1251,Z2652,Z3957⟩,⟨(R u1 Z423 1),Z1464,(R (R Z2935 u59 59) u61 61),(R u1 Z423 1)⟩,⟨Z701,(R u34 Z1911 34),Z3319,Z701⟩,⟨Z1023,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3739,Z1023⟩⟩,⟨⟨Z194,Z1288,Z2700,Z4061⟩,⟨(R Z509 u66 66),Z1519,(R Z2990 u50 50),(R Z509 u66 66)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u111 (R u103 Z1999 103) 111),Z3463,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1069,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3805,Z1069⟩⟩,⟨⟨Z244,Z1355,Z2768,Z4167⟩,⟨(R (R Z564 u79 79) u107 107),Z1746,(R Z3092 u59 59),(R (R Z564 u79 79) u107 107)⟩,⟨(R u82 Z907 82),(R Z2063 u112 112),Z3575,(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),(R u48 Z2446 48),Z3854,(R u82 Z1120 82)⟩⟩,⟨⟨(R u103 Z330 103),Z1398,(R Z2880 u55 55),(R u103 Z330 103)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 Z1836 98),(R Z3200 u61 61),(R u45 (R u15 Z622 15) 45)⟩,⟨Z963,(R u98 Z2148 98),Z3639,Z963⟩,⟨Z1186,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3886,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1265,(R Z2673 u50 50),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u65 Z441 65),(R (R Z1473 u31 31) u61 61),(R (R Z2959 u123 123) u125 125),(R u65 Z441 65)⟩,⟨Z713,(R u98 Z1936 98),Z3327,Z713⟩,⟨Z1038,(R u48 (R u43 Z2229 43) 48),Z3759,Z1038⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1306 18),Z2732,(R (R Z4074 u32 32) u96 96)⟩,⟨(R u43 (R u15 Z519 15) 43),Z1534,Z2995,(R u43 (R u15 Z519 15) 43)⟩,⟨(R u15 Z778 15),(R u48 Z2025 48),Z3488,(R u15 Z778 15)⟩,⟨Z1076,(R u48 (R u45 Z2332 45) 48),Z3823,Z1076⟩⟩,⟨⟨Z287,(R (R Z1367 u31 31) u59 59),Z2782,Z287⟩,⟨Z597,(R u103 Z1778 103),Z3112,Z597⟩,⟨Z934,(R u45 (R u43 Z2076 43) 45),Z3582,Z934⟩,⟨(R (R Z1151 u31 31) u55 55),(R u48 Z2454 48),Z3866,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u103 Z342 103),(R Z1420 u32 32),Z2897,(R u103 Z342 103)⟩,⟨(R u15 Z632 15),(R u98 Z1841 98),(R (R Z3226 u125 125) u128 128),(R u15 Z632 15)⟩,⟨(R u18 Z972 18),(R u98 Z2157 98),Z3651,(R u18 Z972 18)⟩,⟨Z1212,(R (R Z2615 u55 55) u59 59),Z3902,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1227,Z2624,Z3917⟩,⟨Z400,Z1430,(R (R Z2907 u119 119) u128 128),Z400⟩,⟨(R (R Z666 u79 79) u109 109),(R u103 Z1881 103),(R u63 Z3266 63),(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z998 82),(R u43 Z2172 43),Z3719,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1277,Z2682,Z4046⟩,⟨(R u65 Z450 65),(R (R Z1496 u95 95) u125 125),Z2965,(R u65 Z450 65)⟩,⟨Z722,(R u98 Z1948 98),Z3339,Z722⟩,⟨Z1053,(R (R Z2271 u107 107) u112 112),Z3774,Z1053⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1325 82),(R (R Z2748 u119 119) u125 125),Z4153⟩,⟨(R u43 (R u15 Z530 15) 43),(R Z1547 u96 96),Z3004,(R u43 (R u15 Z530 15) 43)⟩,⟨(R u48 Z790 48),(R u103 Z2040 103),Z3525,(R u48 Z790 48)⟩,⟨(R u18 Z1094 18),(R u48 Z2345 48),Z3833,(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 Z302 15),(R Z1388 u95 95),Z2793,(R u15 Z302 15)⟩,⟨Z612,(R u34 Z1800 34),(R Z3121 u123 123),Z612⟩,⟨Z950,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3594,Z950⟩,⟨Z1161,(R u48 (R Z2460 u47 47) 48),Z3878,Z1161⟩⟩⟩,⟨⟨⟨Z88,Z1236,(R (R Z2645 u119 119) u123 123),Z3945⟩,⟨Z404,(R Z1442 u96 96),Z2921,Z404⟩,⟨Z694,Z1905,(R u63 (R u48 Z3272 48) 63),Z694⟩,⟨(R u82 Z1009 82),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3733,(R u82 Z1009 82)⟩⟩,⟨⟨Z185,(R Z1285 u81 81),(R Z2696 u114 114),(R (R Z4050 u32 32) u96 96)⟩,⟨Z488,Z1507,Z2977,Z488⟩,⟨(R u15 Z729 15),(R u111 (R u103 Z1989 103) 111),Z3456,(R u15 Z729 15)⟩,⟨Z1063,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3799,Z1063⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1334 82),Z2755,Z4161⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1736 98),(R Z3017 u114 114),(R (R Z560 u79 79) u107 107)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u103 Z2047 103),Z3550,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1109 82),(R (R Z2377 u109 109) u112 112),Z3841,(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1393 u95 95) u123 123),(R Z2802 u114 114),(R u15 Z317 15)⟩,⟨Z617,(R u34 Z1811 34),Z3195,Z617⟩,⟨Z960,(R u34 Z2134 34),Z3620,Z960⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3883,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1256 u17 17),Z2655,Z3958⟩,⟨(R u65 Z434 65),(R (R Z1469 u31 31) u61 61),(R (R Z2938 u59 59) u61 61),(R u65 Z434 65)⟩,⟨Z704,(R u34 Z1916 34),Z3321,Z704⟩,⟨Z1025,Z2223,Z3741,Z1025⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1290 18),(R (R Z2721 u55 55) u61 61),Z4063⟩,⟨(R Z510 u66 66),Z1520,(R Z2991 u50 50),(R Z510 u66 66)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u111 (R u103 Z2002 103) 111),Z3464,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R Z1070 u81 81),Z2329,Z3806,(R Z1070 u81 81)⟩⟩,⟨⟨Z275,(R (R Z1363 u31 31) u59 59),(R Z2776 u50 50),Z275⟩,⟨Z565,(R u43 Z1754 43),(R Z3094 u59 59),Z565⟩,⟨(R u82 Z910 82),Z2064,Z3577,(R u82 Z910 82)⟩,⟨(R u82 Z1121 82),(R u48 Z2447 48),Z3858,(R u82 Z1121 82)⟩⟩,⟨⟨Z332,Z1402,(R Z2881 u55 55),Z332⟩,⟨(R u45 Z628 45),(R u98 Z1837 98),(R Z3201 u61 61),(R u45 Z628 45)⟩,⟨(R Z964 u81 81),(R u98 Z2151 98),Z3641,(R Z964 u81 81)⟩,⟨Z1192,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3895,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1267,Z2678,Z4034⟩,⟨(R u65 Z443 65),Z1478,(R (R Z2960 u123 123) u125 125),(R u65 Z443 65)⟩,⟨Z718,(R u98 Z1937 98),Z3328,Z718⟩,⟨Z1039,(R u48 (R u43 Z2230 43) 48),Z3760,Z1039⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1316 82),Z2733,(R (R Z4075 u32 32) u96 96)⟩,⟨(R u43 Z522 43),Z1535,Z2997,(R u43 Z522 43)⟩,⟨(R u48 (R u15 Z781 15) 48),(R u48 Z2026 48),Z3489,(R u48 (R u15 Z781 15) 48)⟩,⟨(R u18 Z1077 18),(R u48 (R u45 Z2333 45) 48),Z3826,(R u18 Z1077 18)⟩⟩,⟨⟨Z288,Z1369,Z2783,Z288⟩,⟨Z598,(R u103 Z1779 103),Z3117,Z598⟩,⟨Z935,(R u45 (R u43 Z2077 43) 45),Z3585,Z935⟩,⟨(R (R Z1153 u31 31) u55 55),(R u48 (R Z2456 u47 47) 48),Z3868,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u103 Z345 103),Z1423,Z2898,(R u103 Z345 103)⟩,⟨(R u45 (R u15 Z633 15) 45),Z1852,(R (R Z3227 u125 125) u128 128),(R u45 (R u15 Z633 15) 45)⟩,⟨(R u18 Z981 18),(R u98 Z2158 98),Z3661,(R u18 Z981 18)⟩,⟨Z1214,(R (R Z2616 u55 55) u59 59),(R (R Z3903 u32 32) u96 96),Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1229 u96 96),Z2630,Z3923⟩,⟨Z401,Z1436,(R (R Z2909 u119 119) u128 128),Z401⟩,⟨(R (R Z667 u79 79) u109 109),(R u103 Z1882 103),(R u63 (R u48 Z3267 48) 63),(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z999 82),(R u43 Z2174 43),Z3721,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1280,Z2690,Z4047⟩,⟨(R u65 Z452 65),(R (R Z1497 u95 95) u125 125),Z2966,(R u65 Z452 65)⟩,⟨Z723,(R u98 Z1949 98),Z3341,Z723⟩,⟨Z1057,(R u45 Z2283 45),Z3787,Z1057⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1328 82),(R (R Z2750 u119 119) u125 125),Z4154⟩,⟨(R u43 (R u15 Z531 15) 43),(R Z1552 u96 96),Z3007,(R u43 (R u15 Z531 15) 43)⟩,⟨Z814,(R u103 Z2041 103),Z3540,Z814⟩,⟨(R u82 Z1103 82),Z2374,Z3835,(R u82 Z1103 82)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1389 u95 95) u123 123),Z2794,(R u15 Z305 15)⟩,⟨Z614,(R u34 Z1801 34),(R (R Z3122 u123 123) u128 128),Z614⟩,⟨Z951,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3595,Z951⟩,⟨(R Z1176 u95 95),Z2488,Z3880,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1247,(R (R Z2646 u119 119) u123 123),(R (R Z3946 u32 32) u96 96)⟩,⟨Z405,(R Z1446 u96 96),(R (R Z2933 u59 59) u61 61),Z405⟩,⟨Z695,(R u34 Z1906 34),Z3317,Z695⟩,⟨(R u82 Z1011 82),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3735,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1286 u81 81),(R Z2697 u114 114),Z4059⟩,⟨Z497,Z1509,Z2978,Z497⟩,⟨(R u15 Z735 15),(R u103 Z1991 103),Z3460,(R u15 Z735 15)⟩,⟨Z1064,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3800,Z1064⟩⟩,⟨⟨(R u65 Z238 65),Z1337,Z2762,Z4163⟩,⟨(R (R Z561 u79 79) u107 107),(R u98 Z1739 98),Z3071,(R (R Z561 u79 79) u107 107)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2053,Z3559,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1113 82),(R (R Z2378 u109 109) u112 112),Z3848,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z323 u39 39),Z1394,(R Z2804 u114 114),(R Z323 u39 39)⟩,⟨Z618,(R u34 Z1812 34),(R Z3198 u61 61),Z618⟩,⟨Z961,(R u34 Z2137 34),Z3632,Z961⟩,⟨(R (R Z1181 u95 95) u119 119),Z2525,Z3884,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1262,Z2656,Z3959⟩,⟨(R u65 Z437 65),(R (R Z1470 u31 31) u61 61),Z2947,(R u65 Z437 65)⟩,⟨Z706,(R u34 Z1917 34),Z3323,Z706⟩,⟨Z1027,(R u48 (R u43 Z2224 43) 48),Z3756,Z1027⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1297 18),(R (R Z2722 u55 55) u61 61),Z4064⟩,⟨Z512,Z1532,Z2992,Z512⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R u103 Z2007 103) u119 119),Z3465,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R Z1072 u81 81),(R u48 (R u45 Z2330 45) 48),Z3816,(R Z1072 u81 81)⟩⟩,⟨⟨Z277,(R (R Z1364 u31 31) u59 59),(R Z2779 u50 50),Z277⟩,⟨Z590,(R u43 Z1766 43),(R Z3096 u59 59),Z590⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u45 (R u43 Z2065 43) 45),Z3578,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1129,(R u48 Z2448 48),Z3860,Z1129⟩⟩,⟨⟨(R u103 Z333 103),Z1403,(R Z2883 u55 55),(R u103 Z333 103)⟩,⟨(R u15 Z630 15),(R u98 Z1839 98),(R (R Z3224 u125 125) u128 128),(R u15 Z630 15)⟩,⟨(R Z966 u81 81),(R u98 Z2152 98),Z3642,(R Z966 u81 81)⟩,⟨(R Z1208 u32 32),Z2594,Z3896,(R Z1208 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1268,Z2679,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u65 Z446 65),Z1479,(R (R Z2961 u123 123) u125 125),(R u65 Z446 65)⟩,⟨Z719,(R u98 Z1938 98),Z3333,Z719⟩,⟨(R Z1046 u17 17),(R u43 Z2233 43),Z3762,(R Z1046 u17 17)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1319 82),Z2736,(R (R Z4076 u32 32) u96 96)⟩,⟨(R u15 Z524 15),Z1536,Z2998,(R u15 Z524 15)⟩,⟨(R u15 Z782 15),(R u48 Z2028 48),Z3493,(R u15 Z782 15)⟩,⟨(R u18 Z1081 18),(R u45 Z2339 45),Z3829,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1370,Z2787,(R Z296 u66 66)⟩,⟨Z600,(R u103 Z1791 103),(R (R Z3118 u123 123) u128 128),Z600⟩,⟨Z937,(R u43 Z2080 43),Z3589,Z937⟩,⟨(R (R Z1154 u31 31) u55 55),(R u48 (R Z2457 u47 47) 48),Z3873,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z395,Z1424,Z2901,Z395⟩,⟨(R u45 (R u15 Z634 15) 45),(R u45 Z1860 45),(R Z3229 u128 128),(R u45 (R u15 Z634 15) 45)⟩,⟨(R u18 Z983 18),(R u98 Z2160 98),Z3670,(R u18 Z983 18)⟩,⟨Z1215,(R (R Z2619 u55 55) u59 59),Z3912,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1234 u96 96),(R (R Z2641 u119 119) u123 123),(R (R Z3925 u32 32) u96 96)⟩,⟨Z402,Z1440,(R (R Z2910 u119 119) u128 128),Z402⟩,⟨(R (R Z668 u79 79) u109 109),(R u103 Z1894 103),(R u63 Z3269 63),(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z1000 82),(R u43 Z2179 43),Z3722,(R u82 Z1000 82)⟩⟩,⟨⟨Z172,(R Z1282 u81 81),Z2691,Z4048⟩,⟨Z455,(R (R Z1499 u95 95) u125 125),Z2968,Z455⟩,⟨(R u15 Z725 15),(R u98 Z1950 98),Z3385,(R u15 Z725 15)⟩,⟨Z1058,(R u45 Z2285 45),Z3789,Z1058⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1329 82),(R (R Z2752 u119 119) u125 125),Z4158⟩,⟨Z541,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3015 u114 114),Z541⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u103 Z2043 103),Z3542,(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1107 82),Z2375,Z3837,(R u82 Z1107 82)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1390 u95 95) u123 123),Z2795,(R u15 Z308 15)⟩,⟨Z615,(R u34 Z1802 34),Z3177,Z615⟩,⟨Z952,(R u34 Z2119 34),Z3596,Z952⟩,⟨(R (R Z1177 u95 95) u119 119),Z2499,Z3881,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1248,Z2647,Z3956⟩,⟨(R u1 Z408 1),Z1447,(R (R Z2934 u59 59) u61 61),(R u1 Z408 1)⟩,⟨Z700,(R u34 Z1910 34),Z3318,Z700⟩,⟨(R u82 Z1012 82),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3737,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1287 u81 81),(R Z2699 u114 114),Z4060⟩,⟨Z498,Z1510,(R Z2989 u50 50),Z498⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u111 (R u103 Z1993 103) 111),Z3462,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1065,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3803,Z1065⟩⟩,⟨⟨(R u65 Z239 65),Z1341,Z2767,Z4164⟩,⟨(R (R Z563 u79 79) u107 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3086,(R (R Z563 u79 79) u107 107)⟩,⟨(R u82 Z906 82),Z2056,Z3574,(R u82 Z906 82)⟩,⟨(R u82 Z1115 82),(R (R Z2379 u109 109) u112 112),Z3849,(R u82 Z1115 82)⟩⟩,⟨⟨Z329,Z1397,(R Z2805 u114 114),Z329⟩,⟨(R u15 Z621 15),(R u98 Z1828 98),(R Z3199 u61 61),(R u15 Z621 15)⟩,⟨Z962,(R u98 Z2145 98),Z3633,Z962⟩,⟨Z1182,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3885,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1264,(R Z2671 u50 50),Z3960⟩,⟨(R u65 Z440 65),(R (R Z1471 u31 31) u61 61),Z2948,(R u65 Z440 65)⟩,⟨Z711,(R u34 Z1918 34),Z3325,Z711⟩,⟨Z1037,(R u48 (R u43 Z2228 43) 48),Z3758,Z1037⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1303 18),(R (R Z2726 u55 55) u61 61),(R (R Z4073 u32 32) u96 96)⟩,⟨(R u15 Z518 15),Z1533,Z2994,(R u15 Z518 15)⟩,⟨Z777,Z2011,Z3467,Z777⟩,⟨(R Z1074 u81 81),(R u48 (R u45 Z2331 45) 48),Z3817,(R Z1074 u81 81)⟩⟩,⟨⟨Z283,(R (R Z1366 u31 31) u59 59),Z2781,Z283⟩,⟨Z592,(R (R Z1769 u33 33) u39 39),Z3111,Z592⟩,⟨Z917,(R u43 Z2067 43),Z3579,Z917⟩,⟨Z1141,(R u48 Z2450 48),Z3861,Z1141⟩⟩,⟨⟨(R u103 Z336 103),(R Z1415 u32 32),(R Z2884 u55 55),(R u103 Z336 103)⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1840 98),(R (R Z3225 u125 125) u128 128),(R u45 (R u15 Z631 15) 45)⟩,⟨(R Z967 u81 81),(R u98 Z2154 98),Z3644,(R Z967 u81 81)⟩,⟨Z1211,Z2597,Z3901,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1273,Z2680,Z4044⟩,⟨(R u65 Z447 65),Z1490,(R Z2962 u123 123),(R u65 Z447 65)⟩,⟨Z720,(R u98 Z1942 98),Z3335,Z720⟩,⟨Z1051,Z2265,Z3763,Z1051⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1322 82),Z2745,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u43 (R u15 Z525 15) 43),Z1545,Z3001,(R u43 (R u15 Z525 15) 43)⟩,⟨(R u48 (R u15 Z784 15) 48),(R u48 Z2029 48),Z3495,(R u48 (R u15 Z784 15) 48)⟩,⟨(R u18 Z1083 18),(R u48 Z2341 48),Z3830,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1375,Z2788,(R Z298 u66 66)⟩,⟨Z604,(R (R Z1796 u97 97) u107 107),(R (R Z3119 u123 123) u128 128),Z604⟩,⟨Z948,(R u45 Z2083 45),Z3591,Z948⟩,⟨(R (R Z1155 u31 31) u55 55),(R u48 (R Z2458 u47 47) 48),Z3874,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z398,Z1428,Z2904,Z398⟩,⟨Z650,(R u45 Z1872 45),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z650⟩,⟨(R u18 Z985 18),(R u98 Z2161 98),Z3716,(R u18 Z985 18)⟩,⟨Z1218,(R (R Z2620 u55 55) u59 59),Z3914,Z1218⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
