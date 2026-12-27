import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2499831 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136354877866086) (lf 90119) (lf 90119)) (lf 11879686315) (lf 132506252353743) (lf 8658034753)) (node (lf 43433863536651) (lf 102816485367955) (lf 66526426865689) (lf 3473723)) (node (lf 1253401) (lf 1548349) (lf 1612345848116297798) (lf 3342709)) (node (lf 123705863905425) (lf 1035941177416278150) (lf 70926084186217) (lf 123156980039726))) (node (node (lf 10134560903) (lf 1360113478899417102) (lf 5839151123) (lf 3547567)) (node (lf 6493974569610265067656) (lf 2007221) (lf 123709622395033) (lf 3211591)) (node (lf 10404224881745549475850) (lf 106115557187765) (lf 136905372803303) (lf 3441023)) (node (lf 56628003266567) (lf 15638012041) (lf 203417436569650) (lf 138550679928886))) (node (node (lf 2885804043) (lf 35737416572945) (lf 14295916693) (lf 3195173)) (node (lf 12013723795) (lf 16711688375) (lf 139103322218653) (lf 3342685)) (node (lf 8117414157133615939732) (lf 1581121) (lf 1062978719843958954) (lf 131951059927056)) (node (lf 3288670217) (lf 14027432077) (lf 2039929) (lf 128655746220096))) (node (node (lf 24740957921293) (lf 132503030800529) (lf 118211661586583) (lf 3506479)) (node (lf 47832447000599) (lf 33539064487963) (lf 106390194929471083827036192) (lf 3391851)) (node (lf 6509830173) (lf 1630279) (lf 139104127393965) (lf 100066027552796)) (node (lf 10994736874783114616842) (lf 936862535504150670) (lf 139104664527069) (lf 131955757547606)))) (node (node (node (node (lf 1204363) (lf 138554169589866) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 123709085556881) (lf 3162371)) (node (lf 5301985295) (lf 100067639189650) (lf 66526426767385) (lf 3375425)) (node (lf 10330573015638421454856) (lf 68723839311931) (lf 15503777959) (lf 3449251)) (node (lf 1008894837687255184) (lf 5973286983) (lf 62129722499121) (lf 136351119769646))) (node (node (lf 11208351879) (lf 11879702699) (lf 14228807826) (lf 3522833)) (node (lf 7674638256168252850312) (lf 170427993702438) (lf 1810525) (lf 3359055)) (node (lf 102265051635858) (lf 103916399665309) (lf 132506789159081) (lf 83572547584016)) (node (lf 10847144912192706764806) (lf 1486230763086635018) (lf 8389599349) (lf 1523770))) (node (node (lf 5033517067) (lf 91882494649641645356941328) (lf 16443482325) (lf 3326245)) (node (lf 14161436819) (lf 12953493657) (lf 1135028616360984732) (lf 3490145)) (node (lf 2214813711) (lf 11806492703664571285536) (lf 62129722712109) (lf 100065759117336)) (node (lf 11879653513) (lf 1695823) (lf 1693423836756607064) (lf 117661569302606))) (node (node (lf 112710479126669) (lf 1466419) (lf 972895731106496662) (lf 3162419)) (node (lf 3691175943) (lf 1414163272303001626) (lf 123709823844560) (lf 3342701)) (node (lf 4362346513) (lf 56630687883271) (lf 1974507) (lf 117658213859356)) (node (lf 129205167038635) (lf 62128917192783) (lf 139104597278908) (lf 1884262)))) (node (node (node (lf 4764803079) (lf 15906349229) (lf 132506252353681) (lf 3260675)) (node (lf 113811198713999) (lf 7852171315) (lf 136904298930391) (lf 3522881)) (node (lf 14563877013) (lf 68723570860077) (lf 62129454243913) (lf 3375485)) (node (lf 1482925) (lf 14027399367) (lf 13577380161132188794928) (lf 113261912113206))) (node (node (lf 13356032135) (lf 26941189365777) (lf 6241820755) (lf 3244315)) (node (lf 1812127763) (lf 12282388647) (lf 53332555702301) (lf 3162451)) (node (lf 33537319477275) (lf 139100906021021) (lf 1925227) (lf 102264245534736)) (node (lf 127005875364007) (lf 5436448843) (lf 68727597867093) (lf 131953878499386))) (node (node (lf 11476770955) (lf 97318524493969) (lf 48934106488855) (lf 3162411)) (node (lf 117108525703317) (lf 16711688345) (lf 778327) (lf 3309923)) (node (lf 1288081172622163990) (lf 12953460897) (lf 68727060930605) (lf 117657945423896)) (node (lf 1400875) (lf 43435743043599) (lf 16712016089) (lf 128656685744206))) (node (node (lf 1171471) (lf 3557187603) (lf 53332287348821) (lf 3408183)) (node (lf 118207768879251) (lf 103916399648923) (lf 1013430876934635680) (lf 3457393)) (node (lf 35736342732825) (lf 118211393167559) (lf 1925351) (lf 128653330300956)) (node (lf 1053944579064430763) (lf 53331750395921) (lf 1056863) (lf 2064508)))) (node (node (node (lf 2617434119) (lf 26941189349391) (lf 8855446076609772716176) (lf 3416479)) (node (lf 1187857) (lf 12685058227) (lf 136903762043033) (lf 3227973)) (node (lf 1946378251) (lf 68723839311917) (lf 66528037642313) (lf 3539325)) (node (lf 56628003282983) (lf 14564335817) (lf 132507057856721) (lf 126456051843126))) (node (node (lf 900812294115631238) (lf 35737416622097) (lf 7852499029) (lf 3473695)) (node (lf 5570256915) (lf 12953510069) (lf 139103322218709) (lf 3424599)) (node (lf 121506840682651) (lf 139101174472877) (lf 1630362445917470762) (lf 1179664)) (node (lf 1035927981128999046) (lf 7315628109) (lf 139104933028021) (lf 117660629778496))) (node (node (lf 11476885643) (lf 132504104607917) (lf 12617996333166656798742) (lf 3359023)) (node (lf 1677910035) (lf 1116992775226982552) (lf 53332287299617) (lf 3178857)) (node (lf 1318945) (lf 1679561) (lf 139104396091627) (lf 128653061865496)) (node (lf 58827831894059) (lf 12322848423038629232654) (lf 14020102025498824900700) (lf 1753174))) (node (node (lf 5301739535) (lf 3959840787) (lf 53332287348761) (lf 3522871)) (node (lf 118209782145159) (lf 103366643826842) (lf 1917155) (lf 3391859)) (node (lf 106113677893777) (lf 127008023109831) (lf 1892527) (lf 100067235512366)) (node (lf 3288703019) (lf 123709085573325) (lf 8658067553) (lf 136354475212896))))) (node (node (node (node (node (lf 141838208024582) (lf 138553901154406) (lf 141838208024582) (lf 141838208024582)) (lf 12684992683) (lf 123709085573265) (lf 8657969249)) (node (lf 3154239495) (lf 102816619585683) (lf 66526963769417) (lf 3522875)) (node (lf 48930482233367) (lf 35738222026805) (lf 1612345848116297766) (lf 3252619)) (node (lf 123708011454617) (lf 1035945575462789254) (lf 62129722695729) (lf 126455514972206))) (node (node (lf 11208302727) (lf 1360113478899384334) (lf 1522263958689046546) (lf 3383707)) (node (lf 7674566190327676371080) (lf 16443220149) (lf 136904298930329) (lf 3342663)) (node (lf 102814874558611) (lf 106115557187757) (lf 136904835915977) (lf 3473791)) (node (lf 56628540137479) (lf 1663051) (lf 203417436438578) (lf 105565599039546))) (node (node (lf 5033287691) (lf 62126769446953) (lf 14832836821) (lf 3227941)) (node (lf 14161207443) (lf 12282306713) (lf 139103053717661) (lf 3318163)) (node (lf 8117414157133615939724) (lf 35738221944865) (lf 1941613) (lf 136349106503696)) (node (lf 7046832169) (lf 15906611405) (lf 66528306077785) (lf 131954281152576))) (node (node (lf 86321394720907) (lf 132504104607889) (lf 118761685926086) (lf 3522863)) (node (lf 3691175955) (lf 33539064422427) (lf 123709890961617) (lf 3457387)) (node (lf 2214797329) (lf 56630687948871) (lf 1135039063399416012) (lf 102265050841116)) (node (lf 10994736881380184383498) (lf 1712209) (lf 139104127525053) (lf 136353804124246)))) (node (node (node (node (lf 9799024774) (lf 136355548954736) (lf 9799024774) (lf 9799024774)) (lf 11879686285) (lf 132506252353737) (lf 3187075)) (node (lf 96216999387275) (lf 102266662445202) (lf 123709622509781) (lf 3440961)) (node (lf 10268893333) (lf 33539064504349) (lf 1044962122311188646) (lf 3473785)) (node (lf 160532187676712) (lf 7047028807) (lf 62129454063665) (lf 138550143057966))) (node (node (lf 13355835527) (lf 792729753094504590) (lf 14363025554) (lf 3178773)) (node (lf 7674638256168252833928) (lf 170427993702422) (lf 68725987057749) (lf 3457359)) (node (lf 102265051635850) (lf 139100906021045) (lf 1080992019110232232) (lf 85771570872336)) (node (lf 100617059377319) (lf 1486246156249423882) (lf 8121131093) (lf 123157785346106))) (node (node (lf 80396297311661228071944203) (lf 106114751783085) (lf 14832803989) (lf 3162407)) (node (lf 10182981059645553156114) (lf 16711688373) (lf 6510338127) (lf 3514795)) (node (lf 2214780943) (lf 1441222253865205792) (lf 68726792478797) (lf 102264782405656)) (node (lf 1384585) (lf 44535523139655) (lf 1693423836756508760) (lf 1687630))) (node (node (lf 112711552966797) (lf 32439284441139) (lf 118761685827734) (lf 3277107)) (node (lf 5838659591) (lf 1414163272302936090) (lf 123709823844512) (lf 3285391)) (node (lf 6509830161) (lf 12027664488512367419398) (lf 1974503) (lf 1277980)) (node (lf 102816082649227) (lf 53331750412305) (lf 139104060407996) (lf 1917034)))) (node (node (node (lf 1543626759) (lf 8707709976289488486540) (lf 8855446076609906966728) (lf 3293443)) (node (lf 783705509597364358) (lf 4094074901) (lf 123709622509721) (lf 3547567)) (node (lf 7969714099905612644488) (lf 68723570860061) (lf 62129454243881) (lf 3391869)) (node (lf 12081004712) (lf 14564270279) (lf 13577380161131920359472) (lf 117659958689846))) (node (node (lf 40133852274697) (lf 62125695688749) (lf 7852433491) (lf 3359007)) (node (lf 3422740499) (lf 12282388631) (lf 68725987057693) (lf 3277139)) (node (lf 51129505521691) (lf 106115557138589) (lf 59930564976683) (lf 105562780467216)) (node (lf 127005875298439) (lf 6241755211) (lf 68727597867061) (lf 136351925076026))) (node (node (lf 13624254603) (lf 106114751783057) (lf 47834326425623) (lf 3195179)) (node (lf 954848893111279762) (lf 16711491737) (lf 778319) (lf 3359079)) (node (lf 1288081172622163982) (lf 106115489988768) (lf 13429734148749316948012) (lf 1245208)) (node (lf 32438747504683) (lf 12322848423588720623686) (lf 136905574121688) (lf 131955220676686))) (node (node (lf 1140973579) (lf 32439284424723) (lf 66526426882133) (lf 3424567)) (node (lf 118207768879239) (lf 103916399583387) (lf 7181492323) (lf 3482023)) (node (lf 88521223381137) (lf 127008023060679) (lf 1925327) (lf 131951865233436)) (node (lf 1053937981860438154) (lf 62127843418129) (lf 25636634718) (lf 126458870415456)))) (node (node (node (lf 4764917767) (lf 26941189316623) (lf 1728595) (lf 3449251)) (node (lf 82209907429036952849072136) (lf 16443154611) (lf 136904298930389) (lf 3293509)) (node (lf 3959660571) (lf 68723839311901) (lf 66528037642281) (lf 3359103)) (node (lf 56628540153895) (lf 15638077641) (lf 132507057660081) (lf 128655075131446))) (node (node (lf 900812294652502150) (lf 62126769446959) (lf 14564368595) (lf 3490079)) (node (lf 5570453523) (lf 16711606453) (lf 123709890928797) (lf 3490135)) (node (lf 121506840682637) (lf 139101174472861) (lf 1630362445917274154) (lf 123154966773776)) (node (lf 1384489) (lf 14832738507) (lf 138555110105268) (lf 1572928))) (node (node (lf 13624369291) (lf 132503030833297) (lf 12617996332616565440534) (lf 3408175)) (node (lf 1677910023) (lf 1116998272785121432) (lf 106390194929471084095537232) (lf 3211625)) (node (lf 2214830105) (lf 1745097) (lf 139104127639725) (lf 131951596797976)) (node (lf 58827026554891) (lf 14027448523) (lf 14020102025498824900668) (lf 123159664394326))) (node (node (lf 43433863553039) (lf 11289668611578937106450) (lf 66526426882073) (lf 3359035)) (node (lf 819738705199775878) (lf 103366643761306) (lf 1892455) (lf 3424627)) (node (lf 123705863938193) (lf 118211393151111) (lf 1695919) (lf 105564793733166)) (node (lf 4094009387) (lf 114912858316945) (lf 8658067521) (lf 138553498501216))))) (node (node (node (node (node (lf 1138823) (lf 131957099724906) (lf 1138823) (lf 1138823)) (lf 11611234445) (lf 132505178595473) (lf 8657969217)) (node (lf 5301723143) (lf 837769598330101906) (lf 53332287234073) (lf 3277117)) (node (lf 48929945346057) (lf 35738222026797) (lf 1612345848116068390) (lf 3375481)) (node (lf 123708011454609) (lf 1646665) (lf 70926084186193) (lf 128654538260526))) (node (node (lf 13355786375) (lf 1360112928808026126) (lf 118211795902611) (lf 3211529)) (node (lf 7674638247921714299016) (lf 1499191) (lf 9150562459341049888920) (lf 3195211)) (node (lf 102814874558603) (lf 106115557187741) (lf 136904835915945) (lf 3506559)) (node (lf 10846928735012546469894) (lf 58829174317131) (lf 203416228479026) (lf 113262180548666))) (node (node (lf 2885902347) (lf 62126769446929) (lf 16443449557) (lf 3260709)) (node (lf 12013756563) (lf 16711606441) (lf 139103053652125) (lf 3375457)) (node (lf 8117414157133615890572) (lf 1441222253865304112) (lf 68727060930667) (lf 138548129792016)) (node (lf 1384615) (lf 14832738445) (lf 13872528070710125199448) (lf 136352327729216))) (node (node (lf 95118293049483) (lf 8855301943827497320616) (lf 972895731106496662) (lf 3211569)) (node (lf 5838659603) (lf 32439015923739) (lf 123709890961569) (lf 3178861)) (node (lf 4362346521) (lf 47834057990151) (lf 1080994218401956012) (lf 105563585773596)) (node (lf 102816082665643) (lf 53331750412365) (lf 139104597410012) (lf 138552827412566)))) (node (node (node (node (lf 1105927) (lf 138554572243056) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 123709085524113) (lf 3195139)) (node (lf 113809185431691) (lf 4094074931) (lf 119311441764505) (lf 3473729)) (node (lf 10805780631) (lf 68723570860085) (lf 1908841) (lf 3187075)) (node (lf 1417385) (lf 4899528713) (lf 13577380161132188991568) (lf 102266795671606))) (node (node (lf 11208417415) (lf 1450033) (lf 1744981) (lf 3424537)) (node (lf 1812111379) (lf 170427993604118) (lf 53332555767837) (lf 3490127)) (node (lf 102264984453258) (lf 103916399599773) (lf 1117020816129196200) (lf 95667175669776)) (node (lf 96218610196615) (lf 113263389532298) (lf 8121131061) (lf 126456320278586))) (node (node (lf 9597722763) (lf 97318524526737) (lf 1761367) (lf 3211559)) (node (lf 86321931657363) (lf 12953395353) (lf 794719) (lf 3539297)) (node (lf 1812127759) (lf 12953559217) (lf 68726792478765) (lf 105563317338136)) (node (lf 1908905) (lf 44535523139599) (lf 16712114409) (lf 123159127523406))) (node (node (lf 918828891648401546) (lf 3691421747) (lf 118211594469526) (lf 3309875)) (node (lf 5838921751) (lf 1414162721943142426) (lf 123709823778976) (lf 3375473)) (node (lf 6510092321) (lf 12027736546106405347334) (lf 1974479) (lf 123155772080156)) (node (lf 129205167055019) (lf 62127843434513) (lf 1139544861982818492) (lf 1966192)))) (node (node (node (lf 2617368583) (lf 1433647) (lf 8265082710607389065360) (lf 3326211)) (node (lf 927820697673220230) (lf 7852236853) (lf 136903762043081) (lf 3178821)) (node (lf 1269787) (lf 35738221977629) (lf 66527500755017) (lf 3416479)) (node (lf 1368103) (lf 15638012103) (lf 16175145169) (lf 1490998))) (node (node (lf 9740205152083120300038) (lf 35737416622121) (lf 5704933397) (lf 3408159)) (node (lf 5570224147) (lf 12282290327) (lf 68725718491165) (lf 3293523)) (node (lf 51131384569883) (lf 139101174472885) (lf 58830516477995) (lf 113259361976336)) (node (lf 819750800968704134) (lf 7315497035) (lf 13724936103172250435636) (lf 138550948364346))) (node (node (lf 10403045515) (lf 132504104607919) (lf 12617996333166656897094) (lf 3244331)) (node (lf 954862087250813074) (lf 864791196094234776) (lf 1843297) (lf 3424615)) (node (lf 1288081172622131214) (lf 696397) (lf 13429788191944845393964) (lf 123155503644696)) (node (lf 58827026571307) (lf 12322848423588720623630) (lf 2072701) (lf 136353267253326))) (node (node (lf 1140973575) (lf 3959873587) (lf 53332287348809) (lf 3473719)) (node (lf 118209782161559) (lf 846779546229620890) (lf 194620672491619) (lf 3506545)) (node (lf 106113677893785) (lf 118210990497927) (lf 1925295) (lf 136349911810076)) (node (lf 1053944579064422538) (lf 62128917192777) (lf 8658067577) (lf 128657893703776)))) (node (node (node (lf 4765048839) (lf 25841409253391) (lf 5839167571) (lf 3482023)) (node (lf 114910844559501) (lf 1548469) (lf 123709622493337) (lf 3342661)) (node (lf 3959644179) (lf 68723570810909) (lf 13282160193960348811304) (lf 3383707)) (node (lf 30239724199943) (lf 15638143177) (lf 1085497268139327664) (lf 131953610063926))) (node (node (lf 1138699) (lf 62125695688721) (lf 14832804051) (lf 3522847)) (node (lf 12013707411) (lf 12953510057) (lf 139103322218701) (lf 3539287)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 1630361895557480490) (lf 126453501706256)) (node (lf 3288670247) (lf 14832771277) (lf 136355885252788) (lf 123158187999296))) (node (node (lf 13624500363) (lf 106114751733905) (lf 119311441748119) (lf 3440943)) (node (lf 3691192343) (lf 1531963) (lf 106390194929471084095537184) (lf 3309929)) (node (lf 2214830097) (lf 1745101) (lf 139104396091597) (lf 136349643374616)) (node (lf 58827831861259) (lf 14027448519) (lf 14020102025498824769596) (lf 126458199326806))) (node (node (lf 3154239499) (lf 102816619602099) (lf 66526963769429) (lf 3391803)) (node (lf 963853893275631750) (lf 846779546229620890) (lf 57731273482279) (lf 3178869)) (node (lf 123708011454621) (lf 127008023044231) (lf 1080992568866095278) (lf 113261375242286)) (node (lf 4094042157) (lf 123709085573321) (lf 8658034801) (lf 128658296356966))))) (node (node (node (node (node (lf 1204359) (lf 136355146301546) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 132506252353741) (lf 8657838145)) (node (lf 43433863536647) (lf 102266796671155) (lf 66526963769369) (lf 3350935)) (node (lf 10330573015638421454868) (lf 35738222026781) (lf 1612345298024710182) (lf 3424633)) (node (lf 864779649611399312) (lf 5436416071) (lf 70926084186161) (lf 131953073193006))) (node (node (lf 10134610055) (lf 97318524510351) (lf 14363033811) (lf 3391755)) (node (lf 7674638256168252850316) (lf 30239992635415) (lf 9150593986187708924056) (lf 3342667)) (node (lf 85772310036618) (lf 139101174472891) (lf 136905372803273) (lf 3539327)) (node (lf 10847144907794660253702) (lf 58829174300683) (lf 2007157) (lf 117660227125306))) (node (node (lf 5033385995) (lf 91882494582086001678942224) (lf 14564368533) (lf 3309861)) (node (lf 14161240211) (lf 16711606425) (lf 1008927826794610844) (lf 3440993)) (node (lf 2214813719) (lf 1441222253865304096) (lf 62129722712141) (lf 85772107743256)) (node (lf 1450153) (lf 15906480269) (lf 1693423836756607080) (lf 138551351017536))) (node (node (lf 95118293082253) (lf 8855234388183685070992) (lf 118761685926038) (lf 3244337)) (node (lf 47832446984211) (lf 1414163272303001642) (lf 123709890896033) (lf 3244397)) (node (lf 6509830169) (lf 56630151012359) (lf 1135037413930401964) (lf 113260167282716)) (node (lf 102815948431499) (lf 53331750412361) (lf 139104597409980) (lf 1835104)))) (node (node (node (node (lf 1006706695) (lf 138555109113976) (lf 1006706695) (lf 1006706695)) (lf 12684992653) (lf 132505178546321) (lf 3227907)) (node (lf 96216999387271) (lf 3557187605) (lf 123709622509769) (lf 3506497)) (node (lf 14563877015) (lf 33539064438813) (lf 66528037642343) (lf 3219847)) (node (lf 1482921) (lf 7047159881) (lf 13577380161132188991536) (lf 105565330604086))) (node (node (lf 13355901063) (lf 35737416622125) (lf 5973385299) (lf 3490073)) (node (lf 5570207763) (lf 1396146124410372118) (lf 68725987057741) (lf 3539279)) (node (lf 1286173) (lf 139100906021037) (lf 1117024664621220008) (lf 100065222246416)) (node (lf 100617059360903) (lf 128656552321162) (lf 8389566517) (lf 128655343566906))) (node (node (lf 10403029131) (lf 106114751783081) (lf 48934106587159) (lf 3309863)) (node (lf 99516339658901) (lf 16711688361) (lf 6376054863) (lf 3162467)) (node (lf 6375530511) (lf 12953559201) (lf 68727060930637) (lf 113259898847256)) (node (lf 15637749897) (lf 44535523106831) (lf 16712114393) (lf 126457662455886))) (node (node (lf 918828892453707914) (lf 3959857203) (lf 1777753) (lf 3359031)) (node (lf 47832446984199) (lf 103916399648939) (lf 123709555343520) (lf 3441009)) (node (lf 18143888220177) (lf 12027736550504451858438) (lf 1974447) (lf 126454307012636)) (node (lf 129205167022219) (lf 62128917192781) (lf 1139544861982818492) (lf 2031736)))) (node (node (node (lf 4764852231) (lf 26941189349415) (lf 8855378520966094717072) (lf 3350935)) (node (lf 927837190347636870) (lf 1482931) (lf 119311441666201) (lf 3195205)) (node (lf 1946378259) (lf 68723839311925) (lf 66527500754985) (lf 3441021)) (node (lf 30239724216359) (lf 13490512009) (lf 16174948529) (lf 123157516910646))) (node (node (lf 92918464454791) (lf 62125695688745) (lf 6241853525) (lf 3440927)) (node (lf 3422773267) (lf 100617260679318) (lf 12839492372788570325020) (lf 3342675)) (node (lf 88521223397517) (lf 106115557073053) (lf 1630362445917470794) (lf 117657408552976)) (node (lf 1035923583082487942) (lf 6241787981) (lf 139104933028053) (lf 113262583201856))) (node (node (lf 11476787339) (lf 106114751766673) (lf 12617996333166656897046) (lf 3309867)) (node (lf 1237015) (lf 1116998272919437480) (lf 53332555800609) (lf 3457383)) (node (lf 1288081172219478030) (lf 178126521466952) (lf 13429788193594314162220) (lf 126454038577176)) (node (lf 32438747488267) (lf 12322848423588720590862) (lf 68727329366077) (lf 138552290541646))) (node (node (lf 3154255887) (lf 3691405331) (lf 66526963769431) (lf 3506487)) (node (lf 118209782145171) (lf 103366643826858) (lf 1884387) (lf 3359091)) (node (lf 123705863938201) (lf 127007083520135) (lf 1892559) (lf 138548935098396)) (node (lf 1417261) (lf 62128917192721) (lf 8658067569) (lf 131956428636256)))) (node (node (node (lf 9597689991) (lf 1360113478899417126) (lf 5704933395) (lf 3514795)) (node (lf 114910844690577) (lf 1482901) (lf 136904298930377) (lf 3162439)) (node (lf 3959644171) (lf 95509714816837451367415836) (lf 13282196226605859799080) (lf 3408255)) (node (lf 56628540203047) (lf 14564270217) (lf 203417436569682) (lf 136351656640566))) (node (node (lf 1812062219) (lf 62126769446957) (lf 16443416787) (lf 3178789)) (node (lf 10403111059) (lf 12953510041) (lf 123709890863261) (lf 3244381)) (node (lf 8117288054694580748428) (lf 9298010295745849426076) (lf 15906726059) (lf 128652524994576)) (node (lf 7046766631) (lf 15906513101) (lf 138554908508340) (lf 126456722931776))) (node (node (lf 15944059559947) (lf 132504104607913) (lf 119311441649815) (lf 3457327)) (node (lf 5838675991) (lf 33539064487979) (lf 106390194929471084095471648) (lf 3342697)) (node (lf 4362346525) (lf 14228750536) (lf 139104396091565) (lf 138548666662936)) (node (lf 10994520702001000833034) (lf 13893165199) (lf 14020102025498287898684) (lf 128657222615126))) (node (node (lf 5301723147) (lf 100617462112403) (lf 53332287332377) (lf 3440955)) (node (lf 963870385950048390) (lf 102816283967642) (lf 57731273252903) (lf 3309941)) (node (lf 106113677861009) (lf 963883583378350214) (lf 1974385) (lf 1425454)) (node (lf 7315267629) (lf 114912858284177) (lf 8658034785) (lf 131956831289446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x204639d823d0f01 0x204e11e82450ef5 0x204c396823b0e65 0xfa426583d28e5b) (w 0x1b4e38e86d29027 0x1972319c71d0c65 0x143c3fc48158e12 0x121c3ab48178fe6)) (q (w 0x206e38e86889033 0x202c3fb84870eb5 0x1a463108690903b 0x206640088190fe5) (w 0x18ec1a5861f0d1d 0x207e38487068d1f 0x1c24377468b8d16 0x125c1af48218e0e))) (q (q (w 0x196638e86589047 0x138438387090d8d 0x133427046c78b92 0x1712412c16d0e0f) (w 0x18cc36248278a1e 0x17ca414c1550c67 0x1c12415c6230e36 0x1c74362482d8e3a)) (q (w 0x20c638e871a905f 0x1384419c5f30d8a 0x20de38e867a906b 0x20e63ff83f70e79) (w 0x141c36bc61d0dad 0x20c641887049077 0x1c142e3483d8be6 0x19be416866e907f)))) (q (q (q (w 0x1c6c416c71d0dd9 0x210e2f985931083 0x21161fd83ff06bd 0x1b9a423c6210c79) (w 0xd5c2aa86990e06 0x21260cf821e8aab 0xd2a32cc6590dd9 0x1c942f9484b8476)) (q (w 0x17cc3108726909b 0x1bcc31c463d8c7a 0xc1c3b9484f8cbe 0xd1c183876a90a3) (w 0x21560ca82b690a7 0x88242bc4cd0fcd 0x5a439d485983b2 0x1a241a5485b82da))) (q (q (w 0x19a6386866890bb 0x163a42fc3090689 0x11aa430c2370a36 0x163a431c3910732) (w 0x151428785cb1042 0x142423548218bea 0x219642781528a13 0x179a142c2970509)) (q (w 0x1a22433c203040e 0xb240c94869906e 0x21b619882f890d7 0x1aaa437c6cb0d91) (w 0x102c27746ab8de6 0x1ab636586ac90e3 0x186c33948738cc2 0x130419d81448c37))))) (q (q (q (q (w 0x21de38a867c90eb 0x181c3dd48798c6a 0x494005487b8fce 0x21fe3d4887d8246) (w 0x1a7243ac17d10e9 0x220632483570c2e 0x12f425c83fd06bd 0x17ca441c4eb09de)) (q (w 0xfe427647218e42 0x128424e835f097a 0x12e41af48859106 0xb344354887897a) (w 0x208e24688229113 0x4a2445c61d0cbd 0x1dea094c12b0012 0xd7a095c7b70af6))) (q (q (w 0x187c33b488d87f2 0x1ae2447c63b055a 0x224631b86b98e12 0x186c31b489388b2) (w 0x16f41df85e4912b 0x1bcc391489786be 0x88c44cc5f30cbe 0x198e31086629137)) (q (w 0xd4a44bc89709d9 0x227e19c889d8496 0x18ea450c7150e25 0xc8c444461f8c3e) (w 0x228e12581928c77 0x64a452c69506ad 0xce41a948a7859a 0x62c30b86489153)))) (q (q (q (w 0x186437c85a28c2f 0x228e12788a28c93 0xbea455c32705f1 0x7ac00548ad864e) (w 0x22c613a82e8915f 0x22ce362871d0d51 0x1fe245ac40b110d 0x1fe245bc5f90bea)) (q (w 0x1e7a45cc5fd0c06 0x22a245dc7970bfe 0x19ca454c1931146 0x9641a94673902a) (w 0x55245ec339102b 0x197e32f861d0c72 0x1f6245fc89302a9 0xc1c3bb48c189a2))) (q (q (w 0x206c38d48c38612 0x1dba40dc5f30692 0x1412462c7ad060e 0x17fc40048c78a1e) (w 0x197c11148c98fe6 0x123421284669197 0x233608d876e891b 0x1b2c39248cf8f5a)) (q (w 0x234631e81548e4b 0x22e43fb85ff1015 0xc8413e82f69173 0x235630e86f091a7) (w 0x10661ad835d0831 0x235e18981d905d5 0x23660c6819105b1 0xd2a46dc2f90f55)))))) (q (q (q (q (q (w 0x1c2437d48dd8472 0x14402b80a08df7 0x15e38e86f680a3 0x63416bc19105ad) (w 0x1c762d485dc8def 0x1e5446fc19f0fd1 0x74413482f691c3 0xcfe14e833e91c7)) (q (w 0xbe2472c7050b95 0xba2473c297053a 0x19cc112486990d2 0x23a638686088ce7) (w 0x23ae0c580030c7e 0x1722476c1d503b6 0x1c5437c48ef8b56 0x182c30480028df3))) (q (q (w 0x182e2d485a28c13 0x19be156866f0b95 0x19f4478c7150cb5 0x23d613a82aa91e7) (w 0x1e2247bc301068d 0x1a0a47cc7b303b2 0xc4c3b546218c42 0x23ee0cf85068d07)) (q (w 0x176241bc8370e21 0x143c2e548fd8966 0x1aa641686a891ff 0x1a36378861d0d19) (w 0xc042f446f18696 0x164a480c5a7105b 0x11142de490387ee 0x208c0788464920b)))) (q (q (q (w 0x242603b873a920f 0x16f2379c6f30dc5 0xa8c2de490b8536 0x1b82486c5eb0bca) (w 0x2446338890f8e2a 0xb9a2cdc59b0ac9 0x196411049138c42 0x1b8647886e08cb3)) (q (w 0x1ac2478c4490bd5 0x16a43eb46b18e1a 0x245e20084e8922b 0x1d021cfc39f0155) (w 0x8ec48cc7870472 0x1cb448c491b842a 0x23fe2f888fe9233 0xd7a48ec5450bbd))) (q (q (w 0x11b423383710916 0x24861c98380923f 0x11aa491c46d08ce 0x10a2492c48f06e2) (w 0x11ac236843b000e 0x15142c849278062 0x1b5638486d49253 0x11b2495c3130ec9)) (q (w 0xd7a016c02d0062 0x2fc233492d8886 0x24c6222835e925f 0xd7a499c05b075d) (w 0x11b249ac48b091e 0x127c1af493786f6 0x24ee13482b69273 0x13da16dc18d05b5))))) (q (q (q (q (w 0x16fa27bc5410ae2 0x14e22a0c5d30542 0x1b8c2c7821f09fa 0x186430e86ed0cb6) (w 0x19ec33e86810c46 0x17c4189854505d6 0x11ec2e4461983b2 0x1f02311c5a90c3b)) (q (w 0xb5233dc7bf09e6 0x10f421442d5838e 0x174c0e6852a8cfb 0x1b8e1fe888c8d03) (w 0xadc446c1c5036d 0x24fe14e8352927b 0x25060c7819104ce 0xd5c00188e90d29))) (q (q (w 0x9ac13988ea8d2b 0x19419b813c91d3 0x119c21e84ea80cb 0x251606384289287) (w 0x251e1a981c705b1 0x10a2205c40b06bd 0x252e23589498876 0x13aa4a6c02b08da)) (q (w 0x12944a7c4ef077a 0x17924a8c35906ba 0xc8c17d49538aca 0x2206440818a92ab) (w 0x255e276839909d5 0x1df24acc4450bc9 0x24642b687350472 0x24661fb84e08efb)))) (q (q (q (w 0xd2237ac6cb0de9 0x7342e9486990d2 0x1de403b872e92b7 0x134406f81508ef3) (w 0x61420484ec92bb 0x17cc41885c892bf 0x1372418c5a90b93 0x21e417549619066)) (q (w 0x2596248846692c7 0x259e155889502a9 0x25a62fd831b068d 0x13a4275817b082d) (w 0x159a4b5c35d06b6 0x151429b45678786 0x941cb803a92db 0xd7a4b8c1cb12df))) (q (q (w 0x24e24b9c4a1093a 0x101c20549398936 0xa6c15182f6880f 0x102e31984e08547) (w 0x1d1a319c11b02a1 0xea4bac72902ba 0x7e05580a7003e 0x1b224bbc1cb0071)) (q (w 0xfd42c646c98dea 0x225415546f58a22 0x115c4488154912b 0x3b444981509123) (w 0x25e61f384e09127 0x11642f987250d75 0x25ee38f85f28e4b 0x1c7a4bec4b312c1))))))) (q (q (q (q (q (q (w 0x1c4e2f987130e2a 0x1a741ab471f8bb2 0x25fe38885da8d3b 0x174a4c0c1831109) (w 0x20bc26d49838b32 0x1b2c35d471b8e36 0x1c9607687248d77 0xbb4417c6210e4d)) (q (w 0x1a4c33c49858be6 0x17cc15587270cf3 0x118c0178466930f 0x262633c82ae805f) (w 0x262e017838108c5 0x1a024c6c46f08c5 0x1244274498f8922 0x264e41e88269323))) (q (q (w 0x17ca4cac0ed02a1 0x143c28048419082 0x1a6634c8356932f 0x11a2290c5210ba5) (w 0x1a6c1ab499986c2 0x15560ff85548d37 0x140428381bf0a3d 0x266e248898a837f)) (q (w 0x17ca38dc71b0be5 0x3b4155482f905e 0x20be41782e8933b 0x267e11683e30b25) (w 0x2686276844309dd 0x204a4d1c32505f1 0xde4231481386c6 0x269e03c8152934b)))) (q (q (q (w 0x209a4d4c36107ad 0x181c41248278bfa 0x1236078848c904b 0x21823bec3410ef9) (w 0x180c48c48618bfa 0x25ae25d896a9233 0xa4d5c60110b9 0x185400146138c26)) (q (w 0x183630680028c2b 0xa307c60f0005 0x189c02540038c22 0x184631f818a8097) (w 0x62a313c6410315 0x19140c5463f8c86 0x62e323818a8c83 0x17ca1abc69706ad))) (q (q (w 0x1c8c2f946438e4e 0x12e38a804a8be7 0x18ba316c7090c59 0x1a4c314462f8d96) (w 0x191638686ce8c53 0x192a323c70d0d3d 0x1c34328464b8e1a 0x194e38786528ca3)) (q (w 0x1832349c70f0d49 0x1c3c313460d8e1e 0xd5e38783568c4f 0x18fa307c7030c1d) (w 0x1c0c34c463f8e06 0xe37580028d2f 0x1ad2320c6eb0c81 0x1b0c30946998d86))))) (q (q (q (q (w 0x1a6e361869a8c27 0x242a30ac6870c29 0xefc2cd4687887e 0x1a7e2fd885e8b37) (w 0x1c92352c4d11329 0xeec27446b589a2 0x1b2e415883e8d87 0xd1a014c029056d)) (q (w 0x145c44046cf860e 0x1640f946eb8a2a 0x1c061893c8e07 0xbe402c81268e13) (w 0xbe410181f28e1b 0x20ac344470f85fe 0x1c8e42085908e2b 0x1c962f482110ac9))) (q (q (w 0xd4a393c3190c2d 0x1c541a5483f866e 0x242e0bd84ec90bf 0x172a4cac4bf0812) (w 0x17aa345c34b0d16 0x151439149ad864e 0x3dc07c800a8e47 0x26c631e895c935f)) (q (w 0x5424d9c37d08d9 0xd4a4dac84d0c3e 0xb3c0c949b78602 0xd1a4ddc2cb1373) (w 0x151438f47158e2a 0x26fe06b89b4937b 0x167a4e0c0d708d5 0x1a6c36e49c38b4e)))) (q (q (q (w 0x37c0b188908dbb 0x185436f489188f6 0x18f631e89a6938b 0x22024e3c16312b9) (w 0x16822a8c5510a9e 0xc8c1a949c984d2 0x21042c649cb84b2 0x273e06f88d0939b)) (q (w 0x16dc392c7250bc9 0x274e20d846693a3 0x164a4eac3091035 0x1c22346c34b0d1a) (w 0x8b41a947098192 0x1c6e1f4871a93af 0xd7a4ecc6150d45 0x1ba2261c4c3098a))) (q (q (w 0x110c4ac44c58c2e 0x15142ec4959921a 0x118c061842893b7 0x1b9c2a949dd88d6) (w 0x277e13183528aa7 0x27861db83b307a5 0x1afe34b86bf096d 0x16842cf80bb0845)) (q (w 0x2796199819293c7 0xf5c1e980430755 0x26ce07c89b287a7 0x16342c983b90aa9) (w 0xd8423545558a1e 0xecc29b49e78a02 0x16a44ed49e98772 0xbfc19781f293b7)))))) (q (q (q (q (q (w 0x27b614c828893d7 0xaaa4f7c2ff05f6 0x49417d49f184d2 0x101c27649f383de) (w 0xbe4100870293eb 0xc8c0f482fa93ef 0x27d424584ea93f3 0xd6c1c889dc93f7)) (q (w 0xd6c1b989dc93fb 0x274e06b89d286e7 0x27fe134841b0b45 0x24062e48901068d) (w 0x11aa500c83309bd 0x15742f2437586ea 0xadc14b828a9407 0x1084072845a940b))) (q (q (w 0x116e224854081cb 0x281e1ad85270a81 0x282604d810502a9 0x17aa505c309068d) (w 0xa22506c55b065e 0x283e17b82fb018a 0x28461ad839b0a81 0x1fc04286150d4d)) (q (w 0xd8c07283d707a6 0x1c8437d859e87a7 0xada50ac4f31427 0x286607b8a178506) (w 0x286e2ad833d0bd5 0x16fe295818f0b7d 0x17a250ec25b0b39 0x3740a84a1f8422)))) (q (q (q (w 0x288e2af85e69443 0x91e12386270cc9 0x19961ad85b70d01 0x167c2d282910b69) (w 0x289e2ad85e6944b 0xbe24e8c9d106bd 0x1b242c84a298182 0xd6c1b889dc8d93)) (q (w 0xd5e1ab86a09457 0x1a8619c83350325 0x185a516c35b098d 0x140a517c23f0486) (w 0x552518c5170336 0x95c4444a3381da 0x28de1938353146b 0x14f251cc66b04f5))) (q (q (w 0x15744864a3b83ba 0x157c0c9490d86ba 0x28fe1ae8564947b 0x13842e5858b0695) (w 0x20ac437881f0d12 0x221a2c5c84d0e42 0x13bc2768a41893e 0x291606e89669487)) (q (w 0xbaa523c5e10ba5 0xfe449c4a498c42 0x293610685e69497 0x2462527c2a10bcd) (w 0x3f2364c3f70d92 0x16c42a840fd817e 0xdec23545b18b66 0x26a64d4846a8b67))))) (q (q (q (q (w 0x15422efc3130bbd 0x1e7a2a8c5190a36 0x47c30a4a518b52 0xc5c1a34a53823a) (w 0x8bc11a861094ab 0x12fc25d835e94af 0x296e181834694b3 0x297611782350315)) (q (w 0x297e17d829905fd 0x22fa530c4b90bd5 0x22cc1ea48bf81be 0x298e20184ec9167) (w 0x1d8241fc257107d 0x7244b74a6582b6 0x2792051c0a3014e 0x143c34540a7866e))) (q (q (w 0xe8400f41c98476 0x2a0e7c0ab039e 0xac23543a1811a 0xc8c19081928d17) (w 0xbec06282f692df 0x235c41b891c93cb 0x116c2e948378626 0x15042df868088b7)) (q (w 0x235e14d82888b7f 0x163c28182170a71 0x17c446a86d70de6 0x24a40ec865894cf) (w 0x29a60fd88ea8cb3 0xbaa535c2750551 0x7643fa42eb91e6 0x24dc21d846a91e7)))) (q (q (q (w 0x101439d4a6d86f6 0x101611d82390fee 0x2812479c8f30f55 0x6644754a6f911a) (w 0x13cc2cf4a718342 0x29d611e873094e7 0x87a1abc35706d5 0xe542354a778cc6)) (q (w 0x85c1734a79873a 0x67c27a4a7b8552 0x119c015892094fb 0x16a42e3402b88da) (w 0x29fe25384669243 0x1fca4f5c9eb05f1 0xc341734a81833e 0x12ec3714a8384d6))) (q (q (w 0x15842f54a8589de 0x2a265258a42950f 0x1faa49dc1951275 0x19340d44a8b89e6) (w 0xe4c1c14a8d8c1a 0x17c03088ea8707 0x18627985a080bf 0x2a3e04480770e69)) (q (w 0x164a548c36307ad 0x2244684a9387da 0x2a065408796952b 0x180c1f488b309c1) (w 0x1ef40b587329167 0x2a660b38752952f 0x2a6e3d2811b0ecd 0x2a763d8811b0ee5)))))))) (q (q (q (q (q (q (q (w 0x2a5a54fc4b309b9 0x3b44b3485b90b6 0x2a861f483d4952f 0x190a551c23b0f6d) (w 0x2a9618489139226 0x195a553c0890f6d 0x2aae0ef8aa98c26 0x6e611585790371)) (q (w 0xbd2556c28905f1 0x11242de4aaf8512 0x2ace2f58ab18bce 0x1ee255ac1e50325) (w 0xbda55bc7bf06c6 0x2ac45064ab9853a 0x283a558c32f0ab6 0x23c42de4abb865e))) (q (q (w 0xf0c2b7856491e3 0x219c2f485e703e6 0x142c2b884f8957b 0xe041ad8428957f) (w 0xa5c55c4ac188d6 0x71c0e2822a9573 0x16ee47885ba9587 0x23c61f583f70fa5)) (q (w 0x1d1a560c9491581 0x1d4a562c775090e 0x14b2563c7ef090e 0x3241454ac994f2) (w 0x2b360d78a049597 0x12fc27683c10289 0x2b4656181b8959f 0xd7a569c1af056d)))) (q (q (q (w 0x10a453f4ad5884a 0x2ab253fc35906ba 0x12cc3f84aad91ce 0x16a43a24ad78ed6) (w 0x129c22185e895b3 0x129e2368393120a 0x2b6e275894f0991 0x1ba56ec4f30f31)) (q (w 0xf0605080a90782 0xbda1e1c3c30ac9 0xa0417a4adf8656 0x92c12781930642) (w 0x11bc2774227844e 0xd641ad84c895c3 0x2b5e56b87e695c7 0x17a2571cae312ad))) (q (q (w 0x13aa1e1c5e70786 0x2b9e2548ae588de 0x2ba6233802f01f5 0x9440d6808f0455) (w 0x1024206835e835b 0xef444384c684a3 0x137a575c4490986 0x143c2c74aed87d2)) (q (w 0x1672578c23b15df 0x2bac2f54af38a4e 0x15ac2964aeb8bce 0x101c274452d8b3a) (w 0x2bde44385e895eb 0x10a44ee80070701 0x17dc2a289cc95f3 0x2bee1ce852e939b))))) (q (q (q (q (w 0x14e257ec5d1039a 0x21cc1114aff83b2 0x1fec2ff880e90e7 0x20ec2f948b7916e) (w 0x11ec3a5483b89e6 0x11ec3a44b018f66 0x11ec3aa4b038f3e 0x11e43fc4b0588ee)) (q (w 0x1d42583cb050eba 0x2b2a3edc7db090e 0xd7420b4acb8536 0x1f6c3f14b0986b6) (w 0xe544c54b07960e 0x10fc2144b0b88c6 0x12e42b285ee961b 0x25cc4384b0f86ba))) (q (q (w 0x56c5104b1186b2 0x2c4e16581929443 0x2c5622c83630fd1 0x64a58bc3970071) (w 0x9740c94b1984b2 0x122c3714b1b84ae 0x24d42774b1d89da 0x2c860448790963f)) (q (w 0x19f22cdc20d0b35 0x2c143ed4b23818e 0x24a62fb89288fb7 0x247238ec5f50e39) (w 0x3e4569491d8bee 0x269e26989a695a7 0x3924fec39913f9 0x17d452a40e589a2)))) (q (q (q (w 0x28ce2688a3294ab 0x2ac2576c60315d9 0x17f45784ab18322 0x20de2fb883695e3) (w 0x20c24c9c5fd1325 0x180c38d48318bea 0x224626888908e37 0x22fa364c6030d91)) (q (w 0x13444d848bf89a2 0xf4e26983d29363 0x2a8237ac6030de9 0x132c5764aa18996) (w 0x276e2fe89da95db 0x212a459c4cb1165 0x132c38d484b8c0a 0x27562fd89d48e37))) (q (q (w 0x722552c5fb1549 0x17dc32c41c98c0a 0x15562fe85548cb3 0x140a582c2070ac9) (w 0xae40c94b2589e6 0x1412594c2bd164f 0x143c407450586c6 0x105c2744b2b9006)) (q (w 0x2cb61ad835d087a 0x1f320d2c64d0349 0x1c72597c73b07da 0x143c4034b318626) (w 0xae44514b338ffa 0x1b262a286c8966b 0x119a59bc5a90fc9 0x1c0934b39887e)))))) (q (q (q (q (q (w 0x234c38182f89677 0x17aa59ec3210322 0x16ec5114b3f8abe 0x12fc49a4a238abe) (w 0x2d0e2878a929683 0x2d1611582b105ed 0x20325a3c27d0325 0x19043424b498b52)) (q (w 0xbec02d81268c83 0x13cc4cb468593ca 0x2d3622485be9697 0x18525a7c50f0b8d) (w 0x185a08bc119022e 0xbd25a8c69d0b5e 0x17a25a9c3250246 0x24b2343c6871646))) (q (q (w 0xe4e233846d0726 0x283a496c3ed1251 0x28fc2de4b559572 0xa8451fc3c31566) (w 0x8345594b578786 0x1c4c38e4b59947e 0x384337471d8bea 0xb140c9466f88f6)) (q (w 0xcac17c4b5b8576 0x2d760f289e48657 0x2d7e3e7819f0f21 0x54c5b0c11b0ed5) (w 0x2d96331885896c7 0x17925b3c4f30fd1 0x101a271c5d309c6 0x138e2ce84e30b6e)))) (q (q (q (w 0x17445b4c88709d5 0xd341a784e30a4e 0x17342938af689c7 0xd442cb84ee8ba3) (w 0xd4c273859c8b2f 0x179c2e785eb0b2e 0x2bd2271c4e30ba2 0x24e42e985b70bc2)) (q (w 0x13c22cbc4e30aba 0x166457b8887069e 0x24e42cb85cd0a4e 0x28f2271c4e30aba) (w 0xaa2278c2cf0596 0x13cc0cf8aff1222 0xc9c17b455d84ea 0xed421986dc8b2f))) (q (q (w 0x16841c581c30a3e 0x140c283853d0b4a 0x13cc0ec855d043e 0x19d437986d71116) (w 0x9d415486710df2 0xc9c2f34599833e 0x19c62b7877e8ba3 0x1b763a88a450f25)) (q (w 0x244642b8a970f29 0x2a3c4fe82690dba 0x5e409c841505f2 0x215c16882c1098e) (w 0x5642db867109c6 0x16741de856d1396 0x96419c85e70b9a 0xab236ec4f11376))))) (q (q (q (q (w 0x9b430d87ad14e2 0x259c31b827504ee 0x3743a84a3d82aa 0x1e5451e8af781da) (w 0x277410981f5007a 0x62454783910276 0x8540fb8857082a 0x131a01ec159077a)) (q (w 0xef41a9803d02f2 0x15a42ce856b0ada 0x179c2e685cf0b6e 0x96427182d10582) (w 0x19c427889bb0672 0x7643cd403d8dba 0xf42f5413b8f1a 0xf627889bb0672))) (q (q (w 0x1b20fac5ff1401 0x1b60a28141009e 0x20d220ac29f0325 0x134c1eb44c78bfe) (w 0x1d2c06f87a687af 0x1d2406f879289c7 0x3743ab44f195ee 0x59c39d46dd833e)) (q (w 0x67c535479382c6 0x2bde30d8a6a947b 0x37403b819f1195 0x2dae3a587310f5a) (w 0x200253bca770c85 0x190a5b6c79f033e 0x17dc2f94b6596ca 0xd8c04483d896df)))) (q (q (q (w 0x2dce07682ac96e3 0x88c10f804114d1 0x2dd608d8a2094d3 0x1bc611d86f115e1) (w 0x1f32578c23b0691 0x5943aa4b778112 0x2dee03e861296f3 0x2df648d872d0f85)) (q (w 0x25ca132c1c704c9 0x5943ab4b7f897e 0x2e0e12983529703 0x12925c2c0c108cd) (w 0x95c1a94445888a 0xb6e0c882da970f 0x2e262fb83ed0e45 0x1a6a5c5c07702a5))) (q (q (w 0x16a42ed4b8d8956 0x1c9e18b8726971f 0x2e4625784ab0d39 0x2e324bcc48312f1) (w 0x15145c74b8d895e 0x88400a81a8971f 0xa0417c4015843e 0x69e00c81a69727)) (q (w 0x56308864b0029 0x2e425cac6f30a71 0x1a8c1b74b978c2a 0x2cdc4c9436f8c2a) (w 0x2e6e08f86089733 0x2dba2a9c63f0aa5 0x190a5cec545172a 0x5b438a4a499492))))))) (q (q (q (q (q (q (w 0x100c27744cd899a 0x13ac25d8250973f 0x26544b98ba189de 0x2e9619b88a69747) (w 0x2e9e0ba82c906a6 0x2e9c5d4c2c91145 0x2eae0ca822a974f 0x25ca5d6c0e90c11)) (q (w 0xa5c0c94baf87f2 0x2ece105813c9763 0x18422dac4330b69 0x126c2754bb58c96) (w 0x2c1c2e4449b93ea 0x111c0a24bb790ae 0x13b424e8250888f 0x9d44174bb989d6))) (q (q (w 0x2eee2fe8b4e905f 0x21de31a88771161 0x147a458c23b13a9 0x2ef628185070716) (w 0x26120e7c1cf0b39 0xaba5dfc11d04e6 0x23aa5e0c225029a 0x2f040ce8bc3832e)) (q (w 0x2614173811f0622 0x19e43318a83177e 0x2e6a188c6430c42 0x2e6e3088a83823a) (w 0x23a25d6c0e31759 0x7644894bbf832e 0x16c611b85b09227 0x12fc371893909dd)))) (q (q (q (w 0x12fc49c4bc58976 0xd125e3c4ed09de 0x16d42d24bc98d12 0x1c0427a85b58b42) (w 0x191630886170c8a 0x62c27a85ad0b41 0x20c5bd44f58da2 0x13d630984f496f7)) (q (w 0x298a485c4111215 0x11bc2744bcb830a 0x2f3e2e784ea979b 0x52266c6070999) (w 0x96c0c9401583b2 0x13cc5ce426184c2 0xa8414e85e6973b 0x2f4e254896097a3))) (q (q (w 0x155a5eac82b1355 0xed42ab44c5898a 0x2f6611d881a97af 0x185c1da86e90aad) (w 0x210a5edcaff0a7a 0x1b7c5de48438a1e 0x13aa5efc61717bb 0x10344434be19272)) (q (w 0x2ee60c08bb897c7 0x2f9625d8407178d 0xbae0ec82eb10b1 0x1dda5f3cb870325) (w 0x11dc3f74be98b52 0x20a641484e097d7 0x48630786310241 0x18c60aa884f0449))))) (q (q (q (q (w 0x213e4198ad709b9 0x1a925f6c0770e71 0x1e525f7c0ed112a 0x190418f4bf181da) (w 0x19061fb880c863f 0x8925f9c36311f5 0x1e44684bf5808a 0x2fe603b88d097ef)) (q (w 0x23425fdc5f90fe1 0xfa43a04bfd97da 0x1f52478c8f10e6a 0x1a2446e4bff952a) (w 0x17dc3fb4c019056 0x13841f587ca9807 0x301e0448154980b 0x10c435f4c0981be))) (q (q (w 0x303608b869c9817 0x1d02607c6a50f29 0x67c44d4c1180ee 0x240f989e49137) (w 0x30561f488349827 0x2cfa60bc8f11069 0xa8c1444c19865e 0x306e11d8aa68547)) (q (w 0x54a60ec1910511 0x1540934c1f908e 0x308e30486e49843 0x12b625884ad0d39) (w 0x12c617d89e5024d 0x26d2612c31b0e39 0x21cc5484c278236 0x2a6c4da4873833e)))) (q (q (q (w 0xcf459f4c29952a 0x30ae1718220967f 0x2dca5f8cbf10fb1 0x1459d4c2d8c36) (w 0x64c5a3832a9677 0x14003812c985f 0x30ce18082129863 0x4fa61ac3010e29)) (q (w 0x23e4403406980d2 0x30de348834a91f3 0x892472c82b11c9 0x8040c948999132) (w 0x15462a885929873 0x2f62339c673055d 0x67c2824bd98c0a 0x110c22581128a0b))) (q (q (w 0x1f442a287d29877 0x29ee13a8a7a987b 0xaba61fc0c705f1 0x147a620c2f704d2) (w 0x107434a451f938a 0xe941f381a1083b 0x39441d8455074e 0xd8c23b8b711522)) (q (w 0x1c8435c85f30d56 0x27160b08764874b 0x2c92621c1610ec5 0x180c3f64c45833e) (w 0x312619c8a22988f 0xc8c0c94c4b8326 0x2fee5fd87e6989b 0x201a627c11b02a5)))))) (q (q (q (q (q (w 0x31464048805007a 0x1dac044816116c5 0x201a629c7a90f96 0x31563fe8805169e) (w 0x1eb43d88b4f0f65 0x1a8440a819298af 0x5840b5872a98b3 0x64419a83c298b7)) (q (w 0x317e0bf835298bb 0x318630185f91019 0x318e3d881d91009 0x882632c2570325) (w 0x6441334c678112 0x2243d2418f831e 0x31ae0448a9a98d3 0x2e9253aca750f61))) (q (q (w 0x12cc5764c6d8592 0x31c60ae876c98df 0x8f4398811b0e55 0x21643f54c73953a) (w 0x27c607689f098eb 0x2c6c63bcc4d06a5 0x31ee1918b8698f3 0x31f60b681670e99)) (q (w 0x2c9a63fcbf90e6d 0x32061a9825704ba 0x320e3b58c270f51 0x320c642c0df0ea5) (w 0x59c0b087469907 0x30241f4840a990f 0x1d3c24387d48817 0x322e1f487ec9913)))) (q (q (q (w 0x164c111851b1519 0x121c3d94a8d847a 0x211c3148a08991b 0x1d7c243880e9413) (w 0x324626a884e991f 0x2342646cc8d0e95 0x12cc3ba4c93951e 0x1d9c25987d6992b)) (q (w 0x326603b8154992f 0x326e40684b30ee5 0x327639c89190fd9 0x326264acc95101d) (w 0x1dc3944c9981be 0x1cda64fc15312ba 0x20cc64e4ca19716 0x1d1c637875a993b))) (q (q (w 0x32241f4881c98df 0x328e26a84dd09be 0x32960b581670e51 0xf52653cc3d0fad) (w 0x1772654c7cb151e 0x17763f287e3166e 0x352655c1bd0351 0x112e09e81430896)) (q (w 0x1f4041811d172d 0x102c3f64b9787ea 0x23445cb88348817 0x1ea42b687ed136a) (w 0x59c06f8a950f96 0x1fb411e86c8972f 0x1fc2364c7390fd6 0x11e40b38961172e))))) (q (q (q (q (w 0x31260c88c48972f 0x32b60b38a950f95 0x302c22b4caf81be 0x4bc35c83b707ea) (w 0x258439088350fda 0x1754657856d1906 0x11e40b38101172e 0x264c3f44b9781be)) (q (w 0x1fc43f785770b52 0xb04657856d0fda 0x31245934c0b88f2 0x102c3e54c83807a) (w 0x2c12205c47902ce 0xbe44d68b470ac2 0x258408a84a9115a 0x320c2058573136a))) (q (q (w 0x59c5cb8c0b064e 0x102e15e80df08f2 0x2c160aa8c6b02a1 0x1dc1fb823d0cb1) (w 0x2e5e11e87ec8cb3 0x2b1c6024c0b8e72 0xd445d94c058e72 0x1b243204bb3866e)) (q (w 0x1d0a320c4e10e72 0x121c40e88070cb2 0x20fa364cc8d191e 0x8f439c483f82f2) (w 0x2fb65f6815498d7 0x2ff2641c83f0325 0x20fc4274bfd82ce 0x2ff456384d50326)))) (q (q (q (w 0x35c0b381010572 0x1354364484f8582 0xfa464d46c98202 0x326e583883097fb) (w 0x248a657c7e50fc6 0x3242b58cb18ada 0x32ce50282b7000e 0x6da4a5c94b0059)) (q (w 0x32bc659856b124e 0x213c16084d5042a 0x3272493c1010816 0x119c2378c91107e) (w 0x9fc0648193195e 0xb0426a8a05056e 0x4040b3840b109e 0x2e643ee4c91924e))) (q (q (w 0x2e663f18b070fc2 0x325a64ec8311019 0x32ce26e84e107d2 0x13746598c9d1929) (w 0x22ce04488b29967 0x1c018894b1731 0x8546488571036e 0x102c42782c109aa)) (q (w 0x305a0dbc9270202 0xb0449381b70d92 0x121c64a484f82ce 0x20fc4198ca31966) (w 0x59c16082b90326 0x15dc42789270202 0x201c32c880a909f 0x19663d9880f0e86))))))))) (q (q (q (q (q (q (q (q (w 0x20d42e483f715b1 0xb043648659193a 0x196649381b702ce 0x172c5f484b31655) (w 0x1b26390881f0b92 0x252e3da81d91011 0x137464a86c91939 0x325441b88068d93)) (q (w 0x121c40e8ac50236 0x20cc3648c8d191e 0x196415c8193107e 0xb0449381b7109e) (w 0x6de0b3810109aa 0x1a7232cca950fa5 0xfbe1f783f508fe 0x201c47c8b9d1015))) (q (q (w 0x29ba41bc80f1002 0xc63848a050062 0x6da427c46708d6 0x20cc60241b7857a) (w 0x2a5448a85c8924f 0xb040b380d717fe 0x325441f874294df 0x1f5441a896107d6)) (q (w 0x2a3c41f8c969733 0xbec08a81530112 0xf8c30f859d040e 0x2e642638961109a) (w 0x64c56482590646 0x135453782b9195e 0xb0420581670202 0x6de2b681b70ad6)))) (q (q (q (w 0x1f2404483e91051 0x9f459e44c78fc2 0x29be04487ca9053 0x2bf42854ac982aa) (w 0x20fc4198cb295fb 0xb0415c8193124e 0x20ce0db810102ce 0x202a2b1ca7f0ac5)) (q (w 0x15dc4194927993a 0x64c41f86c8967b 0xb04426886f0572 0x15cc426886f0c82) (w 0x59c0db8b3d1066 0x40456341b7857a 0x6de0db86418582 0xae415e803d1895))) (q (q (w 0x882419c1b70d93 0x198c32782251956 0x13841d386cd0c26 0x76404483e91166) (w 0x1f7c3e480d901b6 0x59c3f084c70f4e 0x138652683c2898f 0x2392327c339144d)) (q (w 0x117c57e48b38a1e 0x15dc06b8cac944f 0x1f8460a87c8949b 0x159421e85ee95fb) (w 0x29fc2148191066a 0xa2e0648acb0516 0x14244828bd30bd1 0x15c426a828b056e))))) (q (q (q (q (w 0x129c233428b8672 0xaf40c983390516 0xa9426382b90582 0x102c0b3810109aa) (w 0x6dc2b884fb1066 0xa2e3208577149a 0xce42ad85bb0c9d 0x23c441f8c52894f)) (q (w 0x64c42688350c3e 0x26a2263c2b9057a 0xfa442680d70d5a 0x2c1c6448089152a) (w 0xb0423784d5103a 0x20cc0b38101098e 0x23440418a52898f 0x106c23380d7136a))) (q (q (w 0x1a6c34e86ff144a 0x1be457f853d076a 0x201c4bd84f3121e 0x2c1c646881911f2) (w 0x2ce42de45098ae6 0x22cc3f44565920a 0xb043f787ed0b77 0x121424385088c83)) (q (w 0xb04320846f08fe 0x135410a828b098e 0x6dc2ea81670202 0xe4c2f4428b9066) (w 0x1a1c57e84c78aca 0x81c17b88ad0566 0xb0451f8ab30ac2 0x8542b88829064e)))) (q (q (q (w 0xacc34384668a13 0x2c1c10382f7115a 0x19061608a3f1566 0x15c4414850908de) (w 0x142619384d5042a 0x2ca2327c2bd0325 0xb0410a857d1562 0x102c0b381010a12)) (q (w 0x14260db828b1066 0x1f743f088b30fc5 0x22b41598687098e 0x2acc2b0820705ee) (w 0x15cc41482c1147e 0x1bfe10a8577064e 0x11bc2b988290c81 0xa2c19385090dfe))) (q (q (w 0x85420581b71066 0xbaa080c10109aa 0x99a0dbc077047a 0x15442c8428b841a) (w 0x102e03b8c4e85d7 0x1cfc3a0854515dd 0x2d2403045098e8a 0x2e3c3fe4551900a)) (q (w 0x1c72320c7ff1006 0x18cc3b546ff8626 0x26a62d486ca9067 0x24a2432c8650441) (w 0xafc3a94a4d9072 0x24743f641018202 0x205619b881494ff 0x2df2499c3bb1265)))))) (q (q (q (q (q (w 0x133c5484ab1842a 0x2b2e01e8c489523 0x2dc2253c191094d 0x132c4bc4afd899e) (w 0x23f62fc88fc8997 0x288a4bcc5fd15dd 0x10ec5964a238322 0x2a5e2688a968877)) (q (w 0x3022577c1731745 0x134444944cf899e 0x1b1e2ff86c689a3 0x2a52378c6050de1) (w 0x134c31e489389a6 0x28260b18a088c7b 0x132a175c5f505d5 0xe6450844cb8bfe))) (q (q (w 0x284630088dc8733 0x1c8a42fc60110bd 0x15443ff47238bee 0x2d2430e45519016) (w 0x2a563ad880b0fc2 0x64a596c9790fd9 0x8040f94b39840e 0x2dc62a287f4967b)) (q (w 0x1aa62c986a91521 0x1f325bec1010fcd 0x9ea5ccc0890ada 0x273c3af4b9d863a) (w 0x2e8e56c85a900ee 0x2f4e3ad8c990e81 0x1d1c4e7c077139d 0x4d42ed4bff8e56)))) (q (q (q (w 0x1d62604c54513b6 0x1fc260bc73f139e 0x327c5ff8c171812 0x1c444238ba317a6) (w 0x1d5a60bc82b0c86 0x264c2b8873d139e 0x190c5d1884717a6 0x20c43f24bd3982e)) (q (w 0x273c3f14bd397a6 0x2f4c4e7c7430eba 0x305e23d875297a7 0x36c1f98c0d1941) (w 0x190c63f8a09108e 0x12042448077047a 0x1d443b487370fc2 0x28264e78bd3182e))) (q (q (w 0x2e8e60b8ba30b91 0x12d42d18b9d0bb9 0x1adc34e866d0846 0x46408d81170c26) (w 0x1bec24084891942 0x36c06c861f0e22 0x213441587211062 0x1da439b807711a2)) (q (w 0x2e8c3a887e5166e 0x60c4e7866d854a 0x5645be817d030a 0x22b415e8b388e6f) (w 0x1da61938ab30ea3 0x46c2718bf90e61 0x1f6464f8bff09c7 0x1d425cec84d0c3e))))) (q (q (q (q (w 0x213430f8c9f022a 0xc9c15c8ab30572 0x61439b81590fb2 0x327a39bcb7d0306) (w 0x21345ff861f09c6 0x60c39b8b9c89c7 0x5645be817d030a 0x1d4606f86328e6f)) (q (w 0x25e239bc2c10e6d 0x2c9a420c5451082 0x12924bcc2bd1396 0x20c2252c4ef1342) (w 0xc04573c71d15ce 0xeb25cec22d06a6 0x1e9a1d6c4f70ae6 0xe7425247a79602))) (q (q (w 0x2d4a1cec4ef0b3a 0x20c459544a58506 0x58c4e74b5391ca 0x1d7a4e7c7430eba) (w 0x2cdc56c8831138e 0x129422581150b92 0x13b44d0846f0992 0x187c15c895109de)) (q (w 0x58c39f49a1909a 0x1fc439189c78eb2 0x2b8c50484170ae6 0x13aa4a8c3e312a2) (w 0x78a223c4bb088e 0x124299864d0ca6 0x8841118ca90352 0x3422386e3151e)))) (q (q (q (w 0x2544252844b10fa 0x164c2c8851b0a1e 0x8044e789a107c6 0x85413381f70416) (w 0xae415e82dd054a 0x222c3768353045a 0x1c1454a85f30d56 0x1cdc08087e71056)) (q (w 0xae415e835318ca 0x58c3a9400d8e6e 0x58c39545338e72 0xc8c190864e8c9b) (w 0x2b5c38e400d801a 0x32329c7f90ff6 0xf8c175400d857e 0x2c04239830d09de))) (q (q (w 0x1fc44188ae708de 0x64c12b89cf0fb2 0xaf415c822d152a 0x1f9c006873706a6) (w 0x20ac38286ed0202 0xc0457387f0801b 0x1f9c39b800d0fde 0x1dda006c2bf0202)) (q (w 0x56c3b942eb82b6 0x11ce0ad8632861b 0x1fea4a8c97309dd 0x324d0c7f91936) (w 0x2c9a504c73712f2 0x2b9e15e835304b2 0x19364ba815b0c99 0xaf4053866d8cda))))))) (q (q (q (q (q (q (w 0x98c4e7800d04c6 0x25d639b800d15ce 0x1d743a1816309c5 0xe74208866d0fc6) (w 0x24fc32788150422 0x26845048ae712ea 0x3600687370202 0xe76275849d13e9)) (q (w 0x3616082bf0019 0x165a24ec887112d 0x2d642ad8b39168e 0x143c00a44e39566) (w 0x1fd42d6888b0a36 0x129c5db85f311ca 0x1eac0c98b0703ee 0x17a200ac7f90fee))) (q (q (w 0x1382336c4eb120a 0x129c44bc4b90b7a 0x8b400a866d0326 0x138c1528101057e) (w 0x1cdc15c82bd06a6 0x3415e86a1001a 0x5415e8c58802b 0xb0439b800d0572)) (q (w 0x1d5c5a1874e801b 0xfb454840158e52 0x1f6c40b88e489c7 0x13bc1cf801e8e6f) (w 0x1f7c23d8758803f 0x5600a875a873f 0x1dfa3edc24f0efd 0xa0c00549758af2)))) (q (q (q (w 0x273e5a98c9c9343 0x15e415f87ef160e 0x28e24fac00d0efe 0x11ec3ab4a098006) (w 0x16a43af4a398fba 0x143c2e38b3708f6 0x1c1454a8b531472 0x27d40c18a959056)) (q (w 0x7940388b4495cf 0x37c1a88b2711a2 0x1dfc57387e30eba 0x60c15e8159001a) (w 0xc4c3204ae793ea 0x37c61346419006 0x1f8c3ae87b30eea 0x5f40ac8ae7152a))) (q (q (w 0x1d7a54ac9f50306 0x2a52573c7471662 0x265a54ac00d12ea 0x1d1c31984f308a2) (w 0x1d443b94b3188f6 0xd3c54a4b378eb6 0x193a54ac00d0ce2 0x2d0e49f83530646)) (q (w 0x3454a877f166a 0x316c638873a9747 0x2fe6006877e97a7 0x2ffe0068b350efd) (w 0x1774580847b15cd 0x11bc27584a90e26 0xcdc3f78301139e 0x24fc5d189f50c9e))))) (q (q (q (q (w 0x2a545ff82bf06a6 0x1776006877f0af2 0x17724fac93f0325 0x1dba2eec00d0ce2) (w 0x20d44be883902f2 0x1d5c3a8876e952b 0x1ec23eec7dd0f5a 0x1dd2580c7e1166e)) (q (w 0x1f8c3ae87b30ea2 0x200c54a87f28ea3 0x11dc3f247e382b2 0xcdc44e47e58ff6) (w 0x1fec42087f4913b 0x21063fb87f30ff2 0x16a41f18ae11325 0x1d6a4c9c50f0b26))) (q (q (w 0xbac3af430d861a 0x1baa186c30d1326 0x152c2a887ff051a 0x171c62a85d90e46) (w 0x1fc40fb85a90e3a 0x10f44c58b9f04ce 0x12a45718adb085a 0x11bc27784eb07c6)) (q (w 0x273c38287110df2 0x17741a8882b12f6 0xaf411681011082 0x207c2e3442d8fde) (w 0x16a42c786ef8dde 0x1e0c3c2850f0a8a 0x1e0e3c387890f16 0x13ac25d89fd06bd)))) (q (q (q (w 0x2b3a25dc94f09de 0x8041af84a501aa 0x12ec245848f0326 0x210419282b9057a) (w 0xd443c18101085a 0x1fd206ac5dd045a 0x10b63fb87fb171e 0x1fec2d488170d95)) (q (w 0x54a3c1c7f70d97 0x1cf43b780771812 0x248428785c30ffa 0x187c41587110e0a) (w 0x741ab45c3909a 0x2a4c1f989970a06 0x13cc24484810b26 0x200c3af8b2b0e8a))) (q (q (w 0x20ac37685c31012 0x23422e1c7210daa 0x13cc03b8a1313a6 0x2d2440287ff0e82) (w 0x1cf456c8b4e8f0b 0x11bc3c285c3047a 0x61441589cf0e0a 0x404226878302fa)) (q (w 0x1a9c1d4478382b2 0xfcc0ed81a1022e 0x884111815312da 0x243c445861f0e46) (w 0x213411e8b8900ee 0x1dd43a1897b0be6 0x201c0be818509e6 0x1fe4407880b1002)))))) (q (q (q (q (q (w 0x4042ee81590f06 0x3563bf80d51686 0x10a21f9c15b0ed9 0x1b2c3fc47838876) (w 0x40c4e746cb8fee 0x5641586ed002a 0x1d74081c1630e85 0x4540a98157002a)) (q (w 0x8b4547826713f2 0xaf4640884d0c3e 0x3542b98351069a 0x4544fc8192802b) (w 0x2a3c426861f02a6 0x4043658159030a 0x1c7425484ea8f13 0x1e244b783529327))) (q (q (w 0x15cc15c82bd002a 0x1cf200ac77f01aa 0x84a06ac7ff047a 0xbdc09b82b30ac6) (w 0xd4c0c484a512aa 0x31bc3a7413783ca 0x4dc24381790122 0x273c36285dd0d96)) (q (w 0xd4c0ac81e5168a 0x228c15e81930646 0x24600a882b0572 0x154159868b0129) (w 0xc8c2bd895505ee 0x2d14048818503ca 0x11bc2ee88a306a6 0x64c0f28323139e)))) (q (q (q (w 0x24600a82b9057a 0x55404ac3611381 0x56403884f30a02 0x203440488031656) (w 0x2441258353168a 0x11bc0c9832303ca 0x211c00a85dd139e 0xae439086d50c86)) (q (w 0x36c3074091857a 0x19540a981550162 0x56402481df00e2 0xd4c4b68539168a) (w 0x13cc2a281f703ca 0x201c59a819312de 0x203c40588010eba 0x243c15c82bd0122))) (q (q (w 0xb74321897b108e 0x542ba8015042a 0x20643f14015857e 0x1eb4320876e8093) (w 0xc342e187848123 0x64c25d82570122 0x273c376871108de 0x1dfc08088411056)) (q (w 0x542ee844d1146 0x8b415e82bf0572 0x2cd441b413786a2 0x220209bc015026e) (w 0x12ea0ccc5470332 0x35c239430d82fa 0xc341b08be908d6 0x323c27986cb132e))))) (q (q (q (q (w 0x26a4404875f0f6a 0xafc2ee850f0b8e 0x20ac3828643108e 0x273c23787210daa) (w 0xc340484547802a 0x11bc41587111032 0x152c25a871e8123 0x9bc18686eb0ee6)) (q (w 0x1ec440e85c70902 0x2d24402875b0aa2 0x7dc0488547101a 0x1c1437c846f0326) (w 0x1774415897b139e 0xaf415f82b9002a 0x27a421c8b508123 0x10e618985df0bb6))) (q (q (w 0x62c35885af13c5 0x28044f48b8d114a 0x1fe448c83f708fe 0xd4c3a1815902fa) (w 0x10e43ba8337107e 0x13cc2a285130a22 0x20ac38886c503ee 0x25ec37c8b6f0de6)) (q (w 0x151e2bd87d48873 0x10e44e685010796 0x13cc36b86f30a6e 0x20dc0c98b6f0a8a) (w 0x20043ae87b3100e 0x4dc048880f1016 0x113415c82bf057a 0x1db2048c0150bba)))) (q (q (q (w 0xfdc3944137958a 0x5f402443cb890e 0x10e618986528093 0x14de54e89a70e81) (w 0x158e2d4883d18ad 0x143c4678b8b0e79 0x1b2c0c285a90b8e 0x190c42381590202)) (q (w 0x1dfa2e1c82b0e0a 0x2442e185df8aea 0x16322e1c7ed002a 0x143c2e385930b62) (w 0x16c437f876e8b63 0xf8c2548ae70912 0x40436584ef09d6 0x1c144e7846f057e))) (q (q (w 0x2dbc46a882b0e22 0x177c00a85c30ac6 0x12a438e40918122 0x1dcc27583130b63) (w 0x273c2378091103a 0x170c00a82bf0ac6 0x61429b40158fe2 0x1c14490409182b2)) (q (w 0x12441585378a1e 0x22740c9404982ea 0x12ea2b1c1010efe 0x158c5a986cb08de) (w 0xae42ee80150092 0xd4a024c7ed057a 0x1b2c0be84ef133e 0x64c2378c8f066e)))))))) (q (q (q (q (q (q (q (w 0xae415f82bd0b96 0x2cac41586ed0e0a 0x1fbc00a8049101a 0x10b418e8616802b) (w 0x1bb4388869d10c2 0x20ac2448481096a 0x16a441881f7137a 0x1db43aa81930a8a)) (q (w 0x302439540498fea 0xbea18ec73f15b2 0xc7411e822103a2 0x211c3888153022a) (w 0x2a3c321882b0cc6 0x4040248185096b 0xafc15c857702b2 0x2a32024c34f057a))) (q (q (w 0x1bb406c80db0232 0x234431e83ed0cc6 0x2243a286431056 0x1ddc3eb875f030a) (w 0x1dfc08080490ff6 0x56427d82a5057e 0x1fb400a85710aee 0x10b2024c0150af2)) (q (w 0x1db43d583130e26 0x10e43d541198ff6 0x1d62216c7fb0eda 0x2e24418809b020a) (w 0x31cc54d831d07da 0x211c314871102a6 0x324c54786431056 0x41608d863c8137)))) (q (q (q (w 0x1ed43bb87d70e8a 0x15c404dc5770136 0x40415f842d030a 0x1240ac80150efe) (w 0x1263f680150af2 0x193463b834d0969 0x13bc4318416863b 0x196423780d7129e)) (q (w 0x1fc2216c7f7124e 0xae4326842d063a 0x1dfc08082bd057e 0x5402485710aee) (w 0xae40248c790bba 0x26c216431d857a 0x250a04dc5770c9a 0x10262048251126a))) (q (q (w 0x102415a8a271325 0xc0419f820f003e 0xafc15c8c6506a6 0x292215ac4f9057a) (w 0x64c08d8257136e 0xad43da87771296 0x12400a81190136 0x177415e82bf0572)) (q (w 0x15c418e877f0202 0x12600a8579002a 0x1fdc39d88111711 0x1fec04dc7f50f9a) (w 0x5f40bc877f0202 0x1fdc5c4873a8233 0x2a15ac7f50f9a 0xad422384291366))))) (q (q (q (q (w 0x1d140b1863c856b 0x49415a87d70ebe 0x804252844b022a 0xae415f82670416) (w 0x4041a9822d057a 0xc942b881190efe 0x15dc15c82bd1906 0x46602480150bba)) (q (w 0x74c172851b09e9 0x8840a985c703ae 0x1be406d80d910b2 0x234433188470e0a) (w 0x16a4321882b12f6 0x1cec4088077056b 0x1eac3fd87f70eaa 0x5640be817902ea))) (q (q (w 0x404024801509f6 0x1e9218ec1190efe 0x10e63d787311712 0xad65b282b50eb1) (w 0x10e415a8b65138d 0x10b215acb9d151e 0x10b63ad874102c6 0x1dfc08082b50135)) (q (w 0x1d1411e8b648137 0x10b404d88090f6a 0x40427d8577151e 0xc7415f877f0bba) (w 0x542b880150232 0x26c41f8b268137 0x52024c049057a 0x563f780490af2)))) (q (q (q (w 0x1263c581010ff5 0x106c2d1826905f1 0x16a4418846f08ce 0x23440a980d7022a) (w 0x5641a7856d151e 0x25ec37c884d0c3e 0x1fc400a85dd0efe 0x119c06b88928137)) (q (w 0x20c42b6846f0f9a 0x13cc37c859f0836 0x1fcc3fa897b0b52 0x614024877f0202) (w 0x17742b481590136 0x26e00a8979002a 0x171c3aa84810dd5 0xed413782bf1062))) (q (q (w 0x2bfc2a685a10a7a 0x1fd42d484f303b2 0x4043d580490fe6 0x1be4487882b0e0a) (w 0x2c12024c77f12f6 0x35c42741198ada 0x187c418846f0232 0x5f408cc77f109a)) (q (w 0x1d12137c1590092 0x9bc3da87770816 0x187c024817d030a 0x15a40ac877f109a) (w 0x12604d85dd002a 0x46c0ad8b9902a5 0x2054593426f8f56 0x1d54137876d056b)))))) (q (q (q (q (q (w 0x40442682bf0c3e 0x462137c015057a 0x16c427641198c9a 0x4644ef84110602) (w 0x17741378015057e 0x46604d877f0092 0x54c044856d0fad 0x1ddc3af811b05d6)) (q (w 0x213430f81190f6a 0x26c3bf82bf002a 0x5402482bd056a 0x15bc00a856b0fde) (w 0x1a1c2634015802a 0x158459c85970566 0x1da451f8ab3031a 0x1fba024c3271052))) (q (q (w 0x2ca204dc7e9165a 0x2fe40248119894e 0x288c593426f802a 0x541378327057a) (w 0x2d6411488d2856b 0x1b1c3f74229864e 0x4e447885e90b4e 0x2c04781890fce)) (q (w 0x1545ae8159160e 0x23c0be8126811f 0x2d745a280550af6 0x2acc0c987691672) (w 0xd4415c82bf057a 0x23e15a8015064e 0x2d1415986870055 0x2acc3b48b390b2e)))) (q (q (q (w 0x15ec11482b9057a 0x2d6209cc575064e 0x4e404783530572 0x5415a8575064e) (w 0x2422047c2b50ade 0x64c3fa885904ae 0x19b209cc22d0f56 0x190c3318139112e)) (q (w 0xd4415c82bd069a 0x23c3bf8101002a 0x140c2d681988273 0x171c240848915fe) (w 0x7dc40b88b309e6 0x1fcc3fc87550fea 0x243c3d581930fee 0x1c8436a881f12f6))) (q (q (w 0x118c1ee84e88333 0x24142de843f0972 0x139451588868453 0xad62be82290bd2) (w 0xae415f82bd0332 0x1dfc0068101002a 0x193a006c34f011e 0x341a982b90672)) (q (w 0x5408c80150272 0x406632864c801b 0x2c043a888b30fb9 0x22cc48c873c8233) (w 0x2c1c426886f0e6e 0x20d41f888808273 0x145428b88ef0b5a 0x4e43ff87f70e82))))) (q (q (q (q (w 0x1c8440f8bb711ca 0x24643a14139960e 0x5e409c880b0ff2 0x2c1c0c981f70232) (w 0x2134437861f02b2 0x6664ec836a8273 0x1e9c1cf8b310fb1 0x2c043a887dd0232)) (q (w 0xafc15e813902fa 0x1c8430f86d50572 0x15d40ac808f109a 0x11dc3fb4119801a) (w 0x193a09cc80b0fc2 0x46415c800d113e 0x227c5944119802a 0xc7645987f285d7))) (q (q (w 0x146c2d685ab1101 0x64c0fb88e50b92 0x258441a83b707ea 0x1fbc15e82b9063a) (w 0x16b4375431d82b2 0x7dc47285c911de 0x20d438283b7164e 0x1ffc3fb882b12c2)) (q (w 0x56415e831d1016 0xc7600a800d05d6 0x279a1a6c2bf0e95 0x1d6431984f301ae) (w 0x231a09bc46f026e 0xd5a1cfc361032a 0x11ac4f480d717ee 0x1ca41b0801d03ea)))) (q (q (q (w 0x5e428085030796 0xafc3ac813709e6 0x564237844d0a1e 0x187c241847d090e) (w 0x1b544bd890f109a 0x121c1a687e90e42 0x3408c8575063a 0x141a09bc7e7011e)) (q (w 0x106c1b085a51276 0x2b1a1a6c46708d6 0x1b541a6835781ea 0x13cc4bd87210df2) (w 0x4dc40088070ff2 0x11bc00681190aea 0xafc40e4137863a 0xf2c09b82ea8797))) (q (q (w 0x4de00a800d063a 0x1d0c08d863d0a8d 0x23c2dd87b30eea 0x6140be8159001a) (w 0x23c3d4431d826e 0x231c06488548797 0x11ac21d83610852 0x15ec41980d708ce)) (q (w 0x2134390861f0daa 0x6140be81590796 0x46418e846f026e 0x15ec3e743cb801a) (w 0xfc6467873d0c7a 0x1be436a80d70699 0x46c4bd8721136a 0x201c3d9877509e6))))))) (q (q (q (q (q (q (w 0x15d404783f10796 0x5f40ac800d0232 0xc742378137030a 0x46600a800d05d6) (w 0x5f4048857b0fa5 0x24415c88a88123 0x464426861f057a 0x23c00a800d026e)) (q (w 0x23e5be877e801b 0x3600686c90029 0xae41938b5906a5 0x54c63982208123) (w 0x2134321861f0cc6 0x4663bf8a8f03b2 0x1f443b881050e7d 0x15dc3d48119020b))) (q (q (w 0x5f40ac800d0ae2 0x4de137808f030a 0x19b208cc64d0231 0x2e1a137c4c10676) (w 0x46408242eb8672 0xafc0c982eb0c9a 0xaf42bb87a904de 0x4dc04882b9011e)) (q (w 0x5600a800d0ae2 0x13b41a9859b0bd5 0x52047c4c10676 0x342b5800d0af2) (w 0x560b58918801b 0x24628789030a11 0x2444018a4d0ff9 0x466279834c820b)))) (q (q (q (w 0x207209bc50f1241 0x20ac40c8c8f0a6e 0x306c112426f939e 0x135413742bd843e) (w 0xa0c07b893c84df 0xc764468a16857f 0x3d423389ff1279 0x1f1c3dc85a90797)) (q (w 0xfc411d89aa87e3 0x20ac3bf847708de 0x1a72205c97b0df2 0x146c2a7871d0e4e) (w 0x8ec2c985911656 0x11dc23783f0885b 0x135c26c842c87e3 0x1dfc241847d0816))) (q (q (w 0x1be41f8882b0dda 0x4e21f8c00d12f6 0x1be41f88b490796 0x11bc13784d512f6) (w 0x4dc3e343cb939e 0x2e444ed41378f7e 0x16a41a58c55145e 0x1c14344848314aa)) (q (w 0x4621f8c82b0e22 0x200c3f2880901ea 0x13542ba813707e2 0x20ac382846f001a) (w 0x1c8436a897b0df2 0x1c140b681368233 0x46600681191056 0x119c402841b1429))))) (q (q (q (q (w 0x2d2409c857501ea 0x11bc1e581190ffe 0x46613784d5139e 0x4de15b80c91409) (w 0x4e617d832f185d 0x9be17f832b1569 0x4e609c81e7185d 0xbe2195c00d0f75)) (q (w 0x2241d243cb9342 0xfc611d8bd4874b 0x1dfa205c16d0f75 0xcac0b6832b07e2) (w 0xfc623387d88657 0x1fb2216c46f08ee 0x1c543dd432b8656 0x340f582fb0602))) (q (q (w 0x231c0ca8a048873 0xd5c23583610fd2 0x16ec23784770fb2 0x10e439086d50012) (w 0x15d454543578656 0x1f642358361132e 0x22cc2378477137e 0x4543f487210daa)) (q (w 0x1ee21abc3570656 0x4aa21cc4771432 0x9bc0d58439182a 0x4ae10a800b0506) (w 0x1a2409588f70795 0x4da095c00d1056 0x3dc216846b073e 0x22cc23784770fb2)))) (q (q (q (w 0x1fa439086d50016 0xd5c19581190256 0x1fa421688b28233 0xd5c00580c7017e) (w 0x5b44e241198232 0x6ae0b687b68257 0x10b2137c16d0f7d 0x34205432b826e)) (q (w 0xc0426641198232 0x1fb20f5c1eb05f6 0x1f2a08cc7ef0232 0x1dfc1d283578ada) (w 0x4642b487eb03d6 0x1f6400687bb0fd2 0xd344a4892283d7 0x1fa43e5889301ae))) (q (q (w 0x1fac279834d8ada 0x1b5400481190ad2 0x7ac3f487210df6 0x1dac56b8c2483d7) (w 0x7ac338439f8fe2 0xafc00541eb8232 0x1efc41d87c0857f 0x1fc42b489ea874b)) (q (w 0xafc3ec84771062 0x7ac00582830232 0x248a0f5c1190ade 0x30d42f542bf9582) (w 0x76427985390a86 0x25843f5890f0952 0x20c43f8856912f6 0x19c423b87a90fd2)))))) (q (q (q (q (q (w 0x46400687bb0fb2 0xd320f5c1eb0797 0x13cc39086fb0daa 0x4643bf85690fd6) (w 0x1c24658434d8fd2 0xd361a6811901ee 0xd34216c56f0231 0x1a2448041eb83d6)) (q (w 0x2adc3db44399056 0x1eec43f839e8877 0x7ac00682dd09aa 0xd36216834d0796) (w 0xe7e4df856d057d 0x1eec4b084a90871 0x1f621a6c34d001a 0x4640f58115073e))) (q (q (w 0xfc21cfc34d08ee 0x7ac1cf80bf018e 0x102c1a6847708de 0x108420e41eb801a) (w 0xe7e0f587ee869b 0x1f2a1e5c5f110d1 0x5f404743f189a6 0x10760b2874e811f)) (q (w 0xf2a210c91500c1 0x2d8430c43cb9186 0x1dac3f88739047a 0x10b63f687eb0f52) (w 0x29b40038429126d 0x230407c83f10897 0x121e003894c8903 0x1ea439c8b61036d)))) (q (q (q (w 0xf2a0dbc7eb0efe 0xf2e11d87a916c2 0x1ea2244c50f0d19 0x5f40c281b70d06) (w 0xf2c3dd44a590ae 0x12262f884888797 0x1eea25ac1b70fd9 0x56425a88750392)) (q (w 0x221c2f484ed0602 0x12d63bf87ed10ae 0x129427684bf0859 0x1fc43bf87ed10ae) (w 0x215c44384e8885b 0x1eec2a286f0898f 0x135e14189ea89a7 0x17a4180833b036d))) (q (q (w 0x15ec15c8229063a 0x249444384811796 0x215c46083f101ee 0x56437841b78fda) (w 0x122c4ac849d0a86 0x24f4384827f08ce 0x1fa4240857b0efe 0xfc407b8925110e)) (q (w 0x247a13fc7ef10ae 0x1eea24ec92515aa 0x23043f681b704fe 0x221c24e83f91322) (w 0xfc400580f7124a 0x6de460848110ae 0x17141b0841b1319 0x15c40f899714e6))))) (q (q (q (q (w 0x17c438887170da6 0x24f213fc50f09e6 0x136607b80c90af6 0x1dfc18e84a509a5) (w 0x15ec0ac87e90902 0x3dc24e83f909da 0x23043f8885707e2 0x19341e544a58fda)) (q (w 0xc740518269085a 0x15ec1ef877f127a 0xf1425f87ed0fd2 0x136423684e50926) (w 0x12741fc87eb094a 0x3dc24083f110ae 0x15ec38440a39182 0x3dc0db80a308ce))) (q (q (w 0x23041f884810016 0x1fbc24885be8147 0x249424e835d0146 0x6dc1f8800b01ee) (w 0x28e460848110ae 0x28c0dbc57307e1 0x9fe13f89da8147 0x9fa1e5c41b14e5)) (q (w 0x241425a427f8b52 0x34c0c388ad0572 0xfc4371846f0fde 0x12409481f110ae) (w 0x7243dd8bcb02fa 0x15841e384ed02b2 0x123c49a89590dc6 0x2423784930916)))) (q (q (q (w 0x1dfc3f687e90146 0x215c46083f10af6 0xce44a940498fde 0x15ec15c82b50452) (w 0x1cb424440a390ae 0x100c1fc80a30f76 0x220c274815907c6 0x15ec3f687e90092)) (q (w 0x1fbc42b88c107e2 0x28e2478a2a8093 0xfc405188870091 0x2082024c8571182) (w 0x1fc43f587ed18d6 0x7243dd8bcb0efe 0x15ec276877f02b2 0x215c237848b0dc6))) (q (q (w 0x1fb41f887e91182 0x118a069c0490fde 0xfc41ee85a90796 0xf8c2c686ed00ae) (w 0x143c42b85f109d2 0x1fbc46080d30a8a 0x1fb402487f10fd2 0x12a413f40578fd6)) (q (w 0x1fbc02480570fe2 0x1fac3f687e91182 0x199437184c68093 0xf74231405790ae) (w 0x112421f899101a7 0x12444c780570b7e 0x23041f880a30092 0x1261f8857310ae)))))))))) (q (q (w 0x163202bc1d90f51 0x15b402441c98dde 0x1261f8857707e2 0x1e520f8c1850f75) (w 0x15b41f840498092 0xad62bd877e8453 0xfc4413870b14ce 0x1fb428785450b52)) (w 0x15dc5e687e909e6 0x1fbc1f888570452 0x2b98fd6 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(6,1116998822741934174),(10,12987016787982040104977),(15,557135888315051691075982991500),(20,824256598411174023),(21,8486470663288824971407),(22,118211594215559),(23,118761685926023),(24,69521020050158875686846614),(30,139104932995265),(36,778294),(37,126033247002113479417102347),(40,6494024117452704669832),(43,102261762416683),(47,15717511525130361974661126),(48,1666395640982986802),(50,58337054090517623562469515),(52,66498483964537087903039633),(54,544755279439118145865691332752),(71,1139539363686260893),(72,500937519657846347408922769385158903341104),(74,118761684787223),(77,13577920662914649129008),(81,123709488226505),(83,106115557032093),(105,972895731106586831),(106,8855473062466562695215),(114,188022327394323),(126,963855542610223238),(128,58337312421501896609693729),(129,1116971880478416921),(130,500937519657846373401418218439640974368816),(139,224852074258438),(140,614090803521052000414520320094),(144,2139948428184489377798),(148,12483526811),(149,105563586043937),(155,950361788238839958),(156,9334894775043940892811),(157,8633913996085943459883),(197,222104838832168),(199,1080963428250927248),(204,25994783138088232987738118),(210,14462490573459618586630),(211,10847144907794660253719),(213,927847082864787489),(214,788223404620783751),(219,1925215),(220,55012618834602977764950150),(223,891425031574052344718489616454),(228,38690090862213657732644944),(231,596758433233548811791408177292),(245,614087779472288341232139903070),(248,123705863839808),(250,4464548966684787605536),(275,58337570675922776699854991),(276,1974367),(291,33851841631294956146851856),(296,123709286916241),(304,132503232192657),(306,1080969475564880044),(311,1035933474257379361),(319,532352000289197506794722418780),(322,102266796662930),(325,8855504605810728960144),(337,9039746869315570581650),(346,1695790),(348,9150639023832981020767),(350,91281500304216125042147366),(351,8486470661086043586694),(362,864791196094308504),(363,1116998272919380136),(365,136352328163480),(373,1139516820207960209),(390,1013428677844148381),(392,316950432457173936011221524522),(398,69520134534379144305860742),(399,37478951172067865624117276),(405,56221802868091243956281433),(415,1135011022429847708),(422,3210107309380807507974),(427,1974350),(439,30830781564451929039388678),(441,127008090284233),(442,972895730502123655),(449,1035947225669755014),(457,995413729243398294),(460,138555176919241),(462,1085491220019675289),(463,74961887142613322904117342),(464,932325396946477190),(466,579425458704312046568851636262),(470,1062978718367301770),(480,435806883542358030672054009992),(481,9335151511563211866284),(489,846851936088311591789258203212),(491,1504246261309030414),(503,15053052124237174284313),(504,1687647),(505,1008892084880678937),(514,67707557569739948162424879),(515,132506252378321),(516,8302003221998886633617),(517,12885696545),(522,11544101013),(524,1080987070167130256),(526,927825091357057057),(528,916151798998420677817390448690),(540,626464155521392693811075358752),(541,8486466157489234174016),(546,9150688561780017922200),(547,8301994203254759858316),(549,118211392749703),(557,1135044010866090200),(569,10551960980964375732246),(579,118207567487111),(582,118211795427475),(589,1121528813467697312),(595,1139547060938743981),(598,1837521980522823709),(600,846779545692635274),(605,1013428677843878045),(609,139103053611165),(610,37480832969660159670714408),(613,12987052816778052313120),(614,6510092348),(615,10551929466763308433433),(616,3247018808627060539418),(619,626468388938756412872705859722),(624,9335151511563211866289),(625,100949475365900790123339790),(632,117659959230487),(635,129758144315562),(642,108202698242195238399959087),(655,297139463225581012236298698758),(656,1121530463808970968),(662,74962293209714411527602344),(665,10201727009),(672,1135044010866049236),(680,916151800548483178192161341490),(681,33853944816841031007174696),(682,61147003124512628533347499552801423432),(686,3984978661710200496175),(690,1117027412192166038),(691,1135037413930541228),(709,316949224232501754411876884512),(715,1139516821147631786),(716,36271907141053175118094383),(729,972895730904776839),(730,112443752373287389384572978),(744,1139544861982597307),(751,1925166),(761,28455207006),(772,213856219643910),(773,1666400589724663858),(774,216055242899462),(776,213308745809960),(777,222652312666118),(778,224851335921670),(779,224853617901608),(781,3449143),(782,13872528070710125060121),(783,3514655),(784,3547451),(785,13872528072909483859993),(787,216057524879400),(790,3449113),(791,3514649),(792,28411490944058791521599502),(793,10551960980964577091606),(797,106115557187737),(799,218256548134952),(801,28992077918),(802,7504798598752546588746912274677800),(803,3187015),(804,229255959691314),(805,3186983),(806,85772108693537),(808,3186987),(809,76171477229674282825269308),(815,1364642366287429646),(817,3547439),(818,9335174029561080512725),(820,3186995),(823,38690090808156164995727385),(824,1974318),(825,16624574905800796888285198),(828,3547447),(829,1053968769527603264),(830,14832787602),(832,9187577558973267247304),(834,914334090999971996),(838,38689795660247138023374880),(839,1292603466161979424),(840,3547457),(841,3219787),(842,3099395317538511470598),(843,218258695880776),(844,3318099),(845,222656742391880),(846,224306009833544),(847,1441220604597854256),(848,139101174472872),(850,1288077325875019802),(852,2596428235152164041324071425015822),(853,3481935),(854,3514703),(856,3187027),(858,576509136654090295),(860,3449175),(861,3514711),(863,4575211411229903487004),(865,1013428677374484683),(868,139104395731127),(871,11806492703664504045597),(873,3383655),(874,3449191),(875,3481959),(878,8486186851289478258711),(880,2973999),(881,123709286916303),(885,36573880323514957748928556),(889,3481963),(890,13577312604388663763017),(891,136352328237229),(892,3416435),(893,3449203),(897,1053937981860438171),(899,12987084341976047943712),(902,6936818042713121456274),(903,8633918497494601515146),(906,576512433712496672),(909,508960090381549647),(910,563016480183779388),(911,4722929496601989464156),(912,28186771550),(913,4612194984015461744688),(914,9335151511563212128460),(915,1842040971433844776),(918,864786795631353905),(956,819750799357165583),(958,783705505234690097),(961,8855450581309045489808),(969,123154966257689),(979,9150548933144977547322),(1005,106114751733806),(1032,8264925050529462878257),(1033,100949475365906288218857546),(1034,1085473624679514269),(1037,4722789856972772868128),(1039,3449209),(1041,119311441690777),(1042,1585320401054597185),(1043,13872496542763753201752),(1045,27717009502),(1046,139104597278781),(1047,4722789854223926747162),(1048,68727597678680),(1049,10552240223384739512342),(1050,4722803383716452892704),(1052,8855473062466563088465),(1053,4722848424660931493926),(1055,106114483200145),(1057,38690090848697360352673840),(1058,116562259992721),(1059,3547423),(1060,11142297321521979711530),(1061,1441214007527989280),(1062,28723642462),(1064,8855139778499468304443),(1065,11806618839089089568800),(1067,1835103),(1069,123158188392481),(1070,1855553419583291424),(1071,544987236320804896),(1074,28411527860067136100843534),(1075,139104596893867),(1077,106114416181401),(1078,1139513522008596634),(1079,3514721),(1080,1085491219751575712),(1081,2089320948200596116642836349575182),(1083,1292566082364039194),(1084,2580767),(1085,15033958529),(1086,102814874558598),(1088,3099395317540793450536),(1089,1139534415280070816),(1090,1139534414675706009),(1091,139103322218696),(1092,12953419929),(1093,3481903),(1095,157783609884694),(1096,4464503924086947323918),(1097,576504186167099414),(1098,157783609982998),(1100,4722789847075960176654),(1101,38689426680315922522431502),(1102,869290946961080477),(1103,1139516820342284448),(1104,3416445),(1106,213310893555784),(1107,106114953085081),(1109,1139516821147631770),(1110,1139516821147566234),(1111,842269349062525062),(1112,37783101250491923128770592),(1113,4722911480553876996184),(1114,1139543211977187537),(1115,138555109933185),(1116,136355549806721),(1117,1117015865105063990),(1118,1139543209829310624),(1119,3247018808625516978190),(1120,1753183),(1121,1134992872366907451),(1122,8486340029205837258813),(1123,13208413754460270542886),(1124,1117019166458519654),(1125,28411527860064937077555214),(1126,1035913683047768091),(1127,1035930179346415643),(1128,576512431497592846),(1130,3481969),(1131,134702389682322),(1132,136351657074840),(1133,8264988119618695200826),(1134,11806492703663698739217),(1135,126447528566823),(1136,126456051392551),(1137,103366642786347),(1138,576527279736995928),(1139,12550840474),(1140,17833685210871661313736710),(1141,1918659564040838266886),(1142,32340684347767820887670790),(1143,1693423836756377685),(1144,1080977169931051089),(1145,8634085135073625366571),(1146,170428262178838),(1148,9150639005139001606187),(1149,13208332681418425950255),(1150,14020088509751603503133),(1151,13872496541113814605912),(1154,136355885293748),(1155,7933045819780329840787),(1157,1085491220019650705),(1158,1139547061341618381),(1159,3416427),(1160,8264961047986172067854),(1161,38689574254271261716135983),(1162,1135020363916157006),(1163,1085491220020134095),(1165,1080943079768596527),(1166,14020088508102268911676),(1169,8486470663288824971398),(1172,13577366650333239574576),(1173,7084252354570109820987),(1174,111225787599529898527817745),(1175,972895731106144403),(1176,134704738697416),(1177,128657693171867),(1178,123709622509772),(1180,136904298930380),(1182,8486326530506415587462),(1183,106115020226720),(1184,8855306449626147848336),(1186,14228807835),(1187,74960522106096258303393944),(1188,14564352146),(1189,9298212957725321977899),(1191,123709555318944),(1192,1013424279059169433),(1195,123709823721632),(1197,136905573990569),(1198,1288077324331466777),(1199,1013430876196315281),(1200,4722803383716721393696),(1201,1292566082363932698),(1202,1121520016703504534),(1203,3468235611326839439374),(1204,1441220604597633053),(1205,8855450584058294812829),(1206,13356005721448725102666),(1207,106115557187752),(1208,13355909257),(1209,123709622419609),(1210,1892398),(1211,109960827576454),(1213,27918336094),(1214,38690238350587407785787421),(1215,15200693646216236204092),(1216,1139534414675976345),(1217,9187577559523492823249),(1218,4722789853673566847002),(1219,576512433041326102),(1220,1950088878576943126),(1221,8486475169637500305608),(1223,75264635363109005894017224),(1224,1121520017039089872),(1226,123708816728209),(1227,13208413754460270772294),(1228,972895731106103367),(1229,75264118786712700272099528),(1230,170430141227058),(1233,869297544366366874),(1234,1040450275608510671),(1235,1288072926284955665),(1238,1139540462862344379),(1239,118209782145162),(1240,576508583206928409),(1242,576512431497625622),(1244,136902151143596),(1245,16711688364),(1249,203426093613138),(1252,203421664575586),(1253,1085473625619144864),(1255,623996742056120819229735501912),(1256,76473745650166570851860680),(1258,4612109392530448449568),(1259,106115489857585),(1261,14020088512500718198876),(1262,118761685942470),(1263,1085473625686147217),(1264,12322848430735546228806),(1266,103366643761299),(1268,1630361895557636173),(1269,76473192009122789901680778),(1270,103916064104594),(1271,842273197286178962),(1272,170436315504695),(1273,1058449279075721355),(1274,869291496649851040),(1275,70729097265498520244568235),(1276,1058452027854921882),(1277,1085491220020125856),(1278,14430118089),(1280,4722803383716721328160),(1281,1139544862318362829),(1282,837770147146154130),(1283,1135044011470029001),(1284,17531416866987303042629638),(1285,11806492736650255753248),(1286,1139539913106481325),(1287,846779546498138282),(1288,11806461178466307145745),(1289,576524530555273298),(1293,1139539913106366621),(1294,8892393620597372199057),(1295,1139544862049927341),(1296,10551960978765352484889),(1297,1139547061341356205),(1298,112443752373287389384835154),(1300,846779544618852499),(1301,118761685901513),(1302,1008927826257715356),(1304,13208413748962376736809),(1305,1288077325875019790),(1306,106114751602833),(1307,9334921798840191492241),(1308,8486466127797655748697),(1309,13355924648406880313355),(1310,1396172513293557807),(1311,76473708756678421285077164),(1312,1139547610023698649),(1313,1139547610023592096),(1314,3468235611326839463950),(1315,9335174027911947329752),(1316,4722789854223926640666),(1317,1121520016837714127),(1319,139104060145845),(1320,1116992771535577142),(1321,224854087524358),(1322,11806479223652350337056),(1323,1747432393037717551),(1324,123709890822301),(1325,11806492703664504217632),(1326,1819489987075645487),(1327,102816485294234),(1328,1139540463198052540),(1329,1013430876330262673),(1330,819740897712545817),(1332,6125438744705404038538038238920710),(1333,170428262178854),(1335,13824811023),(1336,31131758528153741401669642),(1338,8855274904080005603375),(1339,4722789847626051567654),(1340,128107534688406),(1341,94912114091322507063074863),(1342,13060772240176380764199),(1343,14020606428656486285372),(1344,8486511180284925698087),(1345,213858971246598),(1346,8302030247448095752349),(1347,1139531665762648237),(1348,9335174021313870815392),(1349,15704318051),(1351,113259361722383),(1352,12322888959833724805134),(1355,391843407506702350),(1356,10201341985),(1358,1080966175620202523),(1359,871548477895258300936769241117),(1360,12322934001327489499150),(1361,7600923311624432263215),(1362,4612109392530448465962),(1363,927847080649941007),(1364,164378196393990),(1365,17531121683048928624328710),(1366,846779546497925266),(1367,56826413423925238221193362),(1368,1080969473349263407),(1369,1139547061005811892),(1370,842272098110234792),(1372,12550840490),(1373,9334894774494990540970),(1374,9335151508261589835914),(1375,127558852591782),(1377,96218677321870),(1379,136349643186265),(1380,10552465403365302730774),(1381,139104395731117),(1382,6863013050369096958087),(1383,8301958174457740894356),(1384,6715407572583371096198),(1385,968374537145409671),(1387,138553498763357),(1389,9298172441827256565916),(1390,1035927977034801206),(1391,1139513522210095274),(1393,1135030814645682332),(1394,123709823385689),(1396,7969961829223346929810),(1397,1139540462124204220),(1398,12987016787981905813536),(1399,123705595469969),(1400,96718788444595699669393440),(1401,9187564045973885362352),(1402,1085491220020134100),(1403,231451157520422),(1404,69521204589671502350762184),(1405,1117024664621359272),(1406,12322888959833657655343),(1407,13355929156955920621615),(1409,9150404799260976144438),(1411,1117015867252736089),(1412,1080981022584717456),(1413,8597218685024632193230),(1414,16443400338),(1415,626471413208890032881357258924),(1416,1085491218744606873),(1417,136902151078056),(1418,103371643502711450154688534),(1419,896308694488260742),(1420,1085473625149415592),(1421,106114953126033),(1422,8302025744398761451680),(1423,1013428127618662560),(1424,927841582420713487),(1425,14832787611),(1426,1612347497450889254),(1429,9298276032309361516649),(1431,8265069165717538734161),(1433,9150639029324163661929),(1436,130304208887976),(1437,10470252679),(1438,1053939631262097546),(1439,1139543211641249949),(1440,1013431426757615773),(1442,56826413428426639160983694),(1443,842273747646120104),(1444,1135039055613829232),(1445,13208413754460539248710),(1446,623997044472088255702203302088),(1450,103366643859626),(1451,9335169525961721348268),(1452,76473708756678421285077169),(1453,16711606444),(1454,846779546028318867),(1455,8486430115490425069607),(1456,10469466139),(1457,10552240223384739512334),(1459,15435915363),(1460,1139534415280013472),(1461,38219077783379907297194162266996858912),(1462,9150620988537844391975),(1464,8634085101539662078048),(1465,170430141227046),(1466,10551960980966120595481),(1467,1008919572671488015),(1468,1008889885857685537),(1469,222654258888719),(1471,1013431426757140633),(1472,1035911484024561697),(1473,869298093920878737),(1474,972895731106341011),(1480,1837537373954220104),(1481,846779546430816403),(1482,1914089222441812010),(1483,131944684052497),(1485,2176950012070290743302),(1487,1013428677307007121),(1488,1013428674152865937),(1490,869298644012212377),(1491,106114617417881),(1492,106114751783065),(1493,792729753094307879),(1494,213858702778378),(1495,1013429227197423769),(1496,12013895848),(1497,7121240444704224657556),(1498,162181455118376),(1500,123709823328401),(1501,1693419988130340967),(1502,891425031574052344718489354278),(1503,146093549247474162481982685190),(1504,767614100285683728870908674075),(1505,136189122091238943172161781766),(1506,9187491980133442781341),(1507,1121520016233332893),(1508,1855553419583389744),(1509,1013430876330533009),(1511,1121531012490952864),(1512,16980476085),(1513,123155772473377),(1515,13429788193594314154028),(1516,4169387534761486311456),(1517,492749472607348385689250130003689879191592),(1518,1010267275345448851108805279782),(1519,7261399777570449922909246547361830),(1520,1121520017038999712),(1521,1139534415615631505),(1522,9187564039927443488925),(1523,7121289988149154676881),(1525,136345952133207),(1526,10552186180188405760022),(1527,391843407506702362),(1528,14362787863),(1529,108202661326189092844003375),(1530,11142045110595588571147),(1533,16913268865),(1534,76171181775491893016797263),(1536,4722789856971900321809),(1537,1080987064529297504),(1538,7140022261010161706786314215211040),(1539,10551960991960700026902),(1541,131951059410991),(1543,1288129554824822810),(1544,1080943082922696719),(1545,8633923006042031358099),(1546,38689795628729638756933664),(1548,1139543211641364653),(1550,100067572031634),(1551,1950110317845626894),(1552,85772310036623),(1553,200662080110598),(1556,510087516992149416944947429398),(1557,91276150149420264703877134),(1558,231453036568614),(1560,12483518599),(1561,8707655931444491026493),(1563,1950129011758071840),(1564,98967926169768),(1565,8154420235271450837128),(1566,8855491110951476633678),(1567,950362888019001491),(1568,93698687838172068329078806),(1569,837755299107913761),(1570,13208350699117684908079),(1571,16107184225),(1574,869298644482162856),(1576,8633945489401927565418),(1579,931005871798895159291025457210),(1582,9335151511563211907253),(1583,869298093987930257),(1584,138554572284001),(1585,8855491099955487432747),(1586,869293696008650897),(1587,1360130521396797482),(1588,927843781712404495),(1590,106115556941977),(1594,11142887295272188502030),(1597,869297544030847121),(1598,105563317608481),(1602,10201260055),(1603,85772108308513),(1605,131947905556559),(1607,9298275989428407902297),(1611,9298086840441269624910),(1617,58491062446391488167112047417361137696),(1618,83572548182049),(1619,9298240005716868702286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2499831,get4 s2499831 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2499831 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15143f4850f0391 0xf8c20087ed0aee 0x215c2f887eb0572 0x6dc3f785a907e2) (w 0x15dc1f841b78fe2 0x1a0421f80d28393 0x124437183990392 0x245c1f888571182)) (q (w 0x215c0db84911322 0xad2069c3f11182 0x1c143698503033e 0x15b43f688ff0a1e) (w 0x11bc2bb87e909e6 0x215c02483f109d2 0x215c4c887ef0fd6 0x10fc23141b79182))) (q (q (w 0x1b8c49a83dd0e4a 0x23040db840107f2 0x15cc42b80d307e2 0x8ec0f840d387e2) (w 0x15dc13f87e8836f 0x12a43f582290fda 0x28c44387f10fde 0x215c06988c107e2)) (q (w 0x221a051c3f10ae6 0x2d3434041c986e2 0x88c0db8c0a83e3 0x1fb40248857033e) (w 0x6dc0a782ac836f 0x176438c86630cf2 0x1dfc2a285a7033e 0x15ec3f686810fd2)))) (q (q (q (w 0x17c43f5856d0aee 0x13bc02483f10952 0x1fc405188c10922 0x15cc42b80d3110e) (w 0x12441f88a2b07e2 0x12646088570146 0x10f422489a50d01 0x12420083fd0dc6)) (q (w 0x23041f880a30922 0xaa2024c85701a6 0x28e3ce87ff033e 0x1e1a069ca310315) (w 0xe4423140a38146 0x6de4fe8886829f 0x2032114c0491055 0x1faa13fc5fd0bea))) (q (q (w 0x17dc40542b994fe 0x57c39543718bea 0x1e439c43c782d2 0xf2e3e5804911a2) (w 0x1d521eec0790e89 0x1f321efcca50f26 0x2de43de41ab8356 0x10b60af876a87e3)) (q (w 0x11b63b2815b0e99 0x1c52240c1650e8d 0x67c44c44898092 0x102c3f3448b8092) (w 0xb3c40a8b12891f 0x12960be8bc6893b 0x120225ac27f101d 0x2dc43fb448182be))))) (q (q (q (q (w 0x134e64587ca898f 0x1366164889d114d 0x13ba272c40d09dd 0x13d620681818302) (w 0x14263db81690e69 0x146e3f786010f75 0x4ac3de815f0ed9 0x12444781508257)) (q (w 0x33407881128a6f 0xd661ac8a2c8a8f 0xd121bac0f906e9 0x21e4176454f8476) (w 0x1fbc2fe87ec85db 0x1f342ff87d48ac3 0x23e42ff87f48ac7 0x166e16e877f03b2))) (q (q (w 0x168e3f785ff0fcd 0x2e0a272c18509c9 0x21443e145b182f2 0x11b6240846c8b77) (w 0x12063bb815f0f8d 0x1d3a1b8c3710969 0x1eea25ac76702b6 0x1cba2dfc7f10bf6)) (q (w 0x1e3a2e1c73d033e 0x172655387bf0916 0x26622e5cb8515d1 0x19c0f945d98836) (w 0x17e43eb45dd80c6 0x30f429c45f18f9a 0x1fea307c7d70fa2 0x110c4c544c7898e)))) (q (q (q (w 0x67c3ce4443887a 0x300c3fd46198ffe 0x223c603462998c2 0x1fe231ec0dd0092) (w 0x5b43cb464182da 0xc9c46c83c28c9f 0xc9c38685968cab 0x262c2218af88cb3)) (q (w 0x19b648a87d48887 0x1a0e52c8b4106e5 0x5520a8c04902a1 0x12422a41558092) (w 0x137602484dc88ab 0x55a0a9c04902a5 0x12426f41578092 0x136e02484da89bf))) (q (q (w 0x115a22cc04908b1 0x1241ea44578092 0xf6602483d887ab 0x234232fc0490cbd) (w 0x12446546878092 0x1b1e02489668d17 0x20c2365c04912c1 0x12431946d38092)) (q (w 0x1bbe02489868c67 0x1c82321c0490c85 0x1244bd46f18092 0x1c26024884c8dff) (w 0x26122f9c0490be5 0x1244da470b8092 0x1c4e02489e08e1b 0x20d238ac04913a9)))))) (q (q (q (q (q (w 0x12455247178092 0x1c86024883a8e33 0x280239bc0491425 0x12451047518092) (w 0x1c7e024871e8ed3 0x2daa3c2c04916c5 0x12438e47878092 0x1e260248b748e3b)) (q (w 0x7d23c5c04910bd 0x12448941f58092 0x1c8e02487228f27 0x206a3eec0491161) (w 0x12418847e38092 0x1f960248a768623 0x21ca40ac0491135 0x12452448178092))) (q (q (w 0x206e0248ca29033 0x291240ec049183d 0x1245ec48218092 0x20ae024882e9053) (w 0x273a417c04910c9 0x12445948318092 0x194e0248652906b 0x2c52318c0490c61)) (q (w 0x12441948378092 0x20ee0248bec9067 0x2a7a239c04908e5 0x124602483d8092) (w 0x213602488e49083 0x2b22427c0491851 0x1244be48518092 0x36024800c90ab)))) (q (q (q (w 0x30020f5c04903d5 0x1241d248578092 0x4660248118874b 0x162a42cc0491829) (w 0x124421458b8092 0x217e0248c069087 0x10e200ac0490029 0x1241cf44398092)) (q (w 0xe7e0cf868a8093 0x1e32430c6bb08b1 0x67c33947878f0e 0x21960b1873290c7) (w 0x167216ac2d50b39 0x21a60c681c70ace 0x21ce2e98527110d 0x21d63e48a970f21))) (q (q (w 0x1e5243cc84702a9 0x14163f487d90a0a 0xb043ca88770f11 0x1d4c3d4811b0626) (w 0x60c0be876b0fe2 0x16542e94313807a 0x110c4c88af5087e 0x124401e8a071336)) (q (w 0x14122cac56d0ad6 0x14160aa86370daa 0x2d7c3558a910fd1 0x1e260aa86310c72) (w 0x1f6232fc65f0441 0x2d7a3c4c4f10f12 0x167428686310a0a 0x15b4547878907c6))))) (q (q (q (q (w 0x5640e88b390ad6 0xd441a78a0f09e2 0x6143bf82cf0596 0x60c18985950582) (w 0x17dc3f643138ade 0xc9c1658a0e869f 0x16561a787f08a0b 0xb3c28282cb1569)) (q (w 0x1ce403c84e28f13 0x21fe03c815490ef 0x121a446c07702a9 0x2541eb4487804e) (w 0x223e031813e812b 0x11fe23f84850d39 0xf5a242c0f90b65 0x29e429545b38112))) (q (q (w 0x225e08d81528a57 0x1a5244cc0770cbd 0x54244dc4310172 0x2b606c8107015a) (w 0x190a04ec09d0289 0x22a60ab88a3908e 0x139200fc20f003d 0x8a45e444e58942)) (q (w 0x22ce0ec870a9163 0x24f227bc68509ed 0x2fc17f40298052 0x58c3a646858506) (w 0x232e2d487c69183 0x23461f085731265 0x1fb2469c11b17dd 0x201a472c7bb0c0a)))) (q (q (q (w 0x308c2ab48f789e6 0x2406111877e91ff 0x64a481c32f05f5 0x2d843d449098576) (w 0x245649c851a9227 0x21ea486c4bd1219 0x173c5014915922a 0x146c48a85bf097a)) (q (w 0x594267491590f6 0x245648a88e4922f 0x2466260817b09d5 0x174a16ac5e105a9) (w 0x1486290891f9616 0xb52490c87116d1 0x24542038af50b9a 0xb562df85b70b72))) (q (q (w 0x1672213caf9084d 0xb5443d4925948e 0x146c162895b05a6 0x17ba16ac91511ca) (w 0x16e4274829d1306 0x21ec28d85b910e6 0x21ce2df891511ca 0x1e5455d85990f51)) (q (w 0x8043bf8187058e 0x24943f5856f04c2 0x221c27385690a4e 0x24842e0857f0982) (w 0x21cc0c9856b0fd2 0x239428d887b05aa 0x17920c3c5bf122a 0x157c0c38af50b6e))))))) (q (q (q (q (q (q (w 0xb5443d88730326 0x24542df88e50a36 0x986114885c830f 0x1eea16ac07702a5) (w 0x146e0c384e784c2 0x1b122dfc1150e19 0x1d443f3485d8452 0x20ce41987a890e7)) (q (w 0x21ee0c383470f75 0x23962d086fb0de1 0x24562c982290dd9 0x1642346c23b0d19) (w 0x17dc3eb4925848a 0x37c0b2870c924f 0xb1c0c387b70e9e 0x5944ae49338582))) (q (q (w 0x24ee1978a86926f 0x1d9a4a1c1870e11 0x8ec130494d82be 0x192632486fe92a7) (w 0x16c24aac08902ad 0x29641ce4959864a 0xb24557439d9622 0x258641f886a92b7)) (q (w 0x25fa4b3c6f30be5 0x25e62a285f70452 0x137a064c0c90511 0x128427a43f787ee) (w 0x2ee427ac8870943 0x254e302895292f7 0x25f65aa82071565 0x13a42f485b70dc5)))) (q (q (q (w 0x2076038881c92ff 0xf0a2e8c5430ba1 0xe722dcc1910b72 0x1564381439d82ee) (w 0x15665e88ab911ce 0x54c0aa80e9022d 0xbe438182f69307 0x61c42987ba8e07)) (q (w 0x26161d883a890a7 0x261e23884750d39 0x26361a981c71871 0x54a4c9c03d0f41) (w 0x12cc3a849999146 0x218438444b38bf2 0x23aa4cdc36310c3 0x70400781fd0526))) (q (q (w 0x4241a580ad020e 0x16a438f400f82aa 0x26442488442815b 0x1c7e0af86ce8527) (w 0x9824cfc15f0ee5 0x3c1a349a1845a 0x26a60c386fe801f 0x14f24d5c42d0f75)) (q (w 0x57c3e0453d92ce 0x26ac42949678ee2 0x190c34888538f52 0x26d663e87bc9367) (w 0x159e10885e30acd 0x1c2a2f1c9890c85 0x8ec10f470b84ea 0xd60e08034843f))))) (q (q (q (q (w 0x2eb417483030c21 0x188447486ef029a 0x7061a081870c86 0x9824c4c07f010a) (w 0xdaa4dbc341030e 0x2fc51449bd8712 0x104e4b58412817f 0x13b24dfc077105d)) (q (w 0x30824e0c4c102ee 0x13043f349c5818a 0x102e4d5840b138f 0xf6204ec09f0139) (w 0x1dc345409f8112 0x239627988e48d17 0x1f9a4e6c3e90e45 0x61c38649cf988e))) (q (q (w 0x1fcc0b3875693a7 0xfc663e83f093ab 0x2f82494c23b1251 0x276652c899502f6) (w 0x2786052820503e5 0x2742441ca891105 0x148c0c988871276 0x24ea291cabf0a4a)) (q (w 0x1843f54525897a 0x18603087709277 0x1be44f1c93b0fd1 0x1aec41b87ca93cf) (w 0x13de0f784f693ff 0x84a4e9c0d713a5 0x8ec3e3421383ce 0x2a8c3e94a01901a)))) (q (q (q (w 0x23c459787f69407 0x564050885a91e3 0x284e2d688ec8143 0x28563da88970eed) (w 0x235437d81050aa1 0x1a2a082c5f30de2 0x1a2e39d881107be 0x23e42cd85ff0f55)) (q (w 0x20461f683d68b37 0x23e60bd8403178d 0x1f4a50bc2c10019 0x158450b4927924e) (w 0x17d43f74a178582 0x46c4df4a198fe2 0x1f2c2b68a16937f 0x28862fa87d4942f))) (q (q (w 0x2fa513ca190019 0x24da342c6850406 0x24cc3e4468f8d1e 0x24f23e4c2f9022a) (w 0x111c37140fd81fa 0x56423680a1178e 0x84013870d0143 0x8608a818701ae)) (q (w 0x212c3ad895d0fc1 0x4543218691108e 0x26c43dc47e18ada 0x61c05087e10e9a) (w 0xadc0148023022a 0x15dc16380fd0042 0xbdc10082050f92 0x863bf8a1705f2)))))) (q (q (q (q (q (w 0x61c3e088e50f7d 0xa60c88aba8047 0x318a050cc1d03e5 0x57439940fd8476) (w 0x61a3dcc3c70eca 0x17e441e43138626 0x17ee2fd8a0a8f93 0x61a3f0c60515e1)) (q (w 0x180c1fb483d9376 0x7ae2ff81ea87ef 0x11b218ec0070639 0x17d431141018202) (w 0x135e00484d68c47 0x1562434c1cd10d1 0x17e442a45598322 0x210e2fe884290ab))) (q (q (w 0x104a472c605068d 0x181c2c5441386b6 0x1816302868c8b17 0x13da303c32f12f9) (w 0x17fc04844f793e6 0x9fe13f88308123 0x10e2346c1871365 0x17fc08244398c02)) (q (w 0xd040c38348820b 0x180641e83708693 0x61a0f5c5c103d5 0x17f441a483192de) (w 0xe960c383a4906b 0x2162056c5f50159 0xd74209483d8c06 0x17260c385c88827)))) (q (q (q (w 0x9fa303c1910c0d 0x1704082427f8b82 0x2166287866e820b 0x24ce16481751319) (w 0x92249bc17d09d5 0x1672124c63f0cce 0x17f43a045298a52 0x17d43a1463f8e86)) (q (w 0x1b2451346678e8a 0x73a006c00d0ac2 0x1daa0e7c20f0422 0x84639c820f82ba) (w 0x1ce43f684e30fd1 0x129c0c944e38fb2 0x1dd42fe87728d93 0x1ec42fe87b2927b))) (q (q (w 0x25f62fb87f092bb 0x1dca4d8c22b0af9 0x323bbc7770bee 0xfcc3aa400d8582) (w 0x3743ca42c1990e 0x13c0a243f38ea6 0x1792094c12d0252 0x258c3c2412d943e)) (q (w 0x1e143d445e596c2 0x258e06e86308f0b 0x1d424d9c0dd0a6d 0x1f124f9c16b07d6) (w 0x20f440546418c82 0x206e42e881a9417 0x1f4a2a3c8230a8d 0xc6c3da485d8112))))) (q (q (q (q (w 0x50218dc8c30ec6 0xd8c22a41298252 0x230e4e288d088ab 0x329a0e4c1c908c5) (w 0x164e2c9858f07d2 0x1e6250bc6470db1 0xf9c5c84a1f81da 0x11b2383c4dd0e0e)) (q (w 0x25e2513c3270662 0x10344ec49798b52 0x1044209440d978e 0x255c498441384a2) (w 0x104a498c4c11232 0x265458f89350806 0x11b42518b9e8827 0x1aa2514c159078e))) (q (q (w 0x221432646a98a1e 0xcd444f88a6945b 0x22c03748a79706 0x9440e580a90156) (w 0x94c44f83350326 0x12f425c84c11706 0x2222037c4c11356 0x19343dc808b913e)) (q (w 0x1932037c4c100de 0x2c7a054c7b910d6 0x221c25e80ab93fa 0x1cf440b8734945f) (w 0x1aa43ba4a458e5e 0x5743b9876f127a 0x1aa40ae87668d53 0x2a3c3dc800d148a)))) (q (q (q (w 0x1dd61f184ee8d53 0x1f643ba89d70d51 0xce44b982d1145e 0x1ee43bf82cd0152) (w 0x12f4260864d145a 0x8f440b406f80de 0x2f3c2f740a980f6 0x82410685ea8d53)) (q (w 0x146e1a8851a8eeb 0x1d4c13a816f11a5 0xb443b587950e72 0x95c00687750982) (w 0xc1c11688b082df 0x13043b581870f76 0x1a3a0b7c16f0eea 0x5c408a87bb030e))) (q (q (w 0x1ea43a987bb05f6 0xb1c1048201045a 0x1dd4260876b001a 0x5c401487a882e3) (w 0x5be3ec820102de 0xe4427781590a35 0x8b40b789dd110e 0x139a0b7c7750972)) (q (w 0x221c1c884ef02b2 0xb6c37b80f508d6 0x6dc2774171830e 0x1dd4116817106a2) (w 0xd8c5a5417182de 0xbac45e863e836f 0x1eda273c1930413 0x265a28dc767060e)))))))) (q (q (q (q (q (q (q (w 0x1a3e3f487ef06c6 0x187c3c889a70e5d 0x1bde386870901da 0x1dd631b861b11e9) (w 0x11ca40bc195157d 0x1cba239c7530eea 0x1ce2458c78f02d2 0x10aa469c7bb02d2)) (q (w 0x5a461b442b8186 0x1f0c0c38ab10e82 0x1a3c5b387ea93af 0x28b63f6868f8fb2) (w 0x1f643f7861d0ea5 0x133c3a6461d830e 0xfb44924a2f8f6e 0x142c03889b0924b))) (q (q (w 0xe441cd81530562 0x24e44ab84e902b2 0x1c2430f84f913a2 0x26c61e4800d030e) (w 0x26c43e5893912fd 0x157c1068a0d0a4a 0x81c17b82fb022a 0x1fb24bfc32f0bd6)) (q (w 0xf24201877d0b22 0xf8c0c380230afa 0x2c244bd861c8b23 0x207c2c885770efb) (w 0x61c2f988d50de2 0x16442bd877c8b23 0x340c386f1103e 0xbdc13485430b4e)))) (q (q (q (w 0x17ac2af8a0d040e 0x241427485bd065e 0x16460c8812d12fe 0x16442b2800d13a5) (w 0x25fc48284eb02b2 0xbec08a812d0322 0x4b619785eb040e 0x23441c185d30135)) (q (w 0x163c2868b3b138a 0x23543dd87ed0476 0x178400681870be6 0xbec17b857b0efe) (w 0x15dc2a18207065e 0x230a04dc12d0982 0x26c1c981c908be 0xbdc25c84290a4a))) (q (q (w 0x81c19789e505f6 0x12e4371812d0982 0x564425409b825a 0x15ec3bf869109de) (w 0x190c13480230fda 0xc7458681c90042 0x12e42d386e30792 0x24e40068187025a)) (q (w 0x26c55985e70af6 0x14942bb832f0322 0x2c340e48020863b 0x24e418e86850566) (w 0x26c55985e70af6 0x4b419785250322 0xeb2010c5730792 0x14942ad81e909ee))))) (q (q (q (q (w 0x5bc109409b865e 0xcbc292804f1272 0x79417d81270393 0x644559857d16ba) (w 0x26c09684c1065e 0x2d142be41278042 0x81c25882fb00aa 0x26c0108127041a)) (q (w 0x49e197812d0982 0x2aca106c93506e5 0x81c0d983770a46 0xbec09c84d70016) (w 0x26c197818d0322 0x4b444381270af2 0x6ce0e88c668273 0x2c15883770a45))) (q (q (w 0xcbc0c88ab30392 0x4b444381270136 0x245c3a9409b8272 0x150c492873912f6) (w 0x6cc17b89e50136 0x17cc30f88d51116 0x1f643bf823b1286 0x15e419787bb0fda)) (q (w 0x61c01081270f96 0x8344434021801a 0x4b429281270042 0x221c2038af28043) (w 0x157c49c816f0972 0x149409680211446 0x191c3154021865e 0xa3c01980cb06da)))) (q (q (q (w 0x18b40838109086a 0x55444886370176 0x18b4084403388f6 0x55401986370022) (w 0xce23d80dd1042 0x24b204dc41d0f6d 0x32e3e187331562 0x49e3ea8a0b0ff1)) (q (w 0x4b63d784f30f59 0x1c5a09ccadd0f35 0x76442441b388ee 0x84e35683d88393) (w 0x3112147c65703c5 0x5a43a0431d8a1e 0xe74460436d8f86 0xe7439443778e66))) (q (q (w 0xdde1bb816502d2 0x27821c1c00d0f75 0x292c2754393967a 0x279c37f43ad978a) (w 0xdde1bb87b8883b 0x10d6348884b0fd9 0x112e00289af0895 0x103222fc0071599)) (q (w 0x8b461944b182f6 0x314227bc34b068e 0x148e0c385ff0bf2 0x13aa1bcc379157d) (w 0x1962292c4ed175e 0x1f022adc327187e 0x262a2b2c73f048a 0x18ec1a9414f829e)))))) (q (q (q (q (q (w 0x54403a8a828b23 0x5ec20945e182aa 0x111c0338b0e8827 0x13b44ca82511262) (w 0x296c5cd40678982 0xc9449982f484a3 0x13ac4af893885eb 0x18ae11e8898888f)) (q (w 0x217a316c361102d 0x8d4130463b81ba 0x191e1f484b284c3 0xa2342c1830a49) (w 0x8aa3bec1e50042 0xb84377481783a2 0xd040c3870d0912 0x23060c189509123))) (q (q (w 0x1692461c47b0871 0x182434b8271083e 0x155c26286e50dce 0x5c0ff81c30b06) (w 0x8943f2838b0086 0x1b5c3218663164a 0xed437f86f90be6 0x1ca2138c4f30a7a)) (q (w 0x1304275441f8472 0x9140b48714898b 0x1e404a887e8aaf 0xef44fe8416812b) (w 0x1a5e00684f0877b 0xc4613a81d90621 0x180c3ae803d0eb5 0x17e43af86e58bfe)))) (q (q (q (w 0x11ee23d87ee8dcf 0x2d540f6856f16ad 0x1be6193800d0f12 0x3437c81e50051) (w 0x21d435783d68df3 0x2944788a8f10f2 0xd844b8837f0722 0x1c04b857d157e)) (q (w 0x1be4006877f09e2 0x180c540868a86ff 0x1864339468b8efe 0x1dfc3458c110f3a) (w 0xe4c03889108ce7 0x5e442283590076 0x7443ec841d0ce6 0xe4e00684f102b2))) (q (q (w 0x19ce3ce86030f2d 0x22ac13485770725 0x79c565837f0df2 0x5642d381e9040a) (w 0x17344d68449131a 0x81c55982d110ce 0x6d445582690322 0xa41008aad000e)) (q (w 0x63437c800d064e 0x79e3738754836b 0x1f4c268862d0c79 0x19cc372860308f2) (w 0x1dfc3f3870d001a 0x2b2c3ec857d09e2 0x26340ac81e90df2 0x2acc16888670b9a))))) (q (q (q (q (w 0x4541938191040e 0x8160068029036a 0xd840ca8abf0c31 0x180c23c84d10a6e) (w 0x2a021bfc00d0dca 0x19cc1bf85370aee 0x343ec84f10e1a 0x6d408a82050efe)) (q (w 0x26340ac86f91596 0x2acc16888670b9a 0x340148191040e 0x18ac39c41b5864e) (w 0x6143bf84f10fda 0x2acc0ac82d1036a 0xa40e88207131a 0x1be4193800d1596))) (q (q (w 0x5ac3fc41b58322 0x6d44dd42058e86 0xd4c0c7894686ff 0x238c363418f801a) (w 0x216439e43938cbe 0x1ca43a1863f0b86 0xe4c224cc1100ee 0x18dc0cf8c2c8727)) (q (w 0x11241c9815501aa 0x169c2e84393801a 0x207c46a85c50b1e 0x17f411e86370c72) (w 0x1e743cc81550a1e 0x2c0c3bc879f0e5e 0x5643bf84f10726 0x1be419387d9031e)))) (q (q (q (w 0x1e420c7c00d06fe 0x1e6445f83630ada 0x1f6458187790e92 0x1be40ac818f06fe) (w 0x186c6204393801a 0x554318863703a2 0x15b45474449833e 0x15a438144798892)) (q (w 0x1d5c03b882104d2 0xc9c1c984790e7a 0x1dfc0ac818f036a 0xe4e00684f10df2) (w 0x63c1c98559128d 0xdfc37c8327001a 0x2ae429f83c2831f 0x277c4a382a117a2))) (q (q (w 0xc9c006818f030a 0x1fba0c7c37f036a 0x15643f487ed106a 0x1be4193800d128e) (w 0xe4e1bf818f160e 0x1e5223cc5bf05f1 0x63c45c82690dde 0x11e4006837f09e2)) (q (w 0xe4c0ac832709e2 0x341bf818f1172 0x189401a884888f3 0x1dc456860d03a2) (w 0x14dc2248115007e 0x115c057838d0022 0x1aec083810908b2 0x19d433b888b0c5e))))))) (q (q (q (q (q (q (w 0x1fcc3cb8755055a 0x1dfc0ac83271502 0x63c1bf8b070726 0x1a5c37c800d0fb2) (w 0xd62b684788023 0x45c43784ad09b9 0x145415685370cee 0x5e433780830ece)) (q (w 0x158c3e787d50892 0xc9c01a8b5f0e6a 0x2c1c1c9877f02b2 0x343ec818f06fe) (w 0x4600886970df2 0x22fa01ac0770891 0xd440080770066 0x4404c8189025e))) (q (q (w 0xe4c3bf8159064e 0x1f640c7837f160e 0x224a008c6970df2 0x18ea019c77f1192) (w 0xd8c22c86bd108e 0x1dfc0ac80110066 0x63c1bf8b070726 0x4634b86f90fb2)) (q (w 0x1124044856d0e9d 0x56419380110eae 0x1be41c984790efe 0x343ca40118d2e) (w 0x2d5a008c0110067 0x44193856b0ae2 0x1d4a008c1b506fe 0x4201ac45908f6)))) (q (q (q (w 0x26fa008c1b51112 0x1cbc3cd878d03b2 0x23ca057c77f0ec2 0x166c01e8c630c06) (w 0xf43a041078efe 0x1cec2ff86030e86 0x4263bf81071132 0x283a0c7c6030a45)) (q (w 0x340dac3270b72 0x1eac2fc894a86ff 0x76410a8187020e 0x15c3f541078fd6) (w 0x5c62498170871b 0xe341c9c32716a9 0xe360e88187001a 0x2862224ca210fad))) (q (q (w 0x286223cc187059e 0x272c1c684791626 0x17dc3a04479830e 0x9b447644d18e8a) (w 0x65c0ce84dd84ee 0x1e72291c2ad0556 0x61c00687a10bee 0xe3423c85948a7f)) (q (w 0x22e202bc7eb00ae 0x61c0068629036a 0xdfe1bf8186836b 0x148a1c6c2cb030d) (w 0x11e60aa86370c36 0xe7a2acc0dd0ea5 0x1dc4068803047a 0x7441bf8594873f))))) (q (q (q (q (w 0x1e742fe879e86ff 0xa8a2b1c187001a 0x1954193859713ca 0x6d40c1837f06e2) (w 0x15c0e88187001a 0xa8e03b8478836b 0x6143a5873101ba 0x6d409d81070306)) (q (w 0x1fac0ec8187001a 0x1cc209dc05702b2 0x61c08381850546 0x15c0ac87eb03b2) (w 0x186c29187ea836b 0x1dc0aa86370547 0x200a1bfc05702b2 0x1d7223cc7f30bf2))) (q (q (w 0x22dc0c1875f0bea 0x60c3a94523830e 0x45444a81508afb 0x61c2cb88ad04d2) (w 0x15b409d458f82b2 0xa8c31b885f0be2 0x15c0da858f02b2 0xc4c33342a383a2)) (q (w 0xdfc2c782a3030a 0x15c0e88187036a 0xe4c3d041b58276 0x34189879f0bea) (w 0x17e44c942a3830e 0x1e3415187971176 0x1d7a151c187001a 0xdfe45b818705a2)))) (q (q (q (w 0xdfc2fc82d10ea9 0x15f41c98187116e 0x4ec15181b501ba 0x7443f581d900ae) (w 0x1d2a1bfc187001a 0x3741bf81070306 0x4ec1518187036a 0x7443f581d900ae)) (q (w 0x41e0f3818680af 0x1e8209dc18f0fe9 0x61c00687970bf2 0x97c12c8bb0831f) (w 0x17d43cf41b5830e 0x156415541e78f42 0x1dc110865d0c36 0x180412b84d10547))) (q (q (w 0xb4429f822d04d2 0x6d41b8818700ae 0x34165828686ff 0x26fc31f4393830e) (w 0x5640be8185127a 0x5744df457d830e 0x2ecc104893d0b1f 0x71c06280bd0326)) (q (w 0x25742be8285052e 0x15c0c3800d0726 0x2f61bf81b5045a 0x344a381711111) (w 0x18fa062c1870022 0x60c0c285591132 0x61c2b180c502b2 0x3242e540c5845a)))))) (q (q (q (q (q (w 0x314168849102e3 0x2f400884e10536 0x6d402b8187001a 0x2f60da89cf06fe) (w 0x31648982ed0f09 0xa1c3038c130511 0x6d614b8187001a 0x8260c38215007a)) (q (w 0x2fc43385cf08cd 0x32400885050326 0x22e416782870512 0x61c14b800d0412) (w 0x4405f89648413 0xa1c14480c9036a 0x6d614b8187001a 0x1dc11e88210eb5))) (q (q (w 0xcc0c342858546 0x8540da8208852f 0x1dc41081e6836b 0x56400686670a46) (w 0x1342104c187030a 0x824189853f050a 0x5640c38183030a 0x2242b685f08413)) (q (w 0x63c3148821050b 0x56445b82d1020e 0x61c05e83530412 0x2f60da805704d2) (w 0xa1a0dac15d0bc9 0x17dc3ff42a3864e 0xb3c62642ed9006 0xa640c3800d050e)))) (q (q (q (w 0x13421c9c37106ff 0xe4c05e450580ee 0xa640c3800d0546 0xc8c1434393817a) (w 0xb3c4b7457d8326 0xdfe1bf80bc8b37 0xa640c3800d0af9 0x340f3457d817a)) (q (w 0x56c3ab41e7830e 0x156443186c70ede 0x79c2b684490112 0xa1c1928187059a) (w 0x341bf857d0ad6 0xa641348057030e 0x341518393017a 0x2f605e8299030e))) (q (q (w 0x9d41738af70cfd 0x12741604287833e 0x61c142863102b2 0x22dc2b58479033e) (w 0x63c08380dd00ae 0x63e0c388b705a2 0x15c00682870f29 0xa163d481870602)) (q (w 0x199c0cf807712c5 0x564189852303ce 0x61c2cd8284850f 0x186c2ac82ac8533) (w 0x112403d82250cba 0x199c0cf82cd0ada 0xa1414c81e71062 0x200203dc057030e))))) (q (q (q (q (w 0x1fa20f3c8030bea 0x64a03dc07b0ad6 0x286416882cf039e 0x10440c38185127e) (w 0x79a03dc18f00f6 0xd4c0c28313050e 0x63c02b81870ad6 0x3743a5407b80f6)) (q (w 0x96412f8b12831f 0x1ee50c818700f6 0x168a0e7c3270e05 0x79e03d8187007a) (w 0x13cc11286e10a71 0x15743f44285833e 0x61c00687950fd6 0x31a414242878a86))) (q (q (w 0x1c0c3d7878d0f5a 0x61c006856b050e 0xf2405e8057042a 0x1ec2af854306ae) (w 0x179c52785bc850f 0x1ec0c3803d14c2 0x1ec35081e7050e 0x101c2944287830e)) (q (w 0x79c25c8567110e 0x61c03d828704be 0x13b40ac85e48533 0x1ce40da876a8547) (w 0x1ea404482a30822 0xc040f3835700ae 0xa640c3833b064e 0x18ec14b407b80f6)))) (q (q (q (w 0x894330861f0ea6 0x6d60c3818302b2 0xd4a14cc63b0ea5 0x12a12fc18704be) (w 0x9cc474805f074e 0x233c11882ab04d6 0x1b743fe87ad0ede 0x67c0dd800d0b86)) (q (w 0x186c31a81b5033a 0x18e444582210c6e 0x2f40c687030532 0x5f40c28183042a) (w 0xa5c12f8159030e 0x2240f3828700f6 0x12e2b5805706ae 0x8f43ad80dd0ee9))) (q (q (w 0x24f431f858f112e 0x158c4ae808f030a 0xb3c16687031172 0x2f402b8215031a) (w 0x61c1a981590096 0x29d413a80c480bf 0x12c02b8913105e 0x19642ad892e80f7)) (q (w 0x22aa062c0111156 0x20bc05781b5822a 0x343ce872f047a 0x2f402b8215030e) (w 0x173c06240af8096 0x165c381886711b2 0x79e0c3808f001a 0x23c0ac807b015d))))))))) (q (q (q (q (q (q (q (q (w 0xd4c0c181e7030a 0x1ee10a80bd030e 0x1ec40fb826b0491 0xe9c3e640af8326) (w 0x2a0429d88e90aee 0x180c2c382330f56 0x55431a890f015e 0x18c432f8197033a)) (q (w 0x62404c80dd1042 0x4ec0ac80570682 0x61c006804b0ce6 0x16e402f8353020e) (w 0x12c03d88b905a2 0x9d453a405f830e 0x5e406e88210212 0xd4c0ac821500be))) (q (q (w 0xb44083800d0ce6 0x1ec0c3804b1172 0xbc05f80fa80bf 0x17ac2e78b2308ce) (w 0x22ac381820710ce 0xb4402f80110b2e 0x61c006807b1172 0xbe02580bd042a)) (q (w 0x1db202fc9f70b2d 0x273a03dc7730c06 0x37447a40af8096 0x1d8c3b082d10e8e) (w 0x2fe0c3800d127a 0x1d2a084c11b02ad 0x2574168815502b6 0x63a084c1870212)))) (q (q (q (w 0x344ae878d05a2 0xb442734189830e 0x5640e382a10202 0x187c0c388970b1e) (w 0x15c11682210cc2 0x138405f81090312 0x187c32e861b0096 0x15c11682210cc2)) (q (w 0x85405e802f00be 0xbe0c380af011e 0x1ec202fc04b0c01 0x1ddc50a88970bee) (w 0x18a40c3815902fa 0x20242fb8804815f 0xab45df82aa817f 0xef4275410186ca))) (q (q (w 0x18a41b8849109de 0x1f6407081008213 0x20443af87b50212 0x134429f87ed0bee) (w 0x1fb2080c3c90096 0x4261ea853b0b0a 0x15c08483a70201 0x1ec2080c04b017e)) (q (w 0x2c9453582850b02 0x249c2bb82ed033e 0x95c17b80af0202 0x1ab402f81f70402) (w 0x243c30d86d50c3e 0x88432d865d0cc2 0x14fc05e8057045a 0x2fc0c3837105a2))))) (q (q (q (q (w 0x18c202fc04b005e 0x56429f80570ab2 0x2e5c32f40af8096 0x82426880af054e) (w 0x17c1a98159030a 0xdc429f862905a2 0x12c02b8187005e 0x25f402587ec805f)) (q (w 0x17e167818680af 0x15c19a83390326 0x1862017c187005e 0x89411085c3047a) (w 0x2be19c89b880af 0xbe025802f0ac1 0x134205fc04b0ac1 0x40654780771106))) (q (q (w 0x16e202fc05f017d 0x61c0c98109866a 0x180402f80bf0096 0x100c00f405f8096) (w 0x95c493835305a2 0x61c2828089030a 0xbac080401f831a 0x170c4d94101830e)) (q (w 0x1de403b89130e52 0x79c10a8187001a 0xce4168808f042a 0x614547857702b2) (w 0x7c05e81870202 0x12c01780bf00be 0x1cec3018c10803f 0x2c6c0c3405f80ee)))) (q (q (q (w 0x45408d88da8203 0x41c03d80dd0a6e 0xd4c0ac817f02f2 0x2bc0c3800d0ce6) (w 0x2f45bb85771502 0xbc02f8101001a 0x61c05f86290212 0x61a03dc04b003e)) (q (w 0x14da057c629015e 0x166406e87b1036a 0xd4c0ac817f020e 0x15dc30c87ff015e) (w 0x40403d86030fa6 0xbc05e808900be 0x34339813b0b82 0x2fc00f86290212))) (q (q (w 0x5ba00fc1870096 0xa2c13386a91482 0xbe0c38351038e 0x6145218be3088d) (w 0xbe01783528097 0x165402589411371 0xba02fc187042a 0x12c10a805f0672)) (q (w 0x7c2b481870b2a 0x17e2b8801e805f 0x134406e834f073d 0xe340b880c480f7) (w 0x5f400680110922 0x1e1a057c02f030e 0x2f60c3800d14ea 0x7c2b98a8f1041)))))) (q (q (q (q (q (w 0x1ec05780bd04ea 0x614189805f0ea6 0xa5c0178159030e 0x15a400f402f8ac2) (w 0x7c2b4802e80bf 0x61c16486c8805f 0xb3400f802f06e2 0xb4402f8187005e)) (q (w 0x2fea00fc187005e 0xbe0c3801f007a 0x168c017801f139d 0xbe338801f803e) (w 0x11cc3d4405f8ac2 0x343ca876b07e6 0xb440068789030e 0x7c3bf808f00be))) (q (q (w 0x17c01e89cf030e 0x7c2ef405f830e 0xbc2ca401f80be 0xfb4054401f803e) (w 0x17e00f88a2805f 0x1f1c3e089790f85 0x16ec4cf87e280f7 0x23e00f87b10f86)) (q (w 0x2662054c94d0f6d 0xb02057c01f0112 0x2f60ac89b5113a 0x2fe39e81690f7d) (w 0x213a062c01f0a9d 0x7c4494101803e 0x42600f8708820f 0x1a1a09dc01f1229)))) (q (q (q (w 0x594394416f803e 0x155c3d4417182d2 0x7c1848488830f 0x63e59988048313) (w 0x1c2c13a821d0bc5 0x7c1a541b5803e 0x82600f834483cf 0x171a10ec01f0b89)) (q (w 0x7c2c64221803e 0x8ce00f85da8463 0x136a124c01f09bd 0x7c1a3425f803e) (w 0x9ae00f88ee84cf 0x1bba139c01f0d95 0x7c35a4285803e 0x8a600f8228850f))) (q (q (w 0x1bc2145c01f0c85 0x7c37f4297803e 0xa8e00f85f28533 0x1c5a173c01f0e19) (w 0x7c39042eb803e 0xc4e00f873685db 0x1e4a19ac01f0ea1 0x7c3f14345803e)) (q (w 0xd2e00f87e4868f 0x20521a7c01f11b9 0x7c40c4351803e 0xdc600f8c5686cb) (w 0x21021bfc01f1055 0x7c426438d803e 0xe7e00f88568727 0x12208cc01f0231))))) (q (q (q (q (w 0x7c2454049803e 0xf2600f83ca877b 0x21ca1e5c01f186d 0x7c38f4407803e) (w 0x112600f870a888f 0x3a239c01f0d9d 0x7c4cd400f803e 0x122e00f853c88f3)) (q (w 0x218224ec01f1151 0x7c32444b9803e 0x136e00f86f689a3 0x122226fc01f1035) (w 0x7c4924489803e 0x141600f88b289cf 0x164a291c01f0e0d 0x7c4d04529803e))) (q (q (w 0x98600f82608a6f 0x107229ec01f13e5 0x7c128441d803e 0x13de00f84f684a3) (w 0x9c20d9c01f0365 0x7c1884271803e 0xc463968900803f 0x88229fc5bb0f61)) (q (w 0x9d4142454f8b52 0xa8c2798b948aaf 0x15763e787d10ab7 0xa8c3798b670a71) (w 0x158e5f587e68ac3 0x159e3d782ed0f59 0x2c922bec1830ab1 0xb441f945818a1e)))) (q (q (q (w 0x161e35884228b0b 0x1ebc3d68c450f19 0x1f04622878e8b1b 0x9d4282458f8f7e) (w 0x165659184688b27 0x22222ccc97b0e5d 0x1304532459b907e 0x168e3a481670f2e)) (q (w 0x5840ae85990f2d 0x1e5a2dcc5a30b33 0x16e43b084c102d6 0x193c2cd878e8b77) (w 0x13042dd872f0b37 0x168e2d185b90ec2 0x1d822cdc97b0b35 0x1d222ccc59b0b32))) (q (q (w 0x17a22cdc59914ca 0x1e3c4ca833b1262 0x166c0b381650f2e 0x168c0ac85990e92) (w 0x25cc0888ace8b33 0xcec3a4879709d6 0x564458816302d6 0x166e2cc872f0b46)) (q (w 0x1cbc2cd815d0ec1 0x31ec43545998b32 0x82411486888b37 0x168e0bd8ba08413) (w 0x24da222c9570889 0x2c7a2dcc17d163a 0x16e452c84bf07fa 0x2a1427543fd82fa))))))) (q (q (q (q (q (q (w 0x5f41d684a48b73 0x27041df85ea875b 0x13dc39943bf8662 0x167412d8c390416) (w 0x64419a83e307d6 0xa2c3488527031a 0x157c29b859c84b7 0x103c50e44a58a4e)) (q (w 0x13de08d837e881f 0x22f40c682a505ad 0xcbc55942d782b2 0x22d452145378322) (w 0x4aa2cec1590936 0x103a2ddc2d7007a 0x130c59f440f8a4e 0x16ec42d855f081e))) (q (q (w 0xb5c2ce82d7007a 0x157c26085ea881f 0x9d43d4459d867a 0x286c2d3856b083a) (w 0xcf42af8c190bde 0x129412d87bc8b77 0x130c1ab803d0abe 0x16ec254859d081e)) (q (w 0xf8c254840684b7 0x16ec2ce840f04b6 0x101e2ab87a884b7 0x96e12d833d1445) (w 0x14b219ec07706a1 0xb640c1835915d6 0x157c0c681910bd6 0xce445e8259007a)))) (q (q (q (w 0xdfa0c6c25b054a 0x8d45ef4259860e 0x15bc3bf819f0673 0x1b540fb857f136e) (w 0x169c2d0826d052e 0x157c3d4832f0bce 0x2a2c14b86fb081e 0x6343dd85690b82)) (q (w 0xc0424487a286b3 0x12962af8a230a6e 0x103c25283590fd1 0x9643df4359831a) (w 0x11ca12cc8cd0ede 0xd641458691081e 0x182239c18d0f76 0x157c2f385a70ad2))) (q (q (w 0x1296180848880c3 0x964239876500c2 0xd6413a82970df6 0x15ac0c6825b081e) (w 0x6364bb8c3a80c3 0x69e15581a70551 0x9663b581610fcd 0x166416b88890581)) (q (w 0x96e095800d007a 0x166401e82d71111 0x277c1ef403d801a 0xf40ac825b0676) (w 0x71c20a403d8816 0x6d424e41c786a6 0x56e0ad875284b7 0x59c4e342d78ed6))))) (q (q (q (q (w 0x142a0b3c75305ae 0x2dcc253819509f2 0x1f6414582d10cf2 0x1bc1cd8391041a) (w 0x56445e88871182 0x16645e984bd02ce 0x59a037c7b9001a 0x1be03787b91112)) (q (w 0x83603784f502cd 0x18440cb82370445 0x96c0a5c14b175a 0x198c187830b03ae) (w 0x1e04145837f0892 0x1fdc3d5811b114e 0x28dc006859902c2 0x29f42d0416182b2))) (q (q (w 0x52c368829514d6 0x11240e981d70c26 0x38c0a3850506fe 0x19e437d855701d2) (w 0x9d414582970cc6 0x51c453877e828f 0x16640b087630ee6 0x4ac0ac8a37001a)) (q (w 0x1bc0b3820d007a 0x13fc55f87be807b 0x1ab428683111022 0xa2c084813b0cc6) (w 0xfb43bd857f1562 0xd84408406f8e66 0x52e2e789048277 0x1f120b0c9530fed)))) (q (q (q (w 0x24ac3e3407b80f6 0x228414c41678636 0x15142ad41d3923a 0x8361f1823083af) (w 0x117a118c4770b15 0x8f419e430b81f2 0xc3e1928352847b 0x1c8a0c0c4030301)) (q (w 0x1fd43fb87bd080a 0x1a0439281190ff6 0x15cc3bf843f087a 0x100c42283fb07fe) (w 0xf842bb857b07c6 0xe84242800d0ada 0xc4622e84850186 0x26da19ec07702dd))) (q (q (w 0x3455880f502e2 0x1ccc0b1833c86b3 0x1dfc1ac839b8e9a 0x35c188856d0af6) (w 0xe6a188c0f5001a 0xcf439c4359801a 0x15ec3bf835902e2 0x5c44328752867b)) (q (w 0x35c07a833c86b3 0x1174242800a867b 0x2c34340439b8186 0xe862bb856d1456) (w 0x2940e58a2b0075 0xf6c1d082db04ca 0x1214006857b0ada 0x1e8a01dc053011a)))))) (q (q (q (q (q (w 0xea046c7b112a6 0xcf407a845d0186 0xee21583110736 0x14e029805b027d) (w 0xee01d84610855 0x1c3a02dc173111d 0x1cfa050c9ef0142 0x1c8c3a240a5911a)) (q (w 0x9960aa80771822 0x59e0b3831b0f45 0xd4a16dcac705d5 0xab204ec325013a) (w 0xc461458679033e 0xc6e41d805b1065 0x1341f0856d0831 0x13609f805b00a6))) (q (q (w 0x14e18d815904b2 0x55c3ca81b50f51 0x42430f8053022a 0x1407d857b0efe) (w 0x10f422080c301ae 0x10ac22e846113ba 0xc443bf40538076 0x2c079857b13aa)) (q (w 0xec2bb80d70f2a 0x16e06180530856 0xf8c3f3868105b5 0x9c07983e10ada) (w 0x14c1d7805b0016 0xd740618b0d1456 0x15dc22e846113ba 0x282029c5730856)))) (q (q (q (w 0x35c2bd82e7022a 0x15cc029803b0186 0xb0404e83f080b7 0x9c07983e107be) (w 0xebc02d800b02b2 0x10f4220835d0186 0x10ac22e846113ba 0x13202dc0530ae6)) (q (w 0x2760ac8259024a 0xb9c08a805d13dd 0x9243928ad680bb 0x1741f0856d07c6) (w 0x1c411486c50fce 0x434026405d82de 0x274173811500ba 0x14c02d800501f6))) (q (q (w 0x2c341ae8441087a 0xec06180d713ba 0x15cc215846108ba 0xf8436183ae809b) (w 0x354188877880a7 0x187c052826502de 0x13ac0ac877f0212 0x10fc21e85770e4a)) (q (w 0x100c371840107f2 0x24a029c05307c6 0x14c01380fb0302 0xec06180d70af6) (w 0x134215846108ba 0x117433e84e8804f 0x14e061804d0856 0x1b8a013c573004d))))) (q (q (q (q (w 0x60c34284ef087a 0x10f408684ea80b7 0x10ac22e80530dc6 0x9c00280fb009a) (w 0xef2013c0c30076 0x24cc4ad403b83b2 0x49407d804d864a 0x9c2314053800a)) (q (w 0x1ec446387b280bb 0x67c157827505a2 0x1b5430d87e90f2a 0x35c029800d052e) (w 0x26942bd83610efe 0x1407f80fb004e 0x3fc02e856d001a 0x3ec087800d000a))) (q (q (w 0x1272013c00d000a 0x1944444053951e 0x3400280fb02ea 0x3400280fb0216) (w 0x14e029877e80bb 0x17408a80d70939 0x345d481b880cb 0x2a3c0324093800a)) (q (w 0x9c16680930efe 0x3ec02e805500b2 0xb344b0800d000a 0x9e006800501f6) (w 0xb0202ac0e10559 0x1db202cc16f061e 0x2eea02ec7ab09ee 0x27c417c40658b52)))) (q (q (q (w 0x5a44db40938602 0x28636b82a2813b 0xefc276839d082d 0x13044ab897b110a) (w 0x30e1948b92814b 0x27206ac04706dd 0x17642d2409d848a 0x104c0b840e18a02)) (q (w 0x1f4a07dc3f108da 0x20430440ff92a6 0x1145d64081810e 0x295c0408225015e) (w 0xaa43c580b3051a 0x1e7430c880b055a 0xa5c30d80ff12a6 0x20624482a31116))) (q (q (w 0x2dec112804502a5 0xa3452b8a5d175a 0x187c05182ad0166 0x12243c5861b1116) (w 0x186414b82a30212 0x21e405879d042a 0xe2410e40a38aee 0x2b7a07fc5150a02)) (q (w 0x2d52085c193168e 0x43600683251266 0x43e2d986ad1285 0xd9430f8219112d) (w 0x1dcc3d88109011e 0x23e3e1899f0a7e 0xbaa09fc6df0a39 0x20120abc4b9079e)))))))) (q (q (q (q (q (q (q (w 0x2dfc292417189e6 0x52a0c0c1770b72 0x4bc489414b8542 0x9e0048026836b) (w 0x251a0dccbe50935 0x15fc0484259801a 0x54c61583488123 0xa2c30f86910cc6)) (q (w 0xddc42d42659286 0xb6e11683468543 0x1de439f85930e61 0x42430f815305aa) (w 0x28459243118efe 0xe1c1db889a8143 0x55e0ab816e8637 0xcf63d289170e95))) (q (q (w 0x1f5c3af805f122d 0x1fc42fd87a880bf 0x23a1a3c2290d12 0xe9c51d408f953a) (w 0x1fdc577875a86bb 0x267c1b6816d02ca 0x5ac3a043658f86 0xdb60b687a282d7)) (q (w 0x4221b7c2710ab5 0x10e2109c3630426 0xecc19a43778952 0x42435683e507aa) (w 0x9ec1468266870f 0xe6e26983d68713 0xc0c18281bd048d 0xe86133878b0552)))) (q (q (q (w 0x216a1d7c0dd020d 0x1e52126c24d0496 0x1ed20a3c00d028e 0xb5a1d9c7b30da6) (w 0x155c39843b78826 0x210c39e43bf864a 0x2c7c03683e30d06 0xb2c14f8743159e)) (q (w 0x93c12a81930e82 0x3741df8353045a 0x2274006879502c6 0xedc326875302b2) (w 0x27d2036ca990fce 0x62a127c159107e 0xde45bb425596f6 0x19e415680591502))) (q (q (w 0x7142ab87ab0516 0x56406e824f039a 0x2a643a9800d0f2a 0x166209806d0efe) (w 0xccc03181c70279 0x18c061800a80c7 0x95c12e819310fa 0x2bec1b9852e80c7)) (q (w 0x654540837d157e 0x341458679055a 0xb2c031875301ba 0x1dfc13184130326) (w 0x1eaa031c25704ba 0x104c06e80630aae 0x343ca815900b2 0xb5c0368a990ea6))))) (q (q (q (q (w 0x296425f80aa80b3 0x1641ef864d02b2 0x14640ce80d480c7 0x2dc1eb83d5106a) (w 0x1cd43a082ab055a 0xe4c0b180dd093a 0xa2c33c81090d5a 0xf8c0818a8f089a)) (q (w 0x13b44fd846f0922 0xf7c1fe806309d6 0x1b43bf80590c9a 0x343ca81590ea6) (w 0x18e4fe8a5880b3 0x844036c4930975 0x1272055c15900b2 0x244c4ba825b18d2))) (q (q (w 0x2e7c22182cd0b36 0x13bc275840901ae 0x2ac061c4e50926 0x343ca815900b2) (w 0x2ae02c80ab15de 0x162013c0270015 0x317c02c40d5859a 0x1dfa081c0d5014e)) (q (w 0x28d40814147828e 0x5645f3410380b2 0x64a0e2c059059a 0x244c1bf40d581aa) (w 0x1e54180805d1886 0x40c0558323001a 0x16416481c501aa 0x356164805880bb)))) (q (q (q (w 0x2f4c02c80f1004d 0x2f4a013c0ab00ba 0x82c1874103974a 0x241a0e2c8891862) (w 0x64c0358547162e 0x71400580c7059a 0x5640a08145009e 0x2ac02e8bd300b2)) (q (w 0x1745e98c6d01aa 0x11aa027c0590156 0xe2035c497072e 0x17402c806b059a) (w 0x40c1a94039804e 0x164055805d01aa 0x51c3d5406b82b2 0x64c43e87f7049a))) (q (q (w 0x44c41183c5027a 0x2c640818bd3009e 0x9c01c82cd00d6 0x17406a805902b2) (w 0x20e412f41038156 0x15dc11488350d8a 0x1c6c3eb41458952 0x40c0b581450da6)) (q (w 0x814261806b1632 0xb34168846f092e 0x56401380390226 0x2ac02e8bd300b2) (w 0xe602784a901aa 0x82c09e810d1861 0x2f4c0ac8889066e 0x16401c80ab00ba)))))) (q (q (q (q (q (w 0x2f4c444833706a6 0x2ac02e805902b2 0x16407980268073 0x119c0688428804f) (w 0x2ac02e8bd3019a 0x9c02c80390222 0xe613787f2804f 0x13aa027c36d0f55)) (q (w 0xdfa02cc93500c6 0x57c3b1405d96c2 0x1ae013848e80c7 0x1eea055c22b0efd) (w 0x31c03440d1804e 0x334246846706be 0xe042ca406981e2 0x16401389aa818f))) (q (q (w 0x3ec24984ef129e 0x344035802702b2 0x16602c8b1e804f 0x122a035c08514a5) (w 0x1dfa068c045008e 0x1e43e540d583ca 0xfc00740f18e72 0x3ce1bb8272801f)) (q (w 0xbaa07dc22d03cd 0xfc00b82730636 0x1aec22b82e702de 0x1a2400741038212) (w 0xb9c0b7862f0c3e 0x3e3dd81090452 0x1aec3e6810308b1 0x1fca081c10908f2)))) (q (q (q (w 0x40e08187cf02ae 0x84a086c6b11149 0xd3403f8153008e 0x1aac38983e708aa) (w 0xbac07588470d72 0xa2c14b82a304e6 0x1f62088c36308f2 0x1c4c1e941138ac6)) (q (w 0x4f657683e906c6 0x1fb20a2c0ed11e9 0x4443c841478b16 0x20f43ff415781da) (w 0x9a420e416b8f9e 0x21434a41c58b4e 0x1c4c07283a71522 0xd8c40983e9027a))) (q (q (w 0xfd417540e595da 0x40c0ab816a827b 0x1fc40c387388207 0x1ccc09d806e82af) (w 0x42435689d70796 0x1dfc5588223032a 0xeaa037c28b0cc6 0x11c30a83b10d4e)) (q (w 0x5ae07684068277 0x69a0c3cbf105cd 0x3f411141a7976a 0x7c3f540fd844a) (w 0x2562378094803f 0x15620e3c4130fb1 0xe743a941cd92f6 0x7963dd89ab02ca))))) (q (q (q (q (w 0x2bc4ba4205891e 0x3d40d8832a8417 0x6cc563877f0fb2 0x1f9c1f4883d12a6) (w 0x15ac3e587ef0fda 0x10a4220812881eb 0x5cc233837300d2 0x1ce425480d70602)) (q (w 0xa1424488530fb2 0x91419a846f158e 0x20f413a82310d22 0x1e54145878b07d2) (w 0x1ea43f787ed0fce 0x1a62b580f50f96 0x24644bd84130889 0x150c273873902f6))) (q (q (w 0x1fc426085eb0bd2 0x82c18083091226 0x1a443f687a911ca 0x3d611486ed0516) (w 0x1f2a094c97b0e71 0x15dc2b5806901ea 0x1d4a07ac48f00d3 0x5944d588d315de)) (q (w 0x1a63dd80f500d2 0x3d61f284af0491 0x9920d8c47f0a45 0x2aa40f0420b951e) (w 0x211c356809483c3 0x256145810905d6 0x2622108c1a917e9 0x26dc0b7823f0486)))) (q (q (q (w 0x8ae1b0810e8427 0x252118c97b0e55 0x11f4291409587d6 0x91607a84cb0d3a) (w 0x225c319807f1759 0x111a124c6bf114a 0x552126c2290d12 0x1ac173424f81d2)) (q (w 0x38c30a406b82de 0xaba035c06b01d2 0x254c3d8425785ca 0x4042098a8e84b7) (w 0x406084861f02aa 0x5640c08a6306b1 0x9ce18581ea84bf 0x21443f787e70efe))) (q (q (w 0x12422f8030853f 0xc63f3846b08ce 0x1c4a4802d1409 0x35c01887e70092) (w 0xb6084861f053e 0x44c3f481110f95 0xb43f380690fb2 0x922016c79500d2)) (q (w 0x16ac03c853d070e 0x1fa449d83a10996 0x8a436286890fde 0x1bec30d81090c3e) (w 0xea018c275052e 0xc43f487eb0112 0x1a43d487cb0fce 0x15fc2ea802d0ad2))))))) (q (q (q (q (q (w 0x205c3bf402d8ada 0xee5d5877e8063 0x6ca024c9530fd9 0x1e5203cc7d909a6) (w 0x1243bf807904e6 0x1e6034802d0fde 0x54c2248071102d 0x65400c81bd1736)) (q (w 0x8b44488303060a 0x1fbc3c582670552 0xa9413a80810efe 0x8a4344802d00f2) (w 0xa5c30d81090c3e 0x51a03cc7e700d2 0x7ac22587d908ee 0x1c410d80308227))) (q (q (w 0x6f45cd81530892 0xc0c18281950032 0x99c154822d1122 0x44c3ca82750f16) (w 0x187c11486890fde 0x1a414b861b0212 0x1ea401680790fce 0xc603f8152805b)) (q (w 0x2bb4265847d0aa9 0xd1a03cc3e9107a 0x1c14110402d805a 0x14e45eb848a8227) (w 0x1ba438085b505be 0x1bec18183050c2e 0x6f40504147852e 0x12244db81470386)))) (q (q (q (w 0x10c309414789e6 0xb9c0a9848b0026 0x16d413c82e105be 0xc1430b818b0e02) (w 0x1bec084861f0606 0xe743ab4043852e 0x1cc0a941b38ede 0x36c06c82510c26)) (q (w 0x62c30882470bc2 0x1d1423785a280e7 0x36e2ac88f481b3 0x62e27981d917b5) (w 0x1cf2123c7710ede 0x1304485873f0316 0x1dfc11c8235048e 0xc0c18289b70ade))) (q (q (w 0x15a42bf802d060e 0x1ea403489a9121e 0x9845ed418b8912 0xc142b7877f1296) (w 0x20243da857f0606 0x13cc24489a9121e 0x15a40c588031012 0x230c0e3418b80d2)) (q (w 0x1d5c04e84c10e7a 0x177a0e3c7ff0ede 0x1ca11cc53f1096 0x24643ad85171236) (w 0x169c2378bbb0442 0x8e426085e90872 0x8a43828689038e 0xc1c18081090c3e))))) (q (q (q (q (w 0x71e4db83050606 0x8c629f809d0461 0x13040bb8ae50871 0x71e18381c70462) (w 0x1222106c5430419 0x1a40c587ef038e 0x6920e3c7a9005a 0x13cc3138501003a)) (q (w 0x143c42582430b02 0x69629f88c50ee2 0x1ca033c17b00cd 0x19c48d87410482) (w 0x19c39e40738eb6 0x13a410685ee82f7 0x20d45dd846f0b4e 0x1cc04e817b0a1e))) (q (q (w 0x1a2406d81a50982 0x187c11487050dda 0xa5c36a861b0212 0xc1418183070602) (w 0x20d43f64073936e 0x5dc27587e908de 0xc1c03982310982 0xb43d481c70912)) (q (w 0x1ce034818b0fde 0x59c13f809d01b1 0x1fbc0168489101a 0xb60c5807300d2) (w 0x1ce01681890f65 0x1bac2a589e90159 0x1b4c1108319085e 0x1c144878a550912)))) (q (q (w 0x8a44d483130d12 0x16a43d687af025a 0x5de24987d881b3 0x15a4039818901b1) (w 0x44a039c02d00d2 0x1eb43d882290a1e 0x1cc3f781890b52 0xb63dd802d00d2)) (q (w 0x7aa039c1b30fe5 0x8fc0e040d981f2 0x3e64db807f0486 0x1fcc3ab897b0e79) (w 0x227 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(6,1581239),(7,864739509114445846),(8,139102583791803),(10,1585329197751664657),(15,1053911036241305647),(16,1139534413333717165),(17,8634112159971266789426),(19,1761313),(20,1139513522277163178),(21,8486470663288824971407),(22,136352328269856),(23,34155954825249060334985233),(24,1288072926284955659),(25,1581110),(26,12618689922693643943958),(28,1035951072483262497),(29,792727002435403815),(30,139103053250593),(33,2515315928804617153132727288266784),(36,131945757794336),(37,1139547610023469201),(38,58337570698430879232106642),(39,1008911882129981473),(40,6494024117452704669832),(41,927837190413828118),(42,1396163716931960857),(43,747788327763868571996120236046),(44,1013428127349866653),(45,8302007726701180100761),(46,85765933981751),(47,76169927378895325261996079),(48,139104395567159),(49,837755296960430113),(50,1693422187489140839),(51,76473413581746696365514897),(52,136354945564858),(53,15089792469104259760138),(54,1013428124397052057),(55,72542633510307560251719694),(57,8892366527523834789912),(60,61151627521332319459823603763085172768),(61,76171477301774764258885692),(64,614090803521155609590000640032),(67,614090803521047484716036775968),(69,1139516820342177945),(70,8855301948767513993248),(71,8855301948774091194415),(72,7464550726651088202417856934846512),(73,11437823583498474594359),(74,968327251500466193),(77,927847086555775009),(78,7583834129),(79,1504245711217672239),(80,58830852251686),(81,614090802672497257325397401632),(82,9335065914028267380889),(83,106115557032093),(84,927847086824210465),(85,792727004046802990),(86,68727597793372),(87,43433863675930),(94,8264929570074625835041),(95,1035933477075992609),(97,557138004562389284187188371511),(98,1441214007528095791),(99,4665501443627175622582528554221702),(100,116010692018355),(101,7464521003396424265348751385165871),(104,58830448975883),(105,1000363755068018761908720402476),(106,102815948431406),(108,8486470648441726771297),(109,170434503335991),(112,7505377983709173423876106913333298),(114,479174403896105774911953417842619031552032),(120,13825605647),(121,9334597490184165007392),(122,12987070831176561827872),(124,279798327561775803252376461318),(125,175933739245600),(126,747788327911460495553596801038),(127,113652235457531251960594505),(128,68010010381118367158501398),(129,4868347825001918953359860426268704),(130,5111761502069724527681245322559536),(131,43433863675926),(132,428),(133,9334894775044209459368),(134,186372858675272),(135,864735114222420015),(136,3800466176732373311520),(137,9335088385292863995920),(139,224852074258438),(140,9150666050926625734753),(144,2139948428184489377798),(147,74962256262181963698995232),(148,139103321661456),(149,123158188490785),(150,1053968769124950074),(155,950361788238839958),(156,1053968768856514614),(157,3911074576429740081158),(158,508960090112991264),(159,15053047625036465766440),(162,170430141259831),(163,7342539321923554608830255469125664),(165,2007257),(167,8486475169637500330190),(168,157232310468630),(169,157232310468622),(170,157232310435854),(171,1135009370343350337),(173,10200817693),(176,8855446014478036361248),(179,1135012671697158205),(181,12482961463),(183,2147663886),(184,1080992560946405475),(187,123709622001750),(192,123708950945945),(195,117659958247450),(196,68723839295520),(198,547233880043450850055872970886),(199,9150666053128802877545),(204,25994783138088232987738118),(211,767553653994712006260964032552),(213,1008919579114192929),(214,788223404620783751),(216,1010265462141119302712112185369),(218,12482486299),(219,108203325476540737525571663),(220,1121528813467205789),(223,891425031574052344718489616454),(226,134705879761075),(228,91277847448039477437923375),(230,1139534410514096151),(231,76473192036149335736828076),(233,563012083009683516),(235,563012083009773610),(240,32038231518424478720802822),(242,132506252214305),(243,175926222913568),(245,1035928528602734689),(248,76171514195260714602135752),(250,544988887400448032),(258,16174809121),(260,4362567728),(261,510089329937873235101769654304),(263,10469253137),(264,50184320121860138040179832348880232454),(265,34155069282443335357956118),(270,1693419988130267224),(271,11142342363015744405542),(272,206716307144808),(275,58337570675922776699854991),(276,413),(277,896321884332351535),(281,1711436585663037500),(286,508963386433069073),(290,123323420671536547729367072),(294,4362559517),(295,1288059732145324039),(298,1918673077040220094479),(299,93693927983656080322551830),(300,9150454358654194024600),(301,8855274860649296289824),(303,8302025738899659399201),(306,58030837683970552075911182),(307,175926223011872),(309,206716306915413),(311,1035933474257379361),(312,307042076919425948391274004518),(322,3691397142),(323,48384350666807),(325,432),(327,14905446625006609326090),(329,75264118786712700137881800),(331,420),(332,416),(336,132504037228577),(337,424),(346,1695790),(348,14020606488581077958716),(350,91281500304216125042147366),(351,8486470661086043586694),(352,123155772538913),(362,1288055334098911249),(365,97311141625888),(371,2147696662),(373,53332220182560),(374,58830784872486),(378,7121285483449277431961),(389,968376186748395655),(390,1013428677844148381),(391,869297544232173725),(392,70729023456002026030497818),(393,7785431122),(398,108203325476540737525309487),(399,37478951172067865624117276),(410,53332488618016),(412,487304290122605574295806762269036482232358),(414,708163969013821061041228300335),(415,1135011022429847708),(418,481918149437308975),(419,138550947880992),(420,1441187618913386528),(421,26391433527334),(423,1441187618040840209),(424,463901001410535438),(427,1974350),(428,105563317993505),(430,13355924648407215857675),(434,131954281152545),(439,37480648475195075696345126),(440,113648177709826069249294394),(441,127008090284233),(442,972895730502393991),(447,32989308706842),(449,1499200),(451,436892599731879950),(452,792374110366181863118170488850),(454,106394622638973023098249248),(457,8121024600),(460,138555176919241),(461,100954161302771771527184398),(462,132506251927705),(463,35737282281489),(466,8634112159968179781670),(470,1121520016166494365),(471,355814610286411801),(473,1135043458022178874),(478,463901001343385614),(480,435806883542358030672054009992),(481,9335151511563211866284),(483,85771571175457),(484,113259361599510),(485,238048629882912),(492,1504245711217672206),(494,1134986279256711183),(503,15053052124237174284313),(505,12215058455),(507,12987016787981905428497),(510,1013428127551463581),(518,1121520013012082833),(521,123709487816849),(526,128658296438834),(527,5608458752491461664792),(528,916151798998420677817390448690),(531,8486475167988299972808),(534,10469515297),(538,1950190584409219104),(541,8486466157489234174016),(548,32439284351002),(557,1135044010866090200),(566,105563586494497),(573,136345415245849),(576,1135012669683630113),(579,14429577351),(580,4362567712),(581,58830449360938),(583,15033958433),(590,1745010702),(592,123708548259985),(594,12684107808),(598,1837521980522823709),(600,136904298438801),(601,563003285104230429),(602,927827295346475041),(610,1139534415279685789),(611,9298240005718076661856),(613,12987052816778052313120),(614,6510092348),(615,10551929466763308433433),(616,7785300018),(617,131955220553809),(619,76473192009125538680750227),(620,869290946088640665),(621,7600878292671192629274),(622,32340795046248860879224838),(623,74962256181087482048905248),(624,9335151511563211866289),(625,100954161410922488376451086),(632,117659959230487),(644,927847086018904097),(653,7600923335263932358715),(655,297139463225581012236298698758),(656,75264635367604908268863694),(660,7464550728467797728579036809797680),(661,8855486620552029077654),(665,10201727009),(672,1135044010866049236),(679,206716575621224),(680,916151800548483178192161341490),(681,33853944816841031007174696),(683,3959873558),(684,10200997911),(685,59380809392170),(686,8634112167667311427626),(688,126451085828138),(690,8633940996796946661425),(691,8634112156669644849190),(702,1013416029835419671),(704,13208413754460539248678),(706,136902151159831),(707,1751947539684941842),(710,886435798775119776134115835951),(711,886435798775146797731880108079),(712,869297544232173721),(713,481917599413035034),(715,1139516821147631786),(728,869298093920854161),(729,1504246261309030447),(737,8486322008206566809616),(740,69520835551190734189486122),(750,8633859946850014077069),(751,1925166),(765,1441220604597854240),(770,4169432579004432769056),(773,1666400589724663858),(775,896344759624742151614636867626),(776,213308745809960),(777,222652312666118),(778,224851335921670),(780,8855473083357954695207),(781,3449143),(782,13873068553797801017460),(783,3514655),(784,3547451),(785,1693422187488927769),(800,1117015865776078881),(802,7504798598752546588746912274677800),(803,4612194978516896579613),(805,3186983),(808,3186987),(809,9298276029012973977660),(817,3547439),(818,9335174029561080512725),(820,3186995),(822,1135043459364593742),(824,1974318),(828,3547447),(829,1053968769527603264),(832,9187577558973267247304),(834,1013430876330533017),(838,12886425756),(839,108208011494538642077917263),(840,3547457),(841,3219787),(844,3318099),(845,222656742391880),(846,224306009833544),(847,1441220604597854256),(850,1288077325875019802),(853,3481935),(854,3514703),(861,3514711),(863,4575211411229903487004),(873,8389599320),(874,3449191),(875,3481959),(878,8486186851289478258711),(889,3481963),(890,13577312604388663763017),(893,3449203),(897,8633923006042299809964),(908,562985691509047338),(910,68727597662268),(913,563012083009585200),(915,1842040971433844776),(948,1288059731944095769),(958,1139534413333651629),(961,8855450581309045489808),(962,1288131758478589966),(965,66524815949856),(979,9150548933144977547322),(996,12987070831177165439005),(1005,106114751733806),(1006,4612194960923368480800),(1008,11806425149670160719904),(1038,238053864243226),(1042,1585320401054597185),(1043,13872496542763753201752),(1044,508942496047685664),(1046,139104597278781),(1049,1288131758478589974),(1050,66528037625944),(1051,12618608822715979259926),(1054,508960090113040416),(1055,106114483200145),(1059,3547423),(1060,11142297321521979711530),(1061,1441214007527989280),(1064,1288142746280001558),(1066,563003285641101341),(1070,1080977167783157775),(1076,9298244509317503516841),(1077,106114416181401),(1078,1139513522008596634),(1079,3514721),(1080,1085491219751575712),(1083,12323073621713641726031),(1085,175934745837600),(1087,1288072926284922897),(1088,3099395317540793450536),(1091,139103322218696),(1093,3481903),(1096,292766415063351318),(1099,1288061931168702478),(1101,28110587807869520008265734),(1103,1139516820342284448),(1106,213310893555784),(1109,1139516821147631770),(1110,1139516821147566234),(1111,842269349062525062),(1122,8486340029205837258813),(1123,13208413754460270542886),(1125,1135012667334762560),(1129,12886081569),(1131,134702389682322),(1135,126447528566823),(1136,126456051392551),(1139,12550840474),(1141,1918659564040838266886),(1142,32340684347767820887670790),(1146,170428262178838),(1147,1117021358502240355),(1148,1121520016166199441),(1149,13208332681418425950255),(1150,14020088509751603503133),(1151,307042983687456023622700843014),(1153,1139513521673158810),(1156,136901479989416),(1157,1085491220019650705),(1158,1139547061341659341),(1159,3416427),(1161,12483526683),(1166,14020088508102268911676),(1167,75264635318065312367788238),(1168,1139543211977146528),(1169,8486470663288824971398),(1172,111225787599529898595065903),(1178,123709622509772),(1179,1013430876934512797),(1180,136904298930380),(1181,1666460512773005362),(1185,3506368),(1186,14228807835),(1191,123709555318944),(1193,62126769430560),(1194,1288072927291588630),(1196,869297544165040273),(1202,1121520016703504534),(1203,1053947876390813729),(1204,1441220604597633053),(1205,8855450584058294812829),(1206,13356005721448725102666),(1209,123709622419609),(1210,1892398),(1212,563016481458970684),(1213,139103321661585),(1216,1139534414675976345),(1217,15090724712026558668814),(1218,1486232412488294410),(1219,1837521980254511180),(1221,8486475169637500305608),(1222,869298094256513184),(1223,75264635363109005894017224),(1224,1121520017039089872),(1226,123708816728209),(1227,13208413754460270772294),(1230,170430141227058),(1233,869297544366366874),(1235,1288072926284955665),(1236,3408064),(1237,12886179873),(1243,4362469408),(1244,136902151143596),(1245,16711688364),(1246,12027678003709698695174),(1249,203426093613138),(1252,203421664575586),(1253,1085473625619144864),(1254,4612194984015663063088),(1259,15975961337305821478959),(1260,1121520015696437393),(1261,14020088512500718198876),(1262,118761685942470),(1265,1666460520423522354),(1266,103366643761299),(1268,1630361895557636173),(1269,76473192009122789901680778),(1270,103916064104594),(1271,842273197286178962),(1276,1058452027854921882),(1278,14430118089),(1279,15828342356412694454294),(1280,9298239982621621100591),(1281,8855365002462174257199),(1283,1135044011470029001),(1284,17531416866987303042629638),(1288,11806461178466307145745),(1289,299616854535100679027463176198),(1291,2957639),(1295,1035927976699158551),(1298,112443752373287389384835154),(1299,1139514622124163105),(1300,75263934238194521875161121),(1302,108208011521562439939965007),(1303,708163969235181989925675720736),(1304,13208413748962376736809),(1305,1288077325875019790),(1307,9334921798840191492241),(1308,8486466127797655748697),(1310,1396172513293557807),(1311,76473708756678421285077164),(1320,1116992771535577142),(1321,224854087524358),(1322,11806479223652350337056),(1323,1747432393037717551),(1326,1819489987075645487),(1327,102816485294234),(1332,6125438744705404038538038238920710),(1333,170428262178854),(1335,13824811023),(1336,31131758528153741401669642),(1341,94912114091322507063074863),(1344,8486511180284925698087),(1345,213858971246598),(1351,113259361722383),(1352,12322888959833724805134),(1360,12322934001327489499150),(1363,927847080649941007),(1364,164378196393990),(1365,17531121683048928624328710),(1367,56826413423925238221193362),(1368,1080969473349263407),(1369,1139547061005811892),(1374,9335151508261589835914),(1375,127558852591782),(1377,96218677321870),(1381,139104395731117),(1384,6715407572583371096198),(1385,968374537145409671),(1387,138553498763357),(1389,9298172441827256565916),(1393,1135030814645682332),(1398,12987016787981905813536),(1399,123705595469969),(1406,12322888959833657655343),(1407,13355929156955920621615),(1412,1080981022584717456),(1413,8597218685024632193230),(1414,16443400338),(1424,927841582420713487),(1426,1612347497450889254),(1429,9298276032309361516649),(1437,10470252679),(1444,1135039055613829232),(1450,103366643859626),(1451,9335169525961721348268),(1452,76473708756678421285077169),(1453,16711606444),(1454,846779546028318867),(1455,8486430115490425069607),(1456,10469466139),(1462,9150620988537844391975),(1465,170430141227046),(1467,1008919572671488015),(1469,222654258888719),(1472,1035911484024561697),(1473,869298093920878737),(1480,1837537373954220104),(1487,1013428677307007121),(1491,106114617417881),(1493,792729753094307879),(1494,213858702778378),(1500,123709823328401),(1501,1693419988130340967),(1502,891425031574052344718489354278),(1504,767614100285683728870908674075),(1505,136189122091238943172161781766),(1506,9187491980133442781341),(1509,1013430876330533009),(1518,1010267275345448851108805279782),(1528,14362787863),(1529,108202661326189092844003375),(1534,76171181775491893016797263),(1543,1288129554824822810),(1557,91276150149420264703877134),(1565,8154420235271450837128),(1570,13208350699117684908079),(1582,9335151511563211907253),(1583,869298093987930257),(1586,869293696008650897),(1588,927843781712404495),(1594,11142887295272188502030),(1597,869297544030847121),(1602,10201260055),(1607,9298275989428407902297),(1611,9298086840441269624910),(1619,9298240005716868702286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2499831 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e743fb81cd0e81 0x2dec52e89b682f7 0x62e114868914aa 0x3ac548813b07b1) (w 0x696247802c8277 0x2fc3b78aef1701 0x1a401681a502be 0x25ec03287f080d3)) (q (w 0x79446987530fda 0x8a4382816500d2 0x1eec01681a50fde 0x1f9c2b584d2805b) (w 0x2fe30287ec80d3 0x1f2c2d984350d5d 0x174c2db89dd06c2 0x15e43bf80bf0a1a))) (q (q (w 0x209421a86cc817f 0x15e43bf87e708de 0x16cc3e540bf817e 0x214435682eb08a2) (w 0x5843ec81090c3e 0x12da05fc0bf12ea 0x10dc0a686c1070e 0xbac19a821300d6)) (q (w 0x5860da8795023e 0x15ac0168069017d 0x2fe12181e680d3 0x93a034c069068d) (w 0x51c3f54085810a 0x1ea42bf85c10ad2 0x1a2448785fb0fd2 0x1ea401682291352)))) (q (q (q (w 0x19944ee41a580d2 0x177a0d9c3850702 0x6cc35f41b592a6 0xc2c346812f0fe2) (w 0x11d4072412f805a 0x27a42fd812f0fb2 0x1dfc0da87eb09e6 0x1ab435d890f12a6)) (q (w 0x1a24362846f086e 0xbac19a81091352 0x134c3e587ed0452 0x69403487a90fd2) (w 0x5840a9412f8fce 0x1e543f6808501f2 0x187c0c484d30f96 0x15a407cc7a90212))) (q (q (w 0x3c3a94161825e 0x108c237849901c6 0x106c3ca844d0a42 0x3c4ce87d8801f) (w 0x1ac2d384330d6e 0x13cc1ae893b0b4a 0x1f2c3ca87eb04ea 0x1bec30d87a90fd2)) (q (w 0xb44d4890f052e 0x584097806901f2 0x1254503400f8fce 0x3e64c3811080d3) (w 0x200a088c1891011 0x106c4e1412f8e32 0x36a0b0c98b0d02 0x36e14b861b0926))))) (q (q (q (q (w 0x13ac49b857d1065 0x6ce1b98887034b 0x187c0d980db0f51 0x10f426441b58212) (w 0x119c275894f00b2 0x20ca02cc0d70afa 0xeca0e0c059061a 0x187c0e0846f01b6)) (q (w 0x1f6206dc1b50212 0x1e5406d816b82d6 0x6cc0e040db801a 0x103439841b38922) (w 0x5f443f8557036b 0x1f6407688330f96 0x36c084861f0366 0xb3c05340db8066))) (q (q (w 0x29e41987390b62 0xf2442880990efe 0xfca04cc1090c3e 0x294c01841b38932) (w 0x1fbc3f8824500d6 0x42430f82290d8a 0x26400685848063 0x26644f886a80d7)) (q (w 0x9aa045c17f0115 0xe1c529869d08fa 0x22c3bf8089015e 0x132c01880950e72) (w 0x1fbc3f387cb07e6 0x155c07680e90fb2 0x1c1436280db001a 0xcc3d4806b0452)))) (q (q (q (w 0x124c2ac40318aee 0x186c0a2405980b2 0x22e3ec806b852e 0xc43ca8095804e) (w 0x1e52018c7a9001a 0x9c3ec800d00d6 0xb2c05e819280d7 0x83a05ec2d1059e)) (q (w 0x36e29987390302 0x5743a584d90ec5 0x30aa0a2c15902c6 0x3b414241498292) (w 0x1fc20aec0270fb2 0x255425a401f803e 0x23845e041639226 0xcc0e0c2750b26))) (q (q (w 0xa5c145861b0cc6 0x1fac0ec8031001a 0x144c47541c78efe 0x168407080b5052a) (w 0x1bec36a82e90b4a 0x35c1458621052e 0x16842198422839b 0x12bc086420d8b4a)) (q (w 0x10cc4ce891d0846 0x75c49d85a505c6 0x186c388827509e6 0x1bd408e82970df6) (w 0x43611486ed0a8a 0x2bb417189850a75 0x1a9c5c882b9066a 0x243c11487110d8a)))))) (q (q (q (q (q (w 0x1fba08ec5450532 0x1d400b80a7118e 0x294c07481a302de 0x1fc42a286f5023a) (w 0x1fac08f87e90fda 0x8a437681c70fce 0xa5c36a81090c3e 0x1fba00bc0310066)) (q (w 0x73430881b31462 0x7742d08bad052a 0x9d422484f303f6 0xa5c37d86d506fe) (w 0x3403ac2e701d2 0x1f643f487ed0fd6 0x42430f80170d4a 0x27a200bc0310066))) (q (q (w 0x150c37a86bf09e6 0x5425484370bd6 0xcec2d8873907ee 0x46c3f487ed1226) (w 0x243c11486ed0d8a 0x562ea80310532 0x77400186b30419 0x1bec13a844909e6)) (q (w 0x42430f86a5052e 0x1fa417380e901c6 0xc40198017002a 0x1ac0e387e70fd6) (w 0x5e1a080bc802b 0x78200ac5750029 0x1124071804103f6 0x1ae0a9801306fe)))) (q (q (q (w 0x1dfc00688e114d5 0x29e01882970c36 0x120c09e4015802a 0x5600a8032817b) (w 0x46e0cf82570779 0x70208ec56f0029 0xa5c30d81d9001a 0x1dfc018828b0cc6)) (q (w 0x15a43f5811d0066 0x66200ac7a9002a 0x47607680e901c6 0x137208fc1d706dd) (w 0x186c0b782af0106 0xda4476413d852e 0x144c13b826d023e 0x67c2c682af0ace))) (q (q (w 0x186c3d7878d0f5a 0xa3a08fc2970daa 0xd4402281f90c26 0x38c074814d077a) (w 0x54c0238aa0829b 0x534057407f80fe 0xdec0c641998efe 0x2b6c02d846915c6)) (q (w 0x60434280c30926 0x15642be87d91302 0x1e3400a80d701da 0x1e9c41a405b801a) (w 0xeb41fe81810f66 0x1eb400a805b1066 0x16e01881090c3e 0x1eb429885750331))))) (q (q (q (q (w 0x666006878d0062 0x1e940cc81070bbd 0x20d202dc7b100b6 0x1fa43f7875308f6) (w 0x15d405341998fda 0x15a4006879500b6 0x1e54013816a80b7 0x16e006805b014f)) (q (w 0x1cc20a2c1450e61 0xbe3d687a5005e 0xff40b5c1990fb1 0xc400a83ad0302) (w 0x156407681768333 0x2e7c173803302ef 0xc42019c913002a 0x244c006805b0af6))) (q (q (w 0xce0cc80330347 0xcc00a81850345 0x25cc0ad40338332 0xd841f083bb0ed6) (w 0x2e7c5e5846f050e 0x127403881590806 0x1f643ca80ed1226 0x36c00a800d004e)) (q (w 0xce00a81990066 0x104c577840d02d5 0x36e018801502fa 0x1564076806d0fb1) (w 0x540be800d0f2a 0x1b601980db0792 0x1ec40a2802f0efd 0xbe01387d90062)))) (q (q (q (w 0x14c547811b0fd1 0x14e14586790efe 0xbc0298ba70a65 0x9c3ec80ed01b6) (w 0xc4006879500da 0x30c3ec402f8066 0x54173855901da 0x343ca802f1226)) (q (w 0x2c2404c84c88063 0x694277894f059a 0x187c2ac81770622 0x54006810905ce) (w 0xbc489803300b6 0xc600687950062 0x1e5400a857d05cd 0x244c006803100a7))) (q (q (w 0x80c5d54031805e 0x2e0c129833f055a 0x1dfc00f8c6880db 0xa2c33c815900da) (w 0x1f64076849d00e2 0x343ca80271226 0x1441e0401f80b6 0xa7416c81cb1586)) (q (w 0x1dfc5c18253113e 0x7c025897b02c6 0x42430f81590066 0x1f64076849d00e2) (w 0x1e54013802f1226 0x3c400a800d0062 0x1f643ca80ed093a 0xbc4898031004e))))))) (q (q (q (q (q (q (w 0xb6200fc00d0066 0xd4c2608869053a 0x3420882631216 0xbe0be81b9073a) (w 0xbc2b685330791 0x16c3ca839d0ab2 0xbe00f8015001a 0xb9c05781770f21)) (q (w 0x13bc2b7856d0efe 0x7c00a800d0822 0x1192018c02f1226 0x10f461d818d004a) (w 0x694438892115b6 0x5dc2ac87d90c3e 0xb9c26d810901ae 0x15b40178913001a))) (q (q (w 0x1e540188015003e 0x5600680a7001a 0x244c00a815900a5 0x23ea00ac00d005e) (w 0x10843ea401f84e2 0x7c57f40258f9e 0xbac2598c8e803f 0xc6129877e805f)) (q (w 0x1dfa019c1ed0efd 0x8540f9404b835e 0x14e10a809680a3 0x27aa02dc24b0efd) (w 0x2b443bf406d842a 0x2660d6877e812f 0x1dfa053cad30efd 0x2d743bf40c3844e)))) (q (q (q (w 0x3c65c1877e81b7 0x135a08dc2150bb9 0x25643bf4145842a 0x58e10a870282b7) (w 0x73a0b5c77d0efd 0x22bc3bf4177842a 0x1be10a806e82fb 0x1dfa00bc0170efd)) (q (w 0x9c3ec418d8616 0x131401e84ea8333 0x54016403d82b2 0x1ed42d483708347) (w 0x6b600a87ba834b 0x1efa007c015001d 0x19e400a87a3147a 0x29aa0d7c9530516))) (q (q (w 0xa940d787b10c32 0x6be2ef828b0cf2 0x7ec0f180b31551 0xaa415680410026) (w 0x67c1a8884914d6 0xc0c0cb86448373 0x1eb413a830514d6 0x14c411d80c50372)) (q (w 0x198c11486890baa 0xa5c37d828b0cf2 0x68c2e085df035a 0x3160d7801506ca) (w 0x24e41ac899508d9 0x23201ec03d0946 0x2a0c035408d802a 0x7f418180e90c22))))) (q (q (q (q (w 0x211c26689b71122 0x203405f806b8516 0x1a240d681890ff6 0x1ea406285310452) (w 0x1fb43ee87f08313 0x62404680c5035a 0x62600a848e811b 0xe640f8408d811a)) (q (w 0x18c0b481b48373 0x2f1412f406382b2 0x10340ab41b582b2 0x18c3f8830900ba) (w 0x234062801506ca 0x6bc0ac81ad0346 0x5403187a280bb 0x1762b4805c80c7))) (q (q (w 0x2363d68bf30f49 0xc1418181bd034d 0x19e424489b714d6 0x1a7a062c2750516) (w 0x1a4433c862114f6 0x67415741a78612 0x15c402e41af81de 0x13e00a804e80bb)) (q (w 0x170427980430911 0x8a434480bf0baa 0x1fb402e87eb0fd2 0x10e3d481a3035a) (w 0xa9403a810d0fe1 0x1f9c04587e900ba 0x1740d681110fda 0x5424780430f52)))) (q (q (q (w 0x1f4403c87fc80eb 0x1b143fa8805100e 0x1ffa03cc2290dda 0x22e14c890f028e) (w 0x1dc42b28aef0ab1 0x1f4412689b70426 0x5c60b887fe821b 0x1daa0dec4f30189)) (q (w 0x1fb40ab824d11f2 0x5403a87bb0346 0x247a0abc7a90086 0x43440241c18922) (w 0x1f2c0768212821b 0x70404581c78fb2 0x106c2d381a30b82 0x4340de85a50b42))) (q (q (w 0x175414b86fb04ea 0x1d43d481570f76 0x68a045c01500ba 0x168420d85a70382) (w 0x1bec0de81c70b4a 0x44413a8075052e 0x22c00a81570f76 0x22e3f687a900ba)) (q (w 0xb600a803d0059 0x1eca086c08b00ea 0x8a43828063034a 0x18e086808b00ea) (w 0x259c0b4840d0e7d 0x254031407582b2 0x160c57f40638116 0x1f0433d858f0392)))))) (q (q (q (q (q (w 0x22e15287bf0f86 0x1e8a086c8e1043d 0xa2c33180150116 0xa6448782970daa) (w 0xc4a045c06300ba 0x114c47685a50522 0x144c07780e7043e 0x1ec408f819f11f6)) (q (w 0x1eb4096858d0f5e 0x1b541458663054a 0x18c02e82970df6 0x287c2ab40ef8116) (w 0x10c0cc80ef147a 0x18c1458679054a 0x1c41f087a48087 0xd841d183d107c6))) (q (q (w 0x23ec4b6892901fa 0x1ebc3d887b5033e 0x8a437687ad025a 0xa5c36a828b0cc6) (w 0x18c02e8299121e 0x4ba077c0430116 0x3f613a81d9147a 0x3f607e81a71011)) (q (w 0x18c045804301de 0x25d402e828b0cf2 0x5a420687448087 0x6b2031c1590902) (w 0x2f0a045c0430092 0x87c181830501ce 0x164c1a2803f0aae 0x198c3f58c7503b2)))) (q (q (q (w 0xa2c33c8275035e 0xfe11d819900ba 0x164c1a283430291 0x1ea413a803f100a) (w 0x10c1458663035a 0x242a01fc08b00ba 0x9b418f40438982 0x39e338803e8117)) (q (w 0xaa40fe82350115 0xa2c33c8489136e 0x75411788488117 0x22c18a833881df) (w 0x15fc0968489136e 0x67c2e085d5007e 0x198c07782970daa 0x1e8c3d681a30516))) (q (q (w 0x22e02e87af002a 0x66c0a3806b0fe9 0xa2c33c8a6b018a 0x15fc02e8299121e) (w 0x68c01f85c10baa 0x7a035c1ad0f52 0x1efc33d81d9033e 0xa6448786d50f82)) (q (w 0x237c535401f852e 0x1ea4035828b0cf2 0x39a035c03f0ad6 0x10c462408b8116) (w 0xd3c0cf84890e7a 0x5453580e7003e 0x1ac2ea803f00ba 0xa2c33c82290d12))))) (q (q (q (q (w 0x10e01f856b0116 0x574021406b809e 0x10c016806b04ea 0x1f144658022805b) (w 0x1d3424c84668087 0x267406b80dd0fb2 0x169420d827511ea 0x9d414586790cf6)) (q (w 0x312035c2970df6 0x8a434485fb028e 0xce2045c299121e 0x1a2413389b7062e) (w 0x31614b86d50452 0x1eb43da819f01de 0x543d787a3025a 0xa2c331803f0afe))) (q (q (w 0x2bfa077c05d005a 0x19ec00f83450bae 0xa6448787c10046 0x3bc00fc0fd04ea) (w 0x19e40d185c101ce 0x17401680150516 0x39a027c04f01cf 0x10a027c04f012a)) (q (w 0x543d1827500d6 0x22a035c05d005a 0xfc2bf81a30b82 0xb43d4806b0222) (w 0x1034216408b80ba 0xfc00a81a30542 0x22c0ac806b009e 0x4b42b6808c809f)))) (q (q (q (w 0x17414b86d5007e 0x7c0738199009e 0x541458679009e 0x4fa00fc05d005a) (w 0x15ac01f402d8e4e 0xfe3ca801f803e 0x1d1a027c3070911 0x12415a405d912e)) (q (w 0x22e0c4806b835a 0x22c0d681b51451 0x15b40d1801500d6 0x22e2a6888080d7) (w 0x6b4007c06b001d 0x1fbc51c8836811b 0xd601a87cb06c6 0xbb4260804f0ee1))) (q (q (w 0x177c4c883a50ace 0x15041b08391032a 0x11ac09b8425084e 0x544b2852b057e) (w 0xfc0c68491058a 0x256046806b0346 0x25ac3c18b0b0a81 0x23424888330826)) (q (w 0x130441940e780d6 0x1994214814f1322 0x25406b80f701ce 0x1ac01f828b108e) (w 0x1fa404681a30922 0x25604e8734807f 0x59c183897b0e8d 0x12c441980df0912)))))))) (q (q (q (q (q (q (q (w 0xa2c423808d002a 0x68c01f87d9035a 0x1ac43b8094813b 0x2743dd82a30d56) (w 0xfc3ec80150f52 0x1d9201fc7ed0fd2 0x543d18aa7112e 0x2ac4105409580d6)) (q (w 0xfc12d806b002a 0x2bc28d8828813b 0x2742588b61011e 0x6b412d808d002a) (w 0x25d401f81a300d6 0x254258806e807f 0x187c04687b7154e 0xfc0d180151286))) (q (q (w 0x1be01f895300d6 0x5404784b113ad 0xfc0d1806f0516 0x22402e403f811a) (w 0x62401f405d899e 0x1034163846c80df 0x68c0ac801500de 0x1be00f803f0f2a)) (q (w 0x54047c2c706b1 0x7c01f87950346 0xb1c3c7403f80de 0x3c037c01f002a) (w 0x1e340278760801f 0xfc1ce82c7003e 0x3e0d1800f00de 0x116a00fc06b0f95)))) (q (q (q (w 0x264414984c10a4e 0x13e248803f00d6 0x13a037c671007d 0x224087878507c6) (w 0x544a1861f003e 0x40406b846b06c2 0x234248806f00d6 0x54517404f8346)) (q (w 0x12c420f409580d6 0x22402e84cf04ca 0xcf400f89430c3e 0x544a1861f012a) (w 0x1ac037800f0346 0x3e02787d9011a 0x3e007856b007d 0x540f28015091e))) (q (q (w 0x2972007c00f007e 0x27fc08440158d36 0x1d9c42a87d6803f 0xb74007403f8f9a) (w 0xc9c06a8b56809f 0x235c1e1405d801e 0xa42cb89e500d7 0x1be007832700ba)) (q (w 0x2bb41e889830959 0x20040eb880e811b 0x20240c7854e812b 0x2761148705100e) (w 0x122c4cb808d0f41 0x1b1427981d70c1e 0x1b5c14588470452 0x23605e82a30de6))))) (q (q (q (q (w 0x39e40186470f9d 0xf344c1408d811a 0x5c412284b30916 0x2343ce87d3101a) (w 0xa2c42382290d8a 0x25604a880a811b 0x3be3f984c70ab5 0x5bc05880d11555)) (q (w 0x7e4055807102a6 0x14a40ca801d045a 0x13cc2878581132e 0xa2c42382290dda) (w 0x39c02782a30dae 0x11f4045401d811a 0x1f24518826d11fa 0x15445a480f50996))) (q (q (w 0x1f4c3ff880d02e2 0x1c44362801d0f3a 0x1bec15186d70452 0x3bc3fa401d852e) (w 0x39e13e800e8117 0x3a077c281001d 0xca400740f78642 0x4060f4800e81fb)) (q (w 0x3a087c1ef001d 0xbc400740338066 0x47e092800e8223 0x3a092c325001d) (w 0xbdc00741238246 0x4be17d800e825b 0x3a09bc2fd001d 0xcc4007413f85f2)))) (q (q (q (w 0x52617f800e828f 0x9ea0abc04f03c5 0x13c0ef415d809e 0x35606a800e82cf) (w 0x3a0c4c327001d 0xa0c007418d8646 0x66e177800e831f 0x3a0d1c32f001d)) (q (w 0xbcc00741a5865a 0x6b64e5800e834f 0x3a0d7c9f9001d 0x22b400741b593ca) (w 0x1b6036800e837b 0x3a0e0c04f1555 0x239c00741c7955e 0x30e061800e8393))) (q (q (w 0xc7a06dc0db001d 0x13c09041cd809e 0x73e63d800e8243 0x3a0eccb55001d) (w 0x56c0074145828a 0x7764d1800e82b7 0x3a0b1c163001d 0xa400741df93de)) (q (w 0x86010800e8053 0x3a0f0ca27001d 0xbd400741e38b22 0x7a6455800e83cb) (w 0x3a0f6c04f1411 0x5ac00740118022 0x7be52f800e82d7 0x3a0bbc177001d)))))) (q (q (q (q (q (w 0x134007417d82fa 0x7c651b800e809b 0x3a0f9c30f001d 0x29400740938126) (w 0x7f6481800e814b 0x3a085c10b001d 0x13c1c4400f90da 0x13e027814c8407)) (q (w 0x2cc05a81390b49 0x1c401d414d81c6 0x211c0768a33055e 0x68c085403b8cf2) (w 0x82e5ac80aa8217 0x10a107c81d0515 0x2ac105822d03ce 0x10e1148689041e))) (q (q (w 0x4e43d08a510b3d 0x82e47b880083cf 0x66c077c0ef147d 0x354077817c841f) (w 0x84e180826681df 0x4fa10ac4a50f75 0x177c037821501de 0x3bc003806a81df)) (q (w 0x1bc10a813f01aa 0x177c037848f0bbe 0x51c095821481df 0x177c03780ef025e) (w 0x1fb404887e881df 0x1afa048c22d0062 0x158423e83b90a8a 0x9441e8aed017a)))) (q (q (q (w 0x1bec11486c50aa2 0xe3205ec095052e 0xe32095c17502f2 0x2f413481e502b6) (w 0x8a4362808d0ed6 0x7a0adc0950bbe 0x9c0cc847717e2 0x1fac04a815b03cb)) (q (w 0x7320adc5df0116 0xa342a28549017e 0x23413387ed017a 0x2543dd828b0d22) (w 0x5b404ec09d0ac2 0x22c15a815b0f76 0x22e07785df03a2 0x3c4134822d0209))) (q (q (w 0x494095813706a6 0x8a4362801d0ed6 0x1f9c0f287ef0bbe 0xad43f785df0fd6) (w 0x99c180812e81e3 0x1eec082c28b0d22 0x3c43dd816d02b7 0x22e077808b0fce)) (q (w 0x1fb2077c30110f5 0x2f43f482a70b02 0x2543ca82e7011a 0x22c08a805d0fd6) (w 0x74415a82a30dae 0x12a42f6405d8066 0x162411081f50b4e 0x150c11487050b06))))) (q (q (q (q (w 0x1eec3f687ef0f16 0x2742ea80790ac2 0x74401981a700ba 0xd4a02ec2b50116) (w 0x1dac092812b0122 0x8a437686c5003a 0x1743f5806f0fde 0x4b200ec2b50bbe)) (q (w 0x854037c1b500d6 0x742ef805d0052 0x7e40fd83488053 0x3a4020814d0382) (w 0x2743dd82e702a6 0x177c00e80290f2a 0xa5c34888470df6 0xad404581150516))) (q (q (w 0xa651687ca803b 0x9c15186d70bbe 0x763f382b5003a 0xe1434e81170d7d) (w 0x11bc21b89e902c2 0x20f40428aed09e6 0x1f2c3f687e90fd6 0x1b1414588470f2a)) (q (w 0x1bec15186f30452 0x1062ef85d5052e 0x1acc21b84231449 0x20f457684f30dfa) (w 0x1fac03f8bad0006 0x1e543e587ed0fd2 0x8a4362828b108e 0x1bec0a681090d5a)))) (q (q (q (w 0x5440a98013052e 0x17542e0844d0082 0x10614588470bbe 0x1f2c3f680e50fd1) (w 0x40c02ec47508e2 0x1ab435d80410fb2 0xad411481090d8a 0x19944a24041803a)) (q (w 0x1b640df407988ce 0x59a042cbad023a 0x1bd40fc88a50ca2 0x75c2a289cd0956) (w 0x1fac07a8aed00fe 0x211c3e587ed0fd2 0x8a437686c50516 0x1572045c1090d5a))) (q (q (w 0x22c3f8408d994e 0x10415a85df0117 0x7400b848e8083 0x5e33887e70082) (w 0x29c237826901c1 0x20f4279850f01b2 0x1f2c3f787e90d1e 0xa5c37d82a30dae)) (q (w 0x763f581190fda 0xe40d581b70c81 0x1fb400e81990fd6 0x19c415186d7001a) (w 0x1f9c15a85df002e 0xb1406a8908803b 0xb9c06b80788073 0xb9c08a81488083))))))) (q (q (q (q (q (q (w 0x1382048c0d70566 0x7f405580790296 0x2d6c02584870216 0xb1401c8091057e) (w 0x68c06d40798bbe 0xb1415d80790326 0x1f6402e883c80f3 0x8a436287ed0f96)) (q (w 0x1e408486bb0d5a 0x742ef82b50116 0x123c3f38671002e 0x78a00bc017001a) (w 0x66c51f401d8306 0x4fc0f480ee80bb 0x83c03cc2290d12 0x3542ef817d0ce2))) (q (q (w 0x1e44f6806a8117 0x177c04580070ce2 0xfcc0aa406b81aa 0x1faa03cc1090c3e) (w 0x1fb43f487f103ae 0x1ac048c1d10117 0x242035c6710bbe 0x7403c40958bbe)) (q (w 0x1f6c0f78192803b 0x13c204bc09700b6 0x1e0c01581930592 0x30c02d87db0062) (w 0x1c40aa80d7003a 0x76084861f012e 0xad400e800703bd 0x56a015c01700d6)))) (q (q (q (w 0xae338802b00d6 0x1d0439f81d70e79 0x2cec063403187ba 0x124c2098bb90942) (w 0x2344d3803100b7 0x303c3ec815316ae 0x156406b81090c3e 0x19c408a82e70f2a)) (q (w 0xcc06a81a7056a 0xc6015801703a2 0x1ec16680f70325 0x1e72019c30104ce) (w 0x1e7c3cd87a112f2 0xc040c4887a80d7 0x5ac03782290d12 0x1be2ef8031002e))) (q (q (w 0xcc133818d00f5 0x1e0c23340338602 0x124c02d8033036a 0xb9c3ec80d70ab2) (w 0x45400b8c0f0f2a 0x8a434480310056 0xad42ef81090c3e 0xa2015c67100de)) (q (w 0x1b5c01580270ce2 0xae2ef82b50546 0x2940a3806706b1 0x3544dd403182b2) (w 0x6340e340338056 0xad400e80070326 0xcc33882cb059e 0x156200ec0170056))))) (q (q (q (q (w 0x4543ca82e705a2 0x53a00ec02b003a 0xf0a019c9fd084e 0x1eec252813f038a) (w 0x5c0b5801d0bbe 0xcc21f898e80b7 0xce24889fd029e 0xd6c22d839513b9)) (q (w 0x124401982931322 0xc0416d803a8067 0xa2c0a4812f04d2 0x1eec3ca808b03a2) (w 0xad402d80330fb2 0x742ef80170056 0x4542488040803b 0x4540158017030e))) (q (q (w 0xcc0c3403b803a 0x7408a803b056a 0x76338802b002e 0x74a019c0110371) (w 0x1d403187230686 0xcc01e83650f76 0x12a427783e3004e 0x19c4019c15909d6)) (q (w 0x5c015801d0bbe 0x13c415a801e8077 0xac01d846f0946 0x740138199002e) (w 0x17200fc039003b 0x25ec1e3402b81ce 0xc043dd848903c2 0x5c015813f001e)))) (q (q (q (w 0x3542ef801d001a 0x9c082400f812a 0x1b5c014800d0f76 0x177c15a800f0546) (w 0x27643a3400f803a 0x5a424f84a30e52 0x5c019816502be 0x1eec08280178bbe)) (q (w 0x74006800f003e 0x4c173400f8ce2 0x4e084861f02a6 0x69c06a85df16ad) (w 0xae3388095001e 0xac24483010259 0xce00e800d0f76 0x2c04c82c306b1))) (q (q (w 0x3407e81a50326 0x3c08f8123003a 0xcc0af876b025a 0x74015800d0f76) (w 0x3402580428067 0x1a4407d80aa8073 0x187c0a980710516 0xafc014403b8212)) (q (w 0x45417380d70072 0x39c15186d70056 0xad40078111031e 0x742ef803304d2) (w 0xac01380288057 0x177c15186d7056a 0x7e00f80298ce2 0x4b400e800d0429)))))) (q (q (q (q (q (w 0x5c3dd402b803e 0xa400e800d0056 0x1eec00b803a8057 0x3400f802b0562) (w 0x74014800f022a 0xe9c309400f8ce2 0x3e4ba800e802f 0xa8c4458a8f00ad)) (q (w 0x15cc0a58abc803b 0x1c00484671246 0x62414480c90182 0x263200fc1e90022) (w 0x2ff464b402982f2 0xa2015c4df005e 0xa60e8801d024a 0xf02017c02b0ca5))) (q (q (w 0xba019c1850396 0xd2017c76b0582 0x1f6427880398d76 0x6141e084870212) (w 0x77401b8301005e 0x43c144800b027e 0x15cc00e82cd04ba 0x64c00781d1003e)) (q (w 0x2ddc03c400b8202 0xcc3b582c10056 0x2c003802900a6 0x64c00e825d059a) (w 0x3c08781010ae6 0x744045801f03a2 0x4044dc400b803e 0x73c4dc400b8016)))) (q (q (q (w 0x2c00f8090803b 0x13c401c81088017 0x30449187d9059a 0x15cc0ef80070292) (w 0x6bc0a481930192 0x25e43f540078016 0x200411e8742803f 0x20245958c448053)) (q (w 0x7e00f802b9006 0x7c3f6402f8052 0x1b5c180806b0fde 0xb3412c401f8546) (w 0xce41f81790326 0x317a015c02b0f41 0x276a01bc2cd18ca 0x9640c287eb15ae))) (q (q (w 0xcc01580370fde 0x7c09b82690aa2 0x1b5c1148711037a 0x7e14b86fb0546) (w 0xc04035802f0fd9 0x2942017c2a30dae 0xac20e85a90052 0xbc09b82690aa2)) (q (w 0x1b5c00581bd003e 0x1c14b86fb0546 0x6344dc4007801e 0xaa436e8284803f) (w 0x9a43ca82970c36 0x7e00f8137006e 0x1fa43ca823d0e71 0x2c003801f0fda))))) (q (q (q (q (w 0x21c3e14007801e 0x7e30c8b728017 0xa65598207147d 0xa8c445810d0f75) (w 0xbe04085c88057 0xbc01580a30f85 0x7c015800e805f 0x186c01781990f2a)) (q (w 0x744003800f052e 0x5bc02781528057 0xbc2b98aa6805f 0x187c29887bf0f1e) (w 0x254c05140339286 0x1c00780330102 0x1e3c18e87c08067 0x41401bc7bf0f8a))) (q (q (w 0xcc00582a30dae 0x2e0158007001e 0x67c46385730875 0x1b5c3df87c5006e) (w 0xa5c30d801f0546 0xc0413481368067 0x6640768209050a 0x7c019823b0f2a)) (q (w 0x2c01381990f2a 0x3c01582970c36 0x1c3dd400b800e 0x7e3f6800f12a6) (w 0x522015c26d0551 0x67c5b9403383a2 0xa5c30d87bf006f 0x2a04258876e8073)))) (q (q (q (w 0xee007819f0b86 0xabc10f82690065 0x5b40af81690076 0x1e540cc80ed0072) (w 0xa5c30d82a31116 0x1c00f8365001e 0x2402840078016 0x7a456582890ad2)) (q (w 0x15a40034009837a 0x9b42d680228017 0x4f40a680e911da 0x67c28b82ed06de) (w 0x1f143c787c10b1e 0x1bec15186d70f7e 0x1474110401f852e 0x23ac24186d90b5a))) (q (q (w 0x44c02380f3175a 0x150c0a680dd0a76 0x85c559816f02a6 0x1ff4180822f0436) (w 0x65c50882670f16 0x187c5b6819f033a 0x8a438286890212 0xa5c37d82a30de6)) (q (w 0x9dc5bd4033801e 0xbb201cca5d0552 0xe4424403b86de 0xac151888b077a) (w 0x23b201cc2970c36 0xbc0a680e9046a 0x42430f816f06a2 0xa5c30d802b0df6))))))))) (q (q (q (q (q (q (q (w 0xf410c89b6807b 0x89201cc039007b 0x297407488ed16f6 0x1e2c0dd82ad04ee) (w 0x20043fe81930552 0x184019802b0072 0x186c151888b0afe 0x2aca019c00f052e)) (q (w 0x1a242ad85430426 0x85c1e540398452 0x19ac10185a08083 0x10e47680030b5a) (w 0x8640b7814d0036 0xa5c37d82290d12 0x145c283879b03b6 0x4e414580410a06))) (q (q (w 0xf2c3cc82a30dae 0x1e643cf879b0072 0x7c007828b0066 0x1c00485d50016) (w 0x2eb436c401f801e 0x6ec09e81db177a 0x18447d819306de 0x1e3c3e0867b033e)) (q (w 0x1b5c2ea857f0f7e 0x15b43e840338546 0x67c1de80890076 0x1d5a01cc19f007a) (w 0x15b43e783af05a6 0x175403080390326 0x6841da88fe8073 0x222c112855b0916)))) (q (q (q (w 0xe43ca403d8546 0x7c2e085690066 0x26003800f0012 0x7e084861f005d) (w 0x1b4c110838f0059 0xb6344870504ce 0x754279861301a5 0x7c0a680e903b6)) (q (w 0xa8c36b816f077a 0x186c0cf802b0df6 0x7fc12a402f852e 0x28c4476855b0696) (w 0x1f4401284f304ee 0xbc04180890ada 0x186c15186d70056 0x3c0cf82970df6))) (q (q (w 0x76c30a8bdc804b 0xef40a680e90386 0xa5c37d816f06a2 0xa8c36b819f0a06) (w 0x2242b687d4805f 0x941058807005e 0x1b62012c00f0afe 0x10bc1c7851d0b0e)) (q (w 0xa9c369822109a2 0x16a41148705032e 0x23b40e182208067 0xcc0158223044a) (w 0x28cc0a680e90067 0x1c14084861f02de 0x186c151888b0452 0x16a43fe82970df6))))) (q (q (q (q (w 0x2242b687ce8073 0x9440088030072 0x226a012c57f001e 0xa3438e82330772) (w 0xbb201cc0bb03da 0x34401c81a10036 0x42430f816f02a6 0xa5c37d85a10e22)) (q (w 0x1c1415186d701fe 0x15b459040398452 0x1e7c528879b0072 0x1e640f387a10272) (w 0x2c14b86fb004a 0x260048007001e 0x7e00f84f3005d 0xbb41c580850559))) (q (q (w 0x15b43e884f3188a 0x67c00f808900fa 0xa8c36b85c10afe 0x1fa400782970c36) (w 0x2600380090016 0x6c1c581c30a3d 0x2e17680a10446 0x1ca004c0090f29)) (q (w 0x1efc137815f02ca 0x66401b8794803f 0x9600782970c36 0xb3c3ab86231001) (w 0x6b44018193059a 0x1c14012801f0022 0x9c0ac80070452 0x1e0e480090332)))) (q (q (q (w 0x6440bb829b18b9 0x7e1c5811c8013 0x1d72012c2c90ead 0xb243ad875f00ca) (w 0x1c1406e80250596 0x4542b482e70452 0x64a012c795000e 0x26f4463402f839e)) (q (w 0x7433687d5104e 0x1d3c0bf86150d46 0x67c2b9885d0e6a 0x1a9406e80e30fd2) (w 0x1c1400980af004a 0xb9c15186d70452 0x187c0a9807d05aa 0x1c08a85690212))) (q (q (w 0xb2012c795001e 0x254c3ff402d8b52 0x2fc53440378f7e 0x217401587e10476) (w 0xdc0cf8573154e 0xb9c009815301c6 0x250c30f8007022a 0x222c1148689004a)) (q (w 0x15a414b861b0546 0x7c2009c795001e 0x7ec0ab402582fe 0x9455382bd0fc2) (w 0x1cd43a78b7b0cae 0x1f42b98b5f10ba 0x37407182d502a6 0xb9c30f86891116)))))) (q (q (q (q (q (w 0x15a408482290546 0x1c08a800f015e 0x1e42009c0130a62 0x3c08a80af0ae6) (w 0x472009c013000e 0xde62282ed0a22 0x5c447d801f0a05 0x1060cf82a30dae)) (q (w 0x1040cf80370fd5 0x2bc15186d70ada 0x187c0a9807d05ce 0x4c3f481150212) (w 0xbb201bc00f000e 0xdc3e88c45003e 0xa8c36b87e9033e 0x54c03e82e7015e))) (q (q (w 0x45400981090c3e 0x4e3ca800f000e 0x15dc3db884b0fa5 0x4c11486890112) (w 0x7e009856b001e 0x544134811503d1 0x943a780dd0556 0xa2c54788470cf2)) (q (w 0x3c044801f0aee 0x14d4106401f8026 0x1ef44768aa104da 0x1d343e1897b046e) (w 0xa5c37d81090d5a 0x1acc55880ed01ba 0x3c07181db0006 0x2972012c16f01d2)))) (q (q (q (w 0x280c30980250056 0x19e4112822303b6 0x198c0b780e901c6 0xe6a012c00f0516) (w 0xe4c093402b86c2 0x11ac286846f0932 0x1d6c26a802b157e 0xf2c4258a0302f6)) (q (w 0x940ca87bb073e 0x42435682290d12 0x15dc14580dd01ae 0x3c0b780ed0fb2) (w 0x20144a987c0804b 0x119a012c00f004a 0x7a401480c90366 0x940c48009037a))) (q (q (w 0x3b40a987d9022a 0xa2c0b7884701ae 0x4c00f856b001e 0x2600985710f2a) (w 0x8ec11a802d1015 0xd0411489b71402 0x962b88012803f 0x1d7c4a982d10f8d)) (q (w 0x25a40904029901a 0x11ac1b0809f074e 0x8ec402875b0932 0x37407180d7136e) (w 0xb443a9402b81d2 0x1a44356802b0f76 0x28cc3ec802902a6 0x5bc06e81090c3e))))) (q (q (q (q (w 0x3c00480250516 0xb2c00e40298f96 0x45c1f784b2803b 0x1d9c5bb803f0ed2) (w 0x5fc0bc81850e9e 0x1f5c4a98aa7003a 0x2a3c041808910ba 0x42430f80090052)) (q (w 0x46c0e3401d801e 0x5040a180cf019a 0x12a409a876b02e6 0x32c03d89db0602) (w 0x1f143e087c30e9a 0x1fc0904029822a 0x424356861f0c8e 0xac02c87e68057))) (q (q (w 0x54c0b780e901c6 0xca015c1090c3e 0xac402880b1692 0x1bb433c87f10052) (w 0x7c11487110e0a 0x38c145866309f6 0x1f640b780e901ba 0x42430f81531466)) (q (w 0x3340264029801e 0xc043b381750282 0x2b411984a9026a 0x19b43ea87b70e9e) (w 0x45401487d7194e 0x187c0b7815301ba 0x7c11487110212 0x74537800f09f6)))) (q (q (q (w 0x3c01280090026 0x7647682248013 0x15dc009856b0011 0x6c2004c7950026) (w 0x64a009c4cd0e4e 0x7e16282bb0042 0x124010c3830011 0xe41894025801e)) (q (w 0xae2b580248053 0x9a435980f90419 0x68415b80030c2a 0x2c4068800b032a) (w 0xe1c33186fb01ae 0xa2c14b8107015e 0x1f043de87bf0cf6 0x170400687b7154e))) (q (q (w 0xf410b800a8007 0x198c05884f301a2 0x1fac3f4802d8516 0x2bc2ea85c10afe) (w 0xce0448569020e 0xca01bc3630275 0xac00189b7045e 0x24012857f0ad2)) (q (w 0x7c0128357001e 0x3d4009401f8012 0x1fd43ac810910de 0x34453840139012) (w 0xb42798317018a 0x8d411780b10026 0x2bc08385c10912 0x1fa41638089136e))))))) (q (q (q (q (q (q (w 0x72009c5690afe 0x8d452b864b0352 0xe2c50b836a803b 0x86c1768b25177a) (w 0x2722019c4f30106 0x65453882b70b5e 0x35c05880d10016 0x8d4019816f02a6)) (q (w 0x42430f84f3045e 0x1bec36a828b0cc6 0xb1c3a74033852e 0x1b6a01cc16f01be) (w 0x2ef42a583a90d26 0x86410d855b0916 0x8d4019803900fa 0xa5c27986d5136e))) (q (q (w 0x4c3e787d10fae 0x15a42e0857f0006 0x16bc13480228007 0x2c0ca8a71056e) (w 0x198c06b80d10162 0x7dc1458107015e 0x1efc33d87c716b6 0x2242e0800d0f82)) (q (w 0x11ac1f1822a8027 0x8e03484910526 0x42435680370fbd 0x22408380af0162) (w 0x175c2ad4033801e 0x9a42d082170912 0x3440058195056e 0x8c01984f3005a)))) (q (q (q (w 0x35c058822f0fd2 0x2bc4db86630df6 0x341458297020e 0x15a400980890b82) (w 0xc3e5800f0afe 0x24007802b003e 0x192c1084003804a 0x8d452e8a570c26)) (q (w 0x89429a85a08027 0x6c00c815d013e 0x7652b801d0cd2 0x6400fc1570449) (w 0x295c00986510002 0x72000c22f0162 0xa5c37d81090d5a 0x4e044828b0cc6))) (q (q (w 0x182a00cc5690049 0x5bc0c580b9016e 0x7614b86fb05ce 0x8e05980b509a1) (w 0x562d685ab0029 0x20041e5822f0059 0x2240578107100e 0x544f1402d8516)) (q (w 0x1403682690796 0x21bc0f583870996 0x22414b86fb0212 0x1f9c05781150516) (w 0x20b41334005805a 0x119c1ba8b0d110e 0x187200ac935057e 0xce11487050252))))) (q (q (q (q (w 0x2bf407580170fd5 0xcc2d68a5d0fb2 0x424356839f0796 0x41c05780b10516) (w 0x24343f48015001e 0x1a440068145000a 0x45408380d70516 0x3c2bf802d015e)) (q (w 0xbb41b38042800b 0x8d4068803d042e 0x20241e584f3045e 0x2c401680051006) (w 0xa940448107015e 0x1bec14586910afe 0x1682002c00f052e 0xbb4134801b1426))) (q (q (w 0xf40e882170292 0x2c4068822f046a 0x5bc0a983cb022a 0x1bec084861f0516) (w 0xea00ac4f3052e 0x544db82190436 0x143e787d50fa2 0x942bf80090032)) (q (w 0x84001802b001e 0xf2c52a8000800b 0x633186911002 0x2b200ac0b1006d) (w 0x108c1aa84310aa6 0x1a64334815d0c16 0x8bc11a8a5d14ae 0x5e3488a550796)))) (q (q (q (w 0x42435682a5002a 0xa2c04482970df6 0x5608380af0162 0x295c5388651003d) (w 0x6633183cb045e 0x2bc00080150fdd 0x15fc1528089020e 0x6298800f0516)) (q (w 0x168422784fd0439 0x5c112815d0c16 0x6452b80450cd2 0x42430f81530796) (w 0x1bec11487050cc6 0xa2c3488a55052e 0x62c00ac01d0046 0x1f54336801d0046))) (q (q (w 0xa9429880010f9e 0x62ea800f0afe 0x2c53883170911 0x82c1e580d1045e) (w 0x198c04488071002 0x41c05780b10516 0x1ff400983ca8017 0x41c05780b10516)) (q (w 0x5427980288027 0x295400980158b52 0x1a44044800b0b52 0x8c0c5400b8516) (w 0x1f543368015003a 0x1754000800b0f9e 0xc0158021000a 0x15fc00482a5001e)))))) (q (q (q (q (w 0x15b40124001804a 0x12c446940018002 0x24c10440039356 0x66400787ed0476) (w 0x255408a828b0cf2 0x3b400781090c3e 0x24743f540058332 0x1fc43b581310266)) (q (w 0x187c3e587ed12aa 0x2611487110212 0x9a40b1820103b1 0x2409281f3050a) (w 0x9c0ac87bb0022 0x40cc879501da 0x1f2a004c571001e 0x43ca8009000a))) (q (q (w 0x29bc24e40058ad6 0x40cc879501da 0x140038115001e 0x123a004c383000b) (w 0x34001400b801a 0xe00080050016 0xc2008c42d0001 0x1872009c00d0ae2)) (q (w 0x2bbc4694015804e 0x1d1200ac5a9002a 0x1fbc00a805f15de 0x5a40cc82290e0a) (w 0x3400180110026 0x1400780090016 0x3400082050002 0x26ac0004003800a)))) (q (q (q (w 0x23a008c00d0013 0xd2009c00d0962 0x66408486bb190a 0x2bbc2714015804e) (w 0x440098015004e 0x2c08486ad0112 0x40028003001e 0x19b45dd87d48023)) (q (w 0x26c3e784b1014a 0x4428480a90fa6 0x56411487050016 0xc002800d0002) (w 0x4002800d040a 0x1624780008007 0xba005c5770005 0x1d4c39c82c9059a))) (q (q (w 0x5940c087528023 0xc00280090f76 0x15400840038002 0x1e540cc815911c2) (w 0x45424e8077001a 0x343ca800701da 0x2c14586790006 0x8199001e)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h45 h55 h57 h59 h61 h79 h92 h95 h97 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2499831 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4156,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1103 82),Z2045,(R u63 Z3271 63)⟩,⟨Z316,Z1267,Z2239,Z3594⟩,⟨Z565,Z1500,(R (R Z2615 u55 55) u59 59),Z3849⟩,⟨Z821,(R Z1795 u97 97),Z2870,Z4025⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1153 u31 31) u55 55),(R u57 Z2080 57),Z3339⟩,⟨Z400,(R u92 (R u82 Z1329 82) 92),Z2267,Z3644⟩,⟨(R Z643 u45 45),Z1527,Z2678,Z3883⟩,⟨Z936,(R u98 Z1841 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4049⟩⟩,⟨⟨(R u1 Z206 1),Z1199,(R u98 Z2152 98),Z3489⟩,⟨(R u65 Z446 65),(R u92 Z1427 92),Z2371,Z3749⟩,⟨Z720,Z1606,(R Z2751 u125 125),Z3914⟩,⟨(R u18 Z982 18),(R u98 Z1944 98),Z3071,Z4074⟩⟩,⟨⟨Z261,Z1227,Z2211,Z3542⟩,⟨Z522,Z1453,Z2460,Z3803⟩,⟨(R u15 Z781 15),Z1746,Z2799,Z3944⟩,⟨(R Z1046 u17 17),(R Z2006 u111 111),Z3220,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4161,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),Z2052,Z3317⟩,⟨(R u15 Z320 15),(R (R Z1285 u81 81) u121 121),Z2243,Z3614⟩,⟨(R Z590 u28 28),Z1504,(R u119 Z2639 119),Z3861⟩,⟨(R Z825 u79 79),(R u34 Z1801 34),Z2875,Z4032⟩⟩,⟨⟨(R u65 Z126 65),(R u119 Z1159 119),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3399⟩,⟨Z404,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2329,Z3680⟩,⟨(R (R Z667 u79 79) u109 109),Z1532,Z2692,Z3895⟩,⟨(R Z941 u17 17),(R (R Z1874 u33 33) u45 45),(R u57 Z2966 57),(R (R Z4055 u45 45) u109 109)⟩⟩,⟨⟨(R u1 Z213 1),Z1208,(R u98 Z2160 98),Z3496⟩,⟨(R u65 Z452 65),(R u92 Z1432 92),(R Z2380 u109 109),Z3762⟩,⟨(R u15 Z726 15),(R Z1630 u31 31),Z2757,Z3923⟩,⟨(R u82 Z1008 82),Z1958,(R (R Z3094 u28 28) u59 59),Z4103⟩⟩,⟨⟨Z288,Z1235,(R Z2220 u123 123),Z3553⟩,⟨(R u15 Z529 15),(R (R Z1470 u31 31) u61 61),(R (R Z2482 u111 111) u128 128),Z3817⟩,⟨(R u15 Z785 15),Z1766,(R u127 (R u119 Z2834 119) 127),Z3950⟩,⟨Z1058,Z2019,(R (R Z3226 u125 125) u128 128),(R (R Z4127 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1120 82),Z2057,Z3323⟩,⟨Z336,(R u18 Z1297 18),Z2255,Z3619⟩,⟨(R u92 Z607 92),Z1509,Z2653,Z3873⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R Z2883 u55 55),Z4038⟩⟩,⟨⟨(R u65 Z130 65),Z1185,(R u34 Z2122 34),Z3445⟩,⟨(R u1 Z417 1),(R u92 Z1369 92),Z2344,Z3697⟩,⟨Z674,Z1536,Z2700,Z3902⟩,⟨Z961,(R u34 Z1906 34),Z2977,Z4061⟩⟩,⟨⟨(R u65 Z226 65),Z1214,Z2179,Z3517⟩,⟨Z498,(R u92 Z1439 92),(R u63 (R u15 Z2401 15) 63),Z3773⟩,⟨(R (R u15 Z747 15) u31 31),(R u92 Z1649 92),Z2768,Z3929⟩,⟨Z1023,Z1971,(R u92 Z3117 92),Z4109⟩⟩,⟨⟨Z300,(R u57 Z1245 57),Z2224,Z3574⟩,⟨Z542,Z1479,(R Z2487 u128 128),Z3829⟩,⟨Z789,Z1777,(R u127 (R u119 Z2843 119) 127),Z3956⟩,⟨(R Z1071 u81 81),Z2026,(R u63 Z3235 63),(R (R Z4132 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1132,Z2063,Z3331⟩,⟨Z353,(R u82 Z1319 82),Z2259,Z3635⟩,⟨(R u15 Z620 15),Z1515,Z2664,Z3879⟩,⟨Z924,(R u98 Z1836 98),Z2897,Z4044⟩⟩,⟨⟨(R Z190 u66 66),Z1190,(R u34 Z2134 34),Z3464⟩,⟨(R u1 Z424 1),(R u92 Z1421 92),Z2367,Z3719⟩,⟨Z701,Z1541,(R (R Z2722 u55 55) u61 61),(R (R Z3908 u45 45) u109 109)⟩,⟨(R Z967 u81 81),(R u34 Z1922 34),Z3004,Z4068⟩⟩,⟨⟨(R u65 Z237 65),Z1223,(R Z2195 u59 59),Z3536⟩,⟨(R u15 Z513 15),(R u92 Z1444 92),Z2453,Z3793⟩,⟨Z777,(R u98 Z1735 98),Z2781,Z3935⟩,⟨Z1038,(R Z1984 u55 55),(R Z3198 u61 61),(R (R Z4114 u45 45) u109 109)⟩⟩,⟨⟨(R u15 Z309 15),(R u57 Z1254 57),Z2230,Z3579⟩,⟨Z558,(R (R Z1496 u95 95) u125 125),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3835⟩,⟨Z817,Z1789,(R u127 (R u119 Z2850 119) 127),Z4017⟩,⟨(R u18 Z1077 18),Z2039,(R u63 Z3267 63),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4157,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1107 82),Z2046,(R u63 Z3272 63)⟩,⟨(R u15 Z317 15),Z1273,Z2240,Z3596⟩,⟨Z572,Z1501,(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨Z822,(R Z1796 u97 97),Z2872,Z4028⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1154 u31 31) u55 55),(R (R Z2086 u33 33) u45 45),Z3341⟩,⟨Z401,(R u82 Z1332 82),Z2268,Z3651⟩,⟨Z650,Z1528,Z2681,Z3884⟩,⟨Z937,Z1852,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4050⟩⟩,⟨⟨(R u1 Z207 1),Z1200,(R u98 Z2154 98),Z3491⟩,⟨(R u65 Z447 65),(R u92 Z1428 92),Z2374,Z3756⟩,⟨Z721,Z1620,Z2753,Z3916⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),Z3085,Z4075⟩⟩,⟨⟨Z275,Z1228,(R (R Z2217 u111 111) u123 123),Z3543⟩,⟨(R u15 Z524 15),Z1455,Z2472,Z3806⟩,⟨(R u15 Z782 15),Z1763,(R Z2800 u114 114),Z3945⟩,⟨(R Z1048 u17 17),Z2011,Z3223,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4163,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1114 82),Z2054,Z3318⟩,⟨Z329,(R (R Z1286 u81 81) u121 121),Z2250,Z3616⟩,⟨(R u92 Z594 92),Z1506,(R Z2644 u123 123),Z3862⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1802 34),Z2878,Z4033⟩⟩,⟨⟨(R u65 Z127 65),(R Z1176 u95 95),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3412⟩,⟨Z405,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2341,Z3684⟩,⟨(R (R Z668 u79 79) u109 109),Z1533,(R Z2696 u114 114),Z3896⟩,⟨Z948,(R (R Z1877 u33 33) u45 45),(R u57 Z2968 57),Z4056⟩⟩,⟨⟨Z218,Z1210,(R u98 Z2161 98),Z3498⟩,⟨(R Z484 u2 2),(R u92 Z1433 92),(R u63 Z2390 63),Z3763⟩,⟨(R u15 Z729 15),(R (R Z1631 u28 28) u31 31),Z2761,Z3924⟩,⟨(R u92 (R u82 Z1010 82) 92),Z1959,(R (R Z3096 u28 28) u59 59),(R (R Z4104 u45 45) u109 109)⟩⟩,⟨⟨Z293,Z1236,(R (R Z2221 u111 111) u123 123),Z3559⟩,⟨(R u15 Z530 15),(R (R Z1471 u31 31) u61 61),(R (R Z2484 u111 111) u128 128),Z3823⟩,⟨(R u15 Z786 15),(R Z1768 u33 33),(R u127 (R u119 Z2837 119) 127),(R (R Z3951 u45 45) u109 109)⟩,⟨Z1063,Z2020,(R (R Z3227 u125 125) u128 128),(R (R Z4128 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1126,Z2058,Z3325⟩,⟨(R Z347 u79 79),(R u18 Z1305 18),Z2256,Z3620⟩,⟨Z613,Z1510,Z2654,Z3874⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1827 98),(R Z2884 u55 55),Z4039⟩⟩,⟨⟨Z159,Z1186,(R u34 Z2125 34),Z3460⟩,⟨(R u1 Z420 1),(R u92 Z1370 92),Z2345,Z3703⟩,⟨Z675,Z1538,Z2710,Z3903⟩,⟨Z963,(R u34 Z1910 34),Z2978,Z4063⟩⟩,⟨⟨(R u65 Z227 65),Z1216,Z2185,Z3519⟩,⟨(R Z507 u66 66),(R u92 Z1440 92),(R u63 (R u15 Z2402 15) 63),Z3784⟩,⟨(R (R u15 Z748 15) u31 31),(R (R Z1656 u95 95) u128 128),(R Z2776 u50 50),(R (R Z3930 u45 45) u109 109)⟩,⟨Z1025,(R Z1979 u55 55),(R (R Z3118 u123 123) u128 128),Z4110⟩⟩,⟨⟨(R u15 Z302 15),Z1247,Z2226,Z3575⟩,⟨Z547,Z1481,(R u57 Z2499 57),Z3830⟩,⟨Z814,Z1780,(R u127 (R u119 Z2846 119) 127),Z3957⟩,⟨(R Z1072 u81 81),Z2027,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1135,Z2064,Z3333⟩,⟨Z378,(R u82 Z1323 82),Z2261,Z3639⟩,⟨(R u15 Z621 15),Z1516,Z2665,Z3880⟩,⟨Z926,(R u98 Z1837 98),Z2901,Z4045⟩⟩,⟨⟨(R Z191 u66 66),Z1191,(R u98 Z2145 98),Z3465⟩,⟨(R u1 Z426 1),(R u92 Z1424 92),Z2368,Z3722⟩,⟨Z712,Z1542,(R (R Z2724 u55 55) u61 61),Z3909⟩,⟨Z970,(R u98 Z1936 98),(R (R Z3013 u114 114) u121 121),(R (R Z4069 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z238 65),Z1224,(R Z2196 u59 59),Z3538⟩,⟨(R u15 Z517 15),(R u92 Z1446 92),Z2456,Z3794⟩,⟨(R u15 Z778 15),(R u98 Z1736 98),Z2788,Z3936⟩,⟨Z1039,(R u119 Z1987 119),(R Z3199 u61 61),Z4115⟩⟩,⟨⟨Z310,(R Z1256 u17 17),Z2233,Z3589⟩,⟨(R Z559 u79 79),(R (R Z1497 u95 95) u125 125),Z2594,Z3837⟩,⟨Z818,Z1790,(R u127 (R u119 Z2852 119) 127),Z4019⟩,⟨(R u18 Z1081 18),Z2041,(R u63 Z3268 63),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4158,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1108 82),Z2047,(R u63 Z3273 63)⟩,⟨(R u15 Z318 15),(R Z1282 u81 81),Z2241,Z3602⟩,⟨Z574,Z1502,(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨Z823,Z1799,Z2873,Z4029⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1155 u31 31) u55 55),Z2094,Z3352⟩,⟨Z402,Z1341,Z2273,Z3663⟩,⟨Z652,Z1529,Z2682,Z3885⟩,⟨(R Z938 u17 17),Z1855,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4053⟩⟩,⟨⟨(R u1 Z211 1),Z1202,(R u98 Z2157 98),Z3493⟩,⟨(R u65 Z449 65),(R u92 Z1429 92),Z2375,Z3758⟩,⟨Z723,(R (R Z1628 u28 28) u31 31),Z2755,Z3917⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1949 98),(R Z3092 u59 59),Z4077⟩⟩,⟨⟨Z281,Z1230,(R Z2218 u111 111),Z3546⟩,⟨(R u15 Z525 15),Z1464,Z2474,Z3810⟩,⟨(R u15 Z783 15),Z1764,(R Z2802 u114 114),Z3946⟩,⟨Z1051,Z2013,(R (R Z3224 u125 125) u128 128),Z4123⟩⟩⟩,⟨⟨⟨⟨Z88,Z4164,Z88,Z88⟩,(R u82 Z1115 82),Z2055,Z3319⟩,⟨Z330,(R u18 Z1293 18),Z2253,Z3617⟩,⟨(R u92 Z597 92),Z1507,Z2647,Z3866⟩,⟨(R u82 Z906 82),(R u34 Z1803 34),(R Z2880 u55 55),Z4034⟩⟩,⟨⟨(R u65 Z128 65),Z1182,Z2117,Z3434⟩,⟨(R u1 Z411 1),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2342,Z3686⟩,⟨(R (R Z670 u79 79) u109 109),Z1534,(R Z2697 u114 114),Z3900⟩,⟨Z949,(R (R Z1900 u97 97) u109 109),(R u57 Z2969 57),Z4059⟩⟩,⟨⟨(R u65 Z221 65),Z1211,Z2170,Z3500⟩,⟨Z486,(R u92 Z1437 92),(R u63 (R u15 Z2392 15) 63),Z3764⟩,⟨(R u15 Z735 15),(R u92 Z1643 92),Z2762,Z3925⟩,⟨(R u92 (R u82 Z1011 82) 92),Z1962,(R u92 Z3112 92),Z4105⟩⟩,⟨⟨(R Z296 u66 66),(R u57 Z1239 57),(R (R Z2222 u111 111) u123 123),Z3560⟩,⟨(R u15 Z531 15),(R (R Z1473 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3826⟩,⟨(R u15 Z787 15),(R Z1769 u33 33),(R u127 (R u119 Z2840 119) 127),Z3952⟩,⟨Z1064,Z2021,(R Z3228 u125 125),(R (R Z4129 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1129,Z2059,Z3327⟩,⟨(R Z348 u79 79),(R u18 Z1306 18),Z2257,Z3632⟩,⟨Z618,Z1512,Z2655,Z3875⟩,⟨Z917,(R u98 Z1828 98),(R u119 Z2891 119),(R (R Z4040 u45 45) u109 109)⟩⟩,⟨⟨(R Z164 u2 2),Z1187,(R u34 Z2126 34),Z3462⟩,⟨(R u1 Z421 1),(R u92 Z1375 92),Z2349,Z3704⟩,⟨Z681,Z1539,Z2719,Z3906⟩,⟨(R Z964 u81 81),(R u34 Z1911 34),(R Z2991 u50 50),Z4064⟩⟩,⟨⟨(R u65 Z231 65),Z1217,(R Z2191 u59 59),Z3521⟩,⟨(R Z509 u66 66),(R u92 Z1441 92),Z2435,Z3787⟩,⟨(R (R u15 Z749 15) u31 31),(R u34 Z1723 34),(R Z2778 u50 50),Z3931⟩,⟨Z1027,(R Z1982 u55 55),Z3177,Z4112⟩⟩,⟨⟨(R u15 Z305 15),(R u57 Z1248 57),Z2228,Z3577⟩,⟨Z548,(R Z1494 u95 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3831⟩,⟨Z815,Z1781,(R u127 (R u119 Z2847 119) 127),Z3959⟩,⟨(R Z1075 u81 81),Z2028,(R u63 Z3265 63),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1141,(R u57 Z2067 57),Z3335⟩,⟨Z395,(R u92 (R u82 Z1325 82) 92),Z2262,Z3641⟩,⟨(R u15 Z630 15),Z1519,(R Z2670 u50 50),Z3881⟩,⟨Z934,(R u98 Z1839 98),(R Z2911 u128 128),Z4046⟩⟩,⟨⟨Z194,Z1192,(R u98 Z2148 98),Z3467⟩,⟨(R u65 Z440 65),(R u92 Z1425 92),Z2369,Z3724⟩,⟨Z718,Z1546,(R (R Z2726 u55 55) u61 61),Z3912⟩,⟨(R u18 Z971 18),(R u98 Z1942 98),(R (R Z3015 u114 114) u121 121),Z4070⟩⟩,⟨⟨(R u65 Z239 65),Z1225,Z2200,Z3539⟩,⟨(R u15 Z518 15),Z1447,Z2458,Z3799⟩,⟨(R u15 Z779 15),(R u98 Z1739 98),Z2793,Z3938⟩,⟨Z1043,(R u119 Z1990 119),(R Z3200 u61 61),Z4118⟩⟩,⟨⟨(R u15 Z314 15),Z1262,Z2235,Z3591⟩,⟨(R Z560 u79 79),(R Z1498 u125 125),Z2598,Z3842⟩,⟨Z819,Z1792,(R u119 Z2855 119),Z4022⟩,⟨(R u18 Z1087 18),Z2042,(R u63 Z3269 63),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),Z2051,(R u63 Z3274 63)⟩,⟨Z319,(R (R Z1283 u81 81) u121 121),Z2242,Z3613⟩,⟨(R Z588 u28 28),Z1503,(R (R Z2620 u55 55) u59 59),Z3860⟩,⟨(R Z824 u79 79),(R u34 Z1800 34),Z2874,Z4030⟩⟩,⟨⟨(R u65 Z125 65),Z1158,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3363⟩,⟨Z403,Z1355,Z2275,Z3670⟩,⟨(R (R Z666 u79 79) u109 109),Z1530,Z2690,Z3886⟩,⟨(R Z940 u17 17),Z1868,Z2965,Z4054⟩⟩,⟨⟨(R u1 Z212 1),Z1205,(R u98 Z2158 98),Z3495⟩,⟨(R u65 Z450 65),(R u92 Z1430 92),(R Z2377 u109 109),Z3760⟩,⟨(R u15 Z725 15),(R (R Z1629 u28 28) u31 31),Z2756,Z3918⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z1950 98),(R (R Z3093 u28 28) u59 59),Z4078⟩⟩,⟨⟨Z287,Z1231,(R (R Z2219 u111 111) u123 123),Z3547⟩,⟨Z528,(R (R Z1469 u31 31) u61 61),Z2476,Z3813⟩,⟨(R u15 Z784 15),Z1765,(R Z2804 u114 114),Z3949⟩,⟨Z1057,Z2016,(R (R Z3225 u125 125) u128 128),(R (R Z4124 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4167,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1119 82),Z2056,Z3321⟩,⟨Z332,(R u18 Z1296 18),Z2254,Z3618⟩,⟨(R u92 Z601 92),Z1508,Z2652,Z3868⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),(R Z2881 u55 55),Z4035⟩⟩,⟨⟨(R u65 Z129 65),Z1184,(R u34 Z2119 34),Z3437⟩,⟨(R u1 Z415 1),(R (R Z1367 u31 31) u59 59),Z2343,Z3688⟩,⟨Z671,Z1535,(R Z2699 u114 114),Z3901⟩,⟨Z960,(R (R Z1903 u97 97) u109 109),(R u57 Z2972 57),Z4060⟩⟩,⟨⟨(R u65 Z225 65),Z1213,Z2174,Z3505⟩,⟨Z497,(R u92 Z1438 92),(R u63 Z2399 63),Z3765⟩,⟨(R u15 Z742 15),(R u92 Z1644 92),Z2767,Z3928⟩,⟨(R u82 Z1012 82),Z1965,(R u92 Z3113 92),Z4108⟩⟩,⟨⟨(R Z298 u66 66),(R u57 Z1242 57),Z2223,Z3572⟩,⟨Z532,Z1478,(R (R Z2486 u111 111) u128 128),Z3828⟩,⟨Z788,(R Z1770 u33 33),(R u127 (R u119 Z2841 119) 127),Z3955⟩,⟨Z1069,Z2025,(R Z3229 u128 128),(R (R Z4131 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1130,Z2060,Z3328⟩,⟨(R Z352 u79 79),(R u92 (R u82 Z1316 82) 92),Z2258,Z3633⟩,⟨(R u15 Z619 15),Z1513,Z2656,Z3876⟩,⟨Z922,(R u98 Z1829 98),(R u119 Z2895 119),Z4041⟩⟩,⟨⟨Z173,Z1189,(R u34 Z2128 34),Z3463⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),(R Z2354 u45 45),Z3706⟩,⟨Z699,Z1540,(R (R Z2721 u55 55) u61 61),Z3907⟩,⟨(R Z966 u81 81),(R u34 Z1916 34),Z3003,Z4067⟩⟩,⟨⟨(R u65 Z232 65),Z1222,(R Z2193 u59 59),Z3524⟩,⟨Z512,(R u92 Z1442 92),Z2448,Z3789⟩,⟨(R (R u15 Z750 15) u31 31),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2779 u50 50),Z3934⟩,⟨Z1037,(R Z1983 u55 55),Z3195,Z4113⟩⟩,⟨⟨(R u15 Z308 15),(R u57 Z1251 57),Z2229,Z3578⟩,⟨Z554,(R (R Z1495 u95 95) u125 125),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3833⟩,⟨Z816,Z1782,(R u127 (R u119 Z2849 119) 127),Z3960⟩,⟨Z1076,Z2031,(R u63 Z3266 63),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1151 u31 31) u55 55),(R u57 Z2074 57),Z3337⟩,⟨Z399,(R u92 (R u82 Z1328 82) 92),Z2266,Z3642⟩,⟨(R u15 Z632 15),Z1525,(R Z2673 u50 50),Z3882⟩,⟨Z935,(R u98 Z1840 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4048⟩⟩,⟨⟨(R u1 Z205 1),Z1197,(R u98 Z2151 98),Z3488⟩,⟨(R u65 Z443 65),(R u92 Z1426 92),Z2370,Z3745⟩,⟨Z719,Z1551,(R u119 Z2730 119),Z3913⟩,⟨(R u18 Z974 18),(R u98 Z1943 98),(R (R Z3016 u114 114) u121 121),Z4073⟩⟩,⟨⟨Z249,Z1226,Z2205,Z3540⟩,⟨(R u15 Z519 15),Z1452,Z2459,Z3800⟩,⟨(R u15 Z780 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2794,Z3939⟩,⟨(R Z1044 u17 17),(R u119 Z2003 119),(R Z3201 u61 61),Z4119⟩⟩,⟨⟨(R u15 Z315 15),Z1264,Z2236,Z3593⟩,⟨(R Z564 u79 79),(R (R Z1499 u95 95) u125 125),Z2604,Z3848⟩,⟨Z820,(R Z1794 u97 97),Z2859,(R (R Z4024 u45 45) u109 109)⟩,⟨(R u18 Z1089 18),Z2044,(R u63 Z3270 63),Z4154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
