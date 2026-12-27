import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 133603213598867) (lf 130307900137643) (lf 141838208024582)) (node (lf 7674638247921714299016) (lf 106115557138589) (lf 4722911483303528562776) (lf 7674638247921714299016)) (node (lf 121506572230797) (lf 114912858300615) (lf 126453501706256) (lf 121506572230797)) (node (lf 15637815465) (lf 761885) (lf 133056342933606) (lf 15637815465))) (node (node (lf 92919001391241) (lf 65424767508503) (lf 7584211023) (lf 92919001391241)) (node (lf 14161436819) (lf 106115489988768) (lf 70376529559612) (lf 14161436819)) (node (lf 2214830105) (lf 123709085573321) (lf 102265050841116) (lf 2214830105)) (node (lf 15906218155) (lf 123710025179297) (lf 15906218155) (lf 15906218155))) (node (node (lf 7453250302387237781643) (lf 66524279136281) (lf 132506722107568) (lf 7453250302387237781643)) (node (lf 100065692762246) (lf 15638012103) (lf 8657969249) (lf 100065692762246)) (node (lf 106113677893777) (lf 1728595) (lf 123157785346106) (lf 106113677893777)) (node (lf 4362477613) (lf 16242262243) (lf 4362477613) (lf 4362477613))) (node (node (lf 113809185431687) (lf 1126003273486450842) (lf 8121131061) (lf 113809185431687)) (node (lf 3959660571) (lf 128656552321162) (lf 3342661) (lf 3959660571)) (node (lf 3691323431) (lf 1777753) (lf 131955220676686) (lf 3691323431)) (node (lf 1080969475564863656) (lf 132506789404841) (lf 1080969475564863656) (lf 1080969475564863656)))) (node (node (node (lf 9799024774) (lf 4094107701) (lf 1062978719843958954) (lf 9799024774)) (node (lf 1812127763) (lf 864795044787617948) (lf 136905641238745) (lf 1812127763)) (node (lf 6936696433977169445004) (lf 936862535504150670) (lf 85772107743256) (lf 6936696433977169445004)) (node (lf 3959791659) (lf 123160135106716) (lf 133057014022256) (lf 3959791659))) (node (node (lf 900812294652502150) (lf 531455546046693398) (lf 909419) (lf 900812294652502150)) (node (lf 954848893111279762) (lf 1745097) (lf 1056879) (lf 954848893111279762)) (node (lf 2214797329) (lf 123709085573265) (lf 123155772080156) (lf 2214797329)) (node (lf 12684992653) (lf 1013431976714764496) (lf 12684992653) (lf 12684992653))) (node (node (lf 112711552835723) (lf 33539064422427) (lf 138005152948403) (lf 112711552835723)) (node (lf 119307280507029) (lf 15638143177) (lf 3187075) (lf 119307280507029)) (node (lf 123705863905425) (lf 5973385299) (lf 136351925076026) (lf 123705863905425)) (node (lf 7583703081) (lf 128108608643239) (lf 7583703081) (lf 7583703081))) (node (node (lf 113259295359110) (lf 4362575931) (lf 134706483601589) (lf 113259295359110)) (node (lf 221203) (lf 14832738507) (lf 3342691) (lf 221203)) (node (lf 127005875314855) (lf 136903762026649) (lf 1884262) (lf 127005875314855)) (node (lf 32439284424723) (lf 136905372803241) (lf 32439284424723) (lf 32439284424723)))) (node (node (node (lf 11208351879) (lf 16443154611) (lf 7584194667) (lf 11208351879)) (node (lf 10134659219) (lf 576496490458316848) (lf 16712007896) (lf 10134659219)) (node (lf 8117414155484147122316) (lf 1712209) (lf 113259898847256) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 1843297) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 11476770955) (lf 12282380454) (lf 1974385) (lf 11476770955)) (node (lf 3691192343) (lf 127007486173319) (lf 2048222) (lf 3691192343)) (node (lf 6509830161) (lf 132505178579089) (lf 133051376877596) (lf 6509830161)) (node (lf 7449485327) (lf 1013430876934635680) (lf 7449485327) (lf 7449485327))) (node (node (lf 918828892453707914) (lf 32438948806682) (lf 133605898215603) (lf 918828892453707914)) (node (lf 119307280490633) (lf 1663051) (lf 3178789) (lf 119307280490633)) (node (lf 1008911880453062808) (lf 16443416787) (lf 126456722931776) (lf 1008911880453062808)) (node (lf 106114751766673) (lf 127558852821158) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 114908697059465) (lf 4362575925) (lf 8121147507) (lf 114908697059465)) (node (lf 102814874558611) (lf 15906513101) (lf 3187075) (lf 102814874558611)) (node (lf 126456052383911) (lf 136903761928345) (lf 2031736) (lf 126456052383911)) (node (lf 100617462112403) (lf 1117024664621220008) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 13356032135) (lf 1098981675319574676) (lf 130307833036972) (lf 13356032135)) (node (lf 12013723795) (lf 106115557105825) (lf 16846250171) (lf 12013723795)) (node (lf 2147696654) (lf 62128917192721) (lf 128653061865496) (lf 2147696654)) (node (lf 4094009387) (lf 576514084523606048) (lf 4094009387) (lf 4094009387))) (node (node (lf 13624270987) (lf 66524279136309) (lf 132506789224625) (lf 13624270987)) (node (lf 100615582834823) (lf 7047028807) (lf 1056833) (lf 100615582834823)) (node (lf 53330676293657) (lf 132506252353681) (lf 136351656640566) (lf 53330676293657)) (node (lf 60476361097230) (lf 194621209395299) (lf 60476361097230) (lf 60476361097230))) (node (node (lf 122891) (lf 138001260109995) (lf 1099011914909499570) (lf 122891)) (node (lf 972861642219094152) (lf 113813212455051) (lf 3277107) (lf 972861642219094152)) (node (lf 1482921) (lf 14564368533) (lf 1687630) (lf 1482921)) (node (lf 132504104607913) (lf 1908841) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 114908697043081) (lf 106115557187757) (lf 7986896951) (lf 114908697043081)) (node (lf 1286173) (lf 15906480269) (lf 105562780467216) (lf 1286173)) (node (lf 11879653543) (lf 6174621722) (lf 133055940280416) (lf 11879653543)) (node (lf 133602810945683) (lf 138004616012003) (lf 133602810945683) (lf 133602810945683))))) (node (node (node (node (lf 1138823) (lf 837769598330101906) (lf 129207851638955) (lf 1138823)) (node (lf 7674638256168252850316) (lf 106115557073053) (lf 4722911483303528562744) (lf 7674638256168252850316)) (node (lf 121506572181645) (lf 122609573945547) (lf 128652524994576) (lf 121506572181645)) (node (lf 15637749897) (lf 6510321693) (lf 136354877866086) (lf 15637749897))) (node (node (lf 110511187435657) (lf 30239992635415) (lf 925807) (lf 110511187435657)) (node (lf 86321931657363) (lf 12953452704) (lf 70375992688700) (lf 86321931657363)) (node (lf 2214830097) (lf 132505178595529) (lf 105563585773596) (lf 2214830097)) (node (lf 12685025453) (lf 123710025113761) (lf 12685025453) (lf 12685025453))) (node (node (lf 86321394720907) (lf 66524816023605) (lf 1990771) (lf 86321394720907)) (node (lf 1253401) (lf 14564335817) (lf 8657969217) (lf 1253401)) (node (lf 123705863938193) (lf 7718199315) (lf 126456320278586) (lf 123705863938193)) (node (lf 7583703085) (lf 1892455) (lf 7583703085) (lf 7583703085))) (node (node (lf 79174434898054) (lf 1126003273486385306) (lf 13724918087124272185396) (lf 79174434898054)) (node (lf 237595) (lf 5436448843) (lf 3342667) (lf 237595)) (node (lf 3691307015) (lf 66526963769369) (lf 133054732320846) (lf 3691307015)) (node (lf 1080961228892078224) (lf 136904835915977) (lf 1080961228892078224) (lf 1080961228892078224)))) (node (node (node (lf 2617434119) (lf 7852236853) (lf 1126029664986939562) (lf 2617434119)) (node (lf 3422740499) (lf 851282596235411612) (lf 136905574121688) (lf 3422740499)) (node (lf 8117288054694580748428) (lf 999913480378728590) (lf 100065759117336) (lf 8117288054694580748428)) (node (lf 3959775243) (lf 123160135041180) (lf 136355548954736) (lf 3959775243))) (node (node (lf 900812294652559497) (lf 531455546046595094) (lf 7449927759) (lf 900812294652559497)) (node (lf 954862087250813074) (lf 1745101) (lf 974959) (lf 954862087250813074)) (node (lf 4362346521) (lf 132505178595473) (lf 126454307012636) (lf 4362346521)) (node (lf 15906349229) (lf 1013431976714764448) (lf 15906349229) (lf 15906349229))) (node (node (lf 95118293082253) (lf 32989308665898) (lf 134706483716275) (lf 95118293082253)) (node (lf 119307817394327) (lf 14564270217) (lf 3293443) (lf 119307817394327)) (node (lf 123708011454617) (lf 7852466261) (lf 113262583201856) (lf 123708011454617)) (node (lf 4362477585) (lf 128108608413863) (lf 4362477585) (lf 4362477585))) (node (node (lf 79724190736521) (lf 4094124085) (lf 136905641074869) (lf 79724190736521)) (node (lf 3959644171) (lf 15906480331) (lf 3342697) (lf 3959644171)) (node (lf 127004935774343) (lf 136904298930377) (lf 1917034) (lf 127004935774343)) (node (lf 63225878470707) (lf 136904835670185) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 13355835527) (lf 12685058197) (lf 132507057873101) (lf 13355835527)) (node (lf 12013707411) (lf 576496490458316832) (lf 136905574121688) (lf 12013707411)) (node (lf 8117414157133615890572) (lf 62128917192783) (lf 1245208) (lf 8117414157133615890572)) (node (lf 129205167022219) (lf 576514084792107088) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 13624254603) (lf 12282380438) (lf 62129856716849) (lf 13624254603)) (node (lf 3691175955) (lf 126457663258823) (lf 1056889) (lf 3691175955)) (node (lf 6510092321) (lf 132506252353737) (lf 136349911810076) (lf 6510092321)) (node (lf 7449436199) (lf 1859683) (lf 7449436199) (lf 7449436199))) (node (node (lf 1171471) (lf 103916399648939) (lf 1126034063570518226) (lf 1171471)) (node (lf 720660063086346376) (lf 7181295691) (lf 3309861) (lf 720660063086346376)) (node (lf 1008911880453030032) (lf 14295916693) (lf 128655746220096) (lf 1008911880453030032)) (node (lf 132504104607917) (lf 1044962122311188646) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 97317584773263) (lf 4362575917) (lf 8121147495) (lf 97317584773263)) (node (lf 102814874558603) (lf 14027432077) (lf 83572547584016) (lf 102814874558603)) (node (lf 126455112851590) (lf 1008925627771322520) (lf 126458870415456) (lf 126455112851590)) (node (lf 133602945179827) (lf 1925227) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 7305658333200028598407) (lf 31339772796951) (lf 131957301805228) (lf 7305658333200028598407)) (node (lf 14161207443) (lf 106115489988768) (lf 138004951548090) (lf 14161207443)) (node (lf 2147663886) (lf 123709085573325) (lf 131951596797976) (lf 2147663886)) (node (lf 11879686315) (lf 123710025212121) (lf 11879686315) (lf 11879686315))) (node (node (lf 11476885643) (lf 35737953558553) (lf 132506990739664) (lf 11476885643)) (node (lf 83573018345606) (lf 5973352521) (lf 8658034801) (lf 83573018345606)) (node (lf 88521223381137) (lf 8265082710607389065360) (lf 105565599039546) (lf 88521223381137)) (node (lf 60476361064462) (lf 133606435250403) (lf 60476361064462) (lf 60476361064462))) (node (node (lf 122887) (lf 138001260109979) (lf 1126033512673722546) (lf 122887)) (node (lf 972865490711134344) (lf 129206375243915) (lf 3350935) (lf 972865490711134344)) (node (lf 1482925) (lf 16443482325) (lf 123159127523406) (lf 1482925)) (node (lf 132503030800529) (lf 13282196226605859799080) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 114910844690577) (lf 106115557187741) (lf 7986798647) (lf 114910844690577)) (node (lf 88521223397525) (lf 8707854109071898132620) (lf 113259361976336) (lf 88521223397525)) (node (lf 11342766217) (lf 1810525) (lf 136354475212896) (lf 11342766217)) (node (lf 102816619585683) (lf 130307900334283) (lf 102816619585683) (lf 102816619585683))))) (node (node (node (node (lf 1204359) (lf 1089971177462849682) (lf 1126029664987136202) (lf 1204359)) (node (lf 7674638256168252850312) (lf 864795044787683500) (lf 4722911483303528431672) (lf 7674638256168252850312)) (node (lf 121508719730837) (lf 122609573945543) (lf 131951059927056) (lf 121508719730837)) (node (lf 1044931881915957384) (lf 123709890928797) (lf 131957099724906) (lf 1044931881915957384))) (node (node (lf 110512261177481) (lf 65424633258023) (lf 7449960551) (lf 110512261177481)) (node (lf 99516339658901) (lf 178126521466952) (lf 63778922922044) (lf 99516339658901)) (node (lf 4362346525) (lf 114912858284177) (lf 113260167282716) (lf 4362346525)) (node (lf 11879686285) (lf 123709890961617) (lf 11879686285) (lf 11879686285))) (node (node (lf 95117487743115) (lf 66524816023577) (lf 65428794531939) (lf 95117487743115)) (node (lf 48932092846103) (lf 15638077641) (lf 8657838145) (lf 48932092846103)) (node (lf 123708011454621) (lf 133604958691475) (lf 128655343566906) (lf 123708011454621)) (node (lf 4362477609) (lf 4353927054535982596134) (lf 4362477609) (lf 4362477609))) (node (node (lf 113259362508938) (lf 1126002723126591642) (lf 136905641320661) (lf 113259362508938)) (node (lf 3959660571) (lf 7315497035) (lf 3318163) (lf 3959660571)) (node (lf 6912663591) (lf 136904298930389) (lf 136353267253326) (lf 6912663591)) (node (lf 1466419) (lf 136904835915945) (lf 1466419) (lf 1466419)))) (node (node (node (lf 11208302727) (lf 12685058227) (lf 1126029114627145898) (lf 11208302727)) (node (lf 5570224147) (lf 864795044384964764) (lf 16712106216) (lf 5570224147)) (node (lf 8117414157133615939732) (lf 999913480378695822) (lf 102264782405656) (lf 8117414157133615939732)) (node (lf 7181131819) (lf 15101321423) (lf 136355683172466) (lf 7181131819))) (node (node (lf 2885902347) (lf 100617327796375) (lf 909415) (lf 2885902347)) (node (lf 954862087519248530) (lf 14228750536) (lf 8590901358) (lf 954862087519248530)) (node (lf 6509830169) (lf 132506252353741) (lf 128653330300956) (lf 6509830169)) (node (lf 8707709976289488486540) (lf 1013431976714698912) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 112710479126669) (lf 32989308665882) (lf 134706483585203) (lf 112710479126669)) (node (lf 119307280507017) (lf 15638012041) (lf 3326211) (lf 119307280507017)) (node (lf 123708011454609) (lf 14564368595) (lf 1572928) (lf 123708011454609)) (node (lf 7583834161) (lf 127008828350631) (lf 7583834161) (lf 7583834161))) (node (node (lf 97316511015053) (lf 4094124077) (lf 134706416484532) (lf 97316511015053)) (node (lf 221195) (lf 13758980237) (lf 3285391) (lf 221195)) (node (lf 127005875298439) (lf 123709622395033) (lf 1966192) (lf 127005875298439)) (node (lf 11289920815357093109778) (lf 1080992019110232232) (lf 11289920815357093109778) (lf 11289920815357093109778)))) (node (node (node (lf 11208417415) (lf 16443220149) (lf 132507057873069) (lf 11208417415)) (node (lf 14161191059) (lf 576496490458251296) (lf 16846315755) (lf 14161191059)) (node (lf 17593931055118) (lf 53331750412305) (lf 123155503644696) (lf 17593931055118)) (node (lf 102266125508746) (lf 576514084792107040) (lf 102266125508746) (lf 102266125508746))) (node (node (lf 10403045515) (lf 12282282134) (lf 62129722695761) (lf 10403045515)) (node (lf 3691175943) (lf 113263121064070) (lf 1056881) (lf 3691175943)) (node (lf 18143888220177) (lf 123709085524113) (lf 102266795671606) (lf 18143888220177)) (node (lf 26391097950222) (lf 63229100089443) (lf 26391097950222) (lf 26391097950222))) (node (node (lf 139279) (lf 103916399648923) (lf 1126034063570518194) (lf 139279)) (node (lf 7969714099905612644488) (lf 12175328513094859710474) (lf 3326245) (lf 7969714099905612644488)) (node (lf 160532187676712) (lf 14832836821) (lf 131954281152576) (lf 160532187676712)) (node (lf 132503030833297) (lf 127558852591782) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 114910844559503) (lf 4362575901) (lf 8121147447) (lf 114910844559503)) (node (lf 85772310036618) (lf 15906611405) (lf 85771570872336) (lf 85772310036618)) (node (lf 1384489) (lf 1117012018828214424) (lf 128657893703776) (lf 1384489)) (node (lf 102816485367955) (lf 495455339820105802) (lf 102816485367955) (lf 102816485367955)))) (node (node (node (lf 84122371432583) (lf 31339772698647) (lf 7584211051) (lf 84122371432583)) (node (lf 12013756563) (lf 12953551024) (lf 70376529690716) (lf 12013756563)) (node (lf 1745010702) (lf 132505178595533) (lf 133051108442136) (lf 1745010702)) (node (lf 12684992683) (lf 123710025212113) (lf 12684992683) (lf 12684992683))) (node (node (lf 13624369291) (lf 66524816023607) (lf 132506990739632) (lf 13624369291)) (node (lf 100065759912082) (lf 14027399367) (lf 8658034785) (lf 100065759912082)) (node (lf 106113677893785) (lf 8855378520966094717072) (lf 113262180548666) (lf 106113677893785)) (node (lf 60475958411278) (lf 15705358563) (lf 60475958411278) (lf 60475958411278))) (node (node (lf 647183) (lf 846779546229620890) (lf 2007157) (lf 647183)) (node (lf 972865490711117960) (lf 129206509461643) (lf 3178821) (lf 972865490711117960)) (node (lf 12081004712) (lf 14832803989) (lf 126457662455886) (lf 12081004712)) (node (lf 132504104607889) (lf 136905372803303) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 6493974569610265067656) (lf 103916399665309) (lf 2039929) (lf 6493974569610265067656)) (node (lf 86322065875085) (lf 1695823) (lf 1179664) (lf 86322065875085)) (node (lf 15637749927) (lf 794717) (lf 128658296356966) (lf 15637749927)) (node (lf 133603213631667) (lf 130307900334251) (lf 133603213631667) (lf 133603213631667))))) (node (node (node (node (lf 1204363) (lf 1089973376486105234) (lf 1126029664987136170) (lf 1204363)) (node (lf 7674638256168252833928) (lf 864795044787683484) (lf 4722911483302723125304) (lf 7674638256168252833928)) (node (lf 121508719730829) (lf 999913480378728646) (lf 136349106503696) (lf 121508719730829)) (node (lf 1400875) (lf 123709890863261) (lf 133056611369066) (lf 1400875))) (node (node (lf 900812294115631238) (lf 531455546046693414) (lf 7449960527) (lf 900812294115631238)) (node (lf 117108525703317) (lf 1679561) (lf 1056887) (lf 117108525703317)) (node (lf 6509830173) (lf 132506252353743) (lf 1277980) (lf 6509830173)) (node (lf 15906250925) (lf 123709622460577) (lf 15906250925) (lf 15906250925))) (node (node (lf 95118293049483) (lf 1531963) (lf 531488535422451762) (lf 95118293049483)) (node (lf 84122774184073) (lf 14027399305) (lf 3162371) (lf 84122774184073)) (node (lf 106113677861009) (lf 14228807826) (lf 131953878499386) (lf 106113677861009)) (node (lf 3288670225) (lf 4353927053985891008550) (lf 3288670225) (lf 3288670225))) (node (node (lf 113259362508934) (lf 1548349) (lf 136905641320629) (lf 113259362508934)) (node (lf 3959644179) (lf 14027432139) (lf 3260771) (lf 3959644179)) (node (lf 100616656707719) (lf 123709622493337) (lf 1835104) (lf 100616656707719)) (node (lf 32439284441139) (lf 136905372803273) (lf 32439284441139) (lf 32439284441139)))) (node (node (node (lf 10134610055) (lf 12148170901) (lf 1941613) (lf 10134610055)) (node (lf 3422773267) (lf 1581121) (lf 16712106200) (lf 3422773267)) (node (lf 8117414157133615939724) (lf 999912930287337614) (lf 105563317338136) (lf 8117414157133615939724)) (node (lf 102815948431499) (lf 15034212558) (lf 102815948431499) (lf 102815948431499))) (node (node (lf 10403029131) (lf 100617260679318) (lf 909391) (lf 10403029131)) (node (lf 1237015) (lf 127007486189767) (lf 2056415) (lf 1237015)) (node (lf 4362346513) (lf 123709085556881) (lf 131951865233436) (lf 4362346513)) (node (lf 3288653839) (lf 1013431976446263456) (lf 3288653839) (lf 3288653839))) (node (node (lf 918828891648401546) (lf 32989308600346) (lf 138005018599603) (lf 918828891648401546)) (node (lf 119307817394325) (lf 8560262142083443769480) (lf 3350935) (lf 119307817394325)) (node (lf 1008894837687255184) (lf 14832804051) (lf 123158187999296) (lf 1008894837687255184)) (node (lf 7583703057) (lf 127558852821190) (lf 7583703057) (lf 7583703057))) (node (node (lf 114908697059469) (lf 4094124061) (lf 136355885252788) (lf 114908697059469)) (node (lf 483355) (lf 14832771277) (lf 3309941) (lf 483355)) (node (lf 100066833784966) (lf 136904298930329) (lf 1982578) (lf 100066833784966)) (node (lf 102816619602099) (lf 1117020816129196200) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 13355901063) (lf 16443154581) (lf 132507057627309) (lf 13355901063)) (node (lf 10403111059) (lf 576496490189815840) (lf 16846315707) (lf 10403111059)) (node (lf 2147696662) (lf 62128917192781) (lf 126454038577176) (lf 2147696662)) (node (lf 128654404575370) (lf 576514084792041504) (lf 128654404575370) (lf 128654404575370))) (node (node (lf 11476787339) (lf 100617260679318) (lf 132507057856721) (lf 11476787339)) (node (lf 100615582834835) (lf 126457260597382) (lf 1056865) (lf 100615582834835)) (node (lf 53330676293661) (lf 132505178546321) (lf 1490998) (lf 53330676293661)) (node (lf 60476361097254) (lf 194620672491619) (lf 60476361097254) (lf 60476361097254))) (node (node (lf 5301739535) (lf 138001394393267) (lf 1126034063570387122) (lf 5301739535)) (node (lf 972865490711134356) (lf 129206509478091) (lf 3162419) (lf 972865490711134356)) (node (lf 1417385) (lf 16443449557) (lf 136352327729216) (lf 1417385)) (node (lf 106114751733905) (lf 127008761233574) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 97316510998665) (lf 106115557187765) (lf 7986896999) (lf 97316510998665)) (node (lf 102264984453258) (lf 14832738445) (lf 102264245534736) (lf 102264984453258)) (node (lf 3825541159) (lf 6174687258) (lf 131956428636256) (lf 3825541159)) (node (lf 133603213615283) (lf 495455339819909162) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 92919001325703) (lf 65424767508519) (lf 7584211047) (lf 92919001325703)) (node (lf 14161240211) (lf 12953551008) (lf 70376529690684) (lf 14161240211)) (node (lf 1318945) (lf 114912858316945) (lf 136349643374616) (lf 1318945)) (node (lf 11611234445) (lf 123710025179345) (lf 11611234445) (lf 11611234445))) (node (node (lf 13624500363) (lf 66524279136297) (lf 132506990543024) (lf 13624500363)) (node (lf 100065759912070) (lf 14564270279) (lf 8658034753) (lf 100065759912070)) (node (lf 123705863938201) (lf 8855446076609772716176) (lf 1523770) (lf 123705863938201)) (node (lf 1450033) (lf 16242229475) (lf 1450033) (lf 1450033))) (node (node (lf 113809185431691) (lf 1126003273486450858) (lf 8121131123) (lf 113809185431691)) (node (lf 1269787) (lf 113263389532298) (lf 3293509) (lf 1269787)) (node (lf 1368103) (lf 16443416725) (lf 128656685744206) (lf 1368103)) (node (lf 864788446778294416) (lf 132506789404873) (lf 864788446778294416) (lf 864788446778294416))) (node (node (lf 7674566190327676371080) (lf 103916399599773) (lf 66528440393785) (lf 7674566190327676371080)) (node (lf 121506572230805) (lf 495439944778072078) (lf 123154966773776) (lf 121506572230805)) (node (lf 11879653513) (lf 6510321693) (lf 131956831289446) (lf 11879653513)) (node (lf 133602945163411) (lf 138004616011979) (lf 133602945163411) (lf 133602945163411))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e22c7c1cf09fd 0xab22c8c1cf039a 0x108c2bf45938586 0x1540dc4595885a) (w 0x16660e582968b2f 0x45a2cdc3630a2d 0xc7c185459d81de 0x160c2cd85728b3f)) (q (w 0x16861dd83ce8b37 0x12b22d1c1330731 0x5f41f8441f883e 0xc3417385928b4b) (w 0xc7c19282ac8b4f 0x16a60b281b6864b 0x8ca2d5c1cd052d 0x11cc2b445ad815e))) (q (q (w 0x4622d8c5710b5f 0x11d429b45b381de 0x169c18744758ae2 0x16d60c681b88b4f) (w 0x16de099812f09fd 0x135a2dcc2010011 0xf2c1f744d789e2 0x9a414845bb8582)) (q (w 0x16f60e681b68523 0x16fe09680b10235 0xa8a2e0c327075d 0xccc1d745c383b2) (w 0xa8c0d1828a8b8b 0xc6c15645c7853e 0x172e0f2824c8b93 0x153429b823d0ae1)))) (q (q (q (w 0x173e21181ba8b9b 0xa922e8c17d02b9 0x133c26a44dd89ba 0x66c12f44cf82aa) (w 0x174226ac279053a 0x1746247849108ce 0x174e130803b04bd 0x12c22eac3bb080d)) (q (w 0xf742b445d7871a 0x12cc2bd45d98ada 0x12f42ab45db896e 0x12fc2bd45578a9e) (w 0x5722abc557098a 0x123c24882150302 0x74c15045dd8346 0xa8c1b785dc8bbf))) (q (q (w 0x2b22eec14b053e 0x1786109835d020a 0xc34183803900c5 0xc1c17482ac8bc7) (w 0x83411845e5875a 0x17a618d85e48bcf 0x15a2048c0910bc1 0x15d22f0c5590856)) (q (w 0x83c05645eb876a 0x17b60718528815b 0x17be1088449040d 0x97a2f8c4770add) (w 0x8ca2f9c27703de 0x11022fac0b703f6 0xcfa2fbc2c30592 0xc3418782c305ce))))) (q (q (q (q (w 0x108c21485848bf3 0x17f621485748bf7 0x102a2ffc3810a51 0xcfa300c19d0356) (w 0xa4a301c2a90556 0x634127460584ea 0x7ac126460784de 0x182e208849c8c13)) (q (w 0x131a306c1eb088d 0x55400084d109e2 0x183e1ec848289e3 0x1282165c2cb004d) (w 0x131c000461184de 0x104425144c78992 0x184e22e849e8993 0xa4a30ac1eb0495))) (q (q (w 0x6fc14a46178b9a 0x186e0df82968c33 0x187611d823d0a3d 0x5640ec828b0539) (w 0x904242461f82ae 0xc8e19182ac8c43 0x188e01d803d0819 0x6ea312c40f0945)) (q (w 0x8f414b462782ca 0x18ae0f582268c53 0xa52114c0b10451 0xc9c1d4462d84ce) (w 0x121e1ec84868c5f 0x18c60e681cb0a09 0xfba319c3550559 0x18d621d843f0302)))) (q (q (q (w 0xab231bc36b0559 0x6042484639857e 0xc8619085c88c77 0xa7a2e4c327060d) (w 0x7a4278463d841a 0xccc156463f83ce 0x190e16282ac8c83 0x992322c1fd046d)) (q (w 0x9e4131464783fa 0xa8c0d1829e8c93 0x193607285268c97 0xad2012c0250559) (w 0xaac1c5464f857e 0xc641cc43898712 0x19460fe82328717 0x116a329c35b08a5))) (q (q (w 0xeb232ac49703fa 0x12b232bc14d065e 0x12dc256465988e2 0x181625c86048cb7) (w 0xcf232ec4bf0525 0xaa41d483ab0286 0xbd420c465f8556 0x198e26184ac8cc3)) (q (w 0xfd2332c1d90879 0x199e20e83f58822 0x11022e4c38d0b91 0x4f414f466987ba) (w 0x19b607783788cd7 0x19be1b683670559 0x190231bc3650c6d 0x38c1bc4641865a)))))) (q (q (q (q (q (w 0x69c330467185a6 0xab2330c4410876 0x19ce2fb843d082e 0x19d6108821504bd) (w 0x45a33bc0570231 0x125c258467981c2 0x13cc09185088cf7 0x19fe1be83788cfb)) (q (w 0x1a0618680110bc5 0xb5426684db09c5 0x11cc25642d58002 0x1a0e0fe845489c7) (w 0x114c22d821108dd 0x1a1e07181168d0b 0x191a344c0570235 0xf42345c4950326))) (q (q (w 0xdf41ca468d87c2 0x1a460eb82a28d1f 0xe52349c267093d 0x25c11946958706) (w 0x1a660b382348d2f 0xa9234dc27b0cd5 0x7406944e189c2 0x106c0b5868c8d3b)) (q (w 0x1254258416b82ba 0x1a7e18883968d1b 0xc1a2dcc1930b71 0xa7a350c30b0026) (w 0x1a8415b46a38296 0xadc18446a5860e 0x8cc00a8172856f 0x77415146a78462)))) (q (q (q (w 0x1aae04d82328d53 0xad2356c3e50921 0xf3c357c3d10032 0x1ace15883d68d63) (w 0x16961e785a507ad 0x122a35ac0ef049d 0x3bc128448b87ba 0x1ae605881168d6f)) (q (w 0xc8435dc2d70d49 0x5f41f646bd855a 0x115a360c4910d7f 0xa92361c46703e6) (w 0xd8424742a589be 0xe8414f44df872a 0x1b1e1be83968d8b 0x123a364c3610729))) (q (q (w 0xfc16f46cb8c6e 0x92a366c407080a 0xd541d746cf83ca 0xe3431746d1875a) (w 0x1b4e1ee843a8c5f 0x8c236ac23b052d 0x2b236bc233002a 0x12542ea40ad8126)) (q (w 0x168e26285a28bab 0xe2a34cc0b90d31 0xe1432f438b8982 0x1b6626283948cbf) (w 0x17a22f2c38d0bc9 0x12e425645e9854e 0x1b76094859c8db7 0x2265c4cb0001))))) (q (q (q (q (w 0x13440aa4001899a 0x5562698154899b 0x132a268c4ed09cd 0x139415244cb89ca) (w 0x626d8000854b 0xa42269c17d0b75 0x12dc34742918972 0x1396050834689b7)) (q (w 0x10fa273c365091d 0xec0cb44ed85ea 0x9840ce81968b77 0x1c04f86df84ca) (w 0x1b8e13482948dc3 0x194a372c0ef0499 0xd4422d4653869e 0xe4170435188aa))) (q (q (w 0x1062373c30d060e 0x1ba621d8441034e 0x42a375c2450525 0x119424546ed8062) (w 0x19c61c086708ddf 0x8d204dc09b068d 0x50c1d646f182da 0x10fa379c387065e)) (q (w 0xd0422b46f58c36 0x1be61ee86608def 0x18661ee86190881 0x1bba37dc1790461) (w 0x48c33b46ef86ca 0x128c207843e8dfb 0x1c0605781168dff 0x1c0e20681a10835)))) (q (q (q (w 0xb52382c0e30231 0xe0430842d585ca 0xa7c0d181e285cb 0x117424746118546) (w 0x74c13c82a08e0f 0x1c2e21c82a28e13 0xdda386c3dd0921 0x982387c0e30702)) (q (w 0xaf421d47118422 0xeec34247138582 0xeec2024685892a 0x1c5e140815c8e2b) (w 0xf4238cc03500fd 0x11ba38dc3d70582 0xba4366471d842a 0x98a38fc3bb0e2a))) (q (q (w 0xeb2390c19301e6 0x126425847238c82 0x1b8605086e08e4b 0xa7c06d809101b9) (w 0x9e40c882628123 0xa9c1ef86e88e4f 0x1cae057811a8e53 0x1862396c1fd0461)) (q (w 0xc4c1cb46198d3e 0xf3c00c816e8e5f 0x37c08c473187a2 0x1cd620984048e67) (w 0xf3a39bc3e70559 0xafc358473987c6 0xda4156473b879e 0xbbc2c9473d86e2))))))) (q (q (q (q (q (q (w 0xf9c248459386aa 0x1d06209843a8e7f 0x123a3a1c0e1049d 0x274102474588da) (w 0x9823a3c25f04c6 0x11b23a4c27d03de 0x1114333474b842a 0x199e00b864e888b)) (q (w 0x123a3a0c6410e81 0x1ab4398474d88ce 0x1d4616187288e9f 0x1bc23a9c0ef0cfd) (w 0x7f413046f18172 0x119c0fb84568eab 0x114c27284548eaf 0x1d6613c829c89cb))) (q (q (w 0xab23adc1fd0d4d 0x6840ca475d8826 0xfa41ee81728ebf 0x10540ea843e8ec3) (w 0x1d9604c82608ec7 0x128239ac2d70e69 0x13bc231476788be 0xba431942a5854a)) (q (w 0x82c1a582a488c7 0xa9623284528417 0x82e251820b0939 0x10ea1a5c2d70b3d) (w 0xc7419144ef85d6 0x167e15386ba8647 0xa7a319c00d004d 0x13bc37446bb842a)))) (q (q (q (w 0x19961f0866489df 0x1aca374c11f053d 0xac41ea46b382da 0xabc39c476982da) (w 0x1dae1ab848c8e73 0x18da3b6c3dd079d 0xd6c3a5476f8636 0x1dce1ab846c8ee3)) (q (w 0x8542464775891a 0x1de61d983c48eef 0x1dee164818107e1 0x16923bec7070941) (w 0xe0c36c477f8776 0x14e612285388db3 0x4623c0c3bb0819 0x73414a478380ba))) (q (q (w 0x90c13882928f0b 0x7040e284cc8487 0x3a407684ca8f0f 0xe1c1c282ac81d3) (w 0x7040e2815481db 0x71613e82628383 0x132e1ab834d08a5 0x1b8a3c4c3610d1d)) (q (w 0xeec265478b8396 0x1e3e1a683468f1b 0x1e461b287410c6d 0xb8204dc34d0135) (w 0xbac16f479385ce 0xa7a3cac40d080e 0x80413047978502 0x1e6614187168403))))) (q (q (q (q (w 0x1c0e38a83bb0e05 0x1e6e0fb846708a9 0x1e76131809d04bd 0x6ea072c0e50c0d) (w 0xb9c19d460782be 0x68c106828c8f3f 0x1e4e3c9830c8f43 0x5ba0ccc19909e1)) (q (w 0x5be1e783d702fa 0x1012278c68d0ae9 0xa5a3afc40d0ebe 0x81c11947a38b9a) (w 0x1e9611a817302b2 0x123a3d3c1cf09ed 0x74c3ac46138c26 0x1eae0c6824a8f53))) (q (q (w 0x8d23d6c1ab0835 0x6da3d7c7a50022 0xf741e847b182be 0x1ed63b5874e8f67) (w 0x111a3aec5f70eb9 0xbac20643b5876a 0x132c27247b7880e 0x17402a84fa8f73)) (q (w 0x1ef602e811a8f77 0x1efe2a7813109f1 0x1f062a380e10a5d 0x123a3e1c415080d) (w 0x16dc3df47b98f72 0x101c3d682628f7f 0x1742a547ad8f6e 0x97424b82048f8b)))) (q (q (q (w 0xbc420c47c784c6 0x98220cc43d0882 0x6a3e4c265033a 0x1c6c15a47cb8562) (w 0x1f3e0d5825e8f9b 0xd1a3e8c3bb07ad 0x1904220434f869e 0x80624b82008fa7)) (q (w 0xa7a3eac499032d 0xc6436347d784ee 0x43417b804e8633 0x117437b47d98212) (w 0x17fe1be85fe8def 0xcbe19783350559 0x102c2048495077d 0x123c16486be8813))) (q (q (w 0xaa436046bf891a 0x1b0635f846d06ae 0x85433a803b04c1 0x1ca23edc4af0422) (w 0xab2394c2a90c82 0xf7421e47dd86a2 0x1f8626284ac8fbf 0xab23f1c6410751)) (q (w 0xdec25047e5866e 0xb2415f85a08fcf 0x1fae1f887308fd3 0x1fb615a8005068d) (w 0xab23f7c2350405 0xa223f8c41307be 0x144a143c28702b6 0xcf2144c56706c6)))))) (q (q (q (q (q (w 0x15c23f9c2a90556 0xdf430547f58512 0x8c404c82068c17 0x19bc2e247f7846a) (w 0xce43dd45c5854e 0xd5c3ae47f9864e 0x1d762488419091a 0x8c23fdc4950f71)) (q (w 0x10623fec7f704ae 0x48435c47ff87d2 0xd8424887f48d73 0x200e07081189003) (w 0x744402c1d702b9 0x2026178840a900f 0x202e13780e10499 0x472406c0a501b9))) (q (q (w 0x164000480f815e 0x10a42da400189c2 0x16d639e880c89c3 0x204615382ab06e5) (w 0x1c9a38ac4950e29 0x12543c647278932 0x1e5e09e87968f1b 0x1c82409c1470d21)) (q (w 0x12e437147218932 0x1e6e24b879a8dc7 0x13223b3c4b30ecd 0x12cc12144c9896a) (w 0x1306260872e8487 0x1c0a2f4c2ab0bd1 0x4dc36c4703892a 0x1b660ab87fe826f)))) (q (q (q (w 0x1af2397c4b30cb1 0x12d424e46bd871a 0x1c7e24a871e8fff 0x1baa40ac4b90941) (w 0x12cc25646eb897a 0x184e25a8612902f 0x196032800300cd 0x19e05e8005017d)) (q (w 0x1e2a05ec38d0bd1 0x4e437540bf8972 0x1bae26185aa8bd3 0x115230cc4c50c31) (w 0x20523c5c35108de 0xeec357481984ea 0x140b946af8b42 0x8343fe881b840e))) (q (q (w 0x207e0078234903b 0xfc204fc09f08b5 0x652410c3d10e36 0x208e2038405007e) (w 0x1c5401f819b0329 0xd7c05548258baa 0x20a60bc87f6904f 0x8ca415c3dd0919)) (q (w 0x106a416c48d0422 0xf5a417c4070f6e 0x117c2b747cd8f9a 0x20ce1d184b09063) (w 0x53a41ac2cd0051 0x106241bc32b064e 0xd5c3a5483982fa 0xfa414e8491091a))))) (q (q (q (q (w 0x1f54130474b83b2 0x1f56003809704ba 0x56c2f985bb04c1 0x76414e483b84ee) (w 0x1a5e34b80f4907b 0x110241fc3810ecd 0x125c12f4487890e 0x1e2c0b483bc9083)) (q (w 0x12c2421c1fd0e5a 0x5e439648458ffa 0x7bc0ae48478eb6 0x212e22f85889093) (w 0xc321dac3b50a59 0x9d4264484d8032 0x98c13f8848909f 0x75c424485184ca))) (q (q (w 0x7f4420485383a2 0x215600b82349083 0x7f439680150465 0x2166424823290af) (w 0xe5242dc01502ce 0x4440f485d8fea 0xb141618490903f 0x21861b780ba90bf)) (q (w 0x218e0fe81ef08d9 0x8cc11a81691091 0x1f360b487cc90cb 0x1bde1bb86f70941) (w 0xf94433c7750921 0xeac0bf809090d3 0x18e2048c14b0546 0x18e61ee874f0f6a)))) (q (q (q (w 0x15f23dac0570b65 0x2a2435c42d0852 0xf7439840a9819e 0x21be02a81ba90db) (w 0xfde0c6842907ed 0x144a438c2d30cd9 0xbc02740b18162 0x14da017c113021a)) (q (w 0x4b427f40b18162 0x15431348738252 0x1c122a1c4f70a86 0x154281487580aa) (w 0x1a9a43cc18d10ef 0x4c42d9487b83ca 0x6342cb487d80aa 0xcac22045978852))) (q (q (w 0x19841fd843a90ff 0x220e0c888409103 0x22442c85b0469 0x8540ad87db0faa) (w 0x8441188233002a 0x10bc02e81ba8fb7 0x22260928528910f 0x15ba445c0550235)) (q (w 0x16442aa447988f2 0x10a42af45918c62 0xe1c3374631885e 0x5fc0f0488d8a4e) (w 0x115a0f0c08300fe 0x744150488f83fa 0x224602a81188543 0x1b8c2a6489381de)))))))) (q (q (q (q (q (q (q (w 0xebc0df811f028a 0xe3416082bf0882 0x124c2b848958b92 0x128c25284b308ba) (w 0x103c44a852704de 0xafc3f1837b0e26 0xe342e482ad0582 0x20c424144938c82)) (q (w 0x17262f884ac894b 0x982389c4290959 0x11fc24f41f583ea 0x8fc11c84ce912b) (w 0x8fe07880088473 0x183244bc2d10cd9 0x8c2306c56f1062 0xeec2b448999092))) (q (q (w 0xa4244dc47b08f2 0x22561348411112a 0x1cc244ec13d0a4d 0x11fc149489f82f2) (w 0x20c4223447f8942 0x1ad613486b49143 0x131a451c5e10959 0x6fc37140eb81d6)) (q (w 0x229e1b7848e914b 0x4fc085888d01ad 0x18542b748a981f2 0x15c42e6865c8c2b) (w 0x19762a6813304d2 0x124a3a9c2d10ea5 0xe3419386a50552 0xe3419483ae8d4b)))) (q (q (q (w 0xeac1c2832e9157 0x22b6379866f075e 0x4942b384fd0a4e 0x22be08f8133025e) (w 0x22c6126821b022d 0x22be09588af0a25 0x22ce22d8351068d 0x13f428980b10db9)) (q (w 0x57236ec141027a 0x16fc28948b58506 0x22e609e82a2916f 0x188245dc67709f9) (w 0x51414f46218fea 0xc6625a8318917b 0x12b245fc0b5098d 0x19dc2ac48c188ea))) (q (q (w 0xb3416384409187 0x34c00682ca859b 0x1f4a165c21301ae 0xd9c19748c587ce) (w 0x1532463c3ab075a 0x47c45d48c98c2e 0x232e21684ac9177 0x73437148cd88f6)) (q (w 0x2346112824a919f 0x4cc45248d3836e 0xd5c33948a58a9a 0x1f7c415875d0922) (w 0x19ce2b4856d0bb2 0x197445288cd119e 0x12e429b85670266 0x12542eb465d8a9a))))) (q (q (q (q (w 0x131e0c584c6914b 0x1e4436983f90e9d 0x17642ac83270bae 0x10bc2b6856b0ad2) (w 0xfe62118429085a 0xa44372821b0239 0xfda10dc0ef04d2 0xfde208829185a6)) (q (w 0x14dc14980ef1161 0x1f4a458c2690972 0x15a42b685d90dde 0x1e1c05a84c68ddf) (w 0x79c0f4811d049e 0x3bc13486e50436 0x22bc1c6855900ba 0x19742a685371162))) (q (q (w 0x1cd431c41e98a7e 0xf6a10dc3bb0b42 0xae61e283c70572 0x1cf420983310da5) (w 0xf0c2b685d90922 0x17dc17a82ac878f 0x1aec3c543db887e 0x131e1dd849508aa)) (q (w 0x18e63a186dd0a4d 0x131e29f86cf098d 0x15a4214856b03d2 0x14dc31c8615085a) (w 0x1e0231cc1e90a7e 0x1b3e3a9865d892a 0x12ac367862b0add 0x14dc31c81870366)))) (q (q (q (w 0x10a42b585670a7e 0x149a0d9c42d0ad2 0x15aa315c13d0e86 0x10b42b48429098e) (w 0x7a429f85370c2a 0x144c0f4853f0c56 0x14dc2b881b30482 0xedc367860c898f)) (q (w 0x61c0c4823909d2 0x14fc29b81b3098e 0x10a42b584ab0ace 0x6ce2b8842d0ad2) (w 0xa7a10ec21d0235 0x9bc29386dd04ce 0x6ce29f81e90366 0x21fa10dc4950435))) (q (q (w 0x19ac45b423983ba 0x202c293805504ce 0x7ac2b3823909fa 0x15ac2b4821b0ade) (w 0x15bc0f586e50a6e 0x15640d985d90436 0x10bc2b6856b0ad2 0x14fc2118429085a)) (q (w 0x23020d9c1e90a6e 0x8e60d98567096e 0x88e0de82230239 0x21fa1dbc8d10379) (w 0x92a263c56d0bb2 0x131c0e181c90c7e 0x13f44698559037e 0x16402d805d00aa)))))) (q (q (q (q (q (w 0x196c23d853f076e 0x39c07541c38a6e 0x8940b084cd04a2 0x14dc0de816301cf) (w 0xa6a075c26b04da 0x39a0e4c1b7037e 0x13f40a081c900b6 0x9ac29380eb00aa)) (q (w 0x70c133826f04da 0x7a429f85370cb6 0x3ae32d856681cf 0xab41f187e90e9d) (w 0x15a43fd84650f6e 0x1254075847b1136 0x39c0c3818d0ad6 0x39e2b385370a7e))) (q (q (w 0x8e407384790959 0x14dc2b384b70366 0x220434083d281cf 0x124c0ee83df055e) (w 0x22341c383db06ea 0x51436883af075a 0xe3421685690a4e 0x15b42178559064e)) (q (w 0x38430440eb8846 0xfe42b780eb04de 0x10bc2b58559114a 0x12b4075c5370852) (w 0x14fc2b884b308ea 0x15aa0d9c0e703d2 0x2cc45f41c389c2 0x72611185368167)))) (q (q (q (w 0xe3445586f30c6d 0x17402a855909fa 0x9bc29381450392 0x7260778251049e) (w 0x13a427583b90571 0x6fc0e386ef099e 0x71e23e84430376 0x62c0b181610c7d)) (q (w 0x53415141618312 0x6fc0e384fd02c7 0x12b425a81610376 0x6340c4853703ce) (w 0x1a8c05841618dca 0x5841338189823a 0x3ac0d981c901de 0x58629f81e901ce))) (q (q (w 0x18dc15683e30e9d 0x15a43fd84650f6e 0x125429b847b1136 0xd2c31b88aa8317) (w 0x156427e838d029a 0x71e029805d00aa 0x6342b5818b02c2 0x3ac0d981c9030e)) (q (w 0x58629f81e901ce 0x1ada0c5c479102d 0x6ce2b7853703d6 0x1b9413382490311) (w 0x62629b856f03d6 0x6220e4c38d0b81 0x14dc0c58571038e 0x3ac0d9818d0ad6))))) (q (q (q (q (w 0x7a429f80e702c2 0xebc1c3863681cf 0x73c27e40eb875a 0x6261aa83da82c3) (w 0x9320c5c3270881 0x3bc37b41b384ce 0x233c2b641c786fa 0x7a623f84ac83cf)) (q (w 0x71e07785cb038d 0x6fc27e832b0dfd 0x13141be86e3017e 0x14fc2b3813304d2) (w 0x66c0d3840a83d7 0x14fc0f581e68447 0x16ca0f5c5670266 0x7ac112c55900ba))) (q (q (w 0x7ae29f85670266 0x10fc22084170e6d 0x92619887e48473 0x7540ae42518472) (w 0x12c041426b83b6 0x7ae0f5854c84db 0xae635f82110d81 0x15621a5c4710add)) (q (w 0xf4e25683b7885e 0xcde1ef83370881 0x12e42b485b11195 0x175c11243db8a9a) (w 0xf7e24a853f03d6 0x93a1fcc0ef0a7d 0x15ac1fc818d04d2 0x93e2a6853f07be)))) (q (q (q (w 0x11040a486d10fe1 0x91419c8513087e 0x2fc14981bf09fa 0x2fe13484b90dc6) (w 0x11c405f838d07a5 0x15aa05fc4b90ade 0x15b405f83df8e26 0x93c2b78471119e)) (q (w 0x14fc25c81eb07b6 0x1a9205fc5710a9a 0xc9c2cf843f07fe 0x12c437181bf044a) (w 0x93e2a6853f03d6 0x7ac127838d0449 0x1e4424842258a7e 0x7ac112824f87ba))) (q (q (w 0x153429f81e7017e 0x14fc0c686b4817f 0x2fe05f856b0a9a 0x228a0f3c5f10ad1) (w 0x18dc1d542258b62 0xfe60a488c687b7 0x2fc0f5838d115d 0x22bc2a6447f8a9a)) (q (w 0x11c42404493817e 0xf64412856f1062 0x104c3a08635087e 0xdb402e81c30ae2) (w 0xd841b783670cde 0x14fc23f85590972 0x13f419c812b0a26 0x7ac05f854d025e))))))) (q (q (q (q (q (q (w 0x231419b82248387 0x8c406826b044b 0xec41c28387055a 0x13f428983390386) (w 0x494097812b0a4e 0x12e405f811f03d6 0x15aa0e1c47f0a9a 0x14fc33784130522)) (q (w 0x7ac19c843f081e 0xe1c11282ac8523 0xce414883b1070a 0x4ac29384fd0a26) (w 0xe342ac8125025e 0x12e40e181bf115e 0x15340f580bf023e 0x88c05282848387))) (q (q (w 0xd401c810b021e 0x44a112c81f00d2 0x78403f81a301a2 0xd44544225844a) (w 0x7406680d100d2 0x13411280870106 0x35a112c3b10cde 0xe7c19780a7101e)) (q (w 0x1741fb856b044a 0x3bc257811f01ce 0x15b41c685590a7e 0x13f409285270386) (w 0x124c0958513025e 0x8962a680bf03d6 0x13941dd88950ad5 0x1d9c40b856f0b62)))) (q (q (q (w 0x9a4261857108de 0x1fc01c8222850b 0x5742b58009010e 0x104405181030172) (w 0x184c06e80db07d6 0x14fc13482850922 0xe342ac8421095e 0xe741bd81c30ada)) (q (w 0xe141568023101a 0xe6c09784fd070e 0x149c0958513044a 0x15340f58493024a) (w 0xe607380bf023e 0x6fc043810301b9 0xe1c15680230072 0x8941cd839d070a))) (q (q (w 0x4ac29384fd0a26 0x15342498125025e 0xe605f811f03d6 0x8340ac82cb045d) (w 0x70e3ae843c817f 0xa8c0f5c1d70f31 0x1a9a112c039053e 0x72c314422f87ba)) (q (w 0x61c0af81b484d3 0x37c0578263046a 0xa5408c811b04ce 0x1540e581b5895e) (w 0xa460798850850b 0x21fa165c5ff0729 0x674146433787c2 0xa36257826104ca))))) (q (q (q (q (w 0x98a1b6c72b0465 0x8ca1c2c1ab0342 0xa521fbc1fd0e02 0x5b4435447f8396) (w 0x57411a88510322 0x124e25780b90d32 0x12bc13180310221 0x133e1be84a0899b)) (q (w 0x1492274c3bb0f6d 0xfa40e144eb84ea 0x123c22e88148b3f 0x11443fd45b386c2) (w 0x68c3ef444d889a 0x32c24745c18356 0x98411982150b97 0x196a146c4af051a))) (q (q (w 0x38c27a46098852 0x20ac22583d08c1b 0x109c20e85608c27 0x167e0ec859e883b) (w 0x12bc3ac819b0c91 0x1a2c421815c8c2b 0x184a315c4af0012 0x12bc2e9461387ba)) (q (w 0x18d61ad88628ba7 0xdca31cc4b50aed 0x123c24683550592 0xfa41f285948c7f) (w 0xfa40ed84408c93 0x14e428546a58656 0x6443e1450b8c3a 0x12441ab88628a73)))) (q (q (q (w 0x86a30ec3dd1056 0x1a7c184421b87ba 0x1ad621686268d3f 0x1dcc225889f0c25) (w 0x176441584910422 0x184e2b685690ce6 0x47c29b83190d6a 0x47c0da80550396)) (q (w 0x13f402a81cb098a 0x16cc34a46738276 0x9d42b3837f098a 0x47c2a685b38a4e) (w 0x18743c2856c8d9f 0x2cc26e46dd8ad2 0x1c141a482e300b2 0xe5415d837706f2))) (q (q (w 0x38c1bf8117072e 0xb8c02d800089bb 0xde438283430692 0xe5c1ca82bb06ee) (w 0x149c2b780e306fe 0x153433986ce8003 0x1ccc13042e38ace 0x15b42b4861904ce)) (q (w 0x72c02a83190d6a 0x47c257813b09fa 0x159c08f85b306fa 0x37c14643198a9a) (w 0x5f40ae827f022e 0x123c24885d30fb6 0x1b5c05780cb0012 0x14dc2fa82330462)))))) (q (q (q (q (q (w 0xa36171811f0632 0x15da171c23d0b55 0x13742934319839a 0x9a427e813b0687) (w 0x15c42a6811f0a6e 0x20c41dd86828693 0x15ac25084af08ba 0x7a421684290ad2)) (q (w 0x13f409d852704ea 0x47c1be8349050a 0x155c2b385710a9a 0x174c0cb428d851a) (w 0x1b220cbc4af04be 0x108c2b0434986f6 0xc442d14557885e 0x6d60e681b48b47))) (q (q (w 0x19ce12a86d70011 0x1f12341c0b91109 0xd7c05646c9839a 0xe1625783848d9f) (w 0x1b8e3e287050a45 0x14ba372c2750a5d 0x9f438846ef81c6 0x8740dd46ff895e)) (q (w 0x15c210ec1cb0b32 0x181c11a471184d2 0xa3614680388e6f 0x46c3a1c0af0e6d) (w 0x7942d686788e9f 0x5a43fb47539016 0x28c10d82048ebb 0x98c0c887d9014a)))) (q (q (q (w 0x816257872104c2 0x814133837d0c31 0x1e0602a84fc840b 0x1e2e3c081330231) (w 0x98421684230c25 0xa5425780df04ce 0x184e0e58133098a 0x141428082050a05)) (q (w 0x4cc3c580df0c26 0x816214842d0846 0xf74248836109b5 0x22309c5050a02) (w 0x1e2e0fe88570ba6 0x17ec39086f10011 0x22378c5f50b2a 0x1874249857d0e42))) (q (q (w 0x12bc378826103de 0x1f162fa8429085a 0x10b410282850c25 0x4cc262828d0846) (w 0x131410e8536840b 0x87627e813300aa 0xa1609984c50509 0x816102821d09fa)) (q (w 0x4cc26287110a6d 0x13f4102828509fa 0x21d429342058ab2 0x814099821d89fa) (w 0x9b60ea826c840b 0x65a142c1330235 0xeec309c27d03ee 0x1a94436826d02ba))))) (q (q (q (q (w 0x108c3f047118656 0x15a41e3856a8fb3 0x1cf21e3c42d0852 0x434084848f05ee) (w 0x1bfe052827d0dfe 0x45c00480af0d39 0x1bfc06f80f301e2 0x1a94136815d014a)) (q (w 0x4cc3ec856d0656 0x7403e469d80a6 0x8040c7819b0012 0x12bc13f804b04c6) (w 0xc7c026807e8403 0x1f8601086ad0e7a 0x80637f820102b9 0x80406f8133022d))) (q (q (w 0x11e423d85690fc2 0x80602985370d3a 0x15b410082210b55 0x11e423d85690e22) (w 0x4cc26280530d3a 0x108c1e342018a6e 0x5741c2843e878f 0x1bfc19586a504d6)) (q (w 0x4643ec80df0ada 0x75430945ab8266 0x15b4263821b04d6 0x88414b421b8ad2) (w 0x11ec10d81cd0236 0x14dc10085ab08f2 0xa342d98133098a 0xa5a100c2050266)))) (q (q (q (w 0xa5a10dc133098a 0x6c609984c50362 0x6bc3c380b30455 0xdf40f4862904e2) (w 0x6c402c8133098a 0x1fc405380d68167 0x86c0df887f087e 0x15ac216856906c2)) (q (w 0x108c2b6832b0852 0xdf41428395015e 0x14dc0598133098a 0x7040748118835f) (w 0xdf40f4862904e2 0xa1405a8133098a 0x15c42e680b3035e 0x11d4102828d0a6e))) (q (q (w 0xd0c29b40b38402 0xe3c09984c50166 0x17d433986f08167 0x1a0c00440b581e6) (w 0x3cc05a832b04da 0xb7402040b58bea 0x17ec00480430326 0x6bc352815c835f)) (q (w 0x1f1413e827f0926 0x2205ac5f5016a 0x17d405a805f103e 0x6be42b8008816b) (w 0x10c010817900f9 0x6bc13e827f02ba 0x6c62fa872d0f16 0x12c39e831f00fd))))))))) (q (q (q (q (q (q (q (q (w 0x7405c868301b6 0x5740c788508383 0x196a0f4c0f3095e 0x1bfc0f487e103ce) (w 0x6c40e0800901e6 0x6c605a85f500a6 0x15a430e81b50ad9 0xdb40fe865b0be2)) (q (w 0x2d409984c50362 0x6c61e38204816b 0x1b720dac13307ed 0x2bc11981fd0b92) (w 0x149c0718275022e 0x2cc05a8133098a 0x2d60d8828d040a 0x6ba0d8c18f04c5))) (q (q (w 0x18aa078c0f301e2 0x6be0ae86990bea 0x2e4030816d0f95 0x212435341c1803a) (w 0x806257874883d3 0x57210dc0f3047d 0x21fc21f83e1070a 0x70410d820104d6)) (q (w 0x10b42b685690656 0x12c03f42218846 0x1841cb88590622 0xdf400e80b90d32) (w 0x9b609984c50436 0x7f4130827f035d 0x15ba0d7c201095e 0x6bc142c5710cb2)))) (q (q (q (w 0x6be110826d098a 0x88609984c50001 0x6bc11080df0369 0xa3410280b3016a) (w 0x9b62fa8008836b 0x36c06983590159 0x2b600e80b90dae 0xef401f83cd0d3d)) (q (w 0x1cb4459868b04ca 0xdf426284af03fa 0x2b4136805f0bea 0x38c29340ad8266) (w 0x6bc056822084db 0xa3410280b3016a 0x422056c38f036a 0x12bc13f8263033e))) (q (q (w 0x12bc13f81b08167 0x67e108815c816b 0xe3a0d7c18110cd 0x17ea056c0ad05fa) (w 0x42a0d8c5950776 0xfa424841b5809a 0x5ee0bd8234840b 0x221a056c0ad0071)) (q (w 0xf84220421f843e 0xa3623885628443 0xb8a18fc0df0709 0x76c19b42e3897e) (w 0x2b60568566866f 0x123a1a1c3bb0f99 0x12bc3ca436d90c6 0xd2e1a58570878f))))) (q (q (q (q (w 0x1ffa1e6c16d0011 0x10442b043f78822 0x164c08544938abe 0x16ae13e815c898f) (w 0x16ce2b4847b0a6d 0x12bc203819d1045 0x5ee0bd80da8b93 0x15322fac4670919)) (q (w 0x10b427140ad815a 0x1876225848c8c27 0x1ada315c1270a45 0x10f232dc1e5031a) (w 0xb4433f46738356 0x66e0cd815c8cff 0x1372341c7bb0375 0x74c0ae44dd824e))) (q (q (w 0x1a760bc83d08d17 0x1a7e093813109e9 0x12bc106821508a9 0x151c0c6858488ab) (w 0x5640ad81e28d4b 0x1b760a386a88d6f 0x8d2378c05d0a79 0x1e9c2a346ff82f2)) (q (w 0x15840e784fa8e23 0x71e25781c68e93 0x19de28287c10ced 0x1e2e3eb870902b9) (w 0x223cac279053d 0x1e9e11986d7016e 0x73c27b80e109e9 0x193429f40e18f82)))) (q (q (q (w 0x14dc26e85268c9b 0x12dc05680e70d36 0x1f160d1815c89bb 0x1f2e08f81470439) (w 0x159a3e6c4230ad9 0x1a6c07344dd89ba 0x15409187048fb3 0x1e5c45a866a8fc3)) (q (w 0x13f4449853e8fcb 0x872407c69f0fe3 0x1f9436e821d8d3e 0x49c2934815815a) (w 0x2411c7e5102f 0x149c29f826f038e 0x209605687e5102e 0x1f5c30881d102b9))) (q (q (w 0x205441287cb0546 0x13da3e5c0ad0fca 0x4c444541c7838e 0x13f20e3c1c7102b) (w 0x2bc0e3482590fa 0x99c0bc82350fee 0x4f434d866b0546 0x204c10e881302b2)) (q (w 0x2b605684dd0f96 0xa8c14181d902b9 0x71e3cb813d0cd6 0x2b62b384b70159) (w 0x876099812d0a1d 0x214c13085d30d2d 0x12bc14e829f029e 0x4b4093850889bb)))))) (q (q (q (q (q (w 0xa740ee814e8d2f 0xd8c2b247cb853e 0xd8c27945118a22 0xe5c28883150a0e) (w 0x15427b4315872a 0x2b43fa43638236 0x1fd434745118722 0x21d61c880ad10b3)) (q (w 0x12440e9819f045d 0x155c3a74881891e 0x1eec34783611102 0x209429f4885837e) (w 0x225614f81411127 0x155c0dd859d0de1 0xb44336853e8de3 0xf2c05786f10612))) (q (q (w 0x8c411986a702be 0x1244247815d0422 0xdf41ca83610a22 0x53c0e8807300f6) (w 0x47c0df88950f96 0xe44056829f053a 0xd84248887480f7 0xa7408f81810d1e)) (q (w 0xc5203dc07b053e 0xe44056888506fa 0x13760a084dc862b 0x1ec1c880ad062a) (w 0x1fd218ac29d053e 0xdf41ca83611102 0xc22288c29d0722 0x2440f82b10cfe)))) (q (q (q (w 0x11b4154860307da 0x7f406f80f3091e 0xd8440087f503f6 0x78c34784d50c2a) (w 0x12bc0a785110d6e 0x1ec18a829d053e 0xa7c26e8391015a 0xc5603d8391015a)) (q (w 0x216226ec89109f9 0x5e40c0872d10ce 0x2b418a8159053a 0x1ee374807b0722) (w 0x21741c885ff09bd 0x2b414082150bfe 0x1df218ac07b0722 0x1ec133839506c2))) (q (q (w 0x180e41b843e8a23 0x57414185ff0a21 0x216418a807b0722 0x57218ac391015a) (w 0x1d9a288c27704f2 0x1e6434b46158bfe 0x1ec1c880ad062a 0x19b60a082a2862b)) (q (w 0x9ec3f8867f83ae 0x219a374c31500f6 0x5640bc81810e5a 0x1f2e15c82348de3) (w 0x45c02e80e30a49 0x79c25647f18236 0x5f4324872d106f 0xe441b088010d5a))))) (q (q (q (q (w 0xa2c05685ff072a 0xc540ab81590dd2 0x217203dc07b0722 0x2b4374807b0bfe) (w 0x4b4279407b8722 0x1a5c33f86e98262 0xe44056831500f6 0x149c072856a80f7)) (q (w 0x179c3fb43158a7e 0x1ee03d854c8cff 0x424087835d0155 0x8cc0b680ba86bb) (w 0xa8242ec6a70462 0x10d424042a18282 0xa0c2934435893a 0x14fc0e9880b053a))) (q (q (w 0x73c270448182ba 0x504112487580aa 0xa740eb814e844b 0x55c0ac828b053e) (w 0x22161be84c09103 0xa0c14e81a50221 0xa8614182a0834b 0x19ce0e986730539)) (q (w 0x19b60eb866d1101 0x8ca440c12d0b39 0x15ac44080af0cb6 0xa3c03d853f0d1a) (w 0xa0c0d586028cb7 0x50438b829e8c07 0x220429f48958542 0xe4442c4881815e)))) (q (q (q (w 0x12c242cc12d0186 0x3bc27b44498892 0x227e08d811700aa 0xa3c03d867b0cb5) (w 0x53c140829c8cb7 0x228e0ad861103c6 0x202c29381411049 0x11cc2c048258a7e)) (q (w 0x126c258447388e2 0x160623b858c8937 0x20742c6c3dd10cd 0x209414f481d841a) (w 0x794258881d104b 0xd6c23648a58466 0x27404981a50c7e 0x228c0a7815d040e))) (q (q (w 0x2092049c2330c22 0x69611981e5041a 0x11b629f880b0a4d 0x24c0d2815d0542) (w 0x8cc0f28391114a 0x18fe4168866834b 0x77421c86810d05 0x81c106829d037e)) (q (w 0x1d8443580050032 0x57c147807b07ba 0xa3c03d81a4904b 0x30c32d888110b2) (w 0x15c4397856e834b 0xe443fa84da90b3 0x228e39785889103 0x8d43d7884d0f49))))))) (q (q (q (q (q (q (w 0x1d760ac875c8f4b 0x20023d7c12d0d1d 0x1ebc0ac87f702fa 0x196c0618391034a) (w 0xd5c15f8372834b 0xf74415876d0922 0x196c39283c110b2 0x30c0d2828f00f6)) (q (w 0x10a42b5476d8722 0xa3c03d87250eda 0x1ea40f4476d834a 0x11cc2c0858283d3) (w 0x6943b681e888e7 0x160e0f7883a8b03 0x1a9a3b6c8a30b15 0xb243a247cb8f96))) (q (q (w 0x7bc43383ed0552 0x11cc25647458d4e 0x5640b488449003 0x159241dc1d9053a) (w 0x11dc2bf428d851a 0x11dc2b1457f8b12 0x182c2b644778aba 0x123c392845d0ad6)) (q (w 0x30c440828f00f6 0x1ebc1b081a5025a 0x11cc46545818b02 0xe4441d874b0b36) (w 0x196c061828f00f6 0x1fd2239c5810f5e 0x16261b083910d5a 0x99c13d85ff0941)))) (q (q (q (w 0x1bc4247829d08ba 0x165440083610722 0x1ebc2c084730b12 0x30e061865b034a) (w 0x8c435381790539 0x10d621a8392834b 0x22d2239c74b03d1 0x112424645818f2e)) (q (w 0x1a7c2c084f28893 0x162608f829f0262 0x19b40ae82810d2d 0xa8c0d1839109e6) (w 0x5722cdc11f053e 0x196e34f860b8f2e 0x1ebe08f8581053d 0x14842f3818d0f61))) (q (q (w 0x1eaa290c28b0a5a 0x8c428184f703ca 0x14843d7816903ae 0x99c0df81a30b36) (w 0x49c098829f0546 0x1a34061868f023e 0x140a290c28f00f6 0x14642a2887d0dba)) (q (w 0x1a3429084290bf6 0x1486061828f00f6 0x143214dc28b0535 0x32c296c4f310fa) (w 0x85414e829f03ba 0x20ac24888670c7e 0x166c1ca454587ba 0x166e286837d10fa))))) (q (q (q (q (w 0x193426e47af8186 0x184409e82ca89bb 0x1604165464d8722 0xe443268147053e) (w 0x1d7406185450f5e 0x1d743d788230a42 0xa0c14f42cb8a42 0x47c34f865b0a8b)) (q (w 0x30c2cd86dd0d1e 0x10d22cdc5210eba 0x1474238845f06fa 0x14c221ac51f0a36) (w 0x16042ff85330ece 0x47c093829f04ce 0xb2c2cd84350d1e 0x14843ae80c30722))) (q (q (w 0x10d632c851e8597 0x13cc238c8950a11 0x146c28c887501ca 0xe443fa40e58a1a) (w 0x146436e88928a33 0x146616583610e1a 0x148628387e10a65 0x166e147807b0d19)) (q (w 0x162405780550229 0x24e1c8809309e6 0xa840a086bb02b9 0x143424780ef0126) (w 0x166c28e84350eba 0x146c21182cb06c2 0x1422049c0c30a32 0x143404986970ea6)))) (q (q (q (w 0x1d743f240938186 0x3be147807b0d1a 0x45635b82150539 0x166c07788170001) (w 0x21d429f40938126 0x3be2b584fd0ada 0x3bc1c8866d01c9 0x39606185190126)) (q (w 0x51c3cb88050545 0x39418a82cb8542 0x24e049851901de 0x137a072c0c30a59) (w 0xa740e9815d0422 0x1a9c2c485ff103a 0x12c4346874b0fca 0x1b043fb44358722))) (q (q (w 0x1f2c2e5861089bf 0x166c26f8159022a 0xa3c03d80e5086a 0x11c221ac0930186) (w 0x19b435381e51016 0x1a9a238c3910a1a 0x7442c0828b041a 0x51c151829f03ae)) (q (w 0x24c061843508e2 0x147c3098516886b 0x71c40744df8186 0x1436049843509be) (w 0x1e5c30888290545 0x14342cd880f027a 0x1436049843509be 0x10d621a809309bd)))))) (q (q (q (q (q (w 0x5640ab81d70535 0x1a9c40d87f683af 0x51c3cb86910537 0x1a9c31e829a89bf) (w 0x166c26f851783ae 0x14340498435028e 0x30c23880e4886b 0x1eac28140e58126)) (q (w 0x2bc0f2881509ee 0x99c0bc82350462 0x1f9409e866b0546 0x137e0f9815c88e3) (w 0xb2c238450d8d4e 0x3ba165c0e5086a 0x7940f984350902 0x3ba238c0930d4e))) (q (q (w 0x55c145829d03b2 0x10d423880ef82b2 0x68c28644718596 0x75c0a3829f0546) (w 0xb2c0728471028e 0x209411a41d78126 0xa7414f80cb03c6 0x56c106848f091a)) (q (w 0x3bc353829b0422 0x75c07284350126 0x10d443588010596 0x145a077c1d70126) (w 0x75c16580ef028e 0x144a049c09301ca 0x2bc44540c38186 0x3be2ca883681cb)))) (q (q (q (w 0x9dc13c86f102b9 0x75e14f82a3028f 0xa3c03d867b0001 0x604980c30d36) (w 0x78e0b4818107a1 0x30c000869b0d3d 0x9e440240c38126 0xb2e14f82a304ee)) (q (w 0x24c000811f0186 0x24e1ab83728003 0xa2061c44f03c5 0xa603e8083058e) (w 0x20d20f1c2830bbd 0x125c44742c78306 0x2d607980b486af 0x1d5a112c2250071))) (q (q (w 0x2643ea43d1892e 0x11c60ac8868886b 0x22b2117c3e9045d 0x4bc23f44818276) (w 0x1436097888a88ff 0x121228bc4990f59 0x5644214485897a 0xeec24a84528a33)) (q (w 0x133e25b84ce8a3b 0x18a2134c4bf04d1 0x754128451f897e 0x14b6093868684a3) (w 0x57228cc4970a31 0x10442ba45818342 0x166e00085668b13 0x10a42b5872509b9))))) (q (q (q (q (w 0x17f226ec34b095a 0x1f8427e45cb8d1a 0x166c0a28527029a 0x1a940e785028bbf) (w 0x170c3c5418d831a 0x17f617285288a07 0x20fa1bac6d106e9 0xb94292462984de)) (q (w 0xdd62fb83748c7b 0x13d2326c7250bf5 0x193414246598252 0x15ec30a85788c9b) (w 0xa8c0f5852e8c2b 0x1d741728611053e 0x16542c5884b0a8e 0x177c32682850846))) (q (q (w 0x1936090867883d7 0x137433e81210cb1 0x19662ef829e89bb 0xce40ee8375075d) (w 0x13740f1871686eb 0x432c856706ea 0xdd60f585df0b86 0x117c2a082810bf9)) (q (w 0x15ec2bc850302ba 0x1f9c1d643af8b86 0x18f429e44dd864e 0x140c133845f09ba) (w 0x415181a3075e 0xa142ef842f053e 0x134c2f344dd83d6 0x161c15680bd0e82)))) (q (q (q (w 0x3741b384dd0ac6 0x84c05f80b9004e 0x171436e85c30516 0xa8c0d183af0a06) (w 0x10a41ba8001053e 0x177c0f58285085e 0xa8c0d1860b0a42 0x170c1ba86dd053e)) (q (w 0x6ba05fc5df03d6 0x225414541af82b2 0x2f4034807e83d7 0x1b2c197865705ee) (w 0x1234163885d000e 0xf2c24783650bba 0x179c353848d02da 0x18440f5820d042a))) (q (q (w 0xa7c0a381a30b36 0x2fc2ef82a3035e 0x854117848c817b 0xf7414d41eb841a) (w 0x6bc05e81eb10ce 0x2fc14f82a3028e 0x1a342fd40bd8bbe 0x15d43d58540817f)) (q (w 0x8c406184b08427 0xc52061c5b102f2 0x12b4061815d0502 0x2f432c867b0346) (w 0x30c34680bc8187 0x2fc061c5df0546 0x6ac41740bf817a 0x134c2f3815c862b)))))))) (q (q (q (q (q (q (q (w 0x62433085e50346 0x72419383ad0da2 0x172c43586310e52 0x2fc34685c30186) (w 0x2f42ef80010cb2 0x2fe0fd8008817b 0x22f2013c2cd004d 0x53433b40c38502)) (q (w 0x165c2ba42cd823e 0xebe05787bc86eb 0x157226ec1bf0c0d 0x1bec3534427884e) (w 0x157602482fa8a43 0x1baa166c1450599 0x1b240de4563848a 0x2fc1304587836e))) (q (q (w 0xe6421982968b2f 0x4cc3154433895a 0x172e24b86468b8b 0x1aaa2efc35f0221) (w 0x109c2be40a18142 0x1094215855e884f 0x27404f4425884e 0x27e42f833c813b)) (q (w 0xa5a19ec61b0881 0xf7439d44278a16 0x142e170830e8857 0x15f620e84210b09) (w 0x162e25984b50b15 0x21cc28a45fd817a 0x4ac28a461b8dd2 0x143a10ec21d0a9e)))) (q (q (q (w 0x1422287c5230242 0x119c24545098256 0x148e05684b08917 0x157a177c2ef09d9) (w 0xa8a20ec41d0afa 0x49428444ed8c76 0x15f62c485768a13 0x16262e288890a9d)) (q (w 0x1582284c5090a1d 0x8fa249c4930ffe 0xee42087550076 0x46211fc4b70ab5) (w 0x2d40ae450f80a6 0x18ae25b86388b8b 0x147a31cc05d0371 0x26c119451f837e))) (q (q (w 0xfa43ba82048137 0xef231ec1590c77 0x1532323c4131056 0xc420444b98972) (w 0x6c00482db05f6 0x7e40b8806500ce 0x74c015815d03e6 0x1af415984b903ba)) (q (w 0x1b4c21d83bd07d2 0x190431b8647087e 0xdbc1b5845708a6 0x14dc31385d88037) (w 0x12a40ee822f0f76 0x10fc25c81bf0862 0xef43c886bd0826 0x20ac31b864106d6))))) (q (q (q (q (w 0x80a00dc01b08a2 0xa74106815d04f2 0x6e00d84e48057 0x1c8c0a2870f0a4d) (w 0xe9c0d5843e8063 0x1960e982a3053a 0x19426f809b08b1 0xc2032c48d07d2)) (q (w 0xeb2018c01b095e 0xa2a033c4af0e16 0xa7421f81f90356 0x14d2015c4970056) (w 0xac0df859d0a86 0xe9c0a681450162 0x12341f48067023e 0x194018834108b2))) (q (q (w 0x12541b784a9077a 0x6e415801b092e 0x12e2015c01910a9 0x76425c401b8036) (w 0x1f4c21d841702ba 0x122423386410c6e 0x19041d8401b8036 0x19e3a6815c8063)) (q (w 0xab4209843f03a6 0x125401888330e7e 0x74c11c4031840a 0x1394233815c8137) (w 0x7e6245815c82e3 0x12bc04d8171077a 0xa7204dc6410fc6 0x5c60e9843f0356)))) (q (q (q (w 0x6c01882050135 0x1194273401b8972 0x19a00dc56f0036 0x15bc25c820502e2) (w 0x15bc24784650c82 0xc41cd84b08063 0x19407340678036 0x1be433083bd0912)) (q (w 0x12e40338495092e 0x6c01883a50ade 0x1a9c106829a8037 0x84414d403183d2) (w 0x19e386848f0d4e 0x15aa04dc3a1091d 0x110c033417185a6 0x19e0a2861f0036))) (q (q (w 0x19c1d087910935 0x21ec1ee801b0886 0x514073846d0c3e 0x7a61c0889680cf) (w 0x2ec0ae82770869 0x2124119823110b6 0x9e63d4874b040b 0x46c02a860d022d)) (q (w 0x2c40a68145023e 0x110c033814b04f2 0x87c375401b8036 0x129c14b42b3839a) (w 0xbee07186b885b7 0x46a1d2c0df022d 0x2bc344441380a6 0x11463e282a28863)))))) (q (q (q (q (q (w 0x6ec0af84310469 0xf041eb443180ba 0x5b4158872508af 0x204025815088b3) (w 0x122e20b855c88db 0x126e00180070175 0xb400581770331 0x4640dd81b90112)) (q (w 0xa5c14a82090236 0xb623680848017 0x19a2044c3831031 0x1f7a0bbc6d3034e) (w 0x92403f4199882a 0x6e621184ac834f 0x31e06380a7034d 0x2f20d3c05d0239))) (q (q (w 0x1c6408542098922 0x21a066c0c9019a 0x346026810b01a2 0x5260a4866f0761) (w 0x2f2236c2750f09 0x1dac15644e78bba 0x198a29ac3e50e72 0x25c13245438846)) (q (w 0x1e4c187426583f6 0x15761c086f6861f 0x35a03dc07b0a9d 0x47c08b40d78d9e) (w 0x183617482de8b3b 0x1021bac37509fd 0xf74358462785b2 0x195e25c84ac8c8f)))) (q (q (q (w 0x142a32cc5ed022d 0x142e3b080190006 0x196e20282e70d99 0x198635882bd079d) (w 0x1582334c38d0ab1 0x5142a2466d896a 0x13a625784e88a8b 0x1f2233bc6c50921)) (q (w 0x274459467d895e 0x5c60b882fe8d0f 0x8cc05780e3034d 0xe3c061852703e6) (w 0x167414f41a785fa 0x221a2cec233015e 0x15c404d82a3037e 0x167413382150ece))) (q (q (w 0xbf41c7823102be 0x18a404d85708b3b 0x834108853f053e 0x1674061852703de) (w 0x38c0d3856f0702 0xbf41c780c30a4e 0x9ec0bc867e8137 0x1514151829f02ba)) (q (w 0x1bf427e41a7828a 0x69c29380e3100e 0x151617e838f0136 0x15140b188bb0545) (w 0xe3c0d3852701c6 0x12420b1c09b05fa 0x10fa2a2c2350cce 0x125c3aa459d8656))))) (q (q (q (q (w 0x2410d81f48c53 0x47c354803883eb 0x1a5e08f86a88d13 0x1a7e34b812b0a99) (w 0x1a5c092c1250a99 0xdc0e2815c8d4b 0x10c04380830042 0x8c0768148838b)) (q (w 0x20e041808505f2 0x86c03483850389 0x2b4041838d095e 0x36c17c866e870b) (w 0xe1400e800f010e 0x2b419c843f0106 0x144c3528527115e 0x1534344811f0d3e))) (q (q (w 0xe6c06a40838d2e 0x74036800f0226 0x134337880c80db 0x74036807f0227) (w 0x44a036c0a504fa 0x1b410d810900ee 0x47c0958513014a 0x9ac13e86970a9a)) (q (w 0x22bc19c86890106 0x159a036c6970a9a 0x153403680778266 0x1a94293406d8d2e) (w 0x26c2e3406d80da 0x159c28984e70cd2 0x39c08f81270242 0x8942b684b50a4e)))) (q (q (q (w 0x20e08f82cb00da 0x6d4337409b824a 0xe1c0da41258736 0x52403c80dc824f) (w 0x352093c0a3024e 0x3b40838023086a 0x49401c80b3024e 0x4ac28980090146)) (q (w 0x22bc08f809b0a4e 0x782083c0830a9a 0x1a4083810b073a 0x47c00480a30166) (w 0x1b404d85270072 0x4ac28988af071a 0x372034c0830a9a 0x49408580ed0046))) (q (q (w 0x10c0958513023e 0x1534457809b0a4e 0x107c2b440b38106 0x193c11a847507aa) (w 0x4141d880cd06de 0x5fc03f803704c6 0x5740e281790302 0x2cc05380a5065e)) (q (w 0x47c0348043016a 0xe425c806d0ada 0xe34257809b0a4e 0x1534457812b0a26) (w 0x1ad42b440698106 0x1dec40f83d50a6e 0x1b41d880b386de 0x6fc008801300a6))))))) (q (q (q (q (q (q (w 0xcbc00e807f010e 0x15340958513014e 0x47c04d85270106 0x223406d40cd80d2) (w 0x47c03f800f019a 0x29c1978069003a 0x20c2a6812b0a26 0x522066c09b0a4e)) (q (w 0xcbc066804d0206 0x144c04d8527014e 0x336041854d0256 0x74066812501b9) (w 0x22bc095851300d2 0x149c041854d023e 0xe7c06e40698136 0x144c00e88af023e))) (q (q (w 0x1a410d854d0256 0x20c01c809b0a4e 0x1fc00780d2819b 0x47c0668149009a) (w 0x15340958513003a 0x26c29380690436 0x1fa066c0830072 0x404082c0d5001e)) (q (w 0x47c066888d073a 0x4ac289801d115e 0x149c034821b0a9a 0x33604180390136) (w 0x4c00881bf0165 0x1fc04383b100a6 0x29c07e80ff065e 0x4ac289801d019a)))) (q (q (q (w 0x1b408f80690436 0x149c041854d0072 0x20c2a680770136 0x13f409885668023) (w 0x2f43ec40138022 0x15c4391856d0976 0x47c1b78367111a 0x1e62034c0f90026)) (q (w 0x15343ec866b0d32 0x1b600884fd025e 0x1b403bc1230a4d 0x144a036c01109fa) (w 0x4427e806d0252 0x144c034809080db 0x13f409181290a4e 0x1da034c0130022))) (q (q (w 0x4427e80690f32 0x15a2034c11f053e 0x1384271856b0686 0x1e640d385710976) (w 0x71c33585dd0ada 0x10bc34d853f01ce 0x144c3cb88b9037e 0x48c09480570a4e)) (q (w 0x13f4034838d0ab2 0x4e03680130022 0x13f4009812f0a99 0x139c2b340118022) (w 0x170c2b684b50002 0x39c09e866b0f32 0x4438040138072 0xc6c461406981be))))) (q (q (q (q (w 0x120433783ad09fa 0x1a3c2b3406d8022 0x3fc1b0806d00ef 0x4425c80d301b6) (w 0x1a410d801f01be 0x9ac043401f8026 0x1a6c00f40698ada 0x1c0406d401f8026)) (q (w 0x86c00e80df0022 0x159c00980110f12 0x182a009c4b90902 0x4e00f80130542) (w 0xec4007810300fd 0x29c051832f0182 0x8409d80dd0276 0x7e010813b01b6))) (q (q (w 0x3440ed82e30ad9 0xe7c1b7866f0ae2 0x204c2a6801f0736 0x7e09d85370022) (w 0x43c052827f02b9 0x12041cd813b024a 0x1fa036c66f009a 0x86c00e80838a1e)) (q (w 0x19bc026806d01be 0x39c09d8011073e 0x1c0406a406d8902 0x441d8832f014e) (w 0x412048c01d0276 0x24408080ff073a 0x4ec06f821b003a 0x83c0cd40918902)))) (q (q (q (w 0x12bc13182610212 0x2ce13f85aa8137 0x57204dc09b010d 0x8c04d804b0226) (w 0x120409d80ed073a 0x29c197409b8166 0x2cc04d810d0762 0x39c09d806d0122)) (q (w 0x19bc026808280db 0x7c06f8091073e 0x44240806d0042 0x4a00fc0e70276) (w 0x1b600f813b015a 0x352037c06f098d 0x20e02980110e56 0x20c05180c101b5))) (q (q (w 0x36a041c13b0042 0x8409d8083001e 0x13419880868107 0x1bc05382488123) (w 0x11d42e684870276 0x4ec048873d0ae2 0x39c34d84b90042 0x1be041836100da)) (q (w 0x11d42e680110865 0x7c2b3804d0e7a 0x39c34d854d0972 0x1bc2b6808306c2) (w 0x1bc2d1808680df 0x8400f85670276 0xd84073869b0a9a 0x108c005406f8106)))))) (q (q (q (q (q (w 0x1bc0df81db0ada 0x153425c801100a6 0x1e8a037c0e70d36 0xc4403f804d0e7a) (w 0x159c09d80110732 0x153425c8021003e 0x6fc03780e70d36 0x1bac24885cc8107)) (q (w 0x20c043c54d0022 0x20e073869b0302 0x20c048c5a30109 0x8400f85670276) (w 0x1bc073869b0a9a 0x15b413580908107 0x7c2b3813b0106 0x1a6c2a6802102b2))) (q (q (w 0x372041c06f01ce 0x20c1b080210276 0x61402686428123 0x604043409b80fa) (w 0x36c06080150136 0x1a6c09d82490ada 0xd84037802101ce 0x24405180a70106)) (q (w 0xab400b82ce810f 0x10c02680db0012 0x21c042807f0302 0xd8404880a70146) (w 0x8409d806f0106 0x1361a4880c8043 0xc942b684c10ab1 0x1fc041c24900df)))) (q (q (q (w 0x10417482ad0046 0x28c1bd8009031e 0x12c084810f014e 0x8405985670022) (w 0x7c056801301ce 0x10c0fa40238276 0x4c0ae80a50212 0x2cc09d801f015a)) (q (w 0x8e01180e70042 0x16d42b884bd0099 0x42417b804b02ba 0x2cc2b38011021a) (w 0x2b400980e70042 0x8c00e813b003e 0x31c1bd806e809b 0x574025810f00fe))) (q (q (w 0x4402680a7014a 0x39c01080b30ace 0x4ec00f80ad0026 0x20a026c023003a) (w 0x12c087807f06f6 0x4405380a502ba 0x12f41a4406f8276 0x35417b873d0ae2)) (q (w 0x134037810d0212 0x159c0088023003a 0x4c07380210166 0x4e09d801f015a) (w 0x125c2b584790c11 0x159c29b80130932 0x1caa009c0e7003e 0x8e00980530022))))) (q (q (q (q (w 0x4ec084806b01a5 0x4c07380210166 0xc4c03440238046 0x1842ac83970622) (w 0x1f1a026c011003a 0x12e40268009006e 0x12c087837b0542 0x8c05180a502ba)) (q (w 0x84059801300da 0x39c09d801f0ace 0xb6a00fc5130027 0x1b542894021843e) (w 0x15642eb84b1015a 0x125c25380110042 0x86073853708f2 0x1cec2258693032d))) (q (q (w 0x8e208845d07e6 0x15b401185d700ed 0x125c25380110b3e 0x1ab41b0815701ce) (w 0x123429b84790b66 0x2c43de402388ea 0x8c258403786de 0x11e4010854d092e)) (q (w 0x45a025c0e70a6e 0x2b43ef80b1063e 0x16cc00884b103a6 0x14dc23c849708ea) (w 0xe3a026c39101ce 0x11d400882fd006e 0xe2c15084fc806f 0x2c42b6852d0a4e)))) (q (w 0x175c2b380ad009a 0x125c00880370ab2 0x17d4025815d06c2 0x14dc23c80210a9a) (w 0x125c25880e708ea 0x124429b847901ce 0x3788ea 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,106115154051169),(5,4722861914566005358606),(8,33),(9,100066095472785),(13,9187564039925564448897),(15,100066095407128),(16,100063544614960),(17,70125925654800161575985259),(18,954875282531164297),(19,8892123369431062618246),(20,435805674616520401644369838214),(21,13356163207),(22,4543774792309250267780996622565512),(23,544755279439118145865691332752),(24,73148904453262622925971624),(27,1044935177094914096),(28,1573050),(29,75566829690313692826280070),(50,5050924179499573091306492118180023),(51,75264524615070225643348097),(61,8265145753304180981824),(68,63778184503325),(73,1103505068572344472),(78,1126033512673271955),(79,9187559527530716823696),(80,14161469587),(84,8006841779632104186002),(86,15034212505),(88,12215058455),(89,103916399558813),(90,1004405532851937419),(94,1117014766332076160),(95,842273747645841542),(97,123708011618461),(107,74054676251068184176828566),(112,8855274910682846732315),(114,10133700625),(115,1523894),(116,27179311110),(117,9187491980683265704093),(118,123709890822301),(119,133057014972544),(120,1094477526070435995),(138,1103513863054598288),(155,53332220059677),(163,9187347847351838892209),(170,222104838832168),(176,9664602161),(177,1089993718323667023),(181,71637378225854510466957447),(183,1040455772025569414),(184,1053902791313580046),(187,1121528813870252205),(189,7969817691493806317718),(196,1085489020795486384),(197,1085495068646301872),(198,72544183090852946040463403),(203,8634080632579617603756),(204,9187564045425672847533),(207,134702188298408),(210,1035934029785260210),(215,136905439453353),(216,133606770761839),(217,103907808657434),(220,8590901361),(224,8523328107792261324935),(225,1121528813937098924),(228,1085491219751624864),(235,1121502422638190752),(241,1085473624679514269),(243,16242229367),(244,13623582749),(245,1121528811051475125),(252,75264598474125007253766312),(256,8228090130622240235674),(258,7121285486199063249048),(260,8560289168078717509760),(261,316948922037989877398458957896),(265,8634085135073625473074),(269,102814874558598),(270,123158188458017),(272,1085494517749383337),(273,1126029113016328365),(274,12483534993),(276,531455546046693401),(279,1121528814004265138),(284,9187564032779745624237),(287,123159127793742),(289,66524815990816),(292,132505379938449),(295,1121528814138876129),(296,1121528812594897041),(306,9224214310601817776275),(308,544971292730982417),(309,132503232192657),(310,1277979),(316,75264561580615967167668376),(322,136355683237998),(323,105565801365660),(324,123155503849561),(326,1117025762320244814),(328,75564763632450092364177547),(333,8929260061856581976232),(336,106114483200145),(338,9224493566767822184658),(345,4390834039735837974560),(347,69520909405732027682111622),(348,9187568551774012203175),(355,128103306305670),(358,72543851081007913249931343),(362,32947139645564275264667654),(370,70376529289245),(375,132505983885488),(381,3691225113),(391,8634076139426088599690),(394,75566719230552023475134634),(396,1080987062314213425),(400,123709286916303),(401,132505379938511),(411,1085494517682217105),(414,72846340857850704607772704),(421,16644980855),(423,14832787602),(424,1126033512673747122),(427,1099011913835569335),(430,465519862336850895076083253388),(433,837748699420688406),(438,9187451442787652133043),(442,8634085111983881281584),(452,15034196124),(466,10402136086),(471,10134085664),(474,579403090846477021371664056348),(475,1687663),(483,8670987650768647307402),(486,1040432130444902538),(488,1121529911972421813),(489,13825474678),(493,9187491980684071370912),(495,15704522870),(506,508967238213845066),(507,63779258589276),(508,1013431976714248337),(516,1062978720112394410),(521,9596829718),(524,1085496168627437740),(526,131957100494959),(530,128658297176175),(531,74960116115567355575533600),(533,9187564043226314383566),(536,6752003770370637430801),(538,846779545826812051),(546,4390852073928778408010),(548,1121529913449103539),(550,1121529913650340019),(552,869298644012302496),(554,1094498969231794357),(555,1089999768187879590),(556,73148535482360048163152007),(561,121510599155912),(566,576522879072731165),(568,136905439895721),(569,75264561580636308535468215),(570,16644489335),(571,1089997567486255182),(572,16241319991),(575,70373106745361),(578,4464643554371925901368),(581,72845898136035275971076235),(585,8855491110950872514638),(589,10201784459),(594,8928800658956099584056),(604,1572993),(608,508960090381475872),(612,62129588371516),(613,1126033512673779925),(614,552187755378176438376726691979),(615,7785422908),(616,3285347),(617,136355079839911),(618,1126006022265520301),(619,3186995),(621,6510280736),(622,97317987139598),(623,1094475326778867880),(626,1126034063570518228),(628,8966176092743834116266),(629,927827290380312637),(630,1121515067424448672),(631,1085496168627699915),(632,1094497869652377696),(641,132504104689824),(644,105563586494497),(645,5050916749138959118962452740759694),(646,4362256401),(648,106115557187752),(651,8855495625550381531290),(652,9150679563924799938729),(654,1099011915513651410),(655,797203658860584992),(656,126456119574705),(657,16779051161),(662,6509797398),(666,75264155684705546628858025),(668,9224457533572756496557),(673,7919771713),(674,9187523497083960484006),(683,16107815023),(686,75566829645245252704116762),(689,544997681681137689),(702,1080992568462647392),(703,1090003066655006832),(704,130304208887976),(705,9224425985283003441333),(707,7600923311626579689510),(708,123158188490785),(709,16644964481),(710,1121529364297343156),(711,1008885488952279089),(712,131954281414705),(713,14832836817),(714,16108011631),(715,75564800543959784178663558),(716,576496490189684753),(717,123158255820928),(718,1085497266461343889),(720,1094503917638443206),(722,9150666051479267770566),(723,8191331766408306016398),(724,495452587550965802),(726,12282380311),(727,15436030071),(728,16644882551),(729,15436529783),(731,123154966519841),(732,8966176068551625236614),(733,128654404575387),(734,508967235394813990),(735,53330005139470),(736,1121528813870096557),(737,132504104542368),(738,8228090128972100378763),(739,869296994744795292),(740,8707921672963121193146),(741,1094477526070542490),(742,136352328237113),(743,62125628506126),(744,1121529912374952103),(745,1004406083547447435),(746,1094504467595583658),(747,16779059407),(748,136904834941030),(749,16644833409),(750,136904298733721),(751,74054823978158554413744268),(752,15436726383),(753,8191291231262276190342),(754,68009899709672679297040544),(755,103916131229862),(756,544988885588344857),(757,8634085096041432768608),(758,123155772080155),(759,1130538209128112274),(760,16241320039),(761,9224241334399477915818),(763,132505715417264),(764,594278926894212714844285698190),(765,16108044399),(766,1117024663882965175),(767,15033663581),(768,1126029113016426669),(769,596749667968012839111263264920),(770,35737886261277),(771,91816603287566),(774,121509860958346),(775,8596759265629327753272),(776,1080970024716599440),(777,8590925927),(778,9150675054825533341756),(779,74960485185556818587779104),(780,616566985867583820107105140768),(781,123155504037921),(782,1121529913449144499),(783,1085473625552003228),(784,5030592224787118172341285293580313),(785,1126029114626760843),(786,130300718579772),(787,62569475095823889286135947),(788,1094478076094898330),(789,16107962497),(790,851250702679670816),(791,1085491220020134095),(792,15705161839),(793,900812295659192457),(794,1103503417291497651),(795,136904298930380),(796,60478441521194),(797,1121529364296925353),(798,136905439977641),(799,1121529363692970134),(800,132506252378321),(802,1094477526070509718),(803,9187564043226314293448),(804,136904835407983),(805,12953428128),(806,32437539381270),(808,133603213631638),(809,1126033512673812693),(810,1094498968359362743),(811,12885868654),(812,1008892084880670742),(813,9224435015574619824334),(814,1094503917571096746),(815,72543851211628798608523421),(816,1044962122311278798),(817,64878770241601),(818,1085497268072095913),(819,119310837670039),(820,15101321294),(821,106115489833113),(822,131955220815950),(824,7181295645),(825,132506721984685),(826,1126034609567867050),(827,9187523507530931642556),(828,32437740740630),(829,16309272763),(830,1004405533187612826),(831,1089975026156232870),(832,8191291231262276378768),(833,927820695457890342),(834,9150679564477508780242),(835,1126033512673460379),(837,1085473625149415592),(838,16309379294),(840,106114214789265),(842,576514084523212829),(846,1044962122311016617),(848,999913480378728583),(849,123708011675801),(851,126456119574696),(852,132504104468625),(854,136904701575337),(855,8966176093294126809288),(857,1040455772629557383),(858,56628540211214),(863,1121530463741853863),(864,9187568551774012211367),(865,9224493566766748197045),(867,70375254392864),(870,9224435015574619799756),(871,134702188167317),(872,1013431976244936864),(873,1121528814205984976),(875,12282380423),(876,1121528814071316649),(877,7919747137),(878,132504104411281),(879,9224425981983864340618),(880,1126028563864576147),(881,927847086824095776),(882,1080949679992610877),(883,8634076139976448901318),(886,66497229585940075653529739),(887,131951865233435),(889,1013431975707648145),(890,72846488431803294284185632),(895,100617193595030),(897,8966198612941531087050),(898,2147721230),(899,16711876725),(900,1085473625619144864),(902,136905372786904),(903,671773),(904,1080966174814453809),(905,8590901355),(906,1094504467595583690),(909,127008761258150),(910,136355885252797),(911,8966180598543021744334),(912,1058449279075721355),(914,15772401851),(915,1058452027854921882),(917,10133700622),(918,133603213631654),(919,8121114734),(920,1044962122311057576),(921,10402136078),(922,9224457533572756660429),(923,824241202563252238),(925,1044962122311344334),(926,136903761952921),(927,136905372664009),(929,824219208169742350),(930,75264561576132708505411752),(931,75566792796825545340256426),(932,1080977169930895409),(933,1121529364297031849),(934,136905506881717),(935,824219208169816078),(936,1085496168560664777),(937,100609273626653),(940,106115422879917),(941,1094501165839081640),(943,9224430507025579327626),(944,1121528814004134022),(945,1085496716772614289),(946,9224218816399394660499),(948,1044962121035997319),(950,1117025764601888878),(951,1121520016837714127),(952,134706416558269),(953,134706416525492),(955,136904768463029),(956,8375353294700285845542),(958,1121515063061741628),(959,74962367014719950362837190),(960,1179663),(961,5301862426),(962,576522879072960544),(963,213309618290737),(966,1094503917571219669),(967,14564352146),(970,106115422855328),(971,106115020071065),(973,1121529913046163637),(974,1126003273486385299),(975,8265082710607321956496),(976,864795044317896860),(977,74960485185556818587680800),(978,4908912643604833284015660507250834),(979,100617260572810),(980,132504104689837),(981,58827899101234),(985,1121528813870399654),(986,43434668982289),(987,1126029114627170474),(988,1126036812416835810),(989,13825605647),(990,5301862422),(991,123158188392481),(992,1080966175620202523),(993,9224457533572756381866),(994,103915929870504),(995,56826413423925238221193362),(998,1966191),(999,9224439492782746607786),(1000,1094503917571063974),(1001,1085495068646342832),(1003,106115422920864),(1005,1103504516803125429),(1006,9224466535822732624050),(1007,1121528814205984944),(1012,1094503917571219657),(1013,74962256293718161576345768),(1014,954879133305340103),(1015,6862999541770311876754),(1016,113260166905878),(1017,1080981022584717456),(1018,136354475475033),(1019,1089973376687440038),(1020,132506252353551),(1021,1121530463943221474),(1022,9261355500028149792934),(1025,32437740740622),(1028,9224430497679931949226),(1029,3959832605),(1032,123159866613912),(1039,12282093703),(1040,9150666051479267508390),(1043,1103480874954039442),(1045,136905574195431),(1046,1121523862846480534),(1048,16241336437),(1051,133056343048302),(1052,8892384582609375928487),(1054,132504104698025),(1059,1094501165839081649),(1063,508965587939500061),(1064,75564763632450092364177562),(1065,7121285486199533084817),(1066,109413689245831),(1067,133603213631623),(1069,842273747176317063),(1071,16711819465),(1072,9187491977930661314694),(1073,1103498469489172659),(1074,1040434330542112918),(1075,136905439903924),(1077,15705358447),(1078,9187564043226314096808),(1079,60476361064465),(1080,58830046748731),(1083,128652524994575),(1084,1053921481601671183),(1087,1085495067438088337),(1089,8966176069101918019757),(1090,62128917176352),(1091,5301993510),(1093,2147663889),(1096,2147696657),(1100,842273747176325286),(1101,129207850950711),(1102,106113677860892),(1103,102264245321750),(1104,8928769132109239173170),(1107,136905574064281),(1109,1013428677307007121),(1113,1126033512673460370),(1120,136351656706158),(1124,9150449851752541290528),(1125,8590901351),(1127,62126769528864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3413080fb0151 0x1d3410c829f0dc2 0x125c1e8846703ee 0x13600887828097) (w 0x37c13181870c71 0x144424b84ab009a 0x1e041508526809b 0x2b428985bf05f6)) (q (w 0x15642eb85670962 0x1444025815d009a 0x16cc1f9803707ca 0x14dc23c849708ea) (w 0x86010854d01ce 0xf8c0c884e90559 0x125c258873102ba 0x1fec23280e70f36))) (q (q (w 0x842b585b30776 0xde23a853708f2 0x175c025c0ad06e5 0x1ab439d87e9009b) (w 0x1fec232803707ca 0x842b583bb0962 0x11e424b84750b66 0x1cea010c0e70a6e)) (q (w 0x1ab415f8465009a 0xeec25885a10ff6 0x39c29b8479092e 0xde2d9847507ca) (w 0xa8c2b682b30a99 0x175c1d087d30ab2 0x1532026c3e50022 0x17dc2b681cd0046)))) (q (q (q (w 0x39c24b804d0096 0x1ab42b583e5037e 0x14dc23c8021006e 0x1232011c5b308ea) (w 0x14dc23c802308ca 0x12c42d9847507ca 0x39c29b8479092e 0x15340df87588047)) (q (w 0xde0738021039a 0x17042c0861d04bd 0x15b42ec886d0fbe 0x11d42d9815d006e) (w 0x14dc23c849708f6 0x8c01081bf01ce 0x12c43bb8196806f 0x7dc0ad84970bb2))) (q (q (w 0x1a6288829c809b 0x226c02681cd0a9a 0x6fc01180370f36 0x11d423c847b0042) (w 0x12b4010c53701ce 0xde0a580ac8047 0x7dc22a868704c1 0x443d1404d892e)) (q (w 0x1b602e866880d7 0x7e293823b003d 0x8a037c7810015 0x181203bc4b50846) (w 0x11f4008854d0b9a 0x2b431085128107 0x1ef42ac40858ae2 0x4435185d70162))))) (q (q (q (q (w 0x12c404280e70932 0x1b4c2b888310966 0x1dc2b680210a6e 0x39c1e08499077e) (w 0x7944508570810b 0xff412f86751056 0x15bc03b856d0042 0xf0424c83bf0766)) (q (w 0x904242408781ce 0x149c3cb85130fea 0x24623e85670706 0xe5a04dc32707a5) (w 0x12cc04d85670122 0x24618880111062 0x1c34235803706e5 0x217c246829f0cee))) (q (q (w 0x2442b883dd0962 0x8429b8087010a 0xf0424c80770ada 0x572042c0e7077e) (w 0x1d1c0c883fd0cca 0xefc03b856d010a 0x21607383c10932 0x15c441884b3093d)) (q (w 0x14443328471081e 0x15b4073808504ce 0x13f2042c3bf00ee 0xa24009c01304d2) (w 0x840088567090a 0x2142a68537047a 0x13f2043c5271062 0x24600883390b32)))) (q (q (q (w 0x2442b38089010d 0x8f425c80770ada 0x20c4042854d0a6e 0x57428f8220810f) (w 0x8f404386f5082a 0x12e41e083bf0022 0x1dc2b680850a9a 0x16342b840898a6e)) (q (w 0xefc03b856d0112 0x15b41ee81c28113 0x5640ef83bf00ee 0x246042808902b6) (w 0x13f404882690ae1 0x2142a685370022 0x12e4010860e8123 0x17344188087067a))) (q (q (w 0x1dc2b680110ae2 0x21e042854d0972 0xa5414b8275003d 0x153425c85370022) (w 0x70a00fc091010a 0x21c1ee801f037e 0x15b41df808902b6 0x841e9401f80ee)) (q (w 0xc4400886c6810b 0x15b404283270ace 0x764398408780ee 0x1dc2b68441003e) (w 0x1ae035854c8113 0x1ac43685350d59 0x15ac24c87350112 0x8c21684290ad2)))))) (q (q (q (q (q (w 0x15b40738441037e 0x214043801f00ee 0x842e684a4803f 0x7c1ee857107b2) (w 0x1a2011c0770ada 0x1dc2b6801f07c2 0x2274058406b81ce 0x216008811b0e0a)) (q (w 0xf842888781053e 0x7c011806b03ba 0x7e07380770ada 0x7c011c8cb0ad1) (w 0x6c281401f8042 0x12cc25b85710ace 0x39c00f801b8972 0x97a00fc0770ada))) (q (q (w 0x185a035c2610b76 0x15b400d801107d2 0x21e2a680e700ee 0x7b41dc84d109b1) (w 0x89c11583c50116 0x44302408982ca 0x22e05985270a9a 0xd841b786950acd)) (q (w 0x173411d848f0a26 0x21c05985270116 0x6c29b80110a9a 0x99c07380770ada) (w 0x1b743c08084810f 0xfa42b882410a26 0x1dc2b681d90546 0x118404440858a6e)))) (q (q (q (w 0x14dc042842d0906 0x7c2218021048e 0xfa42b883d90036 0x15b41f0856901ce) (w 0x1444389808580ee 0x15b400d8021010e 0x149a043c0e700ee 0x15c428880b30106)) (q (w 0x39c2b485d907c2 0x2322044c0770ada 0x1dc2b6801b0022 0xaa41f7808501ce) (w 0x21c10a826708de 0x8e2042c0890786 0xab40d1860105ce 0xfa41f3846502ba))) (q (q (w 0x1dc2b6856b010a 0x854073801f092e 0x6c0108713010e 0x21607380770ada) (w 0x4c2934087853a 0x153429b80110106 0x8a404781ec8027 0x109c3c384d7022e)) (q (w 0x14dc00880b10486 0x7c2218021048e 0x39c03b856d0036 0x144c2e6854d0ae2) (w 0x15ac1dd85388107 0x125c21684290ad2 0x15c400980828113 0x1fea041c0870027))))) (q (q (q (q (w 0xbcc0d640878ef2 0xab40c884150472 0x21c233846502ba 0xf64073801f0042) (w 0x15b41f383e9010a 0x176429b8165085a 0x841ef80770106 0x1dc2b680e70036)) (q (w 0x8446585d88107 0x1dc2b680e70036 0x22e21685a8810f 0x15a425883bb0099) (w 0x97c03581870116 0x4c0e9815d03ee 0x15b400f84970a6e 0x6fc04280e700ee))) (q (q (w 0x4e04380830302 0x1dc2b6801b0e25 0x1ae2b5802101ce 0x20e2b483bb0e61) (w 0x7dc12f81870116 0x7640e9851102ba 0x15b400f84970a6e 0x6fc00980e700ee)) (q (w 0x20c00f408580d6 0x22a041c06b0026 0x21e0df825f030e 0x15a404183bb0d39) (w 0x1ae0358013003e 0x6c008862d010d 0x125c2a681bf0ada 0x2140738077003e)))) (q (q (q (w 0x1ad2041c53700d6 0x20c0fb826b0f02 0x7c29b81bf00d6 0x1ae07380770ada) (w 0x15b4010801b0959 0x20e21680e700ee 0x56c39883bb0831 0xaf43ee408582b2)) (q (w 0x1f3a043c5a10776 0x125c04384190342 0x21e220843d05e2 0x6c01080890959) (w 0x1dc2b6801f01ce 0xc042dc840c8037 0x16841dd866102d6 0x125c043801b0832))) (q (q (w 0x110421e82f101ce 0x1ac0418569010a 0x1dc2b6801f0026 0x6f40c687108027) (w 0x3ac2c5401b8376 0x8632584b8803f 0xab401282c30101 0x1ae04b8764804b)) (q (w 0x2ea03bc3530221 0x32c05d4081914e 0xaa4164836c8107 0x7bc0fe886707da) (w 0x21e430804a810b 0x219a045c0ad0175 0xdb40f781fd0592 0x47c3de408f8552))))))) (q (q (q (q (q (q (w 0x156400887bc8123 0xa8a04dc0af071a 0x47c30d821d10a6 0xaac1b9836c8147) (w 0xe64188830905c2 0x23c00b881f0ace 0x26c1c780b90146 0x17ac2b9408f817e)) (q (w 0x12e413c862a814b 0x7f404d80bf0172 0xc2418886c68153 0x111c15580a505c2) (w 0xd84247845d10c6 0x7941c780a9011e 0x79c2b78017103e 0x2fc05c809b0146))) (q (q (w 0x14e40ae408f83fa 0x2c62ca86490153 0x20da054c3e90151 0x219c05880a90c56) (w 0x26c25781ef011e 0x9b2047c1fd077e 0x2bc08b80df10a2 0x64405c80a3095e)) (q (w 0xf541f283c102ba 0x7f404d808f07ae 0x2fc00b822d03de 0x1ef41878558811f) (w 0x207c05780b18e4a 0x2e4051808f002e 0xf9441b40c1817e 0x1d640ae88670c56)))) (q (q (q (w 0x13fa063c1ef03fa 0x95c25840cd9116 0x115a068c08f053a 0x6bc0ae80850e4e) (w 0x51c14f814501ea 0x7ec0fe827901a2 0x5c05c822d03de 0xf6a068c0c1017e)) (q (w 0x34e07686f30286 0x3ac06982f3009d 0xfac08f850906ba 0x1ff404280b102ae) (w 0x219c25883d704b6 0x8b405781ef03f6 0x23c00b80b9103e 0xf0405f80d10182))) (q (q (w 0xb9c404404f83fa 0x23c392804e81cf 0x3b419683da809f 0x2c408f850901d6) (w 0x7bc0fe886707ce 0x5c05c881f015e 0x23c02780bf01a2 0x12643e1404f8182)) (q (w 0x2c639e80ba811f 0xaac043c0870961 0xf9c00181fb0162 0x13c0f781fd10ce) (w 0x37419c80268183 0x47c28485890762 0x34631787f0804f 0x9c06885230175))))) (q (q (q (q (w 0x34623983e9015e 0xf415b87bb0239 0x10e413180df006a 0xa4406881d50f42) (w 0x123c31a886306be 0xc05781fb0182 0xfa40ae818f07ce 0x7bc2c6847310ce)) (q (w 0x11fa01ec04f03fa 0x1544295850104ea 0x1b6c27c40c18972 0x3042f8811b00aa) (w 0x75421c83a90b12 0x38c1da85308183 0x344071852a81a3 0x9c0f380d1822e))) (q (q (w 0x117431a86cf0182 0xc05781e5091e 0x5740c7808f10d6 0x11cc1df886707d2) (w 0x13c0fe81ef0b1a 0x1eea013c03d095e 0x10e4245811b05b2 0x16241c48251035a)) (q (w 0x2041558049082e 0x7ec01387730162 0x5740c78003015e 0x1634239886707d2) (w 0x7f401e87fd009e 0x1eea013c1ef045a 0x1efc08d80530c4e 0x20405882ab04a2)))) (q (q (q (w 0x12600180af091e 0x30631a85df10c5 0x1ff401380470092 0x5740c7803d04b6) (w 0x219c2c683e908e6 0x13c0f781fb03fa 0x11c0604027845a 0xe9c2fc403d84fe)) (q (w 0x18ac0004049861a 0x1534427852681eb 0x34207cc5d90ad6 0x3241b640d188ee) (w 0x3cc0218109014e 0x32605185890f7e 0xd843de83950ab5 0xdec31a80fb891e))) (q (q (w 0x9c3158011015e 0x33c1ac80aa81fb 0x304088810f091e 0x46a060c1ef03f6) (w 0x3cc06080430f76 0x13c07e8011015e 0x11743de80d0819f 0x33c31585ff01f6)) (q (w 0x4405781e507ca 0x7f40f78867004e 0x1bbc26085ec819f 0x11742ff84930f06) (w 0xf041eb8667091e 0x3cc02380c081a3 0x33c0ae808501a2 0x8b40f781fd01fa)))))) (q (q (q (q (q (w 0x11e0088027009e 0x64c060c3a504c5 0x13c05780470932 0x1dcc04040478022) (w 0x34605787f0819f 0x3cc26640fb8022 0x18d407d835f0cbe 0x7f4067848f10c6)) (q (w 0x13c00181ef03f6 0x21a023c047004e 0x123c24683550592 0x14ba043c0030ee2) (w 0x1b8a07dc5770a5a 0x2bc2c480fb0f0a 0x9c023862b04ce 0x75c048855a81f7))) (q (q (w 0x9c05780fb01ea 0x152c23b86628123 0x1ef42b040f58982 0x156c1be80f481f7) (w 0x3d62ab80fb0f7a 0xf9407a85230145 0x24413d885110ce 0x95412b80af03de)) (q (w 0x7f4013804704a6 0xb4402e82fe8123 0x37403880790082 0xc4404f86690176) (w 0x155c08f83b10756 0x94c12a8257010e 0xd7c1558027008e 0x244067848f10c6)))) (q (q (q (w 0x7ec0f7804f0006 0x1ef4334404783fa 0x33c05780d10cbe 0x123c43180470006) (w 0x2440f78003019e 0x7f40fd804f004e 0x60c0c0807c808f 0x1efc07988510086)) (q (w 0xeaa038c11f0b12 0xe3404088610c6a 0x11c027800303f6 0x13c14f80c900f3) (w 0x17c0384087823e 0x7f443380790f7e 0x47c023804f03de 0x75c043825704a6))) (q (q (w 0x432c4071823e 0x95c13d85d70c56 0x1c40238027015e 0x15f42ff849c80f3) (w 0x123c392800108ba 0x177406580370c56 0x75c03c80bb0cd6 0x7ec02780270006)) (q (w 0x12e4005854c806f 0x13c02f859100a6 0x1c942fd803700e2 0x55203cc027008e) (w 0x16c138827301d2 0x7340058295022e 0x12e42f8857f0aa2 0x2bc0428175095a))))) (q (q (q (q (w 0x7f401b84b900e2 0x21e01387250bf6 0x12e42c8806f0a99 0x2462ff80f880df) (w 0x123c1ad803d07f2 0x10416c80b1055a 0x96412d806f008a 0xf8c258815d0176)) (q (w 0x1e404383c307ca 0xc0fd87250bf6 0x1c40238027009e 0xdc0f781fd10ce) (w 0x9c334808a804f 0x13c001804705fa 0x88c07c402783f6 0x54403f807d0606))) (q (q (w 0x5742e280450bfe 0xb1c25783c307ca 0xde001838d015a 0x12bc0c986230a2d) (w 0x7bc01b80ee807b 0xde1c6862b03fa 0x214c2bb8423018d 0xe3431580370002)) (q (w 0x53c0be85c4806f 0x242023c1d7046a 0xf242e283c3007a 0x11c11a817d0d82) (w 0xda023c38d015a 0x7bc0fe804700be 0x1140144037804e 0xdc43340298006)))) (q (q (q (w 0x5ca01bc1ef03fa 0x7bc0fe82350b1a 0x11631d8003004e 0xde0f781fd006e) (w 0x1160fe81ef0089 0xae2023c0270469 0x7f4027c04710ca 0x11b42ec406f804e)) (q (w 0x1c625c854d0a4e 0x1424453836f01ad 0x9c038811f0b12 0x1c60f781fd10ce) (w 0x1d640df88530d05 0xf2401e841d00e2 0x57c0b988670786 0xdc00181ef03fa))) (q (q (w 0x11403780b502ae 0x13a01bc027046a 0x7bc0fe815d0c76 0xf3411a403d804e) (w 0x9c3d48745006e 0x9e0ab81fb03fa 0x9e01385db0b35 0x5e427f80e50469)) (q (w 0x7bc000815d10a6 0x47c14e85db004e 0x430a4045853e 0x9ec13385db03fa) (w 0x9e013803d008a 0x64c022c4350011 0x5742f982770b06 0x104c012404f895e)))))))) (q (q (q (q (q (q (q (w 0x126c0a782a700a2 0x694232827b06e6 0x5e44338491091a 0x13c0ac817d02d2) (w 0x2bc36b81d7023e 0x12bc26a80ad0466 0x112012c0270462 0x8cc25784d50ba6)) (q (w 0x15ca022c0270dae 0x5a4000857b0c26 0x11413b85db02ba 0x8c425784d5004a) (w 0x7a42024025804e 0x19e42944027895e 0x1463d58574808b 0x1be27f858f10dd))) (q (q (w 0x2038c1e51015 0x84a03cc567096e 0x284459407d8002 0x18dc248407f8caa) (w 0x47c057889e810f 0x12341e580488123 0x6ea024c0bd091e 0x24414f409f8f02)) (q (w 0x5e40ae81a303a2 0x14bc17285468147 0x58404f40b58846 0x2d42ec8567029a) (w 0x4104848f08ba 0xa0c1e182a302be 0x242063c0bd053a 0x24605182a3029a)))) (q (q (q (w 0x150428a864d0a51 0xa7414180010122 0x2bc0ae80c70196 0x2460b480a30546) (w 0x15042bb858f06e9 0x219c0a08145092a 0x1a9c0ab817d0516 0x28c151829d0122)) (q (w 0x12c41168001017a 0x45402486108123 0x1142a0404982b2 0x47c0a68141008b) (w 0xc343b785668147 0x8543bb848f0796 0x28c00080bd053e 0x5640b980490002))) (q (q (w 0x12600a80af0122 0x173a022c14d0089 0x126a048c5770b1e 0x57c03180910bba) (w 0x2460008053002a 0x1ce14e8073053d 0x2bc000811f0089 0x14a4090811a808b)) (q (w 0x118c05b83ad0a2a 0xa8c03a83070012 0x123c16483cb008a 0x5cc10a87770502) (w 0x54057800102b2 0x244039805f00a6 0x114202fc0bd0092 0x50402240758d22))))) (q (q (q (q (w 0x244039805f00ea 0x137a022c0bd0092 0xa7c151867f0346 0x13c2024c2310d22) (w 0x1504133867f0f56 0x4051804880bf 0x40664049815e 0x222c27a4073823e)) (q (w 0x47c1b1811f0cf2 0x169a048c145015e 0x2041b2881f002e 0x1ca040c5ef091e) (w 0x11402480af0122 0x26404080bc80e7 0x794000805e8103 0x1dbc1d6405f8462))) (q (q (w 0x117402f84a106f6 0x13b41338181091a 0x1cc14f82a30c22 0x11605e80450092) (w 0x126388818d0495 0x6e0db88790035 0x6c02fc86f09ed 0x1260a680490037)) (q (w 0x12415181790f89 0x1260f2815f04ce 0xa7c0df814d0035 0x834024401b853a) (w 0x8cc11a815f0036 0x184200dc5fb008a 0x17a024c2a302f2 0x17e2a387110846)))) (q (q (q (w 0xa72039c15f013d 0x1cc0df80e10366 0x17c247845d016a 0x1242f18145074e) (w 0xf2c0b681e502be 0x8cc34682b90c7e 0x2f402282350036 0xca436885e480bf)) (q (w 0xf2c02f8073829a 0x1a3415c863f07c6 0x11411982350036 0x8343e2401b817a) (w 0x17e14f82a30d22 0x150429480710465 0x114119805f0282 0x108c03780010036))) (q (q (w 0x8d40af801b0aee 0x200a00dc001008a 0x1160a285250f76 0x1ca00dc01b0ab1) (w 0x14841b587770796 0xa7c15188ab00ea 0x19b43158231029a 0x534315406f8036)) (q (w 0x6c2c5806f00be 0x1be3a4868280bf 0x12414e81450515 0x1c60ab815902f2) (w 0xa2c14e81810891 0x5643fb8157028a 0x6c31580710462 0xc8400f407180be)))))) (q (q (q (q (q (w 0x13b42e383650cda 0x56400d862b00e2 0x6a00fc01b0b16 0x224428240718b16) (w 0x8408f81450f82 0x2bc33c40738c56 0xf2c3404075846a 0x123c24686bf0ede)) (q (w 0x14bc09a8075022a 0x177428d85050186 0x151c315807302ba 0x7c02f801b0ac2) (w 0x6e00d84b500e2 0x47c03384b70199 0x179c14e829f03ba 0x7e00d8235015e))) (q (q (w 0x8414e80cb0c05 0x123c00f815d03a6 0x8c411a80990bde 0x200a00fc01b0962) (w 0x1524283853300aa 0x5140a6811f0966 0x179c14f40218bb6 0x6240e9815d00bf)) (q (w 0xc9c01081c9075a 0x7e00d801f0bb6 0x8602f868b0545 0xa74032826700f9) (w 0x81c0e9868d089e 0x17bc24781e502ba 0x19605e84b10132 0xa740ee80810199)))) (q (q (q (w 0x8408f80650bce 0x41188235015e 0x7e00d84b1003e 0x20b441584390f49) (w 0x8b40f881f30422 0xc2c1ff84ee8043 0x20c003806300cb 0x20ac23583230da6)) (q (w 0x148411780150e1a 0x12c40ee80210466 0x85441586a68043 0x86010829d041a) (w 0x207c346831d0a15 0x6ac3b08031087e 0xa740ae86730b82 0x7ac14f40318d16))) (q (q (w 0x149a010c0310042 0x14c03240319006 0x1a04269843b0376 0x57c25881bf03ba) (w 0x2f42ed83270952 0xffc37340638042 0x10fc269830705d6 0x176c19380630316)) (q (w 0x12c400f8021017a 0xc429f401f8036 0xc62ed80bc8043 0xc431e868d0db1) (w 0x187c0ec85c3028a 0x11200fc01b003e 0x1592022c11f029a 0x1a2a031c0bd0966))))) (q (q (q (q (w 0x170c14f82a303d6 0x14f400d8063008a 0x8fc000401b803e 0x600f801b0ab6) (w 0x400dc66900f1 0x211c0d780848003 0x166a00fc29d034a 0x19a42fe40458c56)) (q (w 0x6fc04f4063808a 0x219c0be815d0eb2 0x17ec0eb814d022a 0x1a04037406582be) (w 0x123c24683cb074e 0x5340af80650d7e 0x18c39285fb03ae 0x19600080450cd2))) (q (q (w 0x194023c0470461 0x19a433d800100c6 0x92022c001008a 0x75c2e8867b0742) (w 0x402287a9008e 0x2184065809280c7 0x10d4386882b0ea2 0x9dc14e87250a42)) (q (w 0x18c3a5815d009e 0x1ea401e885b0466 0x11400081d7008e 0x1ea410240318062) (w 0x76441c87fc809f 0x12640278159107a 0x1ea4018814b0962 0x428180450002)))) (q (q (q (w 0x19a40124031808a 0x19ea012c0010062 0x600080250036 0x6e132819d00d5) (w 0x12e2012c167008d 0x644047403180f2 0xc6018807a808b 0x11b201dc4970075)) (q (w 0xe34045404f8986 0xa60ab802880c7 0x12b2032c4c30f09 0x13143be4067897e) (w 0x1c6217843080df 0x1ce14784b90529 0x161a03ac4230b79 0x514293407b8846))) (q (q (w 0x13f402b811f0e0a 0x1f603c814d0002 0x171a040c05d0001 0x1f40ad81e30e12) (w 0xa8c26e805e8107 0x20c21780810516 0x1f414f800100fa 0x144403e829e810b)) (q (w 0x21603e85c3010a 0x1e404280c302b9 0x20e041807d0b86 0x2f2042c07d0f29) (w 0x124396858b02c6 0x1f5c042815d0d22 0x126041807d0002 0x13f429f80110f69))))))) (q (q (q (q (q (q (w 0x22e0008049010b 0x1e406182a102b9 0x1f603e808b0d22 0x10bc041858b0959) (w 0x1894013408b8002 0xe04438856b0776 0x16c429f852704de 0x20c2c580010116)) (q (w 0x10bc142807d0092 0x17f404180010b16 0x12d42b640278106 0x10bc04081ba8093) (w 0x68c0ae805f02be 0x415181bf053e 0x17c348808480bf 0x17e000802703ae))) (q (q (w 0x1f602f82cd0001 0x1f40e7811f00e1 0x13da038c00100be 0x47c03884f50ea6) (w 0x1c602f8145029a 0x11c3dd842f0c0d 0x17c0a6802700e2 0x1a40df800105fa)) (q (w 0x9c038804702d2 0x1c400f802680fb 0xe8433d401f80fa 0x1a4360817d0922) (w 0x1f400f829904ee 0x9c02f8071008e 0xf1200fc0490b36 0x1262bc85f1014a)))) (q (q (q (w 0x2034c14d0d51 0x1cdc02f811f075e 0xbf40df842f0f76 0x7c03c80690002) (w 0xbf43dd802080e3 0x51408f80690002 0x600f807900be 0x9c00f87a90079)) (q (w 0xe9c22040018002 0x1e402f801f0922 0x7c3b0802700e2 0x41198231002a) (w 0x11943204001804e 0x10fc1968637091e 0x13da00ac1ab0346 0x42c06f824d08fe))) (q (q (w 0x1a9c0f284b902a6 0xbbc0008031015a 0x2b40558249055a 0x99c2f784650962) (w 0x6ac0d1843f0352 0xa6c0ff8015050e 0x17040ab86a702b6 0x132c025401f8002)) (q (w 0x8943cf4021895e 0x841de84090606 0x3dc01a80288043 0x1cf419d83590216) (w 0x164c0d481a3055a 0x6ac0d1859d0662 0x154c3d5853a804f 0x408f80270b6e))))) (q (q (q (q (w 0xe642a0402784ce 0xa41cc80508053 0x12e4010868d004e 0xc440f2819d04ce) (w 0xa1c0d581a3087e 0x56c14d81ff002a 0x42e081570d4e 0xf9c00f848f06c2)) (q (w 0x7e0248572802b 0x17fc1c9836100dd 0x7c00080310972 0x99c023815f10d6) (w 0x55c2e0827f0eb6 0x1eec0b88558803f 0x7c1938339084a 0x95c1df84b10152))) (q (q (w 0x10fc18880150eb6 0x1a9c0d581a302b6 0x10f41ec85c102ae 0x159a00ac1ab0346) (w 0x188c3e3401f8732 0x1012010c4af078e 0x9e25782f905da 0x1032014c05d0ac1)) (q (w 0x4a01ac4050b02 0xe601c803d8002 0xd4024c4670f71 0x3ac19a80d280a3) (w 0x1a6000865680bf 0x1644282812f0015 0x82037c5550972 0x8612f879d0896)))) (q (q (q (w 0xd2c038c0470071 0x1e343f482ac80f3 0x206000854c80fb 0x2a041c0010439) (w 0x79a005c1cb00aa 0x1162042c67b08b2 0x105c170408b8cf6 0x23e00186a1087e)) (q (w 0x21aa048c0010f7d 0x22c04280690e4a 0x2160b6804680d3 0x22e35988570781) (w 0x72c02a87430a19 0x204045886b09fa 0xc24188801e8127 0x24400084b90806))) (q (q (w 0xe3405687f50d66 0x7e04982b100d2 0x39c2058437067d 0xe342578303058a) (w 0x77c0d180c08133 0x12bc00083e1087e 0x27c3e684ac813f 0xfec1a580010972)) (q (w 0x3c00f80990612 0xe340488235015e 0xac43e880690ed2 0x11c359809302da) (w 0x114360400f82da 0xefc36b885b03de 0x8a00fc04710ae 0x8e2d880010972)))))) (q (q (q (q (q (w 0x3e049800f003e 0x15b42bd85630a29 0xca404187f50732 0x425c83110656) (w 0x3c01181c10102 0xcdc3b18898803f 0x1f441a585430ada 0x5b4158801f0116)) (q (w 0x7e00780810046 0x36409d86cf091d 0x12c2d3402381b6 0x8c1b7837106d2) (w 0x8cc007801d00c2 0x7600f802b0172 0x9ac047838d0059 0x18415c832b008a))) (q (q (w 0x216c0f7800d077e 0x442b80470d4e 0x7400f8025001e 0xab2006c01f010a) (w 0x3e42f848f06be 0x762a088cf0aed 0x1fa00fc00d0071 0xc54203402383fa)) (q (w 0xae0f988b2804b 0xb6257827d00d5 0x1452025c7d10add 0x1a342b740618266) (w 0x1ae01e84b880d3 0x15ba03fc4970add 0x116c2b740838cf6 0x22e38f856e810b)))) (q (q (q (w 0x12b2047c06b1181 0x5dc0fc409180d6 0x156407187828127 0x2662938011071a) (w 0x13402283e102b9 0x3cc01c40458776 0x27e13f8098809b 0x64404f88830041)) (q (w 0x432010c38d095e 0xe8c1ce87f90e66 0xcb40ae8015001e 0x4c1cf849107d2) (w 0x854017400f8022 0xe74007815b042e 0xce41cf848f0746 0x173a007c099065a))) (q (q (w 0x57c2a6806d039a 0x4c2b680470002 0x13ca007c00f0072 0x8da00ac12f0256) (w 0xbe0bd80d50c66 0x19a4217800f011d 0x86c37685ca80db 0xbc05c80b70012)) (q (w 0xe741998641014e 0x7f404c83a3073e 0xd5a017c06d0072 0x18a405b871d068e) (w 0xbc3f980f10ca2 0xe4007838d0132 0x10bc048402f80da 0xd2c04fc669011f))))) (q (q (q (q (w 0x1d0a017c00f005e 0x15c21787bd0396 0x1b43348081002a 0x4a00ac4fd005e) (w 0xad2017c0390046 0x19842d284d310aa 0x3c1c685b108ea 0x15e00a83350672)) (q (w 0x12b2036c42f0cd1 0x15e035806d00ae 0x28e2d883bb0695 0x1ac0078057095a) (w 0x15ac16983f4801f 0xce433483b30ada 0x3e02b800f002a 0x19a400784210ad9))) (q (q (w 0x1472007c0150672 0x15ba00ac68508d2 0x114c2b740578baa 0x29e24a856e814b) (w 0xf02054c3bb0add 0x1ac1ca40ab8886 0x2de1a2856e816b 0xe5a05cc06b0945)) (q (w 0x7f42b740bd80d6 0x30e232856e8183 0xa4a063c1ff0add 0x17442b740c980d6) (w 0x336322856e8197 0x15ba067c6c30add 0x16842b740d18d0a 0x356329856e81a7)))) (q (q (q (w 0x15ba06bc3510add 0x1ac10540d98e2a 0x376272856e81b7 0x15ba070c74d0add) (w 0x132c2b740e58efe 0x3a63fd856e81cf 0x15ba075c7030add 0x215c2b740ef8d5e)) (q (w 0x3ce396856e81e3 0x15ba07ac5190add 0x22cc2b740f786ae 0x3ee32e856e81f3) (w 0xd2a07ec1b10add 0x110c0f340ff8886 0x40e221876c8203 0x15ba082c4430519))) (q (q (w 0xec2b7409d813a 0x41e226856e8077 0x15ba084c5cb0add 0x110c43340898112) (w 0x15bc035855c8217 0x44e152856e821b 0x15ba03cc44300f1 0x1442b740498092)) (q (w 0x2e035800a80a3 0x15ba015c02b0add 0x1ac0dc407d80fa 0x8e011856e80d7) (w 0x15ba049c0930add 0x842b74045808a 0xbe017856e8043 0x18200ac0150add))))))))) (q (q (q (q (q (q (q (w 0x25404240618272 0x191c215873e812b 0x46e2148876822b 0x165a08ec00f0961) (w 0x84101411f8e42 0x1d7a090c211033e 0x39416f8045808a 0x48406e82a90556)) (q (w 0x29c2eb84b101f2 0x5b4069817d0152 0x39600180050096 0xba41d4812101f1) (w 0x30c24482ad05ce 0x39407483e300a2 0x34c0be80a9014e 0x146025816d000a))) (q (q (w 0x39602880a902dd 0x31c04e80950221 0x100400480270b92 0x1d7c1e382df0c1a) (w 0x1da013c0a70046 0x209a03bc347069e 0x2560878111027e 0x35407683e308dd)) (q (w 0x9403b80a5012a 0x574019803f0f86 0x1c311802b006a 0x29c1c68099004e) (w 0x144069817d0152 0x96034804b01ca 0x29c3db808701a1 0xb7c00383470152)))) (q (q (q (w 0x3ec15682af0582 0x9405380a90f6e 0x35c0838112804f 0xae05480a7004e) (w 0x6400482dd01dd 0x106c0ab882107e2 0xc15a40338152 0x2dc019862f05be)) (q (w 0x1edc03e80fb00ae 0x9c06a82a9004a 0xd601580a9014e 0x1f0c317816b0569) (w 0x943db807d00ae 0x2a401380d50552 0xac01a8015014e 0x1edc07d80570066))) (q (q (w 0x29c01382a9004a 0x1faa00ac02b0152 0xb7c317841b02ae 0x15c00a8007018e) (w 0xaa43db807d01f6 0x29c01380d501ae 0x196a00ac02b0152 0xb5c15640278642)) (q (w 0x1224077402b855e 0x29c3f680a501a2 0x1fba019c0250152 0x2140028019002e) (w 0x3743f682b50042 0x12435683a902ba 0xcc01280a9014e 0x143f680d0800b))))) (q (q (q (q (w 0x1b3404582a7000b 0x2a405380270056 0xea200bc0d9004a 0x354366838d0602) (w 0x36400b82ab01ce 0x5e01280a9014e 0xad407780030089 0x18bc15480250752)) (q (w 0x5c20082ab01d6 0x29c07380d5002a 0xe053811d0152 0xab417a82f10009) (w 0x160018017004a 0x3e401180070329 0x3740bc819f0e62 0x1c6c16080eb0fa6))) (q (q (w 0x9405480a7054e 0x5400b81a10802 0xe3403440038006 0x42a001c003000a) (w 0x3c410d400587ca 0xec41f580ec800f 0x4fc04c836f0922 0x56056800f0132)) (q (w 0xf940b4854507a9 0x3041d78232802f 0x4401c85590026 0x136c00e4019871a) (w 0xc41b985f7003b 0x8d40be848d0186 0x30406380bb0dfe 0x541b0803d0022)))) (q (q (q (w 0x4c00c838f003e 0x133c18c80728043 0xc400e826104ce 0x12340e1809708ba) (w 0x8cc0be81790162 0xe3c00f80210462 0xf40088157095e 0x64408801306c2)) (q (w 0x3cc01c4015802a 0x5600a81570196 0x126408f401d8026 0x96059803a8043) (w 0x15b4208831701b5 0xc4415d801d0126 0xd842b582890fea 0xc403080b5017a))) (q (q (w 0x9e1be83910002 0xae248817d008d 0x1c3c1bc808d05a9 0x45c1c080b90702) (w 0x46402e805b00b2 0xce29783f30dca 0xca003c0070211 0x86c01c40338dde)) (q (w 0xfe0598038806b 0x8a018c0010061 0x22401c402380fe 0x40198554808b) (w 0x9fc43240498bf6 0x17ec024821b0042 0x2843c74021801a 0x322024c0e1019e)))))) (q (q (q (q (q (w 0x23c2ac404b84ce 0x5b403c809e80a3 0xe40b680f280af 0x10fc014405780ae) (w 0x6dc0df807b037a 0x57c1de818707fa 0x3340118099000e 0x178401c800f0002)) (q (w 0x16604d838d00ae 0x16402dc1010121 0x15e02b838d0bc2 0x2fa02cc26b10fd) (w 0x1f6c2474037806e 0x1a6032856c80c3 0x18601c80610025 0x149c13a861900d1))) (q (q (w 0x7c01b867d006a 0xe43fa8101071e 0xdf400980010a9a 0x1fd4030815d0122) (w 0x4c01c802b06c2 0x442b383610fea 0x149c13a810c80e7 0x12bc1c7801f004a)) (q (w 0x19f406f80010a9a 0x30401580e102ba 0xd843fa80390026 0x16427e407380e6) (w 0x10b4448856d0bb2 0xdc33e80df0846 0xac0ae83b7003e 0x4b4009803900c2)))) (q (q (q (w 0x1cc28987f506c2 0x3fc04840598ace 0x1cc036805880e7 0x9d40bb806880ef) (w 0x1a6000854d0a4e 0x9d43de80c50191 0x57433e80350a4e 0x15642a6802b006e)) (q (w 0xd8401c851300c2 0x15c0008077071a 0xae008801300b2 0xe402b80250131) (w 0xac00c40618026 0x19c2a6401980b2 0x117c242402b8ae2 0x159c000854d048a))) (q (q (w 0x4c00c80ff0ae2 0x16bc051802680b3 0xbc2b880010056 0x3da013c059095e) (w 0x12141bb845d0682 0x17a2015c37f01c6 0xac293803b04ce 0x34000854d048a)) (q (w 0x15c401c84ab071e 0x159c00c8059004e 0x1b4397400d8026 0x264025803a804f) (w 0x15c2a68245004e 0x4c2b880390002 0x362898011001a 0x11c0af81cd110d))))) (q (q (q (q (w 0x4c12780278ada 0x454013402b8072 0xbf41c7802b0156 0x165a013c0390026) (w 0x804002803f0b8a 0x159c2968527006a 0x9c2ac838d003e 0x4c080800d095e)) (q (w 0x2194009402b8072 0xd4034402f8072 0x3c02b80370cfa 0xe4009800d071e) (w 0xd409b8526801f 0x7c2b380370cfa 0x4c0068019071a 0x2bc017800f0072))) (q (q (w 0x244080854d0056 0x7c0128526801f 0x1842b3838f0a5a 0xe4009800d002a) (w 0x4c01c80c10b5a 0x12bc024400f801e 0x12bc024815c8033 0x20ac0194015802a)) (q (w 0x108c01687db0dbe 0x2194031849b012e 0x3400f84af03de 0xac002815c8057) (w 0x6c05d4005801a 0x88c0cc401b895e 0xc1418183cf0156 0x108c010817707ba)))) (q (q (q (w 0x12bc01880050036 0x16006838f003e 0x14010c42d0ad1 0x155a002c039001e) (w 0x5c0ae87db1056 0xe342f0800d071a 0x6c01b8232802f 0x340028057002e)) (q (w 0x160098039001e 0x6407e804502b9 0x4c006801d0046 0x440028039001e) (w 0x360568005807a 0x24407f80270a99 0x3e02d800d0cd2 0xf4007806d0019))) (q (q (w 0x9400a80f4801f 0x15c060821b0cfa 0x4c007800d0006 0xe00680990072) (w 0x1c1de81930f4d 0x3c00280230182 0xe400680990026 0x41403540038006)) (q (w 0x1e001830a800b 0x1c92006c0030105 0xc02f400f8006 0x2ac08a40038286) (w 0xcac2778006802b 0x5e442854e800f 0xe200cc00300dd 0x3401c401b84ba))))))) (q (q (q (q (w 0x3e0078038801b 0x1c200ec0bf0071 0x1d0c3de402382d2 0x14012c1cd00ba) (w 0x940008016800b 0x1c1c1fb40178aae 0x156c26d837d06c2 0x3c00980170abe)) (q (w 0x4002854c802f 0x4c00b80058aae 0x20400940178ada 0x960098557004a) (w 0x19427d800309d5 0x4012854b0016 0x2e00980170aae 0x1600580050025))) (q (q (w 0x433880190a5d 0x40c2c285610aae 0x5c00280290aae 0x52000c00f0026) (w 0x16a000c001001e 0x6000800f0c62 0x1600080ff011d 0x14000810500a1)) (q (w 0x2040e6874e8003 0xe0429340058ada 0x2e133803f0992 0x6c00ac18700e9) (w 0x1c4119815f012e 0x2c00f801d0012 0x204011856d0ad6 0xb4422283f68013)))) (q (q (q (w 0x10c2b3804106fa 0x13c2938003009a 0x24038815f002a 0x15427e856d0ad6) (w 0x244040800500a6 0xe0098001001e 0x6fc0e5887f09f9 0x14c0038780800b)) (q (w 0x1ecc0af80050376 0x2ac040800307ba 0x4040098001001e 0x163e680038122) (w 0xf74085872b1059 0x14c003811a8013 0x141ee800f0012 0x8400980030002))) (q (w 0x15aa000c0730006 0x440008429001e 0x1a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h43 h79 h87 h92 h95 h107 h109 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u23 := (R (R (R Z4023 u43 43) u87 87) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u45 := (R (R (R Z4114 u43 43) u107 107) u109 109)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u62 := (R (R (R Z4123 u43 43) u107 107) u126 126)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1280,Z2736,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z402,Z1538,(R Z3092 u188 188),Z402⟩,⟨Z706,Z1985,Z3912,Z706⟩,⟨(R u82 Z1009 82),(R u62 (R u45 Z2339 45) 62),Z4155,(R u82 Z1009 82)⟩⟩,⟨⟨Z184,Z1351,(R u63 Z2814 63),Z184⟩,⟨(R u65 Z452 65),(R (R Z1656 u95 95) u128 128),(R (R u62 (R Z3200 u61 61) 62) u190 190),(R u65 Z452 65)⟩,⟨(R u15 Z778 15),Z2042,Z3945,(R u15 Z778 15)⟩,⟨(R u82 Z1109 82),Z2468,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z244,Z1404,(R (R Z2910 u119 119) u128 128),Z244⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1828 98),(R u63 Z3272 63),(R (R Z564 u79 79) u107 107)⟩,⟨Z817,Z2064,Z4056,Z817⟩,⟨(R u23 Z1184 23),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u23 Z1184 23),(R u23 Z1184 23)⟩⟩,⟨⟨Z333,(R Z1496 u95 95),(R u62 Z2978 62),Z333⟩,⟨(R u15 Z621 15),(R (R Z1903 u97 97) u109 109),Z3641,(R u15 Z621 15)⟩,⟨(R u23 Z922 23),Z2223,Z4110,(R u23 Z922 23)⟩,⟨(R Z1230 u87 87),Z2680,(R Z1230 u87 87),(R Z1230 u87 87)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1299 18),(R Z2749 u119 119),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z417 1),(R Z1550 u126 126),Z3111,(R u1 Z417 1)⟩,⟨Z718,(R Z2007 u119 119),Z3918,Z718⟩,⟨(R u23 Z1025 23),(R (R Z2378 u109 109) u126 126),Z4162,(R u23 Z1025 23)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1364 u31 31) u155 155),(R u63 (R u23 Z2821 23) 63),(R Z191 u66 66)⟩,⟨(R Z507 u66 66),(R u98 Z1736 98),(R u63 Z3234 63),(R Z507 u66 66)⟩,⟨(R u15 Z782 15),Z2046,Z3952,(R u15 Z782 15)⟩,⟨(R u82 Z1119 82),(R Z2482 u128 128),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨Z283,Z1455,Z2945,Z283⟩,⟨Z595,(R u98 Z1839 98),Z3318,Z595⟩,⟨Z821,(R u34 Z2119 34),Z4063,Z821⟩,⟨(R u23 Z1189 23),Z2624,(R u23 Z1189 23),(R u23 Z1189 23)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R u62 Z1504 62),Z3001,(R (R Z352 u79 79) u87 87)⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1936 98),Z3774,(R u45 (R u15 Z631 15) 45)⟩,⟨Z952,Z2265,(R (R Z4118 u43 43) u107 107),Z952⟩,⟨Z1247,Z2691,Z1247,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1323 82),(R u62 Z2755 62),(R u65 Z126 65)⟩,⟨(R u65 Z434 65),(R (R Z1628 u31 31) u160 160),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u65 Z434 65)⟩,⟨Z722,Z2011,Z3928,Z722⟩,⟨Z1058,Z2435,Z1058,Z1058⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2859,(R u65 Z226 65)⟩,⟨(R u15 Z518 15),Z1791,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u15 Z518 15)⟩,⟨(R u15 Z786 15),Z2053,Z3958,(R u15 Z786 15)⟩,⟨(R u23 Z1139 23),(R Z2487 u128 128),(R u23 Z1139 23),(R u23 Z1139 23)⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2958,(R Z298 u66 66)⟩,⟨Z606,Z1852,Z3488,Z606⟩,⟨(R Z826 u79 79),(R u98 Z2151 98),Z4073,(R Z826 u79 79)⟩,⟨Z1222,(R (R Z2642 u119 119) u123 123),Z1222,Z1222⟩⟩,⟨⟨Z386,(R u62 Z1513 62),(R u63 Z3019 63),Z386⟩,⟨Z650,(R u98 Z1943 98),Z3866,Z650⟩,⟨(R (R Z965 u81 81) u87 87),Z2269,(R (R Z4122 u43 43) u107 107),(R (R Z965 u81 81) u87 87)⟩,⟨Z1264,(R Z2699 u114 114),Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1337 u92 92),(R (R Z2804 u114 114) u126 126),(R u65 Z130 65)⟩,⟨(R u65 Z446 65),Z1646,(R u127 Z3165 127),(R u65 Z446 65)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z2031,Z3935,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1081 18),(R (R Z2460 u47 47) u176 176),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1398,Z2904,(R u65 Z233 65)⟩,⟨Z546,(R u34 Z1802 34),(R u63 (R u62 Z3268 62) 63),Z546⟩,⟨Z796,Z2057,Z4048,Z796⟩,⟨(R (R (R u23 Z1153 23) u31 31) u151 151),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R (R u23 Z1153 23) u31 31) u151 151),(R (R (R u23 Z1153 23) u31 31) u151 151)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),Z1491,(R Z2962 u123 123),(R u23 (R u15 Z314 15) 23)⟩,⟨(R Z615 u92 92),Z1882,Z3559,(R Z615 u92 92)⟩,⟨(R u82 Z907 82),(R u98 Z2158 98),(R (R Z4103 u43 43) u107 107),(R u82 Z907 82)⟩,⟨Z1226,Z2647,Z1226,Z1226⟩⟩,⟨⟨Z392,Z1528,(R u63 Z3031 63),Z392⟩,⟨Z671,(R u98 Z1950 98),Z3903,Z671⟩,⟨(R u82 Z997 82),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z4138,(R u82 Z997 82)⟩,⟨Z1271,Z2731,Z1271,Z1271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1282 u81 81),Z2745,(R u65 Z24 65)⟩,⟨Z403,Z1540,(R Z3093 u188 188),Z403⟩,⟨Z715,Z1986,Z3913,Z715⟩,⟨(R u82 Z1012 82),(R u62 Z2345 62),Z4156,(R u82 Z1012 82)⟩⟩,⟨⟨Z185,Z1355,(R u63 (R u23 Z2815 23) 63),Z185⟩,⟨Z486,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R u62 (R Z3201 u61 61) 62) u190 190),Z486⟩,⟨(R u15 Z779 15),Z2043,Z3946,(R u15 Z779 15)⟩,⟨(R u82 Z1113 82),Z2470,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨Z275,Z1407,Z2912,Z275⟩,⟨Z565,(R u98 Z1836 98),(R u63 Z3273 63),Z565⟩,⟨Z818,(R u45 Z2083 45),Z4059,Z818⟩,⟨(R u23 Z1186 23),Z2594,(R u23 Z1186 23),(R u23 Z1186 23)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z1497 u95 95),(R Z2989 u50 50),(R (R Z347 u79 79) u87 87)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u34 Z1906 34),Z3670,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u23 Z934 23),Z2242,Z4111,(R u23 Z934 23)⟩,⟨(R Z1231 u87 87),Z2681,(R Z1231 u87 87),(R Z1231 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1306 18),(R Z2750 u119 119),(R u1 Z102 1)⟩,⟨(R u1 Z420 1),(R Z1551 u126 126),(R (R Z3118 u123 123) u128 128),(R u1 Z420 1)⟩,⟨Z719,(R Z2008 u119 119),Z3923,Z719⟩,⟨(R u23 Z1037 23),(R (R Z2379 u109 109) u126 126),Z4163,(R u23 Z1037 23)⟩⟩,⟨⟨(R Z193 u66 66),(R (R Z1366 u31 31) u155 155),(R u63 Z2823 63),(R Z193 u66 66)⟩,⟨(R Z509 u66 66),(R u98 Z1739 98),(R u63 Z3241 63),(R Z509 u66 66)⟩,⟨(R u15 Z783 15),Z2047,Z3955,(R u15 Z783 15)⟩,⟨(R u82 Z1120 82),(R Z2484 u128 128),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z287,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2947,Z287⟩,⟨Z598,(R u98 Z1840 98),Z3325,Z598⟩,⟨Z822,(R u34 Z2131 34),Z4067,Z822⟩,⟨(R u23 Z1190 23),Z2630,(R u23 Z1190 23),(R u23 Z1190 23)⟩⟩,⟨⟨Z380,(R u62 Z1507 62),Z3007,Z380⟩,⟨(R u15 Z632 15),(R u98 Z1937 98),Z3800,(R u15 Z632 15)⟩,⟨Z953,Z2266,(R (R Z4119 u43 43) u107 107),Z953⟩,⟨Z1248,Z2693,Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1331 82),Z2782,(R u65 Z127 65)⟩,⟨(R u65 Z440 65),(R (R Z1629 u31 31) u160 160),(R (R Z3123 u92 92) u128 128),(R u65 Z440 65)⟩,⟨Z723,Z2019,(R (R Z3929 u43 43) u107 107),Z723⟩,⟨Z1069,(R (R Z2456 u47 47) u176 176),Z1069,Z1069⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2869,(R u65 Z227 65)⟩,⟨(R u15 Z524 15),(R (R Z1793 u97 97) u107 107),(R u63 (R u62 Z3265 62) 63),(R u15 Z524 15)⟩,⟨(R u15 Z787 15),Z2054,Z3959,(R u15 Z787 15)⟩,⟨(R u23 Z1142 23),Z2488,(R u23 Z1142 23),(R u23 Z1142 23)⟩⟩,⟨⟨Z300,Z1478,(R Z2959 u123 123),Z300⟩,⟨(R Z612 u92 92),(R u45 Z1866 45),Z3495,(R Z612 u92 92)⟩,⟨(R Z828 u79 79),(R u98 Z2152 98),Z4074,(R Z828 u79 79)⟩,⟨Z1223,(R Z2643 u119 119),Z1223,Z1223⟩⟩,⟨⟨Z387,(R u62 Z1515 62),(R u63 Z3023 63),Z387⟩,⟨Z652,(R u98 Z1944 98),Z3895,Z652⟩,⟨(R (R Z966 u81 81) u87 87),(R Z2271 u107 107),Z4135,(R (R Z966 u81 81) u87 87)⟩,⟨Z1265,Z2700,Z1265,Z1265⟩⟩⟩,⟨⟨⟨Z139,Z1344,(R (R Z2805 u114 114) u126 126),Z139⟩,⟨(R u65 Z447 65),(R (R Z1653 u92 92) u95 95),(R (R Z3175 u109 109) u126 126),(R u65 Z447 65)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z2039,Z3936,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1103 82),Z2462,(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1400,(R (R Z2906 u119 119) u128 128),(R u65 Z237 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 Z1810 34),(R u63 Z3269 63),(R (R Z560 u79 79) u107 107)⟩,⟨Z814,Z2059,Z4050,Z814⟩,⟨(R (R (R u23 Z1154 23) u31 31) u151 151),Z2525,(R (R (R u23 Z1154 23) u31 31) u151 151),(R (R (R u23 Z1154 23) u31 31) u151 151)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z1492,(R Z2964 u123 123),(R u23 (R u15 Z317 15) 23)⟩,⟨(R Z616 u92 92),Z1888,Z3613,(R Z616 u92 92)⟩,⟨(R u82 Z910 82),(R u98 Z2160 98),Z4105,(R u82 Z910 82)⟩,⟨Z1227,(R Z2673 u50 50),Z1227,Z1227⟩⟩,⟨⟨Z399,Z1529,(R u63 Z3036 63),Z399⟩,⟨Z698,Z1955,Z3906,Z698⟩,⟨(R u82 Z999 82),Z2329,Z4139,(R u82 Z999 82)⟩,⟨Z1273,Z2732,Z1273,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1285 u81 81),(R Z2747 u119 119),(R u65 Z25 65)⟩,⟨Z404,(R Z1548 u126 126),(R Z3094 u188 188),Z404⟩,⟨Z716,Z1989,Z3914,Z716⟩,⟨(R Z1021 u92 92),Z2368,Z4158,(R Z1021 u92 92)⟩⟩,⟨⟨Z186,Z1356,(R u63 Z2817 63),Z186⟩,⟨Z497,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u62 (R Z3202 u61 61) 62) u190 190),Z497⟩,⟨(R u15 Z780 15),Z2044,Z3949,(R u15 Z780 15)⟩,⟨(R u82 Z1114 82),Z2472,(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨Z276,Z1413,Z2914,Z276⟩,⟨Z575,(R u98 Z1837 98),(R u63 Z3274 63),Z575⟩,⟨Z819,Z2100,Z4060,Z819⟩,⟨(R u23 Z1187 23),(R Z2616 u179 179),(R u23 Z1187 23),(R u23 Z1187 23)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z1499 u95 95),Z2994,(R (R Z350 u79 79) u87 87)⟩,⟨(R u45 Z628 45),(R u34 Z1911 34),Z3756,(R u45 Z628 45)⟩,⟨(R u23 Z935 23),Z2261,Z4112,(R u23 Z935 23)⟩,⟨Z1235,Z2682,Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1319 82),(R Z2752 u119 119),(R u65 Z117 65)⟩,⟨(R u1 Z421 1),(R Z1552 u126 126),(R (R (R Z3119 u92 92) u123 123) u128 128),(R u1 Z421 1)⟩,⟨Z720,(R Z2009 u119 119),Z3924,Z720⟩,⟨(R u23 Z1038 23),(R u127 Z2416 127),Z4165,(R u23 Z1038 23)⟩⟩,⟨⟨(R u1 Z211 1),Z1381,(R u63 (R u23 Z2824 23) 63),(R u1 Z211 1)⟩,⟨(R Z510 u66 66),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u63 (R (R (R Z3247 u31 31) u47 47) u61 61) 63) u191 191),(R Z510 u66 66)⟩,⟨(R u15 Z784 15),Z2051,Z3956,(R u15 Z784 15)⟩,⟨Z1126,(R Z2485 u128 128),Z1126,Z1126⟩⟩,⟨⟨Z288,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2948,Z288⟩,⟨Z600,(R u98 Z1841 98),Z3327,Z600⟩,⟨Z823,(R u98 Z2145 98),(R (R Z4068 u43 43) u107 107),Z823⟩,⟨(R u23 Z1191 23),Z2636,(R u23 Z1191 23),(R u23 Z1191 23)⟩⟩,⟨⟨Z382,(R u62 Z1509 62),(R (R Z3016 u114 114) u126 126),Z382⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1938 98),Z3823,(R u45 (R u15 Z633 15) 45)⟩,⟨Z963,Z2267,(R (R Z4120 u43 43) u107 107),Z963⟩,⟨(R Z1260 u17 17),(R Z2696 u114 114),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1332 82),Z2783,(R u65 Z128 65)⟩,⟨(R u65 Z441 65),(R (R Z1630 u31 31) u160 160),(R u127 Z3161 127),(R u65 Z441 65)⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),Z2020,Z3931,(R (R (R u15 Z746 15) u47 47) u143 143)⟩,⟨(R (R Z1070 u81 81) u87 87),(R (R Z2458 u47 47) u176 176),(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2871,(R u65 Z231 65)⟩,⟨(R u15 Z529 15),(R (R Z1794 u97 97) u107 107),(R u63 (R u62 Z3266 62) 63),(R u15 Z529 15)⟩,⟨Z788,Z2055,Z4034,Z788⟩,⟨(R (R (R u23 Z1150 23) u31 31) u151 151),Z2499,(R (R (R u23 Z1150 23) u31 31) u151 151),(R (R (R u23 Z1150 23) u31 31) u151 151)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z1479,(R Z2960 u123 123),(R u23 (R u15 Z308 15) 23)⟩,⟨Z613,(R Z1875 u33 33),Z3496,Z613⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2154 98),Z4075,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1224,(R (R Z2645 u119 119) u123 123),Z1224,Z1224⟩⟩,⟨⟨Z389,(R u62 Z1516 62),(R u63 Z3025 63),Z389⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1948 98),Z3896,(R (R Z666 u79 79) u109 109)⟩,⟨Z970,(R Z2273 u107 107),Z4136,Z970⟩,⟨Z1267,(R (R Z2721 u61 61) u181 181),Z1267,Z1267⟩⟩⟩,⟨⟨⟨Z172,Z1349,(R u63 Z2808 63),Z172⟩,⟨(R u65 Z449 65),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R u62 (R Z3198 u61 61) 62) u190 190),(R u65 Z449 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2040,Z3937,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1107 82),Z2463,(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1401,(R (R Z2907 u119 119) u128 128),(R u65 Z238 65)⟩,⟨(R (R Z561 u79 79) u107 107),(R u98 Z1826 98),(R u63 Z3270 63),(R (R Z561 u79 79) u107 107)⟩,⟨Z815,Z2060,Z4053,Z815⟩,⟨(R (R (R u23 Z1155 23) u31 31) u151 151),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R (R u23 Z1155 23) u31 31) u151 151),(R (R (R u23 Z1155 23) u31 31) u151 151)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),(R Z1494 u95 95),Z2965,(R u23 (R u15 Z320 15) 23)⟩,⟨(R Z617 u92 92),Z1894,Z3632,(R Z617 u92 92)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2161 98),Z4108,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1228,Z2678,Z1228,Z1228⟩⟩,⟨⟨Z400,Z1532,Z3071,Z400⟩,⟨Z702,Z1958,(R (R Z3907 u43 43) u107 107),Z702⟩,⟨(R u82 Z1000 82),(R u62 (R u45 Z2332 45) 62),Z4153,(R u82 Z1000 82)⟩,⟨Z1274,Z2733,Z1274,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1286 u81 81),(R Z2748 u119 119),(R u65 Z28 65)⟩,⟨Z405,(R Z1549 u126 126),(R Z3096 u188 188),Z405⟩,⟨Z717,(R Z2005 u119 119),Z3916,Z717⟩,⟨Z1023,Z2370,Z4159,Z1023⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1363 u31 31) u155 155),(R u63 Z2820 63),(R Z190 u66 66)⟩,⟨Z498,(R u98 Z1735 98),(R u63 Z3233 63),Z498⟩,⟨(R u15 Z781 15),Z2045,(R (R Z3950 u43 43) u107 107),(R u15 Z781 15)⟩,⟨(R u82 Z1115 82),Z2479,(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z281,Z1447,(R (R Z2934 u61 61) u185 185),Z281⟩,⟨Z593,(R u98 Z1838 98),Z3317,Z593⟩,⟨Z820,(R (R (R Z2112 u97 97) u107 107) u109 109),Z4061,Z820⟩,⟨(R u23 Z1188 23),(R Z2620 u179 179),(R u23 Z1188 23),(R u23 Z1188 23)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z1500,Z2995,(R (R Z351 u79 79) u87 87)⟩,⟨(R u15 Z630 15),(R u98 Z1932 98),Z3771,(R u15 Z630 15)⟩,⟨Z951,Z2262,(R (R Z4115 u43 43) u107 107),Z951⟩,⟨Z1236,Z2690,Z1236,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1322 82),Z2753,(R u65 Z125 65)⟩,⟨(R u1 Z423 1),Z1606,(R (R (R Z3120 u92 92) u123 123) u128 128),(R u1 Z423 1)⟩,⟨Z721,(R Z2010 u119 119),Z3925,Z721⟩,⟨Z1057,(R (R (R Z2430 u79 79) u107 107) u109 109),Z1057,Z1057⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1388 u92 92) u95 95),(R u63 (R u23 Z2826 23) 63),(R u65 Z225 65)⟩,⟨Z512,Z1778,(R u127 Z3255 127),Z512⟩,⟨(R u15 Z785 15),Z2052,Z3957,(R u15 Z785 15)⟩,⟨(R u23 Z1135 23),(R Z2486 u128 128),(R u23 Z1135 23),(R u23 Z1135 23)⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2956,(R Z296 u66 66)⟩,⟨Z604,Z1850,Z3328,Z604⟩,⟨(R Z825 u79 79),(R u98 Z2148 98),Z4070,(R Z825 u79 79)⟩,⟨(R u23 Z1192 23),(R (R Z2641 u119 119) u123 123),(R u23 Z1192 23),(R u23 Z1192 23)⟩⟩,⟨⟨Z383,(R u62 Z1510 62),(R (R Z3017 u114 114) u126 126),Z383⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1942 98),Z3848,(R u45 (R u15 Z634 15) 45)⟩,⟨(R (R Z964 u81 81) u87 87),Z2268,(R (R Z4121 u43 43) u107 107),(R (R Z964 u81 81) u87 87)⟩,⟨Z1262,(R Z2697 u114 114),Z1262,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1334 82),Z2795,(R u65 Z129 65)⟩,⟨(R u65 Z443 65),(R (R Z1631 u31 31) u160 160),(R u127 Z3163 127),(R u65 Z443 65)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z2025,Z3934,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1072 u81 81) u87 87),(R (R Z2459 u47 47) u176 176),(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1393 u95 95) u123 123),Z2897,(R u65 Z232 65)⟩,⟨Z541,(R (R Z1796 u97 97) u107 107),(R u63 (R u62 Z3267 62) 63),Z541⟩,⟨Z793,Z2056,(R (R Z4039 u43 43) u107 107),Z793⟩,⟨(R (R (R u23 Z1151 23) u31 31) u151 151),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R (R u23 Z1151 23) u31 31) u151 151),(R (R (R u23 Z1151 23) u31 31) u151 151)⟩⟩,⟨⟨(R u15 Z309 15),Z1480,(R Z2961 u123 123),(R u15 Z309 15)⟩,⟨(R Z614 u92 92),Z1881,Z3553,(R Z614 u92 92)⟩,⟨(R u82 Z906 82),(R u98 Z2157 98),Z4077,(R u82 Z906 82)⟩,⟨Z1225,(R (R Z2646 u119 119) u123 123),Z1225,Z1225⟩⟩,⟨⟨Z391,Z1527,(R u63 Z3029 63),Z391⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1949 98),Z3902,(R (R Z670 u79 79) u109 109)⟩,⟨(R u18 Z972 18),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z4137,(R u18 Z972 18)⟩,⟨Z1268,(R (R Z2724 u61 61) u181 181),Z1268,Z1268⟩⟩⟩,⟨⟨⟨Z175,Z1350,(R u63 Z2811 63),Z175⟩,⟨(R u65 Z450 65),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R u62 (R Z3199 u61 61) 62) u190 190),(R u65 Z450 65)⟩,⟨Z777,Z2041,Z3938,Z777⟩,⟨(R u82 Z1108 82),Z2466,(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1403,(R (R Z2909 u119 119) u128 128),(R u65 Z239 65)⟩,⟨(R (R Z563 u79 79) u107 107),(R u98 Z1827 98),(R u63 Z3271 63),(R (R Z563 u79 79) u107 107)⟩,⟨Z816,Z2063,(R (R Z4054 u43 43) u107 107),Z816⟩,⟨Z1182,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1182,Z1182⟩⟩,⟨⟨Z330,(R Z1495 u95 95),(R u62 Z2966 62),Z330⟩,⟨Z618,(R (R Z1900 u97 97) u109 109),Z3639,Z618⟩,⟨Z917,(R u98 Z2163 98),Z4109,Z917⟩,⟨(R Z1229 u87 87),Z2679,(R Z1229 u87 87),(R Z1229 u87 87)⟩⟩,⟨⟨Z401,Z1534,Z3075,Z401⟩,⟨Z704,(R (R Z1982 u47 47) u167 167),Z3909,Z704⟩,⟨(R u82 Z1008 82),(R u45 Z2333 45),Z4154,(R u82 Z1008 82)⟩,⟨Z1277,Z2734,Z1277,Z1277⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
