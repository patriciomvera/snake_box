import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s390224 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1504246261309030414) (lf 16107618416) (lf 9518817198302440800262)) (node (lf 954862087519248530) (lf 15101305037) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8486322021408760414342) (lf 1693419988130267224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1515577) (lf 10604380176) (lf 1515577) (lf 1515577))) (node (node (lf 900812294115631238) (lf 123709085556881) (lf 126458870415456) (lf 900812294115631238)) (node (lf 7896026202252887867526) (lf 1941733) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12684992683) (lf 3449251) (lf 12684992683) (lf 12684992683)) (node (lf 499741) (lf 10604478492) (lf 499741) (lf 499741))) (node (node (lf 1171471) (lf 1540279456911474710) (lf 1171471) (lf 1171471)) (node (lf 990895282651873420) (lf 132506789404873) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97318524526737) (lf 3408225) (lf 97318524526737) (lf 97318524526737)) (node (lf 1630279) (lf 1425571) (lf 1630279) (lf 1630279))) (node (node (lf 97316511015049) (lf 136904298930389) (lf 97316511015049) (lf 97316511015049)) (node (lf 10773348927599370633250) (lf 1657386792527724592) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 100617462112403) (lf 3539313) (lf 100617462112403) (lf 100617462112403)) (node (lf 15638143177) (lf 15033811040) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 1204363) (lf 114363102445710) (lf 15033958496) (lf 1204363)) (node (lf 87421443301511) (lf 1585320401323098144) (lf 87421443301511) (lf 87421443301511)) (node (lf 11879653543) (lf 136904835801273) (lf 11879653543) (lf 11879653543)) (node (lf 136901614297269) (lf 12886081552) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 10403029131) (lf 8855378520966094717072) (lf 16644874360) (lf 10403029131)) (node (lf 972878684850651272) (lf 1612345848116297766) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 15906250925) (lf 3195173) (lf 15906250925) (lf 15906250925)) (node (lf 106115557171377) (lf 1425566) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 113810124972175) (lf 118761685926038) (lf 113810124972175) (lf 113810124972175)) (node (lf 10671571086) (lf 59930565173323) (lf 10671571086) (lf 10671571086)) (node (lf 132503030849705) (lf 3514795) (lf 132503030849705) (lf 132503030849705)) (node (lf 127008023109831) (lf 1573027) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 10134659219) (lf 8265118743802991411352) (lf 10134659219) (lf 10134659219)) (node (lf 1482925) (lf 132506990739632) (lf 1482925) (lf 1482925)) (node (lf 12685058227) (lf 3424633) (lf 12685058227) (lf 12685058227)) (node (lf 113813212455051) (lf 1425514) (lf 113813212455051) (lf 113813212455051)))) (node (node (node (lf 10134610055) (lf 53331750412305) (lf 1572970) (lf 10134610055)) (node (lf 118209782161559) (lf 15101296856) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879653513) (lf 1121530463204868280) (lf 11879653513) (lf 11879653513)) (node (lf 101717107875993) (lf 10604445720) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 11476787339) (lf 14564368595) (lf 11476787339) (lf 11476787339)) (node (lf 10537361547) (lf 127558852821158) (lf 10537361547) (lf 10537361547)) (node (lf 97318524477583) (lf 3342661) (lf 97318524477583) (lf 97318524477583)) (node (lf 12953551024) (lf 14362591318) (lf 12953551024) (lf 12953551024))) (node (node (lf 96217938911367) (lf 66526963769431) (lf 96217938911367) (lf 96217938911367)) (node (lf 53328528777241) (lf 7315742765) (lf 53328528777241) (lf 53328528777241)) (node (lf 106114751766673) (lf 3457383) (lf 106114751766673) (lf 106114751766673)) (node (lf 1035941177416278150) (lf 15436374118) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 12013723795) (lf 1810635) (lf 12013723795) (lf 12013723795)) (node (lf 1324080283297005574) (lf 203417436569650) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 12685058197) (lf 3219847) (lf 12685058197) (lf 12685058197)) (node (lf 13758980237) (lf 1491011) (lf 13758980237) (lf 13758980237)))) (node (node (node (lf 13356032135) (lf 123709085573325) (lf 15369617486) (lf 13356032135)) (node (lf 100615985488007) (lf 15302680738) (lf 100615985488007) (lf 100615985488007)) (node (lf 96218878664843) (lf 208914994659388) (lf 96218878664843) (lf 96218878664843)) (node (lf 136902151184537) (lf 12886147096) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 13624500363) (lf 14564368533) (lf 13624500363) (lf 13624500363)) (node (lf 121508719730837) (lf 66528037642343) (lf 121508719730837) (lf 121508719730837)) (node (lf 96768768655502) (lf 3359063) (lf 96768768655502) (lf 96768768655502)) (node (lf 1745097) (lf 1294442) (lf 1745097) (lf 1745097))) (node (node (lf 7600842263877932630150) (lf 123709622509781) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1368227) (lf 130307430383788) (lf 1368227) (lf 1368227)) (node (lf 132504104607889) (lf 3441009) (lf 132504104607889) (lf 132504104607889)) (node (lf 15638012103) (lf 1573038) (lf 15638012103) (lf 15638012103))) (node (node (lf 14161436819) (lf 1810525) (lf 14161436819) (lf 14161436819)) (node (lf 127005875364007) (lf 8121131061) (lf 127005875364007) (lf 127005875364007)) (node (lf 101167352135846) (lf 3441021) (lf 101167352135846) (lf 101167352135846)) (node (lf 14832738445) (lf 1491045) (lf 14832738445) (lf 14832738445))))) (node (node (node (node (lf 1138823) (lf 114912858300615) (lf 16644489336) (lf 1138823)) (node (lf 1237015) (lf 15101304989) (lf 1237015) (lf 1237015)) (node (lf 7046766631) (lf 1693419988130267192) (lf 7046766631) (lf 7046766631)) (node (lf 66524279021593) (lf 10939924496) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 900812294652502150) (lf 132506252353737) (lf 136354475212896) (lf 900812294652502150)) (node (lf 828746454143238280) (lf 2007269) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15906218155) (lf 3482023) (lf 15906218155) (lf 15906218155)) (node (lf 106115557138589) (lf 11678220316) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 43431850270727) (lf 1540279456911376406) (lf 43431850270727) (lf 43431850270727)) (node (lf 990895282651824268) (lf 8855486620552901755048) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 132503030849709) (lf 3440993) (lf 132503030849709) (lf 132503030849709)) (node (lf 56630687948871) (lf 1490979) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 936828446616682632) (lf 136904298930377) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1482915) (lf 1657386792259289136) (lf 1482915) (lf 1482915)) (node (lf 98968060313746) (lf 3359091) (lf 98968060313746) (lf 98968060313746)) (node (lf 14564270217) (lf 1425509) (lf 14564270217) (lf 14564270217)))) (node (node (node (lf 1335435) (lf 113813011087502) (lf 1572965) (lf 1335435)) (node (lf 100615985504407) (lf 1585320401323032608) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416524455) (lf 136905574121688) (lf 12416524455) (lf 12416524455)) (node (lf 106115288719529) (lf 113259361976336) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 11476770955) (lf 8855446076609772716176) (lf 15435907174) (lf 11476770955)) (node (lf 87421711769747) (lf 1612345848116068390) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992653) (lf 3326245) (lf 12684992653) (lf 12684992653)) (node (lf 106115490054320) (lf 1491102) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 96217938911371) (lf 118761685827734) (lf 96217938911371) (lf 96217938911371)) (node (lf 10671538318) (lf 1630362445917470762) (lf 10671538318) (lf 10671538318)) (node (lf 106114751783057) (lf 3539297) (lf 106114751783057) (lf 106114751783057)) (node (lf 118211393151111) (lf 13825761358) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 10403094675) (lf 9150562459341049888920) (lf 10403094675) (lf 10403094675)) (node (lf 1876141) (lf 132506990543024) (lf 1876141) (lf 1876141)) (node (lf 16443154611) (lf 3449251) (lf 16443154611) (lf 16443154611)) (node (lf 13758980235) (lf 16107552880) (lf 13758980235) (lf 13758980235)))) (node (node (node (lf 11208351879) (lf 62127843434513) (lf 16107700336) (lf 11208351879)) (node (lf 100615985488019) (lf 15101296848) (lf 100615985488019) (lf 100615985488019)) (node (lf 15637815465) (lf 136904768684216) (lf 15637815465) (lf 15637815465)) (node (lf 136901614297241) (lf 10939990040) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 13624270987) (lf 14832804051) (lf 13624270987) (lf 13624270987)) (node (lf 10671579283) (lf 127558852591782) (lf 10671579283) (lf 10671579283)) (node (lf 792729753094504590) (lf 3359055) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12953518256) (lf 15033679968) (lf 12953518256) (lf 12953518256))) (node (node (lf 113810124955783) (lf 53332287348761) (lf 113810124955783) (lf 113810124955783)) (node (lf 53328528777233) (lf 7584194637) (lf 53328528777233) (lf 53328528777233)) (node (lf 132504104607917) (lf 3457387) (lf 132504104607917) (lf 132504104607917)) (node (lf 1035945575462789254) (lf 16107462768) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 14161207443) (lf 1810587) (lf 14161207443) (lf 14161207443)) (node (lf 100617059377319) (lf 2007157) (lf 100617059377319) (lf 100617059377319)) (node (lf 16443220149) (lf 3375485) (lf 16443220149) (lf 16443220149)) (node (lf 14832771277) (lf 13825917006) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 7305658333200028598407) (lf 132505178595529) (lf 123159664394326) (lf 7305658333200028598407)) (node (lf 118208171532423) (lf 893029) (lf 118208171532423) (lf 118208171532423)) (node (lf 94569476931722) (lf 208914457788476) (lf 94569476931722) (lf 94569476931722)) (node (lf 9150418326558640242840) (lf 117657945423896) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 15944059559947) (lf 16443482325) (lf 15944059559947) (lf 15944059559947)) (node (lf 846763051944411276) (lf 66528037642313) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96218677297294) (lf 3424599) (lf 96218677297294) (lf 96218677297294)) (node (lf 1876169) (lf 16107421808) (lf 1876169) (lf 1876169))) (node (node (lf 82209907429036952849072140) (lf 123709622509769) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1400995) (lf 1974385) (lf 1400995) (lf 1400995)) (node (lf 8855234388183685070992) (lf 3457393) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564335817) (lf 1425475) (lf 14564335817) (lf 14564335817))) (node (node (lf 99516339626131) (lf 6510321693) (lf 99516339626131) (lf 99516339626131)) (node (lf 127005338427527) (lf 134705476960436) (lf 127005338427527) (lf 127005338427527)) (node (lf 101167352135830) (lf 3473789) (lf 101167352135830) (lf 101167352135830)) (node (lf 1695823) (lf 1876150) (lf 1695823) (lf 1695823))))) (node (node (node (node (lf 1204359) (lf 114363102478534) (lf 13825998926) (lf 1204359)) (node (lf 87421443301523) (lf 1843297) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825606697) (lf 1693419988130136120) (lf 3825606697) (lf 3825606697)) (node (lf 106115288719541) (lf 11678122000) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 5033271307) (lf 123709085524113) (lf 15436914790) (lf 5033271307)) (node (lf 972878684850667668) (lf 1892455) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685025453) (lf 3522833) (lf 12685025453) (lf 12685025453)) (node (lf 106115557073053) (lf 12215091228) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 87420906365067) (lf 119311441649815) (lf 87420906365067) (lf 87420906365067)) (node (lf 87421577519247) (lf 9150634525732254580904) (lf 87421577519247) (lf 87421577519247)) (node (lf 106114751783081) (lf 3473761) (lf 106114751783081) (lf 106114751783081)) (node (lf 47834057990151) (lf 1491107) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 936845489248256140) (lf 123709622395033) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1417385) (lf 132506789224625) (lf 1417385) (lf 1417385)) (node (lf 1482805) (lf 3375481) (lf 1482805) (lf 1482805)) (node (lf 15638012041) (lf 1876142) (lf 15638012041) (lf 15638012041)))) (node (node (node (lf 1335443) (lf 1712209) (lf 1876160) (lf 1335443)) (node (lf 118208171548823) (lf 1585320401054597152) (lf 118208171548823) (lf 118208171548823)) (node (lf 15637749927) (lf 136905574121656) (lf 15637749927) (lf 15637749927)) (node (lf 106115288719513) (lf 123154966773776) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 13624254603) (lf 14430150867) (lf 13624254603) (lf 13624254603)) (node (lf 87421711769739) (lf 1612345298024710182) (lf 87421711769739) (lf 87421711769739)) (node (lf 15906349229) (lf 3211559) (lf 15906349229) (lf 15906349229)) (node (lf 106115490054320) (lf 1573022) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 113810124955787) (lf 118211594469526) (lf 113810124955787) (lf 113810124955787)) (node (lf 87421510402190) (lf 1941613) (lf 87421510402190) (lf 87421510402190)) (node (lf 132504104607919) (lf 3359079) (lf 132504104607919) (lf 132504104607919)) (node (lf 127007486173319) (lf 14362632278) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 12013707411) (lf 1810643) (lf 12013707411) (lf 12013707411)) (node (lf 1026919682631073954) (lf 132506722107568) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 12685090997) (lf 3473785) (lf 12685090997) (lf 12685090997)) (node (lf 13893197963) (lf 16644423800) (lf 13893197963) (lf 13893197963)))) (node (node (node (lf 11208417415) (lf 62128917192777) (lf 16644571256) (lf 11208417415)) (node (lf 118208171532435) (lf 15101264080) (lf 118208171532435) (lf 118208171532435)) (node (lf 15637881001) (lf 1121530463204868280) (lf 15637881001) (lf 15637881001)) (node (lf 136902151184565) (lf 11678187544) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 11476885643) (lf 14295916693) (lf 11476885643) (lf 11476885643)) (node (lf 10671579275) (lf 127008761233574) (lf 10671579275) (lf 10671579275)) (node (lf 96768768688294) (lf 3440975) (lf 96768768688294) (lf 96768768688294)) (node (lf 11953940565911115726914) (lf 1876126) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 113811198697607) (lf 66526426882073) (lf 113811198697607) (lf 113811198697607)) (node (lf 53328528744465) (lf 7584194605) (lf 53328528744465) (lf 53328528744465)) (node (lf 106114751733905) (lf 3375473) (lf 106114751733905) (lf 106114751733905)) (node (lf 14027399367) (lf 16644333688) (lf 14027399367) (lf 14027399367))) (node (node (lf 12013756563) (lf 1728667) (lf 12013756563) (lf 12013756563)) (node (lf 127005338443943) (lf 991349) (lf 127005338443943) (lf 127005338443943)) (node (lf 101717107859607) (lf 3391869) (lf 101717107859607) (lf 101717107859607)) (node (lf 15906513101) (lf 14362787926) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 13745036271623) (lf 132506252353743) (lf 15369683030) (lf 13745036271623)) (node (lf 118209782210711) (lf 1876195) (lf 118209782210711) (lf 118209782210711)) (node (lf 7315234829) (lf 3162371) (lf 7315234829) (lf 7315234829)) (node (lf 9150449853405299277976) (lf 123155503644696) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 24740957921293) (lf 14832803989) (lf 24740957921293) (lf 24740957921293)) (node (lf 990878240020267148) (lf 66528037642281) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1450033) (lf 3473751) (lf 1450033) (lf 1450033)) (node (lf 1745101) (lf 16644292728) (lf 1745101) (lf 1745101))) (node (node (lf 82209907429036952849072136) (lf 136904298930391) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1466531) (lf 1657386792527921232) (lf 1466531) (lf 1466531)) (node (lf 8855301943827363070096) (lf 3482023) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15638077641) (lf 13825851470) (lf 15638077641) (lf 15638077641))) (node (node (lf 99516339658901) (lf 6241820701) (lf 99516339658901) (lf 99516339658901)) (node (lf 127005875298439) (lf 2039929) (lf 127005875298439) (lf 127005875298439)) (node (lf 101167352037526) (lf 3506557) (lf 101167352037526) (lf 101167352037526)) (node (lf 1504246261309063238) (lf 15436529766) (lf 1504246261309063238) (lf 1504246261309063238))))) (node (node (node (node (lf 1335431) (lf 114363102478478) (lf 14362869846) (lf 1335431)) (node (lf 100615582834835) (lf 1585320401323098192) (lf 100615582834835) (lf 100615582834835)) (node (lf 7046766601) (lf 1693419987324829752) (lf 7046766601) (lf 7046766601)) (node (lf 101717107974297) (lf 12214992912) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 9597722763) (lf 132506252353681) (lf 16108003440) (lf 9597722763)) (node (lf 972878684850667656) (lf 1612345848116297798) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11879686285) (lf 3178789) (lf 11879686285) (lf 11879686285)) (node (lf 103915929829532) (lf 1335454) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 96217938927759) (lf 118761685926086) (lf 96217938927759) (lf 96217938927759)) (node (lf 10671571094) (lf 9150666052578913616040) (lf 10671571094) (lf 10671571094)) (node (lf 97318524493969) (lf 3490145) (lf 97318524493969) (lf 97318524493969)) (node (lf 118211393167559) (lf 1572899) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 1204243) (lf 136904298930329) (lf 1204243) (lf 1204243)) (node (lf 1482921) (lf 132506990739664) (lf 1482921) (lf 1482921)) (node (lf 12416622771) (lf 3408249) (lf 12416622771) (lf 12416622771)) (node (lf 1663051) (lf 15436464230) (lf 1663051) (lf 1663051)))) (node (node (node (lf 89070240874630) (lf 62128917192783) (lf 15436611686) (lf 89070240874630)) (node (lf 100615582834823) (lf 123709823844560) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416589993) (lf 136905573990584) (lf 12416589993) (lf 12416589993)) (node (lf 136902151184567) (lf 15369109520) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 10403045515) (lf 14430134419) (lf 10403045515) (lf 10403045515)) (node (lf 10671595675) (lf 127558852821190) (lf 10671595675) (lf 10671595675)) (node (lf 97318524510351) (lf 3547567) (lf 97318524510351) (lf 97318524510351)) (node (lf 12953551032) (lf 13825720398) (lf 12953551032) (lf 12953551032))) (node (node (lf 113811198697611) (lf 1777753) (lf 113811198697611) (lf 113811198697611)) (node (lf 18143888220177) (lf 7584194667) (lf 18143888220177) (lf 18143888220177)) (node (lf 132503030849681) (lf 3424615) (lf 132503030849681) (lf 132503030849681)) (node (lf 963883583378350214) (lf 1876131) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 10403111059) (lf 14832787611) (lf 10403111059) (lf 10403111059)) (node (lf 1368103) (lf 7852548179) (lf 1368103) (lf 1368103)) (node (lf 16443187381) (lf 3187075) (lf 16443187381) (lf 16443187381)) (node (lf 14027432139) (lf 1573046) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 13355901063) (lf 62128917192721) (lf 123159127523406) (lf 13355901063)) (node (lf 118209782145171) (lf 7181492323) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400875) (lf 208914994790492) (lf 1400875) (lf 1400875)) (node (lf 106115288604825) (lf 12215058456) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 13624369291) (lf 14832836821) (lf 13624369291) (lf 13624369291)) (node (lf 103914386186389) (lf 1908841) (lf 103914386186389) (lf 103914386186389)) (node (lf 96768768688270) (lf 3457359) (lf 96768768688270) (lf 96768768688270)) (node (lf 1679561) (lf 15436333158) (lf 1679561) (lf 1679561))) (node (node (lf 113811198828687) (lf 66526963769369) (lf 113811198828687) (lf 113811198828687)) (node (lf 319523) (lf 132507057627309) (lf 319523) (lf 319523)) (node (lf 132504104607913) (lf 3408241) (lf 132504104607913) (lf 132504104607913)) (node (lf 14564270279) (lf 1491118) (lf 14564270279) (lf 14564270279))) (node (node (lf 14161240211) (lf 120960373571738) (lf 14161240211) (lf 14161240211)) (node (lf 100617059360903) (lf 8121131093) (lf 100617059360903) (lf 100617059360903)) (node (lf 828762948696850582) (lf 3416479) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15906611405) (lf 15033876576) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 22541666230281) (lf 132506252353741) (lf 136353804124246) (lf 22541666230281)) (node (lf 118209782145159) (lf 1908965) (lf 118209782145159) (lf 118209782145159)) (node (lf 11879686315) (lf 3350935) (lf 11879686315) (lf 11879686315)) (node (lf 1548349) (lf 136349643374616) (lf 1548349) (lf 1548349))) (node (node (lf 918828891648401546) (lf 1761367) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 990895282651873428) (lf 136905372803303) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106114751783085) (lf 3375457) (lf 106114751783085) (lf 106114751783085)) (node (lf 125358554317000) (lf 1425443) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 97316511015053) (lf 136903762043081) (lf 97316511015053) (lf 97316511015053)) (node (lf 1859747) (lf 1657386792527921200) (lf 1859747) (lf 1859747)) (node (lf 1466419) (lf 3506545) (lf 1466419) (lf 1466419)) (node (lf 14027399305) (lf 14362722390) (lf 14027399305) (lf 14027399305))) (node (node (lf 954862087250813074) (lf 15101305045) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8486285992611741450374) (lf 66528306077753) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100617260679318) (lf 3383707) (lf 100617260679318) (lf 100617260679318)) (node (lf 1504246261309063182) (lf 1491050) (lf 1504246261309063182) (lf 1504246261309063182))))))
set_option maxRecDepth 65536 in
private def p390224 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81a216c1db037d 0xd32217c20b03aa 0xae4211443186fe 0xdac1b444338842) (w 0xda41b58358886b 0xc0221cc2e3086f 0xda4182443b8572 0x10c41b2443d8642)) (q (w 0xd461918350887f 0x4341634441855a 0x7be0f7842c8887 0x10ea216c37f06a9) (w 0x27406644398872 0x7540ed824a888b 0xd36216834c888f 0x7ba216c43705bd))) (q (q (w 0xddc1a041ef8462 0xf34007444986ea 0xf5c02b83f28897 0xf14025800e889b) (w 0x90a228c3d7089f 0xd241a344538672 0xcde1ae833688ab 0x10a40cc82670629)) (q (w 0x3a0ccc29f0546 0x4940d343c98792 0x6d418f833088af 0x7b420241b58656) (w 0xcae07c8134863f 0xcea198c3cf001d 0xdfc19c433b86d6 0xf161e2800e8673)))) (q (q (q (w 0xf3e0c6808b0145 0xfdc1fa82510805 0x116e19c833e88b3 0x3321bac37706e9) (w 0x9fc0df437780ae 0x117e09f80ec88bb 0xf3620e83cd01d9 0x31a230c04b0191)) (q (w 0x51422f4463810a 0x36406e817e88bf 0x119e05980c688cb 0xdfc19944698126) (w 0xaac1a8833c8667 0x44c076446b8486 0x494187831302e6 0x36406e817888db))) (q (q (w 0x99c0cc846d08df 0x6340d781b305fa 0x8f405c80808333 0x5a40bc40b982e2) (w 0x2e603480b8847b 0x99e05480a70522 0x11bc07c823d08bd 0x1ac05b808088db)) (q (w 0x99c063823902e2 0x6340d7808b079e 0x99e07c813a8473 0x82410381d30072) (w 0xae415543cf809e 0xb8a237c3b70776 0xeec15c846f069a 0xf04007434d876e))))) (q (q (q (q (w 0x1196232800e8783 0xee21e5c3cb001d 0xd341de446f852e 0x3fe06c80fe869b) (w 0xbac17481dd0589 0xa7c151830c88e3 0xc8e191835a8547 0xd6e1ef825107d9)) (q (w 0x8ae0dc81bd0455 0xc841b482f50609 0x11d621b830688e7 0x11de07280e90335) (w 0xc621b1c37f06c5 0x5b40d3447985ea 0xc64190837888f7 0xa8416c432186d2))) (q (q (w 0x11f61ba836686d3 0x4193836f0639 0xbd41de400181c2 0xc9e0ea81d2863b) (w 0x3221b7c43d06f1 0xdd41ab4379815e 0x11fe00b8208887b 0xc9e1058327040d)) (q (w 0x6b2240c11f0235 0x11d41714483834e 0xc560f2831488eb 0xd4a242c14d0775) (w 0x49409b435386ba 0x42409b435d8242 0x14c02b83c0890f 0x1226167831a80a7)))) (q (q (q (w 0x6fa245c093018d 0x93412481c704b2 0x9240eb81d0891b 0x71c125448f849a) (w 0x80c125425b84b6 0x6fc1188233051e 0x33212dc25b091a 0xb3c170427584ea)) (q (w 0xd3e1b5834e8923 0x9321b5c281037d 0x81a249c0150032 0xa5c220449580ae) (w 0x125e05980cc8883 0x9320f7c1ef0495 0x98c0df424b8396 0xc4c0b782fa849b))) (q (q (w 0xa5c208416f8616 0x126605a80c885f7 0x3a24dc0570415 0x5b40d843938726) (w 0x8c031449d8366 0x127e022806502aa 0x6fa250c169035d 0x11406444a38446)) (q (w 0xa540f98290894b 0x6dc0de826b03e7 0x32403780ca894f 0x6d60da80e08953) (w 0x12ae14981db0521 0xd7a256c2170519 0x45418743498692 0x61422f435f8616)))))) (q (q (q (q (q (w 0x12c60b0817a895f 0xb1a22fc45f095e 0xad40ec8115031e 0x12be07c82b102f2) (w 0xa320fbc1f705b1 0x93216cc24308b6 0x87c251424d84c2 0xb9c09481f6843f)) (q (w 0x121c09d41f785da 0xdc0178206890f 0xd1e1a483468947 0x114a1a4c10901fd) (w 0x20c121437f86fe 0x10ec21b82dc88a7 0xb761f383eb0572 0x10de12380170491))) (q (q (w 0x6ca259c1810365 0x74412344b5822a 0x97414741d1886e 0x10f621e8316896f) (w 0xabc1588019039d 0xabc22182b48973 0x43608682c28887 0xa1a25dc20d0525)) (q (w 0x74222dc24308b6 0x72412341d184ba 0xf5c0c783d8897b 0x13060c7830e897f) (w 0xa620b1c0dd02c5 0x36c08d40df81be 0x40606c81008237 0xb1a14cc29f0585)))) (q (q (q (w 0xa7c16242c3853e 0x14e0268052858b 0x3c2163c0db0901 0x6a423640d781ae) (w 0x117e006845e81e3 0xc92070c32901c1 0xdc40704325865e 0x36606c800e81c3)) (q (w 0x3a071c0e3001d 0x37400740db81b6 0xca61d3800e81bb 0x3a197c3d1001d) (w 0xf54007437187a6 0x3e1c1800e874f 0x3b2003c00701d9 0x34076400b8016))) (q (q (w 0x37e14e80de801b 0xf5a076c003079d 0x11f421d4383813a 0x5e404c8348879f) (w 0xf641eb81b302f6 0x4a41b443498752 0x2f2094c2e705da 0x2b605680c9004e)) (q (w 0x304034817100fd 0xf02034c0c7017a 0x2f6005800d000e 0xea20fbc2bf03ed) (w 0x74c10443838706 0xf4e1f2845c87a3 0xf5604c80930781 0xb7617a82cf05b9))))) (q (q (q (q (w 0xfaa190c3210609 0x44c25a42dd85ba 0xf4c148446d8586 0x10404180ca88fb) (w 0xb5416981b48903 0x6cc09e82e2836b 0x56a169c18105fe 0xb560d981af024a)) (q (w 0xd541b282d3060d 0x12e2169c3650602 0xbfe1f682dd08da 0x5a425ac00d02c5) (w 0x6bc1a4812502ae 0xadc0c084b90366 0xf641f28301060a 0xa5c0af82f08987))) (q (q (w 0xb9425c83e70692 0x90a1a4c3d90366 0x162240c2010902 0x5d406380cb016a) (w 0x70c1f382b501fa 0xd8c1a484810382 0x130c1b283330672 0xf641eb82ff044e)) (q (w 0xbd410683df0752 0xf02113c3dd07da 0x9dc1d480b50166 0xb742218203039a) (w 0xfa406f8227043a 0xfb41e98293041a 0x11f412c8231049e 0x11f20e6c3e5037e)))) (q (q (q (w 0xf940df81cd04c2 0x8760c78312839b 0xc5a05ec3e50179 0x37c1574227859e) (w 0xbac0ee82e88463 0xc64224828884b3 0x89e17a822684c3 0xb7615a81d90561)) (q (w 0x2a217fc07502f5 0x2e60d780a70172 0xb060db82c10251 0x68414584490635) (w 0x59c0b1428b84f6 0x5ba18bc17f02fa 0x7320b7c1b903ba 0xb020dec1b9037a))) (q (q (w 0x12406442c183b6 0xd1c1704349815e 0xf4e15b82b2868f 0x110e10580370191) (w 0x812224c12d0361 0x6fa102c1d704e2 0x864126447d8476 0xf0402284988433)) (q (w 0x5e40bd80fd0126 0xb540b483a907ae 0x44c0928299017a 0xc240f081b3035e) (w 0x1140f0846c808b 0x85c1a384ac808b 0xd1e0b9830c81fb 0x5e40be809302c5))))))) (q (q (q (q (q (q (w 0x2f408483a907ae 0xd1c0d9812508db 0x9ec0698260868f 0x1141a381ae84c3) (w 0x68c2364045897e 0x22c0654347824a 0xe54024848187ae 0x3441d483dd095b)) (q (w 0x11541438289041e 0x98418c838506fa 0xbd41a383a304f6 0xd1e0d9824f033e) (w 0x6ba1bec2b90871 0xfac1f683e1068e 0xe141a483a8868f 0x83c10b83a307ba))) (q (q (w 0xb3c11382e104f6 0xc8c1b38375027a 0x60417a830506da 0xc160d8824f07d2) (w 0x69405e818b07ad 0xbd4190434982da 0xd241d1827b0643 0x6041278305033e)) (q (w 0xd9e2398342860b 0x1141f68305068d 0x6d2022c3e107d6 0xfa182c2f905ee) (w 0x12041ca41f183e2 0xe140c184ac868f 0x85410b81b507ba 0xb8c16f8307041e)))) (q (q (q (w 0x4141df83db07c6 0xb8a082c2bd060e 0xc120c1c2150576 0xbe417b8183020a) (w 0xbcc1d4830f07da 0xdd421a83190636 0xd141a083430646 0x4f41df83db07c6)) (q (w 0x4160d7819f0366 0xe8c02480d1068d 0x55405e81a30752 0x83c10b83dd070a) (w 0x4940828289050e 0x9da082c1af0366 0x2b4019807f046a 0x122c04580110782))) (q (q (w 0xde405783d7018e 0x9ec1d181a30752 0x5cc236418384f2 0x6bc0d98125061e) (w 0x44403082d4842b 0xe5404680a70196 0x8541f6835b04ae 0x6bc0c181050752)) (q (w 0x1141f083eb0366 0x2f40c283d6808b 0xa1c10b838502a2 0x43c25f83ed06ce) (w 0x192030c1810362 0x65c02480bd0256 0xea41c2839507ba 0x34c068820d041e))))) (q (q (q (q (w 0xfb41b38289050e 0x5b41a483a3097e 0x1260c080610352 0x304093805f02b5) (w 0x43c1d480af06f2 0x9ec0c183a30362 0x1261f5804904f2 0xe5402fc18d07ad)) (q (w 0x12425f83ed04ae 0xe5a022c3e1008a 0xd406d4049811a 0x116412b804880c3) (w 0xf12024c2850806 0x2361fd800d0016 0x21406640c1800e 0x40409d41058166))) (q (q (w 0x8dc1b54127890e 0x4e4163813a8257 0x65e21a83008307 0x3020d4c0570411) (w 0x68c04640c187f6 0x68c0d7408d834a 0x6940d180c0842b 0xc1c21f82aa846b)) (q (w 0xa1e07a813484f7 0x8dc16081f704d5 0x1004109838683ef 0x1bc25183c4846f) (w 0xa26077813a84d7 0x11c2160c0df0569 0x4da16ac0e50286 0x25423342f785ca)))) (q (q (q (w 0x37603880dc85f3 0x822182c0150305 0x72c125849b03de 0x7be07b81828397) (w 0x4ea125c0f902f9 0x72a18cc0db01b2 0x110a0e5c0570136 0x6140b1404d809a)) (q (w 0x28218dc17f02fa 0x3721a0c0030012 0xd1e0be81790132 0x39c07281090905) (w 0x5ec0bc809901fe 0x86e10d81d28693 0x74a1adc36f044d 0x5a40b1436783b2))) (q (q (w 0xd0413381d286d7 0x32c001804d006a 0xf4000436f8192 0x84c171403b8076) (w 0x76c0ee8310807b 0x51409f800683b7 0x32404484508623 0x14406543bf818e)) (q (w 0x2d41e240898112 0xf6e1df80890783 0xf6c1f1c0b308c5 0x36c06c81348873) (w 0xeaa06dc00b000e 0xefe1d583bf08c6 0x63402f83db0755 0x6341d583bf0166)))))) (q (q (q (q (q (w 0x36e00680da80bf 0xed4003800b0651 0xf220c6c3b5001a 0x1034003800b001a) (w 0x10fe02f83ac877f 0xda2221c0510791 0xba417681f583ea 0x116602f83ee88ab)) (q (w 0x50c09a812308e1 0xd9418182b90826 0xbd414b82f106c6 0x103c206818102be) (w 0x10540c88187077e 0x5fc02f84590326 0x116421f808b07b2 0x12c221415f80be))) (q (q (w 0x31c0658077030f 0xf2407b83d880ef 0x22c08280cd016a 0x3fc1f18186820b) (w 0x10fc22c81050026 0x3fe0af810b00be 0x17c22c80f907b1 0xb740e740ff81fe)) (q (w 0x5fc03a848a820b 0xfbc1ec818702bf 0x3fe02f843f01fe 0x3fc0c8c08b07dd) (w 0x32a07fc43f00be 0x10fc02f80ff0322 0x646059818681ff 0x17e02f80ff0821)))) (q (q (q (w 0x3fe087810b0269 0x103c082c1050581 0xbc607b83168327 0xc0e04e80b308c9) (w 0x3461d180d10729 0xea181c0b50605 0x46c143401f803e 0x59c0ce80e5021e)) (q (w 0x58a01dc0f902fe 0xc0c063428780f2 0x59c0bf4303813a 0x17c1ec819d01ee) (w 0xf64028813886c7 0xf8e0c5810f0216 0xf8c1b180050635 0x124a21fc09d0606))) (q (q (w 0x27421f801304ea 0xbc41ec40138606 0xc0c0028013031e 0x1442274013813a) (w 0xbc606f82b084eb 0x254181c09b0781 0xf0600980cb0192 0xf0402882f908a1)) (q (w 0x4021e0c01307ae 0x4dc09a80510216 0x9d413780c88203 0x7542238247012a) (w 0x11c025800e887f 0x9e4190444380a2 0x2fc0fc803e889f 0xb3c1dc403f8176))))) (q (q (q (q (w 0x93c13c835a8177 0x7e617a82950526 0x8861108225037d 0xc3418781e10219) (w 0x4e4018811a844b 0x42c07280ff06b7 0x87c14740e5821e 0x4540f082c281ff)) (q (w 0x9e425d43098612 0x6cc15f847688a3 0x17c052445985d2 0x100c12a8396814b) (w 0xa541fd816e88c7 0x15c023822882df 0x484080835d057e 0x654060813f0362))) (q (q (w 0x8ec1af830b061e 0xa54148816f037e 0x302080c3fb03e6 0x6cc0b98113024a) (w 0xf041878313035e 0x4041fb825307ea 0xf5c1f783ab049e 0xc2e21f83aa82df)) (q (w 0x324093809500c1 0x72c02b848d097a 0xc2c0df82290466 0xa440d9814d0296) (w 0xfdc1e081f3052a 0x100c231825707ea 0xf5c1cb83ab02de 0x18612783ef07f6)))) (q (q (q (w 0x32c0be81310365 0x4ca009c09d0026 0x1172099c1b302ea 0x3220b7c013083a) (w 0x72e127829104e6 0xc2e1c98255074d 0x3e4075812d08e1 0x1d4055817f08f6)) (q (w 0x63c18580930916 0x11c114814d0366 0x72c028804b00ae 0x72e12781f3052a) (w 0x32c04980990615 0x63c114805706de 0x6c40d7814d0296 0x184009816f0396))) (q (q (w 0x93c14881f3052a 0x634077823c82df 0x53409280f1069a 0xed40d781b3027a) (w 0x4ce08c81328397 0x9240ba81210269 0x6140c6813f0362 0xec412381c10396)) (q (w 0x8cc26083bd04aa 0xed41c881bf0476 0xa440f9806102de 0x5be1278295041a) (w 0x9541d8826d048d 0x6cc0c781cb877a 0xc4c0e54229849e 0x8a409f818d030a)))))))) (q (q (q (q (q (q (q (w 0x3220e5c24f0722 0x5a40bc82730262 0xc2a114c185035e 0xc4400583cd001a) (w 0x6bc0d981250452 0x3dc00d42338376 0x4ca00dc0510132 0x12c00580cb027e)) (q (w 0x4cc185844a8267 0x8cc0c2801b08d2 0x77c0e58013043a 0x5bc0dd81dd03aa) (w 0x18412782950522 0x3406c83468037 0x494188818d0016 0xc3c0d781b302e6))) (q (q (w 0xe720b7c18f0546 0x108a0ddc25104aa 0x6ee0dd839f04a6 0x72e1de8013083d) (w 0x75620d82570735 0x4c1d982570721 0x5bc0dd81cb03aa 0x4e030824f0036)) (q (w 0x51400dc18b0365 0x1262009c0610026 0x57a0b7c3c9030e 0x2640b7415f8126) (w 0x5be0af81870196 0x5d40658191018d 0x77423e416f82de 0x64614a81f30522)))) (q (q (q (w 0x1de04e80770491 0x102418781910625 0x101c12a8253082a 0x10341cc816f00ee) (w 0x1841278013075a 0x1de0b582868027 0xa3c07f81dd0219 0x77417b829881ff)) (q (w 0x2cc05a80d882df 0x5ea0ddc0cd0323 0xaa20e5c24900ee 0xd540eac43108de) (w 0x10dc04b83288467 0x27c18d423b8492 0x8ec117832901ee 0xa040f58276813f))) (q (q (w 0xcc13381d083d7 0xa3c13b82030072 0x7ac0ec81bf04fe 0x3fa019c21d048e) (w 0x1dc0bc80f904da 0xed404f8033045a 0xce10e84c1031e 0x4d203bc12d01b5)) (q (w 0x1c40b140318062 0x111a038c17d02f2 0xfb412a83df013a 0xa540df81dd043a) (w 0xf9412781bd03e6 0x130404e81ca813f 0x94c1f683df097e 0xe5404f83e104ae))))) (q (q (q (q (w 0x18400983d90752 0x44405e4013849e 0x6bc0d9812502e2 0xf5c04580a5014e) (w 0x18602f824f07b2 0x32c036804b01b1 0x5f40bd80f7014a 0x17c12783ef0116)) (q (w 0x12418a802080db 0x5c40b980a50152 0x17c12783f70182 0x2dc0dc80808093) (w 0x31c0b8802100d6 0x12404580a5014e 0x51409f814b0112 0x18403681af0366))) (q (q (w 0x126009805f049e 0x5140a581df0041 0x61a030c1b30172 0x32c05280c700d6) (w 0xa42035c3ef0116 0x224035829500c2 0x77c14a406180be 0x7cc11c81bf00d7)) (q (w 0xf641f283d7037a 0x4c127804900c2 0x23c03580208093 0x6340b880a50152) (w 0x6cc0a2813f0296 0xef2035c05f035e 0xec40f28251043a 0x2a404780910042)))) (q (q (q (w 0x52c0c68171014a 0x6bc0d98145027e 0x93c03583b300be 0xea41d683ab0026) (w 0x68c0c640138092 0xc409c4049834a 0xd9c0b782088063 0x91c0ec831280d7)) (q (w 0x20607a80da80db 0x27e10f822102b5 0x432016c02d03e1 0x9d41d540a5853e) (w 0x1b612f806c814f 0x127a054c2a30449 0xa6c0da40b78006 0x3ae07582d48173))) (q (q (w 0x119a035c48700d5 0xcd419d82430106 0x36a07ac3ab0402 0x17c23b816d01ca) (w 0xfbc0a681b30362 0x3fe17e83fb07ae 0xe9423c827d0171 0x4c41e982e28173)) (q (w 0x37c25c410d827a 0x6cc08082630612 0x15c1aa82db021a 0x70c1fe81c1047e) (w 0xfbc02080a701ea 0xeac1eb844d0026 0x100415f823082df 0x7040e183fd02de)))))) (q (q (q (q (q (w 0x1134020801301ea 0x5be1d583d7014e 0x5bc1fa825d0201 0x5be1f783ab07ae) (w 0x17c23b816d0101 0xadc0d981b10566 0x3fc20082d3021a 0x3d40e081c307fa)) (q (w 0x5bc20182f907ea 0xfbc1aa83fb0026 0xeac053844d0082 0x514046408187ae) (w 0xe9402f81b3035e 0xa3406a80d3072e 0xe1c02883ef0026 0x2361d583d7008e))) (q (q (w 0xcfc046808107ed 0x67c0d180b88103 0x2e60b283c307e2 0x4e402f80150141) (w 0x3d60d983c10366 0x32c064806f029a 0x32403780f481ff 0x3d61d583ef0196)) (q (w 0x100c15d82bd0171 0xadc0d78173061a 0x3ec00b82b28173 0xae41fe83c10142) (w 0x2e402f81950806 0xb8c17080c1056e 0x3d409e813f028a 0x32403780ff0802)))) (q (q (q (w 0xdcc1aa83d70196 0x20604083ef0756 0x2e61eb84390755 0x3f407dc2cf07fd) (w 0x4c09e839701aa 0x534200814b070e 0x3fe05c83ef07ae 0x5be0608121026d)) (q (w 0x5b40b7810b0271 0xfbc07f81b30362 0x3941eb40ff87ae 0x100407d828a8217) (w 0x8d409683a508b2 0x70c1fe810b0182 0x5b41cb83f501aa 0x6cc0d8805f0782))) (q (q (w 0x11c1c3820107de 0x204199804107ae 0xfdc07f83ab089a 0x9408e800081f7) (w 0x17402d801d020e 0xb84171816501aa 0x2e420080c1072e 0x4f40a6813f028a)) (q (w 0xd14192832301f6 0x7fc03383870696 0x11340538047011a 0xfbc1fb80ff0082) (w 0xf0c1f883d70756 0x6040833307f2 0x68c03d80ab007d 0x7c02d401d8012))))) (q (q (q (q (w 0x4341b0832500ba 0xfd40e181c507fa 0xf0c1f883ab012a 0x534200813d07f2) (w 0x4fc0a280c102ca 0x52c1c380cf00ce 0x8040e083d707de 0x12a423380810666)) (q (w 0x514060801d074a 0xfbc0a583ab027e 0xeac254804107ae 0x7e0d08320803b) (w 0x8fc05083410609 0x29c1d580cb004b 0xfe1eb8397003a 0x32c01f830307e9))) (q (q (w 0x7405383ab0192 0xf5a00ec3d7072e 0xeac06584a9004a 0xd40e48126804b) (w 0xfd404d83c5009a 0x32c06484a9004a 0xf5c00e83f3089a 0x2141ed401d8756)) (q (w 0x99401081710146 0x17c0308089035e 0x4fc0a280c1003a 0x41eb83ef0296) (w 0x934080401d8756 0x9dc07282810336 0x5b41fd806f00e6 0x79c053805f0362)))) (q (q (q (w 0x204199804103fe 0x6cc00080f5089a 0xf5c1d583ef003a 0x7407a80a708ce) (w 0x802000c3ab07ae 0xb1a00ec043038a 0x81c09c813b0072 0x53411b4021841a)) (q (w 0xfcc09c80258296 0x41eb83ef0042 0x401280f48043 0x32201fc3ef07ae) (w 0x82400c80cb04d6 0xeac010803f07e6 0x1da00cc001041a 0x127417582ed022a))) (q (q (w 0x84c20081b30362 0x11340238025070e 0xfec000820d0032 0x61f783ab07ae) (w 0xa7c09680db0179 0x62c00cc2ed05d6 0x40d981b1093a 0x48c08d4021841a)) (q (w 0x125409b8039004b 0xc4012403f80ae 0x7541b24025826a 0x62c0c280da8087) (w 0x16e12684c0809b 0x19202ec1b706d1 0x4dc091811b0056 0xd4064402b808e))))))) (q (q (q (q (q (q (w 0x196025813700c3 0x584162818902f5 0x19e1b483bf036e 0x1034162824d0529) (w 0x41ec80f301f2 0x1bc0f0829480df 0xf24049806705ae 0xe24108840900ca)) (q (w 0x3e407980f70056 0xbac01f8025080a 0xeb4106800105da 0x12c2010c02107b2) (w 0x6ec09c402b8126 0xeb4049800507b2 0x94174403f8002 0xab415380ef056e))) (q (q (w 0xcd41a78411052e 0x70c01080410402 0xeb401f8057080a 0xb72032c40f07b2) (w 0x3e416081cf01be 0x8fc01f805700ca 0x41d6800507b2 0x33402b848e807f)) (q (w 0xd1c03c807501f2 0xfc20383c102f6 0x400280090126 0xeb201fc3d9075a) (w 0xadc22a4065819a 0x90c19e83510556 0x4c0e180650106 0x46407c840f01de)))) (q (q (q (w 0xf2401a8445080e 0x409b813901ee 0xeb41ec803f030e 0x125410d849a80cf) (w 0x1bc033840480df 0xf2401a8039088a 0x4e409b80f901ee 0xeb41ec803f030e)) (q (w 0x1e4247403f8002 0x19e1e0817b08ca 0x6040c7830707d9 0x1de166828a80e7) (w 0x1e60c581850179 0x10d418382b705d1 0x69403c407b8686 0x1ea040c1b30362))) (q (q (w 0x3441f6828d00ee 0x4c0c0805f031e 0xe8c01f80210002 0x1de17a82608043) (w 0xba2010c0210365 0xfa03dc29f0542 0x63c0d94085893a 0x96407c82c50113)) (q (w 0x484096813505d2 0x1ec04280db0002 0x6c01f81b1007e 0x8200dc03f0002) (w 0x6c000803f0102 0x129c11181cc8043 0xf040c5818f0032 0x6cc0d8849d00be))))) (q (q (q (q (w 0x6600d803f0002 0x6c00c802107c1 0x6e09081b08033 0x11c2010c0f9026a) (w 0x62c1da804d0892 0x401f80190752 0xea41da804d0042 0x86000803f0032)) (q (w 0x4b4090832b01d5 0x3e4079847080f7 0x441b581768103 0xd6c09a4011800a) (w 0x20603d83b50102 0xea401081ad004a 0x96000803f0032 0x3e4176805d0589))) (q (q (w 0x1ec01280f30102 0x6400083a9035a 0x2040fa803f0042 0x401081ad00f6) (w 0x22400c83a9007e 0x29200cc03f0002 0xc340ed817901f2 0xab2010c17302d2)) (q (w 0x80419a834f05f6 0xf0420784070386 0x5fc0bd80ef01f2 0x40c380930082) (w 0x101402383890426 0x961ec83ad00ae 0x9403a848b0001 0xf640c380190826)))) (q (q (q (w 0x6ec1d64025875a 0xfe1ec800101ee 0x90c19e84410821 0x4c0e1803f0106) (w 0x4e407c840f01de 0x1761ec8001004a 0x274222803500cd 0xeb40fd805d080e)) (q (w 0x4e407b80f9026e 0x1761ec8001004a 0x2741e48039064d 0x174202803f0126) (w 0x3dc07c8137075a 0xf6400080250272 0xfe0008089004b 0x2641a383e306c5))) (q (q (w 0x2d405983c901ee 0x3341ec83ad0002 0xac416e82c280bb 0xcc203ac0df00cf) (w 0x62c026818d00a2 0x6c012404d830a 0x57c026401b826a 0x62c0c2801b031a)) (q (w 0xc409c80250002 0x1c40b481aa8037 0x94000801b02f2 0xc1c07780428037) (w 0xedc00c83bb0572 0x4c000801b01f2 0x94259803f077a 0x10e015800c8063)))))) (q (q (q (q (q (w 0x13604982ff0915 0x36203dc1b30049 0x119c06380cb005e 0x6c03d817501ee) (w 0x74a00dc0310002 0xd4105842f088a 0x68403b402f8072 0xc7421d40318026)) (q (w 0x64022802480ef 0x113c25540198036 0xf040cf84a7039a 0x640d981b100be) (w 0xfb41d480250026 0x94259803f0036 0x6e02283d88033 0x1c2012c28505b6))) (q (q (w 0x89a01fc0e70212 0x4f4248835706ea 0x8340fc40458032 0xfb40c083e9008a) (w 0x129c0e684ab04f2 0x40c7805f0782 0x4940d783a907b2 0x941f083d90032)) (q (w 0xabc0eb812a808b 0x83414a829301be 0x12241bd832305c2 0x6409e83e9059e) (w 0x1e40d7819f07ca 0x27a038c00107b2 0x1c413c8293007e 0xf840de804500f2)))) (q (q (q (w 0xf941ec8019004a 0x4a201fc2b70002 0xe0c04584a7043e 0x5cc0b4830d02f6) (w 0xf941d481bd035e 0x2f40008079056e 0xfc1f5815302ae 0xfb2022c01907b2)) (q (w 0x68c18683a30062 0xe1415b81af02e6 0x2f4000807902b2 0xfc1f5815302ae) (w 0x1141f0801907b2 0x78401480b6807f 0x6ba022c071094a 0x1ee1ec801908ae))) (q (q (w 0xf64000801300e5 0x9601283ea80e7 0xc41f682bf0619 0x4c0d0826105e6) (w 0xf840128159070a 0xc600c83d90746 0xa54045838303ed 0x5a40bd809f0526)) (q (w 0x6f400c8001035e 0x1ec07380e907ca 0x2061d483d90062 0x2041f5804502b5) (w 0x27c14a829304f2 0x5a40bd83d50116 0x3a401881bd035e 0xea400c807b01ce))))) (q (q (q (q (w 0xc600083e507b2 0x73414a82050525 0xb8c1ee84a7041a 0x94191803d07c2) (w 0x54c1b6838507d6 0x1e41e0807302a2 0x4f4018805f031e 0x41ec83a90032)) (q (w 0x2b41ea4025807e 0x1c40be807f04f2 0x44408981090472 0x1340d78125017a) (w 0x940008019042a 0x6f41d483eb07b2 0xa0c25540318036 0x63c1e084a7039a))) (q (q (w 0x400d803100be 0xc61ec83a9004a 0x55c03c82150179 0x4012803102a6) (w 0xd22012c3d90032 0x94018c1af02d2 0x1e40ab80bd042a 0xf64000801902a6)) (q (w 0x5840bb403d8752 0x61410a8030807f 0x6e01e801a8063 0x42414180ad068d) (w 0x13405e81a700fe 0x6bc09281990062 0x4401380588063 0x8e4245806900a6)))) (q (q (q (w 0x42414180af06f2 0x2f40d381550222 0xf3c23c4011824a 0x27c149827905ea) (w 0xc41f6801101ce 0xf940d7819f024a 0xe8a008c3eb07ce 0x12ac13c8283003e)) (q (w 0xf0425383ed039a 0x440c0805f031e 0x4c01e801b037a 0xf641d480190002) (w 0x3dc06c4011804a 0x7e0f6801b868e 0xeb420280010056 0x440a38141077e))) (q (q (w 0x5d409d40258032 0x128c01c8377004f 0x2641b14031892a 0x9ea01ec3ad0002) (w 0xec077840f0572 0xf41e4809302fe 0xeb400880010026 0xc420a805f0302)) (q (w 0x11c000818902ce 0x640a38141077e 0xeb400881a90382 0x24c04c83188077) (w 0x125401d8024808b 0x441d68389080a 0x4021801e804b 0xe2c1c78145027e))))))))) (q (q (q (q (q (q (q (w 0x4400c814b0702 0xee02280ca803f 0x15c24a801f0062 0x940a583810716) (w 0x640008217041e 0x3a00fc20d0022 0x3e06584a90132 0x3c221813102bd)) (q (w 0x4c40af83ca801f 0x6a012c05100ae 0x9401d40318086 0x64000800f0426) (w 0x2641e4400f8022 0x52c02380cb0126 0x4400c8001001e 0x8c0f18294801f))) (q (q (w 0x84c1c4814700c6 0xa40458495080a 0x83406480cb006e 0x4204804b0006) (w 0x8e008801f0032 0x4cc20c8213071d 0x32401b84950452 0x12c10680010526)) (q (w 0x3c01181450296 0x10ca012c0190022 0x3bc0eb846b043a 0x106c076806b0842) (w 0x1114133813b0106 0x128c0e0803906ee 0x84c20b81a9092a 0x8c0a58025071a)))) (q (q (q (w 0x4c00780030096 0x83400880190002 0x6140bb400f803e 0x7b40f783288047) (w 0x13c1944025840e 0x96012802980aa 0xc7415c842d0875 0x6409e8013077a)) (q (w 0x114421e82de806f 0xecc1dc82cf027a 0xee0078019003e 0x5e400a813107a1) (w 0x8740b5826302f6 0x16a00ac185061a 0xa6401d81b705e6 0xa9401b8015056e))) (q (q (w 0xed410682db0002 0xb3c0a2813f031a 0xebc00f83b30772 0xeb40a583810426) (w 0x5600780110032 0x5f4076801701b9 0x3e425782dd056a 0xb6c06f8015076e)) (q (w 0x6340c283b5041a 0xebc0008145027e 0xeb40a583810426 0x5600780110032) (w 0xed400bc0f1035d 0x51409f818d030a 0xee02a847e806f 0x96a00ac23f0029))))) (q (q (q (q (w 0x3dc194820703d2 0xed40be845f0262 0x51409f818d030a 0x10c04b80248087) (w 0x84c1d780150762 0xeb41d9814b0702 0x4106801f001e 0xd32007c0110032)) (q (w 0xa6410e80390512 0x71c0e482450652 0xb6c09e8001012e 0x641d68145001e) (w 0xa3a00ac1c10022 0xdc0e9827103ae 0x4401d80190002 0x8241038015075a))) (q (q (w 0x5e200fc0110076 0x96098802902c2 0x4fc0c68185003e 0x400c8011028a) (w 0x614012401f875a 0x440a2813f031a 0x961d680010032 0xe44024807d0185)) (q (w 0x34c06a82790742 0x541d882d908b6 0x82410381c1005a 0xec00f83b3004a) (w 0xe0400780130106 0x51409f818d0296 0x560088019075a 0x3bc0b580a90699)))) (q (q (q (w 0xb6c09e817d02f6 0x6340c2824b001e 0xeb400c8145027e 0x70400fc0010022) (w 0xa2012c0150412 0x540128131007e 0x51409f818d030a 0xeb400080190022)) (q (w 0xedc0e1801e802b 0x4fc0c681850496 0x400c8011028a 0x2c41944025875a) (w 0x1f405f8087011e 0x9e41d083910092 0xb6422d80d301aa 0x52c1c080010026))) (q (q (w 0xeb40a2813f031a 0xa604180190022 0x70c00bc017076d 0xed400780250052) (w 0x51409f818d030a 0xeb400080190022 0x35405d80fc804b 0x4f400980910722)) (q (w 0x64008814b0702 0xef2014c001075a 0xb615b82b9061a 0x3bc016823305c5) (w 0x5ec0be83b702d6 0x614007813d0496 0x440a2813f031a 0xde00083ad0032)))))) (q (q (q (q (q (w 0xda01dc0f905e1 0x9601283b10052 0xa6000803b0021 0xedc0168173035d) (w 0x4fc0c681850052 0x400c8011028a 0x7a014c2b7075a 0x1dc1de401f88a6)) (q (w 0xb8c1ac84350026 0x3c00c813d0052 0x1b41378032805b 0x12dc12e821d0532) (w 0x70c00f4033830a 0xa9401680330762 0x63416d80010026 0x441d68145027e))) (q (q (w 0x541d780250766 0xa417183550672 0x5c0078019027a 0x4fc0c68185076a) (w 0x400c8011028a 0x3e403a4015875a 0x440a282db0002 0xc0200bc3ad0032)) (q (w 0xb8c1ac8435063a 0x4c00b83b70572 0xef400c800f027a 0x5c01081ae802f) (w 0x4fc0c6818505b6 0x400c8011028a 0xd6200ac015075a 0x3418c4017832e)))) (q (q (q (w 0x4fc0a283110016 0x4f4009837c803f 0xb8a010c00f0032 0x6409e8013002e) (w 0x341974017801e 0x51409f83110016 0x4f40098474804b 0x92014c00f0032)) (q (w 0x96212840f030a 0xe9a016c1850019 0x10a4003800b001a 0x43c09f8185031e) (w 0x3dc04c8316800f 0x5400880010792 0x401380cc8067 0xcc05a80150022))) (q (q (w 0x4400a8187023e 0x43c0008189077e 0xd5424840278032 0x4f40e182010666) (w 0x1014020800f0032 0x104400a801100ae 0x15c20380df0326 0x240c180150022)) (q (w 0xf0401380050022 0x4c424b4009802a 0x105401380930012 0x4400c8001000e) (w 0x24c17f4007802a 0x6c02283770013 0x101402b849900ae 0x4bc03082c6804f))))) (q (q (q (q (w 0xce00c8011002a 0xb840fe82c90559 0xcf4191833706a2 0x33407780830486) (w 0x4c02580b50276 0x3c0088019027a 0x33201bc1c3002a 0x36409881910126)) (q (w 0x1400d403b868e 0xdc20740058076 0x101c013803304ce 0x1402580b5088a) (w 0x5400880010032 0x1262002c0070822 0x9e00a80110096 0xc2019c4290061))) (q (q (w 0x401380330546 0x51409f8007002a 0x1600c8011000a 0x4402580b50199) (w 0xa7425a4007802a 0x9407c817f0562 0x60401482b70572 0x51409f80050002)) (q (w 0x332013c0190022 0x5f400d81310012 0x4400a8001004e 0xac00d40098032) (w 0x1c0048027830a 0x1e00880150002 0x40be813100b9 0x1c00a80110032)))) (q (q (q (w 0x103a004c00505fa 0x59c15c817f01f2 0x17c087819d0052 0x400380090302) (w 0x1417e80110032 0x57401a84a4800f 0x6740ba80e90276 0xbf416d8019021e)) (q (w 0x440c3808b000a 0x1c04980990792 0x58a004c0150002 0x5e416d807501ce) (w 0x24c00282fd0012 0x260008015000e 0xb8c0e1837f06a9 0x103c01782b9080a))) (q (q (w 0x4f4009813b0012 0x14041800f0032 0x2641e48011030e 0x1c04e84070126) (w 0xaa2004c0150002 0x10c4120802985de 0xae417183550672 0x3bc07c840f0042)) (q (w 0x4f400984070012 0x1400780110032 0x4003809d0106 0x3bc0144009802a) (w 0xd5419c82410862 0x5c00980070106 0x12641974021800a 0x26404980210053))))))) (q (q (q (q (q (w 0x6407c8131002a 0x8600380010022 0x1401082b90051 0x4c400a80990126) (w 0x1c008801901f2 0x124421540218002 0x4f401082e30572 0x6407c8005001e)) (q (w 0x112a007c0010022 0x24c098800f0932 0x4003809d0132 0x3e00c8011002a) (w 0x5e00282f5002d 0x4fc21284a10015 0x940bc8009028a 0x264197800f0032))) (q (q (w 0x5400880070126 0x1400b82b90002 0x240a2800f00ea 0x6416d800505fa) (w 0x8ac13440058022 0x41426084950432 0x5ac06f82dd00ce 0x92c0bc84450116)) (q (w 0x4ec0c28039006a 0x3e4001804b0016 0x6c0c28310800f 0x260a6842706e2) (w 0x1c004802d068d 0x53409f8145084e 0x38a003c0f90296 0x6240bf803d0126)))) (q (q (q (w 0xefc000834702ce 0x1420981490286 0x1252004c0190022 0x37c158810505ca) (w 0x4ec01c8035088a 0x104c00480030096 0x6400080f9000e 0x382003c0050022)) (q (w 0x7406b832d05a2 0xb2c16682e7041a 0x40c15b813b022e 0xd4c15682a701de) (w 0x90c19e833706a2 0xe2420583c70026 0x50c1df8165029e 0x4400284130292))) (q (q (w 0x111420381c30032 0x1c20782970002 0x2404180648013 0x1bc20280098822) (w 0x1c00284130022 0xc7a003c001088a 0x1c06680450012 0xc62003c0110002)) (q (w 0x2d400380110166 0x5840bf4007800e 0x1c0c381310126 0x5240a183bf0002) (w 0x6400880050826 0xc02881ee800f 0xe0088001000e 0x8a003c4610021))))) (q (q (w 0x24c004c00d02c2 0x324028813106e2 0x51409f8001000e 0x44001814d084e) (w 0xdc2003c0050032 0x14409880c50012 0x5342138145027e 0x24013801e8013)) (q (w 0xc0a684270002 0x1c00280190022 0xeb2000c007016a 0x440028001090a) (w 0x32 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok390224 : (runProg 5 (evenMask 217) (s390224,get4 s390224 0) p390224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h29 h31 h55 h57 h59 h61 h62 h80 h95 h97 h109 h111 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have good : Claims4 f s390224 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1983 u47 47) u55 55),(R Z4046 u27 27),(R (R u1 Z18 1) u2 2)⟩,⟨(R Z510 u66 66),(R u109 Z2357 109),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z967,(R (R Z3092 u59 59) u64 64),Z967,Z967⟩,⟨Z1394,(R Z3897 u15 15),Z1394,Z1394⟩⟩,⟨⟨(R Z190 u66 66),Z2052,Z4135,(R Z190 u66 66)⟩,⟨Z562,(R u98 (R u82 Z2586 82) 98),Z562,Z562⟩,⟨(R u82 Z1107 82),Z3333,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z3940 u15 15),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩⟩,⟨⟨Z300,(R (R Z2193 u47 47) u59 59),Z300,Z300⟩,⟨(R Z721 u80 80),Z2679,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1211,Z3759,Z1211,Z1211⟩,⟨Z1746,(R Z3982 u23 23),Z1746,Z1746⟩⟩,⟨⟨Z385,Z2261,Z385,Z385⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2883 u55 55) u64 64),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1264,Z3832,Z1264,Z1264⟩,⟨(R u98 Z1839 98),(R Z4025 u23 23),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2009 u111 111) u119 119),(R Z4070 u32 32),(R u65 Z28 65)⟩,⟨Z543,(R (R Z2458 u47 47) u64 64),Z543,Z543⟩,⟨(R u82 Z997 82),Z3117,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1424,(R Z3903 u32 32),Z1424,Z1424⟩⟩,⟨⟨(R u65 Z225 65),Z2060,Z4150,(R u65 Z225 65)⟩,⟨(R Z617 u80 80),(R (R Z2616 u55 55) u59 59),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u82 Z1115 82),Z3489,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1643,(R (R Z3963 u15 15) u23 23),Z1643,Z1643⟩⟩,⟨⟨Z335,(R (R Z2219 u111 111) u123 123),Z335,Z335⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2706,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1215,Z3763,Z1215,Z1215⟩,⟨Z1789,(R Z3988 u32 32),Z1789,Z1789⟩⟩,⟨⟨(R u65 Z434 65),Z2271,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u82 Z910 82),(R (R Z2907 u119 119) u128 128),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1319 82),Z3860,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1882,(R (R Z4029 u23 23) u117 117),Z1882,Z1882⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2020,(R (R Z4074 u32 32) u117 117),(R u65 Z125 65)⟩,⟨Z548,(R (R (R Z2484 u80 80) u111 111) u128 128),Z548,Z548⟩,⟨(R u82 Z1008 82),(R Z3121 u123 123),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1428,(R Z3919 u15 15),Z1428,Z1428⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z2145 98),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u109 Z653 109),(R (R Z2642 u119 119) u123 123),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1161,Z3641,Z1161,Z1161⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z3970 u15 15),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z343,Z2229,Z343,Z343⟩,⟨Z790,(R u62 Z2762 62),Z790,Z790⟩,⟨Z1222,Z3789,Z1222,Z1222⟩,⟨(R Z1795 u97 97),Z4006,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨(R u65 Z446 65),(R u125 (R u109 Z2310 109) 125),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z938 u23 23) u27 27),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u82 Z1331 82),Z3868,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1938 98),(R Z4036 u27 27),(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2039,Z4107,(R u65 Z130 65)⟩,⟨Z555,(R (R (R Z2539 u97 97) u117 117) u121 121),Z555,Z555⟩,⟨Z1052,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z1052,Z1052⟩,⟨Z1439,(R Z3925 u32 32),Z1439,Z1439⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z2158 98),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z716,Z2652,Z716,Z716⟩,⟨(R (R Z1180 u95 95) u119 119),Z3716,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1736 98),(R (R Z3976 u15 15) u117 117),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z349,Z2250,Z349,Z349⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2804 u117 117) u126 126),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1228,Z3828,Z1228,Z1228⟩,⟨(R u98 Z1828 98),(R (R Z4019 u23 23) u32 32),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2329,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z961,(R u62 Z2978 62),Z961,Z961⟩,⟨(R (R Z1389 u95 95) u123 123),Z3876,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1949 98),(R Z4042 u27 27),(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1985,(R Z4048 u27 27),(R u65 Z24 65)⟩,⟨Z512,(R u109 Z2359 109),Z512,Z512⟩,⟨(R u18 Z974 18),(R (R Z3093 u59 59) u64 64),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1414,Z3899,Z1414,Z1414⟩⟩,⟨⟨(R Z191 u66 66),Z2054,Z4139,(R Z191 u66 66)⟩,⟨(R Z612 u80 80),(R u98 (R u82 Z2587 82) 98),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u82 Z1109 82),Z3335,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1538,(R Z3943 u23 23),Z1538,Z1538⟩⟩,⟨⟨Z307,(R (R Z2195 u47 47) u59 59),Z307,Z307⟩,⟨(R Z723 u80 80),Z2696,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1212,Z3760,Z1212,Z1212⟩,⟨Z1763,(R Z3983 u27 27),Z1763,Z1763⟩⟩,⟨⟨(R Z401 u80 80),Z2266,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u82 Z903 82),(R (R Z2884 u55 55) u64 64),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R (R Z1286 u93 93) u121 121),Z3833,(R (R Z1286 u93 93) u121 121),(R (R Z1286 u93 93) u121 121)⟩,⟨(R u98 Z1840 98),(R Z4026 u23 23),(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z2010 u111 111) u119 119),(R Z4071 u32 32),(R u65 Z29 65)⟩,⟨Z544,(R (R Z2459 u47 47) u64 64),Z544,Z544⟩,⟨(R u82 Z998 82),(R (R Z3118 u123 123) u128 128),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1425,Z3906,Z1425,Z1425⟩⟩,⟨⟨(R u65 Z226 65),Z2063,(R Z4153 u117 117),(R u65 Z226 65)⟩,⟨Z645,(R (R Z2619 u55 55) u59 59),Z645,Z645⟩,⟨(R u82 Z1119 82),Z3496,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z1653 u80 80) u95 95),(R (R Z3964 u15 15) u27 27),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩⟩,⟨⟨Z340,(R (R Z2221 u111 111) u123 123),Z340,Z340⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R Z2722 u55 55) u61 61),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1216,Z3764,Z1216,Z1216⟩,⟨Z1790,Z3994,Z1790,Z1790⟩⟩,⟨⟨(R u65 Z437 65),Z2273,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u82 Z912 82),(R (R Z2909 u119 119) u128 128),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u82 Z1323 82),Z3861,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u109 Z1887 109),(R Z4030 u23 23),(R u109 Z1887 109),(R u109 Z1887 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2021,(R Z4075 u32 32),(R u65 Z126 65)⟩,⟨Z550,(R (R (R Z2485 u80 80) u111 111) u128 128),Z550,Z550⟩,⟨(R u82 Z1009 82),(R (R Z3122 u123 123) u128 128),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1430,Z3921,Z1430,Z1430⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z2148 98),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u109 Z657 109),(R (R Z2645 u119 119) u123 123),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1176 u95 95),Z3680,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z3972 u15 15),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z344,Z2230,Z344,Z344⟩,⟨Z792,(R u62 Z2767 62),Z792,Z792⟩,⟨Z1223,Z3806,Z1223,Z1223⟩,⟨(R Z1796 u97 97),Z4010,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨(R u65 Z447 65),(R u125 (R u109 Z2312 109) 125),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z948,Z2965,Z948,Z948⟩,⟨(R u82 Z1332 82),Z3873,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1942 98),(R Z4038 u27 27),(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨Z139,Z2043,Z4115,Z139⟩,⟨Z556,(R u34 (R u18 Z2560 18) 34),Z556,Z556⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1444,Z3929,Z1444,Z1444⟩⟩,⟨⟨Z249,(R u98 Z2160 98),Z249,Z249⟩,⟨(R Z718 u80 80),Z2664,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3719,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1737 98),(R Z3977 u15 15),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z377,Z2254,Z377,Z377⟩,⟨(R u82 (R u65 Z862 65) 82),Z2859,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1231,Z3829,Z1231,Z1231⟩,⟨(R u98 Z1836 98),(R Z4020 u23 23),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z491,(R u62 Z2345 62),Z491,Z491⟩,⟨Z962,(R (R Z3016 u121 121) u126 126),Z962,Z962⟩,⟨(R (R Z1390 u95 95) u123 123),Z3877,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1958,(R Z4043 u27 27),Z1958,Z1958⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2005 u111 111) u119 119),(R Z4067 u32 32),(R u65 Z25 65)⟩,⟨Z539,Z2435,Z539,Z539⟩,⟨(R u18 Z981 18),(R (R Z3094 u59 59) u64 64),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1421,(R Z3900 u23 23),Z1421,Z1421⟩⟩,⟨⟨(R u1 Z201 1),Z2055,Z4142,(R u1 Z201 1)⟩,⟨(R Z614 u80 80),Z2594,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u82 Z1113 82),Z3399,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1540,(R Z3944 u27 27),Z1540,Z1540⟩⟩,⟨⟨Z328,Z2205,Z328,Z328⟩,⟨Z761,Z2697,Z761,Z761⟩,⟨Z1213,Z3761,Z1213,Z1213⟩,⟨Z1764,(R Z3984 u27 27),Z1764,Z1764⟩⟩,⟨⟨(R Z403 u80 80),Z2267,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u82 Z906 82),Z2904,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1288,Z3858,Z1288,Z1288⟩,⟨(R u98 Z1841 98),(R Z4027 u23 23),(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2011,(R Z4072 u32 32),(R u65 Z31 65)⟩,⟨Z545,(R (R Z2460 u47 47) u64 64),Z545,Z545⟩,⟨(R u82 Z1000 82),(R (R Z3119 u123 123) u128 128),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1426,Z3909,Z1426,Z1426⟩⟩,⟨⟨(R u65 Z227 65),(R u109 Z2091 109),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z646,(R (R Z2620 u55 55) u59 59),Z646,Z646⟩,⟨(R u82 Z1120 82),Z3500,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z3966 u15 15) u32 32),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z341,(R (R Z2222 u111 111) u123 123),Z341,Z341⟩,⟨(R (R Z776 u95 95) u111 111),Z2753,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1217,Z3784,Z1217,Z1217⟩,⟨Z1791,Z3996,Z1791,Z1791⟩⟩,⟨⟨(R u65 Z440 65),(R u125 (R u109 Z2308 109) 125),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2910 u119 119) u128 128),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1325 82),Z3862,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u109 Z1893 109),(R Z4032 u23 23),(R u109 Z1893 109),(R u109 Z1893 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2028,(R Z4077 u32 32),(R u65 Z128 65)⟩,⟨Z551,(R (R (R Z2486 u80 80) u111 111) u128 128),Z551,Z551⟩,⟨(R u82 Z1011 82),(R Z3123 u128 128),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1433,(R Z3922 u23 23),Z1433,Z1433⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z2152 98),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u109 Z659 109),(R (R Z2646 u119 119) u123 123),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3683,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z3974 u15 15),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z345,Z2233,Z345,Z345⟩,⟨Z795,(R u62 Z2768 62),Z795,Z795⟩,⟨Z1225,Z3826,Z1225,Z1225⟩,⟨(R u98 Z1826 98),Z4014,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u65 Z449 65),(R u125 (R u109 Z2321 109) 125),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z950,(R u62 (R u57 Z2966 57) 62),Z950,Z950⟩,⟨Z1375,Z3874,Z1375,Z1375⟩,⟨(R u98 Z1943 98),(R Z4039 u27 27),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨Z146,Z2045,Z4117,Z146⟩,⟨Z557,(R u98 (R u82 Z2577 82) 98),Z557,Z557⟩,⟨(R u18 Z1095 18),Z3317,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1446,Z3931,Z1446,Z1446⟩⟩,⟨⟨Z261,(R u98 Z2161 98),Z261,Z261⟩,⟨(R Z719 u80 80),Z2665,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1182,Z3721,Z1182,Z1182⟩,⟨(R u98 Z1739 98),(R Z3979 u15 15),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z378,Z2255,Z378,Z378⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2880 u55 55) u64 64),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1234,Z3830,Z1234,Z1234⟩,⟨(R u98 Z1837 98),(R Z4022 u23 23),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z497,(R u62 Z2348 62),Z497,Z497⟩,⟨Z963,Z3071,Z963,Z963⟩,⟨(R (R Z1392 u95 95) u123 123),Z3878,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z1979 u47 47) u55 55),(R Z4044 u27 27),(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2008 u111 111) u119 119),(R Z4068 u32 32),(R u65 Z26 65)⟩,⟨Z541,(R (R Z2456 u47 47) u64 64),Z541,Z541⟩,⟨(R u18 Z986 18),(R (R Z3096 u59 59) u64 64),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1423,(R Z3901 u27 27),Z1423,Z1423⟩⟩,⟨⟨(R u65 Z221 65),Z2057,Z4146,(R u65 Z221 65)⟩,⟨(R Z616 u80 80),(R (R Z2615 u55 55) u59 59),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u82 Z1114 82),Z3488,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z1551 u93 93) u126 126),(R Z3962 u15 15),(R (R Z1551 u93 93) u126 126),(R (R Z1551 u93 93) u126 126)⟩⟩,⟨⟨Z334,(R (R Z2217 u111 111) u123 123),Z334,Z334⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2699,(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1214,Z3762,Z1214,Z1214⟩,⟨Z1777,(R Z3987 u32 32),Z1777,Z1777⟩⟩,⟨⟨Z406,Z2268,Z406,Z406⟩,⟨(R u82 Z907 82),(R (R Z2906 u119 119) u128 128),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1316 82),Z3859,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1852,(R Z4028 u23 23),Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2019,(R Z4073 u32 32),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z546,(R (R Z2482 u111 111) u128 128),Z546,Z546⟩,⟨(R u82 Z1007 82),(R (R Z3120 u123 123) u128 128),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1427,Z3911,Z1427,Z1427⟩⟩,⟨⟨(R u65 Z231 65),(R u109 Z2103 109),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u109 Z648 109),(R (R Z2641 u119 119) u123 123),(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1158,Z3620,Z1158,Z1158⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z3969 u15 15),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z342,Z2223,Z342,Z342⟩,⟨Z788,(R u62 Z2755 62),Z788,Z788⟩,⟨Z1218,Z3787,Z1218,Z1218⟩,⟨(R Z1794 u97 97),Z4004,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨(R u65 Z443 65),(R u109 Z2309 109),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z917,(R u57 Z2920 57),Z917,Z917⟩,⟨(R u82 Z1329 82),Z3866,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1932 98),(R (R Z4035 u27 27) u32 32),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2031,Z4105,(R u65 Z129 65)⟩,⟨Z554,(R u57 Z2499 57),Z554,Z554⟩,⟨Z1023,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z1023,Z1023⟩,⟨Z1437,(R Z3923 u27 27),Z1437,Z1437⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z2154 98),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z703,Z2647,Z703,Z703⟩,⟨(R (R Z1179 u95 95) u119 119),Z3684,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 Z1735 98),(R Z3975 u15 15),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z346,Z2242,Z346,Z346⟩,⟨(R u18 (R u1 Z833 1) 18),Z2795,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1226,Z3827,Z1226,Z1226⟩,⟨(R u98 Z1827 98),(R (R Z4017 u23 23) u27 27),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u65 Z450 65),(R (R u109 Z2324 109) u111 111),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z960,(R u62 Z2977 62),Z960,Z960⟩,⟨(R Z1388 u95 95),Z3875,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u98 Z1948 98),(R Z4041 u27 27),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨Z158,Z2051,Z4122,Z158⟩,⟨Z558,(R u98 (R u82 Z2583 82) 98),Z558,Z558⟩,⟨(R u82 Z1103 82),Z3328,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1500,Z3938,Z1500,Z1500⟩⟩,⟨⟨(R Z296 u66 66),Z2170,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z720 u80 80),Z2678,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1210,Z3758,Z1210,Z1210⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3981 u23 23),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z382,Z2257,Z382,Z382⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2881 u55 55) u64 64),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1235,Z3831,Z1235,Z1235⟩,⟨(R u98 Z1838 98),(R Z4023 u23 23),(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨(R Z509 u66 66),(R u109 Z2356 109),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z966,Z3086,Z966,Z966⟩,⟨(R (R Z1393 u95 95) u123 123),Z3881,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z1982 u47 47) u55 55),(R (R Z4045 u27 27) u117 117),(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p390224 ok390224)
