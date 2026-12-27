import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 16108003440) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 133603213598867) (lf 6241869899) (lf 3293523)) (node (lf 7674638256168252850312) (lf 1663171) (lf 13282196226605860028488) (lf 3383707)) (node (lf 7969822190145161560200) (lf 1679437) (lf 1675403390463279188) (lf 524318)) (node (lf 15637749927) (lf 8043744303020015894674) (lf 3277083) (lf 136351656640566))) (node (node (lf 2617434119) (lf 1396146124410372118) (lf 14832853149) (lf 3440993)) (node (lf 86321931657363) (lf 5302198343) (lf 130307900137643) (lf 113259361976336)) (node (lf 2080563215) (lf 44535523139599) (lf 13872528070710125068344) (lf 12482723875)) (node (lf 129205167022219) (lf 16443449557) (lf 3309867) (lf 14362001472))) (node (node (lf 92919001325703) (lf 136901614297269) (lf 6241787937) (lf 3391851)) (node (lf 47830836371463) (lf 7047028807) (lf 1974479) (lf 10201096216)) (node (lf 1335331) (lf 5436448785) (lf 16376496348) (lf 16107044899)) (node (lf 1450033) (lf 118761685926086) (lf 3473719) (lf 15704342595))) (node (node (lf 43433863667727) (lf 1532074) (lf 1908965) (lf 3473779)) (node (lf 963870385950048390) (lf 58829979623499) (lf 16175177905) (lf 1278016)) (node (lf 1876141) (lf 63228026216531) (lf 3285391) (lf 128654538260526)) (node (lf 1080961229026295952) (lf 103972048106303450790821912) (lf 3260741) (lf 119861129461846)))) (node (node (node (node (lf 1597575) (lf 16644874360) (lf 1597575) (lf 1597575)) (lf 12416622771) (lf 120960977617098) (lf 3473751)) (node (lf 188435) (lf 827477) (lf 1080992018976014504) (lf 3506559)) (node (lf 6107389971) (lf 6241787981) (lf 136905641320629) (lf 14362001438)) (node (lf 12416524425) (lf 1744981) (lf 3473695) (lf 113262180548666))) (node (node (lf 11208302727) (lf 101167352135846) (lf 6376087631) (lf 3539297)) (node (lf 954862087519248530) (lf 5302181895) (lf 62129722712141) (lf 128652524994576)) (node (lf 35736342749209) (lf 12322848423588720623630) (lf 136905641107641) (lf 1597475)) (node (lf 129754184655018) (lf 1761367) (lf 3457327) (lf 15704342592))) (node (node (lf 900812294652502150) (lf 136901614280857) (lf 12987084340327048937504) (lf 3178861)) (node (lf 84023517546404981246148614) (lf 14564270279) (lf 1695919) (lf 119856968712216)) (node (lf 811043) (lf 132505178595529) (lf 1056889) (lf 16643981347)) (node (lf 62126769446929) (lf 118211594469526) (lf 3244349) (lf 16241279043))) (node (node (lf 113809185431691) (lf 2588736) (lf 7047241767) (lf 3277173)) (node (lf 84628054252200188107210760) (lf 120410416455883) (lf 63228563054643) (lf 14362574934)) (node (lf 30239724199943) (lf 102157552558725185994768402) (lf 3449251) (lf 102266795671606)) (node (lf 63225610002451) (lf 119311441666201) (lf 3293511) (lf 131955757547606)))) (node (node (node (node (lf 1335443) (lf 133057014022256) (lf 1335443) (lf 1335443)) (lf 16443187381) (lf 1810525) (lf 3391835)) (node (lf 679955) (lf 1679561) (lf 59930565173291) (lf 9663922192)) (node (lf 120957017759892) (lf 14027432139) (lf 16712114357) (lf 15704342558)) (node (lf 58827831894059) (lf 6241853525) (lf 3195173) (lf 15369453626))) (node (node (lf 13355835527) (lf 100617260679318) (lf 778271) (lf 3359079)) (node (lf 17044108140551) (lf 113812943986823) (lf 15906726093) (lf 10470227992)) (node (lf 4362346527) (lf 14027448523) (lf 1121530463204868280) (lf 13825761358)) (node (lf 26941189316623) (lf 12617996333166656897094) (lf 3244337) (lf 13825065027))) (node (node (lf 111062084075659) (lf 1531963) (lf 106994141370980030466244642) (lf 3375473)) (node (lf 118207768879239) (lf 15638077641) (lf 62129722695729) (lf 131951596797976)) (node (lf 1859747) (lf 132505178546321) (lf 1056833) (lf 11677466670)) (node (lf 97318524493969) (lf 8120901719) (lf 3440961) (lf 117661569302606))) (node (node (lf 113811198697611) (lf 35737953509409) (lf 196819561496614) (lf 3375481)) (node (lf 119307817394327) (lf 120410282221707) (lf 1666395090623021106) (lf 16107405424)) (node (lf 10846928735012479320070) (lf 133605092925651) (lf 3383707) (lf 113261912113206)) (node (lf 102816619602099) (lf 1117012018962530504) (lf 3342667) (lf 15369715802)))) (node (node (node (lf 1006706695) (lf 31339772698647) (lf 14832853205) (lf 3244381)) (node (lf 12013723795) (lf 1876173) (lf 1630361895557480490) (lf 102264245534736)) (node (lf 120957017759892) (lf 15906513101) (lf 66528306077753) (lf 11677319203)) (node (lf 102815948431499) (lf 14832804051) (lf 3326245) (lf 136351925076026))) (node (node (lf 7305658333200028598407) (lf 66524279136281) (lf 6376054815) (lf 3178857)) (node (lf 30238650327059) (lf 963880284776317062) (lf 132507057627309) (lf 95667712540696)) (node (lf 4362346513) (lf 5436465225) (lf 1999084) (lf 14631067738)) (node (lf 1360113478899384334) (lf 119311441748167) (lf 3326259) (lf 14630469699))) (node (node (lf 43433863553039) (lf 3959840811) (lf 860261) (lf 3482023)) (node (lf 819738705199775878) (lf 8560262142083443769480) (lf 13577380161132188794928) (lf 1277987)) (node (lf 1417385) (lf 1728595) (lf 3219847) (lf 117659421818926)) (node (lf 132503030800529) (lf 5973385241) (lf 3547567) (lf 128656685744206))) (node (node (lf 792721505079378056) (lf 614467) (lf 8121098345) (lf 3187075)) (node (lf 7969714099905612644488) (lf 129207314768011) (lf 134156727763122) (lf 1335326)) (node (lf 783718705347707014) (lf 120410953375891) (lf 3211543) (lf 15369420854)) (node (lf 133603213615283) (lf 1117012018828214424) (lf 3457359) (lf 136354072559706))))) (node (node (node (node (node (lf 1138823) (lf 16241279077) (lf 1138823) (lf 1138823)) (lf 6863008549520194945170) (lf 6107586635) (lf 3342675)) (node (lf 936845490254913672) (lf 1728707) (lf 136905372803273) (lf 3408255)) (node (lf 3959676947) (lf 5436448843) (lf 1675405039932047444) (lf 548894)) (node (lf 12416589993) (lf 8929188018558074372242) (lf 3359007) (lf 12482773050))) (node (node (lf 4764917767) (lf 101717107957911) (lf 14832803997) (lf 3473761)) (node (lf 99516339658901) (lf 5839069255) (lf 15772246187) (lf 117657408552976)) (node (lf 10551960966121102950414) (lf 44535523106831) (lf 13872528070709319761976) (lf 12483584058)) (node (lf 8633859947400709554314) (lf 14564368533) (lf 3359023) (lf 14630469696))) (node (node (lf 92919001391241) (lf 101717107875993) (lf 5973352481) (lf 3441003)) (node (lf 47832447049751) (lf 5973352521) (lf 1974447) (lf 13087473688)) (node (lf 319523) (lf 7583965257) (lf 1056863) (lf 16107462768)) (node (lf 35737416622097) (lf 118761685926038) (lf 3506487) (lf 15705071722))) (node (node (lf 9961593097067841052678) (lf 12550815914) (lf 1941733) (lf 3506547)) (node (lf 1253401) (lf 58829979639883) (lf 1085497268139327664) (lf 1278019)) (node (lf 1876149) (lf 50033618214931) (lf 3293443) (lf 131953073193006)) (node (lf 1466419) (lf 136903762043093) (lf 3293509) (lf 14362124374)))) (node (node (node (node (lf 1204363) (lf 131957099724906) (lf 1204363) (lf 1204363)) (lf 12148170901) (lf 14765744338) (lf 3490135)) (node (lf 3422740499) (lf 11953940565911115726914) (lf 1117020815994978472) (lf 3539327)) (node (lf 155035032076306) (lf 7315529805) (lf 16443662549) (lf 14630469662)) (node (lf 15637881001) (lf 5973385299) (lf 3490079) (lf 117660227125306))) (node (node (lf 13355786375) (lf 101167352135830) (lf 778331) (lf 3162467)) (node (lf 1237015) (lf 5839052807) (lf 1639370194860933196) (lf 131951059927056)) (node (lf 2214846489) (lf 12322848423588720590862) (lf 136905574121688) (lf 1335363)) (node (lf 1433647) (lf 48934106587207) (lf 3506479) (lf 16107044928))) (node (node (lf 11476787339) (lf 136901614182553) (lf 12987084340326780502048) (lf 3244397)) (node (lf 100615582834835) (lf 15638012103) (lf 131957100495022) (lf 10201374744)) (node (lf 1368227) (lf 114912858284177) (lf 8658034753) (lf 16644333688)) (node (lf 1369155862660497424) (lf 1777753) (lf 3309885) (lf 16241942642))) (node (node (lf 96216999387271) (lf 4362543153) (lf 7047012391) (lf 3309941)) (node (lf 88520954929301) (lf 129206509478091) (lf 1666395641519816786) (lf 14631010394)) (node (lf 3691372583) (lf 102158438002440724053245970) (lf 3482023) (lf 12214337590)) (node (lf 63225878437907) (lf 136903762043033) (lf 3342663) (lf 133055269191766)))) (node (node (node (node (lf 1597587) (lf 136355548954736) (lf 1597587) (lf 1597587)) (lf 16443154581) (lf 6241869909) (lf 3473755)) (node (lf 5570453523) (lf 1745097) (lf 1630362445917470794) (lf 10939924496)) (node (lf 120957017759892) (lf 14832738507) (lf 9150688575524852891828) (lf 16107044894)) (node (lf 1342104577880973346) (lf 7852466261) (lf 3227941) (lf 128655343566906))) (node (node (lf 11208417415) (lf 1515577) (lf 6376087639) (lf 3408231)) (node (lf 30238650343447) (lf 118210990497927) (lf 15906726061) (lf 10200793112)) (node (lf 35736342700049) (lf 936862535504150670) (lf 136904768684216) (lf 14362001443)) (node (lf 25841409253391) (lf 12617996333166656897046) (lf 3162419) (lf 13826023502))) (node (node (lf 1171471) (lf 3959840811) (lf 1053967672365564066) (lf 3408241)) (node (lf 118209782161559) (lf 14027399305) (lf 62129454063665) (lf 133051108442136)) (node (lf 19596607522) (lf 1080978823360118984) (lf 3162371) (lf 11677491246)) (node (lf 132503030849705) (lf 5973401625) (lf 3473729) (lf 119860592590926))) (node (node (lf 113811198697607) (lf 11806492703664302850080) (lf 196819561267238) (lf 3424633)) (node (lf 119307280507017) (lf 129207314800843) (lf 134706483585203) (lf 16241623154)) (node (lf 100617059377319) (lf 118211795902611) (lf 3293449) (lf 117659958689846)) (node (lf 100617462112403) (lf 977398781112287384) (lf 3359055) (lf 128657491050586)))) (node (node (node (lf 1543626759) (lf 1396146674501828646) (lf 121510733455517) (lf 3342685)) (node (lf 14161207443) (lf 1876181) (lf 15906726091) (lf 9664200720)) (node (lf 2214846487) (lf 15906611405) (lf 66527500640313) (lf 11678277678)) (node (lf 129205167038635) (lf 16443416787) (lf 3211559) (lf 548928))) (node (node (lf 1188989885118226438) (lf 66524816023577) (lf 6375989279) (lf 3211625)) (node (lf 47830836371475) (lf 1646665) (lf 15906480301) (lf 100065759117336)) (node (lf 88521223381137) (lf 7583965263) (lf 1999068) (lf 1335397)) (node (lf 1360112928808026126) (lf 119311441748119) (lf 3359031) (lf 14631329882))) (node (node (lf 25840603750407) (lf 12550815914) (lf 893029) (lf 3506545)) (node (lf 963853893275631750) (lf 1663051) (lf 13577380161131920359472) (lf 11678220334)) (node (lf 1482921) (lf 50033618231379) (lf 3227907) (lf 119858445107246)) (node (lf 797232803100295312) (lf 8120901705) (lf 3178821) (lf 131955220676686))) (node (node (lf 936836693155233928) (lf 680003) (lf 7584161865) (lf 3219847)) (node (lf 7969822190145161576596) (lf 8043708269824413548682) (lf 133605831098546) (lf 11677319198)) (node (lf 11879653543) (lf 133605092909203) (lf 3277079) (lf 128655075131446)) (node (lf 102816619585683) (lf 1794139) (lf 3490127) (lf 15704342629))))) (node (node (node (node (node (lf 1204359) (lf 16242221170) (lf 1204359) (lf 1204359)) (lf 8929043885775664726162) (lf 12765570287955625001034) (lf 3359063)) (node (lf 1204243) (lf 1859779) (lf 136905372803241) (lf 3441023)) (node (lf 6107160595) (lf 6241755211) (lf 16712114419) (lf 1597470)) (node (lf 11879653513) (lf 8929206032956583854226) (lf 3408159) (lf 12482797626))) (node (node (lf 4765048839) (lf 101717107859607) (lf 14832738461) (lf 3490145)) (node (lf 117108525703317) (lf 5839118407) (lf 1062978719843958954) (lf 119856431841296)) (node (lf 1318945) (lf 43435743043599) (lf 136905641238745) (lf 524323)) (node (lf 11879686315) (lf 16443482325) (lf 3408175) (lf 827456))) (node (node (lf 110511187435657) (lf 136901614297257) (lf 12987084340327049003088) (lf 3457387)) (node (lf 47832446984199) (lf 7047094345) (lf 1925327) (lf 113259898847256)) (node (lf 352291) (lf 7583965201) (lf 25636634718) (lf 16241279011)) (node (lf 62126769446959) (lf 972895731106496662) (lf 3522871) (lf 16107044931))) (node (node (lf 9961593105863934074886) (lf 12550815914) (lf 2007269) (lf 3539315)) (node (lf 84628054144109948558278664) (lf 12175256455500821782594) (lf 1990771) (lf 1597596)) (node (lf 1026919682631073954) (lf 63227757748243) (lf 3326211) (lf 133052584837166)) (node (lf 32439284424723) (lf 119311441764505) (lf 3342661) (lf 15369683030)))) (node (node (node (node (lf 1335435) (lf 133056611369066) (lf 1335435) (lf 1335435)) (lf 16443154611) (lf 14765744330) (lf 3539287)) (node (lf 5570224147) (lf 1646787) (lf 1925227) (lf 83572547584016)) (node (lf 155037179789330) (lf 7315628109) (lf 16443662517) (lf 827422)) (node (lf 8560118009301034123400) (lf 6241820755) (lf 3522847) (lf 119859250413626))) (node (node (lf 10134610055) (lf 828762948696850582) (lf 778327) (lf 3309923)) (node (lf 17044108140563) (lf 98530627489893313900199942) (lf 1639371844329701452) (lf 133050571571216)) (node (lf 35736342749201) (lf 12322848423038629232654) (lf 136905574121656) (lf 1597603)) (node (lf 26941189349415) (lf 48934106488855) (lf 3522863) (lf 16241279040))) (node (node (lf 13624270987) (lf 833265998702641304) (lf 1859683) (lf 3342701)) (node (lf 118207768879251) (lf 13490512009) (lf 1974385) (lf 15369175064)) (node (lf 1400995) (lf 132505178595473) (lf 1056881) (lf 100067235512366)) (node (lf 1369155863667154960) (lf 5973401685) (lf 3350935) (lf 16643981379))) (node (node (lf 113809185431687) (lf 4362543137) (lf 6644359207) (lf 3342709)) (node (lf 84122774184073) (lf 113813212455051) (lf 1666395641519816754) (lf 1278053)) (node (lf 3154436103) (lf 102158438020455122562727954) (lf 3514795) (lf 12214362166)) (node (lf 11289668611578869858322) (lf 136903762026649) (lf 3162443) (lf 136353804124246)))) (node (node (node (node (lf 873787397950750854) (lf 136355683172466) (lf 873787397950750854) (lf 873787397950750854)) (lf 1499191) (lf 6241869901) (lf 3490139)) (node (lf 12013707411) (lf 1876169) (lf 1630362445917470762) (lf 95667175669776)) (node (lf 14765260957) (lf 15906480331) (lf 2039929) (lf 16241279006)) (node (lf 1342130966965346338) (lf 7852499029) (lf 3260709) (lf 131953878499386))) (node (node (lf 13355901063) (lf 35737953558553) (lf 6376087631) (lf 3424615)) (node (lf 47830836387863) (lf 118211393151111) (lf 16175177933) (lf 10200834072)) (node (lf 2214797329) (lf 1712209) (lf 16443613405) (lf 14362632278)) (node (lf 1360113478899417126) (lf 12617996333166656798742) (lf 3277107) (lf 14362001475))) (node (node (lf 25840603766799) (lf 483379) (lf 1089996469384528034) (lf 3441009)) (node (lf 118209782145171) (lf 15638143177) (lf 13577380161132188991568) (lf 136349643374616)) (node (lf 1384611) (lf 941365585509941392) (lf 3187075) (lf 13087653934)) (node (lf 132503030849681) (lf 66526426882073) (lf 3506497) (lf 13825253454))) (node (node (lf 1187857) (lf 1597507) (lf 196819158614054) (lf 3449251)) (node (lf 119309428007061) (lf 120410416439435) (lf 134156727894226) (lf 16644276344)) (node (lf 100616656707719) (lf 133605361361107) (lf 3211535) (lf 119858981978166)) (node (lf 133602945179827) (lf 1117012018962530456) (lf 3408207) (lf 131956025983066)))) (node (node (node (lf 2617368583) (lf 1396146674501828630) (lf 14832853197) (lf 3318163)) (node (lf 14161436819) (lf 1026937276964864194) (lf 15906726059) (lf 9664225296)) (node (lf 2214846479) (lf 1062970472298815690) (lf 13872528070710125199448) (lf 12214255651)) (node (lf 102816082649227) (lf 14295916693) (lf 3162411) (lf 1597504))) (node (node (lf 84122371432583) (lf 1405189058262908952) (lf 6241853521) (lf 3309929)) (node (lf 47832446984211) (lf 5436416071) (lf 8855504637150434525356) (lf 102264782405656)) (node (lf 10805805208) (lf 5436465169) (lf 1933532) (lf 15704342563)) (node (lf 11745452199) (lf 119311441649815) (lf 3408183) (lf 1597541))) (node (node (lf 43432789794823) (lf 12550815914) (lf 958565) (lf 3391859)) (node (lf 963870386017198226) (lf 50033081294923) (lf 16175177961) (lf 12215091254)) (node (lf 1876137) (lf 63227757764691) (lf 3252619) (lf 11677769774)) (node (lf 1080961229026328744) (lf 5973286937) (lf 3195205) (lf 133054732320846))) (node (node (lf 936845489248256136) (lf 811075) (lf 8121032777) (lf 3416479)) (node (lf 7969822186296669536392) (lf 8634004080183119200394) (lf 2007157) (lf 12214255646)) (node (lf 12416524455) (lf 133605361344659) (lf 3490073) (lf 131953610063926)) (node (lf 133603213631667) (lf 51133398278219) (lf 3162451) (lf 15705350250))))) (node (node (node (node (node (lf 1335431) (lf 16643981413) (lf 1335431) (lf 1335431)) (lf 8929061900174174208146) (lf 121510733439179) (lf 3424599)) (node (lf 172051) (lf 630857) (lf 136904835670185) (lf 3473791)) (node (lf 6107389983) (lf 7315497035) (lf 136905641320661) (lf 13825064990)) (node (lf 15637815465) (lf 8929206034056095482002) (lf 3440927) (lf 13087752250))) (node (node (lf 10134560903) (lf 100617327796375) (lf 995415378645057692) (lf 3514795)) (node (lf 954862087250813074) (lf 47834057990151) (lf 1941613) (lf 15369109520)) (node (lf 18144022437905) (lf 12322848423588720623686) (lf 136905641238713) (lf 1335360)) (node (lf 15906218155) (lf 16443416725) (lf 3440943) (lf 1876032))) (node (node (lf 900803498022609030) (lf 136901614297241) (lf 12987084340327049003040) (lf 3539307)) (node (lf 84022336846697872777953286) (lf 14027399367) (lf 1925295) (lf 117657945423896)) (node (lf 417827) (lf 114912858316945) (lf 8658034801) (lf 16241680498)) (node (lf 62125695688721) (lf 118761685827734) (lf 3211577) (lf 16107724912))) (node (node (lf 96216999387275) (lf 2588730) (lf 7047241799) (lf 3178869)) (node (lf 84628054252200188107210772) (lf 12175328519691929477186) (lf 64329148555315) (lf 13825704014)) (node (lf 1368103) (lf 63228026183699) (lf 3350935) (lf 136351119769646)) (node (lf 63225878470707) (lf 136903762043081) (lf 3211591) (lf 128657222615126)))) (node (node (node (node (lf 1597579) (lf 136355146301546) (lf 1597579) (lf 1597579)) (lf 12416622741) (lf 14698561738) (lf 3211609)) (node (lf 417811) (lf 1745091) (lf 59930565173323) (lf 10470162448)) (node (lf 10738704532) (lf 761933) (lf 16712114389) (lf 1875998)) (node (lf 1400875) (lf 7852433491) (lf 3178789) (lf 12483076154))) (node (node (lf 11208351879) (lf 101167352037526) (lf 778319) (lf 3342691)) (node (lf 30238247673875) (lf 118211393167559) (lf 16175177963) (lf 136349106503696)) (node (lf 2214846481) (lf 114912858300615) (lf 136905573990584) (lf 13825064995)) (node (lf 26941189349391) (lf 47834326425623) (lf 3211569) (lf 16643981376))) (node (node (lf 13624500363) (lf 1116994424494424216) (lf 7718396003) (lf 3285391)) (node (lf 100615582834823) (lf 14564335817) (lf 62129722695761) (lf 128653061865496)) (node (lf 1466531) (lf 132505178579089) (lf 8657969217) (lf 102266258800686)) (node (lf 97318524526737) (lf 5973401673) (lf 3375425) (lf 16644595832))) (node (node (lf 113811198713999) (lf 4362477601) (lf 196819561496646) (lf 3252619)) (node (lf 101715631349911) (lf 129207314784459) (lf 1666395641519685682) (lf 15704752234)) (node (lf 3691307015) (lf 120410953392339) (lf 3547567) (lf 13087719478)) (node (lf 11289920815357025861650) (lf 136903761928345) (lf 3244363) (lf 14630559834)))) (node (node (node (lf 1105927) (lf 31339772796967) (lf 1567303803656110156) (lf 3178845)) (node (lf 14161191059) (lf 1745101) (lf 1630362445917274154) (lf 100065222246416)) (node (lf 14765236372) (lf 14832771277) (lf 66528306077785) (lf 16643981342)) (node (lf 102816082665643) (lf 14564368595) (lf 3309861) (lf 133053390143546))) (node (node (lf 13356032135) (lf 66524816023607) (lf 6376054863) (lf 3457383)) (node (lf 47832447000599) (lf 927851487757353094) (lf 16175177901) (lf 10939990040)) (node (lf 4362346521) (lf 5436465229) (lf 16376496348) (lf 14630469667)) (node (lf 1360113478899417102) (lf 12617996332616565440534) (lf 3309875) (lf 14362894422))) (node (node (lf 43432789811215) (lf 483371) (lf 827491) (lf 3457393)) (node (lf 118209782145159) (lf 14564270217) (lf 13577380161132188991536) (lf 1277982)) (node (lf 1482915) (lf 1080978823225868432) (lf 3195139) (lf 113261375242286)) (node (lf 132503030833297) (lf 8120901717) (lf 3522881) (lf 15369617486))) (node (node (lf 114910844690577) (lf 581699) (lf 1908841) (lf 3539321)) (node (lf 6789122479188201341064) (lf 129206509461643) (lf 134156727894194) (lf 286750)) (node (lf 100617059360903) (lf 133605361377491) (lf 3326223) (lf 12214640694)) (node (lf 102816485367955) (lf 1117012018962432152) (lf 3440975) (lf 133055537627226)))) (node (node (node (lf 4764852231) (lf 1396146674501730326) (lf 121510733389981) (lf 3375457)) (node (lf 945853788350218387) (lf 1630279) (lf 130307900334251) (lf 13087408144)) (node (lf 18144022421519) (lf 1695823) (lf 13872528070710125199416) (lf 12215148598)) (node (lf 129205167055019) (lf 14832836821) (lf 3244331) (lf 13825065024))) (node (node (lf 110510650499207) (lf 101717107974297) (lf 6241853473) (lf 3342697)) (node (lf 30238650327047) (lf 5973286983) (lf 1974507) (lf 10201071640)) (node (lf 10805805200) (lf 7583965261) (lf 16376496348) (lf 15704809578)) (node (lf 792729753094504590) (lf 118211661586583) (lf 3424567) (lf 1876163))) (node (node (lf 43433863536647) (lf 1532082) (lf 1876195) (lf 3424627)) (node (lf 963870386017198214) (lf 58829174317131) (lf 16175177937) (lf 12483526714)) (node (lf 1482925) (lf 63228026200147) (lf 3260675) (lf 15369355310)) (node (lf 1080961229026328720) (lf 8120901657) (lf 3227973) (lf 136353267253326))) (node (node (lf 936845490254913678) (lf 1630403) (lf 66528037642313) (lf 3359103)) (node (lf 7969822190145161576584) (lf 8634058123378647646346) (lf 66528306159701) (lf 12482723870)) (node (lf 11342766217) (lf 8929206034056162730178) (lf 3522841) (lf 133053121708086)) (node (lf 133602945163411) (lf 6241869907) (lf 3277139) (lf 16107044965))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12aa40bc3770781 0x7243a8481988b6 0x71434d481b838e 0xc9a40dc81b0d2a) (w 0x1fe43ef84290676 0x10bc19344299026 0x11ba40fc33b103b 0x11c2410c27704fa)) (q (w 0xa72411c1430292 0x1540db4825859e 0x18c63408630904f 0x1b422c1c6810b05) (w 0x1e62414c81307be 0x20b638b882b820e 0x15bc2eb482f8ff2 0x9cc2b685d48baf))) (q (q (w 0x19d433948318b16 0xa7241ac5d11067 0x1a042d1483787d2 0x19cc33a86208b47) (w 0x4c4218844a8ce7 0x20ee23c851c9073 0x20f609185830c3d 0x15c62b8867f0a89)) (q (w 0x187a41fc6810ce1 0x1a0433f48418d02 0x21162a2861f1087 0x18c433848478896) (w 0x1c4c1a286908c63 0x178c30e85969093 0x104c425c28b02a6 0x213e2b58636909b)))) (q (q (q (w 0x41c389485188ea 0x19c2429c7f50f2a 0x20ec2a288439086 0x20fe41f85ba90ab) (w 0x194242bc2f30811 0x151426d867f0d02 0xd1c1a5829c90b3 0x165e2cb815290b7)) (q (w 0x163242ec2f50819 0x19bc325485f8ade 0x54c255859310c3 0x12ac43085de90c7) (w 0x172413344ab8516 0x99e0a985930aba 0x9822aec16b0369 0x5dc11745c9831e))) (q (q (w 0x7f412e4861819e 0x219e0e2827290cb 0x1a2a434c6890a89 0x16362c685450ade) (w 0x21ae2d486590b11 0x21b623a81670461 0x1c2a437c0d1078d 0x6da215c42b0862)) (q (w 0x146c26d48718322 0x1944139844b0a37 0x52439c5cf0c3e 0x16ca43ac14f0402) (w 0x8dc10d45b38cf2 0xb1c16783c690ef 0x21ee104820290f3 0x14ca43ec1a70a71))))) (q (q (q (q (w 0x141427c487f87d6 0x2206241852a89f3 0x220e3db87350029 0x1892442c24301ed) (w 0x22262ea88878c4e 0x1c022fcc6590bf1 0x154435f488b8aa2 0x17ee31385fa911b)) (q (w 0x1544370488f8b56 0x15a62b485be9123 0x1e8a449c5510f05 0x1ce400a48958aa2) (w 0x1c9c00a47398f76 0x1c8c00a47278f3a 0x1a142a247238f0e 0x225e174840c8d0b))) (q (q (w 0xf9441b4899883a 0x226e2b585a8906f 0x227623184650a71 0x1d4244fc233043d) (w 0x1022450c79f0992 0x16ea451c2810506 0x20fc10f45bb8d02 0x229e2dd85ce914b)) (q (w 0x162c10f856d0b85 0x118c23285369153 0x181e33a86069157 0x1812456c3b50b0e) (w 0x15a42c346058d02 0x1dbc38f8014915f 0x22c632c86868e3f 0x6e42d4c5450b52)))) (q (q (q (w 0x15be2b785ac9167 0x1fb22d6c6070bed 0x22d63d08773046e 0x1e0245bc41d0539) (w 0x187a45cc77307a2 0x15b42c546058c0a 0x171c33d85908b17 0x189422445c782a6)) (q (w 0x15842da456d8ada 0x5922b0c59503de 0xa2a2dac7e50e6a 0x159c2cc47358bb6) (w 0x65c130456782a6 0x22ee282852e8b33 0x22f60dc85a30c3d 0x8c245fc3790785))) (q (q (w 0xf22460c14b029e 0x13da461c27f0506 0x1a042f948c58a0a 0x1842340c61f0be7) (w 0x141429546118cfa 0x23262fc8588918f 0x1eba465c5490e2d 0xae2466c5510a92)) (q (w 0x22b409142b984fe 0x17de33a85f6915b 0x233e3d183610f59 0x48a468c47908e5) (w 0x171c11e48319062 0x9822e3c807047b 0x1d5400a48d3833a 0x230400a48d58e36)))))) (q (q (q (q (q (w 0x1cc400a48c19186 0x10c438447318f66 0x113c38848d7885a 0x10c446dc71511b3) (w 0x237e10580a891bb 0x1be2470c4310e1d 0x119427a48e38862 0x52c0bc48e588be)) (q (w 0x1a26313868882f3 0x204a2c6c58d0245 0x14b2473c54d0a92 0xfc2474c46108ca) (w 0x8aa475c2950536 0x195a476c0cb03f6 0xf443b346578ad6 0xa5c1ab48ef8eb2))) (q (q (w 0x70c13948f18526 0x23d633a865e91e7 0x97a47bc04b00f1 0x60c0ed48f983f6) (w 0x23ee15a803883b7 0x23f632e867d0b79 0x23fe0c781e304b9 0x24061408283081d)) (q (w 0x97a481c6710a45 0x78c12f49058412 0x242633c8552920f 0x242e0a980010b1e) (w 0x2486c4ff0a41 0x19722abc5590aae 0x6440dd45598cfa 0x244616d8492921f)))) (q (q (q (w 0x154e2aa85530001 0x155610f883f0a45 0x97a41fc67d0b49 0x8dc36a49138132) (w 0x6443b34915846a 0x8dc3a849178f32 0x27412f49198e9a 0x24760b584749237)) (q (w 0x11560a8845f08a9 0x9ca2b5c56b0b81 0x1084373491f846e 0xd140e384da9243) (w 0x147c27e85389247 0x10bc2188706924b 0x24a621582f3124f 0x14ea495c4fd0a6d))) (q (q (w 0x8dc380492d89fa 0x24c621886fc925f 0x24ce3ce82370f9d 0x102445bc419116d) (w 0x24de1bc840e926b 0x238c00a84310e09 0x24e6210840a91c7 0x197249dc20d0a75)) (q (w 0x129c495465d907e 0x10c437d483f89d6 0x24f6208892c9257 0x1c4249fc2af116d) (w 0x196432249418862 0x15ae2b586368c8b 0x14da32cc191092d 0x129c29c4943894e))))) (q (q (q (q (w 0x190633e8640928b 0xe6c29d467d8b7a 0x25261cd8382928f 0x14f24a5c44f0931) (w 0x19d4321494d894e 0x197e27584930cbe 0x14f24a7c16b0435 0x19e42fe4951874a)) (q (w 0x19e42f645fd8bb6 0x254e287853a8bdb 0x25563b181c30d55 0x25524abc1ab038a) (w 0x63c13249559036 0x256e11c87ae92b3 0x103a4aec2af078d 0x19d431a495f86ee))) (q (q (w 0x258e452851e92c3 0x259601980370791 0xcca4b3c39f0539 0x102a4b4c02f006e) (w 0xb5c14e496b8626 0xad41e4496d8742 0x25c60f1823092df 0xa724b9c159049d)) (q (w 0x5640ef49758732 0x113c3d441df83c2 0x25de1bb840a83c3 0x14ca4bcc83f0925) (w 0x25f6119897b88ee 0x12224bfc2090499 0x2606295852f0316 0x260e115817d02f1)))) (q (q (q (w 0x1adc00a49858462 0x24242ed46b78d86 0x114a2edc28b0002 0x7944854909898e) (w 0x5560aa8014930f 0x8c24c4c44d09ed 0xe8429b498b83fa 0x1a840e18756931b)) (q (w 0x114a4c7c9550982 0xd14225445388be 0x196e313865a9323 0xf0a4c9c1fd04bd) (w 0xbbc206499586ee 0x20dc4374997883a 0x26661d284f490df 0x14aa4cdc1a104c1))) (q (q (w 0x14ba4cec48707ce 0xf0a0c5c52b0316 0x1a5a4cfc3c90592 0x54a4d0c74d00aa) (w 0x25ac20745618ac2 0x268e0fe84fa92d7 0x210e2a288430a41 0x1a0a4d2c845088d)) (q (w 0x269e2a284050c22 0x48a4d4c2dd0bb5 0x144a4d5c21d115e 0x13c24d6c20d09e6) (w 0x1224d7c49904b2 0x112a015c02b059a 0x176a4d8c3b50c0a 0x212a4d9c36306b6))))))) (q (q (q (q (q (q (w 0x189c33149b586ba 0x1892331c61509d6 0x7f427b46258cb6 0x11ec1a184d48cb7) (w 0x16fc33a8684936f 0x1a1c2a245bf843a 0x1a1e132874e8ceb 0x112a4dcc33b09a9)) (q (w 0x41c37d49bb8672 0x26fe09586b8937b 0x1a262a286890c15 0x1a0c2a249c1876a) (w 0x270e1cf853a8d07 0x5d44e2c243045d 0x2726208853a938f 0x18da2f2c5e50515))) (q (q (w 0x11e423785451162 0x34c35c46378ec6 0x19fc42084449163 0x182e313860a8cff) (w 0x1b6a420c0c31381 0x17642e249c18846 0xf0401a83c28b8b 0x273609b89a49397)) (q (w 0x273e4e582b70781 0x5e24e8c33b09b1 0x274e114822b0066 0x14ea4eac4b10539) (w 0x27661cd89d78732 0x1d424edc47908dd 0x181c1d949dd8262 0x26c11546218c42)))) (q (q (q (w 0x177e2ef828a93bf 0x14da4f0c5050a71 0x26fc37d49e38a0a 0x1c6c00a80cd137f) (w 0xa7c1e2471b8eaa 0x279e0c0848893cb 0xf041e480d307f1 0x178e2f1828a93d3)) (q (w 0x1bea4f5c48108dd 0x19fc2a249ed8262 0x17f62fe828a8cff 0x18524f7c3ed0a5d) (w 0x30c10e46158c4e 0x27ce42a876293e3 0x1d4448c823b1161 0x17de2fb86349163))) (q (q (w 0x207a31ac2a5064d 0xa7c1954919854a 0x27de11a827293eb 0x27e611580330451) (w 0x237a22ac28508a9 0x5442294095812a 0x81e0a7820688a7 0x144a1c0c2830701)) (q (w 0x53c102451388ca 0xe161418384840b 0xbea0d1c14d0345 0xa0c1bf42fb8502) (w 0xe0e141838286ff 0xada1c3c283070d 0x53c10142b784fe 0xbfe14082fe8407))))) (q (q (q (q (w 0xbf225ec4630979 0x118424442fd8502 0x122e230848a8913 0x25b243dc14f10f5) (w 0xa0c4a448df88ca 0x24260a889089293 0x20ea4b6c4651359 0x1174280483b8a8e)) (q (w 0x20e62a888388a03 0xb92173c27905cd 0x5140ca42e584f2 0x120622c8480832b) (w 0x7ba281c45d0a05 0x51c0f641ef828e 0x5c60a1817083db 0xdb2256c45b0959))) (q (q (w 0x9ec1b4436d84f6 0xdae13d836a86d3 0xab20c9c1450325 0x52422842ad84ee) (w 0x26b606789c688a3 0x171a4c8c54d1321 0x51448545c78e92 0x26c621689b0938f)) (q (w 0x26ca4d4c2791351 0x152c43949b384f6 0x26d613d89b490e7 0x22b1c5630001) (w 0x156c00045658aca 0x62af80008ab7 0x54a2afc58f02a5 0x164c0a9458f8b22)))) (q (q (q (w 0x54e2ca81528b23 0xa2a2c9c5dd0515 0x1a2c2a2428b8bc2 0x15f6313857c8a8b) (w 0x18aa2bfc5d90afd 0x19e42ce45958cf2 0x163e33d858e8b3b 0x156a2c9c67b0b25)) (q (w 0x19bc2c8455b8cde 0x176633785de8b23 0x54a000c64f0001 0x193c14541538c9e) (w 0x15ce30e85728517 0x18022eec61d0bd1 0x18742b145df8c3a 0x178630e85e28ac7))) (q (q (w 0x16e22bbc5cd0aed 0x17342b245b98b9a 0x52e0a580148acb 0x520abc1570029) (w 0x50400a415182a2 0x5360a680148283 0x520a7c14f0029 0x1cec00a45cd8e56)) (q (w 0x17a637c80148bc7 0x52300c7470029 0x1d2c00a461d8e86 0x18ae39f80148c4f) (w 0x59200ac6930029 0x340b24007800e 0x460088164801b 0x11420b2c72d02c9)))))) (q (q (q (q (q (w 0x114a228c45704fa 0x117c484464f850a 0x19e61cd896c8cdf 0x5020a8c28502a1) (w 0x9d42e641418e52 0x17363de85e284eb 0x17a20b2c7bf02c9 0x1f2c30045e38e0a)) (q (w 0x18063e3861c8bd3 0x18aa30ec7cf0c4d 0x1a7c00a46278f86 0x18ae21c8840802b) (w 0x18d233dc1471369 0x88c43d463585c6 0x1a4e01481788d17 0x53a34fc09d09ed))) (q (q (w 0xe0237cc00d000e 0x14f234fc4f50d3e 0x11f4425472b896a 0x1404d898488fb) (w 0x1cee2b885ce8e5b 0x16da39fc4f304bd 0x142c29d45b78ac6 0x1d1e1cc89988e87)) (q (w 0x1d2e27b839b09f5 0x48c06080bb0ac9 0x210604d83808f7f 0x9ca484c5650c5d) (w 0x20d4291496d8e76 0x1594301483584e6 0x266618c853c8c07 0x26224dac5050a75)))) (q (q (q (w 0x5ec114498983c6 0x27f61ac840a93f7 0x44a4ffc5f90659 0x280629d86db074e) (w 0x13aa501c0ab078d 0x178431e4a0589fa 0x281e2b2863e8c7b 0x1822504c55909d5)) (q (w 0x113c1d884930c8a 0x18261b082e3054a 0x102a505c2f30819 0xb6c2064a0d872e) (w 0x28461b7840a941f 0x284e1ac82db0811 0x181c2fd83b7064e 0x1cb250ac68510d2))) (q (q (w 0x198c202472d813a 0x285e01883c88cc7 0x1d9a50cc94d0925 0x104429e4a1b93e6) (w 0x287e2568492943b 0xdaa510c4b50a71 0xc4c29e45fd8bfa 0x269e17189a69447)) (q (w 0xcec512c47909a9 0x14f2513c5710ca2 0xcec33f4a29895e 0x28ae2278a1e8cff) (w 0x269c1af85d90c96 0x28b6341864105c6 0x28b4517c4bf0ec1 0x221c2228339066e))))) (q (q (q (q (w 0x28b63a9875d10d2 0x1d84171844f0925 0x2892518c4a7095e 0xa72512c5710ca2) (w 0x14f4519c423084a 0x28d63af87550db6 0x2802513ca27094e 0x1d5425a829d1382)) (q (w 0x289c3b18a350ebe 0x27b43a849c18eae 0x1d9a500c44913db 0x47437d49c19382) (w 0x17ec44383290892 0x1932513c2e310d2 0x13345164a378ace 0x26361cf898c945b))) (q (q (w 0x21ca51cc31f1381 0x1ae409d87511036 0x49422583df0db6 0xa7c1ac83c09477) (w 0x21a44438a00947b 0x10544264a3f8676 0x28ec51c82bb147e 0xcec4348571110e)) (q (w 0x1d9c38c87530eba 0xf0404d8384909b 0x12fc3b14a39878e 0x19045154a418ec2) (w 0x176432582e30d06 0xf5c5208a27066e 0x21343a9875d07b6 0x21343b18a2d0ece)))) (q (q (q (w 0x28b6106825e9457 0x14f2520c1370ea1 0x104434186411462 0x213642687631456) (w 0xdaa515ca3f0ec5 0xa2c37d81050bfe 0x1d744d38a27066e 0xf441eb8a2f0ea6)) (q (w 0x1d9c4268a2b07b6 0x27b64f689a486d7 0x6c196436b86d6 0x2892153c2a7076a) (w 0x1bea512c4a7087a 0xc9c1548565020a 0x1d8417188690bf6 0x1c645128763095e))) (q (q (w 0x1d741ed85e5087a 0x14f420984150ea6 0x28961b587670822 0x20ea513c4110229) (w 0xaec14586690a02 0x20cc4438a3b1382 0xcec34288690ae2 0xc7c3a9875d0ec6)) (q (w 0xdac20984150ece 0x13d24e0ca25109a 0x1472285c50b06e2 0x14044214a2f8a02) (w 0x4ec02280fe9463 0x22c411d86b907d2 0x1a5451882330ea2 0x28bc2338327067a)))))))) (q (q (q (q (q (q (q (w 0xa7415d828b0cd2 0x114c17184930a16 0x129c25784b50ec2 0x1d4c3ae875f0eaa) (w 0x1b6c20984150eca 0x1a0c32086851066 0x270429e88690bf6 0x21341b584110ece)) (q (w 0xffc1d8428b944a 0x1d6415286850c0e 0xa2e512836b0516 0x176a1b5c0d3078d) (w 0x27742258339066e 0x1d4c3ae86fb0182 0xe3443488870e32 0x181c1d883b5011a))) (q (q (w 0xc9a426c2a50d0a 0x1592458c309060a 0x1d624e0c32b0036 0x105a426c8ef109a) (w 0xbf230cc5d90c32 0x9c43a849dd862a 0x18641868a2589b2 0x28ee1ac84f49463)) (q (w 0x13b4275809306d1 0x290e1738326947f 0x1d842278a0f0925 0x104429e84a7095e) (w 0xa2c3ad86830c82 0x147423f8a30948b 0x20cc3a9875d1086 0x112c33a86570d0a)))) (q (q (q (w 0x10444968869110e 0x129c512447f8676 0x112c23f890d0a7a 0x1d9c52287630676) (w 0x221c34288330822 0xa2c33a865710d2 0x1c6c06889be88ff 0x11fc4bb87648e37)) (q (w 0xa2c3ad884d0822 0x21bc1bc88d488ff 0xbbc3af87550816 0x17bc17342ef85f2) (w 0x17762ee859685cf 0x12ae26a830d0955 0x28a43b149bf88f2 0x1d4c3ae848d137e))) (q (q (w 0xf1a512c4110ece 0xc142494a31853e 0x113c4258a45861a 0x190432b8a250ec2) (w 0x1d4c3ae86830cea 0x10f41eb83db0e32 0x25dc3b2876708fe 0xa2c3ad8411109a)) (q (w 0x1b6a426c9ed08ff 0x159c31f4a258842 0x29262578538948f 0x180a525c8b70815) (w 0x13ac2768a3f0126 0x11bc23a851702de 0xf04069829f0e9a 0xf2c38c87530786))))) (q (q (q (q (w 0xf7c35c83d707a2 0x1d340f4890a8127 0xa7c15483c701a6 0x13ac278851708de) (w 0x1d4c3ae809306b2 0xf7c35c83cb0e32 0x1a144b088f5089e 0x23bc3b284bf0ec2)) (q (w 0x29361458767109a 0x23bc5268a2512ed 0xa2e426828b0eb6 0x1b6c426c4210229) (w 0xa2c51546db824a 0xb6c207428b88fe 0xb6c208840c88ff 0x293645b853c9457))) (q (q (w 0x432527c09501f9 0x982086c0010b02 0x1cfc29d4a51809e 0x188631084468e7f) (w 0x13da529c1e30439 0xec252ac50d03f2 0x66c1304a57854a 0xa4c1638a3894b3)) (q (w 0x29761ac84ee94b7 0x2c52fc2fd0819 0x8a2530c40b0706 0x24b44214a6383fa) (w 0x299e4a684d494cb 0xa72534c5670cd9 0x1cd2535c41f0836 0xa941828a430bda)))) (q (q (q (w 0xe4419d8919079e 0x29b615983c68bdb 0xcec2b6c56d10d1 0x29c625a853694df) (w 0x25e2539c9fd09e1 0x102c206835905b6 0x8bc104820692f3 0x19044bc4a758462)) (q (w 0x113c342868311ea 0xd6449684ee94ef 0xf2c2974a798816 0xd9405d83b694f7) (w 0xf9c1f1829c94fb 0x112c2f6844894ff 0xa9450a832b023e 0x221c33a85f9091a))) (q (q (w 0xa722f6c33b10d2 0x1ae450ac3ef07da 0xe7c18b88249503 0x2a0e49684ea904b) (w 0x14f2542c4b30a79 0x1ae41f783ed13aa 0x21a4443844b0256 0xa2c3af87550676)) (q (w 0x281429549d58796 0xf64255847708ce 0xd6438d844b0892 0xbbc1e083c70d72) (w 0xbe4193829f0542 0x12343a9875d05b6 0x17b43ac840d0676 0x1a1447a87530eba)))))) (q (q (q (q (q (w 0x221c33a86570bf2 0x1d6c514876310d2 0x28a43b189d50516 0x1d6c51286fb0eca) (w 0x12ae23b8a6685df 0x1d922f6ca0f103d 0x1d6c177876114ee 0x1444120852c85df)) (q (w 0x1d6c51282ee93ab 0x2a1e288853a85df 0x17c2544c49d04c1 0xcac521805d0aca) (w 0x13aa2f8c2a514fa 0x176a521c68511ea 0x8c2545c35d06ca 0x9042974a8d83f6))) (q (q (w 0x2a461228532951f 0x1d7425389b71095 0x12fc3b187190ea6 0x2a5602180fe9527) (w 0x10542098a930a79 0xbbc2b886510822 0xcec30f8a009527 0x15c454984bf0ec6)) (q (w 0x2a4e16d84a49403 0x124c50ec4a71439 0x1bec0838192952f 0x269c1b385630b42) (w 0x11bc24c82a9152e 0x1a0c4b08641089e 0x1d9438c87530d0a 0xbbc500876105c6)))) (q (q (q (w 0xe7408b4a9988ee 0x2a7612984ec9537 0x13b40f182590d0d 0x12640c7852b09fa) (w 0x1a1434188f50c82 0x1d941458a99089e 0xbbc500876105c6 0x2a6609281148d0f)) (q (w 0x295a54fca41088d 0x187c54f4a5786c2 0xfac35c8a9f8ae2 0x182c52b87591543) (w 0x1d9417783cb10d2 0x113c54b828b0d0e 0x1904500876105c6 0xbbe3b282ef0d06))) (q (q (w 0x2a3a343c68914ad 0xdf427d4a018a12 0x2a8e2588538951f 0x138a552c4b30a71) (w 0x251426a4aa783ae 0xc6c18a84089553 0x2ab620e89e29557 0x2aae1bb8aab14fd)) (q (w 0x1d8a557c3170539 0x14141e5867f1442 0x2ab2510c2ef0516 0x2a02555ca7f1556) (w 0x1d5451089a51482 0x272414583cb0ebe 0x288614582ef0a0a 0x2aa2344c6890761))))) (q (q (q (q (w 0xcec2b88a818ca2 0x2884282852b08ee 0x14e2554c28b05de 0x28ec4d34aad896e) (w 0x14143aa876108a6 0x278a51dc28b05de 0xdd445b829d096a 0x2ac451d875a9563)) (q (w 0x120c524845309ea 0x1d7c3aa8aa90ec6 0xbbc51085050a56 0xbbc28289c90516) (w 0x2242b1428b8516 0x61e0c3848885df 0x272614584c50ead 0x1bea510c3cb1541))) (q (q (w 0x269430583b30236 0x1d6451dc36110d2 0x28861e587651442 0x225e45b88970539) (w 0x2a7a1f6c3ef07da 0x1d6c1f686b90796 0x1d5c3af87551442 0x163c2d743ed8516)) (q (w 0x143c4c041cb8396 0x9cc3a845af8526 0xf84520844909a6 0xd7c2c9860f13da) (w 0x13f429984eb0466 0x260423b847b0602 0xa7c157846f053a 0x1d8c22785af1472)))) (q (q (q (w 0x23d426284c10ec2 0x1a142e7861f12c2 0x1d743af87550ae2 0x145414587570ea6) (w 0x28861d4876507f6 0x2882520c39b0539 0x1a446a4a2187da 0xaac2374a4980da)) (q (w 0x23c295855308ee 0x113c27584f109fa 0x2a8628184ea953f 0x1d841708a9f0e69) (w 0x258447a8405098a 0x1a141e783cd0c2a 0x1d4c3ae8a3b10d2 0xd8414587570e32))) (q (q (w 0xfb451087590eca 0x2886288853885c3 0x15924a9c9530539 0x17ac278874d03d2) (w 0xf1c156835901a6 0xa7c15f80250782 0x1c643a9846f08e2 0x1b6c22445eb8eb2)) (q (w 0xbd438d89a48db7 0x29242c983330726 0xd641bc85e709d6 0x941e083c7055a) (w 0x1d742378471053e 0x1d6414587570ea6 0x1c6e34288f512c2 0xd641e0893f0811))))))) (q (q (q (q (q (q (w 0x124c27e82db09d6 0x1c6c23b84cf0a56 0xcfc1a183450d2a 0x1b6c19a84c10ec6) (w 0x1a0c30f88f50c82 0x1d8422785710d0a 0x1d7c3aa8759098a 0x1d943ad828b0eae)) (q (w 0x1b6e29a852a8813 0x13b238dca250819 0x251427e84eb0cf6 0x1c6c16d84930952) (w 0x1d7423b846f0546 0x1a1447a8961089e 0x24fe3b286830c82 0xa7425482bb0cf5))) (q (q (w 0x1c6c16d82e90926 0x14ac27e84eb09da 0x13043b185af127e 0x113c3ae875f0eaa) (w 0x1a0c320868511ea 0x1d6c20484c50ec2 0xb843b2828b0eae 0x29ac20642e187da)) (q (w 0xa4c1578a3887db 0x19ee33c853e8813 0xf02339c673088d 0x18dc14f8a3913b2) (w 0x13041e58765089e 0x1d9c145875713da 0x13ac28b85ea8e37 0xf7c04986b906b2)))) (q (q (q (w 0x1c6c1fd89ed0796 0x23d44b0844f0516 0xea43b287670d0a 0x17ae27f884a8127) (w 0x1d8c4f98343067e 0x130438c87530eba 0x1d5c04988ef088a 0x1d9c2b8861f0516)) (q (w 0x179a049c7650ec2 0x272404947198b26 0xa4c213409385c2 0x1c6e19f884a85c3) (w 0x942eec5dd0559 0x25160618122927f 0x27ce28284070a75 0x289615788b712ed))) (q (q (w 0x28ee1bd80d50785 0xb6c4f984050eb5 0xd1434a8a490666 0x15c44348a810c2a) (w 0x14143b1828b0eae 0x13d427b809d06b2 0x260422982cb05a2 0x141429584771392)) (q (w 0x24c3af87550ece 0x28d24f9c9ed0796 0xab2540c3c1055e 0x123c31b8471004a) (w 0x179c5408359080a 0x135425384a90b26 0x1d8c23c87530eba 0x21a430a85710ca2))))) (q (q (q (q (w 0xa2c3ab868512c2 0x48c0b78064891f 0xa7c37d874d08e6 0xf0c1e080ab01a6) (w 0x28d418d873e80cb 0xabc14e89bd0e9e 0x101452482db0666 0x15dc032835906f6)) (q (w 0xd1419f86950bca 0x1d7c24783350886 0x11e41e887530eba 0x2724229850b0ec2) (w 0x1d543b183db07ae 0x258443486150b16 0x23bc1ef86b90d0a 0xa2c3ab83cb0a2a))) (q (q (w 0x1d54512881680cb 0x1943ad44538ebe 0x27cc28a88ef08a6 0xa2c3ab89ed0796) (w 0x13043ab40658126 0xfc2032c0650516 0xc4c4ba409385aa 0x123e0f184f088a7)) (q (w 0x11ba2bbc5e10cd5 0xdf420545e7858a 0x1a561cb83848c6f 0x2a5a35cc13b0225) (w 0x1d84227875b0802 0x1d944e486830c82 0x1944533473f80ca 0x10444fe474f8ae2)))) (q (q (q (w 0x19042ac89788eab 0x282c53b87608ebb 0x1d5c39f80650822 0x286a39fc7650516) (w 0x1d3a3afc4fd0a0a 0x10f4208876308f2 0x14143af876700ca 0xa5c25e473f8e7e)) (q (w 0x130439f853a8e9f 0x194208828b0eae 0x148c269827280cb 0x221c41985cf0896) (w 0xa2e43486850ae2 0x1cfe25e81a704c1 0x26443afc62509b5 0xd841d94761868a))) (q (q (w 0x23be05281128ec7 0x97a4bac3610761 0x2dc10f499190ea 0xddc15783c0937b) (w 0x7b42dc85e49393 0x27b6288852e8b73 0x14ea4f9c5250a71 0x15443a849fd8a4a)) (q (w 0x282e2e2821e8ea3 0xe0a032c75100c9 0x25242054751813a 0x84610885389437) (w 0x2896019809b0295 0x65251ac2b5078d 0x1e02524c55f0b3a 0x27d41e34a678476)))))) (q (q (q (q (q (w 0x40c2b249f58be6 0x2a060fc826494ef 0x283254fc19f04c1 0xe5c27a4a0d873e) (w 0xe5c1c04aa98742 0x1da408387749567 0x22b605a88ac956b 0x1402420c3971081)) (q (w 0xa4c1fb4ab794d2 0x15dc51743f587ea 0x15de09886fc87ef 0xaa517c55110d1) (w 0xae03d807f030a 0x20d60e284791069 0x18c6291863108e5 0x7e60fc850909ed))) (q (q (w 0x1c1414e836f081d 0x2ae647088d70856 0xcbc1e088250815 0xa741b789271572) (w 0x10ac46b870511c2 0xcbe49383470696 0x225a55cc40f0855 0x1a41998897855e)) (q (w 0xcbc493870511c2 0x235c2158ab906de 0xad403683329577 0x10ac1bc8ab8957b) (w 0x2aec4714ab991ae 0x249c46b8abd1572 0x13044934ab9865e 0x2afe0b381b89577)))) (q (q (q (w 0x102c560c4210dad 0x35c4714ac38856 0x1c5a562c8d701aa 0x11dc23c82d914fe) (w 0x2b144984ac78e0a 0x11c40b3816b11f6 0x23743ae8633158e 0x1b401f84c91256)) (q (w 0xddc20388e30e2a 0x23841578ac306f2 0xbd4174832f11ae 0x24a44a089270856) (w 0xfe55d87131572 0xa74197c8b71421 0x1c1446b88e1007e 0x249c2158ab905d2))) (q (q (w 0x18ce2538494807f 0x2afa470c4fd0a61 0x131449348e38ade 0x24c610682049253) (w 0x28462158ac10819 0xb9617285910bdd 0x8cc27588fd043d 0x17be295853309fa)) (q (w 0x136247ec4c9124d 0xd140e38ab9929a 0x130438945438a86 0x24ac3ae86530a86) (w 0x2374508840711fa 0x249c46b83770e2a 0x2504215803f0d22 0x102c215403f9252))))) (q (q (q (q (w 0xfe2158ac1007e 0xfa215c56b08e9 0x2640a7403f8862 0x10341cc8aae8a87) (w 0x8341014653881e 0xada3aec4fb09ea 0x235e1e483c30592 0xddc27d48dd86f2)) (q (w 0x13d410684fa91fb 0x80c27d492786ee 0x1142493c377124e 0xe5c1e349099212) (w 0x24b2494c2b512de 0x79c391492b8842 0x5f4103822a9283 0x284653a817902b6))) (q (q (w 0x109a55dc16d1215 0x2afe29d85390636 0x882561c1c70d31 0x157a47fc1b511fe) (w 0x1c641564ac58b3a 0x156427742ad84ee 0x2b1e2b781b48e33 0x86a231c4630a71)) (q (w 0x7144fb4ac983ce 0x9f422b890a93ef 0xb5416583c69597 0x28440178a74959b) (w 0x28c61e58a30959f 0x982568c41d0e55 0xfe41e14ad38096 0x2b56210840c87f3)))) (q (q (q (w 0x10341cc89930705 0xe642064ad7881e 0x2b6e207838315b3 0x292a4a6c94d092d) (w 0x24041498419128e 0x2b7e1d0852c95bb 0xae24b8c16712e1 0xb2415c4ae18596)) (q (w 0x2b9622784ec95c7 0x14b443d8a890a71 0x2a8c141829d05aa 0x141427b84f5013a) (w 0x118e28284631552 0x8242308aa50df1 0x118c297818b0a56 0x13dc27a8283013a))) (q (q (w 0x18434844638a0a 0x1543504a8980b2 0xcaa544ca890e0e 0x1842c64aa3854a) (w 0x2b9e06183b2954b 0x2ba6380812f0d35 0x2ba2575c94f00c9 0x2bb609280830262)) (q (w 0x2bbe3ed82a50659 0x1c024dcc54d1371 0x1682578c79f00c2 0x17a2579c1930ac6) (w 0x2bd6402800d000e 0x1e4400680070e45 0x27d64fa861e95ef 0x98257bc01115ed))))))))) (q (q (q (q (q (q (q (q (w 0x6641304af9834a 0x1c00685e295f7 0x2bf638780110e1e 0x14f429c83a50a25) (w 0x2c062cc8afc95ff 0x1c00680110e4d 0x19cc2904b038f4e 0x2c1615287a08ce7)) (q (w 0x144a583c3990701 0x130c25e495192a2 0x14ec29c81a30636 0xd143ed4b0990fa) (w 0xf7c3584b0b867a 0xf7c3644b0d8dea 0x16040854b0f8ff2 0x17cc194410b8002))) (q (q (w 0x2c4617183268b03 0xbf2589c37b11ad 0x184a58ac40f12d6 0x184e202829f13fe) (w 0xfe24ffc1770461 0xfe61488297070a 0x2c5e130804f0299 0x193a58cc6790a75)) (q (w 0xb744d94b1b897e 0x2c7618d84bc85bb 0x14ea58fc0a3021d 0x2aba58ec539163a) (w 0xb544f34aaf874a 0x25b2590c52d0a5e 0x15c2591c03f0aa2 0x9cc2e78b25807e)))) (q (q (q (w 0x2ca619d8448964f 0x714595c47909ad 0x75c0ec8afc965b 0x2cc602280f8965f) (w 0x16b61d885ad064d 0x14f2599cac10e15 0x1b5a557c539155e 0xd843844b359466)) (q (w 0xd644f083c10e2a 0x184433a84051196 0xb8c19485f50bf2 0x12fc37d87111512) (w 0xb1c16783350986 0xd24383803f06a2 0x2ccc25b853d0822 0x1c1455784b70a7a))) (q (q (w 0x138a1a4c4b70e1e 0x15444e6448b8916 0x15b2308c03f0beb 0x138c2a88137066a) (w 0x92c0c187010d66 0x12140c585330a6a 0x26f2465c03f0822 0x18a4384816b0b8a)) (q (w 0x130c2238a7f0df6 0x138c2a88137096a 0x60c38086b30dfa 0x1214119824b048a) (w 0x20941e5803f0822 0x211a4dec7050e1e 0x1c0409c833d0aa2 0x130459787070d22))))) (q (q (q (q (w 0x26f4296853509c6 0x1c1446583cb104a 0x232e01f84850e1e 0x1c1c53086090e15) (w 0x1c4438a83cb0982 0x26f625a8a7f0e12 0xa941ac83c10e11 0x5ac23a84eb053e)) (q (w 0x1c1c427855911b6 0x130433a86830df6 0xfc2a887150986 0x141412287010dfa) (w 0x12fc0c5853309fa 0x144429546fb890a 0x1c1459a853a939b 0x14444e684830e1e))) (q (q (w 0x27f237dc6fb15fa 0x1c3c3828483166a 0xf2c30849cd8df6 0x92435987010822) (w 0x2bf24fec5110a5a 0x273437d89fd1196 0x138c25389bc9197 0xfc25f870f0e0a)) (q (w 0x26f4270853c937b 0x26f629d85050a1e 0x26f416784df155d 0x273437d870f0e0a) (w 0xb8c38546fb9196 0x26f61a8829c9197 0xada2fbc5f708dd 0x27361c28a39000a)))) (q (q (q (w 0x207a4fec1910929 0x223c0dc4b338bf2 0x2cd60e0807c911f 0x150259bc5330e2d) (w 0x13042444b399466 0x154411a896c9677 0x214433a4b3d826e 0xf4c36a4851889e)) (q (w 0xf7c36346d587a2 0x2d061ef86b2967f 0x834279809d040d 0x1b5459f87ec9687) (w 0x1b141e987d08dab 0x23064608882967f 0x2d161e082cb139d 0x8bc1148099040d))) (q (q (w 0xf2c29986d4968f 0x4c409c86909693 0x19442088ab89697 0x2d3605181009573) (w 0x1b725a7c0610ee1 0x9245a64b518842 0xa143374b53942a 0x28961418a248cdf)) (q (w 0x279a420c3bb1081 0x2d2c57449e788c2 0x114e141845295d3 0x2b9a37cc0110df1) (w 0x10cc3b14ae78872 0x27fe06b89fe8ec7 0x296a31ac4350c69 0x10d452b4a5b859e)))))) (q (q (q (q (q (w 0x29f621c8a7c94af 0x28ba4a2c4391289 0x52456544318862 0x2b2e2a68b28945f) (w 0x21ba594c5471659 0x9ec2fe486f8012 0x16be14d85ae8bfb 0x1a1a558c2831561)) (q (w 0x24043294687886a 0x2bce0a28af28ca7 0x2c8256ec29b15b9 0x58459c4b2191d2) (w 0x21562a38854965b 0xa9a59cc16316a5 0x153433f42a7886e 0x2aee0a18aba8cff))) (q (q (w 0x22b223ec45908f9 0x10dc2d648ad8872 0x10e621c87be8b5b 0x37a2f8c43b0be1) (w 0x1be206ec0dd000a 0x15344db40df82ca 0x1efe21989748df3 0x2b2a4bac3e70811)) (q (w 0x153c4fb49b7885e 0x19fe217867e93ef 0x18224d3c435134d 0x153c41a4609886e) (w 0x2b2e21b8570906b 0x12f24dfc547137d 0x1641954b53834e 0x2d5621682a5067a)))) (q (q (q (w 0x2bda5abc5b703d9 0xb450b4af78f22 0x2d660bb8a74942f 0x11ca5adc44f08e1) (w 0x140bc4b5d854a 0xadc1e34b5f840e 0x2d8e19d832a96c3 0x178a4d9c2a31365)) (q (w 0x8a2039c07300e2 0xb8c24c41f383e6 0x5c42c7859a96cb 0x166e069822a82e3) (w 0x13aa5b3c4b70a79 0x25445564b6986c2 0x440a84951896e 0x2dae22f8007001a))) (q (q (w 0x52a5b6c1f101bd 0x2d43b14b6f8022 0x2dce23c851e96e3 0x272a5bac37709e9) (w 0x2db412f4b7786ee 0x129622a84a496f3 0x7f453180330455 0x5d45b6822a96f7)) (q (w 0x7ec12d4b7d8066 0x230c164896696ff 0x144a164c3c30792 0x1d3e58e8aff0e9e) (w 0x259e287839f0a5d 0x2e06017802d045d 0x2e0e16882cf0a65 0x1aca5c2c2b10665))))) (q (q (q (q (w 0x15642764b8781a6 0x2e2e0e386909713 0x964ed802502e1 0x3541154b8d88e2) (w 0x2e460f8874e971f 0x1c1a5c9c0d7045d 0x2dc2aa4b95854a 0x87211cc23907aa)) (q (w 0x1c0a6455583ce 0x1c3984b978022 0x2e663eb8011001a 0x1baa5cdc16b0ee1) (w 0x19740da4b9d820e 0x1414296465d89da 0x27f433e821a973f 0x19f60f3844f02d6))) (q (q (w 0x1204183838f0c79 0x126427884ed0582 0x64433e847108ea 0x1704322884f089e) (w 0x79c10d85bd0ab2 0x149c55645bd82d6 0xfc26180648b83 0x30c05986c68c7b)) (q (w 0x1da40c8877a8cfb 0x2e8e2a4856c9743 0x2e962a483df1349 0x1b4a5d3c03f0d7a) (w 0x211a5d2c03f174a 0x41c36b4ba98a92 0x1bfc05a878a9757 0x2d43b94bad8d7a)))) (q (q (q (w 0x2bd233ec67d0d76 0x1543474af58022 0x2b1e5638544975f 0x1c425d8c16b0f01) (w 0x41c38a4bb3820e 0x25ac164840a976b 0xb5440b4bb786ee 0xb3c40b4bb98596)) (q (w 0x18441e4bbb858e 0x1841964bbd936e 0x30c10f4bbf854a 0x11c427e89889783) (w 0x15a44b0851f10ee 0x15ac23849899066 0x2f0e0f282208ad7 0x23325e2c45d0b2d))) (q (q (w 0xfc4344bc78a22 0x70c02a88309793 0x29ee27e8a7a9063 0x118623284610a55) (w 0x206e4ab881b0f55 0x6e4438816b0ef5 0x2f2e0c181dc92af 0x1fc03d818503b9)) (q (w 0x25b611b896c979b 0x2f3e124824b1731 0x1c224b9c15f12e5 0xf5c55b4bd180aa) (w 0x6d255bc5230a3e 0xf6c4dd4bd3832a 0x2f56067822e9377 0x212a5ebc4e5168d))))))) (q (q (q (q (q (q (w 0x41c3f04bd987ae 0x26941ca883a97b7 0x2f762b385e507ae 0x2ada5c6c4791719) (w 0x191424a4bdf8ce2 0x2f8e05f855297c3 0x221c26c8a1d0891 0x174e2e985d50cae)) (q (w 0x278429d831b1429 0x8cc45a85050a5e 0x7241a285d304e6 0x1a8c2a884c30fd2) (w 0x1edc3f2813b007e 0x10845ed45d38f42 0x43a5f2c53b17b7 0x2840704be78142))) (q (q (w 0x174c5ed811497d3 0x174e37487090f16 0x14143f686d51085 0x15445f2803f09fa) (w 0x1e8436382350f16 0x1ba42e987090ee6 0x2f961c785028ba7 0xd64083840b0fc1)) (q (w 0x13f4341855909de 0x1dcc3f581e70a76 0xfc3c587a10aa2 0x29722e9c5d30e12) (w 0x2f6c3744a5d89fa 0x4c4384878b0ba6 0x2dca2e9c7a10e12 0x12cc4f04bdb8a8e)))) (q (q (q (w 0x11d4160848097d7 0x40c2a94bed88e2 0x2f8a5f8c55f17df 0x11442384be38172) (w 0x2fd6098870897e7 0x2f962768be509e1 0x94c0dd801b130d 0x1f8c3da8877043e)) (q (w 0x1ed44c34bf78e66 0x16fa4c3c7330fc6 0x5a42cb898705de 0x15142b785c517ee) (w 0x1e843f688b50aa2 0x1dcc2e98759007e 0x1ed43f187330f16 0x285459e86c685df))) (q (q (w 0x11dc3f4852b038a 0x11343278471095e 0x108c21284210d3e 0x1f9428289e1136a) (w 0x1b1e0b5803f0f6e 0x2b2413582570369 0x17144b086c70fd6 0x5ac2a286850ade)) (q (w 0xbbc3748551007e 0x1d643b9878b0f42 0x1d1c4a942ef8ba6 0x158a2e9c293052e) (w 0x27410146c780b6 0x1dce33e87088e8f 0x6da45ac6c70b2d 0x9142da486b90d6))))) (q (q (q (q (w 0x183c1f045b58482 0xd3c4de43e18b26 0x183e22784f08b27 0x2f7a4c3c1c1164d) (w 0x32c44149bd8aa2 0x25842278b8c97bf 0x11e42b88685137a 0xbbc10a87330fc6)) (q (w 0x61a4dec7ed0aa2 0x61e45d8b9f05aa 0x2e7c4da82d51465 0xb542974b8d9176) (w 0x2fde4ea85110912 0x2fe60af85111639 0x147c29183930a01 0x2f465e886a28a03))) (q (q (w 0xc1c51bca370959 0x2f725fdc9fd0932 0x2f76439833f0686 0x4525fec3070959) (w 0x19c45ee4bff8276 0x2f760e285510ae2 0x14145c68aad0b69 0x2fea2dac7b70fca)) (q (w 0x1fac22786830c82 0x1ccc3f186e90b6a 0x1e2c0c884cd05de 0x7ac3368be48b6b) (w 0x6d455d85671803 0x1a0c33a85591136 0x1f8c3da87eb089e 0x1a7a601c1910e66)))) (q (q (q (w 0x14142e989b50842 0x193c3748c030ba7 0x71428a87b70fca 0x1262601c7e70fd2) (w 0x301622786830c82 0xcec2b88ab90ad9 0x1d643f487d1038a 0x154426384bf098a)) (q (w 0x15c413588729573 0x1fa43e889bd0676 0x15443ac84c30992 0x845f749bd8fda) (w 0x226c03081bb0b1a 0x157c3848c078cea 0x2f743f484c10fa2 0xfc39987e30f6a))) (q (q (w 0x1e2c0c887ed0aa2 0xfc55c87e7137a 0x1edc3f285d2937b 0x129c37c85e48ba7) (w 0xe44522853d0ace 0x211c32886410822 0x15c422786830ada 0x1ccc3f187b50fd6)) (q (w 0x174c3744bdd8aa2 0x1fa43e8833b17ba 0x1f9c261866f0992 0x1e844de803f1572) (w 0x2f7631f8bec8ba7 0x16d46014c098ace 0x174c3ac87e70f16 0x154401f8ab9137a)))))) (q (q (q (q (q (w 0x16d63d08bf50f42 0x19622e9c1ff151d 0x5cc5a3465985c6 0x26f62888b468eb3) (w 0x1b72547c23f1699 0x16dc0f74ab9846e 0x16de0e1891e83df 0xeda41ec83d0895)) (q (w 0x7ba5a6c27704f6 0xcca0f7c147011e 0xa9448e4c03853e 0x303602180fc9817) (w 0x14ca086c05d0219 0x1632607c29d090e 0x3046380806515e2 0x1aaa53dca7b09dd))) (q (q (w 0x2c2e58586a10676 0xd14609c3d11025 0xfca60ac449088e 0x14bc296839f05aa) (w 0x2d3e5a786fc982f 0x299e48a8a670d75 0x245648a895b0d7d 0xea433e80b70d65)) (q (w 0x3066030812292b7 0x345cb4c1b816a 0x9242974b9782ca 0x141434f4c1d8a22) (w 0x28cc395829c983f 0x22ce0b588b29843 0x308e0eb81d901bd 0x269430583ff0765)))) (q (q (q (w 0x201457a43ff90d2 0x13c25089dc95eb 0x27460e289d093bb 0x1a6a612c14b0451) (w 0x26da613c79f00b2 0x26da312c9d10c4a 0x219a3afc33b0ebe 0x99a444c9b71112)) (q (w 0x14ca614c6f70e1a 0x269c3e041db83b6 0x1e82615c27b0f72 0x238c1174c2d8aa2) (w 0x30be19b884a91c7 0xc8420280910aa5 0x2e7436f432180be 0x5ac4478aa2880b))) (q (q (w 0x30c60838700911f 0x2ac4714c338f46 0x1a92471c58d0a8a 0x1544714c35820e) (w 0x1e3c390826691c7 0x30e619a8838986f 0x147261dc4211451 0x8ba61ec45d08b2)) (q (w 0x6da61fc1670466 0x30fc1394c4184ae 0x30cc3c14c3f8372 0x1f8406187749867) (w 0x118c2598b6a9887 0x4142ed4c4593c2 0x31261288266988f 0x99a625c03d00f1))))) (q (q (q (q (w 0x442626c7e30e66 0xc6c08a4c4f9466 0x314602280828637 0x3092629c0a301ed) (w 0x5fc1174c25829e 0x315e08387f898ab 0x99a48bc917101d 0x2fca62cc7d50e5e)) (q (w 0x90c54a4bf38b2a 0x1c743bb8c48952b 0x1ffc3a082669893 0x15e40644c5b84a2) (w 0x15e640182668193 0x301a62ec0bf17e1 0x4c42a8855f04ae 0x152c0e2896c980f))) (q (q (w 0x33c06585e298bf 0x924284852e98c3 0x2d760b58b5c8a13 0x154411b83d10a45) (w 0x3196152847498c7 0x1f7a55ccab90de9 0x3ea633c771046e 0x108429e4c69814a)) (q (w 0xf3c19c884698d7 0x1c008860098db 0xd842784c6f801a 0x11403d4c7183ce) (w 0x2b06560853c98e7 0x21ea0bfc17f0d25 0x1a4e27a84f7013a 0x3fa63ac0f300f1)))) (q (q (q (w 0x16bc6074c5598aa 0x5b41ae85da981f 0x21441d882df0672 0xf445df8aa314fa) (w 0x181c33a85f9054a 0x41c3c142df8d0a 0xed263cc1fd18ef 0x2e5a4d9c3b31366)) (q (w 0x5ac5ad4c7b834a 0x31fe083870698fb 0x2c72640c12f0d1d 0x2e2c3894c8382be) (w 0x1e540c8880a9717 0x321e1e583c4990b 0x293e0698a4f0b35 0x1e5a640cc810dad))) (q (q (w 0x18437f4c89976a 0x2b0c3ca4c8b8f12 0x2e765ce86d69587 0x1e4188804506a5) (w 0xf4437a431180fe 0x304e60987e8991b 0x1e62647c44f13f9 0x143458e4c9198ae)) (q (w 0x4dc3d5450d82be 0x4ac35f4c938da2 0x4dc3594c958262 0x41c3594c978262) (w 0x326e36486bd1933 0xffe1e980b507fd 0x327636b812b0d61 0x1f7a637c80118dd)))))))) (q (q (q (q (q (q (q (w 0x1a6264fc6c507be 0x41c3fa4c35986a 0x1e62651c7951943 0x41c3e94ca587be) (w 0x1e8a654c789194f 0x2ac6084c7798ee 0x27b612089ec9957 0x392652cca50d79)) (q (w 0xcec414403b8076 0x3962238449193e 0x4d609781350d65 0x4d4348812b0d19) (w 0x32b606f88c4826b 0x2cea657caa90d3d 0x32c65cf88bb05aa 0x22ec554848707e5))) (q (q (w 0xe541fb4cb3973e 0x21541a183091066 0x2ea44d2868508f2 0x25460af8950996b) (w 0x102c12f8add0ea1 0xcec42347518842 0x32de08b840495bb 0x32e609180551869)) (q (w 0x32ee3ee833d0d59 0x1e2463fcc7f0fa5 0x29d401b8a10997b 0xcec41e4cbf8e5a) (w 0x187c19e8580907b 0x5940038b6e8b03 0x15c44814165801a 0x1846538c8a9207)))) (q (q (q (w 0x210427a4b6f8246 0x2c82420c5051176 0x23945db4ca78a0a 0x11e44814cc186ee) (w 0x331610682069987 0xcec2258acb0c3d 0x331e30587629597 0x5e2491c4791245)) (q (w 0x11e442c4179806e 0x274c5af8b4690b3 0x332655d8ac696bf 0x25e23b0c1c70ec1) (w 0x6444a54979889e 0xa0417a8c249297 0x1b441e987e89997 0x1a341e986a2999b))) (q (q (w 0x1fc1698048999f 0x1643ef42d380f2 0x6ac40d4cd18d5e 0x2f160a18bc49037) (w 0x2a8a4adc21512b5 0x10d45884aa3886e 0x2efe21b8bbe9623 0x26ea433c54f10cd)) (q (w 0x151c59549bb885e 0x248e2a389229657 0x20c221bc4371835 0x116c51b4831825a) (w 0xfb648083ec946f 0x2222217c42f1779 0x10ec55248898aa2 0x10b62168c148877))))) (q (q (q (q (w 0x26ca190c4350641 0x30f41fb44338866 0x10d62a489ba87ef 0x27423afc54d0ebd) (w 0x152c2db49b38a9e 0x25b62a5896c8b6f 0x31d22a7c54f0c49 0xa5c52f462581e2)) (q (w 0x26ee58a83830732 0x9dc3e487bf0f69 0x297e27e8b1c93a3 0x68a552cccb0819) (w 0x119c28e4bbd834a 0x306e14184f4982b 0x64464281c70d51 0x331e663886898eb))) (q (q (w 0x1e2a5a6cb4d0f69 0xa3c4f4478b87a2 0xa7c50149e984fe 0x2d1c0bd8b5e9407) (w 0xf7c1a2868c82f7 0x1d660ad87589997 0x1e624fdc9fb13a5 0x2b42b24cd38f16)) (q (w 0x234266bc0b119ab 0x11d266cc29f02ce 0xd6414f84f112e2 0x1c2a4b8c3c3078e) (w 0xa0c4f44bab9756 0x113c4b8428d851a 0x2e3e0ff8b8e93d3 0x2a8a66dc0d5117d)))) (q (q (q (w 0x8ec41a4cdd8676 0x325464b870099bf 0x1e0c09b86bc992b 0x7f44c1898a992f) (w 0x300e19a8c0299c3 0x338e0fd80d51309 0x27a2672c0d31181 0xed42da49e981a6)) (q (w 0x212a673c0ab01a6 0x20844118855072a 0x27453a4ce988f2 0x260c5464ceb8462) (w 0x234c47c87269307 0x33b647c8600951b 0xefc45b834b0665 0x1a417a840f081a))) (q (q (w 0xd0c02d8c4699df 0x2ea42c684ff082a 0x3032623c855134a 0x6645bc4c0d8486) (w 0x6643a74b7984c2 0x7c40fe814f1336 0x1e74130825f03f6 0x1d8411d868c99e3)) (q (w 0x33ba679c479106a 0x160c0914cef801e 0xcec03088730b07 0x311c3694cf5838a) (w 0x1b2436086b50d96 0x10444a18b28988f 0x21544d2865109fa 0x1ad436582669287)))))) (q (q (q (q (q (w 0x19412888350476 0xab42374cf799e2 0x258402d844f067e 0x1a142c686cf10e6) (w 0x714369899b0ae2 0x264c3598cf50d96 0xf6c1eb83df07a2 0x1542c14cf98156)) (q (w 0x714665868d10e6 0x2d4c29f458387be 0x266c1cc853f84c2 0x21ca1fcc3f9070a) (w 0xcec030832b0be6 0xfe41b78897193e 0x1b3436181c50d66 0xf1c14f83c307be))) (q (q (w 0x261433c83cb0daa 0x1adc67c8ce10786 0xf7c36a847919c6 0x33c40328cf70796) (w 0x331c38543f9992a 0x2e422f9c7150e12 0x98412f81a10332 0x662361c9930333)) (q (w 0x331c3e5419999c2 0x98412f814d03fa 0x5342a18264998f 0x220c66387391202) (w 0x99605580d30196 0x331c2b78121036d 0x7ec46087390a8a 0x30a4130825f031e)))) (q (q (q (w 0x99403281c504a2 0x97c0fd814c84cb 0x994480854384c2 0x9961fc8cf10d86) (w 0x1d3a361c5711285 0x2de44cd815b02b2 0x66406989930fca 0x66613283d107f2)) (q (w 0x90c62a8c0d027d 0x250e0698bde827f 0x250c46080130a85 0x9941e883f90332) (w 0x18416f419998b6 0x1e7c208885c84cb 0xfe656589a505bf 0x8ec36586c11969))) (q (q (w 0x2bc441e485d906a 0x41c3d18cef0f3e 0x11e41ef87610d36 0x1e9c3c186bf0e02) (w 0x311c35947618156 0x20d442e823b09ca 0x329464c8b0e907b 0x20f641e83df10bb)) (q (w 0x1acc6778cf50d89 0x33cc41a823b0d9a 0x33bc64f48358156 0x1b34359858319ea) (w 0x20f441a80ab07be 0x66403280db0ec2 0x1e8a2c1c0ab0016 0x1e0c380810707f2))))) (q (q (q (q (w 0xf4436143f987a2 0xd6420886208ec3 0xfe2310c40f081a 0x160c06985b50ec2) (w 0x212a1fcc19900ca 0xcfc410882308b6 0x194443989611652 0x11e40e285710d0a)) (q (w 0x160e36183d707b6 0x1143b0ca330229 0x160c619483580f6 0xb7a41ec19900ca) (w 0x2d8a16fc9a515ba 0x21a4578879f0bf6 0xf1c1b7829f112e 0xf2c1e885b50786))) (q (q (w 0xb7e00787a705be 0xf0c1e38377197d 0x1b0c1e583d10b6a 0xfe441e82df00ca) (w 0xa7216fc19900ca 0xd2c1a38a3311de 0xfe60078069106a 0xfe4383833b10b1)) (q (w 0x325457486d70e1e 0x30cc361c1c50262 0x216241ac12500ca 0x134188833b0382) (w 0x10841fc840d0f3e 0x1e9c64a8ae90dc2 0x4943618835024a 0xb7e0cc806505be)))) (q (q (q (w 0xb6c179894b0f51 0x111c65a8411081a 0x15c430f87a50f36 0x22fa188c6830c82) (w 0xf7c2da86bf01a6 0x1e7a1fcc3cb07a2 0x1e8c1fc831115ba 0x1e0c0328701020e)) (q (w 0x11462743118e4e 0x32545f386e087f3 0x6643938311024a 0x4ec07b431185be) (w 0x160c03240f78142 0x2841fc45838622 0x1c3c36b80cb01ee 0x178c0098c9515d2))) (q (q (w 0x11e409289030466 0x160c09888590886 0x19416f8311038a 0xf441e185b485bf) (w 0xecc2da43118796 0x6ec236832c87f3 0x32143ed849900c2 0xb6c17c82f51016)) (q (w 0x1b0e21086f08b07 0x328c2c18835881a 0x17ec2b786410e26 0x19443485450d06) (w 0x30122c1c2df0332 0x1f6c262880b190a 0xdf42da8811177e 0x103420582db06f2))))))) (q (q (q (q (q (q (w 0x21a42fd89a50822 0x250c1bc8310907b 0x20f41e888291826 0x20f630088530e26) (w 0xdf4361c6c30815 0x160c41e48539022 0x66616f819900ca 0x6642c1c1310e25)) (q (w 0x33a20ccc2df0f56 0x19c461e868512c2 0x269419f83430ae2 0x34c58642df9752) (w 0x2176069885c907b 0x8bc2728233156d 0x276c0b3845714ea 0xa7c23c882311a2))) (q (q (w 0x16d442e88bf878e 0xb7c1e583d107be 0x25842b886710016 0x113c4d748c18d0a) (w 0xddc36786d311df 0x102c16d82f906b2 0x20f46528421081a 0x1a0c2ac864101a6)) (q (w 0x19c400588bf1297 0xf2c34289610ae2 0xb7c1e885b507be 0x22fe0cc88d31182) (w 0x150a460c7b70a85 0xb7c1e888c1051a 0xf1c66c8cea9183 0x2ade06a8a3b0622)))) (q (q (q (w 0x2adc565cce50d6d 0xf2c1e883df0b6a 0xb7e342896105be 0x210a55bc0c117dd) (w 0x230416f4b0d8476 0x38c12742df917e 0x2b2c612815502ae 0x1b5a0aac3a9051a)) (q (w 0x178a0abc6e10262 0x2a34469828d8262 0x4940878156917f 0x2306103820b021f) (w 0xecc2f98131119d 0x4c438345f387a2 0xd6449c48cf8f3e 0x8ac05583b30be6))) (q (q (w 0x16d41e881571182 0x111452289be8be7 0xfdc27a833f089a 0xecc1518359071e) (w 0x30f423c80ab19ce 0x230627284fd07a2 0x13d434f8ab318d1 0x59c238844d109a)) (q (w 0x32542f988c1045e 0x194430f812502ae 0x21a430585710ce2 0x258441086830c82) (w 0x330c11984790d0a 0x16d41e8885509fa 0x20863d387608be7 0x2084098870f0ec1))))) (q (q (q (q (w 0x11cc14f83c707d2 0x34c0ab812502ce 0x21e415b4761992a 0x136c0e0807f0992) (w 0x330c1e58443078e 0x34c3b0822f0466 0x1a1432889610be6 0x3c45f84790ae2)) (q (w 0x4945748067192a 0xa3614687268be7 0x23ac62745f38be6 0x8cc07b80fb008a) (w 0x4c2da83d11986 0x1d8411748218142 0x213664a80cb0026 0xf2c1888a3b19d5))) (q (q (w 0x21341198cc30ec2 0x11e434289611042 0x32c0ab8ae90026 0x2c2a18125192a) (w 0xb7c0cc85f30026 0xe5458686d085bf 0xc24191861919ce 0x1f143d589a51752)) (q (w 0x10d4434860b0ffe 0x304a2f9c5710c3e 0x1f6c2f983df1296 0x1fd4210840d05ea) (w 0x2ac09181070de2 0x1e54434858b0e26 0x8ec23e89028be7 0x20864698ca28ec3)))) (q (q (q (w 0x8ec368813b18e5 0xe241ca829d1086 0x2c2c21a86f10c32 0x13417a82f10fb6) (w 0x104419a8309081a 0x1ffc3e289a51752 0x15c430f800f1002 0x131c40542f187f6)) (q (w 0x2edc4088971089e 0x208417883cb1826 0x15644b088d30be6 0x20043d586830d0a) (w 0xb7c67642f18e26 0xbcc477880a8be7 0x20441d882a50fb6 0xd641bc837d0fd2))) (q (q (w 0x3284206840b05b6 0x21a430589a50822 0x208634185590c82 0x250c18883791941) (w 0x20841e888291826 0xbc42f987950c02 0x160c0cc82df0e26 0x2f920ccc2df0f56)) (q (w 0x203c22782df94d2 0x78c0fe81a1102a 0x1a0c2ac825f04c2 0x1f3c2a188070e92) (w 0x12642368ac685e3 0x1f7c4078917103e 0x103416d82f505f2 0x190437a882f0842)))))) (q (q (q (q (q (w 0x71443486830bf6 0xbc43d788130ece 0x245c602446d8332 0x24643ef82f3101e) (w 0xb6c1bc88150fda 0x1084206840b0c6e 0x17ec37a882d0ff2 0xbc4236861d10d2)) (q (w 0x234c236c1991026 0x17cc3e785428be7 0x66441785f38332 0x207e264846c8c6f) (w 0x31b415288b10c31 0x26dc1c888690bf6 0x208656e85710c3e 0xddc40789791029))) (q (q (w 0x16d4206840b05f2 0x1f7c4db84111042 0x156431b83fb103e 0x15c4341861f0c82) (w 0x17cc40988070f9a 0x108437a42f98332 0x207c41087de9053 0x1f343f6863707f6)) (q (w 0x18de0cc8813100e 0x5cc10780f5049d 0x2e3c51d8231013e 0x27e06a81ff06f6) (w 0xde41e482af1495 0x202438b81070ff2 0x26a207ac0d50f9e 0xcac21482bb00ba)))) (q (q (q (w 0x28e414f82b70e2e 0xdcc1e583910ff2 0xcec56e89b706f2 0x17ec07a87df11ae) (w 0x27c2b888690c3e 0x1874042863701aa 0x11b42f9879905f2 0x66440988070e92)) (q (w 0x3d6414840c813f 0x27c17cc1310e2d 0x45a04fc1990f5e 0x1f720ccc513074e) (w 0x1cec4794373854a 0x11b626087068853 0x1c2438a83d10d0e 0x144e04f89930e16))) (q (q (w 0xe14149839716c1 0x25c425f88da8be7 0xf2c1ef86b301a6 0x1a144d2896111ea) (w 0x66230ec715013e 0x6665bc853b02b6 0x1c3c30e84110dae 0x13c2289c9930a26)) (q (w 0x159430ec1470292 0x30405d82a30bca 0x18de1b087630f7e 0x10040c784a7092d) (w 0x18dc40682610a7a 0x1a0c32088f50c16 0x10443428833187a 0x221c22384150826))))) (q (q (q (q (w 0x63c319473b90d2 0x113c130853d0c67 0x104439d87eb0fce 0x221c305844713a2) (w 0x1cee341864110d2 0x9840ad863315fd 0x207e227880996f2 0xf443f287eb0fce)) (q (w 0x264c34186410e76 0x208609d807e8e77 0x1cee289899b0e75 0x1ee413284c10fa5) (w 0x1f843f987370fde 0x1d6e469875a84cb 0x1cec3fb899b04ca 0x996289809f1326))) (q (q (w 0x1b9c39dc2e31431 0x1044379844f0982 0x1ac44f486f29053 0x20a44d283cb07be) (w 0x1bbc4b088f50c82 0x27c4cd86850d06 0x207c3d4482984ca 0x238a416c7a70f5a)) (q (w 0x21360e184290466 0x113c404c8ab1011 0x66245fc6830c82 0x662460c4110ffa) (w 0x104446088bf100a 0x227440f4199934a 0x1aa441086ce903f 0x2bfc26f84e1103e)))) (q (q (q (w 0x98412f804b03e2 0x21341ef86830c82 0xe741cc811689c3 0x1b4c06983c3070a) (w 0xf7c41684e10016 0x1a0c32081990796 0x994289809f00ca 0x264c4cd88d31052)) (q (w 0x25c434a88d68333 0x1fdc3e9843b0156 0x266c377844f0982 0x25843fb800b013e) (w 0x202240fc68511ea 0x138422789a50822 0x19043fb809f0fe6 0x66440f87a30d06))) (q (q (w 0x1d6c4cd851304ca 0x260a0ccc9930332 0x338c0aa426583f6 0x13c415e85b889c3) (w 0x16e61b0860e8a27 0x1edc3e187cb03c6 0x23d4270854304be 0x27c25f81990d0a)) (q (w 0x1ea23adc09f0986 0x1d6a404c7ad10a2 0x23e439c475b9326 0xed20ccc75b0332) (w 0x2844055876306e6 0x18dc38343738982 0x2c1b9463794ae 0x16d41e888690c16)))))))))) (q (q (q (q (w 0x1d821b9c09f0332 0x2dbc64d86f70e06 0x21a42c580651822 0x104c05580d30982) (w 0x28443adc9a5082a 0x28423b0c09f0016 0xdcc3b083df10ba 0x235a1b9c1990016)) (q (w 0x12fc04f45f38be6 0x207e261809e8ec3 0x322c196437386e6 0x1e4c3c482a505c6) (w 0x31b423e83f69043 0x41c38186f70e0e 0x105420986851066 0x130441083d1134a))) (q (q (w 0x16d443485fb09ca 0x10044a6482180ca 0x235a414c4110322 0x1d6c26089851632) (w 0x1d6e4d28411013e 0x1d6a414c8291765 0x10f4588475b8332 0x1e4c2608789134e)) (q (w 0x1c42416c8690bf6 0x41c426c707134e 0xa7c41684c11052 0x217418883c706b2) (w 0xdcc41083cb07be 0x1943418641013e 0xdcc410875b0332 0x27c2618199013e)))) (q (q (q (w 0x144c3df43738ec2 0x23d4434860b06c2 0x130446b45138d0a 0x16d43adc0d50e5a) (w 0x112c20984150a26 0x15c430f8215088e 0x113c04287850f1e 0x25c2289c09f0f26)) (q (w 0xf2c1ef8cd310ba 0x1a1447a89610a26 0x1e5c3c9844f0e46 0x130431b8bb48a27) (w 0x19c461e868511ea 0x187c22384150826 0x182c4e885b50ae2 0x27c1b9851310d2))) (q (w 0x1d6c0aa45138332 0x144e04f83730a26 0x21741e38cbf0621 0xf2c1e883df0b6a) (w 0x289c1990a26 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(18,7261402253752649268110111027814434),(21,7674741838960152158350),(29,46528334626506628352309383695607922694),(31,95),(50,11677712430),(57,932341339932188702),(73,1117020815256895700),(74,116560246309013),(79,9150666025084814098526),(100,118477903405421912725274630),(110,117659959230615),(111,1026919683100868776),(114,7140022271288023457899419649409056),(122,136354140340344),(123,55616380669045303061651592),(133,2435231445201759387654),(134,222853085791537283609869303823),(135,1212449),(154,10201727009),(159,65288746528715062331490452),(160,80273610948643),(165,873790146729820294),(166,873792345753075846),(167,873796743799586950),(168,124804368777350),(169,26911473698),(170,9150553435094935224454),(171,1277985),(178,1026919682631073959),(184,3689592034413173293062),(188,109413085282471),(189,73146875104243433854083246),(191,11678310537),(195,1121529913985663153),(197,136905573990569),(201,163831125229611),(202,163834346553387),(204,5030577380086776869806392883265568),(209,1053937981860438154),(229,4132521059414798778384),(237,75264192533135705326846096),(239,131953275027600),(240,128650578780224),(246,1378133375436873746),(247,513446645296685062),(249,828762948898177171),(252,1121529913046163637),(257,837769598330101906),(258,1089971177462849682),(259,1089973376486105234),(264,15839207605),(284,38690090808156164995727385),(286,4427668968992734986264),(306,6899906537966760255622),(307,6711361570),(314,80273610948675),(325,316949224232488240312916312096),(326,80273610948641),(339,103375480398456633684475911),(342,247614002861602096447494873094),(347,113263121064070),(348,117661167575174),(356,8412710711340798935190),(361,53198934889711963091353734),(366,2028466291749516073564784185065478),(367,111830066050899828258783266),(368,995415378108162204),(370,3689754181594428039202),(371,1783483732595408971),(375,117660227911766),(376,74960300722622983882866782),(380,136347495440417),(381,981897982156300426),(382,1053955576194228362),(383,1053962173263995018),(392,945858186396508249),(397,130305886519453),(400,64640729236572871077548868048787881999),(407,8412701704141745488066),(420,132505178316830),(436,12470404365078758055954),(437,972895730301067417),(438,12470512453668838203410),(441,41210489887754057619155167379597254688),(447,1089990970954121427),(448,981902380739747986),(449,1089988771796639890),(450,1089990970819895442),(451,1089990970954113170),(496,2434136767347830231678982132613144),(502,1026941125121343645),(506,136354006220952),(507,62476312249936261170533370821792563266),(508,103371053621235555769139222),(511,38689094625429387980562457),(514,119859250954271),(516,8929206035155875651785),(532,38689094508318756245340177),(533,170980635361318),(534,871584749912737487254077046801),(535,34155548960833047976206358),(536,28723126303),(537,6936831699963037776089677675282438),(538,1585333594590093344),(539,86441406191725022686732313),(540,1012721393541574235948188950542),(541,4722722293080878473238),(552,194621209395299),(553,1026942225236975816),(554,1982691),(560,16711983320),(561,1121529913650462902),(566,16173875230),(574,4464584989983174574114),(575,14698561611),(576,1621361844068098120),(580,131957033337000),(581,74962293209714411527602344),(583,1666430276136091730),(594,1090000867967975594),(597,13577853097918277230672),(598,200118633341004),(606,1080994218401956012),(624,74961333758332451249275014),(636,136905506832562),(640,113652751997893262736949304),(641,204517216788564),(644,1121529912375025817),(645,133605831139541),(646,133606770819253),(649,2765621836833317633124094554923523807755591712),(653,911162559004888571988586995760),(671,9003092100538456178875),(673,873801144329126022),(674,28992077918),(679,34156139315207796238442528),(681,1751936541212688390),(682,11437499272096421175318),(683,1769950939722170374),(684,3416435),(685,1787965338231652358),(686,1360117327257264170),(687,26039058466),(688,4206308040657774854162),(689,1823994135250616326),(690,1842008533760098310),(691,27448344610),(692,3449143),(693,170981038243878),(694,576512435524599840),(695,3547439),(696,27717009502),(697,3318025),(699,100059920646177),(700,133048557846562),(702,3514649),(703,3547417),(704,13023824697839591759886),(705,131948912058401),(709,3514655),(710,4722789838828884639758),(711,26374602786),(712,26643038242),(713,8892357580805304238225),(714,3187043),(715,27112800290),(716,12550791341),(717,968375087236792473),(718,3186987),(721,3383599),(724,20335034462),(726,26599578134329822517215302),(727,136905305555157),(729,3186995),(730,14362820694),(731,96718529974000387191210001),(732,13651108587332195508274),(733,3383607),(734,19940752691209069290901817502598619183),(735,4722789852024635015190),(736,1121528814004281517),(738,3547447),(739,1116958682111197208),(740,1531947),(742,80273610948709),(745,1094498968963309715),(747,3547457),(748,14647165200672710262850),(749,247613398103517356855681761286),(750,30226318681666765529038854),(751,3318099),(752,14942313105852063088706),(753,80273610948638),(754,15052993570294320398402),(755,1612342548104814662),(756,1089951383434608754),(757,299616854830487293131156373538),(758,12323415953560109178950),(759,5050894460773731803735194545209366),(760,3813882065300745528671451802935509176373493791),(761,73148055835488382084071558),(762,423388948413816857),(763,184175177777222),(764,3481935),(765,3514703),(766,282280555275775397087943393298),(768,1080944184179867760),(769,1526756559844163590),(770,2892119),(771,3449175),(772,34760602292575703849951311),(773,3514711),(775,1666395091227000882),(776,50583440990233),(777,492728548786953075409384194062),(778,3514715),(780,30226576990133590396829762),(782,203417369329699),(784,542278792683676968798107467798),(786,8006679645647136759950),(787,1053922586415644778),(789,4722762847470307696671),(792,38690090808156715758321702),(793,1630433368712503394),(794,12322906976431727312975),(798,1974318),(800,3416427),(802,3481963),(807,1917155),(809,1026941125591122120),(811,3481969),(812,109411771653779054783848495),(813,1099011914909311159),(814,287236849347309189185243791398),(815,35063092006408789468790858),(817,287236849347507371761057022026),(823,1859759),(825,316949224343168706955740381216),(826,28455207006),(828,136355885244595),(829,1117022464725639347),(830,963870386016215063),(831,62128581705807),(832,2892111),(833,27918336094),(834,28186771550),(835,4722884446860478177359),(836,4722789869618968805446),(837,837771247530205330),(841,9003105606937009922230),(842,1089990971155439762),(847,9003105606939157643476),(859,684627416971264024),(860,990878239953158289),(865,131956093894768),(867,122406174417886809864421391),(874,136353804386393),(877,1121526614914212056),(892,202317723697225),(893,136905372303390),(908,1878064824006098994),(909,34155844131274919848198178),(911,819735405792378934),(913,837749804301860922),(915,80273610948672),(917,16175038669),(918,116010759078035),(920,927821796849270862),(922,14315123807345938333762),(924,981864992377716826),(925,13356433560114186379343),(927,1080994218401956027),(929,16309256405),(931,950361788171845811),(933,133605831123122),(935,9150675063626861543596),(936,1089991520709730461),(938,14697603155),(940,8929061902373466005673),(942,8966135548799832473746),(943,4169432585602442068000),(944,9150643507086677246046),(945,12618090910408166268950),(953,963870386016665623),(965,963872582959571002),(991,12618090910408166268998),(1028,73148645739423995187953702),(1035,1094495120471548102),(1036,200118431989836),(1037,131951059410991),(1038,1504246261309063238),(1039,9150409315508007469150),(1041,24025825315),(1042,1026942225639678146),(1043,11142049619144025038865),(1045,1116994970223075359),(1047,136354073100408),(1048,316941062212147251161759662097),(1049,3449209),(1050,131956093829232),(1051,8412692696941886718105),(1052,1585315452715278367),(1053,1693419988130340952),(1054,9150553435095606419545),(1055,13651581469692323971154),(1056,9187573047676252913815),(1057,4722911482202540408888),(1058,23690477662),(1059,576512435256164384),(1060,131951059673118),(1061,3689727158896883679266),(1062,70729761082525511001456670),(1063,3481959),(1064,4722884455656973713446),(1065,1080984316958097520),(1066,544999334170312792),(1067,1058466873409683663),(1068,4722911480553272901680),(1069,8412670175645416308881),(1070,614084153875655335481233317912),(1071,3547423),(1072,828762948495417479),(1073,490950640211165218),(1074,133603213631658),(1075,11806425149669892284448),(1076,28723642462),(1077,1292559484488859662),(1078,13208693013374449762374),(1079,8412683683694915035271),(1080,11142315338119512449038),(1081,1020099166546584232057572294688),(1082,8965991420966902775942),(1083,11437526296992653131814),(1084,118211527385238),(1085,837771247731761298),(1086,16375980203),(1087,1121523864993988761),(1088,1121530463808848073),(1089,963850593868234838),(1090,55314591967526261657600136),(1091,3514721),(1092,34155548960842945191600160),(1093,1056798),(1094,10201604120),(1095,232759024474062976269467115534),(1096,1278081),(1097,12483305530),(1098,14630789210),(1099,68916852360328629752225986),(1100,14698537165),(1101,3481903),(1102,229),(1103,1396217593001721878),(1104,5235015726),(1105,14765744323),(1106,1697887849535553558),(1107,2629943),(1108,1292563883072208918),(1109,1876188),(1110,26599578080260235488075790),(1111,2547999),(1112,12322848430735546228806),(1113,4722789851474409414670),(1114,30225580672271335293075471),(1115,1026942225773822146),(1116,1117010367546597430),(1117,136905506881720),(1118,1589797059895279630),(1121,14430003350),(1122,136905506963634),(1123,136905507012824),(1124,2744607),(1125,981843547941068830),(1126,2031745),(1127,13825064993),(1128,1612355194635993126),(1129,12550791307),(1130,783706608773414958),(1131,968389382431228038),(1132,128650578780190),(1133,133056611246110),(1134,8080642291464433459334),(1135,1103501219409182857),(1136,1121523865061097589),(1138,16309330130),(1139,16644964481),(1140,16711983288),(1142,842274297670213779),(1143,111838994275035350898917435),(1144,131955691233424),(1146,3449203),(1147,6494024117452704669832),(1148,12550856851),(1149,64987400504012844940984455),(1150,1094498968963571890),(1151,767614105155646682878458511382),(1152,1794243),(1153,4722911475605470642232),(1154,12550873269),(1155,1531955),(1156,34458297014653207179313158),(1157,450396248902615046),(1158,113643749955256794804297784),(1159,11142315338119445266446),(1160,1630414672786972770),(1161,12550594707),(1162,136349642858551),(1163,9150639005139001606187),(1164,1504264403787833418),(1165,14161502355),(1166,1612342547366469679),(1167,96718788480624496352821280),(1168,121510733398094),(1169,1657391190909509649),(1170,13873014463318507454520),(1171,73450582456316567458594962),(1172,968391031765778567),(1173,14698127477),(1174,1802357),(1175,66524279136286),(1176,1103514961828012178),(1177,136352528539703),(1178,8412701701392228221122),(1179,120410953302163),(1180,14698561693),(1181,14765433011),(1182,958557),(1183,30226318681666765529079842),(1184,56220437682920203387068467),(1185,6752197464743073595478),(1186,10551929453568162258958),(1187,14765695187),(1188,1103514963975757970),(1189,337596499963134201621339445051779025936408),(1191,1396146674501828655),(1192,136355684163757),(1193,9187505490382368080066),(1194,1080959577744744497),(1195,91282533276818569756532750),(1196,12550815787),(1197,83568722632727),(1198,972895730905194646),(1199,133605361377482),(1200,3449191),(1201,316949224343213723158590046230),(1202,118211594215559),(1203,136904030462136),(1204,936862535503896711),(1205,14698561741),(1206,4464535439940503601184),(1207,968389382498336903),(1208,916183835901998727114280296546),(1209,136351858401432),(1210,9187568539678377894089),(1211,133605428519127),(1212,13652221038571153154155),(1213,136903694680169),(1214,136903694032953),(1215,833265998635532440),(1216,9187577558973133029576),(1218,824256600021844102),(1219,797207507151290400),(1220,8539496120686536751439464200855590),(1221,1094477526070509718),(1222,15839469781),(1223,783705505234690097),(1224,1094481374629412998),(1225,16308986039),(1226,1094495120471548054),(1227,15772377293),(1228,14765662413),(1229,15772115083),(1230,1121530462063894697),(1231,118211594494102),(1232,6715398548333900587023),(1233,1094498968359362743),(1234,576512435524665376),(1235,4722848418613416312911),(1237,232749654376493142173167042574),(1238,100616656593031),(1239,916185041101089603360561643579),(1240,38688873246482259215908886),(1241,13577312604387052888111),(1242,16712098012),(1243,1585329197416046624),(1244,1657386792527921231),(1245,73148646149317541103812746),(1246,75264672265580160560324774),(1247,61146942257474661108179847882746691650),(1248,67963555842068352477073370509482319890),(1249,16376340693),(1250,824251651682672790),(1251,450396249506594822),(1252,8966104026902922125513),(1253,118761685926023),(1254,599228873441254880666002768072),(1255,7969961829224957935810),(1257,828762948696916136),(1258,136904768413877),(1259,16376307923),(1260,1745107),(1261,1612355194636222534),(1262,130305953980587),(1263,950360688727310483),(1264,16712098028),(1265,136905507045596),(1266,972895731106103367),(1267,131957033336999),(1269,891425031574052343069222174790),(1270,136903694672053),(1271,1121530461929537689),(1272,11437373169657520209951),(1273,136905037258969),(1274,874050957662513207375844466702),(1275,96718234826095207838384153),(1276,101167352135815),(1277,828762948696940718),(1278,13355929156955920621615),(1279,968374537145409671),(1280,1121529912375042229),(1281,118761684787223),(1282,1666466560019808338),(1283,1625835751646314502),(1284,1878064824006230098),(1285,1950089428668301334),(1286,14698619093),(1287,14765744203),(1288,73146875099734884410867846),(1289,120960976576587),(1290,9187505488733100589209),(1291,118211594018951),(1293,9039994588188481601682),(1294,893021),(1295,110025605532102609328504906),(1296,16712040629),(1297,15839371467),(1298,116009685147786),(1299,10738704477),(1300,16175161564),(1301,14697603147),(1302,16443203765),(1303,6643924998),(1304,118207567044679),(1305,1026942224498704541),(1306,972895730904776839),(1307,61579966644258),(1308,8929206035155875692742),(1310,118761684885575),(1311,916177787583101432530488442964),(1312,9039931532844889342146),(1313,4722888963654916227154),(1314,1630361895557636173),(1315,24227119138),(1316,477436539975327778),(1317,1026941125658214594),(1318,1062974871083483330),(1319,534855084556336815274632355976),(1320,13624631435),(1321,1396214294534086678),(1322,133605830910133),(1323,12618090910408166269007),(1324,15772115117),(1325,1089990971021205705),(1326,1666466566462398514),(1327,131957100216437),(1328,599233709292125307270466224332),(1329,1094477526137757862),(1330,8117143919711268569144),(1331,1116992773347090489),(1333,8412710713539151020189),(1334,972895730502123655),(1335,4722875441310759247904),(1336,134156593627341),(1337,13651581526867331268658),(1338,8929061901822569136274),(1339,15089733922307694649350),(1340,1666452823103922226),(1341,111834825621627465345155122),(1342,12618090908207934595091),(1343,9187505488733838868674),(1344,133603213615274),(1345,1666452816124461138),(1346,15772385453),(1347,16711909557),(1348,113259361722383),(1349,2332724718724998253256492586385414),(1351,65288746582760457151651976),(1352,1121523865061089449),(1353,1062978719843696715),(1354,65288746528717261354746001),(1355,1630361895557636170),(1356,14765236257),(1357,120960574972061),(1358,13651113095330338922539),(1359,15772115119),(1360,112443752355270242096283730),(1361,1504250109666910222),(1362,66499000685055179610013830),(1363,8892393620597372199057),(1364,133605831155925),(1365,75264598415571615095644354),(1366,16376537261),(1367,1062974870412394690),(1368,75264598474123358187970760),(1370,981886985562406943),(1371,117571245988261525983584279),(1372,1116992773615525945),(1373,450396249775202322),(1374,7933036814230610911367),(1375,134155050057884),(1376,15839485982),(1377,8855274904080005603375),(1378,20066369570),(1379,4722789847626051567654),(1380,11437499272096421175334),(1382,128107534688406),(1383,73146875099734884410867855),(1384,16175030477),(1385,12550529163),(1386,14698496157),(1387,8080637785668266156178),(1388,120410819158218),(1389,1089991520709853330),(1390,4722875441310490812448),(1391,1121523865128444088),(1392,128107467563142),(1393,119311374540934),(1394,1666395641519890482),(1395,12617969311018801094687),(1396,1179681),(1397,11437765003715889520690),(1398,936845488643383327),(1399,827016489392373914592583696398),(1400,113253993013263),(1401,2435231451799701569542),(1402,1089970077414260850),(1403,837768498281513018),(1404,12550807725),(1405,12550774923),(1406,98967590600734),(1407,136355684122804),(1408,842272098110210078),(1409,98967590600768),(1410,117653046353984),(1411,995415378779332754),(1412,134156123463818),(1415,1117012564556595289),(1416,12322906976431257542726),(1417,8966086007002491936902),(1418,1053962723422486666),(1419,914337389534658694),(1420,136354207522995),(1421,1974499),(1422,134156526633132),(1423,99516541018265),(1424,1121530463741477031),(1425,35737886392352),(1426,3383424),(1427,576496490189815840),(1428,13577348635934797078575),(1429,1657391190910009392),(1430,9003074067446503940253),(1431,1085466478122246174),(1432,65289410570967669760229521),(1433,1914091969341636678),(1434,936828446616649777),(1435,1044953873154768926),(1436,616555801939071663091001532552),(1437,128106997809320),(1438,423374102792110105),(1439,963883580156223566),(1440,83571004612638),(1441,134704335896755),(1442,8597155634079757615298),(1443,8929061902373466046630),(1444,1044952773643403353),(1445,9664208929),(1446,1540348726613663766),(1447,927841582420713487),(1448,121510733201462),(1449,1080994218401956011),(1450,1504250109599539217),(1451,19949416089176351397003270),(1452,73146875099735434166681735),(1453,1612351895698735142),(1454,13208337178971343347759),(1455,73146875104243433854058664),(1458,13355924648408021327914),(1459,16175038637),(1460,13651113095330339184727),(1461,124806650757288),(1462,8412557571359201657000),(1463,5801308950768048489361797980348438),(1464,103367400738063698075312153),(1465,13872528070710125273144),(1466,1099011914909573335),(1467,1094495120471548039),(1468,1026923531659968651),(1469,1094477526137757831),(1470,68915671629080378624761991),(1471,102816619511955),(1472,101167351849095),(1473,136903225057464),(1474,7674777890850203615367),(1475,968374535332282392),(1476,1878064824006230066),(1477,1080943078694838302),(1478,9187573048774153928861),(1480,614091408353126401925044396204),(1481,968375087236694151),(1482,113255536713758),(1483,1026919682631098536),(1484,927840490828922958),(1485,927841584031326247),(1486,14631010363),(1487,136905507012792),(1488,8633913996085943459883),(1489,544987238133006368),(1490,8928908745346887942176),(1491,6862873409089941487648),(1492,544987237864570912),(1493,119857236893726),(1494,963872585039691799),(1495,702640709861367823),(1496,1116992771199459367),(1499,1094500068475199638),(1500,1094502817254269129),(1501,1094495120404390089),(1502,1053939631262097546),(1503,12322816897841237450783),(1504,11437373169657520111647),(1505,11437247068317056942099),(1506,27112939559),(1507,16443154561),(1508,3506304),(1509,1080965627274182828),(1510,72543223806133317556904078),(1511,9187406391946964574286),(1512,963849490866233359),(1513,91284894117785883143168038),(1514,828762947891437703),(1515,6863017558368784269427),(1516,36573695793019427555393570),(1517,1693419988130340920),(1518,15054155518791807418406),(1520,1914089222441812010),(1521,14351864157160289329175),(1522,13726043988680449474610),(1523,87971467567251),(1524,64684246671374755394920582),(1525,136905507037357),(1526,13283268087715690463270),(1527,14351864159359312584710),(1528,3689646084755191750662),(1529,14353179240691906969638),(1530,117653516066849),(1531,9187559513785277784232),(1532,136905305702581),(1533,7342509607433160083541756932866082),(1534,200118633341003),(1535,120956816400529),(1536,123324084731801904668434451),(1537,932356183070220359),(1538,4722884455656973746218),(1539,2028473716971272894259476551712799),(1540,108203288578545141852454946),(1541,13208310157373579124783),(1543,616566683525984441944520458409),(1544,62266099753603487066488854),(1545,1117024663345430617),(1546,113643749955257345298333767),(1547,9187577548526832779416),(1548,86441664446142054620454934),(1549,134156727894211),(1550,136903694655641),(1551,9187573047676253159636),(1552,8892357580804700258461),(1553,8892357563211104788625),(1554,7158165463545855164550),(1555,927820692370874383),(1557,8634058081589755764803),(1558,14362353750),(1559,30226244908205117931012130),(1560,6107430971),(1561,14631256128),(1562,981886983012081680),(1563,1523770),(1564,1585381973705629727),(1565,132506923524253),(1566,1693423836756484184),(1567,53175245572228331539964286925090848782),(1568,1360119526280519694),(1569,8043744286519219970071),(1570,9187573052621639286952),(1572,12550848566),(1573,6493974574008512921735),(1574,14362001466),(1575,8412616124200396234900),(1576,7674750854956036858001),(1577,55617266144289887205113992),(1579,1117012562408857631),(1580,13825065018),(1581,16107659376),(1582,30225580726326075895046167),(1583,36574175430877293685628960),(1584,824242854582894622),(1585,13872496536164938293303),(1586,1612342548507516966),(1587,9150512902143969075257),(1589,15839486109),(1591,1080962878159519856),(1592,111829881506892948957519927),(1593,7674750846159474008206),(1594,594281947880267333963476230187),(1595,119859250200607),(1596,8965941876967049003039),(1597,1026919682966642856),(1598,13208386729564038422575),(1599,119860592492603),(1600,10470162465),(1601,134156526633141),(1602,8855491099955487432747),(1603,968389381894357081),(1604,133053390143579),(1605,927843781712404495),(1606,136349911556183),(1607,13355960682703672008751),(1608,1117012566838542367),(1609,131951596797985),(1610,1245217),(1611,102264782405665),(1614,10470228001),(1615,1117005967486820430),(1617,1080983769819512863),(1619,1121529913985663143),(1620,981897980947316767),(1621,62266099857204972207210528),(1622,75264598415575460902961320),(1623,9003105606939157668054),(1624,1121529911771070632),(1625,75264598406561664846864536),(1626,2596448045215476149881009280139296),(1627,990911777272397855),(1628,5801308944721869864786460504481814),(1629,1089984369185931345),(1630,119860593377358),(1632,133605361377430),(1633,4722911480553272967224),(1634,1103514962096447634),(1636,316942876670832865927779139602),(1638,1080981568514555993),(1639,963853892805402640),(1640,9150512881256066572303),(1641,1117010367815032890),(1642,123615100178952994213257222),(1643,15089733908563597926423),(1645,986407080079843475),(1646,1504264403787833358),(1647,36574175403855695384412185),(1649,7932942225442417565830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18de0ff872d09f5 0x178a3adc64f0e46 0x1d6c3278637020e 0x1d840cc83730a26) (w 0x301c3854373903e 0x1ee43d184c10fa6 0x19404f87370fde 0x6641b984c30f1a)) (q (w 0x2c56d4199813e 0x150c289c04f06e7 0x150a31bc90104c2 0x25e43d4475b91a6) (w 0x104447a86410ec3 0x26943428683097e 0x246c58b481f8f5a 0x2694208840b081a))) (q (q (w 0x4fa410c1991202 0x13c422786cf01a6 0x22740f1809516da 0x23d41e5825f12a2) (w 0x11452740958d0a 0x32ec5bc88b70486 0x10842088805174a 0x1044210856d012a)) (q (w 0x103c20683590732 0x12fc1ef83cb1202 0x18dc2708a510982 0x1d6c04f81991042) (w 0x277a04ac1991202 0x25e4367413f813a 0x34c1fc44e18da6 0x1cb450843f98156)))) (q (q (q (w 0xd6411d84e107f2 0x2694208840b14ca 0x21a43058199103e 0x1a0c320868511ea) (w 0xfe604a809f097e 0x336c0aa894b1421 0x108441e41558796 0xf442da840b0622)) (q (w 0xf7c0aa85b489c3 0x66404a83f907a2 0x5563b087ac812b 0x25604f84c30129) (w 0x8aa1fccb050f3d 0x2994119840b1632 0x182c2da83b30156 0xd644c9837710d2))) (q (q (w 0xddc2da83d10816 0x66404a89930816 0x16d41bb84e08c6f 0x18dc20889a507a2) (w 0x2560cc80951326 0xf7c188885d0b69 0x1a1c3cf419987a2 0x323c3d643118f5a)) (q (w 0x1a32270c7a90f06 0x1e8231bc139026e 0xc443d1472d97ea 0x1a1c38343118262) (w 0x1304188870b0e2a 0x25404f872d07a2 0x34c26085f28623 0x2840874761992a))))) (q (q (q (q (w 0x55c1888761021f 0xc4604a809f192a 0x644084826f1991 0x12fc381870b0e22) (w 0x30f461981310dfe 0x15c433885b507a2 0xc9c27e8c148213 0x104421f84410a6e)) (q (w 0x19644d38499094e 0x235c383835905c6 0x19c438881910982 0x17e434186410ae2) (w 0x1bfc25f870b0cea 0x4240698c330262 0x264c04a8c95013e 0xfe2084c31100ca))) (q (q (w 0xa9423643118982 0x108425f8154864f 0x1a1434188f50c82 0x27c04a810902ae) (w 0x12fc4bc871082ab 0x23d432087150842 0x55409886850d06 0x2540848157013e)) (q (w 0x181c18883b082ab 0x1a22188c5b50d0a 0xf441888131064e 0x24e41ac83770b6a) (w 0x27c0aa899302ae 0x2d9204ac0950212 0x130c04a4109889e 0x4c43d34155813e)))) (q (q (q (w 0x13043ef43118e1e 0x20ac0aa82f0864f 0xbc60aa87170ff2 0x14494838512dd) (w 0xa0c13f83c0887f 0x196606a88dc88db 0x102a344c2cb056d 0x1ec4425476186f2)) (q (w 0xbd41b9481f8e5e 0x1dce4ad877286e7 0x20863be816b10ed 0x14bc0c5897f09ed) (w 0x20ae18c8aae9053 0x20b640087c70539 0xa1414180130eb9 0x25e04b80a6907b))) (q (q (w 0x3e407f820f0151 0x217648a876a8153 0xc6018802d078d 0x1ea2426c84d0e15) (w 0x4c43d148bf8262 0x22fc38848c18e16 0x1642c0844891bb 0x269a02cc03f067a)) (q (w 0x16a40dd458186b2 0x2a422d4c03f02d6 0x41c42648e3890a 0x166e123859a91d7) (w 0x10ba479c4611301 0x1fd24a5c12b0166 0x1924a6c7d30676 0xacc437495b898e)))))) (q (q (q (q (q (w 0x21be2fa86c48567 0x1e8c3648b0f0be9 0x26427d45f5807e 0x20ba4bcc3c30eba) (w 0x23ac1ac89790332 0x94420889a50c9e 0x25e20ccc03f119a 0x23ac1ac83c301a6)) (q (w 0x9442088c950c9e 0x14020ccc199119a 0x34c3ba48eb88fa 0x23ac119823701fe) (w 0x1a94335813b008a 0xf5c19b833d0bc2 0x26942b68671161e 0x1ee427284110ae2))) (q (q (w 0xaec3fc87370fde 0x23ae01f87f11466 0x6643e987a31182 0x3e20cccb9d119a) (w 0x1bc24bcc0a1019a 0x221c37389b7097e 0xfc466841110d2 0xb8614882e090d3)) (q (w 0x256a434c8690331 0x25fe3fa895b9112 0x2606383833b0e25 0xfc2b684bf020e) (w 0x1f4c47587a29307 0x21a446684111306 0x35c53648698332 0x129c138892491d7)))) (q (q (q (w 0x194433889b909b6 0x1c4c4c0857108f2 0xfc46781310e2e 0x21a425f88cd1862) (w 0x66643488c10332 0x1414327850b157d 0xdec34545718332 0x2b343278b4509ee)) (q (w 0x22ec12885711466 0x664282852b08c2 0x15342a887aa8ae3 0x1c044ad87128d17) (w 0xfc119810718fe 0x1f4c4bf87a290d3 0x21a601f823310d2 0x325412482471889))) (q (q (w 0x2e74519848310d2 0x118445d84110ae2 0x664282852b0316 0xf2c0ab89a48333) (w 0xfc2088199119a 0x1e7c30886c48493 0x23942c087fc8ae3 0x32544d245818fae)) (q (w 0xf2c2088581106e 0x66401f88cd084a 0x20dc2fa45818492 0x109425f85810fe2) (w 0x16060cc84110492 0x324c33f886f0f3d 0xfc47383cb134a 0x1f5c33f88008beb))))) (q (q (q (q (w 0x10441e585f5106e 0x92421285810332 0x6641cf8abe8493 0x28ca2c0c2490a0a) (w 0xf9c2c085f5913a 0x1c120ccc1990492 0x6660cc87bb020e 0x5ac34b42498dbe)) (q (w 0x2bc42d4876a8b03 0x21a646989908cff 0x27922b8cc9f0ae1 0xf5c2fe486f86b2) (w 0xf1c1ac861291cb 0x1bfa309c03f0786 0x1d7a492c7830262 0x28f4196475f838a))) (q (q (w 0x256e01f82e3134e 0x2e9a4bfc19d0299 0x8dc4c44983992e 0xe641cf89ce9313) (w 0x27460b5877c9353 0x71426d89890ca9 0x66461b465588f2 0x26dc05589f493bf)) (q (w 0x10be01f833b085e 0x256a342c03f0d09 0x30624adc6750bf2 0x294a454c03f1152) (w 0xb2427d85c50156 0x10444d383590a8a 0xce447249e5807e 0x2e8c4d28105066e)))) (q (q (q (w 0x1bb437786d7134e 0xfc27284110752 0x1b9c0ab88cd0dea 0x26242e846eb8dd6) (w 0x11e43b88b9b10ce 0x17463ef8c670fb6 0x1bd4444c2371111 0x23342e884110de2)) (q (w 0x1df423c875e91cb 0x174447287810ebf 0x10442638065097e 0x55c01f88cd0dd6) (w 0x22c08546eb8dc2 0x87c0a2806100be 0x16ec0da81b910ee 0x8dc13985cf0b46))) (q (q (w 0x29bc409410b9856 0x16ee09d8c508b47 0x2cc35488790d9e 0x22a40e081c30156) (w 0x194388816b0216 0x239601f82370986 0x1a9443c85bb0d91 0x7040e180ab0166)) (q (w 0x1c2c0b5810b1152 0x104411b88e513ca 0x28cc46684250332 0x130c032864f113a) (w 0x308c271410b807e 0x13d427d8b450a6a 0xd6419a83cb0d5e 0x269c2b689a500b2))))))) (q (q (q (q (q (q (w 0x42c3fc880f05c6 0x1044261806518b2 0x1bac44e88cd0332 0xfc4ef864f14aa) (w 0x1d5c159886880b3 0x42e46685d10ae2 0x2334208884501c9 0x279440540e5807e)) (q (w 0x104411b88890fea 0x21a403285a30c9e 0x16408580e50566 0x28cc46684250822) (w 0xfc37589df113a 0x17f408286fc80b3 0x2e8c4d2833707ae 0x1e043bb877b134e))) (q (q (w 0xea402c87750ee2 0xaec46684e50822 0xfc375889d1466 0x1144215882080b3) (w 0x158c131862d03c6 0xf1c300829f0342 0x1b441bd83e90566 0x2cc05f80b90592)) (q (w 0x1c4c0b588a90156 0x8dc44487410f8a 0x39624684e50822 0x7144db80611179) (w 0x42e4098bb10e2e 0x174408580e50ebd 0x16425f84c700ca 0x28cc46684250822)))) (q (q (q (w 0xfc37589df113a 0x23044f2871080b3 0x2334212864f0262 0x15dc11b88cf113a) (w 0x396375805905f2 0x2604389816b0ca9 0x12fc26380650262 0x16417c857701ca)) (q (w 0x32aa02cc03f119a 0xd6415982c910d2 0x1ea44f289a7122a 0x1e7c3d384110c9e) (w 0xfa435f40e5807e 0x1c04578894b085e 0x1e7c20884bf0f56 0x131c03287a71466))) (q (q (w 0x23344ef842501ca 0x1e9c519876b0f46 0x39601f86eb00b2 0x1ea2085c03f12b5) (w 0x1c9c578810b1336 0x114434897900ca 0x2ba464a83e90566 0x1e7c51980e5024a)) (q (w 0x104402c87a70f46 0x1bac46689df084a 0x2c9430f4059807e 0x42e01f89a481cb) (w 0x1122131c8cb0e21 0xfc2b6442b807e 0x14144d48abe885f 0x32b2224c2e100b2))))) (q (q (q (q (w 0x120c39f456d96d6 0x141444e8a7f0a56 0x127c5408b6a8ae3 0x26742b884630966) (w 0x22745198505084a 0x277c02c844913c2 0xfc475815480b3 0x11241f489828893)) (q (w 0x28cc3cc87830a96 0x66420887910492 0x264c02c444980b2 0x88c46244498892) (w 0x22ec2958acd0c9e 0x9242128a3314fe 0x1e44224850500b2 0x280457b42498332))) (q (q (w 0x2fac5198a7f133a 0x1b7c3c88505084a 0x112402c81990492 0x321a02cc0591326) (w 0xfc2df88430156 0x9fc3ce89330a96 0x3c00989a30e3e 0x13f427d81e30012)) (q (w 0x1f3c142828309ea 0xa0c3c384f50a0a 0x1660cc8059050a 0x1644e789a91399) (w 0x92601f86728333 0x8c44ff80d50299 0x48e01f81228893 0x112a1d8c03f0761)))) (q (q (q (w 0xfc223444b807e 0x111601f8444888f 0xeda1dac03f0769 0xfc1d943b7807e) (w 0x127e01f88728767 0xcaa194c03f0651 0xfc196432b807e 0x15c601f858c865b)) (q (w 0x16fa2c6c03f1355 0xfc42145a3807e 0x151601f85448b77 0x19d22dfc03f0d05) (w 0xfc33145d1807e 0x18b601f89c08bfb 0x19232ac03f1161 0xfc5774065807e))) (q (q (w 0x19ce01f88468cc7 0x214233ac03f15d5 0xfc5214683807e 0x1bae01f8b3c8dbf) (w 0x25b239fc03f10a9 0xfc5d4475f807e 0x208601f8ba28f23 0x2b1a421c03f1809)) (q (w 0xfc4594845807e 0x214601f888e908f 0x20c242ac03f1821 0xfc1ff4831807e) (w 0x21ce01f8c5e87ff 0x330a444c03f1969 0xfc65c488f807e 0x22ce01f89029163)))))) (q (q (q (q (q (w 0x2d3245ec03f16dd 0xfc04a48cb807e 0x55601f8154812b 0x2022214c03f0851) (w 0xfc04f4809807e 0x239601f8adc813f 0x2162145c03f0515 0xfc60c4859807e)) (q (w 0x188601f86209207 0xbc248ac03f14c9 0xa1460d403f807e 0x141425a829d050b) (w 0xed2178c8ab13c6 0x1dcc37e494b8c16 0x2204178467d8cfa 0x17dc19647738a0a))) (q (q (w 0xa941db45f7854a 0x256e02b81229103 0xcaa2c2ca090b09 0xf742f2496d9406) (w 0x45c09e498387b2 0x10ac18684d8933b 0x269619f861f0ca2 0x29024d5c0d71469)) (q (w 0x2706299852f0906 0xc724efc0610655 0x105421544b98972 0x21c01d49e5866e) (w 0x11ec2cb85630ae6 0x48c4ad84db00ba 0x188c42f857f0cae 0xcec09888390c52)))) (q (q (q (w 0x15ce464832a8077 0x112a2bfcacd0911 0x21ac0914623910e 0x36a435c0550c53) (w 0x176a4f4c0030016 0x1fda4fac38d0122 0x844854a01820a 0x15bc09181b90112)) (q (w 0x1a042154a0390be 0x8bc0c0857e9413 0x21c07341818a66 0x15bc61f4087815a) (w 0x91c0c040e78bae 0x4c438a418187d6 0x2f2444384449433 0x40251ac54907a2))) (q (q (w 0x1eb251dc111104a 0x20940414a199432 0x1a403d4a3d81f2 0x290e19d87dc9483) (w 0x15e612887450af1 0xcec22586810655 0xe861d089c28d03 0x209a4e1c3431095)) (q (w 0x1d8c3d14827838e 0x294e0aa87ae949f 0x8ac0bb81fb0295 0x8fc1154a55845e) (w 0x29a630587be94cb 0x18a6130818f0c51 0x203a536c6fb0e2d 0xc4c17d4a6f889e))))) (q (q (q (q (w 0x15c2b9895a85f7 0x2a062a88b028ae7 0x1a2a546c52b178e 0x16f43b54aaf8982) (w 0x1e943cd87a90f5a 0x58454045bd8aa2 0x1e720aec16302ba 0x28cc4484ab38aa2)) (q (w 0x2b1e2a887a89123 0x16f4565c2611125 0x13862a884e095bb 0x1e52575c5510ed5) (w 0x106429d4aef83ce 0x15443d64b058a1e 0x9141208a809617 0xc5451145bd8b7a))) (q (q (w 0x2a045e3853a9447 0x2c5e29e84b7161b 0x2c6655785510f3d 0x1e92256c6490959) (w 0xd945034b3d8aa2 0x27ac00e814304f6 0x258443881b50762 0x191c321856f0c0e)) (q (w 0x233428a819109c2 0x94459e868b099a 0xa945638b0b089e 0x141465744e19632) (w 0xf2c44a86091616 0x18266168b19119a 0x29824f5c5130345 0x21ea503c5050a6a)))) (q (q (q (w 0x82404e8a81048a 0x16f446688c509ea 0x233428a852d0466 0x19458d84bf099a) (w 0x16f6449868b0986 0x281c13085131611 0x2abc466868b097e 0x171433a8aea8a27)) (q (w 0x78c1ac83b10c1a 0x144c46284f50cb6 0x281c29685bd0466 0x23341e58aaf096e) (w 0xa942618b1b097e 0x144e58c868b185a 0x12fc0ac89eb04c1 0x2a022dec68b0986))) (q (q (w 0x14e428285bd15f2 0x16f628988cd1442 0x16f444989e109c1 0x182428984e30382) (w 0xaec16a83e7185a 0x23341e582910526 0x19425f8ac71636 0x176a270c68b0986)) (q (w 0x6e423a805f0542 0x190c1af856f12c2 0xb8c249865f0c8e 0x29343d14513889e) (w 0x2acc0ae879b0a26 0x12fc5638b3d1632 0x12d418084c300ca 0x2252289c1c10d16)))))))) (q (q (q (q (q (q (q (w 0x154428945bd949a 0x1940b5814703d2 0x124a289c68b0986 0x19140dc8475064a) (w 0x1994330856f109e 0x2bac0b5851309da 0x130c0328b1913f6 0x1a2c25f8ac7089e)) (q (w 0xb8c2de43258382 0x13b433086450926 0x113c271832503c6 0x14a414e8b0b096a) (w 0x13f428785050a4a 0x2c64559815d119a 0x138434584bf158e 0xa745068608864b))) (q (q (w 0xc9429c84b514fe 0x2acc0ae88cd09c2 0x1a2c25f8ac71636 0x23344f984e2864b) (w 0x138619284a70d16 0x144e0b581e70cb9 0x644289817b15d5 0x113c0e080651126)) (q (w 0x1544613417b9616 0x13b4332856f036e 0x1a2c55781e31846 0x24d2289c1c102ba) (w 0x22541ac8c2d07ce 0x2d942758c0b05b6 0x19042ac89610932 0x5ac0da85a50b4e)))) (q (q (q (w 0x57428989fb15d6 0x130c0328b191566 0x14a428884fd0382 0x14e42828b0b089e) (w 0x233419284a709c2 0x144e34584bf158e 0x1414294826102f5 0x14e427e88cd0a22)) (q (w 0x2b1c2708325094e 0x63c34584c3097e 0x26641aa417b8a26 0x1a2c26f817a864b) (w 0x5740bd8593131a 0xb3c192868b1566 0x574559817b104a 0x299c42e417b955e))) (q (q (w 0xd560948436864b 0x15ca21bc1e70441 0xa5c4a944df816a 0x11b43db44e18526) (w 0x15ce5a2852a8a27 0xdfa2dec41d0a79 0x1f0a1bfc50f139a 0x4c00a4609897e)) (q (w 0x154434d460d801e 0x222c030863c8c87 0x1b6c27146478d16 0x75c0ec8a8c8cbb) (w 0x106414e84830cba 0x2334559815d083a 0x197232fc17b0d16 0x106414e848303b6))))) (q (q (q (q (w 0x2334559815d083a 0x76e32f817b0d16 0x145434584cd15b9 0xd543584675919a) (w 0x162c4b886e90dc2 0x16ac055855912c2 0x21c443585a50b4e 0x113c323817b0322)) (q (w 0x8cc33a82471596 0x1940ed81a50a66 0x2c2c21081571116 0x70446384bf158e) (w 0x106414e84830cba 0x2334559815d083a 0x197c321817b0d16 0x30b20d2c68b0986))) (q (q (w 0x22a405580c310f2 0x2e0c119888b02d6 0xa9426f41db919a 0xd642c2895a86ab) (w 0x30b41e383c10156 0x2bac123888d06aa 0x130c032844f03b6 0x2c2c44584bf158e)) (q (w 0x13f45c182c7118e 0xcd41a886430a56 0x5ec466868b0906 0x2acc0ab829d034a) (w 0x1074210841902ba 0x1dcc25f8a60834b 0x69455782910526 0x76e345817b119a)))) (q (q (q (w 0x143c25b85bd0539 0x228c4ea852b1502 0x233447181a51156 0xcb21aac68b02f6) (w 0x181c2fc83b71426 0x251406185870b12 0x16164518a4a89bf 0x2b1c2278a0f0bed)) (q (w 0x16145588b0b097e 0x2bac0ed835508ee 0x1a2c1d482a509be 0x6944558647119a) (w 0xb6c19641db9116 0x2ac1e3840d053e 0x198442f85f90246 0x12fc56343558cca))) (q (q (w 0xd6434584eb089e 0x13f42828b0b0816 0x76c61683550a76 0x69432388cd02f6) (w 0xcc5f441db9116 0x21fc0c6810101fe 0x238c0ec824b0086 0x32545868033890a)) (q (w 0x494574815716ce 0x2334345817b03b6 0x251457541a5834a 0x1bec0bd88e30c8e) (w 0x76e466868b02b2 0x12fc44a82e3158d 0x76c2c485f9065a 0x1a2c0d28647054a)))))) (q (q (q (q (q (w 0x232419641db985a 0x2b1c05982e30246 0x223414f889515d6 0x14cc287824b1472) (w 0x191c0ed84bf0316 0x56437d88e3034a 0x5ec3458485118e 0xcc64a41db919a)) (q (w 0x1a2c0bd8ae902ae 0xce0ed8125119a 0x76e0198b170d15 0xd56466817b0a55) (w 0x1a2c1aa84831121 0x76c559815d119a 0x2acc0ae889086ab 0x12fc345415d83b6))) (q (q (w 0x296c57c865c89bf 0x113c2fe8361185a 0x144454084fd02f6 0x5742418b0b0066) (w 0x23341aa85050d16 0x2b1c083889305c6 0x222c0ed841109be 0xce58c81a5112a)) (q (w 0x5764ab88470ed1 0x19ca0bdc361076d 0x4cc21441a587a6 0x120c59686e68267) (w 0x2e6425b87b30a56 0x28da0edc8e313da 0x6444fe8499060e 0x1d5a1aac5bf0c82)))) (q (q (q (w 0x1f6422783550986 0xd5639784cd097e 0x78c26fc52713a5 0x75c2c984ed0cba) (w 0x4cc34286a111ea 0x1f5c25f87d9089e 0x16643ab84b70a7a 0x14143ee83550f12)) (q (w 0x2e640ed84fd0a1e 0x4ce3d988e313da 0x14f420889830c21 0x1cbc2b384b70f62) (w 0x238c4f68b990faa 0x143c3d9829d0602 0x8cc29984830fae 0xcc3cf81db0266))) (q (q (w 0x59c5a341338982 0x113c342896108e2 0x23d434243558fba 0x274c0f1851189da) (w 0x1f6422783550b32 0x91c2998477097e 0x27b45cc81330d8a 0x14143ee84fd11c6)) (q (w 0x4ce260803303b6 0x2ac1d783c50fa1 0x8cc23785a3053e 0x2584295852f08ee) (w 0x13c427e83590d0a 0x1a1447a81e709da 0xcc26081330ee2 0x1a0c00f890a83b7))))) (q (q (q (q (w 0x1d5c0c78b9b0b52 0x13b40f484c304c2 0x1cbc3d887d509fa 0x1dc4019868511ea) (w 0x1f740ed87890266 0x18cc29c43558982 0x76c3c4835504c2 0x13042df86410fba)) (q (w 0x2ab45e741db8066 0x4cc45d85051052 0x113c0ed43558982 0x123432783550fba) (w 0x12fc3ec41db8982 0x19420edc4c103b6 0x11ba1aac4db164a 0x319c3cf43c58546))) (q (q (w 0x2c9c32b851a8a4f 0x182c1db451b8ba2 0x161e0e28b268b0b 0x12622c4c7190b7d) (w 0x20a2d2c1450292 0x31ec13045a7807a 0x10406788848b57 0xbbc1288c4c8083)) (q (w 0x56c0af81dc85df 0x17de32285d083bb 0x17f62b785c511fd 0x1382319ca151175) (w 0xd1421544198832 0x190e19d844a89c3 0x2f2210bc21717d9 0x197e19486478bf6)))) (q (q (q (w 0x2b0a330c59309c5 0x19960dc81bb18ea 0x19d61e683cf0bc9 0x1d8a31ac6470c69) (w 0x18161e9844b0c0a 0xa94345c94b1791 0x21c00c890a8d43 0x11d200cc12301d2)) (q (w 0x1d6a043c45102da 0x1ac60bb80e98f8e 0x2952074c00301d1 0x2e42074c0e90f8e) (w 0x1664358898b098e 0x9142cc8c6e8db7 0x3a60f880e90db6 0x1b6e11f824318dd))) (q (q (w 0x3a635880e90461 0x2f242be858b0031 0x1d043e287130252 0x1ac63d580330ffe) (w 0x1fa40df819d0891 0x4a42b883d500a6 0x2ac3e387130d62 0x3a411182250466)) (q (w 0x204c3d580330306 0x241436d8c6f0da2 0x9041228c6e844b 0x88c12d4225844a) (w 0x896112819701d2 0x298c512864f1345 0x8a2224c19d033e 0x65c22481bd1722))))))) (q (q (q (q (q (q (w 0x8940748261033e 0xf2c4bd846e837b 0x113c34286a112c2 0x289427d4449854a) (w 0x112440881fd14c6 0x2ac264866f0fb6 0x202c0de822501d2 0x35406b8600837b)) (q (w 0x8940de87e8844b 0x234c263803301d2 0x6f601985be81d3 0x1c2a24cc5f70931) (w 0x17de3df83b51886 0x1ac63cc82370f05 0xd5a36dc1c50369 0x6444224357859e))) (q (q (w 0x2fc2374c797101a 0x31742b8471980ba 0x194a38cc7190066 0x4ec59847578696) (w 0x1ede06789428ee7 0x4623dfc5a10329 0x216c1d3807780ee 0x1f5e030832c8233)) (q (w 0xcc14685710bc5 0x20a602981fb0156 0x1ce41b08a7b0ec5 0x23d4276485d9202) (w 0x1446227851090f3 0x131c43dc44f0c4d 0x1adc42e8942910b 0x2176055843b0252)))) (q (q (q (w 0x21743d984c510f5 0x13f4276888511aa 0x7f42f4822303c6 0x1c9c01985e3029e) (w 0x30e4199487b83f6 0x217429787b30796 0x2f24303888710f6 0x78c01987270d0a)) (q (w 0x9fc0fe85e90446 0x23542f188290502 0x6f42ac81fb029e 0xcc171849890bb) (w 0x53c0c789010e72 0x1adc1e5803a90f7 0x1c9c22489430a26 0x17340a080ab0066))) (q (q (w 0x6fc0e085e304ea 0x2214261860110f6 0x131c26486270e62 0x17a4113822310ba) (w 0x20a40fd814f03fa 0x1c2422487108077 0xcc21d80330e2a 0x1f642dc87d08283)) (q (w 0x26ea13ac7d30fba 0x333a224c4c1097e 0xcc42238bbd0102 0x102c207841104c2) (w 0x2f242b8888700aa 0x6ac26584190706 0x1d4409e803311d2 0x252424d85368833))))) (q (q (q (q (w 0x103a24dc40b081a 0x259c1c182610946 0x106436b449b8936 0x32543a884490936) (w 0x2405581fb03fa 0x35c06782231702 0xeca20cc03b004e 0x1a14303810b0eaa)) (q (w 0x7f426489ba8893 0x19426380d703f6 0x1e8220cc03b0832 0x1eb43d186bf0c0a) (w 0x333423b84db038a 0x126e019844b1692 0xcd41998a2305fd 0x50413a84c10936))) (q (q (w 0x1a1447a85d10cae 0x5060198bc9110e 0x1f4c3e8833f0865 0x1f6c3ea872f167e) (w 0x131424d89810876 0x181c4438141097e 0x17443428bc90cae 0x33c64a80170066)) (q (w 0x2e0406b80350832 0x7f405582230076 0x12ac5a4414183c6 0xcec4db88e50822) (w 0x195c47a888704ea 0x3a42e886851792 0x19426384c30992 0x78c0198c950282)))) (q (q (q (w 0xec06b80cf0446 0x5ea01dc1fd0832 0x293c3d04141854a 0x5645bc417b8f5a) (w 0x23a401d86fb04eb 0x23a413a44198446 0x1aa428886ac84eb 0x764574862900aa)) (q (w 0x138a219c0330382 0x237c02384b5069e 0x11e0c682d701e6 0x11c0e9843300c9) (w 0x1214471852d09fa 0x7f40f1827501be 0xc11380ab03e2 0x88c474803b001e))) (q (q (w 0x36a023c4bf0832 0x1fca06fca7f142a 0x74e3fb80f395ca 0x1bcc113cae50ddd) (w 0x2f2213ac1bd0ab2 0xd840e9434f8066 0x234c01d41d389de 0x10ce1cd83848833)) (q (w 0x132a20cc41900c9 0x11c20c81ab1336 0x10cc29740478076 0x23243eb44198d2a) (w 0x4440ab449b9206 0x121c5bc44a3824a 0x28cc13a44ab91d2 0x23a400784c50956)))))) (q (q (q (q (q (w 0x12ae29784fd0a66 0x1c5446d8b890379 0x181608b827489df 0x1812314c0031549) (w 0x3ac08a4755814e 0x12ac3aa860504ea 0x78c29784fd0a1e 0x7f40f88223098a)) (q (w 0x9d60fd803b008e 0xcca1dec3bd0571 0xa4417683bd1056 0x3c001827501be) (w 0x88c01d804711d2 0xee01d8ad303f6 0x1bc2023c00305a5 0x152412441fb936e))) (q (q (w 0x7d60fa8a648493 0x2d7a13aca2d1905 0xec11742d39962 0x54414189a2877b) (w 0x14443d644ab829a 0x137a288c0330f52 0x4f40414487890e 0x18161e8883a89bf)) (q (w 0x8823aac2e90665 0xf44223482983de 0xef61de82289057 0x70c40586610d51) (w 0x3092330c7c3038a 0xa4c19746298c52 0x1f0e21086ee865f 0x217614e8a7f11d5)))) (q (q (q (w 0x21ee0ba82450779 0x1fc03e803d0279 0x222e0e28c84910b 0x13d2446c4211531) (w 0x38c64a48918a0a 0x22560028ce29127 0x138232cc0050cb1 0x153432144e18a9a)) (q (w 0x5562a481548c87 0xaca132c00504c9 0x15344d242b38522 0x11e0ac80469147) (w 0x273a14dc29b065d 0x11b45a2432f88da 0x2562a480949153 0x26a22a4c27f112d))) (q (q (w 0xcc52948978526 0x233604e83c29193 0xffa46ac2831381 0x151c42c412b8256) (w 0x666236819887ff 0x17da236c27b13e9 0x9ec54545f78752 0xa2e2a8828a90b3)) (q (w 0xdfa2a8c1c10cc1 0x152c4c4437f8a4a 0x152e2a589148cc3 0xaca0aac51502a9) (w 0x151c4474295852a 0x25628a80948567 0x225a2a3c0331011 0x1534340428f851e))))) (q (q (q (q (w 0x202604c88cc8d03 0x2392447c24117ed 0xcc42a454d8a9a 0x19fe019867e90ab) (w 0x15420c0c0d30301 0x14141bf45518ffa 0x1ff60e1886a86ff 0x1bf2124c3d10491)) (q (w 0x30c440486b925e 0x225e22c84709103 0x7362c885b10399 0x223a165c2cb13cd) (w 0x2d0c59045b182b6 0x3c06f88d4911f 0x15640e948cd8016 0xdec10084fa83a7))) (q (q (w 0x237e53f8a9091ab 0x2396097833d085d 0x55a32fc2e30cbd 0x1eba47fc125022a) (w 0x21ac38b490585f2 0x1ac63588768922b 0x1df43d582371025 0x24d65b98716925f)) (q (w 0x250e3ef854d1025 0x3da4a5c0b30875 0x20dc4bc4953819a 0x1c4c03087da92af) (w 0x25c615283b092cf 0x134c199829f08e5 0x16a42ae816b00a6 0xa943ed4979866a)))) (q (q (q (w 0x262644e88b692f7 0x26363d5833b0f3d 0x24224ccc33b0f29 0x1c5a484c14904fa) (w 0x16d24d1c6b30476 0x26961e583d116ee 0x26a60e781d115f9 0x1c241b0806f1099)) (q (w 0x209441b870b0102 0x1c542088421084a 0x244c434811301f2 0x2a7c38780050142) (w 0x1ac03c406f8e0a 0x55c469806f0bc6 0x325402189a90066 0x2d92037c15b024a))) (q (q (w 0x2a7c13a48d3831e 0x1ac62542758986 0x1bc13a8b0080d7 0x1dec48f880e80df) (w 0xb8c19442758f52 0xa9422789da9227 0x3fc10780f8923f 0x62e282818a841f)) (q (w 0x27063d1812d0d49 0x22022b6c18b0ad9 0x16e4405488186c2 0x27363f488110fea) (w 0x1f824e7c1c509b1 0x1f863fc87f3123e 0x27561b089070b11 0x1aca0efc07b03bd))))))))) (q (q (q (q (q (q (q (q (w 0x2c4a1eac71707aa 0xafc2f249eb800a 0x27d605e8bc293e7 0x27ee181830b0925) (w 0x281e1b883e50785 0x14ba3a1c4230e85 0x113c3c946938d26 0x284e227877a941b)) (q (w 0x1572511c3d10ce5 0x3443934a258322 0x18fc2404a2d819a 0x293e2fd832c949b) (w 0xd9c1af82a90bb5 0x113c19689fb057a 0x17e41718913134e 0x305a1afc5d10c8a))) (q (q (w 0x1aba2edc5050c66 0x2f524fdc6ad136a 0x224c0d24a53848e 0x244419941a58066) (w 0x1ea267c335099e 0x91c03c852d0232 0x1afc09281570822 0xcc0d2844b088a)) (q (w 0x2c9430f879d0f4e 0x11e43d780290f42 0x59c5ad84cf08ee 0x17443228037109e) (w 0x1eac3d6844f0066 0x1b7a01bc06d0f52 0xf2c1d5852b09fa 0x11dc23c87af006e)))) (q (q (q (w 0x1e840b38b5b0d06 0x1eb43d4844f0f56 0xde01985d1109e 0x14cc12383d30d7d) (w 0x19b428141198796 0xeac36f83930ace 0x145408c847708de 0x1ea422787250f4a)) (q (w 0x13142e8884f0f5a 0xf443d741198066 0x327422341198232 0x5ec29d84110842) (w 0x13f411780ab019e 0x1eac159883b0466 0x2c94338861f0982 0x11240bd41a58066))) (q (q (w 0x1afc64a8701016a 0xcc5e4860b0f42 0x4640d287af14a6 0x13045e4860b006e) (w 0x1e843938033098a 0xa459a8844806f 0x1ea40c8806d02ce 0xc7c26288a10f06)) (q (w 0x13f430241198066 0x5ee4f185370f5e 0xf4c3d78a530d7d 0x55c01984471056) (w 0x104418982ff0842 0xb6c24b84a702f6 0xfb4370417b8f52 0xd41188c790f46))))) (q (q (q (q (w 0x1c040bd8333170a 0x64426087ab0f4e 0x187c45087830f52 0x17443228b250ce2) (w 0xcc18f8993098a 0x4664c9806d0232 0x194c3d18c790e01 0xd2c198885b0e96)) (q (w 0x1e9c262864f0232 0x1c9c3d080370f3a 0x4664138700806f 0x64408c417b8f56) (w 0x226c26088a10f56 0x1a6c019831f0ba2 0x5ea08cc7a90f06 0x226c0c8869b0982))) (q (q (w 0x4620bdc0330ba2 0xbcc56b4119898a 0xebc55d8682834b 0xcc3cd87a50ae2) (w 0x1543808ae906ca 0x97c0f184f10e02 0xcc2df85590d36 0x1944c987ad089e)) (q (w 0x1ea43d080370232 0x23c5ab4037898a 0xde26480368233 0xb9622d830705c9) (w 0x1ab4189c0551405 0x123a1c9c7c90e2a 0x63c4e3825d06ca 0x16fc2ac844f1086)))) (q (q (q (w 0x2f4422d827d0726 0x63c0db84970932 0x15142b7806504c2 0xcc2e886450b4a) (w 0x5c56d82db15d2 0x13244c789930992 0xc4a1b2c31f006e 0x1c4409683138386)) (q (w 0x1f043fd873d0d52 0x194019854506ca 0x2b6a1b2c0370992 0xd964c9836505e6) (w 0xeae4098c130f21 0x22dc4c98a1b0a75 0x22aa1d7c0090696 0x1c3c098842f0822))) (q (q (w 0xebe19a8033075e 0x91c07e83a70a61 0x1f207ec0cf007a 0x25a411743a7977a) (w 0x133e1d3826087db 0x140e199803507d9 0x33c013813d00f5 0xa42674537845e)) (q (w 0x1b426480030a6e 0x8cc0d289930ea2 0x141b28037075e 0x70444245378006) (w 0x14dc0368157164e 0xcc0018037075e 0x2d4c63543af800a 0x140d283af04c2)))))) (q (q (q (q (q (w 0xc1b284c11132 0x2da43f141a5800a 0x117422b87ef1006 0xebe4e0870a86cb) (w 0xcc40d8ae9164d 0x8cc0018005006e 0x169626480648a6f 0x74c2df45378a6e)) (q (w 0x1ccc189870883a7 0xdc351872d0f6a 0x15140328003000a 0x13242df855906ca) (w 0x18164c981a50066 0xfb6281802d07d9 0x236a281c5b90d51 0xd842788503025a))) (q (q (w 0x16e4388412d875e 0x1cf450143af8e16 0x140c2dc80550f82 0x1ee418986a48a07) (w 0x4b41d785030e6e 0xdc4aa80650c0a 0xd942a28003000a 0xcc26485bf0ab2)) (q (w 0xe4a096c993034a 0x19409687451432 0xc002803712aa 0x16fc2ac83650a8a) (w 0x6944c980330992 0x4b40f189f8825b 0x1c4a096c4c50a6e 0x4b21c9c6ab00aa)))) (q (q (q (w 0x2554593412d8982 0x140e1ca847c875f 0x337c29087c50e82 0x2c94338823b0a46) (w 0x1486339810b0612 0x1fb43fc812b0e2d 0xc00280370a42 0x270a290c1a50066)) (q (w 0x1ad436086d10826 0x42c18485210d92 0x16fc2ac83650ce6 0x1b5464a81a50066) (w 0x1486260899300ca 0x1b401e81df0101 0x14de185886283bf 0x9841d384a115fd))) (q (q (w 0x9cc11983ed03ba 0xc00280370382 0xcc4c985450bae 0xf426081df024a) (w 0x1f4290812d00da 0x1484096806d007a 0x219c1ff85c683bb 0x175c10a83ab038a)) (q (w 0xffa0efc0330a8a 0xbe62c182f9038a 0x13040ee833503be 0x1401b852101c6) (w 0x77626480650006 0x216c2448a1501f9 0xe9c1a6834b068e 0x21ec03688e9098a))))) (q (q (q (q (w 0x240018a55007a 0x4b413080cf048e 0x216c26740fd83ba 0x13142608b210a1e) (w 0x4b403680030012 0xa60ee83bd0052 0x157c2d9808f03d9 0x15641b28215139a)) (q (w 0x2c9c0e287410b7e 0x13044c98a590066 0xa41198241000e 0x9440018005006e) (w 0x3254032887b034a 0x2dc2014c1dd01fa 0x182c230870f0796 0x1b3432d8af5069e))) (q (q (w 0x11940b087e50fe2 0x694014816308be 0x132407e81dd10f6 0x3f618985448053) (w 0x2c84096c20d05a5 0x294c0ba84c10456 0x132401480cf048e 0xa4096852e82c7)) (q (w 0x2b7a0d2c4c913a6 0x14b20eec3f31676 0x6940ee82d5025a 0x58c264802913a6) (w 0x157c5f78712825b 0x1f143ff87410f2a 0x5c0198b27038a 0xdc096823300ca)))) (q (q (q (w 0x13240148003000a 0x4b60b18c950982 0x5d41228cb3168d 0x1314327812d02b6) (w 0x2d62096c1630052 0xc544f1415b800a 0xf9c4748a7f08a6 0x26ac06b896f0012)) (q (w 0x696096833507da 0xa7441683450d4d 0xfb40d2843f05d2 0x35c4948009066a) (w 0x130409689ab07ce 0x26ac1e580330ce6 0x8cc1d741a5825a 0x13040d58033034a))) (q (q (w 0xcd43aa882c834b 0xf9c5938673038a 0xad4494843f0796 0x130401989ab01ae) (w 0x77609681a500da 0x2af42ea83350c45 0xa6440082ff10ce 0x7040d441df8006)) (q (w 0x114c4da41ed84e6 0x13140ef885b157a 0x24a41e583e706ee 0x4b44d580d712de) (w 0xcc004823303ba 0x8aa0d2c1a50982 0x35c4b7822f111e 0x69447441dd8982))))))) (q (q (q (q (q (q (w 0x29fc25d85bc83bf 0x26ac06b843f16fa 0x240148b7b077a 0xa640ee812c8533) (w 0x132403281a503be 0x1c59686e0825b 0x9041228529062a 0x5ec19a81dd157a)) (q (w 0x19401987830ce6 0x29fc1f383cb0992 0xdc00487a71356 0x13143d48003000a) (w 0x2af434d417b825a 0x19cc1748335068a 0xcc0bd8993087e 0xf2c06b84c10f56))) (q (q (w 0x243d389ab14fe 0xc002812d006e 0x58c1f589aa825b 0x314a096c12d192a) (w 0xe7c03b4163847e 0x1ec42d80a501f2 0xac41f8407780f2 0x55c188807682f7)) (q (w 0x494574806d007a 0x6a203bc0cf0012 0x35c4b741a58636 0x1de03b8c9483bb) (w 0x1e420bcc179078d 0x1cf20efc1c50a36 0x8fe0a2814916ca 0x1c6a14cc16b0441)))) (q (q (q (w 0xcc07242b58686 0x16ec28188b281cb 0x394223844b0612 0x4dc01987c90e8a) (w 0x1b4c1ef87ad0476 0xf74451884a81cb 0x7140858b2507b2 0x1d9440187c90e8a)) (q (w 0x1eb436981370066 0xf641ee8c2e85a7 0x13043ee810b085e 0xcc40187c90e8a) (w 0x20443d686d3026e 0x9843cb42d385a6 0xc3424b818f0322 0xf641ee8619060a))) (q (q (w 0xfec36988030f92 0x20342e8864505a6 0x2bd217fc0330eca 0x1dfc47189ed16ce) (w 0x79400d8a2e861b 0x86c2d4821f17da 0x18ec186823502d6 0x133440187450b1e)) (q (w 0x1a144b085c5102a 0x1d942a2880d0322 0x1bca0f2c0330f5a 0x20141f183e71842) (w 0x26f429d430d8f96 0x1ba43bf823302ce 0x1eb409b86eb04e6 0x1d9401985450bae))))) (q (q (q (q (w 0x1304530431184a2 0x794186872b0742 0x252c38a41e5902a 0x25c43f588df0efe) (w 0x138c20584b506b2 0x1f745b38af5090a 0x20140e08a870982 0x2f2430588150f96)) (q (w 0x4dc0198673066a 0xc3620887650f5a 0xef40b385c91089 0x1bac139877f0466) (w 0xbfc0f28797061a 0x1eb409b82d30822 0x175c07288150da6 0x12fc3b280330a8a))) (q (q (w 0x63c5bf862883cb 0x59c3ee8845025a 0x1f2c50e83bd1366 0x195c3d681c50822) (w 0xbfe01987650ba2 0x260c2a684c50fb9 0xbfc3cb83110ace 0x1bac45182330efe)) (q (w 0x20440e28587164a 0x200c3e4874503ca 0x1b4c09b80330eca 0x104407288150f5a) (w 0x15e464440e585a6 0x138a072c0e50fee 0x179209bc4b70b82 0x42c33984130672)))) (q (q (q (w 0x2f2444389e51306 0x19cc187898283cb 0x216c63942d3885e 0x4ec5ff841b14d6) (w 0x3943e588050de6 0x280c03087dd00a6 0x28640e287c90a8a 0x1eb401988030e8a)) (q (w 0x280445a42ff8eca 0x1f242a28a0305fe 0xcc4018a19038a 0xbfe3a287650f5a) (w 0xc3617f84c11021 0x169a187c60306d9 0x12e457a43118276 0x1340228043053a))) (q (q (w 0xc442f4807f0106 0x44c05080a50146 0x19cc22383350822 0xbfc40887cb100a) (w 0x1f2450181c1110e 0x18440187450a8a 0x28643b2830d0fba 0x39409d80331792)) (q (w 0xa740d28af4809b 0x20c02580450086 0x164c18885e900fe 0x201405080a50146) (w 0x313a0d2c13b0f96 0x1341e581a50ee6 0x3943e588050276 0x10ec05582ff1022)))))) (q (q (q (q (q (w 0x15143e48a030382 0x1f7403088030e8a 0xcc50c8765061a 0x2824194404d8de6) (w 0x103c20582db0822 0x1f243a280fc81cb 0x1eb450c80331006 0x1c543b2804d0d5a)) (q (w 0x6961ef828a809b 0x14f217fc4c70099 0x95410e430d93ba 0xc462a285c50166) (w 0x2072189c2470455 0xeb4195431587fa 0xdb6208854a8637 0xc6e2a6833b0635))) (q (q (w 0xe7e02e81050ac9 0x27cc2e885f91226 0xe862e885f91622 0x20341d084c90fb9) (w 0x13440187c90e8a 0x10bc38a84150722 0x131c50c80330ce6 0x33544c143a1809a)) (q (w 0x291423389b88757 0x18621d7c4a90caa 0xe4440187c9057e 0xebc20886730bda) (w 0xe843fb84c90fba 0x2864217880d009a 0x19442e885f90c8a 0xbfe17f8033164a)))) (q (q (q (w 0xbfc40884c30099 0x1324521881085ff 0x2f62026c04d0986 0xbfa161c8b30586) (w 0x5dc0aa404d809a 0xcc12a85a285ff 0xebe16d89ae8743 0x2d6c42284d1146d)) (q (w 0x126418385d1109e 0x191c58843d9889e 0xfb63358aa087c7 0xfc602b896d12b5) (w 0xf3c22182dd1039 0x17ec15286a1076e 0x13c21f9cbc90c16 0x105439a43fd811e))) (q (q (w 0xc5422244138826 0xb8c04382dc862b 0x1cd42ca8321065a 0xc5419c83370882) (w 0x174430a8887109e 0xa941ad8361069e 0xb76231804c810f 0x1c5a18ac8fd0099)) (q (w 0x10b435743218f22 0x2dc3be441b91ce 0x2ebc2b840b78da2 0x110631c8bec885b) (w 0x110e40b84c100b1 0x2bfa225c4fb0099 0x13a4225445f89ca 0x2312225c359089a))))) (q (q (q (q (w 0x132230c04d0c9e 0x29fc607446389f2 0x1664032446591d2 0x122627b804c88cf) (w 0xcc407865f0ff1 0x17642f383e2892f 0x64c579859f0552 0x1a144b082e30932)) (q (w 0x27ac02644b98066 0xd5601983548977 0x133e2da899305dd 0x1c5a274c9db0f29) (w 0xddc02644f79682 0x81e272820686ef 0x13227ac4f50099 0xcc13944f990ea))) (q (q (w 0x816272820484e7 0x111a1c2c4e50709 0x141402644478066 0x140e019852289f7) (w 0x147a282c0330a39 0xdc4026451b8066 0xdd61ba804c86e3 0xe1a1c1c4e50705)) (q (w 0xdf4026438789ca 0xdee1bd804c86fb 0x1362279c4f30099 0xcc26a44d98066) (w 0x135e01984d689ab 0x1112215c0330855 0x7f402644458066 0x141e283804c83fb)))) (q (q (q (w 0x132100c2010099 0xcc26d41ff83fe 0x1476019857089b7 0x252228fc95f0099) (w 0x139422a452189ca 0x148e019890c88ab 0x42a294c0331361 0xcc2d1410b8066)) (q (w 0x15c64f1804c8a97 0x18aa2bcc98b0099 0x139451c458f8066 0x142e285804c8b2b) (w 0x16ea2cfc0331649 0xcc2a245a38066 0x169e01986848a8b 0x269a2d9c0330ba1))) (q (q (w 0x278402645b98066 0x16f640b804c8b77 0x1322dfcaab0099 0x1a7c02645c19562) (w 0x102627284088b8f 0x1322e4c0330d0d 0x272402645d19552 0x176627289748bab)) (q (w 0x28422f3c9270099 0x139453a45e989ca 0x180e01986728bdb 0xfda0fcc1f90099) (w 0x139456743f78066 0x185601986828c0b 0x132311c0330dbd 0x2dd40264629918a)))))))) (q (q (q (q (q (q (q (w 0x10be019842e8c57 0x13231dc4e512a1 0xcc11c464790ca 0x194e272874e8473) (w 0x13232bcb9f0099 0x2eec026465b8eba 0x19ce5db804c8cbf 0x132252c4e50949)) (q (w 0x26d402646839772 0x1a1e45d804c8d0b 0x13234fcb8d0099 0xcc2804187830e) (w 0x1a8e01988428a03 0x30f2352c0331089 0xcc42346a78066 0x10ee019843a8d5b))) (q (q (w 0x4aa35ac0331061 0xcc318412b8066 0x1436286804c8c63 0x2d7a366c0331111) (w 0x210402646d389ca 0x1ba6653804c8dbf 0x132379c0331165 0x13943ac470f9982)) (q (w 0x10a601984288e2b 0x27a2a3c4e50a8d 0x174c026409f8066 0x188601986208ba7) (w 0x17ca21fc4e5087d 0xcc01f45f389ca 0xdce2728372807f 0x13202cc0590099)))) (q (q (q (w 0xcc2d4471b90d2 0x1cce4c9804c8b53 0x1323a2cbeb0099 0xcc42646618cc2) (w 0x1d3e41e804c8e97 0x27923a8c9910099 0x13944dd47558066 0x39e01980e68eb3)) (q (w 0x1320aec03302b9 0x2244026475d983e 0xa16142804c8ecb 0x1323b9c8c70099) (w 0x139449842f185e2 0x18ce319804c8eff 0x258a350c0330d41 0xcc24c47978066))) (q (q (w 0x18d601986348933 0x11223d3c0331055 0xcc34544498066 0x106627284188d17) (w 0x132288c4e50a21 0x139434a44ab8956 0x13be27284ee8d2b 0x10ca2c4c0330b11)) (q (w 0x139456d443389ca 0x15b62b6804c8f5b 0x25e23e4c9770099 0xcc49a47cb8066) (w 0x62e0c5804c8fbb 0x1323f1c9a50099 0xcc4ea47e591aa 0x9d601982748fd7))))) (q (q (q (q (w 0x1323f6c033130d 0xcc07e47438e86 0x176e2ed804c81fb 0xd7a2c3c0330b0d) (w 0xcc472435f8066 0x77e01981de8fe3 0x74e272803303a5 0x7921b2c4e506c9)) (q (w 0x13940ad41e58066 0x1fde4ca804c82b7 0x273a400ca070099 0xcc0f648038066) (w 0x13962728cc483db 0x132072c03301c9 0xcc16946938d26 0xc46019831085a7))) (q (q (w 0x288a161c0330585 0xcc1ec48058066 0xf8e01983e287b3 0x21a1f9c03307e5) (w 0xcc21640878066 0x10b6221804c8067 0x132221c5090099 0x133c02641f583ea)) (q (w 0x133e1bb8b14809b 0x32284c3cb0a61 0x2f820e7c1d1039e 0x1f640e8c5b3089e) (w 0x204630a8792901b 0x1366389884909b1 0x205638888d913f9 0x2d6a40bc59f0ca1)))) (q (q (q (w 0x31f43b4482b88f2 0x31f43b5482d8f26 0x20f63348be49063 0x1ea2420c5b117ad) (w 0x15343c448319062 0x79c2a548438f2a 0x211e2a6877c908b 0x1d8c425c6070b4d)) (q (w 0x213623b84e28ec7 0x42c15e85530825 0x1d8c05d80c10f22 0x1e46098876a8ec7) (w 0xf2c3c88a270215 0x168a3c8c6fd0dba 0x15dc3b54863925a 0x3204646810a8aef))) (q (q (w 0x108420881d710cb 0xcf40e1885090cf 0x21463ef86af19a2 0x2d74434c84f0b65) (w 0x21441a884e308ee 0xbbc3b387df0f5e 0x12dc26184c1042a 0xcd442684728ecf)) (q (w 0xa942d38a3512c2 0x130c032816b0822 0x13043b386e7096e 0x108410a82ef10ce) (w 0x196a3b3c161116e 0xc5404c84e30b56 0xddc16486830cbe 0x85445b8b1b0ece)))))) (q (q (q (q (q (w 0x12dc0b0815902be 0xa0428f42c9883a 0x55c12442818592 0xbbc55684fd1266) (w 0x108416487cf0502 0x12dc29e82150822 0x7b2124c4b70b76 0x31ec299869b0466)) (q (w 0xcd419e84e303ae 0x5840ac815f085e 0x7b62a285d70906 0x108437288b703b6) (w 0xa0625b81610822 0x104414083cb088d 0x2a9a140c59f0c3e 0x320414042c986a2))) (q (q (w 0x1b9445b84830592 0x14f421084b702c2 0x926124863b096e 0x13f417783d10b45) (w 0x85425b8539120a 0x14f426080588503 0xa041a8c4b70c76 0x1a8429342818492)) (q (w 0x241426080c307a2 0x9241a882ef122a 0x6a2140c2150502 0x75c26087b311a6) (w 0x113c2d9860d0c8a 0x1eec304879d0272 0x6a625b85bb0012 0x2d9a1a8c4830591)))) (q (q (q (w 0x12dc0b083511466 0x55c0d48ae90b57 0x21e20d4c2490502 0x1e1c22785a703ce) (w 0x12dc0f642818c12 0x256424c41ed83b6 0xa0410282e3089e 0x28cc00987bb0c12)) (q (w 0x85429c84fd03da 0x16ec0d4816102be 0x2d9c2088249096e 0x104421741ed83b6) (w 0x7b41e5810a8503 0x7b60d48b670822 0x15435645d78c76 0x164157842c8c13))) (q (q (w 0x42c3d383cb05de 0x1d0c0b0879d1842 0x14f4208859f0c3e 0x9240d484b70bae) (w 0xcd4215442d842a 0x146c3f6847709c6 0x20cc30f842d046e 0x10440d485a70b3e)) (q (w 0x12dc29c84fd0a7a 0x11dc5ae82ee8353 0x130416487df00b2 0x289413342c9842a) (w 0x258416486af0386 0x30842a285a70ade 0x1d243e787af101e 0x130c03281a9100e))))) (q (q (q (q (w 0x1d0c0f6824902c2 0x12fc25b85d70a7a 0x18fc10b8be482c3 0x6a60a985670cd2) (w 0x5ac44b816b1811 0x258426684c300ca 0x13f427681470b4e 0x169c47a84b70a72)) (q (w 0x7b626087d88387 0x120c292837f1151 0x63c17786a50aa2 0x7b418f82610fd6) (w 0x13f4287806502d6 0x28343f985390b32 0x12dc10a81c3089e 0x1b8412484bf0a2a))) (q (q (w 0x89a0e1c63b02c2 0x12dc29c84fd097e 0x70c0f385a711ea 0x219417741c382c2) (w 0x85420884c100b2 0x109c18b848b03ae 0xb840ac8539074a 0x16ec0b0853d0492)) (q (w 0x11120b0c1c3096e 0x3c14641c3867e 0x16e445f42178012 0x255a113c8cf0e96) (w 0x43c64a42c98026 0xb860eb8082821f 0x52087c10f02ad 0x114576437f825e)))) (q (q (q (w 0x15921d2cae9192a 0x4141ad85e5054e 0x89c19b85fb0c16 0x233c51a82e3069e) (w 0xfa426088bf0e5a 0xaec64a83cb097e 0x4c43cd87a50e4a 0x17140b5821e844f)) (q (w 0x8cc153c0ab0a8a 0x2a3c08080f90aee 0x28c59c8905044e 0x7540ec80651606) (w 0x10942088131074a 0x43c10b84211182 0x2ba464a804505c2 0x2ba42c9812502ae))) (q (q (w 0x10940878217053a 0x1d2a051c1570846 0x13042fd88cf010e 0x1c340ea8065069e) (w 0x2ba438586f70e06 0xfa439684bf0796 0x17242e34087992a 0x13043278535119e)) (q (w 0xb54396808709c6 0x10441e584bf07d2 0xa7464a84210e16 0x108c3828593084a) (w 0x21e051815715d2 0x83c2bb8915054d 0x7545978065151e 0xb8437d80870106))))))) (q (q (q (q (w 0x2ba464a8593008a 0x28c382829d024a 0x22740ab8423084a 0x21e1e882b28107) (w 0x1ec01582d70781 0x158c2e582688057 0x79c110810302d2 0x28e08d85450b8a)) (q (w 0x19ca087c5f90b65 0x2662f383150132 0xcaa0eacb510f91 0xa94030833b021e) (w 0x131c3b8877d0e9a 0x75417784c5097e 0x295c1ae8618841f 0xce43b6877712e2))) (q (q (w 0x29fc17783090796 0x1bf2113c7790ede 0x13143b842698256 0x169c3038227054f) (w 0x15dc1e5810b0c06 0x29fc13482ee844f 0x1dbc3bc8a150d76 0xd741ca862284d3)) (q (w 0x17841b083ec85ab 0x89c50982d50c32 0xc243b687770686 0xf2c2bb86030216) (w 0xbbc28a85a711ea 0x89e3bc876f14fe 0x1864195c2c50789 0x9a41adca1305aa)))) (q (q (q (w 0xbbc113877d097e 0x1dbc3b6877714fe 0x180c08583090ef2 0x169c4b083cb0aee) (w 0x1db43bb835a844f 0x15dc301810b0612 0x9a62d389610796 0xd6e19d872b0ef9)) (q (w 0x1bcc2d182c50bd5 0xe96260877086bb 0xd721e2c7630bed 0xf141778837064a) (w 0x105430387810dfa 0x42c2d38603044e 0x1c743bb83cb0eea 0x1de43b785770eda))) (w 0x6bb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134342),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,389329552765864932019075665589778470084630),(18,7261402253752649268110111027814434),(20,963884132261617799),(21,532377693172994132397702389902),(24,118761685377159),(25,5756032695184392445974),(27,7896138809285666750528),(29,1121499123834839191),(31,136354073075846),(32,6752269527285920596103),(35,53199119357152700186869899),(38,14362230870),(44,995415378846400626),(50,1425454),(53,6494042131851751071879),(55,842269347316768798),(57,932341339932188702),(59,113811735502881),(65,16175046689),(67,66528037494840),(73,1117020815256895700),(74,100616991981689),(75,954879131560116373),(76,68917110632761708053446770),(79,136355549470854),(81,2332640531850117846308805415280671),(84,534854175943384603354314457224),(91,8855256894083166822423),(100,118477903405421912725274630),(110,117659959230615),(111,616563056342643179739413627014),(114,8080619704192298385422),(115,1072111387911702669827462397966),(116,1080966727188471920),(121,111834272372428192889913394),(122,136354140340344),(123,55616380669045303061651592),(126,247607957531388113819781029905),(132,13355960682152842616874),(133,6174736416),(134,222853085791537283609869303823),(135,335),(140,2435231456198285082630),(145,1288047087694561294),(149,50033617788953),(150,136903090692231),(153,1121528812863414350),(154,10201727009),(155,9187564030579178864813),(159,116010826260627),(160,12618090910408099094550),(165,873790146729820294),(166,873792345753075846),(167,873796743799586950),(168,124804368777350),(169,26911473698),(170,12282019961),(171,1277985),(173,6863013050369096867955),(174,91282533294900588231122958),(176,16174653495),(177,55315034689386229911437448),(178,1026919682631073959),(184,3689592034413173293062),(188,7969961809431198228630),(189,74961407666921881160179847),(191,11678310537),(192,1121528263040491673),(195,1121528260960067698),(197,136903694557298),(201,163831125229611),(202,163834346553387),(204,8154442784060074475720),(209,1053937981860438154),(210,4464621008333490618393),(212,61484056204830836598139122572060975138),(222,416),(225,1585329197416120397),(229,4132521059414798778384),(230,4132521067661337313296),(231,8412526042863006523531),(232,63229167231018),(233,8634058074994229567538),(234,986406528108871734),(237,136905372663886),(238,968389382498607239),(239,4464621016580431929376),(240,128650578780224),(242,123314123359377918959812633),(246,132506855489614),(247,513446645296685062),(249,828762948898177171),(250,824258247879999602),(252,1121520564580032626),(253,12987588777570174885920),(254,102816619585650),(255,100617327632498),(256,102816350888050),(257,837769598330101906),(258,819754100241612915),(259,837768498751094899),(263,8670956103025092378655),(264,15839207605),(267,13087424545),(274,8855405529915917942896),(275,9187455941988896890934),(284,4464580488031405129753),(286,4427668968992734986264),(287,1630431714076123171),(292,132505849405495),(305,1053962164874338334),(306,842273747310395539),(307,6711361570),(308,70730167154102156806250550),(313,1441187618644951072),(314,96723216208173269390852128),(320,14831714336),(322,16376160370),(325,4464621020978478514208),(326,80273610948641),(327,121510465020110),(330,118210990121095),(332,1396146124410445846),(333,120410953392322),(339,129204830715958),(342,247614002861602096447494873094),(345,66528037503032),(346,4169414566806020440098),(347,113263121064070),(348,117661167575174),(353,299612925268085654981729255458),(356,564565645203929936007949082760),(357,131957033328807),(361,15052993568094625726489),(362,517967839459205205),(366,1121525514999611506),(367,111830066050899828258783266),(368,8892267487368991350920),(370,490941842641739810),(371,1783483732595408971),(375,14362787926),(376,9187564037178060767346),(380,9150665968455334092833),(381,995415378242396298),(382,1053955576194228362),(383,100617059360889),(390,120960105144491),(391,282277532887434871271873200134),(392,265743168031678489),(393,1121496924475826326),(394,1017933926738837618),(397,100949475293838794884833294),(400,1116941091468476446),(402,136351656902713),(403,136355616063566),(404,1504246261309063182),(405,1612342548507533385),(406,1504245711217672206),(407,972895731106562248),(420,132505178316830),(423,428),(424,9187564045973415370897),(426,62129386946608),(427,1080983221607956624),(429,8117490730416808255542),(430,8043757809418904690742),(431,2332742053814889271279055465103374),(434,1666451723256750181),(436,12470404365078758055954),(437,972895730301067417),(438,544986688108634168),(440,118211795902578),(441,986405980030984307),(442,120410819158130),(443,120410953375858),(445,118211661160562),(446,120410684416114),(447,5387097863744825597983),(448,981902380739747986),(449,963886882650996851),(450,981901281160478835),(451,981902380672106611),(457,1080943082922696719),(463,123616022718837904980041743),(464,32439351566358),(466,132503365599286),(467,579418808948415062281202778248),(469,2028461336664185536118772591681542),(471,916185044347752594079337824315),(472,1540279456911474758),(473,1540279456911474710),(474,1540279456911376406),(475,1540278906820018198),(478,1121499123901980838),(490,1116976276444995614),(492,34760639186039658925834274),(496,2434136767347830231678982132613144),(497,481935193277063238),(504,6775032974612055878588697816588305),(505,247615514129561559683486105606),(506,136354006220952),(507,7626485626920758319577906935300162),(508,117661569179712),(510,1666395090623021075),(511,66528037437488),(514,119859250954271),(516,8043753311868269699187),(521,14315123812294747291714),(524,9187460449436949430387),(525,871584749912809560241613758496),(532,292764765259038737),(535,6174670880),(536,28723126303),(537,1103501769634365555),(538,1585333594590093344),(539,11437499272096353927190),(540,1012721393541574235948188950542),(541,355810211233259542),(543,8043748803866770071667),(544,14316285755843425353766),(545,1121515066619011186),(547,193520221224992),(548,986336702744494102),(549,97863179329587),(552,194621209395299),(553,1026942225236975816),(554,1859699),(559,136355281010803),(560,136904902590578),(561,136903291977842),(562,75264487676552129801552041),(563,12550774830),(566,30226576958603994689978374),(574,4464584989983174574114),(575,14698561611),(576,1621361844068098120),(579,75264672225056010184048814),(580,134155586650226),(583,1666430276136091730),(587,74962034874184199735730190),(588,58830449360938),(589,23879015370789649801011222),(591,124523824041323385426673696),(593,14765162529),(594,1062978718233084019),(597,56524034345510701504708722),(598,213312772874316),(604,145657470380010445446106410106630799998994),(605,968387179649851506),(606,1080994218401956012),(615,8634062633025789837426),(618,1657386792527921232),(619,1657386792527921200),(620,13577884581332884258846),(621,1657386792259289136),(623,7674638253969699381384),(624,1585329197415661585),(626,1103484175300837491),(628,108207716130400749442613306),(631,1053906092197036062),(633,134704335839346),(634,134155586912370),(635,136349643120670),(636,7158178972145177116786),(637,16712114290),(640,13873626949019069382712),(641,1693419987324829752),(642,1693419988130267224),(643,136905641074802),(644,1121530463204606041),(645,124259244089458),(646,131957100290162),(648,1053906092197150770),(649,14497112150),(653,1693419988130267192),(654,17594266599438),(655,120410953302130),(656,1103499570611110003),(657,13872496542212319518776),(659,1117005969499996217),(660,3247018814125625311254),(667,490950640211206178),(671,9003092100538456178875),(673,873801144329126022),(674,432),(675,1053905539421437990),(676,8412701704141678436551),(677,30790016974870),(678,62128313196576),(679,34156139315207796238442528),(681,1751936541212688390),(682,11437499272096421175318),(683,1769950939722170374),(684,3416435),(685,1787965338231652358),(686,1360117327257264170),(687,26039058466),(688,4206308040657774854162),(689,1823994135250616326),(690,1842008533760098310),(691,27448344610),(692,3449143),(693,170981038243878),(694,9187505488181733982322),(695,3547439),(696,136905037152370),(697,75264635255014367493210306),(699,12214255649),(700,842273746773524594),(702,3514649),(703,1080992018103337110),(704,819734300173066256),(705,131948912058401),(706,1932092074401251350),(707,508942495779250208),(708,63779392602162),(709,3514655),(710,16926990841650492131688462),(711,396364600662482975),(712,26643038242),(713,8892357580805304238225),(714,8043753311868605218931),(715,27112800290),(717,1121514516997619865),(718,3186987),(719,413),(721,66528238829624),(722,1695790),(723,420),(724,30239724224526),(725,9187564022881792008337),(726,26599578134329822517215302),(727,136905305555157),(728,136905305284789),(729,424),(730,14362820694),(731,96718529974000387191210001),(733,16712040562),(734,986407080079966322),(735,75264044972715907516743794),(736,75264524628595319854661746),(738,3547447),(742,80273610948709),(744,124259378307186),(745,1017933924591100018),(746,8080646800015688802418),(748,9187460451637516640371),(749,616563056490262173825807876210),(750,30226318681666765529038854),(751,3318099),(752,14942313105852063088706),(753,80273610948638),(754,15052993570294320398402),(756,56221802904120042653270131),(758,6863013045421294633075),(759,5050894460773731803735194545209366),(760,3813882065300745528671451802935509176373493791),(761,65894390196772981538078835),(762,121509458231453),(764,3481935),(765,3514703),(766,130873119303291546473119766),(768,1080944184179867760),(769,5906235424),(770,56221802904120042653343859),(771,3449175),(772,247724370938814481),(773,3514711),(775,1666395091227000882),(776,50583440990233),(777,534855082268526168386226962446),(778,63229099819046),(780,30226576990133590396829762),(782,203417369329699),(784,8080583679793862803478),(785,63779392733266),(786,8006679645647136759950),(787,1053922586415644778),(788,136904365719666),(789,1099002568590942322),(790,8296332496021207130562548075782162),(792,4464580488582167724070),(793,75264044905149266641756274),(794,481935193746833487),(795,83572547919905),(798,1974318),(800,3416427),(801,1585329197147611168),(802,3481963),(803,102816619511922),(807,1917155),(809,9150666053125447975027),(810,1504253408134668358),(811,136904768422002),(812,986406529720049811),(814,75264524646610818211381424),(816,127243907139973094836723750),(817,100954161302780018401296398),(818,747788327911460538984306098190),(823,1859759),(826,15052993573043837698114),(828,136355885244595),(829,1117022464725639347),(830,117659959230487),(831,927841583091802154),(832,4169360520860974448654),(834,16711909490),(835,136903694680178),(836,128106930692230),(837,48384350666774),(841,75264635300050911911919730),(842,981904029939548275),(847,9187505476087374389362),(848,48384350740502),(849,63229099851818),(850,26391433527334),(851,206716307021912),(854,30239791374350),(856,1116994974383554617),(858,2398328957001978265617),(859,684627416971264024),(860,990878239953158289),(865,131956093894768),(867,122406174417886809864421391),(870,36574212409953077693005856),(873,56221839838157081272451187),(874,136353804386393),(877,11142342363015744405542),(879,9187496482082259132530),(884,1121528260959985778),(885,35737819283481),(889,66527433523256),(892,202317723697225),(893,136905372303390),(903,120410952876146),(906,6863017558368448749683),(908,247611886577249404252552691743),(909,873801143792222322),(911,819735405792378934),(913,837749804301860922),(915,80273610948672),(917,16175038669),(918,14362001441),(920,927821796849270862),(921,12550856818),(922,14315123807345938333762),(924,981864992377716826),(925,13356433560114186379343),(927,66528239034456),(929,14295474290),(930,136904969658482),(931,950361788171845811),(935,107214867447922),(936,873801141309194354),(938,1585317101915709472),(939,8412701700842807967889),(940,70730241085243671257890931),(941,873801144329429126),(942,9187496482084272898162),(943,544971292731113504),(944,120960977658003),(945,164715775270639916533841368610751128010783),(946,136904365981810),(953,136904768684146),(959,1103481976277581939),(965,963872582959571002),(968,119309226737718),(971,36574286156372784414244886),(979,1585333595462623264),(982,986405979695497331),(987,824242854582894678),(991,222108462825515),(993,128657693302890),(996,120960977657970),(997,7261850416460390540073285286486058),(1003,12322780866295170981919),(1006,13873068499916428869662),(1008,7261716727096987752094959770746959),(1009,8080511648040630501465),(1010,1017931725836279922),(1014,97311141593120),(1016,50582836731921),(1019,986407080079573106),(1022,19646778751849431402987537),(1024,968391028141899890),(1025,13577312604387119996975),(1026,66526292607008),(1028,118761685672083),(1030,8634004031248475471914),(1032,8633913959253377761318),(1034,109416420269323771116380190),(1035,369),(1036,200118431989836),(1037,131951059410991),(1038,1504246261309063238),(1039,7600508964515795796040),(1040,66526628151328),(1041,24025825315),(1042,1026942225639678146),(1043,11142342353119804121105),(1044,767557281178026244116104527878),(1045,13208413755560453562406),(1046,886435797151788246415526281263),(1047,136354073100408),(1048,108207494751454168286232623),(1049,3449209),(1050,131956093829232),(1051,8412692696941886718105),(1052,1585315452715278367),(1053,1693419988130340952),(1054,14759061656808184365106),(1055,13651581469692323971154),(1056,75264487545936744753184883),(1057,8855364999164310536224),(1058,517946396499173398),(1059,8855256858896579870752),(1060,131951059673118),(1061,343),(1062,1085497266528452713),(1063,3481959),(1065,1080984316958097520),(1066,927837185045168150),(1067,1058466873409683663),(1068,284756435391235138336973930502),(1069,8412670175645416308881),(1070,616563056268892237742038507655),(1071,3547423),(1072,828762948495417479),(1073,120954399948856),(1076,359),(1077,100063678767134),(1078,13208693013374449762374),(1079,972895727079022663),(1080,11142315338119512449038),(1081,4464621008333423632416),(1083,11437526296992653131814),(1085,1121499123834757255),(1086,16375980203),(1087,1121523864993988761),(1088,103367400738063147782823967),(1089,963850593868234838),(1091,3514721),(1093,72544183090809514660061227),(1094,14698127393),(1098,968376736504201363),(1100,14698537165),(1101,3481903),(1102,229),(1103,1396217593001721878),(1105,1855545174051389472),(1106,1697887849535553558),(1107,2629943),(1108,1049457474863251662),(1110,26599578080260235488075790),(1111,2547999),(1112,708167595791243854139286085654),(1114,30225580672271335293075471),(1116,1117010367546597430),(1118,708167596529302768272017711126),(1120,14630469665),(1121,14430003350),(1124,136351723864128),(1125,188030850195478),(1126,5050916747324758651723824525041798),(1127,13825064993),(1128,1612355194635993126),(1131,968389382431228038),(1132,128650578780190),(1134,15704342561),(1136,1121523865061097589),(1141,972895730502393991),(1142,842274297670213779),(1143,111838994275035350898917435),(1144,131955691233424),(1145,1121530463741739208),(1146,3449203),(1147,6494024117452704669832),(1148,12550856851),(1149,64987400504012844940984455),(1151,1802273),(1152,1794243),(1153,10551893420373096783894),(1154,16643981345),(1155,1531955),(1156,513468638280433670),(1157,450396248902615046),(1159,11142315338119445266446),(1162,136351656124446),(1163,9150639005139001606187),(1164,1504264403787833418),(1165,14161502355),(1166,1612342547366469679),(1167,108203325485551235583631439),(1168,121510733398094),(1169,1657391190909509649),(1170,12482723873),(1173,14698127477),(1174,1802357),(1175,1117024661197946937),(1179,120410953302163),(1180,14698561693),(1181,14765433011),(1182,958557),(1183,30226318681666765529079842),(1184,56220437682920203387068467),(1185,9150666037728257966112),(1186,10551929453568162258958),(1187,14765695187),(1190,1080983771161509969),(1191,1396146674501828655),(1193,64986551913254707258335368),(1198,972895730905194646),(1200,3449191),(1202,118211594215559),(1203,1080977167783157775),(1205,14698561741),(1207,968389382498336903),(1208,1540279456911474767),(1209,136351858401432),(1213,1080977167783485511),(1214,136903694032953),(1215,7158178969948368552070),(1216,131955220422686),(1217,15052993573043099418649),(1218,824256600021844102),(1220,121510733349058),(1222,131955220422720),(1227,15772377293),(1228,1080966170586767418),(1229,15772115083),(1230,120957084827796),(1231,118211594494102),(1232,6715398548333900587023),(1233,1116976274834137118),(1236,810745251450986526),(1237,972895730905047175),(1238,100616656593031),(1239,916185041101089603360561643579),(1241,13577312604387052888111),(1243,1585329197416046624),(1244,1657386792527921231),(1247,61146942257474661108179847882746691650),(1250,824251651682672790),(1251,450396249506594822),(1253,118761685926023),(1256,1080963973643624487),(1257,828762948696916136),(1259,16376307923),(1260,1745107),(1261,1612355194636222534),(1262,130305953980587),(1263,12322785372643577421855),(1267,131957033336999),(1268,117657945956491),(1270,136903694672053),(1271,1121530461929537689),(1272,11437373169657520209951),(1274,11437373171306787553299),(1275,96718234826095207838384153),(1277,990871090912706576),(1278,13355929156955920621615),(1279,968374537145409671),(1281,8782530966338077492384473463119886),(1282,1666466560019808338),(1285,1950089428668301334),(1286,1053944575104409658),(1287,14765744203),(1289,1053942376081154102),(1290,9187505488733100589209),(1291,118211594018951),(1294,893021),(1295,110025605532102609328504906),(1296,16712040629),(1298,11142315338119982219311),(1300,16175161564),(1301,14697603147),(1302,968358042658750528),(1303,6643924998),(1304,118207567044679),(1307,61579966644258),(1309,4624906907208693519405783526310024),(1310,37887480772766443279360020708420886664),(1311,916177787583101432530488442964),(1312,7674777867756701311112),(1314,1630361895557636173),(1315,24227119138),(1316,477436539975327778),(1317,1026941125658214594),(1318,1837534626181881928),(1319,1932087675817869326),(1320,13624631435),(1324,15772115117),(1326,1666466566462398514),(1327,131957100216437),(1332,15827824379233628250182),(1334,132502694854686),(1335,1117021358502338659),(1336,134156593627341),(1337,13651581526867331268658),(1339,15089733922307694649350),(1340,1666452823103922226),(1342,12618090908207934595091),(1343,9187505488733838868674),(1345,1666452816124461138),(1346,15772385453),(1347,16711909557),(1348,113259361722383),(1352,1121523865061089449),(1353,1062978719843696715),(1354,65288746528717261354746001),(1355,1630361895557636170),(1356,14765236257),(1357,120960574972061),(1358,13651113095330338922539),(1360,112443752355270242096283730),(1361,1504250109666910222),(1366,16376537261),(1370,981886985562406943),(1371,117571245988261525983584279),(1372,1116992773615525945),(1373,450396249775202322),(1375,134155050057884),(1376,15839485982),(1378,20066369570),(1380,11437499272096421175334),(1382,128107534688406),(1384,16175030477),(1385,12550529163),(1386,14698496157),(1388,120410819158218),(1392,128107467563142),(1393,119311374540934),(1395,12617969311018801094687),(1396,1179681),(1399,8855274888140710928435),(1400,113253993013263),(1401,2435231451799701569542),(1403,837768498281513018),(1405,12550774923),(1406,98967590600734),(1409,98967590600768),(1410,16711901397),(1411,995415378779332754),(1412,134156123463818),(1415,1117012564556595289),(1416,12322906976431257542726),(1418,1053962723422486666),(1421,1974499),(1422,134156526633132),(1423,99516541018265),(1424,1121530463741477031),(1425,35737886392352),(1428,13577348635934797078575),(1429,1657391190910009392),(1431,1085466478122246174),(1433,1914091969341636678),(1435,1044953873154768926),(1439,963883580156223566),(1441,134704335896755),(1445,9664208929),(1447,927841582420713487),(1448,121510733201462),(1449,1080994218401956011),(1450,1504250109599539217),(1451,19949416089176351397003270),(1453,1612351895698735142),(1454,13208337178971343347759),(1458,13355924648408021327914),(1459,16175038637),(1468,1026923531659968651),(1470,68915671629080378624761991),(1473,136903225057464),(1475,968374535332282392),(1477,1080943078694838302),(1481,968375087236694151),(1482,113255536713758),(1483,1026919682631098536),(1484,927840490828922958),(1485,927841584031326247),(1488,8633913996085943459883),(1493,119857236893726),(1494,963872585039691799),(1496,1116992771199459367),(1503,12322816897841237450783),(1504,11437373169657520111647),(1506,27112939559),(1509,1080965627274182828),(1510,72543223806133317556904078),(1513,91284894117785883143168038),(1515,6863017558368784269427),(1517,1693419988130340920),(1518,15054155518791807418406),(1521,14351864157160289329175),(1522,13726043988680449474610),(1523,87971467567251),(1526,13283268087715690463270),(1527,14351864159359312584710),(1528,3689646084755191750662),(1529,14353179240691906969638),(1532,136905305702581),(1533,7342509607433160083541756932866082),(1534,200118633341003),(1536,123324084731801904668434451),(1537,932356183070220359),(1541,13208310157373579124783),(1545,1117024663345430617),(1550,136903694655641),(1552,8892357580804700258461),(1554,7158165463545855164550),(1561,14631256128),(1562,981886983012081680),(1563,1523770),(1565,132506923524253),(1568,1360119526280519694),(1569,8043744286519219970071),(1572,12550848566),(1579,1117012562408857631),(1581,16107659376),(1584,824242854582894622),(1585,13872496536164938293303),(1586,1612342548507516966),(1589,15839486109),(1591,1080962878159519856),(1592,111829881506892948957519927),(1593,7674750846159474008206),(1595,119859250200607),(1598,13208386729564038422575),(1600,10470162465),(1601,134156526633141),(1602,8855491099955487432747),(1605,927843781712404495),(1606,136349911556183),(1608,1117012566838542367),(1610,1245217),(1614,10470228001),(1617,1080983769819512863),(1620,981897980947316767),(1627,990911777272397855),(1630,119860593377358),(1638,1080981568514555993),(1641,1117010367815032890),(1643,15089733908563597926423),(1646,1504264403787833358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148c37982c50c31 0x20cc3b68777064a 0x42c30183090b4e 0x20dc3c085770796) (w 0xd741fd87790ede 0x131413442c5844e 0x4ec34b833d0ee2 0xb1417783f50f22)) (q (w 0x180c1ae83fb0dba 0x89e11383cb0aee 0x89c36e842506b5 0x2e84509849884d3) (w 0x89c16d82eb0ef6 0x2e840e842c58e9a 0xc7425384b10ef6 0xcd41348771058a))) (q (q (w 0x89c3a686dd084a 0x31242bb83cb0c06 0x1534261877c844f 0xf2c2bb84c90ee2) (w 0x211c3b84227844e 0x23d42d342698aee 0x39e05580e6858b 0xbae11b83d10515)) (q (w 0x10ba0adc0d702b5 0x35c21f431d856a 0xd7604b811686b7 0xa320e3c1c70c11) (w 0xb4a1e2cae900d2 0x1c3426088490ace 0x1a4409c86f70e06 0x10a2169cb870e02)))) (q (q (q (w 0xb4c06d80e3047a 0x1bdc3868215012a 0x26c0398065005a 0x1ce38086910272) (w 0x178c630812d07a9 0x1ccc1b98386812b 0x106428383808273 0x1a419982f50a5e)) (q (w 0xd342d7885a847b 0xedc1e5829f047a 0xa0c2d386070766 0x8f644e870906b2) (w 0x227414b88cd11e1 0xe1c1c18686870f 0x106436f43878136 0xa7c1c3833305ea))) (q (q (w 0x181c1d983b70796 0x1cc262864f0b4e 0x55438b8247047a 0x33c38483590156) (w 0xeca039c09b18c2 0x27a404a823d9096 0x26c1ac80ab00e6 0xf4411e40738e12)) (q (w 0x69204ac7090e2e 0x1c4c47987171346 0x34c64a8b870e02 0x1cc1dd82930736) (w 0x88c31441a58982 0xe1404f864f0d0e 0x69426082f505ee 0x26c1dd89ab0bc6))))) (q (q (q (q (w 0xb4c039423d80e6 0x1a442d833285a7 0x69411e82d3070f 0xeec4d583bf0bc6) (w 0x227404d828300e6 0xccc4ec885a80e7 0x14720d2c89d0506 0x1a439386b70252)) (q (w 0x26c05581a500a6 0x69606983bb1356 0x6940558ae90a39 0x1ad211ec05300e6) (w 0x1c9c00a8c250466 0x1ff40c7805085a7 0x18dc14189ab05a6 0x8a41de8b42876f))) (q (q (w 0x14bc5c1853313ce 0xedc346823b0d5e 0x2ac31b8b230466 0x34c1dd80730136) (w 0x15428e423b9036 0x1afc34d8127076f 0x1324032823b024f 0x69411e84c10666)) (q (w 0x69606980730156 0x18dc1db82611869 0xb4c17a804f024e 0x2ac14184c900ca) (w 0xeec4d580730136 0x892027c1a501a6 0x132426080650b0e 0x26c39386b70252)))) (q (q (q (w 0x34c1dd89ab00e6 0x10cc47941278466 0x193c26086290812 0x624108824e8253) (w 0x25cc25e8bcb00fa 0x132426083310252 0xbdc17a82ed00d2 0x88c06983bb0136)) (q (w 0x13e0d28127009e 0x49e2ca843313ad 0x14bc29984f3090d 0x49c1b8829d007e) (w 0x132444e89ab0506 0xeec04d82ed05ea 0x13c612804f034a 0x26c14183bb1356))) (q (q (w 0x181c36a83b2809f 0x4b401485b50b4e 0x8cc2c340db81b6 0xa0c0678c250c02) (w 0x130403280db0136 0xdc1ac80ab0992 0xdc098804f0136 0x36e02780730136)) (q (w 0xf1457487570665 0x49e44e800305ea 0x2c1c1c0839d0945 0x32dc0394127824e) (w 0x4e41c0839d160e 0x4a604d804f01b6 0x1920c4c89d070d 0xbd40c484c90066)))))) (q (q (q (q (q (w 0xa0c055837515aa 0x13c04d8073024e 0xce06d812905ea 0xbd40198ad90705) (w 0x13c04d80db0252 0x13e2c2834e8067 0x4e42da829f06b2 0xcc1df809b0156)) (q (w 0xd64027888280e7 0xefc01a8073053e 0xce055809b0066 0x1ce34b8c7d0d51) (w 0x97c0d1815f0409 0x20143d740db84c2 0xf344518618824f 0x1abc403841b0392))) (q (q (w 0x232c609812707a2 0x167c30588870766 0x49e57482ef069e 0x2ec2094c3990221) (w 0x17141d9821f07a2 0x8cc1a785450c16 0xe741cd810111e6 0xa0c42d834b072e)) (q (w 0x2ba403d889d06b2 0xbbc05581250aee 0x384016802701ba 0x132403284c10136) (w 0xcc43ab41018066 0xb4013807b113a 0x4e6019809b01c2 0xd3c3058c8d0765)))) (q (q (q (w 0x11820d1c2ef06b2 0x68c297852109e6 0x3c4077813b098a 0x26c06e80ab0272) (w 0xa0420640dd8066 0xf4402a89fa81df 0x3c603284490a3a 0x4e61c1852113ad)) (q (w 0x3c6264840701e1 0xd5c1688773024d 0xaec0788333066a 0xfec1ac8283053a) (w 0x22741ba84c105de 0xccc18b840c81e3 0x3c609c80f105d2 0x136434284910bdd))) (q (q (w 0x194420883cb08ee 0x1a94217860306aa 0xd145c5859f012a 0x1c440b587130d22) (w 0x40406e80f10dfa 0x131426484c100ca 0xb401a83590156 0xd6019809b01c2)) (q (w 0x26c58389470701 0x9844a04035806a 0x53438f844f09e2 0xd64141802d0c4e) (w 0x71c00a40958136 0x3762f1871f0c02 0x3ba070c4770bdd 0x19406e80d1026a))))) (q (q (q (q (w 0xccc264833510b6 0x26c2d388f5012a 0x130426283770066 0xd414183bf06de) (w 0x38438b4095913a 0x248c1aa844f02d6 0x1a4438988491716 0x1aba070c6fd0e22)) (q (w 0x20ac23b862311c2 0x71c3548073089e 0x1ce0b585a712c2 0x1aac1c9812f0245) (w 0x5ac44f807281df 0x1472039c5450b8a 0x1cc2bb80f19342 0x19442c580e101de))) (q (q (w 0x1324032859f069e 0x2ac26080950312 0xeec01983590506 0xd41bb836f077e) (w 0x4d40784095898a 0x37407780d100e6 0x26c1ac80ab00ca 0x1ce1a7858b0776)) (q (w 0x5c27889af0231 0x1db438f877b1426 0x19042d388f50e3a 0x132403940dd837a) (w 0xcc262809505ea 0x1ce260803506ee 0x38631388ef0e45 0x11dc41681e70531)))) (q (q (q (w 0x194070802705b2 0x23d432084c901b6 0x6f406e85c512c2 0x1cc42d85450b4e) (w 0xeec04d83590156 0xba414e82db077e 0x25417a828306de 0xd41bb8033098a)) (q (w 0x24b43114073913a 0x254203807311b2 0x131401a835906ee 0x1c5c43587dc80e7) (w 0x167c338864f0c52 0x5ac2d240958e26 0x25406dc1e30442 0x1bf42a285c50156))) (q (q (w 0x122204ac033098a 0x13f437e80ab01b6 0x15142e2864f012a 0x1c5a04ac4c50066) (w 0x20ac23b82330a62 0x1940b58c7d043e 0x1c4c04a84330992 0x1c441dd809b0156)) (q (w 0x169c4b085450b8a 0xd403980330dfa 0x101204ac4c1098a 0x14ea06dc8b10d72) (w 0x16541cc809b0866 0xd403983bb077e 0x1a742c0882881bb 0x1944d0805500b6))))))) (q (q (q (q (q (q (w 0x14742e282510992 0x29440c440e18a8a 0x25405580e10506 0xd41df80dd06e2) (w 0x31cc22940e18066 0x216c03481890276 0x1692077c89d0506 0x3c61a7858b1162)) (q (w 0x3be1b8840501de 0x22c407580ed1481 0x162c264806501b6 0x3c206dc0ab069e) (w 0x22741b8828310b6 0x2ac07080ef01b6 0xefc06e809500e6 0xcc00180d9006a))) (q (q (w 0x216c57440db8136 0xa0c01a80dd06e2 0xa72070c89d01b6 0x1a40c482ed18e6) (w 0xdc40708ae901d7 0xa0c01a83bf01ba 0x49404d800301b2 0x36644e803301b6)) (q (w 0x36e44e885b01d5 0x3861bf80d10269 0x38403980ab01e1 0x26c01a809501b2) (w 0x147402a85a481d7 0x1a744144015802a 0x17144d0805502d6 0x132403285450a3a)))) (q (q (q (w 0x3ac1288015002e 0xcc04d80ab01c2 0xd406e80d9012a 0x3861308ab4802b) (w 0x17f412c878503dd 0x3840b5855d0442 0x5c2a2856f0b8a 0xe9c032807d0382)) (q (w 0x2ac013802d0992 0x25426280730066 0xa0c00a885b01b2 0x227401a80dd06e2) (w 0x41c3a88722802b 0x1cc04d80150e72 0x37414180d9012a 0x1c0448a8586802b))) (q (q (w 0x101c58340278e26 0x13c601842e805b 0x1ce49d8202806b 0x16203ec1910b51) (w 0x6b44134095870a 0x121443f40d993a2 0xa5c20f809481bb 0x3ae44e829c81c3)) (q (w 0x42076c89d106d 0x22740064011913a 0x1e44e8006801b 0x16fa077c89d14fd) (w 0x227441240f1913a 0x46644e85c08203 0x292a093c89d1429 0x22745be412f913a))))) (q (q (q (q (w 0x4e644e869e826b 0x2de20d1c89d172d 0x22742a441a5913a 0x72644e8592838f) (w 0x28ea101c89d1479 0x22743194211913a 0x89644e885a8447 0x37a0b2c89d02c9)) (q (w 0x227442e40df913a 0x8f644e856c8477 0x176a127c89d1841 0x22740e74259913a) (w 0xa0644e82c8839f 0xc3a04cc89d0131 0x1a84027838b0122 0x24628e805d054a))) (q (q (w 0x1a12141c41d04b1 0x1bc5a542998822 0x90409a83bc80df 0xee4571413582be) (w 0x86610c8b228483 0x9e403281910931 0x1ee214ec78504fa 0x11d2164c703020e)) (q (w 0x9dc13e82d390d2 0x5ac16942d982d6 0x9f413b84c30ea6 0xba6524855c85a7) (w 0xb6626482d90ea5 0x9e413b8b330b65 0xb4c3e282d90f62 0xb6621086e285a7)))) (q (q (q (w 0xec2162c2c509e1 0xbb613d82771096 0xbde16987330ed9 0x1b043e680ab0625) (w 0xbb41e983d1009e 0x1db40fe827b04ee 0x1a143e642ed85a6 0x213c37189db0842)) (q (w 0x1f1413e82770b66 0xddc16c840a861f 0x1f04176829c85b3 0xb643da84bf0986) (w 0xbdc3c282c9061e 0x9ec13e82c4853b 0x2584436429d853a 0xb1614e85a703c6))) (q (q (w 0x95411983bd0f09 0x1e6c38181311646 0x258423a8167053a 0x9f4169876d0b4e) (w 0x12643e0429d84ee 0x1d4c0df84c7031e 0x1f3414e81c10362 0x11d406b816702aa)) (q (w 0x13c4b080530f6a 0x9e413b85a70a3a 0x1c0c098827b04fa 0x2ac169876d0f36) (w 0x1db413e8277058a 0x21ec0d1427785a6 0x9dc66b41a3826a 0x9e41cf851c84f3)))))) (q (q (q (q (q (w 0x1e9435f8c9503ca 0x9ee13b87010e4a 0x1a13ec0590d09 0x21bc278400790f6) (w 0xa3c205429d88de 0x24ec10242c586de 0xb4e2fa853c8593 0x85a16cc3df0215)) (q (w 0x9bc18e42178026 0x283c24c426f84ee 0xbde0e28a3685db 0xc3e3ed85270b0d) (w 0x50c10c87771405 0x151421d80610372 0x86613b85b31136 0xc3c2c381c5122a))) (q (q (w 0x9dc02f8552863b 0xcc613b8be280bf 0x63c129825b0f29 0x22c2af805f0376) (w 0x24bc10f821b03c6 0x1ffc3a0877d13a2 0x169c2b4830f063a 0x9a02fc5b31136)) (q (w 0x15a410f855f17c6 0x1d043ff89d10b4e 0x96e13b892f0efa 0x3aa003c135000d) (w 0x52463241358602 0x110c11e430f8286 0xd5e4028716868b 0x42c19c8be30825)))) (q (q (q (w 0xf8a1b8c2770c06 0x9dc21e8413057e 0x7ce0f98bd686ff 0x118a087c10f13bd) (w 0xc8c301438186fa 0x147466683238d16 0x4c43f486d1016a 0xe2e04e86c2870f)) (q (w 0x1c4c0988ab70245 0xd3c2c587950e82 0x243a1c9c2770f56 0x9dc2d9889b116a) (w 0x6c41c9855e8737 0x59c11682331646 0x1eac38981310736 0x26c3ff8741010a))) (q (q (w 0x202c1bc87e9013a 0x246c264879500ca 0x1df40f3860e8137 0x202c0de85590136) (w 0x214c48d879506b2 0x97a04dc6c3098a 0x113c405409d8716 0x1f6c1c387aa845b)) (q (w 0x195421743878e26 0x159433a8337054a 0x17ec28e805d0646 0x1eaa1c9c277069e) (w 0x1d0404283930262 0x30c04d87db0ffe 0x27a1cdc7130fd2 0xe6c3be80cb0626))))) (q (q (q (q (w 0xe2c04d8005070e 0x26c1bc86c28137 0xde61718a1e8137 0x156a1c3c277138d) (w 0x9dc000438b84ee 0xe6e13b85628003 0x10e21cfc2770ac9 0x9dc4df43a784ee)) (q (w 0xee613b8618876f 0x1cd21ddc2770bc1 0x9dc2f243bf84ee 0xfb613b855287ab) (w 0x18b21fac2770aad 0x9dc2f8440984ee 0x106e13b8a768833 0xfda20fc27715e5))) (q (q (w 0x9dc55d43f784ee 0x109e13b847c8847 0x1b1a214c2771215 0x9dc5f7442b84ee) (w 0x7be13b81ee885b 0x1b32086c2770219 0x9dc501443384ee 0x10fe13b89828873)) (q (w 0x62221c27717e1 0x9dc38c401984ee 0xf8613b83e0888b 0xad2229c2770ce9) (w 0x9dc07e42b584ee 0xd7e13b835e81fb 0x2d5a0f2c27703c9 0x9dc161446184ee)))) (q (q (q (w 0x118e13b84b88587 0xeaa209c2770825 0x9dc3b143ab84ee 0x28e13b80a288fb) (w 0x1512048c2770121 0x1944e882779416 0x1c6c03244878efa 0x124608283ec8917)) (q (w 0x3f204ac095160d 0x1b5c34786ed0db2 0x12e603281570dc2 0x12f62a2856f1881) (w 0x12e226cc2f515a9 0x21f4028407180e2 0x13244c28b43163a 0xcc3998003098a))) (q (q (w 0xce26082f5081e 0x1364019806900e1 0x14c03486648067 0xf1c077809e80a3) (w 0xa6c00a81c70982 0xc1b9840f1132 0xce01982f5001e 0x1a5a038c8af0441)) (q (w 0xcca1b9c77d09c2 0xe642178335038e 0x1044207800b0f5a 0xcca1ccc2f5081a) (w 0xd225ccae30202 0xdcc21788490186 0xddc177834f110e 0x10441ac84c10732)))))))) (q (q (q (q (q (q (q (w 0xbd42078033081a 0xd42108c80806b 0x262201ac2f5081a 0xdce17a840d001e) (w 0xa4c0c482af0f59 0xbd4005800f06e6 0x22e41d84293806a 0xd3c01380c30c16)) (q (w 0xa7c1778359009e 0x32721b9c51f081e 0x1dcc1b981250152 0xae457082cd0842) (w 0x541ba84b90312 0xa4c28f840f081a 0x3c00180350982 0x19401982f50016))) (q (q (w 0x3642c0400b8992 0x130403480511716 0x1942a2856f02ba 0xcc00580530992) (w 0x3c569800a801f 0xf341dc400b898a 0x10bc41c8655079e 0x167c30f85b30bf2)) (q (w 0xacc51888d0801f 0xd620f8b648067 0x2d6a028c56707a9 0x1954229406990d2) (w 0x2f41d684090153 0xaf4184846c81b3 0x626105811282bb 0x5041528a7d0219)))) (q (q (q (w 0x12542348500821b 0x159c17b866d03a2 0x82e2d9864504d6 0x1ffc2af83310e25) (w 0x160c3d542938e82 0xb361f684128573 0xbd63b9818b0afd 0x742072c33b01c9)) (q (w 0xf4c45642f787b2 0x100c2474373854a 0xe66090809086eb 0x532201c1670c29) (w 0x293c1a7414d9202 0x2bbc3be4413854a 0x123e06989a2883f 0x8cc1e58477166d))) (q (q (w 0x2c8c2a68355093e 0xe7c0f2449f8b3e 0x174082839e8973 0x1ddc0f282790a3a) (w 0xc1421744d98e3a 0xd3c2fd83370652 0x13861eb8050860b 0xca400f82bf0599)) (q (w 0xafe0828401103a 0x1d7a064c3f50191 0xf5c1df42cd8396 0x1512194c33106e2) (w 0x10ac2cb44018872 0xcc055821e8a1f 0xfac60e403382d6 0x148607081148a3f))))) (q (q (q (q (w 0x49401e803100f5 0x285a018cc9515d2 0x1ec002806d0a42 0x240768125007a) (w 0x32540188ae902ae 0x2ba401e8c948063 0x3ac07088fe80db 0x89400282951396)) (q (w 0x49406880f9014a 0x2ba40ab8c9500da 0x23fa036c0310012 0x1b401880090202) (w 0x1b644681568063 0x1ec03f81850091 0x230c4cf80ea8093 0x9fc16382d281c3))) (q (q (w 0x12bc1a940f982ae 0xf8c46e80f90632 0x23044678335053e 0x14f207cc2c700da) (w 0x325407683190202 0x49409483c08203 0xf0404a88fe8253 0x1b407c82170202)) (q (w 0x2540528128812b 0x3e410b810102ae 0x3341e34095992a 0x325407c8101012a) (w 0x1b463b4095842e 0x17d42a040f98e02 0x13545ed84a709fa 0x11e42cf86510ce2)))) (q (q (q (w 0x85c482809f122a 0x16bc15c813102ae 0x89407680f90062 0x85c1a3834d0696) (w 0x25419a8c9515d2 0x3e600a83c0812b 0x2612080c4a71099 0xcc2bb41299012)) (q (w 0x8cc26082b90252 0xf1406680a101f6 0x17140ab8031024a 0x24142d389610a8a) (w 0xdec1e1403380ca 0x28940aa857681f7 0x131403f88dd0382 0x15bc26480650066))) (q (q (w 0x2ba401881250a8a 0xce4828925012a 0x15dc0b380d3045d 0x13f427a8c7d1056) (w 0x11e4159883b0466 0x19415c867112c2 0x167c2d388dd0c9e 0xf2c26284c90982)) (q (w 0x44203fc033120a 0x36c14680a10bea 0x55c10b807f0482 0x49401983e507d2) (w 0xce64a8ae90062 0x13b403fc4ff00a1 0xa841b5857703ce 0x113c25489db053e)))))) (q (q (q (q (q (w 0x169c4b084791046 0x113c171849308b6 0xbe4051870081b7 0x1940aa833b0aee) (w 0x208c4928031098e 0x169c4b0890508f2 0x36c46e8033119e 0x156432089051182)) (q (w 0x325449288cf037a 0x28e15c806d0066 0x12fc46e844f0e75 0x6f432088c10106) (w 0x17d447f40db919e 0x85c06d80a307d2 0x3254019806d02ae 0x1b402c8a988147))) (q (q (w 0xce05181570066 0x49452080450be9 0x85c5748157192a 0xa3406680fa8147) (w 0xfac01880590146 0x17642fa40a3992a 0x36e051821702ae 0x34c11988450aed)) (q (w 0x1a242f985330156 0xa4402285950502 0x28c06d8199051e 0xfac57481570062) (w 0x1b408a8125192a 0x49404a892502ae 0xb2c2f640338066 0x34c1b582470a66)))) (q (q (q (w 0x2f9c57d828c812b 0x32540198031024a 0x98401940a382ae 0x34e0698a9481b7) (w 0x15dc07dc16b0d49 0x325409282cf01a6 0xc5c47f40d395d2 0x84405280d301d6)) (q (w 0x19403d81c10306 0x63c0ce804b11ee 0x2c7c006804301b6 0x55c64a8033024a) (w 0xce051821715d2 0x10c4a981830405 0x28458f81110022 0x494019828d019a))) (q (q (w 0x2ba40ab8c950062 0x87a018c0a3042e 0x15343684033846a 0x14cc43f83cb0d8a) (w 0x15c2021c2330062 0xac024404b8962 0x12621186a48057 0xeda03dc1c50801)) (q (w 0xe2c17340a387b6 0x336068896e814b 0x114a068c5fb057d 0x17420d40d3873e) (w 0x28fc2348ac881b7 0x177c1dd841504ce 0x1cf449e851b0b2e 0x15642cf86710ff6))))) (q (q (q (q (w 0xf6c2a285c5037a 0x109a088c3d107ae 0x202c26087d9066e 0x45639e851b09a6) (w 0x171443b84e708e1 0x1ea42d389610a8a 0x5ac0e541298a2e 0x9bc09482c30682)) (q (w 0x44421781150a2e 0x1cf41eb87a904ea 0x19c42e782150ff6 0x1852088c5150b3e) (w 0x102208ac01d003e 0x19205dc0bb075a 0x1cdc0484129832e 0x8840f1844a8307))) (q (q (w 0x42a0c2c16b1816 0xc8c28e419786da 0x10c423e8a688397 0x1f54397815c8407) (w 0x7c0e5810b0c06 0xd3c30583b30a3a 0x162c00c401f8d16 0x1a2a00cc5c30afa)) (q (w 0x25c20aec01f172a 0x17e432a833910b2 0x42c30180c10c0e 0xa9435085a70b66) (w 0x84606184368397 0x1e2c3c787210395 0x1062112c7990f12 0x26dc19d82a50caa)))) (q (q (q (w 0x180213acc130483 0x9d42a6409b8136 0xd3c30585fb061e 0x72a13fc5a712c2) (w 0xc3c13f82750ffe 0x25841a7860b0bf6 0xa2c38942758b4e 0x9fe3808717122a)) (q (w 0x8962da82250dfd 0xa062da83d1105d 0x30c38e81cb0ee1 0x2162147c0c30eee) (w 0xa9402e804f0caa 0x1f7c3a48807136e 0x17ec2cf861f1826 0x14741e783d1069e))) (q (q (w 0x258418781ca8587 0x2a44db42c78b4e 0x201c19d83ad0176 0x304c16187df0e92) (w 0xd3c2fd859f0c3e 0x80c3d440a987a2 0x1fd205dc7f30e7a 0xb0e3d587410406)) (q (w 0xb0c39f8bc51055 0x113c16a832b0776 0xc242d389610176 0x57205dc10b0c06) (w 0x11641df415d851e 0x113c02e846f07da 0x90432a8a7d1546 0xc3c4db82a50676))))))) (q (q (q (q (q (q (w 0xb2e1a18602851f 0x10e2169c3ed0c71 0xb562a280651036 0x46e1b0811b009d) (w 0xb9e0a281430375 0x10ca18bc8b904d1 0x10cc3c0431987a2 0xcec31a43238eee)) (q (w 0x83e061820e8657 0xd063a480910fbd 0xd2e0dd888b0371 0xca21a6c6a7100d) (w 0x11143ba4329886a 0x16d4669820286a7 0xd3c068842e86db 0x1e243ca833b0a9a))) (q (q (w 0x3463c6878f0e42 0xa2a1bdc3310abd 0x2f5a1c5c7990d62 0x1920c4c2290312) (w 0x116c26b43ad898e 0xe6c2d043bb88b2 0x17ec1e583f08783 0x15141a7860310be)) (q (w 0xf962228780878b 0xfa603d805b0885 0x110a1f8c33b03bd 0x30ec370440985ce) (w 0x1e5419d8820882b 0xf1220cc7890f32 0xfc43ca43c5867a 0x116c4dc44318f12)))) (q (q (q (w 0xd64097443788b2 0x11a649585048897 0x1f2223eca450771 0x108417644d38842) (w 0x139e05f812285db 0x1d0227ac0b90851 0x1262282c1430db6 0x36c28e447f88fe)) (q (w 0x2fc05c839e81b7 0xf5c23e451781b6 0x146e030807a88fb 0x201c3a487df1026) (w 0x1e54645807a8a43 0x1922291c78f0e42 0xde4082801707da 0x1da4506875502aa))) (q (q (w 0x1c843c487990f26 0x14962cf861f0f1a 0x194298c15b02a9 0x41c45e87f90a93) (w 0xe140cc8a9a8aa3 0xf0c01f800511d6 0x1a544b285ec8333 0x2ac0cc803f000a)) (q (w 0xfe1a7858b0aa2 0x41c39b81cb0fa5 0x169c47a83650502 0x149455a803f0b6a) (w 0x12fc0de8641080a 0x104416c403f899a 0x10ec044840d0192 0xea417e84c300ca))))) (q (q (q (q (w 0x5541128003002e 0x1c843c487990ed2 0x644105890e8333 0x12f437786f50dda) (w 0x19c4030830505ce 0x1b9c2a2856f0b3e 0x2b4425f81990c7a 0x201c2af420b807e)) (q (w 0xc011815507da 0x103416d82fd0fae 0xd3c2fd843b0206 0xb662d388f50c3a) (w 0x644227883f03a1 0x169c47a82d90fb2 0x130c032840b06b2 0x12fc0cc820b0842))) (q (q (w 0x2a0a0ccc03f15a2 0x1b74210840b06b2 0x169c47a81991426 0xee201fc03f097e) (w 0x13fc02b87f1060a 0x1fe407982cd086a 0x187c08387370fde 0x79c2d388f50b3e)) (q (w 0x1fcc030807c80af 0x30dc654810700ae 0xe840b784f480af 0x1b643768ab910ee) (w 0x169c2b482150dea 0x23d453c407d83ce 0x108403e416f8b4e 0x15c61b81e702de)))) (q (q (q (w 0x1304266803f097e 0x1f61ac83ae807f 0x1e64390878f06d9 0x32f41f88ca282df) (w 0x153439782028333 0x20141e8894d0586 0x169c47a85b506ca 0xf5c19d83b68417)) (q (w 0x9a43be89b7086a 0x82c29887710eee 0xfc648819900ca 0xb362cf86510c3e) (w 0x328c21684370abd 0xe840a18021197a 0x79c62b823710ee 0x167c328803f059a))) (q (q (w 0xee2166c5a70ad2 0x20ec1a184ff020e 0xf443d383090586 0xd6c2da8365100a) (w 0x167c338861f02aa 0x157a161c5a711ea 0xb66083842d0fde 0x21dc1d081430042)) (q (w 0x2ad4010c1e7046e 0x169c2b48c910586 0x30dc246803f059a 0xbf60ad809e8587) (w 0x90403285b507ca 0x1d2440387df0a42 0x167c30f88130f32 0xd0e1a7860b0bf6)))))) (q (q (q (q (q (w 0x12341a182f301e9 0xf5c051434387f6 0x167c20c854d0ca2 0x1e543c4833b0f1e) (w 0xfc1618343091a 0x9d42da40a3898a 0x1944b3840884eb 0x15bc0aa80170a62)) (q (w 0xe821b6c7ff0a8a 0xa4e3be892f0526 0x187c3ed827506da 0x218436243af8b3e) (w 0x7c15980b50466 0x14c42da827507a2 0x1cbc1f4427582aa 0x77e0ef833b0faa))) (q (q (w 0x26dc21a83d7076d 0xf9621b833b0a9a 0xf6c13782b5076d 0x149c3af828b07ae) (w 0x208c1f287d50ee2 0x77c032827508f2 0xd0c1fd848d075e 0x194430f803f0586)) (q (w 0x28c2d389610b3e 0x66403240a3898a 0xfc648820b0a62 0xfc02b877c8333) (w 0xcc406d40578146 0xaa41df83d502e2 0x113c0a1846f148a 0x26dc41583d708f2)))) (q (q (q (w 0xb3402b84370a9a 0x32a46488435186e 0x194430f819900be 0x19042d389610b3e) (w 0x1e3202bc03f037a 0x2ec3fc416f82de 0xd94140816f020e 0x23d404f835b0b6a)) (q (w 0x15c01f80a30b4e 0x2fc16c4057956a 0x324401080568177 0x862d38569186e) (w 0x1e6421885490449 0xbf405485b480af 0x5be4a1852100ca 0xdb460982c70b69))) (q (q (w 0x5bc02b87db0ffe 0x194298875882e3 0x15c0b7817103be 0x28c04f8003000a) (w 0x11f202bc021007e 0x1e2420c8843086a 0x1e3c3cc8793141a 0x186a0b7c59f0c3e)) (q (w 0xe4452284170a2e 0x250c3c0844f136e 0x1d2440788130fbe 0x20aa0b8c59f0c3e) (w 0x1dec3bb8a13004a 0x169c4b084791046 0x444227829c804b 0xa2c2da80ab0796))))) (q (q (q (q (w 0x8dc175821d0223 0xa4c23c802503ce 0x15c02f816f02e2 0x169c47a89610ad2) (w 0xfc05181bd0c82 0x1262012c02107f6 0x20ac0d9805785ca 0x1e54506807b1652)) (q (w 0x1e3c39087990f26 0x169c4b0859f0ca2 0x1264172849482df 0x1d244078917089e) (w 0x66622782ec82e3 0x77e40586f1190a 0x2ca4411845b0885 0x5bc0b881df08f2))) (q (q (w 0x27c00b84c900ca 0x169c4b0859f0ca2 0xc7c1fd81bd0c82 0xbac1ed893e82df) (w 0x1da41c584e91056 0x1e643c98795141a 0x169c4b0878f0e42 0x79c2108a7282e3)) (q (w 0x203c3c086f5089e 0x16920efc5a711ea 0x15c594420b84b6 0x284c26480651742) (w 0x167c18f86510ef6 0x169c4b084791046 0xbac08883a080af 0x11e402b81e7046e)))) (q (q (q (w 0x5bc0b881df0416 0x23d44b08025063e 0xfec01f80a30b4e 0x18420440218042) (w 0x2ff424c402580ca 0x19b45f28253092a 0x169c47a85670c9a 0x9545f2403f889e)) (q (w 0x169c47a85670cda 0x28e058844280af 0x1bb4227819117f5 0x136a088c6ef0db2) (w 0x11e41358b2b0a6e 0x5c612b81d082df 0x1b820efc40d18ed 0x1ea2105cc7718d6))) (q (q (w 0x129c105417182e2 0x12fc0b8c78302e2 0x13143cf420b8042 0x187c3d787ab07ca) (w 0x1234105859f0ca2 0x1f40ef420b8042 0x31dc37084211272 0x19042d388f50f06)) (q (w 0x82c0b8407d837a 0xafc4db40218042 0x5c01241df8676 0x962b781550986) (w 0xcc41eb8305077d 0x8dc1d081970242 0x1cdc21a8025156a 0x167c30f85450fde))))))))) (q (q (q (q (q (q (q (q (w 0x2ec1d04025820e 0x2ee0838737046e 0x1fe401284c11979 0xa5409a4025820e) (w 0x16d43db83bf1002 0xf441eb83db161e 0x10b401287f50866 0x1eec0aa8003002e)) (q (w 0x2ec55a87ef0e6e 0x8461b81070ff2 0x2efc2608788804b 0x10343e482db0b6a) (w 0x1f8c03284470822 0x167c30f81550986 0x334a05dc34f0bf6 0x12fc0cb864f0132))) (q (q (w 0x1e6401080bb0d62 0x71c4db87888177 0x1f242de829b0822 0x240421983cb19a6) (w 0x2ec3ca87990f1e 0x2ee010859f0c3e 0xd3c2fd8bbf064d 0x71402441358c7a)) (q (w 0x13244038065122e 0x40c48c87df05e6 0x204c1a785fb05b6 0x10843e485b5026a) (w 0x12607a86f505b6 0x4841ac83b30b69 0x1044204840b0f92 0x5c3f18447069a)))) (q (q (q (w 0x187c261815500ca 0xd3c305859f0ce2 0x26207ac5450ade 0x1c7422141359636) (w 0x11241a680c30182 0x3d409a85b507a2 0x124010859f0ce2 0x3d601080250176)) (q (w 0x26dc1e585d50dcd 0x4bc20886f10216 0x24041bb87c91272 0x8ba097c59f0c3e) (w 0xc8c497413585fe 0x8cc2048065026a 0xaf41dc83950b46 0x30420583590762))) (q (q (w 0xc2405581210186 0x1e9c1a684490822 0x4bc2da83d1100a 0x167c338861f07f6) (w 0x15142b7834f0c16 0x8401280bb0092 0x35c0aa402581ea 0x1a0409085288093)) (q (w 0x140205dc3d10676 0xc5207ac5670cda 0x2c1bb81dd029e 0xc0c052412f8ba6) (w 0x3aa052caa3065a 0x31da09ac0ed12ba 0x9420a41c7804a 0xfe405d420b838e))))) (q (q (q (q (w 0x1b84269879f0b6a 0x1ebc010820b0f56 0x2ee2628025038e 0xd642da83d112e1) (w 0x1b8421089390f92 0x71c3d7834f0c16 0x262105c0250042 0x174c01b4099825e)) (q (w 0xf4422480c30ed6 0x1e7c00580990b6a 0x71c3d7879d0416 0x9405d864f0042) (w 0x104a012c1310043 0xc241db403785c6 0xc2426a4099850e 0x1dc46440bb8952))) (q (q (w 0x71e0128c76825f 0x2a541d180930319 0x1040ec824302ea 0xf417081631606) (w 0x2a8c4648335131a 0x17ec055811f0aee 0x4941a786a10b1e 0x1ebc1e88ae9192a)) (q (w 0xc41fc879f0e5a 0x10601080250dc2 0x1e0c108846b08d1 0x1cb43d783d10dc2) (w 0x84097876b0062 0x2ec3d44093804a 0x10841fb88570386 0x1eac23c873f071e)))) (q (q (q (w 0x2b9c1ac80930982 0x19c430585690546 0x169c2c7861f0ca2 0xf44370859f069e) (w 0x71c018872d0f5e 0x84020812f0ed6 0xb9c21c4021804a 0x1fbc22240258ade)) (q (w 0x10655a81070e6e 0x1e22049c817086d 0x17427340bb9332 0x4be15487d6823f) (w 0x19242ce83ed0326 0x1264320875506f2 0x6f4082861f0bf6 0x1e4c2cf834f05c6))) (q (q (w 0x5d63908789141a 0x63626684bf020e 0x104c17184bf0f25 0x16d408387891916) (w 0x634261806504fa 0xfc3f9418d8042 0x1e342668515097e 0x6f432087ef0e6e)) (q (w 0x29c20e1c18d0042 0x10141238223084a 0x16d40c180b50d92 0x1f4c3dd84fb04fa) (w 0x7660818422838f 0x71a06ac0d50975 0x636010818d0386 0x70e08385230759)))))) (q (q (q (q (q (w 0x10bc1bf82a90921 0x2ec3c9860307c6 0x71e3c787210f12 0xaec15b85af0b29) (w 0x70c08381c68417 0x146c1d641c3831a 0xee20e3c7370fde 0x840ad87ef0416)) (q (w 0x16d41e7828e8417 0x113c522820b044b 0x146c03281c70fe6 0x17ec30589610c82) (w 0x6f430f83cb0722 0x180c217834f0b4e 0x25343e987f50b3e 0x6340e187370fde))) (q (q (w 0x82e13e8020838f 0x82c2da82a5001d 0x70c3f7894d0fa6 0x1f4a0c6c18d038e) (w 0x10606881070082 0x60a068c18d097e 0xa6421741839886 0x1fbc1a987d28387)) (q (w 0x5d43c641c78e6e 0x71c0838175899a 0x3440c6804102ea 0x30c22983b48083) (w 0xe7c13e85b5054a 0x182c0828755023e 0x167c1a7861f0b16 0x1e3c39087890ed2)))) (q (q (q (w 0x60c2da40d1820e 0x10406887d304fa 0x1a12020c18d0042 0x120c32e40d19242) (w 0x124a083c98907ce 0x41c20682db146e 0x72425f8793141a 0x5d639084cd058a)) (q (w 0x34e0e580c101a5 0x1a640e081750b6a 0x3f421c83050112 0x130c0328c8b0876) (w 0x19042a287210f1e 0x44207ec021037a 0x133421081bd0c82 0x44626184bf00ca))) (q (q (w 0x110c3088289082d 0xe7c06483cb0c36 0x1f5c14f8023078e 0x2ac173840d05b6) (w 0xc142fd856f0206 0x4441a785450876 0x3f410a83fb0752 0x3f6261806500c2)) (q (w 0x108408586ed08a5 0xb6c20941118822 0xe9c088c111081a 0xc142c58961061e) (w 0x3f42da834f0b4e 0x3f6261806500c2 0x1020c1c4530395 0xff41cf40fd81fa))))) (q (q (q (q (w 0x9e4091805d08da 0x1e4c5068a45087e 0x25435e84c707ba 0x10bc390878f0cb2) (w 0x162c05d86030796 0x8942d388f5069e 0x17ec30589610c82 0x6f403283910c3e)) (q (w 0x180c2cf834f0b4e 0x1e5405d8523085e 0x1c5204ac3fb0042 0x25c4ce40bb848a) (w 0x1f0c29d409786de 0x162427884fd089e 0x2ac46b835904aa 0x56c2d388f50a3a))) (q (q (w 0x10840fd418d898e 0x71e2cf861f0822 0x73c02380970815 0x25e355809b18de) (w 0x1aa40e7899d008d 0xd6427e8623089e 0x131c006840b0a76 0x8cc3f681be801b)) (q (w 0x34612814d0296 0x15341e585af014e 0x63402981c7012e 0x19642d882070b36) (w 0x10407e8095078a 0x3601080bb02b6 0x7143ff80a30da1 0x18421d82e7097a)))) (q (q (q (w 0x15bc00680650302 0x3f404a80210a8a 0xc6c28e400d8082 0x60a023c34f0bf6) (w 0x11c060841b0ffe 0x3a04bc3050a3a 0xa943ff8183066e 0xcec21b800e8147)) (q (w 0xa942cf86510146 0x29f404b805d073e 0x3e1a7860b054a 0x16d42d38961061e) (w 0xfec07e8095001a 0x112c502400d8082 0x1f644c48a71089e 0x76c25f83e701de))) (q (q (w 0x842d388f5012b 0x14740608408812f 0x1f542a2856f0f12 0xf2c090801e8147) (w 0x194051802103b6 0x10404b85b50986 0xa6c210835c812f 0x81c2cd86e71272)) (q (w 0x10432c80210b62 0x4fc10340a3812e 0x91c18985b11272 0x2ac05a86e70d8a) (w 0xf3455040b58a3a 0x24e400f866706b2 0x1e243738121085a 0x7e2d388f50e5e))))))) (q (q (q (q (q (q (w 0x131c3ec844f022a 0x28c2da80b50a2a 0x84020800d012e 0x16240f58a2e816b) (w 0x13f437c885909d6 0x108429e853b094e 0x71402d88a30dce 0x16d405a806500f6)) (q (w 0x23d404b87db0146 0x1cbc2cf85a70ca2 0x10400687d50f12 0x144c1e5854c801b) (w 0x1e1c394800f0f8e 0x10ec05585e8812f 0x1ecc04b84c300ca 0xfec00680090026))) (q (q (w 0x19bc3b240098082 0x84004804106ee 0x198c16d8834801b 0x4e1a785fb008e) (w 0x169c4b0830f0731 0xfec00685b50026 0x3602080090986 0x1e5425f864f0ec9)) (q (w 0x88a009c37701ca 0x2eb4123840d083a 0x16d4209809105b6 0x1841fd87210026) (w 0x13ec07885728027 0xa7c2de409786ee 0x2ac06b80df0936 0x103c387896b05b6)))) (q (q (q (w 0x442051c0d506ee 0x304187841b060a 0x16d42d3843b12c2 0x240403080130146) (w 0x24010800d00ca 0x22a4295400d8082 0x28e21086848027 0x2400680d10041)) (q (w 0x37457b40098082 0x2c8c35e82330a3e 0xc140ba400d8dd6 0x130c0e080651916) (w 0xf141248699001a 0x3648087890ed2 0x2d62c0890f0d51 0xa7c1e3872b01dd))) (q (q (w 0x41c20682db0fae 0x2ac16280b50392 0x86421d80610382 0x15bc1a785fb078a) (w 0x19425f80950a8a 0x169c47a800d0986 0x4344a2400d9202 0x1c843c487690186)) (q (w 0x2561a7860b0b16 0x14543bb803f0ef5 0x2d62d38961061e 0x19b41c9845717c9) (w 0x79c06180db0206 0x2d405dc5a711ea 0x133428a830f097e 0x57205ac5a712c2))))) (q (q (q (q (w 0x25405a81db0796 0x6f4320800d0b6a 0x3601080410012 0x3aa05ac3310881) (w 0xd6450240d1960a 0x36a06ac32f11e6 0xaec1ea83e104f2 0x1dec5098a4501aa)) (q (w 0x26dc0328391098e 0x89c134877d0a36 0x1dc43bb87690e3a 0x23d42cf861f0a2a) (w 0xee206bc3a90b4e 0x36e52280d50576 0xe442638793141a 0x148c1e589b700ca))) (q (q (w 0x1e3c3c488430f2a 0x23d42cf861f07f6 0x340de86410b4e 0x111206fc0210082) (w 0x24c22240e58ffe 0x11dc021409381ca 0x5245648471046a 0x169c4b085690286)) (q (w 0x92c18886c481cb 0x2a1c5cc84650466 0x1b9c2108a85132e 0x3f649684ec81e3) (w 0x108407887d9089e 0x79c07280930dce 0x240400680d701be 0x6f432085a711ea)))) (q (q (q (w 0x24e01080090082 0x3e3b8871d001d 0x7405d8a2f003d 0x251410881030286) (w 0x24c2da8095001e 0xd3c2d3858b0ad2 0x1041fd80210a2a 0x1a12006c00d0012)) (q (w 0xdf4039400f96a2 0x193c5a887650c52 0x7542da8091041e 0x761fd87710e3a) (w 0x27ba00fc3d10891 0x21c446e40738a0e 0x24e21081568123 0xda204ac11d0b51))) (q (q (w 0x2ee27884ed071e 0x10ba06bc2db0d45 0xb2a04cc33f0132 0xe3408540df87b6) (w 0x16c0f4838681e3 0x169c2b4851d0442 0x88402d81ee820f 0xbdc1558386821b)) (q (w 0x5ac110881103d2 0x1e4c3b487210f1e 0x432088c5a70ad2 0xe6c3df410d82d6) (w 0x2e405f81210b52 0x167c3288098823b 0x3b407c81348133 0x48a076c0eb055e)))))) (q (q (q (q (q (w 0x3e642f85c5021a 0x18e03183f50ae9 0x190440a816b07b1 0x4360c886f7037a) (w 0x2162090c98106ad 0x16d466e83cf022a 0x13c427e83590026 0x23641e58a4509da)) (q (w 0x1c4c0f3854d136e 0x1c3437b86ff0e0e 0x23d41a788870bf6 0x4e0de86410b4e) (w 0xefa091c3d913f9 0x37c21983d70132 0x3140c2804e826b 0xa9460589f51212))) (q (q (w 0x15142e2848d02d6 0x1d92027c5a712c2 0x11fa09fc6290e8e 0x169c47a84f106b2) (w 0x1554055829c8287 0x15142e288d903ce 0x5262d388f512c2 0x24720a5c4790471)) (q (w 0x129c549415b92f6 0x5ce0b9806482eb 0x1920c2c19f00c9 0x674032417782ee) (w 0x19e0338064831b 0x17a20cec1ab0995 0x6ac302419f8356 0x71e4ff8064837f)))) (q (q (q (w 0x2f320e7c1ab13a5 0x6ac42a41eb8356 0x7ee0d586d283df 0x2252103c1ab1309) (w 0x6ac132420b8356 0x88e3ad8064841f 0x1920bfc1ab02fd 0x1ac03240e981d2)) (q (w 0x8964d4806480d7 0x1920bcc1ab02f1 0x1bc032423992fe 0x1be0d5848680cb) (w 0x1cb20d5c1ab05a9 0x120c07542438062 0x94e286813e8497 0xf5c1ed809900a1))) (q (q (w 0x1bdc04382b30486 0x85448a87130e1a 0x12fc24680210e2e 0x4d44b08bf2810f) (w 0x3d204cc4790b4e 0x3d611b859f0ce2 0x22a209ac80101d9 0x956299852f14ba)) (q (w 0x16212bc7450689 0x12a04bc685012e 0x12e12b8127084a 0x514132c0c50851) (w 0x5ac2ae822113ea 0x3bc2d780ea84d3 0x1c84174426f8bb2 0x9d40f3826884eb))))) (q (q (q (q (w 0x15142e2856f038a 0x8cc09c8abe84d3 0x1a1213cc4fb0b0e 0xa062c3823304b2) (w 0x364119825505dd 0x26dc10d82210796 0x26340f3816b0a9a 0x1c943d287ab0f3e)) (q (w 0x167c30f82150f06 0xd3c2fd85450b8a 0x13b206cc5a711ea 0x1642143c45d08ae) (w 0x206413a864b01ca 0xd5426b845b0616 0x167c328804308ee 0x10e0e285450ade))) (q (q (w 0x9a422c8b5d0fa9 0x27dc2c3804305de 0x25842cf85cf042a 0x952021c0d90b4e) (w 0x3141f640e587d6 0x1b4407282ef13ea 0x8842af8233046a 0x1e544e8841f1592)) (q (w 0x36402187410ffe 0x23d42a285c5042a 0x13c3cf40438b4e 0x12c42dd404f8f06) (w 0x13c0ad828101b3 0x1d3c226809705de 0x854262804305ba 0xeb42d38961091a)))) (q (q (q (w 0x22c1e04043810e 0x87c00d8145032a 0x1ab42ae8ac90436 0x9b400dc1c502d6) (w 0x1e7c5788cdc809f 0x3961a785fb0f56 0x1e244d981751231 0xa1c132822082b7)) (q (w 0x63c0ad81e713ea 0x11540b5855d028a 0x2b220adc243038a 0x56c3ca89d104da) (w 0x167c328821501ca 0x17ec2a285c50ade 0xeb42d388f5069e 0x39626280430486))) (q (q (w 0x169c4b08c0b119d 0x85416e844d0486 0x10c26280e5010e 0x11dc4704043875a) (w 0xa7c1ac84730b12 0x88405583c70786 0x169c4b085450b8a 0xfca043c2ef07d6)) (q (w 0x1c0466e80c300ba 0x17ec12187a50f56 0x22c10f405d869e 0x1cc125853281cb) (w 0x12fc021415b824e 0x1c5c1e8827e8087 0x6560418a2882eb 0x135a0b2c17d02c9)))))))) (q (q (q (q (q (q (w 0x11e40a4417d838a 0x9fc38982ef0796 0x1c5c37f891502ea 0x52602182150042) (w 0x52402180130e21 0x3402181708027 0x3f2009c5a50026 0x79c63888c10126)) (q (w 0x90c46e8925089e 0x10c2d388f50026 0x203c1f287d88027 0x167c328861f1016) (w 0x3f63358be48127 0x13b41c7836708c5 0x12a42d388f509e2 0x6f432082e30926))) (q (q (w 0x1cdc084872e8293 0x7a441e424b828a 0x1b6c08a838702a6 0x1e540b584790696) (w 0x283441687930f06 0x15bc10a87210f1e 0x169c47a89610a8a 0x27f20a9c0130086)) (q (w 0x7844188a2509a2 0x95610a87ab0f52 0x9a40b58233010d 0x854405801b0d9e) (w 0x23d40f382870b8a 0x1904009815304aa 0x15bc2d38961037a 0x27dc40780430a8a)))) (q (q (q (w 0x167c2e7880b10e6 0x1904009815304aa 0x15bc2d38961037a 0x2b2200dc0430a8a) (w 0x9960b58a2504d6 0x15bc0a982550036 0x169c4b085450b8a 0x4c02181bd0c82)) (q (w 0x15bc12a87828037 0x19042d389610a8a 0x54e0098043037a 0x31405e83870db5) (w 0x1e3c3ca811102d6 0x10c2a2856f042a 0x202a088c1530026 0x15142e2856f009e))) (q (q (w 0x6c0a980130086 0x6c121811104ca 0x4c2a285c50ade 0x2264068401382a6) (w 0x13e0a285048037 0x44c1ce80a10705 0x94a050c4211272 0x3460098043042a)) (q (w 0x16ec20884a70a9d 0x11e407a41118d0a 0x1c0438b86f70e1a 0x1c4a009c0210026) (w 0x109a009c0130042 0x26340e140f5872a 0x10c32780d08227 0x44438340138026))))) (q (q (q (q (w 0x1c02068c7010e26 0x18f400941118042 0x1c4408686fe82a7 0x4360a980430042) (w 0x16a409d80530101 0x93c0e484f7008a 0x7040868743032e 0x16dc59186910dae)) (q (w 0x1c5c10a89150222 0x173c37f81910e0a 0x4c0a987110b3e 0x218a022c0430042) (w 0x114121808307a2 0x4c38b8215122a 0x291c24040458042 0x6440b58122821b))) (q (q (w 0x190439287a903c2 0x102437d4111837a 0x2b2459181690362 0x15142e2856f02c2) (w 0x169c47a81e7050e 0x30dc00981530222 0x1b3a091c043008a 0x5ac1328211010e)) (q (w 0x15142e2856f042a 0x8cc11a86fb03ce 0x58402181110246 0x54c0228013186e) (w 0x16ec26e8656810f 0x21c314813f0412 0x4c02182150c9e 0x78416f4087808a)))) (q (q (q (w 0x169c47a82870e4a 0x48e49280868223 0x4c0b089f10df5 0x90c02285450b8a) (w 0x4e09181e7010e 0x79c009826d0221 0x10c02285150246 0xa0c3ae4013810e)) (q (w 0x1a4c1cb82091276 0x1d94314813f0e9e 0x854327801309f6 0x21c01880450086) (w 0x10e00a82f48027 0x5ba022c07702a9 0x1de2c3859f0ca2 0x21e01080130df9))) (q (q (w 0x1bdc38680770e01 0x44601087130e2e 0x1c5a091c5a5091a 0x48c0108045808a) (w 0xe240bd4123810e 0x4ec1ea803901fe 0x37c01e80cf11f6 0x12a4029809f1092)) (q (w 0x1b5c2b3816710e2 0x1a94328856f02fa 0x11e41ff82331346 0x161c0c8859f0a8a) (w 0x1c343888701038a 0x1c4c38b86ff0dee 0x21c09185a50042 0x13040108087008a)))))) (q (q (q (w 0x31c000857a8073 0x1c745098056808b 0x145432782530eee 0x131400987690072) (w 0x5c438040578982 0x3f2063c4c5010f 0x3f602d842b08c2 0x2140de807b0ab2)) (q (w 0x1c843c78a0d0e46 0x169426285150026 0x15c01c812d0136 0x28bc54e40ff8016) (w 0x59c59086a509fa 0x16c6128bd7010a 0x161c25e85590466 0x4b404d81c5037a))) (q (q (w 0x15c2d885a50016 0x16e06380ff0072 0x1bfc40a84a71581 0x13140de805b0c82) (w 0x30cc02dc9010b4a 0x156408280fc810b 0x28343c681bd00f6 0x1c843c787950dfe)) (q (w 0x131401c85150026 0xeec287407b8b4a 0x71425e859f0ca2 0x13c0818ca30b4a) (w 0x1ec2d285450ade 0x63c05b010a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363217926),(3,1121499123834781831),(4,7600896328508702457887),(5,14698537099),(6,7600896291125307113503),(7,1121516715953242166),(8,98967590600851),(9,1523767),(10,14161666199),(12,6308077001341960797900653885333526),(13,1121516717631668418),(14,5050862271313015650789901805551647),(15,986354844686352406),(16,16644522015),(18,130869909538296972857040910),(19,9150666024529219026974),(20,963884132261617799),(21,532377693172809480414463901830),(22,995413179554685074),(24,1761313),(25,11437274089914821189654),(26,7342497225312352008643822783447046),(27,481935193746825230),(28,16644694202),(29,1121499123834839191),(31,896304860460459356844252946466),(32,8043708259919546548255),(33,75264487681061777883914354),(34,16321753078515690612342790),(35,4169356017258796933134),(36,118209782145145),(37,9187537001282954010738),(38,14362230870),(39,1360219033223684131),(40,450406147326279714),(43,13893058742),(44,995415378846400626),(45,8855423557510915579936),(46,72538906840118724246388769),(47,74962256181103972575469600),(49,23575307996200166655909894),(50,842208867533463582),(51,79724190720046),(52,63229100097574),(53,6493974574008512864302),(54,1794081),(55,8855256872089175842838),(56,1292563332980850710),(57,1121513417552896114),(59,299615645572626279126217801760),(61,594277112951941308514327543840),(62,6862706768207550087199),(63,36574323099424718399799330),(65,16175046689),(66,8855369502765749895200),(67,128655343640640),(72,91282532722869768208785422),(73,9150666053127192264736),(74,247723820847472671),(75,1121514518541254770),(76,36574212409956377032966176),(77,1080984316354281584),(78,1080984319642722416),(79,136355549470854),(80,8080637762576508461171),(81,136903895785586),(82,55497418982293728893644785154663759878),(84,5030631857609603173574790334382111),(90,7261399777570265261806028222357527),(91,8855256894083166822423),(93,916177787546131378791088799762),(99,8855369502765749633055),(100,25993897523210070901538822),(102,968389382498361479),(104,75264487635970245265719326),(105,19109680895793976764686417160755666962),(106,7505108120034201314942158753390690),(107,111608148615210),(108,136904969920626),(109,276899939427280344685854209448805054202973834093215828),(110,9187564034427402395801),(111,66528037380128),(112,968390482211733654),(114,11437233557519047376915),(115,1072111384775679615552410804238),(116,1080966727187955758),(117,116561924391106),(118,7933054828629255012505),(119,1121515618656944322),(120,48384216555552),(121,111834272372428192889913394),(122,4464639044724716044322),(123,55616380669045303061651592),(124,1072090530547068371364605059094),(125,30239791374378),(126,503637843795645457862946853852695213785103),(128,1085481871217631337),(131,2332724709052263382128670418395158),(132,13355960682152842616874),(133,6174736416),(134,4427723038579629817890),(135,360331405596942367),(136,9150666026732201828384),(137,9187559525875274219552),(138,63229099368455),(140,9187564036628237844594),(141,4243161012352741285919),(142,32038674289824043748286487),(143,10551893424771143294983),(144,9150666037726042914846),(147,1121515617918664857),(148,102815948431406),(149,50033617788953),(150,136903090692231),(151,12322780866293627346951),(153,1121528812863414350),(154,64987400675173820775186546),(155,9187564030579178864813),(156,1121502972192465010),(160,12618090910408099094550),(161,8080191877072380379178),(164,19109944616642773480283586536470364206),(165,4464621020428051464217),(166,986382336437338246),(167,873796743799586950),(168,124804368777350),(170,12282019961),(171,1277985),(173,75264524520495183090098290),(174,62266394842958574272118815),(176,16174653495),(177,55315034689386229911437448),(178,101716906573991),(183,911160443089524822057094160418),(185,100616656707630),(186,9150666024531903381534),(187,100616522227758),(188,7969961806132596097071),(190,13577312604388730609711),(191,11208302639),(192,1121528263040491673),(193,8275507874725272750094414438989855),(194,129205167022126),(195,1121528260960067698),(196,544749839125405470339366101107),(197,136903694557298),(198,102815813951534),(201,163831125229611),(202,16175161377),(204,986374637775314986),(206,131957100494895),(207,56221802796031451767660591),(209,9187320822454533054599),(210,102816619495563),(212,61484056204830836598139122572060975138),(213,594254743876049161220111196174),(222,416),(223,56221802796031452371640367),(225,136896848724000),(227,968374537145081902),(228,1085484072456175761),(229,284756435428146642529619804191),(230,4132521067661337313296),(231,828762948696866863),(232,63229167231018),(233,8634058074994229567538),(234,986406528108871734),(236,450392401484505119),(237,136905372663886),(238,968389382498607239),(239,58492806419148593447383702105800048671),(240,128650578780224),(242,15052993574142812094489),(245,72543223797119520225738799),(246,132506855489614),(247,927776710764789782),(249,6863017558367844589683),(250,824258247879999602),(252,1121520564580032626),(253,56221839838157080869363759),(254,102816619585650),(255,100617327632498),(256,102816350888050),(257,20106906160966786686259929391059697695),(258,819754100241612915),(259,824256598411100207),(261,968376736503980079),(263,842273745699758127),(267,1597473),(268,55009039670789640770813983),(273,873801144329093166),(274,810745249436909598),(275,119309226369078),(278,1080992561147805795),(284,7158178967747667476526),(285,75263565325837645441851527),(286,1121515066552057970),(287,1630431714076123171),(288,3925396716716939097659450681803296653191675935),(289,704545),(292,132505849405495),(293,13356424607341898194979),(299,1121525514328285298),(300,75263786695773729211220082),(301,9150666024533581226016),(305,1053962164874338334),(307,6711361570),(311,616566683157045058520640667763),(313,1441187618644951072),(315,30790016876566),(316,5050859797246620651111151443501088),(317,83568991264832),(318,1121516168412774514),(320,5050849891308454728839693901094944),(322,16376160370),(323,203417369485362),(326,80273610948641),(327,32705024531995669733905102746894663427699394215967),(330,118210990121095),(333,120410953392322),(334,7505377983709173423882154294394930),(339,129204830715958),(342,247614002861602096447494873094),(345,66528037503032),(348,16107044897),(351,6774572423738398011979257807650847),(356,990891985593319539),(361,198464130662406),(368,8892267487368991350920),(371,166029410197518),(375,14362787926),(376,9187564037178060767346),(378,9187559531379611058290),(379,4243233047954667651106),(380,9150665968455334092833),(381,995415378242396298),(386,43435876941838),(390,120960105144491),(394,1017933926738837618),(395,9150666042132076609590),(396,4464625538324350296096),(398,614090802635603769727734112288),(400,1116941091468476446),(401,74960115944422324941799456),(402,136351656902713),(404,479137679226583892740415189155276554231831),(405,508965587872571471),(416,5030547649273780693271655143956502),(420,132505178316830),(423,428),(424,9187564045973415370897),(426,62129386946608),(431,284758551491075350497931313166),(434,1666451723256750181),(437,972895730301067417),(440,2028466292051599846406918072688663),(441,3210089270790290874382),(442,13651396822106863525963),(443,120410953375858),(445,450390201588768791),(447,117269752556261899925921871),(448,1121516715685077106),(450,981901281160478835),(451,54978467217414),(461,222653386473478),(463,224852409729030),(466,132503365599286),(467,123623216985037856403873806),(469,247614909260620719114252640262),(470,1925166),(476,3689767698990916796488),(477,202317723639856),(478,1121499123901980838),(479,1747451636638908488),(490,1837523629186318408),(502,213857293451270),(508,117661569179712),(511,66528037437488),(512,30224916589484681816432654),(513,91816939315270),(521,47834058014734),(529,54978735824914),(533,14942074387581001416719),(534,1751932692922097670),(535,6174670880),(537,4464625538324350304288),(538,1585333594590093344),(539,202317723639887),(540,1072086298937728802744458010638),(541,355810211233259542),(552,194621209395299),(553,1837523629521952844),(559,136355281010803),(562,75264487676552129801552041),(563,12550774830),(566,30226576958603994689978374),(580,134155586650226),(581,873801141040594990),(583,74961333740300453238218782),(587,74962034874184199735730190),(588,58830449360938),(591,34155106238985175625367582),(593,14765162529),(594,1062978718233084019),(597,56524034345510701504708722),(598,213312772874316),(604,247615513834210991420853075974),(615,8634062633025789837426),(618,1657386792527921232),(620,55009482455701102111481881),(623,7674638253969699381384),(624,4464562474733816840226),(626,1103484175300837491),(631,1053906092197036062),(633,134704335839346),(635,136349643120670),(636,7158178972145177116786),(637,16712114290),(641,1693419987324829752),(642,11142914320168420458531),(644,1121530463204606041),(645,124259244089458),(648,1053906092197150770),(653,279804674938864631319263182879),(654,17594266599438),(659,1117005969499996217),(671,9003092100538456178875),(673,873801144329126022),(674,432),(675,1053905539421437990),(676,7932937721839233163310),(677,30790016974870),(678,62128313196576),(684,3416435),(686,1360117327257264170),(688,4206308040657774854162),(691,27448344610),(692,3449143),(693,170981038243878),(695,3547439),(699,12214255649),(700,842273746773524594),(704,819734300173066256),(707,508942495779250208),(708,63779392602162),(710,16926990841650492131688462),(715,27112800290),(718,3186987),(719,413),(721,66528238829624),(722,1695790),(723,420),(724,30239724224526),(725,9187564022881792008337),(726,26599578134329822517215302),(727,136905305555157),(728,136905305284789),(729,424),(730,14362820694),(742,80273610948709),(744,124259378307186),(745,1017933924591100018),(748,9187460451637516640371),(750,30226318681666765529038854),(761,65894390196772981538078835),(762,121509458231453),(764,3481935),(765,3514703),(769,5906235424),(771,3449175),(773,3514711),(775,1666395091227000882),(777,534855082268526168386226962446),(778,63229099819046),(782,203417369329699),(784,8080583679793862803478),(786,8006679645647136759950),(787,1053922586415644778),(788,136904365719666),(789,1099002568590942322),(792,4464580488582167724070),(798,1974318),(800,3416427),(801,1585329197147611168),(802,3481963),(803,102816619511922),(807,1917155),(809,9150666053125447975027),(816,127243907139973094836723750),(828,136355885244595),(829,1117022464725639347),(830,117659959230487),(831,927841583091802154),(834,16711909490),(835,136903694680178),(842,981904029939548275),(848,48384350740502),(850,26391433527334),(854,30239791374350),(877,11142342363015744405542),(884,1121528260959985778),(889,66527433523256),(893,136905372303390),(903,120410952876146),(913,837749804301860922),(915,80273610948672),(920,927821796849270862),(921,12550856818),(929,14295474290),(940,70730241085243671257890931),(942,9187496482084272898162),(943,544971292731113504),(944,120960977658003),(946,136904365981810),(953,136904768684146),(959,1103481976277581939),(971,36574286156372784414244886),(982,986405979695497331),(996,120960977657970),(997,7261850416460390540073285286486058),(1008,7261716727096987752094959770746959),(1010,1017931725836279922),(1019,986407080079573106),(1024,968391028141899890),(1025,13577312604387119996975),(1026,66526292607008),(1030,8634004031248475471914),(1037,131951059410991),(1039,7600508964515795796040),(1043,11142342353119804121105),(1045,13208413755560453562406),(1056,75264487545936744753184883),(1063,3481959),(1071,3547423),(1077,100063678767134),(1083,11437526296992653131814),(1088,103367400738063147782823967),(1091,3514721),(1100,14698537165),(1101,3481903),(1106,1697887849535553558),(1107,2629943),(1116,1117010367546597430),(1120,14630469665),(1124,136351723864128),(1127,13825064993),(1128,1612355194635993126),(1132,128650578780190),(1134,15704342561),(1141,972895730502393991),(1142,842274297670213779),(1146,3449203),(1148,12550856851),(1153,10551893420373096783894),(1154,16643981345),(1155,1531955),(1162,136351656124446),(1167,108203325485551235583631439),(1170,12482723873),(1175,1117024661197946937),(1179,120410953302163),(1180,14698561693),(1185,9150666037728257966112),(1191,1396146674501828655),(1200,3449191),(1203,1080977167783157775),(1207,968389382498336903),(1208,1540279456911474767),(1214,136903694032953),(1216,131955220422686),(1220,121510733349058),(1222,131955220422720),(1227,15772377293),(1229,15772115083),(1233,1116976274834137118),(1237,972895730905047175),(1238,100616656593031),(1243,1585329197416046624),(1250,824251651682672790),(1253,118761685926023),(1256,1080963973643624487),(1261,1612355194636222534),(1262,130305953980587),(1270,136903694672053),(1278,13355929156955920621615),(1289,1053942376081154102),(1294,893021),(1296,16712040629),(1301,14697603147),(1302,968358042658750528),(1304,118207567044679),(1314,1630361895557636173),(1318,1837534626181881928),(1324,15772115117),(1327,131957100216437),(1334,132502694854686),(1335,1117021358502338659),(1346,15772385453),(1347,16711909557),(1348,113259361722383),(1352,1121523865061089449),(1355,1630361895557636170),(1361,1504250109666910222),(1366,16376537261),(1375,134155050057884),(1378,20066369570),(1382,128107534688406),(1386,14698496157),(1395,12617969311018801094687),(1396,1179681),(1400,113253993013263),(1406,98967590600734),(1411,995415378779332754),(1412,134156123463818),(1416,12322906976431257542726),(1418,1053962723422486666),(1422,134156526633132),(1424,1121530463741477031),(1425,35737886392352),(1431,1085466478122246174),(1439,963883580156223566),(1447,927841582420713487),(1449,1080994218401956011),(1450,1504250109599539217),(1453,1612351895698735142),(1459,16175038637),(1475,968374535332282392),(1481,968375087236694151),(1482,113255536713758),(1484,927840490828922958),(1485,927841584031326247),(1493,119857236893726),(1496,1116992771199459367),(1504,11437373169657520111647),(1513,91284894117785883143168038),(1515,6863017558368784269427),(1517,1693419988130340920),(1518,15054155518791807418406),(1526,13283268087715690463270),(1532,136905305702581),(1536,123324084731801904668434451),(1545,1117024663345430617),(1581,16107659376),(1585,13872496536164938293303),(1595,119859250200607),(1598,13208386729564038422575),(1601,134156526633141),(1610,1245217),(1617,1080983769819512863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x15642b38c010845 0x7140c886a5037a 0x1c3438988d90e22 0x21403d80c70dee) (w 0x169426280390a2a 0x764352405b80b6 0x1c8c2e681c50322 0x174c04d86270e4e)) (q (w 0x169401c812d0016 0x17442d7407b8c9e 0x21413c8ca2810b 0x31dc32784fb050a) (w 0x15c01c807b0b4a 0x9e203dc05b098a 0x2140ff814f0016 0x1c0438287130c52))) (q (q (w 0x4b4327805b00f6 0x1694262803900ae 0x1ee583868480b7 0x1222063c1ff0701) (w 0x2c0638151029e 0x31e27d8285025a 0x2f5a03ec44f00f9 0x1f436d80ff82ce)) (q (w 0x15c64a82470b62 0x15bc49288dd0322 0xae42d284c50a8a 0x1d7203ec05b0072) (w 0xc432780c7010a 0x1f41238138810b 0x55c01c8c95042e 0x210203ec05700b6)))) (q (q (q (w 0x59c02b8c95048e 0x1bfc38881910d4a 0x714262803900b6 0x1f42d287010e26) (w 0x16c01c8057010a 0x1bf201cc4c1098a 0xe4009876b001a 0x8400e804080af)) (q (w 0xe4009876b0dfa 0xa841c883b880b7 0x1534087842f060a 0xe43cf87a507f6) (w 0x1c044c68af118ee 0x1f601c83ad0f56 0xcec042c1c5093d 0x1f400487130e0e))) (q (q (w 0x31e02b8039075a 0x1f400480d10221 0x12341d680c700b6 0x21e043807d8072) (w 0x1c5c09085490b69 0xaec02840c78072 0x1bdc46c8a4501aa 0xe441e587110e1a)) (q (w 0x153421786410ab2 0xe4383833b037a 0x21c00480c70e26 0x14603e80570072) (w 0x2e5412380ff0c29 0xf2c1e989ed0d66 0x1c1c02885b50a9a 0x2406387110e26))))) (q (q (q (q (w 0x15c03e8039010e 0x1c1c389833b010a 0xe402b80870012 0x2401c811280a3) (w 0x14402d80390042 0xa7c588870a80af 0x13dc5c3836b0fee 0x15342fd83cb07be)) (q (w 0x16d438b833b069e 0x1c4419d8717100a 0x14402d87070e26 0x16e02b803900fa) (w 0x16c389833b0385 0x14401c80570e0e 0x161c4be835480a3 0x8940354057838a))) (q (q (w 0x15dc067803d02c6 0x27c17c81250026 0x32540ab8ae91302 0x1c0402880130aee) (w 0x1a8202dc0210072 0x11dc05584e50a12 0x11bc117822903e6 0x237430a844f02ce)) (q (w 0xa9464a8247075a 0x90c2d9884f119e 0x1442bb805b0072 0x5dc117406b8026) (w 0x1894117407d819e 0x91c0c386870dd2 0x19c00980510aee 0x3254123807d051a)))) (q (q (q (w 0x19e02880130aee 0x19c06581ff0455 0x15dc64a824700d6 0x19e02d801300a2) (w 0xf44d6816303f5 0x4c2bb8125019e 0x50405088c080d7 0xc4092819f0156)) (q (w 0x4c2bb8c9502ae 0xd3c3058039119e 0x5fc07b40858486 0x1ac04281f30196) (w 0x15dc64a824702ae 0x19c02d80510026 0x32540ab82470272 0x16c00980510aee))) (q (q (w 0x16c574805080b7 0x16c10b805080b7 0x2cbc0df807880a3 0x33c0b1800500a2) (w 0x18f400986fd007a 0x14400986fd02aa 0x16d202dc0210e2e 0xcd40e488051002)) (q (w 0xbc4e2406780a2 0x19c170808115fa 0x33c0b18b2f00b6 0x1c5c0288155007a) (w 0xbe00980210dfa 0x168c379833701e9 0x1bdc38b83210216 0xe438384f7007b)))))) (q (q (q (q (q (w 0x84380802f1346 0xe401e8706805f 0x8427b87011346 0x142017c02f0276) (w 0xf6c270403d8c7a 0x1bdc38b83050642 0x2a24383833d0e1a 0xf401080390d22)) (q (w 0xbe01086d7005e 0x182c4b8808d0089 0x90c009834f0d42 0x1c5c0aa83d1002e) (w 0x1c1c37b80130dfa 0x8401782430072 0x860178c9501c6 0x24020800d0039))) (q (q (w 0x8ba006c0390026 0x91c1f580dd02f2 0xf540788970803b 0x2a8c1d3833908a6) (w 0x17e4305801d0b6a 0xd3c18280ab10be 0x14421d85450b66 0x1e943cf876b15e2)) (q (w 0xe4009800d0e4a 0x13aa017c021007a 0x11b41ca84bf03c2 0x180c08584170672) (w 0x15641d5870f0c2e 0x2ac0588c77085a 0x7bc13d81bd060a 0x1e94392878300a2)))) (q (q (q (w 0x1afc01c8af10f3e 0x8401e800d005e 0x1041b985b48083 0x343cf8af10d7e) (w 0xe401e802f0042 0x12fc01f8710801b 0x1bfc28a8051099a 0x6f4320870d0dee)) (q (w 0x3401c8097005f 0xbc010403f8042 0x26245d5402f801a 0x1a1425b85ab06a2) (w 0x1bfc01080510df6 0xf45aa8691005e 0x16cc2fc85b50e0e 0x3601c800d007e))) (q (q (w 0xeb40c4840311b9 0x15dc09280510106 0x233c15281570026 0x15dc12382430072) (w 0x340108c950026 0x704080846e805f 0x2374048844f13fa 0xcd425f892500a2)) (q (w 0xd3c2fd82a51546 0x16cc42781bd0c82 0x18412185450ade 0xbc028800d119e) (w 0x16ac37d402f8072 0xbc028815715d2 0xbc2017c021001a 0x56c03982910106))))) (q (q (q (q (w 0x15dc0178c95048e 0x1440098021001a 0x8603d8764801b 0xe410b80090e09) (w 0x343ce80130ede 0x22006c2510013 0x19e429f401384c2 0x97c21089391132)) (q (w 0x241c0a1402f8012 0x24c0c78009089e 0x24e44ee867a8073 0x2456a825f0842) (w 0xeb42d28038807b 0x55c017803c8073 0xbe00983ad0072 0x1eb201cc18f0025))) (q (q (w 0xfe004809d01ae 0x22020c1f10011 0x66c004404583ee 0x16e0d0800880a3) (w 0x22033c1850011 0x974004406b89f2 0x1e612f800880e7 0x22040c00d0325)) (q (w 0x4a4004408583fa 0x2460c68008810f 0x2204bc2010011 0x23e4004409d91da) (w 0x3562bc8008818f 0x2206bc99b0011 0x7e400440dd94b2 0x3c6233800881c7)))) (q (q (q (w 0x2f4a07ac6470011 0x3413340f7801a 0x406105800881ff 0x22081c1a50011) (w 0x88c0044111841e 0x4862a180088227 0x22091c48b0011 0x3a400441298e66)) (q (w 0x4e61de800881d3 0x2201dc03b0011 0x342b0413b8956 0x53e3f28008827f) (w 0x22014c0290011 0x19400441518472 0x54e0d1800880cb 0x22003c0070011))) (q (q (w 0x3401a400998b6 0x476006811c806b 0x52207cc00d01f1 0x3407e4149801a) (w 0x1d841648078801b 0x9044db87e70822 0x202c39e87110fb2 0x17e42cf861f07f6)) (q (w 0xeb41a7860b0b66 0x108418640fd8b4a 0x81403c415b95aa 0x207a0b1ca21126e) (w 0x10441e783cd136e 0x58c177840d02ba 0x129c22d84a905b6 0x187c22781d10932))))))) (q (q (q (q (q (q (w 0xbc07e818f0b3e 0x28740e841698b4a 0x187c0b48707136e 0x3f42d2818f0b3e) (w 0xb6c0b1803e82d3 0x8b40e88499094e 0xbc1d68169031e 0x6640ab402f81fa)) (q (w 0xeb40c7802f11ba 0x23450984f0805f 0x4a01fc0b90116 0x13cc2a0402f805e) (w 0x108444c893916a6 0x7c1a0408b80f2 0xfec18b81750186 0x2442d284cf05de))) (q (q (w 0x2c7200fc3ad005e 0x21c00f808d89f6 0x7e009802f075a 0x190c3ef852717b5) (w 0x4a07ec61f0ce2 0x7c01781570116 0xf40ab408b875a 0x7e009808b003e)) (q (w 0x7c00980870119 0x183a00fc3ad005e 0x2c540e3835903c6 0x27c00280910eb2) (w 0x4a404985a711ea 0x4c00f83ad0b4a 0x9140b98138805f 0x21c0a981128117)))) (q (q (q (w 0xbe009801f005e 0x247c046c5a5119d 0x3a44828079010a 0x90c2d9884f11ba) (w 0x44e1d6801f005e 0x27403e80910299 0x325408982470026 0x7e31e801f005e)) (q (w 0x21c0a880450ca5 0x2c72017c3ad00f2 0x21c01780050efe 0xbe00983ad00f2) (w 0xf2c1e889cb0099 0x2c2427e84f301fa 0x19c048812300f2 0x169401780090b3e))) (q (q (w 0x1f7c0ef87f8805f 0x1d2440987171286 0x187c2fd802f100e 0x169400f859f069e) (w 0x230419582b8805f 0xbc12188dd119e 0x4c03385a5003e 0x11621b87d4805f)) (q (w 0x36a026c1e300f1 0x26dc22783cb0722 0x1fbc3fa87f30a9a 0x19142cf861f0fa6) (w 0x19e2d388f50b66 0x113c03c83750931 0x1f62d388f50fb2 0x15344db823f057d))))) (q (q (q (q (w 0x17ec2cf861f0676 0x2462d98645069e 0x1f6009818f00f9 0x167c32880450121) (w 0xd408f877c8123 0x1f4048822d1016 0x217c1d68067020a 0x19e2d986450a8a)) (q (w 0x24605984d90ee1 0x2763e9828f0fe9 0x1f40ef88810ef9 0xf3404e83610c3a) (w 0xbbc1b2815d079e 0x182c42788f500ce 0x16cc2d3861f0bf6 0x16941d6859f069e))) (q (q (w 0x25c13e807a80cf 0x193c03386290eca 0x202033c5a5075a 0xdfc32281090b3a) (w 0x180c21785b30386 0x1c1c4c087110e16 0x16941d680670e1a 0xd2017c01f005e)) (q (w 0x1943804035820a 0x1c9402e808c80cb 0x15dc03281311182 0x45a017c01f005e) (w 0x18f4017405d8bea 0x1965378034805f 0xa7201ac44f0069 0x1240e383cb03c6)))) (q (q (q (w 0x1f842a6844f08f2 0x16cc42787d30ff2 0x27c07485a711ea 0xf1c34a83c880cf) (w 0x2a410140498092 0x12401a879f0fa2 0x113c12589db053e 0x1142d98645109e)) (q (w 0x142cf865101d2 0x1f7a002c09f002e 0x16cc322800500ca 0x16033809f002e) (w 0x52438481e3038d 0x1c5c38388d9123e 0x213c0498067000a 0x3a4022809f0b66))) (q (q (w 0x2412002c59f0ca2 0x90c46e88cf123e 0x16cc42780e9000a 0xeb4017801f0c7a) (w 0x1601781290b4a 0x54200fc18f00e5 0x1ca01ac08702a6 0xd4009403b8076)) (q (w 0xd40788010806b 0xbc002808b0b62 0x50408280d2800b 0x18f400240118fce) (w 0xbe0ad8012800b 0x253a01ac56b0441 0x19fa022c5a70ad2 0x1f2c26a4049898a)))))) (q (q (q (q (q (w 0x1ebc3b5867f08f2 0xeec03b8bb080cb 0x19440e286db009e 0x1242d9889b0b3e) (w 0x96c002848d031e 0x14c0f54049800a 0x71440181b7066a 0x117c25384a100ca)) (q (w 0x167c3288051031e 0x142d9884f1136 0x2f02032c049024a 0x19438989d1125e) (w 0x15a402482430aee 0x194a024c0050b4e 0x126024845f034e 0x16044138ae9004d))) (q (q (w 0x16cc352889b13a2 0x63c02480051036 0x1260e2855c804f 0x2bc2032c11d0a39) (w 0x4a033c065098a 0x12340334027804e 0x143b587250e02 0xbbc1f583c680cf)) (q (w 0x2ac05980c30d7e 0x151c14f82f7020e 0x1e940b580670f52 0x9c380876b0e4a) (w 0x1240024067800a 0x19c2d9889b0072 0x71410c82a70093 0x3da03bc00500ce)))) (q (q (q (w 0x1dc37e816b158a 0x16cc44d804f091a 0x194403381c50776 0x50a03bc0050b3e) (w 0x4c3ba818f011e 0x284c3bd800d020a 0x9c28a84390092 0x13c0de85590a8a)) (q (w 0x7141dd85b31136 0x142cf865100ce 0xe42ae400d80ee 0x19c0e2800d0dfa) (w 0x2400285b31136 0x1cc0c78094801b 0x90c061822103c6 0x9e0b585a70ad2))) (q (q (w 0x9c38080390db5 0x5ac2d9889b0572 0x78c00f40278aee 0x9e0138004803f) (w 0x28464a400d801a 0x12bc22f404982ae 0x2fc1c3404f801a 0x5ac17b8107007e)) (q (w 0x1dac39287a50f52 0x19e2d388f50e02 0x10aa039c16b0009 0x1fec2cb887703d2) (w 0x1cba03bc73d101e 0x1dc03ec2f70982 0x169c2b485a900c2 0x1a422c838680ef))))) (q (q (q (q (w 0x1474032803f017e 0x2060a285a711ea 0x1d7c4038a6f0351 0x51404081af1646) (w 0x16cc42784cd00ee 0x1cc03bc5a711ea 0x129c22f4073800a 0x6b4012408783a2)) (q (w 0x8c1c340258366 0x6bc28e803f0117 0x9423a85a711ea 0x213c50985450eee) (w 0x8641d2408d8b66 0x1cc3bd8087011a 0x7c10d4073800a 0x1c44435816b010e))) (q (q (w 0x19c03986fd0e2e 0x3402785a70ad2 0x2d4083401f800a 0x1ea40f0816b05ee) (w 0x1c043b587250f4a 0x13e2d9884f099a 0x16a4030807d03d9 0x11640d4407382d6)) (q (w 0x7b4591844f18fa 0x5140408061035e 0x1454266816b00e6 0x169c47a85b3109e) (w 0xc1c1f684ac80e7 0x6ec0e8849902da 0xb4a03ec5b31136 0x6b430a8bed0552)))) (q (q (q (w 0x18410c808900fa 0x284c3bd81db0876 0x1334039871d044e 0x1ce2d9884f0a2a) (w 0x1cc37e816114d9 0x7c28a84bf009e 0x19200fc00d000a 0x13e2d9889b05ce)) (q (w 0xfc05f839f17b9 0x5ac2d388f50a3a 0x13c22785b3109e 0x13e2d9889b05ce) (w 0x8c160839f1499 0x732032c61500d2 0x1d435682710f4a 0x233a034c4cd15d2))) (q (q (w 0x51c03480610982 0x30c0b5821f0442 0x169c2b482430aee 0x1a600f800d000a) (w 0x87c05e838705ed 0x15a438686f710d6 0x5ac30a82ab0b4e 0x31f430a82c1021a)) (q (w 0x16cc42784bf0e22 0x1a437b870d02d6 0x1400f82430aee 0x14e2006c00d099a) (w 0x4c03c820d093a 0x834641401f801a 0x1a6006801f00f2 0x2032039c03901f5)))))))) (q (q (q (q (q (q (q (w 0x18425381af0982 0x145437d8a21009e 0x13e266815f000a 0x87c17b81e90115) (w 0x29b448a861510ee 0x1dc37b870d0e22 0x5ac039804f00ce 0x15a4034800d02be)) (q (w 0x13e002801f0b4e 0x6e428e803f0845 0x169c47a85b31136 0x19c2608b4e80cf) (w 0x11d2033c6fd0eee 0xfc1cd84230046 0x23d42d9884f0a3a 0x6bc17b40238b4e))) (q (q (w 0x165c011803f8362 0x1bf4509877b00ce 0x7c027871d0eee 0x128a00fc00500d2) (w 0x34041853b0426 0x3600f8027003e 0x7e0a285050e49 0x4a011c3cb0c25)) (q (w 0x2ac5184013807a 0xcec21d854d021e 0x1514073843a804f 0x2a44081403d80c2) (w 0x19e0138730809f 0x19c081824508c9 0x265c07785af0476 0x1292034c0050202)))) (q (q (q (w 0x14454284b305f6 0x19e0808067000e 0xc02d803b0be5 0x14080806900ce) (w 0x2b34027809a8077 0xa6c07780eb0476 0x12e43fa404f932e 0x2ac05680b1009e)) (q (w 0x259c3ed86d10a3a 0x60401d87ff0e82 0x1e7a01dc005001a 0x1f7a013c7ab004e) (w 0x7c1dd804f82de 0x7142b78651007a 0x9c2a2859f0b0e 0xec006848d000a))) (q (q (w 0xb5c14a84de804f 0x265c07588eb059e 0x322033c0130536 0x1a6044839f03ca) (w 0x5c03480670fe9 0x10040d5809f0382 0x1d044b387db0a3a 0x3410a80270ffe)) (q (w 0x9e01d83a9000a 0x37400680070241 0x11c3d0400781ae 0xee3d5879f15e2) (w 0x7141dd851b009d 0x11e2cf86510b0e 0x1f6c3f48c130395 0x15bc00f80470ffe))))) (q (q (q (q (w 0x123400285450076 0x1c5a013c007004e 0x15341ff83cb00ae 0x1c0438981c50e0e) (w 0x6740138981000a 0x9ec05d4027800a 0x91c0f185ff0306 0x4e41188001073e)) (q (w 0x224032816702da 0x10ec18288f50156 0x1e943d481e10b4e 0x14543cf8af10e4a) (w 0x1fcc01786ee8003 0x1fec36780b100d2 0x1f40d68064805f 0x15bc1738089089e))) (q (q (w 0x74017803b8a8a 0x145426682150752 0x15bc173843b0156 0x7603084bf0a8a) (w 0xa9406080110149 0x182c2fd87e7060a 0x145401d8089069e 0x15142b782e70876)) (q (w 0xec3fd401180c2 0xf421d801d0022 0x18425f8515099a 0x9c26684bf0002) (w 0x13b2000c005001a 0x121429684fd009a 0x2d9c5438b99048a 0x113c47a810b0822)))) (q (q (q (w 0x4cc3ec85a70796 0x9c00684bf0002 0xefc27f85108003 0x5c03c83ed03c6) (w 0x1c944648305086a 0xd3c44387af0f4a 0x1425f843b0112 0x9c0068af10f3e)) (q (w 0x9a008c001000a 0xec21c401d897e 0xb9c21d8807101e 0xbe2a2856f00c2) (w 0xd64143807f0b11 0xc03c8b1503c6 0x221c0aa8305086a 0xb9c2d388f5069e))) (q (q (w 0xbc2a2856f00c2 0x74c03480f28007 0x1e40f1828700fe 0x5541828435002e) (w 0x23d41a78887042a 0x184173843b0b4e 0xbc00185450ade 0x1852001c005099a)) (q (w 0x22403e81ad0116 0x113c2a2851d0872 0x14640128b5a802f 0x78c02084ed010e) (w 0x5c01f8b2300f2 0x1cbc3ef87d9089e 0x258447a80030faa 0x3400e85450b4e)))))) (q (q (q (q (q (w 0x40028027099a 0x75c09b40018022 0xcf40f18691039e 0x104427e842f09de) (w 0x5641a48b67155a 0x3401384bf0df6 0xe00080050e0e 0x400180130dad)) (q (w 0x98c54b835e8023 0x1c3437b80110e16 0x6f432088d90e22 0x460008707003a) (w 0x21c28c81b316b5 0x1e40f1804109de 0x1bdc008803f1646 0xc38b800d0e02))) (q (q (w 0x742d389610e22 0x297a000c001000a 0x78c081851102b2 0x2ac08882070e4e) (w 0xe260812d0a3a 0x4600580c70e4d 0xe14015805d0279 0x176414b8347014e)) (q (w 0x140c0826f0202 0x400684c1025a 0x5e59081388027 0x13ac35f84fd048e) (w 0x4c3d083610256 0x13045fc85a711ea 0x15434d805303c2 0x1c00887a30006)))) (q (q (q (w 0x340028001025a 0x15bc00f80fe8007 0x5f43ff40078a8a 0x1c008c45908b6) (w 0x194400284c10006 0x482001c0010b3e 0xc04f40078016 0x8cc5c94013801a)) (q (w 0x1eac41582b302ce 0x6d200ec7af0f52 0x8cc5c981670072 0x15142b78587038a) (w 0x13427840258052 0xf2c00e8025045a 0xa40ee89ab06b2 0x258447a84c50026))) (q (q (w 0x3400080050b4e 0xe00084c10006 0x1772009c4c50001 0x11d40dc847b022a) (w 0x8ba00ec1c508e2 0x740b38139091e 0x1c0438686f70752 0x5c04f401d8466)) (q (w 0x1c2c1b084eb09fa 0x743848029000e 0xc7c38985870466 0x15142b788d90e02) (w 0x1c442d388f512c2 0x400280030026 0x600084c1001a 0x401881250091))))) (q (q (q (q (w 0xc08d88c08007 0x412188cf054a 0x7c1b280fe800f 0x15142d3856f11ea) (w 0xc00080050062 0x426080068003 0x1c3437b80fe8003 0x1b12000c0010007)) (q (w 0x4a2003cb9b0066 0x8d43b8400d8002 0x10ec00240138d8a 0x1dac38080b3002f) (w 0x7664a86bf0f3e 0x2fc36583870b51 0x18400b80b90166 0x1472012cc95000a))) (q (q (w 0x1aec0ea87750122 0x140008061004a 0x3e42a24025992a 0x1dc4014c0b3004f) (w 0x1400080250d8a 0x19f400b4025992a 0x2cfc00c8006802f 0x1cbc36287710026)) (q (w 0x9433e80170faa 0x1e00e8c95000a 0x4e359823504ed 0x4c057813f0089) (w 0x1bdc002800102d6 0x7437e82350e1a 0x1e00680070d66 0x13cc2a580ab01c1)))) (q (q (q (w 0x14ec03c84b503c6 0x4e000850b0a7a 0x5e2c380b700dd 0x52a00cc4c5000d) (w 0x1dac3d587af02d6 0x5e19280170d7e 0x1c0435f80290ed5 0x760008129000a)) (q (w 0xf9c34285f5157d 0x1d94315801505ea 0x193c285800709f6 0x7200ac0010032) (w 0x2400a83250b0e 0x13040008129000a 0xf2c3104015800e 0x964016824d0316))) (q (q (w 0x25c03d88990a76 0x2fe427d86290eca 0x64327867d05de 0x5400080070252) (w 0x541778005002e 0x1a00ac0010252 0x1e64a80150982 0x560028001004d)) (q (w 0x163200bc3050651 0x14bc199823300a6 0x660f184f3080e 0x76003800104ad) (w 0x400e80d9024d 0x5ac04c401d800e 0x43d2876b0f5e 0x9600e8005091a))))))) (q (q (q (q (q (q (w 0x74262831d0009 0x40948009004a 0x51c09f401d897e 0x5ac330887708b2) (w 0x9e11b8bb0804b 0xa600380010095 0x233c4c683f90b59 0x12fc262835905b6)) (q (w 0xc4210840b15aa 0xa4482824307a2 0x140a015c01d02ae 0x41409f402d914a) (w 0x159c3178451006a 0x140b584790002 0x1e9401588c10186 0x2414121848d0e4a))) (q (q (w 0x55c0ca82b90052 0x742bb8131003a 0x15bc03181b88057 0x19dc06280bd054a) (w 0x11e4631802d0c62 0x24540e283d102d6 0xae401586f70e02 0x140148905032a)) (q (w 0x15dc574807502ae 0x4ea00ec01d0486 0x1c00080cb019e 0x8ac0fa81648053) (w 0x16c028802901aa 0x1c000808501ea 0xb4400c401d803a 0xfbc08c40198ee6)))) (q (q (q (w 0x1c1248765047a 0xbba014c00101c6 0xae05580c30e1e 0xb613988a70439) (w 0x62017c19d0009 0x1ac1f7853b0562 0x13ec003800b0036 0x1d94015802f0002)) (q (w 0xa432780010c52 0x3a00cc01d0c9e 0x9f2007c0190002 0x25c01083eb0086) (w 0x1c00086290eca 0x84260827c8033 0x6e0008629012e 0x865a780370ee1))) (q (q (w 0x3c327801b0031 0x2264140400f803a 0x13ec06880190c56 0x400e864f0e02) (w 0x1bea00cc713000a 0x3c37e801902c2 0x1e7c00b81ee801f 0x187c3d2872515e2)) (q (w 0x1c448140178b3e 0x4002802b0033 0x25bc393401b83c6 0x6c3cf800b145a) (w 0xddc003800502d6 0x9c2c6401b8002 0x138a00cc0610032 0x11dc0e487c90a6a))))) (q (q (q (q (w 0xb43cb8a890382 0x149c5cd87df0b1a 0x13f428580050032 0x418a81e30c56) (w 0x4015801d0c9e 0x53c18a801b00be 0x14007864f0002 0x3340354019803a)) (q (w 0xddc18a80190016 0x7432780070002 0xbbc06180148017 0x28ac209400b8016) (w 0x145a787710216 0x40ea88b905de 0x1df200cc00f0016 0x64219801b8982))) (q (q (w 0x1ddc3c081d51172 0x2e00780010016 0x37c46883d70559 0x4d400483010866) (w 0x30c05f82ef0982 0x5418f89610156 0x1e8c0b580170b4e 0x1c00087a50f5e)) (q (w 0x5e005800f000a 0xb8c1b8843d0045 0x1fe43ef8061092e 0x2ac4038749101e) (w 0x6411b80128033 0x17c0008059000a 0x4e3278005002a 0x4400f837b0029)))) (q (q (q (w 0x167c32880130982 0x4600285b31136 0x4417780c301f1 0x1400080170a8a) (w 0x46005800f003a 0x1474171812f00d1 0x1ddc38e8b4f0ee2 0xc8a009c5b30bf2)) (q (w 0x2418080df09c2 0x142c00984c101da 0x193c00380010752 0x1e043bd87770e3a) (w 0x82003c0050eea 0x1c17783190036 0x1ddc3bd87810eea 0x7400280010022))) (q (q (w 0x12003c00b001e 0x262b48001004a 0x5ac00480e510ed 0x245438b85a70ad2) (w 0x3c00387010dfa 0x1d72003c00d000a 0x405187430c9e 0x1c00e81570062)) (q (w 0x2e03680068013 0xd8c0b5813f0441 0x1c943d283d115ce 0x15a40618009120a) (w 0x15dc00285a70c0e 0x1c00588c10486 0xc00381310002 0x1ca4000c0010252)))))) (q (w 0x63de80008007 0x800301fd 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h31 h48 h51 h55 h59 h61 h62 h79 h95 h96 h112 h119 h123 h125 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u115 := (R u51 Z2594 51)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4146,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1280,(R u13 Z2285 13),Z3704⟩,⟨Z404,(R u98 (R u65 Z1692 65) 98),(R Z2673 u20 20),Z3881⟩,⟨Z617,Z1905,(R (R Z2990 u26 26) u62 62),(R (R Z3966 u79 79) u96 96)⟩,⟨(R u82 Z1000 82),Z2112,Z3446,Z4048⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1367 u31 31) u59 59),(R u126 Z2365 126),Z3760⟩,⟨Z486,(R u51 Z1752 51),Z2736,Z3906⟩,⟨(R u13 Z735 13),Z1962,(R Z3094 u59 59),Z3985⟩,⟨Z1069,(R u98 Z2157 98),Z3524,(R Z4068 u96 96)⟩⟩,⟨⟨Z175,Z1424,(R u48 Z2450 48),Z3803⟩,⟨Z530,(R u34 Z1802 34),(R u127 (R u119 Z2840 119) 127),Z3926⟩,⟨Z830,(R u48 Z2026 48),(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4009⟩,⟨Z1182,(R (R Z2217 u111 111) u123 123),Z3577,Z4093⟩⟩,⟨⟨Z320,(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3839⟩,⟨(R Z564 u79 79),Z1860,(R u119 Z2889 119),(R (R Z3946 u14 14) u96 96)⟩,⟨(R u82 Z912 82),Z2076,Z3324,Z4029⟩,⟨(R Z1233 u96 96),Z2247,Z3637,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4150,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3721⟩,⟨(R u13 (R u1 Z417 1) 13),(R u34 Z1726 34),(R Z2696 u115 115),Z3885⟩,⟨(R u13 Z637 13),(R u34 Z1916 34),Z2995,(R Z3970 u79 79)⟩,⟨(R u82 Z1010 82),Z2117,Z3464,Z4053⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1389 u95 95) u123 123),(R u48 Z2384 48),Z3764⟩,⟨(R Z510 u66 66),(R u51 Z1765 51),Z2756,Z3913⟩,⟨Z783,(R Z1982 u55 55),Z3113,Z3990⟩,⟨(R (R Z1126 u70 70) u94 94),Z2170,Z3540,(R Z4074 u96 96)⟩⟩,⟨⟨(R Z191 u66 66),Z1436,(R u48 Z2459 48),Z3810⟩,⟨Z536,(R u98 Z1827 98),(R u127 (R u119 Z2852 119) 127),Z3930⟩,⟨(R u18 (R u1 Z840 1) 18),Z2043,(R u63 (R u48 Z3270 48) 63),Z4013⟩,⟨Z1202,(R (R Z2222 u111 111) u123 123),Z3601,Z4097⟩⟩,⟨⟨Z330,(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),(R u51 Z2598 51),Z3847⟩,⟨Z590,Z1880,Z2932,(R Z3950 u14 14)⟩,⟨Z934,Z2086,Z3333,Z4034⟩,⟨Z1251,Z2258,Z3649,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4162,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1329 82),Z2329,Z3735⟩,⟨(R u13 (R u1 Z424 1) 13),(R u98 Z1735 98),Z2707,(R Z3897 u79 79)⟩,⟨(R (R Z719 u70 70) u77 77),(R u98 Z1932 98),(R u126 Z3004 126),(R Z3976 u79 79)⟩,⟨Z1038,(R u34 Z2128 34),Z3489,Z4058⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1393 u95 95) u123 123),(R u63 (R u48 Z2392 48) 63),Z3784⟩,⟨Z517,Z1779,(R u126 Z2787 126),(R Z3918 u14 14)⟩,⟨(R u48 Z787 48),(R u119 Z1987 119),(R Z3121 u123 123),Z3994⟩,⟨Z1135,(R Z2191 u59 59),Z3547,Z4079⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z1447,Z2513,Z3826⟩,⟨Z547,(R u98 Z1837 98),Z2872,Z3936⟩,⟨(R u82 (R u65 Z866 65) 82),Z2056,(R u63 (R u48 Z3274 48) 63),(R Z4019 u96 96)⟩,⟨Z1214,(R u48 Z2229 48),Z3616,Z4103⟩⟩,⟨⟨Z342,Z1623,(R (R (R u51 Z2616 51) u55 55) u59 59),Z3858⟩,⟨Z598,Z1887,(R (R Z2938 u59 59) u61 61),(R Z3957 u14 14)⟩,⟨(R Z938 u20 20),Z2093,Z3341,Z4038⟩,⟨Z1262,(R Z2270 u112 112),Z3670,Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1349,(R u126 Z2361 126),Z3745⟩,⟨(R u65 Z446 65),(R u98 Z1740 98),(R (R Z2726 u55 55) u61 61),Z3902⟩,⟨(R (R Z723 u70 70) u94 94),(R u98 Z1943 98),Z3086,Z3981⟩,⟨Z1057,(R u98 Z2148 98),Z3496,Z4063⟩⟩,⟨⟨Z139,Z1404,(R u63 Z2401 63),Z3793⟩,⟨Z524,(R Z1796 u115 115),Z2795,Z3922⟩,⟨(R u48 Z797 48),(R u48 Z2016 48),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z3998⟩,⟨(R (R Z1154 u31 31) u55 55),Z2198,Z3561,Z4083⟩⟩,⟨⟨Z310,(R u13 Z1464 13),(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨(R Z559 u79 79),Z1850,(R Z2883 u55 55),(R Z3941 u14 14)⟩,⟨(R u82 Z906 82),Z2064,Z3320,Z4023⟩,⟨Z1227,(R u48 Z2236 48),Z3620,Z4109⟩⟩,⟨⟨(R Z400 u70 70),(R u34 (R u1 Z1666 1) 34),(R u51 Z2652 51),Z3866⟩,⟨Z613,Z1898,(R (R Z2961 u123 123) u125 125),(R Z3962 u79 79)⟩,⟨(R Z966 u115 115),Z2103,Z3424,Z4043⟩,⟨Z1268,(R Z2275 u112 112),Z3684,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4147,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1282,(R u13 Z2294 13),Z3706⟩,⟨(R Z405 u70 70),(R u98 (R u65 Z1694 65) 98),Z2690,Z3882⟩,⟨(R u13 Z630 13),(R u34 Z1906 34),(R (R Z2991 u26 26) u62 62),(R Z3967 u79 79)⟩,⟨(R u82 Z1007 82),Z2114,Z3460,(R Z4050 u96 96)⟩⟩,⟨⟨(R u1 Z103 1),Z1370,(R u126 Z2374 126),Z3761⟩,⟨Z497,(R u51 Z1754 51),(R u119 Z2742 119),Z3907⟩,⟨(R Z749 u31 31),Z1965,(R Z3096 u59 59),Z3986⟩,⟨Z1072,(R u98 Z2158 98),Z3536,(R Z4069 u96 96)⟩⟩,⟨⟨Z184,Z1428,(R u48 Z2453 48),Z3805⟩,⟨Z531,(R u34 Z1810 34),(R u127 (R u119 Z2841 119) 127),Z3927⟩,⟨(R u18 (R u1 Z833 1) 18),(R u48 Z2028 48),(R u63 Z3235 63),Z4010⟩,⟨Z1190,(R (R Z2219 u111 111) u123 123),Z3578,Z4094⟩⟩,⟨⟨(R Z322 u5 5),(R (R (R Z1498 u77 77) u94 94) u125 125),(R u98 (R u82 Z2586 82) 98),Z3840⟩,⟨Z565,Z1866,(R Z2911 u128 128),(R Z3947 u14 14)⟩,⟨(R u82 Z914 82),Z2077,Z3325,Z4030⟩,⟨Z1235,Z2252,Z3639,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4158,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1322 82),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3722⟩,⟨(R u1 Z420 1),(R u34 (R Z1729 u2 2) 34),(R Z2697 u115 115),Z3886⟩,⟨(R (R u13 (R Z639 u5 5) 13) u14 14),(R u34 Z1917 34),(R u126 Z2997 126),(R Z3971 u79 79)⟩,⟨(R u82 Z1011 82),(R u34 Z2119 34),Z3465,Z4054⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1390 u95 95) u123 123),(R u63 (R u48 Z2385 48) 63),Z3765⟩,⟨Z512,(R u51 Z1766 51),(R (R Z2778 u22 22) u62 62),Z3914⟩,⟨(R u48 Z784 48),(R Z1983 u55 55),(R (R Z3118 u123 123) u128 128),Z3991⟩,⟨Z1129,Z2172,Z3542,(R Z4075 u96 96)⟩⟩,⟨⟨(R u65 Z232 65),Z1440,(R u48 Z2460 48),Z3813⟩,⟨Z541,(R u98 Z1828 98),(R u119 (R Z2855 u115 115) 119),Z3932⟩,⟨(R u82 (R u65 Z859 65) 82),Z2044,(R u63 Z3271 63),Z4014⟩,⟨(R (R Z1205 u20 20) u22 22),Z2223,Z3603,Z4098⟩⟩,⟨⟨Z332,(R u30 Z1617 30),(R u51 Z2604 51),Z3848⟩,⟨Z592,Z1881,(R (R Z2933 u59 59) u61 61),(R Z3951 u14 14)⟩,⟨(R u51 Z935 51),Z2088,Z3335,(R Z4035 u96 96)⟩,⟨Z1254,Z2259,Z3651,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4163,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1334 82),(R u48 Z2330 48),Z3738⟩,⟨(R u1 Z426 1),(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3899⟩,⟨(R (R Z720 u77 77) u94 94),(R u98 Z1936 98),Z3015,(R Z3977 u79 79)⟩,⟨(R (R Z1044 u5 5) u22 22),(R u34 Z2131 34),Z3491,Z4060⟩⟩,⟨⟨(R u65 Z128 65),Z1394,(R u63 Z2394 63),Z3786⟩,⟨Z518,Z1781,(R u126 Z2788 126),(R Z3919 u79 79)⟩,⟨Z794,(R Z2006 u111 111),(R (R Z3122 u123 123) u128 128),Z3995⟩,⟨Z1141,(R Z2193 u59 59),Z3553,Z4080⟩⟩,⟨⟨Z300,(R u30 Z1452 30),(R Z2537 u115 115),Z3827⟩,⟨Z548,(R u98 Z1838 98),Z2878,Z3937⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R Z2058 u112 112),Z3317,Z4020⟩,⟨Z1215,(R u48 Z2230 48),Z3617,Z4104⟩⟩,⟨⟨Z345,(R Z1631 u31 31),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3860⟩,⟨Z600,Z1892,Z2948,(R Z3958 u14 14)⟩,⟨Z948,Z2094,Z3357,Z4039⟩,⟨Z1264,(R Z2271 u112 112),Z3680,Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1363 u31 31) u59 59),Z2362,Z3749⟩,⟨(R u65 Z447 65),(R u98 Z1742 98),(R u119 Z2729 119),(R Z3903 u96 96)⟩,⟨(R u13 Z725 13),(R u98 Z1948 98),Z3091,Z3982⟩,⟨Z1058,(R u98 Z2151 98),Z3500,(R Z4065 u96 96)⟩⟩,⟨⟨(R (R Z164 u2 2) u20 20),Z1413,(R u63 Z2402 63),Z3794⟩,⟨Z525,Z1799,(R u126 Z2799 126),Z3923⟩,⟨Z814,(R u48 Z2019 48),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4003⟩,⟨(R (R Z1155 u31 31) u55 55),Z2200,Z3572,Z4084⟩⟩,⟨⟨Z317,(R (R (R Z1494 u77 77) u94 94) u95 95),(R u34 (R u18 Z2560 18) 34),Z3831⟩,⟨(R Z560 u79 79),Z1852,(R Z2884 u55 55),(R Z3943 u14 14)⟩,⟨(R u82 Z907 82),Z2065,Z3321,Z4024⟩,⟨(R Z1229 u96 96),(R u48 Z2240 48),Z3632,Z4110⟩⟩,⟨⟨(R Z401 u70 70),(R u34 (R u1 Z1668 1) 34),(R u51 Z2653 51),Z3868⟩,⟨Z614,Z1900,(R (R Z2964 u123 123) u125 125),(R Z3963 u79 79)⟩,⟨(R u82 Z997 82),Z2106,Z3427,Z4045⟩,⟨Z1273,Z2276,Z3686,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4148,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1285,(R Z2297 u61 61),Z3716⟩,⟨Z406,(R u98 (R u65 Z1695 65) 98),Z2691,Z3883⟩,⟨(R u13 Z631 13),(R u34 Z1910 34),(R u126 Z2992 126),(R Z3968 u79 79)⟩,⟨(R u82 Z1008 82),Z2115,Z3462,Z4051⟩⟩,⟨⟨(R u1 Z104 1),Z1375,(R u126 Z2375 126),Z3762⟩,⟨Z498,(R u51 Z1763 51),(R Z2751 u125 125),Z3908⟩,⟨Z777,Z1971,Z3111,(R Z3987 u96 96)⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),Z3538,(R Z4071 u96 96)⟩⟩,⟨⟨Z185,Z1429,(R u48 Z2456 48),Z3806⟩,⟨Z532,(R u34 Z1811 34),(R u127 (R u119 Z2846 119) 127),Z3928⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 Z2031 48),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4011⟩,⟨Z1191,(R Z2220 u123 123),Z3579,Z4095⟩⟩,⟨⟨(R Z323 u5 5),(R (R (R Z1499 u77 77) u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3841⟩,⟨Z587,(R Z1874 u5 5),Z2912,(R Z3948 u14 14)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2080,Z3327,Z4031⟩,⟨Z1247,Z2253,Z3641,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4159,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1323 82),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3724⟩,⟨(R u1 Z421 1),(R u98 Z1730 98),Z2700,Z3895⟩,⟨(R (R u13 (R Z643 u5 5) 13) u14 14),(R u34 Z1922 34),(R u126 Z2998 126),(R Z3973 u79 79)⟩,⟨Z1021,(R u34 Z2122 34),Z3467,Z4055⟩⟩,⟨⟨(R u65 Z125 65),(R Z1391 u123 123),(R u63 (R u48 Z2388 48) 63),Z3773⟩,⟨Z513,Z1768,(R (R Z2779 u22 22) u62 62),Z3915⟩,⟨Z785,(R Z1984 u55 55),(R (R Z3119 u123 123) u128 128),Z3992⟩,⟨Z1130,Z2179,Z3543,(R Z4076 u96 96)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1441 u96 96),Z2488,Z3817⟩,⟨Z542,(R u98 Z1829 98),Z2859,Z3933⟩,⟨(R u82 (R u65 Z862 65) 82),Z2047,(R u63 (R u48 Z3272 48) 63),Z4017⟩,⟨(R (R Z1208 u20 20) u22 22),(R u48 Z2224 48),Z3613,Z4099⟩⟩,⟨⟨Z333,(R u30 Z1618 30),(R u51 Z2610 51),Z3849⟩,⟨Z593,Z1882,(R (R Z2934 u59 59) u61 61),(R Z3953 u14 14)⟩,⟨(R u51 Z936 51),Z2089,Z3337,Z4036⟩,⟨(R Z1256 u26 26),Z2265,Z3661,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4165,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1341,(R u48 Z2331 48),Z3739⟩,⟨(R u65 Z440 65),(R u98 Z1737 98),(R (R Z2722 u55 55) u61 61),Z3900⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R u98 Z1937 98),Z3071,(R Z3978 u79 79)⟩,⟨(R (R Z1048 u5 5) u22 22),(R u34 Z2134 34),Z3493,Z4061⟩⟩,⟨⟨(R u65 Z129 65),Z1400,(R u63 Z2396 63),Z3787⟩,⟨Z519,Z1790,(R u126 Z2793 126),Z3920⟩,⟨(R u48 Z795 48),Z2011,(R u126 Z3220 126),Z3996⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2195 u59 59),Z3559,Z4081⟩⟩,⟨⟨Z308,(R u30 (R u13 Z1453 13) 30),(R Z2538 u115 115),Z3828⟩,⟨Z554,(R u98 Z1839 98),(R Z2880 u55 55),Z3938⟩,⟨(R u82 Z901 82),(R Z2059 u112 112),Z3318,Z4021⟩,⟨Z1218,Z2233,Z3618,Z4106⟩⟩,⟨⟨Z353,Z1659,(R (R (R u51 Z2620 51) u55 55) u59 59),Z3861⟩,⟨Z607,Z1893,(R (R Z2959 u123 123) u125 125),(R Z3959 u14 14)⟩,⟨Z951,Z2096,Z3384,Z4040⟩,⟨Z1265,(R Z2272 u112 112),Z3682,Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1364 u31 31) u59 59),(R u126 Z2363 126),Z3756⟩,⟨(R u65 Z452 65),(R u98 (R Z1745 u66 66) 98),(R u119 Z2730 119),Z3904⟩,⟨(R u13 Z726 13),(R Z1955 u70 70),(R Z3092 u59 59),Z3983⟩,⟨Z1063,(R u98 Z2152 98),Z3517,(R Z4066 u96 96)⟩⟩,⟨⟨Z172,(R (R Z1418 u20 20) u26 26),(R u48 Z2446 48),Z3799⟩,⟨Z528,(R u34 Z1800 34),Z2802,Z3924⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u48 Z2020 48),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4007⟩,⟨(R u119 Z1168 119),Z2205,Z3574,Z4089⟩⟩,⟨⟨Z318,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨(R Z561 u79 79),Z1854,(R u119 Z2886 119),(R Z3944 u14 14)⟩,⟨(R u82 Z909 82),Z2067,Z3322,Z4026⟩,⟨(R Z1230 u96 96),(R u48 Z2241 48),Z3633,Z4111⟩⟩,⟨⟨(R Z402 u70 70),(R u34 (R u1 Z1669 1) 34),(R u51 Z2655 51),Z3875⟩,⟨Z615,Z1901,Z2965,(R Z3964 u79 79)⟩,⟨(R u82 Z998 82),Z2109,Z3437,Z4046⟩,⟨Z1274,Z2281,Z3697,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4149,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1286,Z2307,Z3719⟩,⟨(R u13 (R u1 Z411 1) 13),(R u34 Z1719 34),Z2693,Z3884⟩,⟨(R u13 Z634 13),(R u34 Z1911 34),Z2994,(R Z3969 u79 79)⟩,⟨(R u82 Z1009 82),Z2116,Z3463,Z4052⟩⟩,⟨⟨(R u65 Z116 65),Z1381,(R Z2377 u112 112),Z3763⟩,⟨(R Z509 u66 66),Z1764,Z2753,Z3911⟩,⟨Z782,(R Z1979 u55 55),Z3112,(R Z3988 u96 96)⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),Z3539,(R Z4072 u96 96)⟩⟩,⟨⟨(R Z189 u66 66),Z1430,(R u48 Z2458 48),Z3809⟩,⟨Z533,(R u98 Z1826 98),(R u127 (R u119 Z2847 119) 127),Z3929⟩,⟨(R u18 (R u1 Z838 1) 18),Z2041,(R u63 Z3269 63),Z4012⟩,⟨Z1192,(R (R Z2221 u111 111) u123 123),Z3582,Z4096⟩⟩,⟨⟨Z329,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R u51 Z2597 51),Z3842⟩,⟨Z588,(R Z1877 u5 5),Z2921,(R Z3949 u14 14)⟩,⟨Z917,Z2083,Z3328,Z4032⟩,⟨Z1248,Z2257,Z3644,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4160,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1328 82),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3726⟩,⟨(R u13 (R u1 Z423 1) 13),(R u98 Z1732 98),Z2706,(R Z3896 u14 14)⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R u34 (R u6 Z1923 6) 34),(R u126 Z3003 126),(R Z3974 u79 79)⟩,⟨Z1023,(R u34 Z2125 34),Z3488,Z4057⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1392 u95 95) u123 123),(R u63 (R u48 Z2390 48) 63),Z3774⟩,⟨Z515,Z1777,(R u126 Z2781 126),Z3916⟩,⟨(R u48 Z786 48),Z1985,(R (R Z3120 u123 123) u128 128),Z3993⟩,⟨Z1132,Z2185,Z3546,(R Z4077 u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1446 u96 96),(R u51 Z2499 51),Z3823⟩,⟨Z546,(R u98 Z1836 98),Z2871,Z3935⟩,⟨(R u82 (R u65 Z864 65) 82),Z2053,(R u63 Z3273 63),Z4018⟩,⟨Z1211,(R u48 Z2228 48),Z3614,Z4100⟩⟩,⟨⟨Z336,(R u30 Z1620 30),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3854⟩,⟨Z597,Z1886,(R (R Z2935 u59 59) u61 61),(R Z3956 u14 14)⟩,⟨(R u51 Z937 51),Z2091,Z3339,Z4037⟩,⟨(R Z1260 u26 26),Z2269,Z3665,Z4125⟩⟩⟩,⟨⟨⟨Z88,Z1343,(R (R Z2354 u14 14) u62 62),Z3742⟩,⟨(R u65 Z441 65),(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3901⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u98 Z1942 98),Z3085,(R Z3979 u79 79)⟩,⟨Z1051,(R u98 Z2145 98),Z3495,Z4062⟩⟩,⟨⟨(R u65 Z130 65),Z1401,(R u63 Z2399 63),Z3789⟩,⟨Z522,(R Z1795 u115 115),(R u126 Z2794 126),Z3921⟩,⟨(R u48 Z796 48),(R u48 Z2013 48),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z3997⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2196 u59 59),Z3560,Z4082⟩⟩,⟨⟨Z309,(R u30 (R u13 Z1455 13) 30),(R u34 (R u18 Z2551 18) 34),Z3829⟩,⟨Z558,(R u98 Z1840 98),(R Z2881 u55 55),(R (R Z3940 u14 14) u79 79)⟩,⟨(R u82 Z903 82),(R Z2063 u112 112),Z3319,Z4022⟩,⟨Z1224,(R u48 Z2235 48),Z3619,Z4107⟩⟩,⟨⟨Z399,(R u34 (R u1 Z1663 1) 34),Z2647,Z3864⟩,⟨Z612,Z1894,(R (R Z2960 u123 123) u125 125),(R Z3961 u79 79)⟩,⟨Z960,Z2102,Z3390,Z4042⟩,⟨Z1267,(R Z2274 u112 112),Z3683,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1366 u31 31) u59 59),Z2364,Z3758⟩,⟨(R Z455 u77 77),Z1746,Z2733,Z3905⟩,⟨Z729,Z1958,(R Z3093 u59 59),Z3984⟩,⟨Z1064,(R u98 Z2154 98),Z3521,(R Z4067 u96 96)⟩⟩,⟨⟨Z174,Z1423,(R u48 Z2448 48),Z3800⟩,⟨Z529,(R u34 Z1801 34),(R u127 (R u119 Z2834 119) 127),(R Z3925 u96 96)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u48 Z2025 48),(R u126 (R (R Z3228 u94 94) u125 125) 126),Z4008⟩,⟨(R Z1176 u95 95),Z2211,Z3575,Z4090⟩⟩,⟨⟨Z319,(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3837⟩,⟨(R Z563 u79 79),Z1855,(R u119 Z2888 119),(R Z3945 u14 14)⟩,⟨(R u82 Z910 82),Z2070,Z3323,Z4027⟩,⟨(R Z1232 u96 96),(R u48 Z2242 48),Z3635,Z4112⟩⟩,⟨⟨(R Z403 u70 70),(R u98 (R u65 Z1689 65) 98),Z2664,Z3880⟩,⟨Z616,Z1903,Z2968,(R Z3965 u79 79)⟩,⟨(R u82 Z999 82),Z2111,Z3439,Z4047⟩,⟨Z1277,(R u13 Z2283 13),Z3703,Z4145⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
