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
private def s1674636 : Store4 := (node (node (node (node (node (lf 1138823) (lf 3522847) (lf 1138823) (lf 1138823)) (node (lf 166029477404686) (lf 136351925076026) (lf 166029477404686) (lf 166029477404686)) (lf 14027399367) (lf 2965611)) (node (node (lf 14161207443) (lf 3375457) (lf 14161207443) (lf 14161207443)) (lf 102816619602099) (lf 1728595) (lf 1657395039200673840)) (node (node (lf 10330573028832560988168) (lf 3416479) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 101167352037526) (lf 118761685926038) (lf 136905641320629)) (node (node (lf 12416589993) (lf 1753174) (lf 12416589993) (lf 12416589993)) (lf 1531963) (lf 14698561738) (lf 1999068))) (node (node (node (lf 11208351879) (lf 3457327) (lf 11208351879) (lf 11208351879)) (node (lf 11879702695) (lf 119861129461846) (lf 11879702695) (lf 11879702695)) (lf 15638077641) (lf 1062978719843958954)) (node (node (lf 3691192343) (lf 3539297) (lf 3691192343) (lf 3691192343)) (lf 133603213631667) (lf 133605092909203) (lf 16175145137)) (node (node (lf 19193315342) (lf 3441023) (lf 19193315342) (lf 19193315342)) (lf 12416639157) (lf 8120901719) (lf 16712114357)) (node (node (lf 102816082665643) (lf 119858445107246) (lf 102816082665643) (lf 102816082665643)) (lf 1532074) (lf 2883712) (lf 1056881))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1450033) (lf 133055537627226) (lf 1450033) (lf 1450033)) (lf 128657491845258) (lf 1974507)) (node (node (lf 118209782161559) (lf 3375473) (lf 118209782161559) (lf 118209782161559)) (lf 12416622771) (lf 16443416787) (lf 24831230067)) (node (node (lf 1482925) (lf 100065759117336) (lf 1482925) (lf 1482925)) (lf 16711622839) (lf 136903762043093) (lf 136905641238713)) (node (node (lf 102816082649227) (lf 113261912113206) (lf 102816082649227) (lf 102816082649227)) (lf 1507488) (lf 1982691) (lf 3547567))) (node (node (node (lf 5301985295) (lf 3424599) (lf 5301985295) (lf 5301985295)) (node (lf 16174686383) (lf 133057014022256) (lf 16174686383) (lf 16174686383)) (lf 14027448523) (lf 1925295)) (node (node (lf 963870386017198226) (lf 3506547) (lf 963870386017198226) (lf 963870386017198226)) (lf 20804198422) (lf 1540279456911474710) (lf 134156727894194)) (node (node (lf 95668787273862) (lf 119856968712216) (lf 95668787273862) (lf 95668787273862)) (lf 12416524441) (lf 1117012018828214424) (lf 136905573990584)) (node (node (lf 15906218155) (lf 133053121708086) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 8121098345) (lf 3359007)))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 1204359) (lf 1204359)) (node (lf 166029477404686) (lf 119860592590926) (lf 166029477404686) (lf 166029477404686)) (lf 14564270279) (lf 2965611)) (node (node (lf 14161436819) (lf 3440993) (lf 14161436819) (lf 14161436819)) (lf 133602945179827) (lf 63228026216531) (lf 16175177961)) (node (node (lf 119307817394327) (lf 3359103) (lf 119307817394327) (lf 119307817394327)) (lf 100617260679318) (lf 118761685827734) (lf 16443662549)) (node (node (lf 15637815465) (lf 1966192) (lf 15637815465) (lf 15637815465)) (lf 12550815914) (lf 14832853205) (lf 1933532))) (node (node (node (lf 11208417415) (lf 3522863) (lf 11208417415) (lf 11208417415)) (node (lf 11745452199) (lf 131955757547606) (lf 11745452199) (lf 11745452199)) (lf 15638143177) (lf 15906726061)) (node (node (lf 5838675991) (lf 3424615) (lf 5838675991) (lf 5838675991)) (lf 133603213598867) (lf 1089988771796639890) (lf 132507057856721)) (node (node (lf 1319065) (lf 3473791) (lf 1319065) (lf 1319065)) (lf 136901614297269) (lf 5973401625) (lf 1117027414004367540)) (node (node (lf 129204361732267) (lf 131953073193006) (lf 129204361732267) (lf 129204361732267)) (lf 12550815914) (lf 23623368792) (lf 3449251))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 7583703087) (lf 136354072559706) (lf 7583703087) (lf 7583703087)) (lf 1695823) (lf 1974479)) (node (node (lf 118209782145159) (lf 3482023) (lf 118209782145159) (lf 118209782145159)) (lf 16443154611) (lf 14832836821) (lf 203417436708946)) (node (node (lf 12081004712) (lf 102264782405656) (lf 12081004712) (lf 12081004712)) (lf 136901614297257) (lf 136903762043081) (lf 136905641107641)) (node (node (lf 129205167055019) (lf 117659958689846) (lf 129205167055019) (lf 129205167055019)) (lf 1441952) (lf 2932840) (lf 3383707))) (node (node (node (lf 5301985295) (lf 3490135) (lf 5301985295) (lf 5301985295)) (node (lf 16174686381) (lf 136355548954736) (lf 16174686381) (lf 16174686381)) (lf 13893198023) (lf 1695919)) (node (node (lf 963870386017198214) (lf 3375481) (lf 963870386017198214) (lf 963870386017198214)) (lf 101717107957911) (lf 1540279456911376406) (lf 133605831098546)) (node (node (lf 11879653543) (lf 131951596797976) (lf 11879653543) (lf 11879653543)) (lf 16711622825) (lf 23220412498) (lf 136904768684216)) (node (node (lf 15906250925) (lf 136351656640566) (lf 15906250925) (lf 15906250925)) (lf 118211393167559) (lf 136905372803273) (lf 3440927)))) (node (node (node (node (lf 1204363) (lf 3408175) (lf 1204363) (lf 1204363)) (node (lf 20267261966) (lf 131955220676686) (lf 20267261966) (lf 20267261966)) (lf 15638012103) (lf 15906726059)) (node (node (lf 954862087250813074) (lf 3490145) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213615283) (lf 133605092925651) (lf 16175177937)) (node (node (lf 745531) (lf 3383707) (lf 745531) (lf 745531)) (lf 1515577) (lf 118211594469526) (lf 16443662517)) (node (node (lf 12416524425) (lf 2031736) (lf 12416524425) (lf 12416524425)) (lf 12550815914) (lf 1810651) (lf 3129472))) (node (node (node (lf 13355901063) (lf 3408183) (lf 13355901063) (lf 13355901063)) (node (lf 11745452175) (lf 136353804124246) (lf 11745452175) (lf 11745452175)) (lf 8560262142083443769480) (lf 16175177901)) (node (node (lf 5838921751) (lf 3457383) (lf 5838921751) (lf 5838921751)) (lf 837769598330101906) (lf 1089990970819895442) (lf 1085497268139327664)) (node (node (lf 1417385) (lf 3506559) (lf 1417385) (lf 1417385)) (lf 12416639145) (lf 66526426882073) (lf 13872528070710125068344)) (node (node (lf 102815948431499) (lf 133052584837166) (lf 102815948431499) (lf 102815948431499)) (lf 12416589985) (lf 23623368792) (lf 3482023))) (node (node (node (lf 385039) (lf 3359055) (lf 385039) (lf 385039)) (node (lf 11879702701) (lf 131957099724906) (lf 11879702701) (lf 11879702701)) (lf 183623744012302) (lf 1974447)) (node (node (lf 819738705199775878) (lf 3391859) (lf 819738705199775878) (lf 819738705199775878)) (lf 16443187381) (lf 16443449557) (lf 134706483585203)) (node (node (lf 100617059377319) (lf 113259898847256) (lf 100617059377319) (lf 100617059377319)) (lf 12416622745) (lf 136903762026649) (lf 136905574121688)) (node (node (lf 1053937981860438154) (lf 119858981978166) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1745097) (lf 2932806) (lf 3522833))) (node (node (node (lf 149536802717704) (lf 3473755) (lf 149536802717704) (lf 149536802717704)) (node (lf 16174686377) (lf 136355683172466) (lf 16174686377) (lf 16174686377)) (lf 936862535504150670) (lf 131957100495022)) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (lf 101167352135846) (lf 118211661586583) (lf 2007157)) (node (node (lf 12416524455) (lf 136349643374616) (lf 12416524455) (lf 12416524455)) (lf 16711622809) (lf 121510733439179) (lf 16376496348)) (node (node (lf 129754184655018) (lf 117660227125306) (lf 129754184655018) (lf 129754184655018)) (lf 118211393151111) (lf 136904835670185) (lf 3473695)))) (node (node (node (node (lf 9799024774) (lf 3440943) (lf 9799024774) (lf 9799024774)) (node (lf 97318524510375) (lf 136353267253326) (lf 97318524510375) (lf 97318524510375)) (lf 14564335817) (lf 130307900334251)) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (lf 102816619585683) (lf 133605361377491) (lf 16175177905)) (node (node (lf 1310868) (lf 3408255) (lf 1310868) (lf 1310868)) (lf 66524279136281) (lf 1777753) (lf 16712114389)) (node (node (lf 15637881001) (lf 117659421818926) (lf 15637881001) (lf 15637881001)) (lf 1532082) (lf 1810645) (lf 1056889))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 792729753094504590) (lf 131956025983066) (lf 792729753094504590) (lf 792729753094504590)) (lf 119860593516682) (lf 131957302050988)) (node (node (lf 100615582834823) (lf 3391851) (lf 100615582834823) (lf 100615582834823)) (lf 1089973376486105234) (lf 14564368595) (lf 203417436708946)) (node (node (lf 1482921) (lf 3539327) (lf 1482921) (lf 1482921)) (lf 12416639129) (lf 8120901657) (lf 13872528070709319761976)) (node (node (lf 129205167038635) (lf 136351119769646) (lf 129205167038635) (lf 129205167038635)) (lf 1507504) (lf 1917155) (lf 3514795))) (node (node (node (lf 647183) (lf 3457359) (lf 647183) (lf 647183)) (node (lf 11879702697) (lf 136355146301546) (lf 11879702697) (lf 11879702697)) (lf 183623744012302) (lf 1925327)) (node (node (lf 963853893275631750) (lf 3424627) (lf 963853893275631750) (lf 963853893275631750)) (lf 170428060852246) (lf 16443482325) (lf 134156727894226)) (node (node (lf 100617059360903) (lf 117657945423896) (lf 100617059360903) (lf 100617059360903)) (lf 16711622837) (lf 136903761928345) (lf 136905574121656)) (node (node (lf 11879686315) (lf 131953610063926) (lf 11879686315) (lf 11879686315)) (lf 1736904) (lf 1908841) (lf 3490073))) (node (node (node (lf 12013723795) (lf 3490139) (lf 12013723795) (lf 12013723795)) (lf 1080961229026328744) (lf 14027440328) (lf 202318730371120)) (node (node (lf 48929945346057) (lf 3449251) (lf 48929945346057) (lf 48929945346057)) (lf 101167352135830) (lf 118761685926086) (lf 16712114419)) (node (node (lf 15637749927) (lf 1523770) (lf 15637749927) (lf 15637749927)) (lf 9150418326558640242840) (lf 14765744338) (lf 1999084)) (node (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (lf 113263121064070) (lf 131957033337000) (lf 3490079)))))
set_option maxRecDepth 65536 in
private def p1674636 : Prog := (q (q (q (q (q (q (q (q (w 0x20214fc10701ed 0x9140fc42a1802a 0x81e11f820683f3 0xa8e14d814f04b5) (w 0x80a0acc10702b1 0x8fc1114203848a 0x7e41104223847a 0x90c0f241f98092)) (q (w 0x91412141f383e6 0x5ac0f28221047b 0x5d40f6822c854b 0x7b611e823a82eb) (w 0x8c2116c04504f9 0x80211dc243048a 0x2a4072423d83e2 0x90e05580e681cb))) (q (q (w 0x93a126c24d03c9 0x80610081e503e2 0x7f6104823303f9 0x2b2055c0ab000d) (w 0x1e40ef427d8162 0x35606a8052854f 0x83a10bc233042d 0x9240f241eb83d6)) (q (w 0x35606c80d48493 0x3660fd823f0431 0x7ac0fd42198276 0x824119824a8553) (w 0x7c4105420983ca 0x7fa105c08303e3 0x8940b441ff83de 0x1a407441ef83de)))) (q (q (q (w 0x8ce0df81d8844b 0xaae04182030441 0x852156c1bf0371 0x79c13d4215848a) (w 0x81e103820e848b 0x3a2107c2190091 0x7f4024421980e2 0x80402442af8106)) (q (w 0x7a40f3829a8403 0x13402880de8537 0x8de11f823681bf 0x212158c0b101cd) (w 0x90411a4207840e 0xace1208204846b 0x73a15ac02301cd 0x6820b6c16d0446))) (q (q (w 0x58c07b41cf8126 0x906120822e8447 0x3ba15bc13103c1 0xacc11742b9819a) (w 0xace09b81e2845f 0x3da115c23f0455 0x3c08e423f8266 0x6640b740098012)) (q (w 0xaee05480c2823b 0x75215ec0a901cd 0x7620bec17d02a6 0x6ea033c1d500ce) (w 0x7b40e642bf8152 0xaa402441cd83ca 0x6d40e541ed816e 0x12c07842a98166))))) (q (q (q (q (w 0x5e40a7816c8583 0x6bc113823882db 0x92c0f241af843e 0x4e406c8048843f) (w 0x4e612381e481b3 0x50210dc2270435 0x4fa006c13f001a 0x16211cc00d01fe)) (q (w 0x91e05e80bf0016 0x2f211dc23b03c9 0x6fc0ef424b819a 0xb160df81dc8587) (w 0x2da163c05f02fd 0x3440ec42c9805a 0xb360f4816a8597 0x7920b6c1e702d9))) (q (q (w 0x89c0fb41e5849e 0x7d610981f483ef 0x3ba109c1310551 0x8ec0cf422783a2) (w 0x8ee0df81e0833f 0x57a127c05b0179 0x36c02942a98242 0x85c08b42cf81ae)) (q (w 0x85e097815e822f 0xb020d7c1af02b5 0x59c07b42d1819e 0x7be0f7824c82cf) (w 0x50c09f80210259 0xb4e05980e6849b 0x4960e18125036d 0x57a0e1c1c50371)))) (q (q (q (w 0x35416042d58446 0xb6605080e685af 0xb6e0e280a50371 0x3a215ac2b50255) (w 0x40412642dd80de 0x2a405e42df81ea 0xb8e06880ee85c3 0x4e40c0c2410301)) (q (w 0x54c0a880f68483 0x55c0aa80f682a3 0x55e099829e82ab 0x76a14fc18b03c5) (w 0xfc02442e581ba 0x32c0eb401d803a 0x614074403f8392 0xba606581d885cf))) (q (q (w 0xba2175c1470549 0x62c0ef41c18382 0xbb615380e885d3 0x5fa177c18d03bd) (w 0x71c07b42f180c6 0xbd6016804885e7 0xbde0c7807901d1 0x366015812301b1)) (q (w 0x3da17cc1c903b1 0x782099c1330216 0x3ba179c17b05e6 0x4dc07b42fb859e) (w 0x4240d582f303be 0x6ae0c682fa8213 0x68c0d4822703bd 0x14c0e481d6844f)))))) (q (q (q (q (q (w 0xbf604d809d059e 0x55c0ea41ab8356 0x55c0f141dd83ba 0x48c16f826685ff) (w 0x9b417f81af01ee 0x7740de81bf038e 0x89c17e81ab035a 0x79c0f4826f04d6)) (q (w 0xa40f641af84d2 0x6be0d781ee83bb 0x6ae17e81ab0359 0x4cc0d5426785e6) (w 0x9ac0f3826f04ce 0x85c07b413383d2 0x7bc099810702ae 0x8c0954107835e))) (q (q (w 0x4ce0f3826e8257 0x9bc13582270355 0x6ae0f781e703d2 0x78c0c682cf03b5) (w 0x6bc08381650212 0x7bc0f4826b0356 0x682083c1ef0266 0x84003410982ee)) (q (w 0x29407540218016 0x3ae03980e8814b 0x4be09a812f036d 0x3da099c02b041d) (w 0x840a140fb81f6 0x7c0034135827e 0x50408180fe82ef 0x49c0dd40ff828a)))) (q (q (q (w 0x31e063816c8343 0x6ae08581050285 0x39c0c2821303bd 0xadc16a418581d2) (w 0x3ba07ac0f502c6 0x6be02c816380b6 0x75c13e82e703bd 0x6dc01180f70216)) (q (w 0x4be09781bf0372 0x19c05882e900a5 0x6fc0dc812f03b2 0x4be00d82008163) (w 0x14a0f6c02d03d9 0x3a2100c097012a 0x4dc0e5420f80ee 0x85e0f1821383be))) (q (q (w 0x84e0c58213053d 0x63a0e5c2b30395 0xa9c0ef8075032a 0xa4c0a7825880eb) (w 0x3e408b821c844f 0x6440b7411782b6 0x77c039818e82b7 0x99e0c781de843b)) (q (w 0x3401a40b5816a 0x42c163400d8282 0x3ba134c1d703b2 0x28c0e1426b81b6) (w 0x9f606880bc84db 0x9420bac175043d 0x76a0a6c27b029a 0x52c12e421f81a2))))) (q (q (q (q (w 0x53c12b429f8292 0x6d401180ae8567 0xacc14640238166 0x2cc05e429f853e) (w 0x4fc08282388567 0xade04a80ee8473 0x30405e801f015d 0x4fc08281da858f)) (q (w 0x4fe0f48168820b 0x412109c0510425 0xc01d410582a6 0x37c07740398072) (w 0x37e06480ee8077 0xb5606680c900a5 0xb7e057800300b1 0xbba179c09d0571))) (q (q (w 0x14a0e5c18d0396 0x21c07742ff8142 0xc0604b80ee810f 0xbfc073430381b6) (w 0x5c60b88188860b 0x2d20c4c0a701c5 0x40c11f40b580a2 0x85a081c141028a)) (q (w 0x63c0f1423f831e 0x8fc03d8216831f 0xc26050823e860f 0xbf2185c1c900a5) (w 0x75a0d4c0ef0352 0x63402942fd837e 0x36e0d480db01ae 0x41a186c2cf0351)))) (q (q (q (w 0x774139430f832a 0x52c06c431184ae 0x9d60f6827504a2 0xc4413a81ed04f1) (w 0xb4014825684eb 0x594126827484af 0xb0c08f80150202 0x74c0e381ad0326)) (q (w 0x34406281df03a2 0xc3404d81a901ba 0x36c0f1830f01b6 0x944015827281b7) (w 0x40c0af402b84ae 0x6c0fc4101824e 0x7c0a0411f827e 0x12e02580f2803f))) (q (q (w 0xa22079c18b0585 0x42c178413f845a 0x7620d4c23305fa 0xfc0e4817f0216) (w 0x1440e48266807f 0x93602a82c6845b 0x2120fcc1f902d5 0x3ba0fec04903fa)) (q (w 0x81c05c4257841e 0x4261188108840f 0x14a139c16503c5 0x274029427580ee) (w 0x36c14b4279847e 0x83c06a4289852a 0xbc606e80ee852b 0x27e0278051013d))))))) (q (q (q (q (q (q (w 0x12a17ec09304fd 0x94a025c2c1052a 0xa9214ac259008a 0x53c14342c18296) (w 0x114147430d84aa 0x53c140430f84fe 0x89c14a80450623 0x8f40fa801c8627)) (q (w 0x7d61888252803b 0x9ca0fcc01503f1 0x36203dc0ef00f6 0x1440e540d9802a) (w 0x36c11ec3050397 0xc4617b821684a7 0x63e0268165031d 0x57c07380f50255))) (q (q (w 0x3c07f40f582ca 0x11a007c0c1028a 0x24c187404781da 0x5ac11481f10106) (w 0x11411340ed802a 0x8a4048820a81ff 0x4ae00a816b01de 0x4ba0a2c2f304a5)) (q (w 0x90414b415f804e 0x53c06d819102d7 0x9c0fc420b854a 0x63c03d805283f3) (w 0x89e0b7826d031f 0x14a0c7c197031d 0x30403d816382c6 0x58a03dc0bf0146)))) (q (q (q (w 0x4fc007802305d2 0xb0403f819d00f6 0x2fc05180c10416 0x6fc134402383f2) (w 0x564088800880f7 0x6bc00080fd026a 0x89c09f812500f6 0x304011819702de)) (q (w 0x82c160803d00fe 0x5b4146400983f2 0x40407640238516 0x314068802303f2) (w 0x26160820b0012 0x51c119812f0619 0x47c1864023804e 0x9c01180d10546))) (q (q (w 0x7d40c780fe8047 0x5bc13681470466 0x68407f4027832e 0x34405d829f03ea) (w 0x8c0cb816f004e 0x3c09383128047 0x3e0a38233053e 0x34414f81010625)) (q (w 0x9e013800f801e 0xa7c0a1812501f5 0x65c0b7802701a2 0x240a38023001e) (w 0x2ba004c20b007a 0x17c02c82470006 0x87c0ec81c9058e 0xa940a3814f04ca))))) (q (q (q (q (w 0x53c132400380fe 0x2400180d1054a 0xbfa004c2bd0007 0x344095400f841e) (w 0x9e06680528047 0x67410982d50255 0xbfa011c02300fe 0x87c031824705ba)) (q (w 0xbfa02cc0d105c6 0x3bc05f80c100b6 0x84c0af82d500bf 0x51c0ce8059061a) (w 0x82c01e807f0046 0x91a011c0090006 0x5400e400f801e 0xa94171809103ca))) (q (q (w 0x8c0cb82d90622 0xe10580030012 0xaaa004c1a905c5 0x7600a82cd0126) (w 0xb1a011c179039d 0x9ca02cc24705be 0x3340298295031a 0x7c4040809101de)) (q (w 0x9b412a801b03ca 0xa8203dc15b0326 0x14a051c0ef0122 0x28c06480cd0396) (w 0xc03d81e503e2 0x8c4011407b81b6 0x87a011c25d03e6 0x20c0a382030212)))) (q (q (q (w 0x2440118015003a 0xb4403d825b01de 0x344011401d8006 0xb4403d825b003a) (w 0x3c077401d8006 0x8c175821e80f7 0x1ec031809d04b6 0x74077800300fe)) (q (w 0x3bc03f800e8047 0xb9c183400f803a 0x17c021821f042e 0x18c026804f01e2) (w 0x274011805b05c2 0x3e00e80ef001e 0x51412d8093033d 0x3c067801d057a))) (q (q (w 0x52c14540038006 0x64143400f84b6 0x7606d81ca8033 0x37a011c07900a5) (w 0x95c02f4043813e 0x1e413c82b8809b 0xb6410b80e90046 0x17e027824c8047)) (q (w 0x8c02182e7042d 0x3bc06f802680f7 0x1ee15e807a80ff 0x20e15e82f30479) (w 0x664011407b80f6 0x92c029402380f6 0x5bc0e1808b00d2 0x8c0cc80a901ca)))))) (q (q (q (q (q (w 0xc083402380f6 0x24e127824680f7 0x3bc04482b304cd 0x1ec15b805f00a6) (w 0xa7c15240238046 0x1ec0cc8023019e 0xadc18080528047 0xa9414f80cf00bf)) (q (w 0x8c0cc816f04da 0x5e40b9402380f6 0x6640b582490456 0x3e40ba408980f6) (w 0x51c15180310286 0x8e01182a50112 0x8e011819500f5 0xc12018c06900a5))) (q (q (w 0x1a036c0e900da 0x8640738089814e 0x6c1048084813f 0x35c09480ac8037) (w 0xb2c0ec81b70372 0x79c02282928147 0x11400d8282815b 0x2be0f382868037)) (q (w 0x65408380ad0035 0x32614d81ee8037 0x26c0d6401b8036 0x14c174816e8137) (w 0x8cc03380a301ae 0x6e070801b037e 0xbaa033c18d0135 0x59a04dc01b015a)))) (q (q (q (w 0x6e00d809b02a6 0x45a006c01f0019 0x7e0a081430242 0x97a04dc1dd04b1) (w 0x340dd40a38036 0x43409e801e801b 0x69c02980ef00ca 0xb6c0ef82ef0346)) (q (w 0x31c12a401f82de 0x2b61438271050a 0x31e057830d0549 0x5a411082150229) (w 0x26a067c015018e 0x3e40678245003e 0x3bc01a80c50286 0x1d40d281a70002))) (q (q (w 0x5bc00681b503be 0x6540838015018e 0x7740f3825c801b 0x3bc06282a5048a) (w 0x42c0338053013a 0x54006814702ae 0x90c0b38195020e 0x5bc16d80e701d2)) (q (w 0x40a006c0c90146 0xa6c0c280ad02be 0x340cc8191020e 0x6a2006c0a30096) (w 0x5ec17b401f80c2 0xd60df815103aa 0x62c0c380a500a5 0x6fc0be80350162))))) (q (q (q (q (w 0x28c00682c302ce 0x8a01ac2bd001b 0x6c140804b83ce 0xab200dc035001a) (w 0x7540d5816f0176 0x340b381510466 0x14a01ac01b037e 0x59c0a8817d0382)) (q (w 0x3401a81bf01e6 0x36c14c400d8036 0x7b4128401b83d2 0x3a406b8030806b) (w 0x762018c0ef04d6 0x1f2030c0cb0566 0x6c14e40678316 0x15c044401b83ce))) (q (q (w 0x3a203ac0c1017e 0xc0c029407d84ea 0x15e02b809e8137 0x27a043c0870311) (w 0xc2203ac0750002 0x89402b82bb0332 0x34c1128052813b 0x1d60508075013a)) (q (w 0x30a04ec0b5047d 0x9a02bc05700ea 0x2ec07140278562 0x9e013806900ae) (w 0xb84010816f057d 0x2f2010c07100e6 0x1a4010808b0612 0x9c02b80e900e6)))) (q (q (q (w 0x1c04380bc8043 0x1e013805702ee 0x2c05e830305fd 0x9c02b82b7000e) (w 0x3d2003c2190042 0x2e04480330152 0xa3c145800f01b1 0xc00d81e904b6)) (q (w 0x2a406d800b020e 0x22402f802f0066 0xda005c0a10176 0xa42007c15102aa) (w 0x860d981230362 0x87a013c1310259 0x40368063001e 0x2ec00580a701de))) (q (q (w 0x2e0f381cc8003 0xb1a007c09505c5 0x3bc00fc05b003e 0x36c057402f81b6) (w 0x3e00780228067 0x34402a830b04d1 0x5fa007c00f0046 0x18405981d70216)) (q (w 0x9f406880970402 0x34400780ef0046 0xba007c07b0046 0x3c14d80cd009e) (w 0xbe14d800e8047 0x66c021800900b1 0xbc0688023050a 0x14a004c00f03d2)))))))) (q (q (q (q (q (q (w 0x64c0044023845a 0xdc0198002806f 0x240ca8009020e 0x132003c0070007) (w 0x34417180930002 0xc003800f0536 0x9f400080c0800f 0x1c0a280028003)) (q (w 0xfa001c003057a 0x52400540078196 0x60c11780848013 0x3e0c6807e8017) (w 0xa0402282730525 0x604102400f801e 0x6400780910102 0xa5c13780030226))) (q (q (w 0xbc04181950322 0x34400f40038096 0xa007c04f0006 0x7a4131401985c6) (w 0xc0278006803f 0xc06882b700a6 0x7c03d8019001e 0x16c16c807c800f)) (q (w 0x34400c80070002 0x36c00140018006 0x8d401040018002 0x1e0aa82e48007) (w 0x4e2007c08d01d1 0x79c14440038006 0x6e00d81ee8033 0x7a412e80db04b5)))) (q (q (q (w 0x534099401f83ce 0x86130803503ba 0x4ea00bc01704e1 0xb24108821b053e) (w 0xac1308021002e 0x2ac00880f90002 0x4062803901ce 0x17413381bf01aa)) (q (w 0x3bc16d805300ca 0x174007808f00e2 0x66c07580ef00a6 0x89408e82db032a) (w 0x2940e2821c801f 0x26404b809500a6 0x3ac133400f801e 0x25c02982d30132))) (q (q (w 0x1cc0ca809c8023 0x44077803101d2 0x674007c225001e 0x5410382768023) (w 0x6c001810703d2 0xe000802b04c2 0x6c200bc1e904ed 0x102010c249046e)) (q (w 0x8440fb801f0296 0x4c0108017016e 0x88c08c811b021a 0x98400d800302c2) (w 0x4015800f056a 0x6f4037801d0022 0x74c0e881e3026e 0x1e410b80dd054e))))) (q (q (q (q (w 0x1dc07780c500a2 0x6fc01d400381d2 0x3a400082a700ee 0x31400482608023) (w 0x240de82ec8013 0x7ec0f582c88013 0x9ec01680150092 0x98406280dd0012)) (q (w 0x95c0078001020e 0xa3a001c0030022 0x4015400983d2 0x41c00a81fc8023) (w 0xc16b8011001e 0x3e0f480188007 0x4600f8029055d 0x9fa005c00b001d))) (q (q (w 0x54005400f83d2 0x4e02280088017 0xbf200cc0150021 0x5416e8011008a) (w 0x36c00b800b0012 0x4617d803d0002 0x7a006c00d0589 0x14a008c01105e2)) (q (w 0x7617c81db00c6 0x62c010c2cf02a2 0xb3c00e402b8016 0x1c0128046803b) (w 0x3dc0138239020a 0x5c4087800502a2 0x1441748077038e 0x44015800d0042)))) (q (q (q (w 0x9ca002c00b032e 0x2c07782cf0316 0x1c00c400d800a 0x1dc0b8815d0472) (w 0xb0c1118153003a 0x34048802b03c6 0x400b8005032e 0xbd2002c00b01b6)) (q (w 0x98406d8017002a 0x8440ff8001000a 0x14130802d0172 0x1600080db002e) (w 0x2c00281910535 0x41c0ca829a800b 0xc0c0114007800a 0x36c0028107012a))) (q (q (w 0xc4007400b800e 0x36c0028107008a 0x6ca005c00b000e 0x2dc10682350552) (w 0x8ec0f0801b037a 0x37400f802902ca 0x8b402982b7018a 0x400580170012)) (q (w 0x36c00281070606 0xb3c0034001800e 0x1404d81068013 0x36c009400b800e) (w 0x54417c400d800e 0xc006800e8023 0x1c06d800b0022 0x5940f040038012)))))) (q (w 0x14c00180070392 0x1408380070606 0x25403580668007 0x1408380010006) (w 0x3de 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1674636 : (runProg 5 (evenMask 217) (s1674636,get4 s1674636 0) p1674636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u115 := (R u51 Z2594 51)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u158 := (R (R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u32 32) u62 62)
  have u198 := (R u158 Z3601 158)
  have u200 := (R u158 Z3602 158)
  have u199 := (R u200 Z3823 200)
  have u197 := (R u198 Z3854 198)
  have u134 := (R Z3376 u199 199)
  have u146 := (R Z3491 u197 197)
  have u8 := (R (R (R (R u6 (R (R Z268 u2 2) u5 5) 6) u14 14) u22 22) u134 134)
  have u38 := (R (R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22) u134 134)
  have u72 := (R u8 Z353 8)
  have u50 := (R u38 (R u34 Z1724 34) 38)
  have u102 := (R u38 Z1905 38)
  have u37 := (R u38 (R u34 (R u6 Z1912 6) 34) 38)
  have u40 := (R u38 (R u34 (R u6 Z1918 6) 34) 38)
  have u46 := (R u38 (R u34 (R u6 Z1923 6) 34) 38)
  have u54 := (R u38 (R u34 (R u6 Z1924 6) 34) 38)
  have u17 := (R (R (R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26) u50 50) u146 146)
  have u78 := (R u17 (R Z3941 u14 14) 17)
  have u15 := (R (R u17 Z3961 17) u79 79)
  have u97 := (R u17 Z3990 17)
  have u114 := (R u17 Z4002 17)
  have u16 := (R u48 (R u15 (R u8 Z786 8) 15) 48)
  have u81 := (R u17 Z830 17)
  have u19 := (R u18 (R u17 (R u1 Z833 1) 17) 18)
  have u21 := (R u18 (R u17 (R u1 Z836 1) 17) 18)
  have u25 := (R u18 (R u17 (R u1 Z838 1) 17) 18)
  have u49 := (R u18 (R u17 (R u1 Z840 1) 17) 18)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s1674636 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1153 u21 21) u31 31) u55 55),Z4063,(R (R (R Z1153 u21 21) u31 31) u55 55),(R (R (R Z1153 u21 21) u31 31) u55 55)⟩,(R u98 Z1826 98),(R (R (R (R (R Z2721 u37 37) u49 49) u54 54) u55 55) u61 61)⟩,⟨⟨(R u65 Z447 65),Z3758,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1262,Z2064,(R (R Z2884 u40 40) u55 55)⟩,⟨⟨(R Z590 u16 16),Z3875,(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2219 u111 111) u123 123),Z2995⟩,⟨⟨(R u82 Z1007 82),(R u17 Z3995 17),(R u82 Z1007 82),(R u82 Z1007 82)⟩,Z1447,(R (R (R Z2328 u77 77) u111 111) u125 125),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u119 Z1162 119),Z4114,(R u119 Z1162 119),(R u119 Z1162 119)⟩,(R u98 Z1837 98),(R Z2751 u125 125)⟩,⟨⟨(R u15 Z518 15),Z3764,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1274,Z2106,(R u119 Z2892 119)⟩,⟨⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z3883,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,(R u96 Z1421 96),(R u48 Z2229 48),(R u126 Z3004 126)⟩,⟨⟨Z1051,Z4024,Z1051,Z1051⟩,(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R u48 (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) 48),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨⟨Z139,Z3578,Z139,Z139⟩,⟨Z1182,Z4130,Z1182,Z1182⟩,(R (R Z1903 u97 97) u102 102),(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z548,Z3826,Z548,Z548⟩,(R u82 Z1316 82),(R u98 Z2151 98),(R (R (R (R Z2934 u25 25) u49 49) u59 59) u61 61)⟩,⟨⟨(R u82 Z910 82),Z3923,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u96 Z1427 96),Z2252,Z3112⟩,⟨⟨Z1063,Z4038,Z1063,Z1063⟩,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),Z3339⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3719,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u96 Z1217 96),Z4162,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u119 Z1987 119),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R Z561 u79 79),Z3840,(R Z561 u79 79),(R Z561 u79 79)⟩,(R (R (R (R Z1367 u19 19) u25 25) u31 31) u59 59),(R (R Z2193 u47 47) u59 59),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R (R Z966 u81 81) u115 115),Z3930,(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,(R u96 Z1437 96),(R Z2275 u112 112),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u82 Z1109 82),Z4047,(R u82 Z1109 82),(R u82 Z1109 82)⟩,Z1746,(R u51 Z2652 51),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1154 u19 19) u31 31) u55 55),Z4104,(R (R (R Z1154 u19 19) u31 31) u55 55),(R (R (R Z1154 u19 19) u31 31) u55 55)⟩,(R u98 Z1827 98),(R (R (R (R (R Z2724 u21 21) u37 37) u54 54) u55 55) u61 61)⟩,⟨⟨(R u65 Z452 65),Z3760,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1265,Z2076,(R u119 Z2886 119)⟩,⟨⟨Z598,Z3880,Z598,Z598⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2221 u111 111) u123 123),(R u126 Z2997 126)⟩,⟨⟨(R u82 Z1009 82),(R u17 Z4009 17),(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R (R (R Z1494 u77 77) u94 94) u95 95),(R u126 Z2361 126),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3543,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u119 Z1168 119),Z4120,(R u119 Z1168 119),(R u119 Z1168 119)⟩,(R u98 Z1839 98),(R u126 Z2788 126)⟩,⟨⟨(R u15 Z519 15),Z3787,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1280,(R Z2114 u97 97),Z2897⟩,⟨⟨(R u96 (R u78 Z815 78) 96),Z3884,(R u96 (R u78 Z815 78) 96),(R u96 (R u78 Z815 78) 96)⟩,Z1424,(R u48 Z2230 48),(R Z3015 u114 114)⟩,⟨⟨Z1053,Z4030,Z1053,Z1053⟩,(R (R (R Z1499 u77 77) u95 95) u125 125),(R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48),Z3333⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨(R u8 Z1192 8),Z4131,(R u8 Z1192 8),(R u8 Z1192 8)⟩,Z1958,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z558,Z3830,Z558,Z558⟩,(R u82 Z1323 82),(R u98 Z2154 98),(R (R (R Z2935 u25 25) u59 59) u61 61)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3924,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,Z1429,Z2257,Z3113⟩,⟨⟨Z1064,Z4039,Z1064,Z1064⟩,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R (R u51 (R (R Z2616 u19 19) u49 49) 51) u55 55) u59 59),Z3341⟩⟩,⟨⟨⟨(R u15 Z320 15),Z3722,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u96 Z1223 96),Z4163,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u119 Z1996 119),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R Z563 u79 79),Z3858,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1370,(R (R Z2195 u47 47) u59 59),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u82 Z997 82),Z3936,(R u82 Z997 82),(R u82 Z997 82)⟩,(R u96 Z1438 96),(R (R (R (R Z2297 u37 37) u46 46) u47 47) u61 61),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u82 Z1115 82),Z4048,(R u82 Z1115 82),(R u82 Z1115 82)⟩,Z1777,Z2690,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3538,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R (R Z1155 u19 19) u21 21) u31 31) u55 55),Z4110,(R (R (R (R Z1155 u19 19) u21 21) u31 31) u55 55),(R (R (R (R Z1155 u19 19) u21 21) u31 31) u55 55)⟩,(R u98 Z1828 98),(R u119 Z2730 119)⟩,⟨⟨(R Z509 u66 66),Z3762,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1268,Z2093,(R u119 Z2888 119)⟩,⟨⟨(R u15 (R u13 Z634 13) 15),Z3881,(R u15 (R u13 Z634 13) 15),(R u15 (R u13 Z634 13) 15)⟩,Z1394,(R (R Z2222 u111 111) u123 123),(R u126 Z2998 126)⟩,⟨⟨(R u82 Z1010 82),(R u17 Z4013 17),(R u82 Z1010 82),(R u82 Z1010 82)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u126 (R u78 Z2365 78) 126),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u119 Z1171 119),Z4122,(R u119 Z1171 119),(R u119 Z1171 119)⟩,Z1850,(R u126 Z2794 126)⟩,⟨⟨(R u15 Z531 15),Z3789,(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1282 u81 81),(R Z2115 u97 97),(R Z2911 u128 128)⟩,⟨⟨(R u82 Z906 82),Z3885,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u96 Z1425 96),Z2233,(R Z3094 u59 59)⟩,⟨⟨Z1057,Z4031,Z1057,Z1057⟩,(R u96 Z1649 96),(R u48 (R (R (R Z2461 u16 16) u40 40) u46 46) 48),Z3335⟩⟩,⟨⟨⟨(R u15 (R u8 Z308 8) 15),Z3680,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u96 Z1210 96),Z4158,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R (R (R Z1983 u40 40) u47 47) u55 55),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨(R Z559 u79 79),Z3835,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u82 Z1329 82),(R u98 Z2157 98),Z2948⟩,⟨⟨Z948,Z3928,Z948,Z948⟩,(R u96 Z1432 96),Z2265,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z1072 u81 81),Z4040,(R Z1072 u81 81),(R Z1072 u81 81)⟩,(R u98 Z1736 98),(R (R (R u51 (R (R Z2620 u19 19) u49 49) 51) u55 55) u59 59),Z3399⟩⟩,⟨⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3738,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u96 Z1226 96),Z4165,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R Z2006 u111 111),(R u119 (R Z2855 u115 115) 119)⟩,⟨⟨Z565,Z3860,Z565,Z565⟩,(R (R Z1389 u95 95) u123 123),Z2211,Z2965⟩,⟨⟨(R u82 Z998 82),Z3938,(R u82 Z998 82),(R u82 Z998 82)⟩,(R u96 Z1439 96),Z2307,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R (R Z1126 u70 70) u94 94),Z4054,(R (R Z1126 u70 70) u94 94),(R (R Z1126 u70 70) u94 94)⟩,Z1790,Z2693,Z3464⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3539,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1156,Z4112,Z1156,Z1156⟩,(R u98 Z1836 98),Z2733⟩,⟨⟨Z512,Z3763,Z512,Z512⟩,Z1273,Z2102,(R u119 Z2889 119)⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u94 94),Z3882,(R (R u78 (R (R Z718 u70 70) u77 77) 78) u94 94),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u94 94)⟩,Z1404,Z2223,(R u126 Z3003 126)⟩,⟨⟨(R u82 Z1011 82),Z4023,(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R u126 (R u78 Z2374 78) 126),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1176 u95 95),Z4129,(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R (R Z1900 u97 97) u102 102),(R (R Z2802 u102 102) u114 114)⟩,⟨⟨Z546,Z3803,Z546,Z546⟩,(R Z1286 u81 81),(R u98 Z2145 98),(R (R (R Z2933 u49 49) u59 59) u61 61)⟩,⟨⟨(R u82 Z907 82),Z3886,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u96 Z1426 96),(R u48 Z2242 48),(R Z3096 u59 59)⟩,⟨⟨Z1058,Z4032,Z1058,Z1058⟩,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115),Z3337⟩⟩,⟨⟨⟨(R u15 (R u8 Z309 8) 15),Z3684,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨(R u96 Z1213 96),Z4160,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R (R (R Z1984 u37 37) u47 47) u55 55),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨(R Z560 u79 79),Z3837,(R Z560 u79 79),(R Z560 u79 79)⟩,(R (R (R Z1364 u25 25) u31 31) u59 59),(R u98 Z2160 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z960,Z3929,Z960,Z960⟩,(R u96 Z1433 96),Z2269,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u82 Z1103 82),Z4046,(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z2647,Z3437⟩⟩,⟨⟨⟨(R u65 Z446 65),Z3739,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1231 u72 72),(R (R (R Z2059 u72 72) u102 102) u112 112),(R (R (R Z2883 u40 40) u54 54) u55 55)⟩,⟨⟨Z574,Z3861,Z574,Z574⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2217 u111 111) u123 123),(R u126 Z2992 126)⟩,⟨⟨(R u82 Z1000 82),(R u17 Z3985 17),(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z1444,(R (R (R Z2325 u77 77) u111 111) u125 125),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z1129,Z4061,Z1129,Z1129⟩,(R (R Z1795 u97 97) u115 115),(R (R Z2696 u114 114) u115 115),Z3465⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1674636 ok1674636)
