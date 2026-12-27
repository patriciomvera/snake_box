import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2048830 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 35737416622121) (lf 63227757764691) (lf 3244331)) (node (lf 114909770817679) (lf 16443220149) (lf 105180088500219139439820828) (lf 95667980976156)) (node (lf 121506840682645) (lf 68723839311931) (lf 59380809351242) (lf 128655343566906)) (node (lf 11879653543) (lf 5436416009) (lf 68727597867061) (lf 136355683172466))) (node (node (lf 9597689991) (lf 132504104607919) (lf 16443416787) (lf 3309929)) (node (lf 10403111059) (lf 101167352037526) (lf 133606435250403) (lf 704547)) (node (lf 12886220944) (lf 139101174472885) (lf 110016824868412175078228012) (lf 16107044931)) (node (lf 90068884478223274941366282) (lf 13758980235) (lf 9298262528114529304756) (lf 90068884478223274941366282))) (node (node (lf 2885804043) (lf 63225878454323) (lf 48934106603545) (lf 100065222246416)) (node (lf 3691175955) (lf 106115288719541) (lf 56631426072614) (lf 102266258800686)) (node (lf 1876141) (lf 106115557105825) (lf 62129722695761) (lf 15704342618)) (node (lf 3288702989) (lf 14027432077) (lf 136904768684216) (lf 3288702989))) (node (node (lf 95118293082253) (lf 8929043885775664726162) (lf 51133398212635) (lf 11677319192)) (node (lf 6107127819) (lf 32989308665882) (lf 108807751456828358694338600) (lf 12214517814)) (node (lf 127005875314855) (lf 1876173) (lf 64329148424243) (lf 16108003440)) (node (lf 26941189316623) (lf 62128917192781) (lf 3227907) (lf 26941189316623)))) (node (node (node (lf 1204363) (lf 62125695688721) (lf 63228026183699) (lf 3178821)) (node (lf 7674566190327676371080) (lf 31339772796967) (lf 138553297895628) (lf 10469720092)) (node (lf 8117414157133615939732) (lf 68723839311901) (lf 130307900334283) (lf 12885606464)) (node (lf 11879653513) (lf 15638012103) (lf 139104933028083) (lf 11879653513))) (node (node (lf 10134610055) (lf 132503030833297) (lf 16443482325) (lf 3285391)) (node (lf 14161240211) (lf 31339772813337) (lf 827491) (lf 786467)) (node (lf 811043) (lf 139100905971869) (lf 132507057873069) (lf 827478)) (node (lf 102815948431499) (lf 5436448843) (lf 66527500640313) (lf 102815948431499))) (node (node (lf 5033517067) (lf 92487031301390908245950482) (lf 48934106505241) (lf 9664413712)) (node (lf 10134634630) (lf 136901614297257) (lf 127558852821190) (lf 11677679662)) (node (lf 56628003282983) (lf 106115490054304) (lf 62129655578672) (lf 16912449626)) (node (lf 12684992683) (lf 8707854109071898132620) (lf 68727262249020) (lf 12684992683))) (node (node (lf 1140973575) (lf 4094107701) (lf 50033282596890) (lf 548888)) (node (lf 85232590957988797898440714) (lf 103916399648923) (lf 132506789404841) (lf 128655075131446)) (node (lf 127005338427527) (lf 56630687899719) (lf 63228495937586) (lf 16912449637)) (node (lf 25841342136334) (lf 62128917192721) (lf 3244315) (lf 25841342136334)))) (node (node (node (lf 1105927) (lf 62126769446929) (lf 7852433491) (lf 3162439)) (node (lf 7674638256168252833928) (lf 30790016876566) (lf 6510313560) (lf 136349911810076)) (node (lf 1812127759) (lf 106115557187741) (lf 129758144512202) (lf 126456722931776)) (node (lf 15637749897) (lf 15638143177) (lf 139104664576181) (lf 15637749897))) (node (node (lf 13355901063) (lf 132504104607889) (lf 48934106587159) (lf 3342709)) (node (lf 116560313360530) (lf 66524816023607) (lf 1876195) (lf 15704809578)) (node (lf 1859747) (lf 9298010295745849426076) (lf 139104396091597) (lf 16107044950)) (node (lf 129204361715851) (lf 7315529805) (lf 66527433523256) (lf 129204361715851))) (node (node (lf 11476787339) (lf 133602945179827) (lf 66526963769417) (lf 128652524994576)) (node (lf 396347555212083208) (lf 1116994424628740264) (lf 127008761233574) (lf 126455514972206)) (node (lf 56628540137479) (lf 614467) (lf 132507057856689) (lf 15704342624)) (node (lf 11879686285) (lf 1712327) (lf 139104664527037) (lf 11879686285))) (node (node (lf 9731956875) (lf 7852236853) (lf 68725987057755) (lf 827416)) (node (lf 102265051635858) (lf 103366643826842) (lf 136905372803241) (lf 105565599039546)) (node (lf 8486285992611741450374) (lf 13490512007) (lf 134156727894194) (lf 133056342933606)) (node (lf 96218744414351) (lf 16174948553) (lf 3260709) (lf 96218744414351)))) (node (node (node (lf 4764852231) (lf 106114751783081) (lf 7852499029) (lf 3244381)) (node (lf 3422773267) (lf 100617327796375) (lf 63229100089443) (lf 12215148598)) (node (lf 180238) (lf 103916399599773) (lf 1941613) (lf 138551351017536)) (node (lf 58827831894059) (lf 1663051) (lf 136905641074869) (lf 58827831894059))) (node (node (lf 92368641532038) (lf 8855301943827363070096) (lf 48384350666774) (lf 9663873040)) (node (lf 3691192343) (lf 66524816023605) (lf 1892455) (lf 16644333688)) (node (lf 1417385) (lf 4362567728) (lf 8855504637150434525356) (lf 786522)) (node (lf 8633913990596238000266) (lf 15906480331) (lf 136904835801273) (lf 8633913990596238000266))) (node (node (lf 13624500363) (lf 133603213631667) (lf 16644776148) (lf 138548129792016)) (node (lf 50031738724379) (lf 33539064487963) (lf 62129454243881) (lf 136351119769646)) (node (lf 100617059377319) (lf 1679561) (lf 132506990543024) (lf 16912449632)) (node (lf 8707709976289488486540) (lf 1663119) (lf 139104060407996) (lf 8707709976289488486540))) (node (node (lf 11745222795) (lf 16443154611) (lf 68725987057749) (lf 16107044888)) (node (lf 414364153013288972) (lf 1548349) (lf 8855486620552901755048) (lf 12483035194)) (node (lf 3825541159) (lf 5436416071) (lf 2007157) (lf 138554169589866)) (node (lf 96768768655502) (lf 132505178546321) (lf 3211559) (lf 96768768655502))))) (node (node (node (node (lf 1138823) (lf 62125695688745) (lf 63228026216531) (lf 3162419)) (node (lf 114910844559501) (lf 16443154581) (lf 105181121517887267174711324) (lf 102265050841116)) (node (lf 121508719763613) (lf 68723570860061) (lf 59380809351210) (lf 131953878499386)) (node (lf 12416524455) (lf 7047159881) (lf 112434528969722038816768052) (lf 138554706460786))) (node (node (lf 10134560903) (lf 132503030849681) (lf 14832836821) (lf 3342697)) (node (lf 12013723795) (lf 100617260679318) (lf 1053968771944571042) (lf 1335382)) (node (lf 319523) (lf 106115557073053) (lf 110016824881924623227781164) (lf 16912449603)) (node (lf 90068884532266470469812234) (lf 15772246155) (lf 9298276040562678857908) (lf 90068884532266470469812234))) (node (node (lf 5033287691) (lf 32439284424723) (lf 53332287348809) (lf 102264245534736)) (node (lf 5838659603) (lf 136901614297269) (lf 128108608643239) (lf 105564793733166)) (node (lf 1876149) (lf 106115288670369) (lf 62129722499121) (lf 16107044954)) (node (lf 7315267629) (lf 15906611405) (lf 2072701) (lf 7315267629))) (node (node (lf 918828891648401546) (lf 8929061900174174208146) (lf 50583642456138) (lf 12214255640)) (node (lf 6107389979) (lf 32989308600346) (lf 108807751488355205353373736) (lf 12214550582)) (node (lf 127004935774343) (lf 1876181) (lf 63779392733266) (lf 16241279077)) (node (lf 26391433527334) (lf 53331750395921) (lf 3293443) (lf 26391433527334)))) (node (node (node (lf 1335435) (lf 35737416605713) (lf 14228807826) (lf 3227973)) (node (lf 7674638247921714299016) (lf 30239992635415) (lf 121510263619740) (lf 10469769244)) (node (lf 8117414157133615939724) (lf 68723570745373) (lf 130307900334251) (lf 12885639232)) (node (lf 15637815465) (lf 14564335817) (lf 136905641320661) (lf 15637815465))) (node (node (lf 11208351879) (lf 106114751733905) (lf 14832803989) (lf 3228021)) (node (lf 14161436819) (lf 66524279136309) (lf 860261) (lf 1335392)) (node (lf 1368227) (lf 139100905906333) (lf 139104127639757) (lf 1876054)) (node (lf 129205167038635) (lf 6241755211) (lf 66528238960728) (lf 129205167038635))) (node (node (lf 11476770955) (lf 92487031319405306755432466) (lf 66526426882073) (lf 9664462864)) (node (lf 12215050386) (lf 136902151184565) (lf 127558852821158) (lf 11677728814)) (node (lf 56628540153895) (lf 106115489988768) (lf 62129655382064) (lf 827488)) (node (lf 11611234445) (lf 14027415751) (lf 68727262117948) (lf 11611234445))) (node (node (lf 3154255887) (lf 3825639445) (lf 1810525) (lf 704536)) (node (lf 102814874558611) (lf 103916399583387) (lf 136904835915977) (lf 131953610063926)) (node (lf 127005875298439) (lf 56630687883271) (lf 134706483716307) (lf 16913309820)) (node (lf 97318524510375) (lf 12396716465226405969936) (lf 3178789) (lf 97318524510375)))) (node (node (node (lf 1006706695) (lf 106114751783085) (lf 6241853525) (lf 3342663)) (node (lf 1812111379) (lf 30239925518358) (lf 6510313552) (lf 138548935098396)) (node (lf 1745010702) (lf 139101174472891) (lf 129758144512170) (lf 128655746220096)) (node (lf 8560118009301034123400) (lf 14564270217) (lf 134706483601589) (lf 8560118009301034123400))) (node (node (lf 13356032135) (lf 7084346957107568115856) (lf 47834326425623) (lf 3252619)) (node (lf 1237015) (lf 31339772715033) (lf 1908965) (lf 16107044899)) (node (lf 10773348927599370633250) (lf 1581121) (lf 139104396091565) (lf 16241279062)) (node (lf 129205167022219) (lf 5436448781) (lf 136905641238745) (lf 129205167022219))) (node (node (lf 13624270987) (lf 133603213615283) (lf 53332287234073) (lf 131951059927056)) (node (lf 1269787) (lf 1116998273120764072) (lf 1908841) (lf 128654538260526)) (node (lf 88858040197222780681601030) (lf 680003) (lf 132507057660081) (lf 16107044960)) (node (lf 15906250925) (lf 14027382927) (lf 139104597410012) (lf 15906250925))) (node (node (lf 96216999387271) (lf 12416622771) (lf 53332555816989) (lf 1875992)) (node (lf 102265051635850) (lf 103366643761306) (lf 132506789159081) (lf 12482797626)) (node (lf 8486322021408760414342) (lf 15503777927) (lf 134156727763122) (lf 136354877866086)) (node (lf 792729753094504590) (lf 14027399313) (lf 3309861) (lf 792729753094504590)))) (node (node (node (lf 2617434119) (lf 97318524493969) (lf 6241820693) (lf 3318163)) (node (lf 5570256915) (lf 828762948696850582) (lf 106993846205060452603936802) (lf 12482723875)) (node (lf 106113677893777) (lf 139100906021037) (lf 68727060930667) (lf 704579)) (node (lf 58827026554891) (lf 58829979607051) (lf 139104664330421) (lf 58827026554891))) (node (node (lf 109962438189190) (lf 1466419) (lf 47834259308566) (lf 85771570872336)) (node (lf 5838675991) (lf 35737953443865) (lf 56631493189671) (lf 16912449571)) (node (lf 1482921) (lf 4362534960) (lf 9298226494919463764140) (lf 827482)) (node (lf 1417261) (lf 13758980237) (lf 136905574121688) (lf 1417261))) (node (node (lf 7453250302387237781643) (lf 133602945163411) (lf 16644776136) (lf 10469212184)) (node (lf 3959644179) (lf 33539064422427) (lf 66527500755017) (lf 138550143057966)) (node (lf 96218610196615) (lf 1745097) (lf 132506722107568) (lf 15436914790)) (node (lf 1433647) (lf 1630351) (lf 1139544861982818492) (lf 1433647))) (node (node (lf 11745222791) (lf 12685090997) (lf 68725987057741) (lf 16241279000)) (node (lf 103914654638235) (lf 35738222026805) (lf 9150634525732254580904) (lf 12483076154)) (node (lf 3825606697) (lf 7047028807) (lf 68727597867123) (lf 133057014022256)) (node (lf 96218677297294) (lf 1080978823225868432) (lf 3309863) (lf 96218677297294))))) (node (node (node (node (lf 1204359) (lf 35737416622097) (lf 50033618214931) (lf 3309875)) (node (lf 114910844690577) (lf 9002857885867424759956) (lf 139103053717661) (lf 105563585773596)) (node (lf 121508719730829) (lf 68723839311925) (lf 59380809154602) (lf 136351925076026)) (node (lf 15637749927) (lf 14027399367) (lf 112434676543674628493180980) (lf 138555109113976))) (node (node (lf 11208302727) (lf 106114751766673) (lf 16443449557) (lf 3244397)) (node (lf 14161207443) (lf 1515577) (lf 1089997568963535010) (lf 737315)) (node (lf 352291) (lf 139101174472877) (lf 139104396091627) (lf 737366)) (node (lf 102816082665643) (lf 128656552321162) (lf 2039929) (lf 102816082665643))) (node (node (lf 2885902347) (lf 63225878470707) (lf 66526963769431) (lf 105562780467216)) (node (lf 5838659591) (lf 106115288719529) (lf 128108608413863) (lf 11677491246)) (node (lf 1026919682631073954) (lf 869298094524989600) (lf 62129454063665) (lf 16241279066)) (node (lf 7315365933) (lf 14832738445) (lf 68727329366109) (lf 7315365933))) (node (node (lf 918828892453707914) (lf 1482805) (lf 50583642456090) (lf 12482723864)) (node (lf 50031738707987) (lf 32438948806682) (lf 136905372803303) (lf 12214599734)) (node (lf 100617059360903) (lf 125358554317000) (lf 63779392733234) (lf 16242221170)) (node (lf 26391433527310) (lf 62127843418129) (lf 3326211) (lf 26391433527310)))) (node (node (node (lf 1335443) (lf 62126769446957) (lf 1744981) (lf 3293509)) (node (lf 7674638256168252850316) (lf 30790016974886) (lf 53332555800657) (lf 15369207836)) (node (lf 8117414155484147122316) (lf 106115557187765) (lf 130307900137643) (lf 12885688384)) (node (lf 12416524425) (lf 15638077641) (lf 136905641320629) (lf 12416524425))) (node (node (lf 13355835527) (lf 132504104607913) (lf 16443416725) (lf 3277173)) (node (lf 7748434236364146507923) (lf 35737953558569) (lf 893029) (lf 1876131)) (node (lf 1400995) (lf 7084401006900703232156) (lf 139104127639725) (lf 15435874390)) (node (lf 102816082649227) (lf 7315497035) (lf 66528238960696) (lf 102816082649227))) (node (node (lf 13624254603) (lf 102816619602099) (lf 66526963769429) (lf 15369109520)) (node (lf 12215050374) (lf 136902151184553) (lf 1044962122311188646) (lf 11677769774)) (node (lf 56628540203047) (lf 106115221553312) (lf 62129386946608) (lf 1876064)) (node (lf 15906218155) (lf 1712331) (lf 68726725247036) (lf 15906218155))) (node (node (lf 3154239499) (lf 7852204085) (lf 53332555817045) (lf 737304)) (node (lf 102814874558603) (lf 102816351084699) (lf 136904835915945) (lf 136351656640566)) (node (lf 6715398561535624495238) (lf 12027736542807803314182) (lf 134706483716275) (lf 128658296356966)) (node (lf 97318524510351) (lf 16174948557) (lf 3195173) (lf 97318524510351)))) (node (node (node (lf 1543626759) (lf 97318524526737) (lf 7852466261) (lf 3162443)) (node (lf 1812127763) (lf 101717107957927) (lf 6510280784) (lf 11677319203)) (node (lf 213014) (lf 103916399665309) (lf 129758144315562) (lf 131954281152576)) (node (lf 1400875) (lf 15638012041) (lf 139104933028053) (lf 1400875))) (node (node (lf 7305658333200028598407) (lf 8855301943827497320616) (lf 48384350765126) (lf 3187075)) (node (lf 1677910035) (lf 66524279136281) (lf 1941733) (lf 16107462768)) (node (lf 1417379) (lf 35738222010417) (lf 132507057627309) (lf 16643981398)) (node (lf 6862972516324592599178) (lf 7315628109) (lf 136905641238713) (lf 6862972516324592599178))) (node (node (lf 11476885643) (lf 133602810945683) (lf 66526963769369) (lf 133050571571216)) (node (lf 3959660571) (lf 1531963) (lf 66528037642343) (lf 131953073193006)) (node (lf 88859811084653856798556166) (lf 811075) (lf 132506990739664) (lf 16241279072)) (node (lf 15906349229) (lf 1712271) (lf 139104597409980) (lf 15906349229))) (node (node (lf 9731956871) (lf 12685058227) (lf 68725718605901) (lf 15435874328)) (node (lf 102264984453258) (lf 846779546229620890) (lf 136904835670185) (lf 12482953274)) (node (lf 8486322024707295297670) (lf 126457260597382) (lf 1099011914909499570) (lf 138553901154406)) (node (lf 96768768688294) (lf 16174948497) (lf 3326245) (lf 96768768688294)))) (node (node (node (lf 4764917767) (lf 132503030849705) (lf 14564368595) (lf 3162467)) (node (lf 10134659219) (lf 101167352135846) (lf 106994141352965631956762658) (lf 12483584058)) (node (lf 10805805200) (lf 139100906021021) (lf 68727060930637) (lf 737347)) (node (lf 58827831861259) (lf 12175328511995280900106) (lf 9298276040563618513076) (lf 58827831861259))) (node (node (lf 1138699) (lf 32439284441139) (lf 1777753) (lf 10939924496)) (node (lf 47830433718279) (lf 66524816023593) (lf 57181517660230) (lf 16912769148)) (node (lf 1876137) (lf 106115557171377) (lf 9298240007367613317292) (lf 1876058)) (node (lf 4094009387) (lf 14832771277) (lf 136905574121656) (lf 4094009387))) (node (node (lf 86321394720907) (lf 133603213598867) (lf 51133398278219) (lf 286744)) (node (lf 6107127827) (lf 32439015923739) (lf 66527500754985) (lf 102266795671606)) (node (lf 127005338443943) (lf 1876169) (lf 1085497268139327664) (lf 15705350250)) (node (lf 26941189349415) (lf 114362766901390) (lf 3162371) (lf 26941189349415))) (node (node (lf 1187857) (lf 12416622741) (lf 68725987057693) (lf 16643981336)) (node (lf 121506840682651) (lf 35738222026797) (lf 9150666052578913616040) (lf 15369453626)) (node (lf 3288670217) (lf 5973352521) (lf 66528306159701) (lf 136355548954736)) (node (lf 1450033) (lf 1728595) (lf 3326247) (lf 1450033))))) (node (node (node (node (lf 1335431) (lf 62126769446959) (lf 63227757748243) (lf 3350935)) (node (lf 6493974569610265067656) (lf 1499191) (lf 139103053652125) (lf 10469687324)) (node (lf 6936696433977169445004) (lf 68723839311917) (lf 58830449360938) (lf 138550948364346)) (node (lf 12416589993) (lf 14564270279) (lf 112434676557187076642734132) (lf 12416589993))) (node (node (lf 13355786375) (lf 132504104607917) (lf 14564368533) (lf 3342701)) (node (lf 12013756563) (lf 35737953558581) (lf 1089999767986790562) (lf 1335386)) (node (lf 417827) (lf 139101174472861) (lf 132507057873101) (lf 786518)) (node (lf 129204361732267) (lf 1679437) (lf 66528306077785) (lf 129204361732267))) (node (node (lf 5033385995) (lf 63225878437907) (lf 53332287348761) (lf 9664380944)) (node (lf 5838921751) (lf 136902151184567) (lf 127008828350631) (lf 11677646894)) (node (lf 1368103) (lf 106115490054320) (lf 62129655578704) (lf 16643981402)) (node (lf 11879686315) (lf 15906480269) (lf 68727262249052) (lf 11879686315))) (node (node (lf 1171471) (lf 3825639475) (lf 50583642390554) (lf 12885426200)) (node (lf 50031738707979) (lf 103916399648939) (lf 132506789404873) (lf 15369420854)) (node (lf 127005875364007) (lf 1630279) (lf 63779392602162) (lf 16644874360)) (node (lf 26391433494542) (lf 62128917192777) (lf 3350935) (lf 26391433494542)))) (node (node (node (lf 89070240874630) (lf 62126769446953) (lf 6241820755) (lf 3342661)) (node (lf 7674638256168252850312) (lf 30790016974870) (lf 53332488683600) (lf 131951865233436)) (node (lf 8117414157133615890572) (lf 106115557187757) (lf 129207851638955) (lf 15369502784)) (node (lf 15637881001) (lf 14027399305) (lf 139104664576213) (lf 15637881001))) (node (node (lf 11208417415) (lf 132503030800529) (lf 48934106587207) (lf 3309941)) (node (lf 116558702747794) (lf 35737953558553) (lf 958565) (lf 15436374118)) (node (lf 1466531) (lf 9298023808194401697964) (lf 130307900154029) (lf 15704342614)) (node (lf 129205167055019) (lf 6241787981) (lf 66528238829624) (lf 129205167055019))) (node (node (lf 10403045515) (lf 100617462112403) (lf 53332287332377) (lf 126453501706256)) (node (lf 396347555212083220) (lf 864792845495992488) (lf 127558852591782) (lf 15369355310)) (node (lf 56628003266567) (lf 581699) (lf 132507057856721) (lf 15435874400)) (node (lf 12685025453) (lf 14027415695) (lf 139104664527069) (lf 12685025453))) (node (node (lf 3154239495) (lf 4094074901) (lf 53332555817037) (lf 786456)) (node (lf 85772310036618) (lf 103366643826858) (lf 136905372803273) (lf 138550679928886)) (node (lf 8486322024707362447522) (lf 15503794375) (lf 134156727894226) (lf 131956831289446)) (node (lf 97318524477583) (lf 14027432081) (lf 3227941) (lf 97318524477583)))) (node (node (node (lf 2617368583) (lf 132503030849709) (lf 5973385237) (lf 3244369)) (node (lf 3422740499) (lf 101717107957911) (lf 1859683) (lf 11678277678)) (node (lf 213006) (lf 139100906021045) (lf 129207784521898) (lf 136352327729216)) (node (lf 58827026571307) (lf 8560262142083443769480) (lf 139104933028021) (lf 58827026571307))) (node (node (lf 110512261177481) (lf 8855234388183685070992) (lf 48384350765078) (lf 3219847)) (node (lf 1677910023) (lf 35737953542169) (lf 2007269) (lf 16241680498)) (node (lf 1482915) (lf 4362567736) (lf 139104127393965) (lf 16912449622)) (node (lf 8633859947400709554314) (lf 14832738507) (lf 136905641107641) (lf 8633859947400709554314))) (node (node (lf 13624369291) (lf 102816619585683) (lf 14564360392) (lf 136349106503696)) (node (lf 6107144219) (lf 33539064487979) (lf 62129454243913) (lf 133052584837166)) (node (lf 88859811120682653817520134) (lf 11953940565911115726914) (lf 132506990739632) (lf 16643981408)) (node (lf 15906218125) (lf 1663175) (lf 139104597278908) (lf 15906218125))) (node (node (lf 11745239183) (lf 12148170901) (lf 68725718605853) (lf 15704342552)) (node (lf 414364153013288980) (lf 102816283967642) (lf 9150666052579048063144) (lf 12482986042)) (node (lf 1384489) (lf 1646665) (lf 133605831098546) (lf 131957099724906)) (node (lf 96768768688270) (lf 132505178579089) (lf 3162407) (lf 96768768688270)))) (node (node (node (lf 4765048839) (lf 106114751783057) (lf 14832804051) (lf 3342691)) (node (lf 10403094675) (lf 101167352135830) (lf 106994141370980030466244642) (lf 12886237248)) (node (lf 12886220956) (lf 106115557138589) (lf 68727060930605) (lf 786499)) (node (lf 90067113590792198824411146) (lf 15772262603) (lf 9150688575524852891828) (lf 90067113590792198824411146))) (node (node (lf 1812062219) (lf 63225610018867) (lf 53332287348821) (lf 95667175669776)) (node (lf 47832447000599) (lf 66524816023577) (lf 57181517660198) (lf 100067235512366)) (node (lf 1482925) (lf 106115557171361) (lf 1974385) (lf 15435874394)) (node (lf 4094042157) (lf 15906513101) (lf 136905573990584) (lf 4094042157))) (node (node (lf 95117487743115) (lf 6863008549520194945170) (lf 51133398278171) (lf 1335320)) (node (lf 3959644171) (lf 32989308665898) (lf 66528037642281) (lf 105565330604086)) (node (lf 100616656707719) (lf 1745101) (lf 1990771) (lf 16107044965)) (node (lf 26941189349391) (lf 1712209) (lf 3187075) (lf 26941189349391))) (node (node (lf 97317584773263) (lf 16443187381) (lf 68725718556701) (lf 16912449560)) (node (lf 103914386186381) (lf 35738222026781) (lf 1925227) (lf 126456320278586)) (node (lf 7046832169) (lf 7047094345) (lf 66528306159669) (lf 138554572243056)) (node (lf 35737416622125) (lf 50033618231379) (lf 3162411) (lf 35737416622125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e1e32582090d95 0x1b0a3c4c4ad0a41 0x19123c5c2090422 0x1e2e3c5863f040e) (w 0x1e360918129097d 0x1d5a3c7c38b06c9 0x19e23c8c74f09aa 0x1e4e3be875308aa)) (q (w 0xbc23cac0e30229 0x1284264479781a6 0x1e6e26a85aa8f33 0x1e763b783e90c9d) (w 0x1e7e1518183053d 0x19aa3d0c25b001d 0x61427e47a388aa 0xfbc1f983648f4b))) (q (q (w 0xfce319862487df 0x1e9e09985210bde 0xd5c29083f30c15 0x14860d781fa87e7) (w 0x19ba3d4c14d03c5 0x96417747ab8896 0x1ebe103833a8f5b 0x45a3d8c3e90929)) (q (w 0x6640f247b381c6 0x16a62d4854c8f6b 0x3a3dbc33b092a 0x180a3dcc12f04ba) (w 0x4cc12485eb0c6a 0xe2426284fa8493 0x1eee13f85a28c07 0x80e10184df0a91)))) (q (q (q (w 0x1ef60fb80530a29 0x4623dfc2f90f2d 0x9cc12f47c18172 0x7240e685d48f87) (w 0x1f1e29285548f8b 0xd5c30c86330c15 0x59c26544818902 0x1f2e2c485728f93)) (q (w 0xbc23e6c5250a21 0x1a8c00747cf863a 0x1f4e116834c8fa3 0x3a353c6a7001d) (w 0x1a7c00747d58d7a 0x1aae355800e8d3f 0x183a34ec69d001d 0x1f5e2fa83570bce))) (q (q (w 0x3c6079800901e1 0x3ce1b286ad001d 0x174a356c23b05c1 0x3a3ecc4b5096e) (w 0x84c1a546998d32 0x1cd23eec3250fb7 0x1f7e38486e10562 0x1b9437084450dd9)) (q (w 0x1f8e0c281448fc3 0x1b1c18682190289 0x73c37a872b0d46 0x1f9e10981448fcb) (w 0x1a8e39586a30289 0x17523f4c60906ad 0x5123f5c4b5096e 0x17d235ec76b0d7a))))) (q (q (q (q (w 0x183c2f3c1330bce 0x7ea135c35704d6 0x16242df45f5809e 0x1f9e10c87e68fdb) (w 0xc3c1a381c705dd 0x12dc2c687e28fdf 0x1f8e09585bf0b82 0xbc23f8c4b70ae1)) (q (w 0x15417747f38626 0x14523fbc2f10feb 0x8841a347f9835e 0x1ff62c485708ff7) (w 0x16ea3ffc4a10a25 0x139439648018b12 0x4bc14e48038e62 0x9d414e48058256))) (q (q (w 0x1f9e40281670fce 0x7ea402c167099d 0x100c39f480782ce 0xbfc34948098ee2) (w 0xc2419c480b8602 0x6b42fa82f2901b 0x203e34b800e8beb 0x1ce2408c4990ea1)) (q (w 0x7da409c68b01ae 0x5c240ac079035a 0xe3427d41718256 0x7e240bc5590aae) (w 0xbba40cc1590432 0x16f240dc30d049a 0x156a40ec4b3096e 0x1b6240fc38b0722)))) (q (q (q (w 0x1ce2410c6c7088a 0x208e345875908ee 0x20960e481d50a29 0x209e25a83bf0a79) (w 0x20a61ad835f07f5 0x20ae09c813f05a1 0x205a416c2050675 0x61c119482f831e)) (q (w 0x1b8c0a6873e9063 0x14ee25a853a9067 0x20d6139827b05e1 0x17ac41bc6350bb9) (w 0x66c41cc1330002 0x134c2d64197832e 0x20ee22a85ae8337 0x19aa41ec2f90b91))) (q (q (w 0x8ec14d483f855e 0x177c2ee80008537 0x177e2bd85668bbb 0xcda420c1c70371) (w 0xac433e4843907e 0x4ac0b74845855e 0x211e198834682df 0x212635f82b10d85)) (q (w 0x172a425c3f106c9 0x12c4252484d8af6 0xbdc37c44a58262 0x145a427c23b048a) (w 0x145a428c05500ae 0xcea029c05100a6 0x13542d848538562 0x215e292851290ab)))))) (q (q (q (q (q (w 0x1be242cc5790ba5 0xbe42eb485b848a 0xfa42a6485d8af2 0x218629285d290bf) (w 0x192a431c2b50cd5 0x15e42eb486580d6 0x73c0fb486788d6 0x6040fb48698392)) (q (w 0x21b612282e090d7 0x1762437c2c5068d 0x139c2aa48718a32 0x21d621485d890e7) (w 0x185243bc5790b5d 0x2fc33746158c6a 0x21ee18985d690f3 0x194a43ec5950bad))) (q (q (w 0x81c43fc6d5040a 0x1e2c43f488183b6 0x220e28d85cc90ff 0x152a38bc2b50e2d) (w 0x62c27d48858a36 0xb4a443c5550ab2 0x9fc2d048898272 0x16ba445c5bb0b82)) (q (w 0x63c27c488d8896 0x132a447c5bb0b7e 0x197c007489182da 0xd3413d834a8cbf) (w 0x441b86089127 0x90c41c460986ae 0x61c168423d847a 0xbda121c34b0692)))) (q (q (q (w 0xc3c179483784b2 0x1f5e3eb8132912b 0x174a44bc4250ba5 0x53439648998b12) (w 0x128e25884a29137 0xde09e803706c9 0x15ba44ec2590545 0x111c248489f8852)) (q (w 0x16ec0c785be9143 0x22962eb86da9147 0xf161de83c50115 0x15da453c0bb0229) (w 0x15ec2d748a984b2 0x22b623884629157 0x174c13d81d50289 0xcda457c5bf1146))) (q (q (w 0xb742b448b18612 0x15e42d542dd8a0e 0x22ce264856f09a6 0x140245ac22d0aad) (w 0x13942ad48b78a36 0x22ee07184669173 0x101620283ff0c11 0x7f445ec4d30ab5)) (q (w 0x22fe15f833b0b62 0x230613c828105dd 0x16c2461c0d50229 0xea462c4d508aa) (w 0x86048808d0042 0x7ea463c47108cd 0x2ec337486b90d6 0x232e12c85709193))))) (q (q (q (q (w 0x233626b83e70a8d 0x162c0a2852909f9 0xe8c28b48cf8b26 0x164c12f48d18942) (w 0x23442b785770366 0x234600486970942 0xbca469c2f10d81 0x149436d48d585f2)) (q (w 0x9cc294814491af 0x23662df88a3111e 0x1b1a46bc8d70da9 0xf7c24a48db8872) (w 0x1b2c03883dd11bb 0x1ec423888d691bf 0x10f446f863f0922 0x1a5c2c5857311b2))) (q (q (w 0x235e36586c90d9e 0xf741fa88c50da9 0x10da462c6cb00e2 0x125406383e3080a) (w 0xda41b588c50c7e 0x1a5436282b511b6 0x1b2c364803d0d9a 0x208433086c7018e)) (q (w 0x1b2c36888d70db2 0xf646886bf06ea 0x12421f1c43d0929 0x6cc41b48c588e6) (w 0x235e27484ca91a3 0x38c46dc8a70cc1 0x234436086c70d92 0x237e235849091a3)))) (q (q (q (w 0xf2470c18102e1 0x34c46d403d91a2 0x1a0201ec03d0d8e 0x172423b82f9021a) (w 0x10b421486db0b8e 0x1b242b785790b1e 0xf402680570a12 0x19c08c403d8a32)) (q (w 0xbda468c3dd085b 0x236e3dc85770a16 0x1b1c36480c70f29 0x236e46d86c111c7) (w 0x1b2c472c4710b8d 0x23a628c88e78d92 0x1b6a475c47d0921 0x15cc2bc858f11d2))) (q (q (w 0xf400788db014e 0x239c36d48db8d2e 0x15cc473c5790b1e 0x146446d86bf04b6) (w 0xf634b803d001e 0x236e28488e70add 0x1a02473c7950d81 0x11cc36d88e9863a)) (q (w 0x11c445288ed88e2 0x2ec4738491114b 0x108c36586610d92 0x15cc36388d9087a) (w 0x236636786970b16 0xa74477c2a5066d 0x514188815f0d86 0x164c17c882501de))))))) (q (q (q (q (q (q (w 0x142c2b982ef05ee 0x1b3c34b88a904b2 0x1b6a478c0050006 0x23ce2bc858f11ca) (w 0x198247ac4710921 0x1b2447888e70176 0x229623588a491cf 0x238c36088f30922)) (q (w 0x1b2c41088e70d7e 0x238e28c86c70d92 0x238a307c60f06ad 0x146446d803d11b2) (w 0x14f40b188d691b3 0xcc2654163828a 0x58c09c88cf0992 0x12842b785930b1e))) (q (q (w 0x1a5c01e88d906be 0x1f0c2df403d8d9e 0x233e2a785ba8b27 0x10e246bc4470cc1) (w 0x6cc3dc48d9818e 0x97c00481b491b7 0x2fc15a828e91c7 0x8b41a348e78cc2)) (q (w 0x134c21e85c091e3 0xcc01882a091e7 0x23e616485c091ef 0x15bc47dc5790b8d) (w 0x10f424848fd8db6 0x2406367888f11ff 0x1b1c48088e70db1 0x11c447e856d0d7e)))) (q (q (q (w 0xf72473c23b0db6 0xc028837586ea 0x3143ca48fd836a 0x119c2328049080a) (w 0x1b1c07188cd05ca 0x11c436686950d8a 0x8ec47382590d82 0x1b4436a83a70a32)) (q (w 0xd9429586db0a4e 0x15ca1d3c6cf007a 0x146423883a711f6 0xf41b2852b0db6) (w 0x236c0da43a78d9e 0xbc0b848e780a2 0x1b2a481c29d053e 0x115c44743a7874e))) (q (q (w 0xe9e1d386c8920b 0xcc0b088db11c5 0x168c27684c90996 0x15dc28b8279028a) (w 0x14bc1d384a10ade 0xf41b283b90a56 0x123a01ec6cf0d2e 0x31c08a43a7887a)) (q (w 0x20842bc888e8a5f 0x11c424885c7087a 0x1b6c28c86cf0d92 0x186c31748e38a56) (w 0x9b41ab85850c1a 0x151c2d585b107c2 0x208447a84d5119a 0x1084364888f0db2))))) (q (q (q (q (w 0x238c1b2840d083a 0x157c36786cd0d8a 0x1b54368803d0a32 0x241e26a84bc91c7) (w 0x1b2a484c1870541 0x228433048e391c6 0x1b6c238890b8d8e 0x238e47186c90a4a)) (q (w 0x1b2a486c8210921 0x29414f48e391c6 0x132c0c185c0921f 0x584265491189da) (w 0x9442b8491389da 0x22bc2eb49158b1a 0x16241b2841d083e 0x182c1ab48af8a56))) (q (q (w 0x14642bc88e48c17 0x1b3c01e88af0db6 0xe6423148e58d2e 0xd7c29e81cd0a2e) (w 0x23942b880ab0816 0x11c447184a107fa 0x1b3c01e88af0db6 0x118e36486cb0d2e)) (q (w 0x1342457c37309a1 0x10d23d2c4c90f4a 0xf41fe86c71042 0x128423187a506ce) (w 0xbc2231c6cf11c6 0x118c36548e58502 0x245e27285ba88c7 0x245c36584711219)))) (q (q (q (w 0xd9420e84210d92 0x118c29285270db6 0xf6471803d0d9e 0x13e2231c4710925) (w 0x15e42e548e3830a 0x16341288572921b 0x150447d888e9233 0x23ee46c84bd087a)) (q (w 0xf7c47d836711a1 0x1b5436780c708c6 0x2412468c4710da2 0x15062a085c70af2) (w 0xa8c47dc0b30231 0x1d4038800f04b6 0xd9c0a383dd00ce 0x18fc2a084bd097e))) (q (q (w 0x1a5c23183df07d2 0x1afc23886d10daa 0x1b3c36386cb11a2 0xd941cf8511092e) (w 0x1506364803d0d9e 0x209428a82e711f9 0x17542b983b7077a 0x150436d85891132)) (q (w 0x1b3c1b2803d0d2e 0xd5e30683568a83 0x12f42bc84970add 0x1afa306c4d50f36) (w 0x11ac42c48d18542 0xfca42cc48f0f36 0x1d447341c38386 0xf7431f85730f8a)))))) (q (q (q (q (q (w 0x1e6c1ef83e90af2 0x1a5c306836710b2 0x23d436d839f0a2a 0x1b6436a86d11042) (w 0x1b3c1b285410d96 0x5121f9c6c9007a 0x9d4412855509e2 0x15cc2ea83b7077a)) (q (w 0x164a2a0c5891132 0x9542488593887a 0x163448c857304a6 0x156427881c7028a) (w 0xe7c1f685150aaa 0xfcc2a086db08e2 0x1a5c367803d06ca 0x23a436045418d96))) (q (q (w 0x221a306c0e301ae 0xd9401e854107da 0xfce36483f30d9e 0x1506238858b1201) (w 0x246412982550b25 0x13c40e381450922 0x118c1ef85550ab2 0x11c42b986cf0d2e)) (q (w 0x16ec1ef83a684ab 0x10bc25e84d30aaa 0xe6423888ad0922 0xf42a082550a2a) (w 0xfcc2c5856f092e 0x95636586d10d8e 0x1b041cc80d908cd 0x1a040a2831b104a)))) (q (q (q (w 0x108c24282751146 0x1b6c44c85d508d6 0xf4367869704aa 0x9561f9858b0ae6) (w 0x1b221d3c0c7051d 0x1e6c36a425584aa 0x174c36d442f8da2 0x174a2a0c46b08e2)) (q (w 0x208447a86db11be 0xf412a86c90d96 0x209611381448b27 0x10bc44383df091d) (w 0x1b2c41086c908e2 0x164c2bc858f0db6 0xfcc12a86d90d9e 0x11ac2494255807a))) (q (q (w 0x164e18882f087e7 0x224242cc4d30aad 0x6d412d813909fa 0x1e941b987b9001e) (w 0x22461cf83648f4b 0x16436786970f49 0xdcc3d088488f4b 0x1a5c41088b30b5e)) (q (w 0x1b642b785790aee 0x1e8427488248f43 0xf5c1e684c90ab2 0x1b3c34b858b0f4a) (w 0x15dc13c87ff00b2 0xf425085110ade 0x1b3c44886cb04aa 0x95401e84a10a22))))) (q (q (q (q (w 0x9562728554807b 0xa72217c42f0db1 0x16fa34bc29f005e 0x4c425147a1858e) (w 0x98e09782628947 0x5d20b6c12b02d9 0x12dc2cf41758256 0x168625b85a08b3f)) (q (w 0x982253c131094d 0x4b40da4261825e 0x6e609681b8836b 0x5ca0dbc12d036d) (w 0x12cc30141738256 0x167625b859c8c07 0x1eea12fc12f04bd 0x12dc2d147a5896e))) (q (q (w 0x14e625a85388b47 0x13e227bc4b309ed 0x12cc27e44f98966 0x14f625a853c89fb) (w 0x1f0a27dc4b309f5 0xccc43f47bb825e 0x209609688408f87 0x16120d0c1250341)) (q (w 0xd441ce4585895e 0x68e09281a286a3 0x138a1cec4ab09c1 0x12bc2c344e18956) (w 0x160e257858289c7 0x54a125c1270495 0x12b429141538246 0x67e092819e8a47)))) (q (q (q (w 0x5520abc12302ad 0xd3c1b641558246 0x1276094849c86db 0x127a24dc1290935) (w 0x218c39a41298252 0x9260938248893f 0x65a2c3c33d0fcd 0xd4c2024197824a)) (q (w 0x58e0038162880b 0x22f1c5e30001 0x178400045e58bca 0x17862f581328003) (w 0x4ca2f5c5ed0265 0x17c409945ed8bde 0x4ce2f981328bdf 0x18422f8c6350c39))) (q (q (w 0x18d42fb45f38c6a 0x17fe31a85fe8bef 0x18aa2f5c6370bd5 0x18cc00046118c66) (w 0x17b631985ec8003 0x17ba305c6330c15 0x186c2f145ef8c52 0xd5e30d83568bc7)) (q (w 0x17922fec6070bf9 0x4ac00745e58c0e 0x4de09b800e8257 0x3a098c131001d) (w 0x4bc007412d825a 0x4d609a800e825f 0x3a303c6af001d 0x1ad4007461b8d6e)))))))) (q (q (q (q (q (q (q (w 0x18a635c800e8c3b 0x3a315c6b1001d 0x1c0a2400f8c7a 0x2e0058144800f) (w 0x1272006c00d0289 0xd5424d414586aa 0x4a61aa81288937 0x126a0a2c4a90289)) (q (w 0x12a409443558952 0x126e25884a68253 0x58a24ec1850c05 0x9dc0584163896a) (w 0x180e0558570894f 0x18ce0058007025d 0x180e2b786030815 0xcda31ac0e3114d))) (q (q (w 0x13743eb463785fe 0x1540db44db89b6 0x18162f186048c7b 0x227a357c0d70a5d) (w 0x10842bb46b1883e 0x75429c44218ae2 0x30c2f246b58bae 0x179a35bc119018a)) (q (w 0xc8c1a546b9860e 0x21060fe83388fcf 0x156443fc1fd0675 0x34003880e913f) (w 0xff42b948b38016 0x23a618985d891cf 0x1b3c16582cd1165 0x240605f843691fb)))) (q (q (q (w 0xcda482c02b0255 0x14743eb491b85f2 0x73c11b451f8a3e 0xd2248ec34d0692) (w 0xc3c1a5491f85f2 0x2ec08c4921844e 0x1794309836c9247 0x1ad635a85d28c27)) (q (w 0x14a42ab49258b2a 0xa942bc85be924f 0xc0419c49298b96 0x24b614085d89257) (w 0xbc2497c2810b3d 0x1762498c0d30476 0x155a497c5d3125e 0x1b3c45948419082))) (q (q (w 0x22cc27488409167 0xbe4193832b0d86 0x14c42a085d90b22 0x1506239868108d6) (w 0x210623588ed0bb1 0x23b6242848706c9 0x179c31349338bb2 0x225e2118896926b)) (q (w 0x171a16ec2dd08d1 0x9e417849378a36 0xe241c285549273 0x15641c685569277) (w 0x24fe2508510927b 0x13224a0c5910ae1 0x46c1a5494386ce 0x182c30c8482928b))))) (q (q (q (q (w 0x15341da81c28907 0x24da0e1c4d50a8e 0xe2426546198af6 0xc4c179494789a2) (w 0xe2c1c887c69293 0x253607682f29297 0x24ba4a7c1ab05e5 0x96414e492f8a62)) (q (w 0x16bc42e833692a3 0x254e2f3863090bb 0x6824aac17f0739 0xd1a0d0c5ed0c02) (w 0xcc0b645ed858e 0x16fa0b6c4cb0992 0x255e1528601887a 0xd924acc3370922))) (q (q (w 0x13ac264495b89de 0x257e29786be92bb 0x1e3a4b0c2790b79 0x16fa3c7c423077a) (w 0xc0419b49638b42 0x165c16185bc92cb 0x25a6207860e92cf 0x25ae296831b0bb1)) (q (w 0x25b62cb83170bad 0xbbc17980a704c1 0xd6c1c6888a92df 0x17842ff819e92e3) (w 0x25ce16185be833f 0x25d618a824d05e1 0x17624bbc0d30229 0x23e24bcc52d0656)))) (q (q (q (w 0x61c2e0497b89da 0x25f629284f10aae 0x16824bfc1c70465 0x22ca4c0c4f90276) (w 0x17924c1c3290656 0x1b0416e819d0812 0x11bc23688410c1e 0x141c34a86c50d9a)) (q (w 0x23d216ec5010a32 0x25e43404501887a 0x25ca4c2c46b08e6 0x6ac17749738b1a) (w 0x260c340498784b2 0x262623584730bae 0x4524c5c1d50bad 0xd7c22b498d8172))) (q (q (w 0x964178498f86b2 0x163412985729323 0x265629985d49327 0x240a4cbc30f068d) (w 0x62c27c499984b2 0x149e29383649337 0x267603a8071101d 0x267e29482290ab1)) (q (w 0xd92480c4471201 0x9e44724925924a 0x10d400e836c91cb 0xd6c245436d886e) (w 0x83410785e69343 0x269606381189347 0x9224d3c2fd0d81 0x7f42a4426784ce)))))) (q (q (q (q (q (w 0x16f44d4c34709a6 0x26b616383489357 0x18be1ab862f0b05 0x18ba2c1c9530b05) (w 0xf8420ac271082a 0x171a317c5cd0b8e 0x212a20ac5cd082a 0x225c1b243ed87da)) (q (w 0x156a425c5251296 0x13a445a494b830e 0x242e48586ca916b 0x34c30680e311a5) (w 0x5ac1b984ce91a7 0x1b6c23886c892a7 0x234a36dc90b0d96 0x1f0436086bf04ae))) (q (q (w 0x133a35fc1170f66 0x1afc33048d38302 0xe8c0da466180ce 0x210435fc5110a26) (w 0xdb2420c525130a 0x26724d7c7e90be6 0xf9c4d746618cc2 0x1b3436a899d892a)) (q (w 0x11b423789af8d8a 0x1b1c20186cb1216 0x26c625c86c90dae 0x218424b85790ac5) (w 0x242c23589b11082 0x1b5c36384030d96 0x17924d8c6db0d92 0xe64234809501c2)))) (q (q (q (w 0xd9c307866107ba 0xf7c1f3863f003a 0x12543d88437086a 0x26c425288410daa) (w 0x1b6c34a86c50d9a 0x1b2c485846d08de 0x1b2436b86c70806 0x13241b384349363)) (q (w 0xd7c49749b389ca 0x166c29988b2925f 0x260c4c483650bb2 0x11ac36784e909ce) (w 0x22ca4dac4730d02 0x74c1b289890b36 0x1554265836f0302 0x24bc4da84c90ab6))) (q (q (w 0x12e44d789b311ba 0x11bc36d846b0d9e 0x100c365890b08da 0x126c36486d70d8e) (w 0xe6c2f2492f9362 0xda404b860f05ba 0x10dc21a8569003a 0x1b4c49786d10932)) (q (w 0x1a5436286cd1362 0x242c236846f0db6 0x1b5c36384030d96 0x1b2c36388d70d92) (w 0x25e1b7895c803b 0x9e426481851165 0x15dc2b7836f128e 0x1f1a16ec4a1007a))))) (q (q (q (q (w 0x260c01e84f307e2 0x149443085d90ad6 0x11cc340846b1082 0xb741fe899c8ad7) (w 0x11bc36286cd0972 0x15ac36a898508da 0x1b2c48586db003a 0x130426c815285bb)) (q (w 0x45421980c5097a 0x11a2219c45f0a5e 0xf742f2839901c2 0x10dc1b3836b0186) (w 0x17c40948433086a 0x183c3f486610bfa 0x1ec41ef83e70c7e 0x1a5436286cd092a))) (q (q (w 0x11bc36d801d0abe 0x1b44365890b08da 0x1b5427f86c705ba 0x1b6c00e86c90ad6) (w 0x221a094c6cb1216 0xb761b285311132 0x1042f881450a0d 0x3141f384050fd2)) (q (w 0x117c08a8117092a 0x1b3436a89af08ba 0x742af86950d8a 0x1b2c485846d08de) (w 0x23420a2c6c70da6 0x61c08a852f0166 0x175c4c4860d0302 0xdbc469436b88d6)))) (q (q (q (w 0x163c2c883651166 0x15542ad853306d6 0x257a1b5c9b50d9e 0x175c4c4860d02c2) (w 0xf441b284cf0b1e 0x11ac367836b07e2 0x5142a089b50d8e 0x242c36d801d0972)) (q (w 0x162421741458d96 0x1ab4360436b8af2 0x22942b882f90c1a 0x269a217c46b0bae) (w 0xae414e85e704b2 0x60436188490672 0x14cc0fe88b3045a 0xa9430785550ab6))) (q (q (w 0x16bc1bb84d309ba 0xdac36c82dd0b56 0x15e42c4858f0b22 0x128c24a83df085e) (w 0x1b3436781450da2 0x1b6c23586950d8a 0x242c236846f003a 0x4a636481290d96)) (q (w 0x20842c488a31311 0x242c364801d0db6 0x76094843d0d96 0xcea094c35f0a71) (w 0x51624a85b10a8a 0x10d216ec403086d 0x1ee4178436b8806 0x10be05d82dc86ef))))))) (q (q (q (q (q (q (w 0x16f2219c5970b7d 0x8b447e88b30b2e 0x1e3c2dd4435844e 0x2e414744bd8ba6) (w 0x15062c885d689bb 0x14c42aa85b30ba5 0x15ae16685c08a8b 0x16822d9c1d30ba9)) (q (w 0x17f62de85f1884a 0x18a306c1950a05 0x134c2a643bb8776 0xbc052812a8c7f) (w 0x1a060d682f28cc3 0x7041d9841704d5 0x3de07c80f702f6 0x4ca07cc2bf0dd9))) (q (q (w 0x5ee0e282bd04d2 0x7da0e0c1af05ed 0xafc19b426b832a 0xae418283368767) (w 0xcdc13685ca882f 0x8042f04695860a 0x3842f146c183fe 0xadc19b46c381ba)) (q (w 0x80409946c585f6 0x2c34c46cd83fe 0x179a34cc6e7001a 0x8840fa46d1857a) (w 0x1b5623984648da7 0x15ba34cc0070d31 0x7e236cc425083a 0x2ec33146db80e6)))) (q (q (q (w 0x21260d782f29083 0x7da443c4a50a2d 0x154e0d787f90aa6 0x7da3fcc4a10db1) (w 0x107420548a5842e 0x235e13a85d691a3 0x20960fc882503f5 0xbba111c22303f1)) (q (w 0xd6c22d490b84a6 0x1b9c34c445988b2 0x1a6611287e688b7 0x823f3c25d05e1) (w 0x860488191072a 0x15c2497c18502e5 0x7d24aec2530b1a 0x29c177495f82ba))) (q (q (w 0x73c2ac498385e6 0x262647a86ee930b 0x79a4cec0d7022d 0x260444749a7828e) (w 0x22dc3ac488b9116 0x2606051812e911f 0xa824d7c1bd1071 0x4ac0fd49b182ce)) (q (w 0xabc19d49b3825a 0x1d4c1fa864a936b 0x133a4dbc207040a 0xfa432349b98722) (w 0x53c0a488389377 0x17541e1848a829f 0x82432149bd8bae 0x26fe40e87668413))))) (q (q (q (q (w 0x265a4e0c2450519 0x75429e49c3844e 0xac01684d0938b 0x271e0e98538805b) (w 0x132a4e4c14d0e9d 0x15ec41d49cb89ca 0x22f61ef88bc939b 0x17621b7c36f1371)) (q (w 0x207c29345378a6e 0x26e624c85648a4f 0x180a4e7c4ef0aa9 0x274e36c89d18b12) (w 0x2756296831b0ba9 0x1eec13984b30c66 0x274c2df88a30b76 0x16242b8856f0156))) (q (q (w 0x144c1dc851693a7 0x27660a681e693af 0x10da4e4c9c90dc9 0x1b6430149db818e) (w 0x277e0c385bc93bb 0x1c924f0c5290a25 0x278e456866d114e 0x278c39b88a70cfd)) (q (w 0x1c9c05f811493c7 0x279e37289e58cde 0x274c17980d313c6 0x75428b839907fa) (w 0x9cc31981ab0a26 0x2ac2df87bb1146 0x27742dd84b30ae2 0x271417949dd8ade)))) (q (q (q (w 0xb7a4e2c9d70a26 0x1c30d49e38602 0x1a4f4c7650016 0x18ca4f5c2190426) (w 0x1a724f6c2190426 0x27be37e800b000e 0x1c096812b03e9 0x13c48249f18016)) (q (w 0x27ba482c1f703ea 0x260c48249ef801a 0x27c600689f093e7 0x6944f9c9f305e5) (w 0x1754214859e93eb 0x1a7a4fcc5d913ef 0x1c3c003800b001a 0x15c421087a48d3f))) (q (q (w 0x156c1df853a8e1f 0x72417847a58aae 0x75417749fb85ee 0x27fe25084d093fb) (w 0xbba500c4a10995 0x60c0fa4a0384f6 0x27dc4b54a05830e 0x25ba4fbc31b0a5a)) (q (w 0x107c2054a078636 0x21d643a859e9413 0x20924c5c98b0ba5 0x144a505c1fb034e) (w 0x21a41794a0d8a5a 0x9cc5014a0f834a 0x167643a859c9407 0x21d623884730d25)))))) (q (q (q (q (q (w 0x284637c84730d05 0xbc2509c5250aad 0x6a4179426184c2 0x98641a8260942b) (w 0x21d4344847d0e91 0x28662c485d4942f 0x6bc50dc3c30a71 0x280c50ec5d70baa)) (q (w 0x6bc28b4a1f84fe 0x239e2bc88e69443 0x2812411ca171045 0xb341a64a17835e) (w 0x1f9c05485729447 0x175450d85d68fcf 0xd22512c27f1437 0x1ec250fc30d143e))) (q (q (w 0x56c36d4a2788aa 0xa401781f89453 0xa74516c9811457 0xef42454a2f8542) (w 0x27821dec42911da 0x342528a31834e 0x238a519c25b049e 0x28d62de85bf0722)) (q (w 0x10941ad88e30b81 0xbc2471ca350b42 0x9e414088c100aa 0x7340e981f4946f) (w 0x7e402881b89473 0x60c09c8a051477 0x13542a44a3d830e 0x1292520c207147f)))) (q (q (q (w 0xc4c1a34a438ada 0x291e2108364948b 0x24b6292892d10c1 0xef62ea83bd0bb1) (w 0x1752524c4e50aad 0x20d2525c597062e 0xb345224a4d8c7a 0x294616685bc949f)) (q (w 0xd92529c3f50239 0x294c2ac4a5587f2 0x296619485d694af 0x16e40c7839109f9) (w 0x296e0cc85028b73 0x29761c883870f31 0xd9252fc4ed0995 0xb1c4cb4a6189d6))) (q (q (w 0x23b419585da94c7 0x299e163829c94cb 0x1b2a534c4990981 0xe3427e46cb9042) (w 0x29ae16385c09043 0x29b63a68445137d 0x1d5a3d5c4450f55 0x29be3d5867d088e)) (q (w 0x1cd43d1c7a30e4d 0x9e414e4a6f94de 0x29ce1ca808a94e3 0x29d63a884470ced) (w 0x29de33d84470ea9 0x29e61098325068d 0x98a028c05103e9 0x29ee150829d0146))))) (q (q (q (q (w 0x7e23dec1b10f79 0xf1c031405180a2 0x16f4212852694fb 0x7e2293c5c10f4a) (w 0x1e9253fc18b030a 0x17045374a8189e2 0x115c2dd4a83887a 0xd7425b83630966)) (q (w 0xbcc0d68980950b 0x21c42a54a8785e2 0x89c22d487188d6 0x21043704a89845a) (w 0xeee02683ba9083 0x18ca3d1c7ab0f45 0xfc44e74633801a 0x273e09f89f68f57))) (q (q (w 0x28d24fbc13f143d 0x5045324a1f903a 0x299609c8a80946b 0x53a28fc4ad0a3d) (w 0x12ac26d414f8246 0x32c00280cc8957 0x33612e87e68197 0xce221ac2210869)) (q (w 0x73429c44db85fe 0x2a0641589968fcf 0x27ba545c0570749 0x168c2b849ef8dfa) (w 0xc242e545a38842 0x7160e287d6951b 0xd1a3ebc499097d 0x27c44594a8f9056)))) (q (q (q (w 0x156c2ac84b303aa 0x7e00f81529523 0x54e1608321068d 0x7d402881cd0371) (w 0x2a5616083469527 0xd6429d4a9793e2 0xb1416088b28a77 0x98c00281709533)) (q (w 0x12cc25a85569537 0x59c0ac8816953b 0x2a8601482a0953f 0x287a29dc53b09f5) (w 0x2a961508aa382ce 0x2a9e265894709f9 0x1e163ba84d50f09 0x6d2554c6b10c05))) (q (q (w 0x6d2555c51100b2 0x1ffc49f8059038e 0x2ab614085bc927f 0xa72557c2510539) (w 0x2ac6128858d1546 0x2ace28989d70a79 0x1dc63b884d50f01 0x2c4d9c00d1365)) (q (w 0x27ae109821913d6 0x1c005800d0c51 0xb743934ab58ece 0x1cda55bc7550e72) (w 0x47255cc7330af6 0x6bc4f94abb80ee 0x2afe05080ee957b 0x4721cac3950075))))))))) (q (q (q (q (q (q (q (q (w 0xf1c0324ac181fa 0x2b0e03b808a878f 0x27c2562c29505dd 0x298a563c30f061a) (w 0x2841784a63844e 0x2b2e31e82f09593 0x2b36186813f1036 0x21ba567c10d0239)) (q (w 0x964387486f845a 0x2b4e29985d895a3 0x265256ac4030ac5 0x25422cec5330b3a) (w 0x1daa56bc9990302 0x2b663b387650af6 0x18a43ea857b13d1 0x2b64003800b001a))) (q (q (w 0x1f5656281f28c53 0x1c005800d0261 0x93431941318962 0x2b66006812a958b) (w 0x1dea56dc213132d 0xd1a56ec77f0af6 0x6f40cf4adf83d6 0x2b8610c8346837b)) (q (w 0x15c0774ae3859a 0x16b2572c98305e6 0x131c1ee4ae789aa 0xc645624827904e) (w 0x7ea574c2f705e6 0x8ac5624aeb80e6 0x28417b4aed844a 0x2544017829e95df)))) (q (q (q (w 0x2b1414f4af184b2 0x183a579c02f02be 0x4fc5124af59346 0x27e4094859e944b) (w 0x108c2df41299436 0xac550459f8b2a 0xe341c585c09543 0xdc61b883dc95ef)) (q (w 0x2be612c824d0b41 0xbba57dc16503f5 0x74c2894afd84ae 0x62c5534aff9566) (w 0x14ee29d87a49603 0x2b12581c1670539 0x2c1614f82a102c2 0x239e23288e70b95))) (q (q (w 0x13c42fec5fd14d5 0x2c2610c895e960f 0x17021e7c3cf0a2d 0x13b4585c5bd0be2) (w 0x6bc5844b0d859a 0x2c3e05f82909613 0xb2c0984b11856a 0xbc2528c5bd14a2)) (q (w 0x3432f4b13862e 0x19cc00386730016 0x2c003862a8cbf 0x260a3aec75d001a) (w 0x1c0964b15834a 0x53425f4b17801a 0x2c6e127829c9633 0x1ecc58ec0d50d11))))) (q (q (q (q (w 0x15442de4b1f822e 0x2a22590c3470baa 0x13940b64a89853a 0x2c8c4dc86069647) (w 0x4c45448287048a 0xbbc34e82270256 0x27a409688570eba 0x18cc006800b000e)) (q (w 0x12dc2c485970262 0x23c43fd8b210af2 0xb7a34ec347044e 0x2a2612288f18332) (w 0x1d7454486d31165 0xc4c4f782f910ae 0x18cc3fe89e9025a 0x2c003812b0262))) (q (q (w 0xc942d289bf001a 0x116a369c69d0642 0x1c09586d3053a 0x26fc0058633001a) (w 0x1a7419083250b4a 0x2a262c485bc8da7 0x1a7451183270239 0xd92590c6d3045a)) (q (w 0x16542ae8af707ee 0x8b409e869d0ba2 0x2c842de86d309e2 0x2c722aec6d309e2) (w 0x296c54845d181c6 0x154428c831313de 0x139430384990a9e 0x2c00680070c36)))) (q (q (q (w 0x4c425a86330ffa 0xb2c29285330eba 0x23f234ec55d059a 0xbbc4f789f114b6) (w 0x139430384990d3a 0x1d7409685190aa2 0x34003861b0a4a 0x12d431987fd0016)) (q (w 0xb2c16685330262 0x10d40fa469d8aba 0x1c096812b1166 0x12d4299800d0016) (w 0x1a742ae82cd0596 0x1b4e24c8a5a886b 0x27bc47ec31305dd 0x76c0b686070da6))) (q (q (w 0x186c096869d086a 0x34003875d0ffa 0x14cc098800b0c66 0xb2c25a85190a4a) (w 0x10d62ae82cd058e 0x27bc30dc14d1381 0x181c3fe89e911fa 0x116c152812f025a)) (q (w 0xb2c1668131058e 0x186c4f4469d8aba 0xb5430dc7bb0ffa 0x4c4163845b054a) (w 0x1b4e2ae82cb059a 0x1bf43ddc3130ba9 0x1c25b875b0da6 0x157416682cb0d3a)))))) (q (q (q (q (q (w 0x186c4f7469d886a 0x2c25b875b0f76 0x116c21a82a50d3a 0xb2c1668131058e) (w 0x2a14006461b8aba 0x157416582cd0c36 0x4c416381db1646 0x186e2ae82cb059a)) (q (w 0x88434eca9d13e1 0xb34165861b1166 0x16d42ab461b8aba 0x89c2ae83250baa) (w 0x19aa21ac4350c36 0x1aaa2aec0c70172 0x186e005800d000e 0x1bd2369c0d70d05))) (q (q (w 0x210237ec6650176 0x2c007455d8aba 0x186e3a6861a801f 0x2c00680070c0d) (w 0xc841a446078eb6 0x270600689e89083 0x190c37f806b13b1 0x66403581e493d3)) (q (w 0x2c761fa855a9523 0x79c0f18041135d 0x2c8e12989409643 0x78a506c1ab1419) (w 0x81c19c4b25832a 0x5e41368132964f 0x13b42b54b29895e 0x28dc564812a8ad7)))) (q (q (q (w 0xa7414f802f0502 0x1ce251bc27904fe 0x1b42f14b2b8f2a 0x12dc25985ba965b) (w 0x22043c58714965f 0x1ba40a6876c8f17 0x8d2374c1e70f6a 0x62411a4881830e)) (q (w 0x7d20c4c08d0112 0x2cc61778235852a 0xd2a599c2590ae5 0x4fc4444b35844a) (w 0x2cde43b85d69113 0x1cdc24882a508d6 0x1c9c19b82f90602 0x45259cc2a50f46))) (q (q (w 0x59c51c4b3b8aba 0x2cfe0a38aa6967b 0x2d063938a6f0929 0x45a5a1c15b03f1) (w 0x1ae25a2c0e300d6 0xecc33546b9860a 0x15241f081c4968f 0x70c24941c58a9a)) (q (w 0x1134228860f07c2 0x11460ea89f28387 0x9c42c289a30c61 0xcdc2d885ad089a) (w 0x85410d86a29693 0x11ec23c860e9697 0x2d3e3ef8336969b 0x2c063e481671601))))) (q (q (q (q (w 0x78c0f2801702ad 0x55600d815482af 0x714226857d0b55 0xbf417d86d096a3) (w 0x1b4610383390f5e 0x2d4e2658a7f154d 0x16ba5aacab90b59 0x3ac3e84b5794de)) (q (w 0x2d6e4da866a96b3 0x1e6a5aec94706c9 0x17dc24881570832 0xbf430785e1089a) (w 0xae419c81990da2 0x12fa0abc7af057a 0x7e26a8907003e 0xc44441847d0d0d))) (q (q (w 0x1ec412490785f2 0x2d86537849096bf 0x16f25b1c0df0bb9 0x38c59d4b6589ca) (w 0x297e0ae8a5e96cf 0x2dae3518b698942 0x2db652481cd0f49 0x1a8a5b7c51b0a05)) (q (w 0x1f425b8c21d042e 0x38c1704b7380f6 0x15dc210840a96eb 0x2de62ae829096ef) (w 0x8841a54b7b828e 0x2dfe19186a296fb 0x9aa5c0cb670e49 0x2e0e08b82e300ce)))) (q (q (q (w 0x1bd25c2c06703f1 0xc7c5bf4b819702 0x163416585be96ff 0x2e261f48462970f) (w 0xb825c5c4770e49 0x25125c6c30301aa 0xa941474945843e 0x84c13986a2971f)) (q (w 0x2e461a583490432 0x2e4e13a82730ff5 0xca6194832b0d45 0x23b25cac4e91425) (w 0x2e5e29985d9127a 0x2e660fc83db09a1 0x1a8a57ac3e115e9 0xac4974b9b8a5a))) (q (q (w 0x2e7e3ca8724973b 0xa3a5abcb570e69 0x150435142d985b2 0x10442714ba18652) (w 0x138e2fb85e08823 0x17de323843d0f61 0x62c10d87310b82 0x1a8a5d1c727043a)) (q (w 0x14cc3514ba58b2e 0x85410d8ba0974f 0x2ea62bc88609743 0x1ec25d5c5890bad) (w 0x284c51e4bad94de 0x19aa5d3cba7031e 0x2d825d7c6e1131a 0x11cc2494bb188d6))))))) (q (q (q (q (q (q (w 0x124a5d9c6870e4a 0x24aa5dac64707d2 0xdec2704bb7840e 0xd921bdc4bf0982) (w 0x13062ac881f0786 0x1c92270c2311639 0x36c5b14bb981c6 0x2d8e28d854881b7)) (q (w 0x172a5ddc2cb0691 0x16541f64bbd88e2 0x15942088568977f 0x2f0625089d28823) (w 0x1cba5e1c20716b5 0x180c24b84a114b6 0x28645d58519090a 0x24925e2c72d0b12))) (q (q (w 0x180c1ad835f0d62 0x2cb60378b2c8c07 0x15621cec37f0739 0x163c5ae4bc78a4a) (w 0x108c2604b5d8942 0x1c2441f86e08983 0x1bd41808b469793 0x1a8a5e5c7370e6a)) (q (w 0x1a8a5e6c2c30592 0x74c28a4bcf89e2 0x14d44ad4bd1838e 0x295229ac5590ab6) (w 0x295629a895b87ee 0x2f4e11782290d45 0xb8c16f809904cd 0xb7e486895884cf)))) (q (q (q (w 0x28b24accbb91705 0x59c4d8829d00a2 0x2e0e2388724945b 0x1cdc180872705be) (w 0xb7e3848bcb0dea 0x2ee650f827911c5 0x17525e5c3d503f1 0x22fa5eac27f04f6)) (q (w 0x1cd43358a6f11ba 0x1445174bd78e4e 0x2f6e24c856897b3 0xef25eecbd70e61) (w 0x1c225efc559127a 0x18dc3434bdd97ba 0x155c49e85b5146a 0xb0c5e68b71174e))) (q (q (w 0x2e9e5c086f5054a 0x24b42df846b11fd 0x4525f0cb710b2e 0x35414f8be38166) (w 0xca43e886871466 0x13c451783bd02ca 0x2f1c50987bd127a 0x1cac2928be1145a)) (q (w 0x1ef65d38b810dea 0x176a519c2f90671 0x124419c846b05f2 0x165c2a885bf087a) (w 0x1cc40fe8b7112ce 0x51c5494be19702 0x124423585d3097e 0x16fc399843d0932))))) (q (q (q (q (w 0x259c2cb891509a6 0x2e04516872d0946 0x96c2054be58e5e 0x15c43f6856f0db2) (w 0x14cc42c456f8b12 0x51c0ac86a3097e 0x15bc3998a7b0932 0x28b439684a317ca)) (q (w 0x1ef45f0872f1702 0x1c9c5ee8731174e 0x21fa3dec2df0e12 0x2d2419d4859854a) (w 0xbec2f381c29693 0x70e2d8820f041a 0x2ce639a8b390de9 0x83417d84e3003d))) (q (q (w 0xcec19b8499041e 0x1ca439684d51692 0x1cd45c082870d42 0x2ce438444e38dea) (w 0xf8415e87a69673 0xbf417d833b147e 0x1ca43d3c3390f6e 0x2d2627f86f50d42)) (q (w 0x70e26a81c3066d 0x1c6c0e1833512b1 0x7f427f86a10e52 0x1cb45a4872d0e6a) (w 0x70e39a86c70dea 0x70c4d880b3173d 0x2e0436387270dea 0x237c5d041c38b86)))) (q (q (q (w 0x7143238733089a 0x1a1c1f383e916a2 0x7f426d83390f6e 0x237e35087290e36) (w 0x175422685790f35 0xbe41f38519038a 0x135419c87b7147e 0x1dc1358266838b)) (q (w 0x191c2fc801f0932 0x83410883350bd6 0x1b1c14386a10e52 0x1bd415c82bd1702) (w 0xaf415c88df038a 0x1c6c39684e309aa 0x170c39386a10e52 0x7e37a87350d8e))) (q (q (w 0x175c2ea8487138d 0x136c19c868705f2 0x2c0424d856d03fa 0x14fc37a8a2d053a) (w 0x1cbc00f8b8102ce 0xb7c3848b390386 0x21a200fc6c70f7a 0x69c28a8a1907b2)) (q (w 0xf6440341c38a5a 0x144c28a81c3094a 0x2e045e6852d034e 0x1e540598aa4838b) (w 0x1c943238b4b0b2e 0x14fc5c086f507d2 0x99c438849284cf 0x99e0fe833905f2)))))) (q (q (q (q (q (w 0x1fb454483911335 0x2eac1c888ec84d7 0x2e92271c7ed1512 0x7dc0ac8a1f034e) (w 0x2e6c28945eb83f2 0x56450f81f10b2e 0x14e2f58053145e 0x17ae2c48a1f17b1)) (q (w 0x14fc1338053094a 0x2daa029c1c51702 0x122a0e1cab10386 0x175c295859f11da) (w 0x165c13a84eb0baa 0x2c0c0e18a7b12ce 0x1cac0e2805302ce 0x14e5c0853f0e4e))) (q (q (w 0x16243fe87c50469 0x7161f985d88387 0xb5c28185190a86 0x268c17c86310822) (w 0x126419d83370d8a 0x1a8439481c30e66 0x21fc33585a50b86 0x1bd41528b81179a)) (q (w 0x70e397872d0946 0x1dc32383e907e5 0x126c3e485b50bb6 0x7d454981c91432) (w 0x70c0b3887f03f2 0x70e5c082a5179a 0x165c27c83910b7d 0x23cc25f423592ce)))) (q (q (q (w 0x29ec32381470f62 0x12645d182351696 0x14fc393826b0e66 0x25a2133c72d1702) (w 0x179c24a849107c2 0x158c2e08241087a 0x135c26c81bb0aca 0x12fc351857909a6)) (q (w 0x29ec0a38159143e 0x14fc35087290e36 0x1bd439687331702 0xb5c09d823485af) (w 0x99c2f587330932 0x14fc3938b810e5a 0x1fb45a585f6846b 0x286a133c53f1562))) (q (q (w 0x29ec09f859704ea 0x59c516829d04ce 0x14c39781c3046a 0x1b1c3de853f003e) (w 0xb7c38487271702 0x21644178a12803f 0x1672029c5250e56 0x24fc0e1c6a3039e)) (q (w 0x8d62928bd5030e 0x2f1c49e891b0779 0x1cac2928053046a 0x1cc2029c2a503b6) (w 0x14e15280530f5e 0x16442ea82f9168d 0x12945558856846b 0x1cd40ed813f046a))))) (q (q (q (q (w 0x7c16f85250e12 0x99e5198708846b 0x62c3e383df038a 0xb7c29287270d46) (w 0x15b448141c583fa 0x71c0e78857132a 0xb7c0ed81c50272 0x99a0e2cb81003e)) (q (w 0xd941fb8647040a 0xcb447688610b1e 0x205c49e8139077a 0x14c39581c5178e) (w 0x7c16f85250e12 0x7242ce41c5846a 0x215c2888059036a 0x76c11a81c5094a))) (q (q (w 0x71616f8525003e 0x8d625082511281 0x1cac47684db0d0d 0x99c1fc887284cf) (w 0x149438481fd0466 0xfce1ef849285af 0x24b423582d7178e 0x1c9c37a813b027e)) (q (w 0xb5e16f801f03b6 0x24f435181c90779 0x24fc3ff8bc7172a 0x2d021fbc5250e56) (w 0x70c27487c707be 0x29ea0e1c1db07ee 0xef40e488570986 0x284c5ca893d0d46)))) (q (q (q (w 0xb5c1fb81c3178e 0x2e043958525038a 0xb7c00f805303b6 0x1e9c39640538e12) (w 0x1c9c37a86a10e52 0xb7c27f87350b86 0x1c240298731040e 0x14ac5ae41c3803e)) (q (w 0x1a1c47685d90bae 0x251c19c82f905fe 0x1bd439586a302c2 0x2e0411a84a1040e) (w 0x1ffc0a38b24838b 0x71409c852d154e 0x71639882070942 0x11342b1840f0921))) (q (q (w 0x187c30783550afa 0x1edc36883e107ce 0x70c25c81c50e66 0x13fc0298731040e) (w 0x1bd435087290e36 0x7c16f87090e4e 0x24d429140538e6a 0xf841f381568387)) (q (w 0x2f5c39882070f6e 0xa1c35087290e36 0x1bd439a87271702 0xeb429141578e5e) (w 0x2c720e2ca5b0a0e 0x14c0ab423589d2 0x2862029c01f0e12 0x2e5a0abc5251466)))))))) (q (q (q (q (q (q (q (w 0xbfc0da8687038e 0x144419c805905f2 0x1cac0ab84a510ae 0x2eca02cc5250dea) (w 0xf7c27883bd0652 0x7f45e38a13127a 0x76c395852500b2 0x138c4ca8bcc80b3)) (q (w 0x70a0abc72b0b12 0x141c0f183ad0292 0x55c399849914b6 0xbf417f82fb0d0e) (w 0x1a84394833905f2 0x66429f85c31702 0x23bc2b741498dea 0x189c29141b59702))) (q (q (w 0x296c28385e7075a 0x1ccc24c88f10482 0x170c3508729036a 0x80437a81990a7e) (w 0x7120dac14903fe 0x55c31387330932 0xbfc17d86870bce 0x8040ff81b505f2)) (q (w 0x1cbc25181990292 0x1a84394872d00b2 0x14fc2e18b810dea 0x165439583ec80b3) (w 0x1cac29287c7097a 0x1a8a0a4c05909ca 0x29243238533046a 0x259c19c81fd040a)))) (q (q (q (w 0x28d20abcb8109ca 0x14cc12a893b177e 0x126c48984c90d46 0xbe417f8687178a) (w 0x13944b3814902ae 0x1bd439580590972 0x1ffa02ccb810e4e 0x81c51941498392)) (q (w 0x14c02c873102af 0x6d616f801f0e12 0x183c248846d0e49 0xf842e085e7087a) (w 0x23342a584d309b2 0x129435f85190a92 0xbfc17d868709c6 0x1c6c5e6833905fa))) (q (q (w 0x1bd4350872b0e52 0x7163968b810e4e 0xa940338a730b81 0x10f419d81e50c8e) (w 0x71c0e583df07d2 0x144c2498491032a 0x1764252846b04ce 0x1bd40e2852d1432)) (q (w 0x1cc410381db0e4e 0xdbc22b41c580b2 0x1704351859502c2 0x133a120c9670b7a) (w 0x13ac0b0897b070e 0x17642cb82670d46 0xb5e37a8b810baa 0x21f2120cbcd0481))))) (q (q (q (q (w 0x13ac1b2832991da 0x1a1c16b852b0482 0x1bd4395833905fe 0xa9419d42419702) (w 0x17021aac20705af 0x99c275835511fe 0x90429685d908d6 0x1c9c37a81b5038a)) (q (w 0x14c02c8731040e 0x6d600f870905be 0x179c12386310821 0x78c0bc8043029e) (w 0x126419d85070f6a 0x1a84394871b0e66 0x1624301414f8332 0xce417e82fb029e))) (q (q (w 0x170c395872d0946 0x1cbc39882070b4a 0x7162cb8a1a829f 0x78a120c38708ad) (w 0x1cc410384cb028e 0x13ac499424780b2 0x1522123c72b048e 0x78c0a384cb09a6)) (q (w 0x2f1424d82470a32 0x12e459382ff0d0e 0x1cbc0cc8157029e 0x1643988207036a) (w 0x1c2437a801f00a6 0x9ec14e401f85be 0x56453d405384ea 0x53e293855680b3)))) (q (q (q (w 0xb1c27282211205 0x91e302824a836b 0x432125c1a50f49 0x814429426794fa) (w 0xfde0b28bd885bf 0xa3a1fcc1ad1299 0x17a4074444d9262 0x73417940018002)) (q (w 0x7e225ec1d501d3 0x13c437544d780f6 0xd4c21d445b88b6 0x7e400e434f869e) (w 0x7f4033814703c2 0x49c04c824689c7 0x148e0358648848f 0x21aa293c4f10ab5))) (q (q (w 0x12844eb454380f2 0x15f6278814e8adf 0x2baa2f4c0a911a1 0x73c52445eb835e) (w 0x1ec0fd45f783aa 0x15f6116857c8bf3 0x180e4cb81c71129 0x133a302c0d70229)) (q (w 0x1bc361461f89da 0x40c07e82f08c4f 0x1e6e22386668da3 0x108c3d3c39108ad) (w 0x156a3dbc5bf0b7a 0x1ef61fa84f1045e 0x7da417c5791779 0x198a438c1a5042a)))))) (q (q (q (q (q (w 0x199a07cc84501f2 0x19b238bc8450e2e 0x6ac4f0484591ea 0x86c0ac81f890e7) (w 0x56448481f88437 0x237e0058b1690fb 0x1442218c43108c9 0x2b9428a45119122)) (q (w 0x5b2448c1ab0a5a 0x8bc31948ef8302 0xe8c28a48f18452 0xc6c44848f38366) (w 0x124421881149123 0x244e22f84368863 0x1d4a496c491022a 0x2b2c1774935840e))) (q (q (w 0x1d963b289c09277 0x24fe09888df0a25 0x3a24a0c31b129d 0xc6c56940e98636) (w 0x16bc4338490928f 0x2536095829c90cf 0x27e24a7c0070016 0xbc4319825901d2)) (q (w 0x122c3ec40e98fd6 0x3a21b0c36106c6 0x1d0a1b1c1390636 0x19224acc77f08e2) (w 0x3ba4b3c65908e2 0xc5449c4969809e 0x18cc46f82f69273 0x68e02281a292f7)))) (q (q (q (w 0xa82241c73b0905 0x38c218499b934e 0x464059899a9347 0x269e0b08a7a9337) (w 0xa824e0c2fd0265 0x79c19d8147054a 0x275e27285c0938f 0x278639280c70dc5)) (q (w 0x24ea49cc9390b7d 0x30c21b4a1384a6 0xdfc30784050bca 0x11b42eb85790b56) (w 0x124424a846b08de 0x31408b80e1080b 0xea423345ab8232 0x2d62517c46f0926))) (q (q (w 0x140774a3581da 0x2b145894a738006 0x72c0834a7d8016 0x2852555c31905e6) (w 0x1ae45a64a158632 0x1c006800e9563 0xc5c18d897a801f 0xc00280f492f7)) (q (w 0x2b2e027837481eb 0x121e19584870a6d 0x17043f6818514f5 0x253e319894e8a6f) (w 0xfaa4a6c12f1299 0x2cb21f5c60b0c2e 0xcac50c40998132 0x81c429452d8a5a))))) (q (q (q (q (w 0x8be11782348c17 0xbbc3fb86970259 0x9b613685c8846b 0x132a30bcaf90b7d) (w 0xbc2569c18f0306 0xc543514aeb84a6 0x1c006861c9603 0x7543d24b178016)) (q (w 0x11c43a04b398aae 0x39c2f14b418ef2 0x178e0ea851281cf 0x1442072c0e501cd) (w 0x16f2073c3650a56 0x100430445118b1a 0x3841cd84688803 0x2d260e388de968f))) (q (q (w 0x16723ebc14d0fad 0xc3c46f459d864a 0x19425a8c2f105ee 0x132a380c701168a) (w 0x286a5acc18b0302 0x2dda5aec13f0642 0xa042b84b6b8c66 0x344a74b9b84ea)) (q (w 0x4ec09f8236929f 0x8261048702973f 0x286a380c7010e81 0x2cd25d0c13f0b22) (w 0xc844a74ba3861e 0x1fdc0774ba5864a 0x1b4c2184ba785e2 0x89c1a344319346)))) (q (q (q (w 0x2ece3db85d68da7 0x1e543324bc58b2e 0x2ec4964bd78cda 0x199c384892d888e) (w 0x148c08c4bdd8e16 0x4625f0c92d0a47 0x2f843238be580d6 0x266e035899a97c3)) (q (w 0x2f8405d8be78c8e 0x266c31c4be183fa 0xd240fe811b17c2 0x266e19382c70bda) (w 0x2dae006813116d5 0x1a9a5f0c0bb0a45 0x1a9e006800b000e 0xd24112822b0582))) (q (q (w 0x1cf45f0811b0696 0x46c5f34be9925a 0xa941a3834903fa 0xc9c5f4873510ce) (w 0x1bc2024be794de 0x19b433e85ab00da 0x19c432e866b0cd2 0xc9c4cd8a6f17ce)) (q (w 0x13b45448a7a880b 0x2f144a745ab82c2 0xd2408e822b044a 0x230c37b499b8bda) (w 0x2f5c4968be78d12 0x19b4239843097af 0x2f5e5eb80bb0cb6 0x2f5c34388c50e49))))))) (q (q (q (q (q (q (w 0xa7a5f4ca6f17af 0x2bb417887f7157e 0x2fae1a38349023a 0x19f2074c97701d1) (w 0x219c39a4bed90ce 0xb140748bed0176 0xc4c5f582a50582 0x3a61b08a6f17d2)) (q (w 0x2e9429b843d17ad 0xb1c1b083130642 0xb1c4cd840501d2 0x3a6202836101d2) (w 0x2f72202c761162d 0x46c59a40e981d2 0x1a9e39e86a69337 0x176258bc4550e09))) (q (q (w 0xb0c2194b3581fa 0x2e9646f88fc8867 0x191a007c64d001d 0x11c439b464d968a) (w 0x193437a4bd78922 0x2f76351899b0c9b 0x229c32f899b0c71 0x190a5f4c0e3168a)) (q (w 0x266c5f6c11900d6 0x2f745f489ef0dfa 0x208c2484bdd8582 0x2c5e58b866497d3) (w 0x2f745f7ca6f17d1 0x266c3244bdd858e 0x2ec5f2499b8d4e 0x266e336899b0e4a)))) (q (q (q (w 0x29bc5f48bdd0582 0x229c31c4bdd858e 0x2fb25a2c0e3168a 0x2f5c5a2cb450dfa) (w 0x2d143264bd794de 0x6d413c894e968b 0x1e84535881d044e 0x9442508902836b)) (q (w 0x1e0c11386bd122a 0x2a44217877f1682 0x259c383867f0f62 0x7f40ed849108e2) (w 0x19fc5c486388f07 0x10f422381b50cf2 0x19365eb864d0f06 0x1e0e3368be10e49))) (q (q (w 0xd1c1a4811b0c9a 0x2284392464d97ba 0x1bd2450c66d1046 0xf741cc84311176) (w 0x9e414e8903098a 0x2cbc53587a1129e 0x76c248843d14de 0x1fc04288a110ea)) (q (w 0xd1c326811d044a 0x29ba218cbdd0692 0x2562262c43d14d6 0x193624889670f62) (w 0x193245dc3a506e1 0x8ac116818b098a 0x10c621882c5068e 0x2b144ba80eb0469))))) (q (q (q (q (w 0x193411386a7046b 0x1c945f584470236 0xd1c1a4873d0cda 0x1dac11a86bc898b) (w 0x10f40da8a6e846b 0x89c11a84710922 0x111c39b41b5868e 0xe6446382358cfe)) (q (w 0x4bc550837307ba 0x16841ad882909f2 0x96406980ed0f42 0x10f45418a6f04ae) (w 0x8dc32687ef0c06 0xd2408e81b5173e 0x76c21884c5068e 0x1244536872a836b))) (q (q (w 0x6d408d887517d6 0x6d62188349098a 0x29bc248899b1045 0x19fc4968736898b) (w 0x124426284710b43 0x6d416082c714de 0x17f4537864c836b 0x8b40c0818b12a2)) (q (w 0x4ec16283470456 0x1e820dac431036a 0x208c5b0882311fe 0x10c60da831f0502) (w 0x10f411a890d0f41 0x208c0da82f90922 0x6d440e894f0646 0xc8c5f444c58862)))) (q (q (q (w 0x18d44f748758d4e 0x2fa41918b7f0cbe 0x131443aca6f10ea 0x1242218c1b50862) (w 0x1a344df847d08aa 0xc3c4a786bd0cbe 0x6d4218830d0622 0x2b444e687648863)) (q (w 0x1af432f8131156a 0xb041638875061e 0x10c60da8431054a 0x1316115811b0699) (w 0x1c942be84470c99 0x2d1409e81390cda 0x19345eb87828c9b 0xb140da8311098a))) (q (q (w 0x25442fe44318862 0xb1409d81810316 0x8d441787a08c9b 0x208c4508491087a) (w 0x2fbc0da843105f2 0xb143e941b58862 0x1e0e22386748863 0x41c085842b0161)) (q (w 0x199c496870a8fa7 0x1c2407481b5105f 0x115a074c0e9036a 0x26fc31941b58b32) (w 0x21d631987fc8b33 0x1fb436c84f508ad 0x4fc2ce48a19512 0x1afe29286be8b3b)))))) (q (q (q (q (q (w 0x23fe09d89a70949 0x243638380e30e91 0x1a62387c4a30e1d 0xccc07446998236) (w 0x192407186428667 0x245608c811500d6 0x256653788f50e49 0x25d63bf88ab0ef5)) (q (w 0x1de638381990ef1 0x1df24cdc24d1599 0xe444b1497592ea 0x9342fe84f906b6) (w 0x2c1a4b1c2c71206 0xd124d3c2c50276 0x1b4a1a2c3110236 0x1c56c46d3864a))) (q (q (w 0x16cc50d49cd8016 0x27be2c48a1e8b67 0xa744818181068d 0x29b613c826294d7) (w 0x2b12508ca110ded 0x291414f82a10302 0x1e92566c3130fd6 0x4e41168ad189d2)) (q (w 0x8de0e9823695b3 0x2c1e34180d70ded 0x2a6e4818a9b14f5 0x1944329851b147d) (w 0x2b744dc4b458cb2 0x25b0c77b0eee 0x62c2654001880e 0x1e763ce888496ff)))) (q (q (q (w 0x1cc25cfc3a31299 0x1a3a5ebc679088e 0x1cba5eec63b07d2 0x111c37a4be194ea) (w 0x111c3434beb8cca 0x111c3364bef8cb6 0x2341c7803a97e3 0xedc545438f810e)) (q (w 0xe560c883949517 0x1e2a1e3c1d7078d 0x48c594478b83b6 0x28560768a148247) (w 0x1672512c27b1449 0x28c564459d886a 0x2b2609d8b0c8147 0x269a1b1c13f06c5))) (q (q (w 0x2a7440b49a7886a 0xd761ae8970902f 0x6f20cfc125033d 0xb2429b41bd824a) (w 0x120e38e84828a6f 0x70a2d5c2c90b55 0x49c11e41c3895a 0x8f60a08534824f)) (q (w 0x17f2256c14114a9 0x20744714535858e 0x238e40e8bb88bfb 0x15f24b8c141172d) (w 0x2a740a7457d886a 0xd761c5835c829f 0x16aa29bc13b0a6d 0x2a7426045ab8276))))) (q (q (q (q (w 0x12b611484ac8983 0x15f24b8c32b12e1 0x2d843b7457d827a 0x2b744464a558efa) (w 0x2c3633c877d0e62 0x2e92594c1cd11bd 0x36436a4b978c66 0x2e962bc8a1a8dab)) (q (w 0x21025dcc1c7036d 0x146c3a848418582 0x16c4455878497e7 0x2fd6453867a8f0b) (w 0x1d543ac88231099 0x1ac4ce4bf78eae 0x19643a4869317f3 0x2ff618f861a97f7))) (q (q (w 0x2c006812b14cd 0xc343268599000e 0x73c163881d0b4a 0x2ffe1a7871a8c9b) (w 0x2a9a600c257025d 0x1e143b84c0382ce 0x35445347718b62 0x14ee29d88168f0b)) (q (w 0x1a723b8c77112e9 0x10c400e82211126 0x1a7619187da8863 0x67a3edc57b1371) (w 0xfa44b3419f8092 0x16609d805892eb 0xc8e1918213068d 0x1bdc3418bf90c85)))) (q (q (q (w 0x28ee51d81f497f3 0x1a8c55a84450c35 0x301e16289f0980b 0x2a1a255c57f0955) (w 0xbba543c0c90142 0x302e14e8c0983d6 0x302a606c1a511bd 0x217c5a24c0f958a)) (q (w 0x1e743b6485f89aa 0x1423b6c85f0eea 0xafc3d7477582b2 0x22c02e811e8f3b) (w 0xc6c53e405d811e 0x6a453e485f85e6 0x95c096485f90be 0x2dda53ec2f305e2))) (q (q (w 0xc7453e4b4584b2 0x9b613683369823 0x4225edc40317b5 0x8743ba41098242) (w 0x304e0ac81f48eeb 0x1a0453e4c15843a 0x2ae055890e8d03 0x98c46bc27911ad)) (q (w 0x10062038400921f 0x3032203c16b115d 0x22be0fc81fb030e 0x155253ec1b71405) (w 0x152260bc4b3096a 0x7440324c19840e 0x307618488829837 0x1a1c39787310e6e)))))))))) (q (q (q (q (q (w 0x107c2148574983f 0x1c5e38b86de8aeb 0x1192610ca930ab1 0x1ab44734c2381c6) (w 0x309e2c68916984b 0xcda0f4c14d03d1 0x13c447c4c299252 0xc0c06c8c249857)) (q (w 0xc0e5f9875281b3 0x24f25f9c2191445 0xd644d0493d8a4a 0x309607c833a9343) (w 0x1902616c0d71319 0x18ca617c64f029a 0x2b42618c253034a 0xfe41bb4ad18272))) (q (q (w 0xbcc61882f086ef 0x28a61bb8a291863 0x4b236dc1690db5 0x1eb44c8805501d6) (w 0x187e0ae861e9867 0x1ee4075812d05dd 0x1d621bbc3f906ee 0x285400543f98606)) (q (w 0x30d60d6812c942b 0xcdc0fe82f913e5 0x2c960fe8b24986f 0x30e63b7814d0dd5) (w 0x26d261bcc370675 0x86431949b583fa 0x6bc47e89f304a6 0x9aa61dc3130fd6)))) (q (q (q (w 0x4c443a4c3d830e 0x4bc01481fa90eb 0x2bea61fc2570532 0xc3c12f4afb8052) (w 0x97e1a382750b32 0x5ca4f4c9e90db9 0xb2c4f84c418056 0x2e740fb4c43859a)) (q (w 0xc340514b9d83ea 0x299c57980c9001a 0x269c40e8ac5053e 0x1cb24d3c2c714c6) (w 0x191a622c6e113b2 0xb2c4b74c4780d6 0x3032624ca450626 0x293c62482cb0fd6))) (q (q (w 0x10ea606ca450626 0x29c42df4c498976 0x18408f4a718586 0xed42a540618116) (w 0x45a1dac3e10926 0x61c02c4c4b81aa 0xc00480c8989b 0x1344287849a989f)) (q (w 0xa0c3db4c5187ba 0x1f4c08581070586 0x103c04d86088217 0x106c049860898a7) (w 0x6c0bc89ae8837 0x79c0f28095008a 0x6e1348119022e 0x2d342f386b904d9))))) (q (q (q (w 0x2562998984808b 0x245a030c061011d 0x74c45c408f8b2a 0x6c19c417984aa) (w 0x24c08a401b8676 0x21aa049c0b5019e 0x24b433d41e5835e 0x43421384a684db)) (q (w 0x2417982f10096 0xe4c01d404b81da 0x109e47a8744821b 0x9b63aa826d0e65) (w 0x129e0f681eb18a1 0x1c2a304c1650a41 0x1e409749af85ba 0x95c5774c518bf2))) (w 0x315657d80c895df 0xa7c0b282570255 0x3a4386412b8542 0x3166201846498af))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,156544844363359427010355186348799643697158),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(13,30225580753343826241011726),(14,1425454),(15,12886425686),(16,8597119583838905966732),(22,127008760782983),(27,954875282531164297),(30,8966176081197418266670),(34,170159130066893476938941845739308423905314),(37,8117544776917985763467),(40,96768768655499),(41,103916131229862),(44,8929061902373466005673),(46,62871226962398280093360264),(48,62871226962413673457500296),(71,9335174030110903435477),(73,48382269923347),(74,1139543210836074669),(75,136904701657289),(76,122406174435908355400884239),(81,103366643605651),(85,116010826260627),(101,1491095),(102,1099011912359174291),(108,8965680620359905665053),(109,14351864159359312551942),(114,122407096840672632358789126),(115,9335110972568959090888),(116,100611824025647),(120,12483526811),(121,7822338331537795268742),(122,12483518599),(123,1115162498626862568999740453831568170053509146),(124,136351656190009),(132,66498004475291961021071504),(133,616550965829870257711048966284),(134,119308287025286),(145,1819518574713471015),(147,2028404386284037923462673126735878),(148,626472622208523650349258932396),(149,6899911046515867697290),(150,94018043199622),(151,98416089710726),(152,124806650757288),(153,14905419600110310195234),(154,95117554827398),(155,99515601338502),(162,4464621025927824416824),(164,8966180598543021482157),(167,76171514199765411257778348),(169,1139516820879220912),(170,10847144907794660253719),(171,103911432658991),(177,623993417178057513059625566343),(182,8560329705972183711912),(183,1035927981531660455),(184,1035923583082487942),(185,1035927981128999046),(186,1035927981531652230),(188,1121528813870252205),(189,1000292125770471208420668547106),(196,4868293345967603203088656224075916),(203,2170465435547780508135207559380998),(205,128101225758776),(207,247610677356250354299502420008),(208,2150183021712667094620374800023562),(209,10994736881380184383515),(218,1121531011953918133),(219,1053937981860438154),(220,1053944578930204810),(222,247606446115881703097323814922),(224,1058448728716075162),(225,307042983687456028022492430370),(226,76473745650166568704188588),(242,1058448728514699406),(244,463901001343385614),(257,544997684566941737),(260,8855274904080005603375),(269,824254950418817166),(273,1085463728604979342),(279,132506654679185),(282,138546787393625),(283,8855504605810728960144),(286,9187564032779745624237),(288,14564360391),(289,9150454358654328406176),(291,282270278373146871828672757766),(292,282280554095039643588122443794),(293,623994626214584604382704558251),(298,1121528814205984976),(303,477900472467280142984973271160),(304,73146948904731627220058258),(305,1089973376486105234),(307,4807475826508591366795195292188810),(309,76473745663680668939780273),(310,16241279067),(333,828762947891413043),(363,12415672368),(364,2250768520160596942870),(366,517963990832963606),(367,544971292731105297),(385,1080992561818869856),(401,869295894897729693),(404,76473745596111829109014685),(409,106115153797167),(418,7121285486749087408273),(423,5839020054),(424,1486246156249423882),(426,101712409403439),(427,14942313105852063088706),(430,1135044011537080521),(432,16980418716),(433,9335169496821240537242),(437,517963990832963654),(438,12027736551604970209352),(439,127008157278374),(440,936859786657513607),(442,8486439133692984148102),(443,8965964399368870273158),(445,108807751488354105707266086),(455,53198934889708114599313542),(458,15637487750),(462,13282196222757367849000),(467,47832514355250),(473,66524816048153),(474,62128917159984),(477,111611974123661),(478,9335115476167445512380),(482,8154384215269987958920),(483,130302598029450),(487,1058470171273150607),(497,14563418192),(501,277328795044833385046067396624),(502,132506453704913),(503,125358554357905),(505,14026547292),(507,828762948562706567),(508,1135039063197065312),(512,19109680895795185690677187267669344262),(514,1080962878159519856),(515,127008761110663),(520,112434676557185976996626482),(522,20771621605574722358532351492748804162),(523,68727597441077),(525,16617236399593237087901235419493253126),(528,133605831123122),(531,1089939836951601240),(534,1171478),(535,517963990832963609),(536,8892199938872944361518),(537,1139547609419407541),(538,139104932995265),(550,6936817975635126476822),(552,8744598960837414461610),(556,2031833),(557,75264229273503114548084790),(561,68725987041360),(576,2028478672963555933725056765018140),(577,37480131907821365445066780),(579,139101979648157),(589,16242262243),(590,136355079839911),(591,136345213673527),(593,15705358563),(594,16242229475),(595,73148535419304704906485931),(597,20106946762928426961919654196513439778),(598,1121528812594897041),(606,130304678666394),(608,1085489020795486384),(610,869295894494945425),(619,96768768655495),(621,35738087718941),(622,30790016974873),(624,132506721984657),(625,3288653839),(635,1117024664621465768),(636,1080992019110232232),(637,1117020816129196200),(638,1117024664621220008),(640,119305401016411),(648,1121529913448792245),(655,2535581007851665260734022372622370),(656,1058448728514674830),(657,79170877382678),(659,1121528812326486185),(662,9335174031210683146397),(663,5838921754),(666,76171514204269011489185972),(667,9335174016363987919017),(668,1080994218401956012),(669,623996742093032377854448730280),(670,1135039063399170220),(672,1139544311153000629),(673,96218677321867),(674,76473745654662473696542925),(681,72846451542859436610936974),(686,1490967),(693,1121523315305357481),(695,1094503917571121322),(698,1094498969097773234),(702,9187564022332774514857),(705,2434178864865468816020628893401122),(706,13724936101522781667380),(707,69823878667341090608521391),(713,869297544366366874),(716,6789212565475876470904),(718,1139543762806513837),(719,1139547609755197624),(720,138546787393627),(721,9298276039463032750258),(724,4464621021529240969264),(725,9335174024610325127337),(729,9335151511563211866289),(732,131957033476281),(744,10469466139),(750,14351864145614343323654),(751,563016481592983602),(752,14315123789751604543522),(753,1058470169930997930),(754,15089733908562725388294),(755,15089887040847405711394),(756,14564352155),(757,8670811983992216232071),(758,1121502422705299632),(759,14794739135668052885538),(760,1135041812513890484),(761,3187015),(762,846779546028261515),(763,1121528813870096557),(764,96218677297287),(766,623997044361407791257462669479),(767,3186987),(768,136905573728345),(769,869297544769151130),(770,6107144214),(771,1035926881885814886),(772,8670811988390866698375),(773,544997681681326127),(774,94015492808802),(775,15052993570294320398402),(776,3252597),(777,252561531298705554139634548742),(778,3187019),(779,623997043402050974995499638963),(780,4612231017211802509404),(781,98967590600800),(782,1080944184179867760),(783,1121523314097250473),(787,122407096840666035289022479),(788,76171477310752275358351477),(789,1053922586415644778),(791,1393959929388077116453983849704481997908934722),(793,1026919683100868776),(794,50033618018329),(795,35738087784477),(798,1053937981860438171),(799,128100688592944),(806,76171513983568989845381297),(815,98967590600728),(816,116009685147786),(832,6936818045462168944774),(842,68725651284021),(843,101167352135815),(844,106114483200145),(846,869290946961080477),(847,864790096045736000),(849,98967590600790),(851,98967590600794),(853,80273610948704),(854,98410317701146),(855,50033617985565),(856,133605831188693),(858,9335151511563212128460),(859,15089828501748159987722),(860,123617277192009961460531234),(862,1135006073687965820),(863,76473450479738993033724076),(864,117269494144196338226946082),(865,14942272563556993163270),(866,35738087759897),(869,136351119515694),(870,122105197422654854925770786),(872,995398333932773533),(873,1139543209829400749),(874,436899197137412125),(876,133605831155925),(877,1040428282691068039),(884,70730646769417284110114830),(894,12482723863),(896,1053944577050624047),(903,76171477315285565692125362),(907,1116998272918487097),(942,1053941280395296874),(946,1089970077414260850),(950,5111761502069724527681246396686384),(952,623996742129952887595940380728),(954,1085468127255666827),(956,9298212957725321977899),(961,1035883995898519639),(962,47832715468825),(963,783705507583754289),(964,13429788191944845393964),(965,1080969473349263407),(966,6980165667),(967,125359158403281),(968,1117019159009239136),(969,136355548889177),(970,6107389974),(971,103366643826715),(972,1094503917638443206),(973,864744460742484032),(974,544997681681260569),(975,100617260703894),(976,1121530462130938039),(977,991321),(978,9298244509318241452204),(979,15638143188),(980,463901001410535466),(981,136905372827849),(982,1094478076094898346),(983,62126769504303),(984,62128917250065),(985,6107389966),(986,481917598943272974),(987,136905574031544),(988,1094477525801844870),(989,1139544861982597307),(990,136905372278929),(991,102816283074587),(992,3691192334),(993,1080959577744744497),(994,139104596893867),(995,1139543212648366288),(996,1044962122311065775),(997,1139547611231568050),(998,1139543212648317130),(999,1139513522008596634),(1000,80273610948694),(1001,56826155070416369027793036),(1002,465521978879489530049099808910),(1003,4243233079294842822703),(1004,16980418780),(1005,4612231017211399823410),(1006,1139516820342284448),(1007,1116998272918667321),(1008,136351656386614),(1009,9187573042176412975271),(1010,7121294490094010843182),(1011,1080994218401956011),(1012,14315123807345938333762),(1013,16980418748),(1014,1139547611231617208),(1015,869297544769192109),(1016,133606032556210),(1017,1139516821147631770),(1018,846779546229497995),(1019,103366643826827),(1020,1094503917571219669),(1021,1085473625686343855),(1022,1139547611231699122),(1023,1094504467595583658),(1024,1139547611231748312),(1025,1121524407836917846),(1026,1044962120432017583),(1027,1040432130981970062),(1028,1089997560506671187),(1029,1134992872366907451),(1030,68723839205405),(1031,783706608773414958),(1032,1053905541636317280),(1033,10469769243),(1034,102816149790859),(1035,9150670557827942449320),(1036,869295345141883022),(1037,869297544702107818),(1038,16711983288),(1039,132505715417264),(1040,1117024664621293736),(1041,16912711773),(1042,8633913992245169733770),(1043,5111761502976456159723668949491854),(1044,131955691233424),(1045,136351858475181),(1046,35737886384145),(1047,105559626539072),(1048,7084382987553988771984),(1049,1035927975893524519),(1050,102816753819802),(1051,1094477526070542490),(1052,2028404384168011861222355525255174),(1053,544999333096259609),(1054,103912238383212),(1055,47283362537527),(1056,1139516820879220896),(1057,47283362562103),(1058,68725987016728),(1059,623980117333645621126086623388),(1060,1058449279075868826),(1061,9335137998015148269772),(1062,563016481593065532),(1063,6272586602632224104499),(1064,129207784136843),(1065,66524816007216),(1066,544997684231733304),(1067,1139543212648317098),(1068,12416589889),(1069,837732759052410931),(1070,9335043359741414219832),(1071,76472970648196653763477643),(1072,1139544862318485724),(1073,66526225309751),(1074,79171280035855),(1075,9334899244553942532152),(1076,103915594293390),(1077,96218677321870),(1078,517946946456313882),(1079,1085473625686335657),(1080,842269349196734606),(1081,1085496717980688557),(1082,76473745663674068514472104),(1083,134698295296056),(1084,52782397054999),(1085,1139544860908855483),(1086,824254950418858126),(1087,11878801464),(1088,8855301948225745174700),(1089,563012083009683516),(1090,563012083009585200),(1091,1090000317876617386),(1092,136352328261805),(1093,5111783787408652626005325860470984),(1094,544999332425170969),(1095,9297667978737956421706),(1096,1139539910891774108),(1097,106115020226720),(1098,869297544030929050),(1099,139104060383445),(1100,1139547611231781084),(1101,1035875196986581031),(1102,1094477526070509718),(1103,1085497266527543352),(1104,9335174031210079256745),(1105,136905573990569),(1106,1085463729074946190),(1107,5838684185),(1108,1094498968359362743),(1109,563016481593032760),(1110,563003285842837578),(1111,68915671633582329186009230),(1112,68723839270941),(1113,810743601982406702),(1114,1085497268072095913),(1115,563012083009732682),(1116,1121528813870252208),(1117,70729835211835304326545543),(1118,132502963167313),(1119,8892267458776856535065),(1120,134702725243050),(1121,3959660566),(1122,53332421574685),(1123,563003285842771994),(1124,6443163671),(1125,1099011914909311159),(1126,508966138433773641),(1127,9187577559523492823249),(1128,14564352146),(1129,1044962120431968425),(1130,102815746965565),(1131,139102986346675),(1132,48384350666807),(1133,8966176068551625236614),(1134,14026547288),(1135,1026919682631098536),(1136,1035925232752582790),(1137,623997044361407791257462661287),(1138,134702725243034),(1139,73448811145479500027363354),(1140,1139540462862344379),(1141,68725987016733),(1142,1139536064882999453),(1143,70126220951324129169359015),(1144,8892357563211104788625),(1145,129758144192651),(1146,68725987041368),(1147,109413756493959),(1148,1121523865061089449),(1149,1237006),(1150,1139516821147631786),(1151,8929246551057766998185),(1152,436896998114123801),(1153,8486331036855090659496),(1154,792729753094414482),(1155,477901983808778872989948846166),(1156,824256049930616982),(1157,1094478076094881962),(1158,138550948364315),(1159,9335142493365619548306),(1160,1121523315976634537),(1161,3431504273660417630230),(1162,102264245444630),(1163,1121530463808970968),(1164,1121529911972389045),(1165,12684107832),(1166,72542670448848202592682128),(1167,106115221422141),(1168,1085473625619144864),(1169,5838675982),(1170,626472924366164552817562976456),(1171,1085496718383251629),(1172,9187451394952519974969),(1173,68723839295536),(1174,53332421566489),(1175,1049465169229701254),(1176,103366642786331),(1177,9335115476166841434269),(1178,1080916691489529903),(1179,563013732679901276),(1180,75263602106724806187786394),(1181,8633923006042299809964),(1182,1139543212648112304),(1183,8707921674059747000488),(1184,1139539910891774106),(1185,127558852821063),(1186,869298093920854161),(1187,1139543211641364653),(1188,1139516821147566234),(1189,1085495067505270953),(1190,828762946549137542),(1191,8412544060560386654376),(1192,1094477526137757862),(1193,127558852468871),(1194,13282196222757367775281),(1195,136905572950073),(1196,136347831246934),(1197,1085492868750647441),(1198,1121529913046163637),(1199,1040428282691272873),(1200,1121523862913589427),(1201,41875732786451682312077987517155360936),(1202,68723839295544),(1203,1134986277444886544),(1204,85772310036623),(1205,1139539913106481325),(1206,1139547609687875765),(1207,8929070911221921120426),(1208,1139543208688459933),(1209,1121529912375042229),(1210,9297807593624872656977),(1211,1269782),(1212,1139539913106366621),(1213,9335079425928473149594),(1214,9335174030111171870889),(1215,7084346957107501006992),(1216,98416425255046),(1217,103366643761299),(1218,1085497266528559277),(1219,8966176069101918019757),(1220,9297978721614217019446),(1221,139104597278893),(1222,3691200537),(1223,1777869),(1224,1094478076094898330),(1225,1121529911972421813),(1226,1139544862318100653),(1227,869297544769175725),(1228,73450729886136926427529384),(1229,8633945524040772264110),(1230,6107144206),(1231,1085496716772614289),(1232,14832705692),(1233,436899747497435195),(1234,5838921742),(1235,9187568552321285054647),(1236,8597052036443175526508),(1237,75264635151416730911121516),(1238,1121502422705299616),(1239,7084067686645966045206),(1240,1040432681274695830),(1241,564555066033151200969620537478),(1242,97311141584921),(1243,941305103041044527),(1244,522480785875066930),(1245,648580475258585169),(1246,1139544860371943580),(1247,15369437304),(1248,1000285777286429109446454345762),(1249,1085473625619234989),(1250,76171182131347188388020378),(1251,6752183906659150979086),(1252,1035927976296177703),(1253,1121528813870399654),(1254,1026919682631073959),(1255,9335169527061300076717),(1256,1139547611231699156),(1257,9335174031210683580598),(1258,1139544861915439277),(1259,1121528813870317752),(1260,463901001410535438),(1261,48384350765111),(1262,9187577560622870315190),(1263,1121530463204548777),(1264,12214550551),(1265,562985691509047338),(1266,6442901530),(1267,12214599706),(1268,69520097636370898410143791),(1269,8412584591307564245134),(1270,68915892971992665942253714),(1271,76473745663680668939780263),(1272,8412526042313250930856),(1273,846779546095444138),(1274,846779546095444141),(1275,76473413397078220452782240),(1276,9335169527061367193780),(1277,102816283992218),(1278,1067455927970799786),(1279,1094503917571063974),(1280,1094503917638443174),(1281,102816753819818),(1282,101716571013289),(1283,76473487157030168680571050),(1284,14832787602),(1285,6862977020473640075402),(1286,1139539913509134509),(1287,842269349196808334),(1288,102265051127866),(1289,73450877464594764864536748),(1290,8412557569709195894923),(1291,1058448729185837225),(1292,1139547611231781052),(1293,9335151511563211866284),(1294,626471413208682846405227020459),(1295,9187577558973266985127),(1296,1058470170803527855),(1297,1121502421899878560),(1298,1139542662825058485),(1299,544997683828563985),(1300,4929190091171683443325426868633745),(1301,96768768532615),(1302,1040432681274704047),(1303,53332421484570),(1304,1085496717980590253),(1305,12684107824),(1306,842259452384034902),(1307,134702725259445),(1308,130303873360038),(1309,8633913992795529773222),(1310,1053944579802652841),(1311,544997684567400496),(1312,4464621031976145002543),(1313,134705611301043),(1314,1139516821147680944),(1315,8966144564796388343986),(1316,1121528814205984944),(1317,1139547610761617589),(1318,70729060363004822636822699),(1319,9335174003719671251113),(1320,9187577554575019221164),(1321,132505178218652),(1322,623996742129952889802278699058),(1323,1085497264380846236),(1324,1139544860908757149),(1325,486447590205251631),(1326,1094503917571219657),(1327,1121523315976298665),(1328,9187528014429429596364),(1329,9187564022332975931565),(1330,9298280541963685331113),(1331,1121502422369714342),(1332,517972787932479526),(1333,69520355917831526730317998),(1334,1103514962096447634),(1335,2031705),(1336,1121515066753458342),(1337,10470252679),(1338,128649974718551),(1339,133048558100567),(1340,1139516820946280621),(1341,8929061902373466046630),(1342,70729060363004822636822666),(1343,128104850071694),(1344,9150454358104572559533),(1345,15570763865),(1346,2040037),(1347,846779546028138630),(1348,1139547611231748280),(1349,128657693171867),(1350,563013731270271005),(1351,9150454358654328373421),(1352,481917598943272977),(1353,8744810635517526139046),(1354,869298094457921712),(1355,564558995521729838427049132200),(1356,7121276478999942758446),(1357,599232499111769452597506064552),(1358,16175112368),(1359,614091105974070521880817033383),(1360,101167351849095),(1361,75264635363083714307678375),(1362,75264635363083714307678358),(1363,9150666051479267508390),(1364,134156727894237),(1365,6899861494274374975636),(1366,1121523863249158325),(1367,1094475876803190950),(1368,20771215915288153484462613428554760226),(1369,9298240006267967209642),(1370,1116991675178483832),(1371,133047350132758),(1372,1135040155125456982),(1373,96218073235599),(1374,1058449279075877039),(1375,85772310077578),(1376,121506840666256),(1377,7674638264414590042248),(1378,8412557571359201657000),(1379,68915893012529460567990440),(1380,9298280542513239957673),(1381,69520909383212927013707910),(1382,76471679376112044857458838),(1383,66497856779740531735527564),(1384,9298244509318174343337),(1385,127008761127081),(1386,522480785270988887),(1387,73450729886136926427553966),(1388,9298244509318174482601),(1389,869297544769167533),(1390,9298249016208954138736),(1391,7121289990348647784615),(1392,869298094524981417),(1393,1121502422705234089),(1394,914334090999971996),(1395,544999334170386488),(1396,68915671624569631903293594),(1397,1094478076094881946),(1398,68915893003520062491336849),(1399,842273747041968275),(1400,1094477526137757831),(1401,68915671629080378624761991),(1402,153824247165813226898073070772647151149090),(1403,136903225057464),(1404,9298262511619103187123),(1405,824254950485975175),(1406,846779546565165203),(1407,9298240006267967250602),(1408,6973711527561804357718),(1409,1040432681274720431),(1410,69823878640316744065187990),(1411,102265050841115),(1412,8671010152272834715817),(1413,9298280542513306992820),(1414,9298276038914215903288),(1415,391843957598109721),(1416,544983387358937113),(1417,1139513522210095258),(1418,846779546028318867),(1419,1116994968679555130),(1420,468430992672481327),(1421,828762948898177171),(1422,132506721845393),(1423,10469466126),(1424,136123914136696357036982884273683326713862),(1425,1139544311555645621),(1426,97318255058982),(1427,62126769537071),(1428,1067478468093370536),(1429,6442934294),(1430,14942159963120948363279),(1431,16711983320),(1432,56826413437437686773571754),(1433,1099011913835569335),(1434,9335115454173991379099),(1435,9335043396577268531256),(1436,9298244509318241558704),(1437,1490970),(1438,1067480117562171565),(1439,9150666051479267508263),(1440,1135035756072149085),(1441,792729753027199111),(1442,1094498966815826066),(1443,58829979664395),(1444,1026919682966642856),(1445,810745251450986582),(1446,123315045737123898500644930),(1447,9150449851749722759228),(1448,68915893003518413156712602),(1449,74962256293718159898493070),(1450,9298248950786871181368),(1451,136347227177016),(1452,127008761061545),(1453,47283362521136),(1454,9335151511563211907253),(1455,8633913992245169700999),(1456,623994928667409407835588321330),(1457,563012083009781808),(1458,1121530463808970936),(1459,12214558779),(1460,9187573052624927580329),(1461,1094500065857601704),(1462,623997044324487282614945054891),(1463,563012083009732650),(1464,1085466478122491990),(1465,788210208736362582),(1466,50031806079026),(1467,133605830836370),(1468,100059316674598),(1469,100066765766711),(1470,1085473625686270112),(1471,1040455770616176806),(1472,12483739734),(1473,68725987057750),(1474,96768768655375),(1475,1121529912375124149),(1476,563012082338586641),(1477,68725718564893),(1478,68723436568605),(1479,101708516966422),(1480,7121289987599868624982),(1481,1085473625216540847),(1482,9335137998015349260457),(1483,76472970675220451356410024),(1484,1040455770549117094),(1485,133605830926517),(1486,8597218666330316988586),(1487,8670884046535197343878),(1488,9335147007963584495797),(1489,869297544030847121),(1490,9335133493863080362101),(1491,846779546229506194),(1492,1139543212648267893),(1493,1139547611231649980),(1494,136347025940497),(1495,12214517786),(1496,16644808801),(1497,1139547611298496696),(1498,648580475258634326),(1499,563012080190840879),(1500,1053939631262097546),(1501,1121502422705283232),(1502,563013731606028348),(1503,9335174032310597877969),(1504,9335174031210683621558),(1505,508954041255387183),(1506,1139547607540367541),(1507,1139543212648169648),(1508,105565330784313),(1509,114910777696422),(1510,1121498024323154006),(1511,9187564044322738634838),(1512,129206173704365),(1513,1085466478122246230),(1514,139104060121269),(1515,131948912320601),(1516,828762948562706598),(1517,4243233078744281964594),(1518,8855139796093801996316),(1519,9335137998564903846064),(1520,15704342617),(1521,1237018),(1522,3154296849),(1523,102265051103254),(1524,138548934877272),(1525,102261091672122),(1526,837748699420811286),(1527,85768417255452),(1528,53332354474071),(1529,1121502421832769696),(1530,133048558084122),(1531,9298276038908578627644),(1532,837755302262030383),(1533,1134992877669023791),(1534,7121294487350735511648),(1535,548886),(1536,842273747645841542),(1537,74962256293718160435437736),(1538,1116991675178483801),(1539,564558995411049376183882211500),(1540,6936818042713524265127),(1541,56826413432934087280435375),(1542,626472924439766858985140256943),(1543,4624854911611423452702424729747624),(1544,76471457997153916479946886),(1545,824255500577489065),(1546,1085468127255675049),(1547,16175112400),(1548,508966138500620335),(1549,918831641232777354),(1550,4612194984015327404061),(1551,76171182126805099477647425),(1552,72846414644858892733243558),(1553,50583642456123),(1554,136351656190000),(1555,9187573055923462799541),(1556,9187451394952520015932),(1557,1121528812863414441),(1558,50031470288921),(1559,8486322008206566809616),(1560,73450656103665879947215002),(1561,8965964399369407144070),(1562,842269349062525062),(1563,842269348994752568),(1564,8855473083357954695207),(1565,76473524266697145997189292),(1566,76473745663680668939722921),(1567,56524034381555443589898378),(1568,1035927981128999055),(1569,75264044855604722401665196),(1570,8486321976320796778510),(1571,79170608947215),(1572,3800475183381536366614),(1573,3959660558),(1574,8929061901823307538601),(1575,1237131),(1576,6604722601792438943887),(1577,16617236416925606785221221818539524102),(1578,824254950485975186),(1579,105565397712943),(1580,517964540790104090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2048830,get4 s2048830 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2048830 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x277e27889df0ab5 0x11a262dc23b051d 0x9ec2eb4c5d8806 0x31862cb85bf18bf) (w 0x318e2cb8bd50b7d 0x319600f896d0d45 0x26ce00580071365 0x2a463258a910ea1)) (q (w 0x25ba633c4030e85 0x13c44a54c699406 0x31b62da85d498d7 0x31be33380bf0dbd) (w 0x29ea38bc0f90e2d 0x25f424d4a7b8b6a 0x25f627888011222 0x1c298809701e5))) (q (q (w 0x954098800d0016 0x12dc2cb83ed02f2 0x23e48b808f12fa 0x31ac2cb88590d3d) (w 0x15542e085bb0a66 0x77419d40978ab6 0x27c445984bf0a06 0x1d942df8499054a)) (q (w 0x181c1b287fd0b2a 0x4c4319875d0d3e 0x14cc29885250aa2 0x13bc2698c170a32) (w 0xcea079c09709e2 0x116c25f85650512 0x134c2df8579129a 0x1ff43b284990d3e)))) (q (q (q (w 0x215c003862b0c66 0x2c00688df0262 0xb5c29f8c1709e2 0x25c278869f0c0e) (w 0x2e079855903fa 0xbd45fc87b50e01 0x98c1d0805b00ce 0xf244768acb05e6)) (q (w 0x28642ca83650742 0x3416b85be801b 0x740e8822903fa 0x28642528857042e) (w 0x25409a8559038e 0x25c27780f30016 0x2a2c565400d982e 0x1ed437882f3128e))) (q (q (w 0x34322871300d6 0x25c2778135003a 0x215c10b822903fa 0x71c04a8a19094a) (w 0x3607985590016 0x260c50c8a7b0ba9 0x1b7202dc55911c2 0x4d637486ff13b2)) (q (w 0x16541b283b706e9 0x4d403385d50bb2 0x740fe84ef182e 0x85c04b800d00b6) (w 0x25450c84a510ae 0x3cc2ac800b038e 0x25c006805b140e 0x28642ac8217038e))))) (q (q (q (q (w 0x36079800b012a 0x25bc00e855d1229 0x15640e382170452 0x3cc00580951432) (w 0x254636869680b7 0x17644768a72826b 0x16c09a826305e6 0x71c50c800d000a)) (q (w 0x3cc2ac800b012a 0x2e04b84ef182e 0x360028a7304c1 0x7e402dc55d0859) (w 0x15d400681731276 0x14942a889bd0946 0x305c4b68a4b11da 0x4fc04b84f109de))) (q (q (w 0x16fc161827b04e6 0x190a006c00b0b2e 0x1ac2e8813700ba 0x46408a80ad00ce) (w 0x23b420f801d01e2 0x3184610855d0196 0x9cc2788173072a 0x165c2df82c304fa)) (q (w 0x14c41b285510016 0x149460b809709de 0x17445f6405d801a 0x47c03281150042) (w 0x2e742ae88ed003a 0x25c2778c1718c2 0x6e42cb85bf0586 0xc005813f001a)))) (q (q (q (w 0x14c4292855100ba 0x23c04b800b18c6 0x2674035801c8017 0x1c2c342864510d2) (w 0xf541fa891b0d3e 0x2f541de85d311da 0x228c2df88cf054a 0xfc459783ed0b2a)) (q (w 0x1be431b868a801b 0xca41f640218e1a 0x204c08a405d87e2 0x34005408f8926) (w 0x25625b8bbe801b 0xef204bc79b0e11 0x85c4fa40ad8a4a 0xb240ac8bd881e3))) (q (q (w 0x36623b80d881e7 0x7e209ac47711cd 0x1efc453417393d6 0x69c2f141dd866e) (w 0x9f61628ae084c3 0x2b6c13e8c0f068d 0xca60a1830d05eb 0x15621d0c3111289)) (q (w 0x81419c43b787ea 0x15d610883388793 0x1a8a2f1cc47022d 0x7d44af84c3124e) (w 0x2c02303c1af16e2 0x13a42ad462b8632 0x1a1613d8aac8c6f 0x146c39b831b1431)))))) (q (q (q (q (q (w 0x10f446e469f8a32 0x319440089df0dbb 0x1a8a374c9470b12 0x146c34f87371496) (w 0x84c4f9469f8a32 0x1442378c1a5061e 0xf6c0b945118596 0x1bc4351815d0c3e)) (q (w 0xc3c35146ff8e56 0x9042644701861a 0x3c2120c4ed1222 0x183417747138bee) (w 0x1cbc34f849704a6 0x2e0409d895d0942 0x7f430681f48f37 0x130c5938339003a))) (q (q (w 0xbe418686850e12 0x1284397869f0f36 0x2e0409d895d092e 0xa9c23f85828c1b) (w 0x83c4588c1f0b92 0xc6c34387370672 0x1a8c315869f0376 0x14fc2af86a10e52)) (q (w 0x83e39782f90b4a 0x7f4281819512bd 0x22ba23fc51b0672 0x11fc39b8a8907b6) (w 0x297c0ae861f092e 0x1cac397820f09da 0x160e37f870905f2 0x2f040d782611565)))) (q (q (q (w 0x2e0437085830942 0x522130c60d0a7e 0x162c12086a303aa 0x1c220a4c4a113ba) (w 0x83e09c830f041e 0x90648886d90481 0x17222c1cb270e11 0x1cdc2bc861f8a36)) (q (w 0xbe416683130b7a 0x83c35184ed0b06 0x98436381490e5e 0x18345c086e105f2) (w 0x1cdc2c48a1a8293 0x9062508240841f 0xc1c45b819f0a05 0x5dc28d847f060a))) (q (q (w 0x1cbc24b820f003a 0x2f0c00e8b6914be 0x4e429f82d50e52 0x5243708b810e12) (w 0x83e1f48726833f 0x8ac39788850c8e 0xd1c120873703fa 0x13b40cf82cd1512)) (q (w 0x30b4335419f8292 0x191c34c86870e4a 0x906442872707d2 0x15743e081e10521) (w 0x7f41a382a50cd6 0x98636386e10482 0x1f1417980d3175d 0x1cbc13087370b12))))) (q (q (q (q (w 0x67c35181491702 0x16d412f42618c1a 0x5b4177898315fe 0x12845e081ab13ba) (w 0x169429f8b8104c2 0x18340cf86a30292 0x15bc2c58a6084bf 0x12840d589dd02da)) (q (w 0x1524311839c84c3 0xcec18282ad0bce 0xc161038885164e 0xb3c183c5890f6d) (w 0xc1439b8bab059f 0x1c24130872f0d3e 0x1ca45c086c704be 0x12e439586e10d42))) (q (q (w 0x1a8c0dd81490b4a 0x221212fc60d033e 0x28643978737041e 0x74c32387ff041f) (w 0x69448281fd042a 0x1a8c12f8c31162a 0x1cac3068149033e 0x169c49b41499702)) (q (w 0x1524392847111ea 0x67e39787270a36 0xdda12fcb4f0e11 0x7432386870db6) (w 0x1f7c10382111162 0x7f40a48b810e12 0xc165d6872684c3 0x29bc1bbc8eb0d0d)))) (q (q (q (w 0xd2c18286470236 0x1c9c0fe814904c2 0xbe4483825e84c3 0x2e040cf872704c2) (w 0x1cdc39781490e6a 0x97e2ae8118833f 0x1a8c0ae805b02e5 0xc4c39586f11742)) (q (w 0x71c54042619702 0x137411d88fd1276 0x1cd4370866b056a 0x5241308b810626) (w 0x5120cfc53f033e 0x1c2439a872714de 0x67e0a4819f0fbe 0x1a8c5698b591489))) (q (q (w 0x9862508a0d1646 0x1084182c0a90815 0x94c5cd82f10aee 0x1cdc4ac8726873b) (w 0x182c384426184c2 0x52439a86e104c2 0x5263638b81033e 0x9860ea81d31579)) (q (w 0x1a8c0ae8b7f12bd 0x5240d787ff04c2 0x2e040cf84a1073a 0x67e3ef8c368293) (w 0x274c61d82618e12 0x14fc5c081af1566 0x1c243ef833a8817 0x10f43d887268843))))))) (q (q (q (q (q (q (w 0x62c32384210b82 0x7f45a58219030e 0x15be5ad86e088ff 0x18bc24945778e12) (w 0x1c9c46680450922 0x1ca42d28577041a 0x5dc2af871b0d42 0x191a022c7090a36)) (q (w 0x84417386871452 0x214c61b88b105da 0x11439a87df0b46 0x2e0439586e10e12) (w 0x157414740458e6e 0x1b84106c347054a 0x169e48387268b07 0x11fc11d8b810b06))) (q (q (w 0x15e441e45838e6e 0x160c2d1857115c6 0x1cb439b851b008a 0x4e4205872f08fe) (w 0x1160a48b81073a 0x286c39a857915cd 0x29141898a4f054a 0x160e09c853f1702)) (q (w 0xb9c50289ef03e9 0x4e42c487fd1436 0x1c2410884208c17 0x16b417c8ba48423) (w 0x1cd43ef84d5066e 0x1142c187090c16 0x14fc09c840b08fe 0x2e041ce81490e5a)))) (q (q (q (w 0x1c240d2819e808b 0xe7402286a30de2 0x31040fa419f9702 0x144c107440b83ee) (w 0x73c5a581d30c8e 0x6940cf840b03fa 0x2e041ce80450d46 0x2e2439340458292)) (q (w 0x290c39289d50e6e 0x73c10a82ef0c8e 0x67e5c084a3035e 0xc34107c3390e11) (w 0x6bc12982ef05f2 0x67c35142159702 0x11fe17c8842833f 0x8442de856d05de))) (q (q (w 0x281410c818b0e12 0x8545a58647033e 0x128c0d786e103fa 0x67e5c08149008a) (w 0x70406981350e49 0x8460d789f305f2 0x7041088a350d0d 0x135439a8a1f0ada)) (q (w 0x125c396853f097e 0x128c0d781f5028e 0x30ec4f782608383 0x60c29f81c10e6e) (w 0x102c09c81f502b6 0x11425181af033e 0x5d2022c1491702 0x1574302402b8056))))) (q (q (q (q (w 0xd2408d815b8d0e 0x67e5c0822b0e02 0x2e040cf834502b5 0x56c5e1870882b7) (w 0x56e3638c470dc2 0x1c920cfc55f110d 0xabc416415b82b6 0x56c12f41c18cd6)) (q (w 0x1b1c623825e82b7 0x1b1c1aa815a8423 0x4540698834842b 0x2e8c11586a304c3) (w 0x1c242ae83130696 0xd165c0815b042a 0xd1408d86050d0d 0x84410a87090aba))) (q (q (w 0x286463442118e4a 0x1b8210ac1c703a6 0x56c152834596f2 0x182e3d188aa8b07) (w 0x524399815b054a 0x183610887370e5a 0x78636381e104bd 0x237c0d582410e5d)) (q (w 0x183439a82cd0596 0x1cb40a481e118d2 0x1b1c39586e1029a 0x2e04108873702b6) (w 0x182c39941e18b06 0x160c0a6872d0292 0xcfc3808a230e6a 0x1b845c081e1067a)))) (q (q (q (w 0x1cdc0ad82a50d8e 0x1ebc38441498422 0x1b1c0ad82a50292 0x56e0d78c368293) (w 0x1b840f0cbc916f1 0x5a60b485f88423 0xfa43d885a90e69 0x87c35186470b2e)) (q (w 0x291450d81fd0432 0xa9456d853f0626 0x87c4dd88848483 0x1cdc483834703fa) (w 0x1c9c152872f0482 0x8445c08149068a 0x11602281488483 0x1c045598b090949))) (q (q (w 0x97e37881af0626 0x1e42fa882711e5 0x5a451a87d115ca 0x14fc55988491306) (w 0x2acc25286f1035e 0x11412f81af0de2 0x2e0429f81490482 0x20a41ee41698422)) (q (w 0x87c29084c7137a 0xbbc5c880fd13e6 0x1eec28481af1092 0x14fc4b48ae50a2e) (w 0x2e4442480fd1306 0x145a1a2c1af05de 0x3f41a284a515ca 0x2e4413c816911ae)))))) (q (q (q (q (q (w 0x97c42482ef12de 0x84412081af008a 0x1165c081490a7e 0x260c02785f90fa1) (w 0x14840fa87e51092 0x5240ed82d5035e 0x5a602281471702 0x832108c0d31675)) (q (w 0x1cac3708c310432 0x52410882f10476 0x2b8c46f420d9702 0x69450d82790252) (w 0x132c41a89a88483 0xbcc0d28ae30d46 0x177c22e872484bf 0x1cb412f87350c32))) (q (q (w 0x146c28185050932 0x1ccc24d82410e6e 0xbcc11d8195041a 0x14fc395821105e2) (w 0x1140a38b810292 0x1cda022c1690e5e 0x5a439783130b4e 0x1b82022cb81008a)) (q (w 0x526022870908fe 0x18b450d81bb0bdd 0x170c2b284110af2 0x71609f81c482d3) (w 0x2632022c0451791 0x2e04370855d089a 0x1160a480450cd6 0x7e42ad83d30999)))) (q (q (q (w 0x1a8c5b884e902ba 0xc5c46085d48293 0x90642986e0841b 0x27e212fc1af10ad) (w 0x22f42d8434597aa 0x113639387a3092a 0xc4c1108347054a 0x1cc4120870908bb)) (q (w 0x1cc2120cb81008a 0x11765c0804508ba 0x11fe24e83d10ab5 0xef40fb82eb12f5) (w 0x27ca24ec54f07aa 0x5241ee831703e2 0x15642988533074a 0x11fc26484e7093a))) (q (q (w 0x97c3958b9902ba 0x2e040228731102a 0x11fe12081fd0b4a 0x654281851917bd) (w 0x126419b8c3705f2 0x1c243ef847f0e5a 0x169412081fd08ba 0x97c39787330e56)) (q (w 0x9065c080450e62 0x14645258bcf0aad 0x11760ca81a50a06 0x1b8422e883f186d) (w 0x1cc421a87091702 0x7f45ad445d808a 0x1cb424c845d08ff 0x10d4384872f0dc2))))) (q (q (q (q (w 0x115a22ec0450e62 0x165c48b83870846 0x1c4c2648c650d46 0x10d422e8a5f09ca) (w 0x1ccc12f82410e6a 0x90602287311702 0xb2c3d289b50e11 0xf4c0fb425f827e)) (q (w 0x2dc40a488b9034a 0x52639a84e50992 0x16f40a4825f0cd5 0x52212fc73509ca) (w 0x30240a7414984fe 0x17c409f828104f2 0x2e0412f814913ae 0x139426582410dc2))) (q (q (w 0x52602287310e6a 0x1a8c50188c116c9 0x297c0a48a31035e 0x2e0402287310e6a) (w 0x97e3ef85ac8293 0x134c2a889f30e02 0x169402287311702 0x145c1eb84c887a7)) (q (w 0x108222ecb81035e 0x16940fe849d8442 0x1172264c0450e62 0x144c264895f07a6) (w 0x1e921e9cb81035e 0x97a228c55708a2 0x257c228870109a6 0x1cc45c084c913e6)))) (q (q (q (w 0x11761e985a5008a 0x16b212fc5a504bd 0x97c38087fb054a 0x132456887a509a6) (w 0x2ae41e9845d034a 0x1143988b810292 0x66c3d241498482 0x66e11081af034a)) (q (w 0x4e42ad83cf0f49 0x8842058b9d03ee 0xf4c431819a87a7 0x1143988b810dc2) (w 0x1e94269825e8337 0x1cc45c081af034a 0x56c3d243d3808a 0xf4c2058b9d0272))) (q (q (w 0x1c2402287311702 0x214a0adc5a50fbe 0x66c384815b03fa 0x56e0a482410dc2) (w 0x1594311828906f5 0xcec19c82ad0d72 0x1a84394872f0932 0xf3c2ad419b8e5a)) (q (w 0x102c5ce81f714ca 0xab602287310513 0x1594271828b0231 0x66c24c84d3097e) (w 0x6bc0d2872f0f4a 0x1b84384847f055a 0x1143988b810e66 0x52439682410e6e)))))))) (q (q (q (q (q (q (q (w 0xd1a0cdc15b0e6a 0x6945328c430e02 0xa24110872b035e 0x1cd40cd82898442) (w 0x1143988b8102b6 0x2e020adc1490482 0x66e02287310512 0x15641ef84930e4d)) (q (w 0x126428185190b8a 0xab40ca81af0e5e 0x1cb402287311702 0x11fc39b857b0e6a) (w 0x15ec39a819b0e12 0x90439b814902b6 0x1cd20a4c7330dc2 0x2e2c2e5415b8992))) (q (q (w 0x27cc17c862b0d0e 0x4ec39b8ab902b6 0x280c4608b650e6a 0x11439884a50c0e) (w 0x2e040a4849b035e 0x56c292820c82b7 0x126c2528607035e 0x1143988b810292)) (q (w 0xbe40fe820e8293 0x25bc5ca88b502b7 0x12941068a070d46 0x1cc424d85251702) (w 0x8cc49e419b808a 0x1f7c44f83bd12b6 0x1c2439586a30b2e 0x14942ea85d90852)))) (q (q (q (w 0x25f2106c0450e62 0x14942ec89f90f1e 0x129427487c70276 0x1c243958a330936) (w 0xc5c106420f83fa 0x2e52106cb810d46 0x1cc40a4820d041e 0x66c0d584a5008a)) (q (w 0x2c4a0cdc49b1702 0x291413c82311582 0x1eec1a2834913f2 0x66c21a831311d2) (w 0x1cc424d8b810a4a 0xad42d7419b808a 0x8ce3358a6f041f 0x1b8412a87351572))) (q (q (w 0x66c25280450e62 0x1cd455c85648483 0xbbc4608b650476 0x114398850b18d2) (w 0x126c25284970e66 0x8ca12acb810336 0x34c2f142338b4a 0x8ce55c82328513)) (q (w 0xb2c52881b513ad 0x8cc39a84e506ba 0x1b8409f82550482 0x66c25280450e62) (w 0x142c45a86a2836b 0x1cc40da896f0356 0x2e0424d84a5008a 0x1cd455c85c8836b))))) (q (q (q (q (w 0x1c0445a8ac90a32 0x1cc45c081b505f2 0x66c39b84a5008a 0x17345c18726836b) (w 0x8ce17c87370a32 0x9065b285f113ad 0x29242fb8bd31062 0xac419b42558e6a)) (q (w 0x129417c823304aa 0x1e8c2d742338e12 0x6d438486e10562 0x25ba12ac19b1572) (w 0x25bc5c0428b8a16 0x142c4188a48855b 0x8cc24d82ad0356 0x2e043708149036a))) (q (q (w 0x66c12a87350482 0xab60228731094a 0xab45e9828b1491 0x6d4119849b094a) (w 0x11439881490336 0x95439a8b810dc2 0xa2e0fe856e8467 0x15da12ac2550e69)) (q (w 0xf8c48b41b5836a 0x53c1ef827f0e4e 0x13940da81fd0ab6 0x66c119813f04aa) (w 0x66e0228731094a 0xb7c384843514dd 0x1a1c18e805d0e6a 0x1cac23884730e6e)))) (q (q (q (w 0x1c9439383f50c8e 0x1b845c08493092a 0x1c9c1ef81490d8e 0x1cd202ec0450e62) (w 0xd1c15282cb16aa 0x20f20dac6a30e02 0x63c39a83471572 0x1cdc26981b509e2)) (q (w 0x8ce55c825e836b 0x6d628c85510369 0x31a40c78a4d05a1 0x167421a855b148a) (w 0x7f42bb42558626 0x114398855b04bf 0x311c62242ad80ba 0x66c0a486c702da))) (q (q (w 0x7f415684e1045a 0x17402287310ab6 0x15442268734855b 0x17438487df113e) (w 0x11439882ad09ca 0x1cd42698b5486bb 0x1c041a382a509ca 0x11439882ad09d2)) (q (w 0x149412a437b9702 0x1cc45c0855906f6 0x95602e8149008a 0x16b21bdc59b0f75) (w 0x2ae41dec735093e 0x89c2a886a306f6 0x1b845c0835d04aa 0x139439a84e909a6)))))) (q (q (q (q (q (w 0xd760228731055a 0xef42bc87bb1571 0x1b845c082550aa2 0xab4272873509a6) (w 0x8ca12ac0450e62 0x1c243ef889f0a62 0x1cd41ae836504aa 0x1cc439584e709ca)) (q (w 0xab4269805d008a 0x1ccc3eb872e84ab 0x2f1c592885686bb 0x7a40d1811686f7) (w 0x1b0c06081148347 0x17fc0d1806f165a 0x1a8c13286cd0d82 0x7f40ff85590a52))) (q (q (w 0x8cc39a84f10ade 0x1c6c35087290e12 0x1c9427f8b8105aa 0xab4269835d06f6) (w 0x95439686e1029a 0x524363819b00ba 0x6d2060c0450e62 0x2c9428941a38a52)) (q (w 0xdec06081a30ab2 0x954396814d06ba 0x2e0402e82ad09a6 0x1b1c02287310dc2) (w 0x18f202ec19b0292 0x2f5450188350a4a 0x1c9c53788668183 0x1a8c1168347054a)))) (q (q (q (w 0x10d439a8b810626 0x1b4a0a4c0450e62 0x1cc40cdc4351056 0x33450441a3808a) (w 0x16440dac87b0ae6 0xc4c0d1814904a6 0x15ca0a4cb8100ba 0x68e06682531412)) (q (w 0x6b43e8807b1685 0x68c3518b7113e6 0x2d5a0d1c5d7019a 0x1743ef81a30af2) (w 0x11439881491702 0x228c3c789de8347 0x1a8c504899283d3 0x16245d580cd03d2))) (q (q (w 0x114398872b0346 0x1c9a0d1cb8100ba 0x1cac27881e90dd2 0x114398805d169e) (w 0x52438482f91702 0x8cc2c48b4e8467 0x68c17c83170d46 0x524384805d1702)) (q (w 0x256c16f86468347 0x156a119c72b113e 0xcec32381fd12b6 0x9561b284f305be) (w 0x1cd43ef82330a62 0x1cac37085890b1e 0x1c2402e80450e62 0xab60d186c70292))))) (q (q (q (q (w 0x175c1e1872b04a9 0x226a12ac6c70baa 0xf7c0fe828d0c6e 0x15cc11d849310a6) (w 0x11ac12a841f0e4e 0x1cd212ac6c70bae 0x9520f4c72b03d2 0x246c2eb81e90562)) (q (w 0x1b84022873100ba 0x2a220f4c1490e12 0x7a415287df09e2 0x11439886a3055a) (w 0x7a60d1814900ba 0x834589863d05dd 0x7a409d8253062e 0x68c0a48b8100ba))) (q (q (w 0x1cd43ef82328347 0x3c450c858f0d8e 0x68c18d8533132a 0x17402287310dc2) (w 0x5260a487091702 0x2d3a0d1c41f0609 0x1c24022873109e2 0x1c24458873683d3)) (q (w 0x7a441f862b0d0e 0x2e040a486e10e12 0x29bc47541e985f2 0xc4427886870e4e) (w 0x52439b81e90e02 0x7a65c080450e62 0xd1c2ae826105a1 0xa3a106c1e91702)))) (q (q (q (w 0x1b3408a81190132 0x1ca42ae8417184a 0x1cdc370871b0d42 0x1f7c38487350292) (w 0x7e403381168133 0x34c29d839d0986 0x27cc61881af0d46 0x83404c801d01e2)) (q (w 0x1cc40a4805d0e56 0x8360f48b81008a 0xf4c2bc80cd16e5 0x27cc3fd81ad14fe) (w 0x7a45c0814900ba 0x63c02287310e6a 0xac45bc4233841a 0x8cc36386e1029a))) (q (q (w 0x1cc4274872d0e6a 0x63c1a38709008a 0x762106c1e9041a 0x6ac294823d0782) (w 0x16342c586a306ca 0x125c25f41d98e56 0x1740ec89dd0467 0x13c40f484d31702)) (q (w 0x1b840a6873109de 0x766022820d1006 0xa944e1883f0e11 0x1b842b8823b051a) (w 0x1745c0895d0d46 0x8f6022873109e2 0x8f42da89c303c1 0x764251895d0d46))))))) (q (q (q (q (q (q (w 0x2e0402e86e1029a 0x200c39884e509e2 0x25720ecc045041a 0x3c455e86a30946) (w 0x13c427281d9003a 0x1740228731041a 0x128a078c1e91702 0x94c4ae82ef035e)) (q (w 0x8cc4ae41d996e2 0x191c0e0870883c3 0x7843518bd3044e 0x200c0ec86c7029a) (w 0x2e0402e86e109ca 0x3c40c581e909a6 0xe720e0c0450e62 0x6543d4872d0942))) (q (q (w 0x1a8c12982ef1276 0x1b840ed8099044e 0x2e04022873100ba 0x3c40c581fd03d2) (w 0x127400e40998382 0x3c40fe81c10132 0x1cd204cc0450e62 0x33446840f190a6)) (q (w 0x1084613858d1326 0x1cc45b8822103fa 0x28cc5c0805d008a 0x1cc4110870903fa) (w 0x8840ad41c1808a 0x3c20adc0450e62 0x1c240e0815b03b2 0x11439886e10442)))) (q (q (q (w 0x3c60fe8b8100ba 0x89c3808a130d45 0x1cc41458709045a 0x3c45c0805d008a) (w 0x1cb4250816c82b7 0x94c17781950f52 0x8b411387010d46 0x114398805d0dc2)) (q (w 0x1b1c0fe80991702 0x3c612f815b01e2 0xa4a0adcc4703cd 0x8ec370814d0aba) (w 0x11458e87308383 0x56a0ecc0f10132 0x5340ec8647040a 0x1cc20a6c7090dc2))) (q (q (w 0x56e04c804509c2 0x11f434382890b25 0x56c2ad83df0926 0x1cc40a48737029a) (w 0x3c404c8b81008a 0x1e920a6c1c10e4e 0x4ec09f816d0942 0x12841c28a4682b7)) (q (w 0x7344fe41c18f32 0x1cac0e087a503b3 0x7062ad8557077e 0x7340ea828905e5) (w 0x11439885571702 0x78603e80f10132 0x58c1e588db0a2d 0x7843d287990942))))) (q (q (q (q (w 0x155c1df8b810382 0x534396815b0ab6 0x52404c80f103b6 0x176022873100ba) (w 0x1cc402e8b1d0c8d 0x1760788099008a 0x7da0a6c24b08a1 0x2640a681af00b6)) (q (w 0x1b1c07880450e62 0x1160a48b8100ba 0x16e21f84430c1d 0x2d2202ec2dd0dc5) (w 0x2661a58349030e 0x124a078c4470929 0x9bc41c414988fa 0x33c0be8013037e))) (q (q (w 0x464068833b0126 0x24e2bd85c68027 0x15942bc85b313e5 0x15c28b87770932) (w 0x187411d877b094a 0x1dbc4c182ef0f5a 0x15e0b2868102ce 0x1df415f888d0e61)) (q (w 0x54c0e285790e2a 0x7ac46f86791436 0x1d8402b81af034a 0xc6c202405782b2) (w 0x15e0ac8057062e 0x2b14202827b053d 0x22c20a6c1590ec2 0x1dfc174829f054a)))) (q (q (q (w 0x1a3c187871500ae 0x29520adc14d0632 0xa9414f823b11c6 0x129428982f9066e) (w 0x72438a815b106e 0x59c0a6830f03aa 0x594340414d80ae 0x3b430e415b829a)) (q (w 0x53458a40eb81d6 0x84c406871481db 0x69434787d503fa 0x1c540fe880c82c7) (w 0x1a3c3b082f513e6 0x18740278163034a 0x5940ad80eb01da 0x3b602b877f029a))) (q (q (w 0x3343be8add1519 0xb0413f82c30e2a 0x11dc095868f0efe 0x10143fa861d0e86) (w 0x5643b080ed158a 0x1a3c0a680570efe 0x15e0b2815b01d6 0xa82075cadf15f9)) (q (w 0xcec38a40ed80ae 0x1d840fa81fd13da 0xa8c12682a50012 0x2602b81ad01da) (w 0x27b45ec86f1180d 0x1d8402b824d04ae 0xa9443f81f4829b 0x53438a80ed00ae)))))) (q (q (q (q (q (w 0x9c41d681c282b7 0x140c28385c30aca 0x82c5b08499066e 0xb40bb833b0ede) (w 0x6943bb849b158a 0x194c0ad8195035e 0x1d8435988af00e6 0x1874126823b0ef6)) (q (w 0x53438a800904ae 0x22743be80ed054a 0x6942fc402d80ae 0x3b401682c9080a) (w 0x2412b861d049a 0x2894094400980ae 0x15c00482a2805b 0x4e00983368013))) (q (q (w 0x1c8408c8115007e 0x15e38a875f0d66 0x1ce02b844b0e61 0xb1400482a50166) (w 0x3b620286790efa 0x1df407682c100e5 0x19e400482a50166 0xb0c164840480e7)) (q (w 0x246c177407380e6 0x6940048297054a 0x3b6163871500e6 0xbbc076830f1111) (w 0x2414b8073034a 0x2cc4bb82f680e7 0xce438a40ed8012 0xa640fa81fd13da)))) (q (q (q (w 0x1d8417c80ed049a 0x30fa0a6c00915de 0x56e14c81fb009e 0xbca0b1c97705e5) (w 0x240a682ef02b6 0xafc4bd8b0c829b 0x1d8414e867902b2 0xbac173877d00e6)) (q (w 0x22a20adc14d0e2a 0x25440b386610946 0x26ca0bec1ad035e 0x1d840ad830d1032) (w 0x24039817d034a 0x7b45ec415b829a 0x534039815b03e2 0x240148a8682b7))) (q (q (w 0x1c5415f80568383 0x15e33c87310896 0xa7412b824d13da 0x1df4059876103f2) (w 0x56c0e0800900e6 0x187407580568383 0x2cc0ad81c102ca 0x2403981ad0efa)) (q (w 0x2bbc30e4057829a 0x1cc0048af102fa 0x12640b48b0a829b 0x1dbc0bb8a7f04d2) (w 0xcec11d824d05ce 0xa742688ac50672 0xa401881a503fa 0x1acc57d8a2b005e))))) (q (q (q (q (w 0x1cc00487610ebe 0x1dec24d80570b4a 0x319c2b1415b8eee 0x2a8c3b785790932) (w 0x56c4c0829d02ce 0x1dec02b80730012 0x5363988777029a 0x6bc5778afb0c39)) (q (w 0x53438a415b8012 0xa04202414d82b6 0xa740ac8aa301d6 0x2b6c00489810c3a) (w 0x7ca075c07300ae 0x2b144f68ae305ce 0xbc014829d049a 0x1d8456d80eb000a))) (q (q (w 0x53402b80730012 0x3ac0d6854281d7 0x73c21681f2829b 0x2cc3b0814d158a) (w 0xa7407581ad0012 0x6b40b1407380e6 0x3ac00480b300e6 0x3ac0d680ec80e7)) (q (w 0x2603980090532 0x1ce3a180e30e05 0x78a075c303147d 0x19341a640ed840e) (w 0x2a5a0a6c2c7135a 0xb04194415b958e 0x6941878b3082d3 0x13e20becadb0426)))) (q (q (q (w 0xe2c04541c18722 0x145a01bc365006e 0x1e520d8c3a30362 0x29c4b441c38172) (w 0x78603581e6814f 0x185a0f3c78f0981 0x2c2c27c835b0722 0x18ca0f4c24d04b2)) (q (w 0x26842ec41f3842e 0x18c3f381210fa6 0x2c2c212845706b2 0x62c10e85c10b7a) (w 0xb9c17681a50436 0xfdc0b98afb1692 0x93412b82590a42 0x20746008aa10532))) (q (q (w 0x219408c420b852e 0x192a10bc333041b 0x58a113c639125a 0x11ac17c85d90a1a) (w 0x2adc07484910672 0x7f400e8371074a 0x2bdc1ac8aa10326 0x47a116c391087a)) (q (w 0xbcc2ec808901fa 0x1845a481d303a2 0x2bb452242338636 0x472119c24d0466) (w 0x291448e8237166a 0x8f618d84350c06 0x2682125ca8b06e1 0x12f2125c24b1556))))))))) (q (q (q (q (q (q (q (q (w 0x48412585d912ee 0x283418d8233047a 0x129411680070467 0x9641c884cf1616) (w 0x8c55082990166 0x2bdc105881d0062 0x30041ad80b1052e 0x8ca116c24d04ae)) (q (w 0x13d42758007094a 0x8b42df85c115f2 0x8c55080b304b2 0xa5c57b820b103a) (w 0x95c600835b0162 0x2c9c3a14023849a 0x2c2ec845f05f2 0x15e457c81150ace))) (q (q (w 0xee41af84570b7e 0x11ac1ef83dd074a 0x124424a833301d2 0x2a84059823b156e) (w 0x300414b80230062 0x6dc46a400b84b2 0x13e45eb8139164e 0x3a408a800d01a6)) (q (w 0x1d3a116c43d0666 0x8b411a42339022 0x16fc2bc85650466 0x8ec005843d1506) (w 0xa5c011820b0166 0x92e1368744845b 0x109a116c259045a 0x9563aa873314ee)))) (q (q (q (w 0x124c2388bf11705 0x8cc1d283dd07be 0x15e457c856506be 0x8ec005843d0b7e) (w 0x9542e180311542 0x9646008297045a 0x1b400084368017 0x64758119022a)) (q (w 0x175c3a181570e15 0x167c2ca886110f6 0x55e40e874901ce 0x1254248847317b9) (w 0xf1c1e68189156e 0xb9c18e8517023e 0x21ec2eb85d3087a 0x167c2ca85bf10c2))) (q (q (w 0x129440e80e7141a 0x626496867e81cf 0x55c07385a10eb1 0x8c1058aa10166) (w 0x96400584a5052e 0x21cc00340e79802 0x24b433a415789e2 0x8b639f872d0e9e)) (q (w 0x2f5c1be851f1831 0x3a447a84930d2a 0x111c00040e988e2 0x633687250e72) (w 0x3a421e840d1115 0x15a2074c5c311ea 0x1c3420180ed1892 0x407487270ea6))))) (q (q (q (q (w 0xb9c1a3822d0f1a 0x62c5598bff032a 0x55c0f4813902ee 0x170c58584d304aa) (w 0xb5411d800b01ce 0x8c00880b3049a 0x30042528297103a 0x2e105801d04b2)) (q (w 0x25ac4a088ed01dd 0x1a94000874881cf 0x2fa2000c7450e3a 0x2adc08a80d315d2) (w 0xbe45de40e984b2 0x231a076c0d305e6 0x124c1ef83dd0732 0x3b611a847101da))) (q (q (w 0x3b43aa8ad50e4d 0x3a421e85bf0af2 0x2cc12c82d50002 0x20740188aa10022) (w 0x6ac0738297003a 0x13b424b849b0262 0x8c00584d1099e 0x95c12c881d0416)) (q (w 0xc414c8297049a 0x111c31c40019802 0x1ce44098c588017 0xccc41187550e4e) (w 0x96452283470622 0x22c0e581b68047 0x3a64d7870881cf 0x95c00080030191)))) (q (q (q (w 0x1d144dc874081db 0x82e11a8758836f 0x1c343a983f91831 0x9565eb8752845b) (w 0x1c2439b8c1d0d0d 0x6da12fc8030e5e 0xf720dbc5670806 0x124c464426d8782)) (q (w 0xf345e8825f011e 0x47c044808707be 0x18cc50a805f1046 0xc1ca84b909da) (w 0x2261038b62810f 0x23e33c86770cfe 0x1cdc39880890e5d 0x1d04044874284bf))) (q (q (w 0x23c12f892d0e92 0x21444e24089845a 0x1294044c0890366 0x93400e8c57010e) (w 0x8a043c4d304b2 0x21c163801d15da 0x61450a4023950a 0xb1c0a682a1023a)) (q (w 0x17f42618088810f 0x7462b84d30542 0x1e2c16b8a85010e 0x2a14043801d18ae) (w 0x21c0388022810f 0x8e076824d04b2 0xc02fc05f071d 0x2263c5833a810f)))))) (q (q (q (q (q (w 0x21fc044807100bd 0x285400e811f18ae 0x14d415282c90c66 0x96454280231616) (w 0x7a2011c003049a 0x150c40381fb052a 0x8e01181ad00f2 0x229414a881d1365)) (q (w 0x6b403c877503f6 0x9040b8405f849a 0xc2431d40718542 0x7f4043833717f6) (w 0x1c4152833b105a 0x9643198a15023e 0x315c00180ed049a 0x13c45854071803a))) (q (q (w 0x261417940798592 0x6a402783d5097a 0x2a1403c863300e2 0x964011805f134e) (w 0x2c144714023849a 0x18cc16480790542 0x13e076824d04b2 0x740b583330d55)) (q (w 0x298c4b180230542 0x95c12c82c701da 0x1ce202fc17d0272 0x1d543378727085e) (w 0x29bc00e833300e3 0x17e02f825902fa 0x1d5c3aa88ab0eb1 0x65a03cca6f0666)))) (q (q (q (w 0x80c2d685030afe 0x1e4408a80b7016a 0x19bc3a987510466 0x1c7c3ab874b0eaa) (w 0x34c553801d0666 0x273c1b185190936 0xa9414a82c7068a 0x16740be830f0272)) (q (w 0x8f44fc408784b2 0x21c4cb81d315da 0x50409c824d04b2 0x17e02f817d061e) (w 0x1b2436386cb05b9 0x2cc07682170dae 0xb141a38acd15da 0xc4c3f5863304fa))) (q (q (w 0x21e02f824d04b2 0x192c150806b11f5 0x1d3430d8aed0302 0xd1c02f824d0666) (w 0xfa460284948113 0x86402b874d001e 0x22400e82f5043e 0x15e1a3805f049a)) (q (w 0x88430d83331165 0x9341a3805710de 0x2ec393405780be 0x23e1998bf68113) (w 0xc4417c808704b2 0x2a7456340b5803a 0xb9c05a8221182a 0x1d6c3ed875c816b))))) (q (q (q (q (w 0x4c42cc8c031566 0x8ec31986bd0eca 0x2dc10c8c12816f 0x7205bc24d04b2) (w 0xc4405a80b7011e 0x96402b82f905ce 0x197a02bc08700be 0x186c55a86291076)) (q (w 0x96402b82a5058a 0x15e043805f049a 0x169416389bf009d 0x13e02f808700ae) (w 0x15e0b48159129d 0x266c0d980a3026d 0x15c4a7881b061a 0x17e16385a5137e))) (q (q (w 0xd64032842d006d 0xc4422b8c4f023a 0x23e42de8a6b0b16 0x6140b081811616) (w 0x1a5c0a6805f0276 0x1fbc02b829f0166 0x13c53385a5137e 0xccc407405f858e)) (q (w 0x21e3fb80a30d56 0x1a5c02b805f0626 0x299c4df87ef053e 0x17e02785a5058e) (w 0x13c34b8087053d 0x2fdc40988e6810f 0xccc3ac87391046 0xbe41898311003a)))) (q (q (q (w 0x1fbc02f8057010e 0x213202bc04f053a 0xbe4188868d08fa 0x50c25888cb0eca) (w 0x1eec3b5813d0fde 0x21e3b384b7096a 0x1b3c0438c0b068d 0x13c02b874d0666)) (q (w 0x88454e405780be 0x21c42a8760810f 0x115454c87c90eb6 0x1d9c3a686730666) (w 0x17c25881410966 0xbba043c057054a 0x5f40ad88df067a 0x2a62047c2c50582))) (q (q (w 0xb14160861b0666 0xa942af80788147 0x140a03cc05f00ae 0x1e43aa85a3092e) (w 0xccc3a8819507f2 0xc3c17781ab0582 0x13c043808f0146 0x46203cc05f00ae)) (q (w 0xec1e280670112 0x2684245811d14e6 0x27e42ec858f0da2 0x19bc0e381cd0baa) (w 0xb141608b510132 0x23c051830f05de 0x17c02b804f010e 0x130c5f1889c8113))))))) (q (q (q (q (q (q (w 0x15ec2d640b58b46 0x134c05a8755016f 0x1d6403c8557102e 0x34c15283330112) (w 0xc3c17781c7039a 0x2d4402f808f0146 0xb1402782c1010e 0xccc3ab407980ae)) (q (w 0x23c00e805f00f2 0x13e0278057010e 0x12442228bb50e61 0x2f540a987fb043e) (w 0x253a02bc5d908d6 0xa9443b405f94f2 0x175402b8a6f00be 0x2f6202bc7eb04fa))) (q (q (w 0x17e10c8159058a 0x1e64f8833d129d 0xc9c190805f06c2 0x1e202bc057064a) (w 0x12d4192832100be 0x3c513865e80f3 0x27c4110821f080a 0xa745d888d6801f)) (q (w 0x173c13340878582 0x474050809d050a 0x2264a6824f053e 0xd641df83b906e9) (w 0x21c0f7816702ca 0x12d413e800f02a6 0x2b3a047c05700f2 0x129428b8851009a)))) (q (q (q (w 0x1362eb85910506 0x173c14281010239 0x12940d8404d809a 0x23c29c804d04a2) (w 0x1fec0f5808902ce 0x54c10f808702ca 0x9f400788410582 0x3e02b8079096a)) (q (w 0x29bc1cb88ed166d 0x4741ea83db08b2 0x29e415284b50072 0x7340fb853309ee) (w 0x7dc03b87dd0426 0x28e459e81cd02ca 0x1e413e800f0426 0x24b439a400f80ae))) (q (q (w 0x3c33e80398e8e 0x1cd431a8746801f 0x13602787050cfa 0x15e02687a30921) (w 0x38c08a80bb0e6d 0x3c02b84710cfe 0x23d43834079803a 0x13c00e800f00f2)) (q (w 0x1e60278079162e 0x59c14a81a70e1d 0x50409f817303ee 0x2dbc3a140878426) (w 0x1d245a08559092e 0x5cc59e83d51732 0x69c0ca813f0282 0x2260b3821303ea))))) (q (q (q (q (w 0x21a41a683231575 0x23e10985ed058e 0x27643480671895 0x19c04e899d0ded) (w 0x2c7c34140a390d2 0xc8c43480670146 0x19b2051c213068e 0x2a7a05ac7251246)) (q (w 0x4060b981f7039a 0x23c0ed80790169 0x73454f8770823f 0x19c0b981f7010e) (w 0x28c1528a6f023e 0x13403c80570112 0x76c027808f001e 0x15e1098141027e))) (q (q (w 0xc8c1a3809d0d15 0x15c02786f90426 0x1e443d185b0810f 0x1ecc39c40898eae) (w 0x2240b3817300ce 0x4fc3a98087054a 0x13c02b86f90282 0x4fc0804087811e)) (q (w 0x1be2044c2130282 0x224033804f0f66 0x15c04780870e72 0x10c41108a5680af) (w 0x21e02b81db143e 0x1ce404380d917ed 0xa043ac868b1606 0xc8418f827500a6)))) (q (q (q (w 0x186c16086f905f2 0x22602b804f00be 0xa7c047c0b31655 0x272051c251013b) (w 0x1d5a04ec5d504f2 0x7ac4718ab301d6 0x1d6404782a1053e 0x1d4c3a784a5013a)) (q (w 0x26c204ec1fd0146 0x1fec54a809d011e 0x17c30d82c10112 0x22602786f900ae) (w 0x23e027808f0df1 0x2a543ab81fd147d 0x9d43a78753154a 0xa7c4d88b9304f2))) (q (q (w 0x17c30d82c1011e 0x22602b80890a32 0x7ac559876d14a9 0x3c02681fd043e) (w 0x9445528a95094a 0x8ec5c9827904ea 0x15c150829f1362 0x1922007c2c10112)) (q (w 0x1d0c26a854d07d2 0x76c02680790e7e 0x87c11081fd0112 0x95431f8a82809b) (w 0x3c4332408f892a 0x1c0c32186f507d2 0x19244d18646813b 0x23e04783e912ea)))))) (q (q (q (q (q (w 0x27404787950e85 0xb04044804f03fa 0x3c10f82210166 0xb041a0804d178a) (w 0x13c03c8be6811f 0xd1c18f808903b6 0xb0400780b3011e 0x21c2a78ac2813b)) (q (w 0x313c1af8065143e 0x13bc0868457023a 0x2743428a1f0f42 0xfdc007813b00ae) (w 0xd1c1408053063e 0xdc2043c2c1011e 0x129a047c4fd1042 0x1e8427584571052))) (q (q (w 0x2014268850f011e 0x31545508031104a 0x4ec02780c9189e 0x94413c82211636) (w 0x28b410f800f1606 0x3e160808702ce 0xa042c38a1f0099 0x10c41a6834900a6)) (q (w 0x76c0a182c1001e 0x2a144a7400f80ae 0x1360078057058e 0x76c03c805f0d4d) (w 0x3e007808900ae 0x3e007805f0099 0x19bc39387850d15 0x1e1c0f0404d8df2)))) (q (q (q (w 0x18d439340578c96 0x19bc37c873900bf 0x2cc356829e80f3 0x1e61998078810f) (w 0x268a044c23b16e9 0x20d446f408f88e2 0x310c1a3409d8306 0x28e0fb8ac7034a)) (q (w 0x252446b80fd15c9 0x1ec206cc31311fa 0x87c0e286410fc2 0x1b9437381f902e6) (w 0x4062c485b281d7 0x72043c0870229 0x3e027800f00f2 0x2272027c0ed0541))) (q (q (w 0x1fc2018c0330062 0x20dc0e4809d0262 0x264413d818304b2 0xce12c829f0546) (w 0x196431d844711d5 0x1cc203cc64b0c72 0x281a076c679114e 0x13c14e410d827e)) (q (w 0x47e0af82c9009f 0x3209bc4b51651 0x2a740f3414d886a 0x56e166857c82a7) (w 0x302092c1250341 0x73c10a40c1827e 0x5a61a98c5282cf 0x100201bc13d006d))))) (q (q (q (q (w 0x3ac375417d86a6 0x56e09c815a81d7 0xe920cbc4ed0945 0xc4c0da41a18772) (w 0xc6c18b8130834f 0x2e120d8c5d70353 0xc842a041b583fa 0xc4c3f58b96838b)) (q (w 0x5042c583ec83a7 0x2a6c0ea81cf0ab2 0x7862fb8139027e 0x14520f3c6d908ad) (w 0x7240f384a3079a 0x2a6c0ea81cf0ab2 0x16fc2fb8139027e 0x12fa0f0c4ef03c2))) (q (q (w 0x79e3a787550466 0x123c21e8c290469 0x79c0078c571046 0xbe400e804f028e) (w 0x4e42fb83191332 0x26640b884a502ae 0x15641ef81e1009e 0x7540e78141027e)) (q (w 0x55e26985f70272 0x55c0ea81cf0aad 0x1fb40a9889882af 0x4fc0ab831b1536) (w 0x7542fb81cf0272 0x73c1ea855882af 0x55c0e488a503aa 0x159c0db880882af)))) (q (q (q (w 0x6de22388f482e3 0x111c11a84710cd9 0x18ca0f0c4950926 0xad426e41e791ae) (w 0x7a6372866f0eae 0x1b9433781c30df1 0x60448442038e72 0x3c169894e842b)) (q (w 0x17e02f866e842f 0x2c60588121021d 0x43e5d581d51131 0x8b62ac818b0aa9) (w 0x94c18680cd174d 0x1a0c1848706847b 0x164452c42419016 0x7ce10e81f2849f))) (q (q (w 0x19f212fcc5103f5 0x10e2133c67f0866 0x3c022426f86ce 0x874293401f803e) (w 0x3de1be80f684fb 0xa0e18e8af11865 0x4f40a08c170471 0xa2e2e88b068513)) (q (w 0x1c2a14ac5891145 0x13a14bc66d055e 0x63c267429982c2 0x1dba0b0c16112a2) (w 0x1dec3a1877717b6 0x24c42b342ad8e62 0x317a160c40318b2 0x9ec43a42c584fe)))))))) (q (q (q (q (q (w 0x2eac3f68295165e 0x9ec0ea861a858f 0x9ee29786e483ab 0xb1a16fc3810835) (w 0xc3457542c7821e 0xbae186890a85d3 0xbac3198c3d149d 0xd9217ac589034e)) (q (w 0x1c3217bc7f914ba 0x243a181c00f105e 0xc16027829d0f6e 0xc0e00783030e11) (w 0x6a192c07b0c11 0xb4a194c20500d6 0xa840c68333849a 0x63600780350546))) (q (q (w 0xcf63a987930929 0x1d4c3a88233111d 0x1cbc45386768467 0xd765fa873286a7) (w 0x79a073cbb901cd 0x78432341e78fb2 0xf7c19d882d136e 0xd641c688ba86c3)) (q (w 0x2b5439443598006 0x12bc254873b0ec6 0x193c5ed865086c7 0xe640698c5c86cf) (w 0x2ada1bac51705e6 0xd9c324437b892a 0x7441686470caa 0x126c203887f09ae)))) (q (q (q (w 0xa8c44e82a50476 0x19221b3c3030542 0x271a113c647044e 0x89c00e820500d6) (w 0xc0c1b381650703 0x25c41b0855886cf 0xc641778bb9039a 0x22bc4fd801d157e)) (q (w 0x13c15282c3000e 0xd9c014802f0002 0x2a1408f80030606 0xbc152804e8003) (w 0xa63e183810676 0x17e40fc81a50471 0xa4007807b02ca 0x6181811f0002))) (q (q (w 0x5844448a7d042d 0x101c259849b15e2 0xc007837312a6 0x2f9405989c68053) (w 0x74113820500d6 0x7ca0b0c303005f 0x1ec41ef80090512 0x934007822706f6)) (q (w 0x29bc5788697156e 0x260fe82d70166 0x21f409583330545 0x7e4001800f0012) (w 0x40b0807b02ca 0xc9401740018606 0xdc2000c3030002 0x13dc50183f10a1e))))) (q (q (q (q (w 0x128c0c782d309f6 0x3fc440808c8013 0x1eb42aa80ef01f6 0xf742878509106e) (w 0x1d40028003001e 0x1d4a017c03115e2 0x24b43a140318f5e 0xfd424a8030811b)) (q (w 0x128c004802f07be 0xa944448b7714de 0xc0c0078af104b2 0x740008075000a) (w 0x1d5c3ce866e8013 0xfd45378495067a 0x74000830307be 0x19bc15f8030805f))) (q (q (w 0x106425540318eae 0x1dec39086b3037e 0x1e741d9833b0b5e 0x12441d782bf0b62) (w 0xe61818039092a 0x5141f3835702f5 0x19e42368b271482 0x19b433e865d0cd2)) (q (w 0x125424883af0072 0x29bc1b183030062 0x19d415f81448063 0xc43b9876f0e9e) (w 0x19f2018c30314de 0x1cd43c08747085e 0x24018801c8073 0xebc23683ea8063)))) (w 0xdac24a849106d2 0x19a433d8a6f0cde 0x19b433586710cea 0x1f629f800100fa)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,102816619298951),(3,1026919682631073927),(4,74962366969657562588627079),(5,648571678628700176),(6,1139547611097399488),(7,1581239),(9,2028458857761755621914343507148810),(13,30225580753343826241011726),(14,1425454),(15,1523798),(16,864793393506287672),(17,9298280512273448853643),(20,74962034932767835444068487),(21,1035927981531652239),(22,626472622208523650349258973356),(23,9150526415698677579911),(24,74962256289193120331317383),(25,1094477526070411414),(27,537330057645358923178858102924),(28,136355683172440),(30,8966176081197418266670),(34,1491030),(37,8117544776917985763467),(38,12483526752),(39,1121499123901980838),(40,96768768655499),(41,103916131229862),(43,6420115518126115119142),(44,8929061902373466005673),(45,123314123386405015691821122),(46,6715132805171774930966),(47,6443196475),(48,62871226962413673457500296),(56,16241131608),(57,131953878499355),(60,1134992877668720656),(62,614091408390001875673953656856),(67,828762940777127962),(68,98412398084155),(70,1080925489730347033),(71,563003285842878523),(73,563016481593196636),(74,1139547611366039761),(75,105559626555456),(76,8412584595705812050080),(78,68915671633577930871070874),(81,616563055457122893113695993998),(83,98416760938639),(85,116010826260627),(86,76473450479740094089068732),(88,4462655057415400622513122077442188),(90,737294),(91,563016481593163832),(96,9335137971623983227054),(101,1491095),(102,1099011912359174291),(108,76472048338016765945921697),(109,14351864159359312551942),(114,122407096840672632358789126),(115,579418808948415062281202778248),(116,864754356279836694),(117,42041703724417116874634543197525753910),(118,16107044890),(120,53332153073689),(121,1121496924341788841),(122,12483518599),(123,136128234695661932878741025752085136908314),(124,136351656190009),(128,76473745663680669208248497),(132,66498004475291961021071504),(133,616550965829870257711048966284),(134,9335142475223409205418),(135,1139547611231649965),(143,1121499123834757255),(145,1819518574713471015),(146,262473513392659557448776220682),(147,2028404386284037923462673126735878),(148,626472622208523650349258932396),(150,94018043199622),(151,98416089710726),(152,124806650757288),(153,14905419600110310195234),(154,73448811145478948190920730),(155,130304208887976),(162,4464621025927824416824),(164,68725986951197),(166,139104932995288),(167,76171514199765411257778348),(169,132505983983792),(170,10847144907794660253719),(171,9187564020133751349421),(173,136905372475561),(177,103366643761174),(179,76473745411448850015985837),(180,2028471242300489109506482273075206),(182,8560329705972183711912),(183,1035927981531660455),(184,73148646198803254827737138),(185,8412584591307429953678),(186,1035927981531652230),(188,1121528813870252205),(190,2332724718724998253256490438705158),(196,1134975282328592471),(198,614078108213526074062827274375),(203,1121524965713928361),(205,1139543209829384365),(207,1058472369826644083),(208,130307833028746),(209,14832787611),(211,9335151513209727836338),(212,1139535512979595432),(216,9335151504415446753448),(218,96218407903247),(219,563003285842878489),(220,1053944578930204810),(222,247606446115881703097323814922),(224,1080992019110371496),(225,50031738937369),(226,1139544311153041589),(233,9334921798841533825192),(234,1067457027952148576),(236,130304678707373),(238,6899883972134162595865),(240,138544975372368),(242,1058448728514699406),(243,1139531664017686696),(244,136351656443954),(257,12483739744),(260,8855274904080005603375),(261,16912449625),(262,79171280035862),(263,544999332492271641),(264,1491099),(266,100617193595030),(269,824254950418817166),(273,1085463728604979342),(275,1179664),(278,132506990543017),(279,132506654679185),(281,76171182126845782951460938),(282,138546787393625),(283,8855504605810728960144),(286,9003105588795135139996),(288,1135009371148263485),(289,9150454358654328406176),(291,282270278373146871828672757766),(292,282280554095039643588122443794),(293,1982578),(295,1139544311152943261),(298,16107044953),(303,806240551976616082),(304,102816753819670),(305,1089973376486105234),(307,7969817698088459894808),(309,76473745663680668939780273),(310,923348987574075533),(311,109407313256470),(317,100062001291290),(318,1121528812326477993),(321,9335146978823170875549),(325,12483526683),(330,1139547611231617193),(331,105559156531255),(332,9187518983037966016681),(333,828762947891413043),(342,8929305124244288307250),(352,56826413126651923451830359),(354,139102986379445),(355,1139547611231650008),(359,626472924476786450670904836264),(364,2250768520160596942870),(366,517963990832963606),(367,136128400686889749762659555718424179056646),(372,1094480824873951386),(373,1094480824873951402),(378,42041886288400676874919353235249922218),(379,8966176092744169758924),(385,1499200),(386,626472924513774510012519202962),(387,1139547611231658168),(401,869295894897729693),(404,3689646088054599073809),(418,9335169527061367193785),(423,5839020054),(424,1486246156249423882),(425,15704342554),(426,101712409403439),(427,14942313105852063088706),(428,1053970419399377031),(430,16241279002),(433,1982565),(437,517963990832963654),(438,12027736551604970209352),(439,127008157278374),(442,581900129709754994062275600471),(443,702630267856814166),(445,133046813196310),(464,869297544165040273),(467,47832514355250),(474,62128917159984),(475,132506990280849),(477,111611974123661),(483,130302598029450),(484,35738154819601),(502,132506453704913),(503,125358554357905),(505,14026547292),(508,1135039063197065312),(515,127008761110663),(517,8486322025807343861928),(520,112434676557185976996626482),(522,20771621605574722358532351492748804162),(534,1171478),(535,517963990832963609),(538,139104932995265),(557,75264229273503114548084790),(561,68725987041360),(576,2028478672963555933725056765018140),(577,37480131907821365445066780),(579,139101979648157),(589,16242262243),(593,15705358563),(594,16242229475),(598,1121528812594897041),(606,130304678666394),(610,869295894494945425),(619,96768768655495),(621,35738087718941),(638,1117024664621220008),(640,119305401016411),(648,1121529913448865973),(657,79170877382678),(662,9335174031210683146397),(663,5838921754),(667,9335174016363987919017),(669,623996742093032377854448730280),(670,1135039063399170220),(674,76473745654662473696542925),(681,72846451542859436610936974),(686,1490967),(693,1121523315305357481),(698,62126769537041),(706,13724936101522781667380),(713,869297544366366874),(721,9298276039463032750258),(725,9335174024610325127337),(732,131957033476281),(744,10469466139),(750,14351864145614343323654),(752,14315123789751604543522),(754,15089733908562725388294),(755,15089887040847405711394),(756,14564352155),(757,8670811983992216232071),(761,3187015),(764,96218677297287),(768,136905573728345),(770,6107144214),(775,15052993570294320398402),(776,3252597),(777,252561531298705554139634548742),(778,3187019),(781,98967590600800),(783,563013732679901244),(787,122407096840666035289022479),(794,50033618018329),(815,98967590600728),(843,101167352135815),(846,869290946961080477),(849,98967590600790),(855,50033617985565),(856,133605831188693),(858,9335151511563212128460),(859,15089828501748159987722),(860,123617277192009961460531234),(862,1135006073687965820),(863,76473450479738993033724076),(864,117269494144196338226946082),(866,35738087759897),(873,1139543209829400749),(874,436899197137412125),(876,133605831155925),(878,14564335713),(888,106115422871725),(894,12482723863),(905,9187564043223696793773),(907,136352328237113),(946,1089970077414260850),(956,9298212957725321977899),(961,1035883995898519639),(963,783705507583754289),(964,13429788191944845393964),(970,6107389974),(971,103366643826715),(975,100617260703894),(977,991321),(978,9298244509318241452204),(979,15638143188),(981,136905372827849),(982,1094478076094898346),(983,62126769504303),(984,62128917250065),(985,6107389966),(987,136905574031544),(988,1094477525801844870),(989,1139544861982597307),(990,136905372278929),(992,3691192334),(994,139104596893867),(997,1139547611231568050),(998,1139543212648317130),(999,1139513522008596634),(1001,56826155070416369027793036),(1004,16980418780),(1006,1139516820342284448),(1009,9187573042176412975271),(1012,14315123807345938333762),(1013,16980418748),(1014,1139547611231617208),(1017,1139516821147631770),(1021,1085473625686343855),(1026,1044962120432017583),(1033,10469769243),(1039,132505715417264),(1041,16912711773),(1042,8633913992245169733770),(1045,136351858475181),(1046,35737886384145),(1049,1035927975893524519),(1050,102816753819802),(1058,68725987016728),(1059,623980117333645621126086623388),(1060,1058449279075868826),(1061,9335137998015148269772),(1063,6272586602632224104499),(1068,12416589889),(1069,837732759052410931),(1070,9335043359741414219832),(1071,76472970648196653763477643),(1077,96218677321870),(1078,517946946456313882),(1080,842269349196734606),(1081,1085496717980688557),(1084,52782397054999),(1085,1139544860908855483),(1089,563012083009683516),(1090,563012083009585200),(1096,1139539910891774108),(1097,106115020226720),(1098,869297544030929050),(1099,139104060383445),(1103,1085497266527543352),(1104,9335174031210079256745),(1105,136905573990569),(1106,1085463729074946190),(1107,5838684185),(1108,1094498968359362743),(1109,563016481593032760),(1110,563003285842837578),(1114,1085497268072095913),(1119,8892267458776856535065),(1120,134702725243050),(1121,3959660566),(1122,53332421574685),(1125,1099011914909311159),(1128,14564352146),(1129,1044962120431968425),(1131,139102986346675),(1132,48384350666807),(1134,14026547288),(1135,1026919682631098536),(1137,623997044361407791257462661287),(1138,134702725243034),(1139,73448811145479500027363354),(1140,1139540462862344379),(1141,68725987016733),(1142,1139536064882999453),(1143,70126220951324129169359015),(1144,8892357563211104788625),(1145,129758144192651),(1146,68725987041368),(1147,109413756493959),(1148,1121523865061089449),(1151,8929246551057766998185),(1152,436896998114123801),(1153,8486331036855090659496),(1158,138550948364315),(1160,1121523315976634537),(1161,3431504273660417630230),(1164,1121529911972389045),(1167,106115221422141),(1168,1085473625619144864),(1170,626472924366164552817562976456),(1172,9187451394952519974969),(1173,68723839295536),(1174,53332421566489),(1175,1049465169229701254),(1177,9335115476166841434269),(1178,1080916691489529903),(1179,563013732679901276),(1180,75263602106724806187786394),(1181,8633923006042299809964),(1182,1139543212648112304),(1183,8707921674059747000488),(1184,1139539910891774106),(1185,127558852821063),(1188,1139516821147566234),(1189,1085495067505270953),(1192,1094477526137757862),(1193,127558852468871),(1194,13282196222757367775281),(1195,136905572950073),(1198,1121529913046163637),(1200,1121523862913589427),(1202,68723839295544),(1203,1134986277444886544),(1206,1139547609687875765),(1207,8929070911221921120426),(1209,1121529912375042229),(1210,9297807593624872656977),(1211,1269782),(1212,1139539913106366621),(1213,9335079425928473149594),(1215,7084346957107501006992),(1217,103366643761299),(1219,8966176069101918019757),(1220,9297978721614217019446),(1221,139104597278893),(1222,3691200537),(1223,1777869),(1225,1121529911972421813),(1230,6107144206),(1231,1085496716772614289),(1232,14832705692),(1233,436899747497435195),(1234,5838921742),(1237,75264635151416730911121516),(1243,941305103041044527),(1248,1000285777286429109446454345762),(1252,1035927976296177703),(1253,1121528813870399654),(1254,1026919682631073959),(1255,9335169527061300076717),(1256,1139547611231699156),(1257,9335174031210683580598),(1261,48384350765111),(1263,1121530463808782505),(1264,12214550551),(1265,562985691509047338),(1266,6442901530),(1267,12214599706),(1268,69520097636370898410143791),(1271,76473745663680668939780263),(1272,8412526042313250930856),(1273,846779546095444138),(1275,76473413397078220452782240),(1276,9335169527061367193780),(1277,102816283992218),(1279,1094503917571063974),(1280,1094503917638443174),(1281,102816753819818),(1282,101716571013289),(1285,6862977020473640075402),(1286,1139539913509134509),(1287,842269349196808334),(1288,102265051127866),(1290,8412557569709195894923),(1291,1058448729185837225),(1292,1139547611231781052),(1293,9335151511563211866284),(1294,626471413208682846405227020459),(1295,9187577558973266985127),(1296,1058470170803527855),(1303,53332421484570),(1306,842259452384034902),(1307,134702725259445),(1309,8633913992795529773222),(1310,1053944579802652841),(1311,544997684567400496),(1313,134705611301043),(1314,1139516821147680944),(1316,1121528814205984944),(1319,9335174003719671251113),(1321,132505178218652),(1325,486447590205251631),(1327,1121523315976298665),(1330,9298280541963685331113),(1332,517972787932479526),(1334,1103514962096447634),(1335,2031705),(1336,1121515066753458342),(1337,10470252679),(1338,128649974718551),(1340,1139516820946280621),(1343,128104850071694),(1345,15570763865),(1346,2040037),(1348,1139547611231748280),(1351,9150454358654328373421),(1352,8633724797622929457199),(1353,8744810635517526139046),(1357,599232499111769452597506064552),(1358,16175112368),(1360,101167351849095),(1363,9150666051479267508390),(1364,134156727894237),(1367,1094475876803190950),(1368,20771215915288153484462613428554760226),(1373,96218073235599),(1376,121506840666256),(1377,7674638264414590042248),(1378,8412557571359201657000),(1379,68915893012529460567990440),(1387,73450729886136926427553966),(1388,9298244509318174482601),(1389,869297544769167533),(1393,1121502422705234089),(1394,914334090999971996),(1395,544999334170386488),(1400,1094477526137757831),(1401,68915671629080378624761991),(1402,153824247165813226898073070772647151149090),(1407,9298240006267967250602),(1410,69823878640316744065187990),(1415,391843957598109721),(1416,544983387358937113),(1420,468430992672481327),(1424,136123914136696357036982884273683326713862),(1427,62126769537071),(1429,6442934294),(1430,14942159963120948363279),(1431,16711983320),(1433,1099011913835569335),(1436,9298244509318241558704),(1437,1490970),(1439,9150666051479267508263),(1442,1094498966815826066),(1443,58829979664395),(1446,123315045737123898500644930),(1449,74962256293718159898493070),(1454,9335151511563211907253),(1455,8633913992245169700999),(1459,12214558779),(1461,1094500065857601704),(1462,623997044324487282614945054891),(1467,133605830836370),(1469,100066765766711),(1470,1085473625686270112),(1474,96768768655375),(1475,1121529912375124149),(1478,68723436568605),(1479,101708516966422),(1481,1085473625216540847),(1482,9335137998015349260457),(1486,8597218666330316988586),(1487,8670884046535197343878),(1492,1139543212648267893),(1493,1139547611231649980),(1497,1139547611298496696),(1499,563012080190840879),(1500,1053939631262097546),(1501,1121502422705283232),(1502,563013731606028348),(1504,9335174031210683621558),(1507,1139543212648169648),(1509,114910777696422),(1510,1121498024323154006),(1514,139104060121269),(1516,828762948562706598),(1520,15704342617),(1522,3154296849),(1525,102261091672122),(1527,85768417255452),(1528,53332354474071),(1529,1121502421832769696),(1534,7121294487350735511648),(1536,842273747645841542),(1538,1116991675178483801),(1542,626472924439766858985140256943),(1544,76471457997153916479946886),(1547,16175112400),(1549,918831641232777354),(1553,50583642456123),(1555,9187573055923462799541),(1557,1121528812863414441),(1558,50031470288921),(1559,8486322008206566809616),(1561,8965964399369407144070),(1562,842269349062525062),(1564,8855473083357954695207),(1566,76473745663680668939722921),(1569,75264044855604722401665196),(1574,8929061901823307538601),(1579,105565397712943),(1580,517964540790104090),(1581,98410049232918),(1582,517963990765748250),(1584,1139547609688113333),(1588,8929070911222122463402),(1591,864791189852258327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2048830 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0c03e8a6f117d 0x1d1c496875681df 0xc403e80ef0e6a 0x1d0a004c009005e) (w 0xc63bd873105ba 0x1f659382f902c5 0x1c5628a030539 0x1f4018822f133e)) (q (w 0xa42878a6f13fe 0x12cc059802f07ba 0xdcc4a98407031a 0xc0c00e800902d6) (w 0x13f2004c00100ea 0xafc32f402986b2 0xa9414e8039049a 0x21c41818a6f0676))) (q (q (w 0x59410d81f903fa 0x2d1400080750012 0xa44a984a3000a 0x17ac03a821b0446) (w 0x2600481650002 0x39c1d2848715c9 0xf744718a0d0636 0x1d400183ef095a)) (q (w 0x287a014c025094a 0x182017c8e30b2a 0xa401783f511e2 0x2bcc126802500ea) (w 0x2bc4027890311ee 0x2408f8001001e 0xbe40d583748053 0xab43bd87310e86)))) (q (q (q (w 0x129411d87af066e 0xf72017c01d04b2 0xd7c1d28061004e 0xfd4256887311e2) (w 0x3c12c84a5005e 0x403a80030606 0xa41618007054a 0xeda013c009023e)) (q (w 0x3b2017c22903b2 0x27ec069833b040e 0x9c000802f0606 0xa415282c3000e) (w 0x9e004801d023e 0x1d0c014c92d0ea5 0xa943d786790e62 0x5ac4a9804f09ca))) (q (q (w 0x740048303004e 0x2cbc21e842e804f 0x1cf433988cb0eca 0x12c425b81410e56) (w 0x2408f80270286 0x7e442c804e804f 0x1d4004802702ca 0x1a000c3030002)) (q (w 0xc0008a0b150a 0x132004c07b02ca 0x952013c8230922 0x1e412080270aea) (w 0x9b4031402f803e 0x3d401787d30776 0x23dc5448121065e 0x61c10e8c4d0436))))) (q (q (q (q (w 0xc0c00780090316 0xc0008a0b000a 0x2603d816503f2 0x2416189610539) (w 0x20c083402f82ca 0x101c0e04031810a 0xc41ee850f14e2 0x7e42fc800f0472)) (q (w 0x23dc029813b00f6 0x594161829d04ee 0x88c3db81088063 0x14c505800f0062) (w 0x3d414e827704f2 0xb0c03d8165104a 0xc600080030012 0x1345f788c317d5))) (q (q (w 0x2cc0178031004e 0x400482c30542 0x94413c830502ca 0x1400482c3053a) (w 0x2a4437c400982ca 0x1d2407182e4805f 0x190a018c92b0ef2 0x1bec379869b0652)) (q (w 0x15640fe88f10062 0x1bf408a40318476 0x1d4c5db8758809b 0x36c45340538df2) (w 0x1b1403cc6c100c7 0x1c843af86b30e06 0x4419d82070cf2 0x1bda03dc2a5003a)))) (q (q (q (w 0x124402686fd1226 0x7c026c6f917d6 0x1e54241407d8002 0x103c1038bb709b6) (w 0x229c33c4083886e 0xf9c041407380e6 0x81c1da84950922 0x14dc3f68a9a8107)) (q (w 0x10f411a844704ce 0x2bfa073c5a5003e 0x2a6c1a98061021e 0x6540cc82db000e) (w 0x287c0f182791486 0xa840a3815f004a 0xf7c23582270166 0x125424887b10106))) (q (q (w 0x81c550869701ce 0x3c0398bb7164e 0x1ce2012c01d003e 0xc0c542802500be) (w 0x9603e80090002 0x17e36280630bc1 0x7c181807b0049 0x1c0a012c0010012)) (q (w 0x1c843af86b300be 0x13944a9405f8cf2 0x19fc391807880c3 0x259417d87690d76) (w 0x464036801280c7 0x1a6c37c8beb0dfa 0x1e637d86650de6 0x14cc2db81530bb5)))))) (q (q (q (q (q (w 0x1c03c8063001a 0x8040ff805f150a 0xcec3d782f903fa 0xa9416182c9066e) (w 0x7400f83030022 0x17e000800f0012 0xd7c1d286dd07b9 0x5ac4ff84eb08ae)) (q (w 0x16e455083730006 0x1532031c95300c2 0xf7c0318753136e 0x741af83a507ba) (w 0x16e45af8aa108ae 0x44a984d309d6 0x27fc00180610606 0x16fa031c37302d6))) (q (q (w 0x101c0b5829d0ada 0x74181835500c6 0x23433c40638012 0x400f80630ea6) (w 0x1cc00f406380c2 0x1e4103854c80f3 0x1044059829a80f3 0x1ee2d2835d022a)) (q (w 0x1ec2e889331219 0xec43c486250c22 0x24ac2a482fd0a32 0x17c17c826900fa) (w 0x13ac1038b270676 0x126c27f84970966 0x2400e8079080e 0x4181816b00c6)))) (q (q (q (w 0x1cc030895309a6 0x1860308001003e 0xc660b81a10061 0x42c2c58601004d) (w 0x1eac09081d106ca 0xe7c294899f0ab2 0xc0c60b800f0062 0x2400e8003000a)) (q (w 0x1a5c128800101ea 0x14cc50c403182ae 0x94400381570062 0x19fa003c697182e) (w 0x24ac018c7490c6a 0x77c07180b480c7 0x18c18089e305c2 0x235c026c04d0062))) (q (q (w 0x1c53682630f6e 0x7c002830302be 0x8ec004801d0002 0x23dc55083dd0d2e) (w 0x29b4182804c80c7 0x400f80050606 0x1a5c11d8009003a 0x12240588026809b)) (q (w 0x2a242c583b9065e 0x277c11683bb087a 0x4e43de8c2b09e2 0x18c0268aaf000e) (w 0x3c47b8aa107ba 0x1602f80050002 0x18e2003c82d0c95 0x1c24a8447105a))))) (q (q (q (q (w 0xc0c00283f507be 0x2400e8001003e 0x18e418083c8800f 0x7c5f58447046a) (w 0x1d644db892a804f 0x10f400680270df2 0x16f2013c3f5001e 0x23b404a85db0a9e)) (q (w 0x24ac34582f90eb2 0x1be44db84db0672 0xa94013849507e2 0x24542801d000e) (w 0x141ef80010606 0x1c52002c061004a 0x1e38686450f62 0x2ddc05480a50065))) (q (q (w 0x142004c2591152 0x6e40a78003125e 0x884532840b0392 0x11c12340258ff6) (w 0x273409889ca804f 0x13c44a585c08067 0x1463c1874e809b 0x102a02fc341158d)) (q (w 0x20ac09c81a50e26 0x18600787a515b6 0xb445c982110b25 0xc443fd818f001e) (w 0x23d2031c5c300c2 0x18c08e407388aa 0x1fec0d28c4280c7 0x2994272805f0816)))) (q (q (q (w 0x18454e800f00c6 0x63c4f840638b86 0x2a741a688931242 0x19bc409898c80f3) (w 0x2dc33d407b8dca 0x30b4348407380e6 0x1ec039867d0dda 0x310c4f8827f047a)) (q (w 0xe842698a9d001e 0x63c03c82a500c6 0x2e72039c5c300c2 0x1cc0d2882b09ca) (w 0x1ce2e18061001e 0x2042ac85190b99 0x1fec17c805f14fe 0x18c1d0882300e6))) (q (q (w 0x2a742e1806100f2 0x19bc588875680c3 0x1a406d40638dca 0x262039c119022a) (w 0x1e5c08a407b9776 0x206154813280fb 0x23ac0a480f7066d 0x3644fb408388fa)) (q (w 0x3c0d78a2112de 0x1861108060811b 0x2b204ac1af1181 0x61451d40a5927a) (w 0x11ac42e40a98272 0x2c62728b6c815b 0x234a052c0a5178d 0x3c16840b78316))))))) (q (q (q (q (q (q (w 0x45416c833681b7 0x236189808c81cf 0x2592076c57b0c3d 0xbca077c3011252) (w 0x11bc3f440f5826e 0xec56140f788da 0x34c033811281f7 0x1ee207fc00f0aba)) (q (w 0x7c407f87f309ae 0x3fe18989f3035a 0xbb40e98591034d 0xc4c3f5809d0306) (w 0x27407f81f8813b 0xc4c1a386f113e6 0xbac2c88a1c813b 0x88410c821303a6))) (q (q (w 0xfea07fc313013a 0x7bc26383dd1342 0x142425281af04be 0x3f41778983011a) (w 0x286c2958849035e 0x3fc18987bb10f6 0x8640e989f7043e 0x14bc075408d8442)) (q (w 0xbc40f681eb01a6 0x23413c80951182 0xc4c110821903a6 0x156a046c00f008a) (w 0x2560c781831796 0x4745398a5301f5 0xb1407e89a1078e 0xd2c04a81d3106a)))) (q (q (q (w 0x6b41a28313068e 0x303463481af005a 0x3fc0468347001e 0x694086408d8626) (w 0x23600780ff011a 0x92a02bc9c900ad 0x5b4007804502e2 0x16d42bc81ab0936)) (q (w 0x4fc0e689f90f8a 0x71c1a387f30476 0x2340078313021a 0x3c59d40958272) (w 0x2a3a04ac09501a6 0x3c3e281c70b12 0x59c12140eb8626 0xc4c00783490696))) (q (q (w 0x8dc54740fb827e 0xc4c00788e91756 0x1b4c1128ac10272 0x225407d808d148a) (w 0x22a07fc09501d6 0x29cc053803b07e6 0x75c23583431342 0x2eac07e811d1432)) (q (w 0x225409c813f05a2 0x3ac17780fb01fe 0x9ec0078313012a 0x254075889501a6) (w 0xbd201dc00f008a 0x286c5e089d30a16 0x1fac00785891432 0x22e21a803b0626))))) (q (q (q (q (w 0x170421e849100e1 0x293c0c5818708d6 0x1c6045803b03a6 0x9cc3db40958b2e) (w 0x2ba038c09500e2 0xa1204fc42b013e 0x8ac08e40a78596 0x27c05381d3149e)) (q (w 0xbc4177807b01fa 0xc4c3f5809500e2 0x24b431c40718076 0x74106852317ca) (w 0x3c04680450aba 0x74c527822b00f7 0x1c601d807112da 0x18e432b8c2f1621))) (q (q (w 0x1ae007811900d6 0x11ac04ac49103d1 0xc4c03e823b11ae 0x94c0d3409f801e) (w 0x157404f40a78b22 0x27e0388a6f001e 0xd1a057c9c900c5 0x1ae035822b171e)) (q (w 0x198c075c92d0dc5 0xc4c11d806b01f7 0x2bc01d809f03a6 0x1c4046801d0aba) (w 0x157403e800f008a 0x1baa035c00f0626 0x11204fc679017e 0x9e450d40af81f6)))) (q (q (q (w 0x2ba07dc93b0252 0x2be00786e5001e 0x3f61528c5b1275 0xd14285826f0999) (w 0x63c07e8a0118d2 0xc4c11583470306 0x9840e940fd801e 0xf7428680d881ff)) (q (w 0x3fc522808500fe 0x74c053831301f6 0x157407e84fd0712 0x1c403580af14de) (w 0x3c022808d0076 0x1fc4d088e880ff 0x157407e811b09fa 0x3c02280af14de))) (q (q (w 0x1ac046803b00e2 0x175413c807c80ff 0x142c0b6407d8626 0x25dc046800f1292) (w 0x74c05380fb00fa 0xc4c046803b00e2 0x157407e807f00d6 0x1c403580af14de)) (q (w 0xec0078045011a 0x8c4060834680fb 0x157407e81d300fa 0x234189804514de) (w 0x1ac00780710076 0x7201dc07b015e 0x2cfc1a581fd03c6 0x3040ca818700d6)))))) (q (q (q (q (q (w 0xd2c0468bb90a16 0x2f54501883500aa 0xd24038800f0486 0x47201dc3130076) (w 0x157c4fc40558622 0x1c6080824a80d7 0x2d7203dc8ef0995 0x8244f4407d8b22)) (q (w 0x2161fe843680ff 0x9aa053c7cb0495 0x1e459c40af9782 0x168c12540798696) (w 0x3662b8824a8183 0x3ee0a58151024d 0xce0bc8c270065 0x22e04582cf0361))) (q (q (w 0x11207ec7a70b79 0x171a07fc01f0012 0x92a080c4750a3a 0x1634125410784a6) (w 0x42e2b9824a8213 0x92a086c55f0935 0x162412541138ada 0x47e12c824a8237)) (q (w 0x92a090c58b0495 0x96c125412784ba 0x4ae3f1824a8253 0x92a098c55f0949) (w 0xf412541499232 0x52e358824a807b 0x92a0a8c9730495 0x257412541538db2)))) (q (q (q (w 0x57e2af89ce82af 0x92a066c0cd0495 0x1eb4125416195ae 0x5964a8824a82c7) (w 0x92a0b3ca190495 0x2a24125416b9666 0x5c64c9824a82db 0x92a0bcc8e70495)) (q (w 0x2eac125417b930e 0x6663f6824a831b 0x92a0d0cbc10495 0x27bc12541a79142) (w 0x6be2af88fe835b 0x92a02cc55f00b1 0x14b412541b19866 0x70661e824a8373))) (q (q (w 0x31a20e6cb6b0495 0x274412541d18abe 0x75e5c3824a83a7 0x92a0ecca010495) (w 0x2aa412541df8a22 0x4d609a824a83c7 0x92a087c10f0495 0x93c12541c5838a)) (q (w 0x7c614a824a83df 0x92a0f9c2830495 0xba412541ff860e 0x816175824a8403) (w 0xd8a104c2f70495 0x157c01c420d8abe 0x846163824a8073 0xdea004c0090495))))) (q (q (q (q (w 0x157c01642178abe 0x27604e824a805b 0x92a03ec07d0495 0xcc12540af815e) (w 0x22e045824a8067 0x1e207fc0ff0495 0x2df44fb40798442 0x1264281421d8626)) (q (w 0x8961f38af48447 0x125424882fb08da 0x1242113c33b066e 0x212a114c6f91422) (w 0x10c62e422d8a8a 0x3dc2ee80e1022e 0x31424a849106f2 0x42a117c2dd0186))) (q (q (w 0x35443642318476 0x4fc18d806a846f 0x8e6201856680d7 0x102a0cdc2870335) (w 0xa320d2c139034a 0x186a0aac28f02aa 0x15e4118423d8642 0x906201836c8463)) (q (w 0x192a121c9890dc9 0x1ebc04f400b8016 0x1c32125c28f18de 0xa5c15784031202) (w 0x95449b820a849b 0x146c111420b97c2 0x21e15280868447 0x1cf2127c46b1345)))) (q (q (q (w 0x1d343ec86bd08e2 0x50c0a0813d08d6 0x10f45978c0484a3 0x12440a0813d0286) (w 0x1d4a09ec2510e9a 0x1cc3f4405780ae 0x1c74352873b0dee 0x259c486847108f6)) (q (w 0x124c08a84950826 0x50609e836480e7 0x212a0a1c13d1249 0x4f44764251827a) (w 0x96609e83ec84a7 0x2c1212dc13d15e5 0x4f449f425d827a 0x98609e897a84bf))) (q (q (w 0x217a131c13d11bd 0x4f450a4267827a 0x73609e81cc84d3 0x262135c13d1885) (w 0x4f40b94099827a 0x28e09e80a282e7 0x17a104c13d0411 0x4f4052405f827a)) (q (w 0xce09e8032814b 0xa4209ec13d0459 0x86411e40fb81f6 0x8b653c834d0692) (w 0xd341a4821917f9 0x3544f3423d8d3a 0xd2c345830f0df2 0xb3430d82130d3a)))))))) (q (q (q (q (q (q (q (w 0x1be2136c00f0596 0x134c18681df046e 0xbe434585490c36 0x8f40fe82190426) (w 0xfe4136834d0692 0x8de3a9800f0dca 0x1f7416582cd0c35 0x216a11bc237045a)) (q (w 0x3c372807d043a 0x7ee21681fa80fb 0x7b451f8b530e9d 0x224c3ab875303fa) (w 0x7ec0ca8503092e 0xa440a3807d07f2 0x1b9433780b903d2 0xa9411b800f0ea2))) (q (q (w 0x7d40e4809880fb 0x186c1528b7b0426 0x1f600786e500fa 0x60c0c38b850231) (w 0x1b9403e866f0172 0x8f4345407d801e 0x1b9433780b91186 0x26603e86f9001e)) (q (w 0x7ac2818497154d 0x186c3a78205032a 0x7f410c8213147e 0xd340c3c7570ea6) (w 0x1f411683f90132 0x3b204cc751046e 0x8b43ac8099123e 0x1d4c11b875700fa)))) (q (q (q (w 0xc4c03c407d8ea2 0x36a03cc2210696 0x224c1a68079147a 0x2e7204cc07d0442) (w 0x155c0e480991492 0x1e451e81d50c36 0x8841a58893069a 0x3ea03cc00f00fa)) (q (w 0x1be4147811501be 0x1d2c38f874f034a 0x229203ec1bb0dca 0x2e403e80b1085a) (w 0x1b94152826b0cde 0x1f621a8221001e 0x2ce402f84e50049 0x10d4532807d0ff6))) (q (q (w 0x961108079001e 0x2a4030c0610e71 0x8843ac8b390a76 0x14bc022407d804a) (w 0xc9c37c868b01aa 0x26600786e5148a 0x2ce403e81c91739 0x1fec00782210132)) (q (w 0x8ec12280c080fb 0x1a2c0fa8b8d0986 0x7243ac8b390df2 0x4fc0cd8adb0646) (w 0x94110800f0dca 0x36204cc07d0ff6 0x7d42618b8d048a 0x2c40ca82e28163))))) (q (q (q (q (w 0xc7c140868b01aa 0x17c30d86f904ea 0x1b943ac8b3915b2 0xbe4007822100f2) (w 0x2c604c807d0ff6 0x186c45a815d1525 0x2640588321148a 0x1f611087fb00fa)) (q (w 0x23404cc00f0405 0x2c403087588163 0x51c031804480c3 0x884012800f1476) (w 0x3c012882b00c2 0xb404e402580fa 0x9c4f3402d84d6 0x30d4282801103d2))) (q (q (w 0x15ec06689f3032a 0xfe457385790b02 0x9ac3ab802d0eb2 0x1d4401287530e3e) (w 0xa94007874f05aa 0x69403c833f0686 0x4603c800f0686 0xc443ac88231105)) (q (w 0x1d4c1a38a4505f2 0x9e0088751004a 0x6f430f85791355 0x55c11982230092) (w 0x28fc2a4875709b2 0xb543a5875907f2 0x1d4c132874f0946 0xd0430d803b0ea2)))) (q (q (q (w 0x2b6c01381fd0432 0x9403c81db0022 0x12042308b3a8023 0x55411f81330616) (w 0x1aa41d583570bf6 0x12e40ed874b0e3e 0x742013c00f0dca 0x137c0138505032a)) (q (w 0x22ac2d683830826 0x3c2bd809301da 0x9e1a382a50ea6 0x28c33780670f81) (w 0xd1c0138757059a 0x1d5a013c00f0dca 0xbe402f80ed14be 0x1e43a8810d004e))) (q (q (w 0xfe43ac80110ea6 0x57430d4027804a 0x34c033820103f2 0x1bc4022852f134a) (w 0x3c3728011004e 0x186c0ef8186804f 0x152426982130432 0x10ea016c75303fa)) (q (w 0xfc034817d1286 0x114063852f134a 0xdfc1f2802d021a 0x1524442864b09a6) (w 0x1aa401381fd043e 0x1d4c00786e50e96 0xfe43ac80110ea2 0x4604c808d004a)))))) (q (q (q (q (q (w 0x8ec21b83fd014d 0x72012c0bf051e 0x94372880514b6 0x5043378497070e) (w 0x10f4211872703a6 0x46c0b685bb054a 0x59c1e185190ea2 0x2c9c00e4025831a)) (q (w 0x1c3454982ff004f 0xb634586f9001e 0x1b94024c879051d 0x130c053823b005a) (w 0x7fc0a5841f054a 0x1c412981410e4e 0x9427284eb0ea6 0x6340b383c30df2))) (q (q (w 0x33c16f80d0804b 0x2ec334402d875e 0x46202fc71b069e 0x255a030c33b036a) (w 0x159c14782dd0af2 0x1ac18b825e80c7 0x14945ca80a51492 0x6ac12d812c80d3)) (q (w 0x2cac37c406b8366 0x7dc0b740718922 0x19460d81390396 0x62c079802680cb) (w 0xb24385832f02da 0x4e409d82f9001e 0x12542218072804f 0xc9c262864907d2)))) (q (q (q (w 0x29fc2de4073859a 0x46c00e82a500ce 0xcbc59380e70232 0x230c34480730e16) (w 0xb5401386e313c2 0x1c9409c813b05f2 0x1dc53f816c804f 0x2c9c19b801d054a)) (q (w 0x9c37b803b0e16 0x11ac32485d705f2 0x46c24a849107d2 0x9e0f8843d0e72) (w 0x2f6403389a50dc5 0x1704095818b14fe 0x892039c7250272 0x1b8c19b8339054e))) (q (q (w 0x1dc385821b1562 0xf9c4ba8479098a 0x23ac24a84910d12 0x1a940bb8073087a) (w 0x17c01387490e76 0x1de0b4843680e7 0xf84036806f0922 0x111c05d88a707ce)) (q (w 0x7433681e1016a 0x1c9439d86a500e6 0x72013c739004e 0x1c2c4f087af00c2) (w 0xa9416682c90306 0x13b40ec4027804e 0x20cc14b8b0e80c3 0x1bda036c66d0dc6))))) (q (q (q (q (w 0x53c0fe81611256 0x1b4164816d0e92 0x1c2c27887250272 0x1b24013874302b6) (w 0xdbc090845680db 0x156c02689df0302 0x2fc424a406f89e2 0x1bc039c3df0e72)) (q (w 0x9c3a1872500da 0x1b4039827c80db 0x9e39280270e86 0x23d424889750efd) (w 0xa842ae406d892a 0x1e5403f406f8166 0x1ce007811d0622 0x145403a83d70069))) (q (q (w 0x23cc1738127025e 0x4ec26280cb0662 0xd61a3800f0272 0x64401a855d00e5) (w 0x10942de8a1f0216 0xd1c1a68027083a 0x14f4104800f059a 0xd60ad898f0272)) (q (w 0x1cc2628065006d 0x5d401580030aba 0x115c1c883930326 0x9c4c78209006a) (w 0xd340ed815b001e 0x1a4a001c2cd068e 0x45406b8813177a 0x9c03982f9098a)))) (q (q (q (w 0x15e42ae815b059a 0xd1c00188a30ad6 0xe00782cd069a 0x2a0c015c06d00ad) (w 0x6040c5822b00c2 0x3c16680270006 0x29a001c1db02b6 0x8a422b841d0112)) (q (w 0xc9c21e84f505f2 0x5b45d980af148a 0x9c00181f10236 0xe0ad82cd001e) (w 0x742e9850b03e9 0x6840d680af0f6e 0xb34007811b034e 0x38c171403582b6))) (q (q (w 0x15e2168172806f 0x1452030c06d0df1 0xdc0ca886b07b2 0x2a0c4c7853d00c2) (w 0x157402b81850256 0x4e409d8331098a 0xbe40ad82cd004e 0xc01a801d15c6)) (q (w 0xc4455d4035801e 0x2fcc571803503ca 0x1242001c003003a 0x45406b881317de) (w 0x13142ae8823006b 0xde00782cd004e 0x3c013855d0069 0x1ec01540579046))))))) (q (q (q (q (q (q (w 0x62c2de8a830226 0x15c18883471276 0x3c0138139003a 0xdc001815b059a) (w 0x2fcc02a8ae28057 0x1b2015c0370056 0x4410c80a91506 0x2a008c15b059a)) (q (w 0x1b40f0825507d2 0x1d4c3c3802e8017 0x114008801d0016 0x211a005c15b001e) (w 0xac005822b098a 0xb3401381390276 0x1edc35a400b8006 0x2c0f8811b131e))) (q (q (w 0xe166815b0006 0x2e0d3819702d9 0x108c0a183d113bd 0x263c267836f08ae) (w 0x60c0c7811b03e2 0x54c0e9400b8016 0x4400584a28023 0x92c36f400b83e2)) (q (w 0x11401e802b866e 0xc15282c9140a 0x142c1ad898f04a2 0xbe4008800b112e) (w 0x29c11d8423031a 0x1b7a017c1f1083a 0x116a01bc7111632 0xdc5938679055e)))) (q (q (q (w 0x4e409d80450056 0xa433c402b89a6 0x5ac62b801f164e 0x6b40fa803d0056) (w 0xbe411d802f02da 0x225c0c680a70a16 0x9c1ad8423083a 0x70400884970006)) (q (w 0x263c00582510412 0xa42014c1f10236 0x1ebc61c86eb013e 0x24b4333402b808a) (w 0xae022802b0e1a 0x40c0488337000d 0x174c17c832d020a 0x281450b850b0baa))) (q (q (w 0xa94164802b003a 0xe2c1c8839302da 0x8240e0802908ae 0x263c008800b04a2) (w 0x4ec0f8811b087a 0x1e00180270272 0x9a005c43d0485 0x8ec0ee40118a02)) (q (w 0x2fc14782030053 0x44386866f055e 0x9c00380030016 0x6243ac400b808a) (w 0x1c01380450016 0x1d6449680268017 0x4600387370cfe 0x207c015c8f500a5))))) (q (q (q (q (w 0x740908c5708ae 0xa840c281590b7a 0x47c09480c9042a 0xb2421e80070006) (w 0x2c00280270022 0x2ef449a8338805f 0x315c01582f105f2 0x740a780a10af2)) (q (w 0x6040ac80c90b7a 0xbc14e879f030a 0xc0138139000a 0x44164843d000e) (w 0xac62b400b8016 0x24ac5f5402b803a 0xac12a820700a6 0x1c1a015c01d18ae))) (q (q (w 0x7c079802b0062 0x1704095818b02ca 0x9c09c82c91856 0xae00580070006) (w 0x1c643b486bb044d 0x1dfc11a82af00be 0x19fc38c86ef0e0e 0xabc4b2402f8eb2)) (q (w 0x19bc372870d0df2 0xde01788f50063 0x111c33383011779 0xdc018804517d6) (w 0x259437c402f805e 0x1252018c4630e1a 0xa940188759046a 0x13c402685c107be)))) (q (q (q (w 0xbe4518579005e 0x16a018c1b70089 0x12445de86b90202 0x19c432e86670cf2) (w 0x228c2bc81770062 0xc602f8471008a 0xc402683df03c1 0x1c005802b008a)) (q (w 0x4601380110006 0x1c3415780290091 0xbc008866f0dca 0x1c005802b008a) (w 0x452001c0270006 0x1e02f81190c4e 0xfc06e80190c25 0x46408a843b0886))) (q (q (w 0x2e02f840305ba 0x6c418a83190399 0x24dc25784148023 0xcc12a851b07c2) (w 0x29bc1ef837d0006 0x124c21e8be10f46 0x9e02f84710922 0x2fac22380ef0ccd)) (q (w 0x3c251800901fe 0x5e2014ca6f087a 0x5ec4fd82f901a6 0x11c40778beb023e) (w 0x10f40a88003039a 0x144396402f94de 0xa401780968063 0xcda014c471001e)))))) (q (q (q (q (q (w 0x6140274033810e 0x179201bc2c911f2 0x17c35b403d80be 0x13602f83568093) (w 0x183a027c05f0fd1 0x17c2ee405180be 0x15602f8b2080a7 0x2cb202bc05f1699)) (q (w 0x17c123406180be 0x1b602f80e480cb 0x4a00dc05f0035 0x17c02d401380be) (w 0x1ce02f808280b7 0x8ba03ac05f01ed 0x17c016407980be 0x16bc118828e805b))) (q (q (w 0x1ee51a801e80bf 0x83c1478561086d 0x5a203ec2b5017e 0xfc00c8379075e) (w 0x1f0429780f10922 0xf203fc0bf086e 0x16c06280c301c2 0x125408c811708de)) (q (w 0x1cc19c40838926 0x73c17940738612 0xe6c01e4087838e 0x119c00a840900a2) (w 0x267408a8465145e 0x34c4fd401581ae 0x16ac16482988113 0x24601b8536811b)))) (q (q (q (w 0x125200dc2070035 0x15c02d843906f2 0x6401e405788f6 0x1fe03f88d88127) (w 0x29a204bc0dd0229 0x16fa00bc0170032 0x7c04cc2c3146e 0x8ec044409d808a)) (q (w 0x268c11c8c5917d6 0x19bc335848d0cda 0x286249866e813f 0x29bc08d809f08d6) (w 0x25542a340a38af2 0x14642b184990a96 0xcac3108a750bb2 0x11bc32d804d12f2))) (q (q (w 0x19b420180a108e6 0x110c21f86710f46 0x46c04f866b0cde 0x8d4051857914de) (w 0x534537404d8cde 0x8d40268255087a 0x914332404d8cde 0x19b433582390582)) (q (w 0x91411c409f8cc6 0x2fba050c66d0cd6 0x27c18e846501ae 0x198c33780a117d6) (w 0x100c21e8a6f0122 0x24a04fc66b0cda 0x25c08a843b007e 0x123402d855d0106))))) (q (q (q (q (w 0x19b4201809f08de 0x19ac337865d0ce2 0x197c21e8a6f0122 0x15e408d8597009a) (w 0x136337823514de 0x20e33584031845 0x98441a80f50ba9 0x3164069808317d6)) (q (w 0x228c2df866f046a 0x19b421e8a6f009a 0x262c32f40838cd6 0x20a049c8a318c2) (w 0x8d4026809308d6 0x20e21e8a6f0cde 0x8d4026824f0125 0x1994537843d0cde))) (q (q (w 0x4dc0b1409f8cd6 0x68c0b840a18586 0x1754050808b106a 0x19b2045c1e30352) (w 0x24c041808b013e 0x13421e85bf1146 0x136537866f046a 0x444005801706a1)) (q (w 0x197406e8049007a 0x11c336866f0cd6 0xea402d804f0c2a 0x110c21f867108c6) (w 0x11c462c8403115a 0x19ac026866d0cde 0x5e0118c008017 0x199c01780270051)))) (q (q (q (w 0x20d449c4023801e 0x82c0038122804f 0x741d382930356 0x283c11d82f30ab2) (w 0x27ec18c8087097a 0xf7c01381cd0376 0x46423180d300ce 0x198c2ae8115006a)) (q (w 0x10f40478beb0046 0x11c42e1866b0cba 0xc026866f0cda 0x2fba003ca6f0016) (w 0x1ec448400b80e6 0x3042011c01f1282 0x7c022807b04d2 0x2fbc23980148053))) (q (q (w 0x140118be10052 0x1a84022844f08a6 0x27435187250e52 0x10f45378007088e) (w 0x1ec0054015846a 0x7c00b89fb01a6 0x3c38487290d42 0x5400285c3008a)) (q (w 0x29bc04e80450d46 0xdc0038447087a 0x10f42238045003e 0x1a005c00714de) (w 0x2c39387390c6a 0x204c1338c10802b 0x29bc00288a701a6 0x5437c8727000e))))))))) (q (q (q (q (q (q (w 0x224453402f8016 0x26400b80358c36 0x5437c802f000a 0x1c9c0038a6f087a) (w 0xabc0ee402f8016 0x27ec0138262808f 0x27940698813109e 0x100c03186f90476)) (q (w 0x29bc21e8739002a 0x1c01786e5017e 0x204a013c00b0e4e 0x279412680d30b26) (w 0xc421d84bb0522 0x125c3728911017e 0x1be42b1823b006e 0x1ce400a84030472))) (q (q (w 0x15e40058727000e 0x10f453780271146 0x66408d808a8017 0x544351810f002b) (w 0x9e022801f006e 0x445f783090269 0x34c0078709000a 0xdc0a886a313f6)) (q (w 0x8d400f8045023e 0x1c9421e8a6f004e 0x9e0058007088e 0x840dc80250945) (w 0xa940f1833705f2 0x186c08781990236 0x1c34001843d02a2 0x9c537800b001e)))) (q (q (q (w 0x179c23a80508043 0xcdc15d82b701de 0x6ec01087590602 0x3c0a8870d0c36) (w 0x11243a586a9087a 0x1ce400387270882 0x1be4537800b0006 0x70c3724021804e)) (q (w 0x1ce400386f90042 0x47c01a4021804e 0x1c9c003843d02a2 0x29bc0058003004e) (w 0x5410840258042 0x41c023870c802b 0x1b94393843d03ae 0x1841598080805f))) (q (q (w 0x283c11d801d051e 0x25c069806713f6 0x1d2c35489e5134a 0xc60dd8727017e) (w 0x94372802f0c36 0x29bc39c80030042 0x1e013800b000e 0x2e41a88e50b7d)) (q (w 0xe42ae807d00b9 0xafc05687368043 0x1c9438488f50922 0x4a012c7350e4e) (w 0x2d415f88a7007e 0xb7407486a50e8e 0x3c01280bb000e 0x112013c20d000e))))) (q (q (q (q (w 0x8600380270042 0x1452013c0ad0921 0xfd405b855312fe 0x227c1e883d5079a) (w 0x1f32017c0690a4a 0xbc44f8131079a 0xc740d8402f8a4a 0x3c0038024806b)) (q (w 0x1c2c15f8012804b 0xfc352873b0e8e 0x2ec08c8115125a 0x4e012800f000e) (w 0x9615f811f03b9 0x10dc23280bd00d9 0xc042c283ff0832 0x9437c403784e2))) (q (q (w 0x179c0998631006e 0xcdc0bf81bf04e2 0x1ce42d885af0676 0x1d2c3548021000e) (w 0x1c343ab82bf0e4e 0x732009c00f0026 0x1cec03f4025838a 0x1c075892d0d4a)) (q (w 0x17a01bc013008a 0xad405f8039810a 0x1c01b87570dca 0x4e00980450042) (w 0x4c00382dd0cd5 0xd600080348043 0x4540698c5b0f9d 0x199401a86630e2e)))) (q (q (q (w 0x181432d80210f2a 0x19fa010c0130cda 0x1c010803591ea 0x2c9a010c0130cda) (w 0x19e400d80611382 0x6bc02c86bf003a 0x196c235897903ce 0x199407186d508ca)) (q (w 0x19ac201865d0ce2 0x1ac0cf401b8026 0x412b825d173e 0x1bc14f801b02be) (w 0x19f415282bd0572 0x4c33580c30166 0x12145d440018aba 0x1b5412c865b0b5e))) (q (q (w 0xbc2928665113e 0x100c00081450cf2 0x199c335867d000e 0x15409240018026) (w 0xb9419a82fd0082 0x199407182e10f66 0xa7c0a3823b023e 0xa9415e82b900de)) (q (w 0x2cc33e865d0ce2 0x19ac06280c30aba 0x237444f401b8026 0x6c0a286790a4a) (w 0x13fc33e80070002 0x8401a80130cce 0x4c33680070cde 0x3c5b3866c8003)))))) (q (q (q (q (q (w 0x4c000803b0cca 0x19fc422866e8003 0x600980070002 0x19bc336807906d5) (w 0x19ac32e8671000e 0x674029401b8026 0xbf412485e105ca 0x1e5401980c3018a)) (q (w 0x196c0f9866501c6 0x3e415e82b908e6 0x9c24882a50562 0x19f432e8671000e) (w 0x19bc00d86770cd6 0x4c000866d0cce 0x19fc00388448003 0x4c33780130002))) (q (q (w 0x19422f80948003 0x38400c82ab13b6 0x45408c88d90072 0x19ac33e80070f2a) (w 0x157400d80130cc6 0x4c3368001001e 0xa446286868003 0x4fc0038725000a)) (q (w 0x1c9c0008045011a 0x27ec03d83768027 0x1c0028727002e 0x1cdc00f80450002) (w 0xa40258090802f 0x1a1c03d8c11063a 0x14235847312da 0x400387250922)))) (q (q (q (w 0x6e393801f008a 0x1cdc00388f50e4d 0x1da00dc01b0e4a 0xde400c803f075e) (w 0x10e408a81190922 0x1a9439d82170e72 0x6c05d801d85ba 0x44343401b800e)) (q (w 0x1c940158605000a 0x4600f80450002 0x5c01180130945 0xa7c5e68009000a) (w 0x7c08f80110166 0x1600d80450002 0x52416180ab11a1 0x1c2004c00102a2))) (q (q (w 0x46c087816b08d6 0x1ce401e80568023 0x243422f86a50e76 0x10dc04d803f00e2) (w 0x46421c8019022a 0x4c08f89fa8027 0x34c21b83fd0022 0x1c00481cd022a)) (q (w 0x1405d80010056 0x7bc14540118036 0x1c408a801308d6 0x20d420e80fc802f) (w 0x5c445380d30016 0x42405d8007002e 0x1400d800b8002 0x4c235810e803f))))) (q (q (q (q (w 0xc4372401380e2 0xa5c01640218e72 0x125407586a50e76 0x64010892d0922) (w 0x45408c803f0872 0x7c0e680130022 0x6c00280bb0006 0x1d2002c0070002)) (q (w 0xdac1bc82410be6 0x112008c491092a 0x1b8a009c00f125a 0x4c352873b00fe) (w 0x1c002800f008a 0x114003801c8027 0x9200cc00f0aba 0x80c248846b021e))) (q (q (w 0xc00780070076 0x73200dc0010032 0x4c101800b0042 0x3c02280010006) (w 0x19b2002c0050032 0x19bc33880070022 0x2e25c80050cd6 0x19dc03a8b4700a5)) (q (w 0x341b5813d06d2 0x31433f846b07be 0x23d424884950186 0x19743388001003a) (w 0x19ac33684030cde 0x140058675000e 0x11a402181168017 0xf9c03a805301c2)))) (q (q (q (w 0x124424a80c3018a 0x100c0058679003a 0x197433880070cda 0x2e002866b0cde) (w 0x1edc04589a30cc9 0x19ac08d810f08d6 0xc002866d0cde 0x1c01a80010016)) (q (w 0x197c002866d0cde 0x41c2f487ce801b 0x5c33f801502e2 0x196c000800311ea) (w 0x2c00486630d5e 0x19bc335866d000e 0x2c004855d000a 0x40058003001a))) (w 0x6c33f4001800a 0x4337800711ea 0x50cda 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h64 h76 h79 h95 h97 h103 h111 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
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
  have good : Claims4 f s2048830 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1187,Z2067,Z3521⟩,⟨Z388,(R u82 Z1332 82),Z2351,Z3943⟩,⟨Z710,Z1504,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4060⟩,⟨(R u82 Z997 82),(R u34 Z1812 34),Z2978,Z4165⟩⟩,⟨⟨(R u65 Z115 65),Z1217,(R u98 Z2151 98),Z3799⟩,⟨(R u65 Z443 65),(R (R Z1392 u95 95) u123 123),Z2525,(R Z3995 u107 107)⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),Z1539,Z2778,Z4095⟩,⟨Z1046,(R u103 Z1882 103),Z3016,Z1046⟩⟩,⟨⟨(R u1 Z206 1),Z1242,Z2227,Z3901⟩,⟨(R u15 Z524 15),Z1421,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4018⟩,⟨(R u82 Z912 82),Z1646,Z2871,(R Z4128 u109 109)⟩,⟨(R u18 Z1088 18),(R u98 Z1944 98),(R (R Z3122 u123 123) u128 128),(R u18 Z1088 18)⟩⟩,⟨⟨Z287,Z1285,Z2285,(R Z3922 u76 76)⟩,⟨(R u15 Z633 15),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2671,(R Z4039 u107 107)⟩,⟨Z952,(R u98 Z1740 98),Z2922,Z4146⟩,⟨Z1135,Z2025,Z3321,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1192,Z2083,Z3632⟩,⟨Z401,Z1343,(R (R Z2376 u109 109) u112 112),(R Z3951 u109 109)⟩,⟨Z720,Z1516,Z2732,(R Z4068 u107 107)⟩,⟨(R u82 Z1008 82),(R u98 Z1828 98),Z2992,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1224,(R u98 Z2160 98),Z3823⟩,⟨(R u65 Z450 65),Z1397,(R u34 (R u18 Z2551 18) 34),(R Z3999 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1545,Z2783,(R Z4116 u107 107)⟩,⟨Z1057,(R u34 Z1906 34),Z3091,Z1057⟩⟩,⟨⟨(R u1 Z213 1),Z1259,Z2232,(R Z3908 u109 109)⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z1429,(R (R Z2641 u119 119) u123 123),(R Z4024 u109 109)⟩,⟨Z924,(R (R Z1655 u95 95) u128 128),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4132 u109 109)⟩,⟨(R u82 Z1107 82),Z1955,(R (R (R Z3199 u61 61) u64 64) u190 190),(R u82 Z1107 82)⟩⟩,⟨⟨(R u15 Z305 15),(R u18 Z1299 18),(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z3926 u76 76)⟩,⟨Z643,Z1479,Z2680,Z4045⟩,⟨Z962,Z1754,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4151⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2031,Z3445,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨Z88,Z1202,(R u34 Z2125 34),Z3642⟩,⟨Z405,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3959⟩,⟨(R u15 Z735 15),Z1529,(R (R Z2747 u119 119) u125 125),Z4073⟩,⟨(R u82 Z1012 82),(R u98 Z1839 98),Z2998,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1228,Z2174,Z3849⟩,⟨(R (R Z509 u66 66) u76 76),Z1401,(R u98 (R u82 Z2577 82) 98),Z4008⟩,⟨(R u82 (R u65 Z866 65) 82),Z1551,Z2793,(R Z4120 u107 107)⟩,⟨Z1065,(R u34 Z1917 34),(R (R (R Z3096 u59 59) u64 64) u188 188),Z1065⟩⟩,⟨⟨(R u65 Z232 65),Z1265,Z2240,Z3913⟩,⟨(R (R Z590 u16 16) u140 140),(R Z1444 u76 76),(R (R Z2646 u119 119) u123 123),Z4028⟩,⟨Z937,(R u34 (R u1 Z1666 1) 34),Z2898,(R Z4136 u112 112)⟩,⟨(R u82 Z1114 82),(R u111 (R u103 Z1989 103) 111),Z3221,(R u82 Z1114 82)⟩⟩,⟨⟨(R u103 Z330 103),(R u18 Z1306 18),Z2332,(R Z3932 u76 76)⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1496 u95 95) u125 125),Z2691,Z4050⟩,⟨Z966,(R u103 Z1779 103),(R (R Z2960 u123 123) u125 125),Z4155⟩,⟨Z1167,(R u103 Z2043 103),Z3493,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1213,(R u34 Z2134 34),Z3745⟩,⟨(R u1 Z423 1),Z1381,Z2499,Z3984⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1534,Z2753,Z4078⟩,⟨Z1038,Z1852,Z3007,Z1038⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1234,(R (R (R Z2195 u47 47) u59 59) u171 171),(R Z3895 u76 76)⟩,⟨(R u15 Z518 15),Z1407,Z2594,Z4014⟩,⟨(R u82 Z906 82),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2802,(R (R Z4124 u109 109) u112 112)⟩,⟨Z1074,(R u98 Z1937 98),Z3117,Z1074⟩⟩,⟨⟨(R u65 Z239 65),Z1274,(R (R (R Z2272 u76 76) u107 107) u112 112),Z3917⟩,⟨Z628,Z1453,Z2654,Z4032⟩,⟨Z948,(R u98 Z1735 98),(R (R Z2909 u119 119) u128 128),(R Z4140 u112 112)⟩,⟨Z1126,(R u111 (R u103 Z1999 103) 111),(R (R Z3227 u125 125) u128 128),Z1126⟩⟩,⟨⟨(R u103 Z342 103),(R u82 Z1323 82),Z2341,(R Z3936 u76 76)⟩,⟨(R (R Z695 u16 16) u142 142),Z1500,Z2696,(R Z4056 u112 112)⟩,⟨(R u18 Z972 18),(R u34 Z1800 34),Z2965,Z4161⟩,⟨(R (R Z1180 u95 95) u119 119),Z2056,Z3500,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1189,Z2076,Z3553⟩,⟨Z395,(R u82 Z1334 82),Z2354,Z3945⟩,⟨Z713,Z1510,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4061⟩,⟨(R u82 Z998 82),(R u34 Z1813 34),Z2989,Z4166⟩⟩,⟨⟨(R u65 Z116 65),Z1218,(R u98 Z2154 98),Z3800⟩,⟨(R u65 Z446 65),(R (R Z1393 u95 95) u123 123),(R Z2537 u97 97),(R Z3996 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1540,Z2779,Z4101⟩,⟨Z1048,(R u103 Z1894 103),Z3017,Z1048⟩⟩,⟨⟨(R u1 Z207 1),Z1247,Z2228,Z3902⟩,⟨(R u15 Z525 15),Z1424,Z2624,Z4019⟩,⟨(R u82 Z914 82),Z1649,Z2875,(R Z4129 u109 109)⟩,⟨(R u18 Z1089 18),(R u98 Z1948 98),Z3177,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1286,(R (R (R Z2297 u47 47) u61 61) u173 173),(R Z3923 u76 76)⟩,⟨(R u15 Z634 15),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2673,(R Z4040 u109 109)⟩,⟨Z953,(R u98 Z1742 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4147⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2026,Z3325,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1196,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3635⟩,⟨Z402,Z1355,(R (R Z2377 u109 109) u112 112),(R Z3952 u112 112)⟩,⟨Z721,Z1520,Z2733,(R Z4069 u109 109)⟩,⟨(R u82 Z1009 82),(R u98 Z1836 98),Z2994,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1225,(R u98 Z2161 98),Z3845⟩,⟨(R u65 Z452 65),Z1398,(R u34 (R u18 Z2557 18) 34),(R Z4000 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1546,Z2787,(R Z4117 u107 107)⟩,⟨Z1058,(R u34 Z1910 34),(R (R (R Z3092 u59 59) u64 64) u188 188),Z1058⟩⟩,⟨⟨(R u65 Z226 65),Z1260,Z2233,(R Z3909 u112 112)⟩,⟨(R (R (R Z561 u76 76) u79 79) u107 107),Z1433,(R (R Z2642 u119 119) u123 123),(R Z4025 u112 112)⟩,⟨Z926,(R (R Z1656 u95 95) u128 128),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4133 u112 112)⟩,⟨(R u82 Z1108 82),(R u103 Z1985 103),(R (R (R Z3200 u61 61) u64 64) u190 190),(R u82 Z1108 82)⟩⟩,⟨⟨(R u15 Z308 15),(R u18 Z1302 18),Z2329,(R (R Z3929 u76 76) u107 107)⟩,⟨Z650,Z1481,Z2681,Z4046⟩,⟨Z963,Z1766,Z2946,Z4152⟩,⟨Z1156,(R Z2034 u39 39),Z3488,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1210,(R u34 Z2128 34),Z3651⟩,⟨(R u1 Z411 1),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3960⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),Z1530,(R (R Z2748 u119 119) u125 125),Z4074⟩,⟨Z1021,(R u98 Z1840 98),Z3001,Z1021⟩⟩,⟨⟨(R u65 Z130 65),Z1229,Z2185,Z3854⟩,⟨Z512,Z1402,(R u98 (R u82 Z2583 82) 98),Z4009⟩,⟨(R u18 (R Z900 u2 2) 18),Z1606,Z2794,(R Z4121 u107 107)⟩,⟨Z1069,(R u34 Z1918 34),Z3111,Z1069⟩⟩,⟨⟨(R u65 Z233 65),Z1268,Z2241,Z3914⟩,⟨Z618,(R Z1446 u76 76),Z2647,Z4029⟩,⟨Z938,(R u34 (R u1 Z1668 1) 34),Z2901,(R Z4137 u112 112)⟩,⟨(R u82 Z1115 82),(R u103 Z1991 103),(R (R Z3224 u125 125) u128 128),(R u82 Z1115 82)⟩⟩,⟨⟨Z332,(R u82 Z1316 82),Z2333,(R Z3933 u76 76)⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1497 u95 95) u125 125),Z2692,Z4051⟩,⟨Z967,(R u103 Z1791 103),(R (R Z2961 u123 123) u125 125),Z4156⟩,⟨(R Z1176 u95 95),(R u103 Z2044 103),Z3495,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1214,(R u34 Z2135 34),Z3756⟩,⟨(R u1 Z424 1),(R Z1388 u95 95),Z2511,Z3985⟩,⟨Z817,Z1535,Z2755,(R Z4081 u107 107)⟩,⟨Z1039,Z1872,Z3010,Z1039⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1235,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3896⟩,⟨(R u15 Z519 15),Z1411,Z2610,Z4015⟩,⟨(R u82 Z907 82),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2804,(R Z4125 u109 109)⟩,⟨Z1076,(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128),Z1076⟩⟩,⟨⟨Z244,Z1277,(R (R (R Z2274 u76 76) u107 107) u112 112),(R Z3918 u76 76)⟩,⟨(R u15 Z630 15),Z1455,Z2655,Z4033⟩,⟨Z949,(R u98 Z1736 98),(R (R Z2910 u119 119) u128 128),Z4142⟩,⟨Z1129,(R u111 (R u103 Z2002 103) 111),(R Z3229 u128 128),Z1129⟩⟩,⟨⟨(R u103 Z345 103),(R u82 Z1325 82),Z2343,(R Z3937 u76 76)⟩,⟨Z700,Z1501,Z2697,Z4057⟩,⟨(R u18 Z981 18),(R u34 Z1802 34),Z2966,Z4162⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2063 u112 112),Z3505,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1190,Z2077,Z3560⟩,⟨Z399,Z1337,Z2374,Z3946⟩,⟨Z717,Z1513,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4063⟩,⟨(R u82 Z1000 82),(R u98 Z1826 98),Z2990,Z4167⟩⟩,⟨⟨(R u65 Z117 65),Z1222,(R u98 Z2157 98),Z3813⟩,⟨(R u65 Z447 65),Z1394,(R Z2538 u97 97),(R Z3997 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1541,Z2781,(R (R Z4114 u107 107) u109 109)⟩,⟨Z1051,(R (R Z1903 u97 97) u109 109),Z3071,Z1051⟩⟩,⟨⟨(R u1 Z211 1),Z1248,Z2229,Z3903⟩,⟨(R u15 Z530 15),Z1425,Z2630,Z4020⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1653 u95 95),Z2878,(R Z4130 u109 109)⟩,⟨(R u18 Z1094 18),(R u98 Z1949 98),Z3194,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1288,(R (R (R Z2299 u47 47) u61 61) u173 173),(R Z3924 u76 76)⟩,⟨Z637,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2678,(R Z4041 u112 112)⟩,⟨Z960,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4148⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2027,Z3327,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1197,Z2117,Z3639⟩,⟨Z403,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2446,Z3954⟩,⟨Z722,Z1527,Z2736,(R Z4070 u112 112)⟩,⟨(R u82 Z1010 82),(R u98 Z1837 98),Z2995,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1226,(R u98 Z2163 98),Z3847⟩,⟨Z455,Z1399,(R u34 (R u18 Z2560 18) 34),Z4004⟩,⟨(R u82 (R u65 Z862 65) 82),Z1547,Z2788,(R Z4118 u107 107)⟩,⟨Z1063,(R u34 Z1911 34),(R (R (R Z3093 u59 59) u64 64) u188 188),Z1063⟩⟩,⟨⟨(R u65 Z227 65),Z1262,Z2235,Z3911⟩,⟨(R (R (R Z563 u76 76) u79 79) u107 107),Z1438,(R Z2643 u119 119),Z4026⟩,⟨Z935,(R (R Z1657 u95 95) u128 128),(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z4134 u112 112)⟩,⟨(R u82 Z1109 82),(R u111 (R u103 Z1986 103) 111),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z314 15),(R u18 Z1303 18),Z2330,(R (R Z3930 u76 76) u109 109)⟩,⟨Z652,Z1490,Z2682,Z4048⟩,⟨Z964,(R Z1769 u39 39),Z2947,Z4153⟩,⟨Z1158,(R u103 Z2040 103),Z3489,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1211,(R u34 Z2131 34),Z3661⟩,⟨(R u1 Z417 1),Z1369,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3981⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1532,(R (R Z2750 u119 119) u125 125),Z4075⟩,⟨Z1023,(R u98 Z1841 98),Z3003,Z1023⟩⟩,⟨⟨Z139,Z1230,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3866⟩,⟨(R u15 Z513 15),Z1404,(R u98 (R u82 Z2586 82) 98),Z4010⟩,⟨(R u82 Z902 82),Z1617,Z2795,(R Z4122 u107 107)⟩,⟨Z1070,(R u34 Z1922 34),Z3112,Z1070⟩⟩,⟨⟨(R u65 Z237 65),Z1271,Z2242,Z3915⟩,⟨(R u15 Z621 15),Z1447,Z2652,Z4030⟩,⟨Z940,(R u34 (R u1 Z1669 1) 34),(R (R Z2906 u119 119) u128 128),(R Z4138 u112 112)⟩,⟨(R u82 Z1120 82),(R u111 (R u103 Z1993 103) 111),(R (R Z3225 u125 125) u128 128),(R u82 Z1120 82)⟩⟩,⟨⟨(R u103 Z333 103),(R u82 Z1319 82),Z2337,(R Z3934 u76 76)⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1498 u125 125),Z2693,(R Z4054 u107 107)⟩,⟨Z969,(R (R Z1796 u97 97) u107 107),(R Z2962 u123 123),Z4157⟩,⟨(R (R Z1177 u95 95) u119 119),(R u103 Z2047 103),Z3496,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1215,(R u98 Z2145 98),Z3765⟩,⟨(R u65 Z434 65),(R (R Z1389 u95 95) u123 123),Z2512,Z3986⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z1536,Z2767,(R Z4083 u109 109)⟩,⟨Z1043,(R Z1875 u39 39),Z3013,Z1043⟩⟩,⟨⟨Z194,Z1236,Z2223,Z3899⟩,⟨Z521,Z1412,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4016⟩,⟨(R u82 Z909 82),Z1643,Z2805,(R Z4126 u109 109)⟩,⟨(R u18 Z1081 18),(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128),(R u18 Z1081 18)⟩⟩,⟨⟨Z275,Z1280,Z2281,(R Z3920 u76 76)⟩,⟨(R u15 Z631 15),Z1464,Z2656,Z4034⟩,⟨Z950,(R u98 Z1737 98),(R Z2911 u128 128),Z4144⟩,⟨Z1130,(R (R u103 Z2007 103) u119 119),Z3317,Z1130⟩⟩,⟨⟨Z353,(R u82 Z1328 82),Z2345,(R Z3938 u76 76)⟩,⟨Z701,Z1502,Z2699,Z4058⟩,⟨(R u18 Z982 18),(R u34 Z1810 34),Z2968,Z4163⟩,⟨Z1182,Z2064,Z3506,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1191,Z2080,Z3613⟩,⟨Z400,Z1341,Z2375,(R Z3950 u107 107)⟩,⟨Z718,Z1515,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4064⟩,⟨(R u82 Z1007 82),(R u98 Z1827 98),Z2991,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1223,(R u98 Z2158 98),Z3817⟩,⟨(R u65 Z449 65),Z1395,(R Z2539 u97 97),(R Z3998 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1542,Z2782,(R (R Z4115 u107 107) u112 112)⟩,⟨Z1053,Z1905,Z3085,Z1053⟩⟩,⟨⟨(R u1 Z212 1),Z1254,Z2230,(R Z3907 u107 107)⟩,⟨(R u15 Z531 15),Z1427,Z2636,(R Z4023 u107 107)⟩,⟨Z917,(R (R Z1654 u95 95) u128 128),(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4131 u109 109)⟩,⟨(R u82 Z1103 82),(R u98 Z1950 98),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u82 Z1103 82)⟩⟩,⟨⟨Z300,(R u18 Z1290 18),(R (R (R Z2300 u47 47) u61 61) u173 173),(R Z3925 u76 76)⟩,⟨Z638,Z1478,Z2679,Z4043⟩,⟨Z961,Z1746,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4150⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2028,Z3328,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1200,(R u34 Z2122 34),Z3641⟩,⟨Z404,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3957⟩,⟨Z723,Z1528,Z2745,Z4072⟩,⟨(R u82 Z1011 82),(R u98 Z1838 98),Z2997,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1227,Z2172,Z3848⟩,⟨(R (R Z507 u66 66) u76 76),Z1400,(R u34 (R u18 Z2561 18) 34),Z4006⟩,⟨(R u82 (R u65 Z864 65) 82),Z1548,Z2789,(R Z4119 u107 107)⟩,⟨Z1064,(R u34 Z1916 34),(R (R (R Z3094 u59 59) u64 64) u188 188),Z1064⟩⟩,⟨⟨(R u65 Z231 65),Z1264,Z2236,Z3912⟩,⟨(R (R Z588 u16 16) u140 140),(R Z1441 u76 76),(R (R Z2645 u119 119) u123 123),Z4027⟩,⟨Z936,(R u34 (R u1 Z1663 1) 34),Z2897,(R Z4135 u112 112)⟩,⟨(R u82 Z1113 82),(R u103 Z1988 103),Z3220,(R u82 Z1113 82)⟩⟩,⟨⟨(R u15 Z317 15),(R u18 Z1305 18),Z2331,(R (R Z3931 u76 76) u112 112)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1495 u95 95) u125 125),Z2690,Z4049⟩,⟨Z965,(R u103 Z1778 103),(R (R Z2959 u123 123) u125 125),Z4154⟩,⟨Z1161,(R u103 Z2041 103),Z3491,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1212,(R u34 Z2132 34),Z3691⟩,⟨(R u1 Z420 1),Z1370,Z2488,Z3982⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1533,(R (R Z2752 u119 119) u125 125),Z4077⟩,⟨Z1027,Z1850,Z3004,Z1027⟩⟩,⟨⟨Z186,Z1231,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3868⟩,⟨(R u15 Z517 15),Z1406,(R u98 (R u82 Z2587 82) 98),Z4012⟩,⟨(R u82 Z903 82),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2799,(R Z4123 u107 107)⟩,⟨Z1072,(R u98 Z1936 98),Z3113,Z1072⟩⟩,⟨⟨(R u65 Z238 65),Z1273,(R (R (R Z2271 u76 76) u107 107) u112 112),Z3916⟩,⟨(R u15 Z622 15),Z1452,Z2653,Z4031⟩,⟨Z941,(R u34 (R Z1729 u2 2) 34),(R (R Z2907 u119 119) u128 128),(R Z4139 u112 112)⟩,⟨(R u82 Z1121 82),(R u111 (R u103 Z1995 103) 111),(R (R Z3226 u125 125) u128 128),(R u82 Z1121 82)⟩⟩,⟨⟨(R u103 Z336 103),(R u82 Z1322 82),Z2339,(R Z3935 u76 76)⟩,⟨(R (R Z694 u16 16) u142 142),(R (R Z1499 u95 95) u125 125),Z2695,(R Z4055 u109 109)⟩,⟨Z970,Z1799,(R (R Z2964 u123 123) u125 125),Z4158⟩,⟨(R (R Z1179 u95 95) u119 119),Z2053,Z3498,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1216,(R u98 Z2148 98),Z3774⟩,⟨(R u65 Z437 65),(R (R Z1390 u95 95) u123 123),Z2513,Z3988⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),Z1538,Z2768,(R Z4085 u112 112)⟩,⟨Z1044,(R u103 Z1881 103),Z3015,Z1044⟩⟩,⟨⟨(R u1 Z205 1),Z1239,Z2224,Z3900⟩,⟨Z522,Z1413,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4017⟩,⟨(R u82 Z910 82),Z1644,Z2859,(R Z4127 u109 109)⟩,⟨(R u18 Z1087 18),(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128),(R u18 Z1087 18)⟩⟩,⟨⟨Z276,Z1282,Z2283,(R Z3921 u76 76)⟩,⟨(R u15 Z632 15),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2665,Z4035⟩,⟨Z951,(R u98 Z1739 98),Z2912,Z4145⟩,⟨Z1132,Z2011,Z3318,Z1132⟩⟩,⟨⟨Z387,(R u82 Z1329 82),Z2348,(R Z3939 u76 76)⟩,⟨Z705,Z1503,Z2700,Z4059⟩,⟨(R u18 Z983 18),(R u34 Z1811 34),Z2969,Z4164⟩,⟨Z1184,Z2065,Z3517,Z1184⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
