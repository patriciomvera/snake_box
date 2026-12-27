import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 14630469662) (lf 155659) (lf 155659)) (lf 15906349229) (lf 5436465225) (lf 134706483716307)) (node (node (lf 7674638256168252833928) (lf 16241279043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443154611) (lf 12617996332616565440534) (lf 3440927)) (node (lf 121506572230805) (lf 4094124085) (lf 6510321741) (lf 3162451)) (node (lf 10847144912192706764834) (lf 14564335817) (lf 1612345848116297766) (lf 3383707))) (node (node (node (lf 11342585993) (lf 15435874339) (lf 11342585993) (lf 11342585993)) (lf 96768768688270) (lf 1008921229322190992) (lf 16712114393)) (node (node (lf 47830836387863) (lf 128657222615126) (lf 47830836387863) (lf 47830836387863)) (lf 1396146124410372118) (lf 12691760790363645214744) (lf 3359023)) (node (lf 10551960966121102983190) (lf 175925887434784) (lf 6510338139) (lf 3244381)) (node (lf 7046832169) (lf 120410416455883) (lf 136904835670185) (lf 119856431841296))) (node (node (node (lf 112161729937549) (lf 16644423726) (lf 112161729937549) (lf 112161729937549)) (lf 97318524493969) (lf 119861130461395) (lf 3129438)) (node (node (lf 6789122479188201341064) (lf 15435874405) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11511025036863824265240) (lf 136904298930329) (lf 3391803)) (node (lf 2214830097) (lf 125358554317000) (lf 12986944728738600517664) (lf 3178857)) (node (lf 58827831877675) (lf 7315628109) (lf 129758144512170) (lf 117657945423896))) (node (node (node (lf 13892968591) (lf 119859250413626) (lf 13892968591) (lf 13892968591)) (lf 133602945179827) (lf 14295916693) (lf 3383707)) (node (lf 85232590831888008332066826) (lf 1414163272303001642) (lf 120410684874907) (lf 3342661)) (node (lf 811043) (lf 14430101703) (lf 133056343867619) (lf 3391859)) (node (lf 3288703019) (lf 44535523106831) (lf 7315726385) (lf 117658213859356)))) (node (node (node (node (lf 1237129) (lf 15435874334) (lf 1237129) (lf 1237129)) (lf 26941189349415) (lf 6510223437) (lf 134156727894194)) (node (node (lf 5570224147) (lf 123159127523406) (lf 5570224147) (lf 5570224147)) (lf 12685058197) (lf 118211661586583) (lf 3178789)) (node (lf 121506572181645) (lf 4094009373) (lf 123709890978005) (lf 3408215)) (node (lf 12282306727) (lf 8560262142083443769480) (lf 128108608413863) (lf 3506559))) (node (node (node (lf 92919001391241) (lf 100067235512366) (lf 92919001391241) (lf 92919001391241)) (lf 3288719405) (lf 50033618231379) (lf 16712016089)) (node (node (lf 47832446984211) (lf 14630559834) (lf 47832446984211) (lf 47832446984211)) (lf 828762948696850582) (lf 119311441764505) (lf 3522863)) (node (lf 1318945) (lf 614467) (lf 6376087639) (lf 3408225)) (node (lf 12416524455) (lf 119860593524939) (lf 1117020815994978472) (lf 126453501706256))) (node (node (node (lf 25840603766799) (lf 117659958689846) (lf 25840603766799) (lf 25840603766799)) (lf 97318323159184) (lf 1744981) (lf 3187075)) (node (node (lf 7969822190145161576584) (lf 16241279077) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297257) (lf 1794139) (lf 3375425)) (node (lf 6509830169) (lf 56630687899719) (lf 123709890961569) (lf 3391851)) (node (lf 58827831861259) (lf 15906480331) (lf 1941613) (lf 15369175064))) (node (node (node (lf 82209907429036952849072140) (lf 126456320278586) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 133053122248883) (lf 16443482325) (lf 3457297)) (node (lf 14631010459) (lf 103916399648939) (lf 120960977551514) (lf 3342663)) (node (lf 1482921) (lf 5436416071) (lf 860261) (lf 3309941)) (node (lf 4094042157) (lf 12322848423588720590862) (lf 202317388120112) (lf 15369207836)))) (node (node (node (node (lf 1368207) (lf 11677319203) (lf 1368207) (lf 1368207)) (lf 1360113478899417126) (lf 6510223377) (lf 7852679253)) (node (node (lf 10182981059645284720658) (lf 128656685744206) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1499191) (lf 118761685827734) (lf 3309861)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 121510733389981) (lf 3539287)) (node (lf 127005875364007) (lf 58829979623499) (lf 127558852591782) (lf 9663922192))) (node (node (node (lf 2885804043) (lf 117659421818926) (lf 2885804043) (lf 2885804043)) (lf 3288719377) (lf 50033618214931) (lf 7852630109)) (node (node (lf 14429659287) (lf 133055537627226) (lf 14429659287) (lf 14429659287)) (lf 101167352037526) (lf 136903762043081) (lf 3326259)) (node (lf 53328528793629) (lf 696393) (lf 6376054815) (lf 3162467)) (node (lf 15637815465) (lf 1679437) (lf 1630362445917470794) (lf 85772107743256))) (node (node (node (lf 43432789794827) (lf 15369420854) (lf 43432789794827) (lf 43432789794827)) (lf 63225878454323) (lf 6241853525) (lf 3285391)) (node (node (lf 50029859676187) (lf 128658296356966) (lf 50029859676187) (lf 50029859676187)) (lf 833265998702641304) (lf 50033349713947) (lf 3506497)) (node (lf 123705863938193) (lf 12027736550504451858498) (lf 1013430876934635680) (lf 3285391)) (node (lf 102816082665643) (lf 14027432077) (lf 7315742765) (lf 16644243480))) (node (node (node (lf 114910844559501) (lf 13825065027) (lf 114910844559501) (lf 114910844559501)) (lf 7852171315) (lf 1761367) (lf 3424537)) (node (lf 33537319477261) (lf 103366643761306) (lf 53332555817045) (lf 3244363)) (node (lf 1876149) (lf 7047094345) (lf 1908965) (lf 3187075)) (node (lf 11879686315) (lf 936862535504150670) (lf 64329148555347) (lf 16644276252)))) (node (node (node (node (lf 1630375) (lf 14362001443) (lf 1630375) (lf 1630375)) (lf 97318524510351) (lf 114912858284177) (lf 136905641320629)) (node (node (lf 116560313417877) (lf 123159664394326) (lf 116560313417877) (lf 116560313417877)) (lf 30239992635415) (lf 53332287348809) (lf 3162411)) (node (lf 18144022454295) (lf 4094107681) (lf 1008927827197329564) (lf 3391835)) (node (lf 3288670247) (lf 58829979607051) (lf 7047274537) (lf 102264245534736))) (node (node (node (lf 5033517067) (lf 15369355310) (lf 5033517067) (lf 5033517067)) (lf 3288670225) (lf 120410953392339) (lf 208914994790492)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 3825655849) (lf 123709622493337) (lf 3506487)) (node (lf 2214846481) (lf 1876169) (lf 53332555800609) (lf 3424615)) (node (lf 8560118009301034123400) (lf 5167996941) (lf 130307900334283) (lf 100065759117336))) (node (node (node (lf 9961593105863934074890) (lf 16644489270) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 92484965266054652776169490) (lf 6241820693) (lf 3449251)) (node (node (lf 32437673615371) (lf 16644915306) (lf 32437673615371) (lf 32437673615371)) (lf 33539064487979) (lf 12765570287405265141786) (lf 3195205)) (node (lf 123156108083344) (lf 127008023060679) (lf 106994141352965631956762658) (lf 3482023)) (node (lf 102266259734699) (lf 8707854109071898132620) (lf 130307833233612) (lf 100066027552796))) (node (node (node (lf 7674566190327676371080) (lf 827459) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852236853) (lf 47834326425623) (lf 3375389)) (node (lf 88521223397525) (lf 4094124085) (lf 6241869901) (lf 3440975)) (node (lf 56628003282983) (lf 14027399367) (lf 57731273482311) (lf 3416479)) (node (lf 12685025453) (lf 1712209) (lf 1666395641519816786) (lf 12482723870))))) (node (node (node (node (node (lf 548875) (lf 15033171998) (lf 548875) (lf 548875)) (lf 15906218125) (lf 6510223439) (lf 134706483585203)) (node (node (lf 1812111379) (lf 2031683) (lf 1812111379) (lf 1812111379)) (lf 12685090997) (lf 119311441748167) (lf 3473695)) (node (lf 103914386186381) (lf 4094124061) (lf 53332555702301) (lf 3277139)) (node (lf 100617059377319) (lf 15638077641) (lf 1612345848116068390) (lf 3408255))) (node (node (node (lf 13490069641) (lf 15704342563) (lf 13490069641) (lf 13490069641)) (lf 96768768655502) (lf 1008921229322158224) (lf 16712114361)) (node (node (lf 47832447000599) (lf 133055269191766) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957927) (lf 12691792317210304249880) (lf 3440943)) (node (lf 10551960966121102983182) (lf 175925887369248) (lf 6510338135) (lf 3342685)) (node (lf 3825541129) (lf 129206509478091) (lf 1117020816129425608) (lf 123154966773776))) (node (node (node (lf 112161730035853) (lf 102266795671606) (lf 112161730035853) (lf 112161730035853)) (lf 97318457409704) (lf 133055269994707) (lf 2040033)) (node (node (lf 7969714099905612644488) (lf 15436914790) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974297) (lf 136903761928345) (lf 3506491)) (node (lf 6509830173) (lf 1630279) (lf 12986944728738600452128) (lf 3309929)) (node (lf 32438747488267) (lf 100344827939109294114947084) (lf 129758144315562) (lf 119856968712216))) (node (node (node (lf 113261375783055) (lf 123157785346106) (lf 113261375783055) (lf 113261375783055)) (lf 133603213615283) (lf 14832836821) (lf 3178761)) (node (lf 85232590957988797898440714) (lf 1414163272303001626) (lf 120960977617098) (lf 3162439)) (node (lf 368681) (lf 15503843527) (lf 133056612303075) (lf 3424627)) (node (lf 4094009387) (lf 43435743043599) (lf 7315529777) (lf 119857237147676)))) (node (node (node (node (lf 1368201) (lf 15704342558) (lf 1368201) (lf 1368201)) (lf 26941189349391) (lf 53331750395921) (lf 134156727763122)) (node (node (lf 3422773267) (lf 13825253454) (lf 3422773267) (lf 3422773267)) (lf 16443220149) (lf 118761685926086) (lf 3195173)) (node (lf 121508719730837) (lf 499757) (lf 123709890977997) (lf 3424599)) (node (lf 127005875314855) (lf 1663051) (lf 127008828350631) (lf 3539327))) (node (node (node (lf 110511187435657) (lf 102266258800686) (lf 110511187435657) (lf 110511187435657)) (lf 3288719405) (lf 63227757764691) (lf 16712016057)) (node (node (lf 47832447049751) (lf 15369715802) (lf 47832447049751) (lf 47832447049751)) (lf 101167352135846) (lf 123709622509769) (lf 3162419)) (node (lf 18144022470681) (lf 680003) (lf 6376087631) (lf 3490145)) (node (lf 15637749927) (lf 128656686547147) (lf 1925227) (lf 128652524994576))) (node (node (node (lf 43432789811215) (lf 119858981978166) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 5973385299) (lf 3195139)) (node (node (lf 7969822190145161560200) (lf 16242221170) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297241) (lf 51133398278219) (lf 3408193)) (node (lf 6509830161) (lf 56630687948871) (lf 15101305041) (lf 3457387)) (node (lf 90067113590792198824411146) (lf 13758980237) (lf 893035) (lf 126454038577176))) (node (node (node (lf 82209907429036952849072136) (lf 128655343566906) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 133053390684339) (lf 14832803989) (lf 3490065)) (node (lf 14631256219) (lf 102816351084699) (lf 990912328639266970) (lf 3424585)) (node (lf 1876137) (lf 5973286983) (lf 893029) (lf 3342709)) (node (lf 3288702989) (lf 12322848423038629232654) (lf 202317387923504) (lf 126454307012636)))) (node (node (node (node (lf 1630351) (lf 12214255651) (lf 1630351) (lf 1630351)) (lf 1360113478899417102) (lf 123709085573325) (lf 7852679221)) (node (node (lf 99516339658901) (lf 133054732320846) (lf 99516339658901) (lf 99516339658901)) (lf 31339772796967) (lf 118211594469526) (lf 3326245)) (node (lf 8117414157133615939724) (lf 103916332548268) (lf 123709890928797) (lf 3211609)) (node (lf 15503581351) (lf 58829979639883) (lf 127008761233574) (lf 9663963152))) (node (node (node (lf 5033287691) (lf 119858445107246) (lf 5033287691) (lf 5033287691)) (lf 401455) (lf 63227757748243) (lf 7852630077)) (node (node (lf 118209782161559) (lf 16644784218) (lf 118209782161559) (lf 118209782161559)) (lf 100617260679318) (lf 119311441666201) (lf 3359031)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 6375989279) (lf 3309923)) (node (lf 12416524425) (lf 5436448843) (lf 1630362445917470762) (lf 10200793112))) (node (node (node (lf 43433863536651) (lf 126456051843126) (lf 43433863536651) (lf 43433863536651)) (lf 32439284424723) (lf 7852466261) (lf 3293443)) (node (node (lf 50031738724379) (lf 133056342933606) (lf 50031738724379) (lf 50031738724379)) (lf 1116994424628740264) (lf 12765570287955625001034) (lf 3522881)) (node (lf 123705863905425) (lf 118211393167559) (lf 1859683) (lf 3375473)) (node (lf 129204361732267) (lf 15906611405) (lf 893005) (lf 10469228572))) (node (node (node (lf 114910844559497) (lf 14362001475) (lf 114910844559497) (lf 114910844559497)) (lf 4094107701) (lf 48934106587207) (lf 3244315)) (node (lf 85835946946058649289785356) (lf 846779546229620890) (lf 53332555817037) (lf 3342667)) (node (lf 125356406571176) (lf 7047159881) (lf 1941733) (lf 3219847)) (node (lf 12684992683) (lf 114363102478478) (lf 64329148555315) (lf 286750)))) (node (node (node (node (lf 891803995751956616) (lf 14630469667) (lf 891803995751956616) (lf 891803995751956616)) (lf 96218744414351) (lf 123709085573265) (lf 1103514964915290292)) (node (node (lf 1237015) (lf 14362124374) (lf 1237015) (lf 1237015)) (lf 1396146674501828646) (lf 53332287348761) (lf 3244331)) (node (lf 18144022454287) (lf 4094042145) (lf 1008927827197264028) (lf 3473755)) (node (lf 3825541159) (lf 99739700883462732043010058) (lf 13282128667113555558440) (lf 9664225296))) (node (node (node (lf 95118293082253) (lf 126455514972206) (lf 95118293082253) (lf 95118293082253)) (lf 401449) (lf 133605092925651) (lf 208914994790460)) (node (node (lf 48932092846103) (lf 128657893703776) (lf 48932092846103) (lf 48932092846103)) (lf 3825655833) (lf 136903762026649) (lf 3522871)) (node (lf 53328528793617) (lf 1745101) (lf 53332555735073) (lf 3457383)) (node (lf 1400875) (lf 6241787981) (lf 130307900137643) (lf 102264782405656))) (node (node (node (lf 11745239183) (lf 12482797626) (lf 11745239183) (lf 11745239183)) (lf 92487031301390908245950482) (lf 14564368595) (lf 3482023)) (node (node (lf 50029859659787) (lf 16644980850) (lf 50029859659787) (lf 50029859659787)) (lf 33539064487963) (lf 121510733439179) (lf 3227973)) (node (lf 319523) (lf 14430052551) (lf 106994141370980030466244642) (lf 3506545)) (node (lf 128654538801323) (lf 1695823) (lf 130307833233580) (lf 102265050841116))) (node (node (node (lf 7674638247921714299016) (lf 1876035) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416622771) (lf 12617996333166656897094) (lf 3490077)) (node (lf 103914654638235) (lf 4094124077) (lf 6241869853) (lf 3457359)) (node (lf 56628540203047) (lf 14564270279) (lf 57731273482279) (lf 3473789)) (node (lf 11879686285) (lf 53331750412365) (lf 1666395641519816754) (lf 548894))))) (node (node (node (node (node (lf 1161964990027153418) (lf 827422) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 8707709976289488486540) (lf 53331750412305) (lf 133605898215603)) (node (node (lf 1812127763) (lf 117661569302606) (lf 1812127763) (lf 1812127763)) (lf 12416622741) (lf 119311441748119) (lf 3490079)) (node (lf 121508719730843) (lf 4094074909) (lf 6510321693) (lf 3342675)) (node (lf 11745435815) (lf 15638143177) (lf 1612345298024710182) (lf 3441023))) (node (node (node (lf 11342651529) (lf 16241279011) (lf 11342651529) (lf 11342651529)) (lf 96218677297294) (lf 1008921229187940496) (lf 136905641238745)) (node (node (lf 30238650327059) (lf 16644751446) (lf 30238650327059) (lf 30238650327059)) (lf 101717107957911) (lf 123709622509781) (lf 3457327)) (node (lf 10551960966121102950414) (lf 175925618933792) (lf 6510338127) (lf 3318163)) (node (lf 7046897705) (lf 129207314784459) (lf 1117020816129425576) (lf 9664503824))) (node (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (lf 97318457409680) (lf 133055538430163) (lf 2031840)) (node (node (lf 7969822190145161576596) (lf 15704342629) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297269) (lf 9150593986187843240136) (lf 3522875)) (node (lf 2214797329) (lf 47834058006599) (lf 12986944728738332016672) (lf 3342697)) (node (lf 58827831894059) (lf 14027432139) (lf 1062978719843958954) (lf 123155503644696))) (node (node (node (lf 1187857) (lf 12483076154) (lf 1187857) (lf 1187857)) (lf 133603213631667) (lf 16443449557) (lf 3211535)) (node (lf 120409073885339) (lf 1414163272302936090) (lf 990912328639266970) (lf 3211591)) (node (lf 10773348927599370633250) (lf 15503909063) (lf 1876069) (lf 3473779)) (node (lf 3020251149) (lf 12322848423588720623686) (lf 7047094321) (lf 123155772080156)))) (node (node (node (node (lf 1630345) (lf 16241279006) (lf 1630345) (lf 1630345)) (lf 26941189316623) (lf 6510223433) (lf 133605831098546)) (node (node (lf 5570256915) (lf 15369617486) (lf 5570256915) (lf 5570256915)) (lf 16443154581) (lf 118761685926038) (lf 3227941)) (node (lf 6936696433977169445004) (lf 499741) (lf 123709890977949) (lf 3473751)) (node (lf 15503532199) (lf 50033081294923) (lf 127558852821190) (lf 83572547584016))) (node (node (node (lf 1812045835) (lf 11677491246) (lf 1812045835) (lf 1812045835)) (lf 3288719401) (lf 63228026200147) (lf 16711884985)) (node (node (lf 10256777044238889312274) (lf 126458467762266) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 101167352135830) (lf 136904298930391) (lf 3277107)) (node (lf 18144022470673) (lf 811075) (lf 6376087583) (lf 3514795)) (node (lf 12416589993) (lf 128657491853515) (lf 59930565173323) (lf 133050571571216))) (node (node (node (lf 43433863553039) (lf 123157516910646) (lf 43433863553039) (lf 43433863553039)) (lf 32439284441139) (lf 6241820755) (lf 3227907)) (node (node (lf 1269787) (lf 2031717) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 51133398278171) (lf 3440961)) (node (lf 88521223381137) (lf 12027664488512367419458) (lf 15101304993) (lf 3506539)) (node (lf 90068884478223274941366282) (lf 14832771277) (lf 7315742797) (lf 128653061865496))) (node (node (node (lf 82209907429036952849055752) (lf 133053390143546) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1482805) (lf 16443416725) (lf 3178773)) (node (lf 1286173) (lf 103366643826858) (lf 120410617757850) (lf 3162443)) (node (lf 1482925) (lf 7047028807) (lf 958565) (lf 3252619)) (node (lf 7315267629) (lf 114912858300615) (lf 202317119488048) (lf 128653330300956)))) (node (node (node (node (lf 1368215) (lf 12482723875) (lf 1368215) (lf 1368215)) (lf 1360113478899384334) (lf 114912858316945) (lf 13724904574675183108148)) (node (node (lf 117108525703317) (lf 16644685902) (lf 117108525703317) (lf 117108525703317)) (lf 31339772796951) (lf 1777753) (lf 3162407)) (node (lf 8117414155484147122316) (lf 103915929829532) (lf 123709890863261) (lf 3342681)) (node (lf 15503646887) (lf 50033081278475) (lf 1908841) (lf 95667175669776))) (node (node (node (lf 2885902347) (lf 123156980039726) (lf 2885902347) (lf 2885902347)) (lf 3288719377) (lf 102157552558725185994768402) (lf 7852499005)) (node (node (lf 14429905047) (lf 15033213024) (lf 14429905047) (lf 14429905047)) (lf 1515577) (lf 136903762043033) (lf 3424567)) (node (lf 2214846489) (lf 1679561) (lf 1843297) (lf 3342691)) (node (lf 15637881001) (lf 6241755211) (lf 1630362445917274154) (lf 10200834072))) (node (node (node (lf 43433863667727) (lf 128655075131446) (lf 43433863667727) (lf 43433863667727)) (lf 63225878470707) (lf 5973385237) (lf 3326211)) (node (node (lf 32437673615379) (lf 16644882534) (lf 32437673615379) (lf 32437673615379)) (lf 1116994424494424216) (lf 12765570287955625000986) (lf 3547567)) (node (lf 123156108116120) (lf 127007486189767) (lf 63229100089443) (lf 3408241)) (node (lf 129205167038635) (lf 14832738445) (lf 892973) (lf 10469269532))) (node (node (node (lf 114910844690577) (lf 14630469699) (lf 114910844690577) (lf 114910844690577)) (lf 3825639445) (lf 48934106587159) (lf 3277083)) (node (lf 85837127663781805736280084) (lf 102816283967642) (lf 6510321755) (lf 3375437)) (node (lf 1368103) (lf 5973286921) (lf 2007269) (lf 3375485)) (node (lf 11611234445) (lf 114363102445710) (lf 64329148424243) (lf 11677319198)))) (node (node (node (node (lf 1188972293469110281) (lf 15033172003) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 792729753094504590) (lf 123709085556881) (lf 1117027413064843444)) (node (node (lf 17044108140563) (lf 15369683030) (lf 17044108140563) (lf 17044108140563)) (lf 1396146674501828630) (lf 53332287332377) (lf 3309867)) (node (lf 18144022421519) (lf 3825606689) (lf 995415378645057692) (lf 3490139)) (node (lf 7046766631) (lf 99740291179273090748661770) (lf 136904835915977) (lf 113259361976336))) (node (node (node (lf 112710479126669) (lf 128654538260526) (lf 112710479126669) (lf 112710479126669)) (lf 401425) (lf 133605361361107) (lf 208914994659388)) (node (node (lf 84628054252200188107210772) (lf 133055940280416) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3825639449) (lf 136904298930377) (lf 3211577)) (node (lf 6509830175) (lf 1876173) (lf 53332287299617) (lf 3506535)) (node (lf 32438747504683) (lf 7315529805) (lf 129207851638955) (lf 10201096216))) (node (node (node (lf 13892722831) (lf 113262180548666) (lf 13892722831) (lf 13892722831)) (lf 92487031319405306755432466) (lf 14832804051) (lf 3514795)) (node (lf 50031738740763) (lf 33539064422427) (lf 121510733439131) (lf 3260741)) (node (lf 352291) (lf 15503794375) (lf 133606435250403) (lf 3539313)) (node (lf 128655344107691) (lf 44535523139655) (lf 130307430383788) (lf 10469531676))) (node (node (node (lf 7674638256168252850316) (lf 15435874371) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685058227) (lf 12617996333166656897046) (lf 3359007)) (node (lf 121506840682651) (lf 4094124061) (lf 6510321749) (lf 3490127)) (node (lf 10846928735012546469922) (lf 15638012103) (lf 56631493189671) (lf 3506557)) (node (lf 15906250925) (lf 5436465229) (lf 1666395641519685682) (lf 13825064990))))) (node (node (node (node (node (lf 1171593) (lf 1875998) (lf 1171593) (lf 1171593)) (lf 1433647) (lf 5436465169) (lf 134156727894226)) (node (node (lf 3422740499) (lf 119860592590926) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 119311441649815) (lf 3522847)) (node (lf 121506840682645) (lf 499765) (lf 105180088500219139439820828) (lf 3359063)) (node (lf 127005338443943) (lf 15638012041) (lf 128108608643271) (lf 3473791))) (node (node (node (lf 13490135177) (lf 2031651) (lf 13490135177) (lf 13490135177)) (lf 1450033) (lf 1728595) (lf 136905641238713)) (node (node (lf 47830836371475) (lf 123159932829786) (lf 47830836371475) (lf 47830836371475)) (lf 100617327796375) (lf 136903762043093) (lf 3506479)) (node (lf 10551960965571011592206) (lf 581699) (lf 6510338079) (lf 3375457)) (node (lf 11879653543) (lf 129207314800843) (lf 1049465172316979368) (lf 15369109520))) (node (node (node (lf 17043571204107) (lf 113261912113206) (lf 17043571204107) (lf 17043571204107)) (lf 97318457376912) (lf 133055538446547) (lf 3162371)) (node (node (lf 7969822186296669536392) (lf 15705350250) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 9150593986187708924056) (lf 3350935)) (node (lf 53328528744465) (lf 56630151028807) (lf 15101305049) (lf 3359083)) (node (lf 58827026554891) (lf 14832738507) (lf 129207784521898) (lf 10201374744))) (node (node (node (lf 26940249612303) (lf 15369453626) (lf 26940249612303) (lf 26940249612303)) (lf 102266796671155) (lf 14564368533) (lf 3244303)) (node (lf 12483526811) (lf 1414162721943142426) (lf 120960977617050) (lf 3293511)) (node (lf 1417385) (lf 1646665) (lf 827491) (lf 3277173)) (node (lf 7315234859) (lf 12322848423588720623630) (lf 202317388120144) (lf 10469810204)))) (node (node (node (node (lf 1237135) (lf 2031646) (lf 1237135) (lf 1237135)) (lf 25841409253391) (lf 53331750363153) (lf 2007157)) (node (node (lf 5570453523) (lf 126457662455886) (lf 5570453523) (lf 5570453523)) (lf 9002857885867424759956) (lf 972895731106496662) (lf 3260709)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 121510733455517) (lf 3490135)) (node (lf 12282355879) (lf 58829174317131) (lf 127558852821158) (lf 85771570872336))) (node (node (node (lf 1812062219) (lf 113261375242286) (lf 1812062219) (lf 1812062219)) (lf 3288719401) (lf 63228026216531) (lf 1121530463204868280)) (node (node (lf 12282175639) (lf 128657491050586) (lf 12282175639) (lf 12282175639)) (lf 828762948696850582) (lf 123709622509721) (lf 3309875)) (node (lf 2214846493) (lf 630857) (lf 6376054863) (lf 3539297)) (node (lf 11879653513) (lf 128657491869899) (lf 58830516477995) (lf 16644177936))) (node (node (node (lf 25840603750411) (lf 12214640694) (lf 25840603750411) (lf 25840603750411)) (lf 63225610018867) (lf 7852433491) (lf 3260675)) (node (node (lf 32437673631771) (lf 2031845) (lf 32437673631771) (lf 32437673631771)) (lf 136901614182553) (lf 51133398212635) (lf 3473729)) (node (lf 123705863938201) (lf 12027736546106405347394) (lf 15101206689) (lf 3539307)) (node (lf 90068884532266470469812234) (lf 15906513101) (lf 7315742765) (lf 133051108442136))) (node (node (node (lf 114908697043081) (lf 16644522042) (lf 114908697043081) (lf 114908697043081)) (lf 3825639475) (lf 9003002018649834406036) (lf 3211543)) (node (lf 33537051025421) (lf 103366643826842) (lf 1810525) (lf 3195211)) (node (lf 1876141) (lf 5973352521) (lf 1876195) (lf 3449251)) (node (lf 7315365933) (lf 114363102478534) (lf 1990771) (lf 133051376877596)))) (node (node (node (node (lf 1630359) (lf 13825064995) (lf 1630359) (lf 1630359)) (lf 1360112928808026126) (lf 123709085573321) (lf 136905641320661)) (node (node (lf 116560313385109) (lf 119861129461846) (lf 116560313385109) (lf 116560313385109)) (lf 31339772698647) (lf 53332287348821) (lf 3309863)) (node (lf 8117414157133615890572) (lf 4094107697) (lf 1008927827197329612) (lf 3359067)) (node (lf 1384489) (lf 58829174300683) (lf 7047274569) (lf 100065222246416))) (node (node (node (lf 5033385995) (lf 11677769774) (lf 5033385995) (lf 5033385995)) (lf 401453) (lf 102158438020455122562727954) (lf 7315628093)) (node (node (lf 117659959230615) (lf 15369764960) (lf 117659959230615) (lf 117659959230615)) (lf 3825655861) (lf 136904298930389) (lf 3473719)) (node (lf 53328528793625) (lf 1745097) (lf 53332555800657) (lf 3359079)) (node (lf 15637749897) (lf 7315497035) (lf 1630361895557480490) (lf 95667712540696))) (node (node (node (lf 9961593097067841052682) (lf 133053121708086) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 63225610002451) (lf 7852499029) (lf 3350935)) (node (node (lf 50029859659795) (lf 133056611369066) (lf 50029859659795) (lf 50029859659795)) (lf 1531963) (lf 12765570287955624935450) (lf 3178821)) (node (lf 123156108116112) (lf 13893181639) (lf 106993846205060452603936802) (lf 3457393)) (node (lf 129205167055019) (lf 15906480269) (lf 130307900154029) (lf 95667980976156))) (node (node (node (lf 6493974569610265067656) (lf 15033172035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852204085) (lf 48934106488855) (lf 3326235)) (node (lf 85837127663781805736280076) (lf 1548349) (lf 6241869909) (lf 3359055)) (node (lf 30239724216359) (lf 99135754527527676485877768) (lf 1892455) (lf 3391869)) (node (lf 15906218155) (lf 113813011087502) (lf 63228563054643) (lf 12214255646)))) (node (node (node (node (lf 10268844169) (lf 1876003) (lf 10268844169) (lf 10268844169)) (lf 96768768688294) (lf 123709085524113) (lf 16712114409)) (node (node (lf 30238650343447) (lf 126458199326806) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501730326) (lf 53332287234073) (lf 3326251)) (node (lf 17044242358287) (lf 175925887434800) (lf 1008927826794610844) (lf 3539291)) (node (lf 3825606697) (lf 99740291233316286277107722) (lf 136904835915945) (lf 117657408552976))) (node (node (node (lf 94568470151309) (lf 133052584837166) (lf 94568470151309) (lf 94568470151309)) (lf 97318524526737) (lf 133605361377491) (lf 208914457788476)) (node (node (lf 101715631349911) (lf 16644833376) (lf 101715631349911) (lf 101715631349911)) (lf 3825541145) (lf 123709622395033) (lf 3359035)) (node (lf 2214830105) (lf 1876181) (lf 12986944728738600517712) (lf 3539303)) (node (lf 58827026571307) (lf 5436448781) (lf 129758144512202) (lf 113259898847256))) (node (node (node (lf 113811198713999) (lf 117660227125306) (lf 113811198713999) (lf 113811198713999)) (lf 102816619602099) (lf 16443416787) (lf 3547567)) (node (lf 85231410240267290920763402) (lf 32439015923739) (lf 121510733373595) (lf 3293509)) (node (lf 417827) (lf 127008023109831) (lf 128658297356515) (lf 3359091)) (node (lf 1417261) (lf 44535523139599) (lf 7315726417) (lf 113260167282716))) (node (node (node (lf 7674638256168252850312) (lf 15704342595) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170901) (lf 12617996333166656798742) (lf 3408159)) (node (lf 103914386186389) (lf 499771) (lf 53332555767837) (lf 3539279)) (node (lf 10847144907794660253730) (lf 13490512009) (lf 1612345848116297798) (lf 3359103)) (node (lf 12684992653) (lf 53331750412361) (lf 1666395090623021106) (lf 14362001438))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d246ec43f0915 0x1e5246fc7a3046a 0xf92470c23d0466 0xd02471c4030a4a) (w 0xde41f948e58702 0x1e0439b48e787ee 0x19f63c0867c91d3 0x23b609088eb8d92)) (q (w 0x1b22477c76f0d45 0x37409048f18f02 0x23d620a83f291e7 0x197c36948f780be) (w 0x1b4247cc3250da7 0x23ee34283250cba 0x218a47ec23d0649 0x15742c648ff81ba))) (q (q (w 0x240e25983409203 0x1512482c7810d41 0x21a2483c13d0a4e 0x1c9a484c8ad01ba) (w 0x1e24320490b8cfa 0x1a14487c65d121b 0x1902489c1251223 0x1c9a48ac6610efe)) (q (w 0x242c48349178f02 0x246e3c0877e9233 0x247e320891d8e4e 0x1e0435f49218a8a) (w 0x248e20887a88d7f 0x1a42492c4110f21 0x249e0b286df0e4a 0x196c39d49298666)))) (q (q (q (w 0x482495c5850e77 0x23c435049199232 0x24b61d384e28d43 0x16a2497c2b50559) (w 0x10fc27149318356 0x24d600783f49267 0xfd449bc3c511c9 0x24ee3c087529273)) (q (w 0x24f620a84190681 0x19aa49fc65f0d0d 0x25063ad866b8e5a 0x8424a1c1d70449) (w 0x24143a9494582f6 0x252613282ec928f 0x1e2a4a5c2330649 0x1a0a4a6c6410cbe))) (q (q (w 0xfda4a7c6a50eb2 0x148c32049518686 0x1fd40eb87f892a7 0x255e04d82ac92ab) (w 0x25662c281750565 0x256e20881470a89 0x12424aec7850c81 0x374091495f8162)) (q (w 0xfda4b1c13d12c3 0x6d415549399272 0x20024b2c18b0b22 0x200a4b3c5210a4e) (w 0x259e4b388a70a5a 0x1e8a4b4c1c50425 0x16424b5c13d0272 0x106c1fa496d8326))))) (q (q (q (q (w 0x1aae3b886aa92df 0x25c60b2825b0d12 0x18724b9c2ff063d 0xe042484975850e) (w 0x24ec39b497786f2 0x9ec13347378bce 0x25ee35f86c892f3 0x1f8c3ef83a70fd9)) (q (w 0x24de22d893692fb 0xccc390876d0db5 0x6442c747218a0e 0xc8c475812492ff) (w 0x1ddc3bc87289303 0x261616380c09307 0x1b444c3c72d0e55 0x1bea4c5c5431313))) (q (q (w 0x1cb437e498d8eb2 0x1ad2353c6a70dfb 0x242c2a146598cb2 0x1ddc3bc86ca931f) (w 0x264e3c087169323 0x1de436049958e4e 0x1b824ccc67f132f 0x266e34983330cae)) (q (w 0xfba4cec4170681 0x142c4ce499f86be 0x25364a686ba933b 0x1a92481c4a91205) (w 0x1b3c10a89a18cb6 0x269615a829e9347 0x22124d3c4130681 0x1ffa4d4c7fd0a62)))) (q (q (q (w 0x26a64d485330a5e 0xc8a4d5c7810d65 0x26ac36449ad8da6 0x1b624d8c29f135f) (w 0x26ce19987130ee6 0x16c24dac24b05c5 0x1ae24dbc5670ad6 0x1dbc38546b98cba)) (q (w 0x1c1a340c6811373 0x1d643c349bb8f02 0x854352c6410d4a 0x1aa632f86a8937b) (w 0x1c9a4dfc1910565 0x1de43bb49c19376 0x197632e86849387 0x59435e87730d15))) (q (q (w 0x271616582ac8d0b 0x1a3c12e86510d59 0x271e44e81728ca3 0x1a4a4e4c6d70665) (w 0x249a32bc1650cae 0x200a13ac33304ea 0x1822349c5310a46 0x272e2b789278aea)) (q (w 0x8544e6c9050e4d 0x27464c48322939f 0x17024e9c1d70b85 0x268c19149d58aba) (w 0x275e29185429347 0x1c9c4ecc7810ded 0x27763bc871893b7 0xd4c1fa49df8e12)))))) (q (q (q (q (q (w 0x1ad647786b493c3 0xa24235810b0131 0x278e0c8859091df 0x190419188f10efd) (w 0x1f5a4f3c30d13cb 0xc343f649e9861a 0x203c29688b293d7 0x203c299889493db)) (q (w 0x203c29888a493df 0x27ce47d812493e3 0x1a1646686850581 0x1a4c44c85270ffd) (w 0x22e429388088d27 0x27de2aa880a93eb 0x155445d49f9901a 0x27e429388bd13f7))) (q (q (w 0x27fe13f809893fb 0x28064038527116d 0x181a501c511021d 0x492502c56f0aea) (w 0x1e22503c215129e 0xf142124a098e5a 0x282e1fa83f70702 0x229a506c65b0ead)) (q (w 0x1772507c7e509f6 0x1092508c573079e 0x1d1a509c3370676 0xd8c1fa4a158f02) (w 0x28661188324942f 0x1d8a50dc42709d9 0xf141d647638ede 0x1d7a50ec3f507ee)))) (q (q (q (w 0x23c43a3475f8f02 0x59c0b682d28e8f 0x13b41e383aa943f 0x5ec4564a2189ce) (w 0x6d41c44a239096 0x289e1fc83f4944b 0x28a613d828305dd 0x25ee190897b05c5)) (q (w 0x191a35ac6b5042d 0x143448a2b8ee2 0x6fc0e38a2d82ca 0x1d863bc8760945f) (w 0x1207fc0ff0181 0x1d52323c6490c8e 0x5c1fa46499386 0x28ce0f881dc9463))) (q (q (w 0x210251ac2bb0fa1 0x16c251bc86f038a 0x197c3624a398b96 0x28ee0bd85848cbf) (w 0xfda2b0c56f0ac1 0x8d42f64a3d874e 0x24ec37b4a3f8822 0x196e32d86ce8def)) (q (w 0x24ee29285270ff9 0x24ec44485331005 0x29064b383a71277 0x1d5a521c1bb0449) (w 0x149c3e2465b8cb6 0x149c3fb4a458f66 0x9542ff4a47909a 0x292e29387f49493))))) (q (q (q (q (w 0x149c4054a4d906a 0x1d643a54a4f9176 0x7cc0fc82208e97 0x294e0d3822094a3) (w 0x1d2252ac25505c5 0x117c22147498ef2 0x296632f82e094af 0x28fc4a3c9470425)) (q (w 0x1dc43804a3f846a 0x1bb63b886ec8e03 0x296e199839b0dae 0x13b24cec5091339) (w 0x172c31f4a5d874e 0x29860dd82f494bf 0x13b2531c54f07e9 0x172c2f54a65887e))) (q (q (w 0x29a63b7873894cf 0xd02535c35f07ed 0x142c2714a6d8a16 0x29c600c849294df) (w 0x118c1a04a73802a 0x4400c83f094eb 0x29e600c849094ef 0x139a53dc37b0919)) (q (w 0x5b41244a7d878e 0x2a06252849094ff 0xd0249bc9370921 0x124a541c4a50956) (w 0x12f41a04a8586c2 0x2a1e12582b2897b 0x29b2544c45d0681 0x59c1224a8b8a12)))) (q (q (q (w 0xfb42454245848e 0x2a363a585b4848f 0x17aa4d3c417134d 0x26841094947928e) (w 0x19843ba863e951f 0x1451586d68cc3 0x94c5164a2b8666 0x9941594a91849a)) (q (w 0x2a5613282f49527 0x2a5e41885291065 0x2a6641482bb0f6d 0x157a54dc17b0f95) (w 0x149441a455f8ade 0x27442a04a9d905e 0x146419d851a93a3 0x146e20885448a33))) (q (q (w 0x257a54fc72d0eb5 0x11a43034aa19206 0x2a9621e84e71547 0x124a553c3a707dd) (w 0x1243cb4a7b94f6 0x592555c8291553 0x29f427646518ca2 0x14c4050812094fb)) (q (w 0x2abe132860c955b 0x19fa2c5c58b0ac1 0x247c2a04ab18ef2 0x2ad64ee87829567) (w 0x13d455bc64109a6 0xe545154ab98a42 0xde42c84abb871a 0x26641724abd8706))))))) (q (q (q (q (q (q (w 0x2b061868320957f 0x2b0e2db82df0bfd 0x198626986610e2d 0x2b1623f89c10a89) (w 0x28aa558cab10e31 0x5f2563c4310852 0x5f62c2857f0b32 0x1d64564c7870c81)) (q (w 0x12fc25c83409597 0x12de25b84bc8973 0x151225ec90f0e39 0x12c20281231216) (w 0x243e0678120897f 0x2b361a084390751 0x2b3e040800700f9 0x135a568c35f0925))) (q (q (w 0x294c1124ad389ea 0x2b5600883f494a7 0x1bca56bc7830c81 0x141ce86550d8e) (w 0x2a7e54f872a95b3 0x5942cc823b0bd1 0xccc36f87250d22 0x18fc22982790616)) (q (w 0x2b6e3a987750c72 0xc8256ec2650c11 0x2b861838adf84ee 0x2b8e2a1831b0c7d) (w 0x2b861838ae10c75 0x2b962cb840d0bcd 0x8ec2f481a50649 0x266a573c7530d92)))) (q (q (q (w 0x2b9c2a0816508a6 0x1c9c41b8811105a 0x1fd24cdc40d0812 0x266c31c4ae7827a) (w 0x18fa4cdca4b0eea 0x292c2a1899b060e 0x16a24cdc7750e4e 0x253414e4a4b8c2e)) (q (w 0x15144ed83e4929b 0x1ae635c870e95d3 0x1bea575c14b0f29 0x24440904aed9596) (w 0x2bc617b82f095df 0x179a579c04b1225 0x2ac3fa4af58806 0x2be609b87f495ef))) (q (q (w 0x2b5a57dc4f51565 0x2bfe3bb8afd8ef2 0x1c3a580c1370f6d 0x11fc504c6411412) (w 0x2c1648888f29607 0x2aca583c7290a81 0x2bfc31c4b098a0a 0x62416382b09617)) (q (w 0x2c3e09e8ab2961b 0x1dde3bb87790f05 0x163a370c6e10665 0x2c4e2c68b118032) (w 0x181c2ee81671496 0x2bea525c33b0aba 0x15fa58ac521027a 0x2b2c3ab47378e6e))))) (q (q (q (q (w 0x266a565c5e70eaf 0x13d40ef86411236 0x20e43fa85dd027a 0x2b1248dc33b0b92) (w 0x17aa562c0a30292 0x1c9c3a9877515c6 0x1dfc48b853e95c7 0x20d248bc64109ea)) (q (w 0x1cb43874b178c86 0x2c0e0558b028e1f 0x1dde32087770c7d 0x1904173865f0f15) (w 0x1cbc3698ac09633 0x1aee36a86ba9637 0x123258ecaf91565 0x210258fc48b002e))) (q (q (w 0x2102590cb1f094e 0xb2c3174b238c2e 0x2c9e3218840964b 0x2ca61f9801307dd) (w 0x20d2595c91f0a7d 0x246e48d8b2d964e 0x246a597c1530aa1 0x246e4198b21152e)) (q (w 0xd84590c00f07ed 0x2c8c3034b31950a 0x1df431f4b238b72 0x50c2a0872b0e5a) (w 0x148c3eb85c913d2 0x2bdc14e477d906a 0xad416586b31052 0x169c4cd862f0f02)))) (q (q (q (w 0x17740b381df0286 0x92c3eb85c91072 0x1df4420849b0f6e 0x20d458f860b1062) (w 0x143c284846308d2 0x246c19d84e309de 0x2a7c29f46b39646 0xbac0ec477d8bce)) (q (w 0x27a6176882a9237 0x292a57bc6bb0541 0x1e52359c6b31072 0x19c094822700fa) (w 0x2b9456d4067808a 0x1e0439387530a7e 0x204441686410efe 0x20bc201883b106e))) (q (q (w 0x13d42908a4b9652 0xf3c1e483b10b92 0x2c8e41c86b30682 0x1fd2599c4030bd5) (w 0x2c8c5964b358142 0xaac00a82ac9647 0x2c8c2718832965b 0x1acc1a083d30792)) (q (w 0x167c5894b239072 0xa040b9861d166f 0x2c8c2ae86070c1a 0x20e435983410bae) (w 0x292e2e48a4a8d67 0x27a2591cae70a85 0x292a4f4c2f705fe 0x14841d883cf09ea)))))) (q (q (q (q (q (w 0x18144f487769673 0x177427a81f70b8e 0x1acc2e488391672 0x2ae24f4c8350a42) (w 0xe2c3598b39884e 0xfa24f4c83513d2 0x1be42a285eb00ce 0x1e043b787270ea6)) (q (w 0x148c23d87070e16 0x141452540678806 0x171c0ec80e50fae 0xf4c27485230c02) (w 0xf3c1e483b10bae 0x20c441c843d0682 0x1acc4f48833087e 0x2ac0904707906a))) (q (q (w 0x1b5434387f51677 0x292c32085390f16 0x13a406685231052 0x20bc1a5806707a6) (w 0xf5c1e483b11652 0x10fc418883b079e 0xd042e48427106a 0x1acc4f48833087a)) (q (w 0x12543838b251072 0x1cdc2ca849b0f6e 0x1b7c39287330ab6 0x19c24c84970666) (w 0x17bc2d5882d084e 0x100c1a588371022 0xec41eb8b29105e 0xd0441a83c9079e)))) (q (q (q (w 0x10fc4188839087a 0x20ec35989e91066 0x19e32188410b92 0xccc39887710dad) (w 0x19e03388408d0f 0xac236bc7250ed1 0x2c3c3fa4707835a 0x27a600b82b28e6f)) (q (w 0x18641a085d702e5 0x62c2c74a4b88be 0x1822592c59f161f 0x292a59ec61904c2) (w 0x1acc41c8a4b966e 0x163259bc0670aba 0x100c3be859506ca 0xf241e7899f105e))) (q (q (w 0x172441c83410882 0x1df635980670aba 0xd3c30a86d70dcd 0x11ec201840d04f2) (w 0x1dd4384853f0c72 0x1c643c087790e4e 0xe2c26986610e2e 0x177441881f70b8e)) (q (w 0x1df419d84490876 0x20b4264852109ea 0x17242f78839106e 0x15742bb86b3084e) (w 0x246c27446d780ce 0xf241e985d70b8e 0x1c262ae843d0682 0x2cdc36b86091066))))) (q (q (q (q (w 0x20e435980670aba 0x1b6c19946d7962e 0x100c48a8ae28db7 0xf241e7899f105e) (w 0x19c2e483410882 0x20e427a85210992 0x45c3eb477d8d66 0xf0c2a180f10252)) (q (w 0x1d4436e83330812 0x18e413c86150ece 0x1e0437a87270eea 0xe2c26986610e2e) (w 0x80410184990b8e 0x11742ee883103ee 0xcec224843b08c2 0x20b429084f50efa))) (q (q (w 0x109c2e485ef106e 0x1acc36b80670aba 0x1822078cb171072 0x3c441987091496) (w 0x19c2ae86b31072 0x59c2d48b1281e3 0x1b5e1b185928787 0x1bd62c689310b25)) (q (w 0x1b023bec5950bcd 0x246e17286c195fa 0xd9426484410d65 0x19c41c855d0dea) (w 0xf0c2ee493181e2 0x20e42ae89310676 0x2c421e1c0f100ce 0x182430e81690b52)))) (q (q (q (w 0xf0c419843d0e12 0x1acc41c80f10dea 0xb82033c0670aba 0x2c043fa40f185fe) (w 0x1ace1d18b308787 0x20bc2018521122d 0xd043598b1f092a 0x2a7432046b39072)) (q (w 0x1cac39687890a6a 0x2c7c20184950a7e 0x13bc598882f153a 0x1acc41983a509c6) (w 0x2c5c41c83410a6a 0x123e1a1848e8d67 0x1e04393813d0a85 0x275a384c6410efe))) (q (q (w 0x1e543c0814b0e4e 0x19041fc84150efe 0x20c429183a31652 0x2aec05484808e57) (w 0x126424b8395158e 0x1c2c37d853f11c6 0x1e043b787590e4e 0x148c3bf87850f0e)) (q (w 0x1c2e32084030696 0x2044416872b105e 0x20e41a083b1106e 0x20c429188291076) (w 0x7c03c478989ea 0x1c9c0a189d6922f 0x100c320877f0f02 0xf343eb8b29105e)))))))) (q (q (q (q (q (q (q (w 0xe9427184ef0a22 0xd0429187891066 0x2ca23c4c8311072 0x24c61a089a70746) (w 0x1e263598789162d 0x5f24ebc3a514dd 0x1c9439986970ab6 0x126424b83330dbe)) (q (w 0x1dbc39387390a7e 0x20b43bf87850f02 0xd2c29188371022 0x6ac2d3417d8806) (w 0x20bc0be86409497 0xec42d585ef0e56 0x20c429182911076 0x254c418472b89ea))) (q (q (w 0xf34594882f02fa 0x20cc1d284e309de 0xec42d585ef0e56 0x1acc41888390682) (w 0x2c5c3c482911076 0x20b4385882882fb 0xcca359c8371022 0xe9427146df8dbe)) (q (w 0x1cae29686408e17 0x18723c4c5530c0d 0x254e303860d0502 0x15020bec17d1081) (w 0x125439b41318262 0x2a7648f854294df 0x1bec3ac86830245 0x2bf62538b1e95c7)))) (q (q (q (w 0x2c8a38ec72d0e39 0x19043bf87810e4e 0x2a5c59483f909ea 0x1aca580c8350992) (w 0x20bc1a588e3071a 0x3c441582651602 0x92c03385c30376 0x1b54362883509ea)) (q (w 0x1e1c3ac86fb0f16 0x2a5c41d88310c82 0x177c56d40f18992 0x126423984090afe) (w 0x1e043938ab30a86 0x1e143b787390efe 0xe2c2698ae70c82 0x1e0c3bc871901e2))) (q (q (w 0x20b441a84f50c82 0x132454b88371022 0x2bf4321883b1062 0x185c30586070aa6) (w 0x2c6441540f182fa 0x13b40dd80cd05d6 0x238a359c24b0b86 0xe9c417834b15da)) (q (w 0x185c30586b30716 0x20d457e88310a46 0x19c07888330c86 0x1c5a078c17d1076) (w 0x2ac14e417d91e2 0x11be04a846e8d67 0x2c7a362c6c105c5 0x2c6c2a046d5894a))))) (q (q (q (q (w 0x3c607888408e2f 0x2c7a38cc3a90b7d 0x24742a1473988c6 0x1352395c4f50e56) (w 0x2ad426a4779819a 0x1424496477f8c82 0x1e0e1a583e48f03 0x122a3c2c34b11c5)) (q (w 0x187c58948f186be 0x3c42ae86071082 0x187e025812281e3 0x124437d834307d1) (w 0x244c3c3809b0eb2 0xaec19246fb8c82 0x186e2ba861a8f0f 0x187248ec57512e9))) (q (q (w 0x15c42d2461d8aea 0x168e2b885a28b4b 0x16a22d3c5710b4d 0x15cc2ee45a98ae2) (w 0x17662b985d88bbb 0x7322edc5730bb5 0xc9c1a841cd82ba 0xe7e194839e86a3)) (q (w 0xe6a1cec3290739 0x5740e7439b8652 0x166e2b4859a839f 0x97230ac56d0c29) (w 0x57c12d425d82be 0x9660af825884b7 0x10d221bc32b086d 0x5740e544358656)))) (q (q (q (w 0x6060ad81808397 0xd3a0bfc15b02fd 0xc9c1a6434f864e 0x15660b08558869b) (w 0x156a2abc1610aad 0x14b4479455b82c2 0x25d60578b0c91e7 0x258a54bc52115a5)) (q (w 0x57c4b849638a4e 0x1a16413868492e3 0x28ba55ac32915b1 0xca455d4a2f82ba) (w 0x2b4e2928ae89577 0x2bea25fc533097d 0xcac5634ad98a42 0x24662938918958f))) (q (q (w 0x2b12395c5270e55 0x194c0024ac58936 0x195632a80048ca7 0x12325c64b0009) (w 0x193c002464d8c9a 0x193e3448164800b 0x592344c68b02c9 0x1a3c0b2468b8d1a)) (q (w 0x59634881648d1b 0xcca347c6d90665 0x1bac1bb43338dba 0x19063c5864086ef) (w 0xdda338c76f0ce1 0x1d6433443778ede 0x19ee396867a8cd3 0x1b8a348c7710e61)))))) (q (q (q (q (q (w 0x1dc434a46d98ee2 0x1a663b886988d2b 0x192a36ec7730ddd 0x1dcc344464b8ee6) (w 0x1a3e3b9868e8d13 0x1a2a326c76d0c99 0x1db436d468b8eda 0x163a880048db7)) (q (w 0xcca346c7510d19 0x1c9437343338ea2 0x194e39286528dc7 0x19da36fc7250dbd) (w 0x1b1c34f46778d8e 0x1ac636386b08d3f 0x156232ac6c70ca9 0xcb42ab4559865a))) (q (q (w 0x156e196855a8aaf 0x155a2acc5670ab1 0x159c2ad45578ace 0x158e2b785628ab7) (w 0x12fa363c5311675 0x14c458144bf8276 0x1bae1a183ee8dcf 0x1364240811f07d5)) (q (w 0x2b244ee89b9131a 0x99a377cad712ba 0xd942204725832a 0x1cc61c987828e5b) (w 0xc823a8c5cb0bcd 0x7cc18a475985fa 0xbbc0f981da8edb 0x2454364476f85ea)))) (q (q (q (w 0x1d5e3ab85ea8ee3 0x1aba3b9c65b0bd5 0x33c17146af8ca6 0xe84594478385fa) (w 0x2a8e22e8aa28f17 0x2b6e304845f0c19 0x1fd2574cae307d5 0xeb41f74afb8246)) (q (w 0x28e43a58ac895fb 0x29c32a4b01907a 0x195a586c1251607 0xd145154b178616) (w 0xbfc32d83229637 0x2cee21d88f0966f 0xc923c4c4270f11 0x6d42d44b3f8ee2))) (q (q (w 0x2bb657683e69683 0x2b1a3b9c7730645 0x1c125a1c0510802 0x109c3054b458caa) (w 0x101c57183e6968f 0x7044944ae38096 0x1dde2e587769693 0x92c4974b4b907a)) (q (w 0x1d5e2e58756925f 0x20aa5a6c0390735 0xc843eb82ff01ca 0x109c2734ac19582) (w 0x2d4657f863c969f 0x19862e583930cc1 0x2bba3b8c7710641 0x7dc2ee4b538136))))) (q (q (q (q (w 0x16fc5abc5c716ab 0x2d6e04d849096b3 0x255a5aec0a308f9 0xd1455d49578496) (w 0x2d8636f874296bf 0x2c7a5b1c3a709d1 0x13845944b658872 0x2446488861e96cf)) (q (w 0x2da62ea85d31251 0x2dae32a86e9069d 0xf94213838b09c5 0x24344dc86fd0902) (w 0xe9c5ac4b6d92ba 0x2dc6213848c96df 0x17b25b9c2ff13c9 0x135232dc3250cb6))) (q (q (w 0x45a5bac0d109f6 0x4c2494b77812e 0x2ade1c98ab696f3 0x2c8a595c4031655) (w 0x24344c38b7b8806 0x2dfe2a985fe96fb 0xc82537ca6f1069 0x172c31c4b818292)) (q (w 0xd0c213848a9707 0x122a5c2c8e309a6 0xd642c64b87888a 0x2e2e18581649713) (w 0x254a4afc36512bd 0x15742df4b8d8aba 0x2df627a8b7c971f 0x2e461dd83b507c9)))) (q (q (q (w 0xfa41f280330ca9 0x11fc04484369727 0x2e4c3824b9588f6 0x11ec23f8089086e) (w 0x2e661ff8345172f 0x1c0c07883670665 0x20dc23d8b95084e 0x3c2199c83f105a)) (q (w 0x2e6e41c8341087a 0x17ec2fc808f0869 0x2e7e0588492973b 0xfa41f28033073d) (w 0x2e8e1e580789743 0x343db814d1206 0x26c32a8493013a 0x48c090804500a2))) (q (q (w 0xfe41ff853b0dc2 0x204441688371072 0x14143eb84fd0a02 0xd0c5cf87b6974b) (w 0x2e942a283e5026e 0x1fd458f84bf0f2a 0x138c273838b019a 0xf0a25fc4ef087e)) (q (w 0x20e455043c38162 0xd0c2484b9f874a 0xf041da85b0974b 0x2ea621f8b1e974f) (w 0x2e6a5d5c6570e89 0xd642454bad874a 0x18f44c18540975f 0x2ec64c485409307))))))) (q (q (q (q (q (q (w 0x17ec5ce808f1689 0xcd42ee4bb38bf2 0x2e3c2e3806703ee 0xdf42c74bb58aba) (w 0x24745964bb78b26 0xa2e145861c9773 0x1f5c3fa85050261 0xf1c38c413181ca)) (q (w 0x12425ddc55d171e 0x9f41344bbd86ca 0x2f0617a82f1177f 0xa725e1c98f0241) (w 0x1b241924bc58496 0xcec22189d6978f 0x2f2e1a5847a9793 0x12425e6c9011075))) (q (q (w 0x26c5b84bcf86b6 0x2f4e1d584e897a3 0xd025eac2650555 0x2d525ebc5110a1e) (w 0x2d562df85c707a6 0x2f66345869b0399 0x2f6e5d086ed1391 0x1e1424c834b076a)) (q (w 0x166a5eec4510806 0x13f42808b6196c2 0x150c2a281a106e6 0x28344c385e70bd6) (w 0x17aa5efcac9121a 0x120c2724be18dee 0xac413d826a89cb 0x29c2404be38566)))) (q (q (q (w 0x129c1a04be58866 0x2f742a14be78962 0x2db41f4811d0a8a 0x2b244c685ab0696) (w 0x2db6201890d130e 0x27242fe82570c8d 0x2d424e86311052 0x109c1e185450a86)) (q (w 0x2e7c24584910f6e 0x2e7e1a1834700a2 0x12543db81370a89 0x175c0ec4be9896a) (w 0x17e25f5c5bf0b8e 0x1bb42ab8ba108e6 0x126431889c90d22 0x174c4838543092e))) (q (q (w 0x2f7c3b1898d130e 0x100c4ae8ac9121a 0x16742c64691827a 0x238c1a0834317db) (w 0x2fbe2df838b074a 0x18c45f785531765 0x1724028854309fa 0x1bec3b1898d130e)) (q (w 0x2574564890d17be 0x2e2237dc4030aee 0x2d45de4b898b3a 0x20e45b286fa9767) (w 0x20fc408882d106e 0x20d442088330fea 0x65454c46fb9062 0x1b4c2418ac10b22))))) (q (q (q (q (w 0xe9439784e309d2 0x18a45f384b5120e 0x1a4441886fb092a 0x20dc41c8403027a) (w 0x1fd441a883f105a 0x21042bb88330b56 0x13f424b853e8d23 0x130c25d83408df7)) (q (w 0x20b441b8b6c9533 0x2e7c1f24ac19066 0x20b441b838b07ce 0x8dc32b4b659022) (w 0x179c2f586e10b32 0x20b441b8ae515c2 0x2d942df4ae19022 0x13f42808ae10b92))) (q (q (w 0x25743b1813d0a86 0x28344c68ad71386 0x1b4c48689871592 0x2fa4201883f0c82) (w 0x210456088310806 0x158441987f5106a 0x1a4441d890d130e 0x118c1e688e48d23)) (q (w 0x100c277870891cb 0x1a463fa8691106a 0x2f7a560c44309c5 0x15dc4168837027a) (w 0x2db617f832096cb 0xdcc5cfc1a116c1 0x2d925efc5e70bd6 0xc8a5f4c4030b96)))) (q (q (q (w 0x2fa441e4bef85fe 0x184c12885fa97d3 0x20dc34f86570396 0x184431c4bf19022) (w 0x16645f886e109fa 0x16cc2f385eb03c2 0x172c1cb838f15ca 0x20b441b8b010806)) (q (w 0x24543ba87530aaa 0x2b5c3a4895d0ec6 0x20fc5f4883b107a 0x1a4634887f5106a) (w 0x2b025f4c26905d9 0x178c31f4bf18716 0x14432a86f297e7 0xd2c5f283e91742))) (q (q (w 0x193c34c81ca97eb 0x25743b185f897ef 0x1a46593869097f3 0x1a425fdc5950b19) (w 0x322348c83516fa 0x2ffe1678bfd8052 0x1a4259bcb370bd9 0x154c2e04691964e)) (q (w 0x300e1c585c49803 0x2f2a602c2ff13a1 0x2c4a5e5ca09085e 0x7541764c078aba) (w 0x2eb45da4c0984ca 0x264c5c24bad8b3a 0xcc42cd4b8593b2 0x27c09043318c2a)))))) (q (q (q (q (q (w 0xf4c1e484e29817 0x303e04d8492981b 0xbba608c3cd0681 0x13d45954c1384ca) (w 0x2c7260ac495106a 0x1c9c32e86fd097e 0x12d43db8915121a 0x20cc24a88351082)) (q (w 0x16fa25fc691182a 0x1c3439d857f0aa6 0x2e3c41d834b08f6 0x19c5cd8427074a) (w 0x1d42033c83301e2 0x24543a9870d8806 0x16541c28067107a 0x1a4460a8495106a))) (q (q (w 0x2e5a033c4bf1062 0x2cac37e870f09fa 0x2c76201834b121a 0x3c42618b350f6d) (w 0x125423d847f084e 0x1864131860a8987 0xd2c50484c2966b 0x1a444208c071076)) (q (w 0x19e03384bf1062 0x17ac2808b99173d 0x1c3458e8b2b0df6 0x1d4c39384030b96) (w 0x243438786fd122a 0x1cde39b88348987 0x20c403384c31079 0x20b441b8c15097e)))) (q (q (q (w 0x20d434885ef1022 0x2df441a4067892a 0x1c9c5bd8834897f 0x92c14d4a09922a) (w 0xd0c1a58bcc96f7 0x20ec5ee8b1c96fb 0x20dc386883d175a 0x20d42f78811105a)) (q (w 0x243437e89150ea6 0x21045048ba91062 0x19c34884bf1066 0x126436d4b1d8b2a) (w 0x2df45d083330de2 0x17bc41688370b56 0x2f7c29c8ae08667 0xccc41e85cb0986))) (q (q (w 0x204441688370806 0x1dd43a986c90bde 0x243438786fd122a 0x20c441a850109fa) (w 0x12fc4198a091752 0x19e58e80670d22 0x2cb2199c03b00ed 0x15745c444bf84ca)) (q (w 0x210432180668987 0x11ec1c586ea80cf 0x2b02348c42f1572 0x1b6e5b78b550676) (w 0x1c3c29f83f90d21 0x1a4648a890d0e4e 0x296a504c35f0b19 0x116c4964ae18072))))) (q (q (q (q (w 0x2df60228afa963b 0x2bea5ccc3a11581 0x11ec21384ed019a 0xfbc1f98343008a) (w 0x2e6e0fb81d895f7 0x2e7e1b089350921 0x2eb64e486ed0739 0xfca5aec49b16b9)) (q (w 0xfe45cf4bcd80ba 0x2454393854317bb 0x20d4033882f15ce 0x10245d64a6f94de) (w 0x135457380370a86 0x277424c84970e4e 0x2b5c34889151572 0x19c417882d106e))) (q (q (w 0xad43174691885e 0x1a4260ac60f17bf 0x2b9c4cd46918b56 0x2d2c2e589150616) (w 0x20c4348899b907a 0x20fc41a883314de 0x29be1fc8a9c8d23 0x150c2088bcd0f29)) (q (w 0x19c41789150e4e 0x1b6e1d386da979b 0x20bc1d38ae71799 0x266c5738a6f00ce) (w 0x2df2348c8350d22 0x2a7c2f5499b819a 0x2f365eb84e894df 0x2e1a60bc34f08f5)))) (q (q (q (w 0x2c7260cc33706a6 0xd541f74b1d88c6 0xe9c4cd84e89837 0x24b45b384e89337) (w 0x2df44a84b67874e 0x13a421380cd08f6 0x2b524a8c3a7125a 0x109c2494c1d86be)) (q (w 0xfbc1c584d30786 0x307e34786e48787 0x308611b823b0cad 0x25c2611c0ab0249) (w 0xe2c1f94c2584de 0x109c55c805d184f 0xf0e1e1835301e2 0xcc2614c35301e1))) (q (q (w 0x7a432b87450ed6 0x9e42f385eb0342 0x1d16549882a8663 0x2be45cf84b50f6d) (w 0x1b7c3b486149857 0x12d459d83408ed3 0x1e543db84150832 0x20e40a58af91856)) (q (w 0x29d61e38a748f2b 0x2cc257cc3a71769 0x30ae21f8b3b874e 0xcc413c84090ed1) (w 0x1e542a143318c72 0x3c23cacb9f07f2 0xd8c480859d1672 0x2ed457c838b1066))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c3ba833081e3 0x20f42e58b4b122a 0x2044416883701e2 0x125c24c85770bde) (w 0x210448f87951062 0x3c6033882f092a 0xcc613c84530ed1 0x10ec3cac6170c0d)) (q (w 0x18fc19886389083 0x2be6614848a8663 0x2bac41c893d0785 0x2be421d8bdd0a86) (w 0x30ac419890d0e3a 0x20d4033882f1062 0xf0e39b84950d22 0xe2c1d38ab91065))) (q (q (w 0x15fc1a1847307de 0x1b7c2ef87330ab6 0x20dc1fc84090662 0x125c24c85ab105a) (w 0x25743ba8a691646 0x20bc41d85ef122a 0x3c448f83c300ce 0xf0e41a86910e6e)) (q (w 0x1d9c2cc81e90d19 0x102430a85e70bd6 0x18e4198845304f2 0x2d2c3a9877515ca) (w 0xf0c41e85cb122a 0x20b441b80f11076 0x1a442f788351022 0xe8c47a40f18e6e)))) (q (q (q (w 0x11ce1d183ee8787 0x131231cc8f90e5d 0x23ca346c3350676 0xf1c54446918156) (w 0x1ab635682588e6f 0x15123b3c24b0bfd 0x30741fc85e7153e 0xd7c50485930b2a)) (q (w 0x16cc5728ae091eb 0x2b245808749141a 0x20b441b855515ae 0x23e641e85cb00ce) (w 0x25744dc834f08fd 0x16d401981229513 0x2a22570c1c901b2 0x1b844e486d91606))) (q (q (w 0x140427e8537081a 0xfdc49f899a9513 0xfe42a283610e5e 0x20cc2778b67074e) (w 0x20bc41a80f109ea 0x23d441d499b80ce 0x20f42b188f90b96 0x13f4033882f1336)) (q (w 0x20d407884f50a02 0x2fac5b748f5907e 0xfdc0078bbd0ac2 0xe9c27480e506c2) (w 0x124400a85929337 0x23e441d835f15d7 0x23d424a899b0ac6 0x1f5c28084fd09de))))) (q (q (q (q (w 0x3c427a88330a0a 0x20fc033882f106a 0x266e1b183f691eb 0x2b042b08a1300ba) (w 0x2be65b383a70db6 0x20ac23d8131169d 0x272457086d9069e 0x20dc2a2840d1512)) (q (w 0x13f42778811105a 0x3c427a88330a02 0x1c9c2e58067106a 0x2434387865d122a) (w 0x2d92098cad70e92 0x172c41d81310a6e 0x20c457c883d11f2 0x13bc033882f11ea))) (q (q (w 0x13d4419850109fa 0x4c641f883501e2 0x1c9c49f89bb12a1 0xfe441a85450e5e) (w 0x20bc07884ef16ce 0x4c43fa48f580ce 0x1fd45a98a848263 0x13bc21f84e7019a)) (q (w 0x20cc0988067105e 0x23e641a80f109ea 0x156457d838b1601 0x1974033882f0aee) (w 0x16424a8c90d0e1e 0x2b860ca8a8986c6 0xfe4206868712a1 0x20dc48a87270a8a)))) (q (q (q (w 0x140427e88f5105a 0x4c447c88310bde 0x3c441a84f51066 0x20a406c87448d0f) (w 0x443fa80ab161a 0xfd4370804516fa 0x11ec04d83430692 0x2044416883708fa)) (q (w 0x92c0188b188e8b 0xd043818adb000a 0xd0c1ab8089172a 0x1fd41fa81210246) (w 0x3340728b7d1056 0xe843a2842709ce 0x1c3c2a283f915f6 0x245448687270cba))) (q (q (w 0x1a1c41d88f50abe 0x13f4408882d1072 0x23e441885ef0a02 0x1f5c033882f0262) (w 0x20d427a88330a0a 0x2382343c0f109de 0x1df42f583890832 0x9c48a85cb0ea6)) (q (w 0x10f441e834106ae 0x13a427383a70742 0x19e033882f1072 0xb9c172830104b5) (w 0x29c09186550062 0x2bbc32e89970156 0x1fd4358890d15ae 0x19c06680e51056)))))) (q (q (q (q (q (w 0x126424d86e10f6e 0x20c434384950a6e 0x1f5c09885ef11f2 0x141427e85011066) (w 0x2044416883709ea 0x19e07884ef106a 0x1bd2078c45b0889 0x2fb2098c58d070a)) (q (w 0xf3c1a0468786aa 0x1d1654f85ec8e07 0x11f23bec35707e9 0x10bc23d47b7885e) (w 0x20d457380668faf 0x92c1554067964e 0x1044537851a8feb 0x20ae1c587849023))) (q (q (w 0x20be1c281b10b51 0x1bd241ac3cb0081 0x64c2af48378aba 0x124241cc1d70446) (w 0x1a640e7483b86c2 0x13d4602483d8c9e 0xefc22a827491eb 0x3dc07a819f03d6)) (q (w 0x7ae09e87f681eb 0x1c5a13ac4af0921 0x14144e843bf8a0a 0x75c17a4455861a) (w 0x13d44c58bee8e2f 0x25462ae85c691f3 0x262e1fb84150759 0xd84248845b1271)))) (q (q (q (w 0x36432a4a6f950a 0x9dc31e4ae781aa 0x193a57cc3070642 0x194a57dc229045a) (w 0xd02580c0d701b6 0xc82591c5150a26 0x23da59cc2f9057a 0x9f417a4b4b8746)) (q (w 0x154c5fd4b4f85e2 0x119422d860696a7 0x2d9602d822288cb 0x11925b3c1d705e1) (w 0x116c2204b7d8aba 0x27064e08906972b 0x8925dac0331569 0x118c5364bed8032))) (q (q (w 0x88c519822494db 0x13644ef847a9467 0x17041e483a893bf 0xf9a602c5c717f7) (w 0x3403c4c1d93b6 0x2e3c2ae8b569853 0x2c4c1c2834096af 0x18225bec55d16fa)) (q (w 0x28e2615c2630c32 0x7fc02047898f12 0x48a616c10f0222 0xd02617c0d10a5a) (w 0x18b42484c3186aa 0x12d43e24c338562 0x203a61ac2bb117e 0x28041d08c3797ce))))) (q (q (q (q (w 0x149c4b3893b0d26 0x170c0dd8a3e9873 0xd042b18595079e 0x164c2c88791149a) (w 0x18421f843912ee 0x2cc4007801100ba 0x267c1af83f7008a 0x259c49d86931402)) (q (w 0x25dc3814a3f8a4e 0x203a381caa70b7e 0x8540bd8a471866 0x1843c88a4d046a) (w 0xfdc022801100ba 0x149c1b08a3f13ea 0x291a61dc6931276 0xbdc1914a87950e))) (q (q (w 0x17fc0bd8a86987b 0x1d4c354875f042a 0x299c5274a878eba 0x241411a87030ea6) (w 0x293451f8c3b0ac2 0xfe402e80610f22 0x10fc21c8b2907ee 0x1a4c5008361150a)) (q (w 0x28fe40189671276 0xd0421c873909c5 0x30ee500869312ce 0xfb461ccc390915) (w 0x10e4401893b1876 0x259c3498a010682 0x105649d84150832 0x30ee1b0805d07e1)))) (q (q (q (w 0x30fe1b0805d07e9 0x31061a0846309cd 0xe22621c0b50d25 0x1a4a622c595186e) (w 0xd843494c399872 0x30fc3494c479276 0x1a4a20ac93b082a 0x30e4624c93b1662)) (q (w 0x24ec34983611006 0x3136307862e9897 0x1d7c47e8c150bf1 0x299c3ae87530da6) (w 0x2f9c1c1814b047a 0x28fa47ec4110682 0x24ec51fc3f7001e 0x24ec50088fd0742))) (q (q (w 0x109c20a87911006 0x259c21f880d0872 0xe841f748fd8d26 0xfba627c9671276) (w 0x1d4c50a8a390716 0x1e44208893b0bce 0x10562e58803082a 0x124420a80091889)) (q (w 0x23f4627834117ce 0x293c40784391402 0x1a4c4b3843f13fa 0x24ec34983611896) (w 0x311c5088aa6882b 0x15842df85c703ee 0x259c49d8693087e 0x10545208b311482))))))) (q (q (q (q (q (q (w 0x10562bb893b0d26 0x9c447ec68b0de1 0x542484c458736 0x158c2c98c37188f) (w 0x1054404835f1402 0x259c1d08a410d26 0x10fc61c4c379276 0xd7c4018967186e)) (q (w 0x1a4c49d84151012 0x24ec1af8a3e986f 0x1a4c61b84151012 0xe845f388be882b) (w 0x259c49d8c49147f 0x122c20a85271402 0x1a4c49d83610d26 0x30e61138c3c986f))) (q (q (w 0x311261ec22305de 0x17e40bc81c7037e 0x8541098a390bfe 0x1d4c3548a150ebe) (w 0x293c4fe8a670eba 0xf6c2bb85610e06 0x109c40e88b50992 0x114242843f117a)) (q (w 0xe041a083b107f2 0x237c52684e107de 0x10e449c806100ba 0x1a4c2418a0112ce) (w 0x1054293893b186e 0x1d7e35482128e07 0x17b42e1875d0376 0x16442c985950ac6)))) (q (q (q (w 0x293446f87031172 0x184008805d079e 0x1141fc83810682 0x2804270893907de) (w 0x10fc20a85271276 0x1a4c24189670872 0x29042744703986e 0x442c94c4592ce)) (q (w 0x10e449d8a011272 0x30dc349848312ce 0x280403089389893 0x120c4b384391276) (w 0x299a625cc370d26 0x121445e8427150e 0x27d44fe8a4f149a 0x30dc21f85631892))) (q (q (w 0x1c0c622869312ce 0x10542938c4b11be 0xfe451f83ee8e07 0x2804008805d0e06) (w 0x105429384831276 0x1143498967186e 0x10e449d8a011272 0x30dc349848312ce)) (q (w 0x1a4c59084908e07 0x24ec1b0893b0e06 0x1d2c51c4a3f8d26 0x109c2ff8765149b) (w 0x27f4527838b117a 0xd4c6238abd13ea 0x280421c83a10682 0x105429387031276))))) (q (q (q (q (w 0x1a4c4b38c37087e 0x30f23b2ca3f1482 0x16dc0ed874f0da6 0xbd417781bb03e6) (w 0x1d94125825510c6 0x1e8c4fa813313fa 0x10fc45e8419157a 0x290452784e10716)) (q (w 0x3c5508a45188e 0xd4c2488c43148e 0x30dc21c83a10682 0x1a4c20a85271402) (w 0x24ec4b38a3f0e06 0x1a4c49d8703173e 0x136c594893a86a7 0x10564b38c3706a6))) (q (q (w 0x25dc26d800f11cd 0x10e41a983cd0682 0x28044b38693186e 0xfda1a9c93b082a) (w 0x9f418a441580c2 0xc92381c1f90d27 0x3c4248474f9362 0x13a422e8c108ecb)) (q (w 0x259e1bc893b89da 0x1834303828104cd 0x24de49b83f492ef 0x18324d8c43f0c19) (w 0x27d621f86070502 0x18324fec1e31459 0x27d621f89f504ce 0x123453e837b1881)))) (q (q (q (w 0x6441584a018926 0x1d3e15d874e947f 0x1242520cc351099 0x29161b08a8508b6) (w 0x291e2e38b9b0b7d 0x164a527c3850b21 0xd0c2c24a8786be 0xfdc4b383f29737)) (q (w 0x30461ac834092cf 0x170a0bcc1791459 0x193a61ac38b0b92 0x307c1a64c378d32) (w 0x1d842fe4c1f864e 0x30f635482108bfb 0x230a620c2550535 0x310e2b785711412))) (q (q (w 0x2b423c3c2330f0d 0x24de1af8a6b126e 0xb82350c6a10421 0x169c31742098412) (w 0x311610085dc94d7 0x164a5d2c4951749 0x164a624c0110026 0xfe46134c4b802e)) (q (w 0x314622e8442989f 0xb82629c17b1171 0xaca62ac24d0602 0x15542fd4c5785d6) (w 0x17041e485c698b3 0x13402a879098b7 0x1ff4024879c98bb 0xd2c1f44c5f98ba)))))) (q (q (q (q (q (w 0x1a96352821698c3 0x2132631c0551225 0x30742a24c5398a6 0x2ac23e4c1d8806) (w 0x8cc0bd874e98cb 0x319e18687e48e9f 0x31a63e181371001 0x27ca635c5050a81)) (q (w 0x2ae44014c6d813e 0x31c620183e698df 0x316c2e384e10751 0x31141784c7385d6) (w 0x18ba622cc5b0b82 0x190263ac3810706 0x31de17f8a5994b2 0x18243038c731889))) (q (q (w 0x17245f088e298e7 0x100c2e385c10716 0x72c329869c97c3 0x31ee433817298f3) (w 0x31f61108011043d 0x201c0b94c7f83a2 0x63c05782b29903 0x182456d891c9907)) (q (w 0x32161b1801a923b 0xdfe1c3837f0b21 0xbb2643c55d0b25 0x6a410f4c898506) (w 0xd0c2c94c8b835a 0x323e22e8440991b 0x28ca648c0270185 0xbc2649c22503a6)))) (q (q (q (w 0x322264ac1d114a2 0x9ec1594c8984f6 0x32661c983e4992f 0xbba64dc18f0565) (w 0x1f8a64eca2904d2 0x211a64fc4f50a0a 0x15544294ca18696 0x32960d482229947)) (q (w 0x2d1a602c1d71809 0x15c45894b478c1e 0x283e64f8a0e994f 0x88a654c5cb1015) (w 0x32b66248cab8326 0x3204657c18516c9 0x16c1104cb183a2 0x16c10e4cb19962))) (q (q (w 0x32d612081851967 0x107620e841f0681 0x32de00780150445 0x108a65cc1f71901) (w 0x2452210c421066a 0x100c2a1442386a6 0x59c0ee8c8a9977 0x32f636c864e83bb)) (q (w 0x2bb6295839315d9 0x32fe56b87490b65 0x2002388c6a90e21 0xe4c26b4cc18726) (w 0x331607284e69987 0x23d2565c5cb1595 0x16a247ac53506a6 0x7142d94cc7870a))))) (q (q (q (q (w 0x332e27a88009993 0x33361c2837b1201 0x1102667c59f0b1d 0x852668c341074a) (w 0x167c65c46a78d4e 0x33445898c5b171e 0x201c1b2835d0682 0x203c30c86170aba)) (q (w 0x32042cf8b109973 0x99a588c80f0aba 0x162431380170562 0x316c58881d51626) (w 0x186430b88070682 0xd742ae860d101e 0x2d743d945899972 0x243440180c70e1e))) (q (q (w 0x9fc3fb86430c52 0x109c304826104f6 0xac2313c55d0c0e 0x18241338b118c56) (w 0x31ca65cc55d1626 0x189c6408cb903aa 0x3400b8b130b3e 0xd943ff89a90032)) (q (w 0x203c1b1855d0b12 0x189e32183528b13 0x26a62d4833516ad 0x31ce615819303b1) (w 0x7dc2dd8c811352 0x24042ae85930356 0x31cc40749a98b12 0x15742c4859302da)))) (q (q (q (w 0x311c22f844098e7 0x16743128341074a 0x1c943048adb0c3a 0x7544d48b8f100e) (w 0x164c0d58c731902 0x18962c489010aba 0x1832392c7250b25 0x32040ea87250c4a)) (q (w 0x15742c981ab18e6 0x31ba312c5891202 0x109c2e3838b0c86 0x185c303843d1002) (w 0x1624480859d0682 0x201c2ae862518b6 0xe9c1f94589901e 0x106c02f83f28c4b))) (q (q (w 0x52415d8b3e8e4b 0x15544958ac89353 0x2cfe1c185a89257 0x22943e8849b117d) (w 0x1efc24d8884971f 0x22ec24d87cc98df 0x1f3c24d88bc98e7 0x334613582aa9973)) (q (w 0x334e01280b10191 0x88a66ac5891019 0x239a66bc1b10356 0x302a66cc335075a) (w 0x139c507412b8256 0xd145b04c0b89de 0x6025b0c569064e 0x6742cd87410d2a)))))))) (q (q (q (q (q (q (q (w 0x1e440a58802833b 0x100c423474192d6 0x336e04980ca92d7 0x336a66ec055108d) (w 0x29b266fca99059a 0x15c452544ab8956 0x29b62988c649497 0x326a3dbc5290f6d)) (q (w 0x14ac3984c65816a 0x2dd62968b748e63 0x1bea30fc5330c3d 0x14b44b046fb8a46) (w 0x2f962988be492c3 0x2432611c5311845 0x28144a94c9b8a4e 0x2b162918ac492a7))) (q (q (w 0x2eb23b4c56d0ed1 0x14ac5e54bad8652 0x31e60ae8c789797 0x2d8222ac14308a9) (w 0x5c466f4b618696 0x2b8e2998ae299bf 0x23e25b4c56b16d1 0x14a44ef48f98a42)) (q (w 0x5e60ad817893bf 0x1bba298c5311619 0x14cc5fa46ef8a66 0x148e2918b5c961b) (w 0x3062294c5290fad 0x149463847d78962 0x2fd62928cba96bb 0x2caa60cc5251839)))) (q (q (q (w 0x14ac55b4b2b8a4a 0x19343338058956f 0x2b6c30e86088ccf 0x30760078b788c3b) (w 0x1642638c18f17c5 0x13bc2734cbb802e 0x338e2aa858099c3 0x160a2e6c5cd1251)) (q (w 0x5d41114ce58696 0x15cc38c4ce7808a 0x1ca44e18a5e99d3 0xd0c1c589de99d7) (w 0x2edc2d449df87e6 0x7642e04ced8b1e 0x2eae5d5859a99df 0x33c63d184071111))) (q (q (w 0x1772679c0611461 0x5ca67ac5c118b6 0x1edc44c4cf7919e 0x16da67cc8bd114e) (w 0x75c63e4cfb8726 0x33fe05982ac99fb 0x157a680c2651239 0x9945ea861d0316)) (q (w 0x29860668a609a07 0x2a0a682c42f0bf1 0x25040354d078a2a 0x25062b7817280d7) (w 0x186a684c25f02e5 0x78c5fb4d0b88be 0xa3a687c0391a1b 0xbc2688c46108be))))) (q (q (q (q (w 0x2843db4d1381d2 0x266e030899a9a2b 0x17242e589d310a9 0x34660c985609a2f) (w 0x2fd268dc43f0c0d 0x3942744ceb99d6 0x347e1868a5e9a3b 0x3486684831105e1)) (q (w 0x192652f864914cd 0x892690cd2105e9 0x34245964d2380b6 0x349e00b82b09a4b) (w 0x540c48d090559 0x34ae61086e09a53 0x157c696c3650b21 0x4400782b09a5f))) (q (q (w 0x34ce1ab83f09a63 0x170269ac18f0449 0xaaa69bccf503fa 0x109c6704d398322) (w 0x13545a3863c9a77 0x245438e8775168f 0xd2c3fe4d3d921a 0x2e5e1a58b969a7f)) (q (w 0x202a6a0c3a71651 0x350e40685898b12 0x25026a2c2550539 0x25026a3cc891916) (w 0x5ca6a4c2c50592 0x231c0b94d4b8f92 0x353e44681729a9b 0x3546447817b108d)))) (q (q (q (w 0x22b26a9c0cf0fc5 0xe4c4534d558aaa 0x3746a94d579112 0x2ac04f87c09aa7) (w 0x34c06e87d29ab3 0x356e06887da81a7 0x1eec3fc80a110bd 0x1ee405088489abb)) (q (w 0x27c3e54d599ab2 0x4dc3d14d5f82f6 0x22dc0b941338266 0x27364e682129ac3) (w 0x16d26b1c8c302e5 0x30f43204d658716 0x23526b3c17b187b 0x28026b4c85902f6))) (q (q (w 0xe1446e4a01887e 0x14cc574438586fa 0xd2c02a83ea95d3 0x35b6055829e9ad7) (w 0x854108803113f9 0x34043118adc9adf 0x35c611983229a03 0x35ce15d81350641)) (q (w 0xa826bacd290561 0xd40e64d7784a6 0x17726bcc2e105c6 0x9dc0b243d787ae) (w 0x22226bdc56d0336 0x1545034d7d80aa 0x33e63878cf89aff 0x96c30a86b10ed5)))))) (q (q (q (q (q (w 0x6b4121425b84e2 0x33262e58cc88d63 0x1f403c81af0485 0x360e132860a9b03) (w 0x361610181fd00f9 0x1ffa6c3c1850445 0x2cb26c4c79f0092 0x31dc42f4d8b923a)) (q (w 0x22826c6c24b04ca 0x154c2e485ad0b7e 0x188c59645ad8716 0xd4c2a98d8d0c12) (w 0x171c45046238c86 0xe2c2a981bb0b5e 0x188c6b388489b1b 0x8cc32183531b1a))) (q (q (w 0x22143c58b6e8c47 0x30f26b3c3f90806 0x190c1a98d8f8466 0x362a6c8c84902f6) (w 0x4f43ff4d8b84ca 0x1b7a6cac8991b27 0xe9c44b4d9789fa 0x1b4c6c983229b33)) (q (w 0xc1c58b4d9b8c82 0x75c69b8c7c962f 0x367e17f885f1b3b 0x366e44c83531b35) (w 0x34926d0c0af0561 0x22742e081d512ea 0x368e0dd85b49a4b 0x8841f981bb1ac9)))) (q (q (q (w 0x30843b54d6580be 0x369e6c983249b4b 0x229432183530c81 0xc40e74da98da6) (w 0x8542ea82111b57 0x36b62f685eb0af6 0x2da26d7cd9317dd 0x2ae415f82bd085a)) (q (w 0x103469288970f82 0x17b42e485ad1ace 0x226440c88730bd2 0x1d4c4518553056a) (w 0x22943218353122a 0x366654b8d989a4b 0x31145f080cd110a 0x8440dd8d8d0b8e))) (q (q (w 0x190c44c85790af6 0x154c4528d9d1062 0x17040dd8d9097c3 0x2f842f48d250b92) (w 0x190448686a90e3a 0x190c1a989150ea6 0x154c4528d9d1062 0x6ec5578d909a4b)) (q (w 0x172455c85c1084e 0x2f846b385e9112e 0x1d4c354871d1b5a 0x188c48a8641121a) (w 0x1cd434f8d9d1062 0x217c69285ef0ab6 0x369c2a983531b5e 0x229432188991b52))))) (q (q (q (q (w 0x2fcc54e46239142 0x2da25f0c9150eea 0x6ec1b58c7704a2 0x17242d685c111c6) (w 0x22642a9881910e6 0x190c1a98ac9131a 0x15e45ed45ad914a 0x22142d685e715ca)) (q (w 0x226c43988a30db6 0xd4c564898d141a 0x226445088971ace 0x15e62a988a50c86) (w 0x1a7c610826f1af1 0x15e42f7855b0e6a 0x13f444b8d671242 0x197c5f084f50a02))) (q (q (w 0xd4c40c889b0c82 0x367442f823b046e 0x22646c98da90642 0x8cc4188d9f0c86) (w 0x154c45088a50c46 0x2fbc29d8a5e8af3 0x299c3ba86c905fe 0x9044e345ad8ea6)) (q (w 0x2b62311cd65047e 0x13d452f83310632 0x112449446db8b96 0xd5c4248341056e) (w 0x1b6c44b878b097e 0x8540df804507ea 0x30ac31188310422 0x22143cf85ad10be)))) (q (q (q (w 0x100c208857b0b32 0x2b9415a83f90812 0x1d2c6d38a670bd2 0x1b243a987750d52) (w 0x21cc48a86411592 0x154c40c889d1136 0x172c321889906a6 0x15e42aa88a3114a)) (q (w 0x13f413b87688af7 0x297c31d83210a02 0x13f437046238b96 0x114c3b446db8a02) (w 0x2a745858ab30812 0x188c1838c210db6 0x1b243a9877515ca 0x3592311c5cb122a))) (q (q (w 0x1852494c88507f2 0x188a692c2771b4a 0x15e42aa857b1b26 0xd4c40c889b10e6) (w 0x15e645286431132 0x77c2bdc1bb19e9 0x8446d582148c47 0x359e32188a49acb)) (q (w 0x108a6c6c5011b2d 0x6546d04d919ace 0xafc42487c11b2f 0xc1c18586570572) (w 0x226c6d382b50646 0x36a43e0cd931032 0x1cd444f8d671132 0x20c26d2c5790aae))))))) (q (q (q (q (q (q (w 0x35e26d5cd9d0466 0x364c190826f0d82 0x226411982371842 0x206444d864306a6) (w 0x2294360c2ff0d3e 0x155c39a8da51b52 0x36ac42f4dad8af2 0x369445085531b5a)) (q (w 0x108e32184229b4b 0x22626d5c1930dad 0x36b632184230b5a 0x24826d7cda5114a) (w 0x1b6c2068acb06e6 0x18ec19082771842 0x22643ba8d9314be 0x21cc321842306a6))) (q (q (w 0x36c62e588191136 0x36a46d28daf114a 0xc8a6d7c85f05fe 0x190c44c8d931b62) (w 0x36946d488a51b67 0x10340d28baa9b6b 0x226c6d38a670bd2 0x150a6dbc5cb1032)) (q (w 0x225a494cbf51252 0x24a427784f51a3a 0x31f40dd85b50716 0x8cc11e88310f3e) (w 0x2b243a58db7044e 0x1c9c3a98d930b96 0x190c21183531132 0xc1c18687e1114a)))) (q (q (q (w 0xc2c2bc8da51b52 0x8422bccdaf1b6a 0x335c67641818302 0x349c2c949298b1e) (w 0x8443118d649b4b 0x33b40da8da48c47 0x367c4f24da58b1e 0x190c44c8d9306a6)) (q (w 0x36a652185b29b3f 0x25fc0c88c4b1621 0x13f42018a5a9b5f 0x2b9401c84f50a02) (w 0x28e42d98a5f14ce 0x1b3c50a89c3141a 0xbfc5f785ad0d96 0xe45fb45ad8b96))) (q (q (w 0x16cc183830b0b32 0x1d2c19185e91472 0x245456486c90ea6 0x36bc44f85ad0b96) (w 0x22646c98d9f1142 0x226c439864306a6 0x16b610385791032 0x164c676801319ad)) (q (w 0x229252dc97f0322 0xadc68745ad8b5a 0xc8c51c85b30572 0x2b24364874b1b4e) (w 0x15e440c889b122a 0x367c4508dad0b96 0x190c1a988991b26 0x31526cfc849040e))))) (q (q (q (q (w 0x367c4524dad8376 0x17ec45145ad8b5a 0xaac5ea824b1b3f 0xc8c0ba82b50c66) (w 0x1d8436482111b4e 0x2b2456b89151342 0xd4c5b9885f0af2 0x17040dd88991b26)) (q (w 0x36be32188310b92 0x1b7c160849d1565 0x1a240b286bd1b1a 0x10240d283070616) (w 0x17ac6d3832306e2 0x245450686c90bd2 0x206444d88731592 0x190c44c8d9306a6))) (q (q (w 0x36be1488daf0d13 0x3340728a97112d 0x22642e38c450716 0x36bc4524db58c86) (w 0x190c6cd4daf8b5a 0x18cc6158d9e9b37 0x16542cf85e9138e 0xa4c0ea889f1626)) (q (w 0x1d843118db502f6 0x190456b86a913ba 0x190c1a988490af2 0x228442f84230ea6) (w 0xae432786991062 0x226c21186c91b4e 0x190c44c88491032 0x1f8417f830b060e)))) (q (q (q (w 0x2d8a311cd9b061a 0x188c4524b6381ca 0x16b62d688a11b5e 0x16b42e586891149) (w 0x114c55946238522 0x5946c686df1616 0xadc1858409081a 0x369c6d98a670572)) (q (w 0x226436487531b26 0x21cc321842306a6 0x366e2e588191136 0x188c42485ad114a) (w 0x193c34a81808b5b 0x188e21e83408303 0x141444b8b630fc1 0x1892424c4ef09ea))) (q (q (w 0x1044442879f00be 0x2e82312c3f90806 0x212436d888506d6 0x15142a184f50a02) (w 0x1bcc450889b10e6 0xbc40668d989b3f 0x285a6ccc38b0b7a 0x359c6ca4da780ba)) (q (w 0x36566c886c917de 0x1844559844b17f1 0x102420686e10db6 0x364c3e0898d1b3e) (w 0x21cc1a988991592 0x228c6b385791136 0x1c9c36485ad0aba 0x22846ca885f1b22)))))) (q (q (q (q (q (w 0x17ac31b85428f83 0x3664375857e9acf 0xcc439d89dd0bbe 0x226c4398ac915ae) (w 0x103420483f90af2 0x150420188851092 0x359c20188851092 0x22646c9832305ee)) (q (w 0x17bc452864306a6 0x217c3e0889f0ac2 0x1c9c36485ad1b2a 0x22846c887750ea6) (w 0x172c6cd86888b5b 0x228a2d6c5ad114a 0x2e745a5892d0c46 0x179c5d08631110a))) (q (q (w 0xd9c490837306d6 0x1b8437987050c4a 0x140427e86c1112e 0x1b4c3b084ef09ea) (w 0x2b5c5f08a0d131a 0x21cc17f8ac90c82 0x1e7c2bc889d1136 0x22646c98353047a)) (q (w 0x16b411988310c86 0x33f442f45df9142 0x8cc41882270bbe 0x177e45288a10b5a) (w 0x16cc18382ff1a1d 0x1b243a58db11472 0xd4c2e584231592 0x15e440c889b0c86)))) (q (q (q (w 0x177c2d6823b0466 0x1d2c2d94423914a 0x16b627a85428af3 0xd4632a86e906a1) (w 0x28ca2efc3f91651 0x63c111462380c2 0x191a344cd310c4b 0x61c66746c181b2)) (q (w 0x1f062e58cbe8f3f 0x2066293813d0ee1 0x1102418c36b0afd 0x2d1a424c60d15b6) (w 0x1e2a5a3c9c313ba 0x142c5cc478b8826 0x5d410e4b998676 0x2f861508045173b))) (q (q (w 0x12e22d6c4110b59 0x13d45e14cbf8826 0x34aa667c52701ba 0x1a543274d0f8812) (w 0x34ae39a85568d2b 0x1b12048c4590121 0x8cc5b9445984aa 0x85c08f82a09acf)) (q (w 0x1b0606a86c09b23 0x193a6c9c5cb0bd1 0x2943234d958d82 0x366e2ad85809b33) (w 0x194a52cc1c514b1 0x6f41084d9f809e 0x17a41b8859a9b5f 0x166e0f481ef0bd6))))) (q (q (q (q (w 0x84a6d8cd590ffd 0x3745a3494f929e 0x24741564db389ea 0x3744da8db29b6b) (w 0x1a3c38984a09b67 0x7c40fe85c29b6f 0xb840458c2483fb 0xffc1f24db985ca)) (q (w 0x1bcc370839f068e 0x36f61288d789b77 0x17fa6dfccb7147d 0x6d45874dc18aaa) (w 0x370e0ba82ae961f 0xfc26e2c23313c9 0x1d242db4dc78716 0xaaa6e4c55515ae))) (q (q (w 0x15fa6e5c27d0506 0x1544b04dcd868e 0x374604d82b09b9f 0x9726e9cad91095) (w 0x13d4459425d8d5e 0x375658081648d5f 0x1db6177876d05e9 0x375e326867301c5)) (q (w 0x88a5bac4bd16e9 0x376e1138dd980c2 0x10dc07186770e09 0xcac24040e3811a) (w 0x88c0334677864e 0x89c0228175041a 0x57c045825c9bbb 0x32ae0308caa84bb)))) (q (q (q (w 0x18f23afc75f0c81 0x175c2e14ddf89ea 0x378618687de8baf 0x193a6f1c34b1475) (w 0xae458b4de5856e 0x37a60288dd69bcf 0x75c178869305e9 0x348e0eb8d228d27)) (q (w 0x8926f5c1d50bad 0x100c3ce4ded80c2 0x26cc2514def8822 0x37c62cf85909367) (w 0x8825a8c4f516a1 0x1fda6f9c1d1047e 0x28d442c4cdd99ba 0x37de40d8dd69beb))) (q (q (w 0x11c46ac80a30f65 0x37ee02a81249bf3 0x37f612081830445 0x11d638e847509a9) (w 0x2eda4dec17b1379 0xd0c2944dff831a 0x243423a8aee9c03 0x133423e44759566)) (q (w 0x24345598aef0e1e 0x5ec1a5892a9c07 0x381e20189209c0b 0x2fd2599c2331665) (w 0x382e5998e09953e 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134346),(51,11677712430),(53,111526358554691710335696904),(72,10183021592041931055122),(105,85768014356507),(113,282277532887434866873424109578),(120,133055538471123),(122,212523165492200682788326650029407069528578917757329434),(127,467996951341241270804879163528),(149,86441664338046867269173273),(152,9150625517433354133702),(153,1008885483583037465),(178,14905419600110310195234),(188,2089335797133173826439968242941962),(190,2842945),(191,1324114368627277863),(192,411078048925814595148352666896638757109794),(206,472934040799199271),(229,10994520702001000833034),(230,10994736874783114616842),(231,10994736881380184383498),(238,1053944579802652841),(245,100062068129825),(254,129206173704365),(260,94902890714777104454901799),(290,11879694480),(291,7969961829225159319755),(300,11289668611578937106450),(301,4317051569788667977746),(302,34456821090472030252523530),(314,1013428126947156118),(325,136355885252797),(408,7707597932361278720592461202784322),(409,53199119357155448965939336),(422,1468220762757857351),(423,1468229558850879559),(424,252565762575990229080561827850),(425,1835103),(443,127243279833567804797796360),(447,127007083249801),(450,1094502817254269129),(461,12175256455500821782538),(462,12175328513094859710474),(463,12175328519691929477130),(479,3579091737046895820829),(481,1058459725644046478),(491,15906209933),(522,113813011087535),(526,1026944424327389329),(528,123159329751184),(529,1753174),(538,12470404365078758055954),(539,12470512453668838203410),(554,436900846807416861),(556,4243174508307478405146),(562,133605831155925),(567,73752592536779443454320793),(569,1058460275534569670),(570,240188780772735502075587452954),(583,972895731106103367),(597,8412728729038447386839),(603,1121521666642092236),(604,1026944424662892697),(606,2842718),(607,133603213639863),(609,9187573052624927908041),(626,66499000730108219589451930),(652,123160135155868),(653,12986944728738331623441),(657,12618009843415447429145),(660,12618090910408166268998),(664,8296213655892576140887563882840074),(683,194620672491619),(684,194621209362531),(685,194621209395299),(687,15705358563),(688,16242229475),(689,16242262243),(700,1914089222441812010),(701,129207784276011),(708,133606165790750),(709,133056142303399),(717,13578424990195270393896),(721,136355080093896),(722,136355080093864),(723,128108541313192),(724,136355079848104),(726,12986944728738532950033),(742,18112901908010467452966108524538298402),(747,1058458625931321514),(748,15906717900),(749,15906717868),(750,15906472108),(751,13893189713),(766,1878064824006098994),(778,1675403390463148084),(781,134706416484532),(782,1117026313418735794),(783,10551893412126692425745),(785,1053956124741853350),(786,100617126535310),(787,2039903),(796,194067560792096),(800,3539038),(803,1751936541212688394),(804,481935743032721456),(805,1769950939722170378),(806,1787965338231652362),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(809,1823994135250616330),(810,1842008533760098314),(811,15089887040847405711394),(812,3449143),(813,468418345470132256),(814,3514655),(815,3547451),(816,32342234076958386819817532),(819,193138595101796551330933891082),(820,3481873),(821,3514641),(824,3449113),(827,1540282755446235158),(829,3514653),(830,3383583),(832,2810143),(834,74955503988154381854113816),(835,1121523315976560841),(836,101167352119471),(837,14647165183078376472610),(838,1117015867454570701),(839,14499591248083033849922),(840,86441553801713007995387935),(841,8670811983992618975386),(842,10884029392041627942946),(844,3186987),(847,3350827),(848,1445681871819456550),(850,423364206314962958),(851,1508732266602610702),(852,3547439),(853,3186995),(854,14757656497436332810258),(855,136354072371293),(856,101716705263788),(857,11437373169657520209951),(858,1400645325454360590),(860,2810167),(861,3547447),(863,3383611),(864,14351864159359312584731),(866,423371354281492506),(867,10551929453568162258970),(873,3547457),(874,123709488275666),(875,127008761307302),(876,3187015),(877,15052993577442286829634),(878,3219787),(879,14942313105852063088706),(880,15052993570294320398402),(881,3318087),(883,396364600662482975),(885,114363102478407),(886,3187019),(887,27506272499040244306853919),(890,9150625517433353994438),(891,3023183),(893,1585320400987529296),(894,3514703),(896,3187027),(897,103915862761628),(899,824256049930616982),(900,436900847076114463),(901,1058466873409683661),(902,1657383493724545103),(903,3514711),(904,2810159),(907,1058448728716075162),(908,8707921672962785788108),(910,3514715),(912,2028478672963555933725056765018140),(914,1013423729169260689),(917,436899197002973215),(918,1040451374918820039),(920,100949254004974105169363023),(923,1026942225236975816),(924,121510465020114),(925,3481959),(928,15033565217),(930,194070782279728),(931,2974017),(932,3416427),(933,3481963),(935,3800277003004343951382),(936,202317321011280),(939,58830180974640),(940,1441184320109936669),(943,423364756406353934),(944,3416435),(945,3449203),(946,8929206034605851328662),(947,1666430276136091730),(948,35365286459720864111280180),(950,842272098311438490),(951,1053945129088696474),(952,51681073496096),(953,486432744248049696),(955,58830181072956),(956,12765845008632473411666),(958,114363102470286),(959,423388948615282714),(960,8670983144970466771151),(961,1414162721943052317),(962,12322888965331752706122),(963,1441182120482701337),(964,13356541721272637874250),(965,123709756661965),(970,1121529913046376658),(975,1121523315976298665),(987,12618090910408166268950),(992,58830449524778),(1003,9187568539678377894089),(1018,101167352037427),(1032,32644576221332034076016657),(1036,53330340937759),(1045,12323339328593695793231),(1047,136355079987377),(1048,13208337187768711716937),(1050,111611974123661),(1051,74962366992199753001402566),(1052,8375664079363223412878),(1053,118761685901462),(1054,2150183023526277184971203076702218),(1056,1121529913046393045),(1060,1094498968896454834),(1134,1094495120471548102),(1135,1008901983707070513),(1136,11678122033),(1137,1504255607157899334),(1138,125359158403281),(1139,113813011112078),(1140,3383655),(1141,2629919),(1142,11843233051280771596310),(1143,14832607381),(1144,1040450275608510671),(1145,10551947470165694996502),(1146,3579078226248215167008),(1147,932357836364963985),(1148,3579078221850168655904),(1149,157783677075488),(1150,12212194965348715659298),(1151,8264979067335235330075),(1152,1094503917638443206),(1153,1026940026482163865),(1154,3383599),(1155,1585320401054597151),(1156,8486484160886587252763),(1157,2892063),(1158,3506270),(1159,86441664356061815668711446),(1160,3468343687822224605201),(1161,423355959239426062),(1162,3383390),(1163,7674566194725924225164),(1164,29319698112917294823981078),(1165,423371354281426970),(1166,1117026313418776754),(1167,2891870),(1168,436900846807679008),(1169,1035907085978312785),(1170,79171347423262),(1171,133606032556210),(1172,9150625516330419536014),(1173,4243233078744483151910),(1174,1058466873409683663),(1175,100615380738099),(1176,8670996659067816632520),(1177,1094495670428688586),(1178,114363102445719),(1179,8523422700980246069390),(1180,8412692695292820635790),(1181,8412701700842472407194),(1182,1026937277300465809),(1183,3547423),(1184,124806650757288),(1185,1058448728514674830),(1186,11142297321521979711530),(1187,3984857034282886316046),(1188,1094478076094898346),(1189,175925618925600),(1190,423369154989801494),(1191,1292559484488859662),(1192,1094503917571096746),(1193,1117026313418997970),(1194,1058439924568932382),(1195,101167351095319),(1196,108205613165563492789141574),(1197,12986944728738331566097),(1198,3440734),(1199,127008090284185),(1200,10551947470165694996494),(1201,10551974509357457203214),(1202,1040440377856114857),(1203,8412701699742960402574),(1204,11142315338119512449038),(1205,927841585306673206),(1206,127558852591791),(1207,1013423728900579470),(1208,282280554095039643588122443794),(1209,175925820325936),(1210,12282306713),(1211,1094498968359354550),(1212,102266998014131),(1213,2213875032012842336282),(1214,7490080713748104462364),(1215,1044962122311065775),(1216,28411970586423007132172302),(1217,35062427860563494133268512),(1218,55314591967526261657600136),(1219,3514721),(1220,2892097),(1221,70730204169238078947467406),(1222,3481935),(1223,10588867999156358742048),(1224,3121473),(1225,3383643),(1226,2892123),(1227,3416379),(1228,2580767),(1229,127007486197935),(1230,8412728729038447321295),(1231,1040449725382910154),(1232,3481903),(1233,2213825487468333629454),(1234,1396217593001721878),(1235,1026944424327389391),(1236,436900844592824345),(1237,3383607),(1238,238048294338592),(1239,2629943),(1240,1094498968963571890),(1241,247617025360645595355291336728),(1242,1414228693312036890),(1243,199018786103370),(1244,3449175),(1245,3383639),(1246,3800452647788931833870),(1247,1040432131183337622),(1248,1544788004408262687),(1249,3416445),(1250,1121496924475826326),(1251,963869287847886934),(1252,14315123807345938333762),(1253,16309330098),(1254,1589797059895312398),(1255,1589797059895279630),(1256,29319919527920163138961440),(1257,1062978718233223343),(1258,1094504467595583658),(1259,1058469622188753101),(1260,3383631),(1261,2892111),(1262,3416411),(1263,4219253764885110406635521900691482),(1264,968388282987126926),(1265,1044962120432017583),(1266,51681073430560),(1267,51680267993117),(1268,109413689344166),(1269,128653330300989),(1270,16644784223),(1271,16644685919),(1272,16644751455),(1273,28411823012470417455759374),(1274,8966135553749580988598),(1275,1053905541636317214),(1276,1089999759597133854),(1277,8634085096041432768608),(1278,2028404386888390116774549011972106),(1279,116560246309013),(1280,8966144560948835467414),(1281,66196252509633430609363084),(1282,16309330130),(1283,232747236229651964539936358414),(1284,1044962122311327951),(1285,8265118739953760731278),(1286,3481969),(1287,123159933321309),(1288,15906513068),(1289,123159598211216),(1290,3383659),(1291,127007553347726),(1292,1441182670238515217),(1293,120410080493651),(1294,1053962173465280654),(1295,136351858475181),(1296,1053962723422486682),(1297,8486484158686758821927),(1298,65289669010057027776749704),(1299,113812742193233),(1300,102816753819802),(1301,247613398103517356855681761290),(1302,247607957051759260403119570954),(1303,264949393987766175309473579026),(1304,114363102060686),(1305,1053944579131490446),(1306,136349642858551),(1307,1116994973847085099),(1308,199018786078794),(1309,13208332681418425950255),(1310,1058466322848465038),(1311,1040432681274695830),(1312,8265118744350733107257),(1313,96218408665131),(1314,118211795869846),(1315,1058470170803519662),(1316,13651108582383788974135),(1317,128108541313191),(1318,233653402353738),(1319,1040450824424702118),(1320,103915594293390),(1321,96218677321870),(1322,11585073225236054728730),(1323,134706416500947),(1324,3948026603128125538351),(1325,1117019716348993711),(1326,1058466323049865370),(1327,208914390679612),(1328,102816282927131),(1329,1013423728900710542),(1330,1094495120404332698),(1331,202317320814640),(1332,3449191),(1333,75264635318065311360942248),(1334,12617969311018801094687),(1335,1026938926433222798),(1336,118211594215574),(1337,14430126247),(1338,1026942225639629000),(1339,114363102478503),(1340,118761685573782),(1341,118211594494102),(1342,120410617782426),(1343,99517681959056),(1344,1013428127954157718),(1345,1026944424662982860),(1346,118211594543254),(1347,1040455773166624934),(1348,127558852665510),(1349,1026944424931451080),(1350,1914089222441615402),(1351,1914056233065988110),(1352,2028404386284037923462673126932490),(1353,1094477526070509718),(1354,1094477526070542490),(1355,1558298803491651610),(1356,1121521666105114777),(1357,8486186851289478258712),(1358,436900847076114464),(1359,3023201),(1360,1026938926232289433),(1361,133605831188693),(1362,1094498968963555482),(1363,1058466322915647686),(1364,6715263390866586460175),(1365,6715398548333900587023),(1366,10551929440923711389721),(1367,1094498968359362743),(1368,2842911),(1369,436900847076180000),(1370,32039412254177977467813898),(1371,481935743771099215),(1372,53332421525578),(1373,247615514018881117783834509330),(1374,127007620407462),(1375,1292566082363932698),(1376,8929215044004330766538),(1377,7505387856700126030729720984199195),(1378,3579060207452397428761),(1379,247615514129579597174357114890),(1380,3473502),(1381,58830852178000),(1382,68916704768358342830153928),(1383,936845490254913676),(1384,1040449725517127830),(1385,29319698112943136233275424),(1386,114363102445735),(1387,3407966),(1388,53332421574688),(1389,133605831123122),(1390,1099011914909311159),(1391,1441216206215749664),(1392,127558852665527),(1393,2914918847612801204241),(1394,1657384043413250121),(1395,15089733922307694649371),(1396,23879015370781403396653070),(1397,1040455773233799366),(1398,481935193277063182),(1399,423355959239458838),(1400,102815746965565),(1401,3468343687822224572433),(1402,1657384043480358991),(1403,1950088878576943126),(1404,1711543786435682336),(1405,14315123789751940145186),(1406,8634058125577939419334),(1407,3121246),(1408,14942272563556993196059),(1409,123615875086320927760375818),(1410,3468397745861227175958),(1411,15348127970173423124512),(1412,436900846807285789),(1413,63778922938460),(1414,31243321878943707634555287773012210295862385197087),(1415,1040455771153162409),(1416,1121524412602171542),(1417,15571149026),(1418,53332421574687),(1419,1842027227269890082),(1420,423370803921633306),(1421,16617114724944771795730637837180223498),(1422,1058466323519676623),(1423,14497276114),(1424,113813011087511),(1425,1026944424931295389),(1426,1121523315976364201),(1427,15100919854),(1428,13960339658),(1429,53332488683599),(1430,12349530290),(1431,8302025743848535433361),(1432,118211594543306),(1433,1657384043010449455),(1434,1121529911972421813),(1435,468418345671458848),(1436,1441184319908610073),(1437,1058466323385434319),(1438,1121529913046130869),(1439,136355079921832),(1440,136355079848121),(1441,16617195862012035748447704936427544591),(1442,1526756559844163594),(1443,1032515441575013017177448480794),(1444,145657470096019569166547312004427082432546),(1445,1058459725644292241),(1446,12175256455500821782571),(1447,102816485294234),(1448,522470889397903420),(1449,127006881423459),(1450,129207784677578),(1451,1094503917571113162),(1452,129207784538314),(1453,118761685827607),(1454,1504255607157899278),(1455,2028466291749552967052931537059858),(1456,31737512876698645807292456),(1457,8670960626971927077021),(1458,96768768655505),(1459,1058449279075868826),(1460,32946327961798488759795746),(1461,252563344724350999822212415498),(1462,175925820325920),(1463,1058470171944542412),(1464,118761685434451),(1465,51681006321696),(1466,423388398255071261),(1467,544757697290793403921059741836),(1468,118211594076303),(1469,1396214294534086694),(1470,8966176092744169758924),(1471,1666456664415027250),(1472,1441205211099496473),(1473,208914994782300),(1474,8377170021388453065394537611518026),(1475,8929206035155875692742),(1476,1121523315976626377),(1477,14905419605058649391138),(1478,74962366992199753001500882),(1479,1117015867252736089),(1480,12322848430735546228806),(1481,8296332500252484433236495423520786),(1482,119861331804371),(1483,31243321877582079523831428445331070963849705832482),(1484,8929237562002467578061),(1485,1612398074918617126),(1486,792729753094307879),(1487,118761685909711),(1488,6775141880085588885621298107613254),(1489,62871706699349633019265160),(1490,118207567044679),(1491,1630361895557636173),(1492,133605361385687),(1493,259998239548003133278107533346),(1494,262473514573395310948597170186),(1495,1040450275608510665),(1496,11843246596168608317472),(1497,127008090284215),(1498,32039412254177977467813903),(1499,127008761258150),(1500,1117027411990864050),(1501,73450951463264434129682638),(1502,127008090284182),(1503,133053592027315),(1504,1089973926376063130),(1505,240188780772685932243049463830),(1506,1396214294534086678),(1507,226503153811488),(1508,8929282601297611768013),(1509,4243215057748501389391),(1510,8412701696994047139994),(1511,118761685852310),(1512,118761684885527),(1513,8634067138824441004186),(1514,1094477526137757862),(1515,1026942225773822109),(1516,2150183021712667094620374800023562),(1517,3724368744495445259213762556098501381221564482),(1518,118761685901393),(1519,1121530463204868153),(1520,767576023550124882096065527823),(1521,1089973376687325334),(1522,12618090908207934595091),(1523,1121521666105204940),(1524,8929070911221921120426),(1525,8670987640872774353070),(1526,109413152407694),(1527,175925820260384),(1528,8929215044004330766411),(1529,1711418441371975729),(1530,1585320401323024416),(1531,2028384577127457100133599765872650),(1532,522480785271013458),(1533,8670987648019868508330),(1534,65288783422205408773849233),(1535,75263602025646816876478609),(1536,129758144053347),(1537,1062978719843696715),(1538,8670987648019868377263),(1539,133606435258599),(1540,8966176069101918019757),(1541,1008921775722152029),(1542,130306826453197),(1543,118211594469399),(1544,8523422700980582056135),(1545,1094478076094898330),(1546,1121523865060548665),(1547,6937391252185562137352696987500616),(1548,3579064710502537232398),(1549,1040445877025063113),(1550,14430126223),(1551,30226318708691662164000839),(1552,1842027226665984034),(1553,10551929453568162258958),(1554,282280554205729115229634494482),(1555,114363101986891),(1556,7674741838959682371724),(1557,1121529913046163637),(1558,66498447071048940483936400),(1559,10551947455322220896270),(1560,8523422699330979070151),(1561,9187446931491174793366),(1562,129204025663563),(1563,11031603344631304355874),(1564,175934545469472),(1565,968388282987135121),(1566,423364756406353958),(1567,118211460325521),(1568,11437499272096421175334),(1569,125908511481958),(1570,1058470169796755610),(1571,118761685827751),(1572,15503999119),(1573,127008760971415),(1574,1121523865061097589),(1575,113808983597131),(1576,133055739773139),(1577,8486511180284925698087),(1578,1414162722278776874),(1579,6899906536318566621334),(1580,13651113095330943262770),(1581,129207784546474),(1582,79170139185167),(1583,113259361722383),(1584,100949106390486919353589774),(1585,3468343696068628963350),(1586,118209782366383),(1587,123155772080189),(1588,981868288160776225),(1589,12986944728738331623453),(1590,232749654376484134973912326158),(1591,7896134288640320413774),(1592,1089973376687399062),(1593,8634085116382599127127),(1594,1121530461661241528),(1595,51681006338090),(1596,19949416053143706691321866),(1597,837768498281513018),(1598,11812593834),(1599,102816149790893),(1600,98967590600734),(1601,100617260753049),(1602,8523328098446211137672),(1603,1094503917571063974),(1604,102816753819818),(1605,101716571013289),(1606,127008760971335),(1607,121510666354899),(1608,7969898751338826875028),(1609,837765749569536142),(1610,842269349196808334),(1611,833266548525547670),(1612,100949253964441708053258310),(1613,28723388447),(1614,8929070911222122463386),(1615,119857237205085),(1616,7600878270131204579382),(1617,8486321992267675230262),(1618,833262699832221838),(1619,15504023778),(1620,15704367134),(1621,127007485984943),(1622,127008761053359),(1623,96768768680081),(1624,6899893028269067477022),(1625,792729753094504593),(1626,96218677321873),(1627,11812593815),(1628,8929233021562488823895),(1629,127558852329623),(1630,12064621012759039246370),(1631,8412728726838752960665),(1632,981843547941068830),(1633,104576031423286146071388186),(1634,990912328639144093),(1635,136355079987368),(1636,1630361895557357615),(1637,119853277749278),(1638,1094503917571219657),(1639,29319808793396580555415574),(1640,8929061902373466046630),(1641,7969961814928823419033),(1642,129208119345182),(1643,128104850071694),(1644,1053962173465305230),(1645,65288783476248604570755208),(1646,927841582420713487),(1647,75263159357832243644145800),(1648,120410617364573),(1649,13208386729564038815782),(1650,13208337187767973437478),(1651,96768767614991),(1652,8671001163217602461900),(1653,3948040131520535953440),(1654,1117019716348870822),(1655,8707921672960638042284),(1656,1008919575893114961),(1657,114363102257303),(1658,129207784276138),(1659,136351522848936),(1660,1062225701984066208323351543830),(1661,13355924648408021327914),(1662,129205167063215),(1663,968375087236792473),(1664,1094498966815842487),(1665,614091710363008705866069606569),(1666,13651113095330339184727),(1667,8412728729038313152669),(1668,8412557571359201657000),(1669,134706416476340),(1670,2028392006581302911773276692037642),(1671,2028481146123219314910669719347234),(1672,7859263338288086687922),(1673,981888085410529436),(1674,103367400738063698075312153),(1675,7453326878976280207414),(1676,133056142106791),(1677,1099011914909573335),(1678,990912328102273181),(1679,208914390679581),(1680,68915671624569631903293594),(1681,1058448728514674833),(1682,35365286531782855188946978),(1683,109413756493990),(1684,8412557571909225906343),(1685,224307486441571),(1686,127558852731046),(1687,1053969871388991654),(1688,12349530255),(1689,936862535504175246),(1690,100617059385486),(1691,129207784317098),(1692,1040432681274720431),(1693,120406858768467),(1694,73448811005867911578877978),(1695,927798153926205470),(1696,129207314809039),(1697,127001244287006),(1698,11437499272096421175318),(1699,8375664084311025746090),(1700,1121521114201645228),(1701,810742502202212376),(1702,1053941280395296874),(1703,927840490828922958),(1704,8486430115490425069607),(1705,981870484633411611),(1706,8486484121854260568154),(1707,8265123242997524987979),(1708,963870386016215063),(1709,6862891406993494630427),(1710,963872585039691799),(1711,69518842685763405895426071),(1712,1008905284121591904),(1713,1035926881885814886),(1714,747805852612901954708832616486),(1715,51681006313504),(1716,1117019163639275559),(1717,826975079550868842794516340767),(1718,11437373169657520111647),(1719,411077715929231053555777641852316439298066),(1720,175925887361056),(1721,1441184869798633497),(1722,8412557571909225906326),(1723,11437247068317056942099),(1724,777516413555760094553181634604),(1725,14905496164052754554914),(1726,8265069139324829949967),(1727,232756605441688001758707834902),(1728,62870562861605474578579596),(1729,1099011913835569335),(1730,8744693534779314937998),(1731,96768768680078),(1732,963849490866233359),(1733,1117026313418793143),(1734,14942313113000029519938),(1735,51680200966182),(1736,6288294709540321106910483858055195),(1737,202317321011248),(1738,2028404386283927211470834052096027),(1739,127005942538393),(1740,117570471175457090184601610),(1741,108211921663782136115421222),(1742,129207784399023),(1743,122406174417886809864421391),(1744,101167352037529),(1745,1630397080600928330),(1746,1117019716348993702),(1747,127007553347729),(1748,109414243783225349371682914),(1749,127008761307311),(1750,1414224295198384181),(1751,11142099159290017587238),(1752,963870386016665623),(1753,8458542304513240418926059231600671),(1754,9150679559526484951190),(1755,247614909629780805311978291224),(1756,52174511276858908223245567086349860904),(1757,37272016120683018441663388145417178735482002489354),(1758,6369414462570566893675908771987500),(1759,1040432681274704047),(1760,13651108587333000773682),(1761,828762948696719399),(1762,51681073422368),(1763,936862535235256395),(1764,4243233078744483184682),(1765,103916131229862),(1766,13208337187768711635017),(1767,86441553765684210439553055),(1768,101167352037399),(1769,8043600124601765904416),(1770,2028466285401511664810180064043035),(1771,222849156487367541195838472202),(1772,113811266068646),(1773,113811198885937),(1774,51680335159311),(1775,1711431636585504828),(1776,113260167282749),(1777,108202661326189092844003375),(1778,117269494108169190139822114),(1779,15089887045796080574498),(1780,14955417426364607916704153666395979791),(1781,1058458625931436205),(1782,113811198918822),(1783,113259362132049),(1784,1121523314097201318),(1785,842269349196734606),(1786,136351656902713),(1787,539769060394598570915472228362),(1788,819738700904062999),(1789,86441664446142054620454934),(1790,824254950418817166),(1791,127008761258153),(1792,12618469225971206258775),(1793,240188780735828503129286238230),(1794,284758551601764819940420280367),(1795,436900846807670816),(1796,1661881594988322848),(1797,3984933619667954950176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252a706c4f50f41 0x1b82707cbf51312 0x11d227fc50309fe 0x1a9c630447581ba) (w 0x92c362450382f6 0x33460c58cd08d4f 0x246c32e820b12c1 0x37417f890d16e6)) (q (w 0x5d415a82b08417 0x384e16e82129c23 0x384610a8e110649 0x385644b80ab1095) (w 0xd3a70bc0d71455 0xecc26b4e1986d6 0x13cc56b8a9d13ba 0x1740ca8c849c37))) (q (q (w 0x1702642c01f015e 0x2c5c36d4e1d83aa 0x388618687f09c3f 0x43a711c0dd1085) (w 0x24c0604e25807a 0x28de51b88d89c4f 0x2b25fec2c717f9 0x56c10b40ad8cde)) (q (w 0x98467f466f82ba 0x24c0624e298586 0x38b61b887689c57 0x323235ac6b50541) (w 0x19cc06f4c8d8aa6 0x19ce04680df8c9a 0x38be0a1814b0f1d 0x2ae2672c17b19c9)))) (q (q (q (w 0xd2c2c24e31885e 0xc441878c809c67 0x38de2e588909c6b 0x31271cc98917e9) (w 0x320271dc4bb012a 0x17fa71ec2cd059e 0x1f271fc255085e 0x13d44574e41808a)) (q (w 0xc4c0ff810e9c87 0x9541048c409c8b 0x391e02283f08413 0x164a275c42709d5) (w 0x10ac5154e49831a 0x36c1cc84d89c97 0x393e0f881729c9b 0x30a728c17b19c5))) (q (q (w 0x1543fc4e53802a 0x15cc6774e5590ba 0x6ec2e489469caf 0x4b609687e4928f) (w 0x1eca5e2c0ab1789 0x380a72cc13d0292 0x21ba701c49b0142 0x5ca72dc8b301ba)) (q (w 0xd0c2c84e5d9156 0x398602487989cbf 0x1f7a731c5050fe1 0xeb46994e658a0a) (w 0x16262c488089a67 0x399e2a184031129 0x51e09d81470f65 0x51c3c881370f19))))) (q (q (q (q (w 0x39a671b863e828f 0x434089846b012d 0x39b61d38a469cd7 0xac2737c00f1525) (w 0x11944a94a7194e2 0x39ce0248e0c9ce3 0x29ba73ac1310921 0x3743cc4e7780ba)) (q (w 0x49409080490f42 0x306602a8c189cf3 0x39d61af8c431ce9 0x33b273dcb3f07e9) (w 0xd40914e7d802a 0x15dc73a4e7f842e 0x19743548e7e9ceb 0x39fe027890d0c82))) (q (q (w 0x1632668c16919a1 0xd7c2484e818ae2 0x3a161af89389d07 0x3a1e3ed80d110c1) (w 0x1f8a744c41114cd 0x2c2a745c90f11e6 0x10cc6eb4e8d8b96 0x62c0d8858e9d1f)) (q (w 0x3a4e3f481729d23 0xcec1d28b551581 0x3a5e208878e9d2b 0x3a661fc83f51bdd) (w 0x217a74dcc731141 0x1f8242fc7bb0936 0x361274ec7b10936 0x17662ed85d9079e)))) (q (q (q (w 0x35ea101c20307ad 0xa446fc43d782b6 0x31862978c609af7 0x393264cc52b1931) (w 0x14bc6b5452d8a5a 0x35fe2998d7e9ad7 0x2eaa2d6c5210b59 0x5745fb4bab8ad2)) (q (w 0x34360ae8d0c97ef 0x2f0a6c2c8751bed 0x58c2cd45278a4e 0x166e0af8a9082c7) (w 0x3812548c53318c5 0x5a46814bc38a5e 0x14ce299891098c7 0x330a488c5211b65))) (q (q (w 0x14845a8452b8a56 0xefe0a183be8a43 0x2e5a292c5251b75 0xcec5e9452f8a5e) (w 0x2d46510844308ba 0x1d9660e80130ec9 0x76a0fbc1f702e5 0x172c45d4b9783e2)) (q (w 0x330e69f880897a7 0x285a681c0a1121d 0x101c6304d3f9a62 0x19de33b88729b67) (w 0x33b2100c20119e9 0x143564dbb8322 0x1e8c09688028d5b 0xd0c5ad412d9c5e)))))) (q (q (q (q (q (w 0x37de0dd82e496b7 0x39f210cc21907e5 0x28245438e750356 0x28265d783408357) (w 0x146a5d7c1751465 0x7440b94df98276 0x38be11982109c0b 0x182a726c1490f75)) (q (w 0xbfc4364e7588d2 0x191274fc3211cfb 0x9944244ea18a6a 0x1a8635083229d47) (w 0x3a960a1813d0fa5 0x2022753c13d0ff9 0x16643424ea9827a 0x3ab609e880e9d57))) (q (q (w 0x3abe0af81610bfd 0x202a6e0c42f1b81 0xab2758c7fd156e 0x1544b44eb38586) (w 0x3ad627784e292d3 0x201a75bcaa30a2d 0x10cc7254eb9827a 0x265c17f89109c97)) (q (w 0xc8449782e29d77 0x259a497c6d10d86 0x189c4f84ebd874e 0x1b5e0ca86d69d7f) (w 0x2592760c45b0885 0x233c5414ec384ca 0x3b1e0c786229d8b 0x27ba764c1350f7d)))) (q (q (q (w 0x6b470246278c4e 0x1f6a4f7c223044a 0xe945f54ecb861a 0x29142228a849d9b) (w 0x120e24183ee9d9f 0x30a123c24709c5 0xf245604ed188c2 0x8cc10a43c98676)) (q (w 0x4c674081309da7 0x269a740c2330bd1 0x2c3c6684ed58872 0x33466238bb6961f) (w 0xe845414ed786b2 0x138a76cc353119e 0xd4c3218ed90906 0x120e3138b9f0c4e))) (q (q (w 0xd4c241864313e1 0x3b162568ec48907 0x233c4d34ed986a6 0x3b6432182470872) (w 0xd4c31384830826 0x91e1a9864313e2 0x27b2241c227043d 0x91e1a98643048e)) (q (w 0x2e7a4f6cd7b1b61 0x91c31383530a8e 0xd4c2a582468c4f 0x2d52123cebf0c4e) (w 0xd4e55189530e6e 0x1e403f81fb0085 0x189e60888dc8a97 0x28e24f8c5cb0b69))))) (q (q (q (q (w 0x347c4354c118aaa 0xbfc3244d7b8fb6 0x32414280989b63 0xf3c2df4ebf8186) (w 0x3b661238914879f 0x135476dca5f115d 0x3b7612389c313ba 0x3b7e009800f0921)) (q (w 0x3b8609c812f0f1d 0x1352758ceb11001 0x200a771c24701ba 0x4ce0a387c50266) (w 0x22220a3c0551379 0x4f445d4ea79d4e 0x26c5b88edc9dcb 0x3b9e09e880096e3))) (q (q (w 0x14aa774cee51015 0x91c5b94eeb9326 0x12f612384bc96e7 0x297a776c1350f61) (w 0x1dd42da852b05ba 0x243448a874b0e3a 0x3bbe12385cb1592 0x2aca778c1490f99)) (q (w 0x1a9c69e4ef3848e 0x2a8c28e46a7848e 0x3bd65dd855d07a6 0x91c6b9809f11d9) (w 0x35ce17f86a691db 0x2d1a674c56f19d1 0xcdc28b49b5936a 0x89c5b94ef7866a)))) (q (q (q (w 0x35ce06e8d729df3 0x1a9277dcab10a55 0x229a352c24702f6 0xf4c75b4efd9dce) (w 0x26d275bcbbb0aba 0x26d636486cb0d7e 0x91c202898f0c3d 0x3bfe17f8e68931f)) (q (w 0x3bfc40583931ddd 0x91c2778ad71386 0x28165028a089ddf 0x3bba330c2470cc1) (w 0x203a504c4ef1ae6 0x13bc17f86a701ba 0x26d612389b48d4f 0x1872777c72917e9))) (q (q (w 0x22ca77fc1710ade 0x15cc59146a78d4e 0x2eec2618ef51d6e 0x1ff2261c6a71412) (w 0xdcc6e64bbb9ae6 0x6ec17082710ed2 0x114c2df85c30aa6 0xf4c17f8b2b0a42)) (q (w 0x1fec401838b071a 0x3b8c26985171012 0x91c277842708ba 0x28243218bbb163e) (w 0x257432f89dd14d2 0x13bc261864115ae 0x130e12386a70bde 0x16c4386834316a5))))))) (q (q (q (q (q (q (w 0x276450a8a0d1932 0x172c20187750ef6 0x33fa3bdc39314be 0x265c4884a098596) (w 0x1a9a5a9c67f1223 0x91c54e46a78c86 0x245e76f89169777 0x100c2778ee71775)) (q (w 0x130c44386a7114e 0x1a9e1238b848987 0x3bb25c2c5470985 0x8cc6d84cff825e) (w 0x3aec09e8b069ae7 0x2aca583c8bf101e 0x2c1a6d8c8a71dce 0x36c424a84ef048e))) (q (q (w 0x2e14261849509de 0x1a240334b07848e 0x2db411382b50466 0x23b44da884d17de) (w 0x1f1417f80dd026a 0x12d427788a71006 0x396455948ed848e 0x13bc58384b511da)) (q (w 0x91c2618b85092a 0x23b620188868987 0x1e724dac3931471 0x2a82583c7fd0272) (w 0x15bc6534b8586b6 0x36c677888ba994f 0x3a943f2812f1005 0x3aee20187fc9b9b)))) (q (q (q (w 0xc7a5e7c0b5179d 0x3aec54e4eed8466 0x157476b4ef1848e 0x99c4bc8cda9deb) (w 0x34e06982e292f3 0x2792780cdf50649 0x9945dc4f03848e 0x154c4da4bb995ba)) (q (w 0x109c50a89531e0b 0xc346bd86610eea 0x198642e886b0fb6 0x1dc26bdc2470ee1) (w 0x1f4a3b8c2471bea 0x33fe67f87b3027e 0x3443ef8ab70fd9 0x3ac456b89dd09aa))) (q (q (w 0x1dc2783c427048e 0x151c5d987719c42 0x362c3b84f098a32 0x130c3308f090abe) (w 0x2c7a330ccff09de 0x2bfc73447719e0e 0x2dc45774f07848e 0x1fb25b8c24715ae)) (q (w 0x203c5b880d10eee 0x12bc3b84777848e 0x198627785190cc2 0x4bc4058aff1a3d) (w 0x183c3c44771848e 0x2b5c7468ab70e92 0x1f7c3f687898726 0x1dda3b8c2470ee2))))) (q (q (q (q (w 0x198425287711c42 0x1fe2330c51909de 0x152458f842716ea 0x91c26187db0a32) (w 0x1e6472081228a93 0x2794299893f044e 0x21743fc80d10c82 0x34612387db061a)) (q (w 0xf54068812f0ff1 0x130c3ed851d079a 0x1b5622e86d481a3 0x146436a854901a1) (w 0x152653c8a9281a3 0x1d7a2a6c54d0a31 0x3b7c6c08c5f0466 0xf342e18deb0376))) (q (q (w 0x274c2a68b2707aa 0x14741e983c701a2 0x91c33085190daa 0x2002068c5190a8e) (w 0x2bfc76d454d825e 0x3443f1830d09de 0x15346e24661848e 0xf4c1e389d3164e)) (q (w 0xc3433086d50a3a 0x130c06888610fc6 0x1e22068c2470a32 0x26446b8451d848e) (w 0x146432180d08a9b 0x14661318e0481a3 0x39d2330ccb71779 0xbc33946d588ba)))) (q (q (q (w 0x264c1f384d30a56 0x10142a1872713b2 0x1fe2295c2470726 0x14ac3c84673827a) (w 0x14ae40587fb0fe6 0x1466178851905dd 0x1eaa3afc19316c9 0x91c4c781231df6)) (q (w 0x123e213848e8ee3 0x2a4a3bbc03b03b5 0x218a3c4c195016a 0x2adc45d46738ce6) (w 0x21340a388028fc7 0x375a0a3c2471172 0x39fc5488123014a 0x19744008ee700aa))) (q (q (w 0x21d4076817b121a 0x28124c7c2471036 0x264628985151a0e 0x2b5c17789dd0ef1) (w 0x1de61238f0705ee 0x1de44f2cab711b1 0x1de621384ef0c0a 0x151e2a38ed71645)) (q (w 0x151c2b787791321 0x3444378645119e 0xc6c53345478986 0x28544c3875317ea) (w 0x1d4a3a6c4030e9a 0x72c53380351dd6 0x156439a869f1842 0xc1c3a68a390b6a)))))) (q (q (q (q (q (w 0x1dec2e584030616 0x21ac43288630726 0x81c2bb881510ba 0x167c14789408ef3) (w 0x25b408081d10c56 0x181417782ed06ca 0x167c69741018c02 0xc3c18881730326)) (q (w 0x1de458f856f0202 0x40627785ef0c86 0x18a4300c36512d9 0x38dc2d941018202) (w 0x1dc429547799122 0x1dee0c38df08ee3 0x26461b281930b25 0x3442a384c30202))) (q (q (w 0x100c3a686488203 0x218c03389b50466 0x1926123885d10d6 0x1efc0a48bb10f0d) (w 0x1d361238889108e 0x29044da87471295 0x317c3b887479176 0x33407e80790e82)) (q (w 0x202a3b8c0ed09de 0x28546fd8a05936a 0x15043978727127e 0x1dc473581290e8e) (w 0x26c00480670e9a 0xd943c48c1d0926 0x12d45f388e507aa 0x15bc59a8b1f092a)))) (q (q (q (w 0x190c08085530c92 0x13bc26180d10a8e 0x270c1984747848e 0x3a9c3c3849f0d96) (w 0x38dc42387bf0e9a 0x1dc6444888b10e2 0x24fc091852b1005 0x1e438f874118be)) (q (w 0x13bc06680fd09aa 0x1dc4177824701da 0x2ef476f80b10012 0x3f6123806709de) (w 0x91c45d8db10a81 0x2f4c72c85408a57 0x1c9c29583930b62 0x135438d89930e96))) (q (q (w 0x1d341778247019a 0x19c07e8495096a 0xec41e683d50f12 0x109c22e86050a2e) (w 0x154c32485ef0e8e 0x3442a386430202 0x3f612384ef0986 0x167c1b2818d0b21)) (q (w 0x3f418783111282 0x130c27785530c92 0x40406885470c86 0x393425a86a681fb) (w 0x172c5338e0b0ea6 0x19c1c982330806 0x91c42e886b10c6 0x14ae2a68a5e831b))))) (q (q (q (q (w 0x31b22a6c36515d5 0x200c3e2823300aa 0x4d4123884d1482 0x2cac324c8030f8a) (w 0x13bc3c480670e9a 0x91c25a84950c86 0x40407e818d0a9a 0x130c27785470c86)) (q (w 0x2bd47738e0881fb 0xd940c985910b2a 0x382a080c8af0b96 0x229c08088331dce) (w 0x22bc2e588b30c86 0x3f627780fd110e 0x109c27789e51129 0x3f42af8aa312a6))) (q (q (w 0x2aca080c6431166 0x1d4c57283311d4e 0x223c56b89151386 0x222444588711c6e) (w 0x2cac45d418d848e 0x1caa28ec4950a3a 0x3ac455b8ee50806 0x147458f84270fc6)) (q (w 0x2a8c28b83b1031a 0x17bc07e81010abe 0x165c198418d89de 0x2b5c5958acb1386) (w 0x100c2e588a910ea 0x145c45383b1048e 0x2a8c2f784ef0202 0x63445688af110e)))) (q (q (q (w 0x21ba07ec0fd0abe 0x1c243fc41018986 0x31f20c6c8630806 0x1814602451d844e) (w 0x151e0eb82ed163e 0x311417a8605163d 0x33a45418547020a 0x3f40eb80d10a2a)) (q (w 0xf4c1e389d2820b 0x153622e87388a8f 0x4142a386a78a2e 0x3bd2082c10101fa) (w 0x157465383531a0e 0x35a402a8ed286a7 0x26840338895101e 0x3f408283531592))) (q (q (w 0x2c8a082c24701a2 0x3bfc1a9cd07179e 0x404068810504ca 0x38a44a041018c8a) (w 0x152454984c70312 0x2ee41e38deb016a 0x3f477b854d0a2e 0x11742348d82820b)) (q (w 0x84c53084d488d3 0x190456b86a913ba 0x190c08044c7848e 0x13bc0c6885c8a93) (w 0x63612385490986 0x1c261238d511b1d 0x360238dc0551399 0x131c54e8c5f0252)))))))) (q (q (q (q (q (q (q (w 0x51c201824700ce 0x181476f87090466 0x6ec0338b1f084e 0x1c6c5fa4147848e) (w 0x19241198e591de2 0x51c24a84b50e9a 0x91c0dd806709de 0x151c6f585bf0b86)) (q (w 0xf4c1e68101031a 0x153428b83c707aa 0x51e2a480fd1d6e 0x6346f58d49097d) (w 0x145c1e983c70b7e 0x3f42a481010a9a 0x263c4194101828e 0x22b435388610a8e))) (q (q (w 0x3442a48eb7114e 0x212c261888701fa 0x22ac1a941478202 0x5d434d8d64831b) (w 0x17545ea868b0d52 0xad415f82bd0e5e 0x8cc7078bf51c16 0x41450487c318d2)) (q (w 0x206c45485ab09de 0x20cc44388a704ca 0x3440c685170a8e 0x130c430814708d2) (w 0x2572068c10101fa 0x8f44f940fd848e 0x1e42080c2470096 0x41677087d30282)))) (q (q (q (w 0x399a0a0c51d0649 0x3ab445f4147923e 0x7ae0f5884c831b 0x1dfa0a3c247028d) (w 0x33044054353848e 0xad4125897a88d3 0x130e0c88a3f0566 0x492090c2470241)) (q (w 0x91c23d4125848e 0x131e123854488f7 0x48a28bc2470a81 0x91c0934123848e) (w 0x1476123895a824f 0x135226bc24709ad 0x91c26944d5848e 0x1506123854289a7))) (q (q (w 0x11fa29fc2470a7d 0x91c240447f848e 0x11f6123847c8903 0xf9a26cc24709b1) (w 0x91c1f443e7848e 0xf9612383e487d3 0x26021f5c24707d5 0x91c4894543848e)) (q (w 0x151e1238a068a8b 0x279a2a4c24713e5 0x91c4e8454d848e 0x146e123851a8c93) (w 0x2532345c247121d 0x91c32046a7848e 0x1c261238ad68c83 0x2b2238dc2471219))))) (q (q (q (q (w 0x91c5d0471f848e 0x1d1e1238b928e73 0x2bba3a6c2471631 0x91c5c84771848e) (w 0x1e261238bda8eff 0x2042033c24700cd 0x91c60b47e3848e 0x20ce12389209023)) (q (w 0x1152486c24718ed 0x91c5654455848e 0x244e123892a921f 0x26a248ac24717f1) (w 0x91c095491f848e 0x24861238b0a8257 0x34f2362c2470d89 0x91c3e0492b848e))) (q (q (w 0x25361238a588f83 0x359a3abc2470ead 0x91c5a3495b848e 0x25ee1238dc892bb) (w 0x11d24c0c2471879 0x91c4de4475848e 0x140e1238502931f 0x37721dfc247077d)) (q (w 0x91c70d49a9848e 0x246e123891a937b 0x82a4e6c24715e5 0x91c701420b848e) (w 0x274e1238dc493a3 0x3a3222cc24708b1 0x91c74549e5848e 0x27ce1238e7893cf)))) (q (q (q (w 0x31aa503c2471a05 0x91c5844a59848e 0x19de123867694c3 0x381a4c1c2471305) (w 0x91c5824a83848e 0x2ace1238dfa953b 0x892123c2471bf1 0x34d2564c2a7001e)) (q (w 0x8840334acb801e 0x2bae387847e95af 0x27b66ac89ed0fed 0xfd4577c0191a4d) (w 0x2bfe213848095e7 0x5d4582c22300cd 0x2c2e34084809613 0x2c6609088f31ab5))) (q (q (w 0x2eaa593c04b0249 0x2d1e2f685eb03de 0x267a5b2c0490249 0x3c3b2499f8742) (w 0x2d6e5ad83e88ecb 0x1b825b8c90b0a81 0xfa25bac49d093e 0x2b9c5ba4b918686)) (q (w 0x2e866df80669727 0x35c419082b5044e 0xf042f54bb18646 0x102439387530a82) (w 0x2f3e05a883a9773 0x2f6e1fd84f30a81 0xab424682811a15 0x2fe62778a5e8503)))))) (q (q (q (q (q (w 0x49260bc0e51a41 0x1c9c263494f929e 0x2acc2018c3d8cfa 0x11340468a2a98d3) (w 0x8460cd82109457 0x21401a819b13f9 0x49409182150426 0x27f6139893f0d52)) (q (w 0x84c04280350ca9 0x19f44828ab30246 0x276c2a04c6b80aa 0x31de0d28baa98db) (w 0xc8a0c0c2110301 0x846369832513fa 0x27405e80830241 0x1b4c3548e108107))) (q (q (w 0xa06140862e817b 0xa041be8a4b0561 0xa0625a82cb0922 0x59415b82f9063d) (w 0x5dc0de81c30ca6 0x1b4c35482150426 0x27f609e880c86fb 0x190208bc071022d)) (q (w 0x329e0938a4b927e 0x330645e864311b5 0x3b6436449fd93fa 0x270c384431f863e) (w 0x340e76c875299d3 0x3c0a685c7230a0d 0x276c1f44d27844e 0x3c0a4edc403098e)))) (q (q (q (w 0xc346b84d2f85ee 0xe041bd8aa69a6b 0x34f60c789428703 0x37b26a4c9bb08f9) (w 0x277426c4d5b831e 0x360e1758b509acf 0x2fe237bc6f707d1 0x63c1584bf985ee)) (q (w 0x36c60c885929b1f 0x13626e2c42f06a5 0x155446c4dc9885e 0x2ac655884d89bbb) (w 0x48a388c7110901 0x76a6f5c6ff127e 0x8660f883ad0432 0x37c616782cd02e5))) (q (q (w 0x3126fcc0451b8d 0x89403340c582ae 0x37ae6f583e69bf7 0x2f1a0eec1dd00cd) (w 0x1240914bc79db2 0x381621784d49c07 0x1dc2703c42f0901 0xad45e34e09819a)) (q (w 0x279c58c88609c1f 0x2c6624d883293cf 0x17ec708c76301f9 0x388627785409c37) (w 0x502714cd030bd9 0x1c3c38d414183ae 0x393611e85ea9c83 0x2572733c2550d4d))))) (q (q (q (q (w 0x4d455644fb89f6 0x39d6720848092bb 0x1dc273ccce90c75 0x11e41f54e7f8156) (w 0x2f1a745c6fd024e 0x17f43844e8d8466 0x385a756c42f0bfb 0x13e427b84d90a5a)) (q (w 0x1c2455b834513ba 0x2452296c3930dde 0x16da70bc56d0ace 0x14b2758c15d02c2) (w 0x10bc3778e17064e 0xe4c38487491d62 0x385e02a81268a5b 0x136409383e30901))) (q (q (w 0x348c1318d189d6f 0x3b5e4c6871e9a33 0x19a76dc2b51af5 0x2a3438f4ee18282) (w 0x145628a8e24951b 0x9601280af1309 0x4824c2c4f50a2d 0x8443204e2591d6)) (q (w 0x1dde3bb82f09dcb 0x3bae0b4816d0485 0x39e2778c74b0e3d 0x1cec38f4e798b96) (w 0xfd41d08c309deb 0x1502618c93d07e6 0x21c3284ef78822 0x3bee20184c68ca3)))) (q (q (q (w 0x3a2277fc1931bd9 0xb46eb4e89847a 0x3c1e1fc8832805b 0x2a325b1cbd716c5) (w 0x292c0914f098726 0x3c361d28d1c9e17 0x5ca787c4f51775 0x1362788c311061e)) (q (w 0x3c562178f138726 0x3c5e425884710aa 0x20044058f151019 0x33a431f4f158ffa) (w 0x3c6e09287f69e33 0x28b278ec3b30735 0x48c17280310382 0x1c244cb871b0cba))) (q (q (w 0x125c24c86e0945b 0x1cc676b87309e3f 0x100620083fd0dc1 0x3c0a790c5051775) (w 0x2bac38d4f23847a 0x3c62792c34b15d7 0x103c4e44f1985fe 0xdec53a440b8816)) (q (w 0x1d62793c3f307ea 0x4e47814759825e 0x87c1138bc69e53 0x3cb671283209e57) (w 0x16da797c12f0a99 0x12e42a84ef19de2 0x11fc70a88009e63 0x30a41fa4f338a52))))))) (q (q (q (q (q (q (w 0x12e41e5805d0836 0x7ec59180429853 0x7c1fa807906ae 0x15441e3841b00ba) (w 0x2ca21e3c41b1852 0x1fc21e3c3c70836 0x1c5c0334c29825e 0x2bde57b86408e2f)) (q (w 0x1d3279ac0330c8d 0x26643c14f3784aa 0x35144d78b6c9e73 0xcb42d8887e935f) (w 0x109c26c4f3b8652 0x120422584369e7b 0x115c30a4f3f88fe 0x1dd417f8f190c76))) (q (q (w 0x2ac2a24f419db2 0x3d1652589609e87 0xae417d8d950245 0x2f1c781893f056e) (w 0xbe43274f478c82 0x3d2608f8d9905c6 0x1dc435386c11bc9 0x190432f859b1e92)) (q (w 0xbec15c80511e93 0x1b2419183251e8e 0xf145d14f479db2 0x2e465c884909747) (w 0x31a7a5c09f1539 0xe9c4734f4d804e 0xaec04f85489e9f 0x8840d389429ea3)))) (q (q (q (w 0x261c2a04f5383ae 0x242e48581209eab 0xfaa08bc075022d 0x1242a34f5780aa) (w 0x2d9609c8b649eb3 0x3d6e11382331609 0x2c2e0558b0b1845 0x22127aec4030ead)) (q (w 0x224c448888f1b82 0x4d44014f5f910e 0x22e27b0ce590f8a 0x3a3c23e49fb93f6) (w 0x15143b889b9009e 0x229c24d8a6101fa 0x3a3e3e18801112e 0x3d8e4018a911111))) (q (q (w 0x3d96405870d0ff9 0x2a0c4198a270ff9 0x11f27b3c7b30936 0x3f44dc8ef31a76) (w 0x3da61198a669a77 0xe9c3e68f6b87f2 0x31bc24d83f707ea 0x1c7c0668a0d1a76)) (q (w 0x39647b387711522 0xa94698809b0846 0x3db600b80b5015e 0x1c7c5068f6b07e9) (w 0x26c7b18a3d1176 0x4d400b82a51a62 0x3db405787c51006 0x34ec5338c729ec7))))) (q (q (q (q (w 0xfe42f58bd31cb2 0x360c38f8cf3141a 0x108c565822705d6 0x3d8c03389430d12) (w 0x34c4153809b04ca 0x360e05a80af054a 0x2fd42f585cb1c85 0x1c7c5068e590806)) (q (w 0x22ea7b1c71b130e 0x200c45e88a70a5a 0x3f43b18f5f1ec6 0x1a242b182270b26) (w 0x3d8e2118943143a 0xc2c18382bf1ba9 0x274c1198bc70ee2 0x200c3e288a7026a))) (q (q (w 0x375645a8877103a 0x1f1c3da86551e3d 0x3dae4e880d7130a 0x3a3e458881b1d1d) (w 0x3a3c39584091ed5 0x13c38d89870ee2 0x26e433b8e590a8a 0x375472c8f6701fa)) (q (w 0x92c2118f6300ce 0x34c4153809b05ae 0x5c05a80af054a 0x381a152c2651b06) (w 0x7d40ed42a78696 0x190c1524d8380f6 0x316662c88ae854b 0x2fda6eacbd31d01)))) (q (q (q (w 0x332c40145cf8b9e 0xbc417b89d29c0f 0x3a3e27a88869cb3 0x22da7b1c0551011) (w 0x3d9e4e98eb99d72 0x2eea678cdef19e1 0x3dae4018def9c0e 0x386a674cce914bd)) (q (w 0x386e406880913f2 0x17027b6c3d107e1 0x9847594f6f83ae 0x3dc623084429d67) (w 0x229c503899901a5 0x1f1444c87e51006 0x4cc7ac40d390c6 0x17b244cc7a311be))) (q (q (w 0x13d423a48df8466 0xb240c58bd49333 0x3dce11f8066940f 0x5ca7bac37118ed) (w 0x324a7bbc1a91452 0x21327bcc1911892 0xdb42f34f7b8c86 0x29dc1584f7d86d2)) (q (w 0xfdc1e283f494ef 0x1a2e79c868a9eff 0x1eba56ac01915a9 0x17d46ef4f398092) (w 0x255c3624ddf9dc6 0x17c1fa49578ee2 0x3e0615282b09dc7 0x3e0e00c80171525)))))) (q (q (q (q (q (w 0x164455e862b0b51 0x157c680496592ca 0x3a27c3c4bf1f0b 0xacc0c489410622) (w 0x8cc18f4f8984ca 0xbdc7c48acb00ce 0x16f44a482f51912 0xad47c18265147a)) (q (w 0x6544b24f89897e 0xfd41fb8f891f0e 0x12fc6808f8304ca 0x39be0088e6e92cb) (w 0x157c2c8862b1129 0xb2444a4d019a02 0x304c51481f31a9e 0x19f44ae80cd152a))) (q (q (w 0x250c033894b0d92 0x22143fe81351a02 0x2a4c05780b50f7e 0x39bc25f82b51f06) (w 0x302418887de9a03 0x353c6238c6f077e 0xb1431682cb1112 0xad47c188950c86)) (q (w 0x25946808189097e 0x34040ca8f851cde 0x259625f8e6f12ca 0x249a604cec90ff9) (w 0x2a540f98f771282 0x304c14181a904ca 0x7ce13282ad0566 0x1e343c7849b08a9)))) (q (q (q (w 0x2a647a642838f46 0xe841fb44558596 0xb2493c06106c2 0x2c9c034808501de) (w 0xaaa016c61f0096 0x62416480699f02 0x7de2b981f681df 0x1452680cd490d91)) (q (w 0xf4c1e4451582a2 0x2e1619a8b848793 0x3d421e3c153078d 0x5745ec4d49826a) (w 0x2b261758ac897b3 0x28aa4e8c13713a1 0x11c47994a2b8656 0x392e1958e4a9d93))) (q (q (w 0x40219cc3391709 0x2bc22a41018272 0x2ce059828088ab 0x2ea2140c4af1751) (w 0xe2c4714b85896a 0x3d361ab83409e67 0x6e27a8c0611b0d 0x18473d4f778012)) (q (w 0xd8c4b68cab0362 0x3e607c80989cf7 0x3224d4c9a91ad9 0x24f461f4f8182ae) (w 0xd7c7428c469f0b 0x22b2742ca871892 0x225e44b87a11b66 0x3a720c1c18300cd))))) (q (q (q (q (w 0x15126d9c8331e42 0xaec6bd4f878136 0x3e2e75488b89f13 0x258a7c6c42709a9) (w 0x212a4b1c2ff16a6 0x3b2a5a9c7c3013e 0x39140884ecb85fe 0x3e3e6f980669c8b)) (q (w 0x23e640088f90ff1 0x1ff444380dd10b9 0x3c4e06e8f129f23 0x21343e28f4b10c5) (w 0x31f27a5c803114e 0x69c3834f9383a6 0x19c0e882248e0f 0x1dc27cac04518be))) (q (q (w 0x1547c74f97813e 0x3e560228f951f33 0x222445d8bd31e11 0x9bc12e4f9b914e) (w 0x3e7e37e83e69f3b 0x3e8609481131b99 0x3e8e44a8a83117d 0x1e427d2c2b71841)) (q (w 0x23e647c8fa7847a 0x200a61ecc3d0245 0xd2c23d4d7d9afa 0x308415f83249f53) (w 0x36dc36f86e102ca 0x17a42018e369f57 0x31442764fad8bda 0x7dc2e34c5189d2)))) (q (q (q (w 0x1ae424041f78b7e 0x92c4df46b98542 0x17bc2a985610bfe 0x3ec650984409f5f) (w 0x3ece42980ab1011 0x3227dac23f0e81 0x2bc165802701f2 0xca43c440f988aa)) (q (w 0x279a22ac3e5076a 0x3eca340c47d0d02 0x11f423d8a6d1942 0x3c0a650c47b1986) (w 0xffc36d4fb791c2 0x193a7dcc517098e 0x67c31f8af903da 0x1b6a7ddc3230642))) (q (q (w 0x2fd477d8b3706e6 0x1b24119840318d6 0xbfc6b886d1130e 0xd40f08bd898d7) (w 0x2f627dec2e305c2 0x3d2000c9710002 0x76c4a440f586de 0x8fc1208c809f7f)) (q (w 0x5a4658ccb11f83 0x3f16321880e9f87 0x3f146e64fc79ec2 0xbb468c8d369f93) (w 0x81c4aa8cfd1f82 0x14ec401495585ae 0xc64260875714be 0x26c14e880f063a))))))))) (q (q (q (q (q (q (q (q (w 0x270c32c8cdb0182 0x1fdc38480fd003e 0x4a4125825f04f6 0x36ac4044cdb8126) (w 0x1d243fe85b313f2 0x202c2b187091e12 0x30ac39286449a33 0x16cc2da85530716)) (q (w 0x1c2478487490ffa 0x38d44aa8ca91016 0x34644008fc91f86 0xbbc0dd80e51002) (w 0x202c6548cdb05da 0x3f247e18e3512aa 0x16c2ec4cdb9f8e 0x32040e8803b040a))) (q (q (w 0x25540948cdb1f82 0x25567e48fc31c6a 0x1eda66dc01f0665 0x2ec2404d199c82) (w 0x1fa27e0c42f0a52 0x23627e1c807025e 0x165c41388830b9a 0x17b42f585690b32)) (q (w 0x1c7c4c683ea8b9b 0x3f261c983e69f8f 0x3c0c334865d0059 0x30a016c71f0e36) (w 0x3a1a142c0c9050a 0x1147cc46699aa6 0x3a1e0e288909aa7 0x246a745c65d1d15)))) (q (q (q (w 0x1445634f99838a 0x3f362ab89149f97 0x16227e7c2bb0f85 0x1e822c4cfc918c2) (w 0x388c4254fd18272 0x3f4e66b80669c47 0x359a7eaccfd00cd 0xe4c384871b1d16)) (q (w 0x8cc2f54d6780aa 0x7ec03c82449d17 0x3f6609e820a9faf 0x365a60fcc1f0afd) (w 0x126427f4d978596 0x3427edc541120e 0x36bc3274fdd94ca 0x2bee15b82b915f6))) (q (q (w 0x36be0e180530d49 0x16c26bbc0a91aed 0x16027efc3b3077a 0x17b27f0c1a50336) (w 0x2d1c1b9837500d6 0x10ec254848c80d7 0xd646668cd086eb 0x15544344b478aba)) (q (w 0x328c42a4ccd90d6 0x2c741c083409947 0x16bc5348de28703 0x3b5c1f586a501fa) (w 0x1a740e74b1d8696 0x3f8e0668f0a99a3 0xaca7f2c43f1839 0xae40354fe79a12))))) (q (q (q (q (w 0x2f1c419875304e6 0x1ae0a58ed91f6e 0x251e2df89470b8d 0x2bf42dc85bd0409) (w 0x164c477850d0212 0x6c03183ef0aa2 0x287c05781950186 0x8161658da080c7)) (q (w 0x19a2dcc1390f5d 0x18a409848ef9bda 0x7c72941318b1a 0xa26144811295fb) (w 0x10f40738bd71259 0x13626d0c3371d7a 0x3fa62178e5381ba 0x259269ec0611a79))) (q (q (w 0x4145e34feb87b6 0xad44f78a2901ca 0xaa27f6c223044e 0x31441fb82eb002e) (w 0x37b403083db12ca 0x25ec46a4fef831e 0x1b5c6f681bb11b2 0xf6c4b28d3d0ac6)) (q (w 0xe2c46d818f00d2 0x63c7f680691fde 0x3fb61ed896500c2 0xe2c5e382b51fdd) (w 0x231c403897b0272 0x6ec3d388cb1186 0x63c11182271bda 0x34f42b186d700c2)))) (q (q (q (w 0x3fb67f683db12ca 0xedc0f788fd0735 0xc243f548fd8ad6 0x16cc2b385550302) (w 0xcc0ad819b11fa 0x190435482131302 0x23f6139871f0e96 0xe6c3d483b900d9)) (q (w 0x1bcc7f081a31e3a 0x15b42198655145e 0xbb412585fb0bfe 0x5740dd85af038e) (w 0x1d8438f873b11fa 0xbdc5e382730e12 0x842036c3291e06 0x20343d681a38092))) (q (q (w 0x1b446488250773 0x1b608286410652 0x1d9a1dcc8810771 0x6ec51782ed0866) (w 0x1cec2aa897b1fc2 0x1d9e38487610e3e 0x19043b381a31011 0x3c0c17b8bc704e6)) (q (w 0x23f638f874b1d62 0x23f647e8e030ff5 0x23f43cd87670f51 0x9cc21186410772) (w 0x3ac478182f7178e 0x1b44db871f0e96 0x3340728423020a 0x1b638f874b0992)))))) (q (q (q (q (q (w 0xcb40c087670771 0x3bc40ef8d890ad6 0x6ec0ed82130b6a 0x3c0c13982f705e2) (w 0x1aa40338291178e 0x1c7c3a58eb10c82 0x139c7b88c2c8ecf 0x4a43a081050a1a)) (q (w 0x31441c583a10ece 0x1974335829100da 0x19c2b186d70e36 0x1b61ed89651fda) (w 0x1b2335c04f1605 0x1b67f680670466 0x4e40d1c2310345 0x231441187ab1016))) (q (q (w 0x19c320806d10fe 0x5e46b2406d9fda 0xc2434e87a9060a 0x194c1b18fb70466) (w 0x1e943cd87930f1e 0x114024804f147a 0x1aa42118123014e 0x1c6c32087710cba)) (q (w 0x3342d5806705ae 0xe9c62880e5020a 0x34c45888b40860b 0x2b8455e8a3d001e) (w 0xe9c594819506c6 0x1f4c118854c8ecf 0x39408283050f22 0x19c03683a718a2)))) (q (q (q (w 0x1b61ed89651fda 0x6400b8c570b8d 0x1d9c51e8c510ac2 0x1741ed8965074e) (w 0x6cc12f82d4860b 0x6c15982b1003e 0x28e42778bf08b8f 0x22dc2aa813d1776)) (q (w 0x232c46188c7100e 0x1d9e38f874b067e 0x7c06382cb1cc5 0x34742308db3015e) (w 0x131c24a8bbb09c6 0x18ba3c9c71b130e 0x7c16580c708da 0x304465c479b815e))) (q (q (w 0x169c211879b1d36 0x17323d2c49501de 0x274c745827303ce 0x19c4a58e2f0466) (w 0x7c00d8175031e 0x1b4c3d28b8f015e 0x3b643a986410d52 0x131c224871f0e96)) (q (w 0x1f2a2e6c71b130e 0x126c2ca88d50f36 0x1734468889f0ea2 0x12543c9838b07da) (w 0x261c20c805d098e 0x24f476c87530e36 0x1b5c1fc841b0ece 0xfb61ed89650ac6))))) (q (q (q (q (w 0x16cc03381bb1ab5 0x22f445d89fb1d16 0x17362b186d717a6 0x2543c9c45b0185) (w 0x3734057801f198a 0x24f41f681291ec2 0x1c7c3a585cd0ece 0x158c36b8ed90ea6)) (q (w 0xf6c4b283f90836 0x2f5c6e68bba87db 0x1d9c2e683ed09de 0x3b6438f87530e96) (w 0x1b5c1fc84190836 0xf6c4b283050ac6 0x1c7c1c58a4c87db 0x39440589f918a2))) (q (q (w 0x1736752813d1d52 0x1d9e45d89fb1471 0x14342a88ec109cd 0x1c7c3a587668f4b) (w 0x394628838b0f4a 0x4a418285630dae 0x1e961ed896513fa 0x33fc5cc801f0a95)) (q (w 0x4a42e687a51b9a 0xc142b186d700ba 0x1b41f683db12ca 0x202c4ae87cc860b) (w 0x2e5c6c1454b9142 0x1faa2e6c0671cb2 0x5c53b47a5861a 0xad4577489f87e2)))) (q (q (q (w 0x1b402e83ed07ea 0x252c312806687db 0x19045e386d3044e 0x1b41f6805d060a) (w 0xc16315806880db 0xfe41f6c2331c51 0x5f426946258b2a 0x22fc357842f1432)) (q (w 0x1d0446d88b30f5e 0x4a4031810482fb 0x12e41228233178e 0x322468482d502fa) (w 0x16f415982b5036a 0x1c0078d310716 0x189450b8b2908e6 0x34f40338423060a))) (q (q (w 0x2b8436b85710ac6 0xf6c4b2819506c6 0x18ac2d2406380da 0x34ca0bec063036a) (w 0x169a2d2c3350706 0x226a2d1c5a301de 0x159c45488c91a0a 0xe0c2d146258ada)) (q (w 0x5f46988aef07ea 0x186c317417d80c6 0x2cb45058a1304be 0xfd41ed89650c86) (w 0x24c22d1cd3115de 0x1724745461b919e 0xcfc6848e1d1137 0x158432284170c36))))))) (q (q (q (q (q (q (w 0x1d4c03383f507f2 0x168c1ed89651db2 0xeb469e8b2d02fa 0x2bbc1fb806d1efe) (w 0x35d2031c0631a62 0x59c0b581891eee 0x34f40be824500c6 0xfdc0368f7f075a)) (q (w 0x27a2031cd3115de 0x34f44f78a1d04be 0x20020bec061031e 0x16e440742459fa2) (w 0x16e61198bc70b47 0x88c0e8816b0491 0x1840c78ded02fa 0x2f1c321874082fb))) (q (q (w 0x5f403388e10b72 0x18e0368063056a 0x5f644f800f14ed 0x16e638d883319f1) (w 0xac415981b51a11 0x23845e3461b8ae2 0x3454407489f856a 0x229446d88b30fa2)) (q (w 0x1ab42be85fe9187 0x3f0401780d71ade 0x25741088273057e 0x10bc11989d31296) (w 0x22cc41387d1101e 0x2354452888311b6 0x1c3c32e82d70522 0x190435486d30e36)))) (q (q (q (w 0x1b438487610c4a 0x24c609a880e91fb 0x19c47e897b8fa2 0x5ac12148fd9fd6) (w 0x54c03f83c71fae 0x119c7a649b78836 0x945fe801b0d1a 0x3f5c121816b034e)) (q (w 0x7c4db80af00fe 0x1c1c121446780ba 0x344a346c8fd015e 0x3c0c17b868d03e2) (w 0x534094806d044e 0x1a3647e806308ce 0x7c02183c30b99 0x7d4178404380ba))) (q (q (w 0x1a3403d804303fe 0x119c094814d01d2 0x18c02e801f00da 0x9cc755404391fa) (w 0x8cc4e9894b1c52 0x1904369829111aa 0x274c0f78e8a80f7 0x10c1fc818d00f6)) (q (w 0x7c76c8753136e 0x18c02e88fd0172 0x3b0c2dc404380ce 0x106c59f8f61171e) (w 0x3214570806d07f2 0x1740ca85c70136 0x285c031804306c6 0x10e031805d0086))))) (q (q (q (q (w 0x230a03dc5a50b51 0x1b438d870f171e 0x33cc19e8fe683eb 0x348c6f6841b0432) (w 0x37cc0c782231bfa 0x3a8c0fa41ff80ba 0x1ec570855f03fe 0x348c036805d1bfa)) (q (w 0x1ee021818f00c6 0x393c68482c30551 0x7d40b88cf683eb 0x88c6f9807b015e) (w 0x10c0c78ded1bfa 0x2c52021c06300ba 0x190c3178d61092a 0x5bc2b888ab100e))) (q (q (w 0x2a643cd407b8aea 0x17456a8f7f127a 0x27fc19b85a683eb 0x86606480c7029a) (w 0x7d410c84bb1271 0x7c64280ef00ba 0x2bc156806900c6 0x1ec02182cb15de)) (q (w 0x2bc16582ad04be 0x1ee02180ef00da 0x3b6470e87531135 0x3dfc1fb83f9075a) (w 0x2bbc2b08d2915aa 0x17403684bf00d2 0xaa6033804300c6 0x19a233c6431ec1)))) (q (q (q (w 0x1ec23385a59d1a 0xaa602182a9056a 0xaa40ca830515c1 0x126c4c242a98086) (w 0x1f244558f611ac2 0x227438d898700f6 0x5c402180ef02de 0x10c321806d0552)) (q (w 0x89c7b08e0e8553 0x63c11181ff00d2 0x174021807b0552 0x3972021c06d00c6) (w 0xcf424d8b6f11ea 0x35846a58c7b1282 0x28cc649842302e6 0x63c11182270086))) (q (q (w 0x34a031cf6100c2 0x1ee5078ecb0c92 0x108c1418ecb1e45 0x20d47b6804083ff) (w 0xc4c07581ff1cd6 0x37f45778159147a 0x28cc6498063035a 0x63c11182270086)) (q (w 0x432031cf6100c2 0x924679807500e2 0x372c0b480610446 0xb14155827f0562) (w 0x28f40758c93031e 0x1840c78a3315de 0x1c60218063058a 0x126c42f868b0f65)))))) (q (q (q (q (q (w 0x3b2c03d80d31d3a 0x88c113842300e2 0x92c158809b1ec2 0xb145778a3d0556) (w 0x63c0218a3300c6 0x18e0c7820500c2 0x1902038cb7310c5 0x41c28f40758346)) (q (w 0x2a6406380c908d6 0x231a03dc2cb015e 0x219c0ec85c11ae6 0x1ec2b7816f0ae6) (w 0x2c033804309de 0xfe400c80111efe 0x1ee031820515aa 0x231c069c2ff1299))) (q (q (w 0x76459685c10496 0x15bc0b7857310ce 0x2bc10c81f4820f 0x640c481950596) (w 0x1cac430410d8016 0x139c03888f916e6 0x238407c8c750c06 0x9ac0868a13084a)) (q (w 0x2b541fc8b2d04fe 0x32409480c700f6 0x10c03381071532 0x18c00c80111efe) (w 0xb2c05782050016 0x1ee4ad886280e3 0x2bca07cc2b50b49 0x14741fc879900ba)))) (q (q (q (w 0x1eec431885f1066 0x10c38d898700e2 0x200c3608aac820f 0xafc4e982fb0c9e) (w 0x22d440e87c51672 0x19ac108410d90ee 0x1ef43d986e10ee2 0x126c5dc87c70f6a)) (q (w 0x3b6432084970932 0x20cc1fc8af28347 0x1ecc5738f1e83eb 0x2ee43e387b50f7a) (w 0x68e76c849b0346 0xc5c0d18d3103e9 0x1c403180670846 0x41c2d2810d13a6))) (q (q (w 0x1c6c32e80710846 0x1904369806300ce 0x23ca07cc06301f2 0x28c2083cb6d11d6) (w 0x39cc10a410d801e 0x3bcc15886a902ea 0x238421f89250c82 0x2f3c24a80b5150a)) (q (w 0x68e103864301f2 0xe841a084110f4d 0xfe40be81a31d9e 0x2f3c25880b5148a) (w 0x1254419864301f2 0x227c32180f9179e 0x190c07c417d840e 0x68c3168bce8347))))) (q (q (q (q (w 0x7fe05a8e768347 0x12540fa421981f2 0x1742ba85710c5e 0x5f410c817d0346) (w 0x1cc1fa417d8c86 0x2d41b08a0b0036 0x63c1118063179e 0x7fa031c64300c2)) (q (w 0x18c033817d116e 0x1d440141a38c86 0x22d443b81a30f46 0x19c321817d103a) (w 0x18e32180f900c6 0x3d8403884b5179d 0x30ea031c64300c6 0xd84550893d1746))) (q (q (w 0x4a475c801f00ba 0x389a038c0af148a 0x118c08b40f98586 0x1e449e80950186) (w 0x45e199803b03f2 0x6c04a83570989 0x5cc0c4802517fa 0x373475c80f9022e)) (q (w 0x1d0402e801f00e2 0x9605780630252 0xe22038c4610f25 0x2a12013c357004e) (w 0x947b040f9816a 0x7c1e3807e804b 0x4a408bc41b00ba 0x3f0c0828cff1b9a)))) (q (q (q (w 0x62602d806682fb 0x31fa0bec17d0fbd 0xc947658067044e 0x3b920d1c3211296) (w 0x63c03380550466 0x1f7c3ee87d50fce 0x190c6e687d300d2 0x63c03341f580c6)) (q (w 0x2eec2f18f1883ff 0x190c6e6421996e6 0xaa62aa87c08507 0x31ac0338ef90d11) (w 0x37343e980630fbe 0x1f543f381f50fb6 0x7d632187e50fba 0x246c48680d90b35))) (q (q (w 0x1e3c02d82210376 0x8f411d823700ce 0x1f9c5b982270466 0xbfc0fa87d90fba) (w 0xb0e3218dcd0fa6 0x13f420683071a1d 0x3bcc419891f1af6 0x12d43d882bb0292)) (q (w 0x1f743ea87e7092a 0x7d43ec86430fca 0x3a5c61f87de8667 0x19a231c3f90806) (w 0x89c119846b996e 0x2c43d882bb178e 0x7d43ec84911b9a 0xa3453544c58c86)))))))) (q (q (q (q (q (q (q (w 0x266230809902d2 0x264063891f0f61 0x5c1ad800d1eb6 0x7d43ec84c50032) (w 0x190c3f283331dbe 0xa341b284c4851b 0x8f4016428d8666 0x3a5c26487d30fbe)) (q (w 0x111c030812d0f1e 0x1f5464389431a46 0x64c3ed87e50fba 0x3a5c6d387de805b) (w 0x25f2199c3f90806 0x18bc55c8595121e 0xfdc262c45f0716 0x1fa46d3805d127a))) (q (q (w 0x190c3f28333084e 0x44643451d8fbe 0x16962208443147a 0x284c230810d0189) (w 0x1fb415d87b10b4a 0x1e3c11e8757178e 0x1f643ef851d025a 0x1f94199828d03ea)) (q (w 0x13403540c58c86 0x1d5c3f6802d00ce 0x1f943ea878f047a 0x1547a1404d8aee) (w 0x1ae0fa87d90fa6 0x16c7ad87570fd9 0x1ac0338193005a 0xccc062804d1b9a)))) (q (q (q (w 0xb0c3ec86430fca 0xb614687e103ea 0x1f4c026c0ab1ce9 0x7d43ec834b084e) (w 0x3ec2062c28d0fc2 0xcce32183f5147a 0xccc00780071f01 0x2f1c3f682bb0f62)) (q (w 0x1e3c74b823d0eae 0x1f6432187e5025a 0x3143ef828d03ea 0x24f2096c02d0fd6) (w 0xfd41fb83f9098a 0x3143ef812d00ba 0x1f943f4802d0fd6 0x3c7a016c4270c86))) (q (q (w 0x1c3c15c847b162e 0x1c6c5e38f030812 0x2ae44be40c58eae 0x100c3ef83f30716) (w 0x4b632187e507f2 0x31c1b183570131 0x2b1403587b10fbe 0x1fb46918067025a)) (q (w 0x1f543f38dcd018a 0x1f6432187e50fba 0x109c0fa82c30fb6 0x5c1a1828d0fc2) (w 0x4c00c8f5b001a 0x3e043d8406b805a 0x340358e97158a 0x1f940168343002e))))) (q (q (q (q (w 0x1f840fa87d90c86 0x35043ef402d851a 0x131c77d87ed07f2 0x3d6c4dd8727018a) (w 0xd0c00c801308f6 0x1f643ee87d50fce 0x190c3f28dcd03ea 0x2e5424a87e1084e)) (q (w 0x24e2035c28d005a 0x100c74b87df00ba 0x26632187e50fd2 0x1c9c4dd8a6d0fa5) (w 0x116c0358099098e 0xa343f0802d092a 0x37340fa87d9084e 0x1f4a016c6430fca))) (q (q (w 0x11460e87e11846 0xa7c0ba8f5a80d7 0x1f8415d80a3064a 0x1f6425d84a70f62) (w 0x2663218dcd03ea 0x26449c8a830fbd 0x1b4c49f86bb00d6 0x1fa424a84c70e5e)) (q (w 0x1f946e681f50fb2 0x1f4a035c02d0c86 0x197460580cd0d8e 0x7d43ec871b1776) (w 0xb432187e51b9a 0x28e58f80998fc2 0x1f4a035c02d00d6 0x1f6460580cd1cfe)))) (q (q (q (w 0xb43218dcd03ea 0xb601680a2818b 0x373401684951505 0x262016c6430fca) (w 0x1ac01687df06c2 0x2f1c6f38f1e805b 0x647ad8ef31e06 0x1f8402e83f5018a)) (q (w 0x3a5c20484630fbe 0x373401683f90806 0x1f943ee87d50fce 0xb60fa87d90c86) (w 0x1ae64f843f1815 0x266113823315ad 0x3343ec8f970f61 0xb451482c5059a))) (q (q (w 0x1f7c080878e8147 0x27c0d68f51195e 0xb415a87d905a2 0x38e40d140c58f62) (w 0xb240318e930fbe 0xb415a86430fca 0x15042ef87de825b 0x68c368898717ea)) (q (w 0x4b406282cf1d26 0x28c01682b50fca 0x3163e986431b9a 0xad43218dcd178d) (w 0x3140338233005a 0x17c1098066818b 0x170c1f981bb008a 0x1f7c1fc8e970bc6)))))) (q (q (q (q (q (w 0x2fd42a087ed0b92 0x270c4c38a5f0c7e 0x1b2436586d1120a 0xad432187e50642) (w 0x37340628ecb005a 0x354c09140c58c86 0x1f7c0d186c90cfa 0xb14164806302e6)) (q (w 0x33401682b50fd2 0x13a407387d30506 0x13bc32187e5193e 0xb3c749412d818a) (w 0x1b243d881a3059a 0xad43b88ed9013e 0x327c27480cd005a 0x31427786430fca))) (q (q (w 0x1f4c09687d90506 0x4b611e8bc6818b 0xad414180c50f1e 0x39fc3ec40c5805a) (w 0x1b63f087df00da 0x37cc4f781a91d25 0x11402a80670146 0x1b45718deb0f1e)) (q (w 0x1fa407484e1163e 0x1f4c1c5802d0c5a 0x118c03640a3818a 0x1f94051840301d2) (w 0x3292036c7d30c86 0x89c0338e93008a 0xc944a581a30246 0xb415a86d3127e)))) (q (q (q (w 0x1f4c0368a290c82 0x3e545ae406d805a 0x18c36487df13b2 0xb241518e930346) (w 0xe2c15a86430fca 0x334514876d018a 0x1f4c016828300da 0x118c03585408147)) (q (w 0x261c359842304d2 0x1f9436486d11356 0x1db412582b50c86 0xa0c03680cd1452) (w 0x28c3ec87d3005a 0x6ec2e58a8c80d7 0x19c67e8c7d0fda 0x1ac192894b044e))) (q (q (w 0xe2c01682b50506 0x3b6c016406b818a 0x190c6e6806b1d96 0x1c6c1fc8f9e805b) (w 0x5a453f406b8aa2 0xd0c0228b0a80db 0x3167388b1e8147 0x24a20d1c0151895)) (q (w 0x33b20facc490326 0x16a2146c58f036a 0xfa20dbc387036e 0x26a461142a39dae) (w 0x1b4c49f86bb064a 0xb601687f08587 0x1702167c0af18e1 0x211451642018402))))) (q (q (q (q (w 0x5740438295109e 0x1b143b8823904de 0xbfc5b98d7b1236 0xb4611e87aa8473) (w 0xd02199c01514dd 0xe1e1af8c431efe 0x3f32231c99509a5 0x194c55d87330c22)) (q (w 0x2122262c3950726 0x33ec411451d84c2 0x15022d2c15d02c2 0x1dac7a045c78e8a) (w 0x243461085f30b9b 0x1d2c2e58c550b66 0x39e4320865f0e3e 0x30842e645df85fe))) (q (q (w 0x1b1408c829c8b9b 0x1b4c15b824d16da 0xa7617f86410d76 0x10343c180dd0a0d) (w 0x1c8c370825514aa 0x190432f8c210b9a 0xa7478c83bb05fe 0x17cc71685e88a0f)) (q (w 0x31542d9890d0bbe 0x197c38f874b141a 0xbfc73c84570c82 0x17ce2e58f190776) (w 0xeec2f983711691 0x25cc3ab85e90572 0x1904369871f141a 0x3c6417f8e7908ae)))) (q (q (q (w 0x6ac21145f38b96 0x17c41f2847b112a 0x11ee38786fd0b5e 0x11ec2ff808d0ca5) (w 0xdb41b9859711aa 0x233444188270dc2 0x115c38487610e36 0x172c78c82ff1cf2)) (q (w 0x2eaa23dc86f0392 0x11ec1978ba70aaa 0x3c6438f874b0bca 0x21bc2e585cd1842) (w 0x8ec413823702ca 0x141c407432f919a 0x29542b1832f121e 0x177c2e685ef04aa))) (q (q (w 0x233444188270be6 0x39e422b86410cbe 0x23642e58f1905fe 0xa74407432f90de) (w 0x48214ec86f065e 0x4e4096432f8d82 0x13dc2148ab6825b 0x141e59c8d9488f7)) (q (w 0x1eb440681390a65 0x3bfc0c98d231126 0xbc4066856103ae 0x273c77b45af83ae) (w 0xc2c7d545df846a 0x32e424f86c91772 0x3bcc76c82bd093a 0x20941198e8d13a6))))))) (q (q (q (q (q (w 0x14d441f88c91102 0x224a24ec7cf0292 0x283431b8b3300c6 0x247c42b883f0e3e) (w 0x52441f823313a6 0x127624e88db0f9e 0x1b8224fc2bb1d19 0x3bcc41984f107fe)) (q (w 0x1c6c4c38bdb16ea 0x8b415f8bc68be3 0x127624e8cc08c5b 0x224a324c233107d) (w 0xee41088055022e 0xc343f7814f101a 0x220441286491e06 0x127441f88cb1192))) (q (q (w 0x44a1dcc9fd0c82 0x19260a680e50eee 0x125403c81090195 0x2f5c779893d0056) (w 0x3af432484ef0a1e 0x1fba324c0e5029a 0x12744658649061a 0x274c17b82b5117a)) (q (w 0x15444980451d1a 0x8cc44086410422 0x232441283b913fa 0x27f44e98e7d107e) (w 0x22426c4649907e 0x2cc750466b8ee2 0x29c42b88a3126e 0x35c3b8809b014a)))) (q (q (q (w 0xee44fe88bd1196 0x9a345c8b1093a 0x13c41a08ef3092a 0x3604370803d0892) (w 0x17a40a6840d0b2a 0xc240f787ef1d16 0x232c464888103be 0x1c7c50689d3093a)) (q (w 0x22f41198ed91772 0x9e1dc89fd107e 0x3c7c7d584531705 0x13d43958d6506de) (w 0x5940cd89851fb2 0x268438d8987004e 0x1b2438489c30e3e 0x9cc45e8ed91772))) (q (q (w 0x19544588e8d13a6 0x1a2c6cf869d009e 0x11402a88930c92 0x8cc44086410422) (w 0x20fc46483b913fa 0xdcc4e44027904a 0x24f471488330892 0x1a2c323802707f2)) (q (w 0x15402788930c92 0x19045dc8211008a 0x220441282331db2 0x22f441f88cb1192) (w 0x19aa013c3b913fa 0xc2638d871d01ae 0xe2c2778c6d07cd 0x138a1dcc4ed09ce))))) (q (q (q (w 0x19f41c587271c42 0xee406681231bd6 0x220441280748773 0x9c3d689fd1192) (w 0xe2c54b4027907e 0x9e013880c893b 0x3c846bd867b01e9 0x3d6282871b14c2)) (q (w 0x250a324c6371e05 0x3c82335c015001e 0xb34147467b8806 0x29c75b428f8126) (w 0x11dc1f444318862 0x26fa345ca830806 0x27f4787468d84f6 0x39e413b8d7a8e47))) (q (q (w 0x1b6c3a2cc21162e 0x2eec419876d86e6 0x299c48781a11102 0x27f446b8ed90ea6) (w 0x21b23bbc8251192 0x7a467e81650602 0x20940d085e10c76 0x17aa0d0c0271192)) (q (w 0x1d4c4fe81e98c92 0x2b7c3b443019db2 0x1b2418081a10c6a 0x20cc2288ed90eea) (w 0x22046c685010eee 0x68646489fd1776 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(2,1805979736741134346),(18,123159195344929),(19,16241770610),(22,1277980),(33,117661637238967),(38,391858252256043039),(49,16711803063),(51,1425454),(52,1121499123901980838),(53,68010194893580809024389134),(54,12148154512),(56,7859263322892843270280),(58,30225580672271335360290833),(61,1008908577555210272),(65,708186330525489717430808944659),(72,10183021592041931055122),(76,11409670193),(81,60149335686491133622616095),(86,14462634693044667080722),(89,9187568546275447464089),(94,130872972157180921396854798),(98,1117026313419022546),(104,1094496220117393614),(105,58827831918639),(111,163425615864568328805763137546),(113,282277532887434866873424109578),(119,136901748514985),(120,133055538471123),(122,2028481140682278259793357674094618),(124,118211594543287),(126,420),(127,467996951341241270804879163528),(128,355815158968401937),(130,10470162465),(131,3357573164581626568726),(134,13960339607),(139,8412728721337906045073),(144,1288047087694594070),(145,1288047087694594062),(146,1288047087694561294),(147,1288046537603203086),(149,10551785325185745502233),(150,3758350353),(152,127008761389254),(153,123155504037921),(160,11806974655902626807840),(163,1117005963795857440),(177,1657522581810946093),(178,14905419600110310195234),(188,2089335797133173826439968242941962),(190,85767141728284),(191,1324114368627277863),(192,411078048925822023393198867443441444667426),(193,100616656707630),(196,9731956782),(198,16644833313),(206,472934040799199271),(208,73146505854067099222802504),(209,15503999127),(213,1117019716349255887),(219,16644907145),(229,10994520702001000833034),(230,10994736874783114616842),(231,10994736881380184383498),(238,1053944579802603566),(244,1657375795532136480),(245,123157516566561),(249,1094477526070411414),(250,136354945843375),(251,1058470170803470504),(254,129206173704365),(255,12282290222),(256,129207784415402),(257,1941645),(258,136901479940249),(260,6369444173129812637842476311650351),(261,409860004838113311),(264,8782530966338077492384473463119886),(268,53332488445984),(284,55010072661427373574668305),(290,119856431841313),(291,1585320401054195729),(300,11289668611578937106450),(301,4317051569788667977746),(302,34456821090472030252523530),(314,1013428126947156118),(320,1094498419207757977),(321,16711385121),(322,7969808679346279465096),(324,66497598520821549844570252),(325,136355885252797),(326,1117019716349010086),(327,75264635128894884081279129),(334,136355146842167),(337,43985767284750),(338,1121499123834839191),(339,103367400792108542871592982),(340,63229100089386),(353,15975272211790069760031),(359,1089973376687399065),(360,128652524994609),(386,1121524412870746278),(388,409868250168680467),(399,4026990640),(407,963203791195364248659031220246),(408,7707597932361278720592461202784322),(409,1026938926433362062),(412,14430052505),(422,1468220762757857351),(423,1468229558850879559),(424,252565762575990229080561827850),(425,50583642456090),(442,1094492921246458006),(443,127243279833567804797796360),(446,71946493676244855658828510660783128590),(447,127007083249801),(448,8670996655769617293516),(450,1094502817254269129),(451,69823399137573463825432678),(461,12175256455500821782538),(462,12175328513094859710474),(463,12175328519691929477130),(476,542281209391555010140188172302),(479,53332219985949),(481,1058459725644046478),(483,8412728721339046895761),(484,1090001416650145997),(487,1058470171273437386),(491,1819518574713471015),(498,1504246261309063238),(499,1504246261309063182),(500,1504246261309030414),(501,1504245711217672206),(502,6979977263),(512,15052993570294656000066),(517,117269494288329120636485649),(522,113813011087535),(526,1026944424327389329),(528,123159329751184),(529,1753174),(536,7018560560291902968517781446934547),(538,12470404365078758055954),(539,12470512453668838203410),(554,55497419007054343473973257905663180870),(556,517946946456313882),(561,1589821252104241226),(562,133605831155925),(563,16711352353),(564,1053962164874338334),(565,11812397102),(567,73752592536779443454320793),(569,1058460275534569670),(570,29319845736439718850330655),(573,481935193746874447),(574,1540279456911474710),(575,1540279456911376406),(576,1540278906820018198),(577,96218677297201),(583,972895727079022663),(590,1558357078010716186),(591,30239724142617),(597,8412728729038447386839),(603,1121521666642092236),(604,1026944424662892697),(606,347),(607,133603213639863),(609,571983612963129055019895357466),(610,156546838469044241108743050036491812356114),(611,1585320401054597152),(617,1558296054712647754),(618,1558296054712647706),(619,1558296054712582170),(620,1558295504352788506),(626,66499000730108219589451930),(629,990912328102002771),(637,126039482614135679782985754),(639,123314123386407213708361757),(641,255041945181199821217651351566),(643,435578046347533668746836626380672779640857),(650,8301958157414907936913),(651,1585320401323098144),(652,73450656103665879947215002),(653,1585320401054203921),(654,8966135553199758041269),(656,63778184716348),(657,12618009843415447429145),(658,4549806655356813774617112663118893514687528970),(659,29319845686869884500394006),(660,12618090910408166268998),(661,481935741690437664),(662,4243233072146943696927),(663,3813882065134531181969828853543102339344777250),(664,8296213655892576140887563882840074),(665,355801964828901393),(671,1585320401323098192),(672,1585320401323032608),(673,2213825479221526577166),(674,17594266599438),(675,14508844000472858901004302),(676,2066251526631850164238),(677,10552591570132613808154),(678,3221487645),(683,194620672491619),(684,194621209362531),(685,194621209395299),(687,15705358563),(688,16242229475),(689,16242262243),(700,1914089222441812010),(701,129207784276011),(708,827017391843874890923464966158),(709,133056142303399),(717,247607957310063223078939590666),(721,16644177953),(722,1630431714076123171),(723,128108541313192),(724,136355079848104),(726,1585320401255530513),(727,73148683078820190615887986),(732,599230686903766707126462054422),(739,3837359667078345654304),(742,34458370806129254562406434),(743,2211047596191724694479830755115018),(747,1058458625931321514),(748,1067481765285863566),(749,15906717868),(750,15906472108),(751,29319845538254395399086094),(760,1010189298781438891347935494169),(761,264949393987797704905515728930),(766,63779392602162),(768,127558852731055),(778,1675403390463148084),(781,8597025012095827361942),(782,1117026313418735794),(783,10551893412126692425745),(785,1053956124741853350),(786,1666464917665529957),(787,601708682971479263127449272524),(790,25841274978329),(796,194067560792096),(800,432),(803,1751936541212688394),(805,1769950939722170378),(806,1787965338231652362),(807,14315123789751604543522),(808,2312442300355490579888528234397719),(809,1823994135250616330),(810,1842008533760098314),(811,15089887040847405711394),(812,3449143),(813,468418345470132256),(814,3514655),(815,3547451),(816,1040450275608232111),(819,193138595101796551330933891082),(820,981886983817388059),(821,129205167054999),(823,166029410197518),(824,3449113),(825,123157785034785),(827,188030850195478),(829,53331615809565),(830,3383583),(832,4422025854442032297668523654897686),(834,74955503988154381854113816),(835,1121523315976560841),(836,101167352119471),(837,100948884998028436179181582),(838,8523229028602338467990),(839,14499591248083033849922),(840,86441553801713007995387935),(841,8670811983992618975386),(842,10884029392041627942946),(844,3186987),(847,3350827),(848,2213825487468602114080),(850,463901001343385614),(851,30790016974870),(852,3547439),(853,3186995),(854,163425616602537183590800834570),(855,136354072371293),(856,101716705263788),(857,11437373169657520209951),(858,16624574905800796888285198),(860,26297162157928486757777430),(861,3547447),(863,3383611),(864,14351864159359312584731),(866,32989308665882),(867,10551929453568162258970),(873,3547457),(874,133605495578802),(875,127008761307319),(876,3187015),(877,15052993577442286829634),(878,3219787),(879,14942313105852063088706),(880,15052993570294320398402),(881,3318087),(883,396364600662482975),(885,114363102478407),(886,3187019),(887,27506272499040244306853919),(890,9150625517433353994438),(891,1661872248266997774),(893,1585320400987529296),(894,3514703),(896,3187027),(897,103915862761628),(899,100617193595030),(900,416),(901,1058466873409683661),(902,1657383493724545103),(903,3514711),(904,1364638521352568854),(907,1058448728715903022),(908,8707921672962785788108),(909,428),(910,3514715),(911,424),(912,2028478672963555933725056765018140),(913,1089933788496748624),(914,1013423729169260689),(917,436899197002973215),(918,1040451374918820039),(920,3948067152569081397327),(923,1026942225236975816),(924,827043686533867342118183862342),(925,3481959),(928,15033565217),(930,123616613109214510414315552),(931,1012735900393213761054998544402),(932,3416427),(933,3481963),(934,32438948806682),(935,3800277003004343951382),(936,202317321011280),(939,7181303856),(940,1441184320109928477),(943,127005405601937),(944,3416435),(945,3449203),(946,133055538454671),(947,109416420787301503696896074),(948,35365286459720864111280180),(950,145658301188087488226753724366283270799392),(951,1053945129088696474),(952,17594266632214),(953,486432744248049696),(955,1089999760335315024),(956,13356496664934795034666),(957,1121523314097250473),(958,114363102470286),(959,1504253408134668358),(960,8670983144970466771151),(962,12322888965331752706122),(963,1441182120482701337),(964,454634856505781752285016908601761049657410),(965,123709756661965),(970,1121529913046376658),(975,1121523315976298665),(978,126454307012669),(987,12618090910408166268950),(992,7181451306),(1003,9187568539678377894089),(1009,3984933617466851196945),(1018,101167352037427),(1032,846849518089030855946956030024),(1036,53330340937759),(1045,12323339328593695793231),(1047,136355079987377),(1048,13208337187768711716937),(1049,53332220182560),(1051,74962366992199753001402566),(1052,8375664079363223412878),(1053,118761685901462),(1054,2150183023526277184971203076702218),(1056,1121529913046393045),(1060,1094498968896454834),(1071,7896044216647773003834),(1099,827013467521006130438660022286),(1100,4543690600296139727320391474208790),(1134,1094495120471548102),(1135,202317119488047),(1137,1504255607157899334),(1138,125359158403281),(1139,113813011112078),(1140,3383655),(1142,981897974974726225),(1143,113810863341614),(1144,1040450275608510671),(1145,10551947470165694996502),(1147,932357836364963985),(1149,157783677075488),(1151,8264979067335235330075),(1152,1094503917638443206),(1153,1026940026482163865),(1155,1585320401054597151),(1156,8486484160886587252763),(1157,1589788262728417302),(1158,3959832618),(1159,7181500496),(1160,126039482249344109966221343),(1161,517972787932479526),(1162,63779392733266),(1163,65289927295978364233457804),(1164,29319698112917294823981078),(1165,32989308600346),(1166,1117026313418776754),(1167,53330005327897),(1168,7785513052),(1169,1035907085978312785),(1170,79171347423262),(1171,986406529787338927),(1173,8965919311140156309530),(1174,1058466873409683663),(1175,129361814882669232803545114),(1176,16643268633),(1177,1094495670428688586),(1178,114363102445719),(1179,8523422700980246069390),(1180,8412692695292820635790),(1181,8412701700842472407194),(1182,1026937277300465809),(1183,3547423),(1184,124806650757288),(1185,1058448728514674830),(1186,11142297321521979711530),(1187,71032730740451889146880014),(1188,1094478076094898346),(1189,175925618925600),(1190,481918149437308975),(1191,14508844018487257410486286),(1192,1094503917571096746),(1193,1117026313418997970),(1194,842269347316768798),(1195,55617339480852335115362330),(1196,108205613165563492789141574),(1197,3959808032),(1198,1288077324264357913),(1199,127008090284185),(1200,10551947470165694996494),(1201,8965554519018435764238),(1202,133603213631566),(1203,8412701699742960402574),(1204,91277847339953085911261215),(1205,927841585306673206),(1206,127558852591791),(1207,1013423728900579470),(1208,282280554095039643588122443794),(1209,175925820325936),(1210,12282306713),(1211,1094498968359354550),(1212,534846318737317434148089176200),(1213,16644243489),(1215,1044962122311065775),(1216,26391433527334),(1217,4280081524847911862304),(1218,1585320401255989280),(1219,3514721),(1220,2892097),(1221,70730204169238078947467406),(1222,3481935),(1223,463901001410535438),(1224,127008761372847),(1225,3383643),(1227,3416379),(1228,3579078225698459222047),(1229,127007486197935),(1230,8412728729038447321295),(1231,8523382168583667310797),(1232,3481903),(1233,2213825487468333629454),(1234,1396217593001721878),(1235,1026944424327389391),(1237,3383607),(1238,238048294338592),(1239,4243016880121228558358),(1240,1094498968963571890),(1241,247617025360645595355291336728),(1242,1630361895557619791),(1244,3449175),(1246,436899196801646618),(1247,1040432131183337622),(1248,1544788004408262687),(1249,3416445),(1250,1121496924475826326),(1251,963869287847886934),(1252,14315123807345938333762),(1253,16309330098),(1254,355801964828868625),(1256,436899197472727065),(1257,4026916896),(1258,1094504467595583658),(1259,1058469622188753101),(1260,3383631),(1261,3579064710502268796942),(1262,3416411),(1263,4219253764885110406635521900691482),(1264,968388282987126926),(1265,1044962120432017583),(1266,7785504860),(1267,86446239720617418101612566),(1269,128653330300989),(1270,117659959230487),(1271,68915671633582329186009230),(1272,199018785882154),(1273,708167595791243854139286085654),(1274,8966135553749580988598),(1275,1053905541636317214),(1277,8634112177563386011744),(1278,16241279009),(1279,116560246309013),(1280,8966144560948835467414),(1281,66196252509633430609363084),(1282,13356496605560697380894),(1283,9187573050422951600297),(1284,1121514516997619865),(1286,3481969),(1287,123159933321309),(1288,15906513068),(1290,3383659),(1291,127007553347726),(1293,120410080493651),(1294,1053962173465280654),(1295,136351858475181),(1296,1053962723422486682),(1297,8486484158686758821927),(1298,65289669010057027776749704),(1299,113812742193233),(1300,102816753819802),(1301,247616118444883924500303011850),(1302,1193225992035504769351963476334033625973735442),(1303,264949393987766175309473579026),(1305,1053944579131490446),(1306,136349642858551),(1307,1117021362932006955),(1308,199018786078794),(1309,13208332681418425950255),(1310,1058466322848465038),(1311,1040432681274695830),(1312,8265118744350733107257),(1313,96218408665131),(1315,1058470170803519662),(1316,13651108582383788974135),(1317,287),(1318,233653402353738),(1319,1040450824424702118),(1320,103915594293390),(1321,96218677321870),(1322,11585073225236054728730),(1323,134706416500947),(1324,1585320401054203933),(1325,1117019716348993711),(1326,1058466323049865370),(1327,208914390679612),(1328,53332219789341),(1329,1013423728900710542),(1330,1094495120404332698),(1331,202317320814640),(1332,3449191),(1334,12617969311018801094687),(1335,1026938926433222798),(1336,968389380955103382),(1337,14430126247),(1338,1026942225639629000),(1340,118761685573782),(1341,118211594494102),(1342,120410617782426),(1344,1013428127954157718),(1345,53332220174368),(1346,118211594543254),(1347,1040455773166624934),(1348,127558852665510),(1349,1026944424931451080),(1351,1914056233065988110),(1352,355810211233259542),(1353,1094477526070509718),(1354,1094477526070542490),(1355,1558298803491651610),(1356,1121521666105114777),(1357,8486186851289478258712),(1358,409860003831472150),(1359,3023201),(1361,133605831188693),(1362,1094498968963555482),(1363,1058466322915647686),(1364,6715263390866586460175),(1365,6715398548333900587023),(1367,1094498968359362743),(1368,1292583126337929242),(1369,10551893420373096783894),(1370,32039412254177977467813898),(1371,481935743771099215),(1372,53332421525578),(1374,127007620407462),(1375,1292566082363932698),(1376,8929215044004330766538),(1377,7505387856700126030729720984199195),(1379,247615514129579597174357114890),(1380,6899906540717217112215),(1381,100617059385495),(1382,68916704768358342830153928),(1383,936845490254913676),(1384,1040449725517127830),(1385,29319698112943136233275424),(1387,96768432914478),(1388,53332421574688),(1389,133605831123122),(1390,1099011914909311159),(1392,127558852665527),(1394,1657384043413250121),(1395,15089733922307694649371),(1396,23879015370781403396653070),(1397,48384350666774),(1398,481935193277063182),(1400,102815746965565),(1402,1657384043480358991),(1403,30239925518358),(1404,1711543786435682336),(1405,7870322672225898957079418149060642),(1406,7969745628951496261777),(1407,1540347076876484630),(1408,14942272563556993196059),(1410,96768164479022),(1411,113259361976353),(1412,96766553079847),(1414,31243321878943707634555287773012210295862385197087),(1415,8929264587446643253417),(1417,15571149026),(1419,1842027227269890082),(1420,436896997979717657),(1421,16617114724944771795730637837180223498),(1422,32342566095827116572925966),(1423,14497276114),(1424,113813011087511),(1425,1026944424931295389),(1426,1121523315976364201),(1427,10551893412126692392977),(1428,13960339658),(1429,53332488683599),(1431,8302025743848535433361),(1432,118211594543306),(1433,1657384043010449455),(1434,1121529911972421813),(1435,468418345671458848),(1437,1058466323385434319),(1438,1121529913046130869),(1439,136355079921832),(1441,16617195862012035748447704936427544591),(1442,1526756559844163594),(1443,1094503917571203273),(1445,1058459725644292241),(1446,12175256455500821782571),(1447,102816485294234),(1448,8929278094399113904282),(1449,8043600154838469697559),(1450,129207784677578),(1451,1094503917571113162),(1452,129207784538314),(1453,100953275899579284265820174),(1454,1504255607157899278),(1455,2028466291749552967052931537059858),(1456,31737512876698645807292456),(1457,71032804604059206840443037),(1458,1288055334031769617),(1459,1058449279075868826),(1460,32946327961798488759795746),(1461,252563344724350999822212415498),(1462,175925820325920),(1463,1058470171944542412),(1464,1292586425543950368),(1465,3959816224),(1466,123314123386405014953541657),(1467,544757697290793403921059741836),(1468,118211594076303),(1469,1396214294534086694),(1470,8966176092744169758924),(1471,1666456664415027250),(1472,1441205211099496473),(1474,1121529912576630937),(1475,8929206035155875692742),(1476,1121523315976626377),(1477,14905419605058649391138),(1478,74962366992199753001500882),(1479,1117015867252736089),(1480,100953275899617767240359950),(1481,16617317561419301641935026824696520729),(1482,119861331804371),(1483,128654740144299),(1485,1612398074918617126),(1486,792729753094307879),(1487,118761685909711),(1488,1040432681274703918),(1489,7564079388915934544008),(1490,118207567044679),(1491,1630361895557636173),(1492,133605361385687),(1493,31738066224962816010682402),(1494,262473514573395310948597170186),(1495,1053944579131293735),(1496,1441278886632980512),(1497,127008090284215),(1498,32039412254177977467813903),(1499,127008761258150),(1500,1855536377958367264),(1501,53332488618016),(1502,127008090284182),(1503,133053592027315),(1504,1089973926376063130),(1505,34760565381070958293868591),(1506,11437787517865735675935),(1507,3758489632),(1508,8929282601297611768013),(1509,4243215057748501389391),(1510,8412701696994047139994),(1511,118761685901495),(1512,118761684885527),(1513,128657893728352),(1514,1094477526137757862),(1515,1026942225773822109),(1516,262473513392659557448776220682),(1517,12986944727088460570656),(1518,118761685901393),(1519,1121530463204868153),(1520,767576023550124882096065527823),(1521,1089973376687325334),(1522,12618090908207934595091),(1523,1121521666105204940),(1524,8929070911221921120426),(1525,8670987640872774353070),(1526,109413152407694),(1527,175925820260384),(1529,1711418441371975729),(1530,1585320401323024416),(1531,247605539200129040543652315146),(1532,208922041884779),(1533,8670987648019868508330),(1535,75263602025646816876478609),(1536,129758144053347),(1537,1062978719843696715),(1538,8670987648019868377263),(1539,133606435258599),(1540,113259898847265),(1542,130306826453197),(1543,118211594469399),(1545,1094478076094898330),(1546,1121523865060548665),(1547,68916852234211894783967389),(1548,29319698108436786014584863),(1549,1040445877025063113),(1550,14430126223),(1551,59485062437019639940397353020015870024),(1552,1842027226665984034),(1553,10551929453568162258958),(1554,282280554205729115229634494482),(1555,114363101986891),(1556,136349911097375),(1557,1121529913046163637),(1558,66498447071048940483936400),(1559,10551947455322220896270),(1560,69823878784447326914224270),(1561,9187446931491174793366),(1562,129204025663563),(1563,11031603344631304355874),(1564,175934545469472),(1566,29319698112917294823981070),(1567,118211460325521),(1568,11437499272096421175334),(1569,125908511481958),(1570,1058470169796755610),(1571,118761685827751),(1572,15503999119),(1574,1121523865061097589),(1575,113808983597131),(1576,1089991520709853338),(1577,8486511180284925698087),(1580,916146359274931756155043266610),(1581,129207784546474),(1582,79170139185167),(1583,113259361722383),(1584,12322888959833724805134),(1585,74962366987671961165291689),(1586,118209782366383),(1587,123155772080189),(1588,29319698108421941600968726),(1591,7896134288640320413774),(1592,1089973376687399062),(1593,8634085116382599127127),(1595,31738066224965565326655522),(1596,19949416053143706691321866),(1597,837768498281513018),(1598,11812593834),(1600,98967590600734),(1601,100617260753049),(1602,1040445325658235025),(1603,1094503917571063974),(1605,101716571013289),(1606,127004733890631),(1607,121510666354899),(1608,7969898751338826875028),(1609,837765749569536142),(1610,842269349196808334),(1611,833266548525547670),(1612,12322906976431257542726),(1613,28723388447),(1614,8929070911222122463386),(1616,103371644007166285533864018),(1617,8634112154473641828406),(1619,17044175241230),(1620,15704367134),(1621,127007485984943),(1622,127008761053359),(1623,96768768680081),(1624,842272098110021662),(1625,792729753094504593),(1626,96218677321873),(1627,11812593815),(1629,127558852329623),(1630,12064621012759039246370),(1631,8412728726838752960665),(1632,16241279072),(1633,1035941169831927838),(1634,990912328639144093),(1635,136355079987368),(1636,1630361895557357615),(1637,119853277749278),(1638,8634112156672665083962),(1639,29319808793396580555415574),(1640,14905446625006609326090),(1641,7969961814928823419033),(1642,129208119345182),(1643,128104850071694),(1644,1053962173465305230),(1645,53199119357155449502834830),(1646,927841582420713487),(1647,75263159357832243644145800),(1648,120410617364573),(1649,13208386729564038815782),(1650,108202698242195238399959087),(1651,96768767614991),(1652,7181402172),(1653,3948040131520535953440),(1654,1117019716348870822),(1655,8707921672960638042284),(1656,123159127916625),(1658,129207784276138),(1659,136351522848936),(1661,13355924648408021327914),(1662,129205167063215),(1663,10470228001),(1664,1445703864736694294),(1665,369),(1667,8412728729038313152669),(1668,8412557571359201657000),(1669,123313975794438577060413468),(1670,247606446115881703097323814922),(1671,2028481146123219314910669719347234),(1672,7859263338288086687922),(1675,7453326878976280207414),(1676,517963990832963606),(1677,1099011914909573335),(1678,990912328102273181),(1679,208914390679581),(1680,68915671624569631903293594),(1681,1058448728514674833),(1682,35365286531782855188946978),(1683,11878760480),(1684,8412557571909225906343),(1685,224307486441571),(1686,127558852731046),(1687,12683968544),(1688,12349530255),(1690,175925014822941),(1691,129207784317098),(1692,1040432681274720431),(1693,66194370657973198062354454),(1695,1040445877024915639),(1696,129207314809039),(1697,127001244287006),(1698,11437499272096421175318),(1699,8375664084311025746090),(1700,247724369865023502),(1702,1053941280395296874),(1703,927840490828922958),(1704,8486430115490425069607),(1706,8486484121854260568154),(1707,8265123242997524987979),(1708,963870386016215063),(1710,963872585039691799),(1711,69518842685763405895426071),(1712,1008905284121591904),(1713,1035926881885814886),(1714,747805852612901954708832616486),(1715,32342123373969347006685210),(1716,1117019163639275559),(1717,100949106358957323512569887),(1718,11437373169657520111647),(1719,411077715929231053555777641852316439298066),(1720,175925887361056),(1723,11437373171306787553299),(1724,777516413555760094553181634604),(1725,4026990624),(1726,1008919572671488015),(1727,23878056036510077672480790),(1728,62870562861605474578579596),(1730,65889777844154731103141898),(1731,96768768680078),(1733,1117026313418793143),(1734,14942313113000029519938),(1735,101167352111254),(1736,6288294709540321106910483858055195),(1737,202317321011248),(1739,136904701304985),(1740,117570471175457090184601610),(1741,108211921663782136115421222),(1742,129207784399023),(1743,122406174417886809864421391),(1744,601709891897298876106819453070),(1745,1630397080600928330),(1746,1117019716348993702),(1747,127007553347729),(1748,109414243783225349371682914),(1749,127008761307311),(1750,1414224295198384181),(1751,3800385095994014294027),(1752,1040455772025577647),(1753,7895909108658951815200),(1754,9150679559526484951190),(1755,247614909629780805311978291224),(1756,52174511276858908223245567086349860904),(1757,9150625516330956480680),(1758,6369414462570566893675908771987500),(1759,1040432681274704047),(1760,111829881547431942942285874),(1761,828762948696719399),(1762,517964540790104090),(1763,936862535235256395),(1764,12765664862997775466522),(1766,15033663521),(1767,86441553765684210439553055),(1768,101167352037399),(1769,8043600124601765904416),(1770,13577857603715317104687),(1771,222849156487367541195838472202),(1772,113811266068646),(1773,113811198885937),(1774,1117021358166696035),(1775,63145347798261896322271409214503411743),(1776,113260167282749),(1777,108202661326189092844003375),(1778,117269494108169190139822114),(1780,14955417426364607916704153666395979791),(1782,113811198918822),(1783,8265123183072328810526),(1784,1121521663957368985),(1786,136351656902713),(1787,1414224295265525786),(1788,936862535234707471),(1789,93469629595694),(1790,824254950418817166),(1791,127008761258153),(1792,12618469225971206258775),(1794,12765664863547799822362),(1795,123159932805150),(1796,85214298890262),(1797,3984933619667954950176),(1798,981863890114289680),(1799,12415533088),(1800,371),(1801,91276150149420264703877134),(1802,8043744286519219970071),(1803,10551893420373029634070),(1804,1468229559589126215),(1805,8929278100439849910302),(1807,247617327739620402908436430882),(1809,8043618185727237677083),(1810,1445673074652561430),(1812,6979977264),(1813,65288783476248604570755222),(1815,166029410254886),(1816,517967289569173578),(1817,13208332681419566997542),(1818,851283145185796126),(1819,128656685768782),(1821,75263491412736369298186390),(1822,1121498023584800798),(1823,111829881506892948957519927),(1824,343),(1825,1053962166686457949),(1826,66497783078335928956305556),(1827,936862535504150543),(1828,127008761233577),(1829,284756435391235138336973930506),(1830,202317387923473),(1831,1026919682966642856),(1832,108203104088588605979025455),(1833,12765556771658043711519),(1834,927843781712404495),(1835,8671001163215454716076),(1837,1117012566837813275),(1838,981883686357368922),(1839,127558852329543),(1840,6862837345655286128655),(1842,927827291655610446),(1843,517946396499173398),(1844,14020579451587936239676),(1846,8670987648569691291822),(1847,133603213631631),(1850,47834259308566),(1852,7785504828),(1853,136354945687727),(1855,391843406298734618),(1856,202317388120111),(1857,1040450275608486038),(1858,8523422707028097401039),(1859,8634004010904221769771),(1860,202317320953873),(1861,202317387923503),(1862,3758481440),(1863,981897974974750798),(1864,1040455771018895529),(1866,8929282601847367581901),(1868,891791900586811473),(1869,8634085150470546735193),(1871,11807006180546168946720),(1872,2031713),(1873,8966135553199758074039),(1875,123159127375905),(1878,522480784801194034),(1879,203417369329699),(1881,1094475326912929942),(1882,120410617757789),(1884,15369764897),(1885,113256207884318),(1886,8670996655768945770638),(1887,65289816399338940839149704),(1889,8966158060200966676649),(1890,123709622509772),(1891,1053956124741918895),(1892,103371201177185291808202822),(1893,12483526717),(1894,8670987648569557074094),(1895,1089990971021189270),(1896,65289853522512868277403784),(1897,166029410222094),(1898,68917073739273562312286415),(1899,335),(1900,413),(1902,126039150752886889338339354),(1903,14497276047),(1904,11806974655894640771104),(1905,936862535235526801),(1907,119853277724705),(1908,128657893703713),(1909,12148154542),(1910,175925887434799),(1911,1873550777474736160),(1912,58830449360938),(1913,53332488683552),(1914,359),(1915,1585320401322639377),(1917,1585320401054588960),(1918,123159932780577),(1919,127007485976746),(1920,11807033199947459985440),(1921,4026925088),(1922,1630427866859266127),(1923,114905475383328),(1924,486447589735653418),(1925,17594266632206),(1926,8670960626971792859293),(1927,53332421509152),(1928,1026924631440031901),(1929,104576031409769848825667615),(1930,856727655831627959765636988954),(1931,7018293144695921571928420030791706),(1932,7248511035),(1933,10552357294983006568462),(1934,12175256457150223441930),(1935,123314123386405015691821122),(1936,53331682918429),(1937,4026794001),(1938,463919145969901590),(1939,8412710712440176369806),(1940,32988570312721),(1941,788223404418727968),(1942,2213861508018545573910),(1943,3221479453),(1944,68917073743773313178796185),(1945,1504313882482171974),(1946,14351904695604249509903),(1947,517946396431958042),(1948,1116971875579453455),(1949,199027308986435),(1950,1558361475654434842),(1951,846853145309220564801958363154),(1953,391843406298734606),(1954,409860003831472142),(1955,2028436574840827119644608366379039),(1956,136123914096138964260731154650880610000906),(1957,67707889516604967598424096),(1959,1058466322848489614),(1960,113811266068649),(1961,1058448728514699406),(1962,1932097572630560800),(1963,12322780866295170981919),(1964,14508844000472858901004305),(1965,11141234737),(1966,58830382293040),(1967,7505090787060779112545627602010162),(1968,15033630753),(1969,1035883994690215951),(1970,13577857593819712462878),(1971,125909114257455),(1972,202317320814639),(1973,1008926168667389982),(1975,1062978719843836079),(1977,97318390079534),(1978,31738066265497961972989986),(1980,8523413677836462317741),(1981,136901412257846),(1982,202317387866183),(1983,113813212414094),(1985,133604018970807),(1986,1026938926769234065),(1987,83015275634702),(1988,32989040082969),(1989,126458870415393),(1990,1558361475721682970),(1991,842268247806033966),(1992,981897980947316763),(1993,129204428857517),(1995,247715573772009497),(1996,481918149437284378),(1997,8634085152673193787434),(1998,34456821090474779031592970),(2000,8265132240304329556001),(2001,1117015866715340832),(2002,15089887043596923052066),(2003,9664077854),(2004,12618036865563303231567),(2005,3568255359501074026361102250323000474680442912),(2006,13577857593819712462896),(2007,111834013960417611940257874),(2009,1035927976699158551),(2010,1008903635055517729),(2012,1010265461218782103974638534688),(2013,960756330244685100811729256480),(2014,52174349017582079009859655311515041832),(2015,73450877464594764998754476),(2018,1843230),(2019,43435675926542),(2020,12322906976431257542670),(2021,16617195862012035674647215643683971087),(2023,981868287690743863),(2024,981863889644036127),(2025,128104447197230),(2026,129205167063086),(2029,67797767440828522424378892325744795677),(2030,8966113033551817031834),(2031,1630361895557537869),(2032,1612345298024603689),(2033,85214298890254),(2034,133605361377423),(2036,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9bc6bc8cfd10d9 0x265c4fe82071af6 0x308401385ab0e12 0x17b431b81ed0603) (w 0x1b6c34e81a10bce 0x232444088251b1a 0x27f45dd8ed90ea6 0x32ac46941a18eee)) (q (w 0x156c39c857f1126 0x192601387350de6 0x7b4324869f0601 0xdcc2f385ed0c6e) (w 0x209428081a106d6 0x1d4c07e8a691192 0x20cc38f898d1db2 0x1ddc2d589fd1776))) (q (q (w 0x50474f41a18e46 0x7a20a0c9fd004e 0x27f45dd81a1044e 0x36720d0ced90ea6) (w 0xcc42e588d70b5e 0x9c46488811772 0x21b478182f70eea 0x27f476c86c917de)) (q (w 0x7a60d0853706de 0x2d9c1788da311ad 0x18dc68e80e50716 0x2b6477988b109de) (w 0x2fbc3f7886d03d2 0x3b643648027061a 0x3c0c17b871f0e96 0x3b8c3d641e993fa)))) (q (q (q (w 0x9c20184111126 0x173443641ed87f2 0x5046ce8857056e 0x16d446988d70322) (w 0x5d42c581bb0b06 0xfcc11182210716 0x224c3d6834300be 0x10442f185e503da)) (q (w 0x20940f482270806 0x3f453480271192 0x1c7c3a58ed90d92 0x1052013c1a107f2) (w 0x16420a0c3a706c2 0x11ca0d0c1b1034e 0x3b5c64c41a78826 0x9e0138cc08363))) (q (q (w 0x1a9a0f4c1f91a8d 0x7b63b88d7b05b6 0xbb216dc7051e7d 0x64410f8d3903d2) (w 0x13a45fc82f083d3 0x28e42d9838b0376 0x87c03343018b96 0x105651980668827)) (q (w 0x2dca239c24b1a71 0x2c7a2c5c23d0272 0x15544da45af888a 0x19267828a5a8bcb) (w 0x1f42391cc6500cd 0x2d6c59347778c86 0x321c01347838096 0x246c18d89808f1f))))) (q (q (q (q (w 0x13c427989c88637 0x143c5f3862689e7 0x26c401346278a22 0x1e6e48880268f27) (w 0x1e9e3cb804b108d 0x1eb63d7804b1129 0x1dc42a280cf1cc1 0x1f5604f87768f9f)) (q (w 0x9a3eec3431b8d 0x109c388460d8c1a 0x1f862aa80268e23 0x18323f3c59b05c1) (w 0x1fbe21385530bee 0xe1606883851515 0x28744d887e11de1 0x75c17588d90abe))) (q (q (w 0xfdc1c588d50376 0x37b23f0c36100c2 0x18446787e10666 0x18451e80ea8667) (w 0x18cc2fd47e186c2 0x1c7c3b1874b0b62 0x9542aa845901fa 0x3b1c4fa8859004e)) (q (w 0x235446c855f143a 0x1841fb838b019a 0xccc3f0886f06c2 0x10c73f88588667) (w 0xccc45280cd08e2 0x18452943339dfe 0x33dc0308a508fc3 0x201e3f08b4f05e2)))) (q (q (q (w 0x33dc1878c290665 0x203663e87e103f2 0x5400580c112f5 0x9ec13f83330252) (w 0xbb46f687e119ee 0xcca3f0c807101a 0x1f8411f87af0272 0xcce407880718fa)) (q (w 0x22ca3f0cf290f5d 0x35ea403c8d915da 0xbdc3e88df5026a 0x2f842a247d1901e) (w 0x3e8a406c6410d76 0x642488275092a 0x26c05588a50906 0xccc7818227101a))) (q (q (w 0x1f4442c880f05ee 0x2a5417882f50496 0x1ebc65a8cf68fa3 0x1f4461481390622) (w 0x1f4640782f1169e 0x33dc781897512f5 0x120c17b821d03f2 0x16c3f0480d831e)) (q (w 0x63c241880f101a 0x1f4417b8bbf04fa 0x18c448a427d85e2 0x1c7c3a585b1156e) (w 0x9f417a44838726 0x3c2a3e8c1d704fb 0x203c3e880cd0272 0x1f86022805b0f5e)))))) (q (q (q (q (q (w 0x1f847f285631321 0x13bc1868fba901b 0x13a46eb8647104b 0x6ec778838b072e) (w 0x203446a827d0aaa 0x197430f80cd010a 0x1c6c4e686c90eea 0xb5c7f280271db2)) (q (w 0x236441388cd1106 0x13243f08895101e 0x203602d85a30f5e 0x197430f80cd16a1) (w 0x1f8444a880f0e36 0x203402d85a30f5e 0x2ac0f98858906b 0x20d47f189cd0136))) (q (q (w 0x1ebc2d1880d114a 0x2254407804500b6 0x1142038806901b 0x1f8640687e1112a) (w 0x1843f0805b0f5d 0x201e7d38bc68fc3 0x6dc2d481b50195 0x20d6097802c901b)) (q (w 0x3c2a141c283101e 0x4e43d4483f80aa 0x7ec0fc8b7690af 0x1e4409a878c83f7) (w 0x51409c87b290db 0x56c35a414590da 0xa8a35ac15d02be 0xbfc171486d80aa)))) (q (q (q (w 0xedc490488181ba 0x195437987390efe 0x1bf41f283e90066 0xe5426c43b78e36) (w 0x35c218439581b6 0x224e5af83e68863 0x67c12a82b71f79 0x9541078af69137)) (q (w 0x2754013489d9e6e 0x10fe21f8026913f 0x9a135c5ef04d5 0x98c013426184c2) (w 0x186630c802684c7 0x9a304c609004d 0x182c01346078c0e 0x15762ae80268c17))) (q (q (w 0x9a2b1c5ef0ac5 0x17bc13446058c0a 0x11162f7844484d3 0x9a21dc43b004d) (w 0x17bc221443d887a 0x111e2f784468887 0x9a301c603004d 0x185c013426584ca)) (q (w 0x228e53280268c2f 0x1582458c5ef14ad 0x2abc01345618bde 0x230e5528026917b) (w 0x9a464c953004d 0x2e3401348cb9526 0x235e2f78b8691a7 0x9a46dc901004d))))) (q (q (q (q (w 0x2b6c01348e19546 0x2106420802691d7 0x2b0246ec8dd004d 0x12fc01348f58bde) (w 0x23e62f78bc8897f 0x9a41bc837004d 0x17bc3eb446588ca 0x23f64fa80268faf)) (q (w 0x9a480c5ef17c5 0x30ac013490596ae 0x24a65be80269223 0x9a4a9c5ef1939) (w 0x1874013491d923a 0x25f660380268c3b 0x9a4cacba9004d 0x2b7401349a99a36))) (q (q (w 0x25264a480269363 0x9a4dbcbd5004d 0x2cd401349bb98c6 0x25de4bb8026939f) (w 0x9a495c92b004d 0x2cf401349d59402 0x2126424802693d3 0x9a4a8c951004d)) (q (w 0x17bc5f449f59b6a 0x27f62f78e9493f3 0x1d921e4c5ef0791 0x17bc76747658bde) (w 0x282e6c580269403 0x9a509c5ef161d 0x24cc01340d181a2 0x146628c80269267)))) (q (q (q (w 0x2d4250cca95004d 0x17bc0594a318bde 0x291660980268167 0x9a528c5ef1e29) (w 0x281c013496592ca 0x295e2f78f5e940f 0x9a27dc4fb004d 0x17bc5e041f383e6)) (q (w 0x3c62f780f094cb 0x386a535cb85004d 0x39bc0134a778bde 0x272e4e5802694ff) (w 0x9a546cf83004d 0x17bc62847958f2a 0x2a5676180269527 0x9a550cfdd004d))) (q (q (w 0x16240134aa39f7e 0x258e4b180268b13 0x9a552cb47004d 0x17bc312451d8a3a) (w 0x2ab62f78c708c4b 0xb3a140c281004d 0xdd401342cf8bde 0x316062802686eb)) (q (w 0x9a557cea3004d 0x17bc2dc4ab79b42 0x2aee7f280268b73 0x16ba36ac6d5004d) (w 0x189c01345af8bde 0xe161c280268bdf 0x17b2013ceb3004d 0x1b3c5b48a0d06e6))))))) (q (q (q (q (q (q (w 0x2882313c3230ee6 0x125431746cf887e 0x2b1632f8df69583 0x211a56acdf5178d) (w 0x15542bc4adb9e12 0x223c44885798e3e 0x3c246aa85b295bb 0x215256fc71f0e96)) (q (w 0x244c4344adb95b6 0x24942f54ae390d6 0x3dd42f44aed9006 0x1145134aef8bd6) (w 0x2bce2068d0e944f 0x2b4a581c4ef1de5 0x2a0c42e4ad38806 0x2a0c4234b0b90c6))) (q (q (w 0x2c460a18a60961f 0x216258ac7d9092a 0x2c5658a884d095a 0x138e271845b11e9) (w 0x1fda47ac4c113d9 0x139c0668b2d8ee2 0x1ee409f847d084e 0x214425b850b0982)) (q (w 0x1c6c38787b71096 0x1f6458a8423092a 0x12de588884c827f 0x4fe3ec8495027e) (w 0x23d43ec8495096d 0x4fe42c8b15027e 0xbba25bc64310b1 0x394088809704fe)))) (q (q (q (w 0x34ea260c45b027e 0x2f9a285c4231ab2 0x25c08788590796 0x331422d84c1061e) (w 0x4fc07288511a3a 0x1ee409b850b1606 0x39425b884d092a 0x12d442c4137827e)) (q (w 0x116c2214137826e 0x3bcc2778cc50797 0x4fc25b884d092a 0x4dc25b884d027a) (w 0x13060198dc8826f 0x2b6425b813d1099 0x1fdc25b884d092a 0x4de3fb81371096))) (q (q (w 0x3cc20f5c4b703d5 0xac591803d00de 0x142e125860a80df 0x7ac47ac2ff1af5) (w 0x27643c14b039086 0x162c3cb49d98cfa 0x2c560dd80989623 0x2cd617f8b731236)) (q (w 0x36a259cc55d1b39 0x16c0fa81930aa6 0x18c63188bba967b 0x2eec779840d0661) (w 0x387a5a0ced90eea 0x17ac5a3c371034a 0x2f1c5dc85e91682 0x2d0676c87531e06))))) (q (q (q (q (w 0x263a5a4c2930bf5 0x1244c74b51808a 0x1b467aa86d096af 0x293a5adc17f0535) (w 0x2274653437b86f6 0x10fc25688c8913b 0x242c52c4a4f88ca 0x139c3ec80cd0fee)) (q (w 0x124c04d81eb198a 0x293c4268495087e 0x265246ec8fd11ba 0x214421f8a7d17ce) (w 0x1e9c0aa80789217 0x1142498a85001a 0x7ac09081230136 0x145c393867d0fee))) (q (q (w 0xf544ca8a6b092a 0x334072851f079a 0x10fc0f588c91216 0x2384277853511fa) (w 0x5564ca8a4f109a 0x293c4238ad31099 0xd0c4ca8361092a 0x55449988dd0716)) (q (w 0x2f9c42c415583d6 0x124c1b2855f074a 0x24cc0aa843f10a2 0x7ac59643d5932a) (w 0x139c06683d50136 0x183c28543d5887e 0x210c181898305c6 0x348c2af430383d6)))) (q (q (q (w 0x33741b287a71052 0x211c0f5834313b6 0x29cc2938c0f0fee 0x2a8406683030fee) (w 0x10fc5eb8a750fb2 0x197c20184ef02aa 0x12ac4268efb0e5e 0x1254423885107aa)) (q (w 0x7ac0a3415583d6 0x12c4255884d09de 0x51e42883d502aa 0x137c4ea809b1e35) (w 0x213428b872f127e 0x12540f588510956 0x55602283d509de 0x228c06681230fed))) (q (q (w 0x2394793804502aa 0x213428b872f127e 0x12540f588510956 0x26540a383d509de) (w 0x1bf43bf8788828f 0x125c24c871b1776 0x7ac422884f1066 0x100c0a384230992)) (q (w 0x12dc42641558b56 0xc0a0aac1550607 0x108c23b81eb1506 0x256a0aac155028e) (w 0x210c41483d583d6 0xe8409f85111a3a 0x12540f58f068963 0x1e5c6d384b7109a)))))) (q (q (q (q (q (w 0x12dc42688330822 0xe6a26fc1eb092a 0x328c2bc85b10392 0x331442184df10a6) (w 0x132409f834108b6 0x21441c088550b96 0x1bb4384874909de 0xeec27e840d1392)) (q (w 0x12540f588331de6 0x213c25b884d07b6 0x2d342d8439b908a 0x21544298ca30af2) (w 0x1a1c4e486ed0b96 0x211c422884f06ce 0xe041cd856310aa 0x1d2441983bb108e))) (q (q (w 0x3bcc27e88510e12 0x12dc4268ad91096 0x20cc20181eb092a 0x12dc426849503d6) (w 0x10ac22b89148703 0x137e21788108737 0x2c3a1c0c38110b1 0x2b6442583810962)) (q (w 0x12dc426849503d6 0x142e0f58a828963 0xe846e9451f908e 0x12540ac851f11ee) (w 0xe0425b884d03d6 0x1044419451f8962 0x12dc42681eb092a 0x4fc28f814d0f2e)))) (q (q (q (w 0x12542854137826e 0x48c57386e08a17 0x1e5c02284fd081e 0x211c1d088f707e6) (w 0x2114409884f0a16 0x210c3fb84b10762 0x19747798381026e 0x7ac41983f90e36)) (q (w 0x103e25b884d092a 0x29c4e48f351b91 0x3d1427880dd06d2 0x103c4258ec91a32) (w 0x1c2441989b913ba 0x12542118ef301fa 0x7ac4228813109e 0xe041d884b7109a))) (q (q (w 0x103e09b88430fee 0xf0c2fb8ef110a9 0x1e5c42382e709b2 0x11c02880310066) (w 0x1c244ee899701ba 0x11e0f58f45008a 0x191c2f8840b0ccd 0x13c404e80470caa)) (q (w 0x3bcc4198f45153a 0x7ac4228813109e 0xe0425b884d092a 0x210c3fb84b1040e) (w 0x103c25a87b9026e 0x14432a8fb8808f 0x484493809d108e 0x204c42780cd0246))))) (q (q (q (q (w 0x1fdc2588381108a 0x212c20784b50f72 0x213424a81eb008e 0x197476c8727096e) (w 0xe8447b41378e36 0xb9e0f58a83108e 0x211c1d084e507dd 0x4dc1738797080a)) (q (w 0x212c288883307f2 0x7ac24a840f008e 0xe0425b884d027e 0x9a2023c8590962) (w 0x4de177811104fe 0x7ac4238a831099 0x9fe56c884c827f 0x2222173cc8d0bfd))) (q (q (w 0x26c05e438198de 0x102e35788be817b 0x103e4258fcf053d 0x11646e286350bf9) (w 0xf92258c255085e 0x79c0e744e58716 0x147e32188ce8a17 0x255a2f8c1751cbd)) (q (w 0x143466245f7856a 0x1abe1fc85508c6b 0x99e0b882671395 0x1bb628f8eb91e05) (w 0x2ab2408c51f1d71 0x2d45004829816a 0x19c11986ec9147 0x13d475c82188ddb)))) (q (q (q (w 0x2376433851f116e 0xab43e482bb10a1 0x18bc24284b504d6 0x2db427782b509ce) (w 0x15c42ba88110432 0x3b643648171116e 0x238628f864510ce 0x2cd415a800f0559)) (q (w 0x28243e481491702 0x116436288510496 0x22dc32288e1019a 0x3b6436482ff0a3e) (w 0x52646e88ab10ce 0x172c3a28ae50db5 0x22dc43d881f0aca 0x22323e4c23b0a3e))) (q (q (w 0x231c5b781f71056 0x2fbc27a88ab0f92 0x22dc19e856f0432 0x1c6c37e88670a3e) (w 0xcf675c817102d6 0x1b243a98149138e 0x5ac28f8d631db2 0x395a0a4c17102de)) (q (w 0x2432415c56f02de 0x5bc433857b8af6 0x25fc42882550ade 0x219c2b8856f1056) (w 0x2b04263482b8292 0xa6c4088af3056a 0x21440ba82550be6 0x15d42b7897f0b1e)))))))) (q (q (q (q (q (q (q (w 0x21ec40f85710aca 0x233c38d89870292 0x1aec73c861309fa 0x20ac4638ce90c82) (w 0x147c45b886705fe 0x52643382ff0dda 0x19c4bf833d1ac5 0x272c4e3824b129a)) (q (w 0x1d4c45589a904ce 0x33a476c84f50d92 0x22dc2b885750ade 0x5c40b582ff0a3e) (w 0x99e0a4886702de 0x231c4e5824b0af5 0x5bc2b7814904ce 0x8ec3b6414990ce))) (q (q (w 0x3d745418bf50e1a 0x22dc43d881f0aca 0x99e76c87530a3e 0x2f1c2f481a5162d) (w 0x15943e486db1e06 0x1d4c572887b103e 0x147c45b85cb1db2 0x114c2048faa834b)) (q (w 0x3bcc2a08af90616 0x2b940d28ce913ca 0x172c133888d1886 0x11c443d881f0aca) (w 0x320464d89871022 0x22dc0b7817102d6 0x1dd43a986c90a3e 0x15bc7b788c71db2)))) (q (q (q (w 0x233a0d2c1490ae6 0x15d477984950c5e 0xad428f88b70ae2 0x69403388111d1a) (w 0x3a2c5a385e884cf 0x21ec40f85650c6e 0x274c119851f116e 0x3b643a988111d1a)) (q (w 0x69613381a500ce 0x2bcc6108f1f1065 0x15946bd8f0304ee 0x6944e3887b103e) (w 0x5bc0b5850109fa 0x3ae428f88b702e2 0x15bc7b788c71cf2 0x99e28f81490ae6))) (q (q (w 0x147c1338f6700cd 0x9de2088e4c84cf 0x272c42883171789 0x331422189b11682) (w 0x99c31b88111902 0x22ac3f486410d76 0x15bc27784f50a0a 0x207c2b2833f0aea)) (q (w 0x52428f88b710f6 0x5c40b781a5138e 0x2bcc707414982d6 0x33dc24b8af90c5e) (w 0x2eec3648775092a 0x15942ba8ed91de6 0x22dc43d881f0ae2 0x5bc0d289c70a3e))))) (q (q (q (q (w 0x3ae40a4816b02e2 0x8d45ab41498a3e 0x5be13a87d482d7 0x11f20b8c063101d) (w 0x118c2a041a59c82 0x99e2428bce846b 0xc5e094810f0209 0x2ac219ec0490a89)) (q (w 0x8c47ac433f81ba 0xcfe19f88f288c7 0x2e3a28fc59511bd 0x26e423e8f390836) (w 0x3b1c033854501fa 0x3c0868423147a 0x109c04d80630086 0x1596057826702e2))) (q (q (w 0x11f44f9896f171d 0x3f438d89b90cba 0x1a022b7c0670846 0x108c0ac8b8f021e) (w 0x15ce7658f028ae3 0x1042b88a63021e 0xc945c78d00821f 0xaac2de82b50e4a)) (q (w 0x37f40b982610a3a 0x2b2c6498227021e 0x108c2b782231d8e 0x18c021800f01d6) (w 0x540b884270136 0x1104230833b191e 0x5241338565088e 0x10f41a0410f815e)))) (q (q (q (w 0x4347bf8563157a 0x5240078593147a 0x514007896e82e3 0x43e08780af1ec2) (w 0x99e453833f10c5 0x108c1a184271ce9 0x43e08784890136 0x3ce219fc41b165d)) (q (w 0x3764033451d8836 0x1b451487cf0acb 0x5cc4a981dc8adf 0x4942b783150a3a) (w 0x30b450f8105005a 0x1c6c32e854f0196 0x269c2708461087a 0x3dfc4ce8cbf0836))) (q (q (w 0x2dc04d810d07ee 0x5c51e8009002a 0x203c0a4810f001e 0x39443d541dd8c86) (w 0x169a28ec7970f52 0xb344f7456f99ae 0x5242b7862f0c46 0x76c0b682688adf)) (q (w 0x252a0edca650ede 0x2fc1668e451b9a 0x76c28f862f056a 0x1b4c3a9856f00ce) (w 0xcdc23086411db2 0x28f400a84431162 0x138408683f903ba 0x2dc54c83f709b6)))))) (q (q (q (q (q (w 0x43c00b800f1efe 0x32a45a040bf8292 0x20143fd87f31006 0x1eac0b588d083b7) (w 0x8cc0ed875710aa 0xbba0edc74100ce 0xad417b862f0c06 0x2dcc5e38f2310d6)) (q (w 0x1d5a26dc7ab05a2 0x136c1fc80151bb6 0x24f41c1874103b6 0x2a6405f843d0682) (w 0x3dfc0ee8a3d016e 0xfdc270810d07f2 0x524087800f002e 0x540b881dd0c8a))) (q (q (w 0x117461640bf802e 0x104440141718676 0x76e4058791121e 0x134c1e085971365) (w 0x1c742f585ed08fa 0x3b6438d87530e1e 0x20244008fa703bb 0x14d421388050ff6)) (q (w 0x32c0a789e68783 0x3ac02081ad062e 0x37b433581f10492 0x2400a809b196e) (w 0x19c5b287ae83e3 0x1c6c32e864303e2 0x4341fc83c108c2 0xcec1d680150f1e)))) (q (q (q (w 0x5c00783f70716 0x323c22384410892 0x2dc05c80bf172a 0x7c604d810f0846) (w 0xcdc0f884250219 0x7c605f84410676 0xfdc1fc838b0469 0x8d60078017021a)) (q (w 0xf064018ab91001 0x22ca26dc9c108f9 0x171a28fc8bf1572 0x18bc31385951c3e) (w 0x2f1c15a82b70572 0x3b9c26d8f5b0932 0x21d440d88a91096 0xfe400a809b1572))) (q (q (w 0x5c1fb838b021a 0x3d6c0ee44db801e 0x229c45c8877116a 0x1e3c1e0851f09b6) (w 0xfdc1fc838b075a 0x108c213809b021a 0x2e40078017002a 0x117c224833b088e)) (q (w 0x2e54647833f0882 0x43c05b80bf03e2 0x2dc21d8f84816f 0x4ec23140bf8292) (w 0x43640087a11446 0x22620eec0b1016d 0x13d411a41f198a6 0x3dac0f8810d0783))))) (q (q (q (q (w 0x109c03381330136 0xfe400a878f017e 0x43c0ee8b9f0912 0x2722086c0b7090a) (w 0x206c4548861065e 0x197427a850110ea 0x2eec38d883308a2 0x4cc04d8f4b1ed6)) (q (w 0xd041b383f9017e 0x10ec244800f1efe 0x19ac05b8485173e 0x52408781dd021a) (w 0x99c3348526817f 0x1fe415d89ae821b 0x283c08687f70f66 0x19ac0758159185a))) (q (q (w 0xe2c09984270136 0x20046658234821b 0x8c42a441599006 0x212c3d08fcf0092) (w 0x8c415d854883e3 0x21343d187c50092 0x19c0ac81f10782 0x2e7c1fb83f9021a)) (q (w 0x109c04d8133001e 0x1174230833b021e 0x121424480bf11ae 0x43605b80b1016e) (w 0x33417981150cd1 0x80c0b682690ee2 0x15842e08cf50402 0x1f0c5c98860822b)))) (q (q (q (w 0x140443a881b1152 0x1dc45dd88330782 0x7c604d82670136 0x190435d8a23081d) (w 0x8ac12781648463 0x25145808d91045e 0x207443b88b518a6 0x1aec118872b109a)) (q (w 0x19c32087710d52 0x7c604d81f10cd6 0x7c445683c11171 0x118404d81150376) (w 0xfe424288d708ba 0xfdc1c5810d187e 0x7740ac8489001e 0x109c05b80bf021e))) (q (q (w 0x19ac1f68066822b 0xfe404d872b04ce 0x1d4c31885e683e3 0x7c44538ed9122a) (w 0x2a1c2c885530b2a 0x2fc2138159022a 0x43461f83f9002a 0x122400783f70716)) (q (w 0x7747b040bf816e 0x3c51e40bf817e 0x2fe05b8489017e 0x43605b84891641) (w 0x165448a8c4d0f5d 0x5ac3d5851d0aaa 0x5ec4d280fd14d2 0xcf208ac6410d76))))))) (q (q (q (q (q (q (w 0x4ee3d488b90276 0x4540998aab0a89 0x26c033813b0162 0x1ab208ac485084e) (w 0x2b0c01782710116 0x15143b889150bfe 0x21140f588551946 0x1d2407e87631026)) (q (w 0x290c2db413b8e12 0x195427f8ef682b3 0x21fc3d588bb1bae 0x57c12b825502b2) (w 0x1c9c48a85ff0ada 0x1d2407e87631db2 0x89c48f41598e12 0x7c63e681dd9bb2))) (q (q (w 0x7c42aa81dd0f95 0x1dc4017815913f6 0x26c05881330a8a 0x45409d8563150e) (w 0x1324213809b001e 0xe841a083670716 0x43400a8a870872 0x10fc08780bf0ac6)) (q (w 0x24d208ac149016e 0x10e42448115127a 0x1fe208ac149016e 0x16dc12a81bb14ca) (w 0x27dc3b187490bfe 0x202c40480fd0e12 0x5454381150fee 0x158c086838b09c2)))) (q (q (q (w 0x2dc0878427087e 0x3c50e410d817e 0x2fc05b810d0912 0x4361c583f6817f) (w 0x3c50e8ed507e9 0x52405f80b70912 0x5c41138572822b 0x1042a78dd9062e)) (q (w 0x1cdc20d822503a6 0x250c4d38461082e 0x28f44a180eb0292 0x1061fa8f7f07ee) (w 0x106c11981451e01 0x19c3218ed90d92 0x3c1fa80b10082 0x12240878015022a))) (q (q (w 0xaaa020c0bf016e 0x2a7c2d640b7856a 0x24e205fc41114ce 0x43e0a484870952) (w 0xcec288844501a1 0x4ce0a48340822b 0x269a09dc1491205 0x52456641598292)) (q (w 0x7760a486f482e3 0x12e20f8c1491271 0x524469422b8292 0x5ce0a48172845f) (w 0x2392118c14917cd 0x5245eb42358292 0xc5e0a48a9884cf 0x29ba197c149106d))))) (q (q (q (q (w 0x52449b433d8292 0xf060a4893a8683 0x24a21f6c14912cd 0x52420e440f8292) (w 0x11160a4899c883b 0x3482223c1491a11 0x524694445d8292 0x118e0a489d488bf)) (q (w 0x1462242c1491799 0x52454544878292 0x12a60a48d068913 0x37c225cc1491645) (w 0x52460b44db8292 0x14760a48f108a33 0xf1a28fc14916c5 0x52472743c78292))) (q (q (w 0x153e0a4893c8a6b 0x3a122b7c1491f09 0x52461845718292 0x15d60a48ebc8ae7) (w 0x2ada08bc149022d 0x5241c2457b8292 0x169e0a485ee870b 0x12aa037c14900dd)) (q (w 0x2d1421b41498292 0x3c9473a844b011a 0x15143b8802f0696 0xc645e282ee886f) (w 0x115c69244ab85ee 0x39e46748d7b1e06 0x16de58b832088af 0xc8a2f3c89307d1)))) (q (q (q (w 0x25543a045ef9f4e 0xb1422f80688c07 0xa5c5e3462382da 0x21cc05586768c4f) (w 0x23c40208e828c63 0x21ca33bc2310cd3 0x2fba026c7fb009a 0x1a0617f8b6d1136)) (q (w 0x1ab6195832d1491 0x394a376ced71ead 0x1ab237ac32b0652 0xc9c37646ad9c22) (w 0x12f437a46ed8652 0x1bd637a87fa897b 0x28ea356c6ad10b5 0x1c7a392c32d064e))) (q (q (w 0x3d843c3472b949a 0x19a425a84ad0f7a 0x21c4318872510fa 0x3f437689b914d2) (w 0x20b43fd8ed90d92 0x78c41e46ed9106 0x18c631887fa8e4b 0x15c239bc4ad0cd1)) (q (w 0x15c62ae866908ca 0x216c4ca84bd10e9 0x1db4335883a8edb 0x265450e476d8dda) (w 0x1db63b68edf06c2 0x1ef6030836103e1 0x1db4376855f08ca 0x1db6030833c88cb)))))) (q (q (q (q (q (w 0x21d23e4c6ed0cd6 0x1f2442d84bd0282 0x1343fd86ed08ca 0x3bc2026c32b064e) (w 0x367443f8f3b0b9e 0x15fc2ff8599049e 0x1c7c53487630e96 0xca419382d701fa)) (q (w 0xcac0018879065a 0x158435686ed040e 0x21da001c87d009a 0x13647188830c86) (w 0xca4193871f131a 0x3bfa001c00310e2 0x1cac43f432b83ae 0xcb4194832b08cb))) (q (q (w 0xcae35686ed0006 0x220a0d3c1a71d89 0x13443844bd8c86 0x1bf419483270656) (w 0x23f4318404d8e36 0x1c7438786f510ea 0x2ce442d855d0e36 0xa443768003009a)) (q (w 0xe196832908ca 0xca41938ed711c5 0x21140318882809b 0x21dc02688710006) (w 0x10fc59d4003897a 0xe940b884e6809b 0x188c077817282e3 0xcdc220822e864f)))) (q (q (q (w 0x190c098832f188e 0x33b2194c78f0aba 0x15742ee81670032 0xca462d889f0657) (w 0x8ba196c6430aba 0x8be19486430e5a 0x8bc19d83630e31 0x2412194c3290aba)) (q (w 0xcb419485bb0676 0x36c091422f845e 0xdc1a8432980a2 0x276c61e808506da) (w 0x100c02a8c1918d2 0x7e4121432d8006 0x89c18f4351959e 0x1c53f80811bea))) (q (q (w 0xc4c6c080e50eca 0xbdc1a8816902ce 0x544256803d040e 0x2ddc7758ace8627) (w 0xcec10381510626 0x3e5c4014151807a 0x5146bd43138f8a 0xb1c0d681b300ee)) (q (w 0x29fc25f8173056a 0x3ec081830f0622 0x221207dc94905ee 0x32ca081c7bf12ba) (w 0x123c2ff41b3847e 0x23ec091431f8afe 0xc8c5648af08677 0xad436482ab0562))))) (q (q (q (q (w 0x89c091833b0cfa 0x75c4a1821f008a 0x14342a8433b8322 0xe9c1e78d4086a3) (w 0x75422f43cf96de 0x11964c4851688bf 0x3542247c41d0aa1 0x2d3c0b944ad9ec6)) (q (w 0x12f60eb8f53192a 0x3bcc4318a9d114d 0x173e55f81208b77 0x3e72318ca2b08f9) (w 0x308c1508d6d005e 0xc49f86bb0d8e 0x1bb615d88f48d5b 0x18e60a586391ded))) (q (q (w 0xd0c1af86e70845 0x26544eb8ec48deb 0x18a41974719887e 0x2ef41b28aa511b6) (w 0x4c430284928e57 0x842098cbbd06ca 0x8540ad8627109e 0x26843208a9100aa)) (q (w 0x203c396c0030e3e 0x191a3e4c8950466 0xd023e7c00300a6 0x1ab23f4c4230136) (w 0x15143208bc7041a 0x2c0409047fb8156 0x35c5b548118006 0x1dc473a8499005e)))) (q (q (q (w 0xc2178d190a8a 0x5847198820903f 0x1a2c2a2482b82b6 0x17de2fb8d7a8d17) (w 0xffc1948d9909e5 0x1c6c4198ef30cba 0xdac0d8482d8006 0x6c6001853709e6)) (q (w 0x12f229bc0031635 0x308c3638045019a 0x541b2878e906f 0x112c269483b8e56) (w 0x19a425a81aa907b 0xc440ea89f8908b 0xc840cf8db890a3 0x216e369865f0646))) (q (q (w 0xf8657583e11065 0x1acc150865307ad 0x2a9a1ebc0030156 0x26ba051c5750146) (w 0x219e15d809f026a 0x21c638d86fd0bcd 0x21c2439c42716fd 0x1bc03e487187f2)) (q (w 0x1be20d83c700fe 0x193203ec003145d 0xc00243c78006 0x19360018652800b) (w 0x14c2329c0030ca9 0xc36f45318006 0x1b7e00189c88cab 0x1a3a370c0030dc1))))))))) (q (q (q (q (q (q (q (q (w 0xc323468f8006 0x192e001864a8c8f 0xcc23a3c0030e8d 0xc3b443318006) (w 0x21d60018b0c8ed3 0x1c823c4c0030f11 0xc5b447218006 0x21e60018b0090ef)) (q (w 0x31e243dc00315cd 0xc0bc487d8006 0x21fe0018d8c82f3 0x14ba441c0031add) (w 0xc36d452f8006 0x149600185248db7 0x3662446c0031b3d 0xc2cd48938006))) (q (q (w 0x1b0600186c08b37 0x375a27fc00309fd 0xc12e48998006 0x226e0018de884bb) (w 0x84206fc00301bd 0xc5ba42118006 0xdf6001837c9157 0x3d22458c0031459)) (q (w 0xc7a348b78006 0x233e0018db6918f 0x1002469c0031e3d 0xc33344018006) (w 0x235e0018af28ccf 0x3f6a46ec0031f71 0xc03a48df8006 0x17ce00185f280eb)))) (q (q (q (w 0x1312283c0030a0d 0xc07a44c58006 0x23860018e1e81eb 0x13ca3f3c0030fcd) (w 0xc1db44f38006 0xe0018436876f 0x88a07dc0fb1431 0x19a21bc067044e)) (q (w 0x5b40fd47bd8f7a 0x21460b6885083f7 0xaba472c1951201 0x2cfc0b481b504d6) (w 0x48c7098322836b 0x190432e86d30d52 0x8f43d7426b8e36 0x34d43e942af9e06))) (q (q (w 0x23d64928bba91e3 0x28c61183f916e1 0x200c79087d28147 0x240e21f84e691f7) (w 0x2e8a485c6470dbd 0x79c43e4915803e 0x247e1c98cfb0b62 0x1902494cef519c5)) (q (w 0x1dfc46949358422 0xda41dd8a2a926f 0xf861f085449273 0x67c49dc1e11849) (w 0xbfc0968798927b 0x3b643648321100e 0x1e644408790929b 0x1c6c37e8897080e))))) (q (q (q (q (w 0x1ea2203c709132e 0x225c6308589025a 0x1c6c37e8423080e 0x16a419a83a8880f) (w 0x1c1c30d864303fa 0x29fc10f85610b22 0x4c0c78c0503ae 0x8ba2c4c061001e)) (q (w 0x1624556461b91ca 0x9d42034707801e 0x92c4a68145160e 0x1c1c69882b3056a) (w 0x1140c785890c36 0x18402d800f0026 0x1e646ae8100880f 0x322c0dd890d10ba))) (q (q (w 0x3caa080c2b505aa 0x40440342d583a6 0x63c16a817312ea 0x1aa080c24b056a) (w 0x7f41c583a50456 0x14340b981d3043e 0x514583810512ea 0xacc13081010252)) (q (w 0x63c55d86431a62 0x18402d800f008a 0x3c556406b880e 0xcec403406b80d6) (w 0x36741788561019a 0x5cc28c81f9020a 0x1b453f82b51916 0x75c10f805b080e)))) (q (q (q (w 0x1ae698818f00d6 0x88c15881ad02e5 0xac40c78c93192e 0x4060c7806b1286) (w 0xa9c1a58be51135 0xace321886e83fb 0x250c111822716e6 0x1fd216ac18f00d6)) (q (w 0x1eec4b9890d056a 0x203c76c86c9026a 0x8940dd82d50c86 0x4040578223044e) (w 0x1ae0c7806b1286 0x45a080c0b50679 0x154c4ac42d582a6 0xd4171433b93ea))) (q (q (w 0xa543b8440785c2 0xd0421145898d8a 0x1c1e323864e8c37 0x37123fac55d12ed) (w 0x100c1dc489789de 0x253629c8dc48773 0x3d618680f51e05 0x20ba186c34b1f8d)) (q (w 0xdcc63b49538c52 0xc9477d827312af 0x256636487270646 0x199a346c68d147d) (w 0x7bc4ac495d8062 0x19320f7c5ed0bd6 0x844397409d813a 0xdac32384f292cf)))))) (q (q (q (q (q (w 0xca406b84cf07ca 0x23cc32580ac92df 0x20fc03340ad8652 0x2c400f828492ef) (w 0xa1c13d860a9307 0xa1e73d806684f7 0x2bda4c4c88d02c9 0x192c372499d98a6)) (q (w 0x3afc768848c8dcb 0xd040878668934b 0x12cc0588c90821f 0xd661ac8132934f) (w 0x1da4d4c87f02c9 0x105203bc07f07a2 0x3b1438c814502a2 0x29cc55d8995095e))) (q (q (w 0x10fc1418cc51206 0x1d0448a813a80ff 0x4a4499807f1ec2 0x3d8203fcabb132a) (w 0x1fc25482670966 0x99a03fc283132a 0xf467b08dcd0672 0x33fc1ad80b104e9)) (q (w 0xf461e8850d0912 0x19c04b81511405 0x1e4040805b1dd6 0x514762803d094a) (w 0xf442a884af19fe 0xa2428a44158252 0x3cdc4374289807a 0x394004890103d6)))) (q (q (q (w 0x8940dd8289019a 0x2b3c0fd824302e6 0x1054010800b000e 0x3b1467f8145007a) (w 0x190c2a884af094a 0x1fe1e8807f0252 0x1fc7b084b50319 0x6b40fc817287a3)) (q (w 0x2892089c0810226 0xec099817306b6 0x3b7c03c403b807a 0x32404a803b082b) (w 0x7c1e889830186 0x3d846e687410162 0x245a03fc12900fe 0xce425c43d18252))) (q (q (w 0x4a41e887410aa2 0x12e4011841487a3 0xf447b081450aa2 0x16bc1c243d18252) (w 0xd6c0118389173e 0x5142a885130972 0x8e03f81291ec2 0x154425c8109134d)) (q (w 0x30c04a803a8213 0x1d0400f89830192 0xf4401180b10212 0x7c4d240238252) (w 0x8c67f81050162 0x263c7c540238252 0x16c0338227008a 0x3ac089403b8e82))))) (q (q (q (q (w 0xec0f58a7f0562 0x12d4058882f0b22 0x1fc3b280130022 0x17460e81151dd6) (w 0x7c03c805b0102 0x373409d803d0252 0xee01184af0e82 0x3bac0a880970a29)) (q (w 0x1e4040805b00ce 0x51401e84a9094a 0x4a47b080231d8a 0xf6203cc03b19fe) (w 0x3ac4a183af0bb2 0x7ec12181730512 0x840058007159e 0x12a401e8c3f00f2))) (q (q (w 0x33fc0a284a51d8a 0x1fc011803b1ec2 0x9d43a040218252 0x8e004800d028a) (w 0x7c7b08a810839 0x8400680090046 0x1ddc32189308013 0x8940d685348047)) (q (w 0x317c151403b8446 0xd0c00c803b00ce 0x3241fc82751dbe 0x10740ac8b07050a) (w 0x12bc05880c3012a 0x8c01080090252 0x8c05884af134a 0x3ba203cc0090252)))) (q (q (q (w 0x1ac429a85d70eae 0x1dc01d8227035a 0x12440998ba30032 0x30c04a83391dbe) (w 0xfe409489830192 0x1d046e680090042 0x2603c8f610162 0x3d8400484b50c89)) (q (w 0xc64733400980f2 0x874033402188b2 0x1e602f806680ef 0x24d203fc2bb053d) (w 0x10c76340818466 0x4a40388440812f 0xd8c4c540eb8012 0xa4c17041099b4e))) (q (q (w 0x1f3c3278afb037a 0xae415b831906fa 0xd4a089c6a9063a 0xe7a09dc77117a2) (w 0x131a0a8c3c70de2 0x1b6c469847f06d2 0x2ebc15041fb8a02 0x19042a286bb008a)) (q (w 0x88e06d8bac843b 0x3bc2112c0d70ee1 0xa82121c035006e 0x11dc3a3428984aa) (w 0x74403342a3814e 0xce664a806683a3 0x19a1adc2ff0bed 0xc456437d8ef6))))))) (q (q (q (q (q (q (w 0x92c3f743859036 0x5ec6f182a1073f 0x10563db88b287a3 0xc8a252c2fb0301) (w 0x7d403344a985f6 0x144e41b80668967 0x225225ec4bd00cd 0x22cc46c880f0a5a)) (q (w 0x14d659c80668a2b 0xda401783bb0c61 0x1dc42a28ef30e1e 0x16e4453871b15d6) (w 0x16be68c881b1152 0x20cc44588171271 0x151401783e11de6 0x1c6c387847d0ee2))) (q (q (w 0x1e522ebcaeb0b73 0x194c0fd45d9887a 0x133440d88a9114e 0x23401789870b76) (w 0x1c6c387877108fa 0x16e423f44cd8a8a 0x1c6c792870f1112 0x223c1f088b888ff)) (q (w 0x23847c4447f88fe 0x137c36c84f28b73 0x20cc387852906d2 0x20021b4c71b1de6) (w 0x1ffc40487fd1796 0x16ee38086de89bf 0x2baa318cbd30c75 0xc32358c47f1986)))) (q (q (q (w 0x392c0288123006e 0x26343bf83ff1f52 0x3bcc419893f1372 0xd2c32080fd0e3e) (w 0x5fc326869687ff 0x954217886082ff 0x229a34bc5fb0bf2 0xb3471546d991fe)) (q (w 0x10564dc8414859b 0xa22378ca131b75 0x1dfc43a42898156 0x1c065fa84030696) (w 0x191c33384f31ded 0x1dee703821889e7 0x26f446980a70ca5 0x13aa1b4c369103e))) (q (q (w 0xffc42344eb89de 0x2ac42780ab1026 0x22b47d9881e8f9f 0x223a3f7c8091042) (w 0x24dc5fa482f9506 0x1f3c35848378546 0x191c2b486de8d63 0x2f941cb85550afe)) (q (w 0xd2c3c287010efe 0x392a1cbc82b17ea 0x10bc24147cf9772 0x1ffc4fb88011016) (w 0x3b6436486808907 0x212a340c709132e 0x1a0243ac8550a5a 0x225c2a848ff92b6))))) (q (q (q (q (w 0x14a473a84950232 0x10bc38d870f0252 0x240625c8550912f 0x388c1b484c11e89) (w 0x1c6c38e884d1086 0x10bc38487611d5e 0x1b1c40f86d886d3 0x189475783690156)) (q (w 0x1c6c384865d0ec2 0x3c5a1b4c423085e 0xec51f44c18d8e 0x245617f8456903f) (w 0x207445a89179176 0x24de48a88ae9263 0x33a211fc23f1f25 0x23ea49cce0705fe))) (q (q (w 0x245442a49839d76 0x262e42788131086 0x1eba4d3c5cd0be5 0x19744078895164e) (w 0x1eb41f449af8e36 0x1bf423b880f112a 0x11de38d89af1066 0x5560558155108d)) (q (w 0x26be46a80031129 0x1a545ad49b1904e 0xa8e15188d28d2b 0x1cd24d9c22910b5) (w 0x35b24e0c55b0ca6 0x1a3440f49c7863a 0xf7c26b468d8322 0x114346481f9776)))) (q (q (q (w 0x19743b881230136 0x224c0d849c98e36 0x233442c88d9105a 0x20b638d865d0652) (w 0x197409184f5103d 0x12543c1481f8e36 0x272e12588488f07 0xbfc52a49d59102)) (q (w 0x26c26149d790b2 0x220415a84728987 0x23cc33f8997020e 0x11ce06e82ff0986) (w 0x26c055872b0845 0x1cae4ef83f48987 0x82e105847300cd 0x23cc34880450fd1))) (q (q (w 0x275c361865d12c2 0x2132348c0dd10b2 0x11cc4bb46c39332 0x1fa644a847381ba) (w 0x22ca4bbce8f0431 0x3c3a3f4c86f0fd2 0x193a4ebc8630806 0xc411d88939126)) (q (w 0x3d1454e82fb05f2 0x954362874d118e 0x374466882710b2 0x1c6c38e881e8e9b) (w 0x8ec45b481f81ba 0x82c43749db80a2 0x277c3a6886e93bf 0xbfc5d8474d912a)))))) (q (q (q (q (q (w 0x1904369886113bf 0x1d363a688b293cf 0x277a4f7c6690845 0x21bc4efc6410da6) (w 0x1a46348886e93e7 0x69e334835f034d 0x22cc3a689f30d21 0x85404d8dc28d23)) (q (w 0x34e40338d7d1c2e 0xc6418e86c50496 0x24fc354813d056a 0x14dc73a474d8c82) (w 0x154c7d7839b0136 0xe6e00484230de2 0xb643298d2b0bfd 0x35f41198eed0426))) (q (q (w 0x15dc3a6839b00ce 0x1b4c09e88b5103a 0x8216cc6410d52 0xe3416c81eb0156) (w 0x10c426c8f13072a 0x24fc387871d0ec2 0x190438d87091b8a 0x19cc77e86d9085e)) (q (w 0x2409e84231d4e 0xfe444b42d98d22 0x14dc033886d0e9b 0x10c41ca84f70736) (w 0x1c3c320893f112a 0x1d84757871b0e3a 0x24211842f0e12 0x1d8426c8625076a)))) (q (q (q (w 0x1c6c3848dc50e3a 0xb6443780dd085e 0x22cc34880090846 0x21bc06e802085b3) (w 0x22cc00484230156 0xb6634882d903d6 0x1eea1cdc18d0d21 0x225a3b0c799190a)) (q (w 0xe2c3d7841b0dd6 0x10bc38d871d09b2 0x1d8406e80090846 0x4e409a82d90736) (w 0x45c3dd46eb8d22 0xd5448049f58f32 0x17c39583f5092a 0x227403387af0836))) (q (q (w 0x2ac0be89f501ba 0x4a421786eb03d6 0x4d409781390846 0xb641ed86910012) (w 0x45c3e1417d8736 0xb641cd817d048a 0x5f63488129026a 0xb6620189590bd9)) (q (w 0x20b21cdc55d14b5 0x2fd441388590986 0x22fc76c8727153a 0x22540be87e913ae) (w 0x15644da46919166 0xe4c18486530e6a 0x24fc19485a511b2 0x225438487490c82))))) (q (q (q (q (w 0x15dc348822f1166 0x1a3451b469182fa 0x23cc17280450136 0x1b2433e86bf12c2) (w 0x1a3606e82ff1762 0xe6c375c95b00cd 0x1a34437472b90de 0x17a2346c17d0e56)) (q (w 0x279a395c5690ad6 0x2ac30d468d8d1a 0x3d1454e80450136 0x21bc346869110b2) (w 0x21e46b3461b9166 0x156452d873300ce 0x172c3a485b10aa6 0x8bc43587090726))) (q (q (w 0x15dc40a885d0ce6 0x186c0be80090846 0x1a465fd89508d1b 0x190435482130376) (w 0x3a9c033823300aa 0x1fa6117855d0736 0x23646b3864900cd 0x19260048423112a)) (q (w 0x20b602d81911465 0x1fa438487490c91 0x186c0be868d01ba 0x19c11989688c93) (w 0x172c3548749167a 0x8bc45786410e12 0x221c4308efd048a 0x91630d817d0c92)))) (q (q (q (w 0x5f60be822f117d 0x9140be829d03d5 0x369a0bec61b027a 0x11451942458836) (w 0x1a3609e88be8c93 0x5f434682450b45 0x14042a0417d8c36 0x22ac46e461b87f6)) (q (w 0x186c15e86570d1b 0x1a72342c6850fd3 0x1bf43c148ab8c9a 0x190438d8833127e) (w 0x5c60b884848f07 0x216246ec75305b1 0x2d72480c8cd11fe 0x251c108838b0dfe))) (q (q (w 0x20544328e550466 0x186c46949478806 0x3b643b8872710f6 0x8dc4ed43e187c2) (w 0x25a6463854512b3 0x12a636484a911b9 0x2334413896910b1 0x275e02a808091bb)) (q (w 0x21ba135c23304d5 0x24062d589f31202 0x33b4195816719dd 0x291c1d281950f1e) (w 0x5f40b3c39b0aba 0x10f43fa432b9202 0x55446e886e8737 0xcac2ae88fd0846)))))))) (q (q (q (q (q (q (q (w 0x55644a817d1202 0xcae24484451835 0x24b402081b51a81 0xe9c195819515c2) (w 0x21bc055889c836b 0xcbc03381b5096e 0x105c1b180cd1336 0x108c1958d4109d2)) (q (w 0x19140aa83a7034e 0x10641f7415582fa 0x7c03841b586aa 0xcae05788e480e3) (w 0xcae195897b02a9 0x30a197cdf51ccd 0x203400f8afd1976 0x154420f841d012a))) (q (q (w 0x21bc197850d0456 0xcac0f580ab0b46 0x4bc01684230252 0x5f40aa800911f2) (w 0x168c0aa40958c8a 0x103c0fa8ecc8187 0xe6c061841d0aa2 0xb4286812902ce)) (q (w 0x5f40aa812f0c8a 0x1e0a04ac0950aba 0x15413540c3880a 0x22d46be808082ab) (w 0x15ac57a4167903a 0x57c48641f58ad2 0x21bc51b84a484d7 0x9cc03388cd104e)))) (q (q (q (w 0xbf42c487588657 0xbf676c86c9019e 0x1dc427780cd1205 0x1254568809b1de6) (w 0x108a197c669087e 0x33469d435588c6 0x56c71744058ee2 0x205472a8080883f)) (q (w 0x19c4ad844590ca 0x2542b186f10913 0x14347658bb0894b 0x26fa378ced90d92) (w 0x28cc30280451f0e 0x272452d80cd09ce 0x1bc424487598322 0x5f42528645012a))) (q (q (w 0x129672a8ed28913 0x46c02a8e870635 0x190435484a51da6 0x129641687ae8637) (w 0x1c243a48cc911b1 0x4e4252806710de 0x36923c1c0950912 0xc6c0ba87830aa6)) (q (w 0x122409c84a500ce 0x158c36b431b812a 0x1eaa244c0950636 0xfe420d8e8b0b96) (w 0x5f437886448daf 0x8cc195894a8de3 0x1b2435480671762 0x15dc76c86410eb2))))) (q (q (q (q (w 0x122404a86f10522 0xad469f417d82fa 0x19c36b82ff1dda 0x3b6425286c90ea6) (w 0x5f409c81350ec2 0x5f632280950636 0x191404a829d096d 0x240c211417d82fa)) (q (w 0xcae02f85728637 0x12262e58b3d00cd 0x19a252c0cd1235 0x1b741ce4573973a) (w 0x199c02c83090cca 0x1b04454864e80b3 0xed45da439d81ba 0xed66e28fe9014e))) (q (q (w 0x18e236bc0510245 0x10b436f4639847a 0xd32216c3090c8e 0x377c44046f1997a) (w 0x1b2c35f89931386 0x22fa35fc2ff0d92 0x17442d947599d42 0x2b9436d41c18382)) (q (w 0x21622d9c7450b96 0x23342d5868100d6 0x1746437895b00ce 0x1b842cb8f7d0afd) (w 0x39e43a28ba70c22 0x23642e5855519d2 0x1cec3a5819f0ba2 0x1c7c5b98d7b141a)))) (q (q (q (w 0x209c46a886f05fe 0x17460be8759119a 0x1b1404382511161 0x25bc5fa47618ee2) (w 0x47c00147838806 0x2ac1aa478f861a 0x278409943558136 0x98401d47f58a9e)) (q (w 0x2d40c78c650562 0x20364ac88c684c3 0x9823b6c76d00cd 0x10fc07c482d808a) (w 0x227624a899481f3 0x8ec00048b19df6 0x2fbc6b8826f046e 0x19f44cb86c91102))) (q (q (w 0x41c47985cf0cfe 0x24ba000c0dd05fe 0x1ac03341078cba 0x26c0838dcf00d7) (w 0x16ac14887590002 0x22cc06e82ff119a 0x35ea083c5d110de 0x24f246ec8590b12)) (q (w 0xb945b68bef010e 0x19f44cb86c91102 0xb9606e82ff0cfe 0xb9409180450201) (w 0x16ac08388950002 0x237414888cd0ba2 0x21bc17f88b301ba 0x67c053893a8003)))))) (q (q (q (q (q (w 0x1dc448d86c51af6 0xa44000842316e6 0x22cc17f80dd11ba 0x62e888cd10de) (w 0x3c0a083c87902c9 0x37445942e58616 0x21bc17f85f711cb 0x2b6424a813a91e7)) (q (w 0x2b4425413b89ea 0x57c04380310cce 0x246c0918f990b12 0x239411c87710d8a) (w 0xbfc5b68df50172 0x1c6c32e847110de 0x476c86c911b2 0x12dc361400191e6))) (q (q (w 0x21bc47286c71096 0x1c6c32e80010846 0x209444c400191e6 0xdc04284e90c8e) (w 0x13243c780030716 0x33476c87750d92 0xecc01b8150815b 0x118a0a8cc6107d6)) (q (w 0x54211cc0cd016a 0x22544d8834b023e 0x2354413871b0dfa 0x2eec1de88d28d87) (w 0x13bc2988f191de6 0xe9c2ba84e9008a 0x33426485ab0d86 0x1c6c32e80d501b2)))) (q (q (q (w 0xef645f8827119a 0x3ea408f853111a5 0x1c9c44a89b10c36 0x1c6c387865d1db2) (w 0x22fc46a8827119a 0x19c51b89b28a63 0x109c2988097812e 0xef42af88c31192)) (q (w 0x36406682910992 0x8e43208b730846 0x25a1dec8cd05fe 0xe2c3c78895074e) (w 0x1fc41de850d09d2 0x1324466882711aa 0x2dcc21180cd0522 0xbfc06782390c82))) (q (q (w 0x15b42b5863a812f 0x17440be80968473 0x1a1204bc86f0002 0x2fbc137819f03c2) (w 0x265c364872705c6 0x3cb42e7867f0cfa 0x209c46682ff0242 0x19c02a8ae8877b)) (q (w 0xd0c49982610716 0x2de424980e704ce 0xef404d846314f6 0x2252073c43f0522) (w 0x157a073c0e701f2 0xb8c12587930e32 0x26c53840f9932e 0x19fc5b68121056a))))) (q (q (q (q (w 0x39c45f80f90d96 0x25c2073c43f05fe 0x29c13781e10472 0x1b1448d819f0eea) (w 0x2dcc76c8d7b0ee2 0xbfc04b80e70846 0x17440be829110de 0x22c44d40978002)) (q (w 0x108a073c6a70a8a 0x2c423140f99cfe 0x35ec0a38589019a 0x15d414e43bd85fe) (w 0x308c0018045112a 0x209c46a88590156 0x108c38d865d0992 0xbfc6bd8df5077a))) (q (q (w 0x40be809710de 0xbfc46e80cd0ba2 0x15d2000c09710de 0x308c04bc0cd008a) (w 0x63400043bd8d8e 0x235415388b288c7 0x108c08c8f910927 0x14c6004871b0e1e)) (q (w 0x225c228811d10e1 0x371415384311796 0x235445988950696 0x1c3c32e8423104e) (w 0x1d8c312871b0e3a 0x14c42e8c00901fa 0x14c60be800108c6 0x372420d838b1651)))) (q (q (q (w 0x1c7421188b30f5e 0x14c472d80090e36 0x14c623180010272 0x3ba426b8c350c7d) (w 0x5f446a44d799d2 0xc345a183e48d0b 0x18ea1f2c34b09b2 0x170c05585c904b6)) (q (w 0xe4c26588d91cea 0x10c41a583e50716 0x1bf432e8ed90eea 0x233438d871d0e1e) (w 0x96e27b84f9104e 0x2ca411583a3146d 0x106c037833f00be 0x24ac277825b112a))) (q (q (w 0x220448d824b0376 0x25ec3d78e5b05fe 0x4e4211812910de 0x1a1423185310506) (w 0x400486410cbe 0x194c16d405f9166 0x49c2408051011e 0x139a047c70f0cba)) (q (w 0x108c066811915fe 0x39e41db425b8012 0x194c21585f50802 0x1974093848100a2) (w 0x49e38d870f17ca 0xfe41c584e306a1 0x49c08e8c61061a 0x14341a5825b0d8a))))))) (q (q (w 0x21bc614889505fe 0x4a4466882711aa 0x1bf402f84c90846 0x4004871b0e1e) (w 0x7aa093c46302fa 0x23c04d80ab0676 0xd2c12d86c50496 0x21bc44a812705fe)) (q (w 0x1324211882711aa 0x3f4534871b0e1e 0xb4286817d0012 0x17c2318001025e) (w 0xbf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136351924355103),(1,2312449737668424247267662166745110),(2,220454363217930),(4,1761313),(16,4243016879569996300310),(17,15100739617),(18,123159195344929),(19,824258247879999602),(22,1277980),(29,833264898855452814),(32,14161666199),(33,117661637238967),(35,119309226369078),(38,1058466323385409650),(44,144294845125146091801228233523530016350218),(47,136353267793951),(49,16711803063),(51,1425454),(52,1121499123901980838),(53,129207717257262),(54,12148154512),(55,68009715026031669142495374),(56,7859263322892843270289),(58,3689560502618242146321),(59,792727004046802990),(60,113809185431598),(61,1008908577555210272),(62,32342455257719094366240786),(63,1396146123604959254),(64,3689560502618242146318),(65,708186330525489717430808944659),(72,10183021592041931055122),(74,1117021915707818015),(75,1058466322847064079),(76,11409670193),(78,14942015839136175546378),(81,2620635682577669083426277507141292302430101518),(86,298106297011017832526135588491687547363355),(89,9187514494831434080371),(91,100617260679225),(94,130872971697813208642543630),(95,3948040130968699535377),(97,7932536844291819167761),(98,1117016966831947890),(104,995415378846400626),(105,58827831918639),(111,17530678898132519078739978),(113,282277532887434866873424109578),(115,122514779394514645811241173380281888104470),(117,8043730759781446647841),(119,136901748514985),(120,119861331779699),(122,3689785682599610654746),(124,963800558974787610),(125,842273747042017394),(126,420),(127,467996951341241270804879163528),(128,118211393020046),(129,86446092236734625036361754),(130,10470162465),(131,247615512838131851835461591067),(132,8634116677870652891278),(134,113812742193227),(135,1040449725315358862),(137,589421233734336549391709442841101262397458),(138,8154429270511809306781),(139,1013423726350508177),(144,1288047087694594070),(145,1288047087694594062),(146,1288047087694561294),(149,10551785325185745502233),(150,3758350353),(152,1040449723436286066),(153,14228750536),(155,544750443698991235197847158899),(157,7932536850888888934426),(159,1008919578443186230),(160,1058466323385409711),(162,10201727009),(163,986406528108871734),(164,1013431426891849943),(168,454634856566628982002629350540937854599182),(170,355816809309667359),(172,123709286916303),(177,1657522581810946093),(178,14905419600110310195234),(179,8265069139324829958175),(181,463901001343295505),(183,68010010345069779467100183),(184,581898317464849825274986209434),(185,12081004712),(188,255045873156951779398740230154),(190,136354945515551),(191,30829305680793253087166474),(192,411078048925822023393198867443441444667426),(193,100616656707630),(196,9731956782),(198,16644833313),(206,472934040799199271),(208,127006882013353),(209,15503999127),(210,48384350765078),(211,1058472921126330575),(213,1117019716349255887),(216,960673812940915499691307376719),(217,788225053955506321),(218,1040445326933696657),(219,16644907145),(224,1630361895557357613),(229,10994520702001000833034),(230,10994736874783114616842),(231,10994736881380184383498),(232,102815948431406),(237,1053965467771535390),(238,1117019716349132998),(244,69823841746828046554751146),(245,12214255649),(246,2176968032515577339926),(247,68462705962226398686440176732235644960),(248,977397681265098894),(249,842273745968218226),(250,202316918300751),(251,1058470170803470504),(253,8276094731444385803449840840212502),(254,3813583975953095399874167421898407295639011343),(255,12282290222),(256,129207784415402),(257,1941645),(258,136901479940249),(260,6369444173129812637842476311650351),(261,8523219970817360396319),(264,1072086298937728802744458010638),(268,53332488445984),(270,579412159892778200177200848918),(273,17614299410440977953203345825040949275),(274,409845160357314579),(277,123709622419609),(279,1058472921126355058),(280,136903762043084),(282,14832836817),(284,25502195772),(287,129204361732241),(289,58830448975883),(290,127008694198417),(291,1585320401054195729),(300,11289668611578937106450),(302,4206118886174890352650),(304,968374536943812722),(305,102816485367922),(306,102816619585650),(307,121510733349021),(308,100067639189619),(309,3959767075),(314,1013428126947156118),(315,202317388062737),(317,115461137539186),(318,1116995523670524058),(319,8264961050187745640480),(320,1013430327111262322),(321,1277985),(322,7969808679346279465096),(323,136354945687598),(324,93695994163116321102151711),(325,136355885252797),(326,1117019716349010086),(327,75264635128894884081279129),(334,136355146842167),(337,454633859523935209813773013425043617865751),(338,1121499123834839191),(339,103367400792108542871592982),(340,63229100089386),(343,136349106012192),(345,15101018170),(353,15975272211790069760031),(358,75263602079690012673384598),(359,837770147750158451),(360,128652524994609),(362,123708950913169),(364,8357263911404589678882698687692832),(370,3221594144),(371,111834161457776018038775858),(382,265742616732360733),(384,114861309292490270379434082),(385,12214599734),(386,1121524412870746278),(388,409868250168680467),(390,463918595677175822),(393,8264825944945488822298),(395,136903761952921),(397,990912324880449622),(399,61484056442545548688442607980019204146),(403,136901748514988),(404,10551947481160811274251),(405,8523382166934332498065),(406,17448186490643560464836796347494694943),(407,571994494771501847447356047391),(408,940868888227695156322321924168),(409,1117006519592149162),(412,842268248410013742),(414,118211392749710),(416,1040449725315334286),(422,1468220762757857351),(423,1468229558850879559),(424,8302021240248908120221),(425,50583642456090),(426,8080367521303252688919),(428,1040449725651321031),(429,824191169549557786),(436,304929226564942226107159912208006857883679),(442,968391028141899890),(443,127243279833567804797796360),(445,127008157278374),(446,1121523314097201198),(447,127007083249801),(448,8265105228602035347534),(450,4665493985154719288114523450630166),(451,69823399137573463825432678),(458,12765556771658379026443),(459,2194797043434361205291775083474105274357152362672330899487),(461,71032915284526946693070962),(462,539759690702924679678257258523),(463,6644457523),(474,3858185466848698294028083097479201133080797199),(476,66196436693304502038814734),(478,708172734943746073946409402399),(479,53332219985949),(480,986403230916870298),(481,1058459725644046478),(483,218255339962378),(484,1067473522573025395),(485,119311374639219),(487,129207784661199),(488,7261870192064704909931283600498710),(490,100059517993007),(491,51509958094007308731010578846201298954),(496,2028481147029839834080958077984790),(499,1504246261309063182),(500,1504246261309030414),(501,1504245711217672206),(502,986402131404865678),(511,19109741775214669350266416369177460767),(514,66192267688615845080326166),(515,1414163272303001611),(517,136354476015709),(519,1058472920589369458),(521,96768433111086),(522,127248593081348227167084566),(526,123709286916241),(527,166029410254883),(528,123159329751184),(529,1753174),(534,156546505979483799592708013790430352367626),(536,856757880895007686586643243027),(538,12470404365078758055954),(539,91268994965550),(541,118211795902578),(542,120410819158130),(543,120410953375858),(545,117661972979827),(546,7600896259788017762335),(547,842273747646120104),(554,55497419007054343473973257905663180870),(555,4206339588945514610720),(556,517946946456313882),(558,6899906535768945041562),(559,8670811988941159620775),(561,136354475753503),(562,1445708812874612768),(563,16711352353),(564,1053962164874338334),(565,11812397102),(567,73752592536779443454320793),(569,69822218000946813294870559),(570,29319845736439718850330655),(571,74961001523237055661473824),(573,481935193746874447),(574,1540279456911474710),(575,569520125517628268653828104214),(576,1540278906820018198),(577,70730204191705493173559326),(578,986399382491603098),(579,6936818041063652671602),(580,13356559729076627922990),(583,8302025743848803926161),(585,846825948758500336892750979094),(590,1558357078010716186),(591,30239724142617),(594,85216178167850),(596,1020093423558577686669863174176),(597,767579347320991775760293568543),(598,69520835506110756309753871),(600,4243161012352003268634),(601,136354945843246),(603,15100985398),(604,123709890822301),(606,1058448727105191982),(607,102816686727282),(608,470998320466051795553780915749505871372314),(609,8671010108833265868823),(610,19109721492803252088469610600157429778),(611,1585320401054597152),(614,554663030919604520462894489622),(617,1558296054712647754),(618,1558296054712647706),(619,7708172371600938450035678237696026),(620,1558295504352788506),(621,136901614207129),(623,69521278372140892583297054),(626,1504313881341321286),(629,986399379404070995),(633,3925067284006893389602117517322305109514903562),(637,126037084249175721389563930),(639,15052993577442286829597),(641,255041945181199821217651351566),(643,53171148218447224378777976373722177561),(645,10994750418568285085706),(649,708172733762614003680923615263),(650,9150639022733335093335),(651,1585320401323098144),(652,8080516178031825715357),(653,1585320401054203921),(654,103916399558813),(655,8670956116774760177821),(656,63778184716348),(657,12618009843415447429145),(658,555396320233986056471815510634630555992074),(659,29319845686869884500394006),(660,12618090910408166268998),(661,481935741690437664),(662,4243233072146943696927),(663,465561775529117575924051373723523234783266),(665,355801964828901393),(666,1058472918575366190),(667,2028456387322359838346022978994186),(671,1585320401323098192),(672,1585320401323032608),(673,2213825479221526577166),(674,17594266599438),(675,14508844000472858901004302),(676,2066251526631850164238),(677,10552591570132613808154),(678,3221487645),(679,116562259992721),(683,194620672491619),(684,194621209362531),(685,194621209395299),(686,129208120270962),(687,15705358563),(688,15436898419),(689,15705333875),(690,113811265994798),(695,118211728760977),(696,1058472920455176306),(697,792727002435403815),(698,1058466322848104590),(700,517973337956999210),(701,71032472535644281364398194),(708,18136064266755552825303066),(709,3959676945),(717,30225322453892447099748362),(721,16644177953),(722,1630431714076123171),(723,75264155662188648540119154),(724,136355079848104),(726,1585320401255530513),(727,4543799557756877097648252462030870),(729,61146658278979595699676401493088682016),(731,123624471422193758974001184),(732,2028481148842970291074770065948697),(733,1526775254897754184),(739,3837359667078345654304),(742,34458370806129254562406434),(743,18136064199188913963876374),(744,5030607102133806601609147729567770),(747,62263258774868300262531094),(748,1121520566727778418),(749,15906717868),(750,15906472108),(751,29319845538254395399086094),(754,13355960682153648021583),(755,55497297290311987246705503494408912910),(759,1441231049622552606),(760,127558851551271),(761,32342455289248690408390690),(763,6751778579393078878234),(766,63779392602162),(768,127558852731055),(769,1008909132612509726),(770,124808731189362),(771,134155586912370),(772,134155586650226),(773,134154512908402),(774,124258908258418),(778,1675403390463148084),(779,136905641074802),(780,136905640812658),(781,1585320400450592800),(782,1117016964482875506),(783,10551893412126692425745),(785,136901748514997),(786,1666451723256750181),(787,247724370401951767),(790,25841274978329),(792,14020579461485151649852),(794,1013430326775996573),(796,53332488421393),(800,432),(803,213857293451274),(804,1053944579131490319),(805,216056316706826),(806,222653386473482),(807,14315123789751604543522),(808,2312442300355490579888528234397719),(809,224852409729034),(810,1824012830304206920),(811,15089887040847405711394),(812,3449143),(813,468418345470132256),(814,3514655),(815,3547451),(816,1040450275608232111),(819,23575750736072334194630666),(820,127008090284239),(821,129205167054999),(823,166029410197518),(824,3449113),(825,123157785034785),(827,1121523315238363340),(829,53331615809565),(830,3383583),(832,34760528474056617219178528),(835,1121523315976560841),(836,101167352119471),(837,100948884998028436179247118),(838,1010265461218782099026634604569),(839,1769969634775760968),(840,71032915316054894205812850),(841,8670811983992618975386),(842,421967084667289578646179748031015021772834),(843,916141522391061676920597569591),(844,3186987),(847,3350827),(848,2213825487468602114080),(850,463901001343385614),(851,30790016974870),(852,3547439),(853,3186995),(854,8782565635006407006921444039057430),(855,1013430876934242385),(856,313097000129772387317707711285432796053535),(857,11437373169657520209951),(858,247723820377620494),(860,26297162157928486757777430),(861,3547447),(863,97020540212110691964248095),(864,1751932692922097691),(866,32989308665882),(867,10551929453568162258970),(871,8634062633025789968498),(872,1445708812874547232),(873,3547457),(874,121510330515570),(875,10551893412126692425739),(876,8265123232001669980187),(877,1837523630058872904),(878,3219787),(879,1747451636638908488),(880,1837523629186318408),(881,3318087),(882,179772432990218),(883,396364600662482975),(885,11677425696),(886,32439284269081),(887,27506272499040244306853919),(888,2028453909628634261218054658916386),(890,8523328116583991533599),(891,1661872248266997774),(893,1585320400987529296),(894,3514703),(896,32156849903345164946041927235266101777245533372447),(897,103915862761628),(899,30225064149929771279728650),(900,416),(901,1058466873409683661),(902,1657383493724545103),(903,3514711),(904,1364706691409035286),(907,1058448728715903022),(909,428),(910,3514715),(911,424),(912,247617025508246573941046968348),(913,118209782366254),(914,2150183024433192946639856491315210),(917,24696889392),(918,6714970653592272502815),(920,3948067152569081397327),(923,1121523315909517519),(924,827043686533867342118183862342),(925,3481959),(928,15033565217),(930,123616613109214510414315552),(931,123624987840968476691021842),(932,3416427),(933,3481963),(934,557107777653434323411017146399),(935,3800277003004343951382),(936,202317321011280),(939,7181303856),(940,2031840),(943,127005405601937),(944,19109822904841900322993826641530314778),(945,3449203),(946,119861197004915),(947,109416420787301503696896074),(948,4317051569790144544820),(950,118211392749614),(951,1053945129088696474),(952,17594266632214),(953,486432744248049696),(955,15100739608),(956,13356496664934795034666),(957,8265123183070919524382),(958,114363102470286),(959,1504253408134668358),(960,8670983144970466771151),(961,3925385819705525377156455075451391926396510235),(962,12322888965331752706122),(963,1441182120482701337),(964,55497419007053436558229603100800909382),(965,123709756661965),(969,1017933926738837618),(970,1121520566325100658),(973,126034722989373092901904415),(975,1121523315976298665),(978,126454307012669),(979,7600878292668978028559),(982,1117005966949474319),(987,12618090910408166268950),(990,977399330868158510),(992,7181451306),(996,1117005969499742240),(999,560804450366627142983301811862085168267274),(1000,1117021912754938010),(1002,1013393482733314071),(1003,9187460451637516640371),(1006,936862531476611143),(1008,136351992635535),(1009,3984933617466851196945),(1011,6368924221690545846916723656425482),(1012,58488060295680909584238072413102014489),(1015,4665494005707380626330798604795936),(1018,7933054828629254611086),(1021,282276625233717865230715060255),(1027,79168595558430),(1030,247611886318976961277103169551),(1032,122414291183437625738649622),(1036,53330340937759),(1039,3579078221300412710943),(1044,968376186748395635),(1045,1612415116274950179),(1046,968374536943583247),(1047,8486430071511235362848),(1048,13208337187768711716937),(1049,53332220182560),(1050,10469253151),(1051,32156760381857084277719860748284177368150375129111),(1052,8375664079363223412878),(1053,129208120172658),(1054,12765561280206480253002),(1055,355810211233259546),(1056,1121520566459342962),(1058,1040455773166624921),(1060,1017933376915914866),(1064,8670811987840976789619),(1067,1035907085977788447),(1069,8782565638935489725668479102959648),(1071,7896044216647773003834),(1075,517946396431867929),(1078,360331405596942367),(1081,1666456670857748530),(1082,579421831557859770564293869599),(1083,4021768550023289962530),(1084,1824007879146070043),(1085,1842004685469507611),(1086,2140029502325308669962),(1087,1824012831176761416),(1088,1414180314733232159),(1089,50180385232885341968731617219062284306),(1094,14942074387581001416719),(1097,2028377149487147582856308617043978),(1100,27202970916779489044348938),(1102,120410952581209),(1103,1062978720179241074),(1105,981902930159788147),(1109,164379270201354),(1112,106393552768328250715398176),(1115,16616546745664767841152858179516882954),(1118,1017928977057505394),(1121,1017933926604423282),(1123,247611886318976968973818789919),(1124,1117016966630621298),(1125,842273746773524594),(1127,30226429398166602210934808),(1129,15052993577442018517068),(1131,30226724537062931430776866),(1133,1058473471284658290),(1135,8276094658304262991257186722897949),(1136,30226724577590380878692386),(1137,1504255607157899334),(1139,113813011112078),(1140,3383655),(1141,124259109585010),(1142,981897974974726225),(1143,113810863341614),(1144,1441237645819904030),(1146,648571678829576222),(1147,932357836364963985),(1149,1008892083806928926),(1150,8338914727845095194738),(1151,4243228573493239406624),(1153,990912328974418034),(1154,1058472919716937842),(1155,1585320401054597151),(1156,8486484160886587252763),(1157,30226244885683268952932362),(1158,3959832618),(1159,7181500496),(1160,1121520564580032626),(1161,517972787932479526),(1162,4206339588945447501856),(1163,579423642437764449435606335520),(1164,29319698112917294823981078),(1165,32989308600346),(1166,1117016964818419826),(1167,7342497225312352008643822783447050),(1168,7785513052),(1169,1035907085978312785),(1170,79171347423262),(1171,986406529787338927),(1172,517972787999858726),(1174,1058466873409683663),(1176,8634085095491206864928),(1177,990912328974811250),(1178,30224916589484681816432654),(1179,579421829049035024193309392928),(1180,1008926170479550494),(1183,3547423),(1184,124806650757288),(1185,1058448728514674830),(1186,11142297321521979711530),(1187,39050656710839843859278064548795645983),(1188,846779546565165170),(1189,175925618925600),(1190,34760196392147388622708762),(1191,14508844018487257410486286),(1192,1058472919582457970),(1193,15638143153),(1194,842269347316768798),(1195,31738066301526758991953954),(1197,3959808032),(1198,23575750776613527068213263),(1199,127008090284185),(1200,10551947470165694996494),(1201,4206294548001371447310),(1202,102816619053134),(1203,874015892652067958760598134798),(1204,247611886318976961277103169558),(1205,927841585306673206),(1206,127558852591791),(1207,30512035821975053840924863109280808301809214152731),(1209,175925820325936),(1210,12282306713),(1211,8043708210992151748640),(1212,534846318737317434148089176200),(1213,16644243489),(1214,129208187412594),(1215,1044962122311065775),(1216,26391433527334),(1217,8265069172313534234654),(1218,1585320401255989280),(1219,3514721),(1220,2028369720335754596056372753874959),(1221,8633913996089970049056),(1222,3481935),(1223,463901001410535438),(1224,127008761372847),(1225,3383643),(1226,120411020517490),(1227,3416379),(1228,3579078225698459222047),(1229,127007486197935),(1230,569520124632220564321810636822),(1231,8523382168583667310797),(1232,3481903),(1233,2213825487468333629454),(1234,65289927079803383096459400),(1235,282282973902249921840582918178),(1236,247617327739620395210714185762),(1237,3383607),(1238,238048294338592),(1239,41210733333606985836456982055550705686),(1242,1630361895557619791),(1243,842274297670320242),(1244,3449175),(1245,74962034734607802572284018),(1246,436899196801646618),(1247,1040432131183337622),(1248,4206335084794386464778),(1249,3416445),(1250,1121496924475826326),(1251,93694961001327506592374815),(1253,1017933376915390515),(1254,355801964828868625),(1255,1121511768487010418),(1256,436899197472727065),(1257,4026916896),(1258,777494657023771288320912875551),(1259,3689704624953277808671),(1260,1022603762376443580140264611857),(1262,3416411),(1263,127005874413600),(1265,1044962120432017583),(1266,7785504860),(1268,1121520564311597170),(1269,128653330300989),(1270,117659959230487),(1271,127008090218582),(1272,199018785882154),(1275,1053905541636317214),(1276,6936818044912748806259),(1277,8634112177563386011744),(1278,8670987648570161209459),(1279,116560246309013),(1282,13356496605560697380894),(1283,9187518983037898793074),(1285,1117016964952678514),(1286,3481969),(1287,123159933321309),(1288,15906513068),(1290,3383659),(1291,127007553347726),(1292,842273747041992818),(1293,120410080493651),(1294,1053962173465280654),(1296,1053962723422486682),(1297,8486484158686758821927),(1299,113812741693455),(1300,102816753819802),(1304,8634062632476034154611),(1305,1053944579131490446),(1306,136349642858551),(1308,199018786078794),(1309,13208332681418425950255),(1310,1058466322848465038),(1312,8265118744350733107257),(1313,96218408665131),(1314,846779546565034098),(1317,287),(1320,856725237389638826925274415130),(1321,96218677321870),(1323,7505070978810781986970028349177906),(1326,1058466323049865370),(1327,208914390679612),(1328,53332219789341),(1330,842273197286178931),(1332,3449191),(1333,1121516718168154226),(1334,12617969311018801094687),(1337,14430126247),(1339,8634112118189757710366),(1340,118761685573782),(1342,120410617782426),(1343,102816619290738),(1345,53332220174368),(1348,127558852665510),(1350,109413957820530),(1351,1914056233065988110),(1352,355810211233259542),(1353,986405979695562867),(1354,8523287577596651708530),(1355,1558298803491651610),(1357,8486186851289478258712),(1358,409860003831472150),(1359,3023201),(1361,70729097265501268822294642),(1364,6715263390866586460175),(1367,8338910223695779127410),(1369,10551893420373096783894),(1370,32039412254177977467813898),(1372,53332421525578),(1373,120410952818802),(1378,1950152650922614810),(1379,247615514129579597174357114890),(1380,6899906540717217112215),(1384,1040449725517127830),(1386,1116992773346951200),(1387,96768432914478),(1388,53332421574688),(1389,70729761325728686972256298),(1390,70730646877534465519370282),(1391,69521277926230652866912298),(1393,70730646787462470421659686),(1394,1657384043413250121),(1398,13577812523738846330910),(1399,911156513674562002119505051682),(1404,1711543786435682336),(1405,7870322672225898957079418149060642),(1409,102266795655222),(1410,96768164479022),(1411,113259361976353),(1412,96766553079847),(1413,8265069188805604884512),(1416,819734300978495519),(1417,15571149026),(1418,9529860139),(1419,1842027227269890082),(1420,436896997979717657),(1422,32342566095827116572925966),(1423,14497276114),(1426,1121523315976364201),(1427,10551893412126692392977),(1428,13960339658),(1429,53332488683599),(1432,118211594543306),(1433,1657384043010449455),(1435,468418345671458848),(1444,111829918476946136319320103),(1445,1058459725644292241),(1447,102816485294234),(1448,644071375254192175),(1449,8043600154838469697559),(1450,129207784677578),(1452,129207784538314),(1454,1504255607157899278),(1455,2028466291749552967052931537059858),(1456,31737512876698645807292456),(1459,1058449279075868826),(1462,175925820325920),(1465,3959816224),(1469,1396214294534086694),(1476,1121523315976626377),(1477,14905419605058649391138),(1480,100953275899617767240359950),(1483,128654740144299),(1485,1612398074918617126),(1488,1040432681274703918),(1489,7564079388915934544008),(1490,118207567044679),(1493,31738066224962816010682402),(1494,262473514573395310948597170186),(1496,1441278886632980512),(1497,127008090284215),(1499,127008761258150),(1500,1855536377958367264),(1501,53332488618016),(1502,127008090284182),(1505,34760565381070958293868591),(1507,3758489632),(1509,4243215057748501389391),(1513,128657893728352),(1516,262473513392659557448776220682),(1517,12986944727088460570656),(1518,118761685901393),(1519,1121530463204868153),(1522,12618090908207934595091),(1525,8670987640872774353070),(1526,109413152407694),(1527,175925820260384),(1529,1711418441371975729),(1530,1585320401323024416),(1531,247605539200129040543652315146),(1535,75263602025646816876478609),(1536,129758144053347),(1537,1062978719843696715),(1538,8670987648019868377263),(1540,113259898847265),(1542,130306826453197),(1546,1121523865060548665),(1551,59485062437019639940397353020015870024),(1552,1842027226665984034),(1553,10551929453568162258958),(1555,114363101986891),(1559,10551947455322220896270),(1561,9187446931491174793366),(1563,11031603344631304355874),(1564,175934545469472),(1567,118211460325521),(1568,11437499272096421175334),(1570,1058470169796755610),(1571,118761685827751),(1572,15503999119),(1574,1121523865061097589),(1575,113808983597131),(1577,8486511180284925698087),(1580,916146359274931756155043266610),(1581,129207784546474),(1582,79170139185167),(1583,113259361722383),(1587,123155772080189),(1593,8634085116382599127127),(1595,31738066224965565326655522),(1597,837768498281513018),(1598,11812593834),(1600,98967590600734),(1601,100617260753049),(1616,103371644007166285533864018),(1617,8634112154473641828406),(1619,17044175241230),(1620,15704367134),(1622,127008761053359),(1623,96768768680081),(1624,842272098110021662),(1626,96218677321873),(1633,1035941169831927838),(1634,990912328639144093),(1635,136355079987368),(1637,119853277749278),(1638,8634112156672665083962),(1639,29319808793396580555415574),(1640,14905446625006609326090),(1641,7969961814928823419033),(1642,129208119345182),(1644,1053962173465305230),(1645,53199119357155449502834830),(1646,927841582420713487),(1647,75263159357832243644145800),(1648,120410617364573),(1649,13208386729564038815782),(1650,108202698242195238399959087),(1651,96768767614991),(1652,7181402172),(1653,3948040131520535953440),(1655,8707921672960638042284),(1656,123159127916625),(1658,129207784276138),(1661,13355924648408021327914),(1665,369),(1669,123313975794438577060413468),(1670,247606446115881703097323814922),(1672,7859263338288086687922),(1675,7453326878976280207414),(1676,517963990832963606),(1678,990912328102273181),(1679,208914390679581),(1683,11878760480),(1686,127558852731046),(1687,12683968544),(1688,12349530255),(1690,175925014822941),(1691,129207784317098),(1692,1040432681274720431),(1693,66194370657973198062354454),(1696,129207314809039),(1697,127001244287006),(1698,11437499272096421175318),(1699,8375664084311025746090),(1700,247724369865023502),(1702,1053941280395296874),(1703,927840490828922958),(1704,8486430115490425069607),(1707,8265123242997524987979),(1711,69518842685763405895426071),(1712,1008905284121591904),(1713,1035926881885814886),(1714,747805852612901954708832616486),(1715,32342123373969347006685210),(1716,1117019163639275559),(1717,100949106358957323512569887),(1718,11437373169657520111647),(1720,175925887361056),(1723,11437373171306787553299),(1725,4026990624),(1726,1008919572671488015),(1727,23878056036510077672480790),(1730,65889777844154731103141898),(1731,96768768680078),(1735,101167352111254),(1737,202317321011248),(1739,136904701304985),(1741,108211921663782136115421222),(1742,129207784399023),(1747,127007553347729),(1749,127008761307311),(1750,1414224295198384181),(1751,3800385095994014294027),(1752,1040455772025577647),(1753,7895909108658951815200),(1757,9150625516330956480680),(1758,6369414462570566893675908771987500),(1759,1040432681274704047),(1760,111829881547431942942285874),(1762,517964540790104090),(1764,12765664862997775466522),(1766,15033663521),(1768,101167352037399),(1770,13577857603715317104687),(1774,1117021358166696035),(1776,113260167282749),(1777,108202661326189092844003375),(1778,117269494108169190139822114),(1783,8265123183072328810526),(1786,136351656902713),(1788,936862535234707471),(1789,93469629595694),(1791,127008761258153),(1792,12618469225971206258775),(1794,12765664863547799822362),(1795,123159932805150),(1796,85214298890262),(1797,3984933619667954950176),(1798,981863890114289680),(1800,371),(1802,8043744286519219970071),(1803,10551893420373029634070),(1804,1468229559589126215),(1810,1445673074652561430),(1812,6979977264),(1815,166029410254886),(1816,517967289569173578),(1818,851283145185796126),(1819,128656685768782),(1821,75263491412736369298186390),(1822,1121498023584800798),(1823,111829881506892948957519927),(1825,1053962166686457949),(1827,936862535504150543),(1828,127008761233577),(1829,284756435391235138336973930506),(1832,108203104088588605979025455),(1834,927843781712404495),(1838,981883686357368922),(1842,927827291655610446),(1844,14020579451587936239676),(1846,8670987648569691291822),(1850,47834259308566),(1852,7785504828),(1856,202317388120111),(1860,202317320953873),(1861,202317387923503),(1862,3758481440),(1863,981897974974750798),(1864,1040455771018895529),(1868,891791900586811473),(1869,8634085150470546735193),(1872,2031713),(1875,123159127375905),(1878,522480784801194034),(1879,203417369329699),(1882,120410617757789),(1885,113256207884318),(1897,166029410222094),(1900,413),(1902,126039150752886889338339354),(1903,14497276047),(1904,11806974655894640771104),(1905,936862535235526801),(1908,128657893703713),(1910,175925887434799),(1911,1873550777474736160),(1913,53332488683552),(1915,1585320401322639377),(1917,1585320401054588960),(1918,123159932780577),(1919,127007485976746),(1920,11807033199947459985440),(1921,4026925088),(1924,486447589735653418),(1926,8670960626971792859293),(1927,53332421509152),(1932,7248511035),(1934,12175256457150223441930),(1936,53331682918429),(1937,4026794001),(1938,463919145969901590),(1943,3221479453),(1945,1504313882482171974),(1947,517946396431958042),(1948,1116971875579453455),(1950,1558361475654434842),(1951,846853145309220564801958363154),(1953,391843406298734606),(1954,409860003831472142),(1959,1058466322848489614),(1960,113811266068649),(1963,12322780866295170981919),(1965,11141234737),(1966,58830382293040),(1968,15033630753),(1970,13577857593819712462878),(1972,202317320814639),(1973,1008926168667389982),(1977,97318390079534),(1980,8523413677836462317741),(1981,136901412257846),(1989,126458870415393),(1990,1558361475721682970),(1991,842268247806033966),(1997,8634085152673193787434),(2000,8265132240304329556001),(2002,15089887043596923052066),(2003,9664077854),(2006,13577857593819712462896),(2009,1035927976699158551),(2010,1008903635055517729),(2014,52174349017582079009859655311515041832),(2018,1843230),(2020,12322906976431257542670),(2021,16617195862012035674647215643683971087),(2024,981863889644036127),(2025,128104447197230),(2026,129205167063086),(2031,1630361895557537869),(2032,1612345298024603689),(2036,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f420e849506a1 0x4642738427087a 0x242118129019a 0x45c3d7408f8a1a) (w 0x118c02f812912f6 0x3cfa000c0010272 0x54438286f91372 0x46408d80d510f6)) (q (w 0x17e00484230696 0x49e354866f0421 0x229c426880d1e89 0x218c40e88b51112) (w 0xb6e0e9817284b7 0x2ec219dcd0303e9 0x217474782ff0d7e 0x229a19fc8ed0806))) (q (q (w 0xe8e431888908e6 0xb6a192c23b0649 0x21ac6df821f058a 0x167c2f68751044e) (w 0x218210fc1910b2a 0x1b245d88f0f05fe 0xe8c19f82db9db2 0x217412a8880867f)) (q (w 0x23b432084030cbe 0x3c3c43043b792d6 0x12344c98f8c87cb 0x150404d80470e4e) (w 0x13d466784590846 0xe72200c0dd1332 0x35ec11d8237056e 0x206c4258459118e)))) (q (q (q (w 0xf9419d82ff0802 0x221c17f8400873b 0x96c1db83e5073a 0x100c42e433f867e) (w 0x82e476820b073b 0xdac1b987510e71 0xb6a1dbc6dd0d1e 0x25da105c3a30416)) (q (w 0xb6e476839d103e 0x3c3a192c2b90649 0x206c4b442db85b6 0x24da1d1c8611152) (w 0x22a440d83a30986 0xb6c44388611096 0x245a1d1c20b067e 0x229c4268a9d0986))) (q (q (w 0xe8c431881d116a 0x542105c33f0416 0xe7478741518dfa 0xe8c06e813a8747) (w 0xc2419486468803 0x2eec1c9865d0362 0xe74435871b1066 0x10ae432881510ba)) (q (w 0x14dc32988d30a51 0x13c401980a7076a 0x3fa454e8f45137a 0x16ac1d180dd08ea) (w 0x3abc38d871d0e1e 0xed621780fd0ec6 0x234c41783490a51 0xcc05386530dc2))))) (q (q (q (q (w 0x2a747a289bd09e2 0x10ac06e84751fd2 0x1d8c3128eaf076a 0x1c6c07e870f0e3a) (w 0x82c2008423085e 0x14941b58746876b 0x36406a87e90942 0x17dc11d82370e26)) (q (w 0x2dcc5b6861b076e 0x1144454881b05fe 0x1c6c37e88331776 0x1b242d587010b56) (w 0x1bf476c87530e4e 0x100640d871b0e1e 0x39e45b685951829 0xe5a215c2ff121e))) (q (q (w 0x22ba1cbc4230932 0x1b2424a84010856 0x23b44438ed91066 0x82c1da8861115a) (w 0x20b44b143b58002 0x2fbc3cd86ca8803 0x1004033823305fe 0x10044cc84228803)) (q (w 0x1a221d1c3b50746 0x2fbc5b68227056a 0x9840098c328803 0x5420c7c0b5031e) (w 0x17dc1a580a7023e 0x108c1c282ff0e36 0x19c43085ab031e 0x206c454888713ae)))) (q (q (q (w 0x24544304151915a 0x544457881b1152 0x82c1da83a30002 0x1b641ad886282a3) (w 0xe741f2415182a2 0x38544068b90831f 0x25a424a86fd0136 0x221c42588330e36)) (q (w 0xb6c40d88a911da 0x54412d8151031e 0x82e0ca8d2c82a3 0x1cbc48384951765) (w 0x20a403382330422 0x19a12dc81510ca 0xe7412d8e551052 0x87c1a186f684b7))) (q (q (w 0x1d7210fc97f1b62 0x8461198f690422 0x111442f82cf00cd 0x96e1ce825b1066) (w 0x27a40338f7918f5 0x21742ae8b25128e 0x18ac00b89e284c3 0xee43028d39137e)) (q (w 0x21740c88649043e 0x87e000839d04c2 0x87c0338e550421 0xe7412d826110d6) (w 0x5440008865102a 0x87e5aa84e88423 0x84212dc233166d 0x184c46b421193be)))))) (q (q (q (q (q (w 0x205c48a426189fa 0x17da167c8911116 0x230417f83e1023e 0xb6e07e8a691056) (w 0xe5a1adc8d307fd 0x1bf43878a691052 0x3f403384510e4e 0x2eec4198ed90e36)) (q (w 0x1324434839d088a 0x20a40aa8066872f 0x5560a88211072e 0xe8e38d86fd0d15) (w 0x8e41ad43b585b6 0x14432982ff0c36 0x1c9c1a58be50746 0x1c6c3878ed90eea))) (q (q (w 0x3f4534882b076a 0x5441cb81550846 0x2743b841558422 0xbe417d850702ca) (w 0x274c3df804f057e 0x19c05980811d1a 0x205c44580011052 0x27642e8ed90d92)) (q (w 0xd242cb840d06ed 0x140436d801d11a6 0x2dcc2c582190476 0x284360887b0cc6) (w 0x222c44785450246 0x197407e881710ba 0x354333401d8e36 0xbfc2c585f701b2)))) (q (q (q (w 0x217440b8207003a 0x8440aa809d0846 0x760aa885d0dd6 0x54400e889d1505) (w 0x29c3a388d2813b 0x20dc54140a18efe 0x21a41ce834b0006 0x1bf476c872710ca)) (q (w 0x3f4534882b0e36 0xd2c05080028167 0x2a0c5fa81f505b6 0x20ac05983a30806) (w 0x1bf4534809d0846 0x1c6c07e87270ea6 0x7410884c91db2 0x34c4110409d82a2))) (q (q (w 0x19c15a885b0376 0x256c5b68227046e 0x190436482ff16e6 0x274445885d1db2) (w 0x19a00ec291003a 0x3b6436489d70802 0x222445a881d10c6 0x39c3b8401d803a)) (q (w 0x392c1fd88de813b 0x39d402881fd0ca6 0x308c363849917ca 0x210c358834b0156) (w 0x219440a886910ba 0x1c3c32e8ed90e4e 0x231434040a18e36 0xbfc11c83e081cf))))) (q (q (q (q (w 0x55676c87750156 0x2f9443d86d70ca5 0x1ac41a5861b11a6 0x20ac0aa8853109e) (w 0x1c3c32e8ed90e4e 0x7f607e8a690e36 0x3b643a981ef1e05 0x8f44ec84a883df)) (q (w 0x203443d81228423 0x1802110c71b0cba 0x2b1215fc1330b3a 0x1f642e1872f019e) (w 0x13bc08a83d317ea 0x290c2e740cf908e 0x2ef404d801500b6 0xe9406784e9019a))) (q (q (w 0xbfc58f8439057e 0x11c4b582110f2e 0x15dc42188471026 0xdcc0ce405b8ac6) (w 0x96c119832d1346 0x33e17f847100aa 0x33c033805b1321 0x211c421881312d6)) (q (w 0x400e857702a2 0x19c113875e80b7 0x11143cc81ef019f 0x30c2bb8815073a) (w 0x161c5ef81ec8187 0x456246848b0136 0x8c428b83a51d69 0x183c2138115092a)))) (q (q (q (w 0x1c9c12a85fb0bfe 0x154c07e87631db2 0x30c42e41158ac6 0x264403340c3822a) (w 0x5440618445022b 0x23fa061c05b0002 0x39a0cec5ab0676 0x3b6436489d70856)) (q (w 0x208a108c33b0806 0x96e0ae81610f82 0x2a0c12d84950421 0x402d80c3033a) (w 0x12d446b842a8187 0x2db427e87bf056e 0x219c47f821916e6 0x30c445885d102e))) (q (q (w 0x402d8ed90d92 0xf8430d82a280b7 0x210c409813f12d6 0x3b643938847109e) (w 0x234a061c71b0dfa 0x186c0f7809d1f4a 0x219440a839d0cf6 0x2760558ed90e4e)) (q (w 0x274144815b02a9 0x2ac2eb80fd0cb2 0x676791866682ab 0x256c108c0d505fe) (w 0xbc0aa885d102e 0x19740618c230d8e 0x15dc02d84230e36 0x16e00e81510992))))))) (q (q (q (q (q (q (w 0xd9c36280cd02e1 0x215416084a104a2 0x8dc35e87130fd2 0x67c21587d909de) (w 0x2dcc30d84fd076e 0x25ac17f867b0432 0x204c023813f1606 0x1324423884f1086)) (q (w 0x3b643a987270d92 0x946238871b0dfa 0x172404f8ae5119d 0x138406685bf0ee2) (w 0x3b643a98b1f02e2 0x233a0b8c49508e2 0x21aa151c4510b72 0xd9c2cb890f02e2))) (q (q (w 0x1f6c27784510546 0x19ec30d832517ea 0x20544348b0b073a 0x3b6439386c910ca) (w 0x5c62b0825108e2 0x3b64364842b11fd 0xcec15fca83092a 0x5c612881710806)) (q (w 0x8645b983250b65 0x222c42e881711fe 0x1b241288171111e 0x8420b8ced90ea6) (w 0x1b1c40b8d51005e 0x30c0fe82891846 0x19640b884230142 0x16c38d80fd0cba)))) (q (q (q (w 0x16e00e81510002 0x29f404f80cd1231 0x125425a82310f76 0x51c21f839d132a) (w 0x96c0fa880c8143 0x10fc76c87530772 0x157405082cf0aba 0x740a8814711fa)) (q (w 0x108a050c00100b6 0x57413540c38186 0x151404e81f5101a 0x27676c87530156) (w 0x2dcc10c8fa503f5 0x222c42e881703da 0x1c6c393870f013a 0x30c05584051db2))) (q (q (w 0x13242bb80a10846 0x30a04ec01d02a2 0x56c0bf40a1828e 0x261447640c38336) (w 0x2b643e2417f898e 0x7b624a84b516a6 0x1234248843906b1 0x35406182a083fb)) (q (w 0x20ca061c2551a8a 0x84637a8545144e 0x1145a989610f75 0x108c3348341096a) (w 0x94604d80ab013e 0x15dc33484a7070d 0xb061b3813284d7 0x1c6c2a2865d04a1))))) (q (q (q (q (w 0x38ec0f880c8859f 0x164c00a800b0022 0xad400a80c883e3 0x2edc0158175053e) (w 0x15741d2840f0266 0x17fc2758a5e802b 0x28e416f82dd0716 0x3344298ca30552)) (q (w 0xb7e5f683f685b7 0x22413c85990e0d 0xb8c2ff85fb063e 0x197c07e876314d2) (w 0x16ea171c09b0c82 0xf5c52f84350a02 0x17fc0e082dd089e 0x9542aa82a918b2))) (q (q (w 0x3f43b186590eea 0x35406c87090e92 0x2b9406e88a91036 0x35676c87530b96) (w 0x3bca16ec13b1159 0xb8c24a81ed0816 0x78c0e485fb0ada 0x116412a8f370aaa)) (q (w 0x1dc404f80fd0ec6 0x7b609d88868393 0x4ca0b0c1611381 0xa82171cf4f0af6) (w 0x3f432c854519ce 0x109c27780a2863f 0x3bdc1b684fe8147 0x194c44c8ae319c6)))) (q (q (q (w 0x28cc12b81750cce 0x205443284c9043a 0x3f45348ed90e4e 0x1146668243040e) (w 0xf6c434886b0a8a 0x2184059831a843b 0x2a0c5fa878309de 0x1c9c40a886510ba)) (q (w 0x1c6c37e865d1db2 0x1b941a640b3819a 0x1f2121c0ab014a 0x19641508257049e) (w 0x9bc12e431b81fa 0xe44563835284bb 0x172c54b84f515ca 0x1c6c38e8ed90ea6))) (q (q (w 0x97612e829e84df 0xcb624684b510dd 0xcb421f856f031d 0xdd4434816b0f32) (w 0x27c3dd80ab0846 0xa8204fc09b1086 0x976017817b04ba 0xd40f0864d19a1)) (q (w 0x29408f86a5131e 0x48c01b8b5c865b 0x974092433b80a2 0x97649f86bb0242) (w 0x15e02b864b0cc9 0x1e621a4c05d1479 0x1e421a6c8610b5a 0x24ca1acc8010b5a)))))) (q (q (q (q (q (w 0xd9e4cf83a1079a 0x2fd41a581f508a9 0xdd624c84970806 0x108a1bbcebb1bdd) (w 0x2a0a1c3c8b106ea 0x35dc0b0439786ea 0x16ac0bd8de31b5e 0x3f453486410d76)) (q (w 0xe8e3eb826a873b 0x300a1dac5570bfd 0x74c03343b78b92 0x75e0eb806683a7) (w 0x19a030c06100cd 0x61403341938326 0xf364b68066830b 0x19a0ecc20703b1))) (q (q (w 0x86c03341918322 0x61e0c380668437 0x19a120c24100cd 0x294c03343d391ee) (w 0xfee1038bea87c3 0x19a1ffcb4b00cd 0x32d403344019072 0x10e663e8066886b)) (q (w 0x19a222cc0500cd 0x250c033444f9906 0x118e658806688ab 0x19a239cd1700cd) (w 0x361c033447592fe 0x129e6a380668943 0x19a254c20719dd 0x81c73644c79b76)))) (q (q (q (w 0x121e24380668997 0x1dba271c79f00cd 0x1d7c03344eb840e 0x13fe330806689e3) (w 0x19a283c60100cd 0x2d9c03345259b1e 0x14c656480668a53 0x19a2a0c207172d)) (q (w 0x249c03345579dfe 0x15ee7a880668adf 0x2a8a2d6c95500cd 0x32bc0334207840e) (w 0x16e665680668b67 0x19a2ddcd9d00cd 0x19ac03345cf8d26 0x17d63e880668baf))) (q (q (w 0x19a0f4c1e900cd 0x1f84033427d84fa 0xcce19980668bef 0x19a0a0c14100cd) (w 0x180c03346019b56 0x6ce0d980668c07 0x19a01dc03b00cd 0x87403346499f6a)) (q (w 0xc7e18f8066843b 0x19a325cee300cd 0xb7c03346619336 0x8fe11f806685bf) (w 0x108a033c32b00cd 0x21cc496432b8012 0x6d413346638996 0x1572331c663074e))))) (q (q (q (q (w 0x27ba332c5531c7e 0xb8a24dc4950936 0x4407466b8786 0x1a160ba8dfa8cdf) (w 0x218424c80d709e5 0xbc02285750b5e 0x1b1c61180ab019a 0x205443287f910c6)) (q (w 0x190449f8ed90e4e 0x3202279c42307b6 0x1c92166c2cd17fe 0x21a44c789450062) (w 0x159c2fd4689902a 0x21c45545678ada 0xc40ae81e3039e 0x2514620829b053e))) (q (q (w 0x8cc776817b131e 0xc9415b86888adb 0x2194746823313a6 0x19043548ed90d92) (w 0x1fd422488d68d13 0x5041ff807907ca 0x2f1c09683070f32 0x4b643288151032)) (q (w 0x2184208840900b1 0x334017857507ca 0xa5c2a28771008a 0x1661ed88150b56) (w 0x160c2fe85951899 0x12442468343084e 0x190435d82a10136 0x233a2c1c0fd14d2)))) (q (q (q (w 0xffc3fa8ad90892 0xd34430840d0812 0x114066857507ca 0x160c14a85450ee2) (w 0xaec3dd84b500b2 0x13cc238812d056a 0x218c43287f900b6 0x21a4337871b130e)) (q (w 0x4b62b3868080b3 0x9542d580fd0ec6 0x1a2202cc0590893 0x1662d5805912b6) (w 0x2ae478c81bb076d 0x3744018e07121a 0xcac77e842f0962 0x13bc7d040dd84aa))) (q (q (w 0x8042e482031e32 0x11640dd80cd0b82 0x19cc12a82ff121a 0xed202cc0590ac2) (w 0x191c100c7350866 0x162101c6570c9e 0x191a02cc66f0c86 0xed657d8d77080e)) (q (w 0x19740a083bd0845 0xe2c41e41418e36 0x2be41f9833110ee 0x13d41fc840d0812) (w 0x218403c8f0f15b2 0x205402c8141069a 0x1c6c4c3871d10ca 0x3b6436483250eea)))))))) (q (q (q (q (q (q (q (w 0x1b1c45884228283 0x50442e80b3031e 0x1fe438d865d130e 0x1512059c05910c6) (w 0xd2204bc589012e 0x25c40485ef1736 0xadc7de8293052a 0x2dcc5b68239033e)) (q (w 0x16ac1e7855305fe 0x197c76c87750d92 0x25e07e8a690c82 0x15142c4802f0339) (w 0x3b643648b6d05fe 0x6763bd88028283 0x57c14a82530282 0x8e40cf82b71f7a))) (q (q (w 0x25c17f8b7316da 0x1b2405985ab07b6 0x190432f8ed90eea 0x162c4b48666812f) (w 0x3642a287750472 0x3b643648b6d0b12 0x94c14a815f05fe 0x190432f82b71f7a)) (q (w 0x1b245b68b73033e 0xbfc76c87750472 0x22c40fd84228283 0x200c3fe8c210432) (w 0x3ef40af82950282 0x2db411c819f056e 0x1b242d582ff16e6 0x197c76c87750e4e)))) (q (q (q (w 0x50638d870f0c82 0x5440afc3771005 0x16404b8141052b 0x11405140978166) (w 0xe9c2ba8a5d09d2 0x1fe404f825c8147 0x1ec02c829110d2 0x25c4ad80970c82)) (q (w 0x19aa04bc66f0c86 0x257204fc74100f2 0x2204653891b04a6 0x207440180ab0db2) (w 0x2ce17f86410cbe 0x104305801f12f1 0x1484307823f059a 0xc5c17f80b3027a))) (q (q (w 0x3bf403280790786 0xa0c33987411ec2 0xf6c19581290cde 0xa4402c8097013e) (w 0x3c642e98788813f 0x1bec29785390932 0xcac1a5813d1d76 0x1c8438582c08167)) (q (w 0x18ec31e85d309de 0x8e4264860f0c2e 0x92c02f86c48283 0x109c22581410c16) (w 0x200c05586e71cea 0x132417f82390166 0x3b643ba87270b56 0x3b438d870f0dfa))))) (q (q (q (q (w 0x20ac7c5834b0506 0xcac07e8a691d4e 0x170c6d6876880bf 0xe2c1c685c90932) (w 0x1e1478c8b2b0df6 0x4f46658ebb0a42 0x197c76c87270656 0xbfc38d86fd0c82)) (q (w 0x1c542cb84a28167 0x10a402886530afe 0x1b9c73a8ca7073e 0x2ac36c88810862) (w 0x17c77e80b31006 0x3a9c05c834b1056 0x1647c586731ec2 0x197c49f80970656))) (q (q (w 0x1c6c38e870f0c82 0x27c33780fd14d2 0xd0c02e83f680a3 0x132c1d385530b0a) (w 0x263c0e1805680bf 0x4f43f982331c5e 0x5ec6bb874100ca 0xae42cd409f8656)) (q (w 0x3bb444081c3037a 0x8e404f88031c5e 0x3a9c02f8efd05fe 0x19cc3a0817b073a) (w 0x25c19580591f16 0x1aa476c87750d92 0x29a4320865f0d76 0x19bc321805101fa)))) (q (q (q (w 0x1b1c06680a280a3 0x17e24c8bac80b3 0x25e4318e3110c1 0xa04fc01f19bd) (w 0x1433a40038156 0x1b1420380a901c2 0x16320865f0d4e 0x10f425d86d508dd)) (q (w 0x56c34a40b38c2e 0x310417d82f90332 0x190435d8d7b178e 0x95407e87630ace) (w 0x14404a880e8173 0x3861d38a92812b 0x1aec32f820912e5 0x19040a0c2ff0da6))) (q (q (w 0x6a60d481728333 0xcfc16780450745 0x6f604a80510522 0x70e07e87630d2d) (w 0x1fe4431815510b9 0x4b20aac0510aee 0x1d8c2d5815504aa 0xf3c264812d81fa)) (q (w 0x95448642098846 0x4540dd82090ce6 0x14467a85dd0952 0x27f41fd81148413) (w 0x8260288209074a 0x3cdc2ff80cd1435 0x94e07e876304aa 0xb06431805b0ff1)))))) (q (q (q (q (q (w 0x109c31785870915 0x17ec2ff82b50c1e 0x1aec2a982551a8a 0xb0407e87630c82) (w 0x26c33b80090412 0x14404a823103fa 0x1fe4339805883fb 0x170c0dd825310c6)) (q (w 0x166320893f074e 0x94a0aac67302a9 0x94e2a981bb0b7a 0x114167c6850541) (w 0xbe64718b5d08f2 0x2ac22c84070185 0xe2c17c880305fe 0x4b475382530b86))) (q (q (w 0x15dc0aa82550bfe 0x197c35d84c900a2 0x1d8c38d86fd0c82 0x1662a9805901fa) (w 0xe9c096c1d90b85 0x1fcc2e98e4a83b3 0x15402983451d16 0xbe65ae88e30806)) (q (w 0xbe440e81130281 0x10cc1c5895b1d4e 0x94c2ff85670b86 0x154c264815504aa) (w 0x190432f8ed90ea6 0x3f43b1871b0dfa 0x108c104805903b2 0x5562ee81fd00b3)))) (q (q (q (w 0x19820ecc6730581 0x7f60288155074a 0x16400482530581 0xe9410485c303fa) (w 0x954160405982aa 0x109c07e87630bfe 0x28446068009133e 0x154c02880590792)) (q (w 0x4b202cc1550412 0x4b602c8155074a 0x17fc12a8b3310b9 0x3b6407e87530ec6) (w 0x244cf842700f6 0x17241e48a11181a 0x154c0288059025a 0x3bf202cc1550412))) (q (q (w 0x112406ec0dd0cca 0x4b607e876300a2 0xfbc1fb80790849 0x183c317859d0b0e) (w 0x154c18b84db0386 0xe2c29185bf0f76 0x218c4308097085e 0x16438d870f025a)) (q (w 0x14433b84230bba 0x63c4314097812a 0x1640aac449025b 0x374195418f812e) (w 0x14406ec0fd0ec6 0x63c0ec80590387 0x21e42934097812e 0xc2c0b287f904a2))))) (q (q (q (q (w 0xae4369893f0646 0x18e411e872f056e 0x1e6427a834d0822 0x2054432886310c2) (w 0x63e04a80510522 0x16404b83ff0892 0x25e04b83ff0e82 0x5540e1c1c303b1)) (q (w 0xda204bc059012e 0xa4443087f9037a 0xf6c4ad80510aee 0x14406e867282ab) (w 0x4b20aac15501bb 0x25c06e815512b6 0xe9c330405980b2 0x1fe206ec051012f))) (q (q (w 0x63c1ff867706d2 0x1442bb829110c2 0x112406e83db012a 0x35943198b4881bb) (w 0x1aa43b1869915de 0x190407e864f0ea6 0x274c15b82b91db2 0x20544328e8d0466)) (q (w 0x256c02885770b56 0x3740aa84cb0aa6 0x1ce206ec05903be 0x4b637986e106d6) (w 0x374160895b0891 0x3734708866281bb 0x25c33982550e82 0x2bba0c7c05101ba)))) (q (q (q (w 0xae45ec41bd8b92 0x1b140028035056e 0x1fcc40282ff121a 0x50c264832b0b56) (w 0x57410141fd827a 0xae4203856705c2 0x197c3b18319056e 0x7f432080fd0332)) (q (w 0x66612a832b0b56 0xa24359819b1bc9 0x16ac0e688030d32 0x22d440e82550656) (w 0x44c32b82008337 0x66c77682b70572 0x1b2435d865f0ec6 0x190407e86c5006a))) (q (q (w 0x222417f890d1db2 0x9540cc881d116a 0x77c2bb85ab0ce6 0x14406e832b00b2) (w 0x1e456b4113831e 0x1640e987410c92 0x166089815501ba 0x16408981c301b9)) (q (w 0x180202cc0950c86 0x14402c80dd8aba 0x102458b86e08227 0x274c24b84990572) (w 0x108c26687fb1e1e 0x218c43081130ae2 0xf3c261881510ca 0x44e02880590aba))))))) (q (q (q (q (q (q (w 0x350c089895b01b9 0x44e02880590b56 0x22220aac09d10c5 0x151440e88b5101a) (w 0x44c0aa84c3013a 0x14402c85ab1a86 0x1292089c0950c86 0x544a8821f0376)) (q (w 0x164094855d0736 0x190435d829100a2 0x275477e40158226 0xbfc320865f002a) (w 0x350c3a08f610986 0x164004855d0b56 0x190c089867300a2 0x8743634015812a))) (q (q (w 0x24fc43187f90156 0x14621180150c82 0x15bc02082310915 0x19bc02cc76d06c2) (w 0x26a2028c051012b 0x86430981c115ca 0x200c4fb8a771952 0x15540e041139012)) (q (w 0x1b1c06c80c3116e 0x1aec49f80ab1846 0x159c38487490c82 0x44c07e876304aa) (w 0x1d4c364825b064a 0x159c38487491db2 0x39c07e876304aa 0x25421180510227)))) (q (q (q (w 0x11346854051802a 0x3c6411085ff071e 0x2f4c44489fb0ece 0xa440b882fd103a) (w 0x159c26487090e92 0x5407e876304aa 0x186c2cb82a2812b 0x3d9410c8a83064a)) (q (w 0x202440187f30ffa 0x1c9c3648471012a 0x159c3378ed90ea6 0x76407e876304aa) (w 0x25a44444095802a 0x159c02d80ab103a 0x55607e876304aa 0x200c3fe8ebb057d))) (q (q (w 0x39c04a842302aa 0x1440ec82550ace 0x19bc00a80fd0ec6 0x28e403c8c4e80a3) (w 0x21ac431834d07ca 0x1d2476c8727199a 0x25602880150e12 0x96c14880d50391)) (q (w 0x242416e40d5802a 0x220445340d581aa 0x354089842282ab 0x190432f80e702aa) (w 0x25412a8051002a 0xa540288095033a 0x364010405180a2 0x2ac144815b07ae))))) (q (q (q (q (w 0x95419586410d76 0x17cc18e80048043 0x184c01087f305fe 0x38fc38487490382) (w 0x17fc21985670bf6 0x95407e87630aaa 0x19cc6e680ed0656 0x540288ee91f16)) (q (w 0x14611b89568043 0x17ba04ac3071a19 0x190c33740d585fe 0x2172010c0210227) (w 0xf8c1fc804507e2 0x3da476983430716 0x21ac0bd8a3b1472 0x3b643a98869199a))) (q (q (w 0x3f453486410d52 0x8400a87090e92 0x5544ad802082ab 0x63e12a80d282e3) (w 0xbfc0bd83b50655 0x208c46881710282 0x55412a8567031e 0x1aec32f87630042)) (q (w 0x5432080fd0d52 0x1b1c06c80c28043 0x5f440740c38156 0x1e428d878c81b3) (w 0x211413584951482 0x7620a0cb890cd2 0x8400a85630c02 0x63fc80010c86)))) (q (q (q (w 0x224a0aac3730db5 0xbfc4b48237080e 0x27440e88890be6 0x159c320865f0042) (w 0x27607e876304aa 0x2dcc7b280511df5 0x27440187f30ffa 0x1d4c39380210aee)) (q (w 0xae415b80151db2 0x243403c8b1480a3 0x108c06180d516e6 0x158c14880510282) (w 0x24fc76c87270d92 0x39c12a86410d76 0x15dc05c82bb002a 0x190c010800101b2))) (q (q (w 0x19ca000c02101b2 0x132449c40518566 0x17cc18e86b3000a 0x1aec1958e790c26) (w 0x3f43b185670c82 0x57417f8dcd01da 0x547748255121a 0x82000c00100a2)) (q (w 0x404ec64301b2 0xc2c2068c768003 0x274c7b48e81056e 0x205443585cb1296) (w 0x3b643a986c90aee 0x403d80150042 0x107a010c00112b6 0x274010407b82ba)))))) (q (q (q (q (q (w 0x172c1858aee8043 0xacc3398020813b 0x840698ee88173 0x2e412a8001002a) (w 0x54321829c8003 0x114c30a40018002 0x243a010c9e51de6 0x2384206883306e6)) (q (w 0xc1c58b876b0042 0x219440a886308ae 0x3b6436483250566 0x2e6000801510d6) (w 0x2bba061c0a51105 0x3b6415b830b0ea6 0x34e1198e8d13a6 0x1dd447083311de5))) (q (q (w 0x3b6420684090572 0x8cc3ab8e8d13a6 0x14405c40d58b96 0x2e625a866880a3) (w 0x143c25d843d08dd 0x1f9a033c0670c2e 0x96c11b891517b2 0x8e45b986410cbe)) (q (w 0xae415b877505fe 0x36676c86c916da 0x1cd446882931b35 0x308448a84070bc2) (w 0x197c12d80d90b9a 0x2dcc07e8a690c82 0xadc3ba82ff0472 0x476c86c916da)))) (q (q (q (w 0x38da06cc01500a2 0x1eac4198067025a 0x178c72187ed0f9a 0x141427e84f50a02) (w 0x3c8c2e68c21122a 0x1bf45b9825b0432 0x3b643ba82390e36 0x1bb46bd82b705fe)) (q (w 0x36432280150002 0x4498805105fe 0x142033c01500a2 0x12033c06712b6) (w 0x1d5c18e85cd049a 0x172c674853b09ea 0x8e40a1813d04b6 0xcac76c877505fe))) (q (q (w 0x1acc40140059dd2 0x2f4c4d382b7049a 0x1aec002881d116a 0x1441958ee90c82) (w 0x190c03380150002 0x201448a40018cde 0x2512002c80b0fe6 0x194200ac1bf0452)) (q (w 0xa6c14f8307045a 0x3b643648321178e 0x2a22028c6410d76 0x13d410c40678326) (w 0x4421884d1096 0x39e2b083cf01b3 0x39c0a0c0630c89 0xb6c7f0876081cf))))) (q (q (q (q (w 0x1fdc06c8b0305fe 0x328c42a884f1026 0x210c4298ed90eea 0x3f43b18a690002) (w 0x18c07387090e92 0xf4c17140e78c8a 0x3642c583a70f2e 0x43fb884301ce)) (q (w 0x36600080e71316 0x1fdc06c80791621 0x1e8206cc0011086 0x362073c8af1d12) (w 0x39e206cc64500c6 0x2dcc10c842b04c2 0x215476c86c905fe 0x21344278813012e))) (q (q (w 0xda44254097808e 0x11c3fb8669012e 0x19141ed80011086 0x191403180d90aee) (w 0x19dc19a826a812f 0x25c06e898a82e3 0x25e0a0800101b2 0x404b802503d5)) (q (w 0xf5442140978226 0x1fe204bc0970002 0xfe43ee40d992b6 0x77420b83f481bb) (w 0x19bc03180968227 0x5f61988516812f 0x103420489871386 0x17a42e3875b0eaa)))) (q (q (q (w 0x1dd45dc817c831f 0x9cc04e417d8e4e 0x1fdc02d884c813b 0x36f202dc0970002) (w 0x8dc09686570d3e 0x265c22885010476 0x2eec5b98f0f131a 0x100c38f87091066)) (q (w 0x20143fe880305fe 0x25c160801d0fe6 0x542096c05b0b56 0x43fb884d0142) (w 0x1c9c1c340a1812e 0x3b645418a0d131a 0x1ff426485ab0e3e 0xddc66a8809012e))) (q (q (w 0x28404b801d1006 0x17c41f4412d825a 0x256c0ec4151842a 0x3620ccc097025a) (w 0x4b40cc80a1003a 0x1d140aa40d9812e 0x20143f98a83121e 0x33ac3b9823b0806)) (q (w 0x202c1608ca905fe 0x7440187fd0806 0x16e02d809701b2 0x16c05080970039) (w 0x7400287f8803b 0x212a002c05b01b2 0x124c44a401d9e1e 0x19bc321800480b7))))))))) (q (q (q (q (q (q (q (q (w 0x2865028800800b 0x36616580af0a49 0x1400081eb1ec2 0x1e14401412d8cde) (w 0x13b477e41559ad6 0xbfc36280cd09a2 0x26c1258e75084e 0x3d8416582b10556)) (q (w 0x6661c5832b0696 0x3ba42e285c91665 0x6ec0e285531afa 0x19cc7178585042a) (w 0xcac04b8ea70696 0x5d40cc419b8466 0x4b40aa838b0336 0x28344d0898d0e76))) (q (q (w 0x3a9c3398f8b0e3e 0x400281eb0656 0x19bc32180970cde 0x140f58f611b2e) (w 0x19bc321866f0002 0x1630d868c8003 0x25e4448a610fbd 0x1e72096c2d70001)) (q (w 0x14a40c482f71e46 0x104a0aac001097a 0x14a400882f71a4e 0x66600081d7097a) (w 0x394113854d0059 0x40eb81990872 0x3940c484bc8333 0x40cc82830e82)))) (q (q (q (w 0x66e15488d48333 0x67645c8bd30af1 0xaa4447867b0fd5 0x70e53280008383) (w 0x1df20e2c38b07d9 0x9da0e4c3370a9e 0x1eac7818ef70c6e 0x3b643a9872705a2)) (q (w 0x33140208e3a839b 0x5340e482670266 0x3a6c1f684db0742 0x2ac6118405008a) (w 0x24fc07280590846 0x202c42a81d10c82 0x14145f9414d8002 0x27ac3f68f031e42))) (q (q (w 0x3b643ba81cd029a 0x1140e285b4829b 0xaa44298c230b96 0x1c7c3a58641127e) (w 0xaa440441c58846 0x3347d987708393 0x16421181c50552 0x6640a681c90376)) (q (w 0x22ea0a6c1bb0c8a 0xaa47c5419d833a 0x6740a681c59dd2 0x20a6c1bb0332) (w 0x98c00041c984be 0x74e1878000839b 0x20eac1d50001 0x39400041d783ae))))) (q (q (q (q (w 0x766175800081cb 0x20fec2ed0001 0xbcc000420185e2 0x82617780008407) (w 0x73a10cc2f50001 0x4b412c41cf825a 0x72e09681ca843b 0x2110c2650001)) (q (w 0xba400041d183a2 0x8ee18880008473 0x211ec8bd0001 0x12fc000424d9196) (w 0x94e200800084a3 0x212acc450001 0x4b443e42599222 0x97e222800084b7))) (q (q (w 0x2130c4550001 0x331400042638672 0x9ae514800084cb 0x213bc4630001) (w 0x11740004289888e 0xa5623980008523 0x214ec12d17ed 0x26dc00042ab9292)) (q (w 0xafe4dd80008567 0x2160c12d1ac9 0x129c00042d1939e 0xb6e0968d8485af) (w 0x38a170c12d1131 0x3e3c00040e3825a 0x37e09680de85c7 0x2174ce350001)))) (q (q (q (w 0x121c00042eb9416 0xbbe275800085db 0x2178cd1d0001 0x27e400042f39432) (w 0xbe6294800085eb 0x217dc7170001 0x147400042fd8a32 0xc3e28f800085ff)) (q (w 0x2188cfd50001 0x3b840004321948a 0xce62988000866b 0x219fc9650001) (w 0x3bc000434d940e 0x1a6034800081df 0x2152c2a50001 0x29fc00041f383e6))) (q (q (w 0xe1e546800086d3 0x21c6c5ad0001 0x81c000438f952a 0xe6e2dd8000840f) (w 0x21cec5cf0001 0x2abc0004305860a 0x10e0218000873f 0x21d1c5d70001)) (q (w 0x17d400043018602 0x7a60f48000876b 0x213ec27d0001 0x17dc00043b7969e) (w 0xcce1998000877b 0x142a09bc1370001 0x18d400043c9825a 0xf56786800087a7)))))) (q (q (q (q (q (w 0x21ebc4ab0001 0x188c00043e58c06 0xfd629a800087d3 0x2193c3270001) (w 0x117c00040fb81f6 0xfee25e800087ef 0x1fea200c12d0d59 0x144c0004407825a)) (q (w 0x64288000882f 0x2b220fc12d123d 0x4b419640ad825a 0x976096825c865b) (w 0x14204ac12d0129 0xd1c2724051825a 0x186c3f682a305e2 0x2fd420184ef1e42))) (q (q (w 0x231419287011506 0x208c405889111a2 0x1b2426488551176 0x1c7c4c68ed90e4e) (w 0x5340cc871b0e1e 0xe2c27782f0825b 0x172c56e85b517ea 0x1d2c76c87270382)) (q (w 0x4b40ce81c18e3e 0x7140a681bb0332 0x5ca096c1990376 0x3c8c3cb414d87c2) (w 0x7840f18f02838b 0x22465185fe868f 0x96a043c0a5010e 0x70a044c031068e)))) (q (q (q (w 0x98c0a6434781ca 0x3340228263876e 0x347a1f0c6c71846 0x213442a87d90a0a) (w 0xd1c02c842307c2 0x190449f8ed90eea 0xd1e0cc8645025a 0x28e403c838b05bd)) (q (w 0x202c74485550f22 0x1d4c1a388091006 0x4b438f874b1db2 0x19ec44843478332) (w 0x2240e044258fda 0x2647974089884a 0x11407280890fca 0x21c320893f0246))) (q (q (w 0x1d8c0e180cd0ee2 0x260c401408981fa 0xd1c0e180e50112 0xc02044c199025a) (w 0x37347c580e50aaa 0x1dd43a580891dd2 0x2260cc8ed90e3e 0x2eea096c9f111b1)) (q (w 0x6c74c804119c2 0xfb41d0813306ae 0x27b431080c88383 0x1dc430481570136) (w 0x55e06681d901ca 0xe2c45d8bd30b69 0x1c7c3a583ed0382 0x200c49288fa8383))))) (q (q (q (q (w 0x6ec0e080e502ae 0x6bc12081ad0bb2 0x18402c857b030a 0x157c322825902e6) (w 0x55e0e880890332 0x7063c981d90d9d 0x26ba1a3c2410b65 0x1324055840102b6)) (q (w 0x1b1a1abc80f0c82 0x22d440e8889015a 0x2162056c8031172 0x157c0e0842306ae) (w 0xd5e0cc808902ae 0xdd646883751121 0x16d42be83e3111d 0x10041ba85cb0602))) (q (q (w 0x33451084271cea 0x2ac3638c2308fe 0x1dd43a987270992 0x2634320893f1db2) (w 0x23821bac71f0e96 0x4fc22b8bf50932 0x204c427884710aa 0x2fd42cb88e0827f)) (q (w 0x20244058f6508ae 0xdd43f988050ffa 0x3b643a98727027e 0x4fc056884c827f) (w 0x108c0dd8641127e 0x9640b981970382 0x55c1ab855f03a2 0x312056c0890332)))) (q (q (q (w 0x184131413f887e 0x706056833282af 0x3a240a682e30f2d 0x2bb21abc85500c2) (w 0x18413b8ca90132 0xf841ab884c84ef 0x19043a9893f04ee 0x96402c84231db2)) (q (w 0x2240cc855f0382 0x1142b94059815a 0xc4c54180968383 0x3944ca8a6b092a) (w 0x51c09f86cf019a 0x16404481990abe 0x308c0e082a0812f 0x51e35d893f0156))) (q (q (w 0x1fcc40284571015 0x213c22b88548383 0x30e40e081471026 0x80410c82f70496) (w 0x213c07a87d8828f 0x1b1c4c142779026 0x51c06680e504ee 0x24fc76c86c90846)) (q (w 0xc44441478c82 0x213440188b9103a 0x25c21184c9028e 0x2240cc80ad00b2) (w 0x16840c281b88007 0x1d2c2da838b090a 0x90401485cb0e3e 0x3d843a080e509b6))))))) (q (q (q (q (q (q (w 0x6ec0e881730506 0x5ca014c2591dd2 0x394100823b086a 0x96401482830e82) (w 0x157c04480030c8a 0x18408040038332 0x48c40340298086 0x190449f80450312)) (q (w 0x1a2044cdfb00b3 0xc9a04bc2c90306 0xc3ac80ad83a2 0x6cc6788db28203) (w 0xc9c0ff8723089e 0x404031809705fa 0x14920a3c0030eb2 0x80417b8d7b056a))) (q (q (w 0xad40444185854a 0x614066852503fe 0x1d640a382a50202 0x7fc0d941478006) (w 0x14cc3d18327030b 0x1e8a0d9c219019a 0xc040668533030a 0x1dd43a581b30512)) (q (w 0x22ec4fd8ed90e3e 0x6640a388031112 0x1d640808063012e 0xda403b41478006) (w 0x27a418a81f903fe 0x40417e81470556 0x6642af8759012e 0x36432241018006)))) (q (q (q (w 0xe00181011ec2 0xb43f9880501e9 0x377446a40d98d8e 0x24fc06c827681eb) (w 0x19044d68c670c82 0x2872080c22701b3 0x1842b281478032 0x311c0788a72830b)) (q (w 0xaa442940f18032 0x6ce17b82008333 0x720dcc1f51115 0x75c7cd401d92d6) (w 0x1840a341f58376 0x3c46fd414791de 0x13040918423008a 0x1c6c38e8641127e))) (q (q (w 0x151405581c481e3 0x1c746e48e14838b 0x9de211871b0ee2 0x39d4217881b0f9d) (w 0x28740c28343044e 0x16bc022802f0932 0x24fc76c80ab1846 0x3f43b186250c82)) (q (w 0x26f44698246854b 0x29c40986670ca6 0x1b1c09180331c2a 0x24fc21182770242) (w 0x189476c87270c82 0x25ba019c0fd0ec6 0x100c5418bf50b4a 0x3b643938641127e))))) (q (q (q (q (w 0x1c7c3a5871b0dfa 0x91e76c87530372 0x2142088f2105b5 0x1e409185450f42) (w 0xe41c582df008a 0x15541548a390376 0x190449f88ad115e 0x15841cd871f0e96)) (q (w 0x33a40f1825a8073 0x2ae47578ab50552 0x102424a848d084e 0x26c7878ad909ea) (w 0x3f43b183db0a8a 0x2872042c0db01ae 0xe6c042804506c2 0x248a042c0390ac2))) (q (q (w 0x21478783f9187e 0x21601c813b0072 0x8741c886ab0dbd 0x17e424c849704e2) (w 0x328c13f8dc11472 0x10bc15280d710aa 0x108c31280330fde 0x1d2c1ed8039010a)) (q (w 0xe6c07e87630e3e 0x1e461340338ac2 0xd644fb83f90b62 0x20247b5880b1952) (w 0x1c7c3a58ed90e4e 0xc01985610736 0xb7c24e8e148067 0x26c09180450eda)))) (q (q (q (w 0x19043b889dd127e 0x98201cc1d70e12 0x1e432580858032 0x381c7b588f507f2) (w 0x75c0ab80cd0072 0x1ef458f40398006 0x876420876d0082 0x3b643a9834701cd)) (q (w 0x56c3958ac681cf 0x10041138e750762 0xfcc0c28343075a 0x2ac6118045143a) (w 0x3b643a98641127e 0x10242e5833084e3 0x9c213bc84f10aa 0x126413b86c701b6))) (q (q (w 0x3c3c56c84f507f2 0x19044e1893f01ce 0x5cc10e84230e12 0x39e2af825903a2) (w 0x102420689c30661 0x3dac65487091de6 0x51c07388051c0e 0x191400180330072)) (q (w 0x1b7c34c81ca8067 0x3d7427e8ae503c2 0x2fd419d82a90b96 0x22a445688af0c36) (w 0x1c9c320893f110e 0x1c6c37e8ed90ea6 0x39e71b8adc8073 0x166460f41cb8806)))))) (q (q (q (q (q (w 0x78c13c8611053a 0x224473489210aaa 0x91c204888f1c6e 0x1d4c2b0839b0372) (w 0x1c7c39d8ed90eea 0x9c606d84f51e1e 0x199a13bc4710276 0x35c06d84d307be)) (q (w 0x108c260842f1846 0xdbc0e5815d04ee 0xe478784f50822 0x24fc393871d02fe) (w 0x190476c871b003a 0x72e2b083770736 0x2fd415183731061 0x221c40d88ad0c36))) (q (q (w 0xc9438f873b0e4e 0x1d4c0dc86410da6 0x3340aa42779db2 0x9dc787813b0806) (w 0x154c76c872702fe 0x12420aac4710736 0x72042cedf010a 0x556001803302aa)) (q (w 0x5542118a4b082d 0x5560198003003a 0x494066804507f5 0x166415141258242) (w 0x186c2e5870d15ca 0x22b44578a8317ea 0x11c439388871036 0x5fe76c87530372)))) (q (q (q (w 0x9de2048e370661 0x3c3c27a836f0806 0x1c9c0dc817f130a 0x5fe76c87750ea6) (w 0x9da13cc385110d 0x6e41238f0f09ea 0x9e476c87750ea6 0x1b1c055847f0932)) (q (w 0x190449f817f0846 0x72c1bb8155003a 0x532019c0030066 0x75c03c83ff013e) (w 0x4f41f2409f847e 0x2e6c24840338066 0x108c04d8a41052e 0x1cec20b8125066a))) (q (q (w 0x190438f86d3127e 0x200c426839b0aa6 0x48a0a6c0331172 0x2540228a5f099e) (w 0x6ec1c5839905be 0x22ec45a819d0ece 0x59443c86c682ab 0x87418583070846)) (q (w 0x200c322815508ae 0x157c453881d116a 0x3b643ba893f1176 0x1b4c192871f0e96) (w 0x2134001814d0c82 0x25422b41558066 0xc2420f89fb1f36 0x5544448d570652))))) (q (q (q (q (w 0x1b4c49f874b064a 0x53445d86410e3e 0x207445a8803109a 0x2560018033114e) (w 0x3d846e6809f0e81 0x27e04a81290c8a 0x5d46b082410825 0x1cec213858505a2)) (q (w 0x154c2b0871f1cea 0x8fc444834b0736 0x19140eb8741013e 0x25419580ab1172) (w 0x27e019884d1006 0x3ac0b9842f05a1 0x3400b83471cea 0x1e41718a1d0686))) (q (q (w 0xff47e540798656 0x3c9418686ef06de 0x22246ab834b0e62 0x22ec7b0874100f2) (w 0x25419580ab013e 0x22e445a881d114e 0x1914019884d1006 0x158412f40338006)) (q (w 0x22447218bf480f3 0x27e58b8f02812b 0x6ec17b80cd0405 0x5cc1628068829b) (w 0x55604b81d10436 0x1d1a0a0c1410065 0x2f6c1a5835b0862 0x22bc44888a10806)))) (q (q (q (w 0x190449f882311a2 0x1c7438786fd0e4e 0x3b643a981b90e36 0x4ec572827082ff) (w 0x1d4c2388e3701ce 0x1d2c2aa89b51db2 0x1c9c04a80390e3e 0x91c16e40959db2)) (q (w 0xddc01c8095111e 0x39a40a68e04812b 0x295c74780e70496 0x1694323414d910a) (w 0xca45fa81b10612 0x6e40a68a830726 0x1dd438e874b0ec6 0xe449f87270ea6))) (q (q (w 0x1c7c07e809502fe 0xddc3208ed90e36 0x15841cd81410006 0x2562aa841e8073) (w 0xd2c21783930ddd 0x3e2c77e8ea707ca 0x2520a6c32b1dd2 0x1c7c32e874b0652)) (q (w 0x355c444871b0612 0x200c45c88a71176 0xe6c0a0814d0072 0x26201cc0030ac2) (w 0x48c1918095808a 0x1b4c49f84fb1002 0x283c5fa872f0e52 0x3ec01680cd05ee)))))))) (q (q (q (q (q (q (w 0xcfc0eb82fb0556 0x3b7477740998442 0x3ec06682f7141e 0x109c05682f30556) (w 0xc04c855f047a 0xcc3228039067e 0xc8c04a8c2e8133 0xbdc27d86cb0cfe)) (q (w 0xaac07d802d019a 0x25611081d705f6 0x2542af8723073d 0xc04c8803114e) (w 0xe01980390442 0x884001844f1ec1 0x2362001c0330072 0xce0dd81d70336))) (q (q (w 0x1df409940398386 0x10f4273409582b2 0x18404a40998a12 0x25600180990f16) (w 0x10fc4818149163d 0x18141e940ad8006 0x104c0fc839d0736 0xfec17d82f90022)) (q (w 0x3282008c00303ae 0x50638d84950e1e 0x8240a4c28b0c11 0xc008855f0132) (w 0x13bc198414d8072 0xe2c1d9836f09d2 0x1cac2e585b50bd6 0x1c3c3a588d91942)))) (q (q (q (w 0x1c6c38f87530eea 0x5cc25082271db2 0x2884213814d039a 0x108c00881d10376) (w 0xef401c8095015a 0xaa4405401184fa 0xaa4457414d9012 0xcc13e417f915a)) (q (w 0x6c614a8ada833b 0x1c6c32e8c23096d 0x134409641b98846 0x23432987051e7e) (w 0x100473a802f02b6 0x190405586c71846 0x1d2c38d870f0cba 0x108c25b880f0e3e))) (q (q (w 0x18450e834306c2 0x440dd819d0006 0x2ac200412d83ae 0x70c0228b088387) (w 0x6c442541cb9846 0x86e11c81488363 0x128418f801302dd 0x92c0d8800308d6)) (q (w 0x10ec10d82ed0412 0x4b41d781bb018a 0x440ce81d70abe 0x1c6c32e81ca82df) (w 0x5bc0d884230c82 0x4b41d781bb033a 0x3c220b7c1d70022 0x202c3fe88011952))))) (q (q (q (q (w 0x31c0a789fe8363 0x12bc0588cd3018f 0x8240d781ad1e02 0x31421d821b05da) (w 0xadc5c540b1844e 0x21e41928323178e 0x70c395827902b6 0x2c421180ab0d8e)) (q (w 0x6c40b78227096e 0x1b243a9865d025a 0xc76c871b0c82 0x157c0dd819d0022) (w 0x2152008c27d03ae 0xaa43d440b18332 0x54c4d240c58f56 0x1f5425780c5003e))) (q (q (w 0x19743b8861f0136 0x53436384230e36 0x1c6c32e80b101ce 0x158469b8438818b) (w 0x5360198332825b 0xc5413a800d0509 0x108c25787ad02a6 0x26c09186c70faa)) (q (w 0x7e453c807682a7 0x1f540a98423095e 0x48c02288590d8e 0x4ac04840778136) (w 0x79442c80f701e6 0x191c12d866d03c6 0x9b4062815d0062 0x1dc4043807705ea)))) (q (q (q (w 0x19e406680030246 0x1d8c38d865d1db2 0xcc096814d01fa 0x203c00880e5005a) (w 0x6600c8dfa80ef 0x44066807901e1 0x203c03b814d0066 0x1e636384b680ef)) (q (w 0x1db2048c423019a 0xc3b880910136 0x203c38d865d019a 0x1b1c3d340918022) (w 0x1b2478040c58246 0x203c3ea81250cfa 0xe8c04284b7095e 0x2160018311044e))) (q (q (w 0x3c625b80f9101d 0x440668003010a 0x1c0058260810b 0x1e603c880e81e7) (w 0x3de3b880ab096d 0x157c09f8423019a 0xc0088077010a 0xa1430e40f9901e)) (q (w 0x12bc13a814f001a 0x363b8809b0faa 0x1ff4400846909b1 0x3a421384b7001a) (w 0x33438d871d0c1a 0x3dc211400d83b2 0x3dc0dd81b081ef 0x3e403b855f001a)))))) (w 0x440668091010a 0xd8006 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1058445979601313907),(1,15436873774),(2,123323420558933361697226777),(4,1761313),(6,9150620988541266935840),(8,9150620988540126085152),(10,11142315362309238022189),(12,109412816633902),(14,8043708257722670956576),(16,112434307563747811642474528),(17,15100739617),(18,123159195344929),(19,824258247879999602),(20,13893034030),(22,1277980),(25,1117019162901635118),(28,9150620988540126650414),(29,833264898251276334),(32,14161666199),(33,14362992823),(35,119309226369078),(38,1058466323385409650),(40,2312442299751138332531257260654624),(43,23575307996200166655909898),(44,644045536126828570),(45,846825948758500386922409156630),(47,17614299425297769913979851183625953290),(48,13892706350),(49,16711803063),(51,127558852665390),(52,136901547188390),(53,129207717257262),(54,12148154512),(55,68009715026031669142495374),(56,7859263322892843270289),(58,3689560502618242146321),(60,86447346700916523484315674),(61,20267261987),(62,32342455257719094366240786),(63,1396146123604959254),(64,3689560502618242146318),(65,708186330525489717430808944659),(67,916146359717950851494646571027),(68,6272640613388803899418),(71,6937141223661031260738377006440475),(74,8486488676034577055790),(75,136901479964718),(76,1013430326977052786),(78,111225123467178358839050274),(79,15089887038648113971232),(80,13356496671531864809502),(81,4766908537162942745316768503562271),(86,8486488680432623566894),(88,8634112154473641459754),(89,75263712904279538611200114),(91,100617260679225),(92,1121523315238363289),(94,130872971697813208642543630),(95,3948040130968699535377),(97,3367548648061371598905736111466753174546931735),(98,708163968866211079652318109722),(99,4564077014998454777294213589680264),(103,127003324194862),(104,995415378846400626),(105,3984956117322979098656),(106,282282671412527088152913133600),(108,67706561215871437907427354),(110,932323193627697223),(111,1254513720396045500426),(112,8670956120623520366707),(113,34457706651298199509360650),(114,14698127515),(115,8634112167667781189674),(117,8043730759781446647841),(119,16711606441),(120,9150598488136054210586),(121,15771705390),(122,1117021365884313699),(123,8301998703547261378586),(125,100616723734642),(126,420),(127,467996951341241270804879163528),(128,67706561310484965850611738),(129,86446092236734625036361754),(130,10470162465),(131,247615512838131851835461591067),(132,8634116677870652891278),(134,113812742193227),(135,1040449725315358862),(137,74961924229806287381643406),(138,127008761372718),(139,1013423726350508177),(144,1288047087694594070),(145,1288047087694594062),(147,130869909538296972857040910),(152,1040449723436286066),(153,14228750536),(155,66497856874319423049252979),(157,7932536850888888934426),(159,1117016967100424306),(160,8486479668287445327954),(162,10201727009),(163,1053962173465051182),(164,9150602990636640911474),(168,6775072593529606585026371066912782),(170,1121496924005982254),(171,113810863243310),(172,123709286916303),(175,1008926177123106846),(176,513468638280433674),(177,1657522581810946093),(178,14905419600110310195234),(179,8265069139324829958175),(181,463901001343295505),(184,1121523315238363278),(185,12081004712),(188,255045873156951779398740230154),(190,8356635039678132196678420379598880),(191,8634112174264851054634),(192,411078048925822023393198867443441444667426),(193,100616656707630),(194,1053962173465100334),(195,127004935774254),(196,9731956782),(198,16644833313),(199,282282973791569478291529531424),(200,127005875298350),(201,15503515694),(205,1117019159143473194),(208,127006882013353),(209,15503999127),(210,48384350765078),(211,1058472921126330575),(212,101716906573991),(213,1117019716349255887),(216,1053962173396893726),(217,11409768509),(218,1040445326933696657),(219,16644907145),(220,8301998703547261378574),(222,911195501532244573910389325858),(224,1053904988994273310),(226,55011437846605010877800462),(228,12282405043),(230,12148170866),(231,1342130966025822218),(232,11611234350),(233,12685058205),(234,15772000427),(235,15771983918),(236,12013887643),(237,1053965467771535390),(238,1117019716349132998),(244,8523418179786486661166),(245,12214255649),(246,539806844491725536589450043418),(247,30831187428854747728461856),(248,5050891987919362433336825118695577),(249,100615649935474),(250,8265123243001819955246),(251,1058470170803470504),(253,8276094731444385803449840840212502),(254,12617924778),(255,12282290222),(256,12617859226),(257,103366039781530),(258,136901479940249),(259,8633923003842873409583),(260,12617924762),(261,127558852731063),(264,571990863640075441368765554710),(268,11946770586),(269,9150602990636640854130),(271,1058470171944501402),(272,12282388594),(273,17614299410440977953203345825040949275),(274,409845160357314579),(277,123709622419609),(279,1058472921126355058),(280,136903762043084),(282,14832836817),(284,12685041835),(285,12684992669),(288,97318121644078),(289,193140409412957761349448032266),(290,127008694198417),(294,100616455241842),(296,12349530226),(297,1022413883913125934),(298,129207784259738),(300,136904365744242),(302,1072090532207275337998464704534),(304,129203757498414),(305,93468824289326),(306,120960977617053),(307,121510733349021),(308,100067639189619),(309,12416622746),(311,2170472873465546092290411256299530),(314,1013428126947156118),(317,115461137539186),(318,136350851612718),(319,8264961050187745640480),(320,1013430327111262322),(321,1277985),(323,136354945687598),(324,100617327837352),(326,1117019716349010086),(327,75264635128894884081279129),(328,824252201572737178),(339,103367400792108542871592982),(343,136349106012192),(345,101167352037490),(351,9150639004040094359666),(352,91284894117780385517895718),(353,15975272211790069760031),(358,5050854833395951128523527764975646),(359,93698023552660209299472406),(360,136903292002418),(362,123708950913169),(363,1022418831782789166),(364,8357263911404589678882698687692832),(368,3320567071050024763402),(370,3221594144),(371,111834161457776018038775858),(372,103915124400158),(373,136354609946738),(374,846769099258085422),(375,128654807089199),(376,120960977551517),(377,100616723710066),(378,846776797584769139),(380,129205233991726),(381,129204562903086),(382,986388935117963421),(383,12684951709),(385,12214599734),(386,136904835522726),(390,463918595677175822),(391,1058466322848481437),(395,136903761952921),(397,2332742053813524014039424399884310),(400,103366375194738),(402,175925551767584),(403,16711606444),(404,10551947481160811274251),(405,704545),(406,262474420197709230964178378775),(407,571994494771501847447356047391),(409,136353334771758),(412,824257148502597678),(414,118211392749710),(415,12281856078),(416,1040449725315334286),(419,11342585902),(420,1058466322848465041),(422,1121523313090568306),(423,1468229558850879559),(424,8302021240248908120221),(425,50583642456090),(426,8080367521303252688919),(435,8523382168583600185458),(436,12282093682),(445,127008157278374),(446,1121523314097201198),(447,127007083249801),(448,8265105228602035347534),(451,13356163186),(454,79717680291870),(455,1040440377856041074),(458,12765556771658379026443),(459,61151628041262602118884343342978162720),(463,1017933376915955826),(465,15771820078),(474,136355213688878),(475,12148097178),(476,66196436693304502038814734),(478,16644169774),(479,53332219985949),(480,986403230916870298),(481,1058459725644046478),(483,218255339962378),(484,1342132619454013450),(485,119311374639219),(486,127558852591662),(487,129207784661199),(488,7261870192064704909931283600498710),(489,123709756686493),(490,1058466873409642653),(491,93697433009155169958764575),(499,1504246261309063182),(500,16711606453),(501,1504245711217672206),(502,986402131404865678),(506,129208119345198),(507,1058447079784145063),(512,1072090531616979522691956727830),(514,66192267688615845080326166),(515,34457595844717575797997599),(517,136354476015709),(519,1058472920589369458),(521,96768433111086),(522,127248593081348227167084566),(526,123709286916241),(528,123159329751184),(529,1753174),(534,156546505979483799592708013790430352367626),(536,856757880895007686586643243027),(539,91268994965550),(540,11812552750),(541,118211795902578),(542,120410819158130),(543,120410953375858),(545,117661972979827),(555,4206339588945514610720),(562,1445708812874612768),(563,16711352353),(565,11812397102),(570,1044962122311065646),(571,74961001523237055661473824),(573,481935193746874447),(574,1540279456911474710),(576,1540278906820018198),(577,70730204191705493173559326),(578,986399382491603098),(580,13356559729076627922990),(583,8302025743848803926161),(585,846825948758500336892750979094),(589,1040445319886348313),(590,1558357078010716186),(591,30239724142617),(598,69520835506110756309753871),(601,136354945843246),(603,15100985398),(604,123709890822301),(610,19109721492803252088469610600157429778),(611,9150625516330956423214),(617,1558296054712647754),(618,1558296054712647706),(619,7708172371600938450035678237696026),(620,1558295504352788506),(621,136901614207129),(623,69521278372140892583297054),(625,1121523315976249390),(632,127005405356078),(639,1040450275608231982),(641,255041945181199821217651351566),(643,127558852730926),(650,9150639022733335093335),(658,101167351906350),(661,481935741690437664),(662,4243233072146943696927),(667,2028456387322359838346022978994186),(671,1585320401323098192),(672,128654740119599),(673,2213825479221526577166),(674,17594266599438),(675,14508844000472858901004302),(676,2066251526631850164238),(677,10552591570132613808154),(683,127007485935662),(684,194621209362531),(685,194621209395299),(686,129208120270962),(687,15705358563),(688,15436898419),(689,15705333875),(690,113811265994798),(694,6491138687271034080913202864381999),(696,1058472920455176306),(698,1058466322848104590),(721,16644177953),(722,1630431714076123171),(723,75264155662188648540119154),(724,136355079848104),(731,123624471422193758974001184),(732,127008761053230),(744,5030607102133806601609147729567770),(749,15906717868),(751,29319845538254395399086094),(754,13355960682153648021583),(755,55497297290311987246705503494408912910),(766,63779392602162),(768,127008761307182),(770,124808731189362),(771,134155586912370),(772,134155586650226),(780,136905640812658),(781,1585320400450592800),(786,1666451723256750181),(787,247724370401951767),(790,25841274978329),(792,14020579461485151649852),(800,432),(806,222653386473482),(807,14315123789751604543522),(810,1824012830304206920),(812,3449143),(813,468418345470132256),(814,3514655),(820,127008090284239),(824,3449113),(827,1121523315238363340),(830,3383583),(835,1121523315976560841),(838,1010265461218782099026634604569),(840,71032915316054894205812850),(844,3186987),(847,3350827),(848,2213825487468602114080),(851,30790016974870),(852,3547439),(855,1013430876934242385),(858,247723820377620494),(860,26297162157928486757777430),(861,3547447),(867,10551929453568162258970),(872,1445708812874547232),(873,3547457),(880,1837523629186318408),(881,3318087),(888,2028453909628634261218054658916386),(893,1585320400987529296),(894,3514703),(897,103915862761628),(899,30225064149929771279728650),(900,416),(903,3514711),(904,1364706691409035286),(909,428),(910,3514715),(911,424),(913,118209782366254),(917,24696889392),(918,6714970653592272502815),(923,1121523315909517519),(925,3481959),(928,15033565217),(932,3416427),(933,3481963),(934,557107777653434323411017146399),(935,3800277003004343951382),(939,7181303856),(945,3449203),(946,119861197004915),(948,4317051569790144544820),(952,17594266632214),(955,15100739608),(956,13356496664934795034666),(960,8670983144970466771151),(963,1441182120482701337),(970,1121520566325100658),(978,126454307012669),(987,12618090910408166268950),(996,1117005969499742240),(1002,1013393482733314071),(1009,3984933617466851196945),(1012,58488060295680909584238072413102014489),(1032,122414291183437625738649622),(1049,53332220182560),(1050,10469253151),(1053,129208120172658),(1055,355810211233259546),(1060,1017933376915914866),(1067,1035907085977788447),(1078,360331405596942367),(1082,579421831557859770564293869599),(1084,1824007879146070043),(1087,1824012831176761416),(1089,50180385232885341968731617219062284306),(1094,14942074387581001416719),(1103,1062978720179241074),(1105,981902930159788147),(1109,164379270201354),(1121,1017933926604423282),(1124,1117016966630621298),(1129,15052993577442018517068),(1133,1058473471284658290),(1136,30226724577590380878692386),(1137,1504255607157899334),(1139,113813011112078),(1140,3383655),(1141,124259109585010),(1143,113810863341614),(1144,1441237645819904030),(1153,990912328974418034),(1154,1058472919716937842),(1155,1585320401054597151),(1157,30226244885683268952932362),(1161,517972787932479526),(1166,1117016964818419826),(1170,79171347423262),(1172,517972787999858726),(1177,990912328974811250),(1178,30224916589484681816432654),(1183,3547423),(1184,124806650757288),(1186,11142297321521979711530),(1189,175925618925600),(1190,34760196392147388622708762),(1191,14508844018487257410486286),(1193,15638143153),(1199,127008090284185),(1203,874015892652067958760598134798),(1210,12282306713),(1213,16644243489),(1214,129208187412594),(1216,26391433527334),(1218,1585320401255989280),(1219,3514721),(1220,2028369720335754596056372753874959),(1222,3481935),(1223,463901001410535438),(1226,120411020517490),(1230,569520124632220564321810636822),(1232,3481903),(1237,3383607),(1244,3449175),(1249,3416445),(1250,1121496924475826326),(1251,93694961001327506592374815),(1253,1017933376915390515),(1254,355801964828868625),(1256,436899197472727065),(1257,4026916896),(1259,3689704624953277808671),(1262,3416411),(1266,7785504860),(1270,117659959230487),(1275,1053905541636317214),(1286,3481969),(1290,3383659),(1291,127007553347726),(1294,1053962173465280654),(1296,1053962723422486682),(1297,8486484158686758821927),(1304,8634062632476034154611),(1306,136349642858551),(1308,199018786078794),(1317,287),(1320,856725237389638826925274415130),(1332,3449191),(1333,1121516718168154226),(1334,12617969311018801094687),(1345,53332220174368),(1351,1914056233065988110),(1352,355810211233259542),(1353,986405979695562867),(1357,8486186851289478258712),(1359,3023201),(1364,6715263390866586460175),(1369,10551893420373096783894),(1372,53332421525578),(1373,120410952818802),(1379,247615514129579597174357114890),(1384,1040449725517127830),(1386,1116992773346951200),(1388,53332421574688),(1391,69521277926230652866912298),(1399,911156513674562002119505051682),(1404,1711543786435682336),(1410,96768164479022),(1411,113259361976353),(1417,15571149026),(1419,1842027227269890082),(1420,436896997979717657),(1422,32342566095827116572925966),(1423,14497276114),(1427,10551893412126692392977),(1428,13960339658),(1432,118211594543306),(1433,1657384043010449455),(1448,644071375254192175),(1449,8043600154838469697559),(1452,129207784538314),(1454,1504255607157899278),(1455,2028466291749552967052931537059858),(1456,31737512876698645807292456),(1469,1396214294534086694),(1488,1040432681274703918),(1489,7564079388915934544008),(1490,118207567044679),(1493,31738066224962816010682402),(1494,262473514573395310948597170186),(1500,1855536377958367264),(1501,53332488618016),(1502,127008090284182),(1505,34760565381070958293868591),(1507,3758489632),(1509,4243215057748501389391),(1513,128657893728352),(1518,118761685901393),(1522,12618090908207934595091),(1530,1585320401323024416),(1536,129758144053347),(1540,113259898847265),(1553,10551929453568162258958),(1563,11031603344631304355874),(1567,118211460325521),(1572,15503999119),(1577,8486511180284925698087),(1581,129207784546474),(1582,79170139185167),(1583,113259361722383),(1593,8634085116382599127127),(1617,8634112154473641828406),(1619,17044175241230),(1620,15704367134),(1633,1035941169831927838),(1635,136355079987368),(1642,129208119345182),(1644,1053962173465305230),(1645,53199119357155449502834830),(1646,927841582420713487),(1647,75263159357832243644145800),(1650,108202698242195238399959087),(1652,7181402172),(1656,123159127916625),(1661,13355924648408021327914),(1672,7859263338288086687922),(1676,517963990832963606),(1687,12683968544),(1688,12349530255),(1690,175925014822941),(1693,66194370657973198062354454),(1696,129207314809039),(1700,247724369865023502),(1702,1053941280395296874),(1703,927840490828922958),(1704,8486430115490425069607),(1707,8265123242997524987979),(1711,69518842685763405895426071),(1713,1035926881885814886),(1715,32342123373969347006685210),(1716,1117019163639275559),(1718,11437373169657520111647),(1720,175925887361056),(1725,4026990624),(1726,1008919572671488015),(1727,23878056036510077672480790),(1737,202317321011248),(1739,136904701304985),(1747,127007553347729),(1762,517964540790104090),(1766,15033663521),(1768,101167352037399),(1770,13577857603715317104687),(1776,113260167282749),(1777,108202661326189092844003375),(1786,136351656902713),(1788,936862535234707471),(1789,93469629595694),(1791,127008761258153),(1792,12618469225971206258775),(1794,12765664863547799822362),(1795,123159932805150),(1796,85214298890262),(1797,3984933619667954950176),(1798,981863890114289680),(1803,10551893420373029634070),(1804,1468229559589126215),(1810,1445673074652561430),(1812,6979977264),(1815,166029410254886),(1819,128656685768782),(1822,1121498023584800798),(1827,936862535504150543),(1828,127008761233577),(1832,108203104088588605979025455),(1838,981883686357368922),(1842,927827291655610446),(1850,47834259308566),(1856,202317388120111),(1861,202317387923503),(1862,3758481440),(1863,981897974974750798),(1864,1040455771018895529),(1872,2031713),(1875,123159127375905),(1878,522480784801194034),(1885,113256207884318),(1900,413),(1903,14497276047),(1908,128657893703713),(1910,175925887434799),(1913,53332488683552),(1918,123159932780577),(1921,4026925088),(1927,53332421509152),(1934,12175256457150223441930),(1945,1504313882482171974),(1948,1116971875579453455),(1950,1558361475654434842),(1953,391843406298734606),(1959,1058466322848489614),(1963,12322780866295170981919),(1965,11141234737),(1966,58830382293040),(1968,15033630753),(1972,202317320814639),(1977,97318390079534),(1981,136901412257846),(1989,126458870415393),(1997,8634085152673193787434),(2003,9664077854),(2006,13577857593819712462896),(2018,1843230),(2020,12322906976431257542670),(2024,981863889644036127),(2025,128104447197230),(2031,1630361895557537869),(2032,1612345298024603689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563740 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d203bc14903f9 0x11425b87d50032 0xc3b881230136 0x44066871b0cba) (w 0x334078880f001a 0xa0a006c0030022 0x3fc0fe401181ca 0x35b412582b51bea)) (q (w 0x11413081750542 0x75c3208ca70d76 0xcac09480ab019a 0x3cc1d1880f03d6) (w 0x6600683b50506 0x23640cd81bb0665 0x11b446440858032 0x51407581110c0e))) (q (q (w 0x6bc12080170972 0x6140b98a1d19b2 0x21240e6823900c2 0x55c04a81d10506) (w 0x642af80090252 0x5e0428003001a 0x39442481d9028d 0x2404280170506)) (q (w 0x5e00c855f001a 0xb4082812f0719 0x1744528408581ca 0x1c7401c80cd010a) (w 0x3419580030e36 0x154201cc019002e 0x109c1d583c50282 0xc28683d305e2)))) (q (q (q (w 0x5c141832b0252 0x5ca00bc00d0032 0x9f4048c1d1068e 0x5c42481cd0b46) (w 0x642af800d0012 0x76416740178072 0x329c02288490496 0x190435d880f0156)) (q (w 0x5c066828301ca 0x7ac00c855f0072 0x3600680090656 0x5e40484830ff9) (w 0x39c153852d11a1 0x6ec100401982fe 0xc321800c8073 0x2563218002801b))) (q (q (w 0x358c6a685e51a9d 0x1ac00140eb9cba 0xa400640f1801a 0x92c07a85fe8053) (w 0x1d8c5108723084e 0x2b600680ad01fa 0x157c0068a3105d5 0x2b60788029015a)) (q (w 0x149205bc0b71af5 0x1c8c05a81c90076 0x2b400681ff0eca 0xc84475821a81e7) (w 0x157c00680f30442 0x9b438340f381e2 0x60c0cf823701d6 0xca405b8d7b1e06))))) (q (q (q (q (w 0x169438d865d03a2 0x5fc073871f0e96 0x1742075c2f70376 0xcac00c80f58232) (w 0x3ac00cc71b0e1e 0x3f43b186250376 0x2da075c55f073e 0x3ac218832b03fe)) (q (w 0x5fc001820905ee 0x1c74387865d01ce 0x341cf81bb0e36 0x16c45240b78abe) (w 0x35ec15a85250136 0x1c6c387855f073e 0x172c56f405b801a 0xc2c0b288790a96))) (q (q (w 0x197400b805b060e 0x1c7c3a585a50e36 0xe7c07e87630c4a 0x16e078855f001a) (w 0x157c1cf80b7002d 0x3401480ad01e6 0x25d402d40b781e2 0x6405b8289032e)) (q (w 0xe7c00b817f01ce 0xc0dd81d101e6 0x3407880290abe 0x3dcc1444017815a) (w 0x5c13e40198482 0xbaa00bc0030c86 0x3c42af800d0066 0xad46e887708067)))) (q (q (q (w 0xcc06681ff0112 0x16e006880f002e 0x203c02d80850ba1 0x5c06680030052) (w 0x88447580768007 0x3c42af800d0006 0x168a001c0950066 0xa006cb050482)) (q (w 0x11421b4017850e 0x12cc00140299e06 0x33c15740338ac6 0xc10482f71e06) (w 0x61c1de800c80b7 0x82414181d302e6 0x86402d800303a2 0xce0eb8032801b))) (q (q (w 0x4c41b281a108d5 0x108c23b88be80b7 0x27343d7407799e2 0x6e43a5811f0ef2) (w 0x1dc0d880f70e3e 0x1814510805b0b46 0xa1c25980910aa6 0x8e401981cd05da)) (q (w 0x3400181bb03ae 0x454518400d84fa 0x16e0eb85630006 0x331a03bc875108d) (w 0x265455d85071fa6 0x48c022801a810b 0x1c6c3b8865d0136 0x21604280028113)))))) (q (q (q (q (q (w 0xd940db80890361 0x75c0dd81930a0e 0xc00680cd010a 0x1912042c033002e) (w 0x1974066842300f2 0x1e600680850e36 0x21645784890f41 0x12c0428cfb11b1)) (q (w 0x6ec42485530ef2 0x1c7c3a580090006 0x76419580ab194e 0x5c0d880cd03ae) (w 0x3400881eb0376 0x5e0eb803300f2 0x162019c5570005 0x31c064404b9bea))) (q (q (w 0xcdc0fe86450096 0xb4c4a985a903f2 0x1b40d085911282 0x6240078013000e) (w 0x64c25984391bf6 0xc00b800d019a 0xb4c4a980c8801b 0x51403681a10b22)) (q (w 0x6240078013000e 0x4a421c81931bf6 0x1e00b8003001a 0x131c1468e911741) (w 0xb5c698400d8322 0x75c209820103f2 0x644006856304c2 0x196a007c003000e)))) (q (q (q (w 0x1d0467885910b2a 0xac40358013056a 0x64477800f0672 0x98420981e9044e) (w 0x340c8856303ae 0xea006c003000e 0x644159826b06d2 0x11040088bc6801f)) (q (w 0x164413d85a9066e 0xe1c01d8f5b071e 0xad4391800f06d2 0x64400682210566) (w 0x3eb2003c003000e 0x89c76c81f50ea6 0x364c457400d83ae 0x1dc0558e75085e))) (q (q (w 0xd0c76c81b10ea6 0x16c21182270b2a 0x4542dc858f0b26 0x6ec00181930c02) (w 0x108a007c1d70ac6 0x39408a85b90202 0x190c06681d70ac6 0x3e0038003001e)) (q (w 0x16e42c785950019 0x75c2b181930c02 0x1c0018643001e 0x24c0d180c0801b) (w 0x3d843a084db003e 0x190c00681291b9a 0x7442b184e302e6 0x36003800303ae))))) (q (q (q (q (w 0x202c40080bf0f21 0xbd2007cfa71006 0xdf4124806d03f2 0x37ec20981890026) (w 0xc003800d0326 0xbdc01481c4801b 0x181410482f70382 0x2c9c70640118846)) (q (w 0x2eec32e80ab1d1e 0x3c7cd871b003a 0x44510400f99e2 0xd1c1b28423001e) (w 0x138c1be818706c6 0x190c0dd81d102e6 0xc00683f5000e 0xdf40fc89408023))) (q (q (w 0x64c0098c490826 0x1c008820104c6 0x167c03340118006 0x36200bc003000e) (w 0x108c113800f01ca 0x4c1a3836504a6 0x5cc271837d002e 0x1c32181bb03a2)) (q (w 0x334001800d07ea 0x5e019800f8022 0x663418a0d0bd9 0x108c00c80c503b5) (w 0x33c42ca86291dbe 0x89c0098189079a 0x5c0c984391bf6 0x190c00880cd001e)))) (q (q (q (w 0xc00683f5000e 0x6240488dfa801f 0x3c3a080030326 0x1b2007c0070c86) (w 0x285c020801b00e6 0x64c1b180610aca 0x5e69782ec8023 0x18a476f81c50845)) (q (w 0x1140098fa7079a 0x5c113825309e2 0x5a41db82ed05ee 0x1c00782590006) (w 0x2843bc4013801a 0x1d4c49f8a150242 0x26c1fc85ed0eba 0x4cc5de803d07b2))) (q (q (w 0x3442ca859d0c52 0xebc00385070876 0x5e00184f1044e 0x190400e82b50585) (w 0x11047cd8d110362 0x1b427f40198846 0x6428380170c52 0x74c07281fd0376)) (q (w 0x5b42ed81cd0c86 0x4406682590aa6 0x3c16883f50026 0x5e0068003000e) (w 0xe2200cc0d90845 0x16741ae837f06f6 0x108401f83d90266 0x137400c822709e2))))))) (q (q (q (q (q (q (w 0x3a421f843d09c2 0x3340c98011002e 0x176c16886430026 0xfd4003800f02da) (w 0xa3a008c003001a 0x441418f6103a6 0x190c00781cd0c32 0x1c0a006c007001a)) (q (w 0x3e17d82f90522 0x3c2b1830508e9 0x55417980970826 0x64403482c50076) (w 0x3e0068003000e 0xb2c15a846700b1 0xb1401d800f019a 0x340c8800700d2))) (q (q (w 0x106c61f40038006 0x23540b587ae800f 0x83c150400d901e 0x463e48002801f) (w 0x38bc10989450959 0x35a471740138466 0x5e001871f1342 0xcb409140198376)) (q (w 0x6cc4e9401b8a8a 0x952014c0190006 0x1bc00640338ac2 0xc4c7804512f6) (w 0x22fc11988d50252 0x2252006c13d0006 0x236400688d51786 0x203c0978033005a)))) (q (q (q (w 0x64014832b03d6 0x30dc160400d8006 0xe44a2401983c6 0x79c61b83c88053) (w 0xc2c08388ac8067 0x4c31383cf0ee2 0xc944e98981128a 0x1cac74682b70d92)) (q (w 0x1ec76c87530466 0xe401dc71f1342 0xe62b089d305ee 0x10241c5842d09a5) (w 0x2d6478784f5081a 0xf3c1e1884d1096 0x1140278cdd096e 0x213c03a80810f2e))) (q (q (w 0x1c742b080391026 0x1a640e740398e36 0xc1c3278031007b 0xc9471782150616) (w 0x1fdc0bd823313a6 0xe43f988051012 0x3b6438f86c91342 0x27446840398b56)) (q (w 0x1ec17b8029007f 0x1d4c11989d31d1a 0xa638f89a11db2 0x244c02280dd19b9) (w 0x2047b48a39041e 0x214c65180b110aa 0x1d240148813109e 0xa676c87530e12))))) (q (q (q (q (w 0xe2c025ce470ff9 0xd0c1fc83dd042a 0x244c7b482331472 0x1fdc405817b13ee) (w 0x1d4c4d080291012 0x1c2476c871f0e92 0xadc14d40298072 0xa40014039849e)) (q (w 0x1660dd82188053 0x16e001864318a5 0xa84717824b00b1 0xcac055813d00b6) (w 0x196438f89a103d6 0x200a02cc00301fa 0x18fc29d80618c86 0xae401880331d16))) (q (q (w 0xe471782150632 0x20240bd856d0466 0x16ac02c87f3100a 0x1b2438489c303d6) (w 0x1c7c4d08ed90ea6 0x16600180fd0cb2 0x1f4033c6431dd1 0x38bc15082b904ae)) (q (w 0x1cac02d8d6d0072 0xc0558233027a 0x3b643a981eb0656 0x3f432c871f1342) (w 0x330c1fc8df880b7 0x8cc51c82150686 0x27dc0bd89131ed2 0x16402d88091016)))) (q (q (q (w 0x1c7c3a487531342 0xcac00187091db2 0x36006802903d6 0x8b4494856900f9) (w 0x15144c7801b010e 0xe43b1871b0cba 0x6e0ae80fd0cb2 0x38ba014c03d0c9d)) (q (w 0x274c4a582b90032 0x90c18d40198466 0x71c0ae859913ae 0x1cec728836d0ad2) (w 0xf60bd89130e3e 0x78c01e804f0051 0xae4717801b0e56 0x8cc4e9894b00f6))) (q (q (w 0x268476c87530d92 0x260200dc17b0e3e 0x2a3c38f402982f6 0xd445581ce807b) (w 0x16e34e82c080b3 0xc022857519b9 0x1b632c89c680d7 0xca039c3d10901)) (q (w 0x34c01d8325060e 0x16ac41088c113a6 0x16a01dced90d92 0x274c446830b0466) (w 0x1c7c4d085ab00f6 0x19740918771014a 0xc0bd80cd0e36 0x1584091804f0076)))))) (q (q (q (q (q (w 0x1c6c32e800d019a 0xe400c403b8006 0x1fcc402880902f6 0x3b6436485ab0076) (w 0x3f432c871f1342 0x12745ac403b8006 0xf3c1e1884d1096 0x11466e8aa9096e)) (q (w 0x204c42787f70102 0xc38d871d0076 0xee00680cd0ac2 0xc9415b82971105) (w 0x16e4a58d710466 0xe5a03ac8211182 0x1de37e89870ea6 0x268476c86c900e9))) (q (q (w 0x3343b880030e3e 0x5ec01c801a80eb 0x3343b8808700ea 0x3f43b18659001a) (w 0x12a00dc0030076 0x263c1c583e307f2 0xd0c1198a391ed2 0x202c4fb817b1226)) (q (w 0x3b643a9801b1012 0xc01d871f0e96 0x3f8413988828037 0x252c4e98233041e) (w 0x1aa476c86c90162 0x328c07e8a690c82 0x21c429884f1026 0x6c3fb87710246)))) (q (q (q (w 0x190407e893f0ec6 0xc006803b019a 0xd04445805a8037 0x1b1c04d80a50846) (w 0x1b2402a80450ee2 0x1aa403d893f1db2 0x5c40d540398c82 0x1d0c0b181648077)) (q (w 0xa7a02dc8790097 0x312401d4075841a 0x1e631382148077 0xc42788130101) (w 0x21e7a18422810b 0x10cc5f28e1914d9 0x1cac02586e3111a 0x1c3c354875300f6))) (q (q (w 0x190476c82b9056e 0x8cc74689d30e36 0x2b5435d80748113 0xa03aca350c82) (w 0x8cc03c40919522 0xc32085450d52 0x24e119872c80f3 0xa4c0dd8c010bf5)) (q (w 0x1724319803d042a 0x34c1198e8d13a6 0x3f43b186410d52 0xc03c87f3012b) (w 0x16204bc01b0aee 0x16610a821703c2 0x2234149808d0bf9 0xadc31981650032))))) (q (q (q (q (w 0x1b4c35485d50572 0xe40698e8d13a6 0x205c44585770c82 0xc2d5809700aa) (w 0xb646be408d8036 0x35c411986430616 0xc3fe87f30aee 0x1904369880f0ea6)) (q (w 0x25c046801b1db2 0x205c71b80d2811b 0x6c2bb807900aa 0x34a03cc08d0006) (w 0x6c04bc5771952 0x1e404687f30006 0x17fc14c805880f3 0xec5688553084e))) (q (q (w 0x2ac091807b0846 0x1aa43b1809b014a 0x190407e85450cba 0x1662d580030e36) (w 0x1642b1803b010d 0x5c408780748077 0x11400d80790006 0xc1ed808880b3)) (q (w 0xe408f80590846 0x1e401d85770006 0x3c2da403b8036 0xfb4177838b0496) (w 0x190435d80450006 0x2492007c7090e92 0x2b6441988010692 0xd7c3348803092a)))) (q (q (q (w 0x1144734059834e 0x15dc4788095061e 0xc32086d30fe6 0x1e41d3803b0036) (w 0x641498eac80eb 0x35c474683070c66 0x190435486d301a6 0x1643ff80751002)) (q (w 0x1fcc03c85770006 0x16ac01d801b100a 0x6c3f9809680b3 0xee001803b00b2) (w 0xe2c27782f10fb1 0x1bfc5ae8bf50a0a 0x337404240598e5e 0xec3fb800300eb))) (q (q (w 0x1ac07287d880f3 0x204c3fb80811a6a 0xc32086d3109e 0x125c11184d2810b) (w 0x10bc1b784091b8a 0x212c78784f515b2 0xf6c42787f7010a 0x19a4211871b0e3a)) (q (w 0xec023801b00f2 0x11e01d83030b56 0x8cc4a5809d13a5 0x3b643a986410da6) (w 0x2154409857700f3 0xec00d8003008e 0x21b404d8ba48037 0xee2018a911506)))))))) (q (q (q (q (q (q (q (w 0x11e0ca83050415 0x3a3415a819500d1 0x216322801b0006 0x21e164818b00d1) (w 0x15432080bd1521 0x23611988950113 0x6c04286430006 0x2561198088810b)) (q (w 0x3aec3f9857703dd 0x3f1411987fd1006 0x2c7a04bc003010a 0x316c11883a909c2) (w 0xc9c0fb81d504aa 0x1a32050c0ef07d2 0x158405040ad962e 0x59a050c01b012e))) (q (q (w 0x28605080031d42 0x6c05086430119 0x29c3b8408d8006 0x80434d80cd078e) (w 0x26040dd81e3039e 0x22140408175009e 0xbdc044872b00d2 0x3a344e98233056a)) (q (w 0x1ec76c87530b56 0x6c00186410d52 0x1cac4eb4089811a 0x225476c87530466) (w 0x23632086a900f6 0x2382044c0030112 0x38a45dd859906e6 0x1fcc75d89d31506)))) (q (q (q (w 0x25c40487fd100a 0x25e00180890466 0x22404b8fc51005 0x274c3a9809c8113) (w 0x1b8204bced91d1a 0x238458b89e50c22 0x2ee4534840d1fc2 0x3a344e987570aaa)) (q (w 0x22244488ed901fa 0x254447888b102e 0xc00d80850466 0xc04686430112) (w 0x8cc7ae8060810b 0x1ff4405880f0006 0x35ea030c089010a 0x261c30d87e9015a))) (q (q (w 0x1fa42db40858e36 0x1c9c0028229045a 0x11c00d40058d92 0x15a42b58e80808f) (w 0x3bcc34f88d28113 0x174c31b83c917a6 0x228457781810c86 0x8cc139809d0616)) (q (w 0x19043548e8d13a6 0xc76c87530112 0x6c0318060811b 0x10c1e788a280c7) (w 0x11419e40958ac2 0x10c46680b50102 0xc32086a900f6 0x18e031801b00c2))))) (q (q (q (q (w 0x10c0318047101d 0x254023c01b00c2 0x1bc204ac01b00c2 0x16147178597037e) (w 0x1a440740a18b02 0x1fcc23880a102ea 0x10c7f082b5100a 0xf6c74689d304e6)) (q (w 0x29a432086a913ee 0x202c023880901fa 0x1840018063012a 0xb9c5f2401b8036) (w 0x5d417082570866 0x385c01e8215006a 0x19740558ea71afa 0x1904354871b0e1e))) (q (q (w 0x190c19580fd0ec6 0x132432086a900f6 0x6c119812f027a 0xf242f440358006) (w 0x19342c8869d0b2a 0x36c73a81750686 0x10bc218803d042a 0x3a9c77e8d7d1c2e)) (q (w 0x1c74387865d0156 0x1d4c32086a90e36 0x1ec321832b1db2 0x8cc01a86410d52) (w 0xc00d81eb027a 0x39240b940358b56 0xd0c13482190b7a 0x4dc73a800103a6)))) (q (q (q (w 0xf4c286842705e2 0x4a401680e50c8a 0xd419581eb0156 0x1aba023c01b025e) (w 0x131426983e709de 0x10bc2188e7506d6 0x197409480551166 0x1c6c38e870f0dfa)) (q (w 0x22432086a900f6 0x12540018ed90ea6 0xcac05580fd082a 0xd40238645112a) (w 0xd62bb801b03d6 0x2401680e51461 0x11e00d812f006a 0x190c753852d1df9))) (q (q (w 0x145400d832b00ce 0x6c1958035008e 0x179c1dd84d2806b 0xb2023c53716be) (w 0x190c44a406181ca 0x329c02a8d7d00c7 0xcac0f580ab027a 0x3406680030036)) (q (w 0x21c3224035806a 0x8cc01e81bb05fa 0x19e09e8dcd1afa 0x2254034c05507cd) (w 0x11f424a835107f2 0xe2c1e984270252 0x1c3c37e850d05e2 0x1542043c32b0e36)))))) (q (q (q (q (q (w 0x4a41f383f90796 0x47444a838b0012 0xbc438d86fd010e 0xb432183d30a1a) (w 0xd400d812f00ce 0x81432240678006 0x35f4119821502ea 0x4f432086a91ec2)) (q (w 0x6c01a8643010f 0x20d400d40958006 0x131422884d28143 0x346473a836b008e) (w 0x10bc38d871d0dfa 0xd143a685e6808f 0x13641a984c509ee 0x10c41ca80470232))) (q (q (w 0x19742bb88b3085e 0x1c6c38e870f0dfa 0x189432086a900f6 0x2419580fd0ec6) (w 0xc0338087012a 0x25444a801b006a 0x19e02a8894808f 0x11e0018095008e)) (q (w 0x154186838b1525 0x3e2c6e68ea701ca 0x3022043c32b0012 0xfe417f897500d2) (w 0x116c23083510222 0x143454984430716 0x1bf405080e507a6 0x2409480870e36)))) (q (q (q (w 0xc02380350036 0x81400580c880d3 0x63404d84950596 0x3d8477e82a71796) (w 0x1c3c0948f8b1d4e 0x124a005c32b0e36 0xcac38d870f01ea 0x11c034800b0c86)) (q (w 0x2c031801b006a 0x11c01a801b00d2 0x3940da84848017 0x9940208070806b) (w 0x1d0409482670266 0x1912020cf611b9a 0xe842b180410d0e 0x1d040058035074e))) (q (q (w 0x32023c01b1b9a 0x37340728047004a 0x772023c00b0036 0x158c221833706c6) (w 0xf4c28682f1074e 0x6c00480a10c86 0x32023c0470016 0x11c05080e50086)) (q (w 0x11e005801b0012 0x39400d800901c1 0x75411d820280c7 0x18bc2cf894080d3) (w 0x92c10484db03a6 0x154c2fc85ff0c1e 0x7c4315858c80e3 0x1d8c094800100e2))))) (q (q (q (q (w 0x10bc73a834301fa 0x11408640018656 0x1c6c38e8ca709b2 0x21e02e810880e3) (w 0xd0c03880cd0002 0x2ac5368e75092a 0x37343a0800b03d6 0x1c3c77e842f1ec2)) (q (w 0x11c00d832b0e36 0x191400d800b004a 0x2561228fd08003 0x6ec053c2330079) (w 0x154c2ff824b0432 0x44a056c0fd0ec6 0x33408d80ad1892 0x10bc73a834300e2))) (q (q (w 0x7ac0558003012a 0x2c32180470656 0x2a000c0010036 0x400d80090086) (w 0x39d41a180708003 0x7ac00680ab019a 0x3bf421780010016 0x9400d832b008e)) (q (w 0x1eba023c01b0016 0x83c6b68a3500de 0x33465380450092 0x7ac00680170156) (w 0x432086bb0252 0x2c321832b0006 0x10c02380a10036 0x600d800b0012)))) (q (q (q (w 0x2d84034819702e5 0x2e8c66f88e304d2 0x114549801f0716 0xcac004812902a2) (w 0x165407280030036 0x1bec59985d3101e 0x1bf44c386a90ea6 0x190476c8e291016)) (q (w 0x200c1958f5d0e36 0x6c7b08dcd0e82 0x2e00180010466 0x95c06f8e071b89) (w 0x1fcc58985530bfe 0x1d8c0008801085e 0x50c00d832b01fa 0x1aa40a8805303d6))) (q (q (w 0x165438d86fd0c82 0x3aec00d800b1c52 0x43fe82331006 0x365c7b0400b8006) (w 0x2e00d800b0c8a 0x394400894d09bd 0x5e1958009019a 0x244c40583f704a9)) (q (w 0x1584165820502ea 0x7e00680011012 0xe842b186870081 0x37343a0803500c6) (w 0x174c02f40358036 0x1062f586fb0a7e 0xfe429e8e0107dd 0x13541c580370082))))))) (q (q (q (q (q (q (w 0x20142d58e071572 0x1c7438782331006 0x3b643a9871b130e 0x200421783db0006) (w 0x6c1958001006a 0x6c01a8741010e 0x632005c00b0c8a 0xcac6618017003e)) (q (w 0x6c7b08dcd1006 0x1eda00bc00b0002 0x381402b85390152 0x33407280311002) (w 0x7ac006898f0052 0x200c0a58dcd0fe6 0x1c6c38e870f0466 0x202400d832b0006))) (q (q (w 0x5c1ed80010016 0x3f1400d8017004a 0x25c45d40018002 0xaec69a87b08017) (w 0x1fc3df400d9296 0xd2c03940179aa2 0x337402a80168037 0x8cc36485491356)) (q (w 0x3340f940179296 0xc55981230136 0xc02a8001067e 0x292c00fc001067e) (w 0x20c1df82e0804b 0x1efc1c089d10206 0x35f433e8671102e 0x1b24366804f00aa)))) (q (q (q (w 0x108c119894b0a92 0x6f444f403593da 0x6ec0f18273141a 0x253c2a1868302b6) (w 0x402a8ab31afe 0xde00182330aee 0x1063df82bb108d 0x33540018035006e)) (q (w 0x3d84000883b13da 0xde0488894806b 0x123a021c00119aa 0x14341ea88c3081e) (w 0x4a4141814501ca 0x10c000822f0aba 0x20ec4f680350c86 0x3a3400140358002))) (q (q (w 0xa02fcf61008f 0x1fda031c0410126 0x18c038c7b30576 0x190202fcf6100be) (w 0x1f5425b406384ba 0x17c001801700ff 0x8a40284017806a 0x20240bd8051978e)) (q (w 0x5c3f988050fee 0x5e01a80030002 0x5c020807f0121 0x8c00b807100be) (w 0xad4128401780be 0x3d84020c047006b 0x3f12038c0170002 0x1fe00b8071004a))))) (q (q (q (q (w 0xc19f8055014d 0x203c00080fb0376 0x1c403f82830c86 0x127c25b4017802e) (w 0x1c602f87770006 0x1ccc29b85591fbd 0x21e47e480db07d6 0x23c3e1847b0726)) (q (w 0x1bf438787490116 0x1c2458e8ca70d4e 0x4d43e387cd0e36 0x190c02a8df50d6a) (w 0x7ac0a28c0913da 0x1c4004832b0506 0x17c00180170002 0x1ecc15d804680e3))) (q (q (w 0x17c03880230fee 0x14172808480bf 0x20143d988030c5a 0x3b6432e801f0fe6) (w 0x419f80030e36 0xa002cf6100be 0x7e000822105de 0x419f883f0005)) (q (w 0x1f346b387c280e3 0xcac09a812f00c2 0x419f800300e2 0x5c02f801f019a) (w 0x203c3218004802f 0x744264005802e 0x4cc6ff8172802f 0x96446183a503aa)))) (q (q (q (w 0x42ae821f04aa 0x5cc2cf897c803f 0x1a442ae825903aa 0x2074005405f8aba) (w 0x224093400b8466 0x18676c86410ea6 0x1f0c038c9671309 0x35243e287c70f6a)) (q (w 0x19dc1b387370006 0x12540b880450002 0x1c4426407f8cd2 0x1fc409884f1096) (w 0x1cdc1ed833f0006 0x114000867706ce 0x1c6334849502e2 0x381c40184650f0d))) (q (q (w 0x8cc03887b30fee 0x19dc3348367092a 0xf6c19f80030e6e 0xf3a038c001000a) (w 0x1ed404b407f8aba 0x31cc119800b0936 0x101a041c4230aee 0x21600180010576)) (q (w 0x20c04284050f89 0xc000807f0846 0x3da454f89068107 0x23c1fc8da6811f) (w 0x126c2e587e30f2e 0x1ee442688550466 0x1fc1ed833f0106 0x1fda041c0030002)))))) (q (q (q (q (q (w 0x20c047c7b3093e 0xf6c19f807113da 0x20e0018001000a 0x1ed43e685cb01a5) (w 0x20a048c003010a 0x13c48540838c86 0x8941b784970ba6 0x2b6406985451e1e)) (q (w 0x1f143e387b50f86 0x2132042c003010a 0x2143dc884b13a2 0x108c2bb8cd5045e) (w 0xcfc038808313da 0x20e000800507b6 0x1514048804f0119 0x1904354807b011e))) (q (q (w 0x1c421189ed0106 0x141ed833f0006 0x2cc2038c5770002 0x3347124083887e) (w 0xc18783c1001a 0x2a6a006c3a71a82 0x11411985471a92 0x14001800d1e9e)) (q (w 0x3dec1fc8b18801b 0x108c6a0800d0f72 0xcfc1d3808313da 0x14038800107b6) (w 0x1fdc3a78808801b 0x20c4f6800d0f66 0x41ed833f074e 0x360388003000a)))) (q (q (q (w 0xe841f882351265 0x2c7c11883611576 0x242041c001087e 0x216000800300c6) (w 0x21342cb887f0041 0x12dc74081650ed6 0x1d4c15e830b162e 0x3b64746862d13a6)) (q (w 0x1ee442988550b96 0x23c0428813109e 0x34041842313da 0x141ed833f0006) (w 0x1f2a006c0710002 0x4001849f00c6 0xc2c0bc88828043 0x894354804f057a))) (q (q (w 0x15143168e8d13a6 0x1ee4429884b0c82 0x8cc0108813109e 0xcb409d40218006) (w 0x29415c88828107 0x9fa042c2731abe 0x2143dc84b70176 0x1d4c354808900f6)) (q (w 0x190474689d316a6 0xf6c19f80211db2 0xc1198001000a 0xf6c19f8003011e) (w 0x340388001000a 0x346fa8046801b 0x400283db067e 0x140118f60800b))))) (q (q (q (q (w 0x209c6b48050800b 0x360008003119a 0x223a010c0550771 0x43208a9104ba) (w 0x6c00140238006 0x11e000804c8037 0x13600080630005 0x1da028c0011075)) (q (w 0xf52031c73d11d2 0x29ac00240718a22 0xadc00c40778002 0x8a042c9a10d92) (w 0x34d2046c4230156 0xc363867d0d92 0x49c02c402d805a 0x21344238cdd0466))) (q (q (w 0x334072802d109e 0xc0008cd5003e 0x1d2016c0770846 0xb403b8003011a) (w 0x382c1e486a080b3 0x14c43f869f162e 0x165c2cc87330e6a 0x8cc672855b0a06)) (q (w 0x3aec0bd80631bc6 0x1fdc40188090ffa 0xb402c87f3100a 0x16ac00080770846) (w 0xb632280030992 0x1660558e090145 0x2ac02c804d1171 0x14143688d3480b3)))) (q (q (q (w 0x394035893480c7 0x213411980630fb2 0x108c02c8813109e 0xfe4023807f0006) (w 0xb41d380011652 0x1142ef8790808f 0xbc42ba841909de 0x18c3e980e5061e)) (q (w 0x1fdc401880902f6 0x1fc59483f9008e 0x401683a70006 0x1405789c4805b) (w 0x1914023c0010442 0x7b2016c02d00b3 0x205c4478023065a 0x59c00e80030076))) (q (q (w 0x5a00ec15f0006 0x12c6b84017811a 0x230441088ad10f2 0x1b243a982b9056e) (w 0x3b64203804d0ee2 0x212011c0010156 0x3b6438f8e8d02f6 0x1fcc40287f71012)) (q (w 0x1ec32a804a80c7 0x268424c84970112 0xae415b87531772 0x274c76c871f0422) (w 0x2ac2bb82331d1a 0x108c66a800300d7 0x1d6000805100be 0x234c0c0869f0791))))))))) (q (q (q (q (q (q (q (w 0x9cc185804f02fa 0x2044d0840d0812 0x2b641198e8d13a6 0x13d476c871f1e1e) (w 0x1d4409884f1096 0x33542bb85ab0006 0x1d600080510846 0xae415b85d51311)) (q (w 0x101c0698081044a 0x22d440e88a70156 0x1442118075109a 0x4001857719aa) (w 0x20440254075805a 0x6414b817b1446 0xae415b808900f6 0x197436487531342))) (q (q (w 0x3b6438f8e8d13a6 0x6600185ab0e36 0x21344258bdd1e1d 0x1425a801d0032) (w 0x6603a802d0b56 0x6403a802d002d 0x760118002802f 0x13c5d68ac71571)) (q (w 0x10342048061092e 0x212c787823315b2 0x74409884f109a 0x64211801707b6) (w 0xc03a802d0b56 0x16ac001807500c6 0x660558042802f 0x400185710f91)))) (q (q (q (w 0x10e00b80108047 0xc021806b117d 0x466a80230846 0x8e00b8859002e) (w 0x8cc6b48d7f1129 0x22cc041804c8087 0xc46a8827117e 0x12c00e84228097)) (q (w 0x5c011880f10b2 0x5e02c802d0b56 0x76055804d11a9 0xa011c643002d) (w 0x62016c0ab0086 0x108c03f84b70046 0x6600b800100a2 0xa02021c43d0f01))) (q (q (w 0x12da025c0050002 0x5646a0402d805a 0x12c211802d0086 0x8c00b80010032) (w 0x4601180108033 0x182016cd690a8d 0x8cc00387af0092 0x5c01180110006)) (q (w 0x10e16a8004800f 0x10c1198f390059 0x44000822f0006 0x2ac00b80230032) (w 0x5c25b80070846 0x2f1a003c0171f8a 0xc0038233006a 0x39400f40078002))))) (q (q (q (q (w 0x26e453480728023 0x66000805e802f 0xf406681bb04a9 0x42ae8003194e) (w 0xe2c79e8794803f 0x46c1e189050266 0x64343801f008a 0x8cc77e870913ba)) (q (w 0x1d0414180030022 0x1c0f5832b0156 0x4f445f80010aba 0x196400b4011800e) (w 0x35f41a582150d46 0x5e001832b1d4e 0xa0c072805d0ae9 0x1da200cc0070e82))) (q (q (w 0x3a0427b84f90b2e 0xc6401984d70c76 0x6ec6b682b9056e 0x1d4c32c804f0236) (w 0x263c014871d1386 0x1c6c3848ed901fa 0x8cc00b80191dfa 0xcac05585ab0002)) (q (w 0x314c40e88b503d6 0x1c0088f8b027a 0x1c4400940118006 0x86408581bb04ca) (w 0x4cc01580cb0412 0xc5c07280030166 0x3354661800500e2 0x3ccc27640138002)))) (q (q (q (w 0x1ae435b8427131a 0x38f400940178542 0x1400b824b00d2 0x394001880902f6) (w 0x4e0008cd51986 0x1a7439f86a90581 0x58432681df1bc6 0x4c04d80a9059a)) (q (w 0x3aec119850300a6 0x1fcc19581290b56 0x7ac66a880902f6 0xa0c03883170006) (w 0x3a9c0028001000e 0x200c00387410032 0x2a40b040138022 0x4001801b1bc6))) (q (q (w 0xc64019863e802f 0x15a00cc2b9056e 0x5c00c829f0152 0x8cc717898f0062) (w 0x2684001817b0656 0x270c32c89b914d2 0x381c38480fd0e3e 0x1d0403285ab0026)) (q (w 0x20143f9800703d6 0x40088cd51012 0x12008c007031a 0x9c0d44013815e) (w 0x754009824d055a 0x14000822101f6 0x5c3218010802f 0x215a00cc0070506)))))) (q (q (q (q (q (w 0x2c1c62e82330a06 0xde41fc841d11b6 0xe9c09983510706 0x1c417880990456) (w 0x4a4001850d01ca 0x5c00881eb0656 0x40038283000a 0x6c11788d48037)) (q (w 0xa0c00b80110032 0x263a00fc0070002 0xcac02a80fd00da 0xc00f889502f6) (w 0xa0c00b81eb0032 0x45c3d4401f800e 0x4e4000822f0252 0x2d440374023800a))) (q (q (w 0x19646b685a3063a 0x7c011817b01fa 0xcac0f580030036 0xa0c09480170022) (w 0x203c00c8005000e 0x169c48140078032 0xa008c0e50002 0x399429540178042)) (q (w 0x10fc00b88911bc2 0xc00280010172 0x3c0c0358de0802f 0x19042a28401041a) (w 0x5c21180ab1522 0x34a00bc0030002 0x5c00cc81d17a6 0x1ba200bc5770006)))) (q (q (q (w 0x10041a7820d013e 0x268473a808900f6 0xae401780e30ea6 0x19042a28499092e) (w 0x101c3b88ed90e3e 0x13240008a911a76 0xc07280ed0aee 0xd542bb80030016)) (q (w 0x44211800101ca 0x1e946b8400b802e 0x2ac76c804d0d92 0x2c00180770846) (w 0x208403c88d08023 0x440728355009a 0x1c00580010006 0x215440980788017))) (q (q (w 0x5e2bb80030023 0x3a040be859911c1 0x3b643ab8753081a 0x204c11985cb08ae) (w 0x1c42a884d109e 0x5c00088530006 0x272005c0070016 0x274c3a98891102e)) (q (w 0x8cc76c8e8d0076 0xc2bb80050172 0x22bc78e8a38802f 0x7ec40885591776) (w 0x2c5c0b287350de6 0x10041068f030616 0x1974027808900f6 0x1c9c3a989b91342))))) (q (q (q (q (w 0x151415c82b70e92 0x1c7c38d86411522 0x101c3848ed901fa 0x400b84230156) (w 0x6400380030aee 0x15dc00580070006 0x5ec061804c802f 0x2684044807b007e)) (q (w 0x1c7c15c82b70ea6 0x8cc74689d31db2 0x1c00b80198006 0xc0038010802f) (w 0x3b640be40118aee 0x13d42e5818f0b2e 0x212c42780010466 0x4442a88530006))) (q (q (w 0x1c0058017109a 0x20143f980d48017 0x200c3fb80010006 0x2e003800b1016) (w 0x4001832f0f91 0x2a4403588948023 0xc00884230156 0x16c01c4011917e)) (q (w 0x20419288b3056e 0x1b244e985771d1a 0x1ec76c87530112 0x5e001871f1342) (w 0x2c42c800b0022 0x108c00e88588023 0x1c2af8001027e 0x41a00dc00b0022)))) (q (q (q (w 0x5409d8af90572 0x2364459840b001a 0x233446a8827117e 0x1c7c4d08ed90d92) (w 0x270c00e84230006 0x44003801b0e12 0x203c00588590016 0x36012800b8016)) (q (w 0x2c0068047101d 0xadc04586a68017 0x71c0bb8bab05c2 0x385c01e8215037e) (w 0x20740558ea71afa 0x197438f89a1027a 0xfe46d3832b0e36 0x37541198f6906e2))) (q (q (w 0x1d4c07687410aee 0x3ba4141813d1db2 0xc00581eb000e 0x183c318400d8992) (w 0x35b412583190c12 0x342af8c53133a 0x196476c87750156 0xc000813d01fa)) (q (w 0x2c19581eb000e 0x3d5c0e38536801b 0x3e6c23d843107fa 0x22d47748ea71aae) (w 0x26e438489dd103a 0x197438f898d01fa 0x21c77e832b0e36 0x3b643a987411ed2))))))) (q (q (q (q (q (w 0x1c001813d1dd2 0x2672008c00b001a 0x34008855f1396 0xc00480ab027a) (w 0x2c19581eb000e 0x369c75d40098002 0x200c3a08f6907f2 0x3ba40048ed90ea6)) (q (w 0x36001800b000e 0xbdc18c8b7b0405 0x38bc29d81bb19d2 0xc76c87531ed2) (w 0x347c5817b0023 0x200c774828301ca 0x1c7c4d080fd0cb2 0xc00581eb0012))) (q (q (w 0x71c1374015800e 0x3ba40088e2f019a 0x1c7c4d080fd0cb2 0x5ec003800b0656) (w 0x3bf40068f8b0006 0x1fcc4028803002a 0x2600581eb0012 0x85c0ba80130499)) (q (w 0x26840dd80010006 0xb1c15f400d8e3e 0x460028001069a 0xc103854119b5) (w 0x4e00080fb000a 0x5600489750009 0x11402a82e90025 0xcfc07d8015001a)))) (q (q (q (w 0x4a414187410012 0x1c00080030016 0x257a005c6430013 0x3a006c005095e) (w 0x308c01b80cd0b96 0x1c6c32e80ab0d8e 0x2425b800711b2 0x2c004800d0846)) (q (w 0x2425b800b002e 0x340038018801b 0x247e28009096e 0x317c1f38b06801b) (w 0xd441fc8159083a 0x1c7c0d2898d092a 0xbc4213843d0716 0x4a4195850d07a6))) (q (q (w 0x24000800d0506 0xadc03e400f8006 0x3bb410988d90572 0x268436480d70466) (w 0x3b643a980890e3e 0x2c0038003194e 0x3419581eb0156 0x329c06683d71166)) (q (w 0x2c00780fd0cb2 0x340f5832b0156 0x45c001800b00ce 0x24002800d0252) (w 0x3400581390f5e 0x94002c0091f8a 0x39417f83208017 0x6ec0538002801b))))) (q (q (w 0x154005828301f6 0x14000833f0006 0x2e00080408007 0x440dd800d0361) (w 0xf6c005828301f6 0x1c0028001067e 0x247412840038006 0x88432180030abe)) (w 0x40038009000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h55 h56 h59 h60 h61 h62 h67 h79 h95 h96 h97 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3971 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1120 82),(R u56 Z2017 56),Z2946⟩,⟨⟨Z405,Z4097,Z405,Z405⟩,(R u82 Z1323 82),(R Z2196 u59 59),Z3463⟩,⟨Z704,(R u62 Z1507 62),(R u62 Z2343 62),Z3697⟩,⟨(R Z941 u3 3),(R u98 Z1836 98),(R (R Z2616 u55 55) u59 59),Z3881⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4005,(R u67 Z173 67),(R u67 Z173 67)⟩,(R (R Z1179 u95 95) u119 119),(R Z2061 u120 120),(R u128 Z3109 128)⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,(R (R Z1367 u31 31) u59 59),(R Z2247 u60 60),Z3536⟩,⟨(R Z747 u31 31),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u63 Z2385 63),Z3745⟩,⟨(R u18 Z983 18),Z1880,Z2693,Z3908⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4032 u60 60),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1214,(R (R Z2112 u73 73) u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z612,Z4141,Z612,Z612⟩,(R Z1418 u60 60),Z2268,Z3591⟩,⟨(R u32 Z791 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2458 u64 64),Z3793⟩,⟨Z1032,(R u34 Z1922 34),(R (R Z2748 u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4055,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1265,(R u98 Z2152 98),Z3341⟩,⟨Z640,(R (R Z1469 u31 31) u61 61),Z2320,Z3641⟩,⟨(R u18 (R u1 Z840 1) 18),(R u67 Z1790 67),(R (R Z2538 u81 81) u97 97),Z3835⟩,⟨(R u18 Z1077 18),Z1965,(R u56 Z2872 56),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z3975 u79 79),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1130,(R u56 Z2025 56),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4105,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1331 82),Z2211,Z3488⟩,⟨Z715,(R u32 Z1514 32),Z2356,Z3718⟩,⟨(R u67 Z951 67),Z1850,Z2630,Z3885⟩⟩,⟨⟨⟨Z184,Z4017,Z184,Z184⟩,(R u32 Z1184 32),Z2065,(R u128 Z3114 128)⟩,⟨⟨Z528,Z4125,Z528,Z528⟩,(R Z1388 u95 95),Z2253,Z3543⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),(R u63 Z2394 63),Z3759⟩,⟨(R u82 Z998 82),(R (R Z1900 u69 69) u97 97),(R Z2699 u120 120),Z3912⟩⟩,⟨⟨⟨Z308,Z4039,Z308,Z308⟩,(R (R Z1234 u96 96) u120 120),Z2117,Z3318⟩,⟨⟨Z616,Z4147,Z616,Z616⟩,Z1429,Z2276,Z3614⟩,⟨(R u32 Z796 32),Z1754,Z2474,Z3803⟩,⟨Z1043,(R u98 Z1937 98),Z2753,Z3933⟩⟩,⟨⟨⟨Z377,Z4059,Z377,Z377⟩,(R (R Z1285 u73 73) u81 81),(R u98 Z2160 98),Z3395⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z1478,(R (R Z2326 u111 111) u125 125),Z3651⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨(R u18 Z1087 18),(R Z1983 u55 55),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3981,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R (R Z1151 u31 31) u55 55),(R u56 Z2031 56),(R u62 Z2971 62)⟩,⟨⟨(R Z483 u2 2),Z4109,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1341,(R (R Z2221 u111 111) u123 123),Z3495⟩,⟨Z720,Z1534,Z2364,Z3724⟩,⟨Z961,Z1860,(R (R Z2645 u119 119) u123 123),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4023,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1190 32),Z2077,(R u62 Z3194 62)⟩,⟨⟨(R u67 Z547 67),Z4130,(R u67 Z547 67),(R u67 Z547 67)⟩,(R (R Z1392 u95 95) u123 123),Z2257,Z3561⟩,⟨Z781,(R u34 Z1720 34),(R u63 Z2401 63),Z3765⟩,⟨(R u82 Z1009 82),Z1905,(R (R Z2721 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨Z315,Z4043,Z315,Z315⟩,Z1242,(R u34 Z2128 34),Z3324⟩,⟨⟨Z622,Z4153,Z622,Z622⟩,(R Z1441 u96 96),Z2294,Z3618⟩,⟨Z818,(R Z1770 u3 3),(R Z2483 u111 111),Z3823⟩,⟨Z1051,(R u98 Z1944 98),(R u62 Z2762 62),(R Z3938 u60 60)⟩⟩,⟨⟨⟨Z395,Z4079,Z395,Z395⟩,(R u18 Z1297 18),Z2170,Z3434⟩,⟨Z685,(R (R Z1497 u95 95) u125 125),Z2330,Z3665⟩,⟨(R u82 Z914 82),(R u34 Z1811 34),(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨(R u82 Z1103 82),(R Z2006 u111 111),Z2920,(R Z3959 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3995,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1158,Z2044,Z2995⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4115,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1355,Z2228,Z3517⟩,⟨Z725,(R u32 Z1618 32),(R Z2378 u126 126),Z3735⟩,⟨(R u18 Z971 18),Z1872,(R u56 Z2654 56),Z3902⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4027,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1199 32),Z2091,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z565,Z4135,Z565,Z565⟩,(R u32 Z1399 32),Z2262,Z3578⟩,⟨(R u32 Z785 32),(R u98 Z1737 98),Z2448,Z3787⟩,⟨Z1021,(R u34 Z1912 34),Z2732,Z3923⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z4048 u60 60),(R Z323 u3 3),(R Z323 u3 3)⟩,Z1256,(R u34 Z2135 34),Z3333⟩,⟨⟨Z632,(R Z4160 u60 60),Z632,Z632⟩,Z1452,(R Z2302 u61 61),Z3633⟩,⟨(R (R Z828 u79 79) u96 96),Z1780,Z2512,Z3830⟩,⟨(R (R Z1070 u69 69) u81 81),Z1955,(R (R Z2800 u120 120) u126 126),Z3944⟩⟩,⟨⟨⟨Z401,Z4087,Z401,Z401⟩,(R u18 Z1306 18),Z2185,Z3451⟩,⟨Z698,(R u32 Z1501 32),(R u62 Z2337 62),Z3683⟩,⟨Z924,(R u98 Z1826 98),Z2597,Z3875⟩,⟨(R u82 Z1113 82),Z2011,(R (R Z2933 u59 59) u61 61),(R Z3965 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3972 u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1121 82),(R u56 Z2019 56),Z2948⟩,⟨⟨(R u1 Z411 1),(R Z4099 u60 60),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1325 82),Z2198,Z3464⟩,⟨Z705,(R u62 Z1510 62),Z2344,Z3703⟩,⟨Z948,(R u98 Z1837 98),(R (R Z2619 u55 55) u59 59),Z3882⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4007,(R u67 Z174 67),(R u67 Z174 67)⟩,(R (R Z1180 u95 95) u119 119),(R Z2062 u120 120),(R u128 Z3110 128)⟩,⟨⟨Z522,Z4121,Z522,Z522⟩,Z1369,(R Z2249 u60 60),Z3539⟩,⟨(R Z748 u31 31),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u63 Z2388 63),Z3749⟩,⟨(R u18 Z984 18),Z1881,(R Z2694 u120 120),Z3909⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4034,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1230 u96 96) u120 120),(R (R Z2114 u73 73) u97 97),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z613,Z4142,Z613,Z613⟩,Z1423,Z2269,Z3595⟩,⟨(R u32 Z793 32),Z1746,(R Z2459 u64 64),Z3799⟩,⟨Z1037,Z1929,(R (R Z2750 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u79 79),Z4056,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1268,(R u98 Z2154 98),Z3351⟩,⟨Z643,(R (R Z1470 u31 31) u61 61),(R (R Z2323 u111 111) u125 125),Z3642⟩,⟨(R u18 Z890 18),(R u67 Z1791 67),(R (R Z2539 u81 81) u97 97),Z3837⟩,⟨(R u18 Z1081 18),Z1971,(R u56 Z2875 56),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z3976 u79 79),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1132,Z2026,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4106,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1332 82),(R (R Z2217 u111 111) u123 123),Z3489⟩,⟨Z716,(R u62 (R u32 Z1515 32) 62),Z2357,Z3719⟩,⟨Z952,Z1852,Z2636,Z3886⟩⟩,⟨⟨⟨Z185,Z4018,Z185,Z185⟩,(R u56 Z1186 56),Z2067,(R u128 Z3115 128)⟩,⟨⟨Z531,Z4126,Z531,Z531⟩,(R (R Z1389 u95 95) u123 123),Z2254,Z3553⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),(R u63 Z2396 63),Z3762⟩,⟨(R u82 Z1000 82),(R (R Z1901 u69 69) u97 97),Z2700,Z3913⟩⟩,⟨⟨⟨Z309,Z4040,Z309,Z309⟩,Z1235,(R u34 Z2119 34),Z3319⟩,⟨⟨Z617,Z4148,Z617,Z617⟩,Z1430,Z2281,Z3615⟩,⟨(R u32 Z797 32),Z1763,(R u128 Z2475 128),Z3806⟩,⟨Z1044,(R u98 Z1938 98),(R u62 (R u56 Z2755 56) 62),Z3934⟩⟩,⟨⟨⟨Z378,Z4060,Z378,Z378⟩,(R (R Z1286 u73 73) u81 81),(R u98 Z2161 98),Z3397⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1490,(R Z2327 u125 125),Z3654⟩,⟨(R u82 Z909 82),(R u34 Z1801 34),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R u18 Z1088 18),(R Z1984 u55 55),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3983,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R (R Z1153 u31 31) u55 55),Z2039,(R u62 Z2972 62)⟩,⟨⟨Z497,Z4111,Z497,Z497⟩,Z1343,(R (R Z2222 u111 111) u123 123),Z3496⟩,⟨Z721,(R (R Z1548 u96 96) u126 126),Z2368,Z3726⟩,⟨(R u67 Z962 67),Z1866,(R (R Z2646 u119 119) u123 123),Z3898⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4024,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u56 (R u32 Z1191 32) 56),Z2080,(R u62 Z3195 62)⟩,⟨⟨Z548,(R Z4131 u60 60),Z548,Z548⟩,(R (R Z1393 u95 95) u123 123),Z2258,Z3572⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),(R u63 Z2402 63),Z3773⟩,⟨(R u82 Z1010 82),(R u34 Z1906 34),(R (R Z2722 u55 55) u61 61),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z316,Z4044,Z316,Z316⟩,Z1247,(R u34 Z2131 34),Z3325⟩,⟨⟨Z628,Z4155,Z628,Z628⟩,(R Z1442 u96 96),(R Z2297 u61 61),Z3619⟩,⟨Z821,Z1777,Z2488,Z3826⟩,⟨Z1053,(R u98 Z1948 98),(R u62 (R u56 Z2767 56) 62),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z398,Z4081,Z398,Z398⟩,(R u18 Z1299 18),Z2172,Z3445⟩,⟨Z692,(R Z1498 u125 125),Z2331,Z3670⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1813 34),(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨(R u82 Z1107 82),(R (R Z2008 u111 111) u119 119),Z2921,(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3997,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1167,Z2046,(R Z3016 u126 126)⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,(R (R Z1363 u31 31) u59 59),Z2230,Z3521⟩,⟨Z726,(R u32 Z1620 32),(R Z2379 u126 126),Z3738⟩,⟨(R u18 Z972 18),Z1874,(R Z2671 u60 60),Z3904⟩⟩,⟨⟨⟨Z287,Z4028,Z287,Z287⟩,(R u56 (R u32 Z1200 32) 56),Z2093,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z575,Z4136,Z575,Z575⟩,(R u32 Z1400 32),Z2265,Z3579⟩,⟨Z786,(R u98 Z1739 98),Z2450,Z3789⟩,⟨Z1023,(R u34 Z1916 34),Z2736,Z3924⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4051,(R u67 Z332 67),(R u67 Z332 67)⟩,Z1259,(R u98 Z2145 98),Z3335⟩,⟨⟨Z633,(R Z4165 u60 60),Z633,Z633⟩,Z1453,Z2307,Z3635⟩,⟨(R u18 (R u1 Z833 1) 18),(R u67 Z1781 67),Z2513,Z3831⟩,⟨(R (R Z1072 u69 69) u81 81),Z1958,(R (R Z2801 u120 120) u126 126),Z3945⟩⟩,⟨⟨⟨Z402,Z4088,Z402,Z402⟩,(R u82 Z1316 82),(R Z2191 u59 59),Z3456⟩,⟨Z700,(R u32 Z1502 32),(R u62 Z2339 62),Z3684⟩,⟨Z935,(R u98 Z1827 98),Z2598,Z3877⟩,⟨(R u82 Z1114 82),Z2013,(R (R Z2934 u59 59) u61 61),(R Z3967 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z3973 u79 79),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1126,Z2020,Z2958⟩,⟨⟨(R u1 Z417 1),Z4103,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1328 82),Z2200,Z3465⟩,⟨Z707,(R u32 Z1512 32),(R u62 Z2345 62),Z3706⟩,⟨(R u67 Z949 67),(R u98 Z1839 98),(R (R Z2620 u55 55) u59 59),Z3883⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4011,(R u67 Z175 67),(R u67 Z175 67)⟩,(R (R Z1181 u95 95) u119 119),(R Z2063 u120 120),Z3111⟩,⟨⟨Z524,(R Z4122 u60 60),Z524,Z524⟩,Z1370,Z2250,Z3540⟩,⟨(R Z749 u31 31),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u63 Z2390 63),Z3756⟩,⟨(R u18 Z985 18),Z1886,(R Z2695 u120 120),Z3910⟩⟩,⟨⟨⟨Z300,Z4036,Z300,Z300⟩,(R (R Z1232 u96 96) u120 120),(R (R Z2115 u73 73) u97 97),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128)⟩,⟨⟨Z614,Z4143,Z614,Z614⟩,Z1424,Z2270,Z3596⟩,⟨(R u32 Z794 32),Z1751,(R Z2460 u64 64),Z3800⟩,⟨Z1038,(R u98 Z1932 98),(R Z2751 u125 125),Z3931⟩⟩,⟨⟨⟨Z353,Z4057,Z353,Z353⟩,Z1274,(R u98 Z2157 98),Z3384⟩,⟨Z654,(R (R Z1471 u31 31) u61 61),(R Z2324 u111 111),Z3644⟩,⟨(R u18 (R Z900 u2 2) 18),(R u67 Z1792 67),Z2541,Z3839⟩,⟨(R u18 Z1082 18),(R Z1979 u55 55),(R u56 Z2878 56),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z3978 u79 79),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1135,(R u56 Z2028 56),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4107,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1334 82),(R (R Z2219 u111 111) u123 123),Z3491⟩,⟨Z718,(R u62 (R u32 Z1516 32) 62),Z2359,Z3721⟩,⟨(R u67 Z953 67),Z1854,(R (R Z2641 u119 119) u123 123),Z3895⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4020,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u32 Z1187 32),Z2070,(R u128 Z3116 128)⟩,⟨⟨(R Z536 u3 3),Z4127,(R Z536 u3 3),(R Z536 u3 3)⟩,(R (R Z1390 u95 95) u123 123),Z2255,Z3559⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),(R u63 Z2398 63),Z3763⟩,⟨(R u82 Z1007 82),(R (R Z1903 u69 69) u97 97),Z2706,Z3915⟩⟩,⟨⟨⟨Z310,Z4041,Z310,Z310⟩,Z1236,(R u34 Z2122 34),Z3321⟩,⟨⟨Z618,(R Z4149 u60 60),Z618,Z618⟩,Z1436,Z2283,Z3616⟩,⟨Z814,(R Z1768 u3 3),(R u128 Z2477 128),Z3808⟩,⟨Z1046,(R u98 Z1942 98),(R u56 Z2756 56),Z3935⟩⟩,⟨⟨⟨Z379,Z4062,Z379,Z379⟩,Z1288,(R u98 Z2163 98),Z3412⟩,⟨Z671,(R (R Z1495 u95 95) u125 125),(R (R Z2328 u111 111) u125 125),Z3661⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R u18 Z1089 18),Z1985,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3985,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R (R Z1154 u31 31) u55 55),Z2041,(R Z2989 u60 60)⟩,⟨⟨Z498,(R Z4112 u60 60),Z498,Z498⟩,Z1344,Z2223,Z3498⟩,⟨Z722,(R (R Z1552 u96 96) u126 126),Z2370,Z3732⟩,⟨(R u67 Z963 67),Z1867,Z2647,Z3900⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4025,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u56 Z1192 56),Z2086,(R u62 Z3196 62)⟩,⟨⟨(R u67 Z558 67),Z4133,(R u67 Z558 67),(R u67 Z558 67)⟩,Z1394,Z2259,Z3575⟩,⟨(R u32 Z783 32),(R u98 Z1735 98),Z2435,Z3774⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),(R (R Z2724 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨Z320,Z4045,Z320,Z320⟩,Z1248,(R u34 Z2132 34),Z3327⟩,⟨⟨Z630,(R Z4156 u60 60),Z630,Z630⟩,(R Z1446 u96 96),(R Z2299 u61 61),Z3620⟩,⟨(R (R Z826 u79 79) u96 96),Z1778,Z2499,Z3827⟩,⟨Z1058,(R u98 Z1949 98),(R u62 (R u56 Z2768 56) 62),Z3941⟩⟩,⟨⟨⟨Z399,Z4083,Z399,Z399⟩,(R u18 Z1302 18),Z2174,Z3446⟩,⟨Z694,(R (R Z1499 u95 95) u125 125),(R u62 Z2332 62),Z3671⟩,⟨Z917,(R u34 Z1814 34),(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨(R u82 Z1108 82),(R (R Z2009 u111 111) u119 119),Z2922,(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3999,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R Z1176 u95 95),Z2052,(R Z3017 u126 126)⟩,⟨⟨Z513,Z4117,Z513,Z513⟩,(R (R Z1364 u31 31) u59 59),Z2236,Z3524⟩,⟨Z729,(R u32 Z1623 32),(R Z2380 u126 126),Z3739⟩,⟨(R u18 Z974 18),Z1875,Z2681,Z3906⟩⟩,⟨⟨⟨Z288,Z4029,Z288,Z288⟩,(R u56 (R u32 Z1202 32) 56),Z2096,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z588,Z4138,Z588,Z588⟩,(R u32 Z1406 32),Z2266,Z3582⟩,⟨(R u32 Z787 32),(R u98 Z1740 98),Z2453,Z3791⟩,⟨Z1025,(R u34 Z1917 34),Z2745,Z3926⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4053,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1260,(R u98 Z2148 98),Z3337⟩,⟨Z634,Z1455,Z2309,Z3637⟩,⟨(R u18 (R u1 Z836 1) 18),(R u67 Z1782 67),Z2525,Z3832⟩,⟨(R (R Z1074 u69 69) u81 81),Z1959,(R (R Z2805 u120 120) u126 126),Z3947⟩⟩,⟨⟨⟨Z403,Z4091,Z403,Z403⟩,(R u82 Z1319 82),(R Z2193 u59 59),Z3460⟩,⟨Z701,(R u32 Z1503 32),(R u62 Z2341 62),Z3686⟩,⟨(R Z938 u3 3),(R u98 Z1828 98),Z2610,Z3878⟩,⟨(R u82 Z1115 82),(R u56 Z2014 56),(R (R Z2935 u59 59) u61 61),(R Z3969 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z3974 u79 79),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1129,(R u56 Z2021 56),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4104,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),Z2205,Z3467⟩,⟨Z710,(R u62 (R u32 Z1513 32) 62),Z2351,Z3716⟩,⟨Z950,(R u98 Z1841 98),Z2623,Z3884⟩⟩,⟨⟨⟨(R u67 Z176 67),(R Z4013 u60 60),(R u67 Z176 67),(R u67 Z176 67)⟩,Z1182,Z2064,Z3112⟩,⟨⟨Z525,Z4124,Z525,Z525⟩,Z1381,Z2252,Z3542⟩,⟨(R Z750 u31 31),(R u34 (R u1 Z1663 1) 34),(R u63 Z2392 63),Z3758⟩,⟨(R u82 Z997 82),Z1892,(R Z2696 u120 120),Z3911⟩⟩,⟨⟨⟨Z302,Z4038,Z302,Z302⟩,(R (R Z1233 u96 96) u120 120),(R (R Z2116 u73 73) u97 97),Z3317⟩,⟨⟨Z615,Z4144,Z615,Z615⟩,Z1428,Z2275,Z3613⟩,⟨Z795,Z1752,(R u128 Z2473 128),Z3801⟩,⟨Z1039,(R u98 Z1936 98),(R (R Z2752 u119 119) u125 125),Z3932⟩⟩,⟨⟨⟨Z361,Z4058,Z361,Z361⟩,(R (R Z1282 u73 73) u81 81),(R u98 Z2158 98),Z3385⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R (R Z1473 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3649⟩,⟨(R u82 Z906 82),Z1799,(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨(R u18 Z1083 18),(R Z1982 u55 55),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z3979 u60 60) u79 79),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1141,Z2029,Z2965⟩,⟨⟨(R u1 Z426 1),Z4108,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1337,(R Z2220 u123 123),Z3493⟩,⟨Z719,Z1532,Z2362,Z3722⟩,⟨(R u67 Z960 67),Z1855,(R (R Z2642 u119 119) u123 123),Z3896⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4022,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u56 Z1189 56),Z2076,(R Z3121 u123 123)⟩,⟨⟨(R u67 Z546 67),Z4128,(R u67 Z546 67),(R u67 Z546 67)⟩,(R Z1391 u123 123),Z2256,Z3560⟩,⟨(R u32 Z780 32),(R u34 Z1719 34),(R u63 Z2399 63),Z3764⟩,⟨(R u82 Z1008 82),(R (R Z1904 u69 69) u97 97),Z2719,(R Z3916 u60 60)⟩⟩,⟨⟨⟨Z314,Z4042,Z314,Z314⟩,Z1239,(R u34 Z2125 34),Z3323⟩,⟨⟨Z621,(R Z4150 u60 60),Z621,Z621⟩,Z1440,Z2285,Z3617⟩,⟨Z816,(R Z1769 u3 3),(R u128 Z2481 128),Z3809⟩,⟨Z1048,(R u98 Z1943 98),(R u56 Z2757 56),Z3937⟩⟩,⟨⟨⟨Z392,(R Z4063 u60 60),Z392,Z392⟩,(R u18 Z1290 18),Z2166,Z3424⟩,⟨Z679,(R (R Z1496 u95 95) u125 125),Z2329,Z3663⟩,⟨(R u82 Z912 82),(R u34 Z1810 34),(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨(R u18 Z1094 18),(R (R Z2005 u111 111) u119 119),Z2912,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3993,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R (R Z1155 u31 31) u55 55),Z2042,Z2994⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4114,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1349,Z2224,Z3505⟩,⟨Z723,(R u32 Z1617 32),(R Z2376 u126 126),Z3733⟩,⟨Z970,Z1868,(R u56 Z2653 56),Z3901⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4026,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u56 (R u32 Z1197 32) 56),Z2089,(R u62 Z3197 62)⟩,⟨⟨(R (R Z561 u73 73) u79 79),Z4134,(R (R Z561 u73 73) u79 79),(R (R Z561 u73 73) u79 79)⟩,(R u32 Z1395 32),Z2261,Z3577⟩,⟨Z784,(R u98 Z1736 98),Z2446,Z3784⟩,⟨(R u82 Z1012 82),(R u34 Z1911 34),(R (R Z2726 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4047,(R Z322 u3 3),(R Z322 u3 3)⟩,Z1251,(R u34 Z2134 34),Z3328⟩,⟨⟨Z631,Z4159,Z631,Z631⟩,Z1447,(R Z2300 u61 61),Z3632⟩,⟨(R (R Z827 u79 79) u96 96),(R u67 Z1779 67),Z2511,Z3829⟩,⟨Z1064,(R u98 Z1950 98),Z2789,Z3943⟩⟩,⟨⟨⟨Z400,Z4085,Z400,Z400⟩,(R u18 Z1303 18),Z2179,Z3449⟩,⟨Z695,Z1500,(R u62 Z2335 62),Z3680⟩,⟨Z922,Z1824,Z2594,Z3874⟩,⟨(R u82 Z1109 82),(R (R Z2010 u111 111) u119 119),Z2932,(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4002,(R u67 Z172 67),(R u67 Z172 67)⟩,(R (R Z1177 u95 95) u119 119),Z2055,(R u128 Z3108 128)⟩,⟨⟨Z518,Z4118,Z518,Z518⟩,(R (R Z1366 u31 31) u59 59),Z2241,Z3525⟩,⟨Z735,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2381 u126 126),Z3741⟩,⟨(R u18 Z981 18),Z1877,Z2682,Z3907⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4031,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1211,Z2102,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z597,(R Z4139 u60 60),Z597,Z597⟩,(R u32 Z1411 32),Z2267,Z3589⟩,⟨(R u32 Z789 32),(R u98 Z1742 98),(R Z2456 u64 64),Z3792⟩,⟨Z1027,(R u34 Z1918 34),(R (R Z2747 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨Z336,Z4054,Z336,Z336⟩,Z1262,(R u98 Z2151 98),Z3339⟩,⟨Z639,Z1464,Z2311,Z3639⟩,⟨(R u18 (R u1 Z838 1) 18),Z1789,(R (R Z2537 u81 81) u97 97),Z3833⟩,⟨Z1076,Z1962,(R u56 Z2871 56),Z3949⟩⟩,⟨⟨⟨Z404,Z4093,Z404,Z404⟩,(R u82 Z1322 82),(R Z2195 u59 59),Z3462⟩,⟨Z703,(R u62 (R u32 Z1504 32) 62),Z2342,Z3688⟩,⟨(R Z940 u3 3),(R u98 Z1829 98),(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨(R u82 Z1119 82),Z2016,(R (R Z2938 u59 59) u61 61),(R Z3970 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
