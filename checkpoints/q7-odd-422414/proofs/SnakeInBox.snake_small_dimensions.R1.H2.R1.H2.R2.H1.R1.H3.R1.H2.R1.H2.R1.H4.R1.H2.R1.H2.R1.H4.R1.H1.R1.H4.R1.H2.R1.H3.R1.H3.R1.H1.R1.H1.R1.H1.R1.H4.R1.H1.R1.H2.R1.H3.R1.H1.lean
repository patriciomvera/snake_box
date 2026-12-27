import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126454307012636) (lf 90119) (lf 90119)) (lf 15637881001) (lf 14832738445) (lf 7584194605)) (node (lf 5301739535) (lf 132503030849709) (lf 133605092925651) (lf 136905574121688)) (node (lf 1677910035) (lf 101167352135830) (lf 123709622509781) (lf 3277107)) (node (lf 33537051025421) (lf 1745101) (lf 778331) (lf 3244397))) (node (node (node (lf 10134610055) (lf 136351656640566) (lf 10134610055) (lf 10134610055)) (lf 4094009387) (lf 114363102478478) (lf 132506789224625)) (node (lf 1187857) (lf 63225610002451) (lf 6241853525) (lf 3129438)) (node (lf 118207768879239) (lf 101717107974297) (lf 9150593986187843240136) (lf 3506497)) (node (lf 123705863938201) (lf 127007486173319) (lf 123709823778976) (lf 3449251))) (node (node (node (lf 1812062219) (lf 133054732320846) (lf 1812062219) (lf 1812062219)) (lf 8707709976289488486540) (lf 101553901283135817486237712) (lf 16443662515)) (node (lf 3422724115) (lf 3825639475) (lf 9003002018649834406036) (lf 3457297)) (node (lf 119307817394325) (lf 1414163272302936090) (lf 14698504347) (lf 3457359)) (node (lf 56628540203047) (lf 15638012103) (lf 127008828350631) (lf 83572547584016))) (node (node (node (lf 95117487743115) (lf 1835104) (lf 95117487743115) (lf 95117487743115)) (lf 96768768688270) (lf 132506252353681) (lf 136905641320661)) (node (lf 14161436819) (lf 16443220149) (lf 1777753) (lf 3178789)) (node (lf 6107127827) (lf 499741) (lf 123709890977997) (lf 3473755)) (node (lf 1035927981531652230) (lf 113263389532298) (lf 136905372803303) (lf 102264782405656)))) (node (node (node (node (lf 1204363) (lf 136349911810076) (lf 1204363) (lf 1204363)) (lf 1342097980676988938) (lf 44535523139599) (lf 16108069036)) (node (lf 5301723143) (lf 132503030833297) (lf 133605361377491) (lf 136904768684216)) (node (lf 47832447000599) (lf 1515577) (lf 136904298930391) (lf 3506487)) (node (lf 8117288054694580748428) (lf 56630687899719) (lf 1843297) (lf 3408241))) (node (node (node (lf 13355901063) (lf 123157785346106) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 53331750412365) (lf 132506990543024)) (node (lf 114908697043081) (lf 11289920815357093109778) (lf 6241820693) (lf 3227907)) (node (lf 819738705199775878) (lf 136901614297241) (lf 1794139) (lf 3195205)) (node (lf 123156108116120) (lf 1035945575462789254) (lf 1884387) (lf 3219847))) (node (node (node (lf 5033385995) (lf 126458199326806) (lf 5033385995) (lf 5033385995)) (lf 26941189316623) (lf 123709085573321) (lf 16309313715)) (node (lf 3422773267) (lf 3825639445) (lf 12617996333166656897094) (lf 3375385)) (node (lf 119307817394313) (lf 12550824091) (lf 53332555817037) (lf 3162451)) (node (lf 10847144912192706764806) (lf 15638143177) (lf 127558852591782) (lf 102264245534736))) (node (node (node (lf 112711552835723) (lf 1884262) (lf 112711552835723) (lf 112711552835723)) (lf 3288719405) (lf 8855446076609772716176) (lf 134706416484532)) (node (lf 99516071190675) (lf 31339772796951) (lf 66526963769431) (lf 3309861)) (node (lf 85232590957988797898440714) (lf 103916332548252) (lf 123709890928797) (lf 3375457)) (node (lf 3825606697) (lf 6241755211) (lf 136904835915945) (lf 123155503644696)))) (node (node (node (node (lf 2617319431) (lf 102266795671606) (lf 2617319431) (lf 2617319431)) (lf 102815948431499) (lf 12322848423588720623630) (lf 62129722499121)) (node (lf 113809185431691) (lf 1080961229026328720) (lf 981902380739747986) (lf 1794235)) (node (lf 3691175943) (lf 8120639543) (lf 136903762043033) (lf 3391803)) (node (lf 8117414157133615890572) (lf 12027736546106405347334) (lf 1585320401457315920) (lf 3391859))) (node (node (node (lf 92919001325703) (lf 133053390143546) (lf 92919001325703) (lf 92919001325703)) (lf 11611234445) (lf 62128917192783) (lf 64329148555347)) (node (lf 114910844690577) (lf 102816485367955) (lf 16443416787) (lf 3326211)) (node (lf 963870385950048390) (lf 1116994424494424216) (lf 12765570287955625000986) (lf 3342661)) (node (lf 434221) (lf 7047028807) (lf 56631493189671) (lf 3441021))) (node (node (node (lf 10403045515) (lf 136353804124246) (lf 10403045515) (lf 10403045515)) (lf 1360112928808026126) (lf 123709085573265) (lf 2007157)) (node (lf 10403094675) (lf 12416622771) (lf 119311441748167) (lf 3326235)) (node (lf 7969822190145161576596) (lf 4094124085) (lf 6241869901) (lf 3359063)) (node (lf 127005875314855) (lf 50033081294923) (lf 62129454243881) (lf 123154966773776))) (node (node (node (lf 112711552966797) (lf 1966192) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688721) (lf 63228026216531) (lf 66527500640313)) (node (lf 117110136283283) (lf 1396146674501730326) (lf 66526426882073) (lf 3244331)) (node (lf 120407060603019) (lf 175925887434800) (lf 1008927827197264028) (lf 3514795)) (node (lf 11879653543) (lf 7315628109) (lf 136904835670185) (lf 133051108442136)))) (node (node (node (node (lf 2617434119) (lf 123157516910646) (lf 2617434119) (lf 2617434119)) (lf 102266125508746) (lf 114912858267791) (lf 1657386792527724592)) (node (lf 113811198697611) (lf 32439284441139) (lf 1744981) (lf 208914994790492)) (node (lf 84023517546404981246148614) (lf 3825541145) (lf 136904298930377) (lf 3375425)) (node (lf 157236471218190) (lf 113812943986823) (lf 123709622460577) (lf 3252619))) (node (node (node (lf 900812294115631238) (lf 123159127523406) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906250925) (lf 62128917192777) (lf 1666395641519685682)) (node (lf 7674638256168252850316) (lf 1089971177462849682) (lf 14564368533) (lf 3514795)) (node (lf 10330573028832560988168) (lf 33539064422427) (lf 14832853203) (lf 3162443)) (node (lf 1482925) (lf 7047159881) (lf 1612345298024710182) (lf 3441023))) (node (node (node (lf 13624369291) (lf 131956025983066) (lf 13624369291) (lf 13624369291)) (lf 96218744414351) (lf 132505178579089) (lf 7852679253)) (node (lf 12013723795) (lf 12685090997) (lf 118761685926086) (lf 3440927)) (node (lf 1269787) (lf 4094124077) (lf 6510321741) (lf 3539287)) (node (lf 127005875298439) (lf 120410416455883) (lf 66528037642281) (lf 133050571571216))) (node (node (node (lf 1171471) (lf 136355548954736) (lf 1171471) (lf 1171471)) (lf 7583703081) (lf 12470404365078758055954) (lf 1693419987324829752)) (node (lf 954862087250813074) (lf 101717107859607) (lf 53332287234073) (lf 3506479)) (node (lf 981886983818403986) (lf 696397) (lf 6510338127) (lf 3457383)) (node (lf 12416589993) (lf 13758980237) (lf 1117020816129196200) (lf 113260167282716))))) (node (node (node (node (node (lf 141838208024582) (lf 1277980) (lf 141838208024582) (lf 141838208024582)) (lf 15637749897) (lf 15906480269) (lf 1639371844329504812)) (node (lf 3154239499) (lf 97318524493969) (lf 118211795902611) (lf 136905574121656)) (node (lf 1677910023) (lf 828762948696850582) (lf 136903762043093) (lf 3309875)) (node (lf 10478164998020038606868) (lf 14228750536) (lf 6376054863) (lf 3309933))) (node (node (node (lf 11208351879) (lf 113262180548666) (lf 11208351879) (lf 11208351879)) (lf 7315234859) (lf 114363102445710) (lf 132506990739664)) (node (lf 10035389090457605750796) (lf 63225878437907) (lf 7852466261) (lf 3162371)) (node (lf 118209782161559) (lf 136901614297269) (lf 8265118743802991411352) (lf 3522881)) (node (lf 123705863938193) (lf 127008023044231) (lf 123709555343520) (lf 3506553))) (node (node (node (lf 2885804043) (lf 136353267253326) (lf 2885804043) (lf 2885804043)) (lf 1433647) (lf 123709085573325) (lf 134706483716307)) (node (lf 1812127763) (lf 4094074931) (lf 1761367) (lf 3178773)) (node (lf 119307280490633) (lf 12685107379) (lf 990912328639266970) (lf 3490127)) (node (lf 56628003266567) (lf 14564335817) (lf 127558852821190) (lf 85771570872336))) (node (node (node (lf 112709673787531) (lf 131956428636256) (lf 112709673787531) (lf 112709673787531)) (lf 96768768655502) (lf 8855446076609906966728) (lf 136905641320629)) (node (lf 7748434236364146507923) (lf 16443154581) (lf 53332287348821) (lf 3195173)) (node (lf 3959644171) (lf 103916399665309) (lf 123709890977949) (lf 3490139)) (node (lf 1384489) (lf 119860459298954) (lf 132506789404873) (lf 113259898847256)))) (node (node (node (node (lf 9799024774) (lf 100067235512366) (lf 9799024774) (lf 9799024774)) (lf 1342104577746755594) (lf 44535523106831) (lf 15906472108)) (node (lf 5301985295) (lf 132503030800529) (lf 120410953375891) (lf 1121530463204868280)) (node (lf 3691175955) (lf 3825655861) (lf 123709622509721) (lf 3522871)) (node (lf 8117414157133615939732) (lf 56629748359175) (lf 53332555800657) (lf 3457393))) (node (node (node (lf 13356032135) (lf 126456320278586) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 62127843434573) (lf 132506722107568)) (node (lf 114910844559501) (lf 102816619602099) (lf 7852433429) (lf 3260675)) (node (lf 963853893275631750) (lf 136901614280857) (lf 51133398278171) (lf 3227973)) (node (lf 123156108116112) (lf 1646665) (lf 1982691) (lf 3375485))) (node (node (node (lf 9597722763) (lf 1753174) (lf 9597722763) (lf 9597722763)) (lf 1360113478899417126) (lf 132505178595529) (lf 16309182643)) (node (lf 5570256915) (lf 7852204085) (lf 12617996333166656897046) (lf 3490073)) (node (lf 119309428072601) (lf 12550758555) (lf 6510321755) (lf 3277139)) (node (lf 100617059377319) (lf 15638012041) (lf 127008761233574) (lf 113259361976336))) (node (node (node (lf 95118293082253) (lf 131956831289446) (lf 95118293082253) (lf 95118293082253)) (lf 3288719401) (lf 1728595) (lf 136355885252788)) (node (lf 117108257235091) (lf 31339772698647) (lf 53332287348761) (lf 3326245)) (node (lf 102814874558611) (lf 103916332482716) (lf 123709890863261) (lf 3408225)) (node (lf 3288670217) (lf 6241787981) (lf 136905372803273) (lf 126454038577176)))) (node (node (node (node (lf 1543626759) (lf 113261912113206) (lf 1543626759) (lf 1543626759)) (lf 102816082649227) (lf 12322848423588720590862) (lf 62129454063665)) (node (lf 96216999387271) (lf 1080961229026295952) (lf 1089988771796639890) (lf 16242131130)) (node (lf 5838659591) (lf 66524279136281) (lf 136904298930389) (lf 3506491)) (node (lf 1812127759) (lf 12027736550504451858438) (lf 123709890961617) (lf 3424627))) (node (node (node (lf 92919001391241) (lf 136351925076026) (lf 92919001391241) (lf 92919001391241)) (lf 15906218155) (lf 53331750412305) (lf 64329148424243)) (node (lf 6493974569610265067656) (lf 102816619585683) (lf 14295916693) (lf 3350935)) (node (lf 1253401) (lf 1531963) (lf 12765570287955624935450) (lf 3162439)) (node (lf 160532187676712) (lf 5973352521) (lf 1612345848116297798) (lf 3359103))) (node (node (node (lf 11476787339) (lf 123159932829786) (lf 11476787339) (lf 11476787339)) (lf 97318524510375) (lf 132505178595473) (lf 8121131123)) (node (lf 12013707411) (lf 12685058227) (lf 119311441748119) (lf 3391773)) (node (lf 7969822186296669536392) (lf 4094124077) (lf 6241869853) (lf 3408215)) (node (lf 100617059360903) (lf 50033081278475) (lf 66527500755017) (lf 126453501706256))) (node (node (node (lf 918828891648401546) (lf 1982578) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288702993) (lf 50033618214931) (lf 1693419988130267224)) (node (lf 117108525703317) (lf 1396146124410372118) (lf 66526963769429) (lf 3309867)) (node (lf 120409073868947) (lf 21475328056) (lf 995415378645057692) (lf 3539297)) (node (lf 12416524455) (lf 14027432139) (lf 1117024664621465800) (lf 136349643374616)))) (node (node (node (node (lf 4764917767) (lf 126456051843126) (lf 4764917767) (lf 4764917767)) (lf 102266259726474) (lf 113813078204559) (lf 1657386792259289136)) (node (lf 113811198697607) (lf 63225610018867) (lf 5973385299) (lf 208914994790460)) (node (lf 100615582834835) (lf 8120639529) (lf 123709622395033) (lf 3408193)) (node (lf 157236471185422) (lf 127008023060679) (lf 123709823844560) (lf 3375481))) (node (node (node (lf 900812294652502150) (lf 126457662455886) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992653) (lf 53331750363153) (lf 1666395090623021106)) (node (lf 7674638256168252850312) (lf 1089973376486105234) (lf 16443482325) (lf 3547567)) (node (lf 101715631349911) (lf 11584825526706189451290) (lf 121510733439131) (lf 3244363)) (node (lf 12081004712) (lf 7047028745) (lf 128108608643271) (lf 3473791))) (node (node (node (lf 13624500363) (lf 133055537627226) (lf 13624500363) (lf 13624500363)) (lf 792729753094504590) (lf 132506252353737) (lf 8121131093)) (node (lf 14161207443) (lf 12416622741) (lf 118761685926038) (lf 3473695)) (node (lf 3959660571) (lf 4094124061) (lf 53332555702301) (lf 3211609)) (node (lf 819750800968704134) (lf 113813212455051) (lf 13282160193960348811304) (lf 136349106503696))) (node (node (node (lf 1140973579) (lf 136355683172466) (lf 1140973579) (lf 1140973579)) (lf 7583703057) (lf 12470512451469814947858) (lf 136905641238745)) (node (lf 954862087519248530) (lf 100617327796375) (lf 66526963769369) (lf 3522863)) (node (lf 981886983818403978) (lf 178126521466952) (lf 794719) (lf 3211625)) (node (lf 11879653513) (lf 14832771277) (lf 1117024664621220008) (lf 117658213859356))))) (node (node (node (node (node (lf 1138823) (lf 131951865233436) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 8707854109071898132620) (lf 132507057627309)) (node (lf 5301723147) (lf 132503030849705) (lf 133605361361107) (lf 136905573990584)) (node (lf 3691192343) (lf 101167352037526) (lf 119311441764505) (lf 3359031)) (node (lf 10478164998020038606860) (lf 1630279) (lf 778327) (lf 3285391))) (node (node (node (lf 13355835527) (lf 117660227125306) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 113813011087502) (lf 132506990739632)) (node (lf 88520417992841) (lf 11289668611578937106450) (lf 5973385237) (lf 3187075)) (node (lf 118209782145171) (lf 101717107875993) (lf 9150562459341049888920) (lf 3547567)) (node (lf 123705863905425) (lf 963883583378350214) (lf 1013430876934635680) (lf 3539321))) (node (node (node (lf 5033287691) (lf 119861129461846) (lf 5033287691) (lf 5033287691)) (lf 26941189349415) (lf 132505178595533) (lf 134706483585203)) (node (lf 3422740499) (lf 7852171315) (lf 48934106587159) (lf 3277077)) (node (lf 119309428007061) (lf 12685107371) (lf 1810525) (lf 3539279)) (node (lf 56628540137479) (lf 15638077641) (lf 127558852821158) (lf 95667175669776))) (node (node (node (lf 95118293049483) (lf 133055940280416) (lf 95118293049483) (lf 95118293049483)) (lf 96218677297294) (lf 8265082710607389065360) (lf 136905641074869)) (node (lf 10182981059645553156114) (lf 9002857885867424759956) (lf 66526426882133) (lf 3227941)) (node (lf 6107127819) (lf 103916399599773) (lf 121510733455517) (lf 3539291)) (node (lf 3288670247) (lf 1679437) (lf 132506789404841) (lf 117657945423896)))) (node (node (node (node (lf 1105927) (lf 1425454) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 43435743043599) (lf 1974385)) (node (lf 81605370723237347941498886) (lf 797232803100295312) (lf 133605092909203) (lf 1990875)) (node (lf 5838659603) (lf 3825655849) (lf 136903762043081) (lf 3211577)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 1585320401457348696) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 1523770) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686315) (lf 53331750412361) (lf 1085497268139327664)) (node (lf 114909770817673) (lf 100617462112403) (lf 14564368595) (lf 3285391)) (node (lf 963870386017198226) (lf 136901614182553) (lf 51133398212635) (lf 3260741)) (node (lf 123156108083344) (lf 5436416071) (lf 1892455) (lf 3391869))) (node (node (node (lf 11476770955) (lf 131955757547606) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417102) (lf 114912858284177) (lf 133605898215603)) (node (lf 5570453523) (lf 4094074901) (lf 12617996333166656798742) (lf 3522841)) (node (lf 6789122479188201341064) (lf 846779546229620890) (lf 53332555816989) (lf 3293523)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 1908841) (lf 117657408552976))) (node (node (node (lf 112710479126669) (lf 133056342933606) (lf 112710479126669) (lf 112710479126669)) (lf 3288719377) (lf 63227757764691) (lf 2039929)) (node (lf 99516339626131) (lf 1396146674501828646) (lf 66526426882121) (lf 3162407)) (node (lf 120407060603027) (lf 103915929829532) (lf 1008927827197329612) (lf 3440993)) (node (lf 7046832169) (lf 7315529805) (lf 136905372803241) (lf 1245208)))) (node (node (node (node (lf 2617368583) (lf 117659958689846) (lf 2617368583) (lf 2617368583)) (lf 102266259734699) (lf 12322848423038629232654) (lf 1657386792527921232)) (node (lf 113809185431687) (lf 1080961228892078224) (lf 1089990970819895442) (lf 7852499005)) (node (lf 5838921751) (lf 3825639449) (lf 123709622493337) (lf 3522875)) (node (lf 157231907782670) (lf 118211393167559) (lf 123709890961569) (lf 3309941))) (node (node (node (lf 110511187435657) (lf 117661569302606) (lf 110511187435657) (lf 110511187435657)) (lf 12685025453) (lf 62127843434513) (lf 63228563054643)) (node (lf 7674566190327676371080) (lf 133603213631667) (lf 14832836821) (lf 3449251)) (node (lf 48932092846103) (lf 33539064487979) (lf 12765570287405265141786) (lf 3293511)) (node (lf 1417385) (lf 7047094345) (lf 1612345848116297766) (lf 3383707))) (node (node (node (lf 13624270987) (lf 126458467762266) (lf 13624270987) (lf 13624270987)) (lf 97318524510351) (lf 132506252353741) (lf 66528306159701)) (node (lf 14161191059) (lf 12148170901) (lf 119311441649815) (lf 3359007)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 6510321749) (lf 3424599)) (node (lf 127005875364007) (lf 1486230763086635018) (lf 66527500754985) (lf 1179664))) (node (node (node (lf 918828892453707914) (lf 2031736) (lf 918828892453707914) (lf 918828892453707914)) (lf 7583703085) (lf 63227757748243) (lf 1693419988130267192)) (node (lf 117110136316053) (lf 101717107957927) (lf 53332287332377) (lf 3326251)) (node (lf 120409073868939) (lf 21475328048) (lf 6510338139) (lf 3359079)) (node (lf 11342766217) (lf 14832738507) (lf 1117024664621465768) (lf 100066027552796)))) (node (node (node (node (lf 9597689991) (lf 1490998) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 114363102478534) (lf 132507057856721)) (node (lf 783705509597364358) (lf 32439284424723) (lf 6241820755) (lf 208914994659388)) (node (lf 118207768879251) (lf 8120639513) (lf 136904298930329) (lf 3440961)) (node (lf 1288081172219478030) (lf 127008023109831) (lf 1013430876934635680) (lf 3408249))) (node (node (node (lf 1138699) (lf 1687630) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 62128917192721) (lf 16443662563)) (node (lf 1204243) (lf 1089973376620322962) (lf 14832803989) (lf 3383707)) (node (lf 119307817394327) (lf 1414163272303001642) (lf 14832853195) (lf 3342667)) (node (lf 1368103) (lf 14027399367) (lf 128108608643239) (lf 3506559))) (node (node (node (lf 7453250302387237781643) (lf 136354072559706) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96768768688294) (lf 123709085524113) (lf 8121131061)) (node (lf 12013756563) (lf 16443187381) (lf 118761685827734) (lf 3490079)) (node (lf 6107144219) (lf 499765) (lf 6510321693) (lf 3359067)) (node (lf 1035923583082487942) (lf 120410282221707) (lf 13282196222757367775272) (lf 85772107743256))) (node (node (lf 1140973575) (lf 91882494582086001678942224) (lf 12470512453668838203410) (lf 136905641107641)) (node (lf 954862087519273109) (lf 828762948696850582) (lf 66526426767385) (lf 3211569)) (node (lf 981886983751221386) (lf 1679561) (lf 6376087639) (lf 3309929)) (node (lf 15637815465) (lf 15906513101) (lf 1941613) (lf 119857237147676))))) (node (node (node (node (node (lf 1204359) (lf 133051376877596) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 1695823) (lf 16108069068)) (node (lf 3154239495) (lf 132503030849681) (lf 133604958691475) (lf 1121530463204868280)) (node (lf 5838675991) (lf 100617260679318) (lf 123709622509769) (lf 3424567)) (node (lf 6936696433977169445004) (lf 56630151028807) (lf 778319) (lf 3375473))) (node (node (node (lf 11208417415) (lf 119859250413626) (lf 11208417415) (lf 11208417415)) (lf 3288702989) (lf 1712209) (lf 1085497268139327664)) (node (lf 97317584773263) (lf 11289920813158069854226) (lf 7852499029) (lf 3195139)) (node (lf 118209782145159) (lf 136901614297257) (lf 9150593986187708924056) (lf 3178821)) (node (lf 88521156264080) (lf 1035941177416278150) (lf 1859683) (lf 3187075))) (node (node (node (lf 2885902347) (lf 123159664394326) (lf 2885902347) (lf 2885902347)) (lf 26941189349391) (lf 114912858316945) (lf 16309313747)) (node (lf 5570224147) (lf 4094107701) (lf 48934106488855) (lf 3211543)) (node (lf 101715631349897) (lf 12550824107) (lf 53332555817045) (lf 3244369)) (node (lf 10847144907794660253702) (lf 14027399305) (lf 1044962122311188646) (lf 100065222246416))) (node (node (node (lf 112710479093899) (lf 136354475212896) (lf 112710479093899) (lf 112710479093899)) (lf 1450033) (lf 8855378520966094717072) (lf 136355885498580)) (node (lf 86321931657363) (lf 1499191) (lf 53332287348809) (lf 3260709)) (node (lf 6107389979) (lf 103916332548268) (lf 121510733389981) (lf 3318163)) (node (lf 3825541159) (lf 5436448843) (lf 136904835915977) (lf 119856968712216)))) (node (node (node (node (lf 1006706695) (lf 131953073193006) (lf 1006706695) (lf 1006706695)) (lf 96218878664843) (lf 12322848423588720623686) (lf 62129722695729)) (node (lf 96216999387275) (lf 1080961229026328744) (lf 1089990970954121427) (lf 1990843)) (node (lf 47832446984211) (lf 3825655833) (lf 119311441666201) (lf 3359035)) (node (lf 8117414155484147122316) (lf 12027664488512367419398) (lf 1585320401457348688) (lf 3539313))) (node (node (node (lf 84122371432583) (lf 131953878499386) (lf 84122371432583) (lf 84122371432583)) (lf 12684992683) (lf 62127843434569) (lf 1990771)) (node (lf 114910844559497) (lf 133602945179827) (lf 14832804051) (lf 3293443)) (node (lf 963870386017198214) (lf 833265998702641304) (lf 12765570287955625001034) (lf 3293509)) (node (lf 368681) (lf 5973286983) (lf 57731273482279) (lf 3416479))) (node (node (node (lf 13624254603) (lf 133055269191766) (lf 13624254603) (lf 13624254603)) (lf 1360113478899384334) (lf 132506252353743) (lf 1099011914909499570)) (node (lf 10134659219) (lf 7852236853) (lf 12617996332616565440534) (lf 3244315)) (node (lf 7969714099905612644488) (lf 1548349) (lf 6241869909) (lf 3342675)) (node (lf 100616656707719) (lf 1663051) (lf 66528037642343) (lf 119856431841296))) (node (node (node (lf 112711552868493) (lf 136354877866086) (lf 112711552868493) (lf 112711552868493)) (lf 7583703087) (lf 63228026200147) (lf 66528305946681)) (node (lf 117108525670547) (lf 1396146674501828630) (lf 48934106505241) (lf 3162411)) (node (lf 102814874558603) (lf 4094107697) (lf 1008927827197329564) (lf 3490145)) (node (lf 7046897705) (lf 5436448781) (lf 132506789159081) (lf 131951596797976)))) (node (node (node (node (lf 4764852231) (lf 119858981978166) (lf 4764852231) (lf 4764852231)) (lf 95669055742090) (lf 114912858300615) (lf 1657386792527921200)) (node (lf 113811198713999) (lf 1466419) (lf 1089990970954113170) (lf 7315628093)) (node (lf 47832446984199) (lf 8120639541) (lf 136903762026649) (lf 3350935)) (node (lf 157236471218198) (lf 127007486189767) (lf 123709890896033) (lf 3342709))) (node (node (node (lf 756688309946753158) (lf 119860592590926) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879686285) (lf 62128917192781) (lf 1666395641519816754)) (node (lf 7674638247921714299016) (lf 133602945163411) (lf 16443449557) (lf 3482023)) (node (lf 10330573028832560988180) (lf 33539064487963) (lf 121510733439179) (lf 3342663)) (node (lf 1482921) (lf 5436416009) (lf 1612345848116068390) (lf 3408255))) (node (node (node (lf 11476885643) (lf 1785946) (lf 11476885643) (lf 11476885643)) (lf 97318524477583) (lf 123709085556881) (lf 66528306159669)) (node (lf 10403111059) (lf 16443154611) (lf 118211661586583) (lf 3408159)) (node (lf 7969822190145161560200) (lf 499771) (lf 53332555767837) (lf 3490135)) (node (lf 127005338427527) (lf 1486237360156401674) (lf 66528037642313) (lf 131951059927056))) (node (node (node (lf 918828892453732493) (lf 133057014022256) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288670225) (lf 63228026183699) (lf 1693419988130136120)) (node (lf 117110136348821) (lf 101717107957911) (lf 66526963769417) (lf 3457327)) (node (lf 981870491076804746) (lf 21475295280) (lf 6510338135) (lf 3424615)) (node (lf 15637749927) (lf 15906480331) (lf 1080992019110232232) (lf 102265050841116)))) (node (node (node (node (lf 11208302727) (lf 131953610063926) (lf 11208302727) (lf 11208302727)) (lf 3288703019) (lf 936862535504150670) (lf 132507057856689)) (node (lf 927820697673220230) (lf 63225878470707) (lf 7852433491) (lf 208914457788476)) (node (lf 100615582834823) (lf 94300641405253634983526424) (lf 136903761928345) (lf 3473729)) (node (lf 88521223381137) (lf 118211393151111) (lf 123709823844512) (lf 3424633))) (node (node (node (lf 1812045835) (lf 131955220676686) (lf 1812045835) (lf 1812045835)) (lf 15906218125) (lf 101553310987325458780586000) (lf 16443662547)) (node (lf 1812111379) (lf 1482805) (lf 16443416725) (lf 3244303)) (node (lf 119307280507017) (lf 1414163272303001626) (lf 14698569931) (lf 3359055)) (node (lf 56628003282983) (lf 14564270279) (lf 128108608413863) (lf 3539327))) (node (node (node (lf 86321394720907) (lf 126458870415456) (lf 86321394720907) (lf 86321394720907)) (lf 792729753094504590) (lf 132505178546321) (lf 13724918087124272185396)) (node (lf 14161240211) (lf 12685058197) (lf 118211594469526) (lf 3522847)) (node (lf 3959644179) (lf 499757) (lf 123709890978005) (lf 3391835)) (node (lf 1035927981128999046) (lf 120410416439435) (lf 13282196226605859799080) (lf 100065759117336))) (node (node (lf 3154255887) (lf 97318524526737) (lf 120410953392339) (lf 136904835801273)) (node (lf 1237015) (lf 101167352135846) (lf 103972048106303450790821912) (lf 3162419)) (node (lf 1286173) (lf 1745097) (lf 6376087631) (lf 3342697)) (node (lf 12416524425) (lf 15906611405) (lf 7584194637) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f1243ec48909b1 0xe0a3e2c27b04de 0xef4210487f8786 0x1fc1264881884a) (w 0x1dd63da87749107 0x1c6436ac7b50da9 0x1faa443c197110b 0x222e2e7888989f6)) (q (w 0xdd2446c7b50e31 0x13ec3f7488f910a 0x65a448c87910c6 0x111c210489382ce) (w 0x1aec3914895812e 0x217a44bc3770e47 0x1c82444c86f1112 0x226636e83770d72))) (q (q (w 0x1c7444dc7a10f3d 0x227e0b38828913b 0x1b7c33b86bb0f49 0x228e28783829143) (w 0x1e7e3cf87a10ed9 0x19ca452c57b0b21 0x1b543b448a78b9e 0x22ae3de86a09153)) (q (w 0x22be36e88ad8d72 0x1ecc35048b18336 0x22ce3cd86bd8d7a 0x1eca45ac7b50f35) (w 0x1a8445bc7690f6a 0x1e6a45dc5911173 0x1ed438747758eea 0x21ac21e87d28e1f)))) (q (q (q (w 0x1cbc3b386e8917b 0x23061bd88bf8366 0x1de2461c8b30ced 0x7cc18047798d6e) (w 0x231e45988a6918b 0xc02382c8b50e09 0x7dc2fd48b58612 0x232e01084229193)) (q (w 0x108c466c3f310fd 0x1ecc3da8786919f 0x23462e786a10c36 0xe0a469c37d07c5) (w 0xc0246ac447089a 0x1b7a46bc11b056e 0x70412546df8d76 0x236e137837691b3))) (q (q (w 0x237635086bb0f7d 0x237e37b878d0db5 0x108a470c3551009 0xd543fe48e3870a) (w 0x3fc18048e586e6 0x23a621e859091cf 0x1092475c1670331 0x13a445d48cf919e)) (q (w 0x23b641288291066 0x1644477c6710c35 0x1c643b4878706ee 0x21141ce885491e3) (w 0x23d6228842291e7 0x1b8437fc7a70dfd 0xbb2153c1b3054e 0x16fc2fc48f78622))))) (q (q (q (q (w 0xd5c1b848f98782 0x19ae16e866a91f7 0x23f631583fd0c49 0xe0a47fc01f0075) (w 0x24061de83a7088a 0x1c62481c1050335 0x12b446649058e1e 0x241e3cc872a919b)) (q (w 0x1a22484c1d50b89 0x1474344490b8a22 0xdd4442819a921b 0x244622785a2921f) (w 0x1dba0a6c3250299 0x244e390876f8ee2 0x1e343a049158b1e 0x246622d85a2922f))) (q (q (w 0x1c1a3a1c7710e85 0x22a42c746b58d6a 0x1eb43d7871a8e0f 0x2a48ec3751237) (w 0x24860b6891f82e2 0x1d763b487b50eb9 0x209a491c7af0e21 0x5bc00549219242)) (q (w 0x2486490892582d6 0x1072493c4490705 0x15844934929873a 0x1ee63dc86a0924f) (w 0x228a46ec8dd0e15 0x1adc37b48a38a0a 0x5ec00481789257 0x5ee221838282f3)))) (q (q (q (w 0x24b62c385851069 0x652497c89d0ced 0x1e843aa48a19142 0x1d42498c6d90eab) (w 0x1ad436c47518f6a 0x1bdc3c687ba9267 0x24d612786f78d42 0xc1a37dc6bb0df5)) (q (w 0x13a4410493783aa 0x1eb249cc819102a 0x1ae436e493b8f5e 0x1b7628886848d73) (w 0x24f640c831110cd 0x6cc38687a90dc5 0x24fe19483008e1b 0x1b9c15486ad0e01))) (q (q (w 0x2506393837a8d5b 0x1ace0d986b30dd5 0xb261bd82c9117d 0x2092375c91306e9) (w 0x136a2bbc8290aee 0x1ed439f48bf8916 0x1d7a3dac7690e7f 0x1d4e3a989438f5e)) (q (w 0x24cc0ca49458a62 0x252631a85b8928f 0x2724a5c9170db5 0x2536211841d00aa) (w 0x168420e83f50705 0x5e402e494f8886 0x21124a8c3f50ac2 0x17224a9c5850b02)))))) (q (q (q (q (q (w 0x754132495583aa 0x10841d4805b12af 0x1eca4acc0990846 0x1ece3508375111a) (w 0xd84401488d86c2 0x18a4119825c92b7 0x16da4aec44f0502 0x161c421495f8b9e)) (q (w 0x258e2c2885092c3 0xc7a4b2c8990335 0x15ec430431f8e1a 0x3ee16a80fa8e1b) (w 0x259e3ff815d10a5 0x2644b4c21304c1 0x25b6480862a92d7 0x17e24b7c48309b5))) (q (q (w 0x25c63148625078a 0x190616b86410575 0x25ce415815b1001 0xc023dec7710f79) (w 0x18aa4bac11b0566 0x11a24bbc3c30792 0x108c21283c307e6 0x25ee35b878a92f3)) (q (w 0x25f63ff855310a5 0x25fe1bf838108d1 0xdda4c0c3a10845 0x1e843c9498384da) (w 0x26161f983e28f27 0x108a4c3c423084a 0x246c1b94989873e 0xd844c6c69d1317)))) (q (q (q (w 0x26463cd8678931f 0xdca3cec93b0f39 0x241419f49938e32 0x1a8a4cac373120b) (w 0xc37089978f4e 0x195433b49998366 0x267627d86769337 0x21d23c8c7af0f21)) (q (w 0xa5c17e499f8622 0x1a8c00142fd837a 0xef41d446a38d4a 0x1e2649d87888d4b) (w 0x18e24d0c0290845 0x1a9421049a38ca6 0x8b410c46a5884a 0xc3c18887f2934b))) (q (q (w 0x26a62258382934f 0x1a7235dc6bb0e29 0xc4c4ce47158ca6 0x26ae0e085b8933b) (w 0x26424d6c31106ed 0x1adc38f49918b9e 0x1c7e10282648d6f 0x98235bc6b70f15)) (q (w 0x9823c5c22f046a 0xa7c19f49af83e2 0x26ce25884929363 0xcf24dac44b0845) (w 0x1e9c3a449b78d76 0x1ce63d387388e93 0x167c2d1855f124d 0x26e6227859a924f))))) (q (q (q (q (w 0x26ee407826d0fad 0x26ea4dec24304de 0xa5c18047c58f8a 0x136c1df83a69377) (w 0xe5426e49bf89be 0x8c21149c18a0e 0x1dde3d087769387 0x10923d0c8c503b9)) (q (w 0x14421048c5873a 0x271e2b08382938b 0x2726013802b09bd 0x107a4e5c4b50705) (w 0x10724e6c0230056 0xac26e49cf872a 0x6e414a49d1804e 0x233646684dc93a7))) (q (q (w 0x188c31481fd0bf1 0x1404283838293ab 0x27661cf84de93af 0xcc24edc5190705) (w 0x12bc1c149dd836a 0x1a2416e866893bf 0x157c4e349e18d02 0x2796278867693c7)) (q (w 0xa4614981b50521 0x1a0434282010bed 0x5ee224817a8527 0x7724f3c44f0839) (w 0x1e8418349e983e6 0xc4cb87268f43 0xa744cc472786f6 0x116c1c142998532)))) (q (q (q (w 0x168c1fd859e932f 0x16841e1859e93d7 0x27be1df83a493db 0x15c2375c6eb0b19) (w 0x10922b7c56f0702 0x24141ba457180b2 0x1a041008684920b 0x202c03f87c693e3)) (q (w 0x1ab635681b29017 0x27ce1fd8401016d 0x27d62c28107032d 0x1b5a4fbc2ad0601) (w 0x194c46149f98f5e 0x27f645c858c93f7 0x14bc4ffc9430f6d 0x28062ba854b0d42))) (q (q (w 0xf461e883d30e4d 0xf4e1e283bd0b91 0x66a501c50909b5 0xdca502c2ef1266) (w 0x24bc1b94a0786c2 0x167c0d18466925f 0x28261c0837f0b36 0x18aa505c3ff0c15)) (q (w 0x27e43af4a0d8bc2 0xdec48387468ebf 0x14541c1443f887e 0x173431549078a36) (w 0xc741bb867904ce 0x276e28989da93f3 0x282a4cbc455132d 0x283e31586230472))))))) (q (q (q (q (q (q (w 0x734005820f0375 0x22a42c84a1183ae 0x284e0ad81969153 0x99250ac39d09bd) (w 0x8c4a649af935e 0x1644e24a178846 0x1ede3db86a0938b 0x1d76298875d0b19)) (q (w 0x1cf2456c8ad0ec5 0xc1ea86b10e2e 0x237646e82ee87ab 0x1e343ddc7bb0d41) (w 0x65a3a0c4150e82 0x24cc1774a19915e 0x287604088b09437 0x172454c8a9032d))) (q (q (w 0x17942e24a1f80be 0x10b42c84a2183a2 0x1a843de87569447 0x224a512c4cd0f7b) (w 0x15744fe48af915e 0x28a63d787b6944f 0x28ae34c87ad8f5a 0x28b60e783250609)) (q (w 0xdea517c54b13f9 0x246c34f47318e62 0x1d5e3b887569237 0x281a512c1151449) (w 0x1c2a518c7730e46 0x69404e470b8e4a 0x136401484da813b 0x1084012841c9467)))) (q (q (q (w 0x28de0108424946b 0xbca51cc44f1469 0x13843444a3b8e16 0x28cc1d384d8947b) (w 0x107451a83a8947f 0x290e28482929483 0x772522c5090b35 0x291e17f8301004e)) (q (w 0x166a524c115032d 0x1a22525c3ff07fa 0x29362f485c503e6 0xdea527c1d10b89) (w 0xac1d2472b8e56 0x172a528c5c30b8a 0x23242e54a538742 0x28a438848c98b86))) (q (q (w 0x1a02514c3410e23 0x7dc2fb4a558bc2 0x29660b3853294af 0x1a82397c72f06f5) (w 0xc741b94a5b8b02 0x297e22c862894bb 0x1a12530c509147d 0x1dc43b14a638a2e)) (q (w 0x299608a82ee8ec7 0x1302533c073031d 0x1c4419f4a6981e6 0x28c6518858c8e23) (w 0x152c52d88b70b1d 0x22e645c858e916f 0x27fe35089ff0a61 0x296e2d084b50b45))))) (q (q (q (q (w 0x1362535c5cd0ce5 0x17843114a6d873a 0x29c6040819894df 0x3ea0fac1f511fd) (w 0x15ec48140fb81a6 0x224e2c0889291ff 0x2822481c11f1459 0x15ac4a84a098ad2)) (q (w 0x28b62ba8a2e92a3 0x1d72454c57b1151 0xdf44a7475d8aea 0x22de2bd88b6929f) (w 0xa357c6af0005 0x1a9c00146b18d62 0x1aa635480028d4f 0x6ca001c6ab0005))) (q (q (w 0x1b8c0d946ab8dc2 0x1b8e37281b28dc3 0x6ca372c6e70365 0x1ca41bd41b38dd2) (w 0xdee396837a8dcf 0x1b4a350c7bf0d41 0x1e3436046d38f5e 0x1b2e3b886ca8d83)) (q (w 0x1cca366c7250d99 0x1e9c37646e98f4e 0x1bbe3d386ee8ddb 0x1b82353c7a90d4d) (w 0x1ea437346e18f52 0x1aa63cc86a88dcf 0x1caa371c7990dc5 0x1e1400147258f32)))) (q (q (q (w 0x1b963c286e48007 0x1cd21bdc78506f5 0x1d9c3a647298ece 0x1abe3b386ae8e57) (w 0x1b42396c7670e5d 0x1c5c37a46d18e2e 0x1ac638b86b08deb 0x292238bc1f711f1)) (q (w 0x10044a8472f8b0a 0x1cd600289588e67 0x23b23a6c5851449 0x139439645778aee) (w 0x64c20a476789da 0x1d5448b8535099e 0x1edc3dc87bb1286 0x6d42fc862a8ee3))) (q (q (w 0x27543c2c60b0472 0x1a6c1b786748f1b 0x25ec49d879b0c2e 0x1e663dd87b70d7a) (w 0x23023d3c35506e5 0x175446047a98766 0x36c3d045d58ba6 0x1af438c47af800e)) (q (w 0x1c0e35787028f7f 0x1cba476c3d91481 0x9ec30c48f982ba 0x256602a83e292a3) (w 0x182a512c423083a 0x28be311862b0472 0x44c524c10d0d61 0x1aca53ac19b14e7)))))) (q (q (q (q (q (w 0x198452a4a7786be 0x29ee2cc89f894f3 0x29f61ab86b706e9 0xdda53fc35714b9) (w 0x246c1ba4a818f7e 0x2a0e06d84909237 0x115c542c1a30b41 0x1e2434d4a878ad6)) (q (w 0xddc44e86788f13 0x188c13385cd113b 0x1ac43a74a898c52 0x2a2e2f08a0e8e9f) (w 0x246a45ac2971169 0x188c31585fd04ce 0x123426f491b8bc2 0x2a3e1d184de951b))) (q (q (w 0xf42548c51314f1 0x1efc1b94a9388ee 0x1a7c2fe8628952b 0x245c20a4a9784ce) (w 0x141d484229533 0x1a7254dc3e300aa 0x247434e4a9d8c66 0x2476329855306c2)) (q (w 0x2a54fc0ff09b9 0xa5c4734aa18046 0x180c396878291cf 0x176a552c22b1547) (w 0x2a3bdc6e10ef6 0x11fc51f4aa780aa 0x18042ff88c09553 0xc741ab892e9557)))) (q (q (q (w 0x1ac439b8390955b 0x2ac62f08a50955f 0x1a12559c46b09b5 0x2ad634e83090ca2) (w 0x186a55bc3570f65 0x14c235bc3770d6e 0x1eba55cc15d0aa6 0x34407c47af81c2)) (q (w 0x137a068c191031a 0x5c1c94abb804a 0x2af60f785da8727 0x137426c80db0929) (w 0x1e063c08602957f 0xe6c560c5e30b85 0x2b162d386369587 0x2b1e1e083bd0c45))) (q (q (w 0xe4e2088393081d 0x103a564c12309b9 0x170a565c3eb07d2 0x31c23e4acd870a) (w 0xf82567c4c9099a 0x2af433b4ad187ee 0xa5c5624abd8ce6 0x2b4e21888ba958b)) (q (w 0x104c207804507ad 0x2b5e1fc80b495ab 0x1a6a547c127151d 0xe1426e4ad986ae) (w 0x2b76359877e95b7 0x2b7e1b989130b19 0x2b862e583c10b89 0x1372571c2670175))))) (q (q (q (q (w 0x1c1c0cb4ae58746 0x2b9e38c83768e0f 0x486090811d0015 0x28ba574c9970b41) (w 0x17f43164aeb8792 0x2bb61c684c88c5b 0xdc2577c66f0d39 0x196c555831b04f2)) (q (w 0xdc634f869d0cba 0x167a32dc5ff0c29 0x2afa578cae90a02 0x2afa579c37f077a) (w 0x18b257ac37f0736 0x178c517462d8b9a 0x3fc5594af786fa 0x2bee15a82fe95f3))) (q (q (w 0x159e2b385650705 0x1a7418486510d05 0x1dac391893b06e6 0x246c213858f0ee6) (w 0x1b8c37882088ed7 0x1dae2f0876a8413 0x18e248dc4311171 0xac0ed4afd8546)) (q (w 0xaea57fc5c50b86 0x2c06183830505a2 0x1a0a581c30906ed 0x4342674b058612) (w 0x17ac1c14b0788ea 0x143428183829613 0x2c362f385c29617 0x2942587c12715c9)))) (q (q (q (w 0xe0a588c5c3077e 0x22a228fc51f0a2e 0x12ec4f048a9820e 0x2c562f08a551627) (w 0x21fe25a83fb10fd 0x2c5e1bf85eb13c1 0xdd258cc35706e5 0x196434c4b1b86ae)) (q (w 0xdfc1e289e0963b 0x2c86308869e963f 0x16da591c2b3060d 0x2c9e3408b258b9a) (w 0x1a22594c3230d09 0xcc0aa4b2b864e 0x29f653e861a8067 0x2cb62fb81b70cd1))) (q (q (w 0x1baa549c46f1525 0x11c45764b2f86ae 0x198c59447bd8f7a 0x2ca65268afe95db) (w 0x2bda598c3570ed5 0x4140cb4b338786 0x2cde1948684966b 0x170a59cc5eb145d)) (q (w 0xefc5204b3b873a 0x19943424b3d883a 0x9f437086fc967f 0xe7c46584dc84fb) (w 0x254048800a8dc3 0x17b42f081dc8dfb 0x1a241948b289197 0x2d0613c86b29653)))))))) (q (q (q (q (q (q (q (w 0x24a43708aa70845 0x6c1c846e1873a 0x13725a1c4cb0992 0x29b41ce86e101b6) (w 0xdfc1ca8abe8dc3 0x2d1e0298420968b 0x38a5a4c6530ce5 0x1e7c2c64b4b81d6)) (q (w 0x2d0613a8b408f3f 0xa9a5a6c1150335 0x8c0ed4b4f8582 0x1cb43ca865e96a3) (w 0x2d4e1fa89ca8f2b 0x2d5616784a30f29 0x136a5abc3c10839 0x1a625acc48d024a))) (q (q (w 0x188a5aac69f16aa 0x17844948b5b87ee 0x11144d44b5d888a 0xe0c2258b389353) (w 0x273e22589ce9673 0x108a5afc1f90c55 0x25661ce892912b2 0x2d861be83810a41)) (q (w 0x1e125b1c1151125 0x2d6c517478587ee 0x1e163c289d496b7 0x19e24efc3f513bd) (w 0x1c0415248b39166 0x137c20d85428e03 0x2d960ec8a528837 0x2d9e0ec83a10b91)))) (q (q (q (w 0x29b25b4c4ad0929 0x2dae1ce84dd01b6 0x2db62e183c91191 0x2dbe2f4832d0d11) (w 0x76a586c3971619 0xc9c3414b7183e2 0xfdc20e4b738bd2 0x19e4309837696eb)) (q (w 0x1dbc44d87190b22 0x2dde45587b90d7a 0x13225bcc4710995 0x194c4974b7b88e2) (w 0x264635e8990925f 0x1d4e2978753099d 0x28125bec0a7142d 0xffc3114a05820a))) (q (q (w 0x17842e14b7f8706 0x2e0e22189da9703 0x1a0c5c2c4b70cd1 0x9c06d800a970f) (w 0x2e2e1cf84dc9713 0xb22597c54b165d 0x7a411383ef094a 0x28c20c1c1850306)) (q (w 0x157437541858aba 0xc74410422786c2 0xc6c16381b28593 0x245458d43ef8456) (w 0x111c1f144a58a96 0x12b44674915884a 0x28c64ec839f09ba 0x17662eb85d91555))))) (q (q (q (q (w 0x2b7e27d831d15bd 0x2e360af81630d61 0x2e3e18b835d06e5 0xd741b982cb0d39) (w 0x9a413586aa8597 0x5840b286ae9723 0x15ac2b483829727 0xdca5cbc59b172b)) (q (w 0x6ca5ccc351062a 0x2dc25cdc26904d6 0x98a5b8c02304ae 0xa041304b9d8126) (w 0x2e8634685aa973f 0x12425d1c0990849 0x77c1324ba5895a 0x11c44a24ba7935e))) (q (q (w 0x12d44e3494596f6 0x98c4d28264938f 0x2ea60e685c4934b 0x1682541c4ad1505) (w 0x5ac0c54bab88a2 0x2ebe04b8262975b 0x22725d6c0ed1759 0x16da44ec26f0b9e)) (q (w 0x77a3bac6790eea 0x73412e4bb183ee 0x62c11d80729767 0x16040cc423b8312) (w 0xe5c1c14bb582ba 0x24f428887e8976f 0x35c0054bb9861e 0xe7c04a84229777)))) (q (q (q (w 0x2efe0de824e977b 0x4945e0c1270015 0x2f1657587849787 0xa4a589cb130d01) (w 0x1072596c9e1165a 0x19443434bc78896 0x2efe37d8bbe9793 0x13725e5c2d70571)) (q (w 0x172a5e6c4d91712 0x18841304bcf8b56 0x2f4e5b484dc97a3 0x2a5eac39f13b2) (w 0x6d410c4bd781b2 0x15c4d28ba703be 0x26142114bd9974e 0x23364668422930b))) (q (q (w 0x26625edc48b137d 0x7541824bdd8442 0x172c0fb81da97bf 0xd541ba4be18b86) (w 0x2ee65dc881897c7 0xe7c4ec84ad09b9 0x218c22987d097cb 0x172a5f3c26f04da)) (q (w 0xe745f04be9873a 0x7cc15d830097c3 0x2fae58081dd036e 0x26625f6cbd309bd) (w 0x2cb20dfc1c3037e 0x1e2430b41c3872a 0x1a2434285cd0ca2 0x2fbe1fd84688f13)))))) (q (q (q (q (q (w 0x92a5f8c7910c71 0xa7c1764bf38df6 0x23144668a1497eb 0x134446748cd873a) (w 0xf6c2104bf7895a 0xf241e084dc97f3 0x2fac0118b0097f7 0x2ffe2708ada97fb)) (q (w 0x300601180250b95 0x16aa601c6530ce9 0x1e7434d4c05891a 0x26d61cc89b48f3b) (w 0x112c51783c10845 0x301e2f085c48897 0x167c2d1856902f5 0x302e5a985a09813))) (q (q (w 0xea2606c3f507c5 0x9040dd4c0f8782 0x1a1425d859a9823 0x30561df83a89827) (w 0x305e045807f0f95 0x306638685091259 0x186a60dc38d0825 0x1bdc1284c1d886a)) (q (w 0x308604588b0983f 0x1fe2611c1150995 0x2012612c82302b6 0x1ffa613c82f02b6) (w 0x26dc3504c2982b6 0x14455049b786ae 0xae2550c26104ba 0x1252615c34d0d1e)))) (q (q (q (w 0x19d229dc53b095e 0xff4305479d8f3a 0x30be312862b185b 0xb23cfc79f0ced) (w 0x2b841d24c318742 0x7e40f9825c9867 0x30de1c285ca986b 0x124261cc4af0921)) (q (w 0x10f441f4c3b89ba 0x74c1324c3d8866 0x202427d87dc987f 0x217427d87e69883) (w 0x31165fd85f89887 0x1d82623c9970c55 0x1d8629783851532 0x1a0254cc1d3060d))) (q (q (w 0xd1c1834c498b7e 0x152c2ae87fc9897 0x313e3298840989b 0x1f62628c65310e5) (w 0x1a3c5f64c538ca6 0x167c4f5857297db 0xd3406c8c2a93d7 0x1ce200807298ab)) (q (w 0x315e1be837f0ae5 0x27b24becc4d12f9 0x28cc09449ed98ae 0x75c1314c5989b6) (w 0x16ac2e24c5b9802 0x11741c14c5d8d1e 0x9c131445788ae 0xf2452b4c5f8042))))) (q (q (q (q (w 0x1a22630c6830d0a 0x19a425b837f14ae 0xfac3d44c6398c2 0x185411281e9058e) (w 0x185630b869b0d32 0xbfa232c38108c9 0x10c42c747a984a6 0x98c029821898cb)) (q (w 0x7e40f981b5186a 0x9bc2e78616986b 0xdfc4cb8af698cf 0x31ae2f0862498d3) (w 0x31b62c4870d13f9 0xe0a637c9970b35 0x1c1d34c7188be 0x2cba639c495157e))) (q (q (w 0x17ea597c5890e1a 0x19fc1008c758792 0x31e62f485c498ef 0x31ee1d280070921) (w 0x31f622880970841 0xda61b481b906d5 0x29041d483f51449 0x31fe1878a8086d7)) (q (w 0x17ea640c4710ea5 0x8f44b84c83878a 0x13a427887e8990b 0x1fcc2758866990f) (w 0x13ec3f24c87990e 0x38415d4c89908e 0x992322c2d70c8a 0x2f442fb4c8b85f6)))) (q (q (q (w 0xe042334bd1878a 0x2142646c59b06fe 0xbfa644cc871912 0xf0451f4c8f85ae) (w 0x13ac3f64c9189b2 0x14c12e4c9390c2 0xbfc06c82ba992b 0x32541314c97860a)) (q (w 0xdf44838918992b 0x113c2308c169933 0x325c1a182fe9937 0x7f40fb8262993b) (w 0x303c5e88422993f 0x112e1be844a9943 0x328e1be83e31101 0x1a22652c5ed185d))) (q (q (w 0x204a653c4d90782 0x1d2654c81f0862 0x275c2d14cab809e 0x1cc404186b0995b) (w 0x32c628389c6995f 0x32ce1be83810a45 0x14ea541c4d31505 0x160452c453b81be)) (q (w 0x2eb61b18bac94b3 0x2de2611c5851845 0x49c54c4b798afa 0x2ae62c08ab89533) (w 0x2bca538c58714e1 0x16044754af38786 0x32d62868af491d7 0x2d32583c585160d))))))) (q (q (q (q (q (q (w 0x15ec4554b4d8b0a 0x329e2868ca6996f 0x1ef24a7c381129d 0x6d465247bd8afe) (w 0x23b61be88ec994b 0x1d4a252c5750949 0x161453a45758afa 0x1dc62c387708ea7)) (q (w 0x4b60968007025d 0x2d12097c57d16f5 0x1a445f64a758a1a 0x2fb62bc8c6496f7) (w 0x32024a2c57d1289 0x26bc6504c658afa 0x1aa435f808c9903 0x2aee0108aba9943))) (q (q (w 0x2ec265cc1d31601 0x1fe265dc02b0b7e 0x86265ec7c30866 0x32fe12e8c950466) (w 0x182a660cc0f0839 0xe342db4cc386fa 0x331e2e68c2e998b 0x1372664c4190b95)) (q (w 0x72c4b84ccb874e 0x330c2fc4ccd83aa 0x333e0ea8c609987 0xc12668cca30751) (w 0x15c5504ccf999e 0x171457085fa99a7 0x12bc233859a8bf7 0x177266ac37f0702)))) (q (q (q (w 0x25f44a24add95ba 0x335e1708682928b 0x33663e884351071 0x336e34182d70601) (w 0x337643685cf10f5 0x337e43485cf10e9 0x211a619cc330b95 0x3386432885316f2)) (q (w 0x28ba671c653109d 0x5da672c6230806 0x8404f417781ae 0xea673c263192a) (w 0x14f44dc4ce98796 0x85c1a64ceb883a 0xc02676c00901ae 0xaac0dd4cef8246))) (q (q (w 0x33ce258866899e3 0x208267ac65310ed 0x41c5bc4cf78ca6 0x33ee25d8b2c99f3) (w 0x2d5e2fb83c516ad 0x19d22ccc5991679 0x1bd43984cfd8b9e 0x3406143826099ff)) (q (w 0x340e1b182ab0699 0xc02682c0290609 0x341e15a8afb004e 0x9c0e78cf10601) (w 0x342e5a087309a13 0x136c26f83bf1395 0x8c01083049397 0xf141e186889a1b))))) (q (q (q (q (w 0xad415586689a1f 0x340e0b78d029a23 0xacc1a680d70601 0x330e6618c2e9a27) (w 0xbfa68ac1250601 0x1eb438a4d1783aa 0x1eb65c286888e2b 0x2aac2ec84ed0ce5)) (q (w 0x346614f82ee8bb3 0x346e19183270375 0x2e1433484b11465 0x136429b841c9a3b) (w 0x347e2c387e28a6f 0x348641d81c11025 0x1ff2691c2ad05fd 0x6644758d2582b6))) (q (q (w 0x2bfe2f08afe9a4f 0x1f92692c1671a49 0x136a694c115020a 0x5743fb4d2b81fe) (w 0x1f8408388249a5b 0x1f7c08388149a5f 0x2fcc3504d299a52 0x34c6229862a97e7)) (q (w 0x2f72699c11505e1 0x34d6127824b0086 0x19aa59ac15b1669 0x9bc1ba466b896e) (w 0x34e618783729a6f 0x4a214ec29d05e5 0x24002832b0646 0x34f604588389a77)))) (q (q (q (w 0x199a69fc75f1571 0x1b42b644b7896e 0x33826a0c18b030e 0x1fc4b24ce18eae) (w 0x12c6084d4384da 0xe344344c1180a6 0x7044344d458826 0x35261278d47903a)) (q (w 0x2772540c3111501 0x8e405c49dd8372 0x15140c64d4b847e 0x59c03f81989a9b) (w 0x35462aa872c9a9f 0x196a53bc35d14ed 0x2c8445c465b886e 0x15642aa87309643))) (q (q (w 0x355653b869a9aa7 0x3542511c4f71445 0x47c1824d518ab2 0x35663178c969aaf) (w 0x19ca529c1d714a5 0x540e44d5b876a 0x71a6aec24b049a 0x327c2fd41c78032)) (q (w 0x1bb46ae4d5f8b8a 0x1e42114d5d8d56 0x358e04a89809ac3 0x9824b4c08f12d1) (w 0x74c1314d658132 0x27f26b4c09b1acf 0x2bbe35e87ab15de 0xdcc51186b31aa6)))))) (q (q (q (q (q (w 0x35ae35e8769171e 0x2bbe35e8aef1325 0x35ae35e87191ad5 0x10825c4c3df1711) (w 0x1a8a6b6c09107be 0x99c55b4d6f82c6 0x35ce2f086829ae3 0x2a526bac51d0d09)) (q (w 0x31e26bbc57b06ae 0x1b8c3c04c79839a 0x31ac1198c2e8dc7 0x35e623086288f03) (w 0xa146bdc2810375 0x35fe2bd8a949afb 0x115a6c0c4510b45 0x360e2d1859f0ad2))) (q (q (w 0x22e260ec27b1839 0x6f41794d858866 0x362654889969b0f 0x23b26c5c07904c5) (w 0x6f412d4d8d8886 0x363e08886a284b7 0x241a12fc20504bd 0x152c3834d918886)) (q (w 0x342a2bdc57b02ce 0x8c5d84707886e 0x342e0bd859a9763 0x1a2a6c9c6ed0d55) (w 0x311a6cac32d0bda 0x144c2cf4d978bd6 0x145422b4d9995d2 0x1c426cdc59f0b42)))) (q (q (q (w 0x2fbc2104d9d853e 0x138452a4bef9102 0x9bc55b4d9f8ca2 0x368e34689529b43) (w 0x177a6d2c1a50b45 0x16e62da85b90762 0x18a44bb83ff0705 0x296c57485a30bbf)) (q (w 0x35be0af8d6e9b4f 0x42c6c74da98d56 0x24664ed89189b1f 0x16842d1856b13b5) (w 0x21c04186ae9b57 0x81e103824a9b5b 0x186430b83b50bb9 0x177a2eec2250456))) (q (q (w 0x113c31545df896a 0x237e46f824c9b5f 0x13fa6d8cd511735 0x2c2227fc6e70eb6) (w 0x1b9e314862b0c0a 0x1b9c22cc45918e1 0x1e540d88aa28eb7 0x1a7c34e83ed0946)) (q (w 0x2cbc38d83b31276 0x152c1ab8375094a 0xa2c14481ba8363 0xcf40648b4e8947) (w 0x10b420744a58682 0x1cf439883d7070e 0x325462f8bd6870f 0x1e560ea8bdf05fe))))) (q (q (q (q (w 0x2cbe63082d718c5 0x2d3e64a821904b9 0x293a638c11b0015 0x6f42db4a4f8402) (w 0x36d60cf818c9b67 0x2a126dbc26f0f65 0x22c4754a858ac6 0x36ee0e58c969b73)) (q (w 0x366a6dec9db0b3d 0x194c4034d9b834a 0x36fe18887f4900f 0xaa26e0c4711345) (w 0x152c42e47038e06 0xd8c1b281ba9b87 0x1aa436781689b8b 0x1cb41f6869e8d9f))) (q (q (w 0x98a6e3c30b1736 0x98c4064dc98136 0x1e40de82491b97 0x3243814dcd84ce) (w 0xc3413b83768e07 0x45450d872e84ef 0x373e04c89ae9437 0x243a6e8c04d031d)) (q (w 0xd843fc490f80fe 0x375618586aa9ba7 0x375e04280890d9d 0x376611e823518d5) (w 0x243a6edc09b04c9 0xf2c01c490f84da 0x1f2c21887d68797 0x5041724c3d987a)))) (q (q (q (w 0x377e2f485c89bbb 0x34425c3cb870d11 0x1c644c14de18976 0x10cc41b4de38d7a) (w 0x16342c8854b1bcb 0x17b4145862a8b23 0x9fc1304de788a6 0xb243ef4de9841a)) (q (w 0x22c0cd42c9934e 0x98a6f6c1071bd7 0x1a126f7c2830396 0x13142984df18656) (w 0x70449a4df38ec6 0xf9c0438cae926b 0x14cc5da84770936 0x250c1d986df0a62))) (q (q (w 0x1edc45c86a113fa 0x260a23bc15d0a9a 0x11dc40149838612 0x37cc50c447790e6) (w 0x132a657c9fd1156 0x27f450c87570a56 0xc443e3452b9156 0xdcc1368df38fb6)) (q (w 0x16c5684df586ea 0x37de2a587ce95a3 0x21626fcc3611009 0x1cc26fdc80502ba) (w 0xc122abc55b0aae 0xd8438a455b977e 0x32be0b38cae977f 0x37f66108c251431))))))))) (q (q (q (q (q (q (q (q (w 0x156a6ffc7530e61 0x156e45886a101fe 0x2b3a700c1d1192d 0x91c4754e03875a) (w 0x22ac55b8a290d72 0x260a702c16706ae 0x156e35e855b0e32 0xddc0de83090609)) (q (w 0x17843444983849e 0x211408a88169c0f 0x382e35c8bb49c13 0x1a6434e83ed1549) (w 0xe461d78390954b 0x22e44a183e70a65 0x30c2706c5490f6e 0xbc08f809503b2))) (q (q (w 0x383e53b8d529863 0x3846002800702f9 0x156a709c1671021 0x1d1c220455b80fe) (w 0x17b44854e158e4a 0xce19280329c2f 0x2a0208cc6c70231 0x9b42ad432584de)) (q (w 0x1b1e68886848ab7 0x2a4e2998a930a61 0x386619586630d09 0x386e18884e90cf1) (w 0x202270ec32b0375 0xc444214dbf9b7e 0x8f46174e1f9026 0x152c42b46258c4a)))) (q (q (q (w 0x147c03180b29c43 0x6f461b413f827e 0x11b62368726986f 0x1f52711c22d0375) (w 0x1f2a712c82d1a9e 0x33f443a4d4f9a9e 0x208a67ec86910e2 0x389442b4e278116)) (q (w 0x13ac083852a9c4b 0x1f8c27d88428a57 0x1f8427d88329c53 0x1f8c61289f49c57) (w 0x38be2ae88089c5b 0x2012718c55d0ff1 0x10c44484e338aba 0x16242c6858f1c52))) (q (q (w 0x63425e80f89c53 0x135c2e54e35830e 0x1fc6fb4e3785f2 0x38ee5b684dc9c73) (w 0x1f2271ec3fb0ad9 0x65c03f87cf02ce 0xe042934e3f8336 0x39060b885428a4f)) (q (w 0x353e4118d4f106d 0x38ea721c9fb10ed 0x229c4004e3b873a 0x2e244944807900e) (w 0x23246418a6d15ea 0x17ec1ce8b3b16da 0x2e260db8e0096db 0x229a700ce4310f1))))) (q (q (q (q (w 0x1f6c45e87d718a6 0x29b42588abe917b 0xe7426e4e43873a 0x391e2f28c2e9c8b) (w 0x24a431483f71449 0x285c5f44e49873a 0xa426a89ee9c97 0x1fdc0ae882693df)) (q (w 0x27de08d89f69c9b 0x48c677864b09b5 0x54425980fa9c9f 0x3ee0918cef09b6) (w 0x77264bcc63192d 0x224c3fe4e518056 0x7f42e24e539426 0x13ac4264e5583a2))) (q (q (w 0x324c4254e578fde 0x1f8427588249927 0x1f7427587fa9cb3 0x397632988c69cb7) (w 0x2cc05c83c70075 0xf1e1018ce88167 0x336a60dc5831835 0x3646764cdb8646)) (q (w 0x288e2bc8a2299d3 0x365a66ac4ad19a9 0x160c6f64ced86fe 0x15f62be8d448b07) (w 0x30820d7c1af0bb9 0x15fc3a045dd8b0e 0x2c7e1e18b1e8e83 0x4fa3adc2890eb5)))) (q (q (q (w 0x15fc549413d827a 0xe1e2bc8386827f 0x11922bcc4330821 0x313c453446586fe) (w 0x22f22bfc83f1076 0x33d44f248bd887a 0x27963f78879109a 0x2a4e55d802517a5)) (q (w 0x85a55dc2330375 0x13c43e04bd3845a 0x41c5094c218fb6 0x351668689809427) (w 0x365e2d18a5b0a49 0x37b641385530fed 0x2ba272fc4ad0a85 0x215228ac59f0a2a))) (q (q (w 0x13345bc8e61871a 0x22ac35c8d269cc7 0x399e21a8c1a9ccb 0x17ea734c2b30015) (w 0x13a44144e6b83aa 0xc3804825904a 0x22cc4fd8cdc8007 0x212427887ea8e03)) (q (w 0x330e661897099bb 0x2002380c7011c01 0x212441587eb1426 0x20a451387f69427) (w 0x32166428cc29c03 0x30bc66181f7169d 0x2a7e1c28a9e9cdb 0x36ea620cc410ffd)))))) (q (q (q (q (q (w 0x2aac30a4dbb836e 0x38ec0fb8b6c8c2b 0x2aca5b6cb3b17d2 0x113c7254ab389c2) (w 0x1fc5da4e4b873a 0x39be41387f70f92 0x218a034c0690809 0x101643c884d09d2)) (q (w 0x1752412c8251065 0xacc68a4e718cae 0x226c45e88ba9ce7 0x397441848bd8f72) (w 0x325272ec82f1056 0xadc68a4e758396 0x1fc42e78c029cef 0x13ec44488910f36))) (q (q (w 0x22fa73cc7010d7a 0xc7444e48bf824a 0x39f64be89fc9cf7 0x2ec05b805f0351) (w 0x3a06137824a9cff 0x229a73ec5891cf9 0x1fbc3f587f10ca6 0x39e435e831d0f36)) (q (w 0x3a0e34688269cf3 0x29fe4178a7f0fdd 0x1e8273cc5891cf1 0x1fb2742c2b3024a) (w 0x39e673c8e8789f6 0xc744c84e898d1e 0x1a342a588550fce 0x1af44fe871914fe)))) (q (q (q (w 0x2d0253fce891cf2 0x196c3988ab7171e 0x1eec35e897b0e32 0x13dc71588911116) (w 0x16247448a7f09e6 0x25d44f48b229117 0x27a602f8db49123 0x289c51688071242)) (q (w 0x27f42a286bd0f36 0xccc6db88bd069e 0x46c4484807901a 0x2244403800a9123) (w 0x1a4442c48079116 0x201e4038891945a 0x354453b8b9b0f65 0xd3253fc9fd1aa6))) (q (q (w 0x99c67887b3069e 0x25ac4e28dcf1bd2 0x1e6c213808f0afe 0x1af445d88bd15a6) (w 0xc24380457f8426 0x201c2bf800b12ea 0x33f22bfc8911116 0x18e414b8cef0612)) (q (w 0x48c26d846b10e6 0x13a42708c511096 0x1edc3c886bd0f36 0x1a3c445857f0c73) (w 0x194c308869a8aff 0x201e4368357156e 0x6cc5a083530f65 0x231c253872d0e62))))) (q (q (q (q (w 0xc5c21b8439100e 0x22ec4fe87ab0636 0x15fc72e86bd0e02 0x175411487b2900f) (w 0x15642aa86730d36 0x1c543cd87ab062e 0x33d443586bd0e02 0x3974403835710ee)) (q (w 0xd5c41847018afe 0x201e337865306e6 0x224618380e11601 0x18e638086391115) (w 0x2302380ca2d1d05 0x10e413c8275171e 0x2adc38c85590aaa 0x1c0435e89fd1176))) (q (q (w 0x21622bfc57f0c72 0x2e2380ca2d0d1a 0x22f60cf808f00be 0x15fe31c857f0e01) (w 0x1cc41828b411605 0x173c4af865b037a 0x1e1c3bb8869171e 0x13cc35e87b90e32)) (q (w 0x138426e838509ee 0x18e6274884b0246 0x15fa32dc64b060d 0x15fe438888b0c72) (w 0x18e641188af106d 0x212a380c62f17d5 0x222e27084e909b6 0x48c71588931885)))) (q (q (q (w 0x4945914c4381fe 0x33f60cf818699eb 0x2c822bfc57f10e9 0x1eac55b83570a96) (w 0x174418f4b218d7a 0x6a60d480b2863f 0x1d8c4fe8ab30a61 0x5141984ab39156)) (q (w 0xc1c07181cb05b6 0xadc2468e7716b2 0x3fc5594145824a 0x19ac3274db59432) (w 0x397625f818e8cd7 0x332a73cc38d1081 0x332e24a837f095a 0x28b4741c4e91095))) (q (q (w 0x2032745c8571d13 0x111403b447788ee 0x3a360ae880280ef 0x3a3e7458c4d1b6a) (w 0x2a925a3c05b168d 0x183471088b90ca6 0x13dc27986bd0f56 0xd94257818e9d23)) (q (w 0xcc67884950966 0x48c0cf87a109b6 0x243ec87f100be 0x138427d855b1d22) (w 0x3a2c2bf880d145a 0x23c680455b9d1e 0x9840e58d7a9d23 0x3fc458807904ca))))))) (q (q (q (q (q (q (w 0x25ac6e78d7a9d27 0x137424a837f074e 0x28b42708e9309b6 0x340c74580090afe) (w 0x1a3c747855b0426 0x25f45df455b90ae 0x3a0c4fe4bbf8ffa 0x2a681c58912fa)) (q (w 0x156c7448e839d0a 0xddc133896c9d17 0x136c26e84830f7e 0xc240928a2d09c2) (w 0x2c8c0e58c451ce6 0x3a2c744800b024a 0x29fa2adc55b0afe 0x2e3c339831b0ba6))) (q (q (w 0x1ee444d865313f6 0x215a2e9c6bd0e32 0x39e4436455b8ab6 0x28b23dfcb79099a) (w 0x332c4df486d89d2 0x310c0b38ab292db 0x28b42a588ab0d72 0x156c416886d1096)) (q (w 0x26fe1428e7490db 0x10741be83f713a9 0x5140054ccb944a 0x1a6c11485d49ceb) (w 0xd5c55b8b8f0ce6 0x1e6c38c85550ca6 0x27f41f586bd0f56 0x72c12e4e799176)))) (q (q (q (w 0x13dc6d84e8b850a 0x174c55b8b8f0e2a 0x3a3e35e871906ae 0x13dc2ac831b1181) (w 0xdcc34d822909e6 0x2adc73c8b8f0e2a 0x1eac38c865306ae 0x209c42d88550d7a)) (q (w 0x380a73cc55b10da 0x9ac5cd8a7f0e56 0x27f455b8555171e 0x1af438c84e91176) (w 0x18bc41388ab0eae 0x23041d685b69c07 0x22f43e74e938baa 0x32540de8e9304e6))) (q (q (w 0x2a139c267084e 0xc6c3f3827311ae 0x2e3c1b98a5d0612 0x1ddc4be85590aaa) (w 0x27f445d8ab70e32 0xd5c2c486bd0f72 0x13a4701880d04e7 0x22f641388551096)) (q (w 0x9ac25282451d25 0x2e3c2aa837304d2 0x1af438c8357156e 0x1a8435d87b90eee) (w 0xb9c4fe88bb07d6 0x1a72252c8550c5e 0xdcc5cd866f1aa2 0x1c641ab8ab7171e))))) (q (q (q (q (w 0x380e27b86bd0f56 0x1296413880d094a 0x17f424089010c4d 0x1a6c44584dd188a) (w 0x1384133866f1886 0x2adc6bf87ab0d72 0xd5c35e88ab04e6 0x22f42528e75137e)) (q (w 0x21b442a88271cf2 0x213a139c57f0ab6 0x156e26588490ba6 0x1a6a436cd6b189d) (w 0x9ca316c6730c5a 0x1a5446149018d22 0x1c644fe831d14ba 0x3a3c3f84c458d7a))) (q (q (w 0x31143f087eb1ad7 0x2e3c6d84c458246 0x20b26d8c82b1636 0x201c34e8e7586ae) (w 0x39e6747882c900f 0x36c2701ce031061 0x13dc4038e031cf2 0x36c635e87ab0e32)) (q (w 0x2fac07f8c450ab5 0x20342a1846b0f5e 0x27f42a288ab0eae 0xc6c1d58a7e8ab7) (w 0x2d6c2e688b30f0a 0x22ec213855b171e 0x9cc35e87190afe 0x22222adc901101a)))) (q (q (q (w 0x2fac0918e2b1ad6 0x13a427d884b117e 0x1624406855b09c2 0x35522adc90104e6) (w 0xed43118d530bfa 0x27ec339831b0b9a 0x1e6c21387ab0ca6 0x10744364a7f8d7a)) (q (w 0x18b410e8cbf0e2e 0xc6c73686290c56 0xd5c55b837304ce 0x1eac38c8a7f1062) (w 0x1e6c45d842713fa 0x3144339486d8d7a 0x109c4368b5b0b9a 0x21b635e88bb0f36))) (q (q (w 0x1a94210847f1351 0x2404436855a94ff 0x2042bc486d8afe 0x99c55b88230f92) (w 0x16c1ef8d0104c2 0x29fa2bcc3cf00aa 0x48c56d4a7f8132 0x1ce43f6883d15aa)) (q (w 0x29fc45587431282 0x15142c585590a86 0x13ec2948579100e 0x1eac38c84f709e6) (w 0x2c45587430d7a 0x13a442584e1117e 0x9cc480855b10da 0x1ebc5f5455b8afe)))))) (q (q (q (q (q (w 0x9cc346855a8af3 0x156e4d4841c84e7 0x162e005816b1cf9 0x9cc74189251a05) (w 0x1ebe5df885a8e73 0x162439c816f08ee 0x310c425447784e6 0x216a39cc4e91116)) (q (w 0x174e51688550ba6 0x1ce44258c430af1 0x22ac35c85d309d2 0x39f223bc477101a) (w 0x2efa2e9c27302de 0x1624744885b1242 0x174c2c547398666 0x22343fd458b84e6))) (q (q (w 0x247462045d389d2 0x136c09187e70fe2 0x5bc55082670ba6 0x9cc2c4800900ae) (w 0x162c27d84e108ee 0x1ce45dd84da88ef 0x162c270827308ee 0x16246da87ae88ef)) (q (w 0x125c005816f189a 0x9cc0ac847701be 0x5d400544778d26 0x289c401458b82e6) (w 0x194c31645d382e2 0x99c0f4821f054e 0x1ecc51483730582 0x1eac21383570e22)))) (q (q (q (w 0x380445d87190f36 0x2f40b685890d7a 0x56417385d30016 0x2c0c07d42a78b16) (w 0x3a4455081ab04ce 0x1c647438db1101a 0x13a442584e10d7a 0x22fc0b880570b12)) (q (w 0x2c27084e91096 0x1384274884b117e 0x15fc23b858b054e 0x37943e740fb84e6) (w 0x16402886a4854f 0x162e34780fa88ef 0x212c2748a2d1179 0x12922e9c58b01f6))) (q (q (w 0x18b607d858b145a 0x310c39cc54b1565 0x9cc0ac86a10dbe 0x162c07d84a50ba6) (w 0x27142c844a58c5a 0x27f43b484271bee 0x209a2c8c6bd1176 0x1b7c6218739156e)) (q (w 0x98413385910d42 0x2c02880571d22 0x12942e9827302b2 0x3452252c58b0afe) (w 0x37c5ac858b8cd6 0x9cc2e984a501ba 0x3ec34685a901f6 0x9ce22988e281f7))))) (q (q (q (q (w 0x35b2236c47508d9 0x3ec43a44a588a6 0xdcc45a833e8b23 0x1c322e9c7210e26) (w 0xf644ed462d924e 0x1ce62c2884a8cd7 0x1ebe2c08587106d 0x107a403c1f90529)) (q (w 0x1c32436c3d917fa 0x110c43648b593ae 0x1c343468007116a 0x1ce4093839f09ba) (w 0x74c04d89a490db 0x21b6002886d116b 0x21b445ec5871079 0x12245e7486d8d22))) (q (q (w 0x21b40ec8a8f0746 0xd5c482486d8e72 0x2406436895291c7 0x2404093865b13b1) (w 0x196c0118bf68cb7 0x49c1cf84dd13b2 0x1c4ec84951202 0x49c43687af17ca)) (q (w 0x1c5ea465b9202 0x24060038a9290db 0x19342e48c770605 0x5ec20e490597d2) (w 0x2476386850109aa 0x215a493c6611485 0x27f634685818b02 0x69a513c65b0015)))) (q (q (q (w 0x161c4204a7f82e2 0x2a4e5548b2c9083 0x1dd2559c5071689 0xc041838309037a) (w 0x150c028800b01ba 0x247420e838509a2 0x1c344eb83d90842 0x5ec2e784e10cb6)) (q (w 0x271c43a870d0a02 0x21a4438870d0a0e 0x29fc51347758e72 0x136409184170a86) (w 0x1ce445f847f09b6 0x1c342cf859b08a2 0x1c342cd817b0eea 0xe541c14a278eea))) (q (q (w 0x15842af853909b2 0x1ce43ba8a270e1a 0x289e1ad87f88eeb 0x69a3bac7751179) (w 0x48c20b8543123e 0x5ec23f84db09b2 0x291445f862d08a2 0x196c38687390a12)) (q (w 0x33044f0462d8eea 0x247e386817b13b6 0x247c28481c309b1 0x15842af85390a7a) (w 0x27f432d870d0c5a 0x14e464841c38eea 0xdfc58f89e10b36 0x70c4968c191526)))))))) (q (q (q (q (q (q (q (w 0x70e4fe870d0eea 0x1602316c1250015 0x2c7c23341c38386 0x276c5e285988eeb) (w 0x254c386844f11da 0x168457589c68b33 0x1c3422788ed1222 0x1664675491192a6)) (q (w 0x23b45178911181e 0x1c34227865b12a6 0x95c73645998386 0x2c06e87a1060e) (w 0x1344302841b00a2 0x279c210891d13aa 0x141c3c687850ac2 0x1c34227865b0a12))) (q (q (w 0x37634885990386 0x157c29e89cf0705 0x1c3406e89b90ac2 0x69a06ec5990386) (w 0x3742c0441b831e 0x2f6a2ccc92d01bb 0x161c4114911824a 0xc742c3c92f06ae)) (q (w 0x347c27089611082 0x1ebc346870d0a16 0x166c348859901ba 0x16643d7870d148a) (w 0x3244507491d81ba 0x24742b089d70a72 0x37438681c30f5e 0x275c554491d8b32)))) (q (q (q (w 0x166406e87af132e 0x70c48e845508b6 0x2dac00540dd8e1a 0x2c5e18a8c8387) (w 0x29c72544558b56 0x2bc45f481d51c92 0x2d4c1ec84551192 0x70c284850713ae)) (q (w 0x24a41ce842300aa 0x1ce406e865b0e1a 0x115618e88da8387 0x1a3434885871081) (w 0x347c2708961063a 0x1ce4386859b0a16 0x14e426c45878386 0x275c1c1839b0b33))) (q (q (w 0x1c342c385610abe 0x2c4a2c3c73901ba 0xe0c1cd85e710fa 0x142452285610abe) (w 0x1ce406e870d0b0e 0x22f20e1c1c30f5e 0x161e0e1870d089e 0x5ea32dc26f14f9)) (q (w 0x142453687af88fe 0x70c38685ab16da 0x210645e80dd0b0e 0x29b45b68e370d09) (w 0x275c72184dd0b56 0x3742c3839d1082 0x1c340e188bd0886 0x269402b85428b0f))))) (q (q (q (q (w 0x161e2c387389083 0x275c43ec48114d9 0x22f422180dd02f6 0x368c2c3870d0386) (w 0x293c5c440dd8b0e 0x161e1ec89d68387 0x194c06e8aad0fbd 0x247608287ec8fbf)) (q (w 0x19dc3d2870b1a32 0x1e9632987df134e 0x269c08289471a31 0x3743d288210fe6) (w 0x1e96439815900f2 0x269c32981051141 0x204441888330fc2 0x1e434880dd0f4a))) (q (q (w 0x22f4210854302b2 0x22f42c3841d09a2 0x1c34285850909c2 0x5ec38645878e72) (w 0x161c39c870d0a02 0x1b540ca4587917a 0xdd414f87191016 0x21cc06e835711c6)) (q (w 0x2f6440689bd105a 0x106420b854302b2 0x29b426d84d901fe 0x3740bd847f1466) (w 0x166c22889b90d22 0x1ce43868587117a 0x3742c28814832b 0x161e2c28ce281bb)))) (q (q (q (w 0x9720cac1950b01 0x4ec094473984ce 0x37618880dc8f4b 0x2a220cac68d0329) (w 0x6542c047df87ee 0xe0c1ca8536832b 0x1c3465881948a6f 0x157c2b085369017)) (q (w 0x1c340ca88bd1016 0xef42c985988a6f 0x6542af85610706 0x1fea29bc5370e1a) (w 0x65438685630b0a 0x3744c745858a6e 0x6542c385850a8a 0x14f45ab40dd8a6e))) (q (q (w 0x27842f38b170be2 0xe0c06e896313b6 0x24b40ca855f0ac2 0x37634685370e1a) (w 0x65649483f512b1 0xa4a06ec0dd0b01 0x70447b453799f6 0x161627887e28b03)) (q (w 0x160640f858110d5 0x2d405d823700e9 0x16062c0880e80eb 0x1a0418486511319) (w 0x178458845878d12 0x1c360f88ca48b33 0x202e57f85e10b8a 0x142453c848114c1)))))) (q (q (q (q (q (w 0x19941978688901f 0x205652a8a4d0bc2 0x20c625784bb0c9d 0x1092450c213174d) (w 0xef426c48bd87c6 0x247e06a80f891c7 0x984406826d0fa9 0x9bc438492d84ce)) (q (w 0x99c130880d125f 0x254e06e86bc928f 0xef4340863f09b1 0x2a044194961878a) (w 0x8dc14a49639022 0xd043878992931f 0x264e29888568e1f 0x2f324e3c0dd1286))) (q (q (w 0x292c4ea49fd9976 0x12bc32385730b96 0x2632323cc5709b2 0x15144c6c2c906ae) (w 0x193c005811d0ca2 0x315c1d385bb09ae 0xa45eb8597141e 0x292c314826712c6)) (q (w 0xe9c2dd88310ae6 0x191c62b802917ae 0x1a3c2cb8a0f13fa 0x2b9400545bb81ba) (w 0x12bc2b98a4b13aa 0x191e62b84db091a 0x191a418ccbf0c51 0x2ada2ddc5970b76)))) (q (q (q (w 0x24d4415464781ba 0x3743238e271022 0xa1c70e81a692c7 0x99c4b1880d0502) (w 0x292c31f86290d0a 0x2a2c2f68573147e 0x1a3c50785bb101e 0x26322ddc59718ae)) (q (w 0x2f5c08e864f0ca2 0xe9c24685c109b6 0x26945e689d10016 0x17063478c570a8a) (w 0x207443a89471501 0x1a3c2e0821b01ba 0x7a4372421b8b76 0x2c6c165821f0e96))) (q (q (w 0xdcc34e849f08f6 0xcfc1a080cd819a 0x248c49d89c70e32 0x349469386d70daa) (w 0x20b4317847b86ae 0x137224fc0dd0d1e 0x127a2e0c0250042 0x20b410d869d80f2)) (q (w 0x86e34785450986 0x1b5442b8db91079 0x203449783750e32 0xd5c2c389fd134a) (w 0x33419f46e58d1e 0x248c1ab8341138e 0x1b5c36a87191276 0x11ee06e847a819b))))) (q (q (q (q (w 0x18bc26186e500f2 0x15142dd821b105a 0x814496421b8d1e 0x248c38c83411636) (w 0x15ca2ddc6d70daa 0x1a122b9c2050e66 0xe9c31f84dd0f4a 0x37ca372ca8b147e)) (q (w 0x1c6c1b98e1f0102 0x3fc26d846b138e 0xd5c69285bb1ca6 0x271c38d474b81ba) (w 0xb2462c837308d6 0xd5c24f874b034a 0x264a24fcd250986 0x3741a087130ec6))) (q (q (w 0x242a2849e8e97 0x127e2a284c30d3a 0x11ac65d871f0e95 0x203407f84db09ba) (w 0x34942dd8c171ca6 0x1d2a2ddc0dd06ae 0x15ce23584af0ae6 0x161c2dd81a518b2)) (q (w 0x1514261835708f6 0x127c004868f0c5e 0x130c23d80791a4a 0x86c416862f0a8a) (w 0x1c5c183421b8d1e 0x127e26d84dd0c96 0x2c32589d1060d 0x16ee5ac8bc109b6)))) (q (q (q (w 0x394c07f857309b5 0xd5c23d8079019a 0x1a3c31785450986 0x86c2dd80dd1a4a) (w 0x394a10dc68f105a 0x3fc06e8d25019a 0x136c26185450c5e 0x20b410d89eb095e)) (q (w 0x2043e7421b8d1e 0x15ce06e88af1162 0x15cc31c464b907a 0x59c298463981ba) (w 0x224c3af853181ba 0x2fec07f86388d3b 0x165c0d18a0f172a 0x18e62b489970b46))) (q (q (w 0x21d4438835706e1 0x1b5c36a893b0e32 0x29c43ea43719126 0x11ac29887650dbe) (w 0x59c1b880ff09b6 0x23ea1b8c83d10ae 0x1c6443887d504f6 0x3fc18488930daa)) (q (w 0x2fea298c4db194e 0x18fc34e868101fe 0xdc442b853108d6 0x165c0d18b970756) (w 0x1a3c10d86390a8a 0xeac4b083708a63 0x14c42d1845708ce 0x18e42b585690a8a))))))) (q (q (q (q (q (q (w 0x1a3c416868f0436 0x18a413381b08437 0x12bc2b683fb07fe 0x210c2c38b311922) (w 0x20dc3f1835715be 0x86c31785451072 0x2b7a0d8c0dd0c1a 0x218443a87ed06ae)) (q (w 0x119471e437181ba 0x1eac54b88fa88cf 0x14c635e83570e32 0x20dc0b385451b69) (w 0xca424f456981ba 0x20e22b5c1231c9e 0x24f429845698ad2 0x59c6da453181ba))) (q (q (w 0x165e298858781ba 0x165c4298d850f9d 0x35c4314463981ba 0x3244257856d07fe) (w 0x15142b486391516 0x18e606e8467141e 0x127e24f80ff0ae5 0x20341848c1712c9)) (q (w 0xa0434280ff04ce 0x12bc31f84dd0dce 0x2bb464883a70376 0x127c54585ed0bd6) (w 0x16ec2b580050362 0x86c2338a0f0c72 0xb246bf41b181ba 0x24d2233c53106ae)))) (q (q (q (w 0x37440e88690116 0x3404314880d04ce 0x142e083ff0432 0x12bc372856d0eb6) (w 0x2a2c2f58c91091a 0x1a3c2a2819f08ce 0x86c2b481b10ade 0xf1c05a449f941e)) (q (w 0x3504708817d00a2 0x100419782db05b2 0x12bc31f856d0d0a 0x2a2c2f68c91091a) (w 0x15bc347854508ce 0x127c507821b0362 0x21741888d7682fb 0x119e2cb8853102e))) (q (q (w 0x18fc3ad8e1d0d09 0x2a2c2f68c91095e 0x1514507817d08ce 0x21820bec21b0362) (w 0x22e442944678af6 0x12bc26d80ff08ce 0x5f421383fb0ada 0x5f606e821b0a8a)) (q (w 0xdc2233c4af0eb5 0x119c0dd449f8ad6 0x2a2c2f68aed1922 0x5f45078545093e) (w 0xdc2233c21b0362 0x136c51f812314aa 0x117c2b684af0976 0x15140be846707f6))))) (q (q (q (q (w 0x20da0bec1b10436 0x37441c883f1642 0x161c48d88588363 0x151443081b101ba) (w 0x1a3c416821b02fa 0x51400f800a82fb 0x207413280b50e66 0x2cd440687d5040a)) (q (w 0x1e404580810e1e 0x10040bc8803019a 0x34941ab847b063a 0x21d43f689d7172a) (w 0x142428585070b2a 0x18bc2a284c30b26 0x218406e817d0d1e 0x37445640cd907a))) (q (q (w 0x13842a28c6c828b 0x1a3c41680cd02fa 0x34e40828886819b 0x99c323417981ba) (w 0x6c63318a5482fb 0x307a10dc0dd15dd 0x2caa1b8c0dd0382 0xca467744018bda)) (q (w 0x20dc218885888cf 0x127e22e8da488f7 0xdda283c28704c5 0x3743d945318592) (w 0x15ae06e8a948ad3 0x39ba2b6c31d0fcd 0x15ce41387f71a7e 0x1f1a2c3cab90ff1)))) (q (q (q (w 0x391a2c9c7d30382 0x37437b4595836a 0x16ee0eb8b9c8b2f 0x136c26e846b0ec1) (w 0x10c443845c181ba 0x18fe0e68dde8c73 0x1a761d181d70b95 0x1af606e86390825)) (q (w 0x28fa372c2130015 0x207a37bc4af096a 0xa4a387c86b0382 0x2043e447178976) (w 0x1d2e06e87b88e3f 0x27fa3b0c0dd1501 0x2a0c180476581ba 0x28fc37b8c728f4b))) (q (q (w 0x313c42146f7819a 0x99c03c825a8f67 0x1c2c1bb819b05e2 0x1ee606e87230dbe) (w 0x18b23cfc0dd0f3d 0x2652316c3071532 0x2f7c1838309052e 0x3740cb480f83aa)) (q (w 0x66e06e819a832f 0x1632264c0dd0991 0x3740cc458d81ba 0x67606e819c8333) (w 0x14ca443c0dd11d1 0x374297453381ba 0x163e06e858e8a5f 0x133a266c0dd0999)))))) (q (q (q (q (q (w 0x37426544cf81ba 0x14d606e85348997 0x1042456c0dd11e1 0x374209441181ba) (w 0x103e06e840e8827 0x22c220ac0dd0829 0x3744b248b181ba 0x223606e888c91d3)) (q (w 0x27ea375c0dd0dd5 0x37446e48f181ba 0x230e06e88c291bb 0x1a823ccc0dd0f31) (w 0x3743db46a181ba 0x22ae06e88aa8f6f 0x2b523ddc0dd0f75 0x3741c9491b81ba))) (q (q (w 0x24b606e8ace8727 0x2b2a4a3c0dd1431 0x3743b5496181ba 0x258e06e8b428ed7) (w 0x26da45dc0dd1175 0x374113496581ba 0x263606e8c7e844f 0x231a45cc0dd1171)) (q (w 0x37451548c781ba 0x265606e8d269327 0x1c4238ac0dd0e29 0x3746d0471181ba) (w 0x271e06e8bf2936f 0x24d24e8c0dd195d 0x3740c2493581ba 0x27ae06e8e0c830b)))) (q (q (q (w 0x243a4fdc0dd1451 0x3746a1490f81ba 0x27fe06e8a1c93fb 0x381250cc0dd1c51) (w 0x3742954a1d81ba 0xc9606e83248a57 0x36da502c0dd1409 0x3746ce4a2981ba)) (q (w 0x28ce06e8e249457 0x353a4c8c0dd1321 0x3747324a4d81ba 0x29f606e8e62949f) (w 0x38fa53fc0dd1ca5 0x3745094a8181ba 0x22ce06e88b29427 0x3ea541c0dd1bf9))) (q (q (w 0x3746f140fb81ba 0x1efe06e87be951b 0x2b4a2bfc0dd0afd 0x3745bb4a9381ba) (w 0x234606e88d0952b 0x37aa457c0dd115d 0x3742c84a9781ba 0x35cc2f087ac81bb)) (q (w 0x1eb60108c3e8b23 0x2a6a554ce0b1155 0x113c3148a4107ee 0x1bde4f186f69537) (w 0x1332556c2611019 0x19ac59e4ab78eae 0x193a565c509089e 0xac68247a58f4a))))) (q (q (q (q (w 0x3032569c423159f 0x2b561b58a41000a 0x77a498c931099d 0x278c2cd4adb8046) (w 0x325404f826295bf 0x2ec41304aeb83be 0x11c42c34aef84ba 0x212a2c3c835106e)) (q (w 0x224c696457d8afa 0x1fc3e64aff832e 0x2cae040819a9643 0x186c30c822b15b9) (w 0x2cd603f819a9663 0x902480c0211201 0x2a7c2094b43841a 0x381c16e8cf2953f))) (q (q (w 0x17c0c44b4594aa 0x13d427c873096d7 0x2dde16e832e89eb 0x1c362f0870d18b9) (w 0x2e2647588851631 0x99c5cec7951019 0xdd469b83730612 0xc8c64786849763)) (q (w 0x1eb42d58c329777 0x7545ef8795045a 0x7641d08bce8f5b 0x2f8c4428198977f) (w 0x2442114bc182b6 0xab61568d14978b 0x18624b7c12512dd 0x1da43c3858f07e2)))) (q (q (q (w 0x49c5c54bd5886e 0x2f5e04584129717 0x163a034c60500d1 0x2d0a5ecc4290a92) (w 0xa525a1c36500d6 0x13543444bdb8156 0x2fae5fd85f697c7 0x36ea5f9c15b0331)) (q (w 0x237c0cd4bfb83f2 0xc8c6478d7291bf 0x14004812a9833 0x12740658726983f) (w 0x92e0f3824a987f 0x12a625480bf0e4d 0x11c00c81e717b9 0x664127824d0186))) (q (q (w 0xb1c36f86fb0336 0x2f762458a1483cf 0x8e653782391419 0x357256ec1ef15b9) (w 0x79c1ba424b8496 0x65a0f3c72306ee 0x2fe0808137017e 0x40639186fb1305)) (q (w 0x1c624c1c6df0d41 0x24ec3db4c4192a6 0x31160048cd29887 0x15a2626c70b1a65) (w 0x1ed42094c5184ce 0x16923dac431114a 0xd8469b45a5920e 0x9c61388882920f)))))))))) (q (q (q (q (q (q (w 0x2a441c08f1bd1 0x31666ed8c578132 0x17263fc259130d 0x39a203bc42100ee) (w 0x323e182830103a6 0x261a653c1d50b95 0x113c11c4caf8056 0x123c07e80e29963)) (q (w 0x3306238876481fb 0x14d2669c4710a69 0xf6c02e475f8ebe 0x27c411781ba99c7) (w 0x3872117c68505b2 0x9744064ceb865a 0x340e14f882e99f7 0x1f6a345c32b0d15))) (q (q (w 0xd02682c7c70ec2 0x123a1a0c22b0446 0x1d7c4754c7398e6 0x254c5734d1582ce) (w 0x346603f819895cf 0x251a68fc471099d 0xc245734d2782b2 0x34e603c88b09a5b)) (q (w 0x34fe41487a70ffd 0x350645c8967128d 0x29fe53f8aff104d 0x20643f4896702f1) (w 0x22f600288bc82f3 0x1e1a57fc8cb0056 0x170a6a1c61b12a6 0x20fa6a7ca51077a)))) (q (q (q (w 0x1d5c4554d5584de 0x2b9c4bd88ee9abb 0xa7c46e48ef8f76 0x35b63ab84ce9ad7) (w 0x2b9a6b8c115128d 0x2fc43db4d7784de 0x67420684ce97e3 0x245c3dd419d8a6a)) (q (w 0x36162298628881b 0x14526cec26d0ad1 0x53228acc99172a 0x1632018c031023e) (w 0x236c426414d8a96 0x36862f2862a9933 0xa3a66bc2d919ad 0x1a226d1c1b70372))) (q (q (w 0x9725bbc68116ee 0x2eda56dc26115b6 0x2354210842307b2 0x36c607082b89b4b) (w 0x127a6dac43d0b1d 0xb0c356449f8a36 0x18ac20c85c69b6f 0x7b43bd45c784c6)) (q (w 0x2d6c5b884208ef7 0x14560d085149bbf 0x108a01fc03f0d9d 0x3240b446cf96e2) (w 0x2dc64c1819882d3 0x1072621cc430d3d 0x26f41274de387ea 0x138c27387309bcb))))) (q (q (q (q (w 0x1c643cd89f89bd7 0x10bc215873093f3 0x37f64eb89b88857 0x15a2700c55d1171) (w 0x2adc4554e0384f6 0x191a702c38d156f 0xb344cc4e0b84f6 0x4dc0f5800f044a)) (q (w 0x66c09c8377017e 0x7ae1ab8c42817f 0x2d4a166c6531325 0xefe2108423077e) (w 0x1bde52285090ded 0x29400e8147006d 0xf342e4842303e6 0x179c1cb85a30d12))) (q (q (w 0x99c573401d8a32 0x51e6008956806f 0x22c205fc0bf06e5 0x310e03c83cd81fe) (w 0x114404b83bf1b01 0x200a706c4510b42 0x38242664e1d8aa6 0xc444194e25825e)) (q (w 0x114428d8c0a9c53 0x1ff452c87f69817 0x2396472882694b3 0x1a82605cc0b1b01) (w 0x1e41338e3783ce 0x11442108e0d101a 0x59c4174c0b9816 0xfc43714e0d90b2)))) (q (q (q (w 0x28ee51d86a09c7b 0x11a271fc3610ffd 0x129c32f43c38786 0x1eac1ab81eb0d36) (w 0x260c475465f92a6 0xd4c6d481989c87 0x1b7c088830b061a 0x1a844588ae70ad2)) (q (w 0xcfc1a886aa9c8f 0x3752725c1931b1e 0x251c46e8dd59ade 0x1a8435d82991c96) (w 0xc34725c0850112 0xdd41bb8e4706a6 0x2b5a723c9530e32 0x28242314ad787e6))) (q (q (w 0x31c608f8c7088c7 0x2960a980a502a1 0x393e08a89311699 0x4aa2efc87f0bbd) (w 0x3252729c5091aea 0xaac15a8b8703fa 0x3362731c2fb05ee 0x1b6c4bd861b187a)) (q (w 0x21c462e85cd0336 0x3fc3ca859104ce 0x3996047809900f2 0x17dc1bf83c90d8d) (w 0xf2615582b5170e 0x35ec12e46c785ee 0x398c73286c71af7 0xbec17b82ab056a)))))) (q (q (q (q (q (w 0x3a2c6bd46c78426 0x32346884d7b8556 0x1eb428486851bc2 0xaac15a81bb0792) (w 0xbec10982f71af6 0x23c04c86c71cc6 0x1eb61a382648d8f 0x3fc2ee89871079)) (q (w 0x39a434880291a1a 0x1eb44064c8d85ee 0xbdc68682fb191a 0x68c6de4c8d9cd2) (w 0x347a6decb95150e 0xfe46554d1f871a 0x2dc11882169957 0x398e1098d7a8463))) (q (q (w 0x3996585851f0255 0x251c737ce8d10ad 0x39f634880ff1cf3 0x22c403c8ce3182d) (w 0x1a1473283810eb6 0x3442671c00501fe 0x338c72ecde11cba 0xd2464e8e7d00ca)) (q (w 0x17b40dd8211101a 0xaac15982b5170e 0xbec64682f71cc6 0xd940328e5c99c7) (w 0x395e72b886280cb 0x20da731cab71095 0x84c6454e7d94fa 0x1b1e64686c7191a)))) (q (q (q (w 0x2032645c4b10929 0x8441204e838d8e 0x177463688388423 0x15146f0868509c2) (w 0x90617b8e8301fe 0x1a140a084b901f1 0xacc72e818f031a 0x305c45841418556)) (q (w 0x3fc0b7814100be 0xbdc64682411d06 0x5043488e788283 0x2e14729414181fe) (w 0x2e166fc83748483 0x1b544bd87190c2e 0x374c3c44de18db6 0x1e266f08a97107e))) (q (q (w 0x1fe254bca971079 0x82a6e9c83f120e 0x10bc11185ff19fe 0x22c46f8b850c36) (w 0x1b544bd87191ba6 0xccc3c48a970db6 0x1772217c03d01fe 0x10bc6aa86db81fe)) (q (w 0x141208b870b9a 0x344424c8ce31d06 0x140a082410d0a 0xad415982ab191a) (w 0x1a146888a0905ee 0xaac15982b50482 0x338c646800505ee 0x322c34241418282))))) (q (q (q (q (w 0xd0c0a0442f96d2 0x30f466c88628283 0x237e71088608f13 0x14da54bc5ab17d1) (w 0x39fa4f9c9f31cca 0x141208e65088e 0x111e2cd8e7e8483 0x114446f858f10c1)) (q (w 0x48c1208447084e 0x39e2120c8ab0ede 0x2cb425f8157033e 0x904095813d0d0a) (w 0x4f600280ff13e6 0x906458807f0fa9 0x17c41018691027a 0x3fc15983c903fa))) (q (q (w 0xaac17b8b87191a 0x1b1c0a082b5101a 0x1f3a09ecc4319c6 0x133c03f87d908e2) (w 0x22ac45887571642 0x32c3588dea8793 0x21c4b384cf17aa 0x251c2b48df90eae)) (q (w 0x212c45589531162 0x99c0328d9b1cc6 0xe0c10886850976 0x1741ed86071cca) (w 0x32741c283c900c2 0x6ec09583470692 0x179c54b86910b96 0x16ac621813d0bd2)))) (q (q (w 0x1417d80ff0566 0x5046718c8d007a 0xaac17b82b5170e 0x1d2a030c6c7101a) (w 0x9bc30d40659136 0x5062a589d0827b 0x29e46b98517065d 0x6d40dc875b0cc2)) (w 0xad66c482388423 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17531416866987303042629638),(14,9187519003930297753801),(24,6752269527285920596103),(25,65288746528717261354746001),(27,1450040),(31,27202970889757340920291334),(48,1121499123834839191),(50,377),(52,72845898136035275971076235),(57,995390085313699978),(58,515044717463179285298995609736),(59,40047192331988312521137636160897663115),(78,68008497545424204245057670),(82,65288783350142316842197135),(89,435805674616520401644369838214),(95,792368073669318850753991983114),(102,1094496220117393614),(104,544757697290793403921059741836),(110,1117019163707097185),(125,9150620989088540336225),(126,329429556983314167756427346892381201023123),(128,15975704609030874193934),(140,118477903405421912725274630),(144,118207768879242),(150,117659959230615),(151,12618090910408166268998),(158,1657386792259289135),(159,856689267197407851383156326406),(160,53332421566523),(162,347),(163,8523413676186657964167),(166,193520556793944),(180,85232590958001442349342730),(187,981870491076845706),(188,67707889498576275437781052),(189,123709286916303),(190,1450043),(193,47189460052425859839010432891090083866),(194,53332219985949),(202,8523391177432659263695),(203,19193348118),(204,19193348110),(205,19193315342),(206,7018560560291902968519433935601686),(212,4543695556892443121413238981492870),(215,111234457600773039487164461),(216,9187573055923462799541),(217,222104838832168),(223,31131758528153741401669642),(225,8929264587446643253417),(227,10847144907794660253719),(243,238047489024014),(245,7248511035),(250,109962371203209),(259,11142099159290017587238),(260,1918668573440794230794),(264,75264598474125004972073105),(269,66526963793980),(275,53332219920413),(279,1121530462130905259),(280,515036255499018370953050669192),(284,1121528813870252205),(285,544755278406032920444406988938),(288,9664061462),(293,6125540257300004097690147737665578),(301,792729753094307879),(303,792729752825872427),(312,1360149213027319825),(313,1085481319381712967),(315,175925551767569),(318,33851841631294956146851856),(328,131953275027600),(329,9187577558973267247304),(332,17833685210871661313736710),(334,11437247068317056942099),(339,8043708236831950323793),(342,968375087236817043),(346,9187573055923462873261),(356,136351656902713),(357,208928684867637),(358,66528171884636),(382,828762946816860199),(399,2434168958625181997713866424156184),(402,66528037232687),(416,1414190210337841178),(436,12685099164),(437,569519219266552935536223912070),(440,463901001343385614),(445,220457719136328),(451,8276050093369543095791263295307786),(456,12027736552154121953286),(457,827042477460455760500823244872),(479,995414828620832910),(481,8855446081008154804368),(483,128103306305670),(485,1049431081818857606),(486,1237006),(488,27506161805062804009533446),(489,127007620407462),(490,2878034390303264292870),(503,1819520777226526777),(512,1121528812863414441),(514,9150666047630171045977),(518,335),(519,1504246261309063238),(520,1504246261309063182),(521,1504246261309030414),(522,1504245711217672206),(525,544750442739634438176733528204),(533,1837530776011939919),(535,9187568539678109270162),(543,29017319088589939268976656),(549,132505044328590),(554,1441218408795725849),(555,123709286916241),(556,132505379938449),(561,594276508710496062912792690845),(562,1008923428546789520),(563,1121514516997619865),(566,34759827421229969580310534),(571,8486466158036507517062),(573,8855419053355559501905),(591,123708548259985),(593,132503232192657),(594,1085487920612253835),(596,28110329535413350150782982),(603,136355885498585),(612,1540279456911474758),(613,1540279456911474710),(614,1540279456911376406),(615,1540278906820018198),(634,1837521980254421017),(639,36271058496239748084465688),(643,1085463728604979342),(650,132506251927705),(655,136903761952921),(659,9150593986187239162008),(661,53332421566489),(663,1558296054712647754),(664,1441288232415461424),(665,1558296054712582170),(666,1558295504352788506),(667,75264561576132710787383496),(669,133055739748507),(683,1837521980522823709),(685,1085484072322023622),(691,121510733349021),(692,491568),(693,491576),(694,981868289771388985),(695,123160135155868),(696,932353984919879819),(697,65893320060433422185087023),(698,27808651550416138681237526),(699,9150593984536695668794),(700,599232500034115663481835536518),(701,436899197003194390),(702,100953792403915795887415310),(703,9150666050926625734753),(704,767595368392434672892147269682),(705,1288077327485755417),(706,7600743172038122463310),(707,104580127140965141401460814),(709,5030639288877022623496438497558675),(710,193520556802136),(711,193520556802128),(712,9187568552323835166900),(713,8486322008206566809616),(714,132506654736553),(715,303),(716,75264524642109967430238414),(722,8302025739450220544153),(732,891425031574052344718489354278),(733,1040428282691068039),(736,534855082268526168386226962446),(739,596757225156504630374375481510),(745,15791237168294584082458),(746,36573880323514957748928556),(748,7626485627525553365355790273511464),(750,5301985302),(751,132505983983792),(765,9150666051479267508390),(778,517290344560671890502310452308502714417192),(786,132506721951920),(790,7932924208295196278922),(796,131947905556559),(799,1121523314097250473),(800,134702658117778),(802,134704335896755),(803,483376),(805,981897978128588822),(813,508963937866702895),(815,13724918085474601885748),(821,9187491979034602627275),(837,9187577554574280925337),(846,1040455773166362759),(848,432),(849,213856219643910),(850,8486466158039661658246),(851,216055242899462),(852,218254266155014),(853,213308745809960),(854,34456525915544702910005266),(855,222652312666118),(856,224851335921670),(857,224853617901608),(858,3449143),(859,508963937866678320),(860,3514655),(861,3547451),(862,12323505958480165519374),(864,3481873),(869,3514649),(870,3547417),(871,7674777888649905578151),(872,3350811),(873,3416349),(874,3383583),(877,10134085679),(878,1121530462063755417),(879,3547423),(880,1040450275608494287),(881,4132561606655254822952),(882,842269349062525062),(883,9187564032779745624237),(884,3187015),(885,436899747295887408),(886,3186983),(887,3186987),(890,3350827),(891,75264118786712700137881800),(893,3547439),(894,113809252556943),(895,3186995),(896,569508639874179046496250413171),(897,34456525915544701768908806),(898,3088695),(899,34155733450810477590773809),(901,3547447),(902,1121528813870080169),(903,8855473083357954695207),(904,32989308665882),(906,66528171753532),(907,75264487744115471537578184),(911,837748700830187535),(913,3547457),(914,218258695880776),(915,3099395317538511470598),(916,3318087),(917,3318099),(918,222656742391880),(919,157236001693722),(920,224306009833544),(921,68010231737543660301041803),(922,64685206127272410331078795),(924,96218677297201),(927,3383631),(928,409871001766641678),(929,3514703),(932,3187027),(933,420),(934,48384350666807),(935,186368428949510),(936,3383639),(937,1842129483595890698),(938,3449175),(939,3514711),(941,1121528812594897041),(942,3579082731499056414746),(943,1292583126337929242),(944,8120623152),(945,3514715),(946,50583642456090),(947,1824024375511933004),(949,9187564043217656315964),(951,3514721),(952,3357699279667998572614),(954,75264561576121164908560528),(955,3449191),(956,3481959),(957,33853797224871843798065196),(960,9187564043776405405867),(962,9150670554527931392200),(964,1080987069696835665),(965,103915594293390),(966,9150670554527931400392),(968,3416435),(969,3449203),(970,1040432681274704047),(972,544999334170427496),(974,4464634542775094181944),(975,4464634536726975152184),(976,8486326530506415587462),(978,604188189753717388217981264050),(979,175925820325917),(980,6789226075725338370219),(982,842271548354379918),(983,8302021239699354034383),(985,1117025762320228430),(986,4169401058206027399182),(987,416),(988,15975668591229508444182),(989,424),(990,4243215057748501389391),(991,846824135369716858559388114966),(994,131953073455153),(1007,72845455400665603111583800),(1027,1080965627274166416),(1029,9187564043226314096814),(1031,69822218379288214724108314),(1034,616566985868164852638689968280),(1042,9150593984536695742522),(1048,8892267494516890919078),(1056,4462672394016633341968360865579150),(1078,8929206034605582499975),(1086,8966158070098450620623),(1087,14832836817),(1088,113813011112078),(1089,842269349196734603),(1090,2629919),(1091,1585329197751664657),(1092,9150621011629736509529),(1093,945838393240854617),(1094,393245),(1095,19260735536),(1096,8929174493463661822102),(1097,157236270161942),(1098,932357836364963985),(1099,29058596912),(1100,19260702768),(1101,3449209),(1102,4464621029226359226415),(1103,1008908577555570715),(1104,69520134529876093897367686),(1105,119311441690777),(1106,193520556769360),(1107,13872496542763753201752),(1108,3579064714900986347545),(1109,428),(1110,15200662114420499546160),(1111,6107389974),(1112,180238),(1113,66527433523256),(1114,7637789816663504404615),(1115,6510305360),(1116,6510313552),(1117,6510280784),(1118,8043712773423704948871),(1119,986407080079843475),(1120,3099395317540793450536),(1121,66528238829624),(1122,1040449725315760270),(1123,544999334170386520),(1124,9150666051479267770566),(1125,9187564044322335940742),(1126,1040449725315334286),(1127,977397681265098894),(1128,544997684231667760),(1129,119860392173706),(1130,116562259992721),(1131,1094475876802961555),(1132,11142297321521979711530),(1133,175929444204591),(1134,30790016974870),(1136,1080949679992578107),(1137,972895731106586825),(1138,11806898094157930905656),(1139,101167351095319),(1140,30789546983438),(1141,157236270161934),(1142,8486488679886492393677),(1143,544997683292143664),(1144,66528171720760),(1145,8043712770668483002454),(1146,1013423728900579470),(1147,1396182408629731366),(1148,1288079527045947421),(1149,175925820325936),(1150,132506722082992),(1151,1288082823433101326),(1152,1089990971020664967),(1153,100616656593031),(1154,330794342172799683370721218246018749218966),(1155,175929444130845),(1156,1044962122311065775),(1157,1121523864993988761),(1158,1121523865665077401),(1159,32988503130129),(1160,69521315270132644193656966),(1161,2892097),(1162,65894168840374084862853258),(1163,3481935),(1164,9187564039926302974112),(1165,100957481194278136622710854),(1166,10200997911),(1167,954879131560116373),(1168,707150362641645626),(1169,3416379),(1170,102814874558598),(1171,616567590663134072626495529160),(1172,1040449725382910154),(1173,3481903),(1174,846853145309220565352855535686),(1175,16106528815),(1176,1292580927314640918),(1177,2547999),(1178,463901001410535438),(1179,1040432131183337622),(1180,9150593984536427307062),(1181,3416445),(1182,1117015865104793657),(1183,1121496924475826326),(1184,213310893555784),(1185,3416411),(1186,4543799540227452726747481758023706),(1187,213014),(1188,108203104070562660382826534),(1189,2744607),(1190,7674777888649368436870),(1191,1013423729370775712),(1192,1657386792527724561),(1193,413),(1194,1044962120432017583),(1195,1040432130981970062),(1196,8523377664984039940300),(1197,1278013),(1198,8892344067255361183910),(1199,13208413754460270542886),(1200,1504253408134668358),(1201,846849518089030855946956030024),(1202,3959832618),(1203,1008926173768187931),(1204,842269899086766219),(1205,932347939015483531),(1206,599232500292500697545736077446),(1207,972895731307700371),(1208,9150670557827942449320),(1209,1035930179346415643),(1210,842274297670213779),(1211,132505715417264),(1212,72543814295617704243101838),(1213,3481969),(1214,123159933321309),(1215,1080987070167130256),(1216,1040445877024571527),(1217,287),(1218,8043712772873949134986),(1219,981898531508961418),(1220,968388282986643591),(1221,25568968760),(1222,3691380761),(1223,1080961228623446157),(1224,544997684231733304),(1225,7785513052),(1226,1288149350664855566),(1227,132506252378321),(1228,1918659564040838266886),(1229,13872496542212319518776),(1230,13872496542762679066649),(1231,16643465271),(1232,936862532081139847),(1233,1666398390298755122),(1234,837765749099577482),(1235,136349642858551),(1236,132505379938511),(1237,13208332681418425950255),(1238,175929981067312),(1239,96218677321870),(1240,11585073225236054728730),(1241,1103514963975757970),(1242,1085481323139809415),(1243,7583785007),(1244,1085491220020134095),(1245,101167351906355),(1246,131951059410991),(1247,1085468127255666827),(1248,1013428127551529110),(1249,936862535235461255),(1250,114363102093451),(1251,26391433527334),(1252,118211594215559),(1253,995413729243398294),(1254,936862535503896711),(1255,1085485721589465289),(1257,1080963428250878096),(1258,9150670557827942711496),(1259,123709622509772),(1260,968389382498336903),(1261,136904298930380),(1262,136351858401432),(1263,121510196502728),(1264,1121529363693240532),(1265,123709890977992),(1266,931005871872727186976910737464),(1267,1085491219147604166),(1268,66497856761726133561598091),(1269,53332421484570),(1270,1013429776415981724),(1271,119310837670039),(1272,136905573990569),(1274,157236001456153),(1275,828762948898070675),(1276,15201202598604197003289),(1277,32989308600346),(1278,30789479874577),(1279,5301780497),(1280,53332421525578),(1281,1121520016703504534),(1282,252231819058159630),(1283,21475295261),(1284,8855450584058294812829),(1285,15906611372),(1286,1121528813870252208),(1287,132506722214096),(1288,8523206506205483950226),(1289,86446682568592477694132326),(1290,1040449725517127830),(1291,7674777888649368625296),(1292,106394622792125097779667036),(1293,391843957598208026),(1294,6107389999),(1295,61057026490673648194666635),(1296,1085494518957400233),(1297,1585333595798102089),(1298,981899081869263046),(1299,927827290380279867),(1300,7583793199),(1301,517946946456313882),(1302,6510305368),(1303,132506722107596),(1304,968387729405624455),(1305,1288149352678817839),(1306,114363102478471),(1307,932356186828890247),(1308,1085491219147604103),(1309,30239925518358),(1310,136904768421977),(1311,8486475169637500305608),(1312,8486466158589753508040),(1313,75264635363109005894017224),(1314,1121520017039089872),(1315,8486331036855090659496),(1316,1842020077893926918),(1317,130307229155533),(1318,86446239810705910840016943),(1319,119857236893710),(1320,8560329705974331457736),(1321,1040455772629491847),(1322,1121530463808970968),(1323,1080992019110232231),(1324,104580127014836859749089308),(1325,123709354016928),(1326,175929981108249),(1327,1085497266327126161),(1328,75264118786712700272099528),(1329,1121530461929537689),(1330,1396163716999209010),(1331,4462635249165255837419295248351370),(1332,73752592536779443454320793),(1333,1693481561117065304),(1334,1040450275608510671),(1335,1121528814205984976),(1336,157235464585233),(1337,224855966539786),(1338,9187568539678377894089),(1339,27448025128),(1340,9187573055923462799573),(1341,7626978365444253366764316943646745),(1342,846820508149126327687409426454),(1343,1288149352678916118),(1344,10552519497144875737110),(1345,927843788289073174),(1346,1013430326641533073),(1347,123708816728209),(1348,8892393607397393498168),(1349,1121528813870358736),(1350,3758481425),(1351,1040449725516931207),(1352,9187573055923462873301),(1353,62128917250127),(1354,544997683829080120),(1355,1089998117846769830),(1356,968374537145409671),(1357,596756620472197869228625821872),(1358,14020043460559512240179),(1359,100953275899579284265820174),(1360,792729753094414482),(1361,4132561611054912176172),(1362,114852233012468613651243080),(1363,111610229284998),(1364,6107144206),(1365,4169455099202062680104),(1366,96768432914478),(1367,30830486416546749686562822),(1368,75264524642109967228846280),(1369,8929237561452778873033),(1370,14020647011079904788537),(1371,48384350666774),(1372,190221619183645),(1373,130304208887976),(1374,931039717331005828323848421448),(1375,8929206035155875692742),(1376,1085494518957547718),(1377,1085494518957662409),(1378,1666456668710273139),(1379,132506990485703),(1380,972895730301067417),(1381,75264524637605818181296335),(1382,127558852821063),(1383,109413756493959),(1384,130305953980587),(1385,7674777880953391005831),(1386,69521389070624137638699208),(1387,7564079388915934544008),(1388,208914994790459),(1389,8486322025807343861928),(1390,36271648864101102483046444),(1391,1013430327178821832),(1392,127008761258150),(1393,7674566190327676338225),(1394,1040450275608019079),(1395,458800),(1396,1085491220020101280),(1397,569514684466392652439331405958),(1398,1121529912375042229),(1399,8597218666330316988586),(1400,1085491220020125856),(1401,1089990971021205705),(1402,8929264583050610270409),(1403,132506654998729),(1404,118761684885527),(1405,1094477526137757862),(1406,13651113095329265180691),(1407,5050916748836174194180938469269646),(1408,8929061901822569136274),(1409,21476352048),(1410,136905574121529),(1411,1540294300318351379),(1412,1121528814004502732),(1413,136903762043084),(1414,1121523315976560841),(1415,1040450275608289415),(1416,8560329705974532849870),(1417,1121529363693281496),(1418,9187568552323835470040),(1419,1121529364297220297),(1420,21475319864),(1421,21475319856),(1422,1711431087567896661),(1423,136905439715529),(1424,963849490866233359),(1425,842273746773524627),(1426,1612416766616059942),(1427,108208048433055081739894822),(1428,75264192600716640590872729),(1429,157235464552465),(1430,75264561576132710451806408),(1431,75264561576132708304052391),(1432,61146921975063847792725458119500890152),(1433,132506655072457),(1434,157233317068817),(1435,1121530462130856089),(1436,1121528812595175628),(1437,1044962122311327951),(1438,8486479672687237652682),(1439,1121515068766748853),(1440,224857711607857),(1441,71333523232276441975726225),(1442,9187568552323835429075),(1443,114363102224523),(1444,1693419988063158360),(1445,64383048328715367900954771),(1446,157236001693710),(1447,837766299459616934),(1448,819750800968704143),(1449,121510599155912),(1450,940870701837821535947617566792),(1451,8855486620551492485288),(1452,1094493471136735379),(1453,132506722107595),(1454,9187564043225576104141),(1455,1085495067505270953),(1456,1117015867454570701),(1457,1288079527045980215),(1458,1040455772629557383),(1459,1044962121035997319),(1460,1089990971155439762),(1461,66496823744058005491163275),(1462,74962330121229603585056975),(1463,1121523315305160857),(1464,213006),(1465,1121530463137489065),(1466,1067467474789310662),(1467,9187523502580377649304),(1468,12618090910408166268950),(1469,968382784086392978),(1470,515045625559591137409573855375),(1471,8892375600151817486536),(1472,1121528813870399686),(1473,1121520016837714127),(1475,1121529363692978356),(1476,50031738945550),(1477,972895730905047175),(1478,224854087524358),(1479,21475827765),(1480,213308745850927),(1481,222657211752454),(1482,123709890822301),(1483,1013428677374443677),(1484,175925820301337),(1485,222104838873135),(1486,1040432681274703918),(1487,1085463729074946190),(1488,1859803),(1489,932356186829086859),(1490,981904030141407378),(1491,8486322025257252274310),(1492,1044962122311000233),(1493,1013430876330262673),(1494,8117409665079062012051),(1495,932341891634348177),(1496,1441278886633414716),(1497,1040428282691272873),(1498,157236269916174),(1499,1040448076048335047),(1500,8265118744350733107257),(1501,1121515066753458342),(1502,968388282986668167),(1503,1089998117309702279),(1504,32438814482446),(1505,118209782145162),(1506,936862535235281035),(1507,1085481323207401670),(1508,1121523865061097589),(1509,1103514961828012178),(1510,972895730300936330),(1511,133056410730662),(1512,70428415436174596618125454),(1513,97318457401482),(1514,1855545175393804336),(1515,1504246261309030447),(1516,1585320401255915597),(1517,8855378505021028368525),(1518,8523382168583599734931),(1519,1040432681274695830),(1520,69823804979453883109982342),(1521,9187523502031762817175),(1522,968391031765778567),(1523,8265082711149895884847),(1524,1040455773166624934),(1525,8855486620552029077654),(1526,1585329197751697487),(1527,72543814313632103021019278),(1528,63779392602162),(1529,157234122432526),(1530,11437499272096421175334),(1531,977399330801049742),(1532,936862535705018507),(1533,8929061901823307538601),(1534,599232499111764944048062873743),(1535,118207567044679),(1536,127008760782983),(1537,1693419988063158328),(1538,124808999886995),(1539,1121528813870399654),(1540,1013428677307007133),(1541,8301967175609681649809),(1542,121510666264714),(1543,1049465171377447046),(1544,71333560143779537324466315),(1545,9187491977385066758328),(1546,1035947225669755014),(1547,113259361722383),(1548,9187564043223428407462),(1549,12322888959833724805134),(1550,1657386792259280913),(1551,117657945956491),(1552,9150269686874108518416),(1553,1540279456911474743),(1554,927843788289327131),(1555,1080966175620202523),(1556,1008892084880891931),(1557,56826413423925238221193362),(1558,15906513068),(1559,132506721845420),(1560,8523328107792261324935),(1561,8523413693231168536710),(1562,102266997956777),(1563,127008760193063),(1564,995415378779332754),(1565,65894427117316265315844242),(1567,28110587807869520008265734),(1568,321),(1569,1237135),(1570,96768768565387),(1571,1085495068646342832),(1572,9187577554024525258919),(1573,842273747109200022),(1574,1950106471165780006),(1575,1089984367642452046),(1576,1450044),(1577,1089950282781990928),(1578,56826413423925238221193367),(1579,932341339932188806),(1580,7637740269920173834383),(1581,1040455770549117063),(1582,127558852501670),(1583,96768768532615),(1584,9187577558973266985127),(1585,75264561576132708304060583),(1586,34760011924705551143452694),(1587,13577348635934797389871),(1588,132506655137993),(1589,1121528814205984944),(1590,6510313560),(1591,1085491220020134100),(1592,100615582834826),(1593,599232500292505204447992463560),(1594,1117024664621359272),(1595,131957033476281),(1596,1121523315976298665),(1597,65894353330339971014918343),(1598,1013423729169260689),(1599,65894095012852750739628170),(1600,576949579437753854169768378502),(1601,1117024664621293736),(1602,9150670554526656102568),(1603,1117015863091470423),(1604,1117015867252736089),(1605,1103514964244193426),(1607,6899911046515867697290),(1608,8597218685024632193230),(1609,123159664853081),(1610,96768768655499),(1611,616567288431679147526644490420),(1612,11806997188738197946415),(1613,1085491219280551951),(1615,128104850071694),(1616,23575750664013640577925126),(1617,981898531710288010),(1618,136905372336297),(1619,1040455772025577647),(1620,8855364996965891448886),(1621,111611974221965),(1622,1013428127618662560),(1623,8043712753078981705863),(1624,9187564043226247192749),(1625,1008925627905581208),(1626,9187568546825404866761),(1627,3506273),(1628,73146875099735434166681735),(1629,128106460790951),(1630,7600761199081552486428),(1631,1067455378080784550),(1632,517964540790104090),(1633,9150670554525783654568),(1634,13208337187767973437478),(1635,132502963716201),(1636,8523413690482456576143),(1637,74962293182698311858643142),(1638,74962293209700666021634215),(1639,75264635363083714307678358),(1640,569518312424582741825109966982),(1641,12765664862997775466522),(1642,8855450582408893153424),(1643,136904768463029),(1645,1121523862846480534),(1646,8486466127797655748697),(1647,136354877808745),(1648,1062225701984066208323351543830),(1650,132506722107533),(1651,7600851288121161212048),(1652,6936818040514165268627),(1653,136901614207129),(1654,1121528813467541680),(1655,968375087236792473),(1656,842273747646120104),(1657,134706416476340),(1658,968376736504135827),(1659,1116992770998689846),(1660,12618090910408166268953),(1661,96768433111086),(1662,56825306493165181198278796),(1664,1085463728873414798),(1665,8855274888140710928435),(1666,1116992772810080272),(1667,1094477526137757831),(1668,6899911046515666509959),(1669,1013430876934668495),(1670,101167351849095),(1671,136903225057464),(1673,6936818046012461760659),(1674,409872651033993230),(1675,1040432681274720431),(1676,157233317101585),(1677,136901614297260),(1678,1103514964042612871),(1679,103367400792108542871592982),(1680,8486430115490425069607),(1681,828762948898177171),(1682,119857236893723),(1683,1269782),(1684,117659959230487),(1685,118761685925911),(1686,1515568),(1687,963872585039691799),(1688,1085495067438088337),(1689,1396163716999208998),(1690,6125438744705404038538038238920710),(1691,175929444237359),(1692,1171478),(1693,1121498024188764299),(1694,1008919572671488015),(1695,11806925115755695177784),(1696,8265123215508727529494),(1697,62129386946608),(1698,8523332624588108914823),(1699,126456051392551),(1700,11142869348493644128270),(1701,8744693534779314937998),(1702,6936696433977169379421),(1703,8560329705974331482318),(1704,222657614946376),(1705,224306882388040),(1707,828762947891437703),(1708,6863017558368784269427),(1709,13872496542762075299913),(1710,343),(1711,74962256293718159898493070),(1712,114363102445583),(1713,1040445877024596103),(1714,932341891634380939),(1715,824255500577259655),(1716,932345739992227975),(1717,517946396499173398),(1718,1932092074401251350),(1719,213858971246598),(1720,5838921754),(1721,1121530463808970936),(1722,1121530462734844057),(1723,7583760431),(1724,1085497267669303441),(1725,72844680538322124993282214),(1726,132503232192687),(1727,6510051384),(1728,1013428677307007121),(1729,1013428674152865937),(1730,1085497266461343889),(1731,1396207697397170198),(1733,96768768655375),(1734,8486515704233438339277),(1735,213858702778378),(1736,1013429227197423769),(1737,162181455118376),(1738,9187577559522083152025),(1739,74961702814824861019668632),(1740,1121528813467697312),(1741,123709823328401),(1742,4026916881),(1743,1121528813869506649),(1744,1085494517749383337),(1745,131953543487662),(1746,8523382166934332252302),(1747,1085491219214500000),(1748,2176950012070290743302),(1749,1121520016233332893),(1750,222654258888719),(1751,1085495068646301872),(1752,1089987120515678387),(1753,1612380482799722566),(1754,1585329197751697425),(1755,34456636623030742931537938),(1756,1288079526509109295),(1757,8929061902373466005673),(1758,1121520015696437393),(1759,1116992773615460380),(1760,13651135613328006242354),(1761,1117012562409168989),(1762,103916399558813),(1763,63140195989465449921002314865865793583),(1764,932341891634348167),(1765,96768164479022),(1766,3288653839),(1767,932341341543014539),(1768,66497856824778177679360139),(1770,17833759015862354661564422),(1771,27203745788116975902408719),(1772,1121528813870096557),(1773,932341341542989959),(1774,604180330333784201347477020825),(1775,72846340857894143169798311),(1777,995409880751382726),(1778,11142914363599129722894),(1779,1121528812259319953),(1780,842269349196734606),(1781,1837521980254511180),(1782,981886983817895994),(1783,824254950418817166),(1784,1121530462130839705),(1785,1116992772810154000),(1786,11807033199946923212847),(1787,981863890114289680),(1789,1080983767806246939),(1790,8892344074404871397580),(1791,86441406214258966426402826),(1792,6510215197),(1793,7583793169),(1794,463919145969901590),(1795,1121528813870317752),(1796,981902378725490711),(1797,7583784977),(1798,1080983769819512859),(1799,436900295977967656),(1800,119859250946183),(1801,837769592356388891),(1802,33853022367048455967801360),(1803,9187564034427402395801),(1804,1121529912375025817),(1805,13872496536165609562167),(1806,10469744731),(1807,1117005969499996217),(1808,14630527069),(1809,98967926169768),(1810,846816881224395287228716867654),(1811,927843781712404495),(1812,1116994966062047287),(1813,9150422813660022513722),(1814,86445796998759657125896270),(1815,1116978477548707933),(1816,927827291655610446),(1817,1080949679992873053),(1818,465519862336850895076083253388),(1819,3221610510),(1820,8043428987816261312527),(1821,74962256293718162583183510),(1822,4132561616001103659048),(1823,123155772080189),(1824,8117553796212875042955),(1825,6107389966),(1826,1040450275608486038),(1827,43434669170736),(1828,72846304009446391815987376),(1829,2914851306263646896143),(1830,981886983817609243),(1831,391858252256043022),(1832,1035937327380496551),(1834,1040455771018895529),(1835,8855446079355061403737),(1836,7896044216647773003834),(1837,7895909108658951888924),(1839,8117553800061904306330),(1840,8486484108109022879815),(1843,100949475365900790123339790),(1844,842273747645841542),(1845,74962256293718160435437736),(1846,74962293182680717524852908),(1847,14631010331),(1848,299616854830509825973505589292),(1849,968376736571383955),(1850,1523773),(1851,1094492919300546707),(1853,4464621029226359152665),(1854,6937153602761000305435512970862614),(1855,554660008236408864685138469000),(1856,1360149213027319846),(1858,69521167570066619963170950),(1861,1085468127255675049),(1864,1085463728873414795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b72197c4350825 0x1ce440643c9876a 0xc8c3318d72888f 0x198c3d28aec8be3) (w 0x2432303c323055e 0x42426646c78652 0x1ce63478c4e8213 0x1a223d2c9cd0609)) (q (w 0x255c23b47d993b6 0x135460a447780ae 0x6ec0e58b4e91bf 0x10941f98422921b) (w 0x295c4698b5687e7 0x77472889c2939b 0x1fc6108b209387 0xcfc1ad8a5893a3))) (q (q (w 0x265436b89231286 0x239c38849f39a4a 0x16fc52b48e7928e 0x2b76030830494b3) (w 0xe74246812509bd 0xe0c4bb8c6e9643 0x2d3e274858c92ef 0xfa5abc4e91149)) (q (w 0x28c06181130302 0xfe53880811656 0x18aa051cadd05fd 0xc9c05141818bda) (w 0x2f144a64add839e 0x76224801c970b 0x3a124fbc32113ed 0x1c4884c21800e)))) (q (q (q (w 0x302e0d28c0a9223 0x136a493c37f124d 0x14423b40e181c2 0x2e160028b8488ef) (w 0x118a61ec4c31c49 0x241450a446386fe 0x313e1b78dc6920b 0x237a447c88f0335)) (q (w 0x19b407d48df8052 0x16460dc859081f7 0x11da06cc0d901c1 0xe0423140e1800a) (w 0x11de1ce890488c7 0x30b2482c3990705 0x8466358a0d0422 0x1e7a616c3f707c5))) (q (q (w 0x99c6c5479f89d2 0x327646a8bbc991b 0x2112321c64309b1 0x15f62be84131cc2) (w 0x353266cc1070fcd 0x338e29a852f02b2 0x396a52cc3c114b1 0x1f9a67fc8bb1c02)) (q (w 0x22942c784eb0a96 0x3536187856a9a23 0x35563f38105102d 0x36263f0831d1065) (w 0x76e0ed81f10b29 0x2eca189c3131185 0x208a5d4cba903fa 0x1a226c5c83702ce))))) (q (q (q (q (w 0x39340cc4dc78b7e 0x2404f4dd3932a 0x10cc45c4de1800e 0x389671488109bf3) (w 0x38a640f831110f1 0x66a729c3111631 0x22c41f4e5b8206 0x398608e80e29cbb)) (q (w 0x398e1ab83610fed 0x1322732c54b106d 0x31641324e79871a 0x186c218883c98b3) (w 0x12d443f8b7e9d07 0x3a1603c841496ff 0x20ba38bc4b50e2d 0xa140c04e878862))) (q (q (w 0x36ce2e68db28303 0x354a744c7c50ad1 0x3a362c688a5085a 0x1a7c16582290d55) (w 0x3a3e1ba837303d2 0xcf4023821f0411 0xecc0c14e93867e 0x36ac22e8dbc8307)) (q (w 0x115c230846288bb 0x2a1c65689d708a2 0x2a1e23381a688c7 0x28aa656cd5d16f1) (w 0x2b2c56f4dab86b6 0x39dc33e864e95bf 0x16a42c58b59056e 0x2d6415b848d1642)))) (q (q (q (w 0x17845bf8b148b17 0x2d661948d748cfb 0x11c40978135099d 0x2dfe6968688826b) (w 0x26b640e89ad10e9 0x15a436086b9007d 0x53a01fc7bb1156 0x39320a7c15505b6)) (q (w 0x13c44fc46c19a4a 0x39de18787e69c9b 0x205a2bec40d0af9 0x26f40f34e139c26) (w 0x2bec10085c89d2b 0x34dc7144afb83a2 0x2d343fa4e9786e6 0x9bc30c4e99976a))) (q (q (w 0x8dc05a82909d37 0x163c0c1858c8523 0x1c643b4837506e6 0xd5436b86d50da6) (w 0x229427385568307 0x153415345578b1e 0xa9e63688bb197a 0x1aaa369c62f162d)) (q (w 0xc2c1868b91040e 0x43e087829c840f 0xa7663583fd1419 0x12a258bc4e91175) (w 0x1d0c20a4cbd876e 0x1bce379820a9d3b 0x28ea24fc49f13c5 0x113c4de4e9f837a)))))) (q (q (q (q (q (w 0x80c1e54ea188a2 0xf2e1948d568407 0x37fa6abcccd04c5 0x139c0b285490326) (w 0x4bc29a852f099e 0x68c52d4dff88e2 0x1fc0f34a5b88a2 0x29260418a489d47)) (q (w 0xcc2752c26d1d45 0xc1401781ff0556 0x22ea0ffc02d060e 0x1fb2753c863080a) (w 0x8c2754c84b13ea 0xd84400423197a6 0x107c01487a497a7 0x3aae1848ace883f))) (q (q (w 0x28925dfc68f177d 0xf161be8399078a 0x2b544dc4ead8bee 0x19fc756844f0bd6) (w 0x2b565df82010d22 0x17d42fc88d31471 0x2efc348800515aa 0xf8c5e345f58402)) (q (w 0xe66002837d0732 0x28d4314860507c5 0x34443e648d3800a 0x2b9c546876f17ce) (w 0x203256ac4271156 0x234c56a8bc79ad2 0xca419181bb006e 0xc2434883990bf2)))) (q (q (q (w 0x3ab42fa8bbf0402 0xde5df82010d22 0x1456e89cd0145 0xe641e285f28733) (w 0xac1f98afe8733 0xf160518d0d03a6 0x218459a8df70b19 0x240c1828c8901fe)) (q (w 0x203445586b90ede 0x7f40fb8c9f1536 0xe641e28ca30bf2 0x1a4401b8005177e) (w 0x1f6a01bc0371a1a 0x2b9a1ccc7cf1b82 0x201a1e2c309137a 0x74c6ed8263041a))) (q (q (w 0xf161e2880d0136 0x1404d8acf130d 0x1f321e2c3c50d22 0x843d245f39d4a) (w 0x3a8c3ea441f883e 0xf1435087c5101a 0x22ac45d8ce0878b 0x8401489868beb)) (q (w 0x217a3d2c691000a 0x201e424886f16ae 0x109c45d8ea50fa1 0x21261e2844f0d42) (w 0x19bc18489bb17e1 0x21944338a8d08e2 0x1f6a4ddc7d110a6 0x21244dd84e91d4a))))) (q (q (q (q (w 0xf1422786a10f4a 0x1a842f986910d1e 0xc241948ad48be7 0x113c2f98cdb170e) (w 0xf1401b86910d1e 0x30b431145f38f4a 0x1440685f3146a 0xde1e280370d22)) (q (w 0x261c01487ad060d 0x1401b809b03a6 0x80467840378d22 0x2b9a1e2c305060e) (w 0x1e9618485f38f8a 0x1eb6433889d10c5 0x217c4338e7b0fd1 0x114464488bb1d4e))) (q (q (w 0x203401b842708a6 0x1fa418e87ac9093 0x129c73847ad90ce 0x2b9c33b8877044a) (w 0xc7433c8e7b14ba 0x254c3cd86a10e46 0x21de45d8c6d07d6 0x21dc428852b10b9)) (q (w 0x1cb41f748778d22 0x28a46338a950872 0x1f9c3f987ef0a8e 0x22ec63683eb10ee) (w 0x1a444a987870f5a 0xc7454a43ef9912 0x21bc435885f0fd6 0x1faa1f7cc8907de)))) (q (q (q (w 0x1156437886b08aa 0x1e6c18e8e7b13c9 0x1a84391845512a6 0x217467c87f28f5b) (w 0x10fa43bc85110f6 0x229c1c483ed0caa 0x4bc13788d118ce 0x1f9c3f287f10fde)) (q (w 0x1d5c05088770f5a 0x254c3cd87871156 0x115401b83ef0b12 0x101c34886a10e46) (w 0x319c1f6843e8f5b 0x13b4272826f11a2 0x32621f6c7e50fde 0xfb61f684f1063a))) (q (q (w 0x34d400185b10c75 0xc6409a804102c2 0x236c4fa81e7058e 0x21e4238826f1452) (w 0x214443d885d0fe6 0xb9c22a87ad07da 0x1ae40508333001a 0x1bec39188ab0eae)) (q (w 0x1e444a987870d42 0x162434884070f6e 0x1a3c406803707de 0x68c0ae87dc826b) (w 0x26d41e78d9719a6 0x1f9c01b80951472 0x38521f6c7e50d22 0x31b41c483eb0a8e))))))) (q (q (q (q (q (q (w 0x32243f4812f1176 0x22ac3ab876307da 0x1f9c3f287eb0fe2 0x1a4401b80a1080e) (w 0x254c4fc43898c1a 0x9ac32b88c087db 0x129c1da83eb044a 0x15ac57388c31166)) (q (w 0x216c4298c6d1176 0xe2464483ec87df 0x26d461689d487db 0x25434880051472) (w 0x14ac433443f806e 0x10fc1f6885110ba 0x1a4442481350712 0x138c6ff41358d1e))) (q (q (w 0x1ae43ab8763025e 0x21ec42e8867196e 0x67c571438990a2 0x133c0c9896703ce) (w 0xfb6432847119a6 0x1dbc1f684e90299 0x22ac35087570ec6 0x108c1c283cf0712)) (q (w 0x114c51a802f08a6 0xfb63488037012a 0x214c2748eab07dd 0x28d41e7838907da) (w 0x2542298423070a 0xb321f6c691006e 0x211c4ea85fd0a96 0xe241f6884f108a)))) (q (q (q (w 0x108c51a8385079e 0x203404a8691136a 0xdc22981350d1e 0x145456b80748713) (w 0x114c1c481a51472 0x4d40178095000a 0x302c05d4075806e 0x24121c4c451034a)) (q (w 0xcc0168b610972 0xa4414781f10062 0xbc1c4811f0176 0x2b3c1f94031812a) (w 0xc2420f800507c6 0x1a84391826706ee 0xce01b80950d22 0x28d2147ccab1469))) (q (q (w 0x2dc147806f07c6 0x14018819f0066 0x25401780750d22 0xc7a018c135006e) (w 0x236c4688d43058e 0x201c753826f1452 0x1c8c455876f05ce 0x8ac74d40338d42)) (q (w 0x109c75380331452 0x254c3c383890062 0x4d4099802f00ea 0xbe4068037012a) (w 0x320c6448afb0be9 0x1a44213845308a2 0x7fc07f8c3116ce 0xbc1d0809503b2))))) (q (q (q (q (w 0x2540178981006e 0x33c417f402f806e 0x99c6f48ae70612 0xbc0e98def04c6) (w 0x234a017c037012a 0xaac59784530946 0x341c0518a471a12 0xbc56e80370d22)) (q (w 0x114c14488d28063 0xcc4978ae68067 0xc418483230376 0xbc4068add0d22) (w 0x1a3c2d54031806e 0xc65df80308067 0x28c037c2671a59 0xbc01881d304c6))) (q (q (w 0x61a017c037012a 0x2692018c0b10156 0x26c00281d3005e 0x1d61fa8a34806f) (w 0x1d2055cea50d41 0x12fc1c1407587f6 0x147c0a98d0f0d0a 0xca408f89c307e6)) (q (w 0x73c0ec8023006e 0x7e1e5801f0056 0x4ce41489b710c5 0x2e4409acd6f13e9) (w 0x1fbc41781cf9732 0x2b9c35c872304de 0x203400688ab0d42 0x1f2404a8ad283ff)))) (q (q (q (w 0x396445d8887084e 0x1dbc00f882f1052 0x1aaa115c02f1156 0xc645148353026a) (w 0x343f488631732 0x251c52481e6826b 0x139c72b8bd50e62 0xa3e4a986a109c6)) (q (w 0xa4645d842715a5 0xa3c5ea8b8d1bd5 0xa42147c9531cae 0x341b7828f1a1a) (w 0x7c01b880d1096 0x15a40e787ee851f 0x73e35087231452 0x8ac0ff8135051e))) (q (q (w 0x1ae400f884b001a 0x1c8c01b880d1156 0x7fa09ac02f0d42 0x7c42581350612) (w 0x2d9a09ac02f006e 0x20c05f41ff8bc2 0x20a472c8d2f1162 0x8ae35087230fc2)) (q (w 0x1b2c00f83091632 0xdc40688ab0d72 0xa3e01786a10e46 0x20a465b86cb0455) (w 0xdc406802f1632 0x1e4148422b803e 0x20a472c8d2f0336 0x8ac184801f005e)))))) (q (q (q (q (q (w 0x218c45487ee8457 0xc7e5d08b648523 0x2f0c572847710d9 0x10921c4c1d9000a) (w 0xf8c5128469012a 0x1400f85230702 0xe245b385e70742 0x3a221e5c1ff063e)) (q (w 0xabc07c818f069e 0xbc7088ccf0606 0x1d4289831f0712 0x7fc63b894f034e) (w 0x358c33d8b59000e 0x276c5c18a3507f2 0x2d9c1d081d90796 0xf2c5c189810042))) (q (q (w 0x1b7c58d822a8797 0x9bc30d878f0e46 0xdc4068b670b9a 0x8ae0ff831f0712) (w 0x8ac72b8e0d0521 0xe2400f802f1096 0x2602115c1ff063e 0x28ca148c22b084e)) (q (w 0x1c6436a8291012a 0x109c6a2830911b6 0xdc406802f0456 0x8ae0ff831f0712) (w 0x218c3f7852b10b1 0xe24425801f0456 0x2892115c1ff063e 0x17ca148c59b00ea)))) (q (q (q (w 0x1a1421283090136 0x5ec221866107c6 0xf2c115829108a2 0x7fc18f80050742) (w 0xc020ffcb650b56 0x35d43208329023e 0x224a115c0070652 0x32e2148cb19110a)) (q (w 0x68c22e431f800e 0x1ae43608a810713 0x22d21e5c8ab128e 0x33b454d43ed800a) (w 0xd5c58d81cf04ce 0x1c8c45586b9001a 0x8ac42581ff0d42 0xf2a0e7c3ed101a))) (q (q (w 0x203411581cf1a5e 0x14245c541cf87da 0x1f120e7c1cf0457 0xdd21e5c2671ace) (w 0x19ac20f43ef9cc6 0x73c2cd8ae70612 0x325a21fc22b005e 0x19843328ae70612)) (q (w 0x11244ed83830526 0x158c1f744438886 0x1a843918443087e 0x8ac01781ff039e) (w 0xc2429e841e87df 0x73c2b18e630ad6 0x276a21fc22b005e 0x73c21f859b1b1a))))) (q (q (q (q (w 0x10fe115802f03fe 0x11441e5809b0f89 0x2ce21e5c3ef087e 0x2b2c4dc8d8d0abe) (w 0x8ac01781cf0796 0x844d041cf83fe 0x17b44e183050457 0xdc0ff8a3516b6)) (q (w 0x15ca147c1cf051e 0x62414b897d13e6 0x19fc70880f90606 0x16a4311868f0c0e) (w 0xfdc1fc880d16d2 0x8c0d683cf07b2 0x11ac4ef80790136 0x28d458585110a1a))) (q (q (w 0x27645f28a31177a 0x1c1478b8b024e 0x2e2a011c1cf03fe 0x7fe01184451616) (w 0x1f04147c3571b39 0xf2e4258e5909d6 0xfbe4148be70c8d 0xfba1e5c4530796)) (q (w 0x7c40683cb1176 0x109c0ff802f006e 0x93a00fc1cf0046 0xc1437d81bd1c72) (w 0x1f1424486a118da 0x2e2c270812713b2 0x7c12181cf026a 0x21b41ec83828047)))) (q (q (q (w 0x2f94213841f0046 0x4d45c5850d024e 0x138445d801f039e 0x7c0e781351716) (w 0x8e00f82430f4a 0x4d600f81cf0269 0x4d40938be51939 0x2bc21140238046)) (q (w 0x49c1cf8979005a 0x74c13180371716 0x7e00f81cf0136 0x7c406802310c1) (w 0x26a4665401f839e 0x1404c88a08047 0xde72884dc805b 0x74c106828104b9))) (q (q (w 0x18c5a3805c826b 0x18e04889c507b6 0x191c45c861103d5 0xfe13d803e839f) (w 0x274a0ffc27b15cd 0x23bc45d425d836e 0x75c6af43cb84de 0x8042fd43ef9802)) (q (w 0x19c430a42018b8a 0x167a20fc3170636 0x1f5221fc5a11b22 0x190c561444384f6) (w 0x29545178383077a 0x178414e8b0b14f2 0x2fa431086ce877b 0x28c222ac39d1676)))))))) (q (q (q (q (q (q (q (w 0x2fa45f08b51004e 0x11a61f9838288bb 0x21f223bc1950199 0x33423b89a910fe) (w 0x129e28485a288ef 0x13ae2f68b5f0d11 0x116c291c481147d 0x148a22dc509132e)) (q (w 0x28fa291c37f0a06 0xe74234452b91c6 0x2c02234ca6d0902 0x30cc00380291896) (w 0x2dda2b9c5ab179e 0xe7463f458993de 0x1e5c32f45b197d2 0x1f46b745f39682))) (q (q (w 0x118a30ac19b032e 0x2e646d444638346 0x158448c89e28c47 0x28c15d45619b32) (w 0x1a140ee80d905ae 0x177a31dce07148e 0x6946cd8d811816 0x251c06385348c83)) (q (w 0x190e455876302c2 0x17940e682850b8d 0x197e1298c2e8b8f 0x422335c0ff0335) (w 0xefc2d1410989e2 0x11cc086819c877f 0x11ce2638412833b 0x24da338ca930862)))) (q (q (q (w 0x16c4c346cf85a2 0x17843c0478f884a 0x1e5e1da877a8f03 0x3ea3d2c1d51645) (w 0x108a3d6c1d303aa 0x1f1631582631976 0x28342f084190b85 0x7f40f885c88fcb)) (q (w 0x7f62848c7483e3 0x353a2e4c3571761 0x1fbe2f08a0d1b5e 0x251c2b5833711b9) (w 0x7545d783a4866f 0x35f22ddc5bb12aa 0x1fc668b8795055e 0x1f821b3cdd906cd))) (q (q (w 0x19433948078c8e 0x1a3443948458ca6 0x1a3e34788728d1b 0x14aa423c26d0f81) (w 0x26e42cd8c6f0902 0x1b8622786e09093 0x3252427c2971a2d 0x2ad458c485b83aa)) (q (w 0x21de2a2886586ae 0x21ee0408a9f1655 0x321a1fdc3fb0ee9 0x25023bac4e116ee) (w 0xcf243ec5470a92 0x227614f8bf5048a 0x2172450c29f12c9 0x133c23887e709e2))))) (q (q (q (q (w 0x191426d44f1899a 0x22a622784208c8b 0x17e41bf83c10045 0xa6614c833c8047) (w 0x13842848b791095 0x22d60408e668bf3 0x3b40c380731759 0x1ce0dc816b06c6)) (q (w 0x5ae0a584b705c9 0x12de41788e10ad1 0x1c443b287ab1539 0x6c40dd48c192a6) (w 0x22c5b841b18472 0x20dc50e882291a3 0x19946ba48d391a2 0x8a437148e38656))) (q (q (w 0x24667058826920b 0x21c24c0c7cf10b2 0xd5c19f49a199be 0x17fc4c949b582ce) (w 0x5840ce45518aa2 0xa7c1858e92833b 0x23c50f49bb83d2 0xf7c2b38e409387)) (q (w 0x12262448872938b 0x21ca15dc62f0575 0x198c43942af855e 0x193e32788728cc7) (w 0x19a2333c62f0ccd 0x18bc2d546698c5e 0x193632688728b57 0x21ca324c64910e5)))) (q (q (q (w 0x18bc15c463d8c7a 0x125631784948573 0x21ca240c48110e5 0x121c4394485890a) (w 0x123e317848e890f 0x125a249c62f0925 0x123443944978c5e 0x1a4e3178692891b)) (q (w 0x21ca15ec62f0579 0xadc43946618cc2 0x26ce31789b2856f 0x2afa4e6c62f13c1) (w 0x29e443949d38c5e 0x2786548887293b3 0x2bd24f2c62f1629 0x18bc58f49f38c5e))) (q (q (w 0x287e3178af293f3 0x32d2519caed10e5 0x18bc53a4a398c5e 0x29763178b009493) (w 0x2ff253ac62f1659 0x18bc5894a798c5e 0x14ee317853a9523 0x314a54ec62f18c5)) (q (w 0x18bc68e4a9f8c5e 0x2afe3178b2e956b 0x325a46bc8d710e5 0x18bc5b64ad38c5e) (w 0x2b5e3178dba95ab 0x1efa559c62f1565 0x249c43947bf8c5e 0x15e63178578924f)))))) (q (q (q (q (q (w 0x2242480c62f1201 0x18bc43648918c5e 0x25b6317896c90db 0x21ca0e1c62f0385) (w 0x18bc29b40cd819a 0x1ece31787b28a6f 0x1642571c62f1689 0x18bc5fd45918c5e)) (q (w 0x2bb63178c7295cb 0x2f2a07ec62f01f9 0x18bc6794af38c5e 0x17c62f8887295eb) (w 0x2e1a108c21110e5 0x18bc2174afb8c5e 0xad615a8872885f 0x2a5a57fc62f16d1))) (q (q (w 0x18bc6454a978c5e 0x181e30388729603 0x21ca589cb2110e5 0x11dc439458b8b16) (w 0x19f6317867c88ef 0xc7a22dc45b10e5 0x11a4439431f8c5e 0x18ee317863a88d3)) (q (w 0x21ca58ac62f1b61 0x148c43943bd877a 0x15ce31785728a47 0x21ca2fac62f0be9) (w 0x212443947f18fe2 0xfee31783fa9093 0x21ca0b5c62f02d5 0x386443941b18362)))) (q (q (q (w 0x127e24f8d9a8c5f 0xd4c19d821f06e9 0xc3418582e90d56 0x20ba19dc6bb0e46) (w 0x1444322487391c2 0xca436e84670246 0x238666a84948c8b 0x273258fccc70ce9)) (q (w 0x13844594b218906 0x2cbe1648ae6965b 0x15ca59ac0571ba1 0x13a442e457383aa) (w 0x2bb451f4b4590a6 0x218451684e116a3 0x19d25abc8570dee 0x14542ea87ed063a))) (q (q (w 0x153c1af835d10c2 0xb3434d854b1c3a 0x17f45ab88750ca6 0x1d2c44d885710d2) (w 0x175634889530f56 0x1fb42cd84e10625 0x152c70e88610a2a 0x1a4442b8653059a)) (q (w 0xdf42ea86088627 0x182c1fe83e50702 0x33ac34245d58466 0x13a44c988750ca2) (w 0x292c64988611c42 0x175442587bd09c2 0x8cc348860b10ae 0x175643485fd107a))))) (q (q (q (q (w 0x182c2a183810925 0x15c00482331416 0x8cc10c869316af 0x17f43298ad896b3) (w 0x175441689530f56 0x1fb40448e5a95b3 0x20741c384670d62 0xa5c14f82a30aaa)) (q (w 0x1bdc430896503d6 0x182c1be83e507fa 0x8cc10c803d0a52 0x20b445587430d72) (w 0x20f443485d516b2 0x21d456885fd040a 0x7ae2ea869315b2 0x2aec30f8bbb1cd5))) (q (q (w 0x70c1318a5d09aa 0x16ac0ea8909194e 0x8cc10a80530012 0x202c189887480a7) (w 0xc1a151c5ab103a 0x942189c83d0db6 0xc4c0de808b0b2e 0x84c1fe880d0546)) (q (w 0x282c3058609068e 0x8cc10285fd0d26 0x15ca151c83d03d6 0x63a189c1d50c5a) (w 0x1e744ad846781da 0x316c329800b0622 0x179430f88751576 0x17f42e28c070b9a)))) (q (q (q (w 0x282c1a2834b0b56 0x207430584030c12 0x85c10c83470626 0x15ce0f582a30466) (w 0x1ec444d83110ce9 0x194c2338e1d0d32 0x30bc55d88750b9a 0x7340eb800b0f02)) (q (w 0xc4c40e857304a6 0x282c30586090806 0x85c1a58345068e 0x17f442b82a30432) (w 0x2072151c1eb0466 0x20b45ab80531142 0x81415186910432 0x14e0f58ad10466))) (q (q (w 0x7ae60382530f01 0x1712151c65f0b89 0x63a189ccbf0c3e 0x5ac574457381ee) (w 0x262c34f416b8b36 0xb6c59a8e631c3a 0x30d455d82d91416 0x1a3c1198219042a)) (q (w 0x27ea2cbc5fd00a6 0x209c3fe835b1a4a 0xb6416d8b350b2e 0x8541028c351576) (w 0x1a3411982191416 0x1ea21adc0530d1e 0x1fc455d8cc3055e 0x1a3c10a8219137e))))))) (q (q (q (q (q (q (w 0x39b22cbc2330c12 0x30ec32745d584ce 0xbb4178829701fe 0x1c2c32884e1103a) (w 0x1a3435086750cf2 0x6f465d85bd0012 0x8542e6861f192a 0xe0434782190c12)) (q (w 0xd6c2cb82330c16 0x20b21adc79b00a6 0x30bc13385bd91f6 0x1824347871906b6) (w 0xd6e4a980530466 0x1a8439185d50b79 0x8cc304821506b6 0x20721adc0530d1e))) (q (q (w 0xc242cb85d58622 0xd6e43a805306b6 0x165e2f885a90c0d 0x99c1848c410b79) (w 0x2aec33187811ae6 0x182c1fe82150302 0x1a3c119860906b6 0x2c142de45e580a6)) (q (w 0x32fc39182670c3e 0x142f281df0d42 0x2aec2cb86630432 0xff434782150302) (w 0x8cc304835b0c16 0x200a029c0530d1a 0x24ec34f42159552 0x2aec233821486b7)))) (q (q (q (w 0x1e42018a0b0302 0x215c1a2834b0016 0x1a4410b8421146a 0xfdc2228b470432) (w 0xff602982330c16 0x39c26d82c91659 0x8540c780d5019e 0x18b442b83fd10ea)) (q (w 0x100c1be8a0b0752 0x96403c83810ab6 0x1a441a58a350016 0x173410c8347068a) (w 0xfdc2108255185e 0x182c2228b47042e 0x3a62073c23300a6 0x66c3fd80ff126e))) (q (q (w 0x166c40c43fd976a 0x3fc27084e9126e 0x11c4267812f1c9e 0x194c2a986988b7b) (w 0x24ec3aa85bd0ff6 0x1a3c1fe86d70db2 0x3fc49b8e0887fb 0x25f4074816a8aa7)) (q (w 0x24ec3aa869909e2 0x154c0cd86d70db2 0x119c1fe88f30ca6 0x7ac2ca88751576) (w 0x16ac07385ad0b62 0x1a443478345068e 0x1e412a800b0696 0x28d410c8217070a))))) (q (q (q (q (w 0x100c5a3855b0842 0x182c1c0844507ee 0x14c11985fd1416 0x185a073c2330c12) (w 0x1c1a0b5c6190792 0xdf429342178872 0xf260228cd28467 0x3cc0a184570b39)) (q (w 0x1692079c035172a 0xd45ca806d0152 0x2a628e862e806b 0x15aa0a1c1a31b05) (w 0x158c06643fd86ae 0x149e50f8b5088af 0x2fc22cacac71581 0x30dc178459d88e2))) (q (q (w 0x16c61078d648b4b 0x2b6a2dec1c1138d 0x34fa2f2c1b5041a 0x1dbc2c74609927a) (w 0x182e43383770e42 0x71e17781c705d9 0x2af230bc3091631 0x11c44b146198efa)) (q (w 0x354467b86188c3f 0x327c0dd46199042 0x1b66256848e8cbf 0xe0a36dc4af091d) (w 0x1e22290c521053a 0x402383c427141a 0xb740dd478181fe 0xa141408e0714aa)))) (q (q (q (w 0x1ea66bb88628f3b 0xdca3d8cdc310cd 0x35b445547fb8622 0x2ac42cc86d29143) (w 0x1fec4898b4e8b33 0x88e111820a91e7 0x34ca4b1c30911cd 0xc246ac498b837a)) (q (w 0xc442748a94938f 0xc7e093831e9417 0x21b251ac2171171 0x10f44a8486d824e) (w 0x1a3c348849692a3 0x1a1417c8a969583 0x34e42124ac78526 0x59c3af4ad181fe))) (q (q (w 0x1f3c3e48a810ebf 0x2a5c1e9846895b3 0x90607f824087a7 0x1f24234c75f1125) (w 0x1f3c2b4834f069a 0x6b4259817a8ebf 0x1b042a28ce3031e 0x51423585350a5e)) (q (w 0xc6403e8622828b 0x1b7c1bb819b032e 0x209c1a986a10e46 0xd3c1a681450fce) (w 0x1d7c211804f0ad2 0x984133826505f6 0x2c1ef805b00b2 0x203406d84d31716)))))) (q (q (q (q (q (w 0x2b441e781230482 0x36c55380ff08d6 0x1f656884d31716 0x12c414980dd0f51) (w 0x114c22683d3101a 0x108c132845111aa 0xbe418484d31716 0x16c5e1807d0122)) (q (w 0x4f20a2cad11786 0x1a1c706813d8b9a 0x1e1c430857f00c2 0xbfc4068953128e) (w 0x2e2c07f826507a6 0x906258842709a6 0x1a1c149c0dd10c1 0x2b1c56a43d394ae))) (q (q (w 0x134c5c5824107a6 0x113424085ab0962 0x108c22888d508a6 0xf7c03e8091028a) (w 0x251a03ecad100b6 0x358445841458d82 0x2e2c03e800a8483 0x322203ec0db09a6)) (q (w 0x1d5426589d108a2 0xfb440688b10e96 0x7c017822b1096 0x36c23580ff0256) (w 0x622095cc7100fa 0x20a2115c04f00b2 0x5121e9c85308d2 0x3741e9859f0342)))) (q (q (q (w 0x373c5e882f90d0e 0x3fc39a895704ca 0x2e9460f800508d6 0x1244258837f1872) (w 0xf3c06d807d1582 0x1136095805500b6 0x1b5c4a1853510ad 0x2b62343ca7f0d82)) (q (w 0x63c0cf834f121e 0x113440686870456 0x3fc1e7804f00b2 0x12cc61c8c1f08d6) (w 0x1f40958ac10922 0x260c540422b81b6 0x622226cba3101a 0x11340cf805f1a4e))) (q (q (w 0x12cc560822b028a 0x307c07f8c390922 0x1f606d807d0256 0x4ac03e83df15a1) (w 0xe1423588a080fb 0x1f426b80ff1096 0x4ae0cf8b6a80fb 0x1144750807f1a09)) (q (w 0xa429f84248457 0x1f406d81310042 0x254c38c8df4889b 0xa445e4687901a) (w 0xe0403e81310042 0x8606d844d0922 0x11363e88df70b1d 0x156441386151281))))) (q (q (q (q (w 0x12846fb86b90a96 0x185645c88ab1176 0x1d7e07f80790335 0x14fc01084d715a1) (w 0x205c23488108a7f 0x2643c78d648f53 0x11562d58be108aa 0x11a442e8311066d)) (q (w 0x38943dc86a088d3 0xf3c234c7a908d2 0x2645d1878f1b2a 0x11540f081df005a) (w 0x2f840f04455979a 0x6ec69d86dc8f53 0xb40e6888315aa 0x4ac0a280270f52))) (q (q (w 0x25fc048842500b2 0x9c0948a2508aa 0x1f423580ff179a 0xe042d580db1602) (w 0x135c4e984af0966 0x9e29f802109a6 0x16604c878f04c9 0x516540812b14fd)) (q (w 0x1ae40a280510ae1 0x4a402c880d1156 0x12cc06d80ff000a 0x134c26b89d3095e) (w 0x1f401080270a7e 0xf8c51b800a80a3 0x274c1c080db00a2 0x8429f84d309ae)))) (q (q (q (w 0xe041f18ad080a3 0x8426984d713a6 0x313c44640598a7e 0x205c3fe83b3140e) (w 0x25f42978d4118da 0x1d8c4a987ab0e32 0xf3c4a389671156 0x5164588079084a)) (q (w 0x1fc0a2812b0fa9 0x20344a388b102b2 0x164002802d0252 0x12bc0138be900a2) (w 0x274c2d584990966 0x1f406d846b01fe 0x8429f84d709a6 0x902028c68f004f))) (q (q (w 0xeac30a405981fe 0xfcc1e7838307a6 0x1e4540880d1746 0x11ac45588b10d72) (w 0x164240842711aa 0x9c29f80ff00a2 0x261a013c02109ae 0x3fc458805180f2)) (q (w 0x84013853f09ae 0x1663d78422804f 0x8426b8c43130e 0x8ac4584145804e) (w 0x135c07f8b85101a 0x84013807d028a 0x51426b8b848457 0x4ec2cf42418042))))))))) (q (q (q (q (q (q (q (q (w 0x11fc24084af085e 0x134c115824102f6 0x1409480270042 0x8ae06d807d028a) (w 0x1b7456a802d08d1 0x12c42d5859f0276 0x5ec22789df0902 0x108c1e7805b0892)) (q (w 0x8ac04c8ba300b2 0x9c0a280050252 0x1f401084d309ae 0x8606d846b01fe) (w 0x9e24884930d19 0x16626a8505119d 0x9c203ec5a90c9d 0x330a06dc70f048a))) (q (q (w 0x11f20a2c9710c0a 0x228424d80cb0e9e 0x104044838d1c0a 0x2d0a115c8b1128e) (w 0x32f409c424184fe 0x28a122c3eb026e 0x9c60dc83231a12 0x2b9a1d5c4d11829)) (q (w 0x8472243d385d6 0x1156585842f94da 0x26ec58d446996ba 0x10ba23ec3571632) (w 0xa1413144918a12 0x134e27088648937 0x1356217887f1251 0x1b7c1bb8c8d0335)))) (q (q (q (w 0x1e4474453f8e46 0x10bc28088ce8ae3 0x41c4744615873a 0x9c456e81ba8c9f) (w 0x1d3e2688c7a84e3 0x1ea604281650331 0x18a224dc1cd0935 0x22141b947af88b2)) (q (w 0x27d441a47b9832e 0x22640cc48358fc6 0x220e11a829490cb 0x1a22442c47f0705) (w 0x120c5a548999616 0x243e2298bbc917b 0x132a442c8851395 0x382c4144971987e))) (q (q (w 0x2f724c1c7d110c6 0x394c41749bb824a 0x3a5a4e8c81f10f2 0x35da4fac9530e32) (w 0x79a51bc83f1c3e 0x66252bc6a10116 0x363c6d68251008e 0x3141618b911736)) (q (w 0x24ac35c858105e2 0x22ac4fa87610d6a 0x90c387874b0f76 0x16067148879103e) (w 0x24404a8c050015 0x212c50a8e3b119a 0x207c4588b4d01fe 0x1aaa04ac8ab0d72))))) (q (q (q (q (w 0xbc41768d8f0586 0x9ac04a82490106 0x1d8435a8269137a 0x21e440f874b13ea) (w 0x233204ac5811c52 0xb3c2ce458181fe 0x5c55742c38586 0x2284273804102c2)) (q (w 0x11c465688b1128e 0x1c3e14086e6859f 0x14d402089610e4d 0x13941e887410a5e) (w 0x15aa272c47109da 0xc7469f44ed92c6 0x1d060ad84ec8a6b 0x10b43d48d8f10f9))) (q (q (w 0x22ac45d8c6d0d72 0x27d66918d5892c7 0x24ce1778933032d 0x136404889d70785) (w 0x23121e1c425083a 0x144456a4985930a 0x10345eb4a6d885e 0x1ae41238bf2881b)) (q (w 0x20bc45584b713f6 0x176a123c873100a 0x1b467e44b78efe 0x2adc20588ba80db) (w 0x21ce35c81988817 0x174a28dc51b1729 0xd405c45d38ede 0xd62288c0b0176)))) (q (q (q (w 0x684604851b087d 0x3be077823a8177 0x20bc706829f1265 0x1b543b4814c8477) (w 0x207c28dc72f087f 0x10fc0cb4405880a 0x1ea403d8440887f 0x21f43928d8f0e8e)) (q (w 0x47426d407b8a8e 0x26404a880c823b 0x233450a848d0016 0x1ce00480728883) (w 0x116a0edc1db03c1 0x2bfc50a41e1889e 0x2ac3e1445b885e 0xdd419c824c891b))) (q (q (w 0x1c8c37d8199049b 0xce645586a10d72 0x10822a3c0ab1019 0x2644848c950c42) (w 0x151c3e4472583aa 0x1a342d58725094a 0xa3c406454787be 0x1a342d583df0e4a)) (q (w 0x1a4425287d50a8e 0x2646218700851f 0x2400284c30d4a 0x29e22a3c68d07be) (w 0x1c9635c819b01fe 0x2403c80991156 0x1fa23a3c28f0d1a 0x141445288670a6a)))))) (q (q (q (q (q (w 0x20a229ac4e11616 0x18ea3e1c9471852 0x10041338309188a 0x38bc2a1856906e6) (w 0x1407d88b90a8a 0x3fc3e186a10e46 0x1dbc391853509b6 0x398c23f88ab0d42)) (q (w 0x26a4222847f138a 0x1a344548421084e 0xa3c2a3884b139e 0xa3e348874707be) (w 0x91a200cc511889 0x20340ac828f1452 0x2012200ce630802 0x26f4514882f1782))) (q (q (w 0x1e40488099101a 0xa5229ace63051e 0xc8c5f1454795ca 0x56c4fd463b99b6) (w 0x814401882d0e8f 0x26bc4c78d648fd3 0x3a241ef87e900ba 0x100429a8e63051e)) (q (w 0x398c51488708fd3 0x1a924c7c28f101a 0x1f0a4e7c3df000a 0x272c07f87170afe) (w 0x144e7847f0a86 0x32524e5c38307be 0x22044e581d518a2 0x1fa44c7889518fa)))) (q (q (q (w 0xf7c73184010a6a 0x15fc4c14401851e 0x11fc68588d514ea 0x22440ea89cf0756) (w 0x10844e285670042 0x1404c8ba31102 0x1004147868d07be 0xdf41ca83c28a6b)) (q (w 0x15e21e1c3df138a 0x1a3400283c30042 0x22ac03c87248af3 0x1a340048579139e) (w 0x107464185c28af3 0x379220ec397161a 0x21d2392c0790122 0x109c40689bd11de))) (q (q (w 0x50c0958c868fd3 0x16fc26486810fd2 0x1c942128421070a 0x224425984ad037a) (w 0x11ac01084931366 0x1bec20e89c50ace 0x21c445586a10eae 0x2442585ab0386)) (q (w 0x20340b8868d07be 0xa3c20085350af2 0x63416982ba8287 0x29b463b81ad0602) (w 0x5ec01085ab1676 0xf0c048804b095a 0x231421784d51252 0x5c429a85790286))))) (q (q (q (q (w 0x1a341ef80090802 0x2e9a025c691051e 0xf7c462800500ae 0x182a02bc04b0132) (w 0x2a4417283090e2a 0x151443f84bb097a 0x27142a18e6306d2 0xa14310847f0376)) (q (w 0x108421388811352 0xb43468009057a 0x12c02b8ba7041e 0x26400283df118a) (w 0x398c2b4414384ce 0xf7c4408567051f 0x12c016809904ce 0xaf653a89ac8577))) (q (q (w 0xaec2a1847f0756 0x140a186a10e46 0x231434688811746 0x2641ef80570096) (w 0x11fc2a1414384ce 0x108444089e302f6 0x182215dc3df0132 0x27142a185451172)) (q (w 0x1084213888108fe 0x77c0db81f3153a 0x32ec61786a10e46 0x2e9c1078ba3192a) (w 0x1a3415d8143000a 0xf7c462802d00ae 0x37ca169c04b0132 0x1c8c2b4837304f6)))) (q (q (q (w 0x20b44e883570d42 0xb4c46a86a10e46 0x7cc0db8c2f153a 0x50c64a81df1976) (w 0x1a345d3820f0576 0x10845d1800500ae 0x2641ef88c5005a 0x24c439740578096)) (q (w 0x4544504143822a 0x5d40b8828e83bf 0x150a0f9cc4504ce 0x244bf8bef004e) (w 0xf7c04c80278842 0x30ba15dc1f300ae 0x24e2169cc951976 0x1d6426484cf022a))) (q (q (w 0x54c16443699096 0x2b8c1b488970612 0x3dc2358021095a 0x18841518077138a) (w 0xe140dd82d304ce 0x1a342d5804b1746 0x126c01c84211352 0x1444080570d4a)) (q (w 0xf7c0f984a51152 0xa042d840778132 0x8dc02e407780ee 0x26bc5ed42a3841e) (w 0x17604c82a300ba 0xa3a169c87f1cbd 0x8bc34282db030e 0x2354058866505a6))))))) (q (q (q (q (q (q (w 0x357c2f4865f052a 0x17402682530b8a 0x1a9421082670546 0x16ac02b8691000a) (w 0x2640f983df0d1a 0x1dd455b405d80ee 0x159c07b812b1a52 0x2b40a840f79096)) (q (w 0x4c40d480f502a6 0x3dc731856b0612 0x220463e88d505a6 0x32ec3488421070a) (w 0x28440e68ba30096 0x15c3528009192a 0x174130804d000a 0x13604c83df03e6))) (q (q (w 0x11ac02ec1df1039 0x13415d89e30a86 0x15c42581f300ee 0x2645d18881070a) (w 0x172026c04b07be 0x11fc4258425070a 0x12c2af854308d6 0x5ec210405787be)) (q (w 0x9a02bc3df00ae 0x9e02b84c307be 0x25fc2a18bf70579 0x1c8c440842117de) (w 0x212c462868d0d42 0x15c02583df004e 0x9e026880d137a 0x17607f88b90f85)))) (q (q (q (w 0x22144e78a550d0d 0x159c25d8e6300ba 0x15c026804b0a8a 0x1a4422284271102) (w 0x9c21089a905a6 0x394c43a405d87be 0x2b640e882d00ef 0x1e6c5468c030fb5)) (q (w 0x6b40a9830912a6 0x1a1c1a78e630316 0x171457185cd0406 0x84259847f139e) (w 0x76c2d5805d0a86 0x26a4348868d05a6 0xf7c00280270842 0x15c026880d0096))) (q (q (w 0x109c45c8860804f 0x150c2a289e30842 0x4f4594405d87be 0x22e458b8e331c5e) (w 0x254c3c385ab101a 0x3dc08a881881ef 0x273c2678d290256 0x12cc23f87571096)) (q (w 0x109c46a88ab05a6 0xf7c2128421070a 0x13401384a50096 0x17429c805d08d6) (w 0x1a341ef888100ae 0x15e2db8868804f 0x1763a587771a8e 0x24439280db0b25))))) (q (q (q (q (w 0xe142e6805c81b7 0x36c4d4855b0c56 0x1a8437d8d4904ce 0x1423f85ab17c2) (w 0x1e4026880d0096 0x1761ef868d004e 0x36c2ef866b09b5 0x1ae437d8d4904ce)) (q (w 0x150c26a88ab0d42 0x203402583df00ba 0x1360138079009a 0x1ae402ecb4d1039) (w 0x212c06dc0791156 0x9c025804d01ef 0x13608a88b0804f 0x2072095c1151039))) (q (q (w 0x36ac401404b8096 0x564346804b105a 0x9e013817502e2 0x2072025c2a105e5) (w 0xa8439341319ae2 0x104a09ec2ef1336 0x2ffc4af418b97fe 0x193454741a99322)) (q (w 0x75460c41db8b52 0x7bc1a88b3083e7 0x350c57385690f0e 0xfac61f422f92a6) (w 0x18cc1774261875a 0x22c2147c3110cee 0xefc2d042a38816 0xd7c18d86aa8577)))) (q (q (q (w 0x1c645c7856915ce 0x160c3f042bd92a6 0x24c28342d39046 0xda608387c08127) (w 0x208c4158d2f1a3d 0x2c1c6eb43ab904e 0x28c21dfcd1f071a 0x309c12343c3824e)) (q (w 0xcf4023833e848f 0x1c441748946867b 0xcfe466884a85d3 0x8ec50d83df81fe) (w 0x8ee706882f053e 0x1a7a200c0430411 0x12a21a0c3590682 0x22941db800f0a92))) (q (q (w 0x1dbc09c81370b1a 0x24cc02087090d96 0xbbe0828a0505de 0x229400781650489) (w 0x4e40cb88ff0b1a 0x41436586b90ede 0x1524319875c801f 0x1a8c1bd82a902ca)) (q (w 0x39436186c50dfe 0xeec00880c10956 0x461628139026e 0x15241da813d0e05) (w 0x16344528165002a 0x1b543b9819711fe 0xb1400886c90d9a 0x1c244ce867905e2)))))) (q (q (q (q (q (w 0x414177800f0f46 0x1b64071400f89f6 0x562a282cc8023 0x1dc427384e307a1) (w 0xe343de8471033a 0x22ac3b187570d72 0xe3474e88aa8183 0x4de681881e81cb)) (q (w 0x4e614e8b0b14a9 0x4f62f08591185d 0x91614e8b0b1c0d 0x91612282dd0271) (w 0x22e2154c6cf17bd 0x1d0c214841107d2 0x22400142c59156 0x1ae43d488b1115e))) (q (q (w 0xa2c6d042dd9156 0x664044813e8517 0x99c5cd8b9c827f 0xd664aa880c85df) (w 0x99c1438a571019 0x66403d813e86f7 0x1a8c43e407b928e 0x103c2088017075e)) (q (w 0xede3d481610a5a 0x250208cc6a70231 0x1ea46c7896309e6 0x1ea1ddc8ab0d72) (w 0x1ae4214842d0862 0x172a03dc8ab0ec6 0x31b20ecc1d90746 0x36b40d943a392fa)))) (q (q (q (w 0x233402c842e87d3 0x102e1cd838280b3 0x388a207c9a51019 0x7e6131826503f2) (w 0xea131c4e1085d 0x2d605a80b903f6 0x1f205cc94b17ad 0x7ee240807d8cc2)) (q (w 0x27041ca802109b1 0xe5604b880c8043 0xca43448a5914b9 0x2032208c1231592) (w 0x11ac500441d850e 0x62e0c58a92884b 0x2ce0db8da30165 0x2452249c26f1c6d))) (q (q (w 0xe860028d630742 0x126e4a38af90ec9 0xf5e354873b07ad 0x176a252c0891719) (w 0x251a254c72d0efa 0x45417944ab82c2 0x12ce14f82f2895b 0x89e3fe822710a5)) (q (w 0x203225dc2811019 0x4d4406420d841a 0x12f61ab84ec826b 0x2152264c63f1019) (w 0xd5c6a644d58456 0xfbe1f7880c89c7 0x10fa27dc9131761 0xa3c265443f82ce))))) (q (q (q (q (w 0xa3e44d86b50eaa 0x5c02083eb12e1 0x22c46368757075a 0x214c4558ab7128e) (w 0x22ea283ccad0bea 0x10400b8c6d04c2 0x1d5c26589471162 0x1d5c41c84cd1156)) (q (w 0x217a00bc8ab1c0a 0x5e00b883b0546 0xeb430f86e910f9 0x31b445d8757025e) (w 0x99c506412f9156 0x32b473e4261884e 0x13365cf880c8997 0x39229ac1811019))) (q (q (w 0x11b404281990092 0x245c4b0842d1cf2 0x22ec08986df0eaa 0x1a843a587bb18da) (w 0x214a072c38d1c0a 0x70c7354549913e 0x19e43828bf48387 0x454259455f8b9a)) (q (w 0x15e608a88ae8967 0x37aa2c8c1130d61 0x4bc16789eb14e6 0x4540728812825f) (w 0xa0614085e48b27 0x11b200bc593002d 0x10e445d459397aa 0x177e48c87ce8bb7)))) (q (q (q (w 0x2e6a01fc435007d 0x1c6423e45e58d5e 0x11f63db892312a6 0xf2472145e9936e) (w 0x20644088e13025e 0x15221e4c8ab0ec6 0xf2408a872f059e 0xf2642588ab0d72)) (q (w 0x2f7a2fac72f1039 0x2d3c421460983f2 0x364c0e3460b97da 0x18ce5c78b908c3f) (w 0x182231fc5eb1729 0x14ca304c1d50552 0x1822299c8b90812 0x251c0cc80ff00f2))) (q (q (w 0xeea326c8ab0d72 0x2f6441988111446 0x14ca1ddc8ab0ede 0x22ac35c81990a96) (w 0x219c72988188a67 0x1a1e270887a8cbf 0x20b21ddc3bb1051 0x197c1dd469f82ce)) (q (w 0x1a7c4a3864d0a66 0x1a8439187b71286 0x203434f88d08777 0x354417743bb8776) (w 0x288c5c78309102e 0x1c8c6bf87fb0436 0x1a8432383570ede 0x214c413885d1156)))))))) (q (q (q (q (q (q (q (w 0x13f43bd43bb8776 0x2b9c478867506be 0x1e6c3f08d890ad6 0x13f6419865312a6) (w 0x197e41083571361 0x2b2353c0ff101d 0x3fc03c880d0c12 0x20b44578e431b72)) (q (w 0x22ac35086b90e46 0x239428a8d548d87 0xa7c18888dd0d8b 0x1a843918827102e) (w 0x14542b68b188d93 0x1c8c413864d0d82 0x68c6d3456d8d42 0x1b363e7826708c2))) (q (q (w 0x22c05581e7149e 0x1a84413856d101a 0x1b3e28a87e68adb 0x1fc22b6c56d0d91) (w 0x1b346e946178c2e 0x1a8404580ab03ce 0xcda364c8ab0d72 0x185c40b83110d8a)) (q (w 0x1a8439186c9101a 0x1b0c413885d0ada 0x378452e43bb8776 0x26d4184884e8adb) (w 0x224c36b89230522 0x185e0b383570d4e 0x39222c0c0790b01 0x18545f4839d16fa)))) (q (q (q (w 0x98c42546a7889e 0x1a9c0ca8ae884c7 0x65622786e10a02 0x14064198e2511e1) (w 0x160645785811c85 0x287430bc6171019 0x2d8c03c83de8d4f 0x1c4c35c88eb1126)) (q (w 0xf7e0b388210cbe 0x15aa32fcde31449 0x208c1ab86a71c3e 0x1e3c4ab43bb8776) (w 0x1b0e1f6800b0132 0x114c4878bc50015 0x7c44ee828c8d8b 0x285c5e181db0606))) (q (q (w 0x142c7248b85129a 0x534414844f032a 0x1b143e48ea50ee6 0x2c4c27086c3101a) (w 0x1a4c1dd842f073a 0x325415b800a832b 0xddc07f8267126e 0x76e0ea87230a7e)) (q (w 0x7c641488250299 0x1cd413385711349 0x34bc22783039062 0x31a44ae81bb0642) (w 0x30d40ed877303e2 0x7541f687f10612 0x190472687e083b7 0x1da43e481f108a6))))) (q (q (q (q (w 0x76c40689530156 0xeec41981951096 0x3fc15441958d26 0x656353819483b7) (w 0x26a42ad83f70c4d 0x141445182670b9a 0x226c3f083770cf2 0x1dcc3b6800f0e46)) (q (w 0x3e270814d030a 0x113c6fe87df13cd 0x2044712800f1052 0x2852007c4e11066) (w 0x1e468a846b0242 0x108c11983db079e 0xe7421789591252 0x285407f8290830b))) (q (q (w 0x26a445184810592 0x6162178185088a 0x1e4164826710c9 0x113c30a850b1c92) (w 0x3c0b3842f030a 0x1a4c217839d08ee 0x1ab2007c1950776 0xddc5328e1b03da)) (q (w 0x1c8c385889b06be 0x1db447981610cba 0x152c28d879f0ee6 0x212c414882503e2) (w 0x138454441859066 0x279c51289b907ee 0x1ee20f6c44f0cbe 0x4220f8c6c11cc6)))) (q (q (q (w 0x14543f08e4d0ea2 0x113c0f6838503e2 0x20447128115030a 0x212c1dd86931066) (w 0x15e440e4109832a 0x3c08481951096 0xe7458986c2801f 0x3e00788568213)) (q (w 0x2cec27081bd0abd 0x20320c2c42f17d2 0x7b646881958c9a 0x7c641f8e65039d) (w 0x14ca119c431116d 0xa460b388ab0ec6 0x203431b85a70385 0x58417385dd05ba))) (q (q (w 0x2b1449b42a983da 0x64c249880d0386 0x194c5c782a901fe 0x1edc391879103da) (w 0x208c419882f0d42 0x251a154c6a7001e 0x363c1c982cd0a5a 0x175c309860f0ece)) (q (w 0x19d40d986ab0e6e 0x194c1ae8a770aa2 0x9e43cd87a90a02 0x15ac35c874304ea) (w 0x20bc455876112a6 0x208c41988111c4a 0xc86515881c85bb 0xb741c9c16706ae)))))) (q (q (q (q (q (w 0xaa62d6800f0552 0x1c8c42c85c9104d 0x394c40b42dd8d42 0x2174350872305ba) (w 0xaa600782a9104e 0xeee13d843d1159 0x1f846c48e2b017d 0xb3c03c884b00b2)) (q (w 0x1b2c20385ad1162 0x1a8439188ab0d72 0x203404b8608817f 0x2fc07f81930926) (w 0x254c1dd87c902ca 0x4bc42540bf9066 0x3fc03c8083119a 0x19344a38199101a))) (q (q (w 0x16b445586b9017e 0x10bc41240bf880e 0x2fc414443d89c2 0x9746ac40bf905e) (w 0x203418481d50f2a 0x20bc3e480ab03fe 0x14062d581c288ef 0x36240d280351cc5)) (q (w 0x20342498d7700f2 0x1c8c5d884770a02 0x209c05f882f0d42 0x172205fc2a9001e) (w 0x2eaa280c6a10e46 0x1a9c05f45058346 0x146c28088588a37 0x390a05fc00f017e)))) (q (q (q (w 0x20bc714823b00f2 0x2fc154800f103e 0x389454a88288477 0x13842c0851b9066) (w 0x101c2d683c9085e 0xf2611d80bf0552 0x2a5228dc43d0a35 0x205c505831104c6)) (q (w 0xf2442e885910a6 0x98e05f82a9001e 0x14121e4c3df1065 0x50c2ba86c10a8a) (w 0xe144258471022a 0x31f42118615079e 0x7fc3e48451012e 0x20447128325101a))) (q (q (w 0x2fc131823b0792 0x2d8c40e41438552 0x1b7c03c86151096 0x50c11dc6a11c86) (w 0x50e13180bf0552 0x35aa1e4c1ff10b1 0x1f3c04b86151c12 0xc44192880d0792)) (q (w 0x209c42e8859102e 0xaa405f82630286 0x1e402c40bf801e 0x182440641439c86) (w 0xaa634f81ec84c7 0xb7415486a71045 0x1c8c05642a9801e 0xaa615483c98d42))))) (q (q (q (q (w 0x28b21efc6a7105d 0x2662282c829087a 0x3fc466884b021a 0xc5c18d835300f2) (w 0xce40438083115e 0x20346bb8a2904de 0x14140b388750c9a 0x1416154800f07be)) (q (w 0x1854425810d07d1 0xc5c18d835300f2 0x28a41378339115e 0x21d4326880d1aee) (w 0x14141ef882d02ce 0x3c16e82a9001e 0x2614004812885bb 0x25c1d088cd00b2))) (q (q (w 0xe8628d882e80b3 0xf7e40c89391529 0x190c4258db714c9 0x31f404b83cf0c2a) (w 0x1c2c13a82790f92 0x1d842b581ff101a 0x20bc192851b0d42 0x3c41988111c4a)) (q (w 0xfa616e82a9017e 0x25e407f809b0881 0xe742708059087e 0x2544068863085e) (w 0x254202884a812b 0xaa405f800f10c6 0x2561f4816705ba 0x1e407f8115067d)))) (q (q (q (w 0x2fe4108e43115e 0x1f420a1c1430591 0x2a54406805903fe 0xe7427081431aee) (w 0x15e41ef4059885e 0x2fc02c884b0baa 0xfa416e82a9012a 0x25604d8c5680b3)) (q (w 0xaa41f4823b00b1 0x25c466405985ba 0x203407f8e090f9e 0xc44192833703fe) (w 0x209c42e8859102e 0x3c15482dd00b2 0x7542b68608801f 0x10a42ac858e80b3))) (q (q (w 0x50e27a8e8c817f 0x8ee05f83150d66 0x1fdc731855d0e29 0x35bc31986468553) (w 0x38f434d42dd810e 0xd5c3298b8f0e2a 0xb74126826b04d2 0x1eac35086fb0e46)) (q (w 0x22fc41242dd92a6 0x1d0c343431589c2 0x1a8445588bb0dbe 0xb7616e88d0867f) (w 0x2bf21f4c6b11aa5 0x1cc44a380c70caa 0x1aac3598d6f0d46 0x21c04183530f22))))))) (q (q (q (w 0xc5c18d84370872 0xf2c2498a290f6e 0x10c41e544059aee 0x107e337841e8797) (w 0xd4c1a882790c3d 0x7240238250887f 0x2e3405f8dea8393 0x254c4a380890ed2)) (q (w 0x392a151c8b10546 0x391c458827504f2 0x13d604584928883 0x1d246a883ad1259) (w 0x1d5c2aa8b911736 0x32dc323821b062e 0x13a41ab8b171afe 0xeb608a8d6a8437))) (q (w 0x1032147c115051d 0xc743274505870a 0x2f043fc85150fc6 0x326c23087cb04da) (w 0xeb649e83ac8a37 0xaa641982a91051 0x398c296c71510e9 0x2a8c5450a67))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17531416866987303042629638),(7,136354945777850),(8,4422102624257213091369524367876211),(10,121504155983980),(11,4665508868243878890837843884310615),(14,1121523315909451977),(15,136903090692231),(16,1013428677844263113),(17,74962293196215708481609896),(19,14698537099),(22,8486434621845811880075),(23,963884132261617799),(24,63173310847859545213141137),(25,1859771),(26,68009715026031669142495374),(27,69521204589650608743833750),(31,4169369532458879893521),(37,11437499269896189689875),(38,5838921742),(40,981898531508928527),(41,15906488491),(43,1612415117415727142),(44,571990564692568890774989701235),(46,157242377297934),(48,1121499123834839191),(49,936862535705043083),(50,377),(52,72845898136035275971076235),(54,61964384938171274156474513),(55,1515697),(57,6899897523071393882256),(58,121509928083591),(59,175938503925815),(61,34760196392142990039506970),(62,9187514493733734596722),(73,1085463728604979335),(74,113811198722191),(78,68008497545424204245057670),(81,1121499123901980838),(82,65288783350142316842197135),(84,1121520014421336178),(85,385041),(86,175938504966326),(89,4868226491764799005373677431783558),(90,515043508537341656271311437958),(92,1292577078822617135),(93,123708950945945),(95,193520556695629),(96,34760417780098970413555718),(102,995415378846400626),(104,544757697290793403921059741836),(108,118761685672083),(109,12214984791),(110,1117019163707097185),(112,7896138809287613046923),(114,4243215061047036272719),(115,1941675),(119,4462657536921223530864991035064458),(121,68007981018575742270840969),(123,14362787983),(125,1035928528602734689),(126,296761785104262134830914751935056557793395),(128,15975704609030874193934),(132,571994192540046983378253504626),(135,11437373171306787553299),(140,25993897478173524536410118),(142,972895731106128019),(144,118207768879242),(149,12214525975),(150,117659959230615),(151,284757040223115861970487820298),(152,12214525978),(153,1080987068354265135),(154,8892172917275247042606),(155,8855274924974552252467),(156,9187577559523090161840),(158,9187564043223495475315),(159,856740949624751114368181665818),(160,53332421566523),(161,15054128484547444703257),(162,9150670554527729844392),(163,8523413676186657964167),(166,193520556793944),(167,7969808679346279465096),(180,85232590958001442349342730),(181,7464223873909382567510261274902572),(187,981870491076845706),(188,67707889498576275437781052),(189,123709286916303),(190,1450043),(192,1121528812326477993),(193,10588867998054632103962),(194,4685796232328693161147684136353847),(197,827008931539970492153197092878),(202,127005874307098),(203,19193348118),(204,19193348110),(205,19193315342),(206,104584702257691367991533587),(212,886430053425704782943010357286),(215,111234457600773039487164461),(216,75264524642104469267742834),(217,222104838832168),(223,31131758528153741401669642),(225,614090803558139171936910303347),(227,767611684168065468537604784168),(228,50184320121860138040179832348880232454),(231,62128917282875),(236,1040455773166428295),(237,1040432131384664087),(239,47834259308599),(240,75264524637605817912795250),(243,238047489024014),(245,9187564043226314039467),(246,127005874577434),(248,8855419053355559403579),(249,9187564043223428407471),(250,109962371203209),(252,833264898855452814),(253,9187514494833447551090),(254,8855486617803384610984),(255,7583760401),(256,9150666051479267647654),(257,128102769434758),(259,117276946601783268303298598),(260,1918668573440794230794),(262,102815948431406),(264,75264524642085775422398578),(266,10469728270),(267,4169401056007138213937),(269,36574212337889986029772847),(273,1342132616232787978),(275,8265123215508593377328),(277,4206321569051259297814),(279,36271944012010680889073712),(280,62870562857093628412641416),(281,62128917274703),(284,1121528813870252205),(285,106389051150253376623935513),(288,8707705472140105195665),(290,9187564043225575891120),(291,1080966175620202543),(293,6125540257300004097690147737665578),(294,96725207668329623993933838),(301,792729753094307879),(302,131953543487632),(303,792729752825872427),(304,1121528813869211697),(305,1040432129304018990),(312,1121499123834781831),(313,1085481319381712967),(315,175925551767569),(318,33851841631294956146851856),(320,8892366574258851537069),(325,1085494517749325969),(327,15532703508846179180599),(328,53332421500987),(329,1117019166458962054),(332,6368825186185023938097789209231366),(334,1121528813870227632),(337,436896997912829974),(339,8043708243432174264408),(340,9150593969141519900730),(342,968375087236817043),(343,100617462112370),(346,9187564043226246914162),(347,100617327632498),(348,819754100241612915),(349,1013424279260496014),(350,26039230512),(353,517963990765641781),(354,53331616178190),(356,136351656902713),(357,208928684867637),(358,66528171884636),(359,34760380886610822994444310),(361,86445796998757453740326959),(366,4464630041372812337199),(372,270248417060904986),(375,14906009644238591393841),(382,828762946816860199),(385,328067762779925690467258887799752465252374),(393,72846525428928117323718822),(394,614085967411958710014403354682),(399,7932937721842857205875),(400,819718358127042586),(402,66528037232687),(407,12322933991431280402446),(411,32439351566358),(412,32438814629902),(413,130880534912428524561448983),(414,1414163272303001611),(415,968327251567960081),(416,14020939676883748233242),(428,1044962120432017454),(429,229255422902332),(435,9187564043223831101620),(436,684626314036174864),(437,569519219266552935536223912070),(440,463901001343385614),(445,132503030603855),(451,8276050093369543095791263295307786),(452,136904298438801),(456,12027736552154121953286),(457,100063276392507),(458,113809185431598),(460,916150590515426508145647042576),(464,614090803558130176282729037882),(465,1008926173768196184),(469,56829162313820535711506753681273577530),(470,614085966046579845153570644023),(475,6775032938642011789044591419318299),(477,1855549574514221073),(478,9187564043225575850098),(479,56826829551951518652948248394123624463),(481,968387731620216967),(482,8597025012095827361942),(483,128103306305670),(484,16644522166),(485,544997683829006383),(486,1237006),(488,27506161805062804009533446),(489,30239791308823),(490,2878034390303264292870),(491,3320756248072293531654),(495,614085967227473220791655923766),(500,3579087224648625111046),(502,932347389729431687),(503,9150666051479267237934),(505,113813212414094),(509,75264487703576477149823091),(510,483384),(512,1918668573440794230799),(514,4464630041923776110639),(517,1040449725651321031),(518,43985767284783),(519,837760799686606894),(520,5050914267818050115006633964879987),(521,1504246261309030414),(522,1504245711217672206),(525,544750442739634438176733528204),(526,132503030603822),(527,940945655496914576336916906041),(530,116004987035722),(533,1837530776011939919),(535,127008090284239),(542,74961924220789191112073274),(543,51509877001508909023715161316379729966),(544,508950192562036758),(545,9664602161),(547,93469628833838),(549,132505044328590),(550,12987516754064487088144),(554,1121523315238363340),(555,8302030246898272804978),(556,132505379938449),(557,69823509831548701609443443),(558,69823804979453883109982376),(561,123709487816849),(562,1008923428546789520),(563,66497856869814173953056908),(564,1121528813870309583),(566,34759827421229969580310534),(569,100948589850123809736286222),(571,72544072410409949964689466),(573,8855419053355559501905),(574,63225878470702),(576,118211795902578),(578,120410819158130),(579,117112149532786),(580,120410953375858),(582,85771571027996),(583,981902380739747955),(584,1121523315909517519),(585,7583686670),(586,981901281160478835),(587,981902380672106611),(589,972895723186774042),(591,123709756219537),(593,132503232192657),(594,1842015682263474191),(595,1121520016703488160),(596,33853797224878442478633000),(597,6107086867),(598,1396163716932059174),(601,11437499287489785290790),(603,15053047625036465766440),(605,132503030833198),(606,12281405466),(612,1121523314097201198),(613,846820508149536170096974290966),(614,1085462629361762350),(615,1540278906820018198),(617,14020966784795390189627),(618,69521277921717156292714518),(625,3959873561),(626,471006293541859169428238257925715126272006),(629,1121528812863619241),(630,100609340956698),(632,846825948315481241548315213846),(634,7583948847),(637,1589897674336641084),(638,614074480144488870550937485364),(639,36271058496239748084465688),(640,127005874855995),(642,109406776320047),(643,67707889642668919230226454),(650,132506251927705),(653,4888617850671705671701123782107183),(655,136903761952921),(656,596756922666754781139208569008),(657,9187514494833447780466),(659,569518312498405754068289568883),(661,8486475169637500330190),(662,136347160117308),(663,1558296054712647754),(664,1441288232415461424),(665,1116994972639191132),(666,1121528812326428718),(667,75264487744115471537471603),(669,121510196109427),(671,1950154857059385366),(675,594267440659900176538755268723),(676,1008926175781453851),(680,1117014216106279027),(681,69823509827029160740732951),(683,15054128484547981606941),(688,1121528813467689120),(691,121510733349021),(692,491568),(693,491576),(695,123160135155868),(697,66498779238556251163148428),(699,9150593984536695668794),(701,436899197003194390),(702,8486484176278274039822),(703,9150666050926625734753),(705,1288077327485755417),(706,7600743172038122463310),(707,104580127140965141401460814),(708,616564264862611900152912478359),(709,968387731620257906),(710,193520556802136),(711,193520556802128),(712,1842020077893992458),(713,68457574539831355936373721603197976582),(714,1085497268072366281),(715,9187564036076602826866),(716,75264524642109967228846195),(718,522480784801194034),(722,93700274433748367059640342),(725,1859699),(728,932341891634405515),(732,891425031574052344718489354278),(733,574474001590606476478321647761),(734,463901001410535466),(736,534855082268526168386226962446),(739,8892371099300633370793),(745,13024225557238151340058),(748,7626485627525553365355790273511464),(749,62128917250121),(750,5301985302),(751,981886983012753498),(754,1918682085887265816582),(756,63229502382135),(760,9187564043223428407410),(761,36271980955053816499568689),(762,157242377297946),(764,103372345069028722682322966),(765,9150666051479267508390),(771,9187496482082192269426),(773,106394622638951579467350103),(778,1040455223410811022),(779,1040432125343916078),(780,511825889608644089368301604118825305440310),(785,96716242483151407352586246),(786,132506721951920),(790,7932924208295196278922),(791,1121515066619011186),(796,131947905556559),(797,9187523502031762809013),(798,16443531378),(799,9187564044325758935197),(800,1085491219147202705),(802,1121514517198987417),(803,483376),(804,15235178610),(805,981897978128588822),(806,127005875363866),(813,508963937866702895),(816,136905641074802),(817,136905640812658),(819,136355885252723),(820,134704402956403),(821,19194372110),(824,100949475338879192359165966),(830,9187564043225978699891),(837,9187577554574280925337),(838,1794162),(839,1532018),(841,14631256179),(846,1040455773166362759),(848,432),(849,213856219643910),(850,8486466158039661658246),(852,218254266155014),(853,213308745809960),(855,222652312666118),(856,224851335921670),(858,3449143),(859,508963937866678320),(860,3514655),(861,3547451),(862,12323505958480165519374),(864,119859250954267),(867,1121523865665069209),(871,8892344073301466497048),(872,3350811),(873,1121528812863561843),(874,3383583),(876,981904030141407347),(877,995415378779332723),(878,1121530462063755417),(879,3547423),(881,4132561606655254822952),(882,842269349062525062),(883,9187564032779745624237),(885,436899747295887408),(886,3186983),(887,3186987),(889,1819486138248028170),(890,3350827),(891,75264118786712700137881800),(893,3547439),(894,113809252556943),(895,3186995),(896,569508639874179046496250413171),(899,75264155675692297979297873),(901,3547447),(902,1121528813870080169),(903,9187564032779745616045),(904,32989308665882),(906,66528171753532),(907,9187559539076595622088),(911,837748700830187535),(913,3547457),(916,3318087),(917,3318099),(919,157236001693722),(920,224306009833544),(921,68010231737543660301041803),(922,64685206127272410331078795),(924,927844335696650318),(927,3383631),(928,100609340956701),(929,3514703),(931,32989308600349),(933,420),(934,48384350666807),(935,65894464010804413272228039),(936,3383639),(937,1842129483595890698),(939,3514711),(941,1121528812594897041),(943,19194372239),(944,8120623152),(945,3514715),(947,1824024375511933004),(949,9187564043217656315964),(951,3514721),(955,3449191),(956,3481959),(960,15975704552955713871886),(962,9150670554527931392200),(964,1080987069696835665),(965,103915594293390),(966,9150670554527931400392),(967,981898531509198990),(969,3449203),(970,1040432681274704047),(971,33853797224876791600390188),(972,544999334170427496),(974,9187564043225642967215),(976,8486326530506415587462),(978,8523238035801190350995),(979,175925820325917),(980,157236270325771),(982,824254950284402785),(983,1085497266796888209),(984,1117015867520909405),(985,1117005965138223182),(986,4169401058206027399182),(987,416),(989,424),(990,4243215057748501389391),(991,846820507706404471567714803734),(994,72845455409661261185933454),(1004,1121523865665241272),(1010,75264524642109966758838415),(1015,75264524642109967967109296),(1016,8892371076209278574706),(1021,175929981108279),(1027,102264782323736),(1029,9187564043226314096814),(1034,616566985868164852638689968280),(1042,9150593984536695742522),(1048,8892267494516890919078),(1050,10552501493742019657754),(1056,4462672394016633341968360865579150),(1058,66528171851864),(1059,684626311486234648),(1060,72846267147486191104483442),(1069,1040432131049119883),(1074,30789547016206),(1078,8043748803868984664179),(1081,28789915662),(1083,14020966784804048273467),(1085,100955858448327420332859409),(1089,1080967826297389200),(1091,1585329197751664657),(1092,9150621011629736509529),(1093,945838393240854617),(1094,393245),(1095,32988570238990),(1096,7785363769252576936051),(1100,1121523864994152632),(1101,3449209),(1102,6369444173129812637842476311650351),(1104,47834259308566),(1106,193520556769360),(1107,13872496542763753201752),(1108,1085491219147604110),(1109,428),(1111,6107389974),(1112,180238),(1113,66527433523256),(1114,12322934004626561294353),(1115,6510305360),(1116,6510313552),(1117,6510280784),(1118,64987621918987124745617555),(1119,986407080079843475),(1120,4243165518150721036314),(1121,66528238829624),(1123,544999334170386520),(1124,9150666051479267770566),(1125,9187564044322335940742),(1127,977397681265098894),(1128,5301985306),(1129,981897980947062810),(1130,116562259992721),(1131,828762947018973298),(1132,11142297321521979711530),(1133,175929444204591),(1134,30790016974870),(1135,126458401448087),(1136,594279228978066643760893263987),(1137,1121520016569049241),(1139,828762940777127962),(1140,30789546983438),(1141,157236270161934),(1142,8486488679886492393677),(1144,66528171720760),(1146,1013423728900579470),(1147,1396182408629731366),(1148,1288079527045947421),(1149,175925820325936),(1150,132506722082992),(1151,1288082823433101326),(1152,981902925864427635),(1153,100616656593031),(1154,4132561606655254863912),(1155,175929444130845),(1156,1044962122311065775),(1157,1121523864993988761),(1158,6863013053119621095596),(1159,1085485721588998279),(1160,8486488680436113793171),(1163,3481935),(1165,100957481194278136622710854),(1166,10200997911),(1167,954879131560116373),(1168,707150362641645626),(1169,3416379),(1170,102814874558598),(1171,75264487744117670493724786),(1173,3481903),(1175,16106528815),(1178,463901001410535438),(1179,1040432131183337622),(1180,9150593984536427307062),(1181,3416445),(1182,1117015865104793657),(1183,1121496924475826326),(1185,3416411),(1186,4543799540227452726747481758023706),(1187,213014),(1188,108203104070562660382826534),(1191,1013423729370775712),(1192,1657386792527863825),(1193,413),(1195,1040432130981970062),(1197,1278013),(1199,13208413754460270542886),(1200,1504253408134668358),(1202,3959832618),(1203,1008926173768187931),(1204,842269899086766219),(1205,932347939015483531),(1206,569518312461471699435135221875),(1207,972895731307700371),(1209,1035930179346415643),(1210,842274297670213779),(1211,8892344074404670046384),(1213,3481969),(1214,123159933321309),(1216,1080983769819775066),(1219,981898531508961418),(1220,968388282986643591),(1221,1396207699544703031),(1222,3691380761),(1225,7785513052),(1226,1288149350664855566),(1227,132506252378321),(1228,1918659564040838266886),(1231,16643465271),(1232,136355549855849),(1233,1666398390298755122),(1234,837765749099577482),(1235,136349642858551),(1236,132505379938511),(1237,13208332681418425950255),(1238,175938504933424),(1242,172629432950834),(1243,7583785007),(1244,1085491220020134095),(1245,8523382168583600005267),(1246,131951059410991),(1247,1085468127255666827),(1249,61057211016662830317445259),(1251,6863013053118949515321),(1252,118211594215559),(1254,1121523865061326963),(1257,8043753311868605218931),(1258,9150670557827942711496),(1259,123709622509772),(1260,9187564043225643262066),(1261,136904298930380),(1263,121510196502728),(1264,9187564043226247241842),(1265,123709890977992),(1266,9187564043225978830963),(1268,66497856761726133561598091),(1269,53332421484570),(1270,1013429776415981724),(1271,119310837670039),(1272,136905573990569),(1273,8523377665534265466995),(1274,6863017558367844589683),(1275,100617461899411),(1276,136903225057395),(1278,30789479874577),(1279,5301780497),(1280,53332421525578),(1281,1121520016703504534),(1283,21475295261),(1284,8855450584058294812829),(1286,1121528813870252208),(1287,132506722214096),(1289,86446682568592477694132326),(1290,1040449725517127830),(1292,106394622792125097779667036),(1294,6107389999),(1295,981902930294153331),(1296,1085494518957400233),(1297,1585333595798102089),(1298,981899081869263046),(1299,927827290380279867),(1300,7583793199),(1301,517946946456313882),(1302,6510305368),(1303,132506722107596),(1305,1121515066753458290),(1306,4169401060405386051633),(1307,9150666037732418633775),(1308,9187519000082476769395),(1309,30239925518358),(1310,136904768421977),(1311,8486475169637500305608),(1312,8486466158589753508040),(1313,75264635363109005894017224),(1314,1121520017039089872),(1315,8486331036855090659496),(1316,9187460451637516640371),(1317,130307229155533),(1318,86446239810705910840016943),(1320,8560329705974331457736),(1321,1040455772629491847),(1322,1121530463808970968),(1325,1013427028039540881),(1326,6863013045421294633075),(1327,1085497266327126161),(1328,75264118786712700272099528),(1329,1121530461929537689),(1330,1396163716999209010),(1331,4462635249165255837419295248351370),(1332,73752592536779443454320793),(1333,1693481561117065304),(1334,72544072590571531473723507),(1335,1121528814205984976),(1336,157235464585233),(1338,75264487744112722489966707),(1339,27448025128),(1341,7626978365444253366764316943646745),(1342,846820508149126327687409426454),(1343,1288149352678916118),(1345,927843788289073174),(1346,1013430326641533073),(1347,75263565195218960382132368),(1349,1121528813870358736),(1352,1121523865396904051),(1353,62128917250127),(1354,544997683829080120),(1356,968374537145409671),(1357,596756620472197869228625821872),(1358,75264487744095128156168307),(1359,648584874647511056),(1360,792729753094414482),(1361,4132561611054912176172),(1362,114852233012468613651243080),(1364,6107144206),(1365,4169455099202062680104),(1366,96768432914478),(1367,30830486416546749686562822),(1368,75264524642109967228846280),(1369,8302016736099458162803),(1370,1103500118286458995),(1372,190221619183645),(1373,130304208887976),(1374,931039717331005828323848421448),(1375,75264487744095128089059443),(1377,1085494518957662409),(1380,972895730301067417),(1381,75264524637605818181296335),(1382,127558852821063),(1383,109413756493959),(1385,616566683599636299254683041907),(1386,74962256293718162583183475),(1387,6863017558368448749683),(1389,8486322025807343861928),(1391,616566985831266862540575596744),(1392,127008761258150),(1393,9187564043225643245683),(1395,458800),(1396,1085491220020101280),(1397,569514684466392652439331405958),(1398,569518312498392242719450267763),(1399,8597218666330316988586),(1400,1085491220020125856),(1401,1103481976277581939),(1402,134704335847539),(1403,132506654998729),(1405,1121523862913581171),(1407,981904029939548275),(1408,1103501769634365555),(1409,21476352048),(1411,1540294300318351379),(1412,1121528814004502732),(1413,136903762043084),(1414,1121523315976560841),(1415,1040450275608289415),(1416,8560329705974532849870),(1418,950359589014364275),(1419,66526963753040),(1420,21475319864),(1421,21475319856),(1422,1711431087567896661),(1423,113647919167146770964578360),(1424,75264192533156598530596979),(1425,842273746773524627),(1426,1612416766616059942),(1427,108208048433055081739894822),(1429,157235464552465),(1430,119305132638264),(1431,136351656902704),(1433,132506655072457),(1435,1121530462130856089),(1436,1121528812595175628),(1437,1044962122311327951),(1438,8486479672687237652682),(1439,1121515068766748853),(1440,224857711607857),(1442,9150593986729276547159),(1443,114363102224523),(1444,1693419988063158360),(1446,157236001693710),(1447,1585333595798208599),(1448,569518312498405754068088193139),(1449,121510599155912),(1450,940870701837821535947617566792),(1453,132506722107595),(1456,1117015867454570701),(1458,1040455772629557383),(1463,1121523315305160857),(1465,1121530463137489065),(1466,1067467474789310662),(1467,9187523502580377649304),(1469,968382784086392978),(1471,136904768684080),(1472,1121528813870399686),(1476,50031738945550),(1478,224854087524358),(1479,21475827765),(1480,213308745850927),(1481,222657211752454),(1482,123709890822301),(1483,1013428677374443677),(1484,175925820301337),(1485,222104838873135),(1486,1040432681274703918),(1489,932356186829086859),(1491,8486322025257252274310),(1492,1040455770481967273),(1496,1441278886633414716),(1497,1040428282691272873),(1499,1040448076048335047),(1500,8265118744350733107257),(1507,932345739991900206),(1508,1121523865061097589),(1510,972895730300936330),(1513,126454307012669),(1515,1504246261309030447),(1516,1585320401255915597),(1520,69823804979453883109982342),(1524,1040455773166624934),(1525,8855486620552029077654),(1526,1585329197751697487),(1527,72543814313632103021019278),(1528,63779392602162),(1529,157234122432526),(1530,11437499272096421175334),(1531,977399330801049742),(1532,936862535705018507),(1536,127008760782983),(1537,1693419988063158328),(1539,1121528813870399654),(1542,121510666264714),(1543,1049465171377447046),(1544,71333560143779537324466315),(1545,9187491977385066758328),(1546,1035947225669755014),(1547,113259361722383),(1549,12322888959833724805134),(1550,1657386792259280913),(1551,117657945956491),(1552,8486470650642897944723),(1553,1540279456911474743),(1554,927843788289327131),(1555,1080966175620202523),(1557,56826413423925238221193362),(1559,132506721845420),(1561,8523413693231168536710),(1566,103371201177185291808202822),(1571,1085495068646342832),(1572,9187577554024525258919),(1574,1950106471165780006),(1578,56826413423925238221193367),(1580,932341341542989970),(1582,127558852501670),(1583,96768768532615),(1584,9187577558973266985127),(1586,34760011924705551143452694),(1588,132506655137993),(1589,1121528814205984944),(1590,6510313560),(1591,1085491220020134100),(1595,131957033476281),(1596,1121523315976298665),(1600,576949579437753854169768378502),(1602,9150670554526656102568),(1604,1117015867252736089),(1607,6899911046515867697290),(1608,8597218685024632193230),(1609,123159664853081),(1613,1085491219280551951),(1616,23575750664013640577925126),(1617,981898531710288010),(1618,136905372336297),(1619,1040455772025577647),(1620,8855364996965891448886),(1623,8043712753078981705863),(1624,9187564043226247192749),(1625,1008925627905581208),(1627,3506273),(1632,517964540790104090),(1633,9150670554525783654568),(1634,13208337187767973437478),(1636,8523413690482456576143),(1637,74962293182698311858643142),(1638,74962293209700666021634215),(1640,569518312424582741825109966982),(1641,12765664862997775466522),(1643,136904768463029),(1644,981868287690989591),(1645,1121523862846480534),(1646,8486466127797655748697),(1650,132506722107533),(1651,7600851288121161212048),(1652,6936818040514165268627),(1653,136901614207129),(1654,1121528813467541680),(1655,968375087236792473),(1656,842273747646120104),(1658,968376736504135827),(1661,96768433111086),(1663,963856092365594704),(1664,1085463728873414798),(1669,1013430876934668495),(1673,6936818046012461760659),(1675,1040432681274720431),(1676,157233317101585),(1677,136901614297260),(1679,103367400792108542871592982),(1680,8486430115490425069607),(1682,119857236893723),(1684,117659959230487),(1685,118761685925911),(1686,1515568),(1687,963872585039691799),(1688,1085495067438088337),(1689,1396163716999208998),(1690,6125438744705404038538038238920710),(1691,175929444237359),(1694,1008919572671488015),(1701,8744693534779314937998),(1703,8560329705974331482318),(1704,222657614946376),(1705,224306882388040),(1706,981884784526180375),(1707,74962293209700666021634190),(1709,13872496542762075299913),(1710,343),(1711,74962256293718159898493070),(1719,213858971246598),(1721,1121530463808970936),(1722,1121530462734844057),(1723,7583760431),(1724,1085497267669303441),(1725,72844680538322124993282214),(1726,132503232192687),(1727,6510051384),(1730,1085497266461343889),(1731,1396207697397170198),(1732,1116994972370288697),(1733,981897980947316763),(1735,213858702778378),(1740,1121528813467697312),(1743,1121528813869506649),(1746,8523382166934332252302),(1747,1085491219214500000),(1748,2176950012070290743302),(1750,222654258888719),(1753,1612416770911297606),(1754,1585329197751697425),(1756,1288079526509109295),(1758,1121520015696437393),(1759,1116992773615460380),(1762,103916399558813),(1763,9187518998981891260583),(1764,932341891634348167),(1765,96768164479022),(1766,3288653839),(1769,1288149352678916110),(1770,17833759015862354661564422),(1771,27203745788116975902408719),(1772,1121528813870096557),(1774,604180330333784201347477020825),(1775,72846340857894143169798311),(1776,113259563843727),(1779,1121528812259319953),(1780,842269349196734606),(1781,1837521980254511180),(1782,981886983817895994),(1784,1121530462130839705),(1788,53332488609809),(1789,1080983767806246939),(1792,6510215197),(1793,7583793169),(1794,463919145969901590),(1795,1121528813870317752),(1796,981902378725490711),(1797,7583784977),(1798,1080983769819512859),(1799,436900295977967656),(1803,9187564034427402395801),(1807,1117005969499996217),(1808,14630527069),(1809,98967926169768),(1810,1116994974383554617),(1811,927843781712404495),(1812,1117024661197946937),(1814,86445796998759657125896270),(1816,927827291655610446),(1818,465519862336850895076083253388),(1819,3221610510),(1823,123155772080189),(1825,6107389966),(1827,43434669170736),(1834,1040455771018895529),(1836,7896044216647773003834),(1838,1080977167783157775),(1840,64987511238522682488291475),(1841,12483526717),(1842,981897974974750798),(1844,842273747645841542),(1845,74962256293718160435437736),(1847,14631010331),(1849,968376736571383955),(1850,1523773),(1851,981868287690743863),(1855,554660008236408864685138469000),(1856,1360149213027319846),(1857,13577731441902855397424),(1858,1504280895925338182),(1859,8855274878243026100282),(1861,1085468127255675049),(1862,1837662168523931727),(1863,1747605584104620092),(1864,1085463728873414795),(1865,777444480735463047443700367400),(1866,1950190589710819342),(1871,91812912316438),(1876,157244525314074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a441784311171 0x2d3c414455b9046 0x2d3c430455f9066 0x212c4a9876910ea) (w 0xa8a2b6c5ab1586 0x329c4064571822a 0x28642878ac88aeb 0xe6c653880d0266)) (q (w 0x2d3c30588788267 0x4cc42588610737 0xf242d589530ed2 0x3c2a885670ada) (w 0xb7471841338a8a 0x1e54406887510c2 0x15a42b582670612 0x18341548e630a5a))) (q (q (w 0x2c3c4f4800a8553 0x138418a87c9069e 0x20a46368df90e2a 0x143e41981ed02b2) (w 0x11ac01e81691345 0xc544458b0f0016 0x1b443be8abd09c2 0x48c2878d531aa2)) (q (w 0x20a40bf85290b5a 0x254c3cd81ed0ca6 0x5a6419874b0f26 0x5a44128a6b14a1) (w 0x1e6c5c78a2309fa 0x194c4a987230ede 0x20cc41486a1196e 0x16ac30685ad1046)))) (q (q (q (w 0xc5626b889082d3 0x135e4ab805b1349 0x27c1f0828714bd 0x150c18984d700aa) (w 0x329c3d68159062a 0x1562d581d90c9a 0x135a16ec2dd1079 0x20e42a183cf1d0a)) (q (w 0x1540ac8385062a 0x20343268ca703aa 0x16ac306887505ba 0x22ac3a1800f0266) (w 0xc4e6f58e8c80ab 0x2fc0b181930ea6 0x210c43381ed0546 0x22ac35c89530ed2))) (q (q (w 0x329c56783a487c3 0xb74601880d0612 0x212c52885cd07c2 0x18344a9879b00aa) (w 0x4cc15481690b56 0x353c57b4055801e 0x16ac02a8ac30bc6 0x4ce219833e80ab)) (q (w 0x20ba02ac0550791 0x5a641188290796 0xaa6045892f0671 0xaa61548405107d) (w 0xaa44318d3d0925 0x70c406887502d2 0x383a0b4c0550b56 0x288c3b087fb04f2))))) (q (q (q (q (w 0x20a441788110ab6 0x254c3b487191046 0x35bc46881c68553 0x4440f286ab0dda) (w 0xcdc5fa835306a2 0x38a409b87610ff6 0x254c38c883f103e 0x2c6209bc74b0d6a)) (q (w 0x2fb454984a1083e 0x1e1c3b487191446 0x16b409b89530f56 0xddc14f843e838f) (w 0x387c4098a371afe 0x1ad44a98719038e 0x71e2d681370e96 0x1d8414f843f0ff5))) (q (q (w 0x71c40c893d064a 0x1ad443a82a9026e 0x5a44a9874b0e32 0x2a8a02ac5ad00aa) (w 0x13cc74641378452 0x5a605f8a230e62 0x19cc18d83b50951 0xfac32988f10aaa)) (q (w 0x20a421e8c6d1176 0x254c3cd860d0b5a 0x9c4dd800a838f 0xed409b41e596ca) (w 0x191c2aa86730d36 0x1eac3cd83570ca6 0x2c5c5a783eb12a6 0x254c3b4860d09d2)))) (q (q (q (w 0x7944258875038e 0x218400785ab00aa 0x89432b8796826f 0x1d843fd88c31166) (w 0x10f44088e251176 0x6120e3c5ad1052 0x18620c2c81d0622 0x13a414786531ab6)) (q (w 0x18342d68b17169e 0x254c3cd87690e96 0x8962d581851096 0x212c11283ad1031) (w 0x1c8c09b81c7030a 0x16ac30688750d42 0x10e4707413780aa 0x212c41485770abe))) (q (q (w 0x21d418d89530ed2 0x2b544388d771452 0x4dc0e1880d00aa 0x21c440689b70b56) (w 0x6162d581370386 0x369424c82171635 0x71e58b89530e32 0x1e404b84931019)) (q (w 0xeec18b87c7038e 0x13a4147881f07be 0x29920e3c9530e96 0x71c40c893d053e) (w 0x1ad40c283a110ea 0x4dc56a884b0e96 0x15602a85ab001e 0x4de0ea89f50015)))))) (q (q (q (q (q (w 0x56c1aa82e90f4d 0x1a320c2c9530e32 0x66a02ac00f00aa 0x12944a341c78222) (w 0x42c35842259162 0x1772112c2250222 0xbbc40686af0206 0x2c6413383090f2a)) (q (w 0x14543f98b990c8e 0x56c0b1815f1012 0x1c64419884303da 0x158c299428f92a6) (w 0xaa600780550a8a 0x166c26d847f132d 0x203216ec50b0246 0x66c64d800b10b6))) (q (q (w 0x31bc23f84db01fe 0x29ea177c59b117e 0x99c57882ef09c2 0xb743f6831d15ce) (w 0x1e6c38c85ab03b2 0x76645586b912a6 0x1f24040847313fd 0xb7645587431046)) (q (w 0x1e464d8d571019 0x104c28d880c85df 0x22c407f84c700b2 0x187431082dd05de) (w 0x13842cd842708c2 0x1e6c5a488ab0e86 0x212c52885cd12a6 0xa3c63482a903b2)))) (q (q (q (w 0x76600780550b56 0xa3e4178e270925 0x66c5418463182d 0x3972154c8ab0d72) (w 0x24bc12642dd936e 0x203414782dd0332 0x1ae437d81d90386 0x254c45586a10e32)) (q (w 0x766007868d0b56 0x52c19881db0605 0x9c0ea81370612 0x16ac0f28a2116ca) (w 0x31a44f185a11372 0x76402a844f001e 0x28bc2e68b4883b7 0x22a2126c79b09c2))) (q (q (w 0xe041ec8525013a 0x93443a409d804e 0x16840ed809d12a6 0x7944f189b9089e) (w 0x7642d58b6518d2 0x11da04ec00f00aa 0x114454241db936e 0x1545148e6303b6)) (q (w 0x70c406800f10e2 0x1a3404e81d90b56 0x3692007c3c9001e 0xd543a34055812e) (w 0x70e12f880c813b 0x6620ecc25b1019 0x33bc42541db810a 0x2742008bf2849b))))) (q (q (q (q (w 0x241212dc8ab0d72 0x7a418b869b07e2 0x191c2b587150f56 0xd5c329860d12a6) (w 0x268a12fc875105a 0xe14235895f05fa 0x212c0918ac909b6 0x17fc30081b30ece)) (q (w 0xc247128d890636 0x1e4c33a8799171e 0x138438c879b0eee 0x231c4a9874b0b9e) (w 0xb76329882b105e 0x19cc14b87670499 0x26dc30781b31d26 0xbbe114835710d6))) (q (q (w 0x128414b85d90499 0x1b8c4db88a71d26 0x1aec3cd881d05de 0xc4418481e90d42) (w 0x1c541f8856b062e 0x254c3d5869b0452 0x191c43a865306ae 0xd5c2b5831d0fda)) (q (w 0x3c12f887505ba 0x70e13381c28453 0x2a92126c2651019 0x97e2c7858d0766) (w 0xc12132c9a90845 0xfb440642dd8f5a 0xbf6114868c85df 0x3ec0b4800d0d61)))) (q (q (q (w 0x3ec10d8bc68607 0xd210dc64704ce 0x383446b85df0dfa 0x86c2a485150342) (w 0xc6e3c288a88437 0x55470680f30bbd 0x142c28a81a102a2 0x179440640f38d82)) (q (w 0x152407d82dd001a 0xc743f3812301e6 0x191c2b58309062e 0x59c0b1815f10ba) (w 0x20b41ab84ed06ae 0x112c18d40f3801e 0x9d47064151889e 0x44c2a48da90a2a))) (q (q (w 0x7a43b4822b0606 0x57c0b186c10c8e 0xc743f38b8f10aa 0x59c4a987191632) (w 0x55410d8d8a82ab 0x59c42e831d0fce 0x1c6458c83090d82 0x20b41ab84ed12a6)) (q (w 0x8a400780f31096 0x28b4270849a801f 0x3c1e440f38a96 0x1a8c5cd82bc801f) (w 0x1c645c780831b5a 0xbf4007415592a6 0xf9c02483d6801f 0x375a024cc1b082a))))))) (q (q (q (q (q (q (w 0x86e46e88b10192 0x662114c2871b09 0x44c27241838306 0x1ef41c6819d1a3e) (w 0x1d8c3ab87430d72 0x347c42e422b9156 0x1bac43042bd90de 0x6c216ec97d1cc6)) (q (w 0x398c1ad41b189d6 0xddc0c8871b12fa 0x335c341830905b6 0x34416e41918cc6) (w 0x2a2c0d6819106ce 0x17f4506826719ca 0x1784517838114de 0x1a0a068c1b109c2))) (q (q (w 0x2ac20c8c6630656 0x6ec1968d730c7a 0x6c406885110322 0x3c2f0823915ee) (w 0x293443d844c81a3 0x1c8436a873f0ede 0x1e741bb880d0e32 0x381c18483bd04ce)) (q (w 0x64431e8d4e8323 0x34421385e114aa 0x20b20c8c00f0d26 0xa7439182671636) (w 0x2ccc45283830ee6 0x1194430819109c2 0x3c34980d1084e 0x198c696868281a3)))) (q (q (q (w 0x283414582670376 0x3c34985e10472 0x1dac430419181a2 0x234a145c97d1cc6) (w 0x2034145818f02b2 0x30bc31285bb047e 0x1a0c037821118d6 0x276428184b50972)) (q (w 0x64422c845f0cc2 0x3c2f0869301a2 0x383403d883e80df 0x9e41bb40d188f6) (w 0x208c14f89b48323 0x34435084310d76 0x28aa068cca908f6 0x3834417881f06ae))) (q (q (w 0xb7645b88268517 0x375217ec1670641 0x15ac13c82750222 0x205c5158e470882) (w 0xbf616e835705fa 0xb7417e8393106d 0x208a068c0d10516 0xebc48d428b9d0e)) (q (w 0xa2c14881f085fb 0xc340c841f188f6 0x71e04481c68323 0x1bc42b81f1116d) (w 0x109451f406f90c2 0x347c458884b0812 0x13844558757116e 0x341e841f1945a))))) (q (q (q (q (w 0x170457683a70932 0x302148ca3f09ba 0x64c148884b0226 0x1b4c0b081f101fe) (w 0x1d8c21684e1027e 0x22ac45b8a2d0d72 0x30641588230a96 0x230209fc3230559)) (q (w 0x3040b383570a96 0x128c31441f1801e 0x2d543e48a330bfa 0x109c214842d09c2) (w 0x22dc5168df90f56 0x19b4411854b12a6 0x60438781ba8523 0xd0411d41818b2e))) (q (q (w 0x248c49d87690632 0x1b5c36a86450fda 0x20340458db91712 0x212c2a581670302) (w 0x3fc2e94181907a 0x109c2bd858f055b 0x152c42585230302 0xa440b383570282)) (q (w 0x215c007806f03e2 0x7c614588b68303 0x10c45f682ad0af5 0xab60b380f28523) (w 0xd5c2a5829110e1 0x7c641e81f102ce 0x7c20a0c1411095 0x20a20c0c8570302)))) (q (q (q (w 0x6060c08549097a 0x209a0f8c0e70c51 0xa2c16e40c18182 0xa4670484d48517) (w 0x212a060c0c1001d 0x1ae40b385f501e6 0x34442b80c11156 0x20b2060c18100de)) (q (w 0x3464168141055a 0x385c6d4821d0375 0xc3418585110c5e 0x2c643f3830905d2) (w 0x254c38c835709c6 0x20dc45586b9038e 0x874148884a843b 0x3444138837102e))) (q (q (w 0x344156828a81a3 0x215c068828b0282 0x604037800f0182 0x363c19d8b1880df) (w 0x22bc7218719010a 0x152440c89530d42 0x1bc414883910a6 0x14344f2406f8302)) (q (w 0x2bd426d40c18cfa 0x34614e81391616 0x4f209cc5ab0b31 0x2c6c58c82670612) (w 0x3c0a0c9530e32 0x13ea10ec82d0303 0x15142b38bed1cc6 0x136c36f866a8517)))))) (q (q (q (q (q (w 0x1ed420984e10e8a 0x135c42042918862 0xa2c148807912ae 0x329c1c2831510e2) (w 0x3c2f385ab03aa 0xa4610e88708517 0x203414884310cb5 0x20b403785cd0516)) (q (w 0x2b345eb428b843a 0x10c413781e70e8a 0x2424406808b10e2 0xa2e10e828b0b56) (w 0xa460898b8d0625 0x254c3b482a3017e 0x20b4145884b03da 0x7b4280883e83db))) (q (q (w 0x1bc346882d043a 0x20044b9818283db 0xa1c07387ae8307 0x8763e9800b1d22) (w 0x31b427086d3147d 0x28fa145c5450a72 0x247a156c47f0a06 0x150c0c6818905be)) (q (w 0x5c61ee817100ce 0x60e0c1855d1001 0xe0c05081ad02e1 0x28600582ad043a) (w 0x60a0b8c50d0da5 0xab4050821d0102 0x6c1f440a1801e 0x6ec66d85cd0b6e)))) (q (q (q (w 0x31b4213842d00d2 0x72c1ee84e11176 0x297400584dd037a 0x66407f816302be) (w 0x22ac35c831f1162 0x39fa00dc74b0eee 0xec3ea8459050e 0x6c03c800b137e)) (q (w 0xa2c1d380a10266 0x2444416831f0c8a 0x7b40b882ad0706 0x46200dc00f00de) (w 0x9a4380800d0c46 0x58c0af80ff04d6 0x23442ee83390e32 0x6c406808b12a6))) (q (q (w 0x20b417384c31222 0x66200dc06f03da 0x1da416288b10522 0xee45586b912a6) (w 0xd5c151819309d9 0x2866f580e480d3 0x6c42580690075 0xc9c56b401b905a)) (q (w 0x21c4218818a8077 0x22ac3a188b101fe 0x3a3c6b784ec81cb 0x254c3d5871906ae) (w 0x191c5a08d528233 0x10443f68b9909f2 0x1c644388a9309c2 0x394044811912a6))))) (q (q (q (q (w 0x7b400d882d1222 0x22c2072c00f00de 0x1a445587430ce2 0x2e34050406990d6) (w 0xb1445881990226 0x28208cc8ab0d72 0x22404286b1017e 0x1da41c68b070232)) (q (w 0x1a4455875712a6 0x6c41680e51096 0x1bc346883d03da 0x86c4a3401b90c2) (w 0x109c18480ff1c02 0x283409e824501a2 0x208c09987c906f6 0x3c29481391022))) (q (q (w 0x10a42ab40698302 0x2141df86b108da 0x71c2738b071142 0xe3408a8b4d0e5e) (w 0x20ac4118811002e 0x1d5c35c89530ed2 0x11f440e40859156 0x155474740e58486)) (q (w 0x363c434838706ae 0x17740b1881d044a 0x14a4072880d11a2 0x1d0c4a987ab0e32) (w 0xe0c1f2882d1156 0x1b72072c171055a 0x39441e41198ca2 0x2e340ed86b081cb)))) (q (q (q (w 0xa8c6f58b070226 0x206c00b838d017e 0x1ae44a987690ae2 0x70a00bc8ab0eae) (w 0x259403c81bd1a42 0xa7c5a684b30c8e 0x212c04280171026 0x1d2c35c86b501ca)) (q (w 0x1bc00780691156 0x6c40e40178036 0x87c0af899880d3 0x28ac19e830d0616) (w 0x391c1ab8b1912ca 0x1a8435d89530e32 0xa7c45586b9038e 0x20fa042c069105a))) (q (q (w 0x1a404288230bd2 0x1a340374017802e 0x22940a6847a80d3 0x137423f840a80df) (w 0xfe40c7408589b6 0x4e63308a6281cb 0x28920afc5851085 0x6062298d8516ea)) (q (w 0x2320c1c0f310a9 0x1afc6a98bed1b6a 0x176a046c6a90d62 0x25c3e2418989ee) (w 0x1abc379409788a6 0xdc449a8047043e 0x62e08581110326 0x20ac4138d1f1045)))))))) (q (q (q (q (q (q (q (w 0x1ec4274806e8387 0x122c08e406f8736 0x13842178888823b 0x17ac50741db9912) (w 0x113c5658adf0b36 0x72e0e5880c83db 0x20320e9c1d31019 0x75c406409b8136)) (q (w 0x86e142880c83af 0x203210ec2430519 0x75440642138426 0x89612c880c83ab) (w 0x203212bc2571019 0x95440640998132 0x23e047880c84ab 0x20320e6c1cd1019))) (q (q (w 0x9fc40642598506 0x94e129880c84ff 0x2032107c20f1019 0x90c0ee428392d6) (w 0xa1639a880c83bb 0x2032143c78b1019 0x90c3d0428b974e 0xa461218be0851b)) (q (w 0x2032151cbb31019 0x2a6440643039542 0xc56666880c8627 0x203218cc2431195) (w 0x317c406431b9a02 0xcae1218ce88643 0x203219bc9571019 0x2424406433b9902)))) (q (q (q (w 0xd061218a46867f 0x20321a8cde91019 0x90c61043539cd6 0xd9e5d1880c86b7) (w 0x20321b8ce8b1019 0x90c405437b937e 0xe4e418880c870f 0x20321cdcc791019)) (q (w 0x18b440643a18d3a 0xeb6577880c874f 0x20321dacaeb1019 0x24dc40643bb991e) (w 0x51e0a3880c8793 0x20321e5cadb1019 0x243440640e181c2 0xf5e68b880c87a3))) (q (q (w 0x20321eecd7b1019 0x316440643df92d2 0xf9e6be880c87c3 0x11721f4cba91019) (w 0x171c40643eb8486 0xde121803687db 0x8c2016c02d1019 0x372440642318486)) (q (w 0x10063d2880c87e3 0x2032202c9c31019 0x1eb440644098fe2 0x1046372880c8817) (w 0x2032209c5531019 0x1e7440644159abe 0x1096529880c883f 0x2032140c2811019))))) (q (q (q (q (w 0x7ac40644298b62 0x906120880c83d7 0x203221ec53f1019 0x7cc406443f8a8e) (w 0x7e60fc880c83e7 0x2ca049c0931019 0x25c40640b38486 0x16602c880c812f)) (q (w 0x203204ac0951019 0x339c406403b8076 0x4de09b880c8487 0x2032084c1091019) (w 0x154406431f863e 0x8a6114880c80ab 0xbcc08781171a69 0x2f2219ac3350382))) (q (q (w 0x11ac2db8bf10b9a 0x3fc26e84db070a 0x1ddc350870b05e6 0x116628884418e96) (w 0x129c2cf89f90a6d 0x12c453a445d8a12 0x10f222fca031486 0x28b2232c30f020a)) (q (w 0x1eac38c854b09a6 0xc3419a447392a6 0x15a457388d9058e 0xcd6350870b0df6) (w 0x147c09c8b090d11 0x25e20e80968273 0x11ee0d3863f16ed 0x2c2c36982ad0705)))) (q (q (q (w 0x118443d87c8855b 0x14240b886f7084e 0x227447d448b9046 0xd5c391870b0d76) (w 0x128628f8df08933 0x109c270841f1419 0xb7641382dd145a 0x1cc2252ca1d10a5)) (q (w 0x20b217ec73d05fa 0x26dc438447d88fa 0x115223ec82d08fa 0x167a1f9c39d07e6) (w 0x144421744558e2e 0x254c38c80768953 0x12145344077905a 0x15433085650a2e))) (q (q (w 0x7141c585b680ab 0xa64555860f10d2 0x9d42f985550412 0x1ddc35086bb039e) (w 0xc2c1ab86470e96 0x254c38c8b19061a 0xa663468e0c8413 0x2c6417481630412)) (q (w 0x19b4416847d06ae 0x58e4a98719001e 0x22ec02a82fd1079 0x388440187ed0faa) (w 0x15542a585590c22 0x380c2f98b410aba 0x1d0c323866d039e 0xba202ac3571156)))))) (q (q (q (q (q (w 0xd5c2b5847d0532 0x15ac1858055105a 0x11f4007816306ae 0x156430882d09c6) (w 0x1540b1c9b71059 0x21dc2cf405590e2 0x614401851d0342 0x1c6403b8055105a)) (q (w 0x1fb202ac9530f56 0x156416805509c6 0x1de45d826115cd 0xcd4351836f0679) (w 0x11644258117021e 0x70417987ed040e 0x1a8435d870b0df6 0x43e1878309053e))) (q (q (w 0x99c1028ca50795 0x126208bc64712ca 0x3a087c869021e 0xa7c02a82e7022e) (w 0x43c0564117905a 0x254c38c82e7105a 0x1b9a056c1170d42 0x7c41e5410f8976)) (q (w 0x2c945ad41178a6a 0x26a41328421070a 0x1a6c08c8a40840f 0x111431485fd07ee) (w 0x39da08cc13906fa 0x254c3d581190d1a 0x2b402a80690612 0xba40b3864704ce)))) (q (q (q (w 0x254c38c8b1906ae 0x1a3208cc00f105a 0x1b3c3fe40ad815a 0x2c641748167015a) (w 0x1540c2835709c6 0x46441689530e32 0x26a44768b38815b 0x218423988568233)) (q (w 0x118420e8da68273 0x82653b84b6830b 0x17f445d8d9f0d35 0x1eac5068c6b084e) (w 0x105c6a7426192a6 0x283414e80850a86 0x3fc57189e51242 0xbc42708e6304ce))) (q (q (w 0x170c03b856b15ce 0x6f4350870b0bc2 0x2b402a85ab180e 0x383a042c529001e) (w 0x31b42b487c90876 0x1384133841d1176 0xc241868e07027a 0x75c41482dd010a)) (q (w 0x3c02a85ab180e 0xf642104085815a 0x1540a0808484cb 0x383a042c00f015a) (w 0x17f434c84e704ee 0x31ac328884b0f92 0x99c52a83bd0422 0x1dc2b58ae709c2))))) (q (q (q (q (w 0x3c056805505ce 0x1de4a987ab0e32 0x198c48583e70a41 0x35cc3f08b330cc2) (w 0x1dc184830f1c0e 0x2b400785e11052 0xff4108c08500aa 0xe0c0be829c84ef)) (q (w 0x381c6b98b330cc2 0x84413b817d8612 0x2140568055001e 0xc2431e8d72810b) (w 0xe1c2d5882900ee 0xb9c0568055010a 0x5f41fe4077801e 0x2141c385ab00ee))) (q (q (w 0x3c17380ad00aa 0x205409d80d080ef 0x4f46238509048a 0x201a042c5e10fde) (w 0x4ee573851d061e 0x36640428267083e 0xb9c2d5867d070e 0x2b403b8c69001e)) (q (w 0x4ec0d8417d80aa 0x2784617899704ce 0x3c2f0817d056a 0x15603b8055015a) (w 0x1de2f08ddf1419 0x3664284841f0109 0x31a42d5867d0b32 0xe547218980810b)))) (q (q (q (w 0x15440e40ad80f2 0x21c471081ce8277 0x8640dc8ad282fb 0x2c641338309155a) (w 0x9c4a987190c8e 0x3c09d882d0d26 0x8462218646839f 0x20b40e7839510e2)) (q (w 0x86621483d0839f 0x1a34416817d10c1 0x145c0ab417d839e 0xca407a80af0162) (w 0x307c711843f11aa 0x103c6e5820f168e 0x2fa401d8263066e 0xff2057c1d50b56))) (q (q (w 0x26423b81370612 0x4ec00f80af072a 0xe6a058c00f02fa 0xf5c15781bb0c92) (w 0x103c1078c1f0652 0x1a340848263066e 0x2c40be813b03aa 0x10f435040f5801e)) (q (w 0xf5c1e4830901fe 0x2c407a8095056e 0x2560be813b03aa 0x87c13c82c104b5) (w 0x2742b487110ad6 0x2dfa058c15b06aa 0x3d64ed82670676 0x1424524896f14e9))))))) (q (q (q (q (q (q (w 0x55e04c800a8213 0x1cca0bec2111059 0x342c0bd8383168e 0x162c49380210016) (w 0x4ec0e782ef0a12 0x261a010c095001e 0xf6c07a421199a2 0x1a94108821900b6)) (q (w 0x1a3430382ef0042 0x73c00785a9012a 0x162c00540218276 0x34ba02dc09905de) (w 0x1b7c4588dd30176 0x1e402d80ad0d42 0x4ec0e7868d0042 0x23ac66c4021812a))) (q (q (w 0x69c2d1405b8336 0x4dc194867f172e 0xcfc1ca80990832 0xbbc2d580af0aea) (w 0x254007801d0276 0x2dbc0dd401d8042 0x307c10780a90a3a 0x7541318337081e)) (q (w 0x9ec209888e8153 0x216400587cf056e 0xe5404c861706ae 0x1a3441680a900f2) (w 0x2540078491003a 0x7609d82ef0042 0x5c45858b3f0705 0x2c2c4b783828043)))) (q (q (q (w 0x3ac0a9409582e2 0x46c57d86690406 0xca428f8b3713ee 0x20a472c88ba8153) (w 0x33fc3a087fe815b 0x6b405680ef1cc6 0x108c21384530152 0x1a941d4853d0a82)) (q (w 0x2c2258b39012a 0x740078693004e 0x992056c13b05de 0x7434980ad088a) (w 0x9c177800a815b 0x3ba057c13b0d26 0x3ae1bf816d0ace 0x1f72077cd2f1161))) (q (q (w 0x1ae408380f597e6 0x3ac07788ab1162 0x2a404a81ad1096 0x6ea04ac0271672) (w 0x111408c810f027e 0xe5405780950702 0xec17780ad00f2 0x4ec00e800f0d26)) (q (w 0x74007869303da 0x6ec25d8218812b 0x1f2054c01d06f6 0x14d40dd407d890e) (w 0xadc03e89a9021e 0x2a4005868d0b2e 0x3c00f868d0b2e 0x1f609d801d012a))))) (q (q (q (q (w 0x7400785ab180d 0x25609d807d03aa 0xd640fc84190471 0x3c2f081f31a36) (w 0x1f40ea80950812 0xaea00ec01d0276 0x1124211407d889e 0x58c00e40959192)) (q (w 0x64c16740a990e2 0x18c5db40ad825e 0x27d2031c8d50846 0x1f541848de703ba) (w 0x7c00580ab1632 0x1c6401380a90276 0x20b4007801d12a6 0x9c09c882c804f))) (q (q (w 0x1e40f34027801e 0x34c45ad82670842 0x1a8405587c908a6 0x17840a080af803a) (w 0x9e0548027001e 0x7ec24082f709b5 0x6043308c0f0d0a 0x13840dd84a30eb6)) (q (w 0x2ac51685ed0f92 0x209c2cb801f015e 0x4ec054801d0d1a 0x3ae0138829001e) (w 0x3c013868d0271 0x99c13040eb81d6 0x2bc3238357094a 0x2a4075868d0bc2)))) (q (q (q (w 0x9e013801d001e 0x2b7a075cb5b0841 0x4662278acb0da6 0x395445480a70439) (w 0x32c45068b5b0b56 0x113c2b081190bc2 0x4de50e8856825f 0x4ec0548027025e)) (q (w 0x4be416801d001e 0x1b0454d85130935 0x36f4251875b1bda 0x17b42f587c90376) (w 0x4ec2cb80af0156 0x9c00781ed104e 0x2be054801d025e 0x7b405781370039))) (q (q (w 0x760548027001e 0x6ec510863d16e5 0x4bc00e8cb10be2 0x2a4013800f0276) (w 0x15400b8818803b 0x7400d4017803a 0x740344017802e 0x22dc40b4017802e)) (q (w 0x20dc0af87be8037 0xaf466e8a7c804f 0x9e2788027071a 0x280c5f5847f1399) (w 0x7441e40698a12 0x2be05888028153 0x2cac3ea40b188c6 0x20b405480b1025f)))))) (q (q (q (q (q (w 0x1a407f86a10dbe 0x3c00b813b0076 0x2fac590896c80d3 0xc7c284803b1406) (w 0x5c00e800f0276 0x32444e6403b80d2 0x29fc2318a0911c2 0x49400e80170a12)) (q (w 0x1a8436f803b01fe 0xee034800f0276 0x1a8c4b08e631d1d 0x224277846d02fe) (w 0x381445083bf0082 0x34bc3f089471162 0xe343e48b07093e 0x212c00e8823007e))) (q (q (w 0x1a8439187bb122e 0x22ac3ab89530f56 0xe24057403f8a52 0x2be70587ca80d3) (w 0x1a405788b50fa9 0x1eec48b884b007e 0x5c007801d0076 0xe2424f8a12807f)) (q (w 0xcbc1d8822e80d3 0x9ec0408435183a 0x20ac41d80690fa6 0x25ec3368017007e) (w 0x1a8436f87bb122e 0xfe00e800f0076 0xca449f8abf0609 0x212c0e180ff1a5e)))) (q (q (q (w 0x2be00e88ab0eae 0x2c66928e6309d9 0x4ec09bc0170712 0x12f209cc03f001e) (w 0x2bc09c85df02ce 0xfc007803b0276 0x4ec09b868d10e2 0x21c40be800f105a)) (q (w 0xfe00e828e8077 0xe244de8c170672 0x74007803b002e 0x28a427a8a26815f) (w 0x740578247007e 0x271c573403b8076 0x164121826704ba 0xec09d81d5003a))) (q (q (w 0x1c6473a8bb0807f 0x16601d813b12a6 0x309c3468389007d 0x5c01d81951c1a) (w 0xee02c800f0276 0x397412383891d29 0x3c02c801d0d42 0x167a01dc0170076)) (q (w 0xfe28484a707f6 0x1662c1808b01e9 0x2be08f81d30609 0x24e07d840b0125) (w 0x7a41608a7104f9 0x15a438886df043e 0xd54350809d0ad6 0x334424409d82b6))))) (q (q (q (q (w 0x204c04e87f4819b 0x183400e80551022 0xf34182409d8076 0x20aa07ac1bd1b9a) (w 0x47e00e8823198a 0x239c6128cc512e5 0x15a43bc80f5023e 0x398c425801d0f76)) (q (w 0xca436386450b9a 0x5c01d8515013a 0xdc182409d801e 0xde19485111c2e) (w 0x389c3e4849f1ba5 0x3d601d8515003a 0x30943e5849f11a5 0x47e01d8515003a))) (q (q (w 0x2fcc4ca849f0919 0x9b407a811f0116 0x398c35085690dbe 0xec04e80170a2a) (w 0x3d62f58a90813b 0x7452286f708ae 0x25b208fc5090076 0xc7c3e4864b01fe)) (q (w 0x14ac43d847f12de 0x47c213899703c2 0x142401d801d0712 0x1eec48b86a10dbe) (w 0xec00e848a826f 0x35e209cc017001e 0x69c156841d1496 0x142401d801d0ac2)))) (q (q (q (w 0x1b7c09c80b1001e 0x4dc3dd89170d42 0x5c09d809d0152 0x1a3406640b1801e) (w 0x142401d801d0162 0x3ba058c017001e 0x41c3f640cd8e3e 0x1a8436f87d51656)) (q (w 0x36cc1c940ef9096 0x1a4230862b071a 0x1eec3bc80ef083a 0x212c35086df0152) (w 0x741d540698076 0xda432540ef9096 0x10740298d78820f 0x1e404081070636))) (q (q (w 0x2a403480ef00b6 0x1b7c4558757003a 0x14e01d884b0d42 0x1a600e8d8b1069) (w 0x34bc066838914fd 0x1b02066c09d001e 0x20427681070712 0x1a4066805b06ae)) (q (w 0x1b7c09d80530d1a 0x274007801d0d42 0x14e058884b002e 0x265c63780f50ded) (w 0x142401d801d08fe 0x374c213811e80b7 0x1ae4054808b081a 0x3fc26e83851156))))))))) (q (q (q (q (q (q (q (q (w 0x1424029801d0552 0x1222034c00f002e 0x3fc501806900b6 0x74029800f0552) (w 0xe24423405b802e 0x22c02c85830672 0x1f2a02cc8ab0d72 0x16471680ab0712)) (q (w 0x7445586b905a6 0x1a64258059801e 0x274029801700b6 0x16e47e87d880a7) (w 0x178409d85ab067d 0x2e43e5409d8076 0x3fc1c289fd0336 0x326c1848a0309b2))) (q (q (w 0x381c571842708c2 0x740608509148a 0x3c0298017013a 0x4ec36380690076) (w 0x14c00785e1013a 0x207200ec0170076 0x15429a81bb0be2 0xec4f08997056a)) (q (w 0x14744258059001e 0x27844cb81b10a12 0x14c0078017003a 0x10cc58b400f8076) (w 0x5e43a883d0faa 0x1f8c3f38d1f0fd5 0x22ac3ab84ca803b 0x14e199800e8077)))) (q (q (q (w 0x300a02ac691001d 0x207443a89a1133e 0x254202cc9530f36 0x1f542b48db50d2e) (w 0x254c3c387690886 0x276155800e80d3 0x3a054c2b1001d 0xd2400740b186c6)) (q (w 0x3060ba800e8173 0x3a066c173001d 0xd2c00740ef82de 0x41e1a6800e81eb) (w 0xa9208fc0530415 0x1a3c007413780a6 0x4ee1a2800e8273 0x3a0a0c20d001d))) (q (q (w 0xd1c007415b8426 0x58e159800e82bf 0x3a0b3c343001d 0x25d4007416d86ca) (w 0x5ce141800e82df 0x3a0bacb23001d 0x3154007417d96f6 0x656615800e82ff)) (q (w 0x3a0d8cc5d001d 0xcac00741c399e2 0x786689800e839f 0x3a019c033001d) (w 0xd6c00741e986a2 0x7ce739800e83db 0x3a0fdc925001d 0xeec007420399ea))))) (q (q (q (q (w 0x836386800e8417 0x3a107cdc5001d 0x18400740a38146 0x84e1ee800e80c3) (w 0x3a10cc739001d 0xf14007421d87be 0xb6016800e843f 0x3a001c0530005)) (q (w 0x4d4007402f805e 0x8be200800e826b 0x3a039c073001d 0x14c11142438822) (w 0x916140800e8447 0x3a120c241001d 0x9c400742479cd2 0x14e029818a801f))) (q (q (w 0x62e40f8e030f8d 0x76212dc10b1039 0x4545a682f300f2 0xf0a0ecc70b0dbe) (w 0x28a130c02f0136 0xfc2131c3270396 0x2722132c09b195e 0x372c0158bcd15fe)) (q (w 0x6a138c0071202 0x8841ba401b9952 0x22c408a818a84ef 0x1d8c6698e088317) (w 0x9ee42588ab128e 0x2284238859310b1 0x34132838504ce 0x1042738211130e)))) (q (q (q (w 0x4545a6850700f2 0x99635086df12a6 0x1ac44f58deb110d 0x434089881f1942) (w 0x1cbc0cc80451c12 0x1b7c425827b032e 0x1164a987690d42 0x10c454983b717d9)) (q (w 0x254c3b486a10dbe 0x28020cbc8ab0e86 0x138426d846b07aa 0x44445b8a2d086e) (w 0x58420388b101fe 0x2524179427b82ca 0x2341e781c51402 0x22dc21384390842))) (q (q (w 0x1e40c98987070a 0x1a84385802d04f6 0x1eec3bc89530ed2 0x207442b816502c2) (w 0x215c079887110d2 0x114132881c811b 0xb4203808d1096 0x20f2022c13900aa)) (q (w 0x23642b88b70c72 0x1164308055008a 0x99c61785cd1805 0x254c3cd83110ec2) (w 0x30ba079c875048a 0x1120e2c245075a 0x3ce09c881d01e6 0x13fa028c38500a1)))))) (q (q (q (q (q (w 0x28041f2847108de 0x2662132c3cf07c6 0x66412d811102ca 0x99421080791162) (w 0x2b9c4c6835f061a 0xecc08b82670ad2 0x152c45b82cb084e 0x1c8c336802d145a)) (q (w 0x254c3d586a10dbe 0x114079805510ae 0x3ce4308139103a 0x19641af86031325) (w 0x1a8c3c187311d1e 0x1ec0b08b930d62 0x71c2a588b7085a 0x183441e87a917b2))) (q (q (w 0x1da435086df0e46 0x215c09c89530f56 0x11402a8861103a 0x98406e404581e6) (w 0x212a03dc04510c2 0x86c0e14017802e 0x4d4002831304e2 0x3ec0498017000b)) (q (w 0x11402a808d10ea 0x5e09c886100f6 0x85c2e88a770ad1 0x6f423785b70e62) (w 0xf3c1c280a31402 0x6ec21084230646 0x7a421384370872 0x1a445c82cb072a)))) (q (q (q (w 0x1c8c13188691c42 0x215c3bc87ab0d42 0x1a643889530f76 0x384083833b19ad) (w 0x6ec10881c302b6 0x7c131839503d2 0x24e1ca81e880f7 0xe5411480e71559)) (q (w 0x18c412f40dd883a 0xe1429785b308de 0x108421185cd079e 0x1eac3b4860d01d6) (w 0x1de4455876312a6 0x38645c84270f76 0x4fc4b7810f0375 0x24fc64940f384c6))) (q (q (w 0x2c12380ff01e6 0x38403c80991162 0x22e4636842709c2 0x11145fc40e1803e) (w 0x13340dd83230042 0x28a010c09904c6 0x50411281bb0646 0x388407040fb84c6)) (q (w 0x5c034886910ae 0x1a64308055008a 0x3e0a0800f0485 0x23603480550119) (w 0x138410e80f30015 0x22e4636841d084e 0x20f40998e210faa 0x164405040e1800a))))) (q (q (q (q (w 0x21a44258d1f033a 0x20f45ec80a18f52 0x1d5c3b180e110ae 0x254c45586df0ed2) (w 0x5c02a808d0d42 0x4e44308069008a 0x1162a68cc0802f 0x1ae40cd8aa91aa9)) (q (w 0x277c21040699156 0x120c5fb817b1a16 0x38603c8aa8811b 0x3ce4258d2909e1) (w 0x113c0a8825503e1 0x1fd2087c01700b2 0x7dc6e54133923a 0x199a09acc2f1986))) (q (q (w 0xd3c05482e5117a 0x6ec09080e90612 0x86c29883770ad2 0x1c640ad814104ce) (w 0x2cb4525416192a6 0x6140d2878d0592 0x21d46f084611af2 0x330c09a85cd0bde)) (q (w 0x26b20bdc017185e 0x90c02c817b04ce 0x43c4a987190282 0x66c0348132821f) (w 0x36fa034c8ab0d72 0x14c41bb8515111a 0x212a099c9530e32 0x940cd817d0256)))) (q (q (q (w 0x99c09a832100f2 0x43c00380590266 0x5c0a088ab0d72 0x99c3b0881c804b) (w 0x9443a8059038a 0x1ae402e884a804b 0x9409c40599156 0x17604d8988804b)) (q (w 0x93204dc0df1601 0xb414589870056 0x37e47084da8057 0x43e42581590be9) (w 0x261a095c1311095 0x45403c84cf070a 0x215c40e847100b2 0x212c01688ab0eae))) (q (q (w 0x114453381a68263 0x12c452282431cc2 0x199425f8ab50702 0x11745218a750a6e) (w 0x4ec09885091492 0x154016814102be 0x117a098c017004a 0x22c42848a4901fe)) (q (w 0x4c4015807900b2 0x4c602a8025002e 0x14ac29384b11485 0x274a099c509143e) (w 0x29141bf8a910782 0x4ce28481330dee 0x215c41e8d1f10d1 0x1d5c40e8115026b))))))) (q (q (q (q (q (q (w 0x4c4099884b1156 0x4c602a8017004a 0x2914015841909b1 0x290c29b80f50136) (w 0x1ae408785091492 0x4cc095409b9156 0x5c09881590136 0x398204dc055004a)) (q (w 0x90c0af80e9011a 0x54a087c2550376 0x6ec06a810705b2 0x136c257849501b2) (w 0x43c0158079079a 0x5dc501402b802e 0xe408b802b0a76 0x129c02e847b172e))) (q (q (w 0x1542848a49148a 0x14d404b802d048a 0x26c0128017089e 0x290403a83e28057) (w 0x113c36989b906d6 0x164028874c80bb 0x2074270802d1096 0x94016805500ba)) (q (w 0xae015809b002e 0xeb41da815b04e1 0x12c434089f10c42 0x1bdc5308b5108c2) (w 0x72016c5090da6 0x6ec23286650d16 0x14610d862104a6 0x18840dd88e316ed)))) (q (q (q (w 0x1d612281c50436 0x6f400e830f1a65 0x32940dd8dcb11c6 0x5c4cb807500a2) (w 0x1c2c4558757048a 0x7601d84e10d42 0x2e5c20e812f0b0d 0x1ae4369801d022e)) (q (w 0x1edc4a1881d1156 0x64c01d84e100f2 0xb442580590256 0x5c01280550136) (w 0x281a00ec1390056 0xbfa012c7fd1cee 0x6ec0b981cb048e 0x15ac2b4830904ce))) (q (q (w 0x9841a780b102da 0x23407680e28057 0x2acc0e582250662 0x4e41d381f3024a) (w 0x90c0ad80170176 0x5d2016c01d04c2 0x1e4112819b01fe 0x57c121802d0422)) (q (w 0x22ac35c805502b6 0x1fb2016c01d04c2 0x5cc1338377063a 0xb443a8107048e) (w 0x98400b802b0176 0xae00e86a10e46 0x72c07182db0375 0x3fc1d381f3011a))))) (q (q (q (q (w 0x1e44a382111946 0x90c42b8aa902ba 0x5c0a0815b02be 0xac401805504c2) (w 0x33bc3f6402d803a 0xd3c2b58309063a 0x1d7c556403b820e 0x15a418482670602)) (q (w 0x1ae4083834f0ad6 0x256c2b440519156 0x5cc03ac26700b3 0xac0168051048e) (w 0x842015c01d04c2 0x56c12180fb0212 0x7409c8261002e 0xbe420c81f8805b))) (q (q (w 0x1a243328a0309b2 0x17dc53a8b01148a 0x4245248a430a6e 0x23613181390a12) (w 0x27b407e851308a9 0x82c0d3800b0646 0x1e40cd80ff127e 0x22ac35c82610422)) (q (w 0xb4083820f0272 0x15400b808d00f6 0x26e00e802b04c6 0x41c04d888302e5) (w 0x23403d802d04c6 0x740158055002e 0xf8417a8abe80f7 0xac016807b02c6)))) (q (q (q (w 0xae02a801d0272 0x5c1d3822502a1 0x74130815b048e 0x303c12a862a805b) (w 0x9840ad802d0422 0x5c2278ccb003a 0x95c46f8306805b 0x70c50781511372)) (q (w 0xdc4011862b0976 0x7402a8ccb005a 0x842011c017089e 0x90c07d81bb027e) (w 0x98c130814102b6 0x91c543402d803a 0x292401084a7172e 0x37422782610a12))) (q (q (w 0x4e400b8119005a 0x19fc0514021803a 0x2cf454d8b5b04ae 0x984108805d0a32) (w 0x4e400b8119089e 0x112c142402d803a 0x8c010802d0132 0x7400b802b089e)) (q (w 0x2740fc820a8043 0x74c4808313024e 0x6a43e94023803a 0x118c4ad402b8fb6) (w 0xc242b581ff0056 0x80c0f98125037a 0x1eec3bc80230486 0x56c02a8871002e)))))) (q (q (q (q (q (w 0x1f32011c139003a 0x10d42be402b8732 0x9c425402d8102 0x9e184820b01fe) (w 0x22ac3ab81390ad6 0x2e4c754405d803a 0x1741ae835f0366 0x10f202ec8ab0d72)) (q (w 0xbfc183830901fe 0x18442a78b1c80f7 0x174044857d0856 0x254c3d582791682) (w 0x9c1bb408d8272 0x1c8c3ab89f7011a 0x7409c88ab0d42 0x74c0054027857e))) (q (q (w 0x1ec0e581bb004e 0x20f442b815b0282 0x21c402a80230d42 0x172013c01d0042) (w 0x91c0f1800d1206 0x8c42b80270386 0x74010814102b6 0x48c4b6400d80aa)) (q (w 0xc2418e87ed015e 0x74c17d896c8047 0x8c573826719f6 0x4e443a803b02c6) (w 0x2ab407088028047 0x15a40e58267041e 0x1a84083834f00f6 0x96413f81c2804f)))) (q (q (q (w 0x33ec0e982468077 0xac01dc03b043a 0x9c14b883d005a 0x1d2c3c9802310ae) (w 0x8402a800d0272 0x212a006c01d10e2 0x3fc02a8757026a 0xc8c09f83011156)) (q (w 0x3c0dd81c30272 0x8e00e82630282 0xc2463082e11539 0xd3c350856b00f6) (w 0x28a013c139020e 0x111c573402d957e 0x9c016830905ea 0x7400680230272))) (q (q (w 0x94c661400d8042 0x1a82011c1410396 0x8ac425402780f6 0x21d441e886910ae) (w 0x8c0138247000a 0x3409c815b00aa 0x3212002c021003a 0x8e1a7856904ce)) (q (w 0x1e341bf801512ed 0x1e441e857d084e 0x514556896d0bfa 0xf9c0e982fb062a) (w 0x41c04e81630426 0x21d41b880550046 0x3409c8021000a 0x265a002c01d002e))))) (q (q (q (q (w 0x33c31482e50cca 0xc8c051830104a6 0x6ec073815f0276 0x98c00b8141001e) (w 0x14400e400f803a 0x560068005001e 0x18744ed8c130705 0x16c0058c110c0a)) (q (w 0x74c17a8ced155a 0x84c1f381c302ce 0x3c00a809d02c6 0x5c006800504c6) (w 0x4c4a34005803a 0x3645586b90332 0x12007c2671605 0x3c556401381ea))) (q (q (w 0x66407f80790602 0x4c0028159128e 0x1a8439188ab0d72 0x304005400f803a) (w 0x2e40074013819a 0x11c40ef4005800a 0x212c61e8b451272 0x172a007c8ab0eae)) (q (w 0x3c1c2878f044a 0x1402a85ab15aa 0x23e43fd885c802b 0x5e4018361103a) (w 0x34a416485a501e5 0x1c2c00b881d0176 0x1a8435c87570e46 0x1456a884b1156)))) (q (q (q (w 0x4e400a80550b56 0x141f78242802b 0x267c2b540178b56 0x862010c01b003b) (w 0x173403c86750d7a 0x8e00281b1082a 0x6ec15f8e0f1469 0x23241c28023039a)) (q (w 0x2a5427084f313e6 0x16ac00281910312 0x1a8439188ab0e86 0xc4402a89530f36) (w 0x1ac40b440238ec2 0x216441f87a9038e 0x22ac3b786b90046 0x8cc42e402380aa))) (q (q (w 0x8401188791086 0x2184037801b1096 0x22ac3b7814100aa 0x8600b80bd002a) (w 0x110c2318a071005 0x1a8439183110ec2 0x212c4c58c328047 0x207443a83110046)) (q (w 0x16ac002802110e2 0x1c00a86a10e16 0x207200ac139002e 0x5e083834f003a) (w 0x45451d401d802a 0x20742d58ad51096 0x141f485fb037a 0x16ac00a801d052e)))))))) (q (q (q (q (q (q (w 0x21d447b881c8043 0x17ec0de86a10e16 0x8e14b85ab000a 0x72013c4ad1039) (w 0x9646f040238046 0x73415182b9049a 0x140108023036e 0x5609c8015003a)) (q (w 0xe745f482250f1d 0x372c2df878e803b 0x841128cc88043 0x8e0a08c2f0c52) (w 0x34a2016cb45044d 0xb463280ff029e 0x212c5b081ab12fa 0x14940a58ddc805b))) (q (q (w 0x119c01682bb18de 0xfe41c083f50cce 0x188421083cf07c6 0x94c3c781b1070a) (w 0xe4011826704aa 0x39c09d8595003a 0x6ec04b815b00aa 0x1094121814107da)) (q (w 0x2a400280150b56 0xfb40dd84250486 0x16ac0a08015000a 0x5843cd8b1e805b) (w 0xe84121814112a6 0xc4432985ab000a 0xe640e8875002a 0x207418880651805)))) (q (q (q (w 0xe452885cd10ea 0x5400280e70b2a 0x5c00ac02d0b56 0xbb40de8cfa802f) (w 0x1a843b0870b04ce 0xa5c40e88750622 0x5609c8015002e 0x11440c401781ea)) (q (w 0x251c08a84130fea 0x119440e402d9096 0x7ec02c40398d42 0x1e41d08aad04ce) (w 0x142fa81991096 0x16ac00b801502b2 0x5609c88ab0d72 0xd4c1008e551739))) (q (q (w 0x1400a803303aa 0x13c46018850802f 0x1c6438e87511136 0x39c011826706ee) (w 0x30cc08d830900aa 0x2c1eb83a701fe 0x173410f83850052 0x28842e285750386)) (q (w 0x7540a0815b0b56 0x8e0028015002e 0xf5c07f830911d1 0x84c03c82670792) (w 0x754011833719f6 0x4e40028015002e 0x13846ae8c3c802b 0x8e4258689002f))))) (q (q (q (q (w 0xb6c096801116ed 0x261c1c2802319d6 0x6ec054815b0042 0x15400e81410736) (w 0x462d58005002a 0xb940718665091d 0x33ac07480218152 0x1e445880ff1a52)) (q (w 0x4ec02a801d0022 0x142d5839b0376 0xb92008c0150282 0x137426f867b01aa) (w 0x17e4012401d8152 0x1a143ab87231966 0x1a841c1881d1a52 0x3b407482e31156))) (q (q (w 0x179c00e802101e2 0x16ac1cd81bb0b86 0x5409d80550282 0x1344071401d800a) (w 0x1a0c34482e31622 0x6ec054801d0b7e 0x1400a85ab0736 0x204732401d8282)) (q (w 0x218438388b9089a 0x1dbc03680730342 0x9d42b440239156 0x1abc3bf81b3035e) (w 0x37ec2c380890d62 0x104178830d0046 0x22c43b1870b0f0e 0x1a844a9881d128e)))) (q (q (q (w 0xe0c4e9812d1156 0x16b42e185e70cf6 0x15405e82bf0cda 0x33c07f80110276) (w 0x16ac1cd81bb0cca 0x8e00a8141000a 0x8c2df89ef0d11 0x2a400e80cf05ca)) (q (w 0x16ac1cd81bb0276 0x4400a8141000a 0x313440e401d837a 0x31dc26e40238d42) (w 0x1d3c4e640258b86 0x38c24180250b7e 0x31dc5e640259472 0x16fc2c440298b86))) (q (q (w 0x8c42580250052 0x741848ceb05b6 0x154054815b037a 0x142d5839b0376) (w 0x7600880150282 0x6c47f86bd0fc5 0x22ac43086b90e86 0x54011c3890037)) (q (w 0xb8c052802580d2 0x16ac1cd81bb0d0a 0x1400a80550282 0x7f400d402980f2) (w 0x484012401b8a22 0x1e402a815b0052 0x33ac0118068804b 0x1e404f801b004a)))))) (w 0x172c6e58c33070a 0x154008801d0b8a 0x16ac1cd824302b6 0x460a08005002a))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1992482575180009390086),(2,1884206),(6,212999),(7,74961665939354409436602438),(8,594266231475799111732460150830),(9,14698111110),(10,2031662),(11,8043757797319780261958),(15,136903090692231),(16,338957463257041024820552628716948438540403),(19,1396215945881862182),(21,916150590515741776064360628240),(22,38386002177847205179464144900321558554),(23,117661637206151),(24,63173310847859545213141137),(25,227),(26,68009715026031669142495374),(27,616566985831221806749401137199),(28,100066698575897),(29,824257149509181486),(31,616566683415299474999865376883),(36,55497358135064917938633509464619204614),(37,11437499269896189689875),(38,5838921742),(41,463901001343262743),(42,219),(43,1612415117415727142),(48,136901480046743),(49,8523350638984000815243),(54,61964384938171274156474513),(58,1450140),(59,75264524642100071154237607),(62,1085491219147260046),(66,616566985868160343539423535150),(71,79724190720046),(73,113811064496174),(74,614090803558139193378997846158),(76,113809051181102),(78,12282405043),(80,57496048109953283975964434574166581324),(81,136901547188390),(84,12148170899),(85,385041),(86,284757040223115861970487730186),(88,12685058205),(89,4868226487533263457290449174183983),(90,515043508537341656271311437958),(93,123708950945945),(95,193520556695629),(104,616566985868115293249096302707),(109,12214984791),(111,39881403955515444868672365462918660211),(114,66498484158208914511577236),(117,1085495067505451150),(119,10537361547),(122,1400987),(123,14362787983),(125,1121496924005982254),(128,15975704609030874193934),(131,103366039781530),(142,986407080079597715),(143,163830185680906),(150,117659959230615),(155,1378131176279400466),(156,114),(157,1548459),(158,9187564043223495475315),(160,11611234350),(161,15054128484547444703257),(163,8523413676186322133038),(166,193520556793944),(168,9150670554529072275598),(170,544961394643165190),(171,932325396812185646),(173,11476754478),(179,1548467),(181,7464223873909382567510261274902572),(182,12684992669),(183,101167351931027),(184,1121528812796452979),(185,113811265773614),(188,67707889498576275437781052),(190,118210788769938),(191,6936795525814429106327),(192,8892312542059513118865),(193,8486484176829506396186),(197,8855256889683442368526),(200,175929444196393),(202,6936795525814429106322),(203,508960090314367003),(204,19193348110),(215,111234457600773039487164461),(216,15571148966),(217,222104838832168),(223,31131758528153741401669642),(228,50184320121860138040179832348880232454),(231,846771298080284719),(234,127005875298350),(235,127004801294382),(236,130872713992857323024302126),(237,9150593980686123450457),(238,1035920284480225327),(240,846777897297723539),(242,8523413695980551921847),(243,238047489024014),(245,9187564043226314006574),(246,1035946124077326383),(250,109962371203209),(252,833264898251276334),(253,10537361542),(259,108207753141029769126404134),(260,4132543606551738818600),(262,136905372786857),(263,12684951709),(266,10469728270),(271,1049439330035351702),(273,163834547757066),(275,8265123215508593377328),(279,1040432129304059950),(280,62870452059533946307805231),(284,1121528813870252205),(285,106389051150253376623935513),(288,1062944630352519214),(289,94018043166766),(291,100617327558790),(293,6125540257300004097690147737665578),(294,93469629595694),(297,97318256042030),(298,97318255845422),(301,12214001683),(302,131953543487632),(305,136901479964718),(313,1085481319381712967),(315,175925082038315),(323,103915459821614),(326,8486326530504804843567),(328,69823804979453883109654575),(329,1117019166458962054),(339,8043708243432174264408),(353,517963990765641781),(354,53331616178190),(358,66528171884636),(385,792727003308638254),(396,9187564044321865908271),(402,66528037232687),(415,1044962122311065646),(416,8486331036855090610223),(435,932356186828791854),(451,9187564043226314096687),(452,136904298438801),(456,12027736552154121953286),(458,113809185431598),(461,1121523315976249390),(464,1040455773166034990),(465,1008926173768196184),(483,128103306305670),(489,30239791308823),(496,932338592495321134),(500,1040455770146414638),(501,69823804979453883109933103),(505,1121523315238363278),(514,61057026490673648194641966),(525,544750442739634438176733528204),(526,132503030603822),(527,9187564043225642967086),(535,127008090284239),(544,5050854846392788943917650935169062),(549,132505044328590),(550,12987516754064487088144),(557,69823509831548701609443443),(564,1121528813870309583),(584,1121523315909517519),(585,7583686670),(587,981902380672106611),(592,1121530461325533337),(595,1121520016703488160),(596,1121523315238363289),(597,6107086867),(605,132503030833198),(612,1121523314097201198),(614,1085462629361762350),(642,109406776320047),(643,67707889642668919230226454),(691,121510733349021),(692,491568),(693,491576),(695,123160135155868),(697,66498779238556251163148428),(698,1040455772025577518),(703,9150666050926625734753),(710,193520556802136),(716,75264524642109967228846195),(718,522480784801194034),(725,1859699),(732,891425031574052344718489354278),(734,463901001410535466),(750,5301985302),(754,1918682085887265816582),(778,1040455223410811022),(786,132506721951920),(797,9187523502031762809013),(800,1085491219147202705),(821,19194372110),(848,432),(852,218254266155014),(853,213308745809960),(855,222652312666118),(856,224851335921670),(858,3449143),(859,508963937866678320),(860,3514655),(876,981904030141407347),(877,995415378779332723),(878,1121530462063755417),(879,3547423),(881,4132561606655254822952),(885,436899747295887408),(886,3186983),(887,3186987),(890,3350827),(891,75264118786712700137881800),(893,3547439),(895,3186995),(901,3547447),(913,3547457),(916,3318087),(917,3318099),(919,157236001693722),(929,3514703),(933,420),(939,3514711),(941,1121528812594897041),(944,8120623152),(945,3514715),(951,3514721),(955,3449191),(956,3481959),(960,15975704552955713871886),(964,1080987069696835665),(966,9150670554527931400392),(969,3449203),(985,1117005965138223182),(989,424),(1010,75264524642109966758838415),(1021,175929981108279),(1058,66528171851864),(1074,30789547016206),(1078,8043748803868984664179),(1081,28789915662),(1095,32988570238990),(1100,1121523864994152632),(1104,47834259308566),(1109,428),(1112,180238),(1124,9150666051479267770566),(1127,977397681265098894),(1128,5301985306),(1132,11142297321521979711530),(1133,175929444204591),(1135,126458401448087),(1136,594279228978066643760893263987),(1140,30789546983438),(1146,1013423728900579470),(1155,175929444130845),(1159,1085485721588998279),(1173,3481903),(1175,16106528815),(1178,463901001410535438),(1186,4543799540227452726747481758023706),(1187,213014),(1191,1013423729370775712),(1193,413),(1197,1278013),(1203,1008926173768187931),(1214,123159933321309),(1219,981898531508961418),(1233,1666398390298755122),(1235,136349642858551),(1237,13208332681418425950255),(1244,1085491220020134095),(1258,9150670557827942711496),(1259,123709622509772),(1261,136904298930380),(1276,136903225057395),(1281,1121520016703504534),(1287,132506722214096),(1290,1040449725517127830),(1300,7583793199),(1310,136904768421977),(1317,130307229155533),(1325,1013427028039540881),(1334,72544072590571531473723507),(1339,27448025128),(1358,75264487744095128156168307),(1359,648584874647511056),(1366,96768432914478),(1367,30830486416546749686562822),(1368,75264524642109967228846280),(1369,8302016736099458162803),(1372,190221619183645),(1373,130304208887976),(1386,74962256293718162583183475),(1392,127008761258150),(1395,458800),(1396,1085491220020101280),(1401,1103481976277581939),(1402,134704335847539),(1405,1121523862913581171),(1411,1540294300318351379),(1413,136903762043084),(1414,1121523315976560841),(1418,950359589014364275),(1427,108208048433055081739894822),(1431,136351656902704),(1437,1044962122311327951),(1442,9150593986729276547159),(1446,157236001693710),(1449,121510599155912),(1458,1040455772629557383),(1472,1121528813870399686),(1479,21475827765),(1480,213308745850927),(1481,222657211752454),(1482,123709890822301),(1485,222104838873135),(1500,8265118744350733107257),(1510,972895730300936330),(1513,126454307012669),(1524,1040455773166624934),(1527,72543814313632103021019278),(1528,63779392602162),(1536,127008760782983),(1539,1121528813870399654),(1542,121510666264714),(1543,1049465171377447046),(1546,1035947225669755014),(1547,113259361722383),(1553,1540279456911474743),(1559,132506721845420),(1561,8523413693231168536710),(1566,103371201177185291808202822),(1572,9187577554024525258919),(1590,6510313560),(1613,1085491219280551951),(1618,136905372336297),(1632,517964540790104090),(1637,74962293182698311858643142),(1643,136904768463029),(1653,136901614207129),(1661,96768433111086),(1676,157233317101585),(1684,117659959230487),(1685,118761685925911),(1689,1396163716999208998),(1690,6125438744705404038538038238920710),(1691,175929444237359),(1701,8744693534779314937998),(1721,1121530463808970936),(1722,1121530462734844057),(1723,7583760431),(1731,1396207697397170198),(1735,213858702778378),(1750,222654258888719),(1763,9187518998981891260583),(1772,1121528813870096557),(1779,1121528812259319953),(1781,1837521980254511180),(1789,1080983767806246939),(1803,9187564034427402395801),(1807,1117005969499996217),(1818,465519862336850895076083253388),(1819,3221610510),(1823,123155772080189),(1847,14631010331),(1856,1360149213027319846),(1857,13577731441902855397424),(1871,91812912316438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x97200bc0171095 0x4b4332838300da 0x3b4054802105ca 0x1b6c07283e28037) (w 0x4b401880e30842 0x3b400d8ceb04ba 0x6e09d80550152 0x7602a8e6f0059)) (q (w 0x109c2108c0d0b35 0x1e1c61e861b09c2 0x21c445589530eae 0x56c02a801b003a) (w 0xe6c0dd82430152 0x173457082670282 0x94c2e583850b8a 0x541f9884b0b56))) (q (q (w 0x6e002801104aa 0x21843c38e8310e1 0x1fb200ec26712a6 0x129c12e8039034a) (w 0x254c3c3861b084e 0x30cc00e887104ce 0x94c2e285cd0036 0x16ac1cd81bb0022)) (q (w 0x460a08005002a 0x454450847110ad 0x1544258385103a 0x140eb83a10b96) (w 0x4607a80110b56 0x6e22d8a6d0251 0x6540dd8157050d 0x14008803307d2)))) (q (q (q (w 0x13c5a98572803b 0x1a142df8367119e 0x41c57982d10d06 0xcc58683e9041e) (w 0x1baa010c099049a 0xb7c0bc84c109c2 0x13842834023869e 0x8c08382d50982)) (q (w 0x1994425856f12fa 0x276c62440239a52 0x1994250802311ea 0x8414a80630702) (w 0x5cc04c8267049a 0x125c00e81b90016 0x5401983e90036 0x6e02a8011000a))) (q (q (w 0x41c0bf8b151429 0xe7426481bb02da 0x1a840ec881c803b 0x303406d8bee8043) (w 0x24c0108237031e 0xfa41078107052e 0x33ea010c84b0b56 0x34a40c782371d3e)) (q (w 0x8405d881d172a 0x83c083829701a6 0x16ac1f48b0d0376 0x440028015003a) (w 0x7600d800900aa 0x13846368e3f02f1 0x124421784a912fa 0x62a010c005002a))))) (q (q (q (q (w 0x28f461e4023869e 0x22ac57387570612 0x9344c383850b7e 0xa607b8aac804b) (w 0xa413380f70049 0x5400e80211096 0x2402a8011000a 0x31b40bc401d8036)) (q (w 0x5424884a912fa 0xe540114021800a 0x5c1c288cf00f2 0x1b64071812d0a2e) (w 0x1a1427080211096 0x2c416f82d905c2 0x740548107069e 0x15400880150036))) (q (q (w 0x6e1078194802f 0x63c1ff82410359 0x2c2c2848071030e 0x5b400a84db0a22) (w 0x1a843858026803b 0x744258c33037a 0x5fc14b8b1501a6 0x6c0dd816d020e)) (q (w 0x4400285ab07d2 0x65c6fd401b802e 0x1e40cc885712ce 0x1ae441e81bb050e) (w 0x1634430401d9156 0x5fc58a84db09c2 0x6c4be801d020e 0x4400285ab07d2)))) (q (q (q (w 0x15400b88ab0ede 0x238469588b0803b 0x2c143808f00f2 0x8600a850906da) (w 0xdcc5e683091b8d 0x240dd823519f6 0x16ac1f4834f0042 0x14243508723000a)) (q (w 0x2c545014021802a 0x74010810702fe 0x5c02a8011002a 0x8d4014401b8036) (w 0xfa400d81bb020e 0x7600880050b56 0x6f400e8297004d 0x6c385884b1866))) (q (q (w 0x5c00285ab0d42 0x33ec20282948037 0x5f40c785bf16a6 0x1b74585812900ce) (w 0x1a1434185e70016 0x9a00ec005002a 0x744258c33037a 0xb5c16886a10e16)) (q (w 0x41c14b80a905aa 0x6e40db80050162 0x5c008801b0066 0x14241d18bb8803b) (w 0x2d34425402189c2 0x99c55680790042 0xb84342856906e6 0x1ae440e834f05b2)))))) (q (q (q (q (q (w 0x8635087231156 0x8e4be8c6d10c1 0x35d46198d291b0d 0x1a1427080230a12) (w 0x41c14b82d705a2 0x2074350870b0042 0x5c00d801d0066 0x44002801500aa)) (q (w 0x1e403a8aac802f 0x7ec45586b90332 0x5e008801702b2 0x75c12680331801) (w 0x4e40028011002e 0x5fc06b83028023 0x27e43f28ab101a2 0x8e46ec84bb099a))) (q (q (w 0x16ac0f5820d0376 0x35ca00bc0050272 0x89a00dc2d705a2 0x1dc227884b128a) (w 0xa9c430401d88d2 0x5640fd801d010a 0x1074270801b020e 0x335c6178267083e)) (q (w 0xe140eb80170372 0x1545c081b103d6 0x4409c85e10b56 0x6b2008c005002a) (w 0x8dc71a83a501be 0x87c01d816707c2 0x51c194822f060e 0x15433f8ae10aea)))) (q (q (q (w 0x4e467d85ab067e 0x28c19181f901f6 0x44002801503aa 0x41c1a7888e802f) (w 0x1e400b80ff00c2 0x7e407d8cfb04ce 0x540ea80a30646 0x1e2200bc011000a)) (q (w 0x69c1d286b7007e 0x8bc183803b07c2 0x173400b88e901fe 0x51c2ba833f15c2) (w 0xca418481390b56 0x3ec67d826700f2 0x54051832303f2 0x44438800503aa))) (q (q (w 0xc2403c8864802f 0x56407d8cfb04ce 0x28c19181f9002e 0x1400881d5002a) (w 0x5c25d81ba802f 0xc8c0fc80fb19f6 0x440ea82630146 0x662002c005002a)) (q (w 0x47a008c8b100a6 0x2f40ca40158dde 0x70446c8d35040a 0xd3c185808710d2) (w 0x28a46bb819103ce 0x254c38c86a104de 0x5e40e87bb1256 0x6e14d830b05d9))))) (q (q (q (q (w 0x5e002801710e1 0x4645586b90021 0x1fac425832d1c2d 0x2e446c782f0803b) (w 0x1ad470f801b0ec2 0x86041808b0e96 0x19d433b83b90411 0xc4438c879b0ff6)) (q (w 0x21c12d81548047 0x1ad418882f10022 0x9643a81c10e96 0x194c3b0826b0045) (w 0x254c306802510de 0x18940834027800a 0x5c013881c8053 0x212c5858440804f))) (q (q (w 0xbb41798309022a 0x143a586b50382 0xe3c0f78d32805b 0x26ac2da85b90762) (w 0xe1459340318382 0x2c2c26d84dd15ea 0x70407f81151096 0x114c2264033800a)) (q (w 0x212a01cc4271936 0x16dc45085cd1132 0x7201dc7bb0ef2 0x1ae44588b4d020a) (w 0x379c3e9401d9156 0xfe045807f1076 0x18d43ea82730075 0x1ac43be87370062)))) (q (q (q (w 0xbc415083091b5a 0x81c1c08033005a 0x1eec3bc866d0c1a 0x1e40e0874b0d6a) (w 0x1fc041808b010e 0x44045883d000a 0x159c42a402d800a 0x67c0358b93031a)) (q (w 0xd3c1ae8bd31736 0x2ac2b58ae70fa6 0x136c57a86850612 0x212c3f581710a22) (w 0x6ec07f8111020a 0x744588b4d0332 0xb400288ab0d72 0xea408e83e2803b))) (q (q (w 0x1c00483c70292 0x8fc6a58195016e 0x18a41c0823d1576 0x1d6c210842301d6) (w 0x6ec22584530512 0x1fc01f883b0fa6 0xb400e80790116 0x207400b8027000a)) (q (w 0x20c00a86aa802f 0xc3474080110442 0x254c38c8a2911b6 0x560e087bb1256) (w 0x47a00ec10b0095 0x21c35486f104ee 0x9e02181c1003a 0x254c38c85bd126a))))))) (q (q (q (q (q (q (w 0x14434874b0d6a 0x21c04185e48063 0x1ad415f801d0022 0xc4008c1c10e96) (w 0x20740028869002e 0x763298022802f 0x8e03f81550fb5 0x64418582eb1a69)) (q (w 0x21ac46d8d3704de 0x4c0c1885e8063 0x1f4c3f5890f0c82 0x254c38c883b0062) (w 0x3446887bb1256 0x22ac35c80051a32 0x360ac8947020a 0xb400880270b79))) (q (q (w 0x1ad44a98719004a 0x1cbc425800d0332 0x251c12d88ab0d72 0x5c002874b02b2) (w 0x21c400d80148023 0x212c00681c10022 0x5644a3872f04b6 0x1ad445586b9002e)) (q (w 0x3640e80050e96 0x6ca008c3f315a9 0x1d82009c77d035e 0x22c42180210492) (w 0x5e12482f0802b 0x140088c010521 0x6e1e9824e8023 0x308a010c04d1095)))) (q (q (q (w 0x36b423a8b070722 0x1d5c3c380130e52 0x22ac4a9830d0616 0xc940438d771452) (w 0x2cbc38580168027 0x6a00bc9a70d42 0x1a8437d88b1125e 0x22c41e4025800a)) (q (w 0x21d2012c005004a 0x16b400d826b003a 0x1bec00288b112a6 0x141c3860d0d42) (w 0x941c380150b56 0x5600285ab001a 0x6e2d580110041 0x21c400284070025))) (q (q (w 0x6c2d580111096 0x4600680150b5a 0x2d141d784ab155d 0x3e4258507001e) (w 0x2fa459d81f707d5 0x454203800e8027 0x3e04380831096 0x6943e784ab0045)) (q (w 0x154007807d002e 0x22c403c808700fe 0x45400883870b5a 0x542d580131096) (w 0x3640e8005001a 0x3e19381d10145 0x22c35087810bb9 0x50a009c26f0023))))) (q (q (q (q (w 0x4c41e401594ee 0x4e4388005001a 0x5e36f866b0201 0x93c0ac88730df1) (w 0xa241168c17020e 0xbe417a80d104ce 0x18ec0dd8afb1bb2 0x3c5c08599037a)) (q (w 0x342d585e1180e 0x122007c0050026 0xb141c681130142 0x1ae4430884b10d2) (w 0x22ac3b187570e86 0x542b5401b8186 0x22ac3b780bf0476 0x9ac13488610fda))) (q (q (w 0xdc00d40158022 0x177446880ff002a 0x141200ac83d0116 0x142437b84dd084e) (w 0x854024401b82e2 0x1f541c681130712 0x30c45587431096 0x1404585dd11a2)) (q (w 0x3fc13688690036 0x20f400285dd0022 0x34002800f002a 0x1bb40e4400f8026) (w 0x9ac5cd8b910d5e 0x6e08f8250802b 0x5437780010032 0x613480c31722)))) (q (q (q (w 0x200cc00f10e9 0x1c8c37d8019171e 0x1a842ee88d10022 0x1404585ad05ce) (w 0x3244d14001801a 0x22c404381550196 0x463a58793128e 0x6606280c717e1)) (q (w 0x20f200ec08702a9 0x1b8c16640018002 0x268c23c8379093a 0x2e4439586ff026e) (w 0x79c134826b1736 0x6a010c723171e 0x9a45c881bf0dde 0x19ca00dc6fb03ce))) (q (q (w 0x268c31b84c50b5e 0x1bfc0108251026e 0x6c5c88165008e 0x22ac35c819903ce) (w 0x1e4c4a9879b0df6 0x1a843918b8f0e96 0x6e32980110032 0x86045887510d2)) (q (w 0x6c00880190039 0x8441d88430f66 0xb9c002800f0002 0x6009860d001a) (w 0x3e43180ad10b1 0x4e002849310e1 0x37aa00dc10d0955 0x88c4308c6d0dea)))))) (q (q (q (q (q (w 0x92c1c485ff0d2e 0x256c3ea884b02d6 0x28a413782c706be 0x1a8437d866d1aee) (w 0x7600289530f0e 0x11c41c48ab91009 0x1f5c4268859001e 0x20c1f98055003a)) (q (w 0x14055801300f2 0x22ac3b1840705ce 0xbd401440138b5a 0x5641338205027a) (w 0x1bec0cc801704a2 0x16ac60381bd0bc2 0x1fc01c80ea803b 0x178402a801d00f2))) (q (q (w 0x1ae435080050026 0x3400088ab0ede 0x7740db8a9c8027 0x146bb83090146) (w 0x1fb200ec01f10e2 0xd745cd86af0206 0x28c18483290ad6 0x329412381dd007a)) (q (w 0x3fc0618267051a 0x144588199002e 0x5e35088ab0d72 0xc24573824900ad) (w 0x173418c83850146 0x1fc01c80eb0846 0x7402a801700f2 0x1d2c3b787770026)))) (q (q (q (w 0x400f80051156 0xb0c2b54013801a 0x44c5c981b3062e 0x213442c826904d6) (w 0x1542498e3710f2 0x22ac35c88b10332 0x640aa4017800a 0x21c42886530022)) (q (w 0x76c07f8506803b 0x2c123816f0602 0x1a54660401f8b5a 0x23241c288a10326) (w 0xac2ce806306fe 0x1e456a874b0f26 0x6c001402188e2 0xb1c00f88570042))) (q (q (w 0x3c6bb8a290612 0x21c041840705ce 0x5c02a807f003a 0x16ac56a85ad16ca) (w 0x7d4118400f800a 0x91c0b781e105fe 0x200a00fc0050016 0x7c0318a5b120e)) (q (w 0xd3c001802b08a2 0x35dc5148309058e 0x21c041872305ce 0x2541c28b07072e) (w 0x22ac3ab8079001e 0x1e4c02a807f003a 0x1a845b280170e96 0xe00285ab15aa))))) (q (q (q (q (w 0x2c1c001815510f1 0x740078095070a 0x1d5c00b8079010e 0x142d58ad51156) (w 0xe009800d0002 0x68c02f80350169 0x64255400f88a2 0x8c3ed87cf153e)) (q (w 0x2c4838803001e 0x1c8c2498079010e 0x218455980ab03da 0x1a8402a80050afe) (w 0x6d40e7400f90e2 0x91c005828d0682 0x2cc71a4017800a 0x140d1805f006a))) (q (q (w 0x1f3a004c0ef0012 0x6604380230036 0x200c00c8009002d 0x74184834f120e) (w 0x124c6bb8a2900f2 0x15fc43080ab0e46 0x143508055001e 0x4009800310e2)) (q (w 0xe7c0be4003801a 0xc0178127000e 0x2172001c00d0002 0x38da003c867029a) (w 0x44c0aa8199002a 0x22ac35c8011021a 0x1a843918b8f0df6 0x10bc27088448013)))) (q (q (q (w 0x604053894e801f 0x2ac30a89d70fb6 0x13842e6800f000e 0xe7421781e51676) (w 0x22ac3b785ab000a 0x21d4004884a800f 0x16b41738005000e 0x40018013001a)) (q (w 0x24407c841a800f 0xa34005809d02ce 0x2ba446f850b02b2 0xffc2018a4b0332) (w 0x332c4ea80790702 0x113c0a88ab30f1a 0x7b402a886d0526 0x22ac35c8003000a))) (q (w 0x340008013000e 0x260178292800b 0x303c60a8a0f1371 0x154004844f1996) (w 0xc0038005005e 0x4e40098001001a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h15 h16 h31 h32 h53 h55 h59 h61 h62 h79 h95 h96 h97 h117 h123 h125 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3955,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1011 82),(R u98 Z1949 98),(R u62 Z2768 62)⟩,⟨(R u15 Z309 15),Z1212,Z2093,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u15 Z513 15),(R (R Z1390 u95 95) u123 123),Z2250,Z3559⟩,⟨Z679,(R u98 Z1739 98),(R u63 (R u15 Z2398 15) 63),Z3813⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4048,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1081 18),(R (R Z2008 u111 111) u119 119),Z2904⟩,⟨Z353,Z1251,(R u34 Z2128 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z547,Z1423,Z2270,Z3618⟩,⟨Z816,Z1791,(R (R Z2485 u111 111) u128 128),Z3861⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4111,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1126,Z2034,(R u125 Z2945 125)⟩,⟨(R u1 Z414 1),(R u18 Z1290 18),Z2166,Z3395⟩,⟨Z604,(R (R Z1471 u31 31) u61 61),(R u125 Z2322 125),Z3684⟩,⟨Z935,(R u98 Z1828 98),Z2636,Z3895⟩⟩,⟨⟨⟨Z276,(R (R Z4136 u53 53) u117 117),Z276,Z276⟩,(R (R Z1179 u95 95) u119 119),Z2057,Z2994⟩,⟨(R u65 Z452 65),(R u82 Z1332 82),Z2223,Z3488⟩,⟨(R u15 Z631 15),(R u62 (R u32 Z1516 32) 62),Z2357,Z3738⟩,⟨(R Z969 u81 81),(R (R Z1901 u97 97) u117 117),Z2678,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3959,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1046 u17 17) u53 53),Z1962,(R (R (R Z2801 u114 114) u117 117) u126 126)⟩,⟨(R u15 Z318 15),Z1224,Z2102,(R (R Z3122 u123 123) u128 128)⟩,⟨Z522,Z1394,Z2255,Z3578⟩,⟨Z719,Z1754,Z2435,Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4056,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1089 18),Z2013,(R (R Z2909 u119 119) u128 128)⟩,⟨Z392,(R Z1260 u17 17),(R u34 Z2135 34),Z3321⟩,⟨(R Z559 u79 79),Z1430,Z2276,Z3633⟩,⟨(R (R Z826 u79 79) u96 96),(R Z1796 u97 97),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3868⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4118,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1135,Z2042,(R u125 Z2956 125)⟩,⟨(R u1 Z423 1),(R u18 Z1302 18),(R Z2191 u59 59),Z3432⟩,⟨Z609,(R u125 Z1492 125),Z2331,Z3697⟩,⟨(R Z941 u17 17),(R u98 Z1839 98),(R (R Z2645 u119 119) u123 123),Z3902⟩⟩,⟨⟨⟨Z283,(R (R Z4153 u53 53) u117 117),Z283,Z283⟩,(R u32 Z1184 32),Z2063,(R (R Z3016 u114 114) u126 126)⟩,⟨Z488,Z1344,Z2229,Z3495⟩,⟨Z643,(R (R Z1549 u96 96) u126 126),Z2368,Z3758⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),Z2682,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4034,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1057,(R Z1982 u55 55),Z2875⟩,⟨Z330,(R Z1232 u96 96),(R Z2112 u97 97),(R u127 (R u125 Z3166 125) 127)⟩,⟨(R u15 Z529 15),(R u32 Z1401 32),Z2259,Z3591⟩,⟨Z723,(R Z1769 u33 33),(R (R Z2460 u16 16) u64 64),Z3835⟩⟩,⟨⟨⟨Z175,Z4062,Z175,Z175⟩,(R u82 Z1108 82),Z2019,Z2920⟩,⟨Z399,Z1267,(R u98 Z2151 98),Z3327⟩,⟨(R Z564 u79 79),(R Z1446 u96 96),(R Z2299 u61 61),Z3641⟩,⟨(R u18 Z894 18),(R u34 Z1802 34),Z2610,Z3876⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4122,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1155 u31 31) u55 55),Z2046,Z2965⟩,⟨(R u65 Z437 65),(R u82 Z1316 82),Z2198,Z3449⟩,⟨Z614,(R u32 Z1501 32),(R u62 Z2337 62),Z3716⟩,⟨Z952,Z1854,Z2654,Z3909⟩⟩,⟨⟨⟨Z293,(R (R Z4158 u53 53) u117 117),Z293,Z293⟩,Z1192,Z2076,Z3091⟩,⟨Z495,(R (R Z1366 u31 31) u59 59),Z2233,Z3521⟩,⟨Z653,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2379 u126 126),Z3763⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),Z2693,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4041,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1074 u81 81) u117 117),Z1991,(R (R Z2883 u55 55) u64 64)⟩,⟨Z342,Z1236,Z2117,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z536,(R u32 Z1411 32),Z2266,Z3614⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z1779,Z2479,Z3854⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4105,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1115 82),Z2028,(R (R Z2935 u59 59) u61 61)⟩,⟨Z403,(R Z1285 u81 81),(R u98 Z2158 98),Z3337⟩,⟨(R Z590 u16 16),Z1455,(R u125 Z2308 125),Z3661⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R (R Z2620 u55 55) u59 59),Z3883⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4129,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1167,Z2053,(R u62 Z2971 62)⟩,⟨(R u65 Z446 65),(R u82 Z1325 82),(R (R Z2217 u111 111) u123 123),Z3463⟩,⟨Z618,(R u62 Z1509 62),(R u62 Z2343 62),Z3724⟩,⟨Z963,Z1880,Z2665,Z3915⟩⟩,⟨⟨⟨Z300,Z4163,Z300,Z300⟩,(R u32 Z1200 32),(R Z2086 u33 33),(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z509 u66 66),Z1375,Z2241,Z3542⟩,⟨(R Z667 u79 79),(R u34 Z1723 34),(R u63 Z2390 63),Z3789⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),(R Z2697 u114 114),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3956 u53 53) u117 117),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1012 82),(R u98 Z1950 98),(R (R Z2776 u50 50) u53 53)⟩,⟨(R u15 Z314 15),Z1214,Z2094,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u15 Z517 15),(R Z1391 u123 123),Z2252,Z3560⟩,⟨(R Z694 u16 16),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2399 63),Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4053,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1083 18),(R (R Z2009 u111 111) u119 119),(R (R Z2906 u119 119) u128 128)⟩,⟨(R Z377 u16 16),Z1254,(R u34 Z2131 34),Z3317⟩,⟨Z548,Z1424,Z2271,Z3619⟩,⟨Z818,Z1792,(R (R Z2486 u111 111) u128 128),Z3863⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4112,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1129,Z2039,Z2946⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),Z2170,Z3412⟩,⟨Z606,(R u125 Z1480 125),(R Z2324 u111 111),Z3686⟩,⟨Z936,(R u98 Z1836 98),(R (R Z2641 u119 119) u123 123),Z3896⟩⟩,⟨⟨⟨Z277,Z4137,Z277,Z277⟩,(R (R Z1180 u95 95) u119 119),Z2058,Z2995⟩,⟨Z455,(R u82 Z1334 82),Z2224,Z3489⟩,⟨(R u15 Z632 15),Z1532,Z2359,Z3739⟩,⟨Z970,(R (R Z1903 u97 97) u117 117),Z2679,Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4017,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1048 u17 17) u53 53),Z1965,(R (R (R Z2804 u114 114) u117 117) u126 126)⟩,⟨(R u15 Z320 15),Z1227,Z2103,(R Z3123 u128 128)⟩,⟨(R u15 Z524 15),(R u32 Z1395 32),Z2256,Z3579⟩,⟨Z720,Z1756,Z2446,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4059,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1094 18),Z2014,(R (R Z2910 u119 119) u128 128)⟩,⟨Z395,Z1262,(R u34 Z2137 34),Z3323⟩,⟨(R Z560 u79 79),Z1436,Z2283,Z3635⟩,⟨(R (R Z827 u79 79) u96 96),Z1799,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3873⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4119 u53 53) u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1151 u31 31) u55 55),Z2043,(R u125 Z2957 125)⟩,⟨(R u1 Z424 1),(R u18 Z1303 18),(R Z2193 u59 59),Z3437⟩,⟨Z610,(R u125 Z1493 125),(R u62 Z2332 62),Z3703⟩,⟨Z948,(R u98 Z1841 98),(R (R Z2646 u119 119) u123 123),Z3906⟩⟩,⟨⟨⟨Z287,Z4154,Z287,Z287⟩,(R u32 Z1187 32),Z2064,(R (R Z3017 u114 114) u126 126)⟩,⟨Z489,Z1349,Z2230,Z3496⟩,⟨Z650,(R (R Z1550 u96 96) u126 126),Z2370,Z3759⟩,⟨(R u18 Z982 18),(R u34 Z1916 34),Z2690,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4038,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1063,(R Z1983 u55 55),Z2878⟩,⟨Z332,(R Z1233 u96 96),(R Z2114 u97 97),(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨(R u15 Z530 15),Z1404,Z2261,Z3595⟩,⟨(R u15 Z735 15),(R Z1770 u33 33),Z2472,Z3837⟩⟩,⟨⟨⟨Z184,Z4063,Z184,Z184⟩,(R u82 Z1109 82),Z2020,Z2922⟩,⟨Z400,Z1273,(R u98 Z2152 98),Z3328⟩,⟨Z565,Z1447,(R Z2300 u61 61),Z3642⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1810 34),(R (R Z2615 u55 55) u59 59),Z3880⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4124,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1156,Z2047,(R u62 Z2966 62)⟩,⟨(R u65 Z440 65),(R u82 Z1319 82),Z2200,Z3452⟩,⟨Z615,(R u32 Z1502 32),(R u62 Z2339 62),Z3718⟩,⟨Z960,Z1867,Z2655,Z3912⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4159 u53 53) u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1196 32),Z2077,(R (R Z3092 u59 59) u64 64)⟩,⟨Z498,(R (R Z1367 u31 31) u59 59),Z2235,Z3524⟩,⟨Z663,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R Z2380 u126 126),Z3764⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),(R Z2694 u114 114),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1075 u81 81) u117 117),Z1997,(R (R Z2884 u55 55) u64 64)⟩,⟨Z345,Z1239,(R u34 Z2119 34),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z541,(R u32 Z1412 32),Z2267,Z3615⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z1780,(R (R Z2482 u111 111) u128 128),Z3858⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4108,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1119 82),Z2029,(R (R Z2938 u59 59) u61 61)⟩,⟨Z404,(R Z1286 u81 81),(R u98 Z2160 98),Z3339⟩,⟨Z597,(R Z1468 u31 31),Z2309,Z3665⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1815 34),Z2623,Z3884⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4130,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1176 u95 95),Z2054,(R u62 Z2977 62)⟩,⟨(R u65 Z447 65),(R u82 Z1328 82),(R (R Z2219 u111 111) u123 123),Z3464⟩,⟨(R u15 Z621 15),(R u62 Z1510 62),Z2344,Z3726⟩,⟨(R Z964 u81 81),Z1882,(R Z2670 u50 50),Z3916⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4165,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u32 Z1202 32),(R Z2088 u33 33),Z3111⟩,⟨(R Z510 u66 66),Z1381,Z2242,Z3543⟩,⟨(R Z668 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 (R u15 Z2392 15) 63),Z3794⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),(R Z2699 u114 114),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3957,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,Z1955,Z2795⟩,⟨(R u15 Z315 15),Z1215,Z2096,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u15 Z518 15),(R (R Z1392 u95 95) u123 123),Z2253,Z3572⟩,⟨(R Z695 u16 16),Z1746,(R u63 (R u15 Z2401 15) 63),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4054,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1087 18),(R (R Z2010 u111 111) u119 119),(R (R Z2907 u119 119) u128 128)⟩,⟨Z384,(R Z1256 u17 17),(R u34 Z2132 34),Z3318⟩,⟨Z554,Z1428,Z2273,Z3620⟩,⟨Z821,(R Z1794 u97 97),(R Z2487 u128 128),Z3864⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4114,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1130,Z2040,Z2948⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),Z2174,Z3417⟩,⟨Z607,(R u125 Z1482 125),Z2329,Z3688⟩,⟨Z937,(R u98 Z1837 98),(R (R Z2642 u119 119) u123 123),Z3900⟩⟩,⟨⟨⟨Z281,Z4138,Z281,Z281⟩,(R (R Z1181 u95 95) u119 119),Z2059,Z3007⟩,⟨(R Z484 u2 2),Z1337,Z2226,Z3491⟩,⟨(R u15 Z633 15),Z1534,Z2362,Z3741⟩,⟨(R u18 Z971 18),Z1905,Z2680,Z3929⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4029 u53 53) u117 117),Z88,Z88⟩,Z1051,Z1971,Z2859⟩,⟨Z323,(R Z1229 u96 96),Z2106,(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u15 Z525 15),(R u32 Z1399 32),Z2257,Z3582⟩,⟨Z721,Z1763,(R (R Z2458 u16 16) u64 64),Z3830⟩⟩,⟨⟨⟨Z139,(R (R Z4060 u53 53) u117 117),Z139,Z139⟩,(R u82 Z1103 82),Z2016,(R Z2911 u128 128)⟩,⟨Z397,Z1264,(R u98 Z2145 98),Z3324⟩,⟨(R Z561 u79 79),Z1440,Z2285,Z3637⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 Z1800 34),Z2594,Z3874⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4120,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1153 u31 31) u55 55),Z2044,Z2958⟩,⟨(R u1 Z426 1),(R u18 Z1305 18),(R Z2195 u59 59),Z3439⟩,⟨Z612,(R Z1494 u95 95),Z2333,Z3704⟩,⟨Z950,Z1850,Z2647,Z3907⟩⟩,⟨⟨⟨Z288,Z4155,Z288,Z288⟩,(R u32 Z1190 32),Z2067,Z3071⟩,⟨Z491,(R (R Z1363 u31 31) u59 59),Z2231,Z3498⟩,⟨Z651,(R (R Z1552 u96 96) u126 126),(R Z2376 u126 126),Z3760⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),Z2691,(R (R Z3935 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4039,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1071 u81 81) u117 117),(R Z1984 u55 55),(R (R Z2880 u55 55) u64 64)⟩,⟨Z333,(R Z1234 u96 96),(R Z2115 u97 97),(R u62 Z3196 62)⟩,⟨(R u15 Z531 15),(R u32 Z1406 32),Z2262,Z3596⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1777,Z2474,Z3848⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,(R u82 Z1113 82),Z2021,Z2932⟩,⟨Z401,Z1274,(R u98 Z2154 98),Z3333⟩,⟨Z575,Z1452,(R Z2302 u61 61),Z3649⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),(R (R Z2616 u55 55) u59 59),Z3881⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4127,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1158,Z2051,Z2968⟩,⟨(R u65 Z441 65),(R u82 Z1322 82),Z2205,Z3460⟩,⟨Z616,(R u32 Z1503 32),(R u62 Z2341 62),Z3719⟩,⟨Z961,(R (R Z1875 u33 33) u53 53),Z2656,(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4160 u53 53) u117 117),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1197 32),Z2080,(R (R Z3093 u59 59) u64 64)⟩,⟨Z501,Z1369,Z2236,Z3525⟩,⟨Z664,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u63 Z2385 63),Z3784⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),(R Z2695 u114 114),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4045 u53 53) u117 117),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,(R (R Z2005 u111 111) u119 119),Z2897⟩,⟨(R Z347 u79 79),Z1247,(R u34 Z2122 34),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z542,(R u32 Z1413 32),Z2268,Z3616⟩,⟨(R (R u15 Z750 15) u31 31),Z1789,(R Z2483 u111 111),Z3859⟩⟩,⟨⟨⟨Z194,(R (R Z4109 u53 53) u117 117),Z194,Z194⟩,(R u82 Z1120 82),Z2031,(R u125 Z2943 125)⟩,⟨Z406,(R Z1287 u81 81),(R u98 Z2161 98),Z3341⟩,⟨Z598,(R (R Z1469 u31 31) u61 61),(R u125 Z2310 125),Z3670⟩,⟨Z917,(R u98 Z1826 98),Z2624,Z3885⟩⟩,⟨⟨⟨Z244,Z4131,Z244,Z244⟩,(R (R Z1177 u95 95) u119 119),Z2055,(R u62 Z2978 62)⟩,⟨(R u65 Z449 65),(R u82 Z1329 82),(R (R Z2221 u111 111) u123 123),Z3465⟩,⟨(R u15 Z622 15),(R u62 (R u32 Z1513 32) 62),(R u62 Z2345 62),Z3733⟩,⟨(R Z966 u81 81),Z1887,(R Z2671 u50 50),Z3918⟩⟩,⟨⟨(R u15 Z305 15),Z1205,(R Z2089 u33 33),Z3113⟩,⟨(R Z511 u66 66),(R Z1388 u95 95),Z2243,Z3546⟩,⟨(R Z670 u79 79),(R u98 Z1735 98),(R u63 Z2394 63),Z3799⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),Z2753,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,Z1958,(R (R (R Z2800 u114 114) u117 117) u126 126)⟩,⟨(R u15 Z317 15),Z1218,Z2100,(R Z3121 u123 123)⟩,⟨(R u15 Z519 15),(R (R Z1393 u95 95) u123 123),Z2254,Z3575⟩,⟨Z718,Z1752,(R u63 (R u15 Z2402 15) 63),Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4055,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1088 18),Z2011,(R Z2908 u119 119)⟩,⟨Z387,(R Z1259 u17 17),(R u34 Z2134 34),Z3319⟩,⟨Z558,Z1429,Z2275,Z3632⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1795 u97 97),Z2488,Z3866⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4115,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1132,Z2041,(R u125 Z2955 125)⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),Z2179,Z3424⟩,⟨Z608,(R u125 Z1491 125),Z2330,Z3691⟩,⟨(R Z940 u17 17),(R u98 Z1838 98),(R Z2643 u119 119),Z3901⟩⟩,⟨⟨⟨Z282,Z4139,Z282,Z282⟩,Z1182,Z2060,(R (R Z3012 u114 114) u126 126)⟩,⟨Z486,Z1341,Z2228,Z3493⟩,⟨(R u15 Z634 15),(R (R Z1548 u96 96) u126 126),Z2364,Z3756⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),Z2681,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4030,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1052,(R Z1979 u55 55),Z2872⟩,⟨Z329,(R Z1230 u96 96),(R Z2111 u97 97),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z528,(R u32 Z1400 32),Z2258,Z3589⟩,⟨Z722,(R Z1768 u33 33),(R (R Z2459 u16 16) u64 64),Z3832⟩⟩,⟨⟨⟨Z172,Z4061,Z172,Z172⟩,(R u82 Z1107 82),Z2017,Z2912⟩,⟨Z398,Z1265,(R u98 Z2148 98),Z3325⟩,⟨(R Z563 u79 79),(R Z1441 u96 96),(R Z2297 u61 61),Z3639⟩,⟨(R u18 Z890 18),(R u34 Z1801 34),Z2598,Z3875⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4121,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1154 u31 31) u55 55),Z2045,(R Z2962 u123 123)⟩,⟨(R u65 Z434 65),(R u18 Z1306 18),(R Z2196 u59 59),Z3445⟩,⟨Z613,Z1500,(R u62 Z2335 62),Z3706⟩,⟨Z951,Z1852,Z2652,Z3908⟩⟩,⟨⟨⟨Z289,Z4156,Z289,Z289⟩,(R u32 Z1191 32),Z2070,Z3087⟩,⟨Z492,(R (R Z1364 u31 31) u59 59),Z2232,Z3517⟩,⟨Z652,(R u32 Z1617 32),(R Z2378 u126 126),Z3762⟩,⟨(R u18 Z985 18),(R u34 Z1918 34),Z2692,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4040,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1072 u81 81) u117 117),Z1985,(R (R Z2881 u55 55) u64 64)⟩,⟨Z336,Z1235,(R Z2116 u97 97),(R u62 Z3197 62)⟩,⟨Z532,(R u32 Z1407 32),Z2265,Z3613⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1778,Z2476,Z3849⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4104,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1114 82),Z2025,(R (R Z2934 u59 59) u61 61)⟩,⟨Z402,Z1277,(R u98 Z2157 98),Z3335⟩,⟨(R Z588 u16 16),Z1453,Z2307,Z3651⟩,⟨(R u82 Z907 82),(R u34 Z1812 34),(R (R Z2619 u55 55) u59 59),Z3882⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4128 u53 53) u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1161,Z2052,Z2969⟩,⟨(R u65 Z443 65),(R u82 Z1323 82),Z2211,Z3462⟩,⟨Z617,(R u62 (R u32 Z1504 32) 62),Z2342,Z3722⟩,⟨Z962,(R (R Z1877 u33 33) u53 53),Z2664,Z3914⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4162,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1199 32),Z2083,(R (R Z3094 u59 59) u64 64)⟩,⟨Z504,Z1370,Z2240,Z3540⟩,⟨(R Z666 u79 79),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R u63 Z2388 63),Z3787⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),(R Z2696 u114 114),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4046,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1077 18),(R Z2006 u111 111),Z2898⟩,⟨(R Z348 u79 79),Z1248,(R u34 Z2125 34),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z546,Z1418,Z2269,Z3617⟩,⟨Z814,Z1790,(R (R Z2484 u111 111) u128 128),Z3860⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4110,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1121 82),Z2033,(R u125 Z2944 125)⟩,⟨(R u1 Z411 1),Z1288,(R u98 Z2163 98),Z3385⟩,⟨Z600,(R (R Z1470 u31 31) u61 61),(R u125 Z2319 125),Z3680⟩,⟨Z924,(R u98 Z1827 98),Z2630,Z3886⟩⟩,⟨⟨⟨Z275,Z4135,Z275,Z275⟩,(R Z1178 u119 119),Z2056,(R Z2989 u50 50)⟩,⟨(R u65 Z450 65),(R u82 Z1331 82),(R (R Z2222 u111 111) u123 123),Z3467⟩,⟨(R u15 Z630 15),(R u62 (R u32 Z1515 32) 62),Z2356,Z3735⟩,⟨(R Z967 u81 81),Z1893,(R Z2673 u50 50),Z3923⟩⟩,⟨⟨(R u15 Z308 15),Z1211,Z2091,Z3117⟩,⟨Z512,(R (R Z1389 u95 95) u123 123),Z2247,Z3553⟩,⟨Z671,(R u98 Z1736 98),(R u63 Z2396 63),Z3800⟩,⟨(R u82 Z1010 82),(R u98 Z1948 98),(R u62 Z2767 62),Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
