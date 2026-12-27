import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2404215 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3288719375) (lf 999917328870719638) (lf 3211591)) (node (lf 82209907429036952849072140) (lf 100617327796375) (lf 1585320401323098144) (lf 83572547584016)) (node (lf 972865490711134356) (lf 106115489988768) (lf 1135037413527748780) (lf 12215148598)) (node (lf 1417379) (lf 15906513101) (lf 3227907) (lf 123159664394326))) (node (node (lf 11208302727) (lf 35737416622121) (lf 119311441764505) (lf 3490139)) (node (lf 1812127763) (lf 1531963) (lf 860261) (lf 10200793112)) (node (lf 85231410240267290920763402) (lf 1630279) (lf 203417436438578) (lf 16912769148)) (node (lf 127005338427527) (lf 62128917192777) (lf 3522841) (lf 1876080))) (node (node (lf 5033271307) (lf 864788446912544936) (lf 6241738779) (lf 3244397)) (node (lf 10182981059645553156114) (lf 1548349) (lf 127558852821158) (lf 1335324)) (node (lf 53328528793629) (lf 5436416009) (lf 1693419988130267224) (lf 117659958689846)) (node (lf 1400875) (lf 118211795902611) (lf 3326245) (lf 1400875))) (node (node (lf 1171471) (lf 4094074931) (lf 68725987057741) (lf 3252619)) (node (lf 118207768879251) (lf 139101174472891) (lf 15906463915) (lf 11677319198)) (node (lf 106113677861009) (lf 1663115) (lf 1711436585662906428) (lf 136351925076026)) (node (lf 4094042157) (lf 14564368533) (lf 3522875) (lf 4094042157)))) (node (node (node (lf 1204363) (lf 11142049619144025096206) (lf 48934106603545) (lf 3244363)) (node (lf 97317584773263) (lf 12282282134) (lf 123710025212065) (lf 95667175669776)) (node (lf 1269787) (lf 680003) (lf 201218144911406) (lf 12886237248)) (node (lf 1876137) (lf 14027415695) (lf 3416479) (lf 14362214486))) (node (node (lf 11208417415) (lf 35737416605713) (lf 136903762043081) (lf 3375457)) (node (lf 10134659219) (lf 1414162721943142426) (lf 1908965) (lf 100065759117336)) (node (lf 85837127537679366701088780) (lf 127008023060679) (lf 8121131093) (lf 11677491246)) (node (lf 8486322021408760414342) (lf 15101206733) (lf 3522845) (lf 16913309820))) (node (node (lf 5033385995) (lf 1466419) (lf 190221015138330) (lf 3285391)) (node (lf 17044108140563) (lf 68723839311931) (lf 1908841) (lf 12885426204)) (node (lf 35736342749201) (lf 14027399367) (lf 136905574121688) (lf 126456051843126)) (node (lf 102815948431499) (lf 5973385299) (lf 3211569) (lf 102815948431499))) (node (node (lf 25840603750411) (lf 4094074901) (lf 105181121531399715324264476) (lf 3449251)) (node (lf 118209782145171) (lf 139101174472877) (lf 16845988011) (lf 548894)) (node (lf 105563922038928) (lf 7315497035) (lf 139104664527037) (lf 12885729344)) (node (lf 7315365933) (lf 1761367) (lf 3408193) (lf 7315365933)))) (node (node (node (lf 1006706695) (lf 96218744414351) (lf 66526426882121) (lf 3359063)) (node (lf 6493974569610265067656) (lf 35737953558553) (lf 1013431976714764496) (lf 117657408552976)) (node (lf 2080612379) (lf 11953940565911115726914) (lf 7584161873) (lf 15033720928)) (node (lf 1026919682631073954) (lf 122059750981830) (lf 3547567) (lf 15369764960))) (node (node (lf 84122371432583) (lf 91882494582086001678942224) (lf 123709622493337) (lf 3490145)) (node (lf 12013723795) (lf 103916399583387) (lf 7047274595) (lf 123155503644696)) (node (lf 1288047087694594070) (lf 127008023044231) (lf 139104933028021) (lf 15369355310)) (node (lf 3288670217) (lf 15101206673) (lf 3473695) (lf 16643981424))) (node (node (lf 10403045515) (lf 102816619602099) (lf 8389402717) (lf 3359091)) (node (lf 30238650327059) (lf 35738221912093) (lf 136904835915977) (lf 827420)) (node (lf 35736342732825) (lf 15638077641) (lf 136905574121688) (lf 105565599039546)) (node (lf 11745452171) (lf 5973385237) (lf 3408183) (lf 11745452171))) (node (node (lf 9731956875) (lf 12685058197) (lf 138553499295956) (lf 3219847)) (node (lf 963870386017198226) (lf 1581121) (lf 137454792818858) (lf 1875998)) (node (lf 352291) (lf 5436448781) (lf 1139548161054572732) (lf 136352327729216)) (node (lf 15906218155) (lf 1540278906820018198) (lf 3547567) (lf 15906218155)))) (node (node (node (lf 2617434119) (lf 96768768655502) (lf 66526963769417) (lf 3539287)) (node (lf 1204243) (lf 66524816023605) (lf 1859683) (lf 9664593936)) (node (lf 2080595987) (lf 1745101) (lf 13577312604388730732592) (lf 1335408)) (node (lf 100616656707719) (lf 122059348295822) (lf 3178773) (lf 138553498501216))) (node (node (lf 900812294652502150) (lf 97318524493969) (lf 136904298930329) (lf 3228003)) (node (lf 14161436819) (lf 1126003273486450858) (lf 128108608643239) (lf 136349643374616)) (node (lf 1318945) (lf 5973286983) (lf 1117027413064843444) (lf 138550143057966)) (node (lf 11342766217) (lf 1728595) (lf 3195173) (lf 11342766217))) (node (node (lf 13624369291) (lf 819754100241744018) (lf 8389369933) (lf 3539315)) (node (lf 47830836371463) (lf 68723570745373) (lf 1117020815994978472) (lf 16643981340)) (node (lf 53330676293661) (lf 15638012041) (lf 2072701) (lf 12483076154)) (node (lf 3288703019) (lf 14832804051) (lf 3359035) (lf 3288703019))) (node (node (lf 11745222795) (lf 1396146674501828646) (lf 1843423) (lf 3441021)) (node (lf 84628054252200188107210772) (lf 1441187618644951072) (lf 68727060930605) (lf 16912449566)) (node (lf 1400995) (lf 14027432139) (lf 2048222) (lf 15435874371)) (node (lf 8707709976289488486540) (lf 118211661586583) (lf 3260741) (lf 8707709976289488486540))))) (node (node (node (node (lf 1138823) (lf 3154468903) (lf 1777753) (lf 3342663)) (node (lf 82209907429036952849072136) (lf 100617260679318) (lf 1585320401323032608) (lf 9663905808)) (node (lf 972861642219094152) (lf 12953452704) (lf 925799) (lf 12482723875)) (node (lf 1482915) (lf 15906611405) (lf 3293443) (lf 14362124374))) (node (node (lf 10134610055) (lf 35737416622097) (lf 123709622509769) (lf 3539291)) (node (lf 3422740499) (lf 1414163272303001642) (lf 893029) (lf 10200834072)) (node (lf 10403070090) (lf 12027736542807803314182) (lf 203416228479026) (lf 100067235512366)) (node (lf 127005875298439) (lf 53331750363153) (lf 3244315) (lf 16643981413))) (node (node (lf 1812062219) (lf 797232803100295312) (lf 190221686292554) (lf 3309933)) (node (lf 117110136316053) (lf 35738222026805) (lf 1044962122311188646) (lf 11677319196)) (node (lf 18144022437905) (lf 7047159881) (lf 1693419988130267192) (lf 123157516910646)) (node (lf 10994466657705893576714) (lf 14363033811) (lf 3244331) (lf 10994466657705893576714))) (node (node (lf 17043571204107) (lf 7852171315) (lf 68725987057693) (lf 3375481)) (node (lf 100615582834823) (lf 139100906021045) (lf 16846184651) (lf 12214255646)) (node (lf 123705863905425) (lf 1679437) (lf 1711436585126035516) (lf 138550948364346)) (node (lf 3288702989) (lf 16443482325) (lf 3277117) (lf 3288702989)))) (node (node (node (lf 1335435) (lf 97318524510375) (lf 53332287348809) (lf 3342667)) (node (lf 114910844559503) (lf 100617260679318) (lf 123709890961569) (lf 100065222246416)) (node (lf 17044376608787) (lf 811075) (lf 7584194665) (lf 14362001443)) (node (lf 1482925) (lf 14966988943) (lf 3449251) (lf 136353804124246))) (node (node (lf 13355901063) (lf 35737416572945) (lf 119311441666201) (lf 3408225)) (node (lf 10403094675) (lf 103916399648939) (lf 1941733) (lf 102264782405656)) (node (lf 85837127663781805736280084) (lf 15503909063) (lf 8389566549) (lf 117659421818926)) (node (lf 3288670247) (lf 14027432081) (lf 3359007) (lf 15435956326))) (node (node (lf 5033517067) (lf 3959873587) (lf 1810525) (lf 3309935)) (node (lf 30238650343447) (lf 33539064438813) (lf 66528037642343) (lf 548892)) (node (lf 53328528793617) (lf 14564270279) (lf 16712106216) (lf 12214730806)) (node (lf 12550774955) (lf 6241820755) (lf 3277107) (lf 12550774955))) (node (node (lf 25840603750407) (lf 12685058227) (lf 139103322218709) (lf 3506553)) (node (lf 118209782145159) (lf 864795044787683500) (lf 137454793015498) (lf 14362001438)) (node (lf 123156108083344) (lf 5167996941) (lf 139104664395965) (lf 15369502784)) (node (lf 7315234829) (lf 1540279456911474758) (lf 3440961) (lf 7315234829)))) (node (node (node (lf 2617319431) (lf 792729753094504590) (lf 48934106505241) (lf 3408215)) (node (lf 7674566190327676371080) (lf 66524816023607) (lf 1013431976714764448) (lf 123154966773776)) (node (lf 1946378251) (lf 1679561) (lf 7584161841) (lf 15435874339)) (node (lf 1368103) (lf 114362766901390) (lf 3383707) (lf 126458870415456))) (node (node (lf 92919001391241) (lf 106114751783085) (lf 136903762026649) (lf 3514795)) (node (lf 14161207443) (lf 102816351084699) (lf 57731273482311) (lf 15369175064)) (node (lf 1288047087694594062) (lf 1035945575462789254) (lf 136905641074869) (lf 126455514972206)) (node (lf 3825541129) (lf 123709085556881) (lf 3490079) (lf 16912449648))) (node (node (lf 11476787339) (lf 100617462112403) (lf 6510321693) (lf 3391859)) (node (lf 47830836371475) (lf 68723839311917) (lf 136904835915945) (lf 1875996)) (node (lf 53328528777241) (lf 14027399305) (lf 2072827) (lf 12482797626)) (node (lf 12550758539) (lf 6241820693) (lf 3424567) (lf 12550758539))) (node (node (lf 96216999387271) (lf 16443220149) (lf 138553499295948) (lf 3375485)) (node (lf 963870386017198214) (lf 1441187618913452080) (lf 137454121730218) (lf 15435874334)) (node (lf 417827) (lf 7315628109) (lf 1139548160517701820) (lf 138551351017536)) (node (lf 12685025453) (lf 119311441748119) (lf 3178821) (lf 12685025453)))) (node (node (node (lf 4764917767) (lf 96218677297294) (lf 66526963769369) (lf 3359067)) (node (lf 1543675923) (lf 35737953443865) (lf 13060754226330580041762) (lf 136349106503696)) (node (lf 32437673615371) (lf 1876173) (lf 7852417075) (lf 16643981347)) (node (lf 127005875314855) (lf 1712209) (lf 3277077) (lf 15435874405))) (node (node (lf 1138699) (lf 106114751783057) (lf 136903761928345) (lf 3260771)) (node (lf 7748434236364146507923) (lf 1126003273486450842) (lf 128108608413863) (lf 138548666662936)) (node (lf 18144022470681) (lf 7047028807) (lf 1135041811574325428) (lf 102266795671606)) (node (lf 15637749927) (lf 5839167571) (lf 3227941) (lf 15637749927))) (node (node (lf 42333143965709) (lf 837768498751226002) (lf 6241755165) (lf 3277173)) (node (lf 47832447049751) (lf 95509714816837451367415836) (lf 16846266595) (lf 16912449564)) (node (lf 35736342700049) (lf 1663051) (lf 68727329235005) (lf 15369453626)) (node (lf 4094009387) (lf 16443416787) (lf 3391803) (lf 4094009387))) (node (node (lf 11745222791) (lf 1396146674501828630) (lf 1827031) (lf 3506557)) (node (lf 84628054252200188107210760) (lf 106115557105825) (lf 13429734148748914294828) (lf 11677319203)) (node (lf 1466531) (lf 14832738507) (lf 3162371) (lf 917571)) (node (lf 1433647) (lf 999917878962176198) (lf 3293509) (lf 1433647))))) (node (node (node (node (lf 1204359) (lf 3154468879) (lf 53332287348821) (lf 3162443)) (node (lf 97316511015049) (lf 12282380454) (lf 1585320401054597152) (lf 9663922192)) (node (lf 972865490711134344) (lf 581699) (lf 925743) (lf 12483584058)) (node (lf 1417385) (lf 8707854109071898132620) (lf 3326211) (lf 15369683030))) (node (node (lf 11208351879) (lf 62126769446959) (lf 136904298930391) (lf 3244381)) (node (lf 5570224147) (lf 1414163272303001626) (lf 958565) (lf 10939990040)) (node (lf 102264984453258) (lf 14430052551) (lf 2007157) (lf 102266258800686)) (node (lf 6715398561535624495238) (lf 62128917192721) (lf 3391773) (lf 16644874360))) (node (node (lf 2885804043) (lf 864788446912512144) (lf 190221686292506) (lf 3211631)) (node (lf 116560313360530) (lf 35738222026797) (lf 127558852591782) (lf 12214255644)) (node (lf 35736342749209) (lf 5973286921) (lf 1693419988130136120) (lf 12214640694)) (node (lf 102816082665643) (lf 14228807826) (lf 3326251) (lf 102816082665643))) (node (node (lf 17043571204103) (lf 4094107701) (lf 68725718556701) (lf 3408249)) (node (lf 118207768879239) (lf 139100906021037) (lf 16846184619) (lf 12482723870)) (node (lf 123708011454617) (lf 5436448843) (lf 139105067245757) (lf 117660629778496)) (node (lf 7315267629) (lf 14832803989) (lf 3350935) (lf 7315267629)))) (node (node (node (lf 1335443) (lf 97318524510351) (lf 66526963769431) (lf 3244369)) (node (lf 114910844559497) (lf 35737953558581) (lf 123709890896033) (lf 102264245534736)) (node (lf 17044376608779) (lf 630857) (lf 7584194641) (lf 14362632278)) (node (lf 1876141) (lf 14966939791) (lf 3482023) (lf 138552827412566))) (node (node (lf 13356032135) (lf 62126769446953) (lf 136903762043033) (lf 3440993)) (node (lf 12013707411) (lf 103916399648923) (lf 2007269) (lf 105563317338136)) (node (lf 85837127663781805736280076) (lf 14430036103) (lf 112434676557187076642734132) (lf 123156980039726)) (node (lf 3825541159) (lf 15101206729) (lf 3408159) (lf 136354877866086))) (node (node (lf 9597722763) (lf 3691405331) (lf 6510321749) (lf 3457393)) (node (lf 47830836387863) (lf 68723570860061) (lf 66528037642313) (lf 14362001436)) (node (lf 53330676293663) (lf 15638012103) (lf 16712106200) (lf 136351656640566)) (node (lf 102816082649227) (lf 7852433491) (lf 3309875) (lf 102816082649227))) (node (node (lf 9961448974183116652550) (lf 12148170901) (lf 139103322218701) (lf 3539321)) (node (lf 819738705199775878) (lf 1135011022429913260) (lf 137454793015466) (lf 15033171998)) (node (lf 123158188531864) (lf 6241787981) (lf 1139548161054703836) (lf 126456722931776)) (node (lf 11879686315) (lf 1540279456911474710) (lf 3506497) (lf 11879686315)))) (node (node (node (lf 1543626759) (lf 96768768688294) (lf 66526426882073) (lf 3424599)) (node (lf 7674638256168252850316) (lf 66524279136281) (lf 1013431976714698912) (lf 15369109520)) (node (lf 3959660571) (lf 1745097) (lf 7583965233) (lf 15436374118)) (node (lf 100617059377319) (lf 122059750981774) (lf 3244303) (lf 15033303136))) (node (node (lf 110512261243017) (lf 97318524526737) (lf 136904298930377) (lf 3539297)) (node (lf 12013756563) (lf 138001260109979) (lf 6913024071) (lf 126454038577176)) (node (lf 1288047087694561294) (lf 1646665) (lf 139104664330421) (lf 11677859886)) (node (lf 7046897705) (lf 123709085524113) (lf 3522847) (lf 138555109113976))) (node (node (lf 13624270987) (lf 102816485367955) (lf 8389369941) (lf 3424627)) (node (lf 47832446984211) (lf 68723839311901) (lf 136904835670185) (lf 15435874332)) (node (lf 35736342732817) (lf 15638143177) (lf 16980598971) (lf 117660227125306)) (node (lf 6862972516324592599178) (lf 7852433429) (lf 3506487) (lf 6862972516324592599178))) (node (node (lf 9731956871) (lf 1098981675319574676) (lf 138553297895628) (lf 3391869)) (node (lf 1253401) (lf 1441187618913452064) (lf 1941613) (lf 917534)) (node (lf 811043) (lf 6241755149) (lf 1139544861982818492) (lf 14362001475)) (node (lf 15906250925) (lf 122610110881943) (lf 3195205) (lf 15906250925)))) (node (node (node (lf 4765048839) (lf 1450033) (lf 123709622509781) (lf 3391835)) (node (lf 1812111379) (lf 66524816023593) (lf 126459139874978) (lf 138548129792016)) (node (lf 2080595979) (lf 1876181) (lf 203417436569682) (lf 16644333688)) (node (lf 100617059360903) (lf 62128917192781) (lf 3375385) (lf 15436914790))) (node (node (lf 1006739467) (lf 106114751766673) (lf 8265118743802991411352) (lf 3309923)) (node (lf 1220629) (lf 1126003273486385306) (lf 127008828350631) (lf 245788)) (node (lf 18144022470673) (lf 5973352521) (lf 2039929) (lf 105565330604086)) (node (lf 11879653513) (lf 712787) (lf 3260709) (lf 11879653513))) (node (node (lf 112709673787531) (lf 1482805) (lf 8389369885) (lf 3309941)) (node (lf 47832446984199) (lf 106115557187765) (lf 15906660555) (lf 286750)) (node (lf 53330676293657) (lf 1486229663507824650) (lf 1711436585663037532) (lf 126456320278586)) (node (lf 3020251149) (lf 14832836821) (lf 3440955) (lf 3020251149))) (node (node (lf 783705509597364358) (lf 1396146674501730326) (lf 1843297) (lf 3539325)) (node (lf 119307817394327) (lf 12953551024) (lf 16980484301) (lf 11678277678)) (node (lf 1859747) (lf 15906480331) (lf 3187075) (lf 16643981379)) (node (lf 3288719403) (lf 999917878962176150) (lf 3342661) (lf 3288719403))))) (node (node (node (node (lf 1335431) (lf 3154436111) (lf 66526426882133) (lf 3195211)) (node (lf 114908697059465) (lf 12282380438) (lf 123710025212121) (lf 10939924496)) (node (lf 972865490711117960) (lf 614467) (lf 843823) (lf 12885426211)) (node (lf 1482921) (lf 14966989003) (lf 3350935) (lf 126458199326806))) (node (node (lf 13355835527) (lf 62125695688721) (lf 123709622509721) (lf 3318163)) (node (lf 3422773267) (lf 1414163272302936090) (lf 1876195) (lf 95667712540696)) (node (lf 33537319477275) (lf 15503794375) (lf 8389599349) (lf 105564793733166)) (node (lf 8486285992611741450374) (lf 12396716465226405969936) (lf 3490077) (lf 16912449637))) (node (node (lf 5033287691) (lf 864788446778294416) (lf 190221686226970) (lf 3244399)) (node (lf 1237015) (lf 35738222026781) (lf 127008761233574) (lf 12482723868)) (node (lf 53328528793625) (lf 7047028745) (lf 1693419987324829752) (lf 15369420854)) (node (lf 11745468587) (lf 14363025554) (lf 3522863) (lf 11745468587))) (node (node (lf 25840603766799) (lf 7852204085) (lf 68725718491165) (lf 3424633)) (node (lf 118209782161559) (lf 139101174472885) (lf 15235375275) (lf 12885426206)) (node (lf 123708011454609) (lf 6241755211) (lf 139104664527069) (lf 123158187999296)) (node (lf 4094009357) (lf 16443416725) (lf 3375425) (lf 4094009357)))) (node (node (node (lf 89070240874630) (lf 97318524477583) (lf 53332287348761) (lf 3293521)) (node (lf 114910844690577) (lf 35737953558569) (lf 123709622460577) (lf 105562780467216)) (node (lf 32437673631771) (lf 696397) (lf 7584194609) (lf 15033172003)) (node (lf 1876149) (lf 14966907023) (lf 3514795) (lf 15033213024))) (node (node (lf 7305658333200028598407) (lf 62126769446929) (lf 136904298930389) (lf 3473761)) (node (lf 10403111059) (lf 138001394393267) (lf 1892455) (lf 117657945423896)) (node (lf 18144022454295) (lf 15503777927) (lf 139104933028053) (lf 11677769774)) (node (lf 3825606697) (lf 14027399313) (lf 3440927) (lf 138553901154406))) (node (node (lf 10403029131) (lf 92484965266054652776169490) (lf 6510321741) (lf 3482023)) (node (lf 47832447000599) (lf 68723839311925) (lf 66528037642281) (lf 15033171996)) (node (lf 18143888220177) (lf 14564335817) (lf 16712007896) (lf 138550679928886)) (node (lf 12550791339) (lf 6241853525) (lf 3359031) (lf 12550791339))) (node (node (lf 96216999387275) (lf 16443154611) (lf 123160135106764) (lf 3187075)) (node (lf 963853893275631750) (lf 1135012671898681516) (lf 129757540335786) (lf 827422)) (node (lf 123158188531856) (lf 7315529805) (lf 1139548161054703804) (lf 12885819456)) (node (lf 12684992683) (lf 1540279456911376406) (lf 3522881) (lf 12684992683)))) (node (node (node (lf 2617368583) (lf 96768768688270) (lf 66526963769429) (lf 3490135)) (node (lf 7674638256168252850312) (lf 35737953542169) (lf 1013431976446263456) (lf 126453501706256)) (node (lf 32437673615379) (lf 1876169) (lf 62129454063665) (lf 917539)) (node (lf 127005338443943) (lf 122059750949006) (lf 3457297) (lf 136354475212896))) (node (node (lf 900812294115631238) (lf 106114751783081) (lf 123709622395033) (lf 3162467)) (node (lf 14161240211) (lf 846779546229620890) (lf 128108608643271) (lf 10201464856)) (node (lf 1288046537603203086) (lf 5436416071) (lf 1135043461982748852) (lf 136351119769646)) (node (lf 11879653543) (lf 1008921229187940496) (lf 3178789) (lf 11879653543))) (node (node (lf 11476885643) (lf 102816619585683) (lf 6241820701) (lf 3506547)) (node (lf 30238650327047) (lf 68723570810909) (lf 1049465172316979368) (lf 917532)) (node (lf 53328528777233) (lf 14564270217) (lf 2056379) (lf 123157785346106)) (node (lf 1417261) (lf 14564368595) (lf 3522871) (lf 1417261))) (node (node (lf 11745239183) (lf 1499191) (lf 15101321431) (lf 3416479)) (node (lf 48932092911641) (lf 1441187618913386528) (lf 68727060930637) (lf 16643981342)) (node (lf 1368227) (lf 7315496973) (lf 2056415) (lf 15033172035)) (node (lf 15906349229) (lf 119311441649815) (lf 3227973) (lf 15906349229)))) (node (node (node (lf 10134560903) (lf 35737416622125) (lf 136903762043093) (lf 3440987)) (node (lf 3422724115) (lf 66524816023577) (lf 827491) (lf 10200776728)) (node (lf 3959676955) (lf 125358554317000) (lf 203417436569650) (lf 16912449571)) (node (lf 127005875364007) (lf 53331750395921) (lf 3490073) (lf 917605))) (node (node (lf 2885787659) (lf 106114751733905) (lf 9150593986187708924056) (lf 3342691)) (node (lf 10182981059645284720658) (lf 1126002723126591642) (lf 127558852821190) (lf 286748)) (node (lf 35736342749213) (lf 7047094345) (lf 66528305946681) (lf 12214362166)) (node (lf 15637815465) (lf 5839151123) (lf 3309861) (lf 15637815465))) (node (node (lf 112161729912970) (lf 3825639475) (lf 68725987057749) (lf 3342709)) (node (lf 100615582834835) (lf 106115557187757) (lf 15906660523) (lf 1335326)) (node (lf 53330676293649) (lf 1679563) (lf 1711436585663037500) (lf 12483166266)) (node (lf 7315234859) (lf 16443449557) (lf 3506491) (lf 7315234859))) (node (node (lf 1187857) (lf 1396146124410372118) (lf 1585320401323098192) (lf 3383707)) (node (lf 720660063086346376) (lf 12953551008) (lf 16980484269) (lf 12214255651)) (node (lf 10773348927599370633250) (lf 14832771277) (lf 3195139) (lf 16912449603)) (node (lf 3288719399) (lf 999917878962077846) (lf 3162439) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89e113822f0e4d 0x89c34482250d1d 0x1ede1a7831e844f 0x1ee61cc83490729) (w 0x1cce3d585050e65 0x1eee28185070e69 0x19fc2d547338e66 0x4c43dfc5e70f7b)) (q (w 0x1f0e20d86b48f83 0x4c23e2c7bf05ed 0xeac1ca47c7823e 0x17ba3e5c0770f93) (w 0x1f3617c85ef8b22 0x1f0e3d687c30f25 0x16cc17c858f0bd9 0x1f4608482ba8f9f))) (q (q (w 0x17ac3e9c6690ccd 0x1f5e08f87568fab 0xc7a3ecc34f087d 0x19a431647db8856) (w 0x1f7e0a684848fbb 0x1d72265c4cb0a81 0x1ef431447e1823e 0x176633f85d88fc7)) (q (w 0x1f963d583a50d2d 0x1f9e37a83a50d09 0x13623f4c0670d2d 0x8c1cb47eb8376) (w 0x1fbe1bc87b68fdb 0xebc18f47f1872e 0x16442da43af8756 0x1fce0e7821a8b6b)))) (q (q (q (w 0x38c3fac19d0511 0x1fe622986d68fef 0x1b5a3fdc0db0f8d 0x73c37247fd858e) (w 0x31c14347ff8dc2 0x200e08f81329003 0x1c4026824503f1 0xe62026c05300f2)) (q (w 0x1340c841f98fe2 0x524349404d8016 0xec41cb4245829a 0x201614982788fe3) (w 0x1f42403c2c905e5 0x32c09a47d18582 0x17642f34809828e 0x20361eb87ee9017))) (q (q (w 0x4d2407c19f0981 0x18aa408c2f70f7e 0x3a409c6750cee 0x164c33948158e1a) (w 0x18c63198630902f 0x206e24188198bda 0x12b43d284390aa1 0x162c2e9481d8952)) (q (w 0x16aa40fc27d0ba7 0x1f8c24145ab902e 0x19d433b85e89043 0x186a412c2f71047) (w 0x20a631488278cfe 0x176a415c58f0bbd 0x20b62d685db8cee 0x19ca415c82b0c41))))) (q (q (q (q (w 0x1c84007482f904e 0x1c26384800e9063 0x3a388c711001d 0x161c2fe47058e0a) (w 0xc7a419c5c10622 0x125c236846b075a 0xcac1c848358926 0x11b41d48494906f)) (q (w 0x20d421b8431063e 0x11ac18f483988f2 0x7d4180483b88da 0x20fe1748573107b) (w 0xbda3edc4210fb5 0xea418f48419032 0x211633f85ce9087 0xbda423c7d50a89))) (q (q (w 0x21142f348498bde 0x21362c785d49097 0x213e25584ad0ad9 0x16bc428c6690c29) (w 0x184242ac3ef10a7 0x215e33186118cfe 0x3a42cc5d30b5d 0x16442e347018e02)) (q (w 0x1d04149878a8b8f 0x67c145485b8eca 0x217e125827e90bb 0x1d0c3a0840d0e99) (w 0x218e308862890c3 0x16ca432c6770ce9 0xa4c3cb458f8b1e 0x6422d9c7430ece)))) (q (q (q (w 0x1c3439582dd046e 0x219e0f987550f0a 0x1ce4434c2330321 0x1ce2435c7a90e42) (w 0x642435c86b046e 0xc42386c7850e1a 0x12b42b7486d8be6 0x1c840c8486f8956)) (q (w 0x14143d947218f52 0x1702435c86b10e3 0x86a2c3c17f0b0e 0x14822e0c1cd00f2) (w 0x86a439c5890ca6 0x15542bc487580a2 0x21e623b857890ef 0xae2434c23710d1))) (q (q (w 0x21ee16f82fd03da 0x21f615d80570571 0x21fe17085550579 0x22060bb817b0515) (w 0x220e2ab81cf09e1 0x9fc15285db0ba1 0x221e12582a4910b 0x1872444c4790af1)) (q (w 0x2236309888b8cee 0xef4222488f888a 0x9cc0df81909123 0x224e0f9854d0a9e) (w 0x22560bb817b0509 0x14f421c881d1126 0x224e0b282ff0606 0xe5c1c8805500f9)))))) (q (q (q (q (q (w 0xe441bd831e912f 0x9ac1424899892a 0x22761d488989137 0x22540cf889b10d1) (w 0x22560cf84c490d3 0x1b6a44fc19f0435 0x1ce2450c2c9058e 0x4d2451c6c305aa)) (q (w 0x21d415e48a58f9e 0x3a43ac577039a 0x220400748a78dfa 0x9b613680c49103) (w 0xff2454c1110d9d 0x5dc0d348ab8782 0x22b6137825a834f 0x22be0ca82370431))) (q (q (w 0x22c6379810f0da9 0x94415c48b38eba 0x12b42a548b585ba 0x95c14348b78952) (w 0xde41db48b981be 0x22ee1cb8399069e 0x1cda2c6c58d0c99 0x1e62326c72b081a)) (q (w 0x13c245ec6cf08ba 0x140245fc1ef03ee 0xeda460c4ab0702 0xe5a461c3150632) (w 0x88c17c48c5865e 0x19563348654918f 0x1582334c67f0ca1 0x162433a867f8a4e)))) (q (q (q (w 0x232641182f48b13 0x19dc2e848cb8ac2 0x233e12482b8919b 0x19e2328c8170ca1) (w 0x162e33385610b16 0x1992333c39b072d 0x202c152481790ca 0x234e337857a91a3)) (q (w 0x23560bf80010b6e 0x1512294c5290a89 0x149c37b48d78836 0x236e16082ba91b3) (w 0xda329c6770ca5 0x236437c48dd86ae 0x15f42bd800091b3 0xd261a483328af7))) (q (q (w 0x14822bec02b072d 0xd241ca48df8a4e 0x92c13d43498732 0x179c2c985cf11c3) (w 0x1ae22e7c2c905ea 0xa9a471c2910526 0x16442f048e59016 0x178614a88d68b23)) (q (w 0x12760be84a70939 0x13ca46bc5d90ce5 0xbe2473c05700b2 0xf8c23748e98526) (w 0x23b60e7821691d7 0x23be29282c10ae1 0x148a478c2930dcd 0x212c13d48f38496))))) (q (q (q (q (w 0x15cc139856c9097 0x7bc0f9821691eb 0x23e60db821691ef 0x15c247dc3e30ae5) (w 0x88c34c48fd85c2 0x23fe0fd82250e6a 0xc7a480c2950ee1 0x10041fe8325083a)) (q (w 0x108c19283fe9207 0x241e1958398920b 0xc7a484c2cd0d91 0x62c123490b87ba) (w 0x203640683fe921b 0x243e20e8423063d 0xc7a488c32d0801 0x233430e4913886a))) (q (q (w 0x24561ec831e919b 0x149c48bc4150a89 0x246e1ec83c49233 0x210a48ec1d10435) (w 0x7dc41e43ad875a 0x155c275483d9182 0x1a96352800e9087 0x164e2c986730ac5)) (q (w 0xc4400088d30be5 0xff41ec849291a7 0x125c1bf8492923f 0x248e16f82bc9243) (w 0x15b2419c83302fd 0x454366492587be 0x21064208480924f 0x11c6238831908e5)))) (q (q (q (w 0x1a2a239c3a50909 0xfb2494c72300ce 0x1f8c240492b90a6 0x4c2497c131125b) (w 0x94c1434931819a 0x24d633b85ac9267 0x92c22288cd04f5 0x20b415348cd877a)) (q (w 0x24e60878931126f 0x4d249dc42507f9 0xbd249ec27b10b2 0x211c17a493f85aa) (w 0x110c2c9861a908f 0x186e49a861c8b27 0x187608f84470f8e 0x17cc337860506b9))) (q (q (w 0xeec46945f38622 0x10c418f43bf877e 0x10bc4894605886e 0x9bc13982b89227) (w 0x25063f18484926b 0x43c09849438266 0x1a0409e869e928b 0x11ec1958400928f)) (q (w 0x252e22884469293 0x225a47cc8f90435 0x12024a6c397004a 0x195a4a7c4451052) (w 0x2546310851d0c66 0xd742c285e50c15 0x213430b49538002 0x255616082bc909b))))))) (q (q (q (q (q (q (w 0x4c442cc85904f5 0x18543ee848092af 0xfb442981348c2b 0x25064a081308fbb) (w 0x36c42ac8550261 0x256e0a986c292b3 0x1a9a4aec23f0605 0x114c361495f828e)) (q (w 0x258e0cc828892c3 0xc42061c0c30205 0x59441c45fd8bfa 0x185e319861692cb) (w 0x259e31a85ef127d 0xff22ebc5f10bad 0xe424b4c3fb0056 0xe424b5c3210736))) (q (q (w 0xa924b6c395004e 0xac1cc496f859a 0x19dc33a856292e3 0x25ce0b282fe8ceb) (w 0xcca4bac5d704fd 0x15324b6c39112da 0xa40d34977884a 0x120a4bcc285050e)) (q (w 0x36c098497b9052 0xe0c1c0849092fb 0x260642883ec92ff 0xc424c1c4d30a9d) (w 0xcbc26345f78bee 0x12fc3f584c6930b 0x261e01283968fd7 0x3844afc95f0dc1)))) (q (q (q (w 0x120a37ec6fd001e 0xd7c4b649898c52 0x135a4c5c31f075a 0x47c223498d8376) (w 0x17ee2fd8310931f 0x18824c8c1110d85 0x36c13d46218c66 0x259e4b384809327)) (q (w 0xbf24cac56d0e71 0xf7424b49978582 0xcac1fd4999892a 0x267646b85609337) (w 0xa124cfc109057d 0x24c24d0c2870052 0x2b413649a38276 0x96e0bd825a84db))) (q (q (w 0x14e20d2c1770349 0x12b429d4539895a 0x9660bd82588a77 0x6a20eac17903a9) (w 0x12b429b41a982ee 0x135e25484d68a6f 0x140226cc4a909b1 0x5ec45645018956)) (q (w 0x20de23d8836915b 0xd720e1c1710385 0x1294296435d860e 0x93e0b9824e8a5b) (w 0xc8a27dc4a309f5 0x5d424d4323860a 0x244623d89108937 0x258a482c4771209))))) (q (q (q (q (w 0x11e441a496381c6 0x254e1838952906b 0x22621dfc309077d 0xc4c44e489988f2) (w 0x160e2c18000913b 0x22c2c5850001 0x1604000457f8afe 0x16062db817e8003)) (q (w 0x5fa2dbc5b902fd 0x16f40bf45b98b76 0x5fe2df817e8b77 0xc422dec5f50621) (w 0x191c28443118bf2 0x17d632285088b7f 0x1692284c64b0a11 0x193c2cb45a58cee))) (q (q (w 0x167e319859e8b2f 0x16822d3c6330b4d 0x17c42d445a18be2 0x17c633786368b53) (w 0x181a2fcc66f0bfd 0x19c42bf45ff8ce2 0x16de33885b68aff 0x18e22dec6710b79)) (q (w 0x198400046078cc2 0x16e633085b88003 0x18ea2fbc6610bed 0x19242dd46338c92) (w 0xc4632483108b77 0x160a307c6270c1d 0x189c2fd45838c4e 0x17162f285c48bf7)))) (q (q (q (w 0x3a2c2c5e50b09 0x60c007417782ee 0x5f60be800e8307 0x3a0bcc179001d) (w 0x604007417b82f6 0x179636f800e8303 0x3a313c715001d 0x1b0400746378e32)) (q (w 0x18ee38e800e8c73 0x642007c687001d 0x2c0c84007800e 0x3600681908017) (w 0x64624f830b0935 0x24e224dc4771205 0xc6c44e46458276 0x192619083908c8f))) (q (q (w 0x5ea325c11512dd 0xbd2327c00b000e 0x4543614661858e 0x19c622584450cdf) (w 0x4ca33bc29f127d 0x215c1f646878c36 0x175c13d46c18a8a 0x1c56088897c8dbf)) (q (w 0x161a38cc0d30b09 0x20bc223471d85a6 0x117408a889d8ac6 0x12643f54903859a) (w 0x16ac09949398642 0x87417b45ab8ac6 0xbe43ea854692df 0x3400388a68fab)))))) (q (q (q (q (q (w 0x44449849a58016 0x59435386c3134f 0x10544c049a98272 0xb842b949818b5e) (w 0x3a407588a69357 0x26be0db8284935b 0x194628e86510ab9 0xfb24d8c82f0889)) (q (w 0x3344d9c445111a 0x1b024dac3bd082a 0x186c22246c1819e 0x1a9c0888931136f) (w 0x26e609c81650dc2 0xb3408a89b10ac1 0x26f64cd872a9377 0x26ec4dfc5570e49))) (q (q (w 0x270639b8527077a 0x270e2b082cd137d 0x15dc39989c11379 0x1b0c1ec83dd0896) (w 0xc7c23587391112 0x146c22249bd8e62 0x27162b0864b1383 0x26f24e3c51b0ac1)) (q (w 0xc7c1ee83e30a9a 0xc841f849bd8e62 0x92c4ab49c98732 0xb5441285609397) (w 0x1a9a412c52708ba 0x19f40b185ef0cee 0xb544128561044e 0x4e4293872708ba)))) (q (q (q (w 0x26a406689808cef 0x59435386e1077a 0x26a606783ec9303 0x20024e6c02502ed) (w 0x56c17c49cf8492 0x17bc1d88689044e 0xa7c29385450cda 0xa54360466d8e4e)) (q (w 0xb542c585448d13 0x15122c5c52708ba 0x17bc33182f511de 0x190a360c6190c22) (w 0x7a44e8c4fb0bf6 0xfac25a851c93a7 0x275e02a88a693ab 0x276613d851b0a89))) (q (q (w 0x1ce24edc1431261 0x260433b89dd8aa6 0x1cca4efc7350d86 0x124c4ef872b1336) (w 0x26c44e149df8aee 0x4444ee852708ba 0x254a4d8c6c30dc2 0xee44d849c386d2)) (q (w 0x22244de873713be 0x26ee22e89ba9363 0x13e627c84f71065 0xc0c17f81f30485) (w 0x157c16082fe93bf 0x198c33985410a16 0xfac49c851c93c3 0x149c4f086110cd2))))) (q (q (q (q (w 0x1cc439985530e72 0x277249cc7350e6e 0xef439a89390cda 0x107439584030e6e) (w 0xc7c4d884310d4e 0x22242bb84950e62 0x162c361466d937a 0x260439389dd053e)) (q (w 0x10c439586a70cda 0xc7c4d88403083a 0x162e44487370e62 0x4c2336c3bd0e55) (w 0x14942a649398212 0x19b24d8c5611303 0x14941ed89bb1336 0x19b621786c30a9a))) (q (q (w 0x26f622e81151389 0x15dc4df866d0e65 0x1cc418f888913ba 0x1174222458b8b16) (w 0x149c4ca466d8222 0x9cc29c49958a4a 0x25464a88442937f 0x26fe2b689bf0ae5)) (q (w 0x24924d2c7311349 0x2cc1e2492587ba 0x13ea4e2c3ff07f6 0x155c2bc46418c82) (w 0x27860cd828893bb 0x1bf637e80e512bd 0x257e2b088130901 0x206617a88190901)))) (q (q (q (w 0x13024f1c26f1349 0xffa4f2c4c7069a 0x9ac12c49e78662 0x4c24f4c2bf057a) (w 0x72c15e49eb9042 0x27124f7c2df13db 0x3124f8c3150652 0x2a608281070152)) (q (w 0x170e2dc85c30385 0x204e24188130ac5 0x6924f9c463059a 0x27d626084bf005a) (w 0x15324fbc1a30511 0x107c18f49f98806 0x134425f49fb8852 0x279e07589e693fb))) (q (q (w 0x27fe22f840508fd 0x280621d8433063d 0x1eda501c0cd1281 0x15323dbc3dd06fe) (w 0x22fc2b94a058a76 0x13f418f4a0789fe 0x282e16482f49413 0x152a506c2c905ed)) (q (w 0xb942b94a0f8a62 0xb8c2b84a1189fe 0x2d412c4a138a62 0x285e15c82bd142b) (w 0xa2a50cc3510a9d 0x14cc2a64a1b84ae 0x287e139853a943b 0x162a510c5530af1)))))))) (q (q (q (q (q (q (q (w 0x14ea511c3150632 0x111a512c4d7030e 0x32c0984a279052 0x28ae16f82fc9453) (w 0x1cca324c35b0c91 0x28be1af8a2d906e 0x1b0c4dec2cd1379 0x21942bc85570e4a)) (q (w 0x18a43158591104e 0x28bc1cd847f0c6a 0x28c6201873113f6 0x1574300852b0b79) (w 0x140c286839d0646 0x11fc00d8735066e 0x18ac33983eb07da 0x187c445882710a2))) (q (q (w 0x1ca4397866f088a 0x16f62ab8725077a 0x209c1f586490885 0x16f42bc46498c22) (w 0x16f6518872b0806 0x1cb2337c32b097d 0x16f651087390b7a 0xc7a097c12f0dc1)) (q (w 0xc341914a3186be 0x2842c289530c06 0x111400d80490143 0xc361f683eb0886) (w 0x11fc3148611104e 0x8c4d681a48c07 0x134c1ff8397098e 0x138c1b087330656)))) (q (q (q (w 0x16dc2e441a5945a 0x1fb41ff42318462 0x6942bc45b7865a 0x1c41cc41a58a9e) (w 0x1d403888a68b93 0x110c37e897a8fdb 0x1fb41cc835b06c2 0x27141ff83c11186)) (q (w 0x1cb44cd832b0772 0x16f40d287330736 0x1bf65108738834b 0xe44190812f07e1) (w 0x158c09386c2825f 0x127427541278e72 0x148c131852c92f7 0x26042ae49ad8a3a))) (q (q (w 0x28ce2f98369145b 0x111420584050092 0x209c32488650886 0x1ca439786290c56) (w 0x260428e4a35877a 0x1cd427b8a2c9303 0x64431e85fb146f 0x209c32a86731302)) (q (w 0x12bc394872f0c3e 0x260623f840b13fe 0x17cc3098865146d 0x11141ad8049025e) (w 0x11fc20589810886 0x1ca439789ff0906 0x1942097ca35077a 0x14341d085f70a56))))) (q (q (q (q (w 0x17fc30385f50322 0xd94024835d0c12 0x1ca43978443088a 0x17d62868a2c8a57) (w 0x14ac41386730e6a 0x4be25783bd025e 0x18f42ffc1911359 0x181e18885fb0cb6)) (q (w 0x282097c12f0df9 0x1241f583ed0036 0x102c2028a328143 0x110c22280490142) (w 0x18ac308882710ca 0x1bec394872f0c52 0x1ce425783bd0e5a 0x31c04389c88143))) (q (q (w 0x15341f38101020e 0x49c3398611076e 0x17cc1b18369063e 0x1114353835b0092) (w 0x4e4205840f0886 0x27fc241847f1302 0x1cc439c8a190142 0xef439687290e5e)) (q (w 0x1cac0978a210736 0x1ccc39685bd034a 0x49e20789a8810f 0x20dc2db89d7072d) (w 0x9cc15d412f8656 0x1b822dec26f034b 0xee420080c7026a 0x18a42da88270886)))) (q (q (q (w 0x1a9c4ad84810c6a 0xd6c1af80610fb6 0x1cc41958837072e 0x6c19146098806) (w 0x1bf2328c3ed07d6 0x11fc28885410a4e 0xef432486290cc6 0x100c304872b12b7)) (q (w 0x182604387370e5a 0xcac09780b307fd 0x19344ad412f9336 0x1cb4304812f0e56) (w 0x1572097c0870e6e 0x182629385410a16 0x1bf2186c3bd0619 0x18b443287d30c12))) (q (q (w 0x1cdc201847f0c56 0x254237ec39b0e6a 0xd6c27184dd132a 0xf0424c87ed0732) (w 0x27143f588c307b2 0x266c19589f10772 0x180a4adc7370e62 0x256c395864d077a)) (q (w 0x12bc097839b0dfa 0x21c39686fb0e52 0x2712043c7330e6a 0x25ea097c315064a) (w 0x1822192c35b095e 0x18ac31688650fa6 0x144c17c460388fe 0xc5423746098a8e)))))) (q (q (q (q (q (w 0x157440b85408dfb 0x149c301850d0a22 0x1844413830c8c07 0x146c13d48178c52) (w 0x25ee06d813492b7 0x110a4c0c3bd0c91 0x18441de830d064a 0xe52186c629104e)) (q (w 0xdec485432586b6 0x265603083949217 0x1f224d4c3610729 0xd7c1c847c986be) (w 0x1f363e686349393 0x120248ac37b1229 0x17d42414817902e 0x209c31586730beb))) (q (q (w 0x278a4ebc4431116 0x13cc275828503e2 0x278e2bb84b70976 0x1c9424c84f51085) (w 0x2194401851d0aba 0x18a431585b50cd2 0x1a1c22249ff8c6a 0x120c1ce85f30092)) (q (w 0x278c1c9806113fe 0x260c2a6854f0a4a 0x101420586e10e5e 0x100c32689d706b6) (w 0x1ca437d84af102e 0x1a1e23d872b077a 0x2144432862d0be9 0x14ac24145f58c26)))) (q (q (q (w 0x16b43de888b0c52 0xc841c98061026a 0x1c8c06d85f507e2 0x19344eb835b0d0e) (w 0x1ca425788170806 0x1cac1de86e10df6 0x4742f9452b88f6 0x193405084828beb)) (q (w 0x14ac40b839b0806 0x1bec39487330a06 0x11ec39587390e5a 0x1b0a050c735010e) (w 0x1cb4050852b8282 0xd944a940a18dc2 0x11141b285f48d0f 0x140c40b45f58886))) (q (q (w 0x209c4c8844493af 0x195428186069323 0x120c1ce85f50c3e 0x102c20289910c52) (w 0x1bec394872f13ae 0x14f439a83bd0ab2 0x17d432689d68beb 0x1cac37d87290e6a)) (q (w 0xc3618684808beb 0x1cb4370847b0be9 0x1b8429580a1010e 0x103424240878e5a) (w 0x14ae0d189848143 0x17d60d1832f0989 0x2524326c3d70789 0x1cbe23d85788df7))))) (q (q (q (q (w 0x2cc4cd49918aa6 0x278e195847b07fe 0x25224ffc1b70989 0x1cb205bc0b7015e) (w 0x1faa043c08712c2 0x19424b0c4bf06aa 0x195a2fcc86d0bf2 0x181c2fc8a198c2e)) (q (w 0x28b629285208c0f 0xfb2193c32713f9 0xef41f549fd877a 0x211e29388469467) (w 0xe5c1a5835f0b15 0x288c1d68479072a 0x1f722c5c731010e 0x243a3eec0cd077a))) (q (q (w 0xeb43ee872b145e 0x100c39880871446 0x162e353858b00c2 0x1c92353c32b0e65) (w 0x164444589bd13ba 0x28cc33986190c26 0x1a9c39583bd0c92 0x100c23a86470642)) (q (w 0xeb423c8497092a 0x117439880871446 0x2722353c6c30e72 0xeb423c87330656) (w 0x28be39880871446 0x28d63988087121e 0x1cdc21c858b0dc1 0x19cc45185610a4e)))) (q (q (q (w 0xef44dc86490e4e 0x11e42018a350e56 0x1cc40438a23075a 0x4e4361873908ba) (w 0x28bc23a458b8d4e 0x288c1d6858b0922 0x192604384790e62 0x19c408a882b054d)) (q (w 0x210c27787250382 0x19dc39b854f096e 0x25b41c8897f0e6a 0x124423a837b0626) (w 0x1cc451183ad0b16 0x26e439388a308f2 0x1ce422e86a7077a 0x21c324872b0d86))) (q (q (w 0x162e23c8a20896f 0x1532043c087096e 0x50c3ee44b78a62 0x125421a883a8c93) (w 0x32c49e4671892e 0x1a9e06788cc8cef 0x244a392c24b1109 0x26dc4be47358752)) (q (w 0xf8c50f4737877a 0x18aa39cc54d05fe 0x14ea2c4c4810b12 0x228e2a5888587be) (w 0x2336231815712bd 0x24f61aa81bf09b1 0x5da4b6c1150889 0xffa4bfc0290166))))))) (q (q (q (q (q (q (w 0x114c36249b9865a 0x28be22888169447 0x259a51ac1cd0579 0x118c420496788c6) (w 0xef44a74a3785aa 0x28ee14f874c9473 0x5e251ec1cf057d 0x206c5064a3f80ae)) (q (w 0x70410b481b88a2 0xffc1eb81f89483 0x13e2521c911065a 0xafa266c4cd099e) (w 0x149c3a64a4583a6 0x106c14f8818948f 0x45c08d85849033 0xa6416782f4822f))) (q (q (w 0xbd413385608237 0x23945064267859e 0x4742c148e58592 0x5043624a498232) (w 0xb0c14b82f49497 0x87c110817e852f 0x1f2e1af87ca8443 0x293615e826b057d)) (q (w 0x1d1c006800b0e01 0x113c30885f88e03 0x1d0431483bd089a 0x15e40a5847b08e6) (w 0x1cfc03b86e30d16 0x141439185030e8a 0x113c29e86068bf3 0x1d044df83bd089a)))) (q (q (q (w 0xe5c1c9847b09ba 0x112c3a2873f0bf2 0x12fc3a785530a06 0x11443a585030e92) (w 0xd5419a83150806 0x1d0219ac34f0696 0x1bfc39f8837102e 0x138c2bc45f98e92)) (q (w 0x1a2c0a585f9071a 0x141439186e300ee 0x17e63a484bf0e96 0x1cf4391823b012d) (w 0x52c0a685050d16 0x1d04186874b0272 0x15dc23d84dd0dc6 0x1cfc2fc83970726))) (q (q (w 0xd5c1a784030dfe 0xd2c1aa84bf066a 0x140c3a5430d8e92 0x1a2a186c30d066b) (w 0x1c8c37180770c92 0x7e4030874b0a0a 0x108c23c86a90e82 0xd2c1868743086e)) (q (w 0xc362018747062a 0x1c021abc453129d 0x8ec1814423800e 0x52c39e868b0bf3) (w 0x288c4eb8139029a 0x11ec37187430e82 0x1c8c37f873f08f2 0x181e3a584030a0a))))) (q (q (q (q (w 0x15e2324ca23102d 0x52c51746078c0e 0x107c21787410e86 0x1b8c18f87eb0d16) (w 0x1d3c1af84e300ee 0x15dc2a98391072e 0x14143a487230c0e 0x1cfc3a3874b0a06)) (q (w 0x181e18684030dfe 0x155c380c1cf0579 0x288e2748578937f 0x18642da89a70d89) (w 0x50c06683bd07da 0x107421887410d52 0x100c1d883ad0d16 0x269e37187470c0e))) (q (q (w 0x114408f8a2708fd 0x154c2ab874f0e76 0xe6c201835b0af2 0x141403b8722944f) (w 0x289c1cc874b076e 0x1d0c3718607061a 0x13ca513c319134e 0xcd43a44a4f893a)) (q (w 0xb0432286c494a3 0x140421985710d52 0x6ec0f881c109b2 0x12fc26384eb09e6) (w 0x1d1c30387b7061a 0x19161ef83190dc6 0x8ec31a88490e79 0x292c10b8485043a)))) (q (q (q (w 0x24942b884df0582 0x1d1c3db839b0806 0x20a4222492587be 0x24941db447f88fe) (w 0x191423f84510e9e 0xc641cd830d023e 0xe2c19a8749077a 0x1b8c4d38743070e)) (q (w 0x1d042bb84030c0e 0x140223fca2708f6 0x13cc1db8235124a 0x1cec0e78883042e) (w 0x1d0c371830d08fe 0xe1c2bb8319134e 0xe1e3038a270716 0xe2e39185050e95))) (q (q (w 0x254c2244387870e 0x1d04069847f877a 0x18c03281f908f6 0x200c3e3811f00c2) (w 0x220c2da88270e76 0x11cc39186350c52 0x1d2c34585050296 0x1fbc1b183810756)) (q (w 0x100c37f8747063e 0xe1c3718607061a 0xe62186c9a70e86 0x6a410d438780f2) (w 0x12f4279460791f2 0x9ac2b846458436 0x16444de86c48fdf 0x184c44588650c32)))))) (q (q (q (q (q (w 0x1d2419587411466 0x1d3c18683210806 0xcd42ab873b0aa6 0x14942ba874e924b) (w 0x1474160844b08a2 0x222c32982a7088a 0xef430c86130b22 0x11e43a1811f1466)) (q (w 0x12640e0873b0af2 0xc8427584f11106 0x269e371832b0e82 0x12f42bc838f0435) (w 0xef44474a2789be 0x47c228888f9466 0xc8420184790e86 0x15e4186832b0e82))) (q (q (w 0x289c27981cf0e76 0x1b8c4d384fd0e9e 0x1d2c282872306be 0xc34492840314a2) (w 0x218e43187de8e47 0x1d0c30289a30d51 0x1b14088888f08a6 0x1d0451986190b6a)) (q (w 0x1c8c18683210806 0x1b8c492872f0e8e 0x1c8e1648846861b 0xfaa414c8290885) (w 0x108a492c449111a 0xec424a44238e8e 0x269e03b82189347 0x852513c1bb0351)))) (q (q (q (w 0xb742114a4b832e 0x2d415c4a5385be 0x18a42404a55857a 0x296630889fc94af) (w 0x4440994a5b8c52 0x55e0ab86bc94bb 0x153252fc24b0a3d 0xffa512c54f144a)) (q (w 0x5ea530c3fb12fe 0x20341cb4a638162 0x27a60e689e8901b 0x86a532c19f0511) (w 0xbda533c17902ee 0xffa534c2c702aa 0x29ae196891107ae 0x131a536c3a50d21))) (q (q (w 0xca418f4a6f8656 0x15bc1c1846e8653 0x92c2904a718ae2 0x29d645b87a494e7) (w 0xeda53bc49d09dd 0x19bc3ce437f86fe 0x252253cc4a70952 0x20361958907101a)) (q (w 0x29ee185849f11a9 0x140250fc56b143d 0xe6c1924a7d83ee 0x29fe16a8846864b) (w 0x19c2540c90b0929 0xd341994a838e6a 0x2a1e135825a950b 0x13ca199c34b0665))))) (q (q (q (q (w 0xfb21bec4ed06fa 0x52c3474a8981b6 0x1b5a545c7670dce 0x2a363af86f5021e) (w 0xaf2547c4630901 0x29f61be84ed14fa 0x1a4d5c5551355 0x193a548c2370466)) (q (w 0x1c12549c2370466 0x1c163ad800b000e 0x1c0bc81770429 0x10344a74a958016) (w 0x85402889cc952f 0x3438249cd842e 0x2a6652a89cc8e0b 0xaf254ac00d1529))) (q (q (w 0x2c2f24a999532 0x1bc400686f1000e 0x15bc1f185389537 0x13b254fc573153b) (w 0x343844aa1893a 0x2a8e3b580070016 0xaea552c5271375 0xba553c2bf03de)) (q (w 0xef44dd4aa9865e 0x154c54e8a109557 0x131a508c2e509fe 0xef454b4a9d8642) (w 0x2ab61728a16952f 0x86a29cc8fb0a71 0x13fc27648fb838e 0x2ac62a981c7155f)))) (q (q (q (w 0x2ace0e288f70579 0x1b6a29bc5390a6d 0x224229cc45108a6 0x11743b14ab59116) (w 0x1b6420d869e956f 0x2aee05c825a9573 0x2af63ab84530d8d 0xc7a55fc19d0515)) (q (w 0x11c41c24ac18782 0x124c4908474870b 0x185630a89fc9587 0xada562c2dd05fd) (w 0x8dc00682dd04aa 0xaf2563c20d0466 0x73c279420d841a 0xc4c18a84749593))) (q (q (w 0x22f629c88bc88eb 0x2b2e1d983b5063d 0x298c01180290431 0x2b3e1448285159b) (w 0x152c2a683551319 0xc544c6854e95a3 0xf7e568853b07be 0x9cc49a80570575)) (q (w 0xbf24c6c57704de 0x12e410a4ad385c2 0x14c4171856e95ab 0xf6c1d64ad78aaa) (w 0x2b6e23c89dc95b3 0x120256ec35509b1 0x134c2604adf88a2 0x1a2620a868895c3))))))))) (q (q (q (q (q (q (q (q (w 0xe52571c44b0ae5 0x2b9623c83b100ee 0x100c206854f0ded 0x1d3420a86a895cf) (w 0x103420a86b095d3 0x1ae4207879695d7 0x106c3574aed95d6 0x9bc55d4aef8f02)) (q (w 0x2bc61a884d69577 0x1e2a579c3bd0891 0xa12576caed15de 0x2aec1434af584de) (w 0xbf255dc54d07fa 0x85257bc23305d2 0x8cc54d405380a6 0x2bee1ed83c495f3))) (q (q (w 0xa2414280b104b5 0x2bfe1a9803695fb 0xa12029c0530431 0x148a580cafd055e) (w 0x28661de89fd1432 0x2c0e0df81bb0431 0x2a165428af1072d 0x2bb2514c13b1451)) (q (w 0x298a578c4030a9e 0x2c1615d82bd039a 0x1bb22e2c5c50c15 0x57e122868502be) (w 0x9d2122c90f092d 0x158405e82490a4a 0x176c432812b054a 0x10f205ec2cd0b4a)))) (q (q (q (w 0x287a13ac3130632 0x1dc3f6460b87c6 0x287e2ab89ee8fdb 0x241a509c5551425) (w 0x57c545490788f6 0x2a2e0b0895c82bf 0x266a575caeb15dd 0x34327499b88f6)) (q (w 0x29ae23d8a6a8c9f 0x16da55fc0eb157d 0x11ec09745b788f6 0x281e2a98a06825f) (w 0x28420bac17514f5 0xc643234a118316 0x17ce18385f28c8f 0x2b42406c47b1019))) (q (q (w 0x56451b4a7b916e 0x262e23c898a946f 0x133227cc4a309f1 0x1407944cd8942) (w 0x10a409740f181e2 0x4be23c864681e7 0x2062323c00913d1 0x11ec521481982ba)) (q (w 0x290e47c8a8493d3 0x1b6000859500d9 0x232a2cac75b0e09 0x45451c470585aa) (w 0x12ec5134a8588a6 0xb9c17e4a27805a 0x2bbe489854c95a3 0x69a583c26b050d))))) (q (q (q (q (w 0x29ea584c25b000a 0x2c45434b0b833e 0xa22543c289050a 0xd6c4924b0d9616) (w 0x2732492c3950642 0x279426c4b0f80ae 0x66c57e44d98982 0x2c46139854a93cb)) (q (w 0x2c4e03d80790bc9 0x2c562a5826f050d 0x140258bc2cd0cfd 0x299a1bec4ed06fa) (w 0x2a440058b19801a 0x18ea548c233046e 0x1e94003800b001a 0xc1b083489637))) (q (q (w 0x2c7e4fe8780963b 0x223a590c5270f19 0x73c54c4b2388a6 0x2bc0914b258aae) (w 0x2ca60e38214964f 0x20be336882f0ac1 0xaea451c8a30a9d 0xa1a595c0af0aae)) (q (w 0x155454f4b2d81ce 0x2cbe1de851c953f 0x1ea24dac45d1369 0x5f2598c7a50a4e) (w 0x129c003800b001a 0x2cd60cf84d89667 0x5da59bc2510c9d 0x2cee0058b39801a)))) (q (q (q (w 0x14ea59ec2331455 0x149c3d94b3f87b6 0x2d0e22e86d89683 0xbf22ddc5bb0bc5) (w 0x16409145e3846e 0xe4a5a2ca55057a 0x16125a3c8c1097a 0x120a086c10d0216)) (q (w 0xd842794585874a 0x2d2e43289b09693 0x86a5a6c89f0939 0x8fc59b407380e6) (w 0x2cdc1434b4f847a 0x2d4e014819916a3 0x3ba5aac5550add 0x155c2764b5787ee))) (q (q (w 0x2d6e16082b896b3 0x40a5aec41513f9 0x8c1444b5f81c6 0xd3c2a74b61804a) (w 0x10e4077435186a2 0x94429d4b63884a 0xafc02888f696cb 0x2da60ce821a96cf)) (q (w 0xa1a5b3cb670571 0x2dae12b82b7015e 0x2db61be81f509d9 0xa125b7c0e9050d) (w 0x66c59b4b71833e 0xbf25b9c2870512 0x8dc5254b758556 0x14143ff86e116ef)))))) (q (q (q (q (q (w 0x140c3794b798dea 0x2a6c15086f516f2 0x228a5bcc2df05ba 0x73c5bb4b7b89a6) (w 0x1334208854096fb 0x59418144cd89f2 0x155417182ba96ff 0x2c00686a49703)) (q (w 0x1a9635980070d66 0x6cc1a284051065 0x1f7c241837503ce 0x20404182f705f2) (w 0x1ef42cb85e70c52 0x65414440818b62 0x3400381788107 0x79e12982848367))) (q (q (w 0xd1617085550571 0x2d521bac5070c4d 0x70410a459785c2 0x32c35745b18326) (w 0x141c3d6483381b6 0x3400387109707 0x47c35e4b858016 0x4443634b87822a)) (q (w 0x1b9406687549713 0x3343a04b8b8d56 0x3a5c6c8330d52 0x1e445c2400f8016) (w 0x340038626970b 0xbfa5c7c79d0016 0x36c13e4b9185ce 0x2e560878a289727)))) (q (q (q (w 0xbda557c1cb155d 0x1e542f38b97844a 0x51417a4b998f7a 0x2d4c1444b9b8522) (w 0xdee1bd846e973b 0x1cb45cfc5050f29 0x263459581768e5b 0xa14143802904e6)) (q (w 0x186c3364ba184de 0x88c03388a49747 0x29ce1de8a72974b 0x12044fcc52513f1) (w 0x12a42a44ba78ac2 0x89c3b74ba9895a 0x6f4120422791fe 0x20ba049c0950126))) (q (q (w 0x272a0dec2d508ba 0x4ca417c741171a 0x13ea47fc11f00ce 0xb3c38e4bab8c86) (w 0x118422f85fc859f 0x1186071828888bf 0x2d9a38ec1a11309 0x2c8452f4985839a)) (q (w 0x2d9e03a88c494bf 0x2bf25d6c82305e5 0x11442414baf83ce 0x2ece03c82169763) (w 0x1e225dac0791029 0x2ede20187df0a2a 0x15325dcc8890f01 0x65c5704bbb8872))))) (q (q (q (q (w 0x19062dc864095c3 0x1e225dec10f0d99 0x18fa5dfc7870a06 0x297c00c8191022e) (w 0x19a440288e1054a 0x1c2c3ba88450bb2 0x6612582c90ab2 0xd0c1b9850f13a1)) (q (w 0x19fc2af81e5079e 0x19cc40385450a86 0x2c8400c85e70cc6 0x1e0c3ba878b10b6) (w 0x1d043b282c90ab2 0x45e5de82a48033 0x27e42af463f8bb2 0xbdc28a850f0fbe))) (q (q (w 0x18fc2f386290ce6 0x2ee4164814d0f12 0x1d945df84af0032 0x125a00cc7410496) (w 0x1baa31fc4790762 0x1b3200cc7550032 0x179c17a87df827e 0x92c16481170bb2)) (q (w 0x45e3b286eb0e82 0xe642928a270a95 0x13a43c4850f0abe 0x18410e8219042e) (w 0x179c339880305ee 0xa942ef85d90b1e 0x15dc3ef82c9023e 0x45c42d824b0dd6)))) (q (q (q (w 0x643a087650eaa 0x45e0c9827e8033 0x4cc15380611481 0xa9c2d8827c900b) (w 0x16b42d785db0ba6 0x201e13982ec8b63 0x20162da85911009 0x34406b80470d0d)) (q (w 0x1f1c401894b0906 0x177c2c786210c62 0x1a1e228811f054a 0x1a1c513c2cd0d99) (w 0x1a1e3a0824b0e16 0x254a520cb7f1719 0x11744c7856309ee 0x34406b80630d9a))) (q (q (w 0x188433987c71006 0xa942ef85d90b1e 0x8ec3c48691023e 0x1f1a52fc7410e16) (w 0x1e042ef858f1482 0x92c08f8687054a 0x1bac52f87550e82 0x289c3aa87410496)) (q (w 0x1b32343c0190eaa 0x20b409b4a278282 0x1a4409e86cc9483 0x1bac1818a5f8476) (w 0x6600c86870272 0x2e6a343c3a51761 0x1abc5c682911096 0x35c2bd484b8e82))))))) (q (q (q (q (q (q (w 0x2ee61d486049763 0x26c00a833d11a5 0x15841b8803d07aa 0x4cc09884810906) (w 0x18c4339812d0256 0x177c2ec85a70b1e 0xb340878463054a 0x47c22889ea977b)) (q (w 0xe0e1c18a009783 0x40407f802111b9 0x65c5df48dd84e2 0x2f1628187869787) (w 0x25b25e3c3ad0921 0xf342964bc988a6 0x14b62a98570879b 0x1e024b7c96f0ec9))) (q (q (w 0x2ede5dd854d176e 0x1c340f781f10ae5 0x2f0c10b8bb70a62 0x154c00c878d0432) (w 0xbdc099885b00c2 0x18c400c878d05ea 0x163c2ec85e712de 0x1d0412582a50bbe)) (q (w 0x1d9436682c7021e 0x1d524b7c6eb0eaa 0x1baa5dbc7410496 0xb1c366484b9096) (w 0x25bc3b2884b1797 0x2342425cbb70eaa 0xf42bd48d1821e 0x251409980d101ae)))) (q (q (q (w 0x78c2c0803d821e 0x177c2d3858f025a 0xbd4147828d054a 0x1c2c3c1877505ee) (w 0x43c22587650e82 0x2f2c37586cd11a2 0x1d545db884b0eca 0x78e3b286eb0fbe)) (q (w 0x124c24a84311595 0x64510878c9097 0x179c2ec888691a3 0xdfc1ca496f85ee) (w 0xd6c4c7437f8f72 0xbfc0b286ae8f73 0x29b42414bb7852a 0x20145e18635134e))) (q (q (w 0x1c34087878108a6 0x289c1608ad105d2 0x269e36687890f02 0x1b32536c2fd03c5) (w 0x120431a85b5172a 0x112c3a086af15da 0x133c0ba4bc38f02 0x147c28c80630596)) (q (w 0x19a42c68133110e 0x34406b85b50b22 0x27ac31a86290c5e 0x1b3408784530906) (w 0x8743c083a50dd6 0x1e2c3c4823b0d22 0x15cc27a852504ba 0x15c412582ff0272))))) (q (q (q (q (w 0x8dc386857705ce 0x20ba0bac7410466 0x25cc5db86eb124e 0xb9c17f813902ea) (w 0x1d0411b82330e1a 0x18d42c241758f16 0x43c22988050f12 0xc0c0b086910eaa)) (q (w 0x20ba165c2c1144e 0x43c16586af052a 0x1d045138a6d0d9a 0x1e340f188d102ea) (w 0x1e2c3c087550032 0x16c45ca41758dd6 0x2dfc3578b8d052a 0x133e3a082c10d9a))) (q (q (w 0x5d6468847902e9 0xc3c02d80bf0251 0x15ec2cc898f12a6 0x4cc06880d700c6) (w 0x16a4413810f128a 0x18d431486cd0b6a 0x297c5e1848301ea 0x112c3a0870b0eea)) (q (w 0x8dc119870d04ba 0x1a443c48781074a 0x2fe23c86eb0476 0x2f0c17e82cb0d99) (w 0x23440ba80bf144e 0x1bac3c0875503c6 0x249c26783008253 0x2fc09484890dd6)))) (q (q (q (w 0x1d543c588d102ea 0x14c429640bf83c6 0x8dc119870d05ce 0x644d3878c8253) (w 0x2fc094875503c6 0x1bac0f180190f1a 0x1e3405f812905fa 0x1d520bac1e30032)) (q (w 0xb2e1608741110e 0xb2c2ef858f1729 0x1abc366810f0e82 0x4a4375817516fe) (w 0x1d5400c878d017e 0x2fc09482fd03c6 0x4a60f180190f1a 0x15320bac44b0f71))) (q (q (w 0xdfc2bb856f0706 0x43c099806102ea 0x16d441386cd02d6 0x120c17f86350c52) (w 0x1c341d282e70a62 0x8dc11d82330d22 0x289c3c4844b0f0a 0x21b20bac6eb0f02)) (q (w 0xf4401e8371067a 0x4ac09684810906 0x43c2d3858f0c62 0xf42ef8886807b) (w 0x1dd416086cd021e 0x112c3a0870b0f06 0x4a43758781144e 0x1d540ba82fd0eaa)))))) (q (q (q (q (q (w 0x1e3409481e3017e 0x13542a8403d8032 0xb9c174856b0e1a 0x5d63c2883b086a) (w 0x1e1441d8435096d 0xb2c57b870c8597 0x1e3401e81750bc6 0x4a405f81e30032)) (q (w 0xf628287888033 0x6600c80bf8e56 0x1b32094c1590d99 0x3445d84175977a) (w 0xb2e228856083c7 0x1604180c5f10321 0x147c1e68522861f 0x161c2f8865f0322))) (q (q (w 0x141439543718b02 0x1ac034858286ff 0xf365c686ea8707 0x13c21e8c1671345) (w 0x1f1a21ac1ed03ea 0x140c3c38a65018e 0x1b32267c0190eaa 0x17644138865137a)) (q (w 0x2b3228cc5e70bd2 0x67c532828500a6 0x29ec13783de8a5b 0x15ae4e782a48aa3) (w 0x179c3de85d90f8e 0x2b3a2c6c11f05ee 0x37c40a45a780a6 0x227c5b08bb48b63)))) (q (q (q (w 0x16b42ed82a90382 0x92405884cf023e 0x1e1c5328b710dd6 0x1cac00c87550a06) (w 0x1e04094803d0f12 0x65457e41298eca 0x283410e852c899f 0x1e2428187870a32)) (q (w 0x643b287550f1a 0x4a205fca21017e 0x212a05fc0bf08f2 0x1f7c375412982c6) (w 0x1baa05fc765017e 0x23741414519827e 0x23fa141c26b030e 0xbd2317c451125a))) (q (q (w 0xef446f465f8526 0xaec16088468f73 0x141c40b47df8aee 0x88c474480588a2) (w 0x211e1de8520905f 0xa240e081930411 0xb0408480c7057a 0x16d417b8133026a)) (q (w 0x8262bb85ef0b8e 0x171e37486dd1009 0x110c22280490be5 0x1144241839f077a) (w 0x10343d184050816 0x1202402c6350c46 0x156e2a282f50ab6 0x1ef43e985e70c52))))) (q (q (q (q (w 0x198c2ad484b8b5e 0x175442286310bce 0x162616a85888ab7 0x1c00581770515) (w 0x86a468cb37001a 0x118c2c448dd80f6 0x103414986c50b13 0x249e53f86c491d3)) (q (w 0x2e4c03081930fe5 0x156c425892712f6 0x23a44b386bd081a 0x7bc17748e9881a) (w 0x249e2bb82bb057e 0x151c17c85170f65 0x16bc3de87d30bce 0x36c08881311282))) (q (q (w 0x1d3c36d86f90526 0x23a620688e90a2f 0x120431a85b50e29 0x1ed4231874d131f) (w 0x269e03b88ec9347 0x1ec42f484f90ce9 0x1c6c3be821d05ee 0x13e44d3816e89f3)) (q (w 0x118c3a6828f051a 0x101420587b505aa 0x23a436c86f71346 0x1ef438a44f98272) (w 0x1bdc27c893f0bce 0x23a43da86d90e9a 0x118c4c744f98272 0x1dc4364873d081a)))) (q (q (q (w 0x1d2a33ac6e70ee6 0x1b1451b88e9844a 0x81c09a49a3881a 0x36c425855b1726) (w 0x156e20689a30526 0x1b8c35e829312cd 0x103428b840d0ab6 0x25f408583828a2f)) (q (w 0x18d411085b512f6 0x28dc4b38481051a 0xdbc2b1455b88c6 0x24fc14682210bf6) (w 0x179c31482f70906 0x1c542d687bd10ca 0xb542ad840b080a 0x1b643a686f708c6))) (q (q (w 0x1df43d1871b0f6a 0x19d427c80870a2e 0x140c36b44f98272 0x1bc44f85178daa) (w 0x22e42c48639039a 0x22f4420455b8fee 0x8d459b82b90582 0x86c10b8195043a)) (q (w 0x1ea441881cd00de 0x22e42bb840d0ab6 0x31c49c455b8fee 0xa1c15f87bd0ceb) (w 0x8d417b8b370bce 0x86c10b8195043a 0x18ec16a81cd00de 0x1e943da86d90dee)))))))) (q (q (q (q (q (q (q (w 0x22e42bb87f70ab6 0x18e40e982bc8ab7 0x61c0c2896305de 0x72c59b484b8aee) (w 0x19fc16082bd0576 0x15dc240862b10ca 0x22e442588bd0da6 0x42445e8a389097)) (q (w 0x1034425840d1273 0x8862c182209097 0x162620685891095 0x1a4035810b0441) (w 0xb0409a81311082 0x249c15d80c704ba 0x22fa085c577050e 0x74c15e82ef06c2))) (q (q (w 0x127453e42218aee 0xa2459b81a30396 0x88441880e312c6 0x18d42da810b04a2) (w 0x21c45c85770902 0x1c7c3d487a70efe 0x156c45e86f90db6 0x103449c8589081a)) (q (w 0x38c0e981768217 0x15dc1428287057e 0x68c5c1425d9172 0x18ea2c4c0e30512) (w 0x97412885890442 0x42c2ad80871172 0x804099425d8272 0x17bc2da82f70b13)))) (q (q (q (w 0x4241de866d0c46 0x1b6437b82d504ba 0x156c043810b0f6a 0xb0433f410b8272) (w 0x9763b985770576 0xb5c0da84b1061d 0x151428f854105b2 0x1da412485270cfe)) (q (w 0x219431486690e0e 0x120431687d30c56 0x19d412e42d788c6 0x18d42da82d7050e) (w 0x1034240862b10ca 0x1dc43b986c908c6 0x4e427c810b0dce 0x19a4423410b82de))) (q (q (w 0xb5e3df813284bb 0x10442fe84670cfd 0x43412487df080e 0x2e4c13d80170212) (w 0x2114432897b12fa 0x24fc2f385e90f7a 0x1e3c3a185b301b6 0x1bb43cb87770e1e)) (q (w 0x1e643b386cf05aa 0x38c0e98182821b 0x15dc49382bf050e 0x13343ca42d99172) (w 0x15842af829d08ca 0x198c339893f0236 0x924293825d0bce 0x1ddc38782d904bb))))) (q (q (q (q (w 0x1e643b386cf05aa 0x219445e867e85b3 0xa1c06381310b5a 0x974187c1090f32) (w 0x1b3c16a87770e1e 0x1bb408682d90f32 0x4e408587670f2e 0x16b44328ba68217)) (q (w 0xfc2086c7bd0c52 0x1cca12ec3050612 0x295a16cc983039e 0x25ec16c87bd0806) (w 0x101e18682d8860b 0x102c202839f0bf9 0x120c1b7855c88cb 0x102c202845f0bfa))) (q (q (w 0x119e2e387fe88bf 0x25f2258c2d90806 0x16b227cc0db10b2 0x114439b455b956a) (w 0xb6e2dd82da8ceb 0x15422ddc40305b1 0x31c043828914ca 0x22dc099813100ce)) (q (w 0x1e447c477f8212 0x1f7e03388108f7f 0xef40de89f9129d 0x212e086897d0d8a) (w 0x212c16a87370d89 0x424425c8bd0e6f 0x224242cc10b0272 0x25f42d6888b117a)))) (q (q (q (w 0x1eca49cc1090e9e 0x7cc4e68087044a 0xae416082ef05ee 0x216449c49638aee) (w 0x19cc4d848598272 0x11144a788270806 0x42416a845d077a 0x216437c89398d7a)) (q (w 0x18e242cc10b0272 0x141436b4967839a 0x117c14782ce9347 0x18c4339827b0ac2) (w 0x196432b86690bae 0x694493445f8a42 0x1534292845f0492 0x1afc1de86150806))) (q (q (w 0x4442bb86cb0da2 0x69645e884b01b6 0x692039c1cf00e5 0x117e08588590272) (w 0x1b1423181110e6d 0x42c09c845f0a43 0x1b464f6864e88bf 0x153c29284031199)) (q (w 0x141437a47378a96 0x2a6c25888f89097 0x15dc15080771566 0x4e40b7884b010e) (w 0x15dc13587008963 0x23342bb8a3c919b 0x42c258884b010e 0x1c5222fc45f10b2)))))) (q (q (q (q (q (w 0x1b6c09c81110ab6 0x25ea258c8bd0df2 0x12c43a74859925a 0x1954516445f88be) (w 0x1114201861f0a9a 0x924258c3bd129e 0x23362bb82c10572 0x1b2c35f89a300d9)) (q (w 0x22dc0cf8550934f 0x100c5a585e8939f 0x269c1008a3705ee 0xa244e78087134f) (w 0x31c06c80d3050e 0x233408681310266 0x22f4091803b00ae 0x24e445c807f0212))) (q (q (w 0x259a466c13902de 0x205a49cc8b90fee 0x72c2838b370b76 0x21c35f86cb116e) (w 0xb5415e82bb1272 0xbba2ddc5770582 0x24e415e82bf04a2 0x15dc04387ed1566)) (q (w 0xb62177c9a31172 0x2cdc04188f901fa 0x15dc04387ed1566 0x2d7a49cc8b9116e) (w 0x2d941f3817b0062 0x29724b3c8b90a9a 0x259c20188410402 0x94449c82210272)))) (q (q (q (w 0x4e445e810d02de 0x9cc07e854c8443 0x15dc49382bb050e 0x24e4110884a924f) (w 0x16ec177816f124e 0x233409c88bd02de 0x7344e7821a8443 0x21c404342ef80de)) (q (w 0x16ee45c812305de 0xae407180571061 0x20c645c8577050e 0x1ef449a85e712c5) (w 0x3f415881310a9a 0x4e41438831018e 0x1be408488b90aee 0x8840b785bb0442))) (q (q (w 0x12c608884b08563 0x20c612485bb8db6 0x249c09c86f9117a 0x42c22f82210562) (w 0xac61de866c8443 0x117e38a85ad1116 0x1b9c3b986c90272 0x12c2438c2210e7a)) (q (w 0x118c37381390492 0x432466c7730d92 0x1c24098805716b6 0x249c06380e30212) (w 0x15dc09c88cd050e 0x1b2423186e71172 0x42c11088710ee6 0x21c62e981168443))))) (q (q (q (q (w 0x1e623efc2230fbd 0x4e422fc6cf08be 0x233611087430dda 0x21c3fb82ef0e21) (w 0x1582177c8b9173e 0x16b42928865117a 0x3f408481310a9a 0xbbc1438927018e)) (q (w 0x1b3c16a86ed0272 0x8840b787990ece 0x90a085c8cd0216 0x964110c1870316) (w 0xbbe05a82ad05fa 0x101c34c80670609 0xaac17e81ed0c9e 0x1fa2182c505116e))) (q (q (w 0x434327813516f6 0x248c15e82c105ba 0x1852203c8b70aee 0xc14137854d0806) (w 0xc160438507080e 0x36c203c4b10d89 0x16ec12482ef060a 0x16ba177c249117a)) (q (w 0x48c098887510e2 0x92408480b5055a 0xaf417d8216860b 0xbf23f4c1cf0aee) (w 0x25ec08682c1041a 0x36c18287e900c2 0x4e420385770272 0xbbc45e88310492)))) (q (q (q (w 0x852106c13902c2 0x2d1427842ef8556 0x2a6c0f681f5080f 0x2b9c2a681bf04de) (w 0x20c617e85770806 0x2de441889d70de9 0x83429c86e90dba 0x10344c7420d8272)) (q (w 0x21c63d886d71063 0x120420682b10db1 0x16b43de888b0c52 0x25ec0338682919b) (w 0x16d440249238e2a 0x1ed43de86290902 0x18a4240840d0d36 0x201645e89230f7a))) (q (q (w 0x24a424087e314b9 0x2014493c8610d8a 0x201645e83e9010e 0x4e44bd80610fd1) (w 0x1ed420684808fd3 0x1fa43de88cd0c52 0x4e406d8305117a 0x1fa60888a38860b)) (q (w 0x201418288610d8a 0x58409c83e9117a 0x180c37a4305841a 0x1be437b8539081a) (w 0x90a106c20d060a 0xb0415c82fd05b2 0x100c2bb887b021a 0xb663de86290902))))))) (q (q (q (q (q (q (w 0x21c49185050f66 0x24a416c8a5c860b 0x22f418286c50e9e 0xc160e782b885b3) (w 0x20162bb810d0582 0x20144be81091479 0x1eca494c5770272 0x1a7408889eb074a)) (q (w 0x4e406d89290db6 0x294c182492982c2 0x153c52e80611606 0x1b143a7830d100a) (w 0x22f42bb81391252 0x4e40b0820d05b2 0xc16088889085b3 0x6fc0818359006d))) (q (q (w 0x2b9c00280af0156 0x1ffc2e381230806 0xaec15c82fd00ae 0xa8416c86f916f2) (w 0x8340b085770272 0x1b64206861485b3 0x4e406d88cd0e2a 0x7a41b48640900b)) (q (w 0x158413281b5099a 0x149c2a285410aba 0x21943e983bb1296 0x18ac316894f104e) (w 0x1d3424081110c52 0x1bfc39f88610d8a 0x4e41f488050e8a 0x20c43a741b5917a)))) (q (q (q (w 0x22f40da87b50db6 0x103423341b58272 0x1be45bc86f70572 0xa8410682d9036a) (w 0x1b5a0dac5770272 0x12c4341420d8962 0x924343820c85b3 0x119e28280868777)) (q (w 0x158416082fd1526 0x22e42a68525041a 0x21941288249116e 0x2cda258c3bb0c56) (w 0xa242a581bb13de 0x1dfc25880fd110a 0xb641dd86350b6a 0x15dc09c824904a2))) (q (q (w 0x2a16cc8b702c2 0x6ec0bb83bb931a 0x3f4071854f0a9a 0x15dc143828510f6) (w 0x16ea258c8b71172 0x22f4258824905b2 0x27ba16cc1b50272 0xb6408544b18aee)) (q (w 0x54031871885b3 0x188c2da81330262 0x17f408883bd0cda 0x1df43d1871b0db2) (w 0xe7c1d1840d080a 0x2a52266c4830902 0x21c59e88af1522 0x1cca2ddc06100ce))))) (q (q (q (q (w 0x12c459b8b73032a 0x4cc06381090512 0x18d42da85bb026a 0x1fa2258c251099a) (w 0x1c6634d8683081a 0x18a436988270561 0x22f438c84cd0962 0x1b6c45e87e88563)) (q (w 0xac615887b5081a 0x1b6408888cd0261 0x16ec38c44b1881a 0xb0416e85611662) (w 0x4d409881090576 0x18d431585b510ca 0x31c2bb84b10902 0x12c615888bd050e))) (q (q (w 0x1034266c111125d 0x22f425886db0f6a 0xb641588287018e 0x42c0da81610272) (w 0x12c642586e085b3 0x1b8637882511526 0xaec15c80e3147d 0x2de417e86e1050e)) (q (w 0x6d445c857705b2 0x8dc17742d98216 0x22dc59b81950bc6 0x117c3a142ef967a) (w 0x117e09c82d90dda 0x16b2177c2ef0e59 0x1b8652e83bd10e6 0x16ec17787970a4e)))) (q (q (q (w 0x1e6412882490f22 0x6ec1dd42ef8dda 0x21f21ddc54f0a9a 0xc3c52245bb8aee) (w 0x38c38885bb0582 0x1e5c2bb88b9050e 0x3f407187110776 0xbbc143828510f6)) (q (w 0x1a4c376845f1172 0x58416c87910d9e 0x42e2bb81390216 0xc3216cc4d30989) (w 0x234a177c40310b2 0x182c2a6430f873e 0x117e26987328777 0xd5421e460b8a9e))) (q (q (w 0x1dfe2a6854b07ba 0x85a3f4c4510c29 0x141435b4805846a 0x238c51d86a89063) (w 0x238c48086ac90b3 0x2e3406786a090e7 0x227c043487d87d2 0x8e40ca8218915f)) (q (w 0x6ce00581b28473 0x233625684ab16a9 0x238e08584b71429 0x96413680b10205) (w 0x12dc019854d0a5e 0x15dc46686d084db 0x9b432782e5142a 0x2ea408584b702de)))))) (q (q (q (q (q (w 0x2c8c36246d18806 0x256459186bc9203 0xeac1c983211202 0x5bc5a280711402) (w 0x2d44718123119a 0x15dc08482b3055a 0x193a471c10b0272 0x72c136c4b704da)) (q (w 0x14141064901919a 0x9b65d4826c841b 0x4e410684531345 0x254a106c0870492) (w 0x110c06a80dd0226 0xd8c1de8615129e 0x15dc15e89011402 0x209c37886dd0dc6))) (q (q (w 0x1af422984810c52 0x210411286f481ab 0x114c06a82c101bb 0x238c106816f0d7a) (w 0x1b4408580870272 0x16bc42889fc81ab 0x1c54229892c8227 0x1b9c39e86c9041b)) (q (w 0x1b4406a82258272 0x5fc1c186e081ab 0x9640eb85250132 0x92425b826d0a9a) (w 0x1b3c3bb870f0f1e 0x2642018b1e8133 0x16bc146828f10a2 0x1b3c454871509f2)))) (q (q (q (w 0x1d9c3a180db02de 0x4e412480d50dda 0x266085808708f6 0x40a06ac4d5063d) (w 0x72c0d940338066 0x48c05780ab0066 0x15dc15d82b90b76 0x100c019cba9096e)) (q (w 0x3400581228157 0x2ea425b860b03af 0x28c4421425985ca 0x15a424e84d50707) (w 0x15344c1854f0a5e 0xb9412c82bf0366 0x2ea425b85770156 0x1cfc40b40ab8806))) (q (q (w 0x18d42da897d0dfe 0x112c24e8481095e 0x15dc27e85730706 0x44c4be4259919a) (w 0x9643a1856981b6 0xcc21d84331402 0x15dc15d8109119a 0x372019c0871096)) (q (w 0x23a206ec6bd08a6 0x114c08888410ad2 0x37416080871346 0xb040438139044a) (w 0x1b3c5cc871481bb 0x37437687670e86 0x2ac04380330582 0x4e4085809902de))))) (q (w 0x26622f8b368067 0x101a06ec5050edd 0x5be2bb81cb09fe 0x262112ca090705) (w 0x100c2a788b702de 0x964172809884b3 0x266201854f116e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,564555065922452710034360025104),(12,117660227911766),(25,41376765180736017378829098108780224599),(30,14362001455),(38,584376614398814023617080320139),(41,96768768655499),(54,163421989087055435124835434502),(57,842269348726972551),(64,214768032062890090241803503869556212477074084810858510),(65,100617059377302),(67,1425454),(73,515041091202301341315915432076),(76,626472923738763560387188473945),(80,12987052816778589241376),(84,7969948301930314014856),(85,5132066191267951064171099653808217),(91,127008022683795),(94,8458230324886023307713366859161626),(95,117660630597718),(97,7969952806079227412616),(106,9187528012779088347305),(110,12885426223),(120,117659959230615),(121,16711868617),(133,76170591781472191932211287),(134,86749614598901636551639072),(137,157785824878614),(139,1396207697397170198),(141,11806479223652350337056),(147,12618009843415447429145),(148,8412728729588269785233),(151,123708817064096),(171,53328528785425),(175,123158188392481),(183,1139533313889231021),(186,291302477300238610762291549787091032604703),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(191,14905419600110310195234),(192,95117554827398),(193,99515601338502),(200,23757373539),(210,1544941849577065728466658965533417408808323935247549071391),(211,1035923583082487942),(212,1035927981128999046),(217,1026919682631098536),(218,41875225679155663062622922266316120151),(222,4612208481068501950493),(225,1342097980676988938),(234,837765199746654346),(235,1026919682631073947),(241,117570471175457090184601610),(243,100617462005907),(252,8412715216040072102030),(260,71948988712245071390695617676752183310),(262,29319698144455136666443805),(272,99517682008208),(274,9335079446271116247227),(275,864786795630829615),(280,2271877479334687806636249575604240),(284,824254950418817166),(290,68917073752784360993030304),(295,11289668611578937106450),(301,102266662445202),(302,188022327369750),(307,114859759342597481028821024),(310,626472923480486623157624709265),(314,1008925627905581208),(321,57128497300361709953925264),(331,11806208973589042167833),(344,23021416385296395665489052731914062201060338171935),(357,1711436585662947388),(359,123617277192009961460531234),(363,1445673074652561422),(364,1121523314097201318),(365,2515266397298923014271456770277404),(375,537320986753730234229943689230),(384,26106183779),(386,1558296054443794461),(390,14564114486),(391,136129065361747252246513225262754831613958),(392,14794739153262386675778),(401,1468229558448218118),(402,122055320805451),(403,136904701657289),(404,8523422700980582056135),(409,1035947225669755014),(410,12214657078),(418,1139516821147631786),(420,8486502190684971319430),(424,16711819465),(427,3579064712148986077210),(430,181424519471114),(440,61479310120979652655408114430147624994),(442,1035908187906162735),(445,123160135106763),(446,1135044560218849450),(447,117659422040150),(449,8707890147764991492283),(450,76171034507845108414103692),(451,999910181239644299),(453,12215238710),(470,125359426797777),(471,125358554357905),(477,136904030486717),(479,247614305056154502556540813318),(486,963870386016665623),(488,1013431976714576017),(495,9298280535915968757927),(529,819754099772031030),(538,137452510912685),(559,136904835449001),(560,100616455266439),(562,1010189298781429888547734175761),(563,1425521),(568,16913268957),(569,12987016787981636993041),(570,16913244361),(575,856680804126118004300785467398),(589,8412728725739308417174),(590,1884387),(600,1425438),(603,139104932790453),(613,13872496542763753201752),(614,29319845722898681519382550),(615,837770148085883049),(619,128108541313192),(620,1117019716348870822),(636,26296202859679909463449626),(637,1639371844329504812),(640,138554371571884),(644,222108865839150),(651,1884188),(652,963817603619627037),(656,5050770639266076737139295547293727),(660,1693419986251063352),(661,127008761110663),(662,127005875372207),(667,9224489064268377325748),(668,16912228445),(669,138554908508340),(680,9298280535915968749735),(685,157786093314074),(693,11585379470010715684887),(701,14351864145614343323654),(702,999913476620140679),(703,14499438098204019736582),(704,14315123789751604543522),(705,14942159955973048975366),(706,12987016787981905428497),(707,15089887040847405711394),(708,10551758312384275669018),(709,2072801),(710,55310754594347283441254431),(711,3514655),(712,3547451),(713,4612172457770182328380),(714,837768498281513018),(715,1139544861982597307),(719,3514649),(720,3547417),(722,3416349),(723,100617126535334),(724,3547421),(725,309517654212945806846964482062),(728,64684283546847403920375894),(729,9150593972441799458873),(730,3547423),(731,118761685909639),(732,14647165183078376472610),(733,1004406083547447435),(734,1126034609567867034),(735,217710819328046),(736,102816082608267),(737,247603725590029681966163705866),(738,2711851),(739,37782510927672060481372190),(740,999910181239398539),(743,37781330205429911982964758),(745,3449143),(747,3547447),(748,3383611),(749,3416379),(752,13872496542762679066649),(753,106115489980585),(754,80273610948638),(759,3547457),(760,3187043),(761,3689727158897085054986),(762,127558852468871),(763,14647165200672710262850),(764,106114617442449),(765,14942313105852063088706),(766,15052993570294320398402),(767,921139227927490594241308688466),(769,4612231016111217016920),(770,1026944424662892697),(771,8486322025257252274310),(772,931027628072796158036596424736),(773,136903694598313),(775,3318097),(776,3383639),(778,3579082729849721454614),(779,3514711),(781,2842911),(782,3394534208372723671062),(784,3514715),(787,1035908187906162790),(791,309514329519363418673834614801),(792,3514721),(793,3285347),(795,80273610948720),(796,80273610948636),(797,1116972981198831736),(799,123709554950289),(800,277331515718200797126260490274),(802,75566387031512915113230478),(803,9224214310052397531275),(804,3691651116952316379195664612212768),(805,1414199006430904349),(806,14564352146),(807,1026919683100868776),(808,103375185313602399407587400),(809,3416435),(810,3449203),(815,11806461178467179749408),(816,11806208973589243494429),(819,122059079401553),(820,3383667),(822,1558314196050108445),(823,127558852821207),(824,76473745596118427655340192),(826,37782510923150867661316122),(827,16926990841650492131713038),(831,1711436585998450748),(835,12987070839973862440977),(836,4464634531228745654297),(850,810742502202212376),(851,27808503850348464511860761),(864,6957492967278382196123699555794976),(879,1950089428668399638),(880,35062058727490647163641870),(893,1040450825363832978),(894,123160135041225),(896,1126003273486426266),(898,37783211921949165929889821),(900,864771402066083904),(902,963869287847886934),(904,1008886590141939808),(906,10551929453568162258973),(908,614061784394137472296529682448),(910,127008761045127),(912,1135006073687965820),(913,37783396371375504717447200),(914,2213875031462281166870),(918,15033811040),(919,2048215),(921,1884334),(922,1121521666642092241),(923,75264192123264151119437841),(924,9298280530967361233056),(959,9187577550176570228888),(987,125359158403281),(988,1666400589724704818),(989,1425511),(990,3383583),(991,96218677321867),(992,1445673074652561430),(993,9150621011629736509529),(994,1292568831210160160),(995,1288061931168718870),(996,122059549188238),(997,122059549434001),(998,1589806406348177440),(999,1292568830941724704),(1000,1126002723125698587),(1001,3449209),(1002,36573843362462369216593952),(1003,1008908577555079195),(1004,9150593986187708997784),(1005,1026940026482163865),(1006,3247018787734728941582),(1007,19647258389713345988182033),(1008,1035930175721955355),(1009,2892063),(1010,1035907085978312785),(1011,79171347423262),(1012,4612122915975593197590),(1013,9150625517433353994438),(1014,80274080784430),(1015,9335178535359059763379),(1016,1013431975237787790),(1017,102816082608270),(1018,100617059221639),(1019,100617059246215),(1020,7516987485),(1021,10551929455768729026591),(1022,61577013731387),(1023,94012136865822),(1024,12282380311),(1025,1288061931168718862),(1026,788225053955334286),(1027,1135041808956866732),(1028,10551974489564368805902),(1029,2629947),(1030,1040456872677785742),(1031,1044962122311065775),(1032,19647258394216945615552526),(1033,37782916796576829731733536),(1034,963850593868234838),(1035,252569087859940504999859339296),(1036,4464548965583463874585),(1037,37782510891631169639940128),(1038,125909182128248),(1039,1896046233139855382),(1040,1292586425543950368),(1041,3121473),(1042,4612230989719649124381),(1043,3383643),(1044,194069976989770),(1045,2842939),(1046,2580767),(1047,96718529974000387191210001),(1048,10200932376),(1049,963853886832238615),(1050,1139536065151565984),(1051,127008023118026),(1052,1139536065151107225),(1053,1139536065151606984),(1054,1135037412252590240),(1055,9335178522163108225184),(1056,29319845722916825407553568),(1058,3383607),(1059,203417436479538),(1060,1950094376806252576),(1061,385054),(1062,2810167),(1063,139105000005852),(1064,3449175),(1065,2810143),(1066,26599578080260235488083990),(1067,3088727),(1068,1116992773347090489),(1069,9150548936445525671993),(1070,1040432131183337622),(1071,1396148323769171990),(1072,9150593984536427307062),(1073,12654903332112488210463),(1074,3416445),(1075,64684652643872754857623598),(1076,69823878667341090608521391),(1077,1135013221050491004),(1078,14315123807345938333762),(1079,139105000005820),(1080,614052112987580555264675545119),(1081,1116998270905163831),(1082,8228094636420488282251),(1083,16980361403),(1084,16779059415),(1085,1126006022265520301),(1086,819738700904062999),(1087,1139516821147566234),(1088,824241204979908742),(1089,129755929600175),(1090,138554908549300),(1091,1414163272303042586),(1092,2048225),(1093,3416411),(1094,2842967),(1095,414379550068752410),(1096,190221686333466),(1097,1121520015226888345),(1098,1044962120432017583),(1099,8191291226312863252614),(1100,68917073707744515891708064),(1101,103916131229862),(1102,4612172457769645342746),(1103,1040432130981970062),(1104,138542827675707),(1105,138555177107636),(1106,19647110820264355939139598),(1107,783706608773414958),(1108,123151745015835),(1109,8191327264458348347539),(1110,134702658117778),(1111,1040432130646196270),(1112,126450682781723),(1113,126456320278555),(1114,9224241334399477915818),(1115,2040037),(1116,102816619372691),(1117,8265141263449455722638),(1118,16913268829),(1119,137452511010989),(1120,138554371612844),(1121,123159598211216),(1122,1040453573673074823),(1123,11806208971939372072977),(1124,1715907196183052320),(1125,37783211921949166198521888),(1126,139103590383803),(1127,1126003273486385203),(1128,68915671624575129729958038),(1129,2028448957264014187361744988487686),(1130,2028404384168011861222355525255174),(1131,3121467),(1132,138555109056542),(1133,1126002723126460477),(1134,96218677297287),(1135,1666400589724663858),(1136,1396148323836420118),(1138,37781330205425513064038426),(1139,137454121345163),(1141,134705208598732),(1142,102816149790862),(1143,1139548159443116093),(1144,864757652734271518),(1145,1666385743700254775),(1146,1139548160517701813),(1147,103915594293390),(1148,96218677321870),(1149,96218878623886),(1150,9335178535359059861691),(1151,10551803348380549373969),(1153,563009332015751197),(1154,123709488177302),(1155,127008023068814),(1156,864759852227338299),(1157,1026942225639629000),(1158,864790646137094288),(1159,1026944424662982860),(1160,118211594076295),(1161,1121521666642092236),(1162,1026942225236975816),(1163,13872496542762007986201),(1164,13872514559909296537625),(1165,14832787602),(1166,96218408665227),(1167,68010268680587349425651862),(1168,1013431976446238880),(1169,86443509156582621647732767),(1170,549708248927772503640134795290),(1171,337597330710339251349452518744119436378143),(1173,1292581477406097430),(1174,1292586425544015904),(1176,10551929440923711389721),(1177,100617461874835),(1178,1126034609567867050),(1179,1292566082363932698),(1181,9187491980683735875734),(1182,136355079987377),(1183,11806479192865420607517),(1184,29319698112917294823981078),(1185,29319698112917294823981070),(1186,10551803340134145040406),(1187,684626310412361752),(1188,127008023134358),(1190,8191291226312863441040),(1191,3579082729849385910298),(1192,522471439019425866),(1193,2804242887868810346502),(1194,1126002722589589565),(1195,16926990841650492131721238),(1197,11437508292489815449622),(1198,106114214789265),(1199,37783211944482009621430304),(1200,9150625517433354133702),(1202,1139536065151377561),(1204,999917878962176135),(1205,122059347337287),(1206,1558296054108479517),(1207,19647258443769187041280026),(1208,999910178085257351),(1209,123708011675801),(1210,1950088878576943126),(1211,136905574064343),(1212,1035928531555958952),(1213,10551929453568162258958),(1214,10551929453568162258970),(1215,116009685147786),(1216,15238010518356749910103),(1217,136904701575337),(1218,9224214307853374431371),(1219,999913479774462087),(1220,1855536378965262368),(1221,8486529218330855375048),(1224,2072791),(1225,11437373169657520209951),(1226,122059750981647),(1227,12953452605),(1228,1013431976244936864),(1229,127008090284242),(1230,1418702609883824188),(1231,1126002723126591515),(1232,12282380423),(1233,385052),(1234,810743601982406702),(1235,22746013159581930634272032795998812836468698988550),(1236,122059750490251),(1237,1139540462862344379),(1238,112443752373287389384835154),(1239,100617260769449),(1240,14020647011082119643196),(1241,3394597274164025049110),(1242,37783396366853211378892825),(1243,157786093273114),(1244,999917878961684615),(1245,563013730599133213),(1246,14021083914122044071965),(1247,103366643802266),(1248,1558309798674849818),(1249,4021727996733640753158),(1250,999917878962192582),(1251,14020088496555785945139),(1252,122059751006406),(1253,17833722122367609568706582),(1254,792729753094414482),(1256,277331515718236839119298248748),(1257,277331515718236839119298248765),(1258,111838256409773803523727442),(1260,931024605758134528723592339478),(1261,10551929440373620023313),(1262,1818811),(1263,869290396869722256),(1264,127005875314838),(1265,127008090284179),(1266,1040433780786364585),(1267,8523395679932774801543),(1268,1026938922607952007),(1269,29319845686869884500394006),(1272,1040453574210543817),(1273,37782916796570231252451357),(1274,8560329705972183711912),(1275,127005875159175),(1277,1121521666105204940),(1278,188022394642454),(1279,1044962120431968425),(1280,1121521666105114777),(1281,240186967199489069562191888409),(1282,1135044009792274612),(1283,139102986518701),(1285,11806479192865622130720),(1286,11806479192865622065184),(1287,139104932921525),(1288,139104865444013),(1289,1139547609687875765),(1291,9224218816401273946282),(1292,441401147832811542),(1293,842273746773524627),(1294,136903694917813),(1295,106115422855322),(1296,2072798),(1297,14899830955),(1298,9298280535915163713736),(1300,10551785325185745502233),(1301,106115422879917),(1303,309515841008809956668782952480),(1305,188022394642502),(1306,9224218816400803971211),(1308,3579082729849721454618),(1310,1126002723126632602),(1312,1418650926796947470),(1313,576949579732933284546512797830),(1315,1116992771535577142),(1316,14942159955973921529862),(1317,1040428282691272873),(1318,1126002723327918234),(1319,137454390165674),(1320,15436529718),(1322,1126003273486385299),(1324,227055057428502),(1325,194069708595222),(1326,1288047087694618638),(1328,8191327264457341853834),(1329,98416425255046),(1330,127005875363990),(1331,788210208669253766),(1332,11806208973588706598929),(1333,118211795402887),(1335,127008761372838),(1336,9335178535359328452796),(1337,1666395639640449079),(1338,1876088),(1339,129757808771242),(1340,15369691238),(1341,136905574105255),(1342,9298285037313821327514),(1344,564568668182818492454092210336),(1345,76473745596118427655413920),(1346,3579064714899577110557),(1347,103916332572838),(1348,12617969311018801094687),(1349,106114214731921),(1350,12483166235),(1351,12987070831177165439005),(1353,68915892971992665942253714),(1354,8412526042313250930856),(1355,4464548965584940040218),(1356,9224218816400871252138),(1357,98967590600734),(1358,127008760971335),(1359,9335169523759611076788),(1360,137454793048234),(1361,864790096045736000),(1362,563016479378202653),(1363,1126002723126616218),(1364,8523143442064859005063),(1365,563013730934677533),(1366,76473782304935348033396906),(1367,1139548159846342829),(1368,139103388950701),(1369,9224214306203972616334),(1371,1135009366920347677),(1372,1116976276981882908),(1373,75263823598275122662138006),(1374,123157785321530),(1375,968374537145409671),(1376,8412683687543608770707),(1377,9298172445126060310688),(1378,106115422920864),(1379,564558995484809328130700501135),(1380,1126024165214085295),(1381,1026944424327389329),(1384,139101174407344),(1385,139101174456496),(1386,8597223194668955984042),(1387,1139547610761617589),(1388,1103507268132561105),(1389,1843387),(1390,136355079987368),(1391,1585335794821431328),(1392,1121523315976298665),(1393,1139548160517439581),(1394,123708615549073),(1396,9150404799260976144438),(1397,1008923974476701785),(1398,1117015867252736089),(1399,1121530462936506572),(1400,1044958273214808153),(1401,190221350682650),(1402,134702456807590),(1403,139101174358189),(1404,7121253957703338098718),(1405,16443400338),(1406,102266863780006),(1407,941344690761965702),(1408,1130507422601216166),(1410,75564800543955386132258950),(1411,103916131229846),(1412,69520097627382948394500263),(1413,1121530459916198055),(1414,1121530459916198038),(1415,792729752087707787),(1416,136904768463029),(1417,96217066496030),(1418,1121523862846480534),(1419,14020088512499308519453),(1420,564555066033151200969620537478),(1421,1116991675178483832),(1422,1035949974448357515),(1423,12618581870388051640342),(1424,1135024761962668118),(1426,103366643810479),(1427,10403111050),(1428,96768768712870),(1429,846779546229465235),(1430,118209782366361),(1431,203417436569687),(1433,124806650757288),(1434,9150625516330956480680),(1435,8412557571359201657000),(1436,68915413320611904489603206),(1437,8412526040113757872262),(1438,106115422871725),(1439,138554908500148),(1440,138546586230896),(1441,136347831435357),(1442,1126011519890841770),(1443,623993417178062015559204397198),(1444,137454121468043),(1446,1022417732472488078),(1447,68915893003520062491336849),(1448,8412557571358731862166),(1449,8412557571358731853959),(1451,8006783227888810475654),(1452,129757540212906),(1454,1540297598852866070),(1456,12282093703),(1457,9187491977930661314694),(1459,1040453573673099399),(1460,824254950485901447),(1461,846779546565165203),(1462,1135044560218890410),(1463,118209782366355),(1464,127005875388591),(1465,8523422685585472848022),(1466,869297544433631403),(1467,1040437628540108969),(1468,106115557187614),(1469,1135044010798645417),(1470,1040437629345456297),(1472,1139513522210095258),(1474,1008905284121591904),(1475,483355),(1476,102258473951259),(1477,963872585039691799),(1478,963870386016215063),(1479,1035926881885814886),(1480,139101174407328),(1481,11437373169657520111647),(1483,11806425149670160719904),(1485,11806208974138932191257),(1486,8412557571358731714695),(1487,15033172015),(1488,1103504516803125429),(1489,1292601818035249181),(1490,19647110815760756311769105),(1493,1819515829424324652),(1494,1715907196183052336),(1495,102266863665299),(1497,96768768688267),(1500,1026944424662933657),(1501,136905574064281),(1502,20771215915279992755492794126762762269),(1503,15436791894),(1504,37782510891627869292978198),(1506,126458199416918),(1507,8412728729588270301396),(1508,1558298802887548957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404215,get4 s2404215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260c26a849d0449 0x1534297854f116e 0x5be172816e844b 0x89645b8225166e) (w 0x12741c184fd1401 0x10cc21d88b716e6 0x89407e816f044a 0x2a112c0330216)) (q (w 0x6ec0bb85bb05ca 0x268407e84b70a9e 0x22e41128287050a 0xce0858033116e) (w 0x89617282e31709 0x21c12cc47b0079 0xc8a019c0330707 0x114c18243238c02))) (q (q (w 0xa64168817e860b 0x8320bfc2f7053a 0x88c1044407881a 0x10ee1b084f08413) (w 0x1c5c3bd8453102d 0x15a63d8840d0dae 0x28ca368c5050a0e 0x4e436848438642)) (q (w 0x21c2019c033010e 0x1b4636b874b08a6 0x192637f873f0c91 0x1414438c6d10de9) (w 0x74c21d48e3810e 0x114c266443b8aee 0x21c0198b9e899b 0x105c20c830e8067)))) (q (q (q (w 0x4cc2408483023a 0x35c06887bd0c62 0x20bc5d285e70bda 0xcc01e40d780ce) (w 0x1a2a019c47b010e 0xa12187c69b0526 0x1c005882f82ee 0x22dc0718b9c91d3)) (q (w 0x11be237884e9203 0x213e2bb831b063a 0x1ecc494c2d50219 0x114437c492f94ba) (w 0x1b5c16a87b29273 0x256602881229297 0x35a4b1c1110dad 0x75c15f40d78526))) (q (q (w 0xaa20ebc5770366 0x36c125827f0406 0xa9c0fe82f692cf 0x16b43de85db0bce) (w 0x176c2e9896683fb 0x47c3fd85ad0b5e 0x21c282875f0e96 0x4e44258967817e)) (q (w 0x171a4c6c033010e 0x171e37b86f9081a 0x1d7a2c4c1fd0b11 0xcc043898f8a0a) (w 0x1ff42c4858c8067 0x16260438505023e 0x43412488011289 0x263409c8588939f))))) (q (q (q (q (w 0xce043884b0066 0x26f24c6c5070f25 0x81447249d790ca 0x47c0fe88030402) (w 0x12842a048e58592 0x114c35e49ed894a 0x37606e808693df 0x236a019c47b0066)) (q (w 0x179c13f82f70492 0x15dc2d787bd0ba6 0x53433a87b291b7 0x19d408481a48ceb) (w 0x14140a687b30a42 0x7c0628100834b 0x2a41ac8037000a 0x12dc2a7854d0a5e))) (q (q (w 0x83436b401f8c16 0x2972062c403061a 0x36c2f386c50f7a 0x19c0a68ba5118e) (w 0x694062801e86b3 0x21c0a680330a0a 0x114c49340c58706 0x161c23241a58d8a)) (q (w 0x1b641688081041a 0x1f7c3be87a30e36 0x248c149828f051a 0x88c0a6835901b6) (w 0x114c06b408180ce 0x1e0c385878b0d9a 0x2060a680810eea 0x1a4434d84070d05)))) (q (q (q (w 0x21c06281a50102 0x1b2c4e84081829a 0x158425181e905aa 0x15343d985250aba) (w 0x100c2058405073e 0x31629c84810906 0x7c20187f90901 0x5340438505018a)) (q (w 0x19c104867d0c6a 0x1e32062c14d010e 0x12044948403003e 0x314366845314ba) (w 0x21c03382090c6a 0xc144d1401f829a 0x53403382090c46 0x5fc46340c5810e))) (q (q (w 0x105c1cf85e70bf6 0x120424187bd0832 0x1e2c366845314ba 0x3143ba87830e16) (w 0x19c1048635003e 0x7e0a680870446 0x21c00f85050d31 0x190a00fc0330102)) (q (w 0xdbc27d83a70c1e 0x43443282d30aba 0xdbc4e940818b5a 0xefa062c55d0ac2) (w 0x1114223817306ca 0x222c2e9810904fe 0x35e2d685af11b6 0x25ec3de80811311)))))) (q (q (q (q (q (w 0x5342a6874b0a4a 0x5ce4ba86188103 0x8344f5840b01ad 0x258c3cf84530e2a) (w 0x81c06d814d0dae 0x1a403585050402 0x9b405540d7810e 0x35c1c540ab8806)) (q (w 0x1204205808081af 0x53429c87b305de 0x206043850500fe 0x1b5c106816f0155) (w 0x18a404385050102 0x35c0a6897b0f7a 0x21c01e838b003e 0x16bc0ff881e8103))) (q (q (w 0x312055c135114a 0x53447140c59642 0x2060438081007a 0x35e0388b610c6d) (w 0x4344d380d30261 0x5344b1894b0f66 0x1a403585390a0a 0x24bc36b417f80fe)) (q (w 0x141429c817f029a 0xe6c06389ea82ff 0x1ccc0b7809316e6 0x22dc0198123009e) (w 0x22e4043850501ae 0x133404c82be8067 0x2dcc31b80c703a6 0x15dc399816f1202)))) (q (q (q (w 0x141436b88b71172 0x4442298033010e 0x141401e817f0dae 0x7c040814d010e) (w 0x1d40d18aa8803f 0x962019c03101c6 0x13e28285070ad2 0x2060058b371701)) (q (w 0x13e0a6804f010d 0x13a049c64f03ad 0x34007401f803e 0x9bc327400f800e) (w 0x26647287b2809f 0x153206bc11f0e75 0x6ec57e417f8a5e 0x193c47441a58a9e))) (q (q (w 0x7fe0bd882e83af 0x82600f814d12cd 0x5340438589131d 0xe9a00fc01f0412) (w 0xcdc22785f70c1a 0xfb41f784810796 0x214431489ed04ba 0x25042d787bd0fa6)) (q (w 0x82608f840d0f8e 0x12c4396847b003d 0x42d18120803f 0x4862928a728003) (w 0x2c003800d0c6d 0x92c1de852284b3 0x1532168c49904db 0x212432c41218242))))) (q (q (q (q (w 0xc160fb84ec85a7 0xcde3b685070e4d 0x2a721acc577155d 0x16d409b436f8326) (w 0x50436443838cb2 0x7e00f80dc873f 0x6ca06ec4031085 0x50436343a783da)) (q (w 0xafc16f81b2877f 0x4ca1e5c5770576 0x208452e43ef821e 0x52c341440788a6) (w 0x340eb44658282 0x11940ab868483af 0x11960a0894482af 0x13ee31385030c6d))) (q (q (w 0x832290c13d0d9d 0x141431b420d8282 0x213c0058007001a 0x7c04382e905ce) (w 0x15bc1af88ea8ad3 0x90c0fa84350ae6 0x15dc17f82fd02c2 0x15a600f85690b13)) (q (w 0xb34232810d0da1 0x1bd43d980db0282 0x1e543af874b0dae 0x642b488bd0a0a) (w 0x1622232c08708f6 0x1626232801f05c2 0xc0c17f81f30125 0x101a2d1c8b7158a)))) (q (q (q (w 0x1bac3c483a500ce 0x42c306c6910d9a 0x1b42307c13902c2 0x6d436b85a30282) (w 0x11ec28286f50f12 0x1624232801f010e 0xbba0dac087173e 0x182c34c87f900ce)) (q (w 0x55c23d884b007a 0xbbe04385051516 0x1414545815710e1 0x7c0da82ef010e) (w 0x21c23d85050f12 0xbb20dac087173e 0x42e18182fd0216 0x1ec2177c60d0e55))) (q (q (w 0x1334201840d0c16 0x1bd436b89e1018e 0x2a2c0ab85050e66 0x119600f81b50ad2) (w 0x21a2adc55b14b9 0x2a2c0ab82ef08ca 0x1cb400f847b0ad2 0x11ec2e386ea85df)) (q (w 0x1b64206862e88cb 0x156a2b4c6db0d8e 0x1c6403385690222 0x106443280c48ab7) (w 0x18bc20385ad082e 0x1d543c5806711fe 0x1e343ba87830d22 0x105e0ab855b0d9a))))))) (q (q (q (q (q (q (w 0x111424083c90189 0xe8c44588650c52 0x4cc20385ad0f7a 0x1dd43c686cd0222) (w 0x316033878b0f06 0x212c1d1c1411345 0x2ef416689ce8833 0x1e7c3bd86d70ebe)) (q (w 0x106428287b30e2e 0xbbc0da88bd1096 0x106430785a28833 0x106600f847b05de) (w 0x8240eb80c7160d 0x1e843af87b1047a 0x584282830305fe 0xe8c01e855b00fe))) (q (q (w 0x11ec0da88bd1096 0x82620c82ef003e 0x75c20cc5050f41 0xc0c56289df047a) (w 0x6d423d82090c1e 0xbfa104c2ef003e 0x153c14482c101fa 0x42c0df81b70e6e)) (q (w 0x1be434284650d7a 0x6140c3847b0dd6 0x228a232ca8b02ae 0xbb22adc187037e) (w 0x156c17e83030c1e 0x105a2b4c185030e 0x6dc14282b10a0a 0x22f40c281870216)))) (q (q (q (w 0x15a42328a8b02ae 0xe94062410b88f6 0x1b343488067080e 0x55c23285690216) (w 0x11ec1048a8b117a 0x7e177801f036a 0x16b42ed888b13ad 0x19c09e8a5d018b)) (q (w 0x21c00f8b9e8217 0x6d63bf8570803f 0x8260a681470d59 0x5760a6815d0d41) (w 0xac60a381410d3d 0x1a84177c1530d79 0x33426642b18562 0x7c35b87890dae))) (q (q (w 0x103c282847d03f6 0x7c425803d0d6e 0x11f4282847b03f6 0x11f40fd801f0562) (w 0x105e03387dc880f 0xd1212cc7a104b1 0x1a5400743458366 0x119623d878c801f)) (q (w 0x1ed22b4c47b0ea9 0x2bb22c4c6bb0836 0x103c3c645a388f6 0x42450f45c78d76) (w 0x18364de86bc8c17 0x1ad2307cb730aa1 0x54c36b4627881e 0x2c842b041538d6e))))) (q (q (q (q (w 0x1f1a317c78d0f16 0x193a321c451125a 0x14e440b467594ea 0x185234ac77b0e2e) (w 0x51c34a45398a72 0x1a562828507081e 0x27f4368c8530f8d 0x1cae2038a208e33)) (q (w 0x1a562038a210d29 0x1ebc3898779145d 0x1f7e20389dc8e6f 0x207e28287e90f65) (w 0x1dd43c181750ea9 0x5aa0bac78d0e16 0xbb417f82fd047e 0x135a410c185030e))) (q (q (w 0x10a62a6854b0852 0x1a32421c11f0ec5 0x4d40988067023e 0x10fe18c843e9093) (w 0x21c607480eb02f9 0x120457884bb0721 0x1ef430e862906b6 0x2f043e384510736)) (q (w 0x22e623e878d0eaa 0x1c4463c16b13bd 0x2dbc0bb8361120e 0x3d4203847d1172) (w 0x25e41428695028e 0x1c448348b983f6 0xa1401488b891b7 0x23c1c248b9818e)))) (q (q (q (w 0x138c26d88c700ba 0x22dc263818313f6 0xfdc2bc84290a9a 0x11f40fd817501d6) (w 0xbf417f854d080e 0xa0412d826b04de 0x3d445c82490162 0x190a02ec695028e)) (q (w 0x11f43c6875515da 0xe541b0817a870b 0x3ac463808f0112 0x101c23e81fb070a) (w 0x31c34a814701ea 0x226c17f82fd00ba 0x22e4058825b0502 0x107c1e2840080bb))) (q (q (w 0x2c542a684bb02ea 0x924144826f04a6 0x10040ba4385850e 0x228c12d84bb0172) (w 0xa2445b8551070a 0x228a0bac2870492 0x101c0ba4385962a 0x1ed45de86d882eb)) (q (w 0x1d843be871b0f46 0x138c3ec88368803 0x29e41ff896107ae 0x15e401e89490656) (w 0x5d4203847d095e 0x3d40a3869500ba 0x172202ec1fb0e66 0x27c43f5417586c2)))))) (q (q (q (q (q (w 0x12bc1958a7912c2 0x136e0c389e48853 0x17423e80f51041 0x7ec399405d8fbe) (w 0xc541aa8a048b93 0x190e12888a309ae 0xcac1ff469592f2 0x1f6646084f08efb)) (q (w 0x1fae00580071671 0xbf202ec72b00b9 0x20861428979036e 0xa1c14481b7166d) (w 0x22e617088cd15a6 0x90a02ec05d1095 0x2ef436b48c783ea 0x1d7c3bd87170f3e))) (q (q (w 0x17441848e38f66 0x92428288e291d3 0x16d442480c7050e 0x11f445e84810c6a) (w 0x4d403081f89093 0x16d406384330976 0x18d4143854d0a96 0x120413582731136)) (q (w 0xc0c0f988bd05da 0x11f4424816105fe 0xe8c20388e9116e 0x31c40f862e8867) (w 0x18ac1438b2d10ca 0x22f4176848104d6 0xbfc18182c103e6 0x20c423e884902c2)))) (q (q (q (w 0x17621983a300ba 0x1b621d1c0df1265 0x1ed43b0869b0216 0x88413982fc8867) (w 0x12ec461894c903f 0x7ec40f8afd0a76 0x101c201854d0a9e 0x201a418c05d08fa)) (q (w 0x58418182ff03e6 0x23a4201854d1062 0x30c12d480780ba 0x27c405c83c5006e) (w 0x39c59689e707fa 0x101c219840d007a 0x17447484db0806 0x26a431d4037900e))) (q (q (w 0x234042803d081a 0x9c459681a3020e 0xbb41d1826b1136 0x101c17f830303e6) (w 0x201c01b81610806 0x2bf201bc05d11d2 0x69a02ec8b707be 0xdc2e44085805a)) (q (w 0x25e45848afc806f 0x1cac01b884a8187 0x3f445c40378fbe 0x10ce17082ff0a9e) (w 0x1e22395c36103fd 0x1d523efc6b7081e 0x1b32403c6ab081e 0xe2418c69f081e))))) (q (q (q (q (w 0xe6048809506a6 0x21f2048c1fb044d 0x11e41e8409584ee 0xd4e0588b2a844f) (w 0x27421e8c18716f5 0x128c32048498946 0x19060a48ba48947 0x2ef243ec55714f9)) (q (w 0x22dc1ef48b98282 0x154645b855087bf 0x692214c47b0851 0x50426641a5830e) (w 0xae4255864e899b 0xafa471c8b509da 0x7c40d948e982f6 0xd16327834483e3))) (q (q (w 0xa921abc11506ad 0x140c3c948eb8b22 0x240601b8b9e91ff 0x1d5c1de89bb0d9d) (w 0x1a6420b86f49247 0xf601e85050d6e 0x1ebc36a89b50d69 0x105c35a49279166)) (q (w 0x24a627184c6882f 0x1b5a496c0cd1289 0x1ecc34c875f0216 0x59c28289dd0dea) (w 0x1e52085ca211202 0x136c4ef492f8a06 0x253601b898c9267 0x1b5a4b0c1430d05)))) (q (q (q (w 0x2d043af83bd1376 0x14143d887b30f12 0x251c350496793ba 0x1bd409d86d6928f) (w 0xb7c16e8b1a92eb 0x263609d89449313 0x25864a3813b12c1 0x20ba491c5271245)) (q (w 0x19d4003800b001a 0x22dc29e82dd0ab6 0x4bc577482f83e6 0x25e42a584bb116e) (w 0xbb413582731136 0x20bc0f981fb1202 0x42c181855b05fe 0x1dd2085ca2112ce))) (q (q (w 0x7dc1be412f84ba 0x42c11b80868ab7 0x268e28187ac92cf 0x73c17649a78f62) (w 0x61c0438195042a 0x259c08582fd030a 0x26a612b817a92cf 0x238a4dac8ff0f29)) (q (w 0x1cda471c557039e 0x2c5c3af47378a06 0x219439b87b30dae 0x1cde45e84810c56) (w 0x273e3aa840d0ead 0x2efa39bc737177d 0x1e0239bc737081a 0x1cde39b87991246)))))))) (q (q (q (q (q (q (q (w 0x238c491c9a70272 0x259c24e82fd0466 0x5f24e8c10b010e 0x2ccc5b081e700f2) (w 0x139444f82150466 0x274e0cf857909b2 0x259c085808713a2 0x238c1198b2493a3)) (q (w 0x296433148e3810e 0x2e2c20a85270996 0x1d543b1875f0eba 0x1e1a20ac7610d56) (w 0x132e28186f3124e 0x1bd436b80c513b5 0x1e2434c86b7151a 0x269c20a84cb0f66))) (q (q (w 0x42c24e88e3082b 0x27440b3816512ce 0x238e05880ee8997 0x227c532828516c2) (w 0x15e40cf8b3509ca 0x27440b284cb010e 0xdf2265c9670216 0x249e2ab82df039e)) (q (w 0x2c02491c49d1246 0x248c0cf85791136 0x248e265810b010e 0xb7416f89271349) (w 0x21a20ac49d082a 0x59c20a89278a5a 0x132c17d892302ca 0x18ea265c10b12ce)))) (q (q (q (w 0x21a417f492380f2 0x259e11b8b35094e 0x55c34985210dd9 0x259c4d387370a43) (w 0x21c4ee83030476 0x105239bc4cb0216 0x259c17f82370476 0x1056265810b010e)) (q (w 0x41a4d2c0791639 0x262a083c49715fe 0x38c0838431086e 0xbb40c782710506) (w 0xbfc119823b046e 0x277404389670e6e 0xc0c26584150216 0x10343c641078996))) (q (q (w 0x25d435b410b8f32 0xa0e09d86ce84e3 0x1bcc459856b1319 0x1b543ae81650d6a) (w 0x1f940b087c2882b 0x10543c989f3151e 0x105609c875d0daa 0x1e5a218cab90d9d)) (q (w 0x140c3ae44018802 0x15ae4ee84cb8ebe 0x70427a835b09dd 0x18c41538415088e) (w 0x19ec2da8591104e 0x11742b0867d0ce6 0x1b544588527059a 0x15ac4ee849d0a06))))) (q (q (q (q (w 0x29dc41e8394882b 0x2afc107820b0e56 0xbb41358b6f12f2 0xc0c54381f3036e) (w 0x1cde4ee810705fe 0x70c1b585c506b9 0xa9c223804103ba 0x16a42c88827025a)) (q (w 0x4542b0867d0ce6 0x1b5c166850708ba 0x4e420a8b410f56 0x1eba020c56b0e6e) (w 0x15ae3d984158a06 0x61c26740418082 0x1cde2288602899f 0x1eae28187930f86))) (q (q (w 0x269a3e1c503171d 0x274c23340418082 0x20f602089dd09b6 0x1a6403380c50265) (w 0x1e540b38a8d0dea 0x1b5c09c8087006e 0x16b440140c58ebe 0x45457e80bd0dea)) (q (w 0x854030886908ba 0x15e459a84e5113e 0x1d7c36b80c5033e 0x136c41e87a10f66) (w 0x2f609c804113ba 0x316166810f0549 0x10a439588db10e1 0x68c1358b0716de)))) (q (q (q (w 0x27744998a8705da 0x41c17f830303e6 0x247a083c0bd0082 0xbb61d98acb121e) (w 0x2f408389670605 0x248419440418082 0x141c5c740bd87fe 0xca622e8b16820f)) (q (w 0x25e2020ca210081 0x53c34243b3935e 0x53e4b089470d7a 0x2e1212cc7c304b1) (w 0x20f63868b1b081a 0x1ec43c4840d0f29 0x3344288b5c9163 0x273c3b048b38b5e))) (q (q (w 0x52e0a5847291b7 0x11ce07780af1609 0x247e142820b0571 0x5e41be4921966e) (w 0x8240ae86e69267 0x1db4281876e82bb 0x12740e7887c928f 0x73c5b689cc92c3)) (q (w 0x258624e89610aae 0x13b41be81f714a9 0x25864b08557039e 0x1ad24b3c733093a) (w 0x7d446049758a06 0x1e410b8a77072a 0x1eba460c1d106c2 0x20623d5c5030f56)))))) (q (q (q (q (q (w 0x1ecc35b82c908a2 0x11f426589470f56 0x1eba3d5c9dd0082 0x257a40cc5030e6e) (w 0x56436b498b88a2 0x1ecc5a082c91316 0x277426589471032 0x2e459648198082)) (q (w 0x100c1fe88c11102 0x103405f87ab01ce 0x1ccc4ee80411032 0xaf417280808f57) (w 0x114c30a48198aaa 0x20640e480809103 0x7261cf86e68103 0xaf415d825702f1))) (q (q (w 0x16c607385b0873f 0x20660e78257057d 0x18b42f787d30c11 0x14443ea46098c6a) (w 0x144630484850a2a 0x1af2304ca210f55 0x7260e48159029a 0x18b63b6814d0de5)) (q (w 0x17923b6c55309e5 0x25aa3d5c709029a 0x11241f5848506b6 0x1ef444588510c52) (w 0xfae40185ad0b5e 0x269a3eac49d1691 0x73c47446098c12 0x1bca474c5571032)))) (q (q (q (w 0x8524b5c7af11ca 0x28d41cf498d832a 0x1fbe13787ee873f 0x1441a4425b84b6) (w 0xf1448849af80b2 0x29da1e2ca6b000a 0x2b0424d49118a02 0x5f4537449b920a)) (q (w 0x241619589e314c2 0x243a2afc8c90abd 0x2541e648c986be 0x20dc1b08904812b) (w 0x55434043cd8b6e 0x5440ad8682939f 0x273e4e7869e82b7 0x24ce0be81811265))) (q (q (w 0xc7a4e8c3e312ed 0x56c4e749d38f42 0x21ce439873c82b7 0x9e013802307fd) (w 0xffe0a4813f0d05 0x186c341c11f0889 0x17bc50649cf8f8e 0x1ab409d86e693af)) (q (w 0x51434f49e18d92 0x2e6c06587c093c7 0x27b6117869693cb 0x125a4f1c13f13c5) (w 0x58c24b49f1876a 0x12a44fa49f3876a 0x1bb24fac4a70312 0x7243b386cf027e))))) (q (q (q (q (w 0x1bf618986fc8393 0x27c2475c8eb0c69 0x2e1c15249f182ce 0x1ff63fe876e93f3) (w 0x278c35081510d79 0x44451449e193c2 0x28262138496940b 0x131a16cc19705b1)) (q (w 0x2a62198c3310342 0x285617a821d0582 0x1a12513c3e30a99 0xbe20aac6bd02aa) (w 0xffc0aa4a15942a 0xca446b864a82ab 0xffe20086f68653 0xa040bd80230435))) (q (q (w 0x8c5b4440184ae 0x28a610b808691af 0x2565c680950dc5 0x6a2429c85307e1) (w 0x20ac4b641a9804a 0xeee1dd8490945b 0x28be09887c71711 0x73c518cb4509e5)) (q (w 0x1f8e3f18808946b 0x28de23d80271209 0x2f251dc5551559 0x27441d640bd87b2) (w 0x2e5c10e892693a3 0x2bd42a6492785ee 0x43c16b8a68947f 0x124c05e83fc85af)))) (q (q (q (w 0x2f623b80e7084e 0x2f2522c071072d 0x3a44554a5382c6 0x11ec07589b89157) (w 0xc00480ee9373 0xf4c04e88d294af 0x1df623d877c87a7 0x32407c809d0261)) (q (w 0x3262a78040813b 0x2c3a1c0c38109e1 0x13f427848d38012 0x1fca52cc55306be) (w 0x1e40bd4a5f833a 0xafa530c8dd02f7 0x1c22535c257015e 0x215c48b4a6d81d6))) (q (q (w 0x28f248bcb5d0a4e 0x101c3b34a3d8aae 0x1236246839694ef 0x214413f836f07e1) (w 0x92c27c436f8ba6 0x186e30d844894fb 0x29fe00580071631 0x28ba545c24b0ebd)) (q (w 0x77c1534a8d8b6a 0x216443941df83d2 0x21ce1de83f083d3 0x1f1a548c5070eb9) (w 0x21ca49bc11f126e 0x22a44f24a9d90a2 0x22a63b387430d62 0x28522d3c1950b4d))))))) (q (q (q (q (q (q (w 0x17140e149e5839e 0x12c1b381c386ba 0xa94341844903b6 0x195c2c886210552) (w 0xd7608f85230cb2 0x24c22e2c1c71009 0xbd43e88805828a 0x5142bb85ef0b6a)) (q (w 0x28562bb8aa68fa3 0xc162bb81c70609 0x15dc2f1892105f9 0x63c16e8921967a) (w 0x216c5d6862e954f 0x12740cf84b90a96 0xd6c44e462f8eca 0x18bc27684f309ea))) (q (q (w 0xafc3c6810908ba 0x29fc49a826b05c6 0xb043c281b7041e 0x219c0f9821d039e) (w 0x1baa317c2a103f6 0xbdc2f387bd14ba 0x18bc10d80610a32 0x1d9410e81cf0582)) (q (w 0x18be15081fb10ce 0x14643b2489d8d9a 0x297623c801e8a33 0x1e24181823b06fd) (w 0x146636685190272 0x1a44366813d0dd5 0x1f3c09945198a32 0x61c0c582408d23)))) (q (q (q (w 0xb7c1198a988483 0xb7c38647cf838a 0x59400f4aa985ba 0x7dc0fa8b24955b) (w 0x85c0d4821483eb 0x27ce21b89f28353 0x1c3255ac1291076 0x153c2978a3b01aa)) (q (w 0x73c52c854d096e 0x280400c837f0f0a 0x1abc42d878514b2 0x73c3b287410522) (w 0x1b3206ac37f0032 0x219427a856305aa 0x2b7c1af862b1106 0x1e1428c84031402))) (q (q (w 0x1d0414886af10b6 0x11441bf80190eca 0xc140f98ad489eb 0x153c49a8a170e1a) (w 0x1e0427a89830a9a 0x140c3c385791112 0x73c06a85570f1a 0x35642d801906fe)) (q (w 0x12442b8852f0759 0x9e40e788ce860b 0x179c4f244f5908a 0x1d9406a85550a32) (w 0x2f122b8c01906fe 0x1c340e7862f1496 0x15c427a82e505c6 0xdfc3a085550d9a))))) (q (q (q (q (w 0x2372172c0d50032 0x270438244f58342 0x28f408486cd08ba 0x211441382790492) (w 0x14642ab89e50bce 0x1d9406a82e50f1a 0x35600c837f0e82 0x2aa41be8b7d0939)) (q (w 0x155c3e781cf05c2 0x21d45a3843a84f3 0x13d440a8b4500f2 0x73c1be8a550af2) (w 0xdf424e85570f9e 0x9e40e785570f9e 0xb9606a801906fe 0x122453888c30725))) (q (q (w 0x8ec3f984bd0af2 0x73c2ab82ff1532 0x2d14279859709ba 0x155c3808a5512b2) (w 0x1274518443b839e 0x9bc17287ef0876 0x73c13c82b9142e 0x641bf80d50aae)) (q (w 0x14446e881481ab 0x854433870114aa 0xa842ab81cf0fe6 0x64c00c837f03f6) (w 0xe34279427981aa 0x8542ab889c85cb 0x3540c98019039e 0x1cc123443b86fe)))) (q (q (q (w 0x14440a81870316 0x9e43808a55142e 0x73c10a87f30aae 0xdfc06a81930032) (w 0x165a00cc7890876 0x18cc2e540d58a6a 0x238429f8a7284f3 0x188c2eb80db1512)) (q (w 0xef430f865510a2 0x103c52d848486ff 0x78413488d48877 0x27407c81b10022) (w 0x27609a80fb05f2 0xe541cb834b1215 0x9a6268854e8363 0x93c32884b30a45))) (q (q (w 0x29242bf85cd0c02 0x364544811f023a 0xcec1de83ed01a6 0x1e845a840d99466) (w 0x12745ac433b832a 0x67c19d81f703de 0x6742ab839e83ef 0x2d2431b433b83ee)) (q (w 0x67419d80b5056a 0xae215ac19f093a 0x71415a439f8aae 0x15c1cf42b5850e) (w 0x18dc0e78b6a873f 0x1e8415a8b37073e 0x67419d81f7032a 0xad63108af283ef)))))) (q (q (q (q (q (w 0x1fca19dc1f70b81 0x95c31b81f700f6 0x7de0fb828b0676 0x91a04ec09d05e9) (w 0x14e029821b00de 0x18da123c7c105e9 0x7dc10d88d700a2 0x4fc3e082f68517)) (q (w 0x29fc10e82dd0ede 0xb043d088f7139a 0x14436b81090dea 0xa2c0ca819d0c6e) (w 0x7dc53580c7057e 0x1bd40a488108517 0x87454986990ede 0x854200806100de))) (q (q (w 0xa2c12882810436 0x29ac06387a10582 0x144200406f83ee 0xaf4145c2810436) (w 0x155c0fb806f0572 0x3ac31b406f839e 0x6c431f41f781d2 0x11e41d880770677)) (q (w 0xe7e23c83b1092a 0x10063b082930ea1 0xec423c84371501 0x4fc41244378c7e) (w 0x1ecc3b786d70f62 0x21c10e85050dea 0xe7c31f88390872 0x1bd44b1888e8913)))) (q (q (q (w 0x21c1c883210a0a 0x109c21c80410032 0x89c31f844b0806 0x11e41cf84370912) (w 0x47c3af439f8762 0x8261048766886f 0x122617f882f0605 0x312259cba31409)) (q (w 0x21344704535905a 0xd3e1a783b68ae3 0x17061b081d109e5 0x172e06384030ef9) (w 0x73c10b81b70fe5 0x16c607185b08b9b 0x852300c0b512b1 0x193c0ca88a3037e))) (q (q (w 0x2eec077461f916e 0x2d24531462f884a 0x127417e82ab055e 0x153c0118983037e) (w 0x1bb43708780855f 0x25cc04380370d9e 0x2cfc34a899b01de 0x1f409c805110fe)) (q (w 0xb7c0f68b4f13be 0xabc3278a2b167a 0x95c124854d0a4a 0x22dc011806104a2) (w 0x1f40288a1e855f 0x193c5158b3d169e 0x18ce45b802304a2 0x134c2198b570989))))) (q (q (q (q (w 0x18cc399818507a2 0x95c1408023055e 0x2b4c155861e855f 0x61415782370bc6) (w 0x1fca157c2510c66 0x10ce4d48b610502 0x1ac437681450411 0x10cc399415d82ba)) (q (w 0x187e50c87808413 0xb2a203c249080e 0x1f7a319c2f71046 0x101c328cb9f0a0a) (w 0x38c04380eb018e 0x11e410484c70932 0x26a401582810866 0x101e1cd843a8413))) (q (q (w 0x84a104c20913b9 0x20d2219ca9316ea 0x27f43b246959506 0xe061bc83808dc3) (w 0x22ea380c5c70f31 0x1e52382c397091e 0x6fc32147418fbe 0x228c03c889f0426)) (q (w 0x8240e6828104a2 0x1dbc4a582f68427 0x193457d854c8f0b 0x5fe217817e8c9b) (w 0x1bb2317c62f0a99 0x11e434a47c19272 0xb7c22f86748fbf 0x22dc15784330a7a)))) (q (q (q (w 0x94445182570502 0x208e1b0890688bf 0x208c0778aad13b9 0x117c17e81bf0c86) (w 0x10cc00188a30912 0xa0410488b7055e 0x21da22fc25704a2 0xbfc0b58489955a)) (q (w 0x3cc41d464385c2 0x2d8c449830501de 0x2b4c5a7864308f2 0x10cc22f855505c2) (w 0xa041288257055e 0xabe45b82090006 0x13541a6804d0919 0xeec24885671076))) (q (q (w 0x5fc34a854f075a 0xc23c862f16c6 0x11ec077404d916e 0xc43a8305803e) (w 0x944157804d0af2 0x155412b82810412 0x1efc18289dc869b 0xd3415582ad0102)) (q (w 0xabc02688b70006 0x13612b82510412 0x2774040c4790609 0x824001804d0426) (w 0x239c43e404d84ae 0xf7c25c857703a6 0x228c02682510512 0x183c144420984a2))))))))) (q (q (q (q (q (q (q (q (w 0x2d3c0b54213809a 0x63451582ff055b 0xabe59e801f05be 0x7c17f82ad05f9) (w 0xb84466864f0bc6 0x1e72156c2af04a2 0x129c59a83058a06 0x21c490823700de)) (q (w 0xdf21a6c2fd1202 0x26321ddc5771666 0xeee12883bb046e 0xeec219c901010d) (w 0xab4157834d0556 0xd360e78b588557 0xaac29e8a750425 0x75a109c2af055a))) (q (q (w 0x60a155caa7032a 0x22d416e81d306a6 0x14f453a857703ae 0x61c0dd88a2855b) (w 0x21ec14389a1055a 0xab610982850aee 0xd4c3888037114d 0xab417082af8b76)) (q (w 0x21ec14389a10556 0x15dc29e828514ea 0xabc14342ad8426 0x21a157c2131342) (w 0xb740eb819b129a 0x15dc43d82ab055e 0x2062155c213050a 0x3a157c577015e)))) (q (q (q (w 0x8ec0a087a10d0e 0x73415f88d30de2 0x19ec31882af02ee 0xb0436984630cfe) (w 0x63c4d08287050a 0x1ea40c4857710f6 0x1cc425684ab0b2e 0xbf2007c7a5006e)) (q (w 0xdc398800f123e 0x84c2bb82ab0f22 0x82c550400f855a 0x2b44137828516e2) (w 0x15bc29b85770ade 0x8dc2d341cd8aee 0x84c42781d68427 0x7360e682e905ce))) (q (q (w 0xba417384cf03ad 0x136427d42ab8956 0x340058b3302ee 0x38c0b5400b800e) (w 0x2e441448ad10476 0x7fc03c891c855b 0x5aa156c1e7055a 0x1f52157c1ff0746)) (q (w 0x82c157819f0aee 0x2b4411d82ad033a 0x12ac2f1800b1722 0x13fc0e6800f0556) (w 0x4c437b400b839a 0xd5c28d895e839b 0x273a155c2cd08a2 0xef43c542ad9002))))) (q (q (q (q (w 0x92415685a3165a 0x1ed422886f707fe 0x23aa156c00f0ec2 0xb341568a8f0556) (w 0x1d8436c81150f6a 0x50437b42ab801e 0xaae00586d90556 0x4e4181823b02ad)) (q (w 0x1f0a157c087055b 0x75c25487a1101e 0x17ca1a9c4cf1666 0x133419e83650792) (w 0x31c4f5861d139e 0xec45c8249050e 0x1e0c3ba870b0d9a 0x2a5c5c388150dd6))) (q (q (w 0x28e43c6433d970e 0x11ec5c3833d0216 0x2c15587f70746 0x119454286da8217) (w 0x2d2427d433d8b12 0x674154849d0382 0xa24532824904a6 0x47c3e380c7050e)) (q (w 0x18d42c885b50aee 0x11ec37543658902 0x11ec57543bb86ca 0xeee08582ab0776) (w 0x209c31a85910c19 0x120431588650c52 0xcf41dd840d06ca 0xaac15783530216)))) (q (q (q (w 0x22f400780870016 0x15a2085c0870016 0x209c363866d077a 0x1d8c22884810c52) (w 0x21c00582af0216 0x3c08586e5001e 0xaac23d88da8557 0x85a085c00f0216)) (q (w 0x293a155c233038e 0x15dc0cf8211071a 0x42c15582331652 0x67c594410b810e) (w 0xaae0fd810a8423 0x67c57b818b07bd 0x8cc17e81ef042a 0x84447f41ef8556))) (q (q (w 0x7be0f782330f2a 0x23fc108c19f1239 0x1fdc1d1871100f2 0x1e540f78213170a) (w 0x1dc10b42af82d6 0x16b42ed82a70382 0x1b3c160810f128a 0x1bb4157823b05fa)) (q (w 0x31c00787570272 0x1e5443488fe821f 0xabe3c8830305fe 0xabc0878a651369) (w 0x2c105837c821f 0x9ac58682fd093a 0xa241438a6504de 0x43a005c1ef0aee)))))) (q (q (q (q (q (w 0x19b436342ab8556 0xef43438629104e 0x1d8c34686e50eaa 0x11444e742af8ebe) (w 0x1bd43c4833d877a 0x3c15785030f66 0x2c11d80c7021e 0x6d2157c47b0272)) (q (w 0x12dc29883f501fa 0x2f0437943538aee 0xabc3ae87af0fca 0xbec11d82ab06a6) (w 0x2c063810f001e 0x29ec155400b8272 0xbf4139889b0557 0x1e4108400b8016))) (q (q (w 0x67c0f387f70306 0x14b411d816b0016 0x21a4155400b8016 0xc0c17f889b04e6) (w 0x75a005c18f0016 0x42c29e8a750426 0x2c08781ef03f6 0x24b441689f88017)) (q (w 0x1ac43c086cf0dda 0x2c219410b8eae 0x5ae0b385f8821f 0x15e02b889f135d) (w 0x3f607e8b570e09 0x32451280f31485 0x67c107823b01fa 0x15e20c1c0410052)))) (q (q (q (w 0x2d12005c8890016 0x15420f3c2e10aaa 0x654137867515ee 0xa241438b0d14ca) (w 0x1720f7c0410a7a 0x2a1c585856504e6 0x2c020852d05fa 0x32419981f88427)) (q (w 0xaae02088b71486 0xbfc1558b6f0305 0x83c02e82730a66 0xa040cf8b0b0416) (w 0x3f20c1c0410052 0x5ea07ec7050056 0xbfc51f80fd0046 0xa145438afd0162))) (q (q (w 0x3f611d80410306 0x84c07e85530015 0xde41cb400b83de 0x12ec38240fd8732) (w 0x5ee020854d0a96 0x1e220c1c5531109 0x1b5c3af81ef9556 0xf6c4cd850510d6)) (q (w 0x12ec07e831f0a5e 0x14940c180c909a2 0x7cc11e82ff02f6 0x22dc1d981b71676) (w 0xa0401480870082 0x7bc3d941838af2 0x7be28286d70ebe 0x3f418f83db1336))))) (q (q (q (q (w 0x153426884bb0a4a 0xba404388b70192 0x5ea064c04105fa 0x1e540b3842f0a76) (w 0x2cec17480c908ce 0x21c01b88b70336 0x60c18182fd0052 0x159445140c98082)) (q (w 0x3244bc8a7b0376 0xa04020818305fa 0x5ec4ef40c98af2 0x89a0bdc187103e) (w 0x1e540b383b10676 0x61c0d3817b0a0a 0xdc02088b70192 0x172064c029010e))) (q (q (w 0xa044108a7b0aca 0x20dc56c899a82f7 0x224c5b1862f14ae 0x1f40048055173e) (w 0x5ea02ac029116e 0x1544108a7b04e6 0x1561408087006e 0x5ee17e808905fd)) (q (w 0xdc0c1c167173d 0x242c24a8b9e8417 0x82c181808b0722 0x2c442a683550976) (w 0x22dc0c381a704e6 0x5ec0148087006e 0x104064857900aa 0xc0c0f98b3a8117)))) (q (q (q (w 0x5ec045820b12ba 0xa42bc80c900aa 0x1560438041116e 0xdc0c18a8705fd) (w 0x32629a89448117 0x22c17e822115f9 0x154543808700aa 0x1042128aba80ab)) (q (w 0xc0c0db89de8117 0x153429281ee82f7 0x21c0bd8897091e 0xe1425d81a30116) (w 0xa242c582870aa2 0x2262045c04100aa 0x22c0b383b11332 0x15441c284d10976))) (q (q (w 0xa1c14488b70b16 0xdc5cf804100aa 0x273a005c00b010e 0x2144c34037877a) (w 0x146c1654041834e 0x219415280558d06 0x47c2d685db1116 0x43a042c4511006)) (q (w 0x2772005c00b08f2 0x2c56d800b001e 0x3e02682888017 0xa12026c18b1475) (w 0x22e0cc800f801e 0x225a087c4ab03e1 0x4f4347417b948a 0x60e0aa86c90dce))))))) (q (q (q (q (q (q (w 0x2b220d3c55511f9 0x155c40c41ef8aae 0x82e2ab8aae83e3 0xd320b1c163073d) (w 0x11ec48241f583ea 0x5c60b885c28427 0xb5a11ec4770489 0xacc1454245827e)) (q (w 0x146028805684e7 0xbb202bc00302f5 0x155c4f2417b88ee 0xa2e23d83cc8503) (w 0x28d2028c00300a1 0x1f1409942ab8aae 0xfb2157c0670446 0x23c437142b38d82))) (q (q (w 0x7840d582da8597 0x23341a241ab84c2 0x1ee437b41e185c2 0xac414186b084c3) (w 0x1aac14f87608507 0x1be440d86e685af 0x71c0d442db8dca 0xb2e16586f685db)) (q (w 0x1ec217dc4010e75 0xcce3a5876f0526 0x1b9c37a822f0d09 0xb044df42db85b6) (w 0x1b1c16a87628677 0x298410d43459142 0x28c024895286a7 0x7441a943658036)))) (q (q (q (w 0x2dc40cf80df14c6 0x7bc3dd40df94ca 0x43c279437986be 0x21341f8410f89d6) (w 0x1fdc0ff437d84fe 0x36c37943858746 0x8ec568439f8e92 0xd601a80a88767)) (q (w 0x2a605f800b0031 0x14a05fc3dd144d 0xa7c37b405383a2 0x140c37a43bb8d42) (w 0xac437643c98de6 0x4a44f9890a87bb 0xfd623c8ae50c7e 0x1b9c35e89e1127d))) (q (q (w 0x249c4c085e687ff 0x10e43db86eb13c2 0x112c2018487084a 0x1af400586e705aa) (w 0x1bc441d86f50df2 0x277451f8afc8803 0x14140438479033e 0xffa200c4010dea)) (q (w 0xffe37386a1053e 0x1a1404382231049 0x2f45298a650272 0x2c37386f101ce) (w 0x64413c824e817b 0x2a94222851d014e 0x29e37b83bd04c2 0xa6405380bd0dd5))))) (q (q (q (q (w 0x19a44138277095e 0xb5437b867f0ce6 0x1bd2053c00b0dce 0x29c2a182f30a26) (w 0x19e42f787d307fe 0xb5446c867f0cfa 0x1be435e800b0dce 0x20ec22584010dee)) (q (w 0x20dc1e140a78de2 0x2f61ec8915075a 0x221a111c4251335 0xb345c3896d1056) (w 0x278421c863e849f 0x1b92130c13902aa 0x1bac56d83bd049e 0xca2111c6bd0446))) (q (q (w 0x2774372424f8496 0x2f411186f7049e 0x1b8c35e844b08f2 0x1bc441d86f9014e) (w 0x2f61de8688814f 0x27b2053c0a70791 0xd441d42238a06 0x11ac0c381890c0a)) (q (w 0x180415c403588da 0x4fc17c4279857a 0x4445c386c68533 0xb563b5883a859b) (w 0x4c2179c6d31075 0xffe1de8329936e 0x176c200c997110d 0x23bc539442f8b5a)))) (q (q (q (w 0x10ce32985db110e 0x3a1e3c0b3078d 0x4fc36b419b8336 0x36c3a644398dea) (w 0x92c40786c488bf 0x118e28e88df0932 0x1b54043832b1129 0x1b22232c5030a0a)) (q (w 0xa5414f86c50016 0x27f4446896c890f 0x20c5a8448d877a 0x121e243869e8107) (w 0x1844422895b07d9 0x1ac40ac86ac891f 0x13e437644bb8d3e 0xd041e944d58e86))) (q (q (w 0x144e4ce82a689b3 0x1dbc34c81490de9 0xef41bf86828a6b 0x14ee1b083868a6f) (w 0x29ca2b2c2130656 0x101c1c945678a4e 0x251c19784c709ce 0xe14356815d019a)) (q (w 0x237410c8239074e 0x1b9c3b38087033a 0x2c3b5847914ee 0x57421d423980ea) (w 0x1d9c06380e30d5a 0x27dc4a344078016 0xe5c1cd83b1080e 0x2c384823900ea)))))) (q (q (q (q (q (w 0x8e419789468473 0x8e600587650e12 0x3c142877f04b5 0x101e005815c84b7) (w 0xef4224c11f0891 0x2c23c8a768ad3 0x2c08f86e68adf 0x276c23086ac8b13)) (q (w 0x92415485df0b1e 0x23740e087510d1e 0x168e0058709033a 0x2c2d18b71128d) (w 0x1d442c4800b0dce 0x2c19b45898016 0x15e44948398866f 0x15bc19b81a3065e))) (q (q (w 0x1c242c48b61010e 0x15bc4ee43378016 0x1d9411c8337010e 0x1ec52f456f8016) (w 0xcdc384856f0b13 0x8e600587650472 0x1bcc3c388050d69 0x127c5978782866f)) (q (w 0x2c0af44a5894a 0x1a6403386f48adf 0x2bb401e808680cf 0x11e42c4856f003e) (w 0xf60d1800f13ba 0x2d4c128835907bd 0x22dc007849d1342 0x1e1c20b86f286b3)))) (q (q (q (w 0xd6457685070d2e 0x1624043801f007a 0xf64ee84790ade 0x187c35b843b0f11) (w 0x2bb414282490a0a 0x21c1cd83b1080e 0x31c29584990066 0xf439981a30512)) (q (w 0x9243e8861886b3 0x1bd450c829f16ba 0x14143d886b70f12 0xd64462847915da) (w 0x14ac1448499018e 0x21c39981a30066 0x1d400180050472 0x6740394033807a))) (q (q (w 0xce01e803300e7 0x2d4c24e820b0aa1 0xcc045800f12f2 0x82c0d1800e8417) (w 0x14ac083420b8066 0x82c0c784a7031a 0x1cc019808b010e 0x22dc0034033807a)) (q (w 0x1e03d819d11f6 0x22f41a288410215 0xcc2678006807b 0x201c06486a0800f) (w 0x42c2e38831081e 0x2a411c8345007a 0x142038219043a 0xa141248289018e))))) (q (q (q (q (w 0x1ec001819d0066 0xf42a9825a807b 0x14003828504de 0x1e0ce8461033a) (w 0xd442a683e7063d 0x3f445b8a010206 0x1c00f80e30082 0xb40cc81a3004a)) (q (w 0x1ada010c4610042 0x9637a8437100a 0x1bd43ca8a030d6d 0xc43883c4807b) (w 0x10dc01e40418a56 0x1eca01ec6f50e82 0x1d7c37a88e50b16 0x29fa039c0870a0a))) (q (q (w 0x1ec46e81c7147e 0x17d425484d30346 0x1cc28285348117 0x1cd41d8808b010e) (w 0x8e42fa84a90016 0x1040198003000a 0x141401e80a880e7 0x1c010815d010e)) (q (w 0xcc005839b00e6 0x1c233403d8082 0x33449540738082 0x1bd435b8025077a) (w 0x8e401080730e82 0xcc0548003000a 0x2eec0b440218082 0x244c4cc849107c6)))) (q (q (q (w 0x11e44e48b67063e 0x1344254803d0042 0x86005832f0bea 0x2eec45680e3050d) (w 0x1ec3994025800a 0xfc41ad83210732 0x2a423c83bd15e6 0x16bc42885ad1116)) (q (w 0x140c35b403d8042 0xf406680418d6a 0x1eea01ec0210152 0xcdc09880c70fea) (w 0x1411c811f007a 0x25c201ec0210006 0x237444487f509d2 0x1ce23c807b033a))) (q (q (w 0x1aec37c88431261 0x8401e86f28117 0x1cc0438507004a 0x1cc04380211522) (w 0x96012800b13c2 0x9401ec4251371 0x15f2012c03d0066 0x141c4b5403d8046)) (q (w 0x42e45b89fa820f 0x22ec017808d072d 0x11ec4dc80eb065a 0x1ec0ce8219000e) (w 0x1e0108733004a 0x1b4a010c00b0391 0x29c3b58025827e 0x27cc24b849302f6)))))))) (q (q (q (q (q (q (q (w 0x109c23b81830272 0x1bc2017c1c913c2 0x25a012c76b004a 0xec403a803102c6) (w 0x23623c8ab480eb 0x1b4c09c83f508cd 0xbc40e489e302aa 0x67c36a40978d7a)) (q (w 0x5562828503010e 0x24320b1c1cf09e9 0x159436a4169830e 0x156445e417b8a06) (w 0x11ec072817a8333 0x140c36186d50efa 0x1034366819d8a0a 0x1b3c36c84030862))) (q (q (w 0x1b6436781990c06 0x676213819c8333 0x28c00d80d90001 0x97c22284630092) (w 0xef422189fd1466 0x19a40ce86cd108e 0x15743398611104e 0x1324282850b0d86)) (q (w 0x1afc2a28541090e 0x1112000c5270d96 0x110c4fe8a3306ca 0x1afc3668847077a) (w 0x10741d688368037 0x14741dc899b1192 0x13dc00d84290932 0x209c33488650aba)))) (q (q (q (w 0x433186650c22 0x149c0cc86d30a2e 0xb3419440018db2 0x1fcc35e814f0037) (w 0x68401183b90762 0x5ec4cd828b018e 0x1414361819d0efa 0x12628186d508f2)) (q (w 0x2c2b083450d91 0xdfc41386c50ce6 0x149c2ac86c70d06 0x124366847913ba) (w 0x66436c80010806 0x12436683bd0d7a 0x600084030332 0x852024c32b0989))) (q (q (w 0x1cc272817b127a 0x1b0c0aa84651112 0x1b5421484790a0a 0x172c2a240a38a06) (w 0x19a42eb866311c2 0x1b1c125851f0cb2 0x126405186c513ba 0x1b640ce8429090e)) (q (w 0x28e28186d508f2 0x36624389190d3d 0x1af436482931325 0x175c33180d902ca) (w 0x1b320aac6590cd2 0x2ee406c417b8ace 0x5543318493092a 0x1b4c125817b0cd2))))) (q (q (q (q (w 0x16444fc40d98d9a 0x2dc20aac8470cb2 0x149c0aa817b8492 0x140c36a85050d86) (w 0x1b1400586c9068a 0x11e42ac86c701b2 0x156c27640d98d9a 0x28c4ee80d882ab)) (q (w 0x664000844b08f2 0x124a000c6d90a4e 0x204a051c4951772 0xc7a06cc50f0a2a) (w 0x3f61958a7901fa 0x2c920ccc6270f25 0x155c0e7815516da 0x67620d851082ab))) (q (q (w 0x6860e781e703dd 0xa601480230fe5 0xfba0d1c557142d 0x70a062c0c5105a) (w 0x111c0ee803f00b6 0x176c445812d054e 0x155c49a403f8b4a 0x594051405b839e)) (q (w 0x6c424b40a388f2 0xb9410b41b188f2 0x67c50d41c38aee 0x82e0df89fe83bb) (w 0xd4a10cc3a91391 0x2dc40e7819f04ae 0x67c1298afc84b7 0x8e212fcb7104b6)))) (q (q (q (w 0x67c12f828914ae 0xef41ae40f581ea 0x97e3fb80de8473 0x2c39380f50d5a) (w 0x9be0c58afc81eb 0xa245b0805314c5 0x9bc0058b71033e 0x96c267819f113e)) (q (w 0x94c536828884df 0x133c13781d1074e 0x96c0cf800b0ed6 0x1c9c07a852d16e2) (w 0x14144a380f58016 0xd7c41b897484b7 0xeb435b86b3121e 0x21a137c41d0d66))) (q (q (w 0x140c28286b50aca 0x1264125835c8517 0x279c19883b90d52 0xa2c35a808712d2) (w 0x9bc23b85030a0a 0xa9e35586a10d6e 0x27a2196c2c91361 0x21c01383318052)) (q (w 0xa9c35985050516 0x9e23b826f0d6e 0x21b2137c19f001d 0x12ea145c44d089e) (w 0x1bf41db42a785e2 0x83c25e83931112 0x137424e81cf06a6 0x73c15c8a550342)))))) (q (q (q (q (q (w 0x15542cb81a709fa 0x78402d823b05c2 0x68617082fd046e 0x2c0d081c50099) (w 0x2c0e5804c8343 0xd2c1058732834f 0x6842a7848b087a 0x78456981bf07c6)) (q (w 0x14c417082ff034e 0x2b4c0df854a866f 0xd2e0d3833703c2 0xbfc46381670efd) (w 0x6841a5818715a6 0xcde17083370b2e 0x68426f84c10e65 0x2c2aa8a171356))) (q (q (w 0x2b4c0db81bf05c2 0x69c19b8a1303c2 0x68c1108ad2866f 0x1cca1a5c2e10016) (w 0x6841c543518342 0x8fc17e43598016 0x13840f3423f85c2 0x2154190839283cf)) (q (w 0xd94282896286cb 0x21c576800b0032 0xdea1b2c1a1066e 0x3560f389ab01aa) (w 0x2b4c047808906c9 0x25411f81e101aa 0x59c0d3800b0272 0x1bb444086bc8113)))) (q (q (q (w 0x59c57680950112 0x2c00c83370272 0x16d44bd884a8113 0x130c19088730c32) (w 0x6dc0df8a9f09be 0xb8417e82210486 0x1414033408f8696 0xcdc0d38019011e)) (q (w 0xd64044813906a2 0x2c04a81a1010e 0x1ac40678b1e80cf 0xb8403382fe8113) (w 0xb8424482fe80cf 0x13a033c0670342 0x32c013404f895a 0x3561dc893a811f))) (q (q (w 0xdf20b3c42f0261 0x112c4e741a1877a 0xad42ea41a78866 0x47c1c1826c836f) (w 0x23c41941bf81b6 0x79e4fd84b6811f 0x2954124811706a5 0x155c5be89890572)) (q (w 0x16bc2e9800b0e9a 0x18ec02c8386822f 0x88605b847b0656 0x1ec208bc1cf022d) (w 0x1e94198423f8a06 0xc092424380f6 0x1a6a092c243000a 0x4f435c879707ea))))) (q (q (q (q (w 0x1e9409c813b0282 0xb8c54a42438db2 0x8743da88bf1496 0x2bcc17b866d06b6) (w 0x155c52a82c1077a 0x222c2f387710f4a 0x25f42d687bd022e 0x21743c5874d01b6)) (q (w 0x90c11f87ad016e 0x2bc05a86f70db2 0x2a742d740b58212 0x1d3419080db12fa) (w 0x1443c582430732 0x88437b807900b2 0x14608484f50c76 0xbdc3b84059934e))) (q (q (w 0x92415c82c11312 0x1ef42e985e704fe 0x4240e640b78b5e 0x18409a86f6822f) (w 0x1ef408b8a3c8443 0xbdc13581178bce 0x85c47b821d1636 0x8fe4c487710582)) (q (w 0x1ed45a189c70cd9 0x9fc12482bf0aaa 0x87410a86d90326 0x204444588650ba6) (w 0x1bdc2d685af016a 0x1e403d82210c76 0xb043a6823f00c2 0x7c211fc9890ee2)))) (q (q (q (w 0x1e403d863b016a 0x2cdc08b82f683e3 0x7c410b88f7043a 0xb044c48771047e) (w 0x227c4d341178f4a 0x2d412b82b683e3 0x7c403c807b0c76 0x45c4df4217822e)) (q (w 0x9240db827e847f 0xe642ab835b0572 0x42410b874d022e 0x2d44e6820f0326) (w 0x8fc092878b005a 0x15dc05b81cc805b 0x1440168606816f 0x1d340c9820f016e))) (q (q (w 0x273410e8109042e 0x86a016c23f016a 0x2d401688dd1246 0xcec408402d847e) (w 0x1dc40a4821d00c2 0x1e9405a8215158e 0x1bdc3df807b0c76 0x14647c80770d36)) (q (w 0x36c05c89490f15 0x29942ab874d057e 0x1bdc02880c7134e 0x23e403d863b016a) (w 0xde43ed40518f7e 0x32c3c586b90206 0x2de05687a501b6 0x4e40a180ff0d71))))))) (q (w 0x9fc2ea858f0442 0x92453180ad016e 0x1dc34d86f7057e 0x12743d681b90326) (w 0x1ec31d80b5032e 0x6543a687bf11f2 0x28c55700a2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136347831377948),(3,16711606407),(5,1581239),(6,1026919682631073939),(7,136901748514982),(12,14362787926),(13,6862603171667795763222),(15,123160269013145),(16,15033884705),(18,15369502753),(19,123709487775768),(20,102816082485383),(22,614074783224741730365909237782),(23,118210386116641),(25,117660295028871),(26,9335065932720569057433),(27,3394592755167879487510),(28,435805674616520401644369838214),(30,122059750563975),(31,8457992603826039293959897564266513),(32,15436283928),(36,127558852731046),(38,1139513522277163178),(39,134702188298408),(40,9150427329908933206136),(41,7084337948808533295243),(42,7708172341677331189921802071990303),(43,999913479774519435),(44,74961591958699139553968248),(45,134702725243055),(46,9298280535913150210228),(51,139102583791803),(54,163421989087055435124835434502),(55,102816619552880),(57,123707340480647),(58,8412728695498912964743),(64,1004398384549871750),(65,8412557571358933221526),(66,37782510801555876745568270),(67,1425454),(68,846818694612989590738297348151),(69,86447494099212237502341152),(70,1139536065151049873),(71,1013393482733314071),(72,105562780344367),(73,8412719703144877359272),(74,117659959230487),(75,62126769315868),(76,76166458999160563472531487),(78,239478555724302879372056982676053456799775627191435274),(80,12987052816778589241376),(81,1026944424864129177),(83,123709890822174),(84,14362820694),(85,160949132097927575430135726094),(90,74960300686613979885363320),(94,544999332425162777),(95,16711917781),(97,8486340044054479618216),(98,37781108803955435071840270),(100,37781108803955435071840278),(106,9187491980683735384147),(107,837769589873172507),(108,37783101264017565484982304),(110,188031052603479),(111,1040432130981830790),(120,117659959230615),(121,16711868617),(122,127005874454574),(126,69823657405504043420336230),(131,9298194876801996939296),(133,136903762043084),(134,86749614598901636551639072),(135,1126024165214027944),(137,157785824878614),(141,11806479223652350337056),(144,13651712129605378203703),(147,12618009843415447429145),(148,8412728729588269785233),(151,188030850195478),(165,12987016787981636984849),(167,10201727009),(169,83570400698401),(170,138553633235119),(171,9664471073),(173,83572547919905),(174,123158188458017),(175,123158188392481),(177,127006143799431),(179,477898050077183346066248122390),(180,105565264421008),(181,123708011569297),(183,139103187722413),(184,30225064158939170161885194),(185,1544764912113598486),(186,122059079426187),(187,91819019944070),(188,94018043199622),(189,127005875363891),(190,124804368777350),(191,139104932864213),(192,95117554827398),(193,12886081569),(200,23757373539),(204,8486511163792654278743),(205,1121523313359118505),(206,36574175444388092634726425),(208,3210048751039303434262),(209,846779546498138282),(210,1121515066954801321),(211,567633029930309882286298955865285592301590),(212,8486322025807343861928),(213,2515266397298923009770605854867484),(216,8412728729037708722318),(217,1026919682631098536),(218,626473226929705883598476247192),(222,4612208481068501950493),(223,3615953684053937610766),(225,1017936123144822954),(228,15033958433),(234,837765199746654346),(235,1026921332435419304),(238,8523238035801190350995),(239,1414190210337841178),(240,9334921798841533825192),(241,117570471175457090184601610),(243,9335174022963004014773),(244,1116998272919207993),(247,124258371461295),(248,9150409315510423502968),(250,124257364730029),(251,968374535333167216),(252,8412715216040072102030),(254,86742825904327641916506138),(255,100615112966278),(260,76171514118675878886400139),(261,127006882013353),(262,3579064714899308666909),(264,1040432130981740683),(265,1040450275607920774),(268,123709957972166),(273,1035907086716248113),(274,9335061411529963667552),(275,123709823656081),(280,2271877479334687806636249575604240),(284,3615953684053602189343),(286,8412728725739174199456),(288,105565264421038),(289,1116988922908647455),(290,19647221500728248306376718),(291,19647258430245742634549270),(295,563016477834666013),(300,126455918198952),(301,105565398114368),(302,188022327369750),(303,127005875363993),(304,1121520015158812705),(307,114859759342597481028821024),(308,136904701575369),(311,1121523313359118511),(312,10201464865),(313,6899906540717217112215),(314,1008925627905581208),(316,1126003273486385295),(320,11806758476516061282336),(321,123155503128607),(325,14315123814493904764994),(331,11806208973589042167833),(332,11806208971939439173661),(339,1008889883777048600),(341,124257431937199),(342,106114616926241),(343,19647258389713345988214801),(344,10201341985),(345,344407298161287724538416036308078697906198),(357,1116998272918429726),(358,12482502683),(359,123617277192009961460531234),(360,1666456662535790647),(361,1670871199909281824),(362,9335065932722649694272),(363,9150422813657874776121),(364,1121523314097250473),(365,623979815102010527847521976350),(370,1126024166623232143),(374,8486322025807343886504),(375,53328528785433),(377,1139534415615557660),(381,9150449853955188408377),(384,26106183779),(386,15436914801),(390,14564114486),(391,9150404794861318774800),(392,14794739153262386675778),(401,1765467133854670854),(402,122055320805451),(403,136904701657289),(404,3394570222326268510230),(406,114857140314784724117102651),(409,1116998272918880313),(410,12214657078),(414,37782510923153066684571670),(418,138550947881021),(420,8486502190684971319430),(422,129757540212911),(423,1008925627570028688),(425,806240551976616082),(427,3579064712150798041117),(430,3615931166055465336863),(439,1042415336882693115867868577814),(440,61479310120979652655408114430147624994),(442,1035908187906162735),(448,137452980904106),(450,824258249356419210),(451,999910181239644299),(463,1035927976699158551),(465,100617461899411),(470,125359426797777),(471,125358554357905),(473,1139516820744954001),(477,1116976274834137118),(479,837722860897443871),(482,14429634695),(483,14363025559),(484,1884190),(485,564568062649862405480688976026),(486,1040453574210543824),(488,138555177099433),(489,16617236399593237087901235419493253126),(494,123155503128606),(501,36888044494666713761447073433597984782),(506,8412728703745720000657),(511,3394592740324405362710),(512,11585424569778664038426),(522,138553901154417),(524,1876015),(529,819754099772031030),(532,136354945843415),(537,1032518466546460651166682767386),(538,137452510912685),(539,102262097829915),(540,7516725281),(541,3579060207449847046166),(543,9150593986187239162008),(548,1558290556013469727),(559,9150404781668655423511),(563,1425521),(567,9335178527112991244492),(568,16913268957),(569,619034704110857561172987797638),(570,16913244361),(575,856680804126118004300785467398),(582,3394597274162481569814),(583,124825907809688310046449686),(589,8412728725738905321619),(590,1884387),(593,33853944681719847509622818),(594,24832032869),(600,1425438),(601,4612055343835482660889),(603,139104932790453),(605,1008911879848075288),(613,15436562490),(614,436897544447172630),(615,102266863739049),(618,554652147266809534891753209882),(619,128108541313192),(620,136128400686889749762659555718424179056646),(621,127006076756137),(636,26296202859679909463449626),(637,126453636219014),(640,138554371571884),(644,222108865839150),(648,36574175444400737622622240),(649,37783211921946417352228890),(652,14362001441),(656,15033565217),(660,1693419986251063352),(662,127005875372207),(666,105562780860449),(667,4464526444836145258527),(668,9297595910697819308054),(669,122059079671947),(687,37783211994006760236449824),(692,1558293304792539167),(693,16913318012),(696,1544767111539646486),(701,14351864145614343323654),(703,14499438098204019736582),(704,14315123789751604543522),(705,14942159955973048975366),(706,12987016787981905428497),(707,15089887040847405711394),(709,2072801),(710,55310754594347283441254431),(711,3514655),(712,3547451),(713,4612172457770182328380),(714,837768498281513018),(719,3514649),(720,3547417),(722,3416349),(724,3547421),(725,309517654212945806846964482062),(728,824242854582894678),(729,9150593972441799458873),(730,3547423),(731,118761685909639),(732,14647165183078376472610),(734,1126034609567867034),(735,217710819328046),(736,137454121509003),(738,96218878451854),(739,9298122867041077305433),(740,1884207),(742,102816082632846),(743,37781330205429911982964758),(745,3449143),(747,3547447),(748,3383611),(749,3416379),(752,13872496542762679066649),(753,106115489980585),(754,80273610948638),(759,3547457),(760,3187043),(761,3689727158897085054986),(763,14647165200672710262850),(764,106114617442449),(765,14942313105852063088706),(766,15052993570294320398402),(767,921139227927490594241308688466),(769,4612231016111217016920),(772,9150621010532305518689),(773,106115422855195),(776,3383639),(778,3579082729849721454614),(779,3514711),(781,157785422118938),(782,3394534208372723671062),(784,3514715),(790,1035933474257379361),(791,9187577550721627865222),(792,3514721),(793,37783211944467164335308832),(795,80273610948720),(796,80273610948636),(799,123709554950289),(800,2398328957001978265617),(802,75566387031512915113230478),(803,9224214310052397531275),(804,55009888365154212403134496),(805,1414199006430904349),(806,16711835794),(807,1026919683100868776),(808,1008923974476439599),(809,3416435),(810,3449203),(815,11806461178467179749408),(816,11806208973589243494429),(819,122059079401553),(820,3383667),(822,1558314196050108445),(823,127558852821207),(824,76473745596118427655340192),(827,16926990841650492131713038),(833,1558296054108479519),(835,12987070839973862440977),(836,4464634531228745654297),(840,19647110820264355939172366),(850,810742502202212376),(851,27808503850348464511860761),(872,1544767109928837142),(879,1950089428668399638),(880,12618536822296612962326),(893,1040450825363832978),(896,9298167937124090740825),(902,963869287847886934),(904,1008886590141939808),(906,10551929453568162258973),(908,3247018802578203074582),(910,127008761045127),(912,1135006073687965820),(913,37783396371375504717447200),(914,2213875031462281166870),(917,111612712337542),(918,15033811040),(919,2048215),(921,1884334),(923,563016481458888792),(924,9298280530967361233056),(928,1008923974476628057),(950,139103389171882),(958,127008090284182),(959,9187577550176570228888),(962,11807051219840843251744),(981,7084207325725359611937),(989,1425511),(990,3383583),(991,96218677321867),(992,138553498247198),(995,1288061931168718870),(996,122059549188238),(997,122059549434001),(998,1589806406348177440),(999,1126006022265495725),(1001,3449209),(1003,1008908577555079195),(1004,9298285027968979140778),(1005,1026940026482163865),(1006,3247018787734728941582),(1007,1139547610225057952),(1008,1035930175721955355),(1009,13023838195441448722446),(1011,79171347423262),(1012,4612122915975593197590),(1013,1026919682631073959),(1014,80274080784430),(1015,1139548159443640499),(1016,1013431975237787790),(1017,102816082608270),(1018,100617059221639),(1019,100617059246215),(1020,7516987485),(1021,10551929455768729026591),(1022,105560632959035),(1023,94012136865822),(1025,1288061931168718862),(1027,7896044216647773003834),(1028,10551974489564368805902),(1029,2629947),(1030,1040456872677785742),(1031,1044962122311065775),(1035,252569087859940504999859339296),(1037,37782510891631169639940128),(1038,125909182128248),(1043,3383643),(1044,194069976989770),(1046,2580767),(1048,963853889651286044),(1051,127008023118026),(1053,1139536065151606984),(1054,74961665921321318558793817),(1055,9335178522163108225184),(1058,3383607),(1060,33853944717761840547381292),(1061,385054),(1064,3449175),(1065,1292580927314640918),(1067,3088727),(1068,1116992773347090489),(1071,1396148323769171990),(1072,9150593984536427307062),(1073,12654903332112488210463),(1074,3416445),(1078,14315123807345938333762),(1079,139105000005820),(1080,1022435325195247754),(1084,16779059415),(1088,3579064714897765146646),(1091,1414163272303042586),(1093,3416411),(1096,190221686333466),(1101,103916131229862),(1103,1040432130981970062),(1106,19647110820264355939139598),(1108,554655172754491308109415579679),(1109,8191327264458348617875),(1111,1040432130646196270),(1112,1117015867252408409),(1113,1292599619347537945),(1115,2040037),(1116,2535548817783202240660741470543901),(1118,16913268829),(1119,137452511010989),(1120,1135033564834160779),(1121,123159598211216),(1125,37783211921949166198521888),(1128,68915671624575129729958038),(1131,824254950485975175),(1132,138555109056542),(1133,9150593984536695742522),(1136,1396148323836420118),(1137,963868736749756550),(1138,4611978784841914384415),(1140,6899906538516784431238),(1142,102816149790862),(1145,1666385743700254775),(1146,1139548160517701813),(1147,103915594293390),(1148,96218677321870),(1153,563009332015751197),(1155,127008023068814),(1156,864759852227338299),(1159,1026944424662982860),(1160,9298194953227652661418),(1161,1121521666642092236),(1163,4612231001814813843478),(1165,14832787602),(1170,549708248927772503640134795290),(1175,15033229408),(1176,10551929440923711389721),(1177,1135044554849861766),(1179,2213875024315052974102),(1180,138544975421470),(1181,9187491980683735875734),(1183,11806479192865420607517),(1184,29319698112917294823981078),(1185,29319698112917294823981070),(1187,15436611648),(1188,127008023134358),(1189,138545981825085),(1191,3579082729849385910298),(1192,522471439019425866),(1193,2804242887868810346502),(1194,1126002722589589565),(1195,16926990841650492131721238),(1198,106114214789265),(1200,1135033565102694575),(1201,7516446747),(1202,1139536065151377561),(1203,16913318075),(1207,19647258443769187041280026),(1209,123708011675801),(1211,136905574064343),(1213,10551929453568162258958),(1214,10551929453568162258970),(1215,116009685147786),(1217,136904701575337),(1218,9224214307853374431371),(1221,4612208489316382900256),(1223,12482723887),(1224,2072791),(1226,122059750981647),(1229,127008090284242),(1231,1126002723126591515),(1233,136354877866097),(1234,1035949974448627851),(1235,16644882552),(1236,842273747645841542),(1238,112443752373287389384835154),(1241,3394597274164025049110),(1242,15436873824),(1244,118761685704839),(1245,563013730599133213),(1246,14021083914122044071965),(1249,4021727996733640753158),(1250,999917878962192582),(1252,122059751006406),(1253,17833722122367609568706582),(1254,792729753094414482),(1255,3394570237169742635030),(1256,9187505493132288123089),(1257,116561924391024),(1258,111838256409773803523727442),(1259,15975443353523980730400),(1260,931024605758134528723592339478),(1262,1818811),(1264,12886147105),(1268,1026938922607952007),(1271,6510321694),(1272,8302034751047320739985),(1273,1013431975439179921),(1274,127008962429102),(1278,188022394642454),(1280,1121521666105114777),(1283,139102986518701),(1284,8302034750498034417817),(1285,11806479192865622130720),(1286,11806479192865622065184),(1287,139104932921525),(1288,139104865444013),(1289,1139547609687875765),(1290,1004405533187612826),(1291,9224218816401273946282),(1292,441401147832811542),(1294,136903694917813),(1296,2072798),(1297,14899830955),(1298,9298280535915163713736),(1300,96768432914478),(1302,1418684465659994141),(1303,1288131750157082646),(1305,188022394642502),(1307,1040450275607961738),(1311,1121515066753458342),(1312,1418650926796947470),(1313,576949579732933284546512797830),(1315,1116992771535577142),(1317,1040428282691272873),(1318,1126002723327918234),(1319,137454390165674),(1320,15436529718),(1322,1126003273486385299),(1323,117657945956491),(1324,16980222122),(1326,14966702233),(1329,98416425255046),(1330,127005875363990),(1331,788210208669253766),(1332,11806208973588706598929),(1335,127008761372838),(1337,1666395639640449079),(1339,1008928924962914351),(1340,15369691238),(1342,26296313544650700127199258),(1343,8412526041763293757582),(1348,12617969311018801094687),(1349,102262098026547),(1350,1950160895380545558),(1357,98967590600734),(1361,864790096045736000),(1362,563016479378202653),(1368,139103388950701),(1369,9224214306203972616334),(1371,1135009366920347677),(1374,123157785321530),(1377,9298172445126060310688),(1381,1026944424327389329),(1387,1139547610761617589),(1390,136355079987368),(1391,1585335794821431328),(1392,1121523315976298665),(1393,1139548160517439581),(1394,123708615549073),(1396,9150404799260976144438),(1398,1117015867252736089),(1401,190221350682650),(1404,7121253957703338098718),(1406,102266863780006),(1417,96217066496030),(1421,1116991675178483832),(1423,12618581870388051640342),(1427,10403111050),(1433,124806650757288),(1434,9150625516330956480680),(1435,8412557571359201657000),(1438,106115422871725),(1440,138546586230896),(1442,1126011519890841770),(1446,1022417732472488078),(1448,8412557571358731862166),(1449,8412557571358731853959),(1462,1135044560218890410),(1464,127005875388591),(1465,8523422685585472848022),(1467,1040437628540108969),(1468,106115557187614),(1470,1040437629345456297),(1472,1139513522210095258),(1474,1008905284121591904),(1475,483355),(1478,963870386016215063),(1479,1035926881885814886),(1481,11437373169657520111647),(1488,1103504516803125429),(1493,1819515829424324652),(1495,102266863665299),(1497,96768768688267),(1501,136905574064281),(1504,37782510891627869292978198),(1507,8412728729588270301396),(1508,1558298802887548957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252401680db0f15 0x7cc37b81a90486 0x298c05c8b1b0e9a 0x295415f8a4d04ae) (w 0x1400480b50aae 0x1ec0c040ad80a2 0x2c6c0f988f71766 0x2b40288a4d057a)) (q (w 0x2d4422f878a816b 0xb402c80c708f6 0x1443d281f30486 0x1e2a05bc0ad139a) (w 0xb402c80db08f6 0x90c016c0ad00a2 0x1443d28b370e9a 0x14605a80b70572))) (q (q (w 0x52401681f10e99 0x1f3c11a87710d36 0xae41a9820f00a2 0x2b405a89cd016e) (w 0x60a016c5570dee 0x21c09c802507ea 0x960e489e10a0a 0x12641b740518ede)) (q (w 0x22fc0e581a280b3 0x1b5a056c5770316 0x179c14040b58002 0xb2415240b78f7a) (w 0x13f40f340b9823e 0x3fe0c78ad700ce 0x124a081c30f0d1d 0x76417b411788f2)))) (q (q (q (w 0x2ccc25484c0824b 0x1ff43af41498c9e 0x274c182831e832f 0x192a0d1c10f06be) (w 0x59404741a9945a 0x5860b085f8836f 0x10fa0dcc8b31261 0x23434541cd8626)) (q (w 0x7c6033874e83cf 0x1aa4362813b0dc5 0x4f40f3874283e7 0x7cc37187470282) (w 0x4e418141e78d8a 0x1a2c23c812883e7 0x50409e86a90e86 0x1b143a386e30276))) (q (q (w 0x4a40f384708253 0x4f431f868a8253 0x1b8c36281390252 0xbcc2ba4129861a) (w 0x1b1c0ac8756841f 0xf9408041598ea2 0x1c440a086388203 0x8860728710842f)) (q (w 0x8fe36385370db1 0x8fc09d848d0d55 0xed44f886710806 0x23c23c814f0272) (w 0x1464141800b03ce 0x112c41d89e100ce 0x4ec369423f8506 0x2b2c11e413b8d66))))) (q (q (q (q (w 0x11ac236813b047e 0x4ee09c814f0506 0x33c35380f70919 0x146403386e5022a) (w 0x53c35e83b5047a 0x11b405386f10d42 0x79c09d844b0272 0x4ec1ee89e10016)) (q (w 0x4ee2c5852081ef 0x146411ec4270c7d 0x20740f085950a6e 0xd4046818f031a) (w 0x2c0f381390896 0x27cc179813f05aa 0x27cc053847901ee 0xd609d80f708f2))) (q (q (w 0x1e4a0f0c3bd1365 0xf5c1e141e78c5a 0x14c417381b4847f 0x9b6293868884d7) (w 0x1d0c3ab80cf11c1 0x27f41258172854b 0x3d20b9c403061a 0x112c15942b594ee)) (q (w 0x175c15242b38c2a 0xef40938766854b 0xef409342b78522 0xafe207872c857b) (w 0xb561a289090ee5 0xcb2170c45d1121 0x209c52382e78ce6 0xbce22e82e11376)))) (q (q (q (w 0xb24163820f0f51 0x12ac25683170582 0xbf628187a0841f 0x6340c78189171e) (w 0xc0e20c808685ff 0x12a425382ff101e 0x83c08f8724860b 0x12ac253834d0eb6)) (q (w 0x63c0c6870d01b6 0x624551866f0312 0xc143a3818d031e 0x129c25484c10326) (w 0xc1417e879d13ea 0xbf4260879c841f 0x1bc2182c4a9094e 0x1034288420f841e))) (q (q (w 0xbac437430f8526 0x1fd2175c18d031e 0x154c175431381d6 0xef40d486d285d7) (w 0x114453c832d8e1a 0xc0c40787470496 0x83c3c884a9094e 0x62417587210eb6)) (q (w 0xbfc257818f031a 0x12ac253834c841f 0x83e3d08467041e 0xc7418d855308dd) (w 0x19bc19642eb88fa 0x1e84281879d08a2 0xbac39084a9094e 0x92c0c4818f031a)))))) (q (q (q (q (q (w 0x1d6c107800b0e8e 0x19bc0d142ff8aae 0xbfc254831d062e 0x68e0c78189094e) (w 0x11440d1883d0c05 0x6343d0872108fa 0x22dc3d28189031e 0x36c0d041a385d6)) (q (w 0x64c25f870d0642 0xbf4182879d14f2 0x129c4ee875b0496 0x83c00587470952) (w 0x2a6c0d1879108f2 0x6260c7818d0312 0x1eac388408d811a 0x63e0af8071031b))) (q (q (w 0x6861f688570a8d 0x14140438b130421 0x26e42f286f50792 0x68e05983c707e6) (w 0x67637b83bb0339 0xe62107c8290905 0x84c1ba421188f6 0x2cc10880710fda)) (q (w 0x2712108c3f31372 0x1ec2175c3f308f6 0x1dbc452829f0c5e 0x14141c883b7004e) (w 0x39c23d800b018e 0xfcc4dc80b3010e 0xc5403081a30422 0xe1c17583db0632)))) (q (q (q (w 0x21c0c1809108f6 0x84423d800b070e 0xfcc4dc80b303fe 0x186a073c47b0732) (w 0x39a0d1c7c7023e 0xfcc4dc81ff06c2 0x1d5a073c3c70166 0x5343b742118346)) (q (w 0x39c1fc83c685d7 0xb541a2875081cf 0xe6c1ad820e85ab 0x8c015803d0732) (w 0xf643183ec8057 0xaa107c4510055 0x16da015c6ed1272 0x2cc07380ed1186))) (q (q (w 0x11ec1f983f9138a 0xd8427d42fd878e 0x39446183cd0722 0xfe44e280b305fa) (w 0xbf61e3847b07e6 0x2cc072821309f5 0x119a17fc3c707e6 0x1ecc3b180298052)) (q (w 0x83e06381a3041e 0x83c3ca80290421 0xd6c1dc802b018e 0xbfc07680230732) (w 0x11ec1fc80b301ce 0xa61e38991078e 0xa407282170bc9 0xac4015c0b3078e))))) (q (q (q (q (w 0xa0c376420f8052 0x5d4014802b041e 0xf1c1fc847b05fa 0xae0d187628053) (w 0x12420bac1a30e75 0xf1c1f9847b1236 0x2442107c0b30052 0x83c1d483890eda)) (q (w 0x28dc0bc818102fa 0xf1c1f980b30046 0x288c10d40238052 0x60623d839908f6) (w 0x1cba107c6410edd 0x6043998a6f09c6 0x11ec4bf80230732 0xeb2011c3c707f2))) (q (q (w 0x594051849707b2 0xccc10741658312 0xec442585050d32 0xfe40638057010e) (w 0x8c00180ed02ca 0xfcc01480b301ce 0x2cc32683c708f6 0x11ec1fc80230a76)) (q (w 0x10840fc4003878e 0x8e0c4847b07ee 0x1f6a014c189063d 0x6241d640b38312) (w 0x3b60c4890e81cf 0x244a0b2c18903f1 0x62400641818312 0x7e60c48a00801b)))) (q (q (q (w 0x2032107c18913d1 0x6244b242178312 0xbfe0c48b5285fb 0x2342181c18916e5) (w 0x62404943058312 0x6ce0c481b28127 0xf2a0ebc18903ad 0x62424d43158312)) (q (w 0xc660c48a7e862f 0x1faa18dc189075d 0x6243ef431d8312 0x20e0c48082863f) (w 0x6c2196c18907e9 0x6245e341b18312 0x1d60c480748663 0x2742051c1890145))) (q (q (w 0x136407d41898312 0x10ea19bc36d01f2 0xcee35086eb012a 0x12742a584b906a5) (w 0x55402d8a550572 0x178c54d80ff0ffe 0x7ec59e855716f2 0x284c3e040ff8dca)) (q (w 0xc3be43458896 0x42e085834b9336 0x18642da87150d95 0x11ec3ba80db04ba) (w 0x9740a086ca84bb 0x23ca12ec4790eee 0x11221a6c3090616 0x195c3108309060e))))))) (q (q (q (q (q (q (w 0x9744ee4307869a 0x97637483070ea6 0xc1e3bd85050e51 0x3b21a6c4250695) (w 0x299418342198432 0x97439f812f018e 0x1de4281877a825f 0xd46282877a860f)) (q (w 0x11ec29d887114c9 0x67c1a9ca6f0656 0x185c1a9812e86b3 0xc2c12485230cae) (w 0xd44394819f0612 0x2dc412e873f060e 0xd44394825d0e7e 0x10740b2412f860e))) (q (q (w 0x59623c832b0696 0x9763cc80670ecd 0x21443b2840f0dc1 0xc1e3e385af08f6) (w 0xa2417b827312a9 0x4cc3de85e7050a 0x1fcc10a8061043a 0x67c0fd80f5039e)) (q (w 0x9ce299802881eb 0x74c0e582ff02f1 0x2acc5268318850b 0xbb217fc1cf0b9a) (w 0x50c37342ed830a 0x56e0ad86ad0d1e 0x25216dc7e705b5 0x1982144c0c70512)))) (q (q (q (w 0x31c10b415182a2 0x21145c9827d0032 0x81c10082f90bce 0x2443e6430980c2) (w 0x1e541cd831b090a 0x109c05984211392 0x29743be832b0806 0x32c06d86b70032)) (q (w 0x1d2c17881fb018e 0xccc3a583090156 0x1e1a048c5c905e2 0x22e436a40ab8332) (w 0x1ebc3cd87130de6 0x3a0ccc12f0f26 0xbfa0ddc54f0376 0x25ec4be80610212))) (q (q (w 0x1c4076834e85ff 0x1c61cc839107f6 0x1bd421c894b0b55 0xddc25140ed8f66) (w 0xd4609682670617 0x16944a5871701da 0x24fc0d785ad10ca 0x179c3c286d70f66)) (q (w 0xbc437a81330f7a 0x179c3c280ed03ca 0x1bd417881330f7a 0x7ac2c18baa81db) (w 0x29400a8369008e 0x19b4223812d0ac6 0x209c2d288650262 0x11742f385e90f7a))))) (q (q (q (q (w 0x2944e141e5825e 0x29622e866d088e 0x209c2d4867306a1 0x29622e80a50c46) (w 0x111c04d836b12a5 0x16a4413812d0256 0x2942b1867d0ce6 0xc2c2b1409b88ba)) (q (w 0x1694432812d04ce 0x1a404d81310b5a 0x23b4043821f00d6 0x24fc3c281af043a) (w 0x1174076806103ca 0xbc438b87b31296 0x1202034c6d70dea 0x1d7a035c7f902a6))) (q (q (w 0x194c539409b93ba 0x4ae2ab82fe814b 0x4b63af84371395 0x1dba0a9c4b50a11) (w 0x1d7c29f80670502 0x54c0df89ad0a3a 0xe64030807d03f6 0x12442fd865d0762)) (q (w 0x100c190833908f2 0x112c22b845b06b6 0x2bcc4fe83f10f66 0xfa41de82e11122) (w 0x1b5c3cf8009000a 0x21442d686531116 0x4c43de85e70b5e 0x54e09786f512c6)))) (q (q (q (w 0x162c3d989bd0135 0x219444585db0dae 0x1bd44b181310b5a 0x26e0a9878908ee) (w 0x100c21381e10f11 0x2343d9845d0c7e 0x4e4138813d0d32 0x1bd44b186d70136)) (q (w 0x6a406a87b08137 0x117423b824b049e 0x3544b0875e81ab 0x36c3c480c70f66) (w 0x1b5c399858b093a 0x2404784270426 0x1bd404d80db0f12 0x258c034409b800a))) (q (q (w 0x265407640698dea 0x258c18b83a906be 0x2c3b784390dea 0x7dc36b87b308ba) (w 0x26c3a584770012 0x1adc5dd87b081ab 0x6f406685251682 0x3543c483bd0652)) (q (w 0x258c36b87b308ba 0x2c3b784390dea 0x26e2c5809b0e96 0xc4206ac12f0bed) (w 0x4bc2fd40ed825e 0x6be097886c82a7 0x15ea0dfc12f0bf9 0x4bc2bf41e1825e)))))) (q (q (q (q (q (w 0x7ae097881683cb 0x22e2109c12f1091 0x4bc0f1421f825e 0x99e09783d283c7) (w 0x1b204ec12f0139 0x4bc145406d825e 0x4be09783368517 0x74c1b0838100e1)) (q (w 0x20419580570aae 0x3ac074806f0006 0x11dc49d400383ee 0x1c615080a880af) (w 0xad2074c00b04b5 0xa0c1ee40eb8016 0x52618e814883a7 0x22a20fbc4790661))) (q (q (w 0x2243c0425b8506 0x1bc00187328113 0xa0e03787328007 0x1ccc1a5840300d5) (w 0x258c099406b80de 0x16d4399821700c2 0x1ae037806b0c6a 0x1ccc15ac6fb0695)) (q (w 0x1bc03587950136 0x1f418d89c880d7 0xad421080b30012 0xa0c195834b042e) (w 0x11ec00183c500d6 0x7aa001c06f0dea 0x1a42c587950ff2 0x1e24005876f0e2e)))) (q (q (q (w 0x1cca001c4af0006 0xcb44f0406b934a 0x1be09c81c90306 0x1f606d885312f9) (w 0x1d2c3a185850d15 0x9340f081ae8507 0x83a126c27b0a52 0x1c044fe407b80f6)) (q (w 0x22c2d7885108f2 0x31c057814511d2 0xe8c14386bb0df2 0x1dcc002800904a6) (w 0x163c681d70016 0x7442e080791699 0x22f408883fe8013 0xa4c4ec408b8db6))) (q (q (w 0x15341348272841f 0x1dba139c1f904d3 0x32c09642b58872 0x85c05442e18522) (w 0x4b427c82ff818e 0x4b621b875f0496 0x18da0cbc2f1032d 0xff4014803b0782)) (q (w 0x3cc03d806d0f96 0x31c068842d08f6 0x25f409880150152 0x221c2ef858f0266) (w 0x10dc3af8717032e 0x1fc0fd82e10d6e 0x1a6417882770666 0x17642f382f50452))))) (q (q (q (q (w 0x163c0998201010e 0x1d7c4b788870bbe 0x18c0f14015886e 0x542c082310077) (w 0xbd4100828f051a 0x163c2f381330262 0x221c4b785df0bb2 0x10dc3af87170f3e)) (q (w 0x113c1334015832e 0x120424283410022 0x167c31880fb01f2 0x9ec4ab80430baa) (w 0x10e06581470cee 0x1214008811d025d 0x3ec09888090902 0x51c2cf858f0c62))) (q (q (w 0x146c4a740118196 0x784076811d089e 0xf5406085990b36 0x3e41a38013013e) (w 0x4e131814701f6 0x5c227833f0499 0x20242408485023a 0x16843de86350262)) (q (w 0x151c13e80130b3a 0x4433585d50bc2 0x106c0a380cb0086 0x4e0a382ee8023) (w 0xaa200bc2eb0de9 0x2a2c3a540439482 0x112c2b987c080db 0x1fe532808680f7)))) (q (q (q (w 0xa5404fc0cb12ad 0x197a068c24b0183 0x100207cc8871016 0x66c26d40fb8bbe) (w 0x4ce0dd81a4825f 0x57a0a3c11f0ea1 0x8820cbc2350466 0xefc372419b81c2)) (q (w 0x786156801e834b 0x53a000c24f0001 0x9c423381d302d6 0x2d605a86da829f) (w 0x1a7412789dd0d19 0x62405a813d0d36 0xd424b8475014e 0x53c23d84270926))) (q (q (w 0x8f409c800b0252 0x171201ac139029e 0x53e04380a780ee 0x50436b416b8a0a) (w 0x50628287950dea 0x7cc11d8087006a 0x85c011834a8313 0xd40c485208047)) (q (w 0x27820c4c183006b 0xc601a81890062 0x4120c4c03513c1 0x4e40c480e5084e) (w 0xc601a81c90062 0xd2a082c31b0729 0x11ec24b41898806 0x5c3ca41e38272)))))))) (q (q (q (q (q (q (q (w 0x5e281801683e7 0x24bc01a834b03ce 0xeac059834b03ce 0x80601a815d02be) (w 0xd410083b10305 0x56c504815e8307 0x56e01a813908f6 0x21a0f1c18303c5)) (q (w 0x78c0e4420180ee 0x1eec0f341e3806a 0x1f2c0f18427006a 0x10ac210802908f6) (w 0x27840f1818302b6 0x384017415b806a 0x109c018818f006a 0x10ac07e803503c6))) (q (q (w 0x12bc23d81e30842 0xbe01a89e102b6 0xc60c382410071 0x1aec3c680cd0115) (w 0x2e842a640358df2 0xe623d80190152 0x1ac41d2816b0d01 0xd6c24c810e82b7)) (q (w 0x15dc1de84430a3a 0x19a4413847b0d5e 0x5ae35884830c52 0x614298844b01ee) (w 0x149423d8aed02b6 0x4e441f84ba81ef 0x114c34f41838aee 0x14c4358816b030f)))) (q (q (q (w 0x11ec576815b030a 0x171c07b81830a4a 0x11ec3a0847b0d62 0x16d43fd86a081ef) (w 0x11ec3578a730cb2 0x12ec4ae815682b7 0x55e358815b0272 0x25419481111061)) (q (w 0x201c03384bb0d42 0x4cc35486b102ae 0x1abc1de840315da 0x1a94358818708f6) (w 0x2bb4292853101ee 0x1534358847b0b8e 0x3de23d840315da 0x1a7a099c2091351))) (q (q (w 0x1ab42a68525037a 0x3dc57684030016 0x11ec35086af077a 0xca4088869e82af) (w 0xef407b86b108a2 0x55c04a86a10d5e 0x3de35882b108f6 0x44623d816f0151)) (q (w 0x7741c6849d021d 0xae40918b2711ee 0x642bb81c5130a 0x11ec054870d142a) (w 0x48c32880868247 0x1c3400381110266 0x6405480390376 0x11ec5768403081e))))) (q (q (q (q (w 0x140c3a0403981ee 0x28fc15f819f0156 0x1e0407b8aed0806 0x544234411188f6) (w 0x161c312829b1416 0x179c0df80d5052e 0x1f1c4e787bd06ce 0x24da06ac0cd0346)) (q (w 0x1ef416285e7024a 0x1d9c0ae87c701aa 0x1bb4066878f0e1e 0x16b4329812081ab) (w 0x1bb423d87810f8e 0x35400581d30e86 0x10242098aed0806 0x3dc37680cd077a))) (q (q (w 0x35623d80390f02 0x21c055847314c9 0x8943ca85050a06 0x11ec57681bb0aee) (w 0x22f419440ab8806 0x2ac0998a150212 0x444003815d170a 0x2bb4201800b0376)) (q (w 0x3dc37680cd077a 0x3543ab847b0f02 0x12cc36740ab8072 0x2bb420184b70f32) (w 0x1e0407b86ed077a 0xe4055874308f6 0xb0416f825a8223 0x1bb42bb81cb142e)))) (q (q (q (w 0x2de05b812a8243 0x1e043ca8505010e 0x11ec07b86ed0522 0x3543ab80ab0e86) (w 0xf444b340f78072 0x2e1407b876700ce 0x11ec57681110242 0x2ac01c80d50eae)) (q (w 0x16f42a6403983a6 0xb6404340ab8aee 0x1f425a835c81ab 0x16e02d854c81ef) (w 0x18f201cc4790071 0x14443c4411182a6 0x1e040058765053e 0x48e23d878b08f6))) (q (q (w 0x1bdc06688810db1 0x49601c81230f2e 0x4ce2bb83bd0565 0x17bc2da85a10139) (w 0x54e14f813282a3 0x55e37383070ea1 0x144414f89170f65 0x54a0adc039053e)) (q (w 0x3ac4a341538072 0xe4091800b02a6 0x1fa43b94153824a 0x48c005815302b6) (w 0x1bd20a9c1250072 0x54c06686e7033a 0x54e01c81230016 0xfb408e81510c31)))))) (q (q (q (q (q (w 0xef406681b9053e 0x1c3c3c786ed0ece 0x48c005812502a6 0x83436c41238072) (w 0x6401c874d0dee 0x62092c47b0246 0x21640ad847b0266 0x11ec04a80190072)) (q (w 0x11440f8873a82a3 0x1b8c0dc8615023e 0x25400c829503d2 0x56e0a381b882a7) (w 0x12840ba87030021 0x6e40d08441023e 0x5ae1de86151102 0x1b8c372857113f9))) (q (q (w 0x2204008416b82d6 0x1b9c383873d0ed2 0x1c7c3d3801082df 0x4644089170e9e) (w 0x4437188d90179 0x54c0b5816f00ce 0x6401c809502a2 0x46092847b0246)) (q (w 0x16742da809d04b9 0x123c30c87570bce 0x224136811f023a 0x6e405e8095052a) (w 0x1bb43cb8743077a 0xe4008870f0f1e 0x4623d81230032 0x245c30c825d0549)))) (q (q (q (w 0x2c0948295163e 0x1e5c0ae8145019a 0x4428c80130dda 0x55a008c03908f6) (w 0x2a400586e7019a 0x56c373401388f6 0x1cec5c381b88113 0x226044800b0dc6)) (q (w 0x1a7a008c4790021 0x2f60088039099a 0xe435583570d3d 0x11ec00886af077a) (w 0x1cac1428a4e8247 0x284401982570606 0x15dc14482870246 0xce23d8095018e))) (q (q (w 0xef429389d503d5 0x18a4334861108a2 0xcc35d812395be 0xe435882a7017a) (w 0x1ae423d86af0d46 0x11e400886a10d5a 0x214410783ec8067 0x2f62d787d30ba6)) (q (w 0x11e4358820d0d3d 0x11ec35786a10072 0x44019800b0d52 0x3bc0f688d68023) (w 0x29942968b710162 0xc4346403388f6 0xabc02f81fd071a 0x295c04381d509e6))))) (q (q (q (q (w 0x12e40b68a2f059a 0x226c26b8287033e 0x6d41aa87ef0582 0x14c450782750efe) (w 0x1c2bb81d7096e 0x1d8a018c01108f6 0x238c5b8405f8fd2 0x141404c40b194ca)) (q (w 0x1c23d80b1010e 0xcf400240998022 0x17c2bb80091266 0x4400380310072) (w 0x11ec05480cd0026 0x140838086800b 0xe4018805f0132 0x11ec00980a9019a))) (q (q (w 0x133c0978732800b 0x2c7c36887568027 0x2a40668039000a 0x11e4008801308f6) (w 0x141438c875e800b 0x33401c8033010e 0x30a009c47b0152 0x62c009849d1562)) (q (w 0x4c0024031830a 0x62c008803100ba 0x47404e4005800a 0x16d42d082911262) (w 0x1d4438187590bde 0x27f438c86190e76 0x11ec0548005019a 0x2e0403440058072)))) (q (q (q (w 0x21c04080af0a0a 0x11ec12880b10606 0xc12009c011000e 0x4c097800d01de) (w 0x4e008800708f6 0xcc04385050005 0xe01c80eb0026 0x295c07780af11d1)) (q (w 0x11ec0038251050e 0x6540eb40138022 0x1ccc0088013001e 0x12740fa400f8006) (w 0x14001800f0e66 0xadc140400388f2 0x1ef442885e70dc2 0x16c186812b0b5e))) (q (q (w 0x6400280110072 0x3e23d8003171a 0x10f41f082550175 0x2ac3238179047e) (w 0x4423d8577149a 0xb641c788f88027 0x3c018c1cf0126 0xc2202ec0050022)) (q (w 0x1d2c3b787dd0522 0x1a6282847b0032 0xc01c805d010e 0xe342e6831880bb) (w 0x14007808183de 0x174399805d093a 0x1840868134801f 0xb0447b88bd006a))))))) (q (q (q (q (q (q (w 0x15dc0e2804d142e 0x62c23d8b8d0022 0x1ccc01c8068806b 0x62c0908035010e) (w 0x11e40018005001e 0x1600380b08007 0x175c1a288e10dc9 0xa4409386150c32)) (q (w 0x12c400286e3012a 0x1637583bd0dda 0x4bc54d80330961 0x6ac13e400f8022) (w 0xbd417c88e104f6 0x186422885ef0bae 0xa4409386151102 0x1400786e3012a))) (q (q (w 0x1b9c23c86ed077a 0x11ec37586ef0dba 0xf2400180110072 0xe23c815d0006) (w 0x18642da8067145d 0x2c00c803913fa 0xecc3f3400588f6 0x1bb42588a9b0676)) (q (w 0x11ec0058095000a 0x10f424c8326800b 0x152c292852f0a3a 0x194c002898309a6) (w 0xe41de89fd0c26 0x2c04a80190022 0x15dc135400588f6 0x1862007c01108f6)))) (q (q (q (w 0x2c00c89fd151a 0x13fc03d403388f6 0xba401986ed0c2a 0x6401c8577000a) (w 0x11ec033800b012a 0xc34055873a800b 0xd602f87568067 0x131c043832f0025)) (q (w 0x12640c9820709a2 0x13c50c827f0a96 0xcc16e82bb0492 0x175c07880110aee) (w 0x25401c89fd0c32 0x4e23d800b0032 0xd400981490629 0x1f7438c89310212))) (q (q (w 0x16d4008800507a2 0x25401c89fd0c32 0x11ec001800b0032 0x1bb449c86148023) (w 0x4430580348027 0x16d400987191262 0x6401c89fd0c32 0x14005847b012a)) (q (w 0x14e43c940058006 0x1ecc19e875e8023 0x140c0aa87950dea 0x2540088507010e) (w 0x11ec00580190072 0x14001800f093a 0x132c38c83c8801f 0x127400c80390102))))) (q (q (q (q (w 0x1ccc23d800b012a 0x4e11982ec8023 0x3c00587330022 0x74c23c80050006) (w 0x2c009400388f2 0xe40c381ea800b 0x1abc25d86b10d46 0x104257800308f6)) (q (w 0x19c35d400f8006 0x185438c84510d56 0x1a8415880950d5e 0xc358803908f6) (w 0xe23c800f0016 0x23d2007c0bd0255 0x20a008c57709fa 0xc23d80a90b62))) (q (q (w 0x3d44d4899e8027 0xe1457e8163039e 0x7c0cf85770012 0x4cc3b140098006) (w 0xbec39d812301b6 0x236c3b087510e06 0x3a019c47b0032 0x2144370400f81b6)) (q (w 0x36c095800f0b5e 0x73c016840d0c92 0x12bc001801f0066 0x2623d80090032) (w 0x3e3fb80df0005 0x136c59a402d8006 0xc007801e806b 0x1e8c1458328801f)))) (q (q (q (w 0x102c06d83bd023e 0xe60388861081a 0x1b12020c0db0e31 0x16ba026c3bd06ae) (w 0x92c1de87fb06de 0x11ec038886101b6 0xef424c835c809f 0x7ec430804f0496)) (q (w 0x11ec0388003003e 0x15b426f8a4a809f 0x147419085250416 0x15dc42886551466) (w 0x134038405d8932 0x1c4027804108f6 0x26004800f08f6 0x2dc3ab804f0e31))) (q (q (w 0x1d0c06d8003003e 0x3c2d9847b0f02 0x2542004c0090ece 0x4742f885f30322) (w 0x11441b18329035e 0x15343b182730a4a 0x1d642578003096e 0x13e25c854e801f)) (q (w 0x85410d838d0869 0x70a02fc1c70aee 0x13c034cab116da 0x3c2ca81c700be) (w 0x15dc39d83bd01b6 0x11ec00c840b080a 0x23da007c4031306 0xc445f804f871a)))))) (q (q (q (q (q (w 0x73c018c05b142e 0x3e2bb8403001e 0x3b42f8865b0bfd 0x184c1d086530516) (w 0x113c2268451007a 0xef40f580db1512 0x1d64381873b0ebe 0x192400c403d8ea2)) (q (w 0x44c095407188f6 0x3c01e807101b6 0xb400c853d095e 0x13c056400f88f6) (w 0x100c018403d942e 0x4ac2d788511512 0x1d5c3a183bd039e 0xb400c8577001e))) (q (q (w 0x11ec001801f0012 0xb2406c8632801f 0x1d3c29284510063 0x2b8a027c4b70a9a) (w 0xe34292895111ee 0x12e4278854906b6 0x15dc55884ff0932 0x188a02fc05f038e)) (q (w 0xb2434180d913ae 0x108c02f874f08a2 0x1cf43a583bd009e 0x260c23d802d0032) (w 0xd7402c85ae809f 0x92c06d83bd0ff6 0xb4186804e80b3 0xb400c81fb00b2)))) (q (q (q (w 0x1643a1404f88f6 0x640fd800f009e 0xc00f8009005a 0x27bc0f5400988f6) (w 0x1bac20686dd095e 0x1bdc00486ed08f6 0xf454d400f8012 0x1ffc2bb898300b6)) (q (w 0xf6372826f03f6 0x7e40f58a590f81 0x7ec3ff803d0806 0x1b742578003003e) (w 0xf623d86eb0dda 0x1f0437c85250061 0xc637684b70a9a 0x2a6c02f80a705b5))) (q (q (w 0x1bb437389830062 0x1bd423d86eb077a 0xf41508003003e 0xa8a018c009001e) (w 0x13ac160805d0bba 0x13f40e08a9b00f6 0x1f045038a590022 0x7e40f5835f0896)) (q (w 0x1b8c12580310806 0x7c2bb803d005a 0x1bb436e84af0006 0x11ec00486eb077a) (w 0x62004c1c9001e 0x217a007c47b0026 0xcc372401181b6 0x1d3c12580f68027))))) (q (q (q (q (w 0xb608f83bd0f5e 0x36c41382e70e79 0xb4228833d0d06 0x24001801f03f6) (w 0x71c034402d877a 0xe3418c40318aee 0xe1404084cf021e 0xce2bb85c10006)) (q (w 0xf620689a31161 0x1bdc16585110de9 0x36c19a404f8dce 0xf40278719073e) (w 0x1704007847b0026 0x127401880330aee 0x4e001801f0012 0x1fec06d81a70b59))) (q (q (w 0xcc08f802d14a2 0x1704018800f077a 0x7c2bb8009093a 0xb600483c90006) (w 0x100c18680410791 0x170400784cb005a 0x127401880330aee 0x4c001801f0012)) (q (w 0xaaa007c009136a 0x3c040815505c6 0x1274001801f0062 0x5c316400f8012) (w 0x244da800f0012 0x3e0f283228013 0xb2455280f90d89 0x2623c80088027)))) (q (q (q (w 0xa0a00bcabd0651 0x209c016c1610c52 0xef400184531792 0x2c3a1847b0032) (w 0x2c39d86c50012 0xb3400b40318012 0xc406d8059002f 0x2c00c83bd03f6)) (q (w 0xe4a018c47b0012 0x9e45a286450fb2 0x1f3c5be809305ba 0x11ec2bb8067039e) (w 0x1482018c0310012 0xc4019c1390bf2 0xc52e84790012 0x64c172821a8063))) (q (q (w 0x174c15480110382 0x92c2d685af0bb6 0xb342658a5112fa 0x2400580190aee) (w 0xc00f8031093a 0xcc00f403d88f6 0x19c4b0404f8006 0xf4001801f093a)) (q (w 0x11ec0048031009e 0x12dc37b403188f2 0xd5c37c8403081a 0xef412584530352) (w 0x1bb437186e50d7a 0xc423d800b0032 0x260c57c403d8012 0x103431086f701f6))))))))) (q (q (q (q (q (q (q (q (w 0x2e1c1ab8bc90806 0x1b8c37286bd077a 0x2400580190dda 0xc00f803108f6) (w 0xc41e4403d807a 0x784376403d807a 0x13e00180310012 0x1034091403d807a)) (q (w 0x1b7407f86f90dee 0xc400580190dda 0x19c1508003003e 0x13c23d8009007a) (w 0xb1c07c400388f2 0x1ed416488868013 0x299200fc7710e9a 0x5ec05c4031818e))) (q (q (w 0xf63e385ad0bb6 0xf2027c2c901f1 0xc51040318062 0x1660c480a8807b) (w 0xc1de811f07d5 0x2cc06586b880b7 0x17620187971282 0x1034125829309a9)) (q (w 0x24941cb405f90c2 0x103402040678006 0x1c60de86c680d3 0xc64728031010d) (w 0x1fec03dc06105fd 0x177c2c788030f8e 0x7e08f874d003e 0x91a040c17714dd)))) (q (q (q (w 0x14da041c2cd05aa 0xd2c46d40938896 0x97c16b40998806 0x141404380990a22) (w 0x2763b0875f0eae 0x29e296816915f9 0xd403b84e7113d 0x37c16b40ab95ca)) (q (w 0xd641de80a8815b 0xbe42f386690a3a 0x1d8c1178527015a 0x2ac2c584990d1a) (w 0x14140438073006a 0x2763b0875f013a 0x1eca055c0611285 0x2a2018c031007a))) (q (q (w 0x1444201840d0696 0x29e0cf80a6815b 0x1dc44f84e50af1 0x14140438035014e) (w 0xc6001809d0062 0x1a442df822b0b71 0xb0c03b80610d32 0x3e4043812d058a)) (q (w 0x10dc04887b10666 0x1d2c3af87170f3e 0x1d5a01ac031095e 0x2643b082fb0a22) (w 0x200c01d87c68123 0x16041b886590b6a 0x1ec348403b8496 0xec14784f912ae))))) (q (q (q (q (w 0x8bc4b782c50586 0xee125811f095e 0x1041ae83010071 0x92c3cb80a9077a) (w 0x199c02e40398e9a 0x1f2401c834b0656 0x156401d869b00ee 0x1e8c38d874d003e)) (q (w 0x47c2828087095e 0xc01880350122 0x113c413847e80bb 0x18a4032806301a6) (w 0x28402d871903d6 0xe941a580a910c2 0x16cc08186ff061a 0x24408f84af0526))) (q (q (w 0xc3c02c851080b7 0x1d0a02cc68b0d26 0x2a402f80db0296 0x18c43e380c7042e) (w 0x179c2f680610f7a 0x16411782f90d22 0x166048811f00b6 0x2a4026c8610099)) (q (w 0xa4c42c85b30046 0xc3406389ca80b7 0x1d0a03dc34b042e 0x2a402f80410a22) (w 0x16403b805b00f6 0x21c048811f00ba 0x16601880350a0a 0x1d8438d87a30075)))) (q (q (q (w 0x23c4ab405b8e9a 0x1a6c04681e900bb 0x47c125855900b6 0x7e3b0874d003e) (w 0xc1a5832b0431 0x74208800e80b7 0x2a2408e811907e2 0xef44be80db1726)) (q (w 0x2114308805b0152 0x8bc17c85e70f7a 0x1f2007c703095e 0xc8405483bd059a) (w 0xec403b839702ca 0x1414043800f0d1a 0xd400f873b05f6 0x3e001803100b2))) (q (q (w 0x2bcc22d80d312a5 0x1ef4413803f0f8e 0x19403185e70bd2 0x2a4163824514d2) (w 0x1bfc117805b0d8a 0x47c00f82930206 0x92c02e401d8a0a 0x1761a5830d084e)) (q (w 0xfc579845b12a5 0x179c2f480d3104e 0xa64123806500c6 0x1b1411782c7048a) (w 0x29f408f86ff0d16 0x141400e805d0152 0x2343a7401d823e 0x19c03e801315d2)))))) (q (q (q (q (q (w 0x1fc40548321077a 0x1414043807702ca 0x3c08f801d0762 0x1640188035003e) (w 0x37c043400f8006 0x4fc04b84388027 0x100c055400f801e 0x272200ec34b0046)) (q (w 0x7600e80b30736 0x1a4054834b0656 0x3a439e80d10d5a 0xc3a881470ece) (w 0x16b429f80a4803f 0x2a402087fb09f2 0x3a439e824b00b6 0x1443a88147003e))) (q (q (w 0x3e00787710ede 0x7fa00fc39b0155 0x1822011c19f175e 0x2e2018c0030626) (w 0x1764413886500aa 0xd616485e70bd2 0x76408d829d02e1 0xd44658745008a)) (q (w 0x214319804f0a26 0xb24293811f08a2 0xc4399403f91ca 0x1034054803f001e) (w 0x269c29382c91316 0x3c265856b001e 0xc600789b5007a 0xfe007803d0ad5)))) (q (q (q (w 0x2a2022c2c90b19 0x240c05a404f884e 0x143c1118ae506b6 0x230427d809b008a) (w 0x15641498a5100e6 0x1560018733134e 0xd0c109811f03bd 0x17643e985430a16)) (q (w 0xf3c2f385eb06e6 0x1c8c50588cb0abe 0x149c26582c900aa 0x3c018803f134e) (w 0xc400789468063 0x2f04192861c8063 0x26d201fc00308a2 0x156018814d001e))) (q (q (w 0x18da02cc13f0da9 0x1ac04d853500ea 0x15402c85030d6e 0x5140178139001e) (w 0x3c4a380030062 0xa3c11682f88063 0x166001857880ab 0x3f202ec17d0101)) (q (w 0xc257834b083e 0x11f4005804c80bf 0x18e03487b0809b 0x1414020840d0071) (w 0x2c054804d00c6 0x7435b403988fa 0xd2c21b87b101a2 0xd7200ec0030656))))) (q (q (q (q (w 0x13628289490772 0x17607080e500b9 0x241c41b8077069d 0x163c3e340638696) (w 0x1240c9827f0baa 0x18c2738b7715ba 0x134063805d039a 0x7428280870a76)) (q (w 0x10a418684990496 0x2c01c834b0656 0x76001847d095e 0x1d7c51087370ec5) (w 0x11f400e87610132 0x814154401d8006 0x2a404980a28073 0x1ec4068805b0d6e))) (q (q (w 0x1e543a584370ebe 0x21c282801d0016 0x2a9417e874e8093 0x22436283bd0d52) (w 0x1d343a1834b0152 0x2c178830d0e76 0xd9c1e78110809b 0x273c19c849f0322)) (q (w 0x10403e835d0346 0x92c06d811f077a 0x1ac40cd894880bb 0x1e5c1ae80d10772) (w 0x14ec24c805b0fae 0x174054832b0852 0x1240fd84af0496 0x126001801d009a)))) (q (q (q (w 0x6e051844b0035 0x6c35582cd0371 0x16c05480db077a 0x13402487610eae) (w 0x154c219401b803a 0x273c3d9844b003b 0x1fec1de833d0b5a 0x7c4e4404981b6)) (q (w 0x42c079805f0806 0x124054834b0656 0x1e543a584370ebe 0x7e00180870a0a) (w 0xcf4413802d0129 0xd2c22880a91122 0xc343a180d70e9e 0x2c00d801f1442))) (q (q (w 0xcf4045402d8006 0x4440c8404981b6 0xd9c1e7804d8672 0x8444e7807d06ba) (w 0x1f5c3c783bd0082 0x7ec05480db0092 0x47c4a140498496 0x1e6406286ce80c7)) (q (w 0x2724030839b00c6 0x42c079805f0806 0x92c024834b0656 0x7c51084af005a) (w 0x7e001801b0016 0x2a406d83bd002d 0x1aaa00bc00b0e76 0x10b40308adf0fc6))))))) (q (q (q (q (q (q (w 0xd2c079805f0806 0x1cec3ab8763002e 0x6c0058a21003e 0x5fc0fb40178006) (w 0x273c20187b30896 0x36c1de80410192 0x1b402d80a90dae 0x21c282874b0ebe)) (q (w 0x7e00b801b0016 0x273c2928bbb0129 0xef4362845d1376 0x288402e800b0e9e) (w 0x2a400f81fb095e 0xc00d8017069a 0x1b1c55b8328803f 0xef406d8a21059a))) (q (q (w 0xd34054801f0e76 0xc00d800b002e 0x184c00e87b2802f 0x22c43ca89fd08a2) (w 0x50c35b401b8896 0x6c11380a30d32 0x1ec421b85370896 0x4a406d85050ebe)) (q (w 0x5c01785190016 0x50400b401b810e 0x11740d4401d810e 0x1b5c3d983bd003f) (w 0x14143af806d005b 0x21c00d801d063e 0x5c01785190272 0xcc00b401b8016)))) (q (q (q (w 0xec40d8401d8036 0x5c2024c077044e 0x11c0d6826503b6 0x238444382a90ad2) (w 0x175c2c8888b026e 0x1864309849f0b6a 0x100c0b989fd1432 0x92c017851901b6)) (q (w 0x90a023c11f0252 0x11c08b844b0a6e 0x4a401785190272 0x1b1a02ec1fb0016) (w 0x174032c68d027a 0x7409c801b0092 0x4ec39c4067802e 0x1940338047022e))) (q (q (w 0x6c0fd801d0092 0x5e00b800b0272 0x163c2ed8039026d 0x1d5a00dc5d50ba2) (w 0x81c021401d834a 0x36c00d80110406 0x140c0cc40118496 0x1ecc10f86d68037)) (q (w 0x154c00d87170f3e 0x2c528824b136a 0x132c00b80030af2 0x5c265401b802e) (w 0x124c08080e68073 0x6dc0548427092e 0x31c00d80db011e 0x5c0058a510006))))) (q (q (q (q (w 0x221c16089728087 0x28bc16685ad0bb6 0x3044d340498036 0x154c2998a2480cb) (w 0x3cc4bb842504b2 0x59c032823710f2 0x92c00d8027059a 0x5c00280430092)) (q (w 0xce42f940058072 0x12941b3804b079e 0x68c4e7807d0552 0x1041de85db0ca6) (w 0x2a416681310b5a 0x10c01c824b000a 0x1ccc00b800b14a2 0x2fc02e4005802e))) (q (q (w 0x1ccc0238ac30926 0x1642a982cd0022 0x4e400d80170996 0x14094802f0a32) (w 0x13a002c0030016 0x1d7a008c08f01b6 0x5e34687630d0e 0x1a1437a86870df1)) (q (w 0x2c00286e28037 0x600086f6804f 0x2a400d87cb0215 0x6a42ef83bd0c62) (w 0x24e400086bd0c96 0x21c379803d0df2 0x1bd412585050a06 0xc00286e50dda)))) (q (q (q (w 0x6e079805e8003 0xe62017c2bd0d75 0xc3e540398006 0x11e00189dc8087) (w 0xd22024c0031485 0xc460404b8006 0x17600188aa809f 0x41202fc0030a75)) (q (w 0x74404340038006 0x19e0e3808680cb 0x21a034c079010d 0x299c04340438086) (w 0x1b6572808680d7 0x21a024c049010d 0x13c04340758f7e 0x1de5708086809f))) (q (q (w 0x21a03cc319010d 0x1c74043405380a6 0x17e02f808680f7 0x21a037c06f010d) (w 0x1cc0434081832e 0x226267808680e7 0x21a011c023010d 0x1442580010066)) (q (w 0x7c37c4001804e 0xf400c83bd0d7a 0x140c12586f300b6 0x1400586e50dea) (w 0xf22000c0270002 0x251a002c0010062 0x140c15a400b8002 0x3644b7402783ce)))))) (q (q (q (q (q (w 0xb2428187e108a2 0x5420a8001128e 0x44da89470792 0x206a019c4cb007a) (w 0x401340878a1a 0x2e43d740278066 0x16b400a85db0a06 0x47c125803d0262)) (q (w 0x25dc1ed8a24802b 0x4400c80f300ae 0xf2400a80c701b6 0x14013803d04ee) (w 0x1ba005c4cb0016 0x172400580118002 0x56148809e8017 0x2e2013c33d0ecd))) (q (q (w 0x9a019c7fb105a 0xca013c6e701b6 0x33c36f40578496 0xbc35d86190522) (w 0x1b9c06d8036805f 0xa4406785ce806f 0x2e1c00486bc80df 0x3c37b86e50dce)) (q (w 0x2600880010016 0x4005800f1095 0x3744c140098012 0x10b41a5400f81aa) (w 0x5435880090016 0x92c00087670fae 0xb3c17b40158eae 0x10141ce8515037e)))) (q (q (q (w 0x1540f584830816 0x18a40ac805588a2 0x110c31188270bde 0x1d5c3b18451077a) (w 0x1c0c3ac87510ebe 0xf400584af0002 0x9e01387728117 0xb4a046c2390df1)) (q (w 0x114416886f501b2 0x92c13b80190066 0xcc376408f8592 0x64013808d011e) (w 0x23e24c824b04ee 0xfc403083210071 0x18a42da861112f6 0x17cc1ce84830c6a))) (q (q (w 0xe606d8329023a 0x7e400782690b29 0x641de81270d56 0x2413b87570216) (w 0x12f4277400f8016 0x1d41b0805f00a6 0x7402a405380ca 0x186430885ef0c52)) (q (w 0x1d7c3ab8763001e 0x438187590ea2 0x42c00c803d095e 0x3e13b800b0012) (w 0x1be406d83bd0055 0xae0fc8a1c803b 0x1f042c980d9010d 0xef401986ed0dea))))) (q (q (q (q (w 0x4013801d0592 0x3202ac24b007a 0x1540c6815d0056 0x1dc03d83270052) (w 0x42c00c835b09c6 0x16402982770012 0x4005803d0a02 0x7e42a6400d801e)) (q (w 0xbe017879880a7 0xbc03780330d41 0xa40d9853300a6 0x9c03b832709de) (w 0x42c00c8501011e 0xf4004824b04ee 0x2c006800f0002 0x260c0158078801f))) (q (q (w 0x574100800303f2 0x4006800f02be 0xbda001c0090016 0x8bc31a85ef05aa) (w 0x1d7c3ab868d002e 0x1bb2006c0010ea2 0x18a007c00105b6 0x5420180610736)) (q (w 0x2c1a5801b106e 0xec34e40158012 0xcc38f87a70f66 0x3c00a8019004e) (w 0x14f400582770002 0x34125835f0012 0x57c01e80030086 0xe00180010086)))) (q (q (q (w 0x1dbc3d988e50de9 0xf4000898f0a0a 0x428281f2802f 0xe001801b802e) (w 0x10c1af8015001d 0xf4004800b0216 0x560008751001f 0x641de801f0d91)) (q (w 0x1d443b9824b002a 0x5601e82770002 0x102c202835b0071 0x641de81eb0116) (w 0x1144021810b0dca 0x1d7c3ab8763001a 0x12bc13b87030eb2 0x3601e80090016))) (q (q (w 0x102c145400f801e 0x10406d85f10652 0x1be41de8191023e 0x9e12587a7011a) (w 0xa613b80570031 0x9c014814f05b5 0x9dc00c8003095e 0xf4007800d002a)) (q (w 0x1bb2013c0010016 0xf401387990052 0x6c007800d002a 0x2041008a28801b) (w 0xc000806702be 0x1c2001c01b001a 0xa443558bbb0a4a 0x20c00087510012)))))))) (q (q (q (q (w 0x1d8c000875101b6 0xd3400c83bd007a 0x9dc00580090006 0x13403e400d8dca) (w 0x51c1ae845508b2 0x1b9c01b83bd0082 0x12bc00087690ee6 0xc1a68019007a)) (q (w 0x92c13b800b0012 0xd6c036869c801f 0x1ecc37c801d0076 0xf429e871f0f4e) (w 0x24001834d0032 0x3400782770016 0xef400f86bc802b 0x6400780150066))) (q (q (w 0x2c0048003069a 0x3e006824b04ee 0x3412585050059 0xd3400c803d001e) (w 0x9dc00580090006 0x2600080508007 0xc00080250569 0x4a005ca510007)) (q (w 0x2b41dd807f01c6 0x1bd437b86e70dda 0x401880030dc6 0x94c0d9400d800a) (w 0x31c514828700ce 0x184506803f043a 0xb242288085006a 0x132c4a3856b09f6)))) (q (q (q (w 0x22400380010792 0x2c006803d009e 0xd4506400f936a 0x1d3c164845101b2) (w 0x1d2c3a186e3007a 0xc000873d0e76 0x22bc03280228027 0x540348022802b)) (q (w 0x3c0098007002b 0x840944007801a 0x2892003c003000e 0x3621280f300ba) (w 0x13a40c080490a9d 0x1ac006804b06be 0x16401e804f00e6 0x160058005000e))) (q (q (w 0x251c2b582230089 0x13ec04d82010002 0x1cc02780050996 0xf24003800b007a) (w 0x45417940058022 0x162c186874f077a 0x1cf4002805b0152 0x1c362873b0002)) (q (w 0x1cc00a40038006 0xe0028003000e 0x1600080311096 0xa003c0170005) (w 0x98400440038036 0x1400080070006 0x8e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h57 h59 h61 h78 h79 h92 h95 h97 h103 h109 h117 h120 h123 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404215 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u55 Z1139 55),(R Z2222 u123 123),Z3644⟩,⟨Z377,Z1381,(R (R Z2458 u47 47) u64 64),Z3895⟩,⟨(R Z614 u92 92),(R (R Z1656 u95 95) u128 128),(R Z2805 u120 120),Z3984⟩,⟨(R u82 Z902 82),(R u98 Z1943 98),Z3321,Z4115⟩⟩,⟨⟨(R u65 Z117 65),Z1187,Z2253,Z3739⟩,⟨(R u1 Z417 1),Z1447,(R u34 (R u18 Z2557 18) 34),(R Z3919 u79 79)⟩,⟨Z639,Z1746,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4016⟩,⟨Z962,Z2028,Z3439,(R Z4146 u120 120)⟩⟩,⟨⟨(R u1 Z201 1),(R Z1230 u120 120),(R u45 Z2285 45),Z3813⟩,⟨(R Z484 u2 2),Z1500,(R (R Z2642 u119 119) u123 123),(R Z3942 u78 78)⟩,⟨Z781,(R u34 Z1812 34),(R (R Z3092 u59 59) u64 64),Z4039⟩,⟨Z1023,Z2094,Z3496,Z1023⟩⟩,⟨⟨Z300,(R u18 Z1293 18),Z2343,Z3854⟩,⟨Z542,Z1530,(R u117 Z2736 117),(R Z3963 u79 79)⟩,⟨Z820,(R u117 (R u103 Z1894 103) 117),(R (R Z3200 u61 61) u64 64),Z4063⟩,⟨(R u18 Z1087 18),(R u98 Z2158 98),Z3596,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1150 u31 31),Z2227,Z3665⟩,⟨Z387,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2465,Z3900⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3988⟩,⟨(R u82 Z909 82),(R u103 Z1988 103),Z3331,(R Z4120 u120 120)⟩⟩,⟨⟨(R u65 Z128 65),Z1196,Z2257,Z3758⟩,⟨(R u65 Z434 65),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3923⟩,⟨Z693,Z1780,(R u57 Z2968 57),Z4020⟩,⟨Z967,(R u103 Z2039 103),Z3458,Z4152⟩⟩,⟨⟨(R u1 Z212 1),Z1235,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3823⟩,⟨Z513,Z1504,Z2647,(R Z3946 u78 78)⟩,⟨Z785,(R u98 Z1826 98),(R (R Z3118 u123 123) u128 128),Z4044⟩,⟨Z1057,(R u34 Z2119 34),Z3546,Z1057⟩⟩,⟨⟨Z314,(R u18 Z1305 18),Z2355,Z3861⟩,⟨Z554,Z1541,(R u117 Z2746 117),(R Z3967 u79 79)⟩,⟨(R (R Z824 u78 78) u79 79),(R u34 Z1911 34),Z3221,Z4071⟩,⟨(R u18 Z1094 18),Z2170,Z3615,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1167,Z2231,Z3716⟩,⟨Z400,Z1400,(R Z2482 u128 128),Z3907⟩,⟨(R u45 Z622 45),(R u34 (R Z1729 u2 2) 34),(R u55 Z2865 55),Z4000⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R u103 Z2005 103) u119 119),Z3339,Z4134⟩⟩,⟨⟨Z172,Z1205,Z2262,Z3762⟩,⟨(R u65 Z446 65),Z1481,(R u55 Z2595 55),Z3931⟩,⟨(R (R Z747 u31 31) u47 47),Z1792,Z3004,Z4027⟩,⟨(R u18 Z982 18),(R u103 Z2046 103),Z3464,(R Z4163 u120 120)⟩⟩,⟨⟨(R u65 Z231 65),Z1262,(R u45 Z2332 45),Z3833⟩,⟨Z524,Z1514,Z2681,(R Z3953 u78 78)⟩,⟨Z789,(R u98 Z1837 98),(R (R Z3123 u92 92) u128 128),Z4050⟩,⟨(R u117 Z1065 117),(R u34 Z2132 34),Z3574,(R u117 Z1065 117)⟩⟩,⟨⟨(R u103 Z330 103),(R u82 Z1331 82),(R (R Z2378 u78 78) u109 109),Z3868⟩,⟨(R Z561 u79 79),Z1606,(R (R u117 Z2750 117) u119 119),(R Z3974 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1918 34),(R Z3226 u128 128),Z4077⟩,⟨(R u82 Z1109 82),(R (R Z2196 u47 47) u59 59),Z3620,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1180 u95 95) u119 119),Z2240,Z3724⟩,⟨Z406,Z1407,Z2488,(R Z3914 u120 120)⟩,⟨(R u45 Z631 45),(R u98 Z1739 98),(R Z2885 u64 64),(R Z4010 u120 120)⟩,⟨Z951,(R (R u103 Z2010 103) u119 119),Z3412,Z4140⟩⟩,⟨⟨(R Z191 u66 66),Z1214,Z2268,Z3769⟩,⟨(R u65 Z452 65),(R Z1495 u95 95),Z2624,Z3938⟩,⟨Z777,(R u34 Z1801 34),(R Z3015 u121 121),Z4033⟩,⟨(R u82 Z999 82),Z2064,Z3489,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1285 u121 121),(R u45 Z2337 45),Z3841⟩,⟨Z530,Z1520,(R Z2699 u120 120),(R Z3959 u78 78)⟩,⟨Z793,(R u98 Z1841 98),Z3177,Z4057⟩,⟨(R u18 Z1077 18),(R u98 Z2148 98),Z3589,(R u18 Z1077 18)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z1363 u31 31) u59 59),(R u127 (R u103 Z2416 103) 127),Z3876⟩,⟨Z588,(R (R Z1631 u31 31) u64 64),Z2768,(R Z3980 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1932 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4091⟩,⟨Z1126,Z2211,Z3637,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u55 Z1142 55),Z2223,Z3651⟩,⟨Z378,(R (R Z1388 u92 92) u95 95),(R (R Z2459 u47 47) u64 64),(R Z3896 u78 78)⟩,⟨(R Z615 u92 92),(R (R (R Z1657 u92 92) u95 95) u128 128),(R u63 (R u55 Z2811 55) 63),Z3985⟩,⟨(R u82 Z903 82),(R u98 Z1948 98),Z3325,Z4116⟩⟩,⟨⟨(R u65 Z125 65),Z1190,Z2254,Z3741⟩,⟨(R u1 Z420 1),(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3920⟩,⟨(R (R (R Z666 u78 78) u79 79) u109 109),(R Z1769 u39 39),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4017⟩,⟨Z963,Z2029,Z3445,Z4149⟩⟩,⟨⟨(R u1 Z205 1),(R Z1231 u120 120),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3816⟩,⟨Z501,Z1501,(R Z2643 u119 119),(R Z3943 u78 78)⟩,⟨Z782,(R u34 Z1813 34),(R (R Z3093 u59 59) u64 64),Z4041⟩,⟨(R Z1046 u53 53),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3521,(R Z1046 u53 53)⟩⟩,⟨⟨Z302,(R u18 Z1297 18),Z2345,Z3858⟩,⟨Z546,Z1533,(R u117 Z2743 117),(R Z3964 u79 79)⟩,⟨Z821,Z1905,(R (R Z3201 u61 61) u64 64),Z4064⟩,⟨(R u18 Z1088 18),(R u98 Z2160 98),Z3602,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1156,Z2228,Z3670⟩,⟨Z389,(R (R Z1393 u95 95) u123 123),Z2474,Z3901⟩,⟨Z619,(R u34 (R u1 Z1669 1) 34),(R u55 Z2860 55),Z3995⟩,⟨(R u82 Z910 82),(R u103 Z1993 103),Z3333,Z4122⟩⟩,⟨⟨(R u65 Z129 65),Z1199,Z2258,Z3759⟩,⟨(R u65 Z437 65),Z1478,(R u98 (R u82 Z2586 82) 98),Z3924⟩,⟨Z694,(R u103 Z1789 103),(R u57 Z2971 57),Z4023⟩,⟨(R u18 Z971 18),(R u103 Z2041 103),Z3460,(R Z4154 u120 120)⟩⟩,⟨⟨(R u1 Z213 1),(R u57 Z1248 57),Z2329,Z3824⟩,⟨Z518,Z1508,Z2652,(R Z3947 u78 78)⟩,⟨Z786,(R u98 Z1827 98),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4046 u120 120)⟩,⟨(R u117 Z1058 117),(R u34 Z2122 34),Z3559,(R u117 Z1058 117)⟩⟩,⟨⟨Z317,(R u82 Z1319 82),Z2367,Z3863⟩,⟨Z558,(R Z1547 u78 78),(R (R u117 Z2747 117) u119 119),(R Z3970 u79 79)⟩,⟨(R (R Z825 u78 78) u79 79),(R u34 Z1912 34),Z3222,Z4072⟩,⟨(R u18 Z1095 18),(R (R Z2191 u47 47) u59 59),Z3616,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1176 u95 95),Z2232,Z3718⟩,⟨Z401,Z1401,(R Z2484 u128 128),Z3909⟩,⟨(R u45 Z627 45),(R u98 Z1735 98),(R u55 Z2866 55),Z4005⟩,⟨Z917,(R (R u103 Z2007 103) u119 119),Z3341,Z4135⟩⟩,⟨⟨Z184,Z1210,Z2265,Z3763⟩,⟨(R u65 Z447 65),Z1490,Z2597,Z3933⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1796 u97 97),Z3007,Z4028⟩,⟨(R u18 Z984 18),Z2052,Z3465,(R Z4164 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z1264,(R u45 Z2333 45),Z3835⟩,⟨Z525,Z1515,Z2682,(R Z3954 u78 78)⟩,⟨Z790,(R u98 Z1838 98),(R u127 (R u117 Z3152 117) 127),Z4051⟩,⟨(R u117 Z1069 117),(R u34 Z2135 34),Z3575,(R u117 Z1069 117)⟩⟩,⟨⟨Z332,(R u82 Z1332 82),(R (R Z2379 u78 78) u109 109),Z3873⟩,⟨(R Z563 u79 79),(R (R Z1628 u31 31) u64 64),(R (R u117 Z2752 117) u119 119),(R Z3975 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),(R Z3227 u128 128),Z4078⟩,⟨(R u82 Z1113 82),Z2200,Z3632,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1181 u95 95) u119 119),Z2242,Z3733⟩,⟨(R u1 Z408 1),Z1411,(R Z2511 u53 53),Z3916⟩,⟨Z632,(R u98 Z1740 98),(R u57 Z2922 57),Z4013⟩,⟨Z952,Z2011,Z3417,Z4141⟩⟩,⟨⟨Z194,Z1216,Z2269,Z3771⟩,⟨Z455,(R Z1496 u95 95),Z2630,Z3939⟩,⟨Z778,(R u34 Z1802 34),(R Z3016 u121 121),Z4034⟩,⟨(R u82 Z1000 82),(R u45 Z2065 45),Z3491,(R u82 Z1000 82)⟩⟩,⟨⟨Z262,(R Z1286 u121 121),(R u45 Z2338 45),Z3847⟩,⟨Z531,Z1525,(R u117 Z2731 117),(R Z3960 u78 78)⟩,⟨Z794,Z1852,Z3196,Z4058⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),Z3591,(R u18 Z1081 18)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z1364 u31 31) u59 59),(R u127 (R u103 Z2425 103) 127),Z3878⟩,⟨Z590,Z1646,(R Z2776 u53 53),Z3981⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1936 98),Z3317,(R Z4095 u120 120)⟩,⟨Z1129,(R Z2217 u123 123),Z3639,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u55 Z1145 55),Z2224,Z3661⟩,⟨Z385,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2460 u47 47) u64 64),(R Z3897 u79 79)⟩,⟨(R Z616 u92 92),(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2815 55) 63),Z3986⟩,⟨(R u82 Z906 82),Z1955,Z3327,Z4117⟩⟩,⟨⟨(R u65 Z126 65),Z1191,Z2255,Z3745⟩,⟨(R u1 Z421 1),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3921⟩,⟨(R (R Z670 u79 79) u109 109),(R u103 Z1777 103),Z2965,Z4018⟩,⟨Z964,Z2031,Z3452,Z4150⟩⟩,⟨⟨(R u1 Z206 1),(R Z1233 u120 120),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3820⟩,⟨(R (R Z510 u66 66) u78 78),Z1502,(R (R Z2645 u119 119) u123 123),(R Z3944 u78 78)⟩,⟨Z783,(R u34 Z1814 34),(R (R Z3094 u59 59) u64 64),Z4042⟩,⟨Z1051,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3525,Z1051⟩⟩,⟨⟨Z305,(R u18 Z1299 18),Z2348,Z3859⟩,⟨Z547,Z1535,(R u117 Z2744 117),(R Z3965 u79 79)⟩,⟨Z822,(R u34 Z1906 34),Z3210,Z4068⟩,⟨(R u18 Z1089 18),(R u98 Z2161 98),Z3613,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1158,Z2229,Z3691⟩,⟨Z398,Z1395,Z2476,Z3902⟩,⟨Z620,(R u34 Z1719 34),(R u55 Z2862 55),Z3996⟩,⟨(R u82 Z912 82),(R u103 Z1999 103),Z3335,Z4123⟩⟩,⟨⟨(R u65 Z130 65),Z1200,Z2259,Z3760⟩,⟨(R u65 Z440 65),Z1479,(R u98 (R u82 Z2587 82) 98),Z3925⟩,⟨Z695,(R u103 Z1790 103),Z2991,Z4025⟩,⟨(R u18 Z972 18),(R u103 Z2042 103),Z3462,Z4156⟩⟩,⟨⟨(R u65 Z221 65),(R u57 Z1251 57),(R u45 Z2330 45),Z3829⟩,⟨Z519,Z1510,Z2664,(R Z3950 u78 78)⟩,⟨Z787,(R u98 Z1828 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4048⟩,⟨Z1063,(R u34 Z2125 34),Z3560,Z1063⟩⟩,⟨⟨(R Z323 u39 39),(R u82 Z1322 82),Z2369,Z3864⟩,⟨(R Z559 u79 79),(R Z1551 u78 78),(R (R u117 Z2748 117) u119 119),(R Z3972 u79 79)⟩,⟨(R (R Z826 u78 78) u79 79),(R u34 Z1916 34),(R Z3224 u128 128),Z4073⟩,⟨(R u82 Z1103 82),(R (R Z2193 u47 47) u59 59),Z3618,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1177 u95 95) u119 119),Z2233,Z3719⟩,⟨Z403,Z1404,(R Z2485 u128 128),Z3911⟩,⟨(R u45 Z628 45),(R u98 Z1736 98),(R u55 Z2869 55),Z4006⟩,⟨Z948,(R (R u103 Z2008 103) u119 119),Z3385,(R Z4137 u120 120)⟩⟩,⟨⟨Z187,Z1211,Z2266,Z3764⟩,⟨(R u65 Z449 65),Z1492,(R u55 Z2606 55),Z3934⟩,⟨(R (R Z749 u31 31) u47 47),Z1799,Z3010,(R Z4030 u120 120)⟩,⟨(R u18 Z985 18),Z2055,Z3467,Z4167⟩⟩,⟨⟨(R u65 Z233 65),Z1267,(R u45 Z2335 45),Z3837⟩,⟨Z528,Z1516,Z2693,(R Z3955 u78 78)⟩,⟨Z791,(R u98 Z1839 98),(R u127 Z3154 127),Z4054⟩,⟨Z1070,(R u34 Z2137 34),Z3578,Z1070⟩⟩,⟨⟨(R u103 Z333 103),(R Z1337 u92 92),(R (R Z2380 u78 78) u109 109),Z3874⟩,⟨Z565,(R (R Z1629 u31 31) u64 64),Z2753,(R (R Z3977 u79 79) u120 120)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1923 34),(R Z3229 u128 128),Z4081⟩,⟨(R u82 Z1115 82),Z2203,Z3633,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1182,Z2250,Z3735⟩,⟨(R u1 Z411 1),Z1412,(R (R Z2538 u97 97) u121 121),Z3917⟩,⟨(R u45 Z633 45),(R u98 Z1742 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4014⟩,⟨Z960,Z2025,Z3432,Z4142⟩⟩,⟨⟨(R u1 Z195 1),Z1222,Z2271,Z3773⟩,⟨Z459,(R Z1497 u95 95),Z2636,(R (R Z3940 u78 78) u79 79)⟩,⟨Z779,(R u34 Z1810 34),Z3071,Z4035⟩,⟨(R u82 Z1008 82),(R u57 (R u45 Z2076 45) 57),Z3493,(R u82 Z1008 82)⟩⟩,⟨⟨Z277,Z1288,(R u45 Z2339 45),Z3848⟩,⟨Z532,Z1527,(R u117 Z2732 117),(R Z3961 u79 79)⟩,⟨Z796,(R (R Z1875 u39 39) u53 53),(R (R Z3198 u61 61) u64 64),Z4059⟩,⟨(R u18 Z1082 18),(R u98 Z2154 98),Z3593,(R u18 Z1082 18)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1366 u31 31) u59 59),Z2435,Z3879⟩,⟨Z598,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u117 Z2787 117),Z3982⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),Z3318,Z4099⟩,⟨(R u55 Z1133 55),(R Z2219 u123 123),Z3641,(R u55 Z1133 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u55 Z1148 55),Z2226,Z3663⟩,⟨Z386,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2462,Z3899⟩,⟨(R Z617 u92 92),(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2824 55) 63),Z3987⟩,⟨(R u82 Z907 82),(R u103 Z1986 103),Z3328,Z4118⟩⟩,⟨⟨(R u65 Z127 65),Z1192,Z2256,Z3756⟩,⟨(R u1 Z423 1),(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3922⟩,⟨Z674,(R u103 Z1778 103),(R u57 Z2966 57),Z4019⟩,⟨Z966,(R Z2034 u39 39),Z3456,Z4151⟩⟩,⟨⟨(R u1 Z207 1),(R Z1234 u120 120),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3821⟩,⟨Z512,Z1503,(R (R Z2646 u119 119) u123 123),(R Z3945 u78 78)⟩,⟨Z784,(R u34 Z1815 34),(R (R Z3096 u59 59) u64 64),Z4043⟩,⟨(R u117 Z1053 117),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3543,(R u117 Z1053 117)⟩⟩,⟨⟨Z308,(R u18 Z1303 18),Z2349,Z3860⟩,⟨Z548,Z1539,(R u117 Z2745 117),(R Z3966 u79 79)⟩,⟨Z823,(R u34 Z1910 34),Z3220,Z4070⟩,⟨(R u18 Z1093 18),(R u98 Z2163 98),Z3614,(R u18 Z1093 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1161,Z2230,Z3694⟩,⟨Z399,Z1399,Z2479,Z3903⟩,⟨Z621,(R u34 Z1723 34),(R u55 Z2863 55),Z3999⟩,⟨(R u82 Z914 82),(R u103 Z2002 103),Z3337,Z4133⟩⟩,⟨⟨Z139,Z1202,Z2261,Z3761⟩,⟨(R u65 Z443 65),Z1480,Z2594,Z3929⟩,⟨Z725,(R u103 Z1791 103),Z3003,Z4026⟩,⟨(R u18 Z981 18),(R u103 Z2044 103),Z3463,Z4157⟩⟩,⟨⟨(R u65 Z225 65),Z1256,(R u45 Z2331 45),Z3830⟩,⟨Z522,Z1513,Z2665,(R Z3952 u78 78)⟩,⟨Z788,(R u98 Z1836 98),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4049⟩,⟨(R u117 Z1064 117),(R u34 Z2128 34),Z3572,(R u117 Z1064 117)⟩⟩,⟨⟨Z329,(R u82 Z1323 82),(R (R Z2377 u78 78) u109 109),Z3866⟩,⟨(R Z560 u79 79),(R Z1552 u78 78),(R (R u117 Z2749 117) u119 119),(R Z3973 u79 79)⟩,⟨(R (R Z827 u78 78) u79 79),(R u34 Z1917 34),(R Z3225 u128 128),(R Z4075 u120 120)⟩,⟨(R u82 Z1107 82),(R (R Z2195 u47 47) u59 59),Z3619,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1179 u95 95) u119 119),Z2235,Z3722⟩,⟨Z404,Z1406,(R Z2486 u128 128),Z3912⟩,⟨Z630,(R u98 Z1737 98),Z2878,(R Z4009 u120 120)⟩,⟨Z950,(R (R u103 Z2009 103) u119 119),Z3395,Z4139⟩⟩,⟨⟨(R Z190 u66 66),Z1213,Z2267,Z3765⟩,⟨(R u65 Z450 65),(R Z1494 u95 95),Z2623,(R Z3936 u120 120)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1800 34),(R Z3013 u121 121),Z4032⟩,⟨(R u82 Z997 82),(R Z2063 u120 120),Z3488,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1273,(R u45 Z2336 45),Z3840⟩,⟨Z529,Z1519,(R Z2696 u120 120),(R (R Z3957 u78 78) u120 120)⟩,⟨Z792,(R u98 Z1840 98),(R u127 (R u117 Z3165 117) 127),Z4056⟩,⟨Z1076,(R u98 Z2145 98),Z3579,Z1076⟩⟩,⟨⟨(R u103 Z336 103),Z1341,(R u127 Z2414 127),Z3875⟩,⟨Z584,(R (R Z1630 u31 31) u64 64),Z2767,(R Z3979 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1924 34),(R u127 Z3255 127),Z4085⟩,⟨(R u82 Z1120 82),Z2205,Z3635,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1184,Z2252,Z3737⟩,⟨(R u1 Z414 1),Z1413,(R u34 (R u18 Z2551 18) 34),(R Z3918 u78 78)⟩,⟨(R u45 Z634 45),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4015⟩,⟨Z961,Z2026,Z3437,(R Z4145 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z1225,Z2275,Z3774⟩,⟨(R Z483 u2 2),(R Z1499 u95 95),(R (R Z2641 u119 119) u123 123),(R Z3941 u78 78)⟩,⟨Z780,(R u34 Z1811 34),Z3087,Z4036⟩,⟨(R u82 Z1009 82),(R u45 Z2077 45),Z3495,(R u82 Z1009 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R u18 Z1290 18),Z2341,Z3849⟩,⟨Z541,Z1528,(R u117 Z2733 117),(R Z3962 u79 79)⟩,⟨Z797,(R u117 (R u103 Z1881 103) 117),(R (R Z3199 u61 61) u64 64),(R Z4061 u120 120)⟩,⟨(R u18 Z1083 18),(R u98 Z2157 98),Z3595,(R u18 Z1083 18)⟩⟩,⟨⟨Z353,(R (R Z1367 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3881⟩,⟨(R Z612 u92 92),(R (R (R Z1655 u92 92) u95 95) u128 128),(R u117 Z2788 117),Z3983⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),Z3319,Z4101⟩,⟨(R u55 Z1136 55),(R Z2221 u123 123),Z3642,(R u55 Z1136 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
