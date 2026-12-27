import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2574694 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369617486) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417261) (lf 1810525) (lf 3522871)) (node (lf 81605370723237347941498886) (lf 136351657033880) (lf 128108608643271) (lf 3457393)) (node (lf 10671546515) (lf 5973352521) (lf 9298240007367613317292) (lf 15369175064)) (node (lf 53328528777233) (lf 53331750363153) (lf 1711438235534524524) (lf 16643981347))) (node (node (node (lf 4765048839) (lf 15436914790) (lf 4765048839) (lf 4765048839)) (lf 11142112670088899674126) (lf 139103322218653) (lf 3211591)) (node (lf 113811198828687) (lf 2072749) (lf 66528037642281) (lf 3449251)) (node (lf 2080612379) (lf 129206509478091) (lf 16175136976) (lf 10469810204)) (node (lf 1876141) (lf 132505178546321) (lf 8658034785) (lf 136351119769646))) (node (node (node (lf 1812062219) (lf 131957099724906) (lf 1812062219) (lf 1812062219)) (lf 32439284441139) (lf 106390194929471084095537232) (lf 3539291)) (node (lf 5570224147) (lf 1663171) (lf 59930565173291) (lf 83572547584016)) (node (lf 837756402579759250) (lf 14832771277) (lf 2007157) (lf 10604027934)) (node (lf 8486285992611741450374) (lf 7852433491) (lf 3244301) (lf 13087752250))) (node (node (lf 9887797121270329483274) (lf 1499191) (lf 1876069) (lf 3211625)) (node (lf 1237015) (lf 56630151028807) (lf 62129722712109) (lf 131951059927056)) (node (lf 86441664369572614550798350) (lf 114363102478534) (lf 13872528070710125199448) (lf 1597603)) (node (lf 58827831877675) (lf 14094483606) (lf 3244331) (lf 1597541)))) (node (node (node (node (lf 1597575) (lf 133054732320846) (lf 1597575) (lf 1597575)) (lf 7315234829) (lf 6510321693) (lf 3473723)) (node (lf 87420906365063) (lf 1414164371814629402) (lf 127558852821190) (lf 3391859)) (node (lf 12282224791) (lf 15638012103) (lf 62129722695729) (lf 133051108442136)) (node (lf 352291) (lf 114912858316945) (lf 16980549853) (lf 100067235512366))) (node (node (node (lf 11208351879) (lf 16108003440) (lf 11208351879) (lf 11208351879)) (lf 96218677297294) (lf 1135030266232471708) (lf 3359055)) (node (lf 7600842271574514024582) (lf 4228341815) (lf 136905372803303) (lf 3391869)) (node (lf 2080595987) (lf 1053954476615417994) (lf 64329148424243) (lf 131951865233436)) (node (lf 56628003282983) (lf 1728595) (lf 3195139) (lf 13087719478))) (node (node (node (lf 5033385995) (lf 133057014022256) (lf 5033385995) (lf 5033385995)) (lf 32439284424723) (lf 15101296848) (lf 3440993)) (node (lf 10403094675) (lf 11953940565911115726914) (lf 1630362445917274154) (lf 10939924496)) (node (lf 10478164982626875818004) (lf 1695823) (lf 68727329415221) (lf 131951999451166)) (node (lf 3288670247) (lf 7852499029) (lf 3522841) (lf 15369453626))) (node (node (lf 1171471) (lf 1396149973036613654) (lf 958565) (lf 3359083)) (node (lf 30238650343447) (lf 13893181639) (lf 68727060930605) (lf 85772107743256)) (node (lf 10671571094) (lf 113813011087502) (lf 16712106216) (lf 15033720928)) (node (lf 58827831861259) (lf 66526963769417) (lf 3440943) (lf 15704342595)))) (node (node (node (node (lf 1335443) (lf 15369764960) (lf 1335443) (lf 1335443)) (lf 1941677) (lf 53332555767837) (lf 3547567)) (node (lf 113810124972175) (lf 1532075) (lf 127008761233574) (lf 3178869)) (node (lf 48930482233367) (lf 15638012041) (lf 13577380161132188991568) (lf 10469269532)) (node (lf 1400995) (lf 132506252353743) (lf 1056863) (lf 113261375242286))) (node (node (node (lf 13356032135) (lf 16644874360) (lf 13356032135) (lf 13356032135)) (lf 96218677297294) (lf 6510338127) (lf 3162451)) (node (lf 114908697059465) (lf 4228309023) (lf 136904835915945) (lf 3539325)) (node (lf 3959644179) (lf 7315497035) (lf 1666395641519685682) (lf 10603487262)) (node (lf 56628003266567) (lf 12470512450370236071954) (lf 3326211) (lf 15369420854))) (node (node (node (lf 13624254603) (lf 138554706460786) (lf 13624254603) (lf 13624254603)) (lf 92487031301390908245950482) (lf 1859683) (lf 3539297)) (node (lf 12013756563) (lf 1679561) (lf 15906726059) (lf 9664225296)) (node (lf 14832345243) (lf 12322848423588720623686) (lf 112434676557187076642734132) (lf 11677319203)) (node (lf 15637749927) (lf 16443482325) (lf 3359007) (lf 133053390143546))) (node (node (lf 43432789811215) (lf 100617260679318) (lf 2007269) (lf 3178861)) (node (lf 10256632912558071889926) (lf 13893165191) (lf 139104396091627) (lf 95667712540696)) (node (lf 18144022470681) (lf 53331750412361) (lf 1990891) (lf 15435874339)) (node (lf 96218878664843) (lf 6241804363) (lf 3277107) (lf 16241279043)))) (node (node (node (node (lf 1543626759) (lf 133055940280416) (lf 1543626759) (lf 1543626759)) (lf 26941189349391) (lf 139103322218709) (lf 3260741)) (node (lf 113811198697611) (lf 1532061) (lf 62129454243881) (lf 3252619)) (node (lf 10268893321) (lf 5302214667) (lf 132507057856721) (lf 102265050841116)) (node (lf 1384611) (lf 123709085556881) (lf 8658067577) (lf 126455514972206))) (node (node (node (lf 900812294115631238) (lf 131956831289446) (lf 900812294115631238) (lf 900812294115631238)) (lf 62125695688745) (lf 6375989279) (lf 3391835)) (node (lf 114358941221000) (lf 614467) (lf 9150634525732254580904) (lf 3441023)) (node (lf 102815008792731) (lf 7315496973) (lf 16309313747) (lf 102265185058846)) (node (lf 127005338443943) (lf 1089987672217763986) (lf 3514795) (lf 133053121708086))) (node (node (lf 11476885643) (lf 1089973376620322978) (lf 133606435250403) (lf 3408231)) (node (lf 15944596496403) (lf 1876173) (lf 1062978719843958954) (lf 9664503824)) (node (lf 18144022454287) (lf 114912858300615) (lf 1135041812513980628) (lf 12482723875)) (node (lf 1400875) (lf 14094483606) (lf 3522847) (lf 13826023502))) (node (node (lf 25840603750407) (lf 16711606441) (lf 1612345848116297798) (lf 3342701)) (node (lf 10671562903) (lf 1646665) (lf 132507057627309) (lf 13087473688)) (node (lf 53328528793625) (lf 62127843434513) (lf 2072701) (lf 16107044899)) (node (lf 129205167055019) (lf 1558297154291384394) (lf 3408183) (lf 16912449603))))) (node (node (node (node (node (lf 1138823) (lf 126457662455886) (lf 1138823) (lf 1138823)) (lf 3288703019) (lf 6510321749) (lf 3359035)) (node (lf 87420906365067) (lf 1531963) (lf 128108608643239) (lf 3482023)) (node (lf 12282159251) (lf 7047094345) (lf 1974385) (lf 126454038577176)) (node (lf 53328528744465) (lf 62128917192721) (lf 1711438235534524508) (lf 16644333688))) (node (node (node (lf 9597689991) (lf 15704342629) (lf 9597689991) (lf 9597689991)) (lf 11142112670088899641358) (lf 139103053717661) (lf 3342663)) (node (lf 6420178585566483398790) (lf 2072733) (lf 108807456308923179341512744) (lf 3187075)) (node (lf 1946378259) (lf 113813212455051) (lf 132506990739664) (lf 15369207836)) (node (lf 125355869667490) (lf 132506252353681) (lf 8657969249) (lf 138550143057966))) (node (node (node (lf 2885804043) (lf 133056611369066) (lf 2885804043) (lf 2885804043)) (lf 63225610018867) (lf 106390194929471084095537184) (lf 3318163)) (node (lf 5570256915) (lf 1728707) (lf 59930564976683) (lf 85771570872336)) (node (lf 837756402579759242) (lf 15906513101) (lf 68727597867123) (lf 15369224222)) (node (lf 8486322021408760414342) (lf 5704933397) (lf 3244303) (lf 113262180548666))) (node (node (lf 86321394720907) (lf 30239992635415) (lf 827491) (lf 3228009)) (node (lf 17044108140563) (lf 56630151012359) (lf 68726792478797) (lf 133050571571216)) (node (lf 86441664369572614550765582) (lf 936862535504150670) (lf 1693423836756607080) (lf 13825064995)) (node (lf 32438747488267) (lf 66526963769429) (lf 3309867) (lf 1876163)))) (node (node (node (node (lf 1204363) (lf 136353267253326) (lf 1204363) (lf 1204363)) (lf 1417387) (lf 8389369941) (lf 3506491)) (node (lf 96216999387271) (lf 1414164371814563866) (lf 127558852821158) (lf 3424627)) (node (lf 12282159239) (lf 13490512009) (lf 70926084186161) (lf 136349643374616)) (node (lf 417827) (lf 123709085573321) (lf 2072813) (lf 102266258800686))) (node (node (node (lf 13355835527) (lf 16241279077) (lf 13355835527) (lf 13355835527)) (lf 11745444006) (lf 1135030266232406172) (lf 3408207)) (node (lf 1187857) (lf 4228341807) (lf 132506789404873) (lf 3416479)) (node (lf 32437673615371) (lf 1679437) (lf 63228563054643) (lf 133051376877596)) (node (lf 56628540153895) (lf 7718215763) (lf 3227907) (lf 113261912113206))) (node (node (node (lf 5033517067) (lf 136355548954736) (lf 5033517067) (lf 5033517067)) (lf 63225878470707) (lf 1843420) (lf 3473761)) (node (lf 10403111059) (lf 1646787) (lf 1630361895557480490) (lf 95667175669776)) (node (lf 10478164982626875817996) (lf 44535523139599) (lf 68727597867093) (lf 133051511095326)) (node (lf 7046766631) (lf 14832804051) (lf 3391773) (lf 126456320278586))) (node (node (lf 17043571204107) (lf 11437260579116744491030) (lf 1876195) (lf 3391851)) (node (lf 30238247673863) (lf 15503794375) (lf 110016382146554406048989228) (lf 86871619387416)) (node (lf 10671571086) (lf 1712209) (lf 2072819) (lf 1876003)) (node (lf 90067113590792198824411146) (lf 53332287234073) (lf 3457327) (lf 15705071722)))) (node (node (node (node (lf 1597587) (lf 126458870415456) (lf 1597587) (lf 1597587)) (lf 15906218125) (lf 68725987057741) (lf 3178821)) (node (lf 113811198713999) (lf 1532059) (lf 1908841) (lf 3277173)) (node (lf 48929945346057) (lf 1663051) (lf 13577380161132188991536) (lf 10940022812)) (node (lf 1466531) (lf 123709085573265) (lf 1056831) (lf 123156980039726))) (node (node (node (lf 22541666230281) (lf 16912449637) (lf 22541666230281) (lf 22541666230281)) (lf 26941189365777) (lf 6510338079) (lf 3277139)) (node (lf 79724123619464) (lf 4228243487) (lf 136905372803273) (lf 3359103)) (node (lf 3959644171) (lf 6241787981) (lf 1666395090623021106) (lf 10940039198)) (node (lf 56628540137479) (lf 16309199059) (lf 3350935) (lf 126456051843126))) (node (node (node (lf 10403045515) (lf 138555109113976) (lf 10403045515) (lf 10403045515)) (lf 133603213631667) (lf 63229100089443) (lf 3162467)) (node (lf 14161240211) (lf 1745097) (lf 15772442827) (lf 13087408144)) (node (lf 990878240020267148) (lf 12322848423588720623630) (lf 139104933028083) (lf 11678277678)) (node (lf 1384585) (lf 14832803989) (lf 3408159) (lf 136351925076026))) (node (node (lf 43433863553039) (lf 1499305) (lf 1892455) (lf 3244397)) (node (lf 87421443301523) (lf 127007486173319) (lf 132507057873069) (lf 100065759117336)) (node (lf 18144022470673) (lf 62127843434569) (lf 1990843) (lf 15436374118)) (node (lf 129204361732267) (lf 6241804315) (lf 3309875) (lf 16241942642)))) (node (node (node (node (lf 2617368583) (lf 136354475212896) (lf 2617368583) (lf 2617368583)) (lf 26941189316623) (lf 123709890928797) (lf 3293509)) (node (lf 96217938911367) (lf 2072763) (lf 66527500755017) (lf 3375481)) (node (lf 84122707067016) (lf 58829174300683) (lf 132506990739664) (lf 13087506460)) (node (lf 1417379) (lf 132505178579089) (lf 8658067569) (lf 128654538260526))) (node (node (node (lf 900812294652502150) (lf 133056342933606) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688721) (lf 1843297) (lf 3440987)) (node (lf 1204243) (lf 680003) (lf 9150666052578913616040) (lf 3473791)) (node (lf 102814874558603) (lf 14027432139) (lf 16309313715) (lf 13087522846)) (node (lf 127005875364007) (lf 1744981) (lf 3547567) (lf 136351656640566))) (node (node (lf 13624369291) (lf 1089973376418857106) (lf 8634112179769926238370) (lf 3424615)) (node (lf 86321931657363) (lf 1876181) (lf 1941613) (lf 15369109520)) (node (lf 17044242358287) (lf 114912858300559) (lf 1135043461982748884) (lf 12483584058)) (node (lf 32438747504683) (lf 1720470) (lf 3178789) (lf 15033172035))) (node (node (lf 43432789794823) (lf 1384601) (lf 1612345848116297766) (lf 3285391)) (node (lf 10268893319) (lf 5436416071) (lf 9298240007368016167084) (lf 113259898847256)) (node (lf 53328528793617) (lf 62128917192781) (lf 70926889558125) (lf 16107462768)) (node (lf 129204361715851) (lf 1558297154291384346) (lf 3424567) (lf 16913031292))))) (node (node (node (node (node (lf 1204359) (lf 128656685744206) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 6510321741) (lf 3391803)) (node (lf 96216999387275) (lf 32439015923739) (lf 128108608413863) (lf 3539313)) (node (lf 100615985488007) (lf 7047159881) (lf 70926084186217) (lf 128653061865496)) (node (lf 1335331) (lf 123709085573325) (lf 1711438235534458972) (lf 16912449571))) (node (node (node (lf 13355786375) (lf 15705350250) (lf 13355786375) (lf 13355786375)) (lf 11142112669538808283150) (lf 139103053652125) (lf 3162443)) (node (lf 7600770206283894702214) (lf 16979959965) (lf 108807751456828358694338600) (lf 3219847)) (node (lf 3959660571) (lf 129206509461643) (lf 1990771) (lf 126454307012636)) (node (lf 1368103) (lf 8265082710607389065360) (lf 3162371) (lf 102266795671606))) (node (node (node (lf 5033287691) (lf 136355146301546) (lf 5033287691) (lf 5033287691)) (lf 63225878454323) (lf 106390194929471084095471648) (lf 3375457)) (node (lf 5570453523) (lf 1859779) (lf 1630362445917470794) (lf 86871082516496)) (node (lf 837755303000948874) (lf 15906611405) (lf 66528306159701) (lf 126454441230366)) (node (lf 8486322024707295297670) (lf 6241853525) (lf 3522833) (lf 123157785346106))) (node (node (lf 95117487743115) (lf 1396149973036711974) (lf 860261) (lf 3309929)) (node (lf 30238247673875) (lf 12027628456416746422278) (lf 68726792478765) (lf 136349106503696)) (node (lf 86441664369572064459407374) (lf 114363102478478) (lf 1693423836756607064) (lf 13825761358)) (node (lf 58827831894059) (lf 53332287332377) (lf 3359023) (lf 15435874371)))) (node (node (node (node (lf 1335435) (lf 138552290541646) (lf 1335435) (lf 1335435)) (lf 15906218155) (lf 8389369885) (lf 3522875)) (node (lf 113809185431687) (lf 11584834533905444192282) (lf 1044962122311188646) (lf 3473779)) (node (lf 6715326495144419672198) (lf 15638077641) (lf 70926084153393) (lf 138548666662936)) (node (lf 811043) (lf 132505178595529) (lf 2072797) (lf 11677491246))) (node (node (node (lf 11208417415) (lf 16242221170) (lf 11208417415) (lf 11208417415)) (lf 11745443982) (lf 1135028616360984732) (lf 3457359)) (node (lf 44533509398543) (lf 4228341791) (lf 132506789404841) (lf 3441021)) (node (lf 2080595979) (lf 5436448843) (lf 1666395641519816786) (lf 136349911810076)) (node (lf 30239724199943) (lf 63227623530515) (lf 3260675) (lf 123157516910646))) (node (node (node (lf 9597722763) (lf 138554572243056) (lf 9597722763) (lf 9597722763)) (lf 63225610002451) (lf 15101296848) (lf 3490145)) (node (lf 12013723795) (lf 1679555) (lf 15906726115) (lf 100065222246416)) (node (lf 121506572230805) (lf 44535523106831) (lf 68727597867061) (lf 136350046027806)) (node (lf 7046832169) (lf 16443416787) (lf 3490077) (lf 128655343566906))) (node (node (lf 43431850270727) (lf 12282388631) (lf 1908965) (lf 3457387)) (node (lf 30238650327059) (lf 13490512007) (lf 110016824868412175078228012) (lf 10200834072)) (node (lf 10671538318) (lf 53331750412365) (lf 2072811) (lf 1335397)) (node (lf 90068884532266470469812234) (lf 66526963769369) (lf 3506479) (lf 16107044931)))) (node (node (node (node (lf 873787397950750854) (lf 128657893703776) (lf 873787397950750854) (lf 873787397950750854)) (lf 1433647) (lf 53332555702301) (lf 3195205)) (node (lf 96217938911371) (lf 12550824091) (lf 66528037642343) (lf 3309941)) (node (lf 10330573015638421454868) (lf 5302231115) (lf 13577380161132188794928) (lf 95667980976156)) (node (lf 1859747) (lf 132505178595473) (lf 778303) (lf 11677769774))) (node (node (node (lf 84122371432583) (lf 16913309820) (lf 84122371432583) (lf 84122371432583)) (lf 62125695688749) (lf 778319) (lf 3293523)) (node (lf 936828446616682632) (lf 1597507) (lf 136905372803241) (lf 3383707)) (node (lf 87421711769747) (lf 7315529805) (lf 16443662547) (lf 95668115193886)) (node (lf 100617059377319) (lf 14295916691) (lf 3449251) (lf 128655075131446))) (node (node (lf 11476787339) (lf 133602945163411) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 14161436819) (lf 1876169) (lf 15772442795) (lf 113259361976336)) (node (lf 1302559) (lf 12322848423588720590862) (lf 136905641320661) (lf 12214255651)) (node (lf 1908905) (lf 14161600663) (lf 3473695) (lf 138550948364346))) (node (node (lf 25840603750411) (lf 1499289) (lf 57731273482311) (lf 3260781)) (node (lf 10268893331) (lf 15503777927) (lf 139104396091597) (lf 102264782405656)) (node (lf 53328528793629) (lf 62128917192783) (lf 1925307) (lf 15704342563)) (node (lf 129204227498123) (lf 6241738779) (lf 3326259) (lf 16643981379)))) (node (node (node (node (lf 4764852231) (lf 138553498501216) (lf 4764852231) (lf 4764852231)) (lf 25841409253391) (lf 139103322218701) (lf 3342661)) (node (lf 113810124955783) (lf 16980074653) (lf 66527500754985) (lf 3408249)) (node (lf 1269787) (lf 7181262859) (lf 16175169768) (lf 113260167282716)) (node (lf 1417385) (lf 132506252353737) (lf 8658067553) (lf 131953073193006))) (node (node (node (lf 1138699) (lf 136354877866086) (lf 1138699) (lf 1138699)) (lf 62125695639569) (lf 53332555800657) (lf 3473755)) (node (lf 3422724115) (lf 811075) (lf 1925227) (lf 3506559)) (node (lf 102815008776339) (lf 14832738507) (lf 16309182643) (lf 113260301500446)) (node (lf 127005875298439) (lf 5973385299) (lf 3383707) (lf 138550679928886))) (node (node (lf 13624500363) (lf 7852171315) (lf 8929260084949279064226) (lf 3457383)) (node (lf 116558434312338) (lf 1026937276964864194) (lf 68727060930667) (lf 126453501706256)) (node (lf 86441664234464075638292494) (lf 114912858267791) (lf 2039929) (lf 1597475)) (node (lf 25841543503883) (lf 14094483606) (lf 3309861) (lf 15033983072))) (node (node (lf 43433863536647) (lf 2039977) (lf 1612345848116068390) (lf 3375473)) (node (lf 12282175639) (lf 5973286983) (lf 8855504637150434525356) (lf 123155503644696)) (node (lf 18143888220177) (lf 53331750395921) (lf 68727329366109) (lf 16241279011)) (node (lf 8633913991695816810658) (lf 1558297154291318810) (lf 3473719) (lf 123159127523406))))) (node (node (node (node (node (lf 1335431) (lf 131955220676686) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 8389402717) (lf 3440955)) (node (lf 113809185431691) (lf 1414164371814629418) (lf 127008828350631) (lf 3359091)) (node (lf 10671546503) (lf 14027399367) (lf 62129722695761) (lf 131951596797976)) (node (lf 319523) (lf 132505178595533) (lf 16980549869) (lf 16912769148))) (node (node (node (lf 10134610055) (lf 16107044965) (lf 10134610055) (lf 10134610055)) (lf 96218744414351) (lf 1135030266232471756) (lf 3342667)) (node (lf 7600842263877932630150) (lf 138550948757660) (lf 108807751488355205353373736) (lf 3375485)) (node (lf 32437673615379) (lf 927853687049044106) (lf 64329148555347) (lf 128653330300956)) (node (lf 30239724216359) (lf 8855378520966094717072) (lf 3187075) (lf 12214362166))) (node (node (node (lf 2885902347) (lf 138554169589866) (lf 2885902347) (lf 2885902347)) (lf 63225475784723) (lf 106390194929471083827036192) (lf 3408225)) (node (lf 10134659219) (lf 630857) (lf 1630362445917470762) (lf 9663963152)) (node (lf 1286173) (lf 14832738445) (lf 66528306159669) (lf 128653464518686)) (node (lf 1384489) (lf 7852466261) (lf 3211543) (lf 12483076154))) (node (node (lf 918828891648401546) (lf 1396149973036711958) (lf 893029) (lf 3342697)) (node (lf 17044108140551) (lf 12027736542807803314182) (lf 68727060930637) (lf 138548129792016)) (node (lf 87421577519247) (lf 114363102445710) (lf 1693423836756508760) (lf 15033172003)) (node (lf 58827026554891) (lf 66526426865689) (lf 3408175) (lf 15436636262)))) (node (node (node (node (lf 1597579) (lf 15033213024) (lf 1597579) (lf 1597579)) (lf 1417357) (lf 68725987057749) (lf 3350935)) (node (lf 96217938927759) (lf 12550758555) (lf 127558852591782) (lf 3539315)) (node (lf 1253401) (lf 14027399305) (lf 62129454063665) (lf 86871887822876)) (node (lf 1368227) (lf 114912858284177) (lf 16980484317) (lf 13087653934))) (node (node (node (lf 13355901063) (lf 16643981413) (lf 13355901063) (lf 13355901063)) (lf 11745411214) (lf 794719) (lf 3490127)) (node (lf 82209907429036952849072136) (lf 4228309039) (lf 136904835915977) (lf 3473789)) (node (lf 3959676955) (lf 6241755211) (lf 1666395641519816754) (lf 138548935098396)) (node (lf 56628540203047) (lf 7718199315) (lf 3293443) (lf 12214640694))) (node (node (node (lf 10403029131) (lf 136355683172466) (lf 10403029131) (lf 10403029131)) (lf 63225878437907) (lf 1843408) (lf 3514795)) (node (lf 14161207443) (lf 1745091) (lf 15906726091) (lf 102264245534736)) (node (lf 10537361549) (lf 43435743043599) (lf 112434528969722038816768052) (lf 138549069316126)) (node (lf 1384615) (lf 14295916693) (lf 3522845) (lf 131953878499386))) (node (node (lf 25840603766799) (lf 12282290327) (lf 1941733) (lf 3506539)) (node (lf 30238650327047) (lf 15503843527) (lf 110016824881924623227781164) (lf 10939990040)) (node (lf 87421510402190) (lf 62127843434573) (lf 2072763) (lf 1876131)) (node (lf 102816082665643) (lf 66526426767385) (lf 3522863) (lf 16107724912)))) (node (node (node (node (lf 2617319431) (lf 131956428636256) (lf 2617319431) (lf 2617319431)) (lf 26941189349415) (lf 68725987057693) (lf 3227973)) (node (lf 113810124955787) (lf 1532077) (lf 62129454243913) (lf 3342709)) (node (lf 10330573015638421454856) (lf 7181295691) (lf 13577380161131920359472) (lf 100066027552796)) (node (lf 10773348927599370633250) (lf 132506252353741) (lf 210015311609918) (lf 15369355310))) (node (node (node (lf 110511187435657) (lf 128658296356966) (lf 110511187435657) (lf 110511187435657)) (lf 26941189333009) (lf 778271) (lf 3359067)) (node (lf 114358941237388) (lf 581699) (lf 8855486620552901755048) (lf 3408255)) (node (lf 87421711769739) (lf 7315628109) (lf 134706483716307) (lf 100066161770526)) (node (lf 96218610196615) (lf 16309182611) (lf 3482023) (lf 131953610063926))) (node (node (lf 13624270987) (lf 837769598262853778) (lf 106994141352965631956762658) (lf 3359079)) (node (lf 7748434236364146507923) (lf 1745101) (lf 15772246187) (lf 123154966773776)) (node (lf 18144022454295) (lf 12322848423038629232654) (lf 139104933028053) (lf 12215148598)) (node (lf 15637749897) (lf 1720518) (lf 3490079) (lf 13825065027))) (node (node (lf 43432789794827) (lf 2039991) (lf 57731273252903) (lf 3309933)) (node (lf 87421443301511) (lf 8486430125394151096454) (lf 139104396091565) (lf 10201096216)) (node (lf 18144022437905) (lf 53331750412305) (lf 138554707361978) (lf 15704809578)) (node (lf 102816082649227) (lf 5570650139) (lf 3359031) (lf 16644595832)))) (node (node (node (node (lf 4764917767) (lf 15435874405) (lf 4764917767) (lf 4764917767)) (lf 11142112670088899674150) (lf 123709890863261) (lf 3162439)) (node (lf 113811198697607) (lf 1417373) (lf 66528037642313) (lf 3424633)) (node (lf 32437673631771) (lf 99740291179273090748661770) (lf 16175169744) (lf 123155772080156)) (node (lf 1876137) (lf 123709085524113) (lf 8658034801) (lf 133052584837166))) (node (node (node (lf 2885787659) (lf 138553901154406) (lf 2885787659) (lf 2885787659)) (lf 1466419) (lf 53332287299617) (lf 3490139)) (node (lf 3422740499) (lf 1630403) (lf 59930565173323) (lf 3539327)) (node (lf 102815008776331) (lf 15906480331) (lf 1099011914909499570) (lf 123155906297886)) (node (lf 6715398561535624495238) (lf 6241820755) (lf 3178765) (lf 12482797626))) (node (node (lf 7453250302387237781643) (lf 7852171285) (lf 8929278099347788546210) (lf 3178857)) (node (lf 116558702747794) (lf 1630279) (lf 62129722712141) (lf 128652524994576)) (node (lf 86441664369572614550798358) (lf 113813078204559) (lf 66528306077785) (lf 1335363)) (node (lf 58827026571307) (lf 1622166) (lf 3326245) (lf 1876035))) (node (node (lf 43433863667727) (lf 2039961) (lf 1612345298024710182) (lf 3408241)) (node (lf 100615985488019) (lf 7047028807) (lf 9298226494919463764140) (lf 10201374744)) (node (lf 53328528777241) (lf 62128917192777) (lf 14020102025498824900700) (lf 16241680498)) (node (lf 8633913990596238000266) (lf 1558297153620230170) (lf 3506487) (lf 13825253454))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215636b823b0f25 0xd4242bc46709d9 0x11e242cc3750862 0x11ea42dc2b7057a) (w 0xf5a42ec187031a 0x88242fc47905be 0x1ad432b486180de 0x174635a85d08caf)) (q (w 0x196c431c6a10bd1 0x204c24a881a90cb 0x21a61f6870290cf 0x212c40b83ed0e0d) (w 0x21b61c4836490d7 0x21a641e88691025 0x1f12437c6a10d3d 0x11642444871825e))) (q (q (w 0x179635a85e490e7 0x21d634f86a10c91 0x12542b04877888e 0x21ee2e8864490f3) (w 0x21f62de86b30b2d 0x191243fc6b50d35 0x1ad435948818d6a 0x165c442c6451107)) (q (w 0x1a6a444c447110f 0x1ad4301488b8cae 0x186c32185dc8c07 0x1972446c2c9032e) (w 0x224623f888f8b6e 0x165c441c8830d35 0x21fe43f85f69127 0xd9a44ac1d10975)))) (q (q (q (w 0x1ad433e4897804e 0xb7244dc6b31133 0xb721c7c389071e 0x16ec2ec489d8646) (w 0x185c34c86728bb3 0x87a276c2c909da 0x179433e489f835e 0x228620487288bcb)) (q (w 0x16e435ec6bd0b2d 0x1a0c2ea48a38bae 0x60c22348a58bd6 0x4bc0b048a78706) (w 0x10bc21b873e9153 0x22b60f282209157 0x12e2457c10902dd 0x1602458c309090a))) (q (q (w 0xf7a459c5990a9a 0xe1c16e48b5860e 0x5e40748162916f 0xa643ea48b98562) (w 0xe4422748bb8546 0x22fe07c8168917b 0x1cd2460c0f902d9 0x2840b548c3917e)) (q (w 0x1e2405087aa918b 0x232604a8014918f 0x232e3c487a90eae 0x1e1c3fd88c90f45) (w 0x23362de86a69193 0x1932467c2a30e9d 0x1a0c316464d8c9e 0x113a468c6bb0c5b))))) (q (q (q (q (w 0x193c31748d3873a 0x17ea46ac5ed0c5f 0x21ec22248d78b6a 0x236e154873891b3) (w 0x191431bc6b50c6d 0x237e2dc860a91bb 0x174c470c6ab0c09 0x237e46f863e91c7)) (q (w 0x52472c6370d4d 0x52473c7870ff6 0x52474c7690fba 0x4dc475c7c10eb6) (w 0xe2c16e48ed826a 0x112c227841d0832 0x23c6177836091df 0x16d435cc6b90b2d))) (q (q (w 0x107420c82dc91e7 0x23d613d81a2883b 0x17aa47bc1bb0455 0x25c3fe48f98b6e) (w 0x2c0a048fb91d2 0xe1416e41418286 0x1dbe3b780148287 0x16e42ff48fd85ba)) (q (w 0x5247fc5d704d2 0x1aea480c7a90eae 0x165c2f589038d06 0x17ba482c2230bd7) (w 0x7c411645ef8b76 0x242635586a8920f 0x5aa485c5b90bad 0x243e09f890d812e)))) (q (q (q (w 0x1ec43ab829711e9 0x28411647578f4a 0x88c2dc85ec9223 0x184c16445b98bae) (w 0x20d43c381a28baf 0x1e1e15081a28bdb 0x9ec3ad87c90faa 0x65c2d985de8eb7)) (q (w 0x177e04a816a8b67 0x4f4489c0f302d1 0x63c0c98270922b 0xafc16183e0922f) (w 0x246e47085f89233 0x18a248ec26b0512 0x1ad431448cd919a 0xd54490c645123f))) (q (q (w 0x249635586389247 0xd9a493c5990e9d 0xba41b3492985de 0x14ae295847e9257) (w 0x24b640683911099 0x17522a9c5530ad1 0x24c61aa892f8c5a 0x24ce2ce85991035)) (q (w 0x24d62cf85a31035 0x24de3d685a10f75 0x1da440887871039 0x1e1e43185fa8ed3) (w 0xd9c1b080570145 0x1cd4156878a8147 0xacc155873890c7 0xb14248486390c6)))))) (q (q (q (q (q (w 0x10dc3a64939857e 0x24f624a847c9277 0x24fe3a9878f0029 0x245e48c89170029) (w 0x3241e9814d01bd 0x1f643b280148193 0x1d962298746829b 0x114c40a49418e96)) (q (w 0x2516090871e9287 0x251e40985a11079 0xf6a4a4c1f70459 0x63c0e0494b876a) (w 0x147418684b88383 0x228c0b1494d8a3e 0x205c2d0884a929f 0x16dc3404935926a))) (q (q (w 0x1c7c206881c8d03 0x11bc1a1850092a3 0x19a635a866892a7 0xa2a4aac2f306cd) (w 0x674140495783ca 0x1a2e350868a92b3 0x148428e834109fd 0x1a1e35a868692b7)) (q (w 0x13fa4aec4db0a39 0x754290851d0686 0x1a6c2b3495f833e 0x160c2da86ac92c3) (w 0x40400a469f8d3e 0x11bc27f4963820e 0x259e484869c92cb 0x1ff24b4c7870449)))) (q (q (q (w 0x1a8c2d2496b886a 0x65c00085db12db 0x25c60ef81e712df 0x1f0c39c80910d9d) (w 0x25d61f6856492e7 0x1a224bbc5430e99 0x79411246898d56 0x25de4bb874e92f3)) (q (w 0x16962d385a50001 0x19fa2d3c8e10cb1 0xbc1b346599212 0x25f62a1853092f7) (w 0x25fe30286ab0bcd 0x26063e981e50f41 0x9a24b5c42f12d5 0xe3416e4983835e))) (q (q (w 0x261e0d78224930b 0x11fa2ddc5bb0c19 0x11ac22e460d835e 0x180c353445d832a) (w 0x262e04e816c9313 0x23a24c6c4170afd 0x21d42b3498f820e 0x18a644c862890eb)) (q (w 0x14ca44cc91b04c9 0x16544c3491b8496 0x19b6341866c930f 0x82c11646838c12) (w 0x264e12582889323 0xa2a4cac1e50991 0x19aa341c4c90d06 0x265e2fc866b8d56))))) (q (q (q (q (w 0x8824ccc5bb050d 0x10bc47d45e58bca 0x266e4b58349013a 0x267609e842f0f89) (w 0x204a4cfc4db0a35 0x1a8c31849a1885e 0x18924d1c6130c63 0x150c40646258d46)) (q (w 0x269e1c88448934b 0x26a604e80a1127d 0xf7a4d5c4dd0b09 0x137428a49ad85d2) (w 0x196e350865a935f 0xda2350c1cf0381 0x2841b249b185de 0x26d617483609367))) (q (q (w 0xb44dbc03107bd 0x11ec26085129373 0xbc41f044c1843e 0x9a43c3821e8a27) (w 0x26ee1c8851e8f0f 0x15a24dec3cb05b9 0x34c0b449bf8ab2 0x18aa4e1c3db1383)) (q (w 0x15a2302c6050d56 0x13024e2c4930a82 0x16dc33e85e90cba 0x17ec2fe85bd0b6a) (w 0x164424a82690bee 0x12da260c1af0b2a 0x13022dac56903aa 0x19b426444c18476)))) (q (q (q (w 0x50e1c581428b6f 0xda22dec21112a5 0xe441b045f78142 0x271e15f83d692a7) (w 0x524e4c6a104e1 0x271a377c6f90dde 0x10d440049c78586 0x273604180b69397)) (q (w 0xb24000896d0c25 0x904124896e8c27 0x273e21a880a92db 0x274614d82990859) (w 0x274e1ed83cb0895 0x5320ccc1990029 0xe7416e49d5886a 0x15a423889be93af))) (q (q (w 0x276e041816a93b3 0x112a4eec4350f55 0x5b24efc44f0682 0x278e0b589e18196) (w 0x16124f2c30d089d 0x164426e89e7881a 0x116e235845a93d3 0x10a621482d70855)) (q (w 0xda2215c383088d 0x25c0b649eb80b6 0x27be0ea856893db 0x1e244f8c06f0d99) (w 0x21ee43d844293e7 0x121c22e49f582be 0x27e635585d293ef 0x220e2cb88830ac9))))))) (q (q (q (q (q (q (w 0x221c22149fb8a86 0x27fe49286b693fb 0x101c500c59707f2 0x184a501c42f0b3a) (w 0x123a18cc3150632 0x13fa502c30d060e 0xa1429944ff868a 0x13742624a078996)) (q (w 0x94185803a9413 0x12a4290430b83a6 0x4bc156815e9417 0x18e64fc8638941b) (w 0x27e609783fd141a 0xff24ebc39713ad 0x57a507c3170242 0x159a508c2ad023e))) (q (q (w 0x21de24a83ed10ee 0x284e36081730dd1 0x2e405b80230075 0x285e17783e0942b) (w 0x28a50cc40707f9 0xd9250dc3670052 0x110a50ec05b00a6 0xe250fc3fb11ba)) (q (w 0x183c3134a2183a6 0x189e000831f0b62 0x288e24b837f0a21 0x17ee13388f30bf5) (w 0x1442479c8a302bd 0x4dc38a4a2586ea 0x289e0bc817f0e6a 0x110a514c371088d)))) (q (q (q (w 0x5e43784a2b87da 0x28be35b8596945b 0x10243d1829d0e29 0x101c4fe429d880e) (w 0x1aa435586b69463 0x15fc35bc5970d53 0x187630e82c89467 0x1e2251ac6a70b01)) (q (w 0x240c32e4a378562 0x1e7424a84790b2e 0x11e444585668cbb 0x25c1b4488b892a) (w 0x1acc44084409207 0x165c35485849103 0x28e61b583508d53 0xa3451dc5bb0d7d))) (q (q (w 0x18443004a3d8b2e 0xf5c01783da8c03 0x29061b58360947f 0x9aa521c02706d1) (w 0xbdc1eb4a458c02 0x224c43c4a47947e 0xac412987889493 0x5ec39a425390c6)) (q (w 0x226e44d85969497 0x1bc2526c49508f1 0x1e5c3a9817911ea 0x12c40e7848a91eb) (w 0x185e30b82c8949f 0x196628886590afd 0x225624488950921 0x1112528c4a90ad1))))) (q (q (q (q (w 0x28b439a4a538c8a 0x544b180f5145b 0xa323a9c78f0ea6 0x9fc3784963825e) (w 0x1914222817914ab 0x101c2cb86b30d6a 0x1ad62b587a28d67 0xff252bc36b0899)) (q (w 0x186c1644a59825e 0x296e21b85968c37 0x129a276c20709d9 0x297623c847f0396) (w 0xb22440c8810b2d 0x248c22349a39346 0x18fe327863e9247 0x1e7251dca3b0b2d))) (q (q (w 0x19743cc4a499492 0x292652487988cbb 0x1e2a129c2530e69 0x1e3c5234a5f8552) (w 0x28ee51d828894c3 0x1cd2481c3251205 0x6744a64a37946e 0x23d63cb88f514c7)) (q (w 0x101c52d88850889 0x296e4438444910b 0x27fe2cb89ff07f5 0x5b2532c2ef07ad) (w 0x29a60b48a6780a6 0x1e22535c071129d 0x23442cb4a6d84ee 0xb7c1aa48d186a2)))) (q (q (q (w 0x1c4498816094df 0x1176162845c94e3 0x116a4fbc2bf13ed 0x64c12d445b832a) (w 0x6fe0c781be84b7 0x15620e2c18f0389 0x65422f455988e2 0xee616183b888bf)) (q (w 0x7fa0fec19103f9 0xb0419341ff8322 0x70e0c781c2864f 0xbda458c46d1161) (w 0x64c12c42f7857e 0x95e0c9825684b3 0xca22adc4710ab5 0x11bc27e43298582))) (q (q (w 0x12de23684b689fb 0x140225dc46d0975 0x11bc27d450188de 0x12e623684b889f7) (w 0x26a24cdc99b1155 0x167c43c49a9812e 0x128e23284a290f3 0xc7a173c2b705cd)) (q (w 0x6240f6431f8572 0x129623284a483db 0x1542253c465094d 0x11a42a7455188d2) (w 0x9460c582508a9f 0x13aa277c46709dd 0xaec1d844eb88ce 0x7ae0c481ea8763)))))) (q (q (q (q (q (w 0x115a172c2b705c9 0x63422a4457831a 0x1d5e13a875688ab 0x252a45cc4331171) (w 0x16844ba4a7381ea 0x283621b8a0c92eb 0x229a50cc42f1431 0x168c21548a78b46)) (q (w 0x29d620d844a8857 0x2472313c2b90c4d 0x6244b8491d8552 0xc6615c831892e3) (w 0x287a518c42f1461 0x10e45384a1f885e 0x2216219888494e3 0x283243bc5a110ed))) (q (q (w 0x16bc0004a7782ee 0x16c62d880008b5f 0x22d4c5a90001 0x16b400045ab8b56) (w 0x16b62ed81968003 0xb220cbc5dd032d 0x186416445db8c2a 0x177635f85968593)) (q (w 0x172a2cbc6bb0b2d 0x193c2e645cb8d56 0x171630885c48b9b 0x173a2e4c6110b91) (w 0x1a8c32945cf8c22 0x1856351861e8c23 0x176a2d4c6a50b51 0x1a6433145db8d4a)))) (q (q (q (w 0x16ae34c85aa8c33 0x19d230bc6990c2d 0x19ec000461f8cf6 0xb2633d82c88003) (w 0x16ba31ac6430c69 0x190c30d45af8c86 0x17d630785f48c37 0x522d8c60f0b61)) (q (w 0x65400a418f831e 0x6160c28014832b 0x520c8c1910029 0x66c00a41938326) (w 0x183e3af80148337 0x52321c76d0029 0x1dcc00a464f8e66 0x198e3bf80148ca7))) (q (q (w 0x5233ac77b0029 0x1e0c00a467b8e26 0x1a8e3bb80148d33 0x68a00ac6c90029) (w 0x340d14007800e 0x4600881a2801b 0x115a0d1c7610345 0xaf422a4457857a)) (q (w 0x115e231845688ab 0x1dba22ac46308a9 0xb1422d46a58fc6 0x117e235845e8d57) (w 0x65235dc1d11161 0x1d740c24195858a 0xad615a860e830b 0x68a307c7e10c85))))) (q (q (q (q (w 0x1cec32741a38fc6 0x193e3f386528c87 0x19d2329c7f30cc5 0x1c6c33d46638fde) (w 0x19ee3fb86988ceb 0x5234cc7eb0d45 0xaac4ab40158da6 0x1afe21b89f88d47)) (q (w 0x2212364c59d1461 0x249431547138b3a 0x67425c85208e67 0x1d7e28f875d92ca) (w 0xa223b0c2a914d9 0x4243c4476d824a 0x94e129876f8552 0x16143ce84db1375))) (q (q (w 0x180c51786a713d2 0x1c54092828911c2 0x1e6c22584010836 0x291c129823f0ae2) (w 0x14fc3cb82dd07b6 0x15cc3c5856b0f46 0x94e2b8878f08b6 0x9dc12b80cd07b5)) (q (w 0x1e8c12985990f42 0x116c29f856b0ae6 0x112a129c5710f1e 0xb74129860387a2) (w 0xb741d9878f0f2e 0x94e4ef878f0f2e 0x1dce00680070325 0x28023bbc925145d)))) (q (q (q (w 0xd1428f477b862e 0xec431a85f28eff 0x33c4e445f384a2 0x226c28a4635800a) (w 0x1f8630082668f07 0xd5c3f1c92f02c1 0x22c602b8328910b 0x1e424abc36706c2)) (q (w 0x19b42cb49e994ca 0x27e63cd879d1412 0x113a500c3b314c9 0xb7c1a88a3186d6) (w 0xff431e862d07ae 0x106c1e58715024a 0x29e618b878b0802 0x4942c288e507f9))) (q (q (w 0xb7c44a4a7b881a 0x29fe2aa8a5094fb 0x5ac540c04d02a5 0x29e42254a83826e) (w 0xb742b8879b0f22 0x28042b9878f0f2e 0x1e3c3cb82dd04a6 0x27a621a89e894f3)) (q (w 0xb741298a790766 0x283a129c78f0f2e 0x31c06e4a0f881a 0x24fa063c16902a6) (w 0x3760068011000e 0x5123f1c7e306a5 0x29a40538a79800a 0x1f8a542c16d02d2)))))))) (q (q (q (q (q (q (q (w 0x94a3f1c07106f2 0x1374354425393be 0x2a1e3cd879d0d53 0x29ea544c77707f9) (w 0x13743c14a8b89ba 0x2a3648485828f07 0x1b603682e306a9 0xd42547c3af0631)) (q (w 0x23341a84a9185be 0x233626e83170afe 0x2a4e3cb827d01b9 0x160c356886f0ac5) (w 0x1e742a18799092a 0x117c53e88cc952b 0x150c3cb878f0f36 0x23363ce879f0f42))) (q (q (w 0x1a9c43e876f10c5 0x15d43b7c78b0b06 0x29941ed8791119a 0x150c200836b152a) (w 0x2336129879f0f42 0x113a53eca8d145d 0x12542b148cd919a 0x23344f48799152b)) (q (w 0x1e742c186ad10de 0x1e842a183cb0802 0x10643d182530f3e 0x23363c7879705ba) (w 0x148427f819d0971 0x22f45234a978a3e 0x1e5c16e83cb1533 0x1dba54dc8cd0f1e)))) (q (q (q (w 0x2a34315476f8a86 0xc5c200836b06a2 0x2a3631683568c57 0x15d43cd862b089d) (w 0xf6c3c882df0ede 0x100454d8a6507ae 0x1e7c3d085430796 0xb7420c87a304a6)) (q (w 0xd92315c78f0f2e 0x147c54b89a9099e 0xf6c39a83910202 0x18ac21b89e914c2) (w 0xb741e58419119a 0x1e2a267c78f0f2e 0x14a41fd462b8ec2 0x24943b0c5830eda))) (q (q (w 0x21f451786a711c2 0x1e2c315876f824a 0x14443148350919b 0x1e6c26e83171462) (w 0x29943c888cd0aea 0x1e7c3cb879d0b6a 0x15a4249871504a6 0x2a62314c3d705be)) (q (w 0xf2c200862914a2 0x133c20d84190f46 0x1e3c3cb82dd07a2 0x298445e85b48c53) (w 0xf44267862913d2 0x1e3c3cb82dd0796 0x38447944cf8896 0x23360af87348c53))))) (q (q (q (q (w 0x63a4f4c0e107bd 0x1a7c2b24a618052 0x1a7e2a0852c8acb 0x19da54bc61b0cc9) (w 0x24fa33bc4eb0c36 0x2240b64a9980ae 0x28fc065893e9537 0x16c49f4a9d87b6)) (q (w 0x5b41ea810706d2 0x234254fc9a902d6 0x3840b648d1862e 0x13a4273888c9543) (w 0x13a644d851089cf 0xf6a446c4dd0a21 0x13cc28e489b8752 0x103409287609547))) (q (q (w 0x48420683fa8ec3 0x2a9e4ef84ce954b 0x18d61dc80d50c69 0xf5a31dc68b0c75) (w 0x2aae16f8aa98752 0x8142774aad87f2 0x372557c4cb098a 0x268c1d840dd8f2e)) (q (w 0x2ac600e82e69347 0x2ace1ba835310b2 0x220a440c3751101 0x185c3398aaf0a4e) (w 0x19ac18b877b0756 0xdac28f4aaf945e 0x188a55bc441156b 0x11c55cc01d0b62)))) (q (q (q (w 0x21641a98ab3075e 0xc5c3bd84c907fa 0x18bc517866b124a 0x2ae255dc3750d7a) (w 0xd4c55983af0082 0xdd41fc83fd10b2 0x2ae607c83da8083 0x1ec1aa801f02c9)) (q (w 0xfdc18c8ab90e6a 0x115429683a9075e 0x10418a861b0caa 0x14442af84951576) (w 0xfa43a8878d0f2a 0x17641f686f107c6 0x249435c868b0bba 0x19f435e862f145e))) (q (q (w 0xb7255dc37510fa 0x1dea211c423084a 0x1096523879b0752 0x56655c81590e69) (w 0xea41fe8353088a 0x1dec492862f0c9a 0x2af618b8a2f0d7a 0x2acc42c84750a21)) (q (w 0x19ac317867d098a 0x2afe51786bd10fa 0x2ada33cc5b30cf1 0xffa560c6bd0c9a) (w 0xebc3094a07940e 0x137c0f48a070756 0x114c17085110996 0x7444a8799092a)))))) (q (q (q (q (q (w 0xdd442c835305be 0x1e343ca87970f3a 0x137e18b87a10ea2 0xd4c1a886211561) (w 0x2b0e1f4843d0bb6 0x230c55b83ed0de1 0xc5c1fe811d025e 0x1af43268a2f124a)) (q (w 0x2b161518714956f 0x137c2c58ab70812 0x1af431785970d02 0x1e3c22f868b0cd6) (w 0x1e8435c8a2f124a 0x15bc3c5856d0f36 0x2aba26fc56b0f3e 0x2abe220837106da))) (q (q (w 0x29f226fc4df0f45 0x13742bf4ab78a86 0x2b262038ab6958f 0x14b226fc7a109be) (w 0x1e6422a82eb1552 0x81c28b84950abe 0x186c339865510ae 0xbe43c687950c2e)) (q (w 0x215e556885888ab 0xf8c1ba8455062a 0x18fc3178abd0f42 0x137c56486b90d16) (w 0xfb437883750d7a 0x165c34088811576 0x15b43cd44558f42 0x2aee3d08ac90f46)))) (q (q (q (w 0x7ac2d883af140d 0xb8c22984cb0086 0x21641a98ac309c2 0x1d4455d8317157e) (w 0x1ae4345863f0c5e 0x188430e8a2f0cd6 0x101430b85e10bb6 0x137c17c878d0f2a)) (q (w 0x100c3d083750d7a 0x7240cb404388aa 0x21e423d85170a8e 0x2acc270849508a6) (w 0x21bc32d8375157e 0xc5c2cb86810d72 0x186c31080431576 0x115420284030bb6))) (q (q (w 0x1af431784df05f2 0x1e843a8878d0f2a 0xf5c06783b88087 0x115617581c987be) (w 0x160a26fc56d0f45 0x242426f85e18a86 0x1e6c3d084df945e 0xbac255848890f3)) (q (w 0xd5c03d85b085d7 0xf5c39a82df025a 0x18bc3a8878d1572 0x1af431f831707fa) (w 0x18743bd83af0752 0x1bc443c8abd06da 0x1e541f483e307da 0x2b0243cc7a10f1a))))) (q (q (q (q (w 0x267a559c7a309e2 0x150c2b0857f0926 0x242435c886f1566 0x1934220836b145e) (w 0x27ec5574ab38d7a 0x193443c8ab30f36 0x1e843c687950d7a 0x6fa021c0430f3a)) (q (w 0x5fc562487981fa 0x1c5415187a2955f 0x10e02184070812 0xec2559c5710f35) (w 0xb2439a81290c66 0x24941b68ab907fa 0x1dec5178abd0752 0x2acc3c68795062e))) (q (q (w 0xfa41f183ed0de2 0x2aee3d080430f3e 0x2af628f830d0a39 0x2ac61a98ab106a1) (w 0x1e7a55fcabb1101 0x13d43d14ac18ae2 0xeec1e082dd0afe 0x13d626d87970f1e)) (q (w 0x11d4378815906ad 0xbac3d18799155e 0xf0427a857f0ac2 0x11441b8836d1346) (w 0xff426284410186 0x19ac484862f0c9a 0x27f41d4886f124a 0x1dec35c8a2f0d7a)))) (q (q (q (w 0x136c560879b062e 0x2b020acc78d0f2a 0x124c29144758086 0xdb44d183c10ac2) (w 0x1104061836b06e2 0x21bc492864d07fa 0x1dec35c8a2f0d7a 0x56423a879b062e)) (q (w 0x10c3d0878d0f2a 0x56655f879d1576 0x10c3cf84070d69 0x3ec516404382b2) (w 0x23320acc753020e 0x13b223ac0e101f2 0x12542888517066e 0x13d616f83de89db))) (q (q (w 0xcbe19b832f0989 0x199a30cc6190ce5 0x150c56346b58b66 0x1244184848a8ea7) (w 0xbd617a83de919b 0x57a176c2ed05b9 0x3d449f48d991b2 0x275c2264a2d81f6)) (q (w 0xb4c18381c8955f 0x115616984549577 0x226a55fcabb089d 0x2a9c3c94ac181c2) (w 0x10c3c98abf0086 0x25841f386f09587 0x4bc09888c30632 0xc6608e87510f2a))))))) (q (q (q (q (q (q (w 0x1b418c89d10f15 0x249431783fb07f2 0x125451786bd10fa 0x1dec3cd406d8802) (w 0xea4036879910e6 0xe7c18386cb07ae 0x10043ce836b061a 0x1e8422588d3089e)) (q (w 0x94c17c82d305a2 0x10e02187931586 0xbd2036c92f06a5 0x60c3654319820e) (w 0x5ac0ac86f10106 0xf9e39a81691186 0x24fa439ca970949 0x9c04188c38202))) (q (q (w 0x31a497c16902d6 0x1a40b540c7879e 0x122401881be9587 0x96c1384ac58916) (w 0x2b1e08281bd04b7 0x230e51f88c307b5 0x5bc1ef806914dd 0x2b2625982dc94df)) (q (w 0x2944565c3d1137d 0x12cc4df4acd8952 0x12bc4df4acf85a6 0x2bc089816295a3) (w 0x129633284a48227 0x6fa439c1cd10e5 0x123401681cf04de 0xc344df4ad387be)))) (q (q (q (w 0x1a2c29649bf85a6 0x124c23e4ad58d72 0x144256cc56915af 0x192c340857f138a) (w 0x372325c6471212 0x133427989c5949e 0x2a7256dc4a90a3a 0x47409b83fb0752)) (q (w 0x18fc38a844507ce 0x21f435e876f0c8a 0x1e7c54ec735080e 0x2b6c3ce83750d66) (w 0x1e2c3c987a30086 0x4744974adb8aea 0x2b3c52383a907f6 0xdd41bb879d0d96))) (q (q (w 0x1e5c3c78735153a 0x1af431f80430692 0x24be3d184070f3e 0xea43ce8acf148d) (w 0x4bc35983fb06ea 0x2b6c35e863f125e 0x1e8c20385750f16 0x10c1a487970f1e)) (q (w 0x1472497c56d0f26 0x133a56dc4f1096a 0x2a9a267c2d305ae 0x1962497c92f157e) (w 0x27e41ba84dd0a4e 0x101c3bd83170f3a 0x184a4fcc79b0f3e 0xb8c170804709c6))))) (q (q (q (q (w 0x114c23c84cb098a 0x28644fc84a90f32 0xebc31f865b0cd6 0x1af435c8a2f0756) (w 0x1d443c687950ef6 0x1e6c18b879f0086 0x1e724fcc493080e 0x15fc26d84dd0a3a)) (q (w 0x21f435385690a82 0x27e4203879b0086 0x27e649787930f46 0x102438a82a501b9) (w 0x220417e8040854b 0x12c43ce8859054a 0x1d443c684730952 0x27e43c983170086))) (q (q (w 0x1e6c35e863f0c5e 0x16c2020c79f125e 0x1e2c50381e9075e 0x1014201856f0c3a) (w 0x132c3a8878d0f2a 0x281c554877a940f 0x11e416f82e305c2 0x19ac020879908a6)) (q (w 0x28bc31f865b0d16 0xc5c3cf86bd0d72 0x27e43c9892f0f36 0x13dc4e240418926) (w 0x144417f887285c3 0x1e741ba88590a2a 0x1e343ca84db05c2 0x2a42170c4730aba)))) (q (q (q (w 0x21ce28d848906d6 0xb7c15281cf0919 0xb84439879d10b2 0x29b2152c403080a) (w 0x15a42a0852f0496 0x1e64229856f0f16 0x19f4317868b054a 0x1e7c43e86bd0d72)) (q (w 0x1e6c18b878f08be 0x10c4fc8793125e 0x21cc3ce42a58082 0xb7419582e110ae) (w 0x18bc31f83ab08aa 0x21f435e877b0cfa 0x1e3c22f879f0f2e 0x1e4c497879b062e))) (q (q (w 0x1042b48557054a 0x1e2a170c9f90086 0x150429782850ade 0x19ac1fe84cb0ad2) (w 0x1ae4517863f0d16 0xb843cc84530d7a 0x10c4fc8041054a 0x24bc3cd83170f3e)) (q (w 0x1e5c5688aa68083 0xa9602084cf0086 0x2762170c2df0391 0x196c17084790926) (w 0xa943cc84530d72 0x10c497879b0f3e 0x112a152c041099e 0x1e3c2578857883a)))))) (q (q (q (q (q (w 0x10c15280410f2e 0xb7c51c8448895f 0x18bc22a8ad3083a 0x1e3c22f87970d7a) (w 0xa94497879b062e 0x13ba257c041095e 0x141c1028a5d0c32 0x13142658303066a)) (q (w 0x196c335835108f2 0x1af435c8a2f0c5e 0x12bc3cc845305c2 0x10426782a50af2) (w 0x1e54497879b062e 0x1063cf80430aba 0x148a152c3ab151d 0x4740b442e186d6))) (q (q (w 0x12be074815e8607 0x267a283c3751119 0x1a9c220857f06d6 0x150443e84070c8a) (w 0x22043ce84a914a2 0x18663c984070086 0x1e7433e85071565 0x10c24984a910fa)) (q (w 0xd4242cc7930082 0x30c4d1837105fa 0x1dec2718a19077a 0x15fc2b8879b062e) (w 0x18bc31f85690a82 0x1e5443e86bd0d4e 0x10c02085250f1a 0x216430c8793080e)))) (q (q (q (w 0x21661d48a468c33 0x1e6c439c5710081 0x1e4c3ce8507111b 0x124c3d1887d0cfa) (w 0x12cc2b88424925f 0x1041a4878f125e 0x18643c984070086 0x137455944258f46)) (q (w 0x10942b485410afe 0x1e4c20380430082 0x18663d1887d0d4e 0xd441de82fd1345) (w 0x286406182e10882 0x1e6c18b877b09c6 0x136c30c879d10e6 0x10942b485410afe))) (q (q (w 0x1914353862f0c7e 0x1e343ca887d0d7a 0x101c02180410a4a 0x1042b587930f46) (w 0x10944f28252884b 0xc1c22746198082 0x15fc26e888c90e7 0x15a42a0887d0d4e)) (q (w 0x10e3d180430c32 0x1e7230cc15b07f5 0x104129804311a6 0x10042254043884a) (w 0x15ac212804304a7 0x2440b540418082 0x109617784888087 0x289c048815902d9))))) (q (q (q (q (w 0x60c39a83e70d96 0x24be52a888d82f2 0x271602087910d92 0x1cd24a5c1011295) (w 0x230e09783a91186 0x11e24ecca1907f2 0x279616f879908a6 0xf5a4fcc36111e2)) (q (w 0x27961d48a6513ca 0x281e4fc83131406 0x289e080813502d1 0x1a445487351352) (w 0x26a6020879106ca 0xc9450188c31431 0x1acc54e48c38626 0x1c5446189a9087e))) (q (q (w 0x1e442ba878b0ede 0x1af431f890b0082 0x1e44503879b087f 0x196c4e284930082) (w 0xf7a359c79f0d72 0x1e8a3b7c2f1112e 0x10fc4e246b38d66 0x146c3ce84dd0f36)) (q (w 0x21f4353857f09b6 0x1acc2b485410f3e 0x155c2da443f8f46 0xc4c4f283f88aff) (w 0x8042d946b393f2 0x125c13c861d01ba 0x914125879d0f12 0x15bc2c3878b0a36)))) (q (q (q (w 0x124c3a8878d0f2a 0xb740e583ab0656 0xba423f852d0a5e 0x1e640e4845305be) (w 0x15a421285410aae 0x1e6c22f86b30926 0x1e443cb878f0ada 0x1af431f843f0082)) (q (w 0x1e7c35c868b0cb6 0x9e6169857e8397 0x1e4221fc08706d1 0x21f43228445125e) (w 0x1e4c02081cb06d6 0x175c312831e8397 0x14cc12e8550863f 0x9342d844978a5a))) (q (q (w 0x188c2998789007a 0xb941d480fd02b2 0xbf401083d707be 0x1e3423c847b05be) (w 0x2a641b3403d8ea2 0x154617788f10ede 0x15fe2a482430a5d 0xbbc2a880cf07bd)) (q (w 0x137c3cf455194ca 0x72226fc1cb0f42 0xd922c3c2d305d2 0x28b4378462380aa) (w 0x24fa312c3ed07be 0x15443c847518ede 0x21d422048978082 0xdac24987a10f26))))))))) (q (q (q (q (q (q (q (q (w 0x117c21288970396 0x1e3c020879109be 0x1bc4001887890eb 0x21d41f6862507be) (w 0xbbc212849103a2 0x117c0e587a10f26 0x1043c8878f09be 0x8431082e48c4b)) (q (w 0xdec2a2847b0bb6 0x1974524849506fe 0x1043c687950f3a 0x151635c865b0f32) (w 0xfe40ac83a907c1 0xd841b3831300ae 0x1976249852082b3 0x1e640ac82df08f2))) (q (q (w 0x27f4220854502b3 0x191422980410f22 0x196c35e863f10fa 0x15163d087990d72) (w 0x1e443ce84950d65 0x196c35e863f0082 0x21d63cf87990d72 0xea41fb847507b5)) (q (w 0x157c26d852d098a 0x21d40ac86b30a3e 0x1e442a283ed0de2 0x18fc48584530082) (w 0x1ae4345865b0d7a 0x1e843cc8a2f0cd6 0x2ae452541598f3e 0x14b41ca83a90d96)))) (q (q (q (w 0xf424a855f0f3a 0x110422283ed0de2 0x1043c8815906d6 0x196c43e864508a6) (w 0x1e843cc86b90d16 0x188201ec79b0f3e 0x189401e41598bb6 0xf60e5879309be)) (q (w 0x11ea0e5c2a101b9 0xd920d5c49d0356 0xb7c23c44758626 0x1e8c2b88a86893b) (w 0x137e01e856b007a 0xd922a2c12f1511 0x40c1ed4625864a 0xc8443646b3876e))) (q (q (w 0x25c45487348643 0x21b6191836500d2 0x109243ac3871309 0x12a45288a650a6e) (w 0x9b6136853e90f3 0xecc2aa889787b6 0xe1c43687509187 0xe3425985208ea3)) (q (w 0xe344da498585ba 0x26d61db83da9353 0x1e443c9892f13f9 0x130c14649c58082) (w 0xc044d18585018a 0xfec1fe8445077a 0x238449289090c8a 0x4bc45485d30ba2))))) (q (q (q (q (w 0x25c365873502f6 0xcac1b28069010e 0x24fc3c589850646 0x1e5c35985731186) (w 0x116c292878d0f2a 0x15c43cd88790f1e 0x1e443b787a30f42 0x12fc42f432b8082)) (q (w 0x21b43a889d9076e 0x146c24985730f16 0x21f4353858509b6 0x196c35e863f1216) (w 0x1e6c43c87990d72 0x1043c887a10ae2 0x1043c887a1125e 0x15cc0668256897f))) (q (q (w 0x155428dc3db0a7e 0xcac25f89850766 0x15c422d87a30f2e 0x1e443d088790f1e) (w 0x230c28d432b8082 0xe1c4c283b30aaa 0x21e42b8845b0656 0x1043c887970f1e)) (q (w 0xf43c989c50f42 0xf42b584df0f42 0x116e35385848657 0xbbc47888b106cd) (w 0x146e02d816a897f 0xecc43a46cb86d2 0x1e5c3c78a650aa2 0x147c26d85848aa3)))) (q (q (q (w 0x1e56222836b0ea3 0xf9c55c80d3153d 0x161426d88f50e6a 0x255a1f3c88d0de2) (w 0xf9c3ca479985d2 0x157443e86450d4e 0xf9e02087910aa2 0x1e8a2a8c33f0eb9)) (q (w 0x154428f43e787ce 0x1d7618983688aa3 0x1e4a3cac4ad0a39 0xcac26f803d07ce) (w 0x26f201ec03d0ad6 0x7a4265432b867a 0xf420387a283d3 0x33c53243e78f26))) (q (q (w 0x285a26fc2ef07be 0xf9a3cdc0d30196 0xf420487150546 0x3d408d403d8f26) (w 0x217e0a1844c87cf 0x113a436c0ff02d1 0x1043c884cf0286 0xf601e878f0f2e)) (q (w 0x1132020c8df0515 0x162c28f4879883a 0x147425a81ca911b 0xf4416e48b18b16) (w 0x168445887a09187 0x16743d185a30f3a 0xf422788b18f26 0x24be1e58a4691eb)))))) (q (q (q (q (q (w 0x275c25489858896 0x16643d087970f1e 0x1e7445888f5073a 0x26f601e87a30b36) (w 0x16643d086030ad1 0x23d44eb89bd007a 0x1e3c3d1859b0f3a 0x180e01e88b10f2e)) (q (w 0x26f63cb878f10ad 0x1e842b485890895 0x26f4186803d0b3e 0xf4458879d11ea) (w 0x18bc33749bd8c06 0x275c20c844a8cdf 0x1e3c30189bd11ea 0x180e01e88b10f2e))) (q (q (w 0x1072458c5bb0515 0x27bc0e548f59576 0xe1c1c682dd0aae 0x1e843ce87a3111a) (w 0x1e3c2d085a30b3a 0x72e301803d0f2e 0x1e8c2cd88bd0f39 0x72c3c9803d0c06)) (q (w 0x180c0e5879311de 0x12ea01ec7970f1e 0x150c2b241cb83aa 0x2440b645578b26) (w 0x15342a584e68acb 0x1e7609283fa8c07 0x223601680cf031d 0x26f602981351201)))) (q (q (q (w 0x1b224e2c0f90de5 0xfb44e249d987da 0xe2419449c58f76 0xbc41ef438986d2) (w 0x127c25084e693cb 0x139e083816c893f 0x16c24f7c09906c9 0x16ba093c1270256)) (q (w 0xb72095c129025a 0x24024fcc41f0836 0x281e3d88011001a 0x281a516c5430a59) (w 0x22c1174a07800e 0x28e604c83688117 0x5aa524c56d0f79 0x136c55a4a4b8272))) (q (q (w 0x29b619d832894ab 0x281a490c92106a5 0x2a1e14f8a078f62 0x2e40eb83111429) (w 0x2a3e0e881c283af 0x5b4548c02b07bd 0x2a760dc822a9533 0x19a54fc297140d)) (q (w 0x1a8a033c153041e 0x9ec5034aa7824a 0x2ace21b81609553 0x6043874ab58242) (w 0x1a8c4c489aa957f 0x2b4e32d847a95a3 0x16d2565cacb0ad1 0x22341ef4add8ab2))))) (q (q (q (q (w 0x9f40034adf87ae 0xd844d488b695c3 0x26bc0f285e4916f 0x22ac050896a8bcb) (w 0x267409f898e95c7 0x1f14455816d02d6 0x2b9e066819295cb 0x7fa574c1071155)) (q (w 0x8bc11681c3033a 0xd9a575c22d00b2 0x5b44554a6d94da 0x13942c04aed95c6) (w 0x2bc609b816a95df 0x5ac579c0590459 0x2bb4574810111d2 0x8c2571c8ab15c6))) (q (q (w 0x17da574c191031e 0x27922fbc2bf0582 0x10bc5714aed820e 0x1b2e04b86ca95c7) (w 0x122424881d1037d 0x27406889c8837f 0x4240b681691336 0x2bde27982a695eb)) (q (w 0x8662ca82190515 0x13642b68af70b79 0x25fe4bf828a95ef 0x15c450e845d15ed) (w 0x261a57bc05b00b2 0x20540f2821f0432 0x17e447c88e115ee 0x47409f82690bfa)))) (q (q (q (w 0x23a40b58ae5026e 0x1654083810111f6 0x11cc455896b0692 0x2b8c2178793035e) (w 0x124c29088168433 0x223c111847d10aa 0x2b8c3c9859511f2 0x2b960f28814930f)) (q (w 0xd744c385fd04d1 0x24406983e105be 0x5b40b480691336 0x22ac4b585950432) (w 0x2b8c2178793035e 0x2bde2b888148433 0x92c0f28af99032 0x1e4c2ca82890516))) (q (q (w 0xd744c3860915c6 0x267406983e105be 0x1a44cd8091023a 0x864070816d02d2) (w 0x10bc3c9896b035e 0x5a210cc8ab15c6 0x23a24c3c1010f36 0x1b2c4c3899b09ce)) (q (w 0x10bc4b588ab05de 0x25ac5718af4930f 0x1eb2455c8ab130e 0x261c4d088ab0432) (w 0x219c40b4219885e 0x1e1e2ca87869157 0xa224b5cae50f89 0x4040b448999132))))))) (q (q (q (q (q (q (w 0x266e08086ee930f 0x28124cec2ef0921 0xbbc0df49a1834a 0x193a572c64f15c7) (w 0x1a8412d4af5835e 0x6c40d4896e95f7 0x2bf6229852c92df 0xb9257fc23b0d9d)) (q (w 0x14c20acc2b702b2 0x17bc10f45318d12 0x2c0e12582649603 0x11ac23684251041) (w 0x2c1e17783de960b 0xf7a584c2ef091d 0x17040304b0b8612 0xa412d45c18b56))) (q (q (w 0xac2484afb95f6 0x147c3e74b0d8052 0xb4445a8798961f 0x2c461b584748f33) (w 0x204a4b3c9670b01 0xc241b34b13835e 0x122a1c6c38d0a42 0x106c0a14b158952)) (q (w 0x3640a44b17889e 0x114c29740d98246 0x1cc03f86c48247 0x1cf403786d49633) (w 0xde428b4b199632 0x17ae2f582249637 0x2c7615982af0e6d 0x241258fc07f129d)))) (q (q (q (w 0x2c4c3d64905835e 0xdd449084469627 0x47c39449218b46 0xd4a590c7cf0e92) (w 0x168c5124b2386ea 0x26664cc85dc944b 0x7ae0f585af0bc5 0x20b400680070ca5)) (q (w 0x8ac10581fe964b 0xac41568756964f 0x245648a87429653 0x8aa595c0110f92) (w 0x68c00680070322 0x2cb60068007031e 0x1f24006800711d5 0x2cb60d18b2c965f))) (q (q (w 0xb6416d89d10895 0x2cbc15780dd165a 0x281c15482b11656 0x23aa16cc27b04ea) (w 0x25446589d18552 0x8540b4816b01ee 0x2cc604d816c9657 0x27444804b3381ee)) (q (w 0x236e46d873693a3 0x1e2252fc2af14bd 0x9d452f87570556 0xde428f87b6966b) (w 0x1ccc1a94b3786d6 0x2cee2ca83fd1673 0x15c426c89f707c1 0xc4c18b87b5167b))))) (q (q (q (q (w 0x1a41088b371676 0x1034092820b045a 0x2a2e18b8a8a966f 0x5a40698b370455) (w 0x232c46386cd01e6 0xa7c3ab87170f7a 0x8b404782150542 0x2cd413a820b1666)) (q (w 0xde458748c7852e 0x2cf43e64b0f86d6 0x2c3c59d8313062e 0x103408e80d30456) (w 0x1c643e186cf02d2 0x274415480f30eb6 0x28404a808f118e 0x236c599822d00d2))) (q (q (w 0x82c1088b351652 0x2c3e13a8297053e 0x3411680950e85 0x2ccc3a14b2983ee) (w 0x2c3c16c4b37800e 0x2ca43528b2c85b3 0x2c3e50382b1166e 0xac458789150021)) (q (w 0x14c5304915940e 0x2452530c22d0456 0x245613d8275052e 0x2a7c14b82af01b9) (w 0x245613d8275122a 0xab43d24b0f966a 0x244c46d4b298562 0x2aa2595cb2b1652)))) (q (q (q (w 0x245459488db118e 0x17843e848c784ea 0x1f3432385711212 0x2cec0c08317088a) (w 0x23c3e186cf06ee 0x164c11680690142 0x105c59488db0b2a 0x82c38c8b2b023a)) (q (w 0x2cae59488db053e 0x2cac59ac011165d 0x1f243e2875b0fa6 0x245458788c70552) (w 0x9ec13f827505b2 0x1d6e58e8a3685b3 0x2cb2463cb2911b5 0xf2c1dc48db8022))) (q (q (w 0x1c0068642922b 0x28de3a180110e86 0x12542c989670ac5 0xd0c4b2496789ba) (w 0x21b2587c51d0a42 0x122a068c27101a2 0x73c1154b1d88b2 0x2cb616f84909657)) (q (w 0x8a259bc4f714c5 0xe0c4034b3b839e 0x10243974b3d86ee 0x4f44744b3f880e) (w 0x425a0c7c5027e 0x245a5a1c13d0f92 0x4240b64b458136 0x1c540bf86f0968f)))))) (q (q (q (q (q (w 0x2d2e06983da9693 0x29ea5a6c109122e 0xfb43744a7b862e 0x299c5a64b4f8e5a) (w 0x2c2c25c4a678212 0x2d364eb85209617 0x16542c983771245 0x1b3c3e987c507da)) (q (w 0x21da491c6f50f86 0x299c0b44b518706 0x14f41ed4a678212 0x14138825b16a7) (w 0x5b25aac10914ce 0x299c0848b550052 0x2cc453489d094cf 0x2544e84b3194ce))) (q (q (w 0xaa45034b558136 0x41c5984b2f965e 0x2cbc11481f113a2 0x8a6533827d16aa) (w 0x2cc63e284090e31 0x4450382a90f91 0x2d66105822a96af 0x299c13e822916ae)) (q (w 0x2d6e08089c28453 0x2d525aec02d02d9 0x241c4e84b5f96b6 0x5b4080802d165e) (w 0x299c13e822916be 0x18ac15587a48453 0x8a6533822914be 0x4040838af313a1)))) (q (q (q (w 0xaac3c4816d02d6 0x14725afc2a914ce 0x15b40ff44f189e2 0x26f414082a71656) (w 0x232c04a810102d2 0xb644ac8b5f0136 0x299c15587890452 0x73c0e142a98552)) (q (w 0x8b4115809b0f13 0x124c27887d49197 0x21bc4ba85670a86 0x7fc1bb84470c92) (w 0x164c05080950f86 0x13c61f68a5f0b2a 0x253400184d103fd 0x1f42324c1cf0386))) (q (q (w 0x25427881ff0ae2 0x2d443e78649045e 0x1f244ac85950f96 0x297c3e982d90dea) (w 0x135424844f18f4a 0x89c49181ff05be 0x89e03480a1012a 0x8bc324c1cf0501)) (q (w 0x297c4ac84f1044e 0x10ec0558a670f4a 0x89e16c82a90452 0x297c11386490455) (w 0xaa41148a670f4a 0x256c225422785b2 0x192618b835089e3 0x8bc1538a2716a9))))) (q (q (q (q (w 0x8a44ac8281039e 0xaa43d28a5f05b2 0x15ac47a422994ce 0x1f14225844f0452) (w 0xaa43e487c1044e 0x1c64210844a844f 0x89c0c187c502fa 0x8a415482d90dea)) (q (w 0x2cec02c81fe844f 0x2bcc475422982d6 0x5b40b58101020e 0x297c11386cf011e) (w 0x89e53382a90f4a 0x89c0b5828f0459 0x23d609e89868553 0xfe416f8a8d0c79))) (q (q (w 0x256e08489169247 0x261e0848b4502d9 0x68a4dec291044d 0x8ac54e818f052e) (w 0x261c04d89bd1196 0x89c47a82a9012a 0x261e1da82dc8553 0x1e4c1f6829d0aad)) (q (w 0x1e8437887a30f3e 0x22448b429d85b2 0x245a4dec1090106 0x2a4a52fc13f1522) (w 0x9f413b8a07055e 0xf7c015816e951b 0x2a4e0838a989523 0x89c15482971519)))) (q (q (q (w 0x24fc1578900951b 0x1e4c15787ac927f 0x2cee4d2880895e7 0x2d1637385430dc5) (w 0x89a49fc95b127d 0x10342ab4b518ade 0x1e8c3d0879f0aaf 0x277c21647158e2a)) (q (w 0x2d5626787a38896 0x1eec3de85570f71 0x155e38a82af0e2e 0x259c57984f10f6d) (w 0x1ed43d989c50a86 0x67c3dd87bd0f72 0xabc5aa829c89e3 0x73c245855709e2))) (q (q (w 0x164c14c828103aa 0xb64546895916a2 0x3c2b9857508be 0x24fc09f81690212) (w 0xaa411388f51526 0x13c622987b2853b 0x139a2abc29d0eb5 0x4fc0b547158136)) (q (w 0x259e1488b2a927f 0x236a154c2a90aad 0x1a9414782971656 0xb4c216428f827e) (w 0x2cfc4a84a8d85a2 0x2bce546844a92a3 0x2a7a5a8c4dd0e8d 0x2d56158855712ce)))))))) (q (q (q (q (q (q (q (w 0x28da045c1b70115 0x2d540dbc29712ce 0x122a154c5570552 0x2d7e2ba857308be) (w 0xe661cc839f05b9 0x2d86013802d045d 0x2d8e26c857108b9 0x190a1d2c2d70749)) (q (w 0x11125b2c087011a 0x1540ff4b6786ea 0x73c0ce8b2b045e 0x2dae254851c96d3) (w 0x8b25b6c48107ad 0x1a2c2994b6f80d2 0x2dce18b83fc96e3 0x1e8a5bac3a105b9))) (q (q (w 0xbda5bbc44b07a2 0x2de61dc81c9000a 0x13a62cd84dd09d1 0x122a5bdc1e5098d) (w 0x168442944b18962 0x165a499c933103a 0x2a22448c4531122 0x231a544c2ab024a)) (q (w 0x12ea113c283044e 0x8444a64b7d861a 0x299a5c0c1a116ff 0x2d625c1c2270506) (w 0xf2c51b83db04de 0x2e0c39d874305ba 0x112c4ef8227055a 0xa7c1508a8c9707)))) (q (q (q (w 0x112c5c18a67146e 0x2e0e11382ad0506 0x1baa5c2ca670e99 0x299c39f8b8787da) (w 0xa0c5c18277170a 0x89c1398227055a 0x34607f80d094cf 0x277c225830d1185)) (q (w 0xb5c1d348c3889e 0xc5c4234b8385a6 0x2e260818642970b 0x2e2e1eb8309148d) (w 0x22d25c6c0550455 0x277c22782dd0212 0x133e3cb878f099e 0x1e4c1f6862b0f41))) (q (q (w 0x299c43186f1099e 0xaac2c98283044e 0xa7c51b42ab85b2 0x18ae5c6822e899f) (w 0x1e3e1c883a31631 0x1d2a533c27d146d 0x12d45874b8d8ae2 0x12be0b884ae971f)) (q (w 0x2b8400680110d31 0x2522570c27d104a 0xdd43d54b91812a 0x1fc3d54b938f6e) (w 0x187403a85b0972b 0x117e162845e972f 0x2ca2446c2c31119 0x34c48a4b2996aa))))) (q (q (q (q (w 0x13fe23784fe922b 0xcaa554c2751551 0x2445b2432b8586 0x296621b8a5896ab) (w 0x1dca4d7c59b135d 0x16642f047738022 0x26ae2cd89aa8bc3 0x8b259bc1a1166d)) (q (w 0x2d5c5974b6583e6 0x2a9621b8aa4965f 0x22a2507c435141d 0xb5456748a9886e) (w 0x2d5e2d18b66959f 0x9e24d1c2bb1345 0x14563427985b6 0x141e2d18506958f))) (q (q (w 0x2b4218fc2b9063d 0x6240f54ad18b36 0x230e23688c283d7 0x27ea5b3c19d171d) (w 0x166c32c49fb8b32 0x22062d188808cb3 0x127a3f1c4390fc5 0x119c301449f88ca)) (q (w 0x25be0c3896e8c07 0x1dca325c59b0c95 0x168c51147738346 0x22a615688a89447) (w 0x2d5a591c4311645 0x167c3a94b578862 0x248621889208ea7 0x2202531c1a114c5)))) (q (q (q (w 0x10d43bd48818862 0x17962cd85e48ef7 0x13f2276c59f09d9 0x170c04044fd841a) (w 0x5d43974b8f8b56 0x1f2459a4b99903a 0x2e6e229847a966b 0x2a3a5cec00314f1)) (q (w 0x1b9a5cfc031090a 0x1c725d0c80d06ee 0x7fa5d1c6c306ee 0x2e96115862b041a) (w 0x25925d3c27311b5 0x6941174ba985a2 0x135e26b822c9757 0x14725d6c27301b9))) (q (q (w 0x2d625d7c46d08de 0xbdc1ef4bb18376 0x1d0c5bf8ba69767 0x89c14e886304e6) (w 0x2e9c5d88283055a 0xa7443182ad0e86 0x298a5bfc2270506 0x2ec6108820b11ee)) (q (w 0x6d60dd81b51299 0x2dfa5d4cba90971 0x89a5bfc22704ee 0x24244d54bb584ee) (w 0x21b25dcc647176f 0x233425d486d826a 0x14ec22f48cd8916 0x23342358ba703e6)))))) (q (q (q (q (q (w 0x2ed45bf827104e6 0x6425ddc22b044e 0x18ac5dd80270206 0x89c49c822f0456) (w 0x28dc04d86a49273 0x82c5ddc273174e 0x28da5dec227055a 0x95413880ff0416)) (q (w 0x8bc1568273177a 0x3fe113862b0456 0xab411380271711 0x96c06a83e084ab) (w 0x222c16f825504e2 0x1d243a687451282 0xaac15682830b26 0xa745da8b7f044e))) (q (q (w 0x8bc315893903e6 0x2eea07fc0ff0456 0x9cc07f8a3701a2 0x18ac1178227055a) (w 0x95609283fc81ff 0x11f2445c40114ad 0x69434d865709ea 0x1d2424a856704de)) (q (w 0x3fc0dd874516fe 0x1d341558593044e 0x214a07fc2ad176a 0x2bc2113c83f092a) (w 0xa7407f42ab812a 0xf2c1d3844881ff 0x26aa156c2d305ae 0xa744314939881a)))) (q (q (q (w 0x3fe07f82831283 0x295e36b83790ff9 0x190a5bfc08f02d9 0x213a5c4c09f0132) (w 0x2ba25dac83b092a 0x4433d4bbb8022 0x2ef64188007001a 0x5b25dfc5710d55)) (q (w 0x180c2c24bc1812a 0xc5c2654bc38b06 0x2f1e04a88ae978b 0x2ebc1548297174d) (w 0x1b25e4c0ff0e72 0x5760ae806d862e 0x2ca45d382771761 0xd9a594cbc9175e))) (q (q (w 0x236a5d8c22f0d76 0xacc51b4bc9852e 0x218c14b8273175a 0x2eb2594cb290eb6) (w 0x1d6e431875b052e 0xfc629683f10ea5 0x20c441685431069 0x239c2a18b24975b)) (q (w 0x1c00680110cf6 0x9dc14b8bcb975a 0x2e9a5e6c57304e6 0x28225e7c2771062) (w 0x19a4343890907e2 0x114c2b1869b0d3a 0x20d44108825092a 0x2e9c2c98829105a))))) (q (q (q (q (w 0x2f342b98b290aea 0xfc63ad8297179e 0x1c00680110329 0x6ec466466988d6) (w 0x1d6c59483f1179b 0x9cc14b866904ee 0x1d6e008818e87e3 0x21221e6c3cd0ab1)) (q (w 0x1cb22acc84d0a86 0x10343954bcf881a 0x2f4e2a187ba97a3 0x231a5eac3d115b9) (w 0x2ee45ab4bd78552 0x2f6607385b09773 0x190a5edc5750e71 0xa5c51b4bdd80a6))) (q (q (w 0xaa413980ff0e72 0x2f725efc0ff0e72 0x8ec3624bdd804e 0x2ea65d48b0e97c3) (w 0x1d1a55bc599156d 0x2f963a58be38ae2 0x1bd25f3c24b04cd 0x8825f4c0ff0552)) (q (w 0x15c4384497f92fe 0x8625f6c70517d7 0x41c4cd4bef889e 0x2ec60508bb09337) (w 0x1c0400680110ddd 0x1a625f8c701000e 0x2094008800d000e 0x44003819097e7)))) (q (q (q (w 0x34003814c97eb 0x1e2a5fbc8010022 0x22a23c5c03d01fe 0x12a456245b98b72) (w 0x3fc0f2868297f3 0x2fee18b87fc8d07 0x2ff607f82af0f49 0x6bc5bd899704c9)) (q (w 0x2ffe18b86be932f 0x92c1578453132d 0xcc41e08a96932f 0x14bc17f81cd094e) (w 0x11ec23f84cb0a66 0x114c0f28997043e 0x17f4336888f11f2 0x92c13285f90d12))) (q (q (w 0x2b8210fc2af035e 0x2cd44cbc21f0ada 0x2a5e2b58b250ade 0x140c30782b50c9e) (w 0x9f413b8a070aba 0x15ac4cb8b249803 0x9dc503855d0a06 0x15bc3e4499784fa)) (q (w 0x11843ef8821132e 0x265e13e8c01000e 0x11843ef8a971041 0x15742818997001a) (w 0x265e13e8277140e 0x20b42b6821f17e5 0x20842b78b350ad6 0x265c00884610fbe))))))) (q (q (q (q (q (q (w 0x9f4503855d0a06 0x9dc10a8bf904ee 0x236a4cbc27d0cd2 0x265c06e8a97975e) (w 0x764115499784fa 0xf2c51f4c01834a 0x265a601c00905ba 0x1cc40449978542)) (q (w 0x1e940f287b4980b 0x30262d08a5a980f 0x302e2d083ed13f9 0x303610c87c50dea) (w 0x86440c8c0b0e11 0x19d420488e89817 0x4400388e8981f 0x5fc3604c11801a))) (q (q (w 0x3fc5814c138302 0x494097870e9607 0x10d421b873c982b 0x30660908718982f) (w 0x1b5a60dc58b0a39 0x5260ec17702f2 0x16842204c1f801a 0x20446084c2187da)) (q (w 0x44003864e9823 0x30964108c23801a 0xd4a592c0111649 0x177246ac22111aa) (w 0x6bc41e4b019602 0x30c2994c278f76 0x30ae1ca85209853 0x165a442c4391109)))) (q (q (q (w 0x12ba616c0ff0b36 0x3fc51d4c2f823e 0x5ac01381689477 0x30ce1598bde9863) (w 0x9442a785f50d2d 0x2c401c45f584ba 0x11b42b440b1861e 0x6bc41b447188e2)) (q (w 0x88c45687b50d2f 0x112c2c48b76986b 0x2dde26e8b7a8b13 0x1e0e2cd83790f05) (w 0x2da020c04107f9 0x1bc0b04c378426 0x224c2b14c39825e 0x30ee207861a9127))) (q (q (w 0x103e209840f0c39 0x30ea514c3e91451 0x195422b4c3b8826 0x30f609c80428cab) (w 0x244a61fc31314b1 0x2344aa4c41826a 0x25560348474811b 0x8b2621c08f02d5)) (q (w 0x2144a44c4583f6 0x312633684c6988f 0x8b2625c4070889 0x4dc4ed4c4d8132) (w 0x31461de83b0989f 0x2c3a0dcc1b90961 0x30b2258cb6b041a 0x147a629c4dd1892))))) (q (q (q (q (w 0x22c42ee4c558746 0x2576249895c9163 0xe6262bc393089d 0x3166227844b0836) (w 0x316e07081a504d5 0x130e2c284c307f9 0x31761de83011345 0x275a62fc1d90459)) (q (w 0x19145ab4c6194fe 0xa2c471816498c7 0xe0c6254c6581fe 0xe642274c4b8b36) (w 0x31a607785a498cf 0x3fc097840711b1 0x1482635c59d0866 0x2a3a188c311061e))) (q (q (w 0x3fc43e4c6d8052 0x31c60d2822a98df 0x2d32639c4090f39 0x3fc4c944b38966) (w 0x2d362cf8a949327 0x31d607f840914b5 0x129a341c3170d05 0x11fe23d847f05fe)) (q (w 0x31a20ebc1d70a45 0x69c4b64c6981da 0x31de0ed81e3035a 0x160a63cc3e90881) (w 0x7944cc4c7b880e 0x8e4301499981fe 0x226607f88988c07 0x31f603c80750b5d)))) (q (q (q (w 0x147c29084f91591 0x2b261cd8b7489f3 0x8aa5bac1e5050d 0x13ba63fc62b03fe) (w 0xe8429046798cf2 0x199c23f43a18956 0x320603f88a888ff 0x13224cac3171329)) (q (w 0xe7c20e495592aa 0x32162278c838896 0x17024bfc1e512fd 0x39c19c803f0412) (w 0x52c145858501c6 0x173c2dd89091422 0x3fc32886470bb2 0x101c429403f823e))) (q (q (w 0x1706024831e8413 0x173e0b188a50449 0x69410d822f0079 0x8445b5421b80d2) (w 0x1b541ba86e08c8f 0x4844fa48a5967a 0x2cf62cd881693eb 0x148253ec40714f9)) (q (w 0x32261ca8c87896a 0x58a5cacb950e6d 0x345fa4c8b80fe 0x1e45cb4bf58346) (w 0x2ad41d783bd065a 0xc042ec83fb07fa 0x296c2ee89fd124a 0x2e5e0908409145e)))))) (q (q (q (q (q (w 0x2c924fac40913e9 0xc5c4424b25905a 0x101c373488580fe 0x323e203874e991b) (w 0x1872648c1210e51 0x2ad2208c4150822 0x4bc47944158bb2 0x32560f288b09927)) (q (w 0x11a623484650ac1 0x2ad264bc3170dbd 0xafc2444c999216 0xcb41fe4c9b858a) (w 0x10145178a5b124a 0x1c0088c1e993b 0x327e09787a4983f 0x1702650c9811089))) (q (q (w 0xafc0df45c1865a 0x171c07841bf8012 0x127e24f851681e3 0x31e22e3c24b1475) (w 0xa941fd4c7986e2 0xf4c08d42a587fa 0x201426e88069947 0x1c0088674994b)) (q (w 0x443314ca7801a 0x2c3a654c00d000e 0x211a655c51d0422 0x4cc2d74cad880e) (w 0x6945964caf8262 0x258e0f28962965b 0x147232cc4dd0cb1 0xc741ff4cb18422)))) (q (q (q (w 0x5d438c4cb3825a 0x32de0d78b9a996b 0x190265cc11f02c1 0x265c4224415882a) (w 0x1f8a65dc8471082 0x1b7a3f1c3170242 0x32f63e687471872 0x32fe39e8c390da9)) (q (w 0x1f2c3e78a950fa5 0x5d40bd86c29983 0x33161508bbc9987 0x1cb25f0cbe10e91) (w 0x331e3e98845154e 0x33262d1859d1099 0x21025cccb990e9d 0x283a665c7cf03ca))) (q (q (w 0x2afc3624415882a 0x1fc39c4abf9986 0x2bfc3e74cc38f86 0x201c11d86d495ff) (w 0x228e45188a8999b 0x1c62667c1751421 0x334e4548cd1956a 0x1c7a66ac6310761)) (q (w 0x47c3614cd782e6 0x3366590823b0d9e 0x336e24981a5091d 0x160c05e83c30be9) (w 0x5243b68aa50ec2 0x172c47089251212 0x1bc0b98ab50ba6 0x1bd464086ea8787))))) (q (q (q (q (w 0x27d439645f58df6 0x5e40ba86e899bb 0x1bac0bf870e99bf 0x20a46544ce199be) (w 0x1bec1f6880a9953 0x33966198cd299c7 0x1b3a673c3751111 0x32043e74ce99902)) (q (w 0x33b61f687d299d7 0x33be67185f51902 0xddc37283ed0d81 0x33c6221844519c6) (w 0x44e2ec85c50225 0x1b0a60fc6db183d 0x304e60986e90306 0x33ce5f8817f194d))) (q (q (w 0x33d638683ed10a5 0x334639c8cc319a1 0x1bd267bc95113f9 0x101c5d04ced99da) (w 0xfa67cc4470886 0x320438e880d0ec6 0x33d201fc6510bb2 0x33e667c8cf1080e)) (q (w 0x2ad24ecc9d90e99 0x33ee397880d00fe 0x1114671837510d5 0x221c67ec43b0886) (w 0x5ec0c186ea910f 0x1b140bc86c099ff 0x32944064cff99fe 0x1bec0bf871c9a03)))) (q (q (q (w 0x60c203870c9a07 0x27ec5924d05991a 0x1c1c0bf87289a0f 0x2fc40bf87229a13) (w 0x32942c24cf399e6 0x21ec5064d0b901a 0x334243dc7c3080e 0x343632885d9141a)) (q (w 0x17b459a84070d7d 0x25446868cfc9a1f 0x33aa686cc330876 0x3392675cce90476) (w 0x19142ec86370c32 0x25446868cfd0ca2 0xfc66846198876 0x33f415d86510bb2))) (q (q (w 0x343a01fc9510c32 0x18665fb8bf3062e 0x23843228a2b198d 0x10ec4a885d30ba2) (w 0x33440978a1e9457 0x10ec4a88a2b19de 0x331e0bc810f1866 0x101c09783ed143d)) (q (w 0x5e42f68b35177a 0x2034671887a99a3 0x9bc1ea849090f7 0x331c14f8cd099fb) (w 0x331e13b85710752 0x1fc0b1829f1455 0x43c619887b0c32 0x331c1ed461982f2)))))))))) (q (q (q (q (q (w 0x15c413b861901c2 0x88c6758ccc8c33 0x33e432885ef0bb2 0x186243dcc331632) (w 0xfac4d1461984e6 0xfec22180c507ca 0x2384492864512c6 0x31ac2e985d1065a)) (q (w 0x101c0bc8a0d0d7e 0x4bc3ea4cc7825e 0x11862308cc699d7 0x27f46768ccf169d) (w 0x147a515c9511456 0x12fc4788ccf867e 0x14f450b4d0d872a 0x33440d088749a1f))) (q (q (w 0x334616183a90766 0x2fcc59a860f198d 0x28aa663c00d0bda 0x5e40878c330876) (w 0x2cd42308cc69457 0x28ac14f85ed17e6 0x30cc070810b0206 0x11862b882770a4a)) (q (w 0x34346688a1b04e1 0x15c450b8d0f05de 0xbc46688a1a9457 0x2d4c13889c90a26) (w 0x8545158b0b1856 0x144e13b84610c32 0x2c143cc85391129 0x15c42398a1705de)))) (q (q (q (w 0x286e6198cbc942f 0x28ae13889b91391 0xf7a65ec29f19ed 0x2d4c515430b8616) (w 0x8542308513142e 0x1b3a230c2770c32 0x58c0af806f025e 0x15cc13984608a27)) (q (w 0x18663b0884e88c3 0x2ef2515cb19129d 0x32f45a9c5ed1a0e 0x324c6764cbd8876) (w 0x5e40878c33197a 0x32f613b80e108c2 0x1b8a663c29f0019 0x1f0a668c80906ee))) (q (q (w 0xf6a67bcc33197e 0x32f412d827101aa 0xa7c5a940d588c2 0x19442ec8cef19ca) (w 0x33966198cf91632 0x339458389e50381 0x15c26c4ce5842a 0x13cc28e84830166)) (q (w 0x2ebc006806503ea 0xb741da83e083eb 0x147c28e839b0d76 0x7d40c7801109e6) (w 0x24640de83a10616 0x13cc00341f5975e 0x2ebc0fa81c1129a 0x9dc10a80d519ca))))) (w 0x43c0bc8461197a 0x737 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,657604719695413264),(30,95663820357678),(31,849340353351207670418159897382438167455292001282425611511140098187280),(32,28413151295153809408737306),(33,113810125045905),(51,66498447057536491931697290),(54,10588913035151827132430),(69,96218610016391),(70,1040445877024596103),(81,62871780463815627174445190),(88,941344690694856838),(99,544757393989323757898312097932),(100,14832328853),(104,100616455315603),(106,2810147095505345953487531661791845260042952729),(108,10478164982626875809811),(110,95669055717422),(120,14462490561363849658374),(127,516155),(137,589384679741348435351477003970130569469966),(145,13651113095330943262770),(147,123615100291544634567647238),(149,14942159955973921529862),(160,102265185861787),(161,8412728724089973891266),(166,927821796849270862),(172,30226244894692669781499910),(174,2170450584499545508842498777333774),(194,80273610948643),(199,873790146729820294),(200,873792345753075846),(201,873796743799586950),(202,124804368777350),(203,14905419600110310195234),(204,873791246241448070),(205,873793445264703622),(209,13087637672),(213,13208413748962376736809),(218,74962293209725405503021223),(219,102816082542622),(220,1121523315976298665),(223,1040455771824242862),(224,1035923583082487942),(225,1035927981128999046),(226,1035927981531652230),(228,16242081990),(229,136355549880520),(235,8892393607399474339980),(244,13355924648406880313355),(245,163425616307353245215308726278),(246,10994736881380184383498),(250,41210956511948512795066691728195109009),(254,1053944579064430763),(255,1053944578930204810),(260,1135043453593067613),(268,1835103),(269,423372453121941519),(271,19940752691209069401735408180678549551),(275,9298276032309361516649),(276,70729023424475730806038670),(296,11289920813158069854226),(297,1843293),(298,12765570287954483961885),(299,102266796662930),(300,133053390700723),(301,8929061901822569136274),(310,9003105606938620518551),(316,1139547611030405333),(327,6899870500923739619462),(334,1302591),(338,57491443542418452453582141574273515526),(340,12550848575),(341,96217939026059),(342,8855450582408893153424),(346,80273610948675),(356,14794739153262386675778),(364,1253439),(368,132506990739537),(370,1468216364308684806),(371,1468229558448218118),(373,132506655146185),(374,8412670172896100368519),(378,15503376519),(379,1035941177416278150),(385,10671538203),(389,10201776265),(392,16174882953),(396,15503450247),(399,262473514573395310948597170186),(400,1058459725644046478),(403,113263389532298),(404,128656552321162),(405,1026942225236975816),(407,1630361895557636173),(452,70729872118832601561677962),(454,132505044328590),(455,8412670175645416308881),(460,8412728724089973784721),(461,23021338347654477070477699197698709703435237974041),(464,132506654941329),(466,8265100726655300206736),(472,1522279351851835410),(476,133055135768722),(481,11693407058573287926711965802522101499251050889233),(486,138554908754131),(499,84122572841096),(504,9298001286895849955374),(519,123315045737123898500644930),(520,123314123386407213708361757),(522,309517351501884564472477229070),(526,9335079445721964413122),(529,9335079443521531822237),(530,127558852821199),(532,138553499295900),(533,106389641527148872540094481),(543,932356186828841099),(554,16242237641),(555,194621209362531),(557,1855553423610314844),(558,16242229475),(559,16242262243),(560,41875610945892349023510283760074743833),(564,1693423836756484184),(568,2040037),(570,114363101986891),(575,1010267275345448851108805279782),(587,921139219441970303187357958226),(590,1612398074985767010),(591,4103511361873140064044612982703355929691553826),(593,13282160193960348811304),(594,14905509701243808317480),(595,13282196226605859799080),(599,708130114515642441191771029529),(600,76171514199766513991082155),(601,75264524628598618456662210),(603,1080992019110232232),(604,1117020816129196200),(605,1117024664621220008),(607,1053969320358043852),(608,2454451368833296749082463522963473),(609,7708172342585058639873590010667034),(615,92369581219870),(619,129206240796814),(623,15503843475),(627,10671472775),(628,37783101309060161110409278),(629,13429734148749316948012),(630,4103505916690493054526937070523963172245274690),(631,13429788193594314162220),(632,8486321992267675230262),(634,1228871),(636,75264524628591471362588845),(637,1135039063399415980),(638,1080994218401956011),(639,1135037413930541228),(640,1135039063399170220),(643,111225787599529900205940815),(649,5801229703863789675972701595099158),(653,111611101692043),(661,108203104070562660382826534),(664,1878064824006098994),(674,38689094629925842795847711),(679,13724918087124272185396),(680,623996742093032377856596467912),(681,139104933011688),(683,12215238719),(684,9298249016208954138736),(685,138555110105300),(690,113810125013137),(703,13651153627726985224245),(707,16242041033),(708,16443515036),(715,233105055793214),(722,14351864145614343323654),(723,2941243),(724,14499438098204019736582),(725,14647012050793696149510),(726,14315123789751604543522),(727,14942159955973048975366),(728,15089733908562725388294),(729,15089887040847405711394),(730,9187577558973267345608),(731,1914089222441615402),(732,153522398298325591019290353678),(733,3547451),(734,138554573168849),(736,262473514573408822846990909467),(738,3547409),(739,4722884448507799199770),(740,3547417),(741,3416349),(742,3514653),(743,1906700021514556485133593624100878),(744,3383583),(747,14315123807345938333762),(748,3547423),(749,14499591248083033849922),(750,237503102304318),(751,96217939001483),(752,1711436585998639196),(754,2535581007247054731934273276076046),(757,38689094494803009225408526),(758,138550009200764),(759,3547439),(761,34457485285849774059577362),(762,708163969013848118371912253464),(763,113812541137055),(765,4722789855323169898518),(768,3547447),(769,20771641895413477735140884063891873826),(770,2744635),(774,13208332681418425950255),(775,80273610948709),(776,3187043),(777,2028448957264014187361744988487686),(778,3187015),(779,14647165200672710262850),(780,4237612590693866447066542660577663536310214685),(781,14942313105852063088706),(782,15052993570294320398402),(783,3285357),(785,936862535503929483),(786,1058460275534053515),(787,262466865186225991416331452422),(788,45641672480307572971397146),(789,11745411211),(790,3481935),(791,3514703),(792,3187027),(794,8929260076152112210094),(795,3383643),(796,2842911),(797,3039579),(799,3514715),(801,711649014735487006),(803,136905372786861),(804,12322906978080524984390),(805,106696890622551815101317200),(806,3514721),(807,1035908187906162790),(809,1089951383434608754),(810,222109000056931),(811,3383655),(812,37783212016547851070570576),(813,3449191),(814,16174940265),(817,1080944184179867760),(820,15235121320),(821,3416427),(822,3481963),(823,2974031),(826,702641815480746012),(827,2271899778577775247328590166507564),(828,2515296122368525333366585419956258),(829,1116972981198831736),(832,3481969),(833,3984978648516060897306),(835,3383667),(836,3416435),(837,3449203),(843,8634112112688173015079),(844,1053922586415644778),(847,1666466560019808338),(848,126455515504774),(849,1414189110826229786),(850,125903880405126),(852,38690238422652149052440638),(853,15705358563),(857,16308953235),(858,13318999609771288756258),(859,209465555796030),(860,230906032537662),(861,136355079839911),(862,235304079048766),(863,3394534208372723671062),(868,563003285641347104),(869,113812742332555),(887,684627416971264024),(905,4612122911575868964895),(906,11745353863),(921,2842959),(936,14020610977887255765084),(937,114852565094406983399596124),(939,10268131382),(941,68915929829445968357048454),(942,113812742193227),(943,623996742093032377856596476104),(944,63145348290971402350547985948245188637),(946,8633787858466026315806),(948,123156577615968),(950,1414164371814629405),(951,13960339591),(953,125356339462312),(955,190773858123838),(957,4722848418612812308542),(959,132505983910093),(961,309519165923775795572653817873),(963,28714017573894174405869590),(964,126456052375686),(965,102266259095598),(967,8892344068353730928655),(970,132506990731433),(972,128656753631382),(973,127007485812883),(974,12765570287955020832797),(977,138553566331036),(1008,1950092727203282966),(1009,279806790559035437874898247697),(1066,8264925050529462878257),(1067,1139536065151434946),(1068,1035941177416237139),(1069,196819561537603),(1070,196819561537571),(1071,8412728728488221728962),(1072,91276186993368266130579473),(1073,102266259619903),(1074,2941231),(1075,9150621011627119288416),(1076,9150621011629736509529),(1077,9150666047626010296409),(1078,100615985537171),(1079,3449209),(1080,1008908577555079195),(1081,15101141191),(1082,8892357580805304344770),(1083,299615645461932319830211559449),(1084,9335079445721091997890),(1085,1544941102749539487869484387069475390380692403394271510559),(1086,227057741840446),(1087,3088695),(1088,4169401060405654708286),(1089,4722911482202540408894),(1090,264943047274832187091518218266),(1091,41210936157714508550445179092798521376),(1092,38689205319405182097276960),(1093,15100256337),(1094,116009685147786),(1095,3481959),(1096,316947410622438425180156444710),(1097,4722911482203211546686),(1098,74962256293719262832951494),(1099,1099011914909499575),(1100,265742617940377626),(1101,1228883),(1102,68916594069877852527411339),(1103,91277699689437103546294314),(1104,1080949679992873053),(1105,38689094494809605624029198),(1106,1080977169931051089),(1107,106389641527148872540037137),(1108,1288061931168718862),(1109,9150666050929376960608),(1110,91277847263391892245962766),(1111,100615985512590),(1112,4722789855323438268442),(1113,1711436585998581813),(1114,14027399318),(1115,72846193301955953345216706),(1116,10551974489564368805902),(1117,10537107514),(1118,16175079631),(1119,10671571097),(1120,10671562894),(1121,134705812611266),(1122,113811198828698),(1123,102266796490815),(1124,76168193357941247314985006),(1125,1035927981598785695),(1126,9150666051479267508390),(1127,86871955701790),(1128,38689574254282258174754878),(1129,16175079625),(1130,1906744597028558015456429025345550),(1131,3449143),(1132,21269615559050743809752956564605714454),(1133,125356071026856),(1134,2892123),(1135,2842939),(1136,3416379),(1137,2580767),(1138,3121499),(1139,1134987379708313724),(1140,1008886590141939808),(1141,837749804301860922),(1142,6862904954082770862138),(1143,1139536065151492290),(1144,127007553347786),(1145,38689094494794762149904406),(1146,12550660243),(1147,127005875364010),(1148,3481903),(1149,67705712620638843091812430),(1150,64080595611984007657504902),(1151,1292567181607092246),(1152,819735405792378934),(1153,1058459725174399115),(1154,316943783365179566349508534286),(1155,96218878427275),(1156,3416445),(1157,3514655),(1158,113810125045899),(1159,113812004135051),(1160,113811198918815),(1161,87421510426771),(1162,133055739748507),(1163,824241204979908742),(1164,1597590),(1165,13651108582383788974135),(1166,2176963526167573512214),(1167,3383631),(1168,34155733468823776722681870),(1169,60147527928089909834366990),(1170,3416411),(1171,1134993976173994014),(1172,127007553347726),(1173,114363102470286),(1174,9298172437973059895374),(1175,8486497686535857045698),(1176,10588854480660022738958),(1177,138555109933185),(1178,136355549806721),(1179,1117015865105063990),(1180,1711436585461702685),(1181,136350046027871),(1182,13208413754460270542886),(1183,102815008669835),(1184,12483674175),(1185,8634085096041432768608),(1186,1008892084880662555),(1187,1117019166458519654),(1188,102816082411659),(1189,14295490707),(1190,9150670557827942875304),(1191,38689094494794762149871630),(1192,138553498763357),(1193,1085491219147604166),(1194,109415461452963107158966287),(1195,1053956675907190982),(1196,136351657074840),(1197,824246152782233734),(1198,16174129257),(1199,1135039612953395369),(1200,1855553423341846616),(1201,94904624722235779904299039),(1202,1135037413930401964),(1203,12550791337),(1204,11474154062865580212238),(1205,8634085135073625366571),(1206,16616688732438838669006218255830958086),(1207,2089335797133173826439968242941962),(1208,2170465435547780508135207559380998),(1209,6862832853051513225232),(1210,1693419988130209817),(1211,9298275992726473170974),(1212,91277847263391892178780174),(1213,936862532081139847),(1214,13651153631026661179442),(1215,32341053336695239856046094),(1216,9150422825756194070571),(1217,11437445230550092996630),(1218,8486515700934366527682),(1219,8412665669296540106899),(1220,3121467),(1221,113810125013127),(1222,114852675792886373586575389),(1223,8264857500385557954656),(1224,11745468558),(1225,1414193508872806426),(1226,13355929156954645553199),(1227,16980582641),(1228,4722848419710780194863),(1229,716155913770188824),(1230,127008761307302),(1231,132506722107501),(1232,127007620407335),(1233,34458075586179676921987090),(1234,9298086821201158496334),(1235,132506252443855),(1236,132505044336841),(1237,1711436585461702748),(1238,13893181590),(1239,13577366650333239574576),(1240,127007486197902),(1241,936862535503962271),(1242,16308682899),(1243,11208409223),(1244,1368199),(1245,132506990682319),(1246,824246152782291087),(1247,9298280542513038762185),(1248,116009148268691),(1249,10671538323),(1250,74960116147105199498666038),(1251,195),(1252,8486326530506415587462),(1253,15369617503),(1254,936836143399403659),(1255,136353267253343),(1256,6863008530825745580095),(1257,15101239446),(1258,927821796849270879),(1259,8892357587952331268290),(1260,614066016667546295880617541657),(1261,87421510361227),(1262,113261912252470),(1263,1843405),(1264,87421577486478),(1265,10671513742),(1266,13892763783),(1267,1711438235534458909),(1268,1622039),(1269,932353984919879819),(1270,113810125013131),(1271,936862535503962251),(1272,6715263390866586460175),(1273,6715398548333900587023),(1274,2596388618048038845180108245016598),(1275,133056142303399),(1276,8412728729037172129949),(1277,4612231017210527285310),(1278,38689205319407381657403424),(1279,4722789871817656352794),(1280,133606166667471),(1281,563003285238792254),(1282,127007620407462),(1283,100067102228534),(1284,13356005721448725102666),(1285,136905372786896),(1286,1288061931168718870),(1287,12765709907789604970525),(1288,86441664356061815668711446),(1289,5756068777307792465944),(1290,7674746346957826039948),(1291,9150679567226287808662),(1292,1558314197057093658),(1293,5801348558803643731001742266327072),(1294,114363102093451),(1295,38689205310397982976507930),(1296,109960827576454),(1297,13577312604388663763017),(1298,13577312604388730871887),(1299,10671595667),(1300,871548477747684348346489184288),(1301,34230825868744381099884337647424102422),(1302,13651153631026661310546),(1303,228707009282110),(1304,1843281),(1305,38690238436163497690366014),(1306,1855553423610380396),(1307,94569275572254),(1308,932356186829086859),(1309,576512433309761562),(1310,38689094494809606832078874),(1311,1720455),(1312,113813011087441),(1313,932356186828890247),(1314,15975159621249294188566),(1315,1035943376842195138),(1316,129204831092790),(1317,102815008792718),(1318,13208413754460270772294),(1319,136904701657257),(1320,136905574195431),(1321,124524082223690521716064288),(1322,16174129233),(1323,8265069165717538734161),(1324,1558296053571608607),(1325,38689205319407381120532512),(1326,7302553858654636807934968194465862),(1327,56524034291472454583992463),(1328,873794546387083410),(1329,1117025214578606253),(1330,15503868111),(1331,136900741677086),(1332,10671538315),(1333,316941062728683098577054122001),(1334,8634008583232654786698),(1335,100951172696073788021407823),(1336,198094285153421644000561152017),(1337,14295441555),(1338,15101239453),(1339,10551803339583986515985),(1340,837755303000883335),(1341,316950432973898964299625750557),(1342,4722929496601251266622),(1343,1121529914053157077),(1344,8117274542246028501131),(1345,990879339733221515),(1346,62266542682662579257655440),(1347,100066833702966),(1348,38689094629925842594422813),(1349,316950433158366405036721266717),(1350,138553297805468),(1351,1049465169229701254),(1352,87421510402183),(1353,1302663),(1354,13872528070710125273191),(1355,132502896607400),(1356,10671538311),(1357,87421241925767),(1358,127005338452137),(1359,102816552386614),(1360,10671472663),(1361,132506923630765),(1362,1558314196050108445),(1363,1414189110826229789),(1364,11543978038),(1365,680007),(1366,1558297154291318855),(1367,8892357587952868163778),(1368,827042477460491789297842208840),(1369,10551816850933027127310),(1370,10551816850933027151886),(1371,4612231017210527318078),(1372,14094164121),(1373,16242057417),(1374,16175169737),(1375,711654512695975969),(1376,679959),(1377,10671570959),(1378,8560329705972183711912),(1379,8929264565456209174663),(1380,8892357580805304238225),(1381,9298280542513307353309),(1382,76171514204273961842016477),(1383,1135044011537342665),(1384,37783101309053561691562010),(1385,1896072624640639014),(1386,38689906390261073732845630),(1387,1612416766616059942),(1388,13208990287230585585702),(1389,1139547611097555113),(1390,623997044361407791260415721672),(1391,108864671637642),(1392,136904902541418),(1393,8523413689381267292294),(1394,559611466383555490753245397094),(1395,873796744135131270),(1396,7158124910807975280774),(1397,579425458483194356600140841094),(1398,13892837511),(1399,14020102025498824892461),(1400,87421711663243),(1401,138553566240924),(1402,69518621698681120282239015),(1403,133605696028768),(1404,123152953589856),(1405,599232499111764944048062873743),(1406,13651113095330943262802),(1407,8855274904080005603375),(1408,38689094494803559316799526),(1409,1396179110363324454),(1410,15369625702),(1411,15503843478),(1412,127558852665510),(1413,1117020816128934038),(1414,127008760782983),(1415,1135039612953886892),(1416,113808983597131),(1417,8486511180284925698087),(1418,1121528813870399654),(1419,8412728729037641891997),(1420,927828394320977935),(1421,111225898279992691517685777),(1422,1094503917638443174),(1423,316941062728683106823458512918),(1424,8855274911783164182555),(1425,12322934001327489499150),(1426,133052451061874),(1427,1053944579131490442),(1428,16174530623),(1429,11745444009),(1430,127008760193063),(1431,837769597793140799),(1432,1008908581582118970),(1433,96217938993287),(1434,102266125484090),(1435,1139547061341700269),(1436,12802463769505168965646),(1437,9298248997517256466510),(1438,1080987064529297504),(1439,138548934877277),(1440,8264857502583775559738),(1441,6346436653515061485626),(1442,9298248963432396005392),(1443,12282224782),(1444,6420169582762187407393),(1445,10403102867),(1446,1693419988130340967),(1447,9150287705671201398812),(1448,8633787863964255625246),(1449,623996742129646608734606786622),(1450,932325396946477086),(1451,12987016787981905813536),(1452,11745468582),(1453,1302675),(1454,91819892392071),(1455,1044962120163614886),(1456,11745288327),(1457,1062978720112394410),(1458,129204361732238),(1459,1135044011470176425),(1460,128655344132265),(1461,136905372827879),(1462,128108608643282),(1463,11745443855),(1464,1896078671618916402),(1465,12765628835850359529498),(1466,11585037197538547351599),(1467,109412398870107956040917039),(1468,8929260076152112398536),(1469,13355929156955920621615),(1470,1117024664621293736),(1471,96217938968721),(1472,1117025214175486120),(1473,1080981022584717456),(1474,1135035757279961163),(1475,5829855740962542395422),(1476,7637740263321761865758),(1477,1049465171109068994),(1478,129203220398110),(1479,1582191371073917348503010435743750),(1480,102816082550923),(1481,8855364996965891448886),(1482,7600878300365559554063),(1483,1427404239212061086547158694380710965373296669),(1484,9298167906338033598497),(1485,13208386729564038815782),(1486,102265051635847),(1487,128106460790951),(1488,9298086833846011830353),(1489,7600761199081552486428),(1490,1067481767030939814),(1491,125356607922348),(1492,623996742093045890855977975976),(1493,11745214503),(1494,1135043461781430389),(1495,1974501),(1496,9150634513636217184415),(1497,1035941177415876742),(1498,9150675058121249792105),(1499,1878069771674411100),(1500,37783101309056312685486112),(1501,564559297273519852171732009094),(1502,136350985945208),(1503,16309338339),(1504,96217938968715),(1505,63140926257734355373512043279721758754),(1506,1630361895557521450),(1507,824254949747802251),(1508,125356876357800),(1509,9298276038909652959349),(1510,74962256293718160435437736),(1511,1116978477884440669),(1512,1089956880120168541),(1513,9150404784419448447030),(1514,5111783788315420822729689170419912),(1515,12215107647),(1516,1012654900665982928595003260938),(1517,129203219939358),(1518,5829869268257387700254),(1519,10603716638),(1520,8855148803289835233310),(1521,133601266843678),(1522,86869069873182),(1523,11437499273745889943574),(1524,100065759191064),(1525,129202817744920),(1526,83570534989848),(1527,1704031),(1528,94569275523096),(1529,128654404550762),(1530,125355869692072),(1531,113261241761870),(1532,75264524642109965081100456),(1533,1008919573410086987),(1534,102266795712559),(1535,32342160231417701283913750),(1536,11744403495),(1537,1026942224767189127),(1538,8929151935873978343439),(1539,8633913996085943459883),(1540,36573585135081780064796704),(1541,599230684468377668925912498208),(1542,554653358258817627955743113248),(1543,8264843986837359870045),(1544,123156846411872),(1545,702645114417979425),(1546,86871888060443),(1547,13825720415),(1548,837755296490446875),(1549,16980517096),(1550,1008885483583037465),(1551,94569275457552),(1552,106389936675054052161749017),(1553,1035953270164881510),(1554,126455381295206),(1555,9150620988537844391975),(1556,13651108582381641228307),(1557,132506722099345),(1558,1909594969065898043),(1559,708130114515660468784554287129),(1560,10671571079),(1561,10603716655),(1562,6125867125761139547940346212507662),(1563,1067467472507117710),(1564,708130114515660464386574901265),(1565,122408351372412926619615298),(1566,932347937874485393),(1567,1558357077674909727),(1568,87421711753363),(1569,96217939001489),(1570,129204361478283),(1571,102816082436235),(1572,1914089222441812010),(1573,106390084321065885277356049),(1574,113811198918795),(1575,87421711687819),(1576,1522279352187379730),(1577,37783101309056862575353898),(1578,132506990682257),(1579,15101190289),(1580,1026944423119003793),(1581,11437733509854981972018),(1582,34458075608697675394416658),(1583,11745214507),(1584,616567590700032066023480500418),(1585,15200626076827052007456),(1586,28411933665912711857487886),(1587,1026944424327266449),(1588,117570471175457090184601610),(1589,37782510891627869292978198),(1590,1049465169229701263),(1591,227057741840443),(1592,11745443879),(1593,12765583799853414572061),(1594,38689205319400782641233949),(1595,2028404386284037923464322595741730),(1596,871548477747684348347361648713),(1597,1711438235534524513),(1598,122406174417886809864421391),(1599,1053944579131539622),(1600,10551893426971173191711),(1601,9335079445721159057553),(1602,1139536065151385745),(1603,136905372598441),(1604,1121528812259319953),(1605,708130115142863273691581767702),(1606,1134986277444886544),(1607,1134993974026280990),(1608,1080949679992332315),(1609,38689094494809605624029206),(1610,38689574254272361227739162),(1611,1053921482944110608),(1612,15827585656013958914062),(1613,15571148995),(1614,38689205319399133575118874),(1615,837769589873172507),(1616,9150639005139001606187),(1617,995412625906122888),(1618,8855491110951476633678),(1619,1026915284316028956),(1620,131952939434096),(1621,138554640253160),(1622,1135035756072149085),(1623,14942159969718018203654),(1624,16175136941),(1625,12765628835849688047627),(1626,6862891410292029530143),(1627,108203104088588605979025455),(1628,708130114515660456140170567694),(1629,1053910490579599466),(1630,2810147095505345933678375413041435260601229337),(1631,47524079416921671912443929774350786592),(1632,931005871798895159291025457210),(1633,7600896314764337471503),(1634,139104865288312),(1635,125355601141899),(1636,138554572284001),(1637,8855491099955487432747),(1638,8855364976073895190575),(1639,132505111470283),(1640,8929151952371149709393),(1641,86445058993837034822688782),(1642,1751962932847730706),(1643,8264843959342521901073),(1644,4868238866329340970683740094455835),(1645,127006881423399),(1646,337586030527934325811951050232682586038294),(1647,702645111263338527),(1648,711654513232846881),(1649,9150512885652569923662),(1651,316946805790553200696800821280),(1652,708157922834867700938507018256),(1653,1135009369000501275),(1654,9150422813660022513722),(1655,389324238004059874399196959590563145056287),(1656,58491062362195244701993486051009331232),(1657,6346436651865592307745),(1658,9298275989428407902297),(1659,5801279234161443749699749771862048),(1660,58491143595836943402431902241421770784),(1661,5801393130689613225692304712663071),(1662,1040455772897992855),(1663,711652313672720417),(1664,9298240005716868702286),(1665,7600761203479598972961),(1666,9297843639464321851425),(1668,8855139800492855271457),(1669,940910601039015841513018720334),(1670,1085496168560582801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574694,get4 s2574694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf865de83ed16a5 0xe6e230839b0aed 0x2ac1f0829f007d 0xe6c0d2843b10f6) (w 0x43c0bc846104ee 0x35465e8b071866 0x21344fd8848807f 0x21ee03f89208737)) (q (w 0x35401f89b70381 0x211a01fccbd042a 0x201a06ac7d503ca 0xc9421f4921963e) (w 0x2c1422a8894887f 0x245a44ac47305de 0xfa12dc25b037a 0xa5c1f0403f84e6))) (q (q (w 0x30cc01f846104ee 0xf8613788cc807f 0xfa1cdc39b1095 0x1c4e4403f84e6) (w 0x1c3ad44618ee6 0x25823adc00d0346 0xe54405496190fa 0x176461c8c810dca)) (q (w 0x147c1b584470ca2 0x265c3e98bbd09ee 0x9cc60d849312c2 0x15bc0bc803f1866) (w 0x4bc31444f7807e 0x338c16f88848c53 0x4bc3148b0707be 0x15b44cb88451866)))) (q (q (q (w 0x297455584968c53 0x176c16486610d26 0x196c26584c70662 0x28bc35c866b0d12) (w 0x213c314886908a6 0x8546768ca10ad6 0x10ec28185791866 0x15b4422882f0fea)) (q (w 0xfac1f6856f132e 0x5e408784f707ca 0xc5c43d44f7807e 0x18a64fa87248bb7) (w 0xfa330c49512c1 0x9cc1f0487b8ad6 0xfc2b6845f04ee 0x2fca1f0c87b09ee))) (q (q (w 0xa845fb8ca90bb6 0x13dc0bc82730ada 0xf861f08b07007e 0x338c03f806d19dd) (w 0x21ac671884506ea 0x5e4087843b04ee 0x2252036c3ed0ada 0x117c1f0806d04ee)) (q (w 0x21ec27b803f0ada 0x253c03c812680db 0xea41ed80e111e6 0x186c30e8695092e) (w 0x1a245bd84cb0662 0x211451784530cd6 0x1fd43c0882f1942 0x15b46768869109e))))) (q (q (q (q (w 0x22843308628824f 0x5e415189fd19ba 0x1f7c5cb872287c3 0x118459284690ed6) (w 0x38415182a1198a 0x5e443e869b07c2 0xf8613b8273042a 0xf941f583ed024d)) (q (w 0x21ec036827707c2 0x43c619843b042a 0x13dc01f857902f2 0x1b2201fc03f0ade) (w 0x1b601f874f1866 0x133a093c273099d 0xfc09343e184fa 0x1b6087806d19c2))) (q (q (w 0x1b41f682770e99 0xf84670406d807e 0x6742568b0e821f 0x9cc1508a36824f) (w 0x25fa01fc03f00da 0x210459086e100de 0x307a036cc330f9e 0x127c28a446182f6)) (q (w 0x1cb408f83c288d3 0xf0e42987d30dca 0x2fc224fc49509d1 0x176e13984f7853e) (w 0x2faa314c03f04ea 0x47c64a8705156e 0x1c2c31486e9082e 0x9dc37586f50e1a)))) (q (q (q (w 0x18a601f8c3304ea 0x2e5c384476b8546 0x18a4619856b0fbf 0x337c37b86ed0dfe) (w 0xfc3b586e90dd6 0x1374519462984ea 0x1f7c2b986288ed7 0x1bfc619829f0dd2)) (q (w 0x9cc5f886f70dda 0x176c66f4629807e 0x329a2edc03f0c52 0x9d42ed46298e46) (w 0xfc13a86ea8bb7 0x4240b4403f8bb6 0x2e8420b8ba28bb7 0x2d3a376c9fd1112))) (q (q (w 0x1bb46788cf5082e 0x1bb643e86451826 0x146a3efc1371219 0x26f45a3482f8106) (w 0x34244408d0290f7 0x21b44ad488593fa 0x4dc2ed490d807e 0x4160828a988bb7)) (q (w 0x176e01f85db121a 0x245a486cc0d0fa5 0x25fe02980a70f36 0x5a40b6805314f2) (w 0x176c01f82150212 0x140e080d0936f 0x27d602981448383 0x704084816902da)))))) (q (q (q (q (q (w 0x8542ed89b71533 0xea2edc273007e 0xee05980b7061e 0x26de24a80ff12c1) (w 0x1f4c42986190e59 0x96c09b81688c33 0x5b25a9c86d0212 0x25fe084816912fe)) (q (w 0x2bec0b64b97958e 0x21ea0e0c1090382 0x270c43d4afb90da 0x176e01f85db0212) (w 0x5ba5d0cc050dc5 0x6f45868271052a 0x8e01180b0837b 0x2f72058c0a11711))) (q (q (w 0x3e44cd429582ce 0xa2607f82889337 0xa32145c0ff0515 0x3fc143428d81fe) (w 0x1db607f876c850f 0x1922456c0ff1159 0x10bc6394649886a 0x2f7621b8cb29713)) (q (w 0x30ba257c2b1095d 0x10c45144beb8562 0x26362ce898c9453 0x31e2602c42f1895) (w 0x2ebc4a64c0d8b42 0x26fe16a89be929b 0x17921f8cc3307e1 0x119c33b45e581fe)))) (q (q (q (w 0x10607f80408cef 0x12ca617c2b31871 0x62c63b44b385a6 0x241615789049873) (w 0x2f823f1c1730fc5 0x119c33c4c4b99b2 0x28f607f8a3c8cf3 0x30d2219c43311b1)) (q (w 0x62c4b648d981fe 0x13e60d084f892db 0x2c7a53ec59d14f9 0x3fc45844398872) (w 0x1d8607f87609163 0x44a114c19d0451 0x1664234411382ee 0xa56065829488d3))) (q (q (w 0x28a258fc0ff17cd 0x10c46064a298b42 0x2f9e2ce8c7a8863 0x2dd25b9c43516e5) (w 0x10dc6174b7581fe 0x12ce16584b2981b 0x29f24b1c0ff12c5 0xacc21c442f885e)) (q (w 0xa9621a82a494fb 0x5a40de813f122d 0xd4a0dec10911ea 0xb4c1d24c2f86ee) (w 0x5a452f816c874b 0x4242ed8a5f91ea 0x1024361403f807e 0x30d61068bf48bb7))))) (q (q (q (q (w 0x31ce08e8ac31159 0x1c9a585c2731615 0x31de4cc8a3b024a 0x31e632085bb0511) (w 0x20520e0c2730381 0x30ac36b4c7b89ba 0x325603f806f0ffa 0x329e2b98aa70e71)) (q (w 0x794665823b0dbd 0x174c470828b1967 0x331662788e8997b 0x336613982971821) (w 0x2ada66ec9af0f99 0x4943974cdf881a 0x3396206871899c7 0x89a677c0e10605))) (q (q (w 0x1b0a678c96113f6 0x254455b46c382ee 0x340e40d8819103a 0x1cac03781731569) (w 0x341e619874b0dc6 0x1cba509ca130dd5 0x1ca2687c74f02e2 0x2ef2688c74902e2)) (q (w 0xa5c5924d13852e 0x28460b88a109a2b 0x1b0a68bc29f1779 0x1792361ca1302e2) (w 0x4945684d1986f2 0x347609287249a37 0x347e4b08cf11769 0x348638485e10e19)))) (q (q (q (w 0x3763c5829701b9 0xe25d4cba91299 0x335c39f43118622 0xe6a55fcabf0dae) (w 0x2a5c06e439b9a3e 0x18ac59340dd84e6 0x31fa66bc1bb164f 0x34443834d2383a2)) (q (w 0x3496687870c9a23 0x56242ac855102d 0x30ca010c47b0042 0x1604353887d053a) (w 0x17b45f98bcb09ba 0x349e14b82731952 0x349c01e829d07e1 0x34a60b8871e9a4f))) (q (q (w 0x20742a188671125 0x219e40c88171036 0x26f41ed82ad0771 0xa74433816d11ea) (w 0x15d469342ad8212 0x20e411d86dc9127 0x34ae2b988929a4f 0x28409c86ed0559)) (q (w 0x23d40b6816910f6 0xab66958109053a 0xfc20aec12102b9 0x125461242ad855a) (w 0xfc66548bcb0ac6 0xfc2376c2df13d1 0xab443e869b052e 0x15cc1398d1304e6))))))) (q (q (q (q (q (q (w 0x27a62bb82ad84ea 0x137414f8ce50b09 0x34ae1568273166a 0xdac1f6844f0f89) (w 0x1a0443785110ace 0x1bd469586af0d5a 0x137424a8275055a 0x1ab614f8c108acf)) (q (w 0x113c4d58951087a 0x198427486a706d6 0x9cc2b380ff10fa 0x8fc29f4567892a) (w 0x1c9c1d9876d0d5f 0x277c225829f085a 0xfb42b188150a82 0x21f433085bb0d36))) (q (q (w 0x1c145f980ff0bba 0xab435585670f9a 0x1254139827513d2 0x10b41d988968acf) (w 0x15044ef844b053e 0x1a6c67a8563103a 0x17b407f887d0cc2 0x1aac24a85670faa)) (q (w 0x9cc13a89e9055a 0x1c9414f8c228acf 0x137443e86a713ce 0x20843e5883701fe) (w 0x9cc1568567107e 0x49426188b08acf 0x1a9c420884d081a 0x3fc517892510fa)))) (q (q (q (w 0x225c14f8728912f 0x9cc2b387cf1952 0x2f3c2c24567855a 0x27a61398d16912f) (w 0x3fc43e86a7112e 0x212c42284dd0fa6 0x2d1c3a6489790a6 0x225a5a3c06900de)) (q (w 0x113a2b3c2ad0ace 0x33942f04897874e 0x150c660869d1212 0x180c288469d8fa2) (w 0x216c42e85630a2e 0x2adc41d485b892a 0x100469083ef10b6 0x219c227844b06d6))) (q (q (w 0x1a6c1cd8275007e 0x1a0407f887d0d4e 0xab434e8c2d111e 0xd5c49e880290bb) (w 0xf7c18982df06be 0x1a40d2826f09b2 0x7cc116822b0422 0x18b4447885d0f16)) (q (w 0x1a6c1f8845d185a 0x159c34e80ff10fa 0x2ada1afc273055a 0x212442ec44b0802) (w 0x3fc1cd835f10d6 0xd7e15682750d3a 0x82c26c831304a9 0x113c22585bd0802))))) (q (q (q (q (w 0x28bc67a8925103a 0x17b442880ff19e2 0xd7c42687d50e5e 0x9d42b382ad08ba) (w 0x8fc3b6425584e6 0x159c2b8825486bf 0xe6e14f8b3484ab 0x3fc68f83ed09ed)) (q (w 0xafc16e445d8736 0x106c0d08abb0392 0x277c227844b07e2 0x3fc43e88670d36) (w 0xab412a845d0736 0x32a21cdc27304ea 0x9541cd8273053e 0x186212ac5670ae2))) (q (q (w 0x21f435385dd0b76 0x1f4c07f8a2f124a 0x9544f48255055a 0x1c3a12ac5670ae2) (w 0x8ec68c42ad8ec2 0xab615687388737 0x33a457f83790225 0x17d44fd82ad1146)) (q (w 0x1a9c4928d0719ee 0x21f451785d90b76 0x2b42089cb190bba 0x1cfc40a811f12a2) (w 0xa22156c71f0f8a 0x103468d43f1823e 0x117639c87470e1e 0x1c3a27bc9df112d)))) (q (q (q (w 0x159e3a7874b19be 0x277c22788b5074d 0x205c49080e10beb 0x20343f186e68d3b) (w 0x24644e9839890cf 0x24861078a14912f 0x5b44bf8b4b1379 0x224c563810902d2)) (q (w 0x9bc1ef497f84aa 0x1f524dec2ef091e 0x1b0c34e81131146 0x12ec4de8b190ace) (w 0x2c92089cd0315e6 0x284234ec62919be 0x1cac40487d11262 0x112c2008ab70e12))) (q (q (w 0x123c01d82df00d2 0x225c070826f0216 0x684107844f06d6 0x24c613982750d3a) (w 0x274e0b8807f1145 0x1f54397880d0e1a 0x2bcc25d89bd1262 0x25fc68185670226)) (q (w 0x224c3c58941007e 0x44e12a827504e6 0x205a22ec45d0e91 0x29e2156c81d055a) (w 0x1acc48b456780a6 0x5a40b680530ace 0x9bc50b45678212 0x1172137c2ef091e)))))) (q (q (q (q (q (w 0x1e0c36748939456 0x23323c1c7cd0f86 0x224c07082710a76 0x312c65e88a884e3) (w 0x6942dc453b95fe 0x14ec03682710f06 0x1b658c845d0d86 0x211c39788670e9d)) (q (w 0x572036c06d109a 0x1f3437a87c302e2 0xd54685415d8e32 0x174c2ea89090c5a) (w 0x9c4097816484e3 0xf5c20082df02ba 0x3c1cc83b30896 0x42c01d80690152))) (q (q (w 0x113c1b5889701c2 0x1174153820f0342 0xab44a0827304ea 0xa2a054c78b007e) (w 0x33ec0aec5d311c2 0x1d3c386811f1a1e 0x2a43ea872f01aa 0x2bcc25d826f00da)) (q (w 0x9cc4a08567055a 0x15cc3c5803f04ea 0x954089806d8ae2 0xa4410582a68153) (w 0x95405481bb0456 0x19a2089c2990153 0x592156c8cd053e 0x1fc2ec8c810222)))) (q (q (q (w 0x220c0978bf70bba 0x2cd45e58bf1112a 0xa7c26782750cd2 0x9541398b531866) (w 0x1176089878b0152 0x5a409b82f5122d 0x12fa29dc10910da 0x9bc25d8b7d05a2)) (q (w 0x4bc341426f8ae2 0x9cc13744bb89ba 0x2fcc25d8bf684df 0x9bc59a8ca90bda) (w 0x14ec139829f099e 0x44c3c5845d0ae2 0x8aa054c0a904aa 0x9cc5e6845f09aa))) (q (q (w 0x2a412a81138376 0x11642b98cd684df 0x9cc5e6826f08b3 0x344a054c2550152) (w 0x694156426f84e6 0x242447c86190446 0x174c2ea88e1124a 0x1d34097817702c2)) (q (w 0x8ec5a3870b172e 0x9cc42586e504ea 0x1e8413787d301fe 0xa9a156c0a904aa) (w 0x9d444b8af31242 0x1176139810916a6 0x1c2a25dc0ff1145 0x1fc25d817104ea))))) (q (q (q (q (w 0x1f4c3968c571016 0xfc40d845d0e9a 0x345c05482551062 0x1e841378273055a) (w 0x345c12a806d0152 0x44c036c0a904e6 0x9cc466845904aa 0x1b612a806d0376)) (q (w 0x2162054c10914bd 0x114c56a88bd11a6 0x2fcc5928bcb184a 0x33640548b290346) (w 0x9cc14b80dd007e 0x3252054c06d0aea 0x5c40b080e11616 0x44e3e2811f1422))) (q (q (w 0x1bf408986ad0e3d 0x1cfc35e82751216 0x1b45948273007e 0x1d2c42e874e8227) (w 0xab6658869c84ab 0x2ca41398af30972 0x1e2c0e0811300da 0x30ac40644598152)) (q (w 0x1bc03f8b0b0dce 0x2844687816101c2 0x1f54397870d023e 0x1af4485825508b2) (w 0x44c13a806d1652 0x1166054878b0382 0x112c523841b0c69 0x70408988bd11a6)))) (q (q (q (w 0xa7c05481a30f16 0x2a6036827308b2 0x345c3e980ff0c31 0x1774353863f0b76) (w 0x1f4c07f8c6f0d7a 0x2a6054827304de 0x1a43c789291631 0x70617789528227)) (q (w 0xfc68144598626 0x32e43a7445d8f16 0x17ca25dc7d50e5e 0x2a942c1854b0a9a) (w 0x24241f8840d01b2 0x174c2e588e1124a 0x1f443a5811f02c2 0x58642887090e56))) (q (q (w 0x6f226ac40d0bc1 0x3420dec57508be 0x15dc5cb825b03ea 0x5b413a8053037a) (w 0x6f6139810902d2 0x17b42068b29156d 0x9cc14b8b250c52 0x96e594845c83eb)) (q (w 0x150c2b184930559 0x1af434d890b0976 0x44c361816110fa 0x95413a827304c2) (w 0xa9a0b0cb2903ea 0xe8c50a851f0426 0x9d40b082138742 0x6f413981f504b6)))))))) (q (q (q (q (q (q (q (w 0x2fc20b0c06d0152 0x59413a89fb0222 0x4bc35e890b1152 0x9563c7844e83eb) (w 0x2cd42678b2903e9 0x17b46088255053e 0x58414f8299164a 0x2a40de8273007e)) (q (w 0x84c1e1416180da 0x1004137826104ea 0x1b401f881b0896 0xf40b0874d1a2e) (w 0x2a413981bd1652 0x49445840a980da 0x1f1438f881503ca 0x22c20b0c78b007e))) (q (q (w 0x1ce43a381e5182a 0x1b3c0378ab4837b 0x56c35141f58e32 0x286c28981f51152) (w 0x1af42ee890b0b76 0xa9a0dec1bd0d86 0xe8c12dc51f0422 0x1e2c0b08275037a)) (q (w 0x15c41398a991652 0x586054806d0ae6 0x4240b4811d1161 0x4bc45841bd83ca) (w 0x2fcc0de84cf03ca 0x9cc0b0829f166a 0x2a42b885730f16 0xc5c0e08cbe82c3)))) (q (q (q (w 0x182c020890b0626 0x7946538c15081a 0x1ce4387874f0e8e 0xff422c87c28383) (w 0x4842e98925141e 0x339438c87cd03ea 0x187c2f841f58faa 0xce412f825109d6)) (q (w 0x3642c2858303b6 0x1034145814b0292 0x211c393870507e2 0x2384484812f0d46) (w 0x7d445485d30b96 0x174c47086a281b3 0x245c3348b0c8293 0x159c09a8053053e))) (q (q (w 0x49c084816902da 0x2afc60641f58ae2 0x2fec4858d0d0dae 0x2a9c0f280410c16) (w 0x1c7c40a8951128a 0x1e2c01f87c50e7e 0x1b140be81c084a3 0x36212fc70f0dd6)) (q (w 0x84c089825f0d86 0x140c130825104ea 0x1e2c2b881270a4a 0x4bc0a440d99652) (w 0x52609786a28227 0x18b41128b2d06ad 0xc5c0a4860911f2 0x5940708b0717ee))))) (q (q (q (q (w 0x79412a812f0226 0x133c3348bf31822 0x2ca406c829f166a 0x49c3c5803f03ea) (w 0x2a42b881610ae6 0x84406e40a980da 0x2a410a8273129a 0x82c46d40d980da)) (q (w 0x3640dd822b04e6 0x1b603680a9175e 0x274c31440a98ade 0x3665f88bf7146e) (w 0x284c387817d0d89 0x26dc65441138d86 0x9cc59a8c25177a 0x52603680a90542))) (q (q (w 0x2ef41f6827517e1 0x52415082730ed2 0xee20a4c06d0af2 0xf5c22581030832) (w 0x114c52682df07be 0x1ae432d8bf3164a 0x2dca0b0cb3501fe 0x15ac0b041f5824a)) (q (w 0xa841398c25177a 0x524036856d0152 0x9cc1508ca88293 0x30420a4c06d0292) (w 0xfc03682730542 0x2fda0b0c0a90f16 0x114c2658317117a 0x2fcc0f28c25164a)))) (q (q (q (w 0x28bc335856b0ada 0x9cc1508b3501fe 0x2a4036878b02c2 0x2ebc5d340a98292) (w 0x1b40a480a9166e 0x2d0c0de8bf28153 0x2e5c0b4887b0542 0x1b42b6878b0212)) (q (w 0x2cd20a4c0a904e6 0xa8406c41618542 0x218c0b082a304ea 0x117c13988950292) (w 0x2a42b6856f0f16 0xc5c46a40d980da 0x1b42b580d88293 0x117c1398bcc81b3))) (q (q (w 0x2a42b680d90ad6 0x68c42b40d980da 0x1e2c01f82a11822 0x12ac23682730ade) (w 0x2a406c806d1836 0xfc15088da807f 0x36460d827308da 0x5ec215403f80da)) (q (w 0x2160428c4480db 0x3132054c6a101a1 0x313c33140d183f6 0x5861ba864881b3) (w 0x19d20dec5f715d1 0x2d20fdc13d0272 0x226c1fd4037806e 0x23cc07086bd0c7e)))))) (q (q (q (q (q (w 0x84e3998648816b 0x2eca128cc4f0cf5 0x14ca12ac3b905a6 0x188a12fc18b031a) (w 0x9541ed426f80ba 0x255c667836084ab 0xce61898a40855b 0x1cf2193c35b064d)) (q (w 0x2f121adc74716e6 0xecc17643a188a6 0xbb60048a3f07be 0x1d3a1e1c4370e89) (w 0x42c4f243f1886e 0x10dc3a1410b982e 0x117621a880288b3 0x201a082c1050215))) (q (q (w 0x2840de410b886a 0x12ae21b8642837b 0x1cd225dc4370e91 0x50c1b044eb886e) (w 0x152e02b83668a77 0x8641d983d50a75 0xf54007854b0a77 0x3c10c83b30286)) (q (w 0x159e483800c8a9b 0x9b22dcc5550b69 0x2fbc0a1844b07a2 0x11642b886ab0a9a) (w 0x42460b84ab001e 0x9b608282190206 0x50c2a6c3b307b5 0x272419189ee8b97)))) (q (q (q (w 0x24641d9853d05ba 0x172c35984ab07b6 0x26b448c810508b2 0x245a2f8c21904da) (w 0x4142f886b313da 0x2f044e445f184da 0xf6c1db89170a7a 0x41413685f1182e)) (q (w 0x4c4c383da84db 0x2aac57e453d935a 0x1a9c32b8687149a 0x10dc3a345f188a6) (w 0x150c2f887528be7 0x186622582188be3 0xd8230fc4370e95 0x12aa311c2bf0582))) (q (q (w 0x2f8231ac00f0026 0x24242f04683886e 0x13ac34185170cfe 0xf6c08184ab01a2) (w 0xdac1c981430796 0xfc42f885f317de 0x125430c8401083a 0x116425d83c30b22)) (q (w 0x9b460b85870c3e 0x40e08286350432 0x40c255c2771275 0x5b405080a88207) (w 0x4240828917020a 0x40c08489ed0206 0xf6c4e082548153 0x9b408180a90212))))) (q (q (q (q (w 0x11b429040a9820a 0x147c1a2875e8207 0x862136c2ad05d2 0x147a1a2c0a9117a) (w 0xd1460b467f89fe 0x1a7621a87c28d0f 0x1c72350c4351019 0x4241ef46c393ce)) (q (w 0x2fbc1ce82f70d0e 0x41410c80a9068a 0xbde04b86248153 0x137c56f81951339) (w 0x189602b834585de 0x1b52343c4350f21 0x329436146d5886a 0x34c02989d48d87))) (q (q (w 0x1c7239ac16902da 0xe4460b4783886a 0x29923c8cbef0432 0x336c28b485999fa) (w 0x1a342f786810446 0x2a42ca85910d1e 0x12aa346cbef06d6 0x1a0c346852d0a86)) (q (w 0x26c451c806909d6 0x2164228845f09a6 0x29941a283df0752 0x12ec31a861f07e2) (w 0x2a43c8810505de 0x8645f78c170726 0x21642b6845e88a3 0x305c05482ef07be)))) (q (q (q (w 0x28040a1445188a2 0x11cc0828b050c6a 0x8645f78c170152 0x41439a445188a2) (w 0x114408483db08a2 0x11440548109160e 0x4160708b1e8153 0x114605484370e6d)) (q (w 0x18d221bc4370e71 0x125432c44ab8012 0x20c45d68821104a 0x12fa269c829106a) (w 0xe4413688f1067a 0x9b660b86190432 0x12ec44a85f10785 0x10042f9845f04da))) (q (q (w 0x10741f8861f1276 0x11642558c170b0e 0x2c7a136c2190c32 0x125421b856310fe) (w 0x299407083c30aea 0x2fbc0a183cb07b6 0x150c13687910976 0x16442c3841d07e2)) (q (w 0x116460b86190432 0x187c49d84ab08a2 0x8fc3f0868484db 0x1aac24a853f0a22) (w 0xfc453284dd0786 0x12ec1d983d101c2 0xe440a185cb11de 0x16442f98bef06d6))))))) (q (q (q (q (q (q (w 0x305c30c82190b2a 0x24ec255845108b2 0x15c4136433d84da 0x2f542da426d867a) (w 0xf4453285b4867b 0xe2c0a183c38796 0x9b45f7839107e3 0x186460b84590956)) (q (w 0x1cc1cd426d8432 0x1e843e9884b086f 0x202c42988450dca 0x3c00989d488a3) (w 0x41c54d44598012 0x12ee21a8ca48957 0x2dfa25fc4351009 0x4044da44eb81f2))) (q (q (w 0x66a2f9c26d0be3 0x40429e461f8202 0x3dc4c5453d84da 0x63c0cc88cc8c6b) (w 0x10d621a88088cb3 0xb44136810705d9 0x95c29f42d185aa 0x9b216ac5550766)) (q (w 0x2d9c5fc42ed95da 0x121c357891c8aab 0x15dc34e8231034a 0x25408e813f00b2) (w 0x107405489dd0bbe 0x3841eb8a4707a2 0xf2c1ed810113aa 0x300c136845905ba)))) (q (q (q (w 0x2fbc1a089cb0432 0x1a3609382808d07 0x2ae4523841d0152 0x9b422c82dd0796) (w 0x2fbc1a089cb0432 0x4fc568869c8d1f 0xe9c08589db023a 0x1a8420084bf0d1e)) (q (w 0xf6c08089d5083a 0x9b422c82dd0796 0xd044e582191806 0x1a3e341868717de) (w 0x79422e89a10f0d 0xe7408584c10476 0x38410c839f0daa 0x2a44ee8bef116a))) (q (q (w 0x15ac5788af288bb 0x275422e8687012a 0xb442b985f30d3a 0x12fc136868f1576) (w 0xb464e78bef0432 0x16ec553893f0d39 0x12ec04185110d0a 0x124c4ea83a70216)) (q (w 0x15a4343810114a2 0xf4434183db148e 0x300c35087830796 0x164420e89f905ba) (w 0x272c25f836b04da 0x2fbc1a0821908b2 0x14d41eb410b85a2 0x117618683070ad2))))) (q (q (q (q (w 0x2fbc168810b1576 0x41c4ea410b8c32 0x291a168c26d0202 0x14ea25dca7f0766) (w 0xd1458289ed0656 0xe2c136847314ca 0x2fbc10c82ed138e 0xf2c1e8853e897f)) (q (w 0x10b43ef88fc8983 0x1aac2b982570982 0x9b405485f3097e 0xbb44e3838b070a) (w 0x12fe0858bef0432 0xd740b582930aed 0x134c0a183cb07ae 0x9b425f845f112a))) (q (q (w 0x10044e3839106d6 0x12fe0858bef0432 0x145c11d822f0f2d 0xd7452686570cfa) (w 0x20b40e4845305be 0x109424a81c30ad6 0x2c1441288290db6 0x11ac0cf846d1062)) (q (w 0xbb425f88ef0832 0xe441b580a90b22 0x271c5f782190726 0x198a212c6190216) (w 0x112a25fc13d027e 0x11c41e144d393f2 0x11c40a186190787 0x2fbc1c8838b138e)))) (q (q (q (w 0x42e10c84250216 0xa9a212c30707ad 0x1fbc16e451192b2 0x15c408545359052) (w 0x2c7c67789928a77 0x178435886010b76 0x1004136853b086a 0x1a7405489dd0d42)) (q (w 0x4741444591939e 0x20c2fc816b11c2 0x38416883a704ce 0xf2c52383db14a2) (w 0x2aec12588c305ba 0x1a7429d84351596 0x16544e5845913ba 0xd0410c826d0152))) (q (q (w 0x2a630c859117de 0xb460f181db12d9 0x2a608585750151 0x51402c85bd16c5) (w 0xf5c1ae835902d6 0x27e429e83cb14ca 0xe14085826d0286 0x2a44e3838b0722)) (q (w 0x23f21accbef0432 0x5ac0b68af10196 0xb6c3d181c906ba 0xe1413682ed06b2) (w 0x14ec5f782190716 0x86422580a9138e 0x41c04e816e8153 0x2a42ba810a8433)))))) (q (q (q (q (q (w 0x2a42b6810a8153 0x1e8c4a581448153 0x29820a8c1510217 0x21f2136c0590016) (w 0x208c61c42ed8152 0x235c0f282690fd2 0x2a435c88b118ee 0x354039814886b3)) (q (w 0x2a442386e7101a 0xd761098b728293 0x212a21ac7c30f9a 0x1166422885315a2) (w 0x1ef43da8ad10f6d 0x167c2cc884c8a77 0x211c5b9880c8a7b 0x14f407f83588b23))) (q (q (w 0x298401e84590a76 0xb7c21a80ff0d1a 0x3840848a4707ae 0x1e8c0b688c10796) (w 0x4dc02c8053151a 0x15ac20081510016 0xdac08e85730ae2 0xb520a8c0a9089e)) (q (w 0xf6c1eb84810212 0x12ec2dc85690016 0xb742c4810b0796 0x544238845d13f2) (w 0x15cc2b5844f0682 0x1acc54889168217 0x65426041518212 0x1e8c080810715ce)))) (q (q (q (w 0xd66085856b02d2 0x1174327849f0cf5 0x23f44eb8a051952 0x66c34c88e713a2) (w 0x41c3528199031e 0x113c0b4836b0202 0x5441ac841b083e 0x42c2b985710ad6)) (q (w 0x1ddc5b941518152 0x13042408caa86b3 0xf2c52383d704ae 0x5a43d183a70212) (w 0x15ac546844f13be 0x276c00585730ae2 0x275a22cc10b02a2 0x1dec420449f975e))) (q (q (w 0x260c3de459590b6 0x14f46668d270b2a 0x236466e8cca8b2b 0x23e42ca81490442) (w 0x21bc46b865b0d02 0x114429e86b90b2e 0x1174054878b17fa 0xf5c1d485390912)) (q (w 0xe9c17c830d060e 0xdac0708109093e 0x113c0b485df00d2 0x116420d8af1083e) (w 0x1004085815113b6 0x42e2b985710ad6 0xf7a0a8cba50a3d 0x29ea015c02b004e))))) (q (q (q (q (w 0x2832228c4dd0b36 0x1d2222cc12f02ba 0x1cf43a3870f08a2 0x16643bb44518152) (w 0x1d3460a853996e6 0x3fc2b8873d0e8e 0x2ffc40645958152 0x212a2dcc74f108e)) (q (w 0xfc2f9c5990b36 0xd5440245f98152 0x11642ea81e50c5a 0x15ac3c781c10a26) (w 0xe8c1b585730ae2 0x121c26041c18152 0x186657380a5045e 0x95c26084870c55))) (q (q (w 0x7043c586190016 0x291c4ef82db1806 0x15cc46383db01c2 0xf5c16f8a8d0746) (w 0x113c2b587a30796 0x19a216dc0a90216 0x9ec26084811962 0xb6c08980f504ae)) (q (w 0xf6c523810b0ae6 0x113c1d183cb07ae 0xb6e2b587a3151a 0x1a403f822d0f15) (w 0x201a30cc0a906aa 0x186432bc6c30b36 0x17540ec89090c5a 0x114450684590ba6)))) (q (q (q (w 0x234439345b98b72 0x1bea2eac0a90e3a 0x5c468887051516 0x195a30cc0a908a2) (w 0x195e05485f30d6e 0x1a403f822f0f15 0x9c40b246838152 0x130424386570d06)) (q (w 0x175430c80f504ae 0x3842dc88c70be6 0x10042b5857305be 0x2a42b88451025e) (w 0xb5406684c084e3 0xf5c2b985690902 0x1642066c3cb07b6 0x211c4068ce30426))) (q (q (w 0x15c420082db04e2 0xf6c227836b0216 0x291c06683d705be 0x1e8c2c48a8d0796) (w 0x48421a40cd8ad6 0x23da109c7390e32 0x70422c878b03b2 0xdac10980ff0b2a)) (q (w 0x70605485710ae6 0x20346718a710dcd 0x12ec08981c10e9e 0x84c07f856b0746) (w 0x7062b8857306d6 0x186438e835d0e4d 0x3444228859b025e 0x3f40e085b91a4a))))))))) (q (q (q (q (q (q (q (q (w 0xb7c0708213019a 0xf2c52383d707b6 0x2a3422787a306d6 0x15cc2b8856b0802) (w 0x4bc29c40cd8216 0x1d0c23888251062 0x100422789d71002 0x231c066841b0ae2)) (q (w 0x3f605485730216 0x20d40e0c8d313f1 0x3f6066856b01fa 0x1d1a109c0a91925) (w 0xfea138c73d0ef6 0x9c416ac0a9025e 0x17cc1d486bd0c7e 0x15c4183845d07ae))) (q (q (w 0xb6e0548573118e 0x20942cd812f06b1 0x27e429a88010e86 0x15c4200844f05b6) (w 0x231c066841f0836 0x2a407e85730216 0xd4c03886e681fb 0x18b4227836b0732)) (q (w 0xc5c09783fd0c7a 0x20d43a78847101a 0x15ac20080fd05b7 0x42c066841b0ae2) (w 0x1f240e040fd8152 0xf5c1d4877a86bb 0x1f3c2cd844f060e 0x1f343ea89f906ba)))) (q (q (q (w 0x231c07e87c90f86 0x15cc2b8856b0802 0xb5207ec0cd0216 0x2dca21aca0d0c72) (w 0x4bc18b80711672 0x20043a188250db6 0x2a41b589d70746 0x114620d8401089e)) (q (w 0xe9c22cc45d0bf1 0xe6423885f888bb 0x107c20d844f08ba 0x42c066845101fa) (w 0x15ac20082db0ae2 0x33420d810b0ae2 0x1164227410b8152 0x1f243ea89f906ba))) (q (q (w 0x15ac06680fd0216 0xa7c33f40cd8ae6 0x18dc556864881fb 0x42e0548317123e) (w 0x1cfa05ac12f0169 0xb6e67f86fd183a 0x23f21aec4611821 0x2af43b983410982)) (q (w 0x440038669001a 0x13fc58781d501fa 0x15c42b5829f175e 0x3f62b580cd0852) (w 0x107e054810b14a5 0x1e2c0348ccd0bc9 0x313c2ef8af1114a 0x2014403814d026e))))) (q (q (q (q (w 0xe6a228c0a90ffa 0x2bc436b878b00d2 0x23a409b8c4f0bbe 0xe6e0548817102a) (w 0x3661ba80d91149 0x11441cd859d14b6 0x15cc2b885f11526 0xb5222cc0a901fe)) (q (w 0x19141ed86370752 0x1674635844501c2 0x167405a445d8152 0x2a407f87fd0e7a) (w 0x1a462f878a816b 0x19b44548c810992 0x2964320863d0bb2 0x20545fd873f09ba))) (q (q (w 0x2da230c0a9102e 0x22a42138069068e 0x19041ed85d90796 0x1d245ff8a5901c2) (w 0xc5c1b58375114a 0xd1e2ce8401083e 0x1d1c420837508b9 0x116405a8461068e)) (q (w 0x10a42b985710802 0x2a4c22840b58ad6 0xd1e2b985710be2 0x1bec14f827b17ed) (w 0x1ff41a3873d02f2 0x3e40c18706868f 0x4dc62781690dc2 0x1a9c4d5441f8cc6)))) (q (q (q (w 0x1c12085c10b084f 0x5a436f80f90306 0x42c34c8137189e 0x2a4c1cd80d9083e) (w 0x3662b885730be2 0x1cfc52c8637084d 0xe6e40b881517f6 0x2a407f85450e91)) (q (w 0x42e1ba810a883f 0x107e2ce8317083e 0x1c1414f827b17e5 0xe6c20f874702f2) (w 0x100405a834701b2 0x2d62b584290ae2 0x1b9c464823b0291 0x2a4c4738c4f15e2))) (q (q (w 0x15cc2b8856b0be2 0x3642a2874e81b3 0x2134664831706ea 0x2d440e8847101a) (w 0x15c420080ff01fa 0x2a42b580cd0852 0x3f408587ce816b 0x1f143e187cd0faa)) (q (w 0x15ac20080cd016a 0x1dda05ac5730ae2 0x102066cb730152 0xc5c020c0a9024a) (w 0x166c07f86a881b3 0x2a401f40fd8152 0x2d64e380b4807f 0x17aa085c1e501b1)))))) (q (q (q (q (q (w 0x28da0a4c0a9035e 0x148428f84b509e6 0xe6e1a0877e868f 0x4bc16a88df0515) (w 0x1ff41ac8814883f 0x9f435643598152 0xe7e1cf844e884f 0x2dca228c4710b69)) (q (w 0x31ba22cc9ab11ca 0x2d443a4445d8152 0x121e29e885288c3 0x205a29ac0a914b5) (w 0x1cc00a453998f6 0x151626e89948a7b 0x28222c4c29f1849 0x320439f4591862e))) (q (q (w 0x67c2368ac48b2b 0x23fc0af45b988d6 0x36c1f345d58152 0x1cf41ba874881b7) (w 0x17ae31b8c6287cf 0x17e6405859f100d 0x1866422859f1081 0x202a31bc0691181)) (q (w 0x2ef231ec7fd0b42 0x1d2232bcc110b42 0x5233fc74d0b3e 0x168440a468382e6) (w 0xa0c3c581e51942 0x167c41c46858152 0x17cc2434687907a 0x1eec09084ae890f)))) (q (q (q (w 0x2a4385872d0e9a 0x1b740d786cc8be7 0xbd65b082f48d1b 0x248a347c3e31345) (w 0x2a41ed83df0752 0x1a8623881c08d3b 0x1a963fe859d1019 0x64229cc5391039)) (q (w 0x6bc3db46a983ee 0x2cf440e46af9072 0x2a435c46b19992 0x1ade05488868d67) (w 0x1d1a35cc0a913fd 0x24bc5bc46c3862e 0x202a36ac0b5148e 0x26243b647359676))) (q (q (w 0x11544fc477389aa 0xa244c485e08eef 0x57e054815e8513 0x111a0b1c0a902c5) (w 0x2a422144478152 0x59605481648887 0xff23bfc0a9114d 0x2a41fd43fd8152)) (q (w 0xfe605483f887f7 0x1102222c0a90889 0x2a41ff44418152 0xd4e054835287ff) (w 0xd421aac0a906a9 0x2a41ab43518152 0x1e0e054894e86af 0x10aa3c3c0a913f9))))) (q (q (q (q (w 0x2a44fd442b8152 0x1e5e05488768f23 0x220a2fdc0a90bf5 0x2a42ee47a18152) (w 0x1f860548a2e8bbb 0x165a35ec0a90d79 0x2a455845978152 0x20d60548a3c9003)) (q (w 0x1d8242cc0a911e5 0x2a453747618152 0xf6054803c90b7 0x2a2242ec0a91111) (w 0x2a43ce48638152 0x13a605484e88f3b 0x2b52433c0a91121 0x2a4257486d8152))) (q (q (w 0x21de05488d4895f 0x1e2a43dc0a91465 0x2a455b478b8152 0x21fe0548a3a90fb) (w 0x3082441c0a917d5 0x2a460448878152 0x22460548c529113 0x2662261c0a90985)) (q (w 0x2a463248938152 0x229e0548c74912b 0x2412461c0a91601 0x2a410d48c98152) (w 0x23460548c9c8437 0x29aa458c0a91161 0x2a42e348d58152 0x198605486608b8f)))) (q (q (q (w 0x33da3b5c0a90ed5 0x2a42e748d98152 0x228e05488a28b9f 0x144a472c0a9185d) (w 0x2a467c45138152 0x37605480dc91e7 0x221247bc0a912c1 0x2a467348858152)) (q (w 0x23fe0548c8a91fb 0x1af2036c0a900d9 0x265c42840a99932 0x24162d1859d1092) (w 0x20b443c882d0965 0x2b3436a44b38fe6 0x1fcc4168449159e 0xf2224c8bd0966))) (q (q (w 0x22f44c244b3845a 0x9f45928647073a 0x1fcc416844913ae 0x11262068040873b) (w 0x21e623889c7155d 0xb4c16789a70975 0x2d225dc39d10f2 0xe761ce84bb117a)) (q (w 0x236a014c0290385 0x31b411644bb84fa 0x283460c48798456 0x166c2f6490782be) (w 0x247613e89179952 0xd12490c07102c5 0x1bb41aa49238056 0x24a61e68a508ddb))))))) (q (q (q (q (q (q (w 0x1dda031c06302a5 0x18723bbc7f3105a 0x194a498c3e507d6 0x5b449dc1070202) (w 0x18c4348493f95e2 0x21da1d8c54f0762 0x268a2a7c31703ca 0xcdc28a4631877a)) (q (w 0xdec322867d088a 0xdb420284448a2b 0xefc06186128d23 0x5a409a86528187) (w 0x2240418652877f 0x253e07c87089283 0x258662786e30306 0x3de07b80f30ca5))) (q (q (w 0x60c3718941127d 0x4044b080f70e12 0x1cac0bf894e927f 0x9ec592493f927e) (w 0x1cac4b0c29f129f 0x5e40ba870912ff 0x25fa49fc93f0e96 0x5a43a5897f82ea)) (q (w 0x180c33b4985927e 0xf0421885850446 0x1a9c18a83171872 0x21fc217864d0bde) (w 0x1ae443187b91162 0xfc35e85dd05da 0x9fc4288933109e 0x1fc441582010542)))) (q (q (q (w 0x3fc3cf843b0efa 0x4f43e8894f0812 0x2dfc04889411012 0x258439581810dc6) (w 0x25fc3a5816d00d2 0x180e49f8985023a 0x5a409a894102d9 0x5fc3a586e30e56)) (q (w 0x180c38481790306 0x17642ee4603927e 0x316249fc1650cef 0x180c40c87f3105a) (w 0x25fe13e8b2492c3 0x1ddc5da4985853e 0x1084428859b1636 0x1ddc11e8bc28eef))) (q (q (w 0x19f43538985109e 0x1b8c3be87f105da 0x20b44fc82f90802 0x1084428859b0fe6) (w 0x8f640486031032 0xaa43bbc277007d 0x166c11e80ff0fa2 0x704428838b1092)) (q (w 0x112c227842113f2 0x20643f9882d12c2 0xaa43e8423d8c06 0x9741d8496181fe) (w 0x1e743b68583018a 0xec42ba87d08763 0x16ec35389ab1086 0x1af42ee82ed0c7e))))) (q (q (q (q (w 0xeec2ae827712c2 0x1fcc1cc844b0802 0x8f4395817d0dc6 0x180c40c882d0e12) (w 0x90410d84688763 0x99c13483550fa2 0xf5c07082df0aea 0x1a9c4d58843112e)) (q (w 0xbb431786010cfa 0x1ee44b086bd0bba 0xf2c1d8884f007e 0x1df43f8844b0802) (w 0xe641dd836b1012 0x1cac0be86e30fe6 0x180c40c8709047a 0x180c40c844f105a))) (q (q (w 0xec622788188437 0x20b464184698c06 0x1b8c30188190fe6 0x1c2411e872b02fa) (w 0x214210dc21b10a2 0x1fcc416859b190a 0x86a4c2c6031032 0x180c40c898518ae)) (q (w 0x8f4395817d0dc6 0xe8c227421b8e12 0x1b8c10d8849130b 0x1c2411e872b02fa) (w 0x88a10dc6031032 0x21fc45885ef1872 0x1fc44158ba10bba 0x261e04a822c847b)))) (q (q (q (w 0x22c4300821704d1 0x261c3cf823d0bba 0x46a10bc0e101ee 0x82c10b816d0046) (w 0xa5c2cc87d1024a 0x258413f894f109e 0x1d2c13a827b0f72 0xf4c395885102e6)) (q (w 0x1b8c22589f90832 0x11a41d189d70722 0x20643f9882d11a6 0x46a10bc21b0c06) (w 0x8c064c44b0192 0x5b410d8169033a 0x206422786031032 0x253c10d80f90c06))) (q (q (w 0x30fc02f423d8436 0x8c01a86530c7e 0x50408d80d70d7a 0x1b8c1cc83d30796) (w 0x1f4412c872b02e6 0xa5c107820b053e 0x10043a587f3105a 0x213c2cf844b089e)) (q (w 0x9d413d827f129e 0x86c301881905b2 0xd611e82171092 0x1b8c0598069127d) (w 0x1f44395811f02e6 0x167c14b820f053e 0x9fc4a78119109e 0x85c424821b05b2)))))) (q (q (q (q (q (w 0xd4070823d0e96 0x17e0d6896c806b 0xc9a06bc1e51069 0x8ec43041418676) (w 0x213a10bc1551866 0xd4a10dc5a1120a 0x29b41b4423d8e66 0x2e610780b884b3)) (q (w 0xffa13ac4531089 0x1c5dd42d98c72 0x2dca193cb65001a 0x12a464d43d38c7e) (w 0x180e102828a88d3 0x215a06fc0df0235 0x15b43f5411b91a6 0x293c56d845e8c73))) (q (q (w 0x22a2430c4b50aa6 0xd4a454c12f05b2 0xf2c55c490586d6 0x26660378ab29313) (w 0x251629a894510b1 0x165a4d0c36b0a69 0x166c40649a78d02 0x14c629887e0935b)) (q (w 0xa924dac121095d 0xe5428f42a587de 0x26de241822a87df 0x8aa4dec27b1791) (w 0x16dc2cb41b5836a 0x270646984d28b6f 0x23924e4c4070885 0xb4c06f48e5862e)))) (q (q (q (w 0x272e336859681bf 0x13742cd82ed1469 0x8b4014822a939f 0x27462038b568053) (w 0xff24e9c3830889 0x18bc35e49d58812 0x16de18b85b693bb 0xffa493c9270e99)) (q (w 0xaa43d249e7862e 0x32cc57f49e981fe 0x184a4f6c223044a 0x296406083bd008a) (w 0x6431f88d10f3a 0x216435e890b1566 0x14d43c38301023e 0xdcc1b7861c8f3b))) (q (q (w 0x167420b853486df 0x275609289d486e7 0xfea4f7c54310f5 0x272c26549fb9136) (w 0x8442c784fe9397 0x163e52285dc89ff 0x1af241ac24b1069 0xce421949fd8b36)) (q (w 0x213a19cc12f0d7e 0x166c2cc8849073a 0x28061588bde93ff 0x113631689050899) (w 0x241607f80e90425 0x1e5a0a0c0570281 0x1fc1ab479786ea 0x2074591880c941f))))) (q (q (q (q (w 0x284e56986b29423 0x1d1440981790e05 0x250e4a18812942b 0x1cf43a485070e9d) (w 0x323c39f45078e8e 0x229452b8816942f 0x26c4192845e9437 0x19401d4a2b933a)) (q (w 0x2d243c940658006 0xef61de831e8f27 0x20543fe810b0e3d 0x1f12085c9510f8a) (w 0x1a1665086850b42 0x18f631e89970d49 0x1f62517c59d0e9d 0x11c463346238c46))) (q (q (w 0x6846308a0a9467 0x28ee1bc8354946b 0x24fe0aa8a01127d 0x278605089e11189) (w 0x1dda14ec29d17bd 0x9b44624a3d8b26 0x28f45eb426d8bee 0xd9a14ec29d02aa)) (q (w 0x2ef219dc3690676 0xa842fbcca90b3e 0x29062438273147b 0x201a522c77704ee) (w 0x28f424349ad935a 0x17b2526c2730eee 0x294e5de8a4f8b32 0x291413b88bd1265)))) (q (q (q (w 0x27fc42847778eee 0x2966499803e93ff 0x9cc32bc2a10cad 0x265c01f899714b7) (w 0x23ba52fca450eee 0x188c081c3910206 0x29143bb8a5f0722 0x9cc1508bf68c47)) (q (w 0x166440547778c46 0x203413b803f148b 0x344a311c6230eee 0x11bc61a4777949e) (w 0x7ee09f81fa88df 0x261a47fc2b311fd 0xabc44f41f183e2 0x261e2d189d2913f))) (q (q (w 0x28d24e4c59d1391 0x271c56f49d388d2 0x293e20680d8946b 0x14521e1c2d30785) (w 0x67403245158b46 0x1dde14d877680cb 0x2b2a523c9c7148d 0x271c5c54a5f88e2)) (q (w 0x173e15985ce94c3 0x84a159c2b30a25 0xac42ea421381fe 0x144e169892e8563) (w 0x37a2a7c0ff0a9d 0x26b468540df861e 0x1dae2cd876a8bab 0x9c236ac9c70da9)))))))) (q (q (q (q (q (q (q (w 0xaec061427197be 0x24be2388adc8187 0x1e7219ec4710679 0x120c26c479d81fe) (w 0x8b402b8b630a3a 0x15e0f9822b09e6 0x121a241c1f90459 0x167c330491d923a)) (q (w 0x52615781488cc3 0x27ba167c2cf0a25 0x168c47e45138b32 0x27be07f88a291fb) (w 0xf5a535c27b000d 0x49438f45378a6e 0x296452d803e94db 0x1cb408f87d294b3))) (q (q (w 0x296e0aa8b210b3e 0x29be372859f0dc1 0x29c637385990dc9 0xf4520899101b9) (w 0x164c034862300fe 0x278c027814494f3 0x1ddc51b82a302d6 0xe8c05b820f14a6)) (q (w 0x2de52c8a4104e6 0x188c06e8073183d 0x9cc0348a79016e 0x1cc10584b294f7) (w 0x188c53d82a114e2 0x1a453c80b70b26 0x75a05bc03f1482 0x147a0ebc20f0422)))) (q (q (q (w 0x35406c4a418422 0x293a06cc72f108e 0x166439688451302 0x1f5206cc21501b2) (w 0x13624c0c7d30b32 0x29ee1898a7996da 0x29ec11ec23d07f9 0x2a26396812514f7)) (q (w 0x2a242cc8ce314f5 0xf2c20089810416 0xe5c216894d1962 0xa5c520836b007e) (w 0x296405b829f0542 0xe5e13982110c46 0xe5c06c81b50079 0xa7c0d086230802))) (q (q (w 0x26042c982110416 0x3661508297007e 0x49467185990e59 0x296406c844a836b) (w 0x9cc529803e81b3 0x1004226439781b2 0x79414580410c12 0x15b40928bf3062e)) (q (w 0xe5c314856f166a 0x37413980b714b2 0x294a020c62301b2 0x9cc020803f0546) (w 0x167c394403f81b2 0x167c3e940418e5a 0xfc52640b78f9e 0x1cbc2cd8728807f))))) (q (q (q (q (w 0xfe13b803e81b3 0x20743e280fd15ed 0x284a06ec951102e 0x3f640988191286) (w 0x9ce6708d290df9 0x1bac39f89d90e9d 0x1bf407485fa84ef 0xfea1cbc7ad0e7e)) (q (w 0x4bc3e1444d8bd6 0x4bc4f345eb8e7a 0x7ce0f980288c47 0x296002800b0149) (w 0x14d233bc6771565 0x1cfa4a6cbd7142e 0x3a442c49d9945e 0x16da509c7ad0dfa))) (q (q (w 0x1ac43fe88150a72 0x21345c28a108a73 0x3a43c14a11901a 0x1d1454a874c945f) (w 0x1e76204879c949b 0x231a52ccc151161 0x4c462e48c7807e 0xd4c5918a568263)) (q (w 0x19be337835294af 0x20324a6c94d0e7d 0x1fc4034a7b880e 0xb7c23e4a898e92) (w 0x2a465e888509517 0x103a54ac3750f9d 0x111e221844706e2 0xba443a854b1351)))) (q (q (q (w 0x26a605a857685d3 0xf2c0a1854b11e1 0x249a2a5c2ef14ca 0x2f7c43e4a99873a) (w 0x1a9c49284c29537 0x305417687e114b2 0x2a642b9873914b3 0x10743a7840117be)) (q (w 0x14943a1873b13f2 0xbb422d4a9997c6 0x2a643a484610b36 0x1d3c2008bdf0ae2) (w 0x116e3a1873b083a 0x1cf413885270b21 0xee2293c7470b36 0x149c53283cb09be))) (q (q (w 0x1d1c3b587e10cd6 0x116c3a5840117be 0x10743a787490b36 0x1dca26fc7430e76) (w 0x1d845ed45278496 0x1a9c3a587e1124a 0x2f7c2ee85bb05da 0x10743a787490b36)) (q (w 0x27e4387845b0b23 0x137e26f87430e76 0x1d342008a9b0e95 0x1d3c26f845b159a) (w 0x137e3a1873b083a 0x1d3c2008a9b0e99 0x1d0c39d874b083a 0x2a6613d8a368ee7)))))) (q (q (q (q (q (w 0x1c3a2dac5410b69 0x1d0c39d89f90b22 0x1d1c2da876a8b23 0x10045ef87490b22) (w 0x1d0c39d841d0e9e 0x1b522c8c77309be 0x164426f85b5917a 0x137a2c8c57109bf)) (q (w 0x1a0c33a445b88b6 0x3c009873b0d07 0x1c6c63347438012 0x1b343f187b48ee7) (w 0x10723f1c7b70e2e 0x15ac4e381c910e6 0x21ce22584190342 0x1c6254dc31706a5))) (q (q (w 0x1072552c121182a 0x2ab621087230e36 0x2abe3e487c10839 0x2ac636f81730e4d) (w 0x2c7a55ac1e51161 0xfc1544ab791ae 0x23c43128366958f 0x8423c46258ede)) (q (w 0x21742048ba28043 0xbf430e48f18f0e 0xcb419a84c49597 0x2dac1a18a0a865b) (w 0x1f3422987ca866b 0x13c627887b4959f 0x129a568c1e5113d 0x178c0f646678cce)))) (q (q (q (w 0x11c171861283db 0xbec1d783ab178a 0x114c5b98357065a 0x18b418b8a9b0ef6) (w 0x1af431f85970cda 0x21fc61c88b0865b 0x184e1928a388bc7 0x127251cc34505de)) (q (w 0x269c28b449d8926 0x29364bb8a4c934f 0x2b4e370806f0e91 0xab24bdc02712f5) (w 0x167465d4ad590ea 0x2644a44adb8b42 0x11c444b844e9293 0x122c0ea88cc95bb))) (q (q (w 0x1c7c2bc8b3e95bf 0x2ba643e872c95cf 0x94c5744ae795ce 0x31f432a4ae795ce) (w 0x19560f288ad113e 0x184463e814908ad 0x8d411c85ad032e 0x115e0f28b770caa)) (q (w 0x18463a784e90e91 0x19561bc80731535 0x52456c11d117d 0x404083899b0306) (w 0xc1c29b82ea95d3 0x29fc528852105ba 0x12a42348baf066a 0x1d6c3348b1485d7))))) (q (q (q (q (w 0x2b8c01689e4866b 0xcec16e4469933a 0xb4c1d98a468677 0x10962128a468a6f) (w 0xcea528ca1d0c9d 0xfe219dc2ef160a 0xecc19d48dd91ba 0x20c0324af794ca)) (q (w 0x2bf614f801080cb 0x2c06105864710f1 0x6240c68bc50ee9 0x2c2e14b8b0e960b) (w 0x2ebc14b81d511b5 0x15e4585cb0b161b 0x16742038534962b 0xfc58084ba965b))) (q (q (w 0x7545de4b37975e 0x2cee03785ce9673 0x5ac083813f0ca5 0x7546554b3d82da) (w 0x2d1e01586529687 0x23d459e8169027e 0x18bc5188a9a9693 0x20242b789ff0d7a)) (q (w 0x194c2ba80971086 0x2cf40348b49004e 0x258601f896111ea 0x12ac6278a270ca5) (w 0x3fc56387d09693 0x26c04a865296a3 0x2d8e605884e96a7 0x21425b2c9611031)))) (q (q (q (w 0x2de62cd8b6d8ade 0x26625bec297129d 0x2d445174b8b82e6 0x28be384803f0f72) (w 0x28bc5cbc9610e95 0x7742d24ba396fa 0x88405e8017032e 0x45c134861b0bae)) (q (w 0x143c12e84a1022a 0x18041e4837f06f6 0x1e8447b85ef0b92 0x17743c3885d0bf6) (w 0x213c5d1881907da 0x2d4441587f10efa 0x2df4384803f0f72 0x23d459e40178f3e))) (q (q (w 0x261c40486e30122 0x2d4435e864d16ae 0x23d44a08b3c817b 0x186c01984a4822b) (w 0x145405788c90a2e 0x8ec1c183eb078a 0x45437140338efe 0x193434080bd0066)) (q (w 0x1af42cb82ed0b8a 0x2d4441587f10bba 0x1d2c384803f0f72 0x2d94019c55d145e) (w 0x2124517874b002e 0x23c200bc79f16fa 0x4e409f86531316 0x2d4408a816911ea))))))) (q (q (q (q (w 0x2064019884f07da 0x1d2c00b80e112c2 0x21245be8709145e 0xd44248b790f3e) (w 0x1024525872a802f 0x1a410d8035017a 0x2be2b78a908067 0x5c424803316c9)) (q (w 0x26d414c872a8067 0x1ee45a885dd0bb2 0x1c24019874b007e 0x23bc42840bd96fa) (w 0x20b410d859b1032 0x212405e81158fe6 0xcc3a5807f1012 0x214200bc79f002e))) (q (q (w 0x1f84484856f0ea2 0x20645a889a116a2 0x101c5b64033802e 0x5a019c8190066) (w 0xd40194017917a 0x3a421c4017802e 0x345413e8b628067 0x1d2c4b08299015e)) (q (w 0x5c40480350066 0xfc3dc879f16a2 0x27fa00bcb7d0e12 0x5c10d88190ade) (w 0xce0ea8c1a802f 0x20644ff82a1164a 0xa844bf40af8436 0x2bc424859f109e)))) (q (q (q (w 0x2be10d881913fe 0x474097816b0e95 0x1bc01a88a2817b 0x45e3718b510e96) (w 0x177430085e304d1 0x4d409b8b4683bb 0x774070816902da 0xfc3dc882b0fe2)) (q (w 0x9763e88b51022e 0x17bc11082850bf5 0x17c13443c98bba 0xf2411b82330bf6) (w 0x2f40b4806901c2 0x180412e811d0266 0x2d4441587f10bba 0x45c371803f0f72))) (q (q (w 0x1e7c00b87d1015e 0x40c1c8825a80bf 0x1a4111823b1092 0x178c13480e102da) (w 0x1ee43f9882b0fe2 0x1f443958125007e 0x2d442ee86010bde 0x1f4405781170dc6)) (w 0x2f602f879f002e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,657604719695413264),(11,133053457743986),(16,7261360160768999016160686343028808),(17,114910240563337),(20,1035927981598785704),(21,1171591),(25,16980517033),(26,16241279009),(27,7674750842310646415500),(29,6198790635633893277830),(30,11677450286),(31,183),(32,1117024659453255708),(33,113810125045905),(43,1085496714558021771),(47,1089966777872547954),(49,8117274542246028517515),(50,779210156911239307),(51,66498447057536491931697290),(54,12987016787981636984849),(66,129204361502859),(69,96218610016391),(70,1040445877024596103),(81,62871780463815627174445190),(82,927828394523099279),(84,4722645723640808841230),(87,16241401970),(88,932341339932188702),(90,16309264590),(91,1117024661466521658),(92,114360820310152),(94,8929237555402712940658),(97,2028471242300489109506482273075206),(99,544757393989323757898312097932),(100,1013395138578399368),(102,4722848418612610842650),(104,129206509232267),(106,9298212957725321977899),(107,4722848400468722704410),(108,1135039057962737692),(109,86321931640968),(110,76171292834328529203331168),(111,7711644332107869896850),(120,14462490561363849658374),(123,8928940288138948984946),(126,4908922549543589146268020377108518),(127,516155),(130,1396198905330753591),(133,623992510225348303166047518767),(135,9187190201017874784286),(137,711654513233231905),(138,1089984917935112305),(139,73145841906401080024457263),(141,1139543212178546882),(145,13651113095330943262770),(147,1135039612953878697),(149,14942159955973921529862),(152,282280555386451356831061598235),(160,14027415695),(161,8412728724089973891266),(164,4722830383870988599310),(166,927821796849270862),(168,8892384600202501546150),(172,30226244894692669781499910),(174,157783878352922),(175,10551816850933027127318),(176,12322934006826255638598),(177,10551816850933027094542),(178,10551816850382935736334),(194,80273610948643),(199,873790146729820294),(200,873792345753075846),(201,873796743799586950),(202,124804368777350),(203,14905419600110310195234),(204,873791246241448070),(205,873793445264703622),(209,13087637672),(213,13208413748962376736809),(218,9298275991627766390811),(219,102816082542622),(220,1121523315976298665),(222,7637740263871517638790),(223,1040455771824242862),(224,8892357587952935125149),(225,1035927981128999046),(226,1035927981531652230),(228,16242081990),(229,136355549880520),(235,1085481871016657041),(238,2596396037224834575969367095459862),(244,13355924648406880313355),(245,163425616307353245215308726278),(246,14905446625006609326090),(248,96218878566539),(249,8671005642625088069800),(250,12765628834749975322653),(253,842260551895662620),(254,1053944579064430763),(255,1053944578930204810),(260,1135043453593067613),(265,576493190044180502),(267,11142342353119804121105),(268,113810125045895),(269,133049564938337),(271,19940752691209069401735408180678549551),(275,9298276032309361516649),(276,8633913992245371199630),(286,3394561240968422703118),(296,74959267587867864047075448),(297,1843293),(298,8929260072849483382918),(299,102266796662930),(300,1053956125546889354),(303,203417369329699),(310,113811198828683),(311,114363102224523),(312,70729761217653291098980382),(313,8264852999535111446559),(314,9150638968851158327395),(315,623996741465500762888038776862),(316,1139547611030405333),(323,172627285393450),(324,37783396492987538063376410),(325,172627285327898),(326,1414162721943142426),(327,6899870500923739619462),(330,85222285762590),(334,63),(338,470970902724739800522265028960922991009798),(340,12550848575),(341,96217939026059),(342,1085496167017078982),(344,2029313002488157388822),(345,86445058939785592957034518),(346,80273610948675),(356,14794739153262386675778),(359,126458669998286),(360,2028404386284037923464322595749894),(362,1558296054108479519),(364,157785422118938),(365,1008893188151312417),(368,132506990739537),(370,1468216364308684806),(371,1468229558448218118),(372,72846193301955953278075019),(373,136905507086567),(374,27717009470),(378,15503581319),(379,1058460275534192779),(385,10671538203),(389,10201776265),(392,1085459878837821574),(396,15503450247),(399,262473514573395310948597170186),(400,1058459725644046478),(403,8670996642022903054478),(404,128656552321162),(405,1026942225236975816),(406,174243681686432774924282362026492493578254),(407,1630361895557636173),(410,9187564043226448232616),(412,34397790624978191144793119549366198294),(413,69823288434587174737920102),(414,76171514204273412019036360),(418,1040445326396309638),(419,9187564045424129196062),(424,1504246261309063238),(425,1504246261309063182),(426,1504246261309030414),(427,1504245711217672206),(428,579423645832091459789945028634),(429,104580717400720310513418266),(430,8264916056526427529247),(431,172635338530845),(439,123314603015258981840576578),(441,4612122911575868964893),(452,70729872118832601561677962),(454,132505044328590),(455,8412670175645416308881),(459,554652149554498573593022545970),(460,8412728724089973784721),(461,16175046861),(462,136905372737650),(463,15101141137),(464,13355960682153647923242),(466,1008923428546789520),(472,133054866538592),(476,133055135768722),(478,2150183032896596138257680794451978),(479,73145878858448118838509682),(481,1121528263443390671),(486,138554908754131),(489,1932103070188691482),(496,136899802144798),(499,8855364983771751915550),(503,132506990534801),(504,616566683526024983688022450370),(508,190221686292554),(509,190221686292506),(510,190221686226970),(511,190221015138330),(519,123315045737123898500644930),(520,123314123386407213708361757),(522,309517351501884564472477229070),(526,9335079445721964413122),(527,414376249654591519),(529,9335079443521531822237),(530,126457931768014),(531,136904231329888),(532,138553499295900),(533,12987016787981636993041),(535,68727262158910),(536,12987052816778924777545),(537,2596388617443280787467614304813078),(538,3394570237169742635030),(539,37783101309046414865981457),(543,1058459725174284427),(544,12987084341976316444752),(545,12987084341976316444704),(546,12987084341976316379168),(547,67797767510161627584789409332214644768),(548,562990639311306781),(550,34155733486839824835149850),(552,1121530463741853896),(554,16242237641),(555,18180337976085584042765346105809986261731377621192816791379986),(556,4612194984015327518746),(557,1013431425616298014),(558,27717009467),(559,16242262243),(560,8855491084563197567006),(564,1040455772629549230),(567,15906201768),(568,2040037),(570,114363101986891),(575,1010267275345448851108805279782),(577,129205167054990),(579,138555110064257),(587,921139219441970303187357958226),(590,1612416773058781282),(591,1085491219483205826),(593,13282160193960348811304),(595,13282196226605859799080),(597,10671497351),(599,10551785325185745502233),(600,76171514199766513991082155),(601,93468018327598),(603,1080992019110232232),(604,1117020816129196200),(605,136904499912876),(607,8855279415932480438384),(608,1094498969097773234),(609,940939006663215166000059473946),(615,92369581219870),(617,1026944423521960093),(618,1711436585998639133),(619,129206240796814),(623,8929237563101039280158),(627,10671472775),(628,4612194984016132833342),(629,96217938993297),(630,4103505916690493054526937070523963172245274690),(631,13429788193594314162220),(632,8634112154473641828406),(634,1228871),(635,1080987619453108368),(636,9187564032779745771693),(637,1135039063399415980),(638,1080994218401956011),(639,15906717917),(640,1135039063399170220),(643,7464550728467797728603775821422622),(648,9298276008123998371992),(649,4612231017211466842174),(650,15200626076826045120544),(653,111611101692043),(659,4612231017208178204701),(661,108203104070562660382826534),(664,4722888963653842223154),(666,4722803382616404246560),(667,133606099558606),(668,623994323983093682368382746666),(669,5111761502067953406028900836171802),(670,44131105699797614385815567),(674,109412398870107954765848623),(677,69823878811473872481173643),(678,16309198998),(679,32341717509559933328547854),(680,623996742093032377856596467912),(681,139104933011688),(682,623997044324487282064853745838),(683,12215238719),(684,9298249016208954138736),(685,138555110105300),(690,113810125013137),(691,1026916933583356043),(703,13651153627726985224245),(707,16242041033),(708,126455112769638),(711,4722645736286467702806),(712,8670983146069105557534),(714,708169408146739452767197585440),(715,28455206974),(722,14351864145614343323654),(723,2941243),(724,14499438098204019736582),(725,14647012050793696149510),(726,14315123789751604543522),(727,14942159955973048975366),(728,15089733908562725388294),(729,15089887040847405711394),(730,1085493969134788808),(731,4722852930458575421482),(732,127008962429102),(733,3547451),(734,138554573168849),(736,262473514573408822846990909467),(739,576523978181894170),(741,73450656270311162935525526),(742,3514653),(743,14206428078128464511811598),(744,3383583),(746,114857251103395488465649742),(747,14315123807345938333762),(748,3547423),(749,702640713217318928),(750,28992077886),(751,96217939001483),(752,1711436585998639196),(754,309519165923712734181814820878),(757,927843788423544859),(758,138550009200764),(759,3547439),(760,16308756627),(761,86447346507248549999345784),(762,1080987619452698768),(763,1117024660527317121),(764,1117024662808698958),(765,576494840855281686),(768,3547447),(769,1414190210337841178),(770,2744635),(774,13208332681418425950255),(775,80273610948709),(776,623994321178661605931961794590),(777,1058459725174530187),(778,3187015),(779,14647165200672710262850),(780,1117024664687747178),(782,15052993570294320398402),(783,7158115910756150100102),(785,12765628829252417183775),(786,1040445877025030338),(787,262466865186225991416331452422),(788,94569275555868),(789,11745411211),(790,3481935),(791,3514703),(792,34458075608697675058839570),(794,113810125037703),(795,10671562767),(796,16980140138),(797,3039579),(798,1085490669324083278),(799,3514715),(801,711649014735487006),(803,136905372786861),(804,1504261104783188038),(805,106696890622551815101317200),(806,3514721),(807,1035908187906162790),(809,1089951383434608754),(810,12322934006825047416849),(811,1139547060200341633),(812,614090803558139176332473483398),(813,3449191),(814,16174940265),(816,544997684231733310),(817,1080944184179867760),(819,15053083657681976754216),(820,15235121320),(821,3416427),(822,3481963),(823,1634850650502807566),(826,702641815480746012),(827,4722645723640808816654),(828,307042983687456028022492430370),(829,1116972981198831736),(831,1117024659587473438),(833,47153494062834282639138847),(834,74962034901242087692312619),(835,1117024664419311718),(836,3416435),(837,3449203),(838,8486322008206566809616),(839,2454453842597533747582325095989266),(840,12987084341975443939360),(843,8634112112688173015079),(844,1053922586415644778),(846,675590526942658574),(847,1666466560019808338),(848,9187564039927443767453),(849,1414189110826229786),(850,1135030265225158734),(852,7158178969948368552070),(853,15705358563),(854,123156577886304),(855,8855473083357954695207),(856,138554573062273),(857,28186771518),(858,13318999609771288756258),(859,5030631855189759344536764891512864),(860,576511335341735962),(861,136355079839911),(862,28723642430),(863,3394534208372723671062),(865,1053929179525505054),(868,563003285641347104),(869,113812742332555),(874,126458669940936),(886,1504246261308645390),(887,684627416971264024),(905,4612122911575868964895),(906,11745353863),(921,2842959),(922,9298276038911934242894),(929,878288799226003489),(937,114852565094406983399596124),(939,10268131382),(941,125355869667495),(942,113812742193227),(943,623996742093032377856596476104),(944,940939013525417482116043071517),(946,8633787858466026315806),(948,123156577615968),(949,4612208498113751253054),(950,172627285393437),(951,13960339591),(953,8412728724086416613404),(955,1116995523469181057),(957,4722848418612812308542),(961,4722645723640808783886),(963,4722803382616941117472),(964,126456052375686),(965,12483674158),(967,8892344068353730928655),(968,563016481593032766),(969,8264925057129149480993),(970,132506990731433),(971,36574175471427284128497689),(972,128656753631382),(973,127007485812883),(974,2596396046594157251923786997162013),(976,576527280542253118),(977,138553566331036),(1007,113810125070475),(1008,27918336062),(1009,4868357715826667284894399139856415),(1024,100957333674368742474727496),(1047,111611101716619),(1050,4722884429266077171738),(1066,8855446057364291846193),(1067,1139536065151434946),(1068,4722645723640808816662),(1069,12323141198251194712143),(1070,4722803380417380991008),(1071,8412728728488221728962),(1072,1139547611097522345),(1073,4722780854721253335069),(1074,2941231),(1075,38689869460746876463071270),(1076,9150621011629736509529),(1077,9150666047626010296409),(1078,4722888963654916128830),(1079,3449209),(1080,1008908577555079195),(1081,16980385965),(1082,8892357580805304344770),(1083,198094285300995605387404460046),(1084,1049465169229766826),(1085,4722929496601989447742),(1086,563016481593065534),(1087,70372704010266),(1088,4169401060405654708286),(1089,10551803352778528759833),(1090,4868288383326301830103629057163326),(1091,12987052816778924785689),(1092,4464548965584470523936),(1093,15100256337),(1094,116009685147786),(1095,3481959),(1096,4612194984015730008106),(1097,576519580135342127),(1098,2176904968926251892750),(1099,1026944424125579409),(1100,265742617940377626),(1101,1228883),(1102,68916594069877852527411339),(1103,11142297321521979711530),(1104,1080949679992873053),(1105,4722645738484282941454),(1106,1080977169931051089),(1107,4722803376017924947997),(1108,3025599326898532638734),(1109,9150666050929376960608),(1110,10671562779),(1111,100615985512590),(1112,70372703944730),(1113,1711436585998581813),(1114,14027399318),(1115,72846193301955953345216706),(1116,10551974489564368805902),(1117,10537107514),(1118,16175079631),(1119,10671571097),(1120,10671562894),(1121,4722645732437975711782),(1122,113811198828698),(1123,12483543103),(1124,4722830383871055749134),(1125,1035927981598785695),(1126,9150666051479267508390),(1127,86871955701790),(1128,4722803374368858832922),(1129,16175079625),(1130,38688541092472550863323153),(1131,3449143),(1132,708163969013848113975946240032),(1133,125356071026856),(1134,194069976989770),(1135,2842939),(1136,3416379),(1137,2580767),(1138,12322906979729724809230),(1139,1134987379708313724),(1140,1008886590141939808),(1141,837749804301860922),(1142,6862904954082770862138),(1143,1139536065151492290),(1145,7140032177226189380179675566579744),(1146,12550660243),(1147,576527279736946750),(1148,3481903),(1149,67705712620638843091812430),(1150,4169401058206027333664),(1151,10551893420373096783894),(1152,819735405792378934),(1153,1058459725174399115),(1154,4722632225486377574425),(1155,86445058993837034822688790),(1156,3416445),(1157,3514655),(1158,614085966194320428728758779936),(1159,113812004135051),(1160,113811198918815),(1161,87421510426771),(1162,133055739748507),(1163,1135039059036799105),(1164,1597590),(1165,13651108582383788974135),(1166,138554572636289),(1167,3383631),(1168,86441110967250403264217105),(1169,1040445326396350602),(1170,3416411),(1171,1135043456143466526),(1172,9298280542513911357651),(1173,114363102470286),(1174,9298172437973059895374),(1175,76171514204273412018962632),(1176,123314123386405014953541657),(1177,138555109933185),(1178,136355549806721),(1179,1117015865105063990),(1180,1711436585461702685),(1181,1089958531132637298),(1182,13208413754460270542886),(1183,4722614197893325832206),(1185,8634112177563386011744),(1186,4543646027199252002509706160758806),(1187,1117019166458519654),(1188,113812004266123),(1189,14295490707),(1190,623989486361056559728456630302),(1191,133052450938994),(1192,138553498763357),(1193,1085491219147604166),(1194,109415461452963107158966287),(1195,1053956675907190982),(1196,136351657074840),(1197,824246152782233734),(1198,16174129257),(1199,1135039612953395369),(1201,11585037195888675905567),(1202,1135037413930401964),(1203,12550791337),(1204,11474154062865580212238),(1205,8634085135073625366571),(1206,2028404386284037923462673126735878),(1207,2089335797133173826439968242941962),(1208,2170465435547780508135207559380998),(1209,6862832853051513225232),(1210,1693419988130209817),(1211,9298275992726473170974),(1212,91277847263391892178780174),(1213,114363102060679),(1214,13651153631026661179442),(1216,1135043458022514746),(1217,11437445230550092996630),(1218,16175079569),(1219,12987016787981905428497),(1220,121510330359961),(1221,113810125013127),(1222,14020088509751603503133),(1223,8264857500385557954656),(1224,11745468558),(1225,1414193508872806426),(1226,13355929156954645553199),(1227,16980582641),(1228,86440483710397902728937489),(1229,87421308977176),(1230,127008761307302),(1231,132506722107501),(1233,34458075586179676921987090),(1234,9298086821201158496334),(1235,4722875446807511941168),(1236,1135035763790561466),(1237,1711436585461702748),(1238,1135039061318180942),(1239,13577366650333239574576),(1240,127007486197902),(1241,936862535503962271),(1243,1049465722005479594),(1244,1368199),(1245,132506990682319),(1246,125356876357785),(1247,1135044011537080521),(1248,1085492869622939805),(1249,10671538323),(1250,74960116147105199498666038),(1251,195),(1252,1585335794821431328),(1253,4722848421910810181674),(1254,936836143399403659),(1255,563013732679901246),(1256,12987070839973862826016),(1257,9187573055923462873261),(1258,1558298802350678045),(1259,8892357587952331268290),(1260,1135030262003933214),(1261,87421510361227),(1262,22482518078),(1263,1843405),(1264,113811198828691),(1265,10671513742),(1266,13892763783),(1267,1558304300445851674),(1268,12214329398),(1269,932353984919879819),(1270,6125881982250684735367682497757198),(1271,576493190044180494),(1272,6715263390866586460175),(1273,6715398548333900587023),(1274,837755303000948879),(1275,133056142303399),(1276,8412728729037172129949),(1277,190225578688538),(1278,235303877877822),(1279,1135040162104877170),(1280,10603716663),(1281,563003285238792254),(1282,127007620407462),(1283,100067102228534),(1284,13356005721448725102666),(1285,136905372786896),(1286,1288061931168718870),(1287,12322780866295170981919),(1288,827020117424760866123138695182),(1289,4543710407336177997602677089099802),(1290,8486511167094544711713),(1291,1135030262003638302),(1292,1558314197057093658),(1293,1080987069696835665),(1294,114363102093451),(1295,38689205310397982976507930),(1296,109960827576454),(1297,13577312604388663763017),(1298,13577312604388730871887),(1299,10671595667),(1300,12987052816778052313120),(1301,8929264576999940276363),(1302,13651153631026661310546),(1304,1843281),(1305,1121520016502046865),(1306,13288923274),(1307,94569275572254),(1308,8671010159969885872262),(1309,12322933991431280402446),(1310,1139547061274083457),(1311,1720455),(1312,16174940333),(1313,932356186828890247),(1314,1117005965943611470),(1315,126457931743432),(1316,129204831092790),(1318,7626810007714714941082748454838302),(1319,4612167947022185611293),(1320,69520909405706185534914662),(1321,1135043457083310209),(1322,16174129233),(1323,827011653689239581708784320526),(1324,391236205244074629059049930811),(1325,74962256091017690671734811),(1326,7302553858654636807934968194465862),(1327,1135044011537268957),(1328,128108541395150),(1329,1117025214578606253),(1330,15503868111),(1331,136900741677086),(1332,10671538315),(1333,125355869544583),(1334,1008892084880891931),(1335,1117024658647949328),(1336,1135043455203942416),(1337,14295441555),(1338,15101239453),(1339,10551803339583986515985),(1340,71335294376443485661773994),(1341,1135020362305347662),(1342,4722722293080878473238),(1343,1121529914053157077),(1344,8117274542246028501131),(1345,990879339733221515),(1346,62266542682662579257655440),(1347,100066833702966),(1348,8855364983772758269967),(1349,1612398074985766950),(1350,138553297805468),(1351,1049465169229701254),(1352,1135040157474242653),(1353,1302663),(1354,8855274878243026100282),(1355,132502896607400),(1356,94568604442654),(1357,1504261104783187982),(1358,127005338452137),(1359,102816552386614),(1360,10671472663),(1361,132506923630765),(1362,837756402578743323),(1363,1414189110826229789),(1364,11543978038),(1365,680007),(1366,1139534415615557660),(1367,9335065932722649645114),(1368,8633778867209890963487),(1369,10551816850933027127310),(1370,576519580135317530),(1371,1896078669001449494),(1372,14094164121),(1373,16242057417),(1374,16175169737),(1375,1008893188419747873),(1376,679959),(1377,10671570959),(1378,8560329705972183711912),(1379,1531967),(1380,8892357580805304238225),(1381,123314123350373469155549250),(1382,76171514204273961842016477),(1383,8634112156672665083962),(1384,91277847448039477437923375),(1385,8855148803294063091727),(1386,72846414734945181012377794),(1387,1612416766616059942),(1388,13208990287230585585702),(1389,1053913238821748833),(1390,136904298381457),(1391,1117024664487215270),(1392,136904902541418),(1393,8523413689381267292294),(1394,559611466383555490753245397094),(1395,9150287690829002162204),(1396,5866744738157469376545),(1397,579425458483194356600140841094),(1398,13892837511),(1399,14020102025498824892461),(1400,87421711663243),(1401,138553566240924),(1402,69518621698681120282239015),(1403,73450766869705863225000038),(1404,123152953589856),(1405,100615985537169),(1406,125355601141907),(1407,8855274904080005603375),(1408,9187564044322872877229),(1409,1396179110363324454),(1410,199027308748835),(1411,15503843478),(1412,127558852665510),(1413,1135039612953518255),(1414,132506789044399),(1415,1135039612953886892),(1416,113808983597131),(1417,8486511180284925698087),(1418,1085496165607530621),(1419,8412728729037641891997),(1420,927828394320977935),(1421,111225898279992691517685777),(1422,1094503917638443174),(1423,1396179110363324438),(1424,8855274911783164182555),(1425,12322934001327489499150),(1426,133052451061874),(1427,128655344132262),(1428,16174530623),(1429,11745444009),(1430,563003285104476192),(1431,837769597793140799),(1432,1008908581582118970),(1433,96217938993287),(1434,102266125484090),(1435,136905372803247),(1436,136355079618680),(1437,14206428078128464511811601),(1439,138548934877277),(1440,8264857502583775559738),(1441,138554640253097),(1442,9298248963432396005392),(1444,1089958531535347826),(1445,10403102867),(1446,1693419988130340967),(1447,9150287705671201398812),(1448,16241279039),(1449,8929012349031186292850),(1450,932325396946477086),(1451,12987016787981905813536),(1452,11745468582),(1453,1302675),(1454,91819892392071),(1455,1044962120163614886),(1456,11745288327),(1459,1135044011470176425),(1460,128655344132265),(1461,136905372827879),(1462,133053457334386),(1463,11745443855),(1464,1896078671618916402),(1465,1558304301116940314),(1466,1414189110826254383),(1467,109412398870107956040917039),(1469,13355929156955920621615),(1471,96217938968721),(1472,1117025214175486120),(1473,1080981022584717456),(1474,1135035757279961163),(1475,5829855740962542395422),(1476,1558298802887548957),(1477,86440483710397352838905873),(1478,129203220398110),(1479,1582191371073917348503010435743750),(1480,102816082550923),(1481,8855364996965891448886),(1482,7600878300365559554063),(1483,1089994817432076318),(1484,9298167906338033598497),(1485,13208386729564038815782),(1486,102265051635847),(1487,128106460790951),(1488,8929151952371149299727),(1492,76171477306278366437277864),(1493,11745214503),(1494,1135043461781430389),(1495,1974501),(1496,9150634513636217184415),(1499,1878069771674411100),(1500,37783101309056312685486112),(1502,136350985945208),(1503,16309338339),(1506,1630361895557521450),(1507,824254949747802251),(1508,125356876357800),(1509,9298276038909652959349),(1513,9150404784419448447030),(1516,1012654900665982928595003260938),(1518,1558304300445458443),(1520,8855148803289835233310),(1522,86869069873182),(1523,208915598835809),(1524,100065759191064),(1526,83570534989848),(1528,94569275523096),(1529,128654404550762),(1530,125355869692072),(1531,113261241761870),(1532,75264524642109965081100456),(1533,1008919573410086987),(1536,11744403495),(1537,1026942224767189127),(1538,12987070839973862440977),(1539,8633913996085943459883),(1543,8264843986837359870045),(1544,123156846411872),(1545,702645114417979425),(1546,86871888060443),(1549,16980517096),(1551,94569275457552),(1554,126455381295206),(1555,9150620988537844391975),(1556,13651108582381641228307),(1557,132506722099345),(1560,10671571079),(1563,1067467472507117710),(1565,122408351372412926619615298),(1566,932347937874485393),(1568,87421711753363),(1569,96217939001489),(1570,129204361478283),(1571,102816082436235),(1572,1914089222441812010),(1574,113811198918795),(1575,87421711687819),(1576,1522279352187379730),(1578,132506990682257),(1579,15101190289),(1580,1026944423119003793),(1581,11437733509854981972018),(1583,11745214507),(1588,117570471175457090184601610),(1589,37782510891627869292978198),(1592,11745443879),(1593,91279765927437541271003163),(1596,190769227251738),(1598,122406174417886809864421391),(1599,1053944579131539622),(1600,10551893426971173191711),(1602,1139536065151385745),(1603,136905372598441),(1604,1121528812259319953),(1606,1134986277444886544),(1607,1134993974026280990),(1608,1080949679992332315),(1611,1053921482944110608),(1615,837769589873172507),(1616,9150639005139001606187),(1617,995412625906122888),(1620,131952939434096),(1621,138554640253160),(1622,1135035756072149085),(1623,14942159969718018203654),(1624,16175136941),(1626,6862891410292029530143),(1627,108203104088588605979025455),(1632,931005871798895159291025457210),(1633,7600896314764337471503),(1634,67705712670180088998838368),(1635,125355601141899),(1637,8855491099955487432747),(1640,8929151952371149709393),(1641,86445058993837034822688782),(1642,1751962932847730706),(1648,711654513232846881),(1653,1135009369000501275),(1654,9150422813660022513722),(1657,6346436651865592307745),(1664,9298240005716868702286),(1666,9297843639464321851425),(1668,8855139800492855271457),(1671,9297870667660967288857),(1672,8855148809893817745441),(1673,136351992578168),(1678,1035913683047768091),(1681,8634125667475574325417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f40ee80e11509 0x45c02f872b024a 0x1ee45a8882b0fe2 0x5c05787d1007e) (w 0x3ac4b6405f8f3e 0x2c944a781c70e12 0xfc3dc882b0fe2 0x18466a85be817b)) (q (w 0x52c2c183c1062a 0x214454886b910c6 0x78c0ed80bd0542 0x51405d88b110fe) (w 0x3840b4816d00a6 0x242435e85cd0156 0x1cac0928b510fc2 0x1fc40ee80350fa2))) (q (q (w 0xfc3dc8b511056 0x1863e8872b024a 0x1d2c05ec0351901 0x1af448587d100c2) (w 0x1fcc4168c5916a2 0x18462b880880c3 0x2bc00b879f00be 0x1864ea872a80bf)) (q (w 0x253c55a829f0c4e 0x2d4435e863f0efa 0x6403a80ed0e12 0x228c42c890511a2) (w 0xfc3dc8b51006a 0x2064057879f025e 0x5c3e8874b00be 0x79418083bc8207)))) (q (q (q (w 0x234435c886303c6 0x10240a485350f0e 0x31043cd872b1076 0x25c0b48653023a) (w 0x230431a80f900d2 0xfc3dc8b511056 0x27ea08bc809006a 0x289c080872b024a)) (q (w 0xdac17b876f0ca6 0x15b442884070a6a 0x2d4435e863f006a 0x76e2b688508297) (w 0x52e404814b1085 0x234406b82491345 0x18fc41581251712 0x2c92119cb510d7a))) (q (q (w 0x9f4119872b053e 0xfb41f583e5109e 0xd4384803f0f72 0x1024151872a8467) (w 0x8cc364878710a2 0x45c01a8b510296 0x5c3e8879f0206 0x40e02f8819015e)) (q (w 0x2e243c383710c61 0x18fc4158409114e 0x2d4435e864d0d22 0x101c0ed8842822f) (w 0x33445d085351536 0x1af431783491692 0x7720a5c03516a2 0x4945c481170182))))) (q (q (q (q (w 0x1fc401a814b0e56 0x18fc01f87b91056 0x1f4208bcb510d7a 0x1af44858017017a) (w 0x2d44057879f0206 0x2f408b874a817b 0x2bc02f88190206 0x5e00b87d10f3e)) (q (w 0x165c3c1866d12a9 0x2be07488fe80bf 0x217420183710c39 0x193434889310f0e) (w 0xbbc41d40bd8d7a 0x216406083fe8207 0x45e35e863f0252 0xefa0a5c3131431))) (q (q (w 0x5c59982ab01ee 0x8ce4a4801681ef 0x8de49d8b91002d 0x1b8a12dc40710a1) (w 0x8cc40488d5188e 0x86c070803516a2 0x8ce00b82370e96 0x5c5a88b6f0f05)) (q (w 0xc5610d825d81c2 0xc4c27186311405 0x210c415836500be 0xc041b5878300d2) (w 0x86c5a886c90e26 0x18c43bd405f806a 0xc0402f88090d22 0x20ac38986c9080e)))) (q (q (q (w 0x2d4417686451086 0xc540ec80350436 0x38411986530176 0x2db401a82370e96) (w 0x17e2ba801716c2 0x15bc4ff825d172d 0xa4402f8819006a 0x2ee080874a80bf)) (q (w 0xd941898c5f0991 0x8ce00b86e30126 0x8de10d89ff1031 0x22c212ec37506e5) (w 0xa218ac579046e 0x5c153819d0416 0x67469143bd807e 0xefc1508b24877f))) (q (q (w 0x2144141856d1836 0x22c21dfc017062a 0x4561df8849022a 0x7640fc83150fa1) (w 0x45c2d84315802e 0xc5c54d807700f6 0x192456585970c5a 0x9621e0c5970c5a)) (q (w 0x216a02ec36900ba 0x2d4c40481350202 0x1a4451874b1222 0xd400b8b51045a) (w 0x101c0ed41358436 0x86c01a8b510a6a 0x4bc0ec811483b7 0x1cac2cb862d026a)))))) (q (q (q (q (q (w 0xd45a885350812 0x15bc3e843c98436 0x1df41e088090792 0x21741e2882b0fe2) (w 0x14d42038851080a 0x210c10d803516a2 0x9e40e443c183b6 0x192440082df08e6)) (q (w 0x22bc0e143c9862e 0xbbc08a8b69023a 0x2bb4050805d045e 0x4d40ec83c91012) (w 0x175c30a856f0fa2 0x1c241f683eb109e 0x210c1e0874b01ee 0x1024428872b03b6))) (q (q (w 0x20ac3f88407080a 0xf142cb862d002e 0x86c5a8885d0a6a 0xefa08ac503006a) (w 0x3dc0ec874b025e 0x10243e8872b026a 0x213c1f687090ade 0x14d442e85970c5a)) (q (w 0x212410d803516a2 0x4544248997022a 0x45625484b081ef 0x2d4429a80f704b5) (w 0x21e207bc21b006a 0x321c505851f08de 0xfc00b81358a42 0x210c26e823283b7)))) (q (q (q (w 0x2024049836509ae 0x1b8c0ed884906ea 0x86c2cb866d002e 0x76e07b836b16a2) (w 0x76c1c181351091 0xfc07b836b002e 0x2c9414f8060826b 0x24c1b2827d0626)) (q (w 0xdd41c188090dc6 0x265c2b788490fa2 0x249400b813510a2 0xdac10d8b510fc2) (w 0x844592406181ee 0x20241ba88490a3e 0x1c2209ac0f706d6 0x75409a41db9172))) (q (q (w 0x20241ba88490a42 0x40a09ac0f706d6 0x1aec2908849127a 0x8bc1b381a505be) (w 0x1acc32d80170126 0x213c1b58b510436 0x40e09a80f700c2 0x8ce1178b9f06cd)) (q (w 0x253a12dc345151d 0x1fcc12d822b041a 0x8cc04f80990a3e 0x76c00b803f0a42) (w 0x2ec43a5823300d2 0x1b8c1c188490a42 0x1ee403081350206 0x242c07b836b007e))))) (q (q (q (q (w 0x86c00b8b510d7a 0x3de119852080c3 0x120c0ec83bf0fa1 0xd12081c017045a) (w 0x112c1d3854b1806 0x112c40c4135889e 0x115420e81db80c2 0x18440c882d0fe6)) (q (w 0x13642798b248437 0x8ac54e814113ee 0x49422783150206 0xf6c02f87d10aee) (w 0x27e41e5872b07ae 0x76c1cd845505ba 0x18440c87f3105a 0x17e10d8851002e))) (q (q (w 0x194c07089070175 0x1af404288971216 0x15d422a89f9074e 0x20b41a082f51472) (w 0xd400b8b510fe6 0x86c11b80611032 0x1841d8403580be 0x1f8201ac0350177)) (q (w 0x100401a8843176e 0x86c11b885116a2 0xd60ed805f1092 0x215a02fc14109b1) (w 0x18440c87f3105a 0x147458683bc8207 0x27e427f89ab1092 0xbb4353844b0802)))) (q (q (q (w 0x20b40818851046e 0x206400b8b510fe6 0x2aec421803500c2 0x2aec05d40178176) (w 0x27e42ba83bc8177 0x1fcc416844b083a 0x5c0308819006a 0x4bc0b240178176)) (q (w 0x91c1d68532806b 0x19c433985a50c2e 0x73428484ef0cf2 0xbfc022801d040e) (w 0x17bc5cd82251186 0x1a242cb888f0bba 0x114c4e583310fc2 0x2ee2b8801680c3))) (q (q (w 0xba2081c543139d 0x234c36a414185a6 0x2efc26041db8896 0x76e45e81da8437) (w 0xe44119c2ef0c49 0x91e4ee8648846f 0x1c2c225840110f9 0x96e386829d002e)) (q (w 0x96c174cacd0895 0x1c1212dc1db0e02 0x15c42cc86fb048e 0x1c2c1eb82df053a) (w 0x275c12d8a7f0766 0x76c11b844f06d6 0x46c37c87010e1a 0x5a11bc6f90e02))))))) (q (q (q (q (q (q (w 0x1374289825b8ae6 0x15bc386844b0802 0x8dc38385750e0a 0x2fc2177c70b053a) (w 0xbbe177827d052e 0xe9a17ac0b50895 0x171a18ac3411576 0x1ba4386859b024a)) (q (w 0xc541cf8c59083a 0x1c0417a80170896 0x1bd401f86f30df2 0xcc611b870705de) (w 0xfc42254341889e 0x1be43808341089e 0xe4c09a4341846e 0x1be4380838b070a))) (q (q (w 0x149c3864135846e 0x29d4374844b083a 0x1bcc37c870105a6 0x1c2c17786f5007e) (w 0x316c24743458682 0xe16183830d116a 0xe641c289df074d 0x92c2ee8601068a)) (q (w 0xa7437c8701002e 0x1c2c2cf82ef0dea 0x4d401f86f30682 0x4d417a82370e0e) (w 0x86c1af86e8826b 0x2d41c5814313f2 0x1c042ee85bb0896 0xbbc37a829d0df2)))) (q (q (q (w 0x4d41a0870b0b3e 0x1ba209ac2370e0e 0x23bc4fc870d0a4e 0x1bcc37c87010716) (w 0x1c2c17786f5007e 0x112c09a80170682 0x14c209ac44f0662 0x92c43e85c707e6)) (q (w 0x300414342378a86 0x10142eb43319606 0x289c37743418806 0x115a1a2cc4f0956) (w 0x19b412582410492 0x17742cb88930bde 0x1c2c4cb87068483 0x2fc2124c5a10b46))) (q (q (w 0x924386435f84fa 0x2ad437842498b3a 0x1c1406686fb04da 0x171c00b40cd8ae2) (w 0xfc5f486f3019a 0x5ac08e813f0dea 0x102412486ef0106 0x2fb2066c4ab0dfa)) (q (w 0x1bcc43183170b8e 0x1bc437d8125007e 0x1bd40b6808f0122 0x102406688f50202) (w 0x1bf412486e919c2 0x22c40e382d0819b 0x7740778bf110fe 0x2fa437f86f7053e))))) (q (q (q (q (w 0xfc37986fd0492 0x3341a286eb025e 0x22c40ec8b2a838f 0x1bac097829f17e2) (w 0x1bf412480cd068a 0x1bf20e3c1c70de2 0x1c43d542d1826a 0x168c3d643858d9a)) (q (w 0x92437e43ad8f6e 0x10ac2ed84428493 0x332c2d1896a8763 0xef63c58685132e) (w 0x16d21dfc5a315b5 0x112c0e083c195e6 0xe74292845f0aaa 0x1fac01f8215132e))) (q (q (w 0x21041df8815104a 0x20943f5811a8793 0x354215c3bf102a 0x8541e48ca10b32) (w 0x10ac42044399082 0x9f414b8bf28857 0x10ac4238599108a 0xa84570442b8872)) (q (w 0x166c42385030c32 0x167406a442b8856 0x79410a83bd0f8a 0x46c05b43bd8856) (w 0x10ac0f287c90f82 0xc1c2a981c88873 0x1f0420c841d061a 0x10e4227844b0f92)))) (q (q (q (w 0xc1e2b7842b03ca 0xc363fd85990fed 0x203221cc19f14a5 0x2d45664457948a) (w 0x294a241c4710daa 0x49c36a44a5852e 0x112c4698483094a 0x2472252c307117a)) (q (w 0x166c37044b1852e 0x166c3db44e38dce 0x12c2277c03f0f7a 0x15da252c307094a) (w 0x1f3c1ce84b18a4a 0x129406a89810b36 0xc1e21581e5060e 0x10ae608859d0bd9))) (q (q (w 0xa5c252c99704fa 0x13fc2b7893289ff 0x13fc2b786b089ff 0x1fba183c307077a) (w 0x1d221dec7fb0b36 0xbba27fc74f0b36 0x167c3dd42ef81d2 0x20fa284c03f0f6e)) (q (w 0x1b5a28bc8130b3a 0x10aa298c6e70b3a 0xefc40a454b852e 0x227c4328cb6877f) (w 0x1eb42ce87bc8aa7 0x16643dd4573807e 0x166c38645778f7a 0x36427f81711a22)))))) (q (q (q (q (q (w 0x16d607481348b3f 0x10aa2bbc03f0aed 0x14c464483ef0422 0x276403f806f0d4a) (w 0x16843e945bf9266 0x16743ea45c58f8a 0x191c21545c98f8a 0x24ca215c933024e)) (q (w 0x235c58145cd84fa 0x6bc12582870c0e 0x9a40348aa08bb7 0x181c47c88d7044a) (w 0x9a22f1c5930c12 0x5ac070806912d2 0x178c145811d02d2 0x152c2e481af0b26))) (q (q (w 0x152e18385730b9a 0x10ae2a5842b0a2d 0xfc2aa82eb08bd 0x9cc0bc84268a97) (w 0x145c0d785bf0b9e 0x85418389330a96 0x27642b9824901d2 0x574441442b8856)) (q (w 0x9fc215415d823e 0x2e04529442b9266 0x152e239827b04fe 0xfc140895912bd) (w 0x293c4dd87aa8b7f 0x1ef454382110e2e 0x9f41e485db140e 0xc1c01f85bf073a)))) (q (q (q (w 0x112a1e4c42b0a06 0x2cd414f83c18782 0x10ac1e4898104fa 0x2cea1e4c54b08e6) (w 0x14b2177ca3705de 0x9a42bd80e11136 0x19ac34488d7098e 0x152e2c985e70bd2)) (q (w 0x894034829302d5 0x6bc0be82ef0a96 0x18a460f8bf108a6 0x9f45708a9f0bda) (w 0xfc2c9839d04fe 0x10ac1e482970532 0x257c3bb4293860e 0xa4e1e482970526))) (q (q (w 0xbbe41f85991079 0xf2614b8777024e 0x9f461286690aa9 0xf2601f82970792) (w 0xa7c29184b51849 0x2a6c39284db06d6 0x200c0398a4f132a 0x1824316866d117a)) (q (w 0x1ecc41b824b050e 0x155441f86dd0f96 0xfc1ce852508be 0x10ac14983c9060e) (w 0x293c396439d842a 0xc1c22b8b39053e 0x32ac10a83c91302 0xe742cc88450526))))) (q (q (q (q (w 0xd4a25ac42b117a 0xc5c14580730c0a 0x29040da836b125a 0x152e4c0850314a6) (w 0x211c2a5829f14a5 0x29c41778127096a 0x85414983c9073a 0x10aa149c42b060e)) (q (w 0xd92149c293130a 0x254c3ec42ef8722 0x306a15fc2bf0582 0xafc08d439d88da) (w 0x46a15fc293073a 0x169c143411b873a 0x1fda1e4c24b1736 0x5a215c7dd0b42))) (q (q (w 0xcc14944b58ad6 0xb4c1848ad48a97 0x306c22f84690972 0xfc1ce854b0ad6) (w 0xafc215863d042a 0xa4a15fc293132e 0x85423443098ad6 0xfc2ed8936873b)) (q (w 0x17143ca8947096a 0xa4c4cb83070536 0x11a633784c88857 0xa1c304866d1329) (w 0x24dc14d85c50496 0xc2400b803f132e 0xafc183842b09b6 0x195a15fc293077e)))) (q (q (q (w 0xafe14982bf132e 0xa4c15081a30235 0xce1498033057e 0xa4e423859b1081) (w 0x168c60842bf862e 0x87a184c27d1952 0x132c26382b90a0a 0x154c2f384650cd6)) (q (w 0x87e2ae889f08a6 0x1eac1b580730a9d 0x1b3411d88ef089e 0x1ed43db87a5190a) (w 0xfc3d887a9075a 0x112a1d6c29b0066 0x113c1dfc56b062a 0x2082215c03311de))) (q (q (w 0x8ec00b821f0b72 0x20a43e486db0ad6 0xc1c10a803f104a 0x13261d6829b0066) (w 0x1324215827d0345 0xa8401983090542 0xa8401983088347 0x87c28683c88613)) (q (w 0x1f043f3821f835e 0xcc18387ef0fd6 0x1f2410f88208793 0xf2464288251052) (w 0xeb414d8033060e 0x321210fc3090346 0x117c10f85b9037e 0x68c10a803f0a4a)))))))) (q (q (q (q (q (q (q (w 0x17da0d1c4b50612 0x32120dfc19f0342 0x164c0b280e11232 0xcc0d181bf126a) (w 0x1fc62b85f8837f 0x242c5c58a6f037e 0x164c52d828d0c16 0x2dc1258935060e)) (q (w 0x68c0208509096a 0x2adc30341bf8066 0x5b408e80e1051a 0x92c183806902d6) (w 0x142425a856f016e 0x1a1a10fc0330346 0x8940d281af15be 0xc1c2c9860911f2))) (q (q (w 0x12d4292845f0a12 0x87e10f80330346 0x19fc10f81250519 0x92c1838041037e) (w 0x142425a856f016e 0x10615180330346 0x1c1c35188e3095d 0x2de0aa8b210f9e)) (q (w 0x166c386815d0fa9 0xa7c14b80d9016e 0xc1c13e827f122e 0x10414984ef090e) (w 0xa7c48e40b78066 0x1ac20aec0330082 0x68e01980410896 0x2bcc3d183c3074d)))) (q (q (q (w 0x121c0d1844f13be 0x10435880ab02ba 0x68448b415d8066 0x10448e41a3833e) (w 0x5140b541bf8066 0x11243e7421f93c6 0x21dc234850b109a 0x26b415f821f00d2)) (q (w 0x194227836b0726 0x164c0df829704fe 0x316406c8293060e 0xef40ae84e30346) (w 0x1ac424380b709fe 0x1f52019c0410066 0x291a020c7cf0b36 0xba205bc2c30596))) (q (q (w 0x15b410a803f0b72 0x5760ed80330ae2 0x83c240805f0075 0x300c1e583d70416) (w 0x247425b831505ba 0x297c2de83f1137e 0x112c4ef844f04fa 0x15b42b8815d0346)) (q (w 0xca02fc9c70066 0xfc140415d8ada 0x12f431c830c8347 0xa4e28c844e837f) (w 0xafe019856d090d 0xa9a174c05f0345 0x6fc22581c10aea 0x121c019819f033a))))) (q (q (q (q (w 0xcc2b682e900be 0x70614b877680bf 0x57415f879514a5 0xc4c1058a7885d3) (w 0xf2c0da8073047a 0xe444eb89f908ae 0x147c28e8abd06d6 0x6fc225840105d2)) (q (w 0x26040198c5514e2 0x57415f87950382 0x6fe0d08438836b 0xa4c13d84cd1589) (w 0xafc0da8215007e 0xcc02f815d037e 0x57413d8a52836b 0x6d446984b91962))) (q (q (w 0x9fc02f82bf04f6 0x16743fd405f80be 0x17c25241b58fba 0xd603f80348383) (w 0x276457689030335 0xf5c29880cf14ee 0x13cc0da83ef07be 0x8f602f85c90066)) (q (w 0x33c08380650335 0x7241ef8425074a 0x6d42c9803513b2 0x38411e805f0d4a) (w 0x242c23e82df07be 0x2c0c2fe85ff111e 0x15d42b885c9002e 0x145c0d7827f0492)))) (q (q (q (w 0x2a8c5b5851f0926 0x265c2b981c109e6 0x1ac201ac05f0066 0xcc02f80350ada) (w 0xcc0ae89328067 0x11c446d403380be 0xa842c98033007a 0x2a5c51e403584fa)) (q (w 0xa842c98033007a 0x15b414d8b6880bf 0xcc01e803500be 0x270428840358b26) (w 0x9ec0df830d007e 0x17e01a84871266 0x121c0aec5751615 0x164c019803d006a))) (q (q (w 0x6d60d1805f80be 0x17c01a821114a5 0x5c260844a8383 0x29444c82570496) (w 0x26dc1c889d7034a 0x290462a8c150456 0x82c6588a631322 0x260452981c1053e)) (q (w 0xfc0aa81b5137a 0x6fc2bb830d1266 0xcc01e8035090e 0x63a0e0c05f0b26) (w 0x7c4651822b01e6 0xe6c21683110416 0x26144e08b3314a6 0x70449381b50896)))))) (q (q (q (q (q (w 0x121c18681bf00be 0x164c019803d1266 0xcc259405f806a 0x25430f40f38b26) (w 0xf448e80f30136 0xd41de85930066 0x26c04a819b1386 0xef427f891d01e6)) (q (w 0xd42c98033007a 0x12ec32380288137 0x17c01f80f384fa 0xcc01e809b175e) (w 0x2ebc079409b8b26 0x164c019803d007e 0x31c415840f380be 0x3642cf8041023e))) (q (q (w 0x24742da829f052e 0x164c019803d04fe 0x1ac404d815500be 0x10601a80f309de) (w 0xd4020820b1239 0x17c10584ba806b 0xcc01e8baf0082 0x344a019c0350b26)) (q (w 0x15f443640359656 0x165c33684c50ef6 0x1060198317053a 0x1d340bb827b0e15) (w 0x315c17a405f8dca 0x1fc33b409b802e 0xa7c13940d98066 0x60c37740f382aa)))) (q (q (q (w 0x6fe01989a6836b 0x163a0e0c53d0299 0xabc41a824b043a 0x47407081f18066) (w 0x876034816b02da 0x5a11ecb870e99 0x149422f42498a7e 0xac629283b88527)) (q (w 0x158215fc0330885 0xcc2b142e98066 0xc1e1d9801685eb 0x1612184c3b7002d) (w 0xcc2c0430d8066 0xe4e01984448623 0x160a1cdc0330881 0xcc3c143a58066))) (q (q (w 0xece0198786875b 0x287a1dbc0330bf5 0x14940e443b98066 0xbb601982ec8393) (w 0x17721dec0330f41 0xcc35943c98066 0x109601987e087df 0x165a215c0330d79)) (q (w 0xcc3bd44398066 0x110e01988588883 0x1152222c0330ec1 0x14944df44498a4a) (w 0x115e2928aba88ab 0x117222fc5250b0d 0xcc42e445d8066 0x121e292892e88d3))))) (q (q (q (q (w 0x219a252c5251229 0xcc43644b38066 0x12e60198b1a896f 0x14d2260c5251689) (w 0xcc21944c98066 0x132e2928bac8867 0x2f2a266c5250ab1 0xcc43d44e38a4a)) (q (w 0x13ce019887e89df 0x230a261c0330985 0xcc46444ff8066 0x14260198a7c8a0b) (w 0x22c2285c03311a1 0xcc46a450d8066 0x14c60198cc08a2f 0x27ba29ac0330b8d))) (q (q (w 0xcc479453d8066 0x152e01988f68a7f 0x84a2a7c0331109 0x172c00b42138066) (w 0x95629282548aa7 0x52205ac0b5002d 0xcc35c41498066 0x9c601982708ab3)) (q (w 0xcf22b0c5f1002d 0x149439a433d8a4a 0x15ae29289288ac7 0x25122b8c0330d21) (w 0x14941e645738066 0x15de0198834879b 0xce22bdcb1d002d 0xcc05443398066)))) (q (q (q (w 0x15f601989ca8153 0x1e722c0c0330b6d 0xcc49f45838066 0x161e4e980168b0b) (w 0x3f6019852501f9 0x28aa06ec0dd002d 0xcc577458f8a4a 0x165e01986b68b27)) (q (w 0x35a2ccc03314b1 0xcc1cb40d78066 0x111e0198446872f 0x253226fc52509bd) (w 0xcc509459b8066 0x167e2928acc8b3b 0x2ad20eec03303b9 0xcc1ac45a18066))) (q (q (w 0xcb6019832c86b3 0x293205ec0330179 0x2bdc00b45a38066 0x15362a680168b4f) (w 0x5a175c2eb002d 0xcc08b45378a6e 0x1860198060822f 0x91a00bc21b002d)) (q (w 0x149418a421b8066 0x8de0198236848f 0xec2120c0330481 0x111406e40338066) (w 0x249447087c5028e 0x207414e84251212 0x51e46b83ee81bb 0xea42ac431584d6))))))) (q (q (q (q (q (q (w 0x15bc0ae43b187b6 0xde43178a9a82bb 0x1a640a686630856 0x28415488f5002a) (w 0x5ac6218069012a 0x5742ba803f0e2a 0xaa617686a682bb 0xa7420683d30855)) (q (w 0x4f438a828e87a7 0x2494212415d82ba 0x14964ad8900851f 0x49420684c30515) (w 0x25604a8c448517 0xc520a3c14704d1 0x92c1db43158496 0x10e42298c488b6f))) (q (q (w 0xa7440188050b73 0x231c02c85de8b7f 0x83426881ff03fa 0x76426d85810522) (w 0x136c0ec84d10b7e 0x15dc01f87b48b7f 0x1ed22bbc747025e 0x3842bb8bc7163e)) (q (w 0x3fc1e4860104aa 0x1f34001800b00b2 0x16fc14881ff03fa 0x15de10684d103b2) (w 0x7f402a81bb045d 0xf220ddc4d1041a 0x180458145bf8bde 0x1f543de80ff0792)))) (q (q (q (w 0x2f4c17a87ba8b8b 0xfbc300886f1606 0x21bc17a45c78792 0x171c3e983ef0a86) (w 0x171c0b588c68b8f 0x124c31581a50b8a 0x13ec0dd8115161e 0x7f402a80590aee)) (q (w 0xa442c584d1041a 0x45614881fe80ab 0x15610684d100aa 0x13440fe8b6908dd) (w 0x15602a825b041a 0x25941c3826f0229 0x45610684d100aa 0x6ee3e684b30f95))) (q (q (w 0x7fc13785191835 0x83426881150ade 0x9bc0ff411580aa 0x13f427d83430ade) (w 0x13441068055022a 0x1d1c3b28b7a80ab 0x9145ba41158e8a 0x31fa0fec3c90b76)) (q (w 0x2e6a106c56d0ade 0x2d641064245892a 0x1f2c65b87a4841b 0x12ac662426f8f9a) (w 0x1f1447e87c28687 0x5843d543878f9e 0x1d1a0b0c7b50f6e 0x35a268c72702ea))))) (q (q (q (q (w 0x12ac48044fb8496 0x1b3427eca27189e 0x14660bc81830e6e 0x2aa22bbc41710f9) (w 0x23c117458b8542 0x1c5c0bf87ac8b8b 0x1ea43d88423083a 0x1b3427e87168847)) (q (w 0x5e40c1817f0e6e 0x5f41cf86cc89fb 0x13f43d684210e2e 0x108e2c586f30846) (w 0x1eb227ec2a30e2d 0x1ec438b817f190a 0xa8c2c586f30f52 0x171e22587ac8b17))) (q (q (w 0x1b3415187170302 0x2ea0c0c4230b16 0x27a413f87bb0aee 0x5fc37981810f7a) (w 0x130c3da44238f5a 0x143421186a70c7e 0x1d5c09282ed0856 0x1ef43d6841713d2)) (q (w 0x108e22587170302 0x108c379817f0b8d 0x60421444238e2e 0x262416e44298846) (w 0x277c3d887a9073e 0x2b72261c4290846 0x87c04489010202 0x9f454f8a0700ca)))) (q (q (q (w 0x2d2261c4c30852 0x1ef44f4858b90fa 0x1eec21184010302 0x130e2148c570986) (w 0x1b340be88c10de5 0x10a22e3c7170986 0x32445f45c9889e 0x172413d802301f2)) (q (w 0x1b340be86f30b8e 0x8e21487170986 0x26c13f887d0f75 0x10040c087bd13d2) (w 0x1bcc0b986cd0846 0x1cdc38b842902e2 0x22448040238046 0x9ec54340898106))) (q (q (w 0x16fc11140c98046 0x11542694423834a 0x2c5c05a4429889e 0x1ec43d484290896) (w 0x162a214c1810046 0x1eec20089f90716 0x1ec4214844b089e 0x6043de89e90f52)) (q (w 0x14643d644298046 0x32437980230852 0x32603483ac8047 0x2d2214cb170895) (w 0x112c4fc838b08ae 0x130e22787b10f52 0x134e3e28b310991 0x14d228cc36b0735)))))) (q (q (q (q (q (w 0x2b44409458b823e 0x171e03785048b7f 0x17260ce81ef0051 0x322e5ca211945) (w 0x5d433a45cd84f6 0x5ec00a45cf91d2 0x7c42c245db91d2 0x1c040b887228bbb)) (q (w 0x4d40b887728bc7 0x44c13984190bc6 0x23a220cc2a302aa 0x139e273816d15d2) (w 0x14d22f1c101131d 0x15bc2f3cb35024a 0x604151819f0e46 0xeda2f4c2a1007e))) (q (q (w 0x155e2ab891901c2 0x155c621815d0289 0x2aba2abc013001e 0xfc2ab824b0ade) (w 0xa8c2f48c850596 0x113a165c03f0302 0x1b4c20e855788ae 0x2ab22f4c17d0db6)) (q (w 0x4d416585e90aae 0x137c1cf8112826b 0x4d61518419026a 0x13ca165cce10e7d) (w 0x5a4279c24b023a 0x23d408087190aaf 0x74c05945e982fe 0x5ac0278cf30be3)))) (q (q (q (w 0x12ac2f486750106 0x5fc150803f0302 0x106415181350596 0x3fc2b683588bd3) (w 0x15940b4811d1682 0x1e4a1acc4ab0bc6 0x203c01f818103ba 0x38411680ff0fb6)) (q (w 0x5b408e80591682 0x12ac1ac808302d6 0x4d416584010bd2 0x4d406684190546) (w 0x5f438f43598546 0xd6460986d70dfa 0x18a209ac2a3026a 0x604150827b0bce))) (q (q (w 0x60614d8135007e 0x1cea1acc2930919 0x2400780130b9e 0x16dc0ab85348833) (w 0x37606e871e82af 0x14e2246c3d30d31 0x1a2c1f74539853a 0xcc612583308b9f)) (q (w 0x26aa104c2091035 0x2b1c59742a98552 0x16e22f3c1a1033e 0x4bc29a45e989ba) (w 0x14d409287228bef 0xfc3d884b50546 0xaa22fcc56f0f92 0x2cbc05d8825080e))))) (q (q (q (q (w 0x67c2fc85ed007e 0x2ebc41445fb8342 0x2d322fdc5fb0bfb 0x309423888310996) (w 0x11ac58181a50916 0x1a6c2fc87b108da 0x18042fd87c908ba 0xfc0d08b2f0792)) (q (w 0x6bc581446b833e 0x11ae23585fc88db 0x20a43b5847109c5 0x209414e8407175e) (w 0x17b4235825b0aea 0x11ae0d0819f0bf2 0x2ea265c23b0b8d 0x14d425a45c78a6a))) (q (q (w 0x1f2411b80ba8bf3 0x67c2b685750bda 0xfc2f387b10342 0x17b2238c4711062) (w 0x112c200858d0552 0xfc2f381a1033e 0x11ac4088baf1052 0xe4a0cfc471104a)) (q (w 0x227445b41a191ba 0xd8a0a0c19f0282 0xeb21b1c087071e 0x4bc16c446b80de) (w 0x11c636782b305b3 0x11cc2c78a050b4d 0xb6616c8a0c8b1b 0x16e028805b02a5)))) (q (q (q (w 0xd8a16cc2d90f89 0x1a41b44363833e 0xe4a2c7c29d075a 0x6822d3c6d7191a) (w 0x25ec1b4836b0626 0x239a0d0c027005e 0x101c0d045e7896a 0x43401384d68bf7)) (q (w 0x323c0d044d7819e 0x17ec3ea41a18e7e 0xb64238806f1152 0x9c1b4831301c2) (w 0x43416d81a107aa 0x15d41d480cf007e 0xda42b684d7007a 0xfc14e810d004e))) (q (q (w 0x1f12238c3d5019e 0x264a26bc393086a 0x1eb416c87c507ea 0x33ac4c987d48bfb) (w 0x135c2fe84070f7a 0x17441b588e10c8a 0x85415980a30ba6 0x101c19c40a38752)) (q (w 0x184c47488e711d6 0xa742ba80a3007a 0x32606483668147 0xc941b0836b1659) (w 0x28c39f874f0c86 0x14c54040a3853a 0x190a19cc32506d2 0xce655f83390bb6))))))))) (q (q (q (q (q (q (q (q (w 0x3ec19c856d0145 0x33c01f80e108e2 0x2ec0e483cb079e 0x15d447540a387aa) (w 0x15b44738407086a 0x38407d864311d2 0x33aa19cc0cf0752 0x38414e84430bf6)) (q (w 0xc4c2ba80e105b2 0x6841ea802706d2 0x33c01f8339021a 0xb520d0c56d0752) (w 0x23ac097824b18f2 0x23a447384070aea 0x8c1d480fb0c86 0xfc05d81a10ada))) (q (q (w 0x5e437a42d9819e 0x280c3a743398e72 0xce2238c3130bee 0xa7467084710532) (w 0xb64086802706d2 0xfc01180cf0ada 0xea405d83d50342 0x264c46f83fe8673)) (q (w 0x9cc14c87c5025e 0xda418983390e7e 0x8c16c810d004e 0xfc06783a90342) (w 0x28c21f83d50176 0x5ec0b140a387aa 0x686370881715a6 0x1b74409817b08d5)))) (q (q (q (w 0x190c013825885b3 0xce605183d5019e 0xfe2118c05d0461 0x12d464783f98eba) (w 0x18fc39f83d50752 0x141221fc29d0856 0x2645aa803d17c2 0xf2235c29d00d2)) (q (w 0x1ce44a484719306 0x10fc3b285330496 0xea4070833908d6 0x1a2c1e48601019e) (w 0xfc39b874507de 0x1d3a19cc29d0146 0x11c221fca030ade 0x10fc18983690162))) (q (q (w 0x1d94299824b0e72 0x1a2c1e486010752 0x190a21fc29d07de 0xc1c0a088750ede) (w 0x3843a28339087e 0x28c1ea80cf0586 0x67c39f803f0e6e 0x248c502833a8673)) (q (w 0xf543128473111a 0x6940a3433b8586 0x51e161829d0b1a 0x6fa211c4230079) (w 0x2f84211848f0926 0x51c03480b1007a 0x21d41c787490676 0x33c070829d060e))))) (q (q (q (q (w 0x18941b5803f0e6e 0x67c161833907aa 0x6fe0cf8566828f 0xb40e88ae30162) (w 0xa4c4ce8489146a 0xfc0678339028e 0x3132058c0a307aa 0x2b8c0a3c09900ba)) (q (w 0x17411641d18526 0x7440a381c48673 0x28c01f802d146a 0x264118402d87aa) (w 0xacc03189068133 0x16c026836880c7 0x7c4598405b82a6 0x16c552816507f6))) (q (q (w 0x18e14e80630046 0x18fc031805313d5 0x26401e842b1216 0x2c41d480e1053a) (w 0xf540e483cb079e 0x18e01f80a3005a 0x114c1f7824b16e1 0x240434c864f11d6)) (q (w 0xa7403183291486 0x72416b80cf0752 0xa4c016899d07aa 0x163a031c03f0146) (w 0xb5c19480b101c2 0x26605183d50392 0x3ec0a9c29904e5 0x15bc13f84e282cb)))) (q (q (q (w 0x66c3278453096e 0x59408686990332 0xea4161829d0132 0xb44ce80cf0162) (w 0x18c01f80a30526 0x26609d805a805b 0x2afc4a8808707f1 0x10ac31f856f0132)) (q (w 0xdac4ab4099853a 0xa742b789510ae6 0x264221811d00b6 0xf3c1e58063005a) (w 0x38414e81c905ae 0x2c405183d50752 0x14401b82dc805b 0xde04383630646))) (q (q (w 0x85a028c02d04b5 0x32202dc84d01aa 0xf2031c0e1053a 0x242c03482b30672) (w 0xe3c14e842b075a 0x18c0cf83070586 0x2c405180e100a2 0x1b9a028c3d5005a)) (q (w 0x1b6436386df0482 0x1f12031c6cf0da2 0x16c11d88150bca 0x684031817b00de) (w 0xf242f7842b1216 0xe3c25a8147007a 0x28c070829d06d6 0xb418381410162)))))) (q (q (q (q (q (w 0x14401182c307aa 0xb6202dc19f007e 0x18040a3803d1306 0x8cc01b829d0792) (w 0x2c405180e100b6 0xb0c1ea802d060e 0x8c0678003021a 0x96c0cf803f00a2)) (q (w 0x3ec16d4037805a 0x1a412c405b8bb6 0x38402d829d075a 0x2c405183d5019e) (w 0x96c475405b806e 0xe3c1ea836680c7 0xb418382c300b6 0x7940314087833e))) (q (q (w 0x9c34c864f0292 0xa7401e808700d2 0xdc19d80a3019e 0x144011802d060e) (w 0x24c12c402d807e 0x28c01b805b005a 0xf2c0a1402d87aa 0x67c161844b089e)) (q (w 0x1b2a016c02d006f 0x424016405187aa 0x18e50188e680b7 0x1b3438b8409130d) (w 0x146a043c7ad0f6e 0x1b2c2f14099812e 0x28e01683d5006e 0x33c1d4829d00c5)))) (q (q (q (w 0x28c365802d020e 0xf540e48313096a 0x2641944063805a 0x18e016806305ae) (w 0x178c501856d11cd 0xa740838063064a 0xdc01680cf0752 0x192c1c940638626)) (q (w 0xdac59685e68133 0x33c01b88e906c2 0x28e14e806307aa 0x28a058c0510059) (w 0x28e01680b1020e 0xdac0338c0f0991 0x2440b3809711f6 0xf3c1e5836906c2))) (q (q (w 0x28c158810705ae 0xd2414e806307aa 0x18e01b802d019e 0x18c016809115d1) (w 0x19e067803711d2 0x28e14e831511d5 0x5ac09c80f919e5 0x23a407080670146)) (q (w 0xb0c0cc819b006e 0x16c0318023035e 0xb406781bd007a 0xc4c1ff4067853a) (w 0xea408e816706d2 0x2ec34c40a3805a 0x5ac03489790163 0x18fc2f783d50146))))) (q (q (q (q (w 0x96c475842b0792 0x16c0318023035e 0xb406781bd007a 0x16c5728067053a) (w 0x33c0ca802d037a 0xb4028802d020e 0x1a640d784b2805b 0x922028c9010c9e)) (q (w 0x173202dc0bb0d56 0xfc001810d053e 0x67c6634063833e 0x28e0cf8c5880cf) (w 0xa64475812f03b9 0xad43218b29007a 0x32601f89010c1e 0x33e0cf829f11b5))) (q (q (w 0x18c07080fb0191 0x271c0cd40c9819e 0x67c16e40d581f6 0x4260cf88ee81f7) (w 0x50a086c19f0839 0x67c008413b833e 0x360cf800c8023 0xe62003c19f000d)) (q (w 0x67c43a4141833e 0x51e0cf832a8287 0x2f220b2c19f11b5 0x67c6014167833e) (w 0x6860cf8bf482f7 0x22da0e2c19f112d 0x67c2a941d1833e 0x85e0cf89f883e3)))) (q (q (q (w 0x2b22118c19f064d 0x67c25d4233833e 0xace0cf8c848563 0xe3a15ac19f1381) (w 0x67c3ad42c3833e 0xb760cf8a6a85b3 0x26f2183c19f0b3d 0x67c19a4315833e)) (q (w 0xc960cf885e8647 0xfc2193c19f15f9 0x67c2144329833e 0x67e0cf85cc8657) (w 0x18fc35385bb0515 0x205421582ed0792 0x205219ac71f01fe 0x4742d04339954e))) (q (q (w 0x16ec19c803c8677 0x304219cc0ff0792 0x1c7c14f82a31686 0x2da40b243398672) (w 0x1da21b1c29f06c3 0xce41b18b69066a 0x2fec52b43358f8a 0x10ac3178069011e)) (q (w 0x1ff43e280ff102a 0x8b44c881fe8673 0x694550826883ff 0x3fc1f788d7045e) (w 0xda601f87ad0f8a 0xda440b80a10671 0x26ca19cc15d066a 0x47c2ce43698626))))))) (q (q (q (q (q (q (w 0x3cc38f82970f8a 0x9fc13e8c11053e 0x162c3e240f3807e 0x1eb450080f2823f) (w 0x3ce19c873f007e 0xa8412d829f01b9 0xa8440e81031822 0x1eb419c8a011822)) (q (w 0x206c01f8815102e 0x54c1d640dd81e6 0x1a411740f39402 0x92c3e280f302a7) (w 0x3a40e78a01072e 0x1cfc06e827b0dfa 0x96c01f87ad0672 0x166206ec0dd16d2))) (q (q (w 0x69458440f392a2 0xe5e14d8b0a871f 0x280440a80cf01e5 0x1f1419c803f0f5a) (w 0xe5c5b487690af2 0x2d0c5d440dd81ba 0xce614f8a9881e7 0x96c15d82bd1459)) (q (w 0x15f434581e50f7e 0xabc15e82b907de 0xe641cb878c8733 0xe6625e856f0ff2) (w 0x96c1498b1517f1 0x1fe425e812704c2 0x9861cc87f5132e 0xae43c581e50af9)))) (q (q (q (w 0xe663df80ff057a 0xf3e532802d160d 0x18bc0ec8b6f06ad 0xf3c3eb842b0afa) (w 0x9843df80ff0732 0x98615e82b9056e 0x246a067c27b019d 0x1fa215dc2bb057a)) (q (w 0xaea1ccc2610176 0x3fc1cc82bb8b9e 0xe642ba87be8733 0x1efa130c2610fd2) (w 0xe6605d85750576 0xabc3df815d0f19 0xe64157c0ff1402 0x11e44ae84c48733))) (q (q (w 0xfbc21c865b0cda 0xaf415c82b7053a 0x9843f283990fd2 0x3fe07f82ba84c3) (w 0x19b4504856f0ff1 0xae42ba87e90872 0xabc13087ed057a 0xadc07f87be856f)) (q (w 0x282425a87f881ff 0xe643f484390cda 0x1fb415e82b901fe 0x1e9a07fc2af04c2) (w 0x2aca07fc0ff007e 0x2f62130c077025a 0xa4a157c0ff01c6 0x239a15bc25b0aea))))) (q (q (q (q (w 0x94215cc1070202 0x1b94128ca270956 0xaf610581a08577 0x1b9a0f9c19d03e5) (w 0x5e40bb881d0146 0xe663fd874f1a1e 0x8140f580ef04cd 0x14a41fb857d098a)) (q (w 0x235c212866b08a6 0x3fc094812d07de 0x11e417e82e884cf 0x137404c42e98936) (w 0x98463483408133 0x11a41d9890b06e2 0xdc614e80ff0856 0x10f41a082fd0435))) (q (q (w 0x10aa1eac0ff053a 0xa7450143f1853a 0x74e0e980da87ef 0xf6a1fcc03f0f6d) (w 0x114c42043ff81ea 0xbb614e82ec883b 0x108e48980d31571 0xafa1d9c29d0765)) (q (w 0xf6a15fc8a11a12 0x28a184c0f50612 0xc3c22744298026 0x10a406d81d30072) (w 0x145c4034039800a 0x1edc2da80130656 0x1c1c3708177007e 0xa745ad87490072)))) (q (q (q (w 0x110a01cc0130146 0x2d6c3a480391922 0x2a242c240db853a 0x149c3e741d38e92) (w 0xf413f83151096 0xacc4268c5703a6 0x36c68881730dc2 0xe464887290026)) (q (w 0x36e14e8b5b0e92 0x36c07081c5089d 0x5cc03880a883a7 0x1ca440381d30dc2) (w 0xa745ad87490072 0x213420683b080e3 0x1ca4084829d01c2 0x4c03880391922))) (q (q (w 0xfe45ad874901b6 0x110a06dc30900e3 0x1edc2da81d3853a 0x324406d8d11007e) (w 0xe65ad80390e92 0x88206dc29d0445 0xa741124221853a 0x57e14e815e8447)) (q (w 0x2aca0b1c29d02c5 0xa741344225853a 0x99614e826484d3 0xeb2135c29d04d5) (w 0x3fc4b84309853a 0xeb614e8790861f 0xeda1d8c29d0d91 0xa741de43b7853a)))))) (q (q (q (q (q (w 0xfe614e8880877b 0xfba1e4c29d0791 0xa7421243ef853a 0x10a614e8438884b) (w 0x16aa215c29d0881 0x3fc000443981fe 0x10fe07f85ae8003 0x13b2220c0ff0b61)) (q (w 0x3fc164444381fe 0x11ae07f85d68593 0x1692238c0ff0c39 0x3fc2d4447981fe) (w 0xf614e803c8913 0x11a2095c0ff0255 0x3fc0f54469853a 0x123e07f896e83d7))) (q (q (w 0x12ca24dc29d09d1 0xa7425b44b3853a 0x12ee14e84c8896f 0x30ea219c29d0865) (w 0xa7427744c981fe 0x138e14e887c89af 0x2222207c0ff081d 0x3fc63e44e9853a)) (q (w 0x13be07f8c6889db 0x13fa28bc0ff12d9 0xa7421744ff853a 0x104607f8410885f) (w 0x32ba285c29d0a15 0xa74330451b81fe 0x159e14e876a8aa7 0x153a2a5c29d0a95)))) (q (q (q (w 0xa7447e454f853a 0x156614e85588ae7 0x24822c6c29d120d 0xa744f6458f853a) (w 0x144e14e85128b3b 0xdba054c29d0151 0xa742be436f81fe 0x160614e85808afb)) (q (w 0x27f22c1c0ff0b05 0xa741b9459f853a 0x169607f8b8e86e7 0x3f220ac29d0829) (w 0xa743f140fd853a 0x165e14e85968b53 0x9da2ccc29d0b31 0x3fc2234277853a))) (q (q (w 0x16ae14e8cd2888f 0x7722d7c29d1219 0xcb20eec0ff053a 0x2662196c29d01fe) (w 0xa7405e45b1853a 0xa7430840bd81fe 0x173e14e8ae68b9b 0x97208bc29d022d)) (q (w 0xa74120425d853a 0xa7411b424181fe 0x3fc14e8060846f 0x36614e80d880c3) (w 0x86a07fc0ff0681 0xa74081421b853a 0x14614e80508207 0x17a21a0c29d0aed))))) (q (q (q (q (w 0xa742db4577853a 0xe1e14e83868b6f 0xaa22e8c29d1659 0xa742dc42a9853a) (w 0x175e14e89788b73 0x7f20ddc29d0375 0xa740ab41fd853a 0x134e14e84d282af)) (q (w 0xa3a130c29d04c1 0xa74133428f853a 0xf24300826884cf 0x176e01f8a86853b) (w 0x2a92139c15504e5 0x2c03145e582aa 0x18e13982ca8017 0xca212bc03f04ad))) (q (q (w 0x1a8422542738722 0xca60ba85828597 0x35a288c03f0a21 0xd8c1534583849e) (w 0x1b7c27d86ce8bcf 0x242c11285b113e6 0xfc227dc03d07e2 0xd522f4ca110c5e)) (q (w 0x8140f545fb89ea 0x7ae18b8bc5098a 0x8165cd888f0851 0x520f4c31b03d1) (w 0x267c18641b5836a 0x11e42d6431b86d6 0x17f65ae81bc8b5b 0x6422ffc29f183d)))) (q (q (q (w 0x38448c4191938e 0x181e03085b88c0b 0x8ba304c1d90a19 0xa1a305c03f0f12) (w 0x3fa143c1d90496 0x19341308a2909de 0x101c3c288331216 0x1ebc22080bc8c23)) (q (w 0x2bc07380e30eaa 0xfc448582610a12 0x1ec0948440815f 0x2f4157830903a6) (w 0x242c13087550f5e 0x11e407f40e387e2 0xd441a9801d05fa 0x39e130812907ea))) (q (q (w 0x144a078c48901e1 0xf8c1d942af880e 0xf8c235435188d6 0x242c13084ef06e2) (w 0x92c144451387e2 0x185e65a87388c27 0x186638581790e99 0x8f439e8c8f07f1)) (q (w 0x221a30dc1790e92 0x1a9c2498a170636 0xbb42a5861b0c8a 0x186411e82a3119e) (w 0xc6e0bc843b19c2 0x186e05d829f161d 0x1b9430ec3ed0a95 0x187c30e82508c3f)))))))) (q (q (q (q (q (q (w 0x60c288861b0926 0x153a30dc31b04b6 0x153e21d8b4f12a2 0x12ac0a683f90cc5) (w 0x289c1cd88a5189e 0x12ac20388e68737 0xfe65138c8d189e 0xfe41cd83ed0575)) (q (w 0x5fc0c1861b0a9e 0x12d417686450636 0x13041f683bc8577 0xfb41d6439b8dca) (w 0x12ac627825111ce 0x60c51382a30736 0x155a1cdc2bb0636 0x15bc38c8b1f01c2))) (q (q (w 0xeb41e4872f0c02 0xaec1cd8b4f0e5a 0xfc011817f0636 0xc6e0d782688577) (w 0x26c41e487250c02 0x19d4136882f007a 0x12ac2b280e10202 0x10ec0318c130122)) (q (w 0xaec01f802302fe 0x150411f805a84db 0x16dc1de83b715c6 0x654070802d07da) (w 0x159412888eb037a 0x289c01f8c3d0956 0x2ba44c5402d8fbe 0x1f7c016805b802a)))) (q (q (q (w 0xfc0118183144e 0x124c6158748847f 0x1d14128c54b0aa6 0x8f421d82db160e) (w 0x9b411f861902f2 0xe3c134439b8576 0x9443008493142a 0xe6c07083c90a96)) (q (w 0x5e411e843b05b6 0xaec136823f0c32 0x43a11ec03f0046 0xa9a11fc23d02f2) (w 0x12d401d820f029e 0x5ac08e827d0a6a 0x53e14180910956 0x304c51387df00b5))) (q (q (w 0x7ec476871880b7 0x244255814f02d6 0xfc011823f00b6 0x16e11e817f0306) (w 0x9f438c829719e5 0xa7c14c8b34847f 0x8f413e817f047e 0x69c1038516847f)) (q (w 0xc341348221035a 0x17bc3008133050a 0xf241db81dd0d4e 0x239c1fc813385da) (w 0x384034803d0546 0x183c0b4816b1886 0x6b62558a27189e 0x8c5b985c70d31))))) (q (q (q (q (w 0x313c51384ab007e 0x1a62110c3f10c7e 0xfe2128c0d70ada 0x6b408e82210546) (w 0xfc011829f17ee 0x8fc13e805b0306 0x146405c405b847a 0x404099830b0222)) (q (w 0x1a40478675007a 0xec032872f12a2 0x1914314820f0542 0x10ec01f802305da) (w 0x8f411f827d0956 0x16e02d817f0e42 0x2e60b68af115d1 0x4ce14f827d183d))) (q (q (w 0x60c11e805b1826 0x16e0bc823d021e 0x43e670829f06be 0x1bd20bcc3a90ab1) (w 0x16c21d82db038e 0x101c144417f84b6 0x1bd4386812f0496 0x1c2c0bf82990546)) (q (w 0x43c01f80230dd6 0x304a087c05b19c2 0x138a066c43b019a 0x1c2c151870d1a0a) (w 0x6d413e806682ff 0x2e4513817f0056 0x43c02d80cd068a 0x1f7c04e81b482ff)))) (q (q (q (w 0x2a0c06383d68307 0x6d416f804d00a6 0xfc4317802b06aa 0x60c37d80b506ee) (w 0x1b0405c806902fe 0x43c0668a27068a 0x289c1a1404d80b6 0x178c4c588e880b7)) (q (w 0x205a05cca270fbe 0x1f1440a8335086e 0x23a401584e6818f 0x13402d8a27026e) (w 0x31c2db80ba819b 0x1b5c01f80230f8a 0xa8c40e80e100b6 0x5a42f182ab007a))) (q (q (w 0x13405c87fd019a 0x276c47440cd8532 0x12ac14188f51682 0x13c2f8803a821f) (w 0x1b5c255808302d6 0xb44066871f02fa 0x12d4085403b809a 0x23c01e85350176)) (q (w 0xec2f1816d0aca 0x1b5c08787c514da 0x8c066871f02fa 0xee02682d1007e) (w 0x3363e983ad0fa9 0x87c0a282951695 0x2d4225417f82aa 0x23b462b85350307)))))) (q (q (q (q (q (w 0xfc011811d02fe 0x60a0bfc4ab0076 0x3842db81b58122 0x5ac08084ab11d6) (w 0xfc011817f02d2 0x136c5b5417f8076 0xc3432786630cf6 0x1a9c19682a90bc2)) (q (w 0x19d41768699081a 0x5340da82990aea 0x15bc034809111ce 0x23d40c2860f02d6) (w 0x15d424641b58956 0x15bc4738c57029a 0x6d40fd811d11ea 0x5fe01d817f0956))) (q (q (w 0x3343e9807d0549 0x120416f856906aa 0x1f3426c83d7059e 0x1a9c317863f1356) (w 0x1f543e187c70eb2 0x14d417683f10f9e 0x100405a84a507a2 0xe8c2de81410896)) (q (w 0x16402789cd06d6 0xacc62b811d027e 0x5fc007882f13b6 0x134168803f0046) (w 0x5f438c404f8076 0x1c840ee407d8d9e 0x772066c16d01c2 0x3340be86d901c2)))) (q (q (q (w 0x4dc029816d00fa 0xb4401f8023023a 0x60a066c04f009a 0xec066816b012e) (w 0x8c2db807c82ff 0x115c10b407d807e 0x1f4225844f036b 0x13c02682d102fe)) (q (w 0xec0b480e1001e 0xf0c288407d819a 0x113c09d81090896 0x30c2066c03b117a) (w 0x33410f80a7173a 0x1f603e804f042a 0x1f4369817d0e35 0x1f6027804d05a2))) (q (q (w 0x106c05a849f048d 0x271c195844b089e 0x1f6027803b00fa 0x336373817d0e5d) (w 0x1574271840d0b9d 0xa6c066825b02ff 0xb44027807d0532 0x5f437240cd809a)) (q (w 0x120c1d3417d8e5a 0x113c2b78273151a 0xb440be844b13be 0xec03e804f009a) (w 0x271c03e8299019a 0x113c0da80b4809f 0x336195844b00fb 0x144422a8483048d))))) (q (q (q (q (w 0x271c06680b5026a 0x113c027803d02ba 0x6f209ac03b0896 0x231457580d181a2) (w 0xf3c57689e10142 0xf40ae803f026a 0x26441534135809e 0x4d404780a30566)) (q (w 0x13c01e815d138e 0x1214115403b8076 0xf441e5856907ae 0x112c62b839f0daa) (w 0xa9c288820b1466 0x259c314404f8146 0x13c0db829702e2 0x28c01d804d05a2))) (q (q (w 0x5f6086844a826b 0x4d64e382b30269 0x6d639d81770da5 0x764034812f1129) (w 0xa64367822b045e 0x5dc07485ff039e 0x134168803f0046 0x5de01d81350226)) (q (w 0x60c1d681110b6d 0x133c39c827d00be 0xcac0bb8299119e 0x8c09a8113036a) (w 0xec02682d1007e 0x44605d80dc80bf 0x3a42ba87c50b6e 0x8c02f873f01ba)))) (q (q (q (w 0xec02682d1007e 0x4d602686ac80bf 0x20741208cab102d 0x75414c82a30f8a) (w 0x1cfc4078767007a 0x13401f8023102a 0x5de09a805f0076 0xa720dbc4ed032d)) (q (w 0xfc2db857b1626 0x6f414c87c4837b 0x4d40bb81d5039e 0xfc011873f01d2) (w 0xf401d804d05a2 0x271c051413580be 0x8a09ac13502ef 0x55e05d803f02ae))) (q (q (w 0x6f6225839f0da9 0x5c40ab85750e31 0x55e09a804d05a2 0x55c225839f0b21) (w 0x55e01d813500c6 0x71e225839f08b5 0x173c120825b0e31 0x1c44011810d0732)) (w 0x17c01e871b0e42 0x71c0b88727007e 0x134168803b00c6 0xabc13502ae))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,11544100999),(5,86871955923083),(6,11544101003),(8,11544101011),(10,657604719695413264),(11,1035949424625729650),(16,7261360160768999016160686343028808),(17,12214255649),(20,1035927981598785704),(21,1171591),(22,614080827263485433711994265625),(25,106391228158818840012849184),(26,1116995523670524024),(27,15101223119),(28,131956496031856),(29,10671554593),(30,1425454),(31,183),(32,4612203991214984937551),(33,113810125045905),(38,10201341985),(39,76170628544355401341272209),(40,4746653354684074017435684610555951),(42,1941675),(43,1085496714558021771),(45,1008893738242678880),(46,1053956125547126926),(47,11745296417),(48,168799163856272483143475468774585410043938),(49,1008893188419813409),(50,779210156911239307),(51,11275575435),(54,12987016787981636984849),(56,1080987615492989040),(62,1013431426019246237),(66,129204361502859),(67,871582331471045677205097463840),(68,6715330995445109481526),(69,96218610016391),(70,1040445877024596103),(74,129204361617547),(76,616531922665428433212449357856),(77,15100682354),(81,123708078530705),(82,927828394523099279),(84,17594266656782),(87,55009703816626138335404057),(88,657601420891930730),(90,14832746610),(91,15436726467),(92,1008920126656061536),(93,1925234),(94,15052993577441346977817),(97,2028471242300489109506482273075206),(99,579423645094208186041808314385),(100,72843979449445237241602194),(102,15101083805),(103,11745337497),(104,8670902055984293888134),(106,779206858309255306),(107,481917599077490714),(108,355810211233259546),(109,1360113478899384334),(110,128657894269024),(111,7711644332107869896850),(113,55009703816629986626101273),(115,3724613747799689189565418533813900939521941531),(120,16321753051493542756696070),(121,9298276038364058402988),(123,8892267506062165663886),(125,116561924391106),(126,70730646958599258543751206),(127,1747451637511462984),(129,563016481593237611),(130,1396198905330753591),(132,139103322104002),(133,623992510225348303166047518767),(134,1139534415615557826),(135,1008909131539685472),(136,123157047296096),(137,711654513233231905),(138,7342811701979354568379362254905374),(139,40684077965331),(141,139104395993282),(143,67706708605181391133728797),(145,13651113095330943262770),(147,1135039612953878697),(149,1823976542863319046),(152,282280555386451356831061598235),(153,136899734929424),(154,86321864515617),(157,1013426478418354370),(160,1013426478418247825),(161,1085484072456282306),(163,121510196502728),(164,463901001343385614),(165,1558357079889813530),(166,927821796849270862),(167,75263269939213095246716983),(168,8892384600202501546150),(169,11745411087),(171,74961555177791086543118369),(172,30226244894692669781499910),(174,12550791327),(175,1288047087694594070),(176,827016490425814969464474091574),(177,1288047087694561294),(178,11745460392),(179,12550791336),(187,15100780689),(188,14160723994),(189,121509726716039),(190,139103322046658),(191,85770296565875),(192,1139532212229529633),(193,15101182066),(194,80273610948643),(199,873790146729820294),(200,94018043199622),(201,873796743799586950),(202,124804368777350),(203,14905419600110310195234),(204,873791246241448070),(205,873793445264703622),(207,11543978123),(208,11544125608),(209,16644374680),(213,13208413748962376736809),(214,393712388513421051591813160976),(218,878288798419787801),(219,2028369720335754596056372753874959),(220,1121523315976298665),(221,70730646787462470421659686),(222,126458938376337),(223,96218542882955),(224,62265066808017147323080719),(225,1035927981128999046),(226,123709085106321),(227,123705662513182),(228,14228701299),(229,136355549880520),(232,8892285520462017511618),(233,17594266632214),(235,1085481871016657041),(237,16175120609),(238,3689614557359649275926),(244,13355924648407215857675),(245,7342497225311909192203862630547462),(246,14905446625006609326090),(248,8301976199303892484210),(249,1058472368484507821),(250,12765628834749975322653),(253,842260551895662620),(254,517972784979550255),(255,1053944579131293834),(258,517972787999858726),(260,1135043460572577885),(262,16979976358),(265,32437740757014),(268,113810125045895),(269,58829241442374),(270,5866582561836069412879),(273,1360112928808026126),(274,1288047087694594062),(275,9298276032309361516649),(276,8633913992245371199630),(280,1058452576805388430),(281,1085484072456175761),(283,563016481592795191),(288,2535581007247792588184223685558303),(290,108203325485551235583762470),(291,8855432565811024363635),(292,1099002567986659442),(296,626441790762723232196686372890),(297,1843293),(298,8486430097902803140723),(299,12483715218),(300,1053956125546889354),(301,1532018),(302,4612194978516896579613),(303,203417369329699),(304,1288072926284996619),(306,170427993702438),(307,19442292180409115892664142973989281819),(308,170427993604118),(309,1396146124410372118),(311,7261682063565781206096727329161263),(312,8634004054886901760030),(313,9187491980133577384130),(314,9150638968851158327395),(315,76171477229675386094485534),(316,1139547611030405333),(323,1414224298956513335),(325,114860719424487788259008541),(326,1414162721943142426),(327,347),(329,15705333875),(340,68727060914268),(341,96217939026059),(342,1085496167017078982),(343,563016481593196641),(344,16711540908),(345,139103321997457),(346,132506252230813),(347,1859771),(348,1134994527406342268),(350,1401000),(351,106394327265887860229415000),(353,954878033860771985),(356,1805998431794724936),(357,1121528813467484317),(360,10201333784),(362,1558296054108479519),(364,11544101031),(365,1008893188151312417),(366,11543978119),(368,132506990739537),(370,1468216364308684806),(371,1468229558448218118),(372,113652235457531251960594505),(373,136905372786802),(374,413),(375,1085491219147604110),(378,206716307144808),(379,1058460275534192779),(385,10671538203),(387,9298280541963484373107),(388,17594266599438),(390,208915598770268),(391,264949393471234821048244518918),(392,208915598835820),(394,12550791321),(396,15503450247),(397,1396172513025056790),(399,262473514573395310948597170186),(400,1058459725644046478),(401,1121528813869957288),(402,1013430876666192066),(403,11275575443),(404,3689785696343640236061),(405,123708951249053),(406,284758551601791844286963400718),(407,1630361895557636173),(408,11585951490389068701751),(410,1085496168090648672),(412,86871955939358),(413,85219332284463),(414,76171514195260714602004595),(416,563016481593106461),(418,716158662616424472),(419,9187564045424129196062),(424,960678044181284150342656262176),(425,1504246261309063182),(426,1504246261309030414),(427,1504245711217672206),(428,8634121188616502034547),(429,104580717400720310513418266),(430,8264916056526427529247),(432,128655344132268),(433,128655344132253),(436,936862533691891787),(439,15053052125886106181711),(440,2028481147332071270970216862179351),(441,563003285104230429),(450,7600878292668978028559),(451,72543814246066556087255072),(452,70729872118832601561677962),(454,132505044328590),(457,1585320401323032608),(459,132506856153263),(462,1040455772629549103),(463,15101141137),(464,13355960682153647923242),(466,208915598835804),(470,68727597850712),(472,68725987016736),(473,53332488683552),(475,3691397142),(476,3579082729849385910298),(479,9335133488916687601808),(480,1135039612685394076),(484,432),(486,138554908500083),(487,1892559),(489,563008782595235866),(490,117269752556264099083395151),(496,136899802144798),(499,8855364983771751915550),(503,420),(504,428),(507,68725986967626),(508,9297875171808539025424),(509,190221686292506),(510,190221686226970),(511,14094114963),(519,15053106169082507141192),(520,15052993577442286829597),(522,37782879821990900382539790),(524,1008913529519177761),(526,8855491060922825105507),(527,414376249654591519),(529,10671562899),(530,416),(531,136904231329888),(532,424),(533,58830046773327),(535,8389558369),(536,12987052816778924777545),(537,29319845686869884500394006),(538,3394570237169742635030),(540,1787947744971800582),(543,1823976541990764550),(544,1841990940500246534),(545,500916249596007452945182747866694723174472),(546,114860719424487788795879453),(547,1010265462141132823407404638240),(548,15503794291),(550,34155733486839824835149850),(552,1121530463741853896),(554,1135044009322422387),(556,4612194984015327518746),(557,1013431425616298014),(558,3383355),(559,13893181555),(560,8855491084563197567006),(564,53332220182560),(565,1747451636638908488),(566,11437499296285878313007),(567,15906201768),(568,1837523629186318408),(570,114363101986891),(572,1751918947952836614),(575,1010267275345448851108805279782),(579,76171514195260713998024819),(580,1769933346462318598),(583,255045873156951779398740230154),(587,921139219441970303187357958226),(589,563012083009781840),(590,1612416773058781282),(591,1085491219483205826),(593,13282160193960348811304),(594,121510196109427),(595,13282196226605859799080),(597,10671497351),(599,10551785325185745502233),(600,138554170097779),(601,517972787932479526),(602,2072690),(603,63779392733266),(604,13577312602188029493265),(605,53332488618016),(607,8855279415932480438384),(608,9297807598024261525520),(609,123707273224246),(612,14942425704640249831496),(613,4169428061659701960721),(614,9298239943588489093232),(615,92369581219870),(616,8633787881006215995425),(617,8264979100319846187040),(618,1711436585998639133),(619,68727262249052),(623,8302030238648714027038),(625,68727597850716),(628,544988887400448032),(629,96217938993297),(631,14351814606019314769930),(632,8634112154473641828406),(633,85219869155383),(634,1228871),(635,1080987619453108368),(636,9187564032779745771693),(637,4746544415961649948650768055918618),(638,139100435169308),(639,26391433527334),(640,1135039063399170220),(642,463901001410535438),(643,7464550728467797728603775821422622),(644,355810211233259542),(645,53331481591834),(646,3959767066),(648,1135043458022736024),(649,164713282907270876817350880332788600659991),(650,15200626076826045120544),(651,247605841542286926641138581510),(653,1823990286959992838),(658,716152614362857526),(659,4612231017208178204701),(661,108203104070562660382826534),(664,113648177709826069249294394),(666,63225878470682),(667,126458133069938),(668,76171182126842490523484202),(669,5111761502067953406028900836171802),(670,32437740757006),(671,871585959134056320822714048544),(674,109412398870107954765848623),(678,14295416946),(680,623996742093032377856596467912),(681,66528037625944),(682,623997044324487282064853745838),(684,6174687258),(685,138555110105300),(688,10671513714),(689,9298276019114752237646),(690,113810125013137),(691,563013732679901276),(693,9298280541963484291187),(696,1585320400450592800),(697,508960090113040416),(699,4612203994514123972650),(702,58830449360938),(703,13651153627726985224245),(704,59380809195562),(705,4243233054552072863763),(706,247715023680618510),(707,9187564043226246914162),(708,126455112769638),(709,517946396431867933),(710,10552375365456609140758),(711,10551893412126692392977),(713,1711436585663029293),(714,708169408146739452767197585440),(715,74962256181087482048905248),(716,5829873757560746246203),(717,76170591596808658854608926),(718,747788327911460538984306098190),(719,28723617905),(720,58827831894042),(721,931007081019862663705517760542),(722,193132550029904561722414415878),(723,106394770293986003725320208),(724,594281947732747471300585766943),(725,10552375365456609140750),(726,247603725516224686323537100806),(727,74961665795205130460020768),(728,10551749296938616569873),(729,15089887040847405711394),(730,1013393482733314071),(732,517973337956999210),(733,3547451),(735,6125857220424669676987534625079343),(736,262473514573408822846990909467),(738,96218408804497),(739,129196576137242),(740,1035930730847658157),(741,66801010747487710352638086),(742,76171181784504590567866398),(743,1116978477884399644),(744,68725986951200),(746,114857251103395488465649742),(747,11142315338119445266446),(748,3547423),(749,11275575350),(750,34758794277445106609111062),(751,96217939001483),(753,1008893737839968352),(754,102265050619931),(755,1135035761441497260),(756,76171182126842490523713550),(757,927843788423544859),(758,138550009200764),(759,3547439),(761,86447346507248549999345784),(762,1080987619452698768),(763,63225878470687),(764,139092180787226),(765,1504284744283185166),(766,62568368277671416878448778),(768,3547447),(769,1414190210337841178),(770,1597463),(771,20605366676720917908702815054700265506),(772,11476099098),(773,126455582408838),(774,13208332681418425950255),(775,80273610948709),(776,71284962740797043295051381917188612119),(777,37783396492987538063417370),(778,3187015),(779,6862900449929494741025),(785,12765628829252417183775),(787,262466865186225991416331452422),(788,94569275555868),(791,3514703),(794,113810125037703),(795,10671562767),(797,3039579),(799,3514715),(804,1504261104783188038),(806,3514721),(807,1035908187906162790),(810,12322934006825047416849),(812,614090803558139176332473483398),(813,3449191),(814,16174940265),(817,1080944184179867760),(819,15053083657681976754216),(821,3416427),(822,3481963),(826,702641815480746012),(829,1116972981198831736),(833,47153494062834282639138847),(836,3416435),(837,3449203),(838,8486322008206566809616),(839,2454453842597533747582325095989266),(843,8634112112688173015079),(844,1053922586415644778),(846,675590526942658574),(847,1666466560019808338),(852,7158178969948368552070),(854,123156577886304),(855,8855473083357954695207),(858,13318999609771288756258),(863,3394534208372723671062),(865,1053929179525505054),(874,126458669940936),(886,1504246261308645390),(906,11745353863),(921,2842959),(929,878288799226003489),(937,114852565094406983399596124),(943,623996742093032377856596476104),(946,8633787858466026315806),(950,172627285393437),(967,8892344068353730928655),(971,36574175471427284128497689),(972,128656753631382),(977,138553566331036),(1007,113810125070475),(1024,100957333674368742474727496),(1066,8855446057364291846193),(1072,1139547611097522345),(1076,9150621011629736509529),(1077,9150666047626010296409),(1080,1008908577555079195),(1081,16980385965),(1084,1049465169229766826),(1093,15100256337),(1095,3481959),(1096,4612194984015730008106),(1101,1228883),(1109,9150666050929376960608),(1110,10671562779),(1113,1711436585998581813),(1116,10551974489564368805902),(1117,10537107514),(1118,16175079631),(1119,10671571097),(1120,10671562894),(1122,113811198828698),(1125,1035927981598785695),(1126,9150666051479267508390),(1129,16175079625),(1131,3449143),(1132,708163969013848113975946240032),(1136,3416379),(1138,12322906979729724809230),(1139,1134987379708313724),(1140,1008886590141939808),(1141,837749804301860922),(1142,6862904954082770862138),(1148,3481903),(1149,67705712620638843091812430),(1152,819735405792378934),(1156,3416445),(1157,3514655),(1159,113812004135051),(1160,113811198918815),(1164,1597590),(1167,3383631),(1170,3416411),(1173,114363102470286),(1180,1711436585461702685),(1182,13208413754460270542886),(1185,8634112177563386011744),(1188,113812004266123),(1189,14295490707),(1192,138553498763357),(1196,136351657074840),(1198,16174129257),(1201,11585037195888675905567),(1209,6862832853051513225232),(1210,1693419988130209817),(1211,9298275992726473170974),(1214,13651153631026661179442),(1218,16175079569),(1219,12987016787981905428497),(1221,113810125013127),(1222,14020088509751603503133),(1225,1414193508872806426),(1227,16980582641),(1229,87421308977176),(1233,34458075586179676921987090),(1234,9298086821201158496334),(1236,1135035763790561466),(1237,1711436585461702748),(1239,13577366650333239574576),(1244,1368199),(1249,10671538323),(1250,74960116147105199498666038),(1251,195),(1252,1585335794821431328),(1256,12987070839973862826016),(1258,1558298802350678045),(1261,87421510361227),(1263,1843405),(1264,113811198828691),(1266,13892763783),(1267,1558304300445851674),(1272,6715263390866586460175),(1274,837755303000948879),(1277,190225578688538),(1283,100067102228534),(1284,13356005721448725102666),(1285,136905372786896),(1287,12322780866295170981919),(1291,1135030262003638302),(1292,1558314197057093658),(1293,1080987069696835665),(1294,114363102093451),(1297,13577312604388663763017),(1298,13577312604388730871887),(1299,10671595667),(1300,12987052816778052313120),(1304,1843281),(1305,1121520016502046865),(1306,13288923274),(1307,94569275572254),(1309,12322933991431280402446),(1311,1720455),(1315,126457931743432),(1316,129204831092790),(1319,4612167947022185611293),(1320,69520909405706185534914662),(1322,16174129233),(1326,7302553858654636807934968194465862),(1328,128108541395150),(1331,136900741677086),(1332,10671538315),(1337,14295441555),(1341,1135020362305347662),(1349,1612398074985766950),(1350,138553297805468),(1353,1302663),(1354,8855274878243026100282),(1357,1504261104783187982),(1358,127005338452137),(1365,680007),(1368,8633778867209890963487),(1372,14094164121),(1375,1008893188419747873),(1376,679959),(1377,10671570959),(1378,8560329705972183711912),(1383,8634112156672665083962),(1384,91277847448039477437923375),(1387,1612416766616059942),(1388,13208990287230585585702),(1392,136904902541418),(1393,8523413689381267292294),(1397,579425458483194356600140841094),(1398,13892837511),(1401,138553566240924),(1402,69518621698681120282239015),(1404,123152953589856),(1405,100615985537169),(1407,8855274904080005603375),(1408,9187564044322872877229),(1409,1396179110363324454),(1410,199027308748835),(1415,1135039612953886892),(1416,113808983597131),(1417,8486511180284925698087),(1418,1085496165607530621),(1420,927828394320977935),(1423,1396179110363324438),(1425,12322934001327489499150),(1427,128655344132262),(1429,11745444009),(1432,1008908581582118970),(1434,102266125484090),(1435,136905372803247),(1439,138548934877277),(1440,8264857502583775559738),(1441,138554640253097),(1445,10403102867),(1451,12987016787981905813536),(1453,1302675),(1455,1044962120163614886),(1459,1135044011470176425),(1460,128655344132265),(1465,1558304301116940314),(1466,1414189110826254383),(1467,109412398870107956040917039),(1469,13355929156955920621615),(1471,96217938968721),(1473,1080981022584717456),(1474,1135035757279961163),(1478,129203220398110),(1481,8855364996965891448886),(1482,7600878300365559554063),(1484,9298167906338033598497),(1485,13208386729564038815782),(1486,102265051635847),(1493,11745214503),(1500,37783101309056312685486112),(1502,136350985945208),(1513,9150404784419448447030),(1518,1558304300445458443),(1520,8855148803289835233310),(1522,86869069873182),(1523,208915598835809),(1529,128654404550762),(1531,113261241761870),(1532,75264524642109965081100456),(1533,1008919573410086987),(1538,12987070839973862440977),(1539,8633913996085943459883),(1543,8264843986837359870045),(1544,123156846411872),(1546,86871888060443),(1549,16980517096),(1554,126455381295206),(1555,9150620988537844391975),(1556,13651108582381641228307),(1557,132506722099345),(1560,10671571079),(1563,1067467472507117710),(1571,102816082436235),(1575,87421711687819),(1576,1522279352187379730),(1579,15101190289),(1589,37782510891627869292978198),(1593,91279765927437541271003163),(1599,1053944579131539622),(1604,1121528812259319953),(1607,1134993974026280990),(1608,1080949679992332315),(1611,1053921482944110608),(1615,837769589873172507),(1617,995412625906122888),(1620,131952939434096),(1621,138554640253160),(1622,1135035756072149085),(1624,16175136941),(1627,108203104088588605979025455),(1633,7600896314764337471503),(1653,1135009369000501275),(1654,9150422813660022513722),(1664,9298240005716868702286),(1672,8855148809893817745441),(1673,136351992578168),(1678,1035913683047768091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18a42c282970bc9 0x315c38e827d00fe 0x3a402f803d02ae 0x5c4225803f0046) (w 0x4d4031839f038e 0x17e01d804d05a2 0x18c02f89851a21 0x1f202fc03b026a)) (q (w 0x13416881b50656 0xec02f82db0226 0x18e2448620809b 0x17c16d804d0895) (w 0x271c066403b8076 0x17e2e7872e809b 0x1b3c2b385751561 0x1b9437384c10a4e))) (q (q (w 0x9cc02f81730dc2 0x277c546845b074e 0x6043a18401089e 0xfc011804d0896) (w 0xffc0cf868280fb 0x116c4ef829702f6 0x1d0c24f83cb11a6 0xec225844f009a)) (q (w 0xf458c85848227 0x1a0c070819f00ae 0x26a40bd83ff07b6 0xf2c45e818113be) (w 0x113c08985e5093e 0xfc011804d0e86 0x112c03e88d308b6 0x96c12b40578076)))) (q (q (q (w 0x4ec1e780f5002e 0x113c22580b503e2 0x1343a18057002f 0x311c0c740578076) (w 0xfc15b8b5f158a 0xa9c04280d480fb 0x1612042c44f038a 0x26a205ac5dd1986)) (q (w 0x179405a803d010a 0x26c0e3827b00fa 0x277c0bd8c570daa 0x72c0e280e114e6) (w 0xe8c225814104fe 0x271c03ec39f089e 0x15c04d844b0302 0x5dc01f80230076))) (q (q (w 0x9ec01d405780ae 0x2d614f85ec810b 0x1ab206ac0850546 0x21402b80d5080e) (w 0x1a6430980ba81ab 0x3245de8ca90552 0x2cd4097800704fe 0x2fcc0f2803c800f)) (q (w 0x16ec4c980bb0bce 0x4bc16a841f0c82 0x2d4003889b166a 0xa7c2678067064e) (w 0xfc01180d50546 0x1e14c80850076 0x18a451b81751821 0x3260708268816b))))) (q (q (q (q (w 0x185c05d859909a1 0x2e641a0870f082e 0x2d43a682a1052e 0x1cfc01d827b04fe) (w 0x356003870f00ae 0x15c00380850169 0x44e2688814810b 0x14d208fc11f0e3d)) (q (w 0x35408f86170bca 0x15c14b803f0046 0x2be2042c085000e 0x8c1508b990482) (w 0x1f144078767007e 0x214088803d01aa 0x2d2088c057000e 0xec08880b584f6))) (q (q (w 0x15c40b800700ae 0x44c4a882a88223 0x15c1508b990176 0x44405a81750e52) (w 0x35402b80070076 0xa5c05a4111810a 0x1c01d81110227 0x17942c2411180ae)) (q (w 0x38408c80b300d2 0x8c28f82330a9a 0x21406a8419007e 0x83c01d81110226) (w 0x2d400380570422 0x1e02b80070076 0xa7c13d835d099d 0xec02b8007157e)))) (q (q (q (w 0x15bc29a88ea800f 0x21613d801080af 0x2304029863500ad 0x29a02bc8bf023a) (w 0x14c042805705ba 0xa8402bc8bf1182 0xec003803f0046 0xa8c0a240b3896a)) (q (w 0x2cc0ae82a1010a 0x1c45f88c100a6 0x92c12840b38076 0xf404288eb096a) (w 0x2dfc255829b0542 0x3e401f80230166 0x22fc08e88c100a6 0x2c2011c03b000e))) (q (q (w 0x2c61f8863f16e6 0x53447388e9080e 0x22fc08e8053010a 0x2304048809b0956) (w 0x2ce2b0819a8137 0x246445f80530136 0x26e07c88c10956 0x1414f82970289)) (q (w 0xb7446088bf00a6 0x156c0bc8248800b 0x64c474840704fe 0x14c042819511ce) (w 0x153445f811d1182 0x1407c8919002e 0x2cc01d80070046 0x22fc4608053000a)))))) (q (q (q (q (q (w 0xec00380f91232 0x1c211803a810b 0xfec31d897c8167 0x112c21788e8816b) (w 0x150c0298ab9094a 0x9fc05988e70cf6 0x1c45f88c100a6 0xac04280230076)) (q (w 0x1e01d80071182 0x1d22011c4a502d1 0x8c1ed403b8b46 0x21660a85348047) (w 0xf2059c54108a1 0x325c1ab40d58126 0x2ac0d641119476 0x289c4758afb1202))) (q (q (w 0x2c2089cc4f0956 0x12ac6278a27023a 0x5340a7802c8163 0x14d425a83f90162) (w 0x23ac57d89010156 0x266c07c84ab144e 0xb6089811d189e 0x39422081e30a19)) (q (w 0x26a058c0bd01d6 0x2c41a282a30a6a 0x2bec480800703ba 0x289c62781850c1e) (w 0x23c0a6803d0956 0x5a40b68565023a 0x289c62788eb005a 0xa6402d802d8956)))) (q (q (q (w 0x23417983888137 0x1c25d408d8006 0x34c34c40b18812 0x2ae445f802b00a6) (w 0x2b042ac40539182 0x2c34c40d383a6 0x2e1ed8a3f01ea 0x25f45f982a1108d)) (q (w 0x1c9c00583a904f6 0x1ed43e6824b0b16 0x21140298747007e 0x2e212868904fe) (w 0x211c072c543085d 0x2c13f88450ade 0x15bc58a88468017 0x3d665683b281d7))) (q (q (w 0x96a089c00b0969 0x4bc069400b8016 0x44c00587cd195a 0x2e0298747000e) (w 0x1d1a029c3750975 0xa8c39341139172 0xec41d988470812 0x2840894119800e)) (q (w 0x1c1401f87b500d2 0x11bc01441138016 0x12c459b82eb0a3a 0xfc4cb8b6701d6) (w 0xa8c42340eb908a 0xdd405885d10e4e 0x3ac4208007100a 0x464005870507da))))) (q (q (q (q (w 0x26e413e81c281d7 0x242c089822f007e 0x211407583cf07e2 0x2c382811907da) (w 0x1f3458184b481d7 0x1ed441b81af0ade 0x3ac01e83c90c02 0xfda089c03f079e)) (q (w 0xf6c1d485590b82 0x17441f283eb0192 0x44c4238cad0762 0x1c41183c90c02) (w 0x6bc1a4800b0e0a 0x3ac01e83cf106e 0x1b7a089c03f0f6a 0x1c9c058837700ca))) (q (q (w 0x2bc3a3819d00ce 0x20140058705007e 0x3ac01e80070226 0x75c36f411995c2) (w 0xdac1bb884117e6 0x10240588b5704fa 0x201400582ed0c8a 0x17ea058c0070226)) (q (w 0x1a640398377020e 0x1c9c04d8a270dbe 0x18bc3a381190162 0x44c40283f1015e) (w 0x1c1401f80070876 0x1ce075803d0016 0xfb400382a301e9 0x2c3828073108a)))) (q (q (q (w 0x10241d940af8e4e 0x1cc42283ed000e 0x2e0058705015e 0x12ca057c12903a5) (w 0x15f200dc01b003a 0xf200ec0470092 0x1cc40a40b183de 0x3ae01f81f280e7)) (q (w 0x88a07ac37f08d1 0xdba089c189030e 0x8b401e41198882 0x1e941948716823f) (w 0xff209ac7af0eaa 0x1eb20a0c4bb0696 0x28a42894135826a 0x15c43e387d30f4a))) (q (q (w 0x1ef20a2c3f10c9a 0x50410484070c22 0xfc4485822503a6 0x5160a287c48283) (w 0x1f34218868f0855 0x101c4e487c70fa6 0x4bc0948ceb0ae2 0x2aac324414f90e2)) (q (w 0xdb4209839282af 0x1f3c1ba84e882e3 0x5ce3e187d30f8a 0x5d623284671449) (w 0x28a423883e3088d 0x3bc0b1417782e2 0xf8c1f4844282f7 0xbb40b985730cfa))))))) (q (q (q (q (q (q (w 0x1f3c3e183750f8e 0x1f542a18be682e7 0x60617686a70fa6 0xfc431f812f0281) (w 0x78427284c68283 0x78410384c6830b 0xdd40738b56830f 0x64e0a18366831f)) (q (w 0x676161892b01f5 0x67e3da89e70f55 0xe441c6855105dd 0x6d620380d2835b) (w 0x101c2e9892513f5 0x7165ee84ee8387 0x72e16383330885 0x73e5f9821b17ed))) (q (q (w 0x1f0a0eac5d10fa9 0x1ec0bd41d7952a 0x45c130847880f7 0xc5c48583d505c6) (w 0xfc4234821b0976 0x1f2c3e181d70f9a 0x58a0bdc7c70eb2 0x247c32885d90dda)) (q (w 0x6d440641dd8c8a 0x12d43ea41e1896a 0x7be0eb85d103c7 0x1f541d88c5107ed) (w 0x1ec0008633096a 0xc5c485811704c2 0x1f0c3d287cd07e2 0x29842b440018eb2)))) (q (q (q (w 0x11441d4869e83e3 0x22443c241f3948e 0x6260c4818d0eea 0x5f622489c702f9) (w 0x277c06683cb0859 0x271c07083db0896 0x634066858c831b 0x5f41f8890b138e)) (q (w 0x1ef41cf810c82fb 0x60a107c3850896 0xa2c38e417d82fa 0x2643e74217900a) (w 0x101c03982eb03ae 0x5f43e284b50faa 0xea431140998176 0x3841f8863f07b6))) (q (q (w 0x203420382d4843f 0xf6c10f83a90ffa 0x84c07080bb00e6 0x12d404c83f10c7e) (w 0x12d40a7407382fa 0x2ec17681d30c8a 0x1cc0be82130f86 0x53e06e803c8133)) (q (w 0x12d40a0421f8b2a 0x2ec0aa803f043e 0x78210fc3f11216 0x55410f87fd0bd6) (w 0x1f0a0f0c07302fa 0x2640f08759028a 0x1ce039817d007e 0x1ca04cc27f0de5))))) (q (q (q (q (w 0x9fc37a41e18bee 0x2bc22080bd043f 0x242c13087590f8e 0x3a410f40bd87e2) (w 0x1f0c03d80bd043f 0x242c0be81e10f8a 0x3fc1a840bd87e2 0x9840a280af08f2)) (q (w 0x1f0c514857100f6 0x1f1c3ac87d30f8a 0x191448580bd03c2 0x5f401f82ed07e2) (w 0x4d41518140817b 0xfc3d287ab0f5a 0x101c22687b68283 0x5161d487bd0ad6))) (q (q (w 0x15b40cf873302c1 0xea416f8145132e 0xfc3d583db07be 0xdac5058b92828b) (w 0x176c38b4161807e 0x3840b084330812 0x327c0a0827d028a 0xfc03980bd0f5a)) (q (w 0x31fa039c3cf02fa 0x238410b40bd8416 0x1ca0a2c909124a 0x2c40a4073800e) (w 0xfc64f85a082c3 0x5f4125896282fb 0x67e0b083c90b76 0x78640f8241107d)))) (q (q (q (w 0x82e11c82350a2d 0x58210bc1b50f79 0x11ea0bec03d02fa 0x784105846508c6) (w 0x13fc0c583ef0cb6 0x6d4426418b83ca 0x1d40c5881703c3 0x35c11280ef04c6)) (q (w 0xfc4485812f03a6 0x584039817d096a 0x5f6003803d033e 0x327c0be821701b9) (w 0xfc09a82a3007e 0x62e0da883e826b 0x103c5ab89870101 0x20621c84410b86))) (q (q (w 0xf8c4d181c508d5 0x9fc429855307d2 0x6d4419870d0a16 0x3740b081890a6a) (w 0x3a407683f10c7e 0x4bc0c581e103a6 0x1cc09a817d01ba 0x5f409785f882fb)) (q (w 0x12ea09ac007026a 0x85a0bec37b0396 0xfc29a87ad0ada 0x4d405d812f026a) (w 0x6262fb80ba826b 0xf6c13c83cd08a1 0xfa407a418b85a6 0x4d6003813481eb)))))) (q (q (q (q (q (w 0x9a20cfc03f193d 0x1a411781c5834a 0x8b20f0c3090397 0x242c11280690c12) (w 0x16e2105c12f07e2 0x24c07b421792ba 0x4bc2d04221872a 0x82e0b0820b007a)) (q (w 0x67e0cf81898312 0x1eac07180990281 0xfb40784099807e 0xee400c806b017e) (w 0x70c1d48225016a 0x1ef420380e107b6 0xfc15887bb0eaa 0xe94294828c8033))) (q (q (w 0xc7c47089090096 0xe041be85d30756 0x31ac0af84350d7e 0x15b43de8019080e) (w 0x2641a482210d9a 0x82c0758135097a 0xfc0cf81890f5e 0x6610580bb00e6)) (q (w 0x1a41ca814b06c9 0x16c411287ab0d9a 0x242c31f8c9f01b2 0xf42b683f10f7a) (w 0xfc09a80190312 0x14d43d640198416 0x660cf8019007e 0x1c00c80bb0415)))) (q (q (q (w 0x1ae0bd87c48033 0x6ec5cd82ff05c9 0x14ca04cc7cd0f96 0x264131852f04ce) (w 0x1224310806b0692 0x1f2c3ac80ef01da 0xfbc345865b0f4a 0x2663e68acf003a)) (q (w 0x1ae039801900d5 0x100c07f83e9092d 0x1b44c38c0507e6 0x2bc34a85a508f2) (w 0x6c03583490256 0x2b3c00e80990612 0x1f143e587590f8e 0x1a2c17686450f9a))) (q (q (w 0x1f3c039803f07de 0xc32035c2150032 0xbb435384dd080e 0x1f343e2806b03c6) (w 0x6ea035c0190f9e 0x74c0708bab09ea 0x242c035822500d2 0x1b6039801907e2)) (q (w 0x1b404cc1b503c5 0x1ae00c87c500d6 0x3bc076806305c9 0x2be2bb860680db) (w 0x1e41268243061d 0xfbc46b830904d6 0x12643e980af043e 0x1f1c13781bb048a))))) (q (q (q (q (w 0xfbc32d87cd0eb2 0x1f2c01f87a5035e 0x1b423e40af80e6 0x13742e88a230a1e) (w 0x179409685051176 0x1f343e2875902b6 0xfbc32d82ed0cfa 0xfc3d287cb035e)) (q (w 0xd2404c801900e6 0xf405787c503de 0x9a400c87cf00d6 0x1f2c035803d035e) (w 0xfc1f788d70f4a 0x1ae003801900e6 0xcfc23e82df03a1 0x148428f80fb0926))) (q (q (w 0x153404cc1430f32 0x1f143e080e10002 0x1e940d783ef0cb6 0x1ac03987cb007e) (w 0x1f2c0d782690032 0x641f788d70f4a 0x542057c073007e 0x153404c8143034a)) (q (w 0x1f2c3e080e10002 0x641f7865b0f8a 0x2bc01e8073007e 0x2bc01e81e100d6) (w 0x641f788d70f4a 0x4b427d4001807e 0x1d641a48c2b00da 0x2a6a04cc03f0f4a)))) (q (q (q (w 0x330c1b8832d087a 0x1f1c0aa80990f86 0x18bc3e687c50eb2 0x124c10a806b07e2) (w 0x1e940d781bb05fe 0xfbc32d826f0f96 0x640398001007e 0xa841b987d48133)) (q (w 0x2be0a88c7f06d6 0x1314208804b0881 0xdac26d84bb0b72 0xbfc24985210a3a) (w 0x2bc0d281bb1736 0x26401e80cf0e32 0x3bc07480ed0dea 0x1e943e587590f8e))) (q (q (w 0xfbc32d87cd0f8a 0x1ac01f84250cd6 0x640398001159e 0x124c61586ce8097) (w 0xfc1378cc300de 0x2e6a04cc07302aa 0x8b40d281d9042e 0x1a404c803d045e)) (q (w 0x1f2c000804b0612 0x641f7865b0f9a 0x6003806b00e6 0x10fc0f6404b8176) (w 0x52428280470406 0x11e07680ef02b6 0x142c3e980f508d5 0x13bc0ce83bb0316)))))))) (q (q (q (q (q (q (q (w 0x1a403a8cc30642 0x132c3678047044a 0x1d643e387c102aa 0x425e87c50f96) (w 0xfc448587cf0096 0xfc3d280e100e6 0x1b449e406b8032 0x2661f7865b01ea)) (q (w 0x62c2b6845f090d 0x1f4c0968098815f 0x1f2c3ac8349015e 0x1f3c039804b0f8a) (w 0x6401f87a501c2 0x63c1c340998002 0x1d643e380990f86 0xbb432287cf0f8a))) (q (q (w 0x641f8862f1216 0x1f4c27a893c8133 0x1f3c02587cb015e 0x407083ef0cb6) (w 0x5ca05ac0730032 0x110413f87d302ee 0x89405a87c300ee 0x1f2c3ac87c70132)) (q (w 0x191400084bd0f8a 0x1cc1f8890b05da 0x3a437a80ed01de 0x26600c803f0f4a) (w 0x2d6176867d02f9 0x4b4071c1530449 0x150c05a846b09de 0x14c407a8553078e)))) (q (q (q (w 0x1d643e380af0fa6 0x12c25e87c50f96 0x242c176869b0f9e 0xf4070807307e2) (w 0x2640d2800100d6 0x12e01f80190f4a 0x1dc11280491645 0xbb4322818e8093)) (q (w 0x38c1f8890b0c5e 0x69402587c3070e 0x1f1c035803d0132 0x242c3e787c50eb2) (w 0x62a025c01907e2 0x72c3d2406b8192 0x1de18483ef11ae 0x266025803f0032))) (q (q (w 0x1f2c04c831b0079 0x12c1f788d70f4a 0x1c039803f0032 0xdac59884ba8097) (w 0x16ac03480f70133 0x242c02587c5019e 0x1e9407486f507e2 0x189a057c019007e)) (q (w 0x8942858a1900ea 0xf42b680470faa 0x1f2c3ac8349015e 0x242c00084bd0f8a) (w 0x3bc03983f10c7e 0xfc00c87a501da 0x1a413d8230815f 0x43e080cf0b56))))) (q (q (q (q (w 0x3a437a83f11216 0x2d600c803f0f4a 0x38e01e804701b1 0x1d6405787c3016a) (w 0x643d280730f96 0x600084bd007e 0x1de01f801900ee 0xe542498a8b06cd)) (q (w 0x330c03786cf1856 0x1a403b803d035e 0xfbc32d80010612 0x1e9403987cb02aa) (w 0x1c025803f0032 0x6617885ca8003 0x1e8c01b83dd15e6 0x424195844b00fa))) (q (q (w 0x40aa80e10b6a 0x12e01f87a50f82 0x4025832b0b19 0x1de1f8890b0f82) (w 0x1cc13d80eb1669 0x401f87a50b6a 0x1f2c3ac84bd01c6 0x2be01f87a500e6)) (q (w 0x182c075808b02c9 0x163c034803d0d9e 0x1f0c05783090a12 0x1cc1f8890b00ee) (w 0x4ec00c83dc80ef 0x112c01b89190716 0x42da8c57089e 0x1114524401981c2)))) (q (q (q (w 0xf24353863f0b76 0x130c38b82ed07e2 0xfc03b80010032 0xde05d80770426) (w 0x1084086801101bd 0x9ec075818d0023 0x16d422780e11232 0x1f6159807c8117)) (q (w 0x4bc06c88d90146 0x2464225808b007a 0x1dc00081550b6a 0x1cc1f8890b01c2) (w 0x11141074073806e 0x1ea426187170a7a 0x1a9c31f85bb00e6 0xfc22e83f10792))) (q (q (w 0x2ec01b80770002 0xde00380770426 0x74a039c32b0001 0x4243de40198032) (w 0x643da87170516 0x18fc2dd86a70096 0xfc41e482ed03a6 0x1794000803f006e)) (q (w 0x200cc00700e6 0x1f42da404b809a 0x1794000815503a6 0x94c5b9404d8096) (w 0x1ed43d583f10c7e 0xdc000803f009a 0x13602585e50032 0x2e0c21682a10021)))))) (q (q (q (q (q (w 0x112c22789df04f6 0x40e980e10b6a 0x13402585e50032 0x442d487aa8023) (w 0x6401b803f009a 0x51440640118096 0x4600380108033 0x328c2e5802507b1)) (q (w 0x234c08d87a30796 0x74c07085b50896 0x4008804b0bca 0xe1429e4025809a) (w 0xfc02680250f4a 0x1c0008011117a 0x4bc30281d28003 0x600080070f82))) (q (q (w 0xce41f082a304ed 0x4608e80010086 0x439c897302d5 0x940088c14804b) (w 0x47402183490156 0x9604981fe8023 0x1ce425e853517c9 0x286201bc0110002)) (q (w 0x15b43ea81d51622 0x441f8863f0f8a 0x442e380370122 0x101c46085ae806f) (w 0x6fa025c7c50faa 0xf4049802516d2 0x42d08738804b 0x2872026c02502c2)))) (q (q (q (w 0x23447588ed0132 0x1f1413481af0f96 0x24401283c90c02 0x159402180cb01c2) (w 0x44012804d0b42 0x1baa008c03702c2 0xd044ba870f0672 0x1d3c012c74d12ee)) (q (w 0x27842fe822e806f 0x21542df404d8142 0x2dd2039c7c5066a 0xdac1a340778496) (w 0xdc60285d10e92 0xfc4326856d0e9e 0x436282ed0d36 0x2ec00880010e7e))) (q (q (w 0x1f615184b0806f 0x6bc030c0610c19 0x196c3a2811508a6 0x1d04212866b07de) (w 0x3052045c1e50e62 0x439c853500fa 0xa2c1b1870e80fb 0x18fc01e84b50e9e)) (q (w 0x1a9c1e485bb07e2 0x584000873905da 0x2b440568148811b 0xf3c3a2409183ca) (w 0x12d43a785d10122 0xdc0b0807d011a 0x439c873f0d8a 0xde00883c90bde))))) (q (q (q (q (w 0x1f541b583691431 0xf3c575407d83aa 0x1f42b6804d0006 0x28408e85350f8a) (w 0xfc431f803f118a 0x3244e188ea8007 0x1f61e4860115da 0x1f2c1b581af05ee)) (q (w 0x20fa046c03d03aa 0x6bc34686af180a 0xfc0728c268123 0x180458181af107e) (w 0x162439240938792 0x24c222809984fa 0x23458181af107e 0x16ec30083f10c7e))) (q (q (w 0xf417686a70792 0xdc2b68003079e 0x111405c871e811b 0x15b404687c5103a) (w 0xf242dd83f10c7e 0x23601b82ed0d4e 0xdac234805719d9 0x9143e782a1055a)) (q (w 0x56202bc7cb0fa6 0x261c28a801b0806 0x265c57f87cf0b3a 0x11dc16f82ff00ae) (w 0x2b3c13787cb0c1a 0x19341768349007e 0xfbc32d85ef07e2 0xf403b86cf0f8e)))) (q (q (q (w 0x1f141e783c90b76 0xc01e816100ee 0x9ba02bc3c90b76 0xe0c3e783cf0cba) (w 0x1b3c02b81d506d6 0x2340b080770f8a 0x16ec01f8003007a 0x441f7865b0792)) (q (w 0x15e05d8003806e 0x132046c0030969 0x136462891100b2 0x1a40b5833b0095) (w 0x193401f80910b3a 0x5841e485ef07e2 0x15844754059807a 0x12e576804b012e))) (q (q (w 0x1a4460895901e5 0x24e01f81af0bae 0xdac2b08a51117d 0x20fc4e485d110d2) (w 0x2bb402c804b0126 0xf242f783f10c9a 0x12e026803d02c2 0x16601e807302c1)) (q (w 0x1804039c0c902d9 0x175c03e40938792 0x6bc0498069012e 0x26203ec3c90bde) (w 0x24e3e5883f0516 0x1674039c06900e5 0x1f40494099807a 0x13401e80590096))))))) (q (q (q (q (q (q (w 0x16ec2f783f10c7e 0x58417686a70792 0x1a419d816a8097 0x1661e485ef0bae) (w 0x15c04683cf0095 0xe00880370006 0x1b143a48c050e9d 0xde4f080d08023)) (q (w 0x65c247851b0b05 0x1c5c092853a8097 0x1f613e8a0680af 0x39438b87bb053e) (w 0x18fc2dd87bd088a 0xfc41e486a70ada 0x2ec01f87a505da 0x180a046c03f0f5a))) (q (q (w 0x7f4025818718e6 0x17bc2dd866b063a 0x10942be81a90362 0x13c42dc80590792) (w 0xfc3d987550f5e 0x2bb42b085248097 0x1f7c01f80010e6e 0x12d43de828b0e2e)) (q (w 0xbb431f85bb0d4e 0x301c02583f10792 0x2340b0804d007a 0xfc00087370f4a) (w 0x286a001c3cf0006 0x12e2cb84bb09d6 0x24e327846d11d5 0x1d3c22e869b0049)))) (q (q (q (w 0x28607582b0804b 0x18045498b5b0125 0x33b41c340938792 0xddc2e888e68157) (w 0x29ec59f83f9144e 0x24e049803c815b 0x23a2057c1d703a9 0x1c3a04ac0950e2a)) (q (w 0x16ec353844507c2 0xf2417680250c7e 0x439c874f07e2 0x2841988180816b) (w 0xf242dd86010ada 0xb40d78d1c8143 0x60429f8b030a6a 0xf2430083f10c9a))) (q (q (w 0xc6c3e540b9807a 0x3472065c3c90c02 0x2c0c29a81af00ce 0x3e405c827d0196) (w 0xf40498a6901c2 0x15b41e486010142 0xf2050c56d016a 0x1c7c5898a27012a)) (q (w 0x18042dd84451606 0xfc41e486a70c7e 0x1cfc3e2881d08ba 0x15b4000803f0142) (w 0x2861bb85d0812b 0x12ea04ac0030129 0x19d205ac3e7142e 0x239c331814d04ba))))) (q (q (q (q (w 0x12ec50d809b16b6 0x3841db40b9815a 0x92c05c80cb94d2 0x2a4c00080b5015e) (w 0xc2b68001016a 0x8dc213881a815f 0xf242dd876d0e3e 0x2bc3e2881d0496)) (q (w 0x39447340af8ada 0x4744fd40b98cf6 0x2b405c810102d2 0x2a4c06583f10c7e) (w 0x15b40c080250496 0xc8a05cc0030002 0x32e13e84a91962 0x1f1440e82371035))) (q (q (w 0x2bc2b680cb0172 0x13842d94095812a 0xf1451284710a8e 0x3d40d5832f0a5e) (w 0x1d942b98b57092a 0x1d143a4874d0496 0x1d0439887390e7a 0xbb433e83f10c9a)) (q (w 0x19ac1f7868b0cb6 0x18dc54d40af884a 0x2ae3e181d70156 0x101420180f50041) (w 0x201c4058453092a 0xfbc32d88030ffe 0x19ec3cb899a8043 0x1c545ad82550c9e)))) (q (q (q (w 0x198a05cc001015e 0x2bc38a80b916b6 0x13cc2ef40b98002 0x12c01080b901a3) (w 0x18bc0558077007a 0x2bc1e485bb07e2 0x254001800102c2 0x202c4d281228043)) (q (w 0x1dc01e404b9006 0x15041d481f08157 0x1d94057c52f0a66 0x1a2c39c87450496) (w 0x114c05740b987de 0x1a2c3e188030496 0x126c24b40af87de 0x7c42b483a90926))) (q (q (w 0x55c25b40d98aba 0xb2434980d90a82 0xf1419781f305f2 0x2b3c1c381d716ae) (w 0x193431787c70f9e 0x19ac1f7868b07e2 0xb7c0e740d9884a 0x37e13c82a10392)) (q (w 0x37c59f82ab0159 0x19341ba8b5704fa 0x405c871507e2 0x2d6c068866281bf) (w 0x1dc01e871501be 0xf242dd80af01b2 0x2540b080210172 0x2dea010c0010006)))))) (q (q (q (q (q (w 0x2c4c0f28b7700c2 0x3744098943007a 0x203c3e28767102e 0xfbc32d8161007e) (w 0x25401084250cd6 0xf5430a88008043 0x1d041f8862f0d86 0x2a6c4768ac280c3)) (q (w 0xfc4317831909a6 0x439c81d70f86 0xbf432440af82c2 0xf9c2b98b5700c2) (w 0x584000873d0e92 0x11cc1f8864d0c5e 0x126c106880c80c3 0x54c1aa40b9900e))) (q (q (w 0x124c16f8a1b0172 0x69424584910b8a 0x58403b8b03007a 0x18041f8862f0526) (w 0x2bc03083c90b76 0x8601080950006 0x843e280dd0155 0x2540b083c90b76)) (q (w 0x1861b0803c8043 0x942bc82a10116 0x58400087390e7e 0x22e01f88ca804b) (w 0xcd426982a303a9 0xf4137849305c2 0x13140ec84db0116 0x58401f83170742)))) (q (q (q (w 0x109433583ef0cb6 0x2b3c3e587c3004a 0x69405e808a8157 0x2ac03b8b03007a) (w 0x16ec3008161004a 0x2c0453340258792 0x2ae4cb803f1956 0x92c0558b750079)) (q (w 0x22a055c0010e72 0xd34196408b857a 0x1f5430681d5080e 0x1d643e187cb159e) (w 0xf44cb865b0f8e 0x16ec1f780ab0116 0xf403b827d0792 0x9f405583350116))) (q (q (w 0x5841e485bb004a 0x306c2568b34804b 0x9601284b10542 0x2c0c01e81a5164d) (w 0x18042dd802500ee 0x25400181610792 0x9605d80218042 0x65a04ac0210969)) (q (w 0x157c26488b30b26 0x28a45ab84dd0942 0x1d343a785070ae6 0x1d04398873d0e92) (w 0x1a9c33e83f10c9a 0xb450d40ab85da 0x1f0c40680190ba2 0xac0564019884a))))) (q (q (q (q (w 0x14fc45f88c1026e 0x19345ab8951005a 0x22b450c40af87e2 0x21341d8831710d6) (w 0x2ac31f8019015e 0x2ae0b0800107e2 0x1d246478bb90e9d 0x2be0b080010e7a)) (q (w 0x9f40338a930159 0x19e0168a1b0976 0x75c426828b0e51 0x18fc59f84bb16ae) (w 0xf242dd83f10c9a 0x6403382ed0d4e 0xc05580af02c2 0x42a00cc095004a))) (q (q (w 0xf406386d700b6 0x1cfc06e87fd103a 0xc00080950032 0x4c41ad4019804a) (w 0x323c2e883b104e2 0xfc431f864d02e2 0x1d0439c873d0e9e 0x34053405b8002)) (q (w 0x9ec4608005019e 0x1614f802d0a7e 0x19e45f89f51181 0x193400285610a22) (w 0xcd425a805b07e2 0x2fdc05085ec800b 0x9f414f802d0266 0x14dc27c82a6805b)))) (q (q (q (w 0x2cfc25d836b1416 0x12d402d8005005a 0xc0128019066a 0x17443de40058042) (w 0x86002808c8033 0x18fc18b89d509f9 0x1eac3d687a507e2 0xc002802102c2)) (q (w 0x2e4c2e84025807e 0x1ef4001803f0f5a 0xb601f8005004a 0x123c1278c2901ad) (w 0x6140f4805903fa 0x22c3d984f1007a 0xfc3d7827d0196 0x109433583ef0d16))) (q (q (w 0x28644e2830280b3 0x18fc02c83170762 0x1ef4016803f07e2 0x1eac3d687a5004a) (w 0x840b080010e6e 0x9601f8003000a 0x176c0b4827d1389 0xa2c50c8717023a)) (q (w 0x16ec35383170762 0xfc41e482ed0c7e 0x1cdc3d587ad0f4a 0x12d43de81610002) (w 0x140018021004a 0xafa001c9c7007e 0xf3c43440058066 0xfc5a180288043))))))))) (q (q (q (q (q (q (q (q (w 0x960ec81e5007a 0xb601b8b9d1189 0x180403b86971605 0x9ba019c3c90b76) (w 0x1f3c3e587d3092a 0xfbc32d803f0066 0x2f8458c85048067 0x113c15983be80b3)) (q (w 0x22e08480b700b7 0xea046c003138e 0x2ec00082ed0d36 0x1f540bf87d28077) (w 0x20fa04ac1af1606 0x1a9c04a883d09aa 0xf41e482ed0c02 0x2bb4195803700be))) (q (q (w 0x23400180bb0076 0x13e275804e806f 0x144204ac0f90be9 0xec0278095019a) (w 0x1f2c11b883e812b 0x38413481af184e 0x25401e809314d2 0xf24300803b007e)) (q (w 0x23400180370176 0x13641088500806f 0x4c16082cd0322 0x261628009001e) (w 0x1c3a007c08d006e 0x1d1c009c28b0656 0x18fc00087390e9e 0x1a9c1e485bb07e2)))) (q (q (q (w 0xcac288403785da 0x13401e8033002e 0x71c3624017806e 0x1cf424a85cd06f2) (w 0x1d243a2874d0e8e 0x33457984f6806f 0xdc019803d009e 0x60a019c001002e)) (q (w 0x126a00bc033002e 0x1fec3f584951462 0x5c3f787f70fce 0x3e0468003001e) (w 0x5e19580850175 0x16401e80eb14cd 0x1d14222870f0146 0x1ce400b80bb0e9e))) (q (q (w 0x16ec3a7859f0c7e 0x1d2417686a70792 0x1cc28240178002 0x315c0d78b0315fe) (w 0x1c92019c3c90c02 0xcc3e5883f088a 0xbb431f85bb0d4e 0xb401e83f10792)) (q (w 0x5e00b832b0176 0xb622782470895 0x5c0c18017037a 0x94c4d540098012) (w 0x1d3c3a38749002f 0x2417686a70002 0x18042f780988067 0x1c9201bc04d0792))))) (q (q (q (q (w 0x1f2c41b883f0516 0x315c01e8037035e 0xfc431f832b009a 0xbb435383c90b76) (w 0x6f4019c0330012 0xcc0c18033005a 0x1fec00b87ea8067 0xbb435380330fde)) (q (w 0xc046800f0012 0x3c0ed8002801f 0xad42118066801f 0x265c16583c0802f) (w 0x15b411b874e8067 0x45c6874d0e72 0x424009874e806f 0xb7c0e484b48027))) (q (q (w 0x71c1b58b830436 0x4c39e8747089e 0xf242dd82ed0d4e 0x1ce43a383f10c7e) (w 0x2a74267403b8002 0x160401e870f03b2 0x1d3c23085450516 0x1ce4009873d0076)) (q (w 0xfc431f87470e92 0xbb435383c90b76 0x4e00084250cd6 0x150c22584010749) (w 0x1a9c2b687d50fa6 0x196201dc0bb05da 0x5a45348b4b032a 0x2a4c01d8b1f01c2)))) (q (q (q (w 0xee05d83c90c02 0xf2027c1f90079 0x8540534059813e 0x1ce115803c80cf) (w 0xf2042c22f0079 0x23c01e408d83ee 0x24e10a8ae2811f 0xf204ac2290079)) (q (w 0x59c01e40999656 0x28610a8ac4813f 0x1552053c21517f1 0x6e401e40ab842a) (w 0x2be43c803c815b 0xf205bc2b10079 0x2a7401e40298052 0x2f618a803c8173))) (q (q (w 0xf2063c9490079 0x1aa401e4035806a 0x33e2e4803c819b 0xf2068c15d0079) (w 0x85442a40d7872e 0x376305803c81b3 0x47a01ec04d0079 0x23c04a82bd011e)) (q (w 0xe0038002809b 0x23e00383cf001d 0x113c22a84df0895 0xc2b68001171a) (w 0x1c0074037806e 0xc00b803a801f 0x144200bc037001e 0xc01d856d056a)))))) (q (q (q (q (q (w 0x5e00b8037001e 0xc019808b0011 0x2cd403288ea8013 0xb42558a331296) (w 0x8a016c08f0006 0x9fc016844b020a 0x32c13e83c90c02 0xdc00b80090176)) (q (w 0xa004c9c70006 0x3840e240138026 0x2a6c034816d010a 0x18bc02686cf06f2) (w 0x1f341e4860107e2 0x5e04787c30012 0x5c32a82b30d9d 0x1f3400183f10c5e))) (q (q (w 0x1f3c04787c30012 0x5e004800f0026 0xa4c00780b91199 0x124c1ac40238012) (w 0x44411d84b905be 0x201442082b30dbe 0x694011821d00ee 0x19f40478b03050e)) (q (w 0x18041f8862f05da 0x3c00983c90b76 0x12d400b80030012 0x3c08d8002801f) (w 0x1dc1508060801f 0x3c3e087eb096a 0x3e00483c90b76 0xc04784b10305)))) (q (q (q (w 0x1ca007c009001e 0x23c02d4013834a 0x60c00484b10006 0xc8a00bc003011e) (w 0xc1c22540238b0e 0xcc4cb81270046 0x3c0018009002e 0x138c5244009938e)) (q (w 0x2ec01f844b0802 0xfc00487bb0006 0x4240fa87aa801f 0x112c20084e30f7a) (w 0x1ed426187170f52 0x18fc25a8017807e 0xfc3d287bb07e2 0x8e00780030012))) (q (q (w 0x1ef424d888b1355 0xc3db84950046 0x1a9c3da87bb0f66 0x2401f800f05da) (w 0xc3d4811a8047 0x1ef2016c009007e 0x16ec011802d0516 0xfc41e486a70c7e)) (q (w 0x1e9400787b505da 0x2400184c30e2e 0x16ec2224023807e 0xfc41e486a70c7e) (w 0x130c38b87a508ba 0x242b687bd0006 0x22a016c0bb007e 0x2401f80030f52))))) (q (q (q (q (w 0x49420684588067 0x130c38b87a50f56 0x1ed43db80330f7a 0xc01f8009005a) (w 0xf42068056806f 0x1e9401987bd006e 0x2439b84c30e2e 0xb4001803f0002)) (q (w 0x1ef40128a4e8003 0x445e89970f56 0x1e94011802d0f6a 0xfc00484c30e2e) (w 0xa3c00b40018006 0x8e20682a8802f 0x5c0c183cf0001 0x243d287bb001e))) (q (q (w 0x281a007c003007e 0x5e13e803f10e6 0x100400b82a90f79 0x1ed406587b70896) (w 0x4007802d007e 0xcf2000c0030012 0xe227844b08aa 0x20e2004c0b50e7d)) (q (w 0x1ad4253400f883a 0x9643080a6802f 0x64c16f8ad70a41 0xa0c000402d8286) (w 0xde12d80008067 0x91201dc56f0001 0x15dc3a740138026 0x1362ba8000807b)))) (q (q (q (w 0x2027c04f0001 0x4e40004057827e 0x18609e800080b7 0x2032c2990001) (w 0x2c400040738522 0x22e046800080ef 0x2d02046c2970001 0x27c000408f8066)) (q (w 0x27e6898000812b 0x2053c1fb0001 0x2f400040b1897e 0x2f606380008177) (w 0x201ac0350001 0x33c00040c7819a 0x33606880008197 0x2067c90f0001))) (q (q (w 0xadc00040d181ae 0x37e01981ea81af 0x11a000c10f0001 0x13c429940338066) (w 0x11e07680bf0182 0x13c43de8bd30a59 0x30613a883c817f 0xac04280311469)) (q (w 0x20fc26e82ae8057 0x2f9c42640138026 0x5840a78013099a 0xbb43538035009a) (w 0xec0398429111e 0xc606a83648027 0x6201ac1750ffd 0x4c01b40199726))))))) (q (q (q (q (q (q (w 0x216026814e8027 0x15cc5ab8b0501cd 0x19141e485d906ea 0x19b41f8862f05da) (w 0xbb433e80350852 0x239c5398486806b 0xaa431340e38e1a 0xf6c1d483f704be)) (q (w 0x38c2e8840706f6 0x22e407080ef13ca 0xf242ec83490612 0x4b409483ef0d16) (w 0x16941fa898681cb 0x211c229801b0afa 0x39e17686450f0a 0x6cc1fb852b04d5))) (q (q (w 0x208c1b280810626 0x15dc1b5837f0eea 0x47c0ec80e70ba2 0x1a40ad825905be) (w 0x180405e834901ca 0x223c17686450792 0x4a422f804d0852 0x2cc26b4081825a)) (q (w 0x20dc41f84dd080e 0xdac01886cc8167 0x28242e88c050626 0x2043da84f10f7a) (w 0x19b417686450166 0xc622f804d0852 0x1b4040c65f14b9 0xb7c040406d89de)))) (q (q (q (w 0x1a400d825908f2 0xec4180806d0612 0x3c42688410ba2 0x1de441388390f6e) (w 0x1574094812d0062 0x10a444780bd0692 0x3a40714031809a 0x6d407087bd13ca)) (q (w 0x2f422f803102be 0x11d2018c3c90bb2 0x1d941b584c501aa 0x166c3a384610022) (w 0xbb432287450e9e 0xc402684290cda 0x4601b803b0026 0x12403d811701bd))) (q (q (w 0x211c4068b8508a6 0x1764026884d107e 0x19b41f8862f0792 0xd42ea40138852) (w 0x101c17686a7009a 0x210403d80de8063 0x4b4018800f100e 0x176402681b50252)) (q (w 0x4c214866d0792 0x4401b80b50032 0x3e04280070076 0x2c3a008c0cb01e5) (w 0x3a009c0cb015e 0x3e026803b0022 0xfc00780cb016d 0x148424e8366801f))))) (q (q (q (q (w 0xf4c0a6401188a6 0x18402b811d014e 0x3e066800e8033 0xc602c82f100b9) (w 0xf63a2803d0e8d 0x4ec192814706c9 0x3841ed4049876a 0x48403481d30092)) (q (w 0xcac22f805f0152 0x31c01c803d001e 0x3c026803b03b2 0x147a018c04d0062) (w 0x3c018839100aa 0x2ec2da87168063 0x2940b180a90146 0xfc448580dd00d2))) (q (q (w 0x31c01c803d0062 0x3c02681d90076 0xaa018c04d01a2 0xa2015c0310116) (w 0x4a014c02b0132 0xa401b40138076 0x1ef408187b68053 0xa2015c7bb0f6a)) (q (w 0x9f40d04029800e 0xa018c02900ee 0x13401880130076 0x33401b800f0052) (w 0x1034271400f807e 0x233404682d88027 0x3c03980d70172 0x4841e9402981a2)))) (q (q (q (w 0x1ed43de87ab0e2e 0x13401440318e6e 0xa4c05681a08053 0xa403b800f009e) (w 0x3c05c80948053 0x2c4a007c0370052 0x89c65b40298122 0x27a01cc83f108e)) (q (w 0xf603285f304f6 0x213201cc17f0071 0x17c01e80390026 0xfc448580650056) (w 0x13401d8429111e 0x24e43144013801e 0x9f4015cbf30bda 0x1c1a01cc08d00ca))) (q (q (w 0x1ca4257803d84fe 0xe43a487b71922 0xfc4485803b00ca 0x4c02682ed0d4e) (w 0xc2401982248027 0x23e41f8890b0226 0x90c13240338852 0x6ac23281968073)) (q (w 0x77c2298cb7087e 0xcc02380ef03ce 0x23e418481130292 0xe43458429111e) (w 0xce1f788d7035e 0x1d7c1b583950b4d 0xb41c681ad05ae 0x10a444783f10c9a)))))) (q (q (q (q (q (w 0x81c3b181b6805b 0x6ac18785b909fe 0x12c3ff8453049a 0x1fc037802d100a) (w 0xe4019806900f2 0x1a2c46b8429111e 0xb600781af07de 0x7340f3844108fd)) (q (w 0x14140a4804701de 0x11ec1f7868b0612 0xce214888f035e 0x1bc4058c2b0dc9) (w 0x11ec249803300fe 0xb43c080c1108a 0x10a44478503035e 0x4ac332402d801e))) (q (q (w 0xeb417a83050946 0x150c176869b034e 0x73417a403381de 0xe406d8223061e) (w 0x11c07780338066 0xfc44858309044a 0x10a447c82ed0d36 0x1dc41f7868b11ae)) (q (w 0x1262a18837103e 0xe341ca855106c9 0x1fc03788030dba 0x20f441f804900d2) (w 0xb6281800f005a 0x6c27280450b59 0x6e0a485b90afa 0x6c187801f04d1)))) (q (q (q (w 0x18342978039049a 0x1d3c3b281af0356 0x1d144bb874d0e8e 0x223c01687310e82) (w 0xfbc34588d70852 0xcdc061401b801e 0x12ca016c4e30622 0x7401681b1003e)) (q (w 0xfc44858309044a 0x10a444782e90d4e 0x138a016c2ed0d36 0x6b422087ad081e) (w 0x1a403c8075172a 0x14bc17480c5005a 0x13c43dd8bd30f6a 0x1ecc39b80bf0f7a))) (q (q (w 0x1a2c00d87550f5e 0x10a41f7869b111e 0x4c007804d05da 0xb7c56c401b8076) (w 0x3841ed83df079a 0x1b72016c00f035e 0x1fc03788031912 0x1263c7859a808b)) (q (w 0x10a4447802d04d1 0x3c0d783ef11ae 0x3a413f8702805b 0x147a025c02d0612) (w 0x1b746128395186e 0x1fc03780451006 0x3c016804b00d2 0x7340ef8016805b))))) (q (q (q (q (w 0x12200bc5050292 0x10a4447801106d6 0x1a43a28747001e 0x136c0248522808b) (w 0x1cf41a7834d098a 0xbfc2bf8017008a 0x1d9465b860d0926 0x1d043a287470e9e)) (q (w 0x19b4345802d0e62 0x13421483ef111e 0x157401d8503001e 0xe9200bc0130036) (w 0x123c2a484b707e6 0xbb435387af0402 0x7342208666805b 0x81406d801f05fe))) (q (q (w 0xb403e401f8966 0x894023801d003e 0x1d542ae85030612 0x23e41f8890b0f7a) (w 0x1ecc1f7868b0852 0x4200ec7b509e2 0x1a45ca89f1072a 0x223c02687b5003a)) (q (w 0x5c3d987370852 0x4c007803b0036 0x2345fb4013800e 0x71c39f401784fa) (w 0x9fc01a82d08037 0xfc44858225007a 0x76026830901d2 0x3a400e827f0df5)))) (q (q (q (w 0x1fc00b401d8612 0x17a200bc00f003a 0x102c08c401d831a 0x203c3a981e706a6) (w 0x58440d853917f6 0x1a9c3178035031a 0xf242f7811305da 0x89418480ef01da)) (q (w 0x7e00783f11216 0x210442584cd0065 0x180400e801f104e 0x44c23982ed0d36) (w 0x3bc07683c90bde 0xfc448582250612 0x158c188401d801e 0x744068d01003f))) (q (q (w 0x7a00ec2ed0d4e 0x203468082ed0d4e 0x4c00b801d00fe 0x5e007804d0076) (w 0x98417d806305cd 0x11cc5c28a0f06a6 0x17bc00781130c5e 0xc2407780ed0792)) (q (w 0x1a7200ec3f11216 0xbd200fc209062e 0x6340b0801f0a86 0x7409380a10926) (w 0x3c05582ed0d36 0x76149830901c2 0x20342b180331015 0x3bc00e87ff100a)))))))) (q (q (q (q (q (w 0xc24112811301da 0x17bc1f8890b08e6 0xbb434d83c90c02 0x3c14980ab0a06) (w 0x48420680d2803b 0x1fc032880d0e3a 0xec0098017003a 0x1b1200bc04d001e)) (q (w 0x1b0c32a8b230036 0xfc43178747001e 0x5c026873d0e92 0x28424982f4803b) (w 0x2ac4bb874d024e 0x1a6c1498013003a 0xec026800f05da 0x10ec004401d802e))) (q (q (w 0x7458c803b0036 0xdca004c00f002e 0xbb4353898d14aa 0x6c4c2873e8037) (w 0x2ac4bb80650e1e 0x1d3c00e8b190012 0x3c0268293002e 0xe72004c03b0026)) (q (w 0x24007804d0526 0x7744e840098026 0x1c5c26187ad1726 0x1eac3de87b7082a) (w 0xc200bc04d0f6a 0x13400b81270bb6 0x1cdc009800f172a 0x4c1e7803b0012)))) (q (q (q (w 0x1c43314009807e 0x2600380088027 0x5bc2f185d10571 0x5e004800f00ce) (w 0x2aa00dc04d04b1 0x14200ec00f004a 0x3644d7401f89ea 0x532012c817103a)) (q (w 0x2544041866300a6 0x604d800102d6 0x9f4016c08d0019 0x19f429f80248063) (w 0xc41f882ed0c9a 0xec0008a1b002e 0x22fc0268161001e 0x49c0d140018012))) (q (q (w 0xfc000801d0076 0x2445f804d0526 0x20c57a82688003 0x5a40b580e10112) (w 0x239400a4017807e 0xc40a688e90382 0x5c1f8862f02c2 0x402683c90c02)) (q (w 0xc3a00ac00f0012 0x6ac02082e3075e 0x207425980390742 0x2c4c40989431036) (w 0x14fc40787fd0f5a 0x19ac01d8017002a 0x109432686010cb6 0x41f883c907de))))) (q (q (q (w 0x1340b0800f007e 0x245ad8009117e 0x461880088003 0x64026800a8003) (w 0x6640cd803b0bda 0x40308057011e 0x5e41ed400b8012 0x474083803b12a2)) (q (w 0x2c004800100b6 0x180403584868003 0x21c014845f0792 0x2e01f83f10c9a) (w 0x21ac4c382450dc9 0x3f2002c0050042 0xa400580051156 0xfc43268951010e))) (q (w 0xfc0b083ef0cb6 0x3c14980930076 0x10c02688bf007e 0x24000821900ca) (w 0xb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1008919579248713760),(1,9298280541413661483123),(2,8855446068360079368224),(3,33),(4,13020414067),(6,11544101003),(7,1589294),(8,886437913583741916094632124519),(9,8855450541172038983792),(12,7600774715930231939179),(13,113812742193290),(15,4746653354684221627419271604625455),(16,9150593980686123450457),(17,68727060914205),(21,114857251076339803291353201),(22,1376395),(27,114),(29,253),(31,183),(38,235),(40,4746653354684074017435684610555951),(43,10671579275),(45,10671595675),(48,10671579283),(50,157),(51,7600707155339020124207),(70,173),(73,8523413689381266964527),(88,1080951332146298992),(100,170434436194342),(103,13892837515),(176,15705309290),(204,873791246241448070),(205,873793445264703622),(268,113810125045895),(329,15705333875),(342,1085496167017078982),(348,1134994527406342268),(374,413),(462,1040455772629549103),(473,53332488683552),(484,432),(503,420),(605,53332488618016),(635,1080987619453108368),(684,6174687258),(768,3547447),(807,1035908187906162790),(813,3449191),(826,702641815480746012),(844,1053922586415644778),(1118,16175079631),(1119,10671571097),(1139,1134987379708313724),(1149,67705712620638843091812430),(1152,819735405792378934),(1192,138553498763357),(1218,16175079569),(1221,113810125013127),(1251,195),(1261,87421510361227),(1353,1302663),(1365,680007),(1398,13892837511),(1401,138553566240924),(1417,8486511180284925698087),(1441,138554640253097),(1453,1302675),(1543,8264843986837359870045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574694 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x7c32781af0191 0xa4c04983c90c02 0x3c01689010432 0x9f401f80090432) (w 0x2c4c064816e8017 0x2a00ac7ad11f6 0x142005c001009a 0xab400882df012e)) (q (w 0xecc25d802106d6 0xa4c04983ef0cb6 0x2544002800b002a 0xf24300834900ca) (w 0xa4c049803b02c2 0x22fc10c803f001e 0x2d6c0048001009a 0x2aac2ac40058012))) (q (q (w 0x15c08e8c0f00a2 0xa4c1ce806100b6 0x3c002804d15da 0x1c000803f0012) (w 0x1a6401186748003 0x261400981010572 0x9c4ed803b00ca 0x4004816902d6)) (q (w 0x2d0c27b4005809a 0x234006806515e6 0x5a401d802700ce 0xc140400782d6) (w 0x33c04988bd0332 0x3c080803b000e 0x5a40b58027007e 0x13414980010012)))) (q (q (w 0xe00488bf000a 0x15c34c801911cd 0xec0268a9300c2 0x2c2002c0090006) (w 0x15c0cd81990056 0xbb4353806100b6 0x6a003c0090006 0x1c04e898b005e)) (q (w 0xc0028057009a 0x1400088bd0012 0x4e380370076 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h59 h61 h80 h88 h95 h96 h107 h108 h109 h111 h123 h125 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u90 := (R u94 (R u92 (R u82 Z1325 82) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s2574694 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4107,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1076,Z2329,Z3579⟩,⟨Z323,(R u92 (R Z1444 u90 90) 92),Z2623,Z3829⟩,⟨(R u107 Z551 107),(R u34 Z1810 34),Z2805,Z3933⟩,⟨Z792,Z2029,(R (R Z3199 u30 30) u61 61),Z4013⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4142,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1153 u55 55),Z2371,Z3644⟩,⟨Z346,(R u96 (R u94 Z1541 94) 96),Z2665,Z3861⟩,⟨(R u45 Z622 45),Z1881,(R (R (R Z2910 u88 88) u119 119) u128 128),Z3953⟩,⟨(R u82 Z912 82),Z2056,(R u63 Z3270 63),Z4032⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4158,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1236,Z2456,Z3741⟩,⟨(R u1 Z421 1),(R u98 (R u65 Z1692 65) 98),Z2707,Z3895⟩,⟨(R Z667 u109 109),(R u98 Z1942 98),Z2965,Z3973⟩,⟨Z966,(R u34 Z2125 34),Z3375,Z4052⟩⟩,⟨⟨(R Z270 u2 2),Z1341,Z2541,Z3794⟩,⟨Z512,Z1752,Z2757,Z3914⟩,⟨Z748,(R (R Z2005 u111 111) u119 119),(R Z3092 u59 59),Z3992⟩,⟨Z1032,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3521,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4111,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1095 18),(R u45 Z2333 45),Z3594⟩,⟨Z331,(R (R Z1470 u30 30) u61 61),(R (R Z2641 u119 119) u123 123),Z3835⟩,⟨(R u107 Z557 107),(R u98 Z1828 98),Z2872,Z3937⟩,⟨(R u18 (R u1 Z836 1) 18),Z2041,(R u125 Z3209 125),Z4017⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1176 u88 88) u95 95),(R Z2378 u109 109),Z3680⟩,⟨Z352,(R u63 Z1566 63),Z2678,Z3874⟩,⟨(R u45 Z631 45),(R Z1903 u109 109),Z2922,Z3957⟩,⟨Z924,Z2064,Z3319,Z4037⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4162,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1247,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3760⟩,⟨(R u65 Z437 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2724 u55 55) u61 61),Z3899⟩,⟨(R Z694 u30 30),Z1958,Z2972,Z3977⟩,⟨(R u18 Z971 18),(R u34 Z2134 34),Z3439,Z4058⟩⟩,⟨⟨Z300,(R (R Z1366 u28 28) u59 59),(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨Z518,(R u107 Z1777 107),Z2768,Z3918⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z2010 u111 111) u119 119),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4000⟩,⟨Z1043,Z2240,Z3539,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4134,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u94 (R u82 Z1120 82) 94),Z2342,Z3620⟩,⟨Z335,(R u125 (R u94 Z1482 94) 125),(R (R Z2646 u119 119) u123 123),Z3842⟩,⟨Z572,(R u98 Z1841 98),(R Z2880 u55 55),Z3941⟩,⟨(R u82 (R u65 Z862 65) 82),Z2045,(R u63 Z3235 63),Z4022⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4150,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1181 u95 95) u119 119),(R u63 Z2390 63),Z3697⟩,⟨Z386,(R u63 Z1572 63),Z2682,Z3879⟩,⟨(R u45 Z637 45),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61),Z3961⟩,⟨Z936,(R Z2088 u43 43),Z3327,Z4043⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4166,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1259,Z2488,Z3764⟩,⟨(R u65 Z449 65),(R u98 Z1735 98),(R u125 Z2735 125),Z3904⟩,⟨(R u94 Z707 94),(R Z1979 u55 55),Z2991,Z3981⟩,⟨(R u82 Z1000 82),(R u98 Z2160 98),Z3460,Z4062⟩⟩,⟨⟨Z309,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3810⟩,⟨(R Z536 u43 43),(R u107 Z1790 107),Z2781,Z3922⟩,⟨Z778,Z2016,(R u127 (R u125 Z3161 125) 127),Z4005⟩,⟨Z1052,(R u45 Z2281 45),Z3559,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4138,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1132,Z2367,Z3637⟩,⟨Z342,(R u96 (R u94 Z1529 94) 96),Z2654,Z3854⟩,⟨(R u92 Z599 92),(R u45 Z1867 45),Z2897,Z3945⟩,⟨(R u82 Z901 82),Z2052,(R u63 Z3265 63),Z4028⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4154,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1189,(R u63 Z2402 63),Z3735⟩,⟨(R (R Z405 u80 80) u88 88),(R u34 (R u1 Z1666 1) 34),Z2697,Z3883⟩,⟨Z647,(R u34 Z1924 34),(R u125 Z2955 125),Z3965⟩,⟨Z950,(R Z2115 u109 109),Z3337,Z4047⟩⟩,⟨⟨(R u65 Z237 65),(R Z1283 u90 90),Z2525,Z3786⟩,⟨Z460,(R u98 Z1740 98),(R Z2749 u119 119),Z3910⟩,⟨Z726,Z1985,(R Z3016 u90 90),Z3985⟩,⟨Z1023,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3467,Z4080⟩⟩,⟨⟨Z317,(R u92 Z1429 92),(R (R Z2615 u55 55) u59 59),Z3817⟩,⟨(R u107 Z545 107),Z1799,Z2795,Z3927⟩,⟨Z784,Z2021,Z3177,Z4009⟩,⟨Z1064,(R (R u45 Z2297 45) u61 61),Z3574,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4108,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1077 18),(R u45 Z2330 45),Z3589⟩,⟨Z328,Z1447,Z2624,Z3830⟩,⟨(R u107 Z554 107),(R u34 Z1811 34),Z2859,Z3934⟩,⟨Z795,Z2031,(R (R Z3200 u30 30) u61 61),Z4014⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4143,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1154 u55 55),Z2374,Z3651⟩,⟨Z347,(R u96 (R u94 Z1542 94) 96),Z2670,Z3866⟩,⟨(R u45 Z625 45),Z1882,(R (R Z2911 u88 88) u128 128),Z3954⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2057,(R u63 Z3272 63),Z4033⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4159,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1239,Z2458,Z3756⟩,⟨(R u1 Z424 1),(R u98 (R u65 Z1694 65) 98),Z2710,Z3896⟩,⟨(R Z668 u109 109),(R u98 Z1943 98),Z2966,Z3974⟩,⟨Z967,(R u34 Z2126 34),Z3385,Z4053⟩⟩,⟨⟨Z275,Z1355,(R u34 (R u18 Z2551 18) 34),Z3795⟩,⟨Z513,Z1765,Z2761,Z3915⟩,⟨Z749,(R Z2006 u111 111),(R (R Z3093 u28 28) u59 59),Z3993⟩,⟨Z1037,Z2235,Z3524,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4112,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u94 (R u82 Z1107 82) 94),(R u45 Z2335 45),Z3595⟩,⟨Z332,(R (R Z1471 u30 30) u61 61),(R (R Z2642 u119 119) u123 123),Z3837⟩,⟨(R u107 Z558 107),(R u98 Z1829 98),Z2874,Z3938⟩,⟨(R u18 (R u1 Z838 1) 18),Z2042,(R u125 (R u94 Z3212 94) 125),Z4018⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z2379 u109 109),Z3682⟩,⟨Z353,(R u63 Z1568 63),Z2679,Z3875⟩,⟨Z632,Z1905,Z2932,Z3958⟩,⟨Z926,(R u45 Z2070 45),Z3321,Z4038⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4163,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1248,(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3761⟩,⟨(R u65 Z443 65),(R u98 Z1730 98),(R (R Z2726 u55 55) u61 61),Z3900⟩,⟨(R Z695 u30 30),Z1962,Z2977,Z3978⟩,⟨(R u18 Z974 18),(R u98 Z2148 98),Z3452,Z4059⟩⟩,⟨⟨Z302,(R Z1367 u59 59),(R u98 (R u82 Z2577 82) 98),Z3803⟩,⟨Z520,(R u107 Z1780 107),Z2776,Z3919⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2011,(R u127 (R u125 Z3151 125) 127),Z4002⟩,⟨Z1044,Z2241,Z3540,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4135,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1121 82),Z2343,Z3632⟩,⟨Z336,(R u125 (R u94 Z1483 94) 125),Z2647,Z3847⟩,⟨Z574,Z1852,(R Z2881 u55 55),Z3942⟩,⟨(R u82 (R u65 Z864 65) 82),Z2046,(R u63 Z3236 63),Z4025⟩⟩,⟨⟨⟨Z158,Z4151,Z158,Z158⟩,Z1185,(R u63 Z2392 63),Z3703⟩,⟨(R (R Z400 u80 80) u88 88),(R u63 Z1573 63),Z2690,Z3880⟩,⟨(R u45 Z638 45),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61),Z3962⟩,⟨Z937,(R u107 Z2093 107),Z3328,Z4044⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4167,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1274,Z2499,Z3765⟩,⟨(R u65 Z450 65),(R u98 Z1736 98),(R u125 Z2743 125),Z3905⟩,⟨(R Z719 u80 80),(R Z1982 u55 55),Z2992,Z3982⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u98 Z2161 98),Z3462,Z4063⟩⟩,⟨⟨Z310,(R u96 (R u92 Z1425 92) 96),Z2594,Z3813⟩,⟨Z539,Z1791,Z2783,Z3923⟩,⟨Z779,Z2017,(R u127 (R u125 Z3163 125) 127),Z4006⟩,⟨Z1053,(R u45 Z2283 45),Z3560,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4139,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1135,Z2368,Z3639⟩,⟨Z343,(R u96 (R u94 Z1530 94) 96),Z2655,Z3858⟩,⟨(R (R Z613 u80 80) u108 108),Z1868,(R (R Z2906 u119 119) u128 128),Z3948⟩,⟨(R u82 Z902 82),Z2053,(R u63 Z3266 63),Z4029⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4155,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1192,Z2435,Z3737⟩,⟨Z406,(R u34 (R u1 Z1668 1) 34),Z2699,Z3884⟩,⟨Z652,(R u98 Z1932 98),(R u125 Z2956 125),Z3968⟩,⟨Z961,Z2117,Z3339,Z4048⟩⟩,⟨⟨(R u65 Z238 65),(R Z1286 u90 90),Z2537,Z3787⟩,⟨Z486,(R u98 Z1742 98),Z2753,Z3911⟩,⟨Z735,Z1988,(R Z3017 u90 90),Z3986⟩,⟨Z1025,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3488,Z4085⟩⟩,⟨⟨Z318,(R u96 (R u92 Z1437 92) 96),(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨(R u107 Z547 107),(R u34 Z1800 34),Z2801,Z3928⟩,⟨Z786,Z2025,Z3188,Z4010⟩,⟨Z1065,(R (R u45 Z2299 45) u61 61),Z3575,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4109,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1083 18),(R u45 Z2331 45),Z3591⟩,⟨Z329,Z1464,Z2630,Z3832⟩,⟨Z555,(R u34 Z1813 34),Z2870,Z3935⟩,⟨Z830,Z2039,(R (R Z3201 u30 30) u61 61),Z4015⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4144,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1155 u55 55),Z2375,Z3661⟩,⟨Z348,(R u94 Z1546 94),Z2671,Z3868⟩,⟨(R u45 Z628 45),Z1894,Z2912,Z3955⟩,⟨Z917,Z2059,Z3317,Z4034⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4160,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1242,Z2459,Z3758⟩,⟨(R u1 Z426 1),(R u98 (R u65 Z1695 65) 98),(R (R Z2721 u55 55) u61 61),Z3897⟩,⟨(R Z669 u109 109),(R u98 Z1948 98),Z2968,Z3975⟩,⟨Z969,(R u34 Z2128 34),Z3399,Z4056⟩⟩,⟨⟨Z276,(R (R Z1363 u28 28) u59 59),(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨Z515,(R Z1768 u43 43),Z2762,Z3916⟩,⟨Z750,(R (R Z2008 u111 111) u119 119),(R (R Z3094 u28 28) u59 59),Z3994⟩,⟨Z1038,Z2236,Z3536,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4113,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1109 82),(R u45 Z2339 45),Z3596⟩,⟨Z333,(R Z1473 u61 61),(R Z2644 u123 123),Z3839⟩,⟨Z559,(R u98 Z1837 98),Z2877,Z3939⟩,⟨(R u18 (R u1 Z840 1) 18),Z2043,(R u125 (R u94 Z3213 94) 125),Z4020⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4148,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z2380 u109 109),Z3684⟩,⟨Z363,(R u63 Z1569 63),Z2680,Z3876⟩,⟨(R u45 Z633 45),(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61),Z3959⟩,⟨Z934,Z2074,Z3323,Z4041⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4164,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1251,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3762⟩,⟨(R u65 Z446 65),(R u98 Z1731 98),(R u125 Z2731 125),Z3901⟩,⟨Z704,Z1965,Z2978,Z3979⟩,⟨(R u18 Z983 18),(R u98 Z2151 98),Z3456,Z4060⟩⟩,⟨⟨Z307,(R u92 Z1370 92),(R u98 (R u82 Z2583 82) 98),Z3806⟩,⟨Z524,(R u107 Z1781 107),Z2778,Z3920⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2013,(R u127 (R u125 Z3152 125) 127),Z4003⟩,⟨Z1048,Z2242,Z3542,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4136,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1129,Z2344,Z3633⟩,⟨Z340,(R u125 Z1492 125),Z2652,Z3848⟩,⟨(R Z588 u28 28),(R u45 Z1854 45),(R Z2883 u55 55),Z3943⟩,⟨(R u82 (R u65 Z866 65) 82),Z2047,(R u63 Z3246 63),Z4026⟩⟩,⟨⟨⟨Z172,Z4152,Z172,Z172⟩,Z1186,(R u63 (R u45 Z2396 45) 63),Z3704⟩,⟨(R Z401 u80 80),Z1659,Z2691,Z3881⟩,⟨Z645,(R u34 Z1917 34),(R u125 Z2944 125),Z3963⟩,⟨Z948,(R u107 Z2094 107),Z3333,Z4045⟩⟩,⟨⟨(R u65 Z232 65),Z1277,Z2511,Z3773⟩,⟨(R u65 Z452 65),(R u98 Z1737 98),(R u125 Z2744 125),Z3906⟩,⟨Z724,(R Z1983 u55 55),Z2994,Z3983⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u107 Z2211 107),Z3464,Z4064⟩⟩,⟨⟨Z314,(R u96 (R u92 Z1426 92) 96),Z2597,Z3814⟩,⟨(R u107 Z542 107),(R u107 Z1792 107),Z2793,Z3924⟩,⟨Z781,Z2019,(R u127 (R u125 Z3165 125) 127),Z4007⟩,⟨Z1059,(R u45 Z2285 45),Z3561,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4140,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1141,Z2369,Z3641⟩,⟨Z344,(R u94 Z1536 94),Z2656,Z3859⟩,⟨Z618,(R u45 Z1872 45),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3949⟩,⟨(R u82 Z906 82),Z2054,(R u63 Z3267 63),Z4030⟩⟩,⟨⟨⟨Z194,Z4156,Z194,Z194⟩,Z1201,Z2446,Z3738⟩,⟨(R u1 Z414 1),(R u34 (R u1 Z1669 1) 34),Z2700,Z3885⟩,⟨Z656,(R u98 Z1936 98),(R u125 Z2957 125),Z3969⟩,⟨Z963,(R u34 Z2119 34),Z3341,Z4049⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1297 18),Z2538,Z3789⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 (R Z1745 u66 66) 98),Z2755,Z3912⟩,⟨Z746,Z1991,Z3071,Z3990⟩,⟨Z1026,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3495,Z4086⟩⟩,⟨⟨Z319,(R u96 (R u92 Z1438 92) 96),(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨(R u107 Z548 107),(R u34 Z1801 34),Z2802,Z3931⟩,⟨Z788,Z2026,Z3194,Z4011⟩,⟨Z1071,(R (R u45 Z2300 45) u61 61),Z3577,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4110,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1089 18),(R u45 Z2332 45),Z3593⟩,⟨Z330,(R (R Z1469 u30 30) u61 61),Z2636,Z3833⟩,⟨(R u107 Z556 107),(R u98 Z1826 98),Z2871,Z3936⟩,⟨(R u18 (R u1 Z833 1) 18),Z2040,(R u125 Z3208 125),Z4016⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4145,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1167,(R Z2376 u109 109),Z3670⟩,⟨Z349,(R u94 (R Z1551 u90 90) 94),Z2673,Z3873⟩,⟨Z630,(R Z1900 u109 109),Z2920,Z3956⟩,⟨Z922,Z2060,Z3318,Z4036⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4161,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1245,Z2460,Z3759⟩,⟨(R u65 Z434 65),(R u34 Z1719 34),(R (R Z2722 u55 55) u61 61),Z3898⟩,⟨Z671,(R u98 Z1949 98),Z2969,Z3976⟩,⟨Z970,(R u34 Z2131 34),Z3424,Z4057⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1364 u28 28) u59 59),(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨Z517,(R Z1770 u43 43),Z2767,Z3917⟩,⟨Z761,(R (R Z2009 u111 111) u119 119),(R (R Z3096 u28 28) u59 59),Z3999⟩,⟨Z1039,Z2239,Z3538,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4133,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u94 (R u82 Z1119 82) 94),Z2341,Z3613⟩,⟨Z334,(R u94 Z1481 94),(R (R Z2645 u119 119) u123 123),Z3841⟩,⟨Z565,(R u98 Z1838 98),Z2878,Z3940⟩,⟨(R u82 (R u65 Z859 65) 82),Z2044,(R u94 Z3223 94),Z4021⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4149,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u63 (R u45 Z2385 45) 63),Z3686⟩,⟨Z378,(R u63 Z1571 63),Z2681,Z3877⟩,⟨(R u45 Z634 45),(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61),Z3960⟩,⟨Z935,(R u45 Z2083 45),Z3325,Z4042⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4165,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1254,(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3763⟩,⟨(R u65 Z447 65),(R u98 Z1732 98),(R u125 Z2734 125),Z3902⟩,⟨(R u94 Z705 94),Z1971,Z2989,Z3980⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z2152 98),Z3458,Z4061⟩⟩,⟨⟨Z308,(R u92 Z1375 92),(R u98 (R u82 Z2586 82) 98),Z3808⟩,⟨Z529,(R u107 Z1789 107),Z2779,Z3921⟩,⟨(R (R Z776 u95 95) u111 111),Z2014,(R u127 (R u125 Z3154 125) 127),Z4004⟩,⟨Z1051,Z2243,Z3543,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4137,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1130,Z2345,Z3635⟩,⟨Z341,(R u96 (R u94 Z1528 94) 96),Z2653,Z3849⟩,⟨(R Z590 u28 28),(R u45 Z1866 45),(R Z2884 u55 55),Z3944⟩,⟨(R u18 (R Z900 u2 2) 18),Z2051,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4027⟩⟩,⟨⟨⟨Z185,Z4153,Z185,Z185⟩,Z1188,(R u63 (R u45 Z2398 45) 63),Z3733⟩,⟨(R (R Z403 u80 80) u88 88),(R u34 (R u1 Z1663 1) 34),Z2696,Z3882⟩,⟨Z646,(R u34 Z1922 34),Z2946,Z3964⟩,⟨Z949,(R u107 Z2106 107),Z3335,Z4046⟩⟩,⟨⟨(R u65 Z233 65),(R Z1282 u90 90),Z2512,Z3784⟩,⟨Z455,(R u98 Z1739 98),(R u125 Z2746 125),Z3909⟩,⟨Z725,(R Z1984 u55 55),Z3003,Z3984⟩,⟨(R u82 Z1012 82),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3465,Z4079⟩⟩,⟨⟨Z315,(R u96 (R u92 Z1427 92) 96),Z2604,Z3816⟩,⟨Z543,Z1795,Z2794,Z3926⟩,⟨Z782,Z2020,(R u125 (R Z3175 u109 109) 125),Z4008⟩,⟨Z1063,(R u45 Z2294 45),Z3572,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4141,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1151 u55 55),Z2370,Z3642⟩,⟨Z345,(R u96 (R u94 Z1540 94) 96),Z2664,Z3860⟩,⟨Z621,Z1875,(R (R (R Z2909 u88 88) u119 119) u128 128),Z3952⟩,⟨(R u82 Z909 82),Z2055,(R u63 Z3269 63),Z4031⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4157,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1235,Z2453,Z3739⟩,⟨(R u1 Z420 1),(R u98 (R u65 Z1689 65) 98),Z2706,Z3886⟩,⟨Z658,(R u98 Z1937 98),(R Z2962 u123 123),Z3972⟩,⟨Z964,(R u34 Z2122 34),Z3372,Z4051⟩⟩,⟨⟨Z244,(R u18 Z1308 18),Z2539,Z3793⟩,⟨(R (R Z510 u66 66) u90 90),Z1746,Z2756,Z3913⟩,⟨Z747,Z1997,Z3085,Z3991⟩,⟨Z1027,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3496,Z4088⟩⟩,⟨⟨Z320,(R u96 (R u92 Z1439 92) 96),(R (R Z2620 u55 55) u59 59),Z3827⟩,⟨Z550,(R u34 Z1802 34),Z2804,Z3932⟩,⟨Z790,Z2028,(R Z3198 u61 61),Z4012⟩,⟨Z1074,(R (R u45 Z2302 45) u61 61),Z3578,Z4106⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
