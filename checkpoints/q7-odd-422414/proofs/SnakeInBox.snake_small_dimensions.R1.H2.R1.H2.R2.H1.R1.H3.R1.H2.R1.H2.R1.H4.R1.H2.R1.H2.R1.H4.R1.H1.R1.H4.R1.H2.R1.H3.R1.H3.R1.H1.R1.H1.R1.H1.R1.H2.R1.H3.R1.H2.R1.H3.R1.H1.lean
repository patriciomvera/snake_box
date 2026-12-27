import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10939990040) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831894059) (lf 1053962173398221003) (lf 1974507)) (node (node (lf 43433863536647) (lf 15369355310) (lf 43433863536647) (lf 43433863536647)) (lf 32439284441139) (lf 133605092909203) (lf 136905641238713)) (node (node (lf 972878685320454280) (lf 128657491050586) (lf 972878685320454280) (lf 972878685320454280)) (lf 3825541145) (lf 121510733439179) (lf 3408175)) (node (lf 1335331) (lf 175925887369248) (lf 2007269) (lf 3539297))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (lf 4094009387) (lf 13758980237) (lf 1085497268139327664)) (node (node (lf 44533509398541) (lf 16107618358) (lf 44533509398541) (lf 44533509398541)) (lf 102816619585683) (lf 14295916693) (lf 1711436585126035516)) (node (node (lf 12550627475) (lf 16913309820) (lf 12550627475) (lf 12550627475)) (lf 33539064487979) (lf 8389369933) (lf 3391803)) (node (lf 1482921) (lf 56630151028807) (lf 1908841) (lf 3506539))) (node (node (node (lf 900812294652559497) (lf 11677319203) (lf 900812294652559497) (lf 900812294652559497)) (lf 15906218125) (lf 14027448523) (lf 133605831098546)) (node (node (lf 12013707411) (lf 13825065027) (lf 12013707411) (lf 12013707411)) (lf 12416622771) (lf 14497276102) (lf 3293443)) (node (lf 121506840682645) (lf 102816283967642) (lf 778331) (lf 3227973)) (node (lf 96218610196615) (lf 1035941177416278150) (lf 59930565173323) (lf 3375481))) (node (node (node (lf 7453250302387237781643) (lf 15704809578) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1450033) (lf 63227757764691) (lf 139104933028053)) (node (node (lf 47832446984211) (lf 16107814990) (lf 47832446984211) (lf 47832446984211)) (lf 1396146124410372118) (lf 136903762043081) (lf 3244315)) (node (lf 1261710) (lf 139100906021045) (lf 63229100089443) (lf 3342675)) (node (lf 11879653543) (lf 15638143177) (lf 1062978719843958954) (lf 85771570872336)))) (node (node (node (node (lf 1204363) (lf 113259898847256) (lf 1204363) (lf 1204363)) (lf 102816082665643) (lf 1053962173398212746) (lf 1925351)) (node (node (lf 9731956871) (lf 133052584837166) (lf 9731956871) (lf 9731956871)) (lf 32439284424723) (lf 1089988771796639890) (lf 136905574121656)) (node (node (lf 50031738707979) (lf 138553095848026) (lf 50031738707979) (lf 50031738707979)) (lf 136901614297269) (lf 990912328639266970) (lf 3522863)) (node (lf 811043) (lf 680003) (lf 1612345848116297798) (lf 3359079))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 13356032135) (lf 13356032135)) (lf 3288702989) (lf 15906611405) (lf 63228563054643)) (node (node (lf 79724190736521) (lf 12482797626) (lf 79724190736521) (lf 79724190736521)) (lf 6863008549520194945170) (lf 14832803989) (lf 139104597410012)) (node (node (lf 14698373275) (lf 136354877866086) (lf 14698373275) (lf 14698373275)) (lf 1414163272303001626) (lf 139103053766869) (lf 3522875)) (node (lf 1876149) (lf 56630151012359) (lf 13282196222757233557544) (lf 3342701))) (node (node (node (lf 5033287691) (lf 12482723875) (lf 5033287691) (lf 5033287691)) (lf 26941189349391) (lf 1712209) (lf 66528306159669)) (node (node (lf 14161436819) (lf 15435874371) (lf 14161436819) (lf 14161436819)) (lf 12685090997) (lf 5973401673) (lf 3482023)) (node (lf 6936696433977169445004) (lf 4094124061) (lf 6376087631) (lf 3162439)) (node (lf 127005875364007) (lf 7047028807) (lf 1630362445917470762) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 16241680498) (lf 95118293082253) (lf 95118293082253)) (lf 3288702993) (lf 50033618214931) (lf 9298262528114529304756)) (node (node (lf 1253401) (lf 119861129461846) (lf 1253401) (lf 1253401)) (lf 12349530290) (lf 136903761928345) (lf 3178789)) (node (lf 2214830097) (lf 139100905971869) (lf 133606435250403) (lf 3539287)) (node (lf 12416589993) (lf 50033081294923) (lf 13429720636300764741676) (lf 102264245534736)))) (node (node (node (node (lf 1105927) (lf 15369175064) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 7315497035) (lf 1892527)) (node (node (lf 13892722831) (lf 12214362166) (lf 13892722831) (lf 13892722831)) (lf 92484965266054652776169490) (lf 6241820755) (lf 1121530463204868280)) (node (node (lf 10537361547) (lf 15705350250) (lf 10537361547) (lf 10537361547)) (lf 136901614280857) (lf 1810525) (lf 3309875)) (node (lf 1859747) (lf 1745097) (lf 15638257891) (lf 3178857))) (node (node (node (lf 92918464454791) (lf 10469810204) (lf 92918464454791) (lf 92918464454791)) (lf 12684992683) (lf 1695823) (lf 1666395090623021106)) (node (node (lf 7674638256168252833928) (lf 12483076154) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3825639475) (lf 48934106587159) (lf 1139544861982818492)) (node (node (lf 1286173) (lf 136355146301546) (lf 1286173) (lf 1286173)) (lf 103916399648923) (lf 139103053766813) (lf 3408193)) (node (lf 56628003282983) (lf 118211393167559) (lf 136905372803273) (lf 3391859))) (node (node (node (lf 11476770955) (lf 14362001443) (lf 11476770955) (lf 11476770955)) (lf 1360113478899384334) (lf 5436448785) (lf 112434528969722038816768052)) (node (node (lf 117108525703317) (lf 16643981379) (lf 117108525703317) (lf 117108525703317)) (lf 16443220149) (lf 8120901717) (lf 3293449)) (node (lf 8117414155484147122316) (lf 68723570860061) (lf 6241787937) (lf 3244363)) (node (lf 1384489) (lf 5973286921) (lf 15906726091) (lf 3359103))) (node (node (node (lf 774704907479523466) (lf 16912769148) (lf 774704907479523466) (lf 774704907479523466)) (lf 97318524493969) (lf 102158438002440724053245970) (lf 66528306077753)) (node (node (lf 119307817394325) (lf 128657222615126) (lf 119307817394325) (lf 119307817394325)) (lf 1515577) (lf 1794139) (lf 3309861)) (node (lf 2214797329) (lf 1135011022429847708) (lf 1876069) (lf 3490139)) (node (lf 15637881001) (lf 58829174300683) (lf 139104127639757) (lf 126453501706256)))) (node (node (node (node (lf 2617368583) (lf 133051108442136) (lf 2617368583) (lf 2617368583)) (lf 8633913990596238000266) (lf 7315628109) (lf 16175177937)) (node (node (lf 13892706439) (lf 12214640694) (lf 13892706439) (lf 13892706439)) (lf 100617462112403) (lf 7852499029) (lf 68727329235005)) (node (node (lf 120407060603027) (lf 16242221170) (lf 120407060603027) (lf 120407060603027)) (lf 1116994424628740248) (lf 6241869853) (lf 3424567)) (node (lf 1384611) (lf 1876181) (lf 15504007367) (lf 3359083))) (node (node (node (lf 110511187435657) (lf 16107405340) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 12322848423588720623686) (lf 134156727894226)) (node (node (lf 5570224147) (lf 16107651130) (lf 5570224147) (lf 5570224147)) (lf 3825639445) (lf 12617996332616565440534) (lf 3187075)) (node (node (lf 121506840682651) (lf 16913399932) (lf 121506840682651) (lf 121506840682651)) (lf 103366643826858) (lf 995415378645057692) (lf 3522881)) (node (lf 56628003266567) (lf 127008023109831) (lf 8855486620552901755048) (lf 3277173))) (node (node (node (lf 13624270987) (lf 1876003) (lf 13624270987) (lf 13624270987)) (lf 96218744414351) (lf 132505178579089) (lf 136905641320661)) (node (node (lf 30238247673875) (lf 13825253454) (lf 30238247673875) (lf 30238247673875)) (lf 31339772698647) (lf 8120901657) (lf 3490065)) (node (lf 10738679950) (lf 8389107757) (lf 1585318752055590944) (lf 3539279)) (node (lf 7046766631) (lf 15638012103) (lf 15772442827) (lf 3473791))) (node (node (node (lf 25839664226311) (lf 113261375242286) (lf 25839664226311) (lf 25839664226311)) (lf 1080961229026328744) (lf 118211795902611) (lf 1693419988130267192)) (node (node (lf 828750302635262088) (lf 138552827412566) (lf 828750302635262088) (lf 828750302635262088)) (lf 8120639543) (lf 12765570287955625001034) (lf 3260711)) (node (lf 10805813393) (lf 4094042145) (lf 958565) (lf 3375457)) (node (lf 32438747504683) (lf 129207314784459) (lf 132507057627309) (lf 136349106503696))))) (node (node (node (node (node (lf 1138823) (lf 95667712540696) (lf 1138823) (lf 1138823)) (lf 58827026554891) (lf 981897982156300426) (lf 1974503)) (node (node (lf 9961593089371192508422) (lf 126455514972206) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 63225610018867) (lf 133605361344659) (lf 136905641107641)) (node (node (lf 1269787) (lf 16107913306) (lf 1269787) (lf 1269787)) (lf 8120639529) (lf 121510733439131) (lf 3440943)) (node (lf 319523) (lf 175925618933792) (lf 1892455) (lf 3162467))) (node (node (node (lf 13355786375) (lf 95667980976156) (lf 13355786375) (lf 13355786375)) (lf 3020251149) (lf 14832771277) (lf 1990771)) (node (node (lf 82209907429036952849072140) (lf 133053121708086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 133603213631667) (lf 14832836821) (lf 139104664527069)) (node (node (lf 14698111123) (lf 128658296356966) (lf 14698111123) (lf 14698111123)) (lf 33539064422427) (lf 6241755165) (lf 3440955)) (node (lf 1876137) (lf 56630687899719) (lf 66527500755017) (lf 3178861))) (node (node (node (lf 1138699) (lf 11678277678) (lf 1138699) (lf 1138699)) (lf 8707709976289488486540) (lf 113813078204559) (lf 2007157)) (node (node (lf 14161191059) (lf 14362001475) (lf 14161191059) (lf 14161191059)) (lf 12685058227) (lf 14430126278) (lf 3326211)) (node (lf 121508719763613) (lf 1548349) (lf 778327) (lf 3260741)) (node (lf 100616656707719) (lf 1646665) (lf 59930565173291) (lf 3424633))) (node (node (node (lf 1155085) (lf 1966115) (lf 1155085) (lf 1155085)) (lf 3288719405) (lf 63228026200147) (lf 139104933028021)) (node (node (lf 47832446984199) (lf 133054732320846) (lf 47832446984199) (lf 47832446984199)) (lf 101717107957927) (lf 119311441666201) (lf 3293467)) (node (lf 1318945) (lf 103916399599773) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 12416524455) (lf 14564270217) (lf 1941613) (lf 10939924496)))) (node (node (node (node (lf 1335435) (lf 117657945423896) (lf 1335435) (lf 1335435)) (lf 102815948431499) (lf 1679437) (lf 1925327)) (node (node (lf 96216999387271) (lf 136351119769646) (lf 96216999387271) (lf 96216999387271)) (lf 63225878470707) (lf 1089990970819895442) (lf 136905573990584)) (node (node (lf 10404224881745549475850) (lf 15435874405) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 101717107875993) (lf 120960977617050) (lf 3211569)) (node (lf 1368227) (lf 811075) (lf 1612345848116297766) (lf 3408231))) (node (node (node (lf 891803995215036551) (lf 113260167282716) (lf 891803995215036551) (lf 891803995215036551)) (lf 7315267629) (lf 14832738445) (lf 1666395641519816786)) (node (node (lf 7674566190327676371080) (lf 113262180548666) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8929043885775664726162) (lf 16443416725) (lf 139104597409980)) (node (node (lf 120409073868947) (lf 138553901154406) (lf 120409073868947) (lf 120409073868947)) (lf 1414163272302936090) (lf 121510733455517) (lf 3277117)) (node (lf 1026919682631073954) (lf 56630687883271) (lf 136905372803303) (lf 3285391))) (node (node (node (lf 2885902347) (lf 12483584058) (lf 2885902347) (lf 2885902347)) (lf 25841409253391) (lf 5436465229) (lf 68727329415253)) (node (node (lf 945853788618653843) (lf 15704342595) (lf 945853788618653843) (lf 945853788618653843)) (lf 12416622741) (lf 8120901719) (lf 3514795)) (node (lf 8117288054694580748428) (lf 8389107771) (lf 6376054863) (lf 3211591)) (node (lf 127005875298439) (lf 5973352521) (lf 1630362445917274154) (lf 3375485))) (node (node (node (lf 112710479126669) (lf 16643981347) (lf 112710479126669) (lf 112710479126669)) (lf 3288670225) (lf 63227757748243) (lf 9298276040562678857908)) (node (node (lf 48932092846089) (lf 14362124374) (lf 48932092846089) (lf 48932092846089)) (lf 101167352135846) (lf 1117012018962530504) (lf 3195173)) (node (lf 2214830097) (lf 139100905906333) (lf 1053968771944571042) (lf 3211609)) (node (lf 11879653513) (lf 58829174317131) (lf 13429788191944442740780) (lf 113259361976336)))) (node (node (node (node (lf 1006706695) (lf 126454038577176) (lf 1006706695) (lf 1006706695)) (lf 129205167022219) (lf 6241787981) (lf 1695919)) (node (node (lf 11745222795) (lf 113261912113206) (lf 11745222795) (lf 11745222795)) (lf 92487031301390908245950482) (lf 7852433491) (lf 2072701)) (node (node (lf 12550643867) (lf 1966181) (lf 12550643867) (lf 12550643867)) (lf 136901614182553) (lf 6241869909) (lf 3326259)) (node (lf 368681) (lf 1876169) (lf 128108608643271) (lf 3211625))) (node (node (node (lf 110510650499207) (lf 15369207836) (lf 110510650499207) (lf 110510650499207)) (lf 11611234445) (lf 44535523139655) (lf 134706483716307)) (node (node (lf 1204243) (lf 15369453626) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 12617996333166656897094) (lf 1139544861982818492)) (node (node (lf 85837127663781805736280084) (lf 138554169589866) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399583387) (lf 139103053717661) (lf 3440961)) (node (lf 56628540153895) (lf 113812943986823) (lf 136905372803241) (lf 3424627))) (node (node (node (lf 13624254603) (lf 14362632278) (lf 13624254603) (lf 13624254603)) (lf 1360112928808026126) (lf 5436416017) (lf 112434676543674628493180980)) (node (node (lf 954862087250813074) (lf 16912449603) (lf 954862087250813074) (lf 954862087250813074)) (lf 1499191) (lf 5973385241) (lf 3162383)) (node (lf 8117414157133615890572) (lf 4094074909) (lf 5973352481) (lf 3359055)) (node (lf 3288670247) (lf 99135754527527676485877768) (lf 15906726059) (lf 3383707))) (node (node (node (lf 918828892453707914) (lf 100067235512366) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030833297) (lf 102158438020455122562727954) (lf 66528305946681)) (node (node (lf 119309428007061) (lf 16107880534) (lf 119309428007061) (lf 119309428007061)) (lf 3825655861) (lf 51133398278219) (lf 3326245)) (node (lf 270361) (lf 1135011022027194524) (lf 827491) (lf 3539291)) (node (lf 15637749897) (lf 99740291233316286277107722) (lf 139104127639725) (lf 128652524994576)))) (node (node (node (node (lf 4764852231) (lf 136349643374616) (lf 4764852231) (lf 4764852231)) (lf 8633913991695749628042) (lf 6241755149) (lf 16175177905)) (node (node (lf 13892968591) (lf 15369420854) (lf 13892968591) (lf 13892968591)) (lf 133602945179827) (lf 14564368595) (lf 1711436585663037532)) (node (node (lf 102814874558603) (lf 16643981413) (lf 102814874558603) (lf 102814874558603)) (lf 1116994424628641944) (lf 68725718605853) (lf 3506487)) (node (lf 1417379) (lf 125358554317000) (lf 15504007335) (lf 3391851))) (node (node (node (lf 900803498022609030) (lf 133051376877596) (lf 900803498022609030) (lf 900803498022609030)) (lf 15906250925) (lf 12322848423588720623630) (lf 134156727894194)) (node (node (lf 3422773267) (lf 133053390143546) (lf 3422773267) (lf 3422773267)) (lf 7852204085) (lf 118761685926086) (lf 3195139)) (node (node (lf 121506572230805) (lf 136355683172466) (lf 121506572230805) (lf 121506572230805)) (lf 103366643826842) (lf 1135028616763703452) (lf 3547567)) (node (lf 88858040197222780681601030) (lf 118211393151111) (lf 9150634525732254580904) (lf 3309941))) (node (node (node (lf 11476885643) (lf 15435874339) (lf 11476885643) (lf 11476885643)) (lf 11745452199) (lf 132505178546321) (lf 136905641320629)) (node (node (lf 47830433718291) (lf 15369617486) (lf 47830433718291) (lf 47830433718291)) (lf 1396146674501828646) (lf 103972048106303450790821912) (lf 3162391)) (node (lf 1310874) (lf 8389107741) (lf 1585318751787155488) (lf 3162451)) (node (lf 3825606697) (lf 13490512009) (lf 15772442795) (lf 3506559))) (node (node (node (lf 43431850270727) (lf 117659421818926) (lf 43431850270727) (lf 43431850270727)) (lf 1080961229026328720) (lf 133605361361107) (lf 1693419988130136120)) (node (node (lf 972865490711117960) (lf 14630559834) (lf 972865490711117960) (lf 972865490711117960)) (lf 66524279136281) (lf 12765570287955625000986) (lf 3326247)) (node (lf 10805780625) (lf 3825606689) (lf 1876195) (lf 3408225)) (node (lf 58827026571307) (lf 129207314800843) (lf 139104127393965) (lf 138548129792016))))) (node (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 58827831861259) (lf 1053955576194228362) (lf 1974479)) (node (node (lf 9731956875) (lf 128654538260526) (lf 9731956875) (lf 9731956875)) (lf 63225878454323) (lf 1089990970954121427) (lf 136904835801273)) (node (node (lf 50031738724379) (lf 133055537627226) (lf 50031738724379) (lf 50031738724379)) (lf 8120639513) (lf 120410684874907) (lf 3457327)) (node (lf 352291) (lf 581699) (lf 57731273482311) (lf 3309923))) (node (node (node (lf 11208351879) (lf 100066027552796) (lf 11208351879) (lf 11208351879)) (lf 7315234859) (lf 15906513101) (lf 64329148555347)) (node (node (lf 82209907429036952849072136) (lf 136351656640566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 133602945163411) (lf 16443449557) (lf 139104664395965)) (node (node (lf 12550627467) (lf 16108011622) (lf 12550627467) (lf 12550627467)) (lf 32439015923739) (lf 8389369885) (lf 3473723)) (node (lf 1482925) (lf 56630687948871) (lf 66527500754985) (lf 3244397))) (node (node (node (lf 1812062219) (lf 12214255651) (lf 1812062219) (lf 1812062219)) (lf 1433647) (lf 13893197967) (lf 68727597867123)) (node (node (lf 12013756563) (lf 14630469699) (lf 12013756563) (lf 12013756563)) (lf 12148170901) (lf 1777753) (lf 3350935)) (node (lf 121506572181645) (lf 4094124085) (lf 778319) (lf 3293509)) (node (lf 127005875314855) (lf 5436416071) (lf 58830516477995) (lf 3449251))) (node (node (node (lf 86321394720907) (lf 1966243) (lf 86321394720907) (lf 86321394720907)) (lf 3288719401) (lf 63227623530515) (lf 9298276040563618513076)) (node (node (lf 10256632912558071889926) (lf 136353267253326) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 101167352135846) (lf 136903762043033) (lf 3375389)) (node (lf 2214830105) (lf 139100906021037) (lf 106994141352965631956762658) (lf 3424599)) (node (lf 11342766217) (lf 15638012041) (lf 68726792478797) (lf 95667175669776)))) (node (node (node (node (lf 1335443) (lf 119856968712216) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 5436448843) (lf 1925295)) (node (node (lf 113809185431687) (lf 138550143057966) (lf 113809185431687) (lf 113809185431687)) (lf 63225610002451) (lf 1744981) (lf 1121530463204868280)) (node (node (lf 10404368996933625331722) (lf 15436914790) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 136901614297257) (lf 120960977551514) (lf 3162419)) (node (lf 1400995) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3424615))) (node (node (node (lf 9740205152083657170950) (lf 117658213859356) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7315365933) (lf 15906480269) (lf 1666395641519816754)) (node (node (lf 7674638247921714299016) (lf 117660227125306) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8929061900174174208146) (lf 9003002018649834406036) (lf 139104597278908)) (node (node (lf 120409073868939) (lf 16108044394) (lf 120409073868939) (lf 120409073868939)) (lf 1414162721943142426) (lf 139103053766861) (lf 3350935)) (node (lf 1368103) (lf 98531217785703672605851654) (lf 136904835915977) (lf 3482023))) (node (node (node (lf 5033385995) (lf 13825064995) (lf 5033385995) (lf 5033385995)) (lf 1360113478899417126) (lf 5436465225) (lf 68727329415221)) (node (node (lf 86321931657363) (lf 1966147) (lf 86321931657363) (lf 86321931657363)) (lf 16443187381) (lf 5973401625) (lf 3547567)) (node (lf 8117414157133615939732) (lf 68723570860085) (lf 6241853521) (lf 3424585)) (node (lf 8486322024707362447522) (lf 7047094345) (lf 1630361895557480490) (lf 3391869))) (node (node (node (lf 112711552868493) (lf 16644333688) (lf 112711552868493) (lf 112711552868493)) (lf 11215841098488869093392) (lf 63228026183699) (lf 2039929)) (node (node (lf 84628054252200188107210772) (lf 15369683030) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12349530278) (lf 977398781112287384) (lf 3227941)) (node (lf 270365) (lf 851282596235411612) (lf 1089997568963535010) (lf 3359067)) (node (lf 15637815465) (lf 58829979639883) (lf 139104396091627) (lf 117657408552976)))) (node (node (node (node (lf 2617319431) (lf 128653061865496) (lf 2617319431) (lf 2617319431)) (lf 6862972516324592599178) (lf 7315529805) (lf 1080992568866095278)) (node (node (lf 13892706443) (lf 117659958689846) (lf 13892706443) (lf 13892706443)) (lf 92487031319405306755432466) (lf 7852466261) (lf 68727329366109)) (node (node (lf 14698127515) (lf 1966309) (lf 14698127515) (lf 14698127515)) (lf 833265998702641304) (lf 6241869901) (lf 3359031)) (node (lf 434221) (lf 1745101) (lf 15638257863) (lf 3309929))) (node (node (node (lf 110511187370119) (lf 126454307012636) (lf 110511187370119) (lf 110511187370119)) (lf 15906218155) (lf 44535523139599) (lf 134706483585203)) (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 7852171315) (lf 12617996333166656897046) (lf 3129438)) (node (node (lf 85837127663781805736280076) (lf 16242311282) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 102816351084699) (lf 139103053652125) (lf 3473729)) (node (lf 30239724199943) (lf 127008023060679) (lf 136904835670185) (lf 3473779))) (node (node (node (lf 10403045515) (lf 14630469667) (lf 10403045515) (lf 10403045515)) (lf 97318524510351) (lf 114912858316945) (lf 112434676557187076642734132)) (node (node (lf 954862087519248530) (lf 117661569302606) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772796967) (lf 8120901705) (lf 3211535)) (node (lf 10805797007) (lf 8389107765) (lf 1585318752055656528) (lf 3457359)) (node (lf 3825541159) (lf 14027399367) (lf 130307900334251) (lf 3408255))) (node (node (node (lf 1171471) (lf 102266258800686) (lf 1171471) (lf 1171471)) (lf 132503030800529) (lf 120410953392339) (lf 66527500640313)) (node (node (lf 119309428072601) (lf 133055269191766) (lf 119309428072601) (lf 119309428072601)) (lf 3825655849) (lf 51133398278171) (lf 3162407)) (node (lf 270353) (lf 4094107697) (lf 860261) (lf 3244381)) (node (lf 8560118009301034123400) (lf 120410416455883) (lf 139104396091597) (lf 16107307024)))) (node (node (node (node (lf 4764917767) (lf 138548666662936) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 14832738507) (lf 16175145137)) (node (node (lf 7600842263877932630150) (lf 126456051843126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 102816485367955) (lf 14832804051) (lf 1711436585663037500)) (node (node (lf 120407060603019) (lf 16644874360) (lf 120407060603019) (lf 120407060603019)) (lf 1116994424494424216) (lf 8389369941) (lf 3522871)) (node (lf 1482915) (lf 1630279) (lf 15503777959) (lf 3441003))) (node (node (node (lf 900812294115631238) (lf 136349911810076) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992653) (lf 12322848423588720590862) (lf 134156727763122)) (node (node (lf 5570256915) (lf 136351925076026) (lf 5570256915) (lf 5570256915)) (lf 4094074901) (lf 118761685926086) (lf 3227907)) (node (node (lf 121508719730843) (lf 138554706460786) (lf 121508719730843) (lf 121508719730843)) (lf 103366643761306) (lf 1135028616763637916) (lf 3178821)) (node (lf 88859811120682653817520134) (lf 127007486173319) (lf 9150666052578913616040) (lf 3342709))) (node (node (node (lf 13624369291) (lf 15436374118) (lf 13624369291) (lf 13624369291)) (lf 11745452175) (lf 1728595) (lf 139104664576213)) (node (node (lf 47830433718279) (lf 126457662455886) (lf 47830433718279) (lf 47830433718279)) (lf 1396146674501828630) (lf 136903762043093) (lf 3375385)) (node (lf 10738679950) (lf 95509714816837451367415836) (lf 1585317652275527712) (lf 3277139)) (node (lf 7046832169) (lf 14564335817) (lf 15772246187) (lf 3539327))) (node (node (node (lf 43433863553039) (lf 119858445107246) (lf 43433863553039) (lf 43433863553039)) (lf 1080961229026295952) (lf 133605361377491) (lf 1693419987324829752)) (node (node (lf 972878685320454292) (lf 15369715802) (lf 972878685320454292) (lf 972878685320454292)) (lf 3825639449) (lf 12765570287955624935450) (lf 3244331)) (node (lf 88521223381137) (lf 175925887434800) (lf 1908965) (lf 3490145)) (node (lf 58827831877675) (lf 120410416439435) (lf 8855504637150434525356) (lf 85772107743256))))) (node (node (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (lf 90068884478223274941366282) (lf 1053962173263995018) (lf 1974447)) (node (node (lf 96216999387275) (lf 16107552814) (lf 96216999387275) (lf 96216999387275)) (lf 63225475784723) (lf 981902380739747986) (lf 136905574121688)) (node (node (lf 50031738707987) (lf 136354072559706) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974297) (lf 120960977617098) (lf 3506479)) (node (lf 417827) (lf 614467) (lf 57731273482279) (lf 3342691))) (node (node (node (lf 13355835527) (lf 102265050841116) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 14027432077) (lf 64329148424243)) (node (node (lf 82209907429036952849055752) (lf 138550679928886) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 133603213598867) (lf 16443482325) (lf 139104127525053)) (node (node (lf 14698111115) (lf 133056342933606) (lf 14698111115) (lf 14698111115)) (lf 1414163272303001642) (lf 105181121517887267174711324) (lf 3506491)) (node (lf 1876141) (lf 47834057990151) (lf 13282128667113555558440) (lf 3309933))) (node (node (node (lf 2885804043) (lf 12215148598) (lf 2885804043) (lf 2885804043)) (lf 26941189349415) (lf 936862535504150670) (lf 66528306159701)) (node (node (lf 14161240211) (lf 1876035) (lf 14161240211) (lf 14161240211)) (lf 16443154611) (lf 5973401685) (lf 3449251)) (node (lf 121508719730837) (lf 4094124077) (lf 6376087639) (lf 3342661)) (node (lf 100617059360903) (lf 5973286983) (lf 1630362445917470794) (lf 3187075))) (node (node (node (lf 95117487743115) (lf 16241279011) (lf 95117487743115) (lf 95117487743115)) (lf 3288719377) (lf 63228026216531) (lf 9150688575524852891828)) (node (node (lf 10256777027746147745798) (lf 138552290541646) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 101167352135846) (lf 136903762026649) (lf 3490077)) (node (lf 2214830105) (lf 139100906021021) (lf 106994141370980030466244642) (lf 3490135)) (node (lf 15637749927) (lf 1663051) (lf 68726792478765) (lf 100065222246416)))) (node (node (node (node (lf 89070240874630) (lf 10201374744) (lf 89070240874630) (lf 89070240874630)) (lf 102816082649227) (lf 6241755211) (lf 1892559)) (node (node (lf 11745239183) (lf 102266795671606) (lf 11745239183) (lf 11745239183)) (lf 63225878437907) (lf 5973385299) (lf 136904768684216)) (node (node (lf 10537361555) (lf 15704342629) (lf 10537361555) (lf 10537361555)) (lf 136901614297241) (lf 120410617757850) (lf 3277107)) (node (lf 1466531) (lf 1679561) (lf 1612345298024710182) (lf 3457383))) (node (node (node (lf 84122371432583) (lf 119857237147676) (lf 84122371432583) (lf 84122371432583)) (lf 11879686315) (lf 8707854109071898132620) (lf 1666395641519685682)) (node (node (lf 7674638256168252850316) (lf 119859250413626) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 1761367) (lf 139104060407996)) (node (node (lf 8043618171440365453450) (lf 133056611369066) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 103916399648939) (lf 121510733389981) (lf 3375425)) (node (lf 30239724216359) (lf 98531217821732469624815622) (lf 136904835915945) (lf 3359091))) (node (node (node (lf 10403029131) (lf 13825761358) (lf 10403029131) (lf 10403029131)) (lf 1360113478899417102) (lf 5436465169) (lf 68727597867061)) (node (node (lf 99516339658901) (lf 16241279043) (lf 99516339658901) (lf 99516339658901)) (lf 12685058197) (lf 66526426882073) (lf 3383707)) (node (lf 8117414157133615939724) (lf 68723570860077) (lf 6241853473) (lf 3162443)) (node (lf 8486285992611741450374) (lf 7047159881) (lf 15906726115) (lf 3416479))) (node (node (node (lf 112711552966797) (lf 16912449571) (lf 112711552966797) (lf 112711552966797)) (lf 97318524526737) (lf 102157552558725185994768402) (lf 66528306077785)) (node (node (lf 88520954912905) (lf 126458199326806) (lf 88520954912905) (lf 88520954912905)) (lf 12282380454) (lf 1117012018828214424) (lf 3260709)) (node (lf 2214797329) (lf 1135011022429913244) (lf 1089999767986790562) (lf 3391835)) (node (lf 12416524425) (lf 50033081278475) (lf 132507057873101) (lf 119856431841296)))) (node (node (node (node (lf 1543626759) (lf 16107372568) (lf 1543626759) (lf 1543626759)) (lf 8633859947400709554314) (lf 5436448781) (lf 16175177961)) (node (node (lf 11745222791) (lf 119858981978166) (lf 11745222791) (lf 11745222791)) (lf 102816619602099) (lf 5973385237) (lf 68727329366077)) (node (node (lf 102814874558611) (lf 16241279077) (lf 102814874558611) (lf 102814874558611)) (lf 1116994424628740264) (lf 8389369947) (lf 3408183)) (node (lf 10773348927599370633250) (lf 1876173) (lf 128108608413863) (lf 3342697))) (node (node (node (lf 92919001391241) (lf 128653330300956) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 43435743043599) (lf 133605898215603)) (node (node (lf 3422740499) (lf 128655343566906) (lf 3422740499) (lf 3422740499)) (lf 4094107701) (lf 12617996333166656798742) (lf 3162371)) (node (node (lf 88521223397525) (lf 16644964472) (lf 88521223397525) (lf 88521223397525)) (lf 846779546229620890) (lf 1135028616763703500) (lf 3506497)) (node (lf 56628540203047) (lf 118210990497927) (lf 9150666052579048063176) (lf 3539315))) (node (node (node (lf 11476787339) (lf 14631067738) (lf 11476787339) (lf 11476787339)) (lf 11879702699) (lf 114912858284177) (lf 139104933028083)) (node (node (lf 954862087519273109) (lf 119860592590926) (lf 954862087519273109) (lf 954862087519273109)) (lf 31339772796951) (lf 5973286937) (lf 3375377)) (node (lf 10738679950) (lf 4094009373) (lf 1585318752055656480) (lf 3490127)) (node (lf 2751782921) (lf 14564270279) (lf 130307900137643) (lf 3441023))) (node (node (node (lf 25839664226315) (lf 11677491246) (lf 25839664226315) (lf 25839664226315)) (lf 797232803100295312) (lf 133605092925651) (lf 1693419988130267224)) (node (node (lf 119309428007049) (lf 136353804124246) (lf 119309428007049) (lf 119309428007049)) (lf 3825655833) (lf 51133398212635) (lf 3211559)) (node (lf 10805813401) (lf 4094107681) (lf 893029) (lf 3318163)) (node (lf 1400875) (lf 129206509478091) (lf 139104396091565) (lf 133050571571216)))) (node (node (node (node (lf 9597689991) (lf 10469269532) (lf 9597689991) (lf 9597689991)) (lf 3288703019) (lf 15906480331) (lf 132507057856721)) (node (node (lf 26939175854093) (lf 128655075131446) (lf 26939175854093) (lf 26939175854093)) (lf 133603213615283) (lf 16443416787) (lf 1711436585662906428)) (node (node (lf 120409073885339) (lf 16912449637) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 6241820701) (lf 3359035)) (node (lf 1417385) (lf 47834058006599) (lf 1044962122311188646) (lf 3457387))) (node (node (node (lf 900812294652502150) (lf 138548935098396) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906349229) (lf 12322848423038629232654) (lf 1099011914909499570)) (node (node (lf 5570453523) (lf 138550948364346) (lf 5570453523) (lf 5570453523)) (lf 7852236853) (lf 14497276114) (lf 3285391)) (node (node (lf 103914654638229) (lf 138555109113976) (lf 103914654638229) (lf 103914654638229)) (lf 846779546229620890) (lf 1135028616360984732) (lf 3195205)) (node (lf 100617059377319) (lf 127008023044231) (lf 1925227) (lf 3252619))) (node (node (node (lf 13624500363) (lf 15704342563) (lf 13624500363) (lf 13624500363)) (lf 792729753094504590) (lf 50033618231379) (lf 139104664576181)) (node (node (lf 47832447000599) (lf 128656685744206) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501730326) (lf 119311441764505) (lf 3162395)) (node (lf 1310862) (lf 103916399665309) (lf 1859683) (lf 3293523)) (node (lf 7046897705) (lf 15638077641) (lf 129207851638955) (lf 83572547584016))) (node (node (node (lf 43433863536651) (lf 11677769774) (lf 43433863536651) (lf 43433863536651)) (lf 1466419) (lf 120410953375891) (lf 136905641238745)) (node (node (lf 972878684850651272) (lf 126458467762266) (lf 972878684850651272) (lf 972878684850651272)) (lf 8120639541) (lf 12765570287405265141786) (lf 3359023)) (node (lf 88521156264080) (lf 175925887434784) (lf 1941733) (lf 3514795)) (node (lf 32438747488267) (lf 129207314768011) (lf 9298226494919463764140) (lf 10200834072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12fa4a0c5450871 0xe6a4a1c2e90c6a 0x1f4c3c4494587ba 0x1c0e3e287028f13) (w 0x205a4a3c7d30e5d 0x1ce24a4c93709b2 0x40c19d47398d9a 0x1f0e3e287c29297)) (q (w 0xe6a4a6c3dd09dd 0x1f4c37f494f89c6 0x254e3ed86b492a3 0x1f4435a49558d96) (w 0x25663e089578d9e 0x1f424adc3050cf5 0x257635a87790fa6 0x1f4c38f495f8ab6))) (q (q (w 0x1bc24b0c7790e3f 0x258e0cb87450eee 0x256433d4965871a 0x1e3e364878e92cf) (w 0x78c17449698b1e 0x1bfe4a386fe92d7 0xe6a4b6c2f105d1 0x142a22ac45508ae)) (q (w 0x1dfc36c44578246 0x25be0db824c8db3 0x20e24b8c2a30671 0x1f724b9c9030a32) (w 0x20e24bac6b50d9a 0x150c35a49778692 0x19ec3e086cf0fa2 0x150c47446cf8996)))) (q (q (q (w 0x80412749798a82 0x63c153800e92f7 0x1c363e3870c92fb 0x25fe0cb82930dd2) (w 0xdf24c0c2f905b5 0xb3433549838696 0x261e010803e930b 0xf561ea83dd0981)) (q (w 0x1aaa4c4c2c10551 0x1cba4c5c231046a 0x1394347498d8e3e 0x264632b863c931f) (w 0x264e3e687cf0ef5 0x3a4cac3670675 0x26c449499790a6 0x138c07d499990e6))) (q (q (w 0x1df63bf877c9337 0x267e2ac899d8e6e 0x1d5a3aac7ad0ea9 0x268638387578efe) (w 0x1cc2363c6c70e31 0x1db24d1c7cd0f9e 0x26963bc876d8fa6 0x1c82365c6cb0e4d)) (q (w 0x1b2c3b849a78f9e 0x215e42b800e8d97 0x3a4d4c99f0701 0x212c00749ab90e2) (w 0x26b608781111097 0x1c723ebc7d70d69 0x137c4a7497592ea 0x21f404d88d6929f))))) (q (q (q (q (w 0x215c04a88d6935f 0x1b2636487049363 0x3a39ac73504a2 0x1c524d9c123024e) (w 0x26d639787158fa6 0x160435449b785be 0x1f143b249b98afe 0x1d8e3e987628ecb)) (q (w 0x1f62423c847001d 0x1c1635a87050f5a 0x1b3438449bb84a2 0x225417c88f68e13) (w 0x26fe0e482ee937b 0x22924e0c52d0735 0x1de24e1c8950996 0x1f3c3e649c58ec6))) (q (q (w 0x272618782e8938f 0x1c3a4e5c09502b9 0x1afe37782950d7e 0x214e47688530355) (w 0x1aaa4e6c73d0719 0x6aa4e7c57f0b02 0x1bca438c92110e2 0x258a362c1970d8a)) (q (w 0x572379c38d0572 0x4840ad49638126 0x274e32b868a93a3 0x15ec4eac5810c75) (w 0xcec02d833893af 0x276e02b834093b3 0x5824eec99d0701 0x11fc25f49df8252)))) (q (q (q (w 0x62c0c782ee93c3 0x494090885693c7 0x24c0b049e58252 0x5824f4c12513cf) (w 0x195c31d49eb8136 0x27be39a838093db 0x1d4a4f8c12302b5 0x27ce3bc87538fa6)) (q (w 0x1a1a3b7c7cf0edd 0x16ac47749f58cae 0x1c0c38c49f791e6 0x12a40a380d48e07) (w 0x119c47f4719859e 0x20fa4fdc92713f3 0x1f424fec34b0692 0x1f4635a8381128e))) (q (q (w 0xd2441a49ff86b6 0xd2445d4a01916a 0xd6c4464a039076 0xd6c4994a059046) (w 0x210c0074a07906e 0x278e4f1800e9413 0x352427c84f001d 0x160431c4a0b858a)) (q (w 0xdac0a84a0d8af6 0x62c0e74a0f8a6a 0x1f6e3bf87da839f 0x28462be85810d11) (w 0x222a509c2a105d1 0x1e6250ac87b0996 0x8041954a178fa6 0xc6250dc3511433)))))) (q (q (q (q (q (w 0xe0a18cc31b0342 0x1cd41c1431b84ce 0x1174287473584ce 0x1f143d94a1d87ce) (w 0x1eba50fc7230f67 0x5dc0ad47af8fa6 0xdfc4a387988fa7 0x67c0d283168f33)) (q (w 0x143c20e8404928f 0x7a413b4a218a16 0x7360f181cc84ef 0x2440db87350fdd) (w 0x15142a088d7135e 0x268c1bf473580ea 0x6dc47f49af8d3e 0x43c0ad4a23912e))) (q (q (w 0x289e2bf85fe944b 0xcea4b0c9610ab9 0xdfa514c2c10592 0x26341944a2b8e5e) (w 0x1c0c16d4a2d86fe 0x1c0e145820104a6 0x1ba4517c7c70d6d 0x80c518c1970002)) (q (w 0x191c33d4a3383f6 0x279404487ee946b 0x136433d4a378252 0x1ec63e787b09473) (w 0x24c251dc20104a5 0x1bfc1c04a3d85f2 0x1adc00046ff849e 0x269c3c546b78d72)))) (q (q (q (w 0x1c843e787008d73 0x28fe0a1853e8f17 0x206a520c49d0a7d 0xcaa521c2f705f2) (w 0x29161bf898d931a 0x291e45e82011115 0x238a524c2f910e5 0x15144494a4b8a8a)) (q (w 0x293e2a288e4949b 0x142a528c54511cd 0x151446b4a538252 0xa2c1964a558a82) (w 0x29660db825294af 0x1a7a366c6cd0e51 0xbec51c47298c8a 0x296e0db858e9473))) (q (q (w 0x15b60c8857b0ad9 0x57a52ec71f0f95 0x150c46a4a5f8132 0x298e17c838294c3) (w 0x28b2532c6430d51 0xd0c3564a2d8692 0x17b43544a678c86 0x14a629489c094d3)) (q (w 0x151453049c18a0e 0x29ae252866694c3 0x1c0a4dac9b505b9 0x178c5324703836e) (w 0x140c19e4a658c56 0x144432186ac94db 0x29c6095850a94df 0x1c943cfc7ad0f3d))))) (q (q (q (q (w 0x1aa416886668f5b 0x1ae452b4a738d5e 0x6dc10086b98b1e 0xa2c1944a758ac2) (w 0x29e610085ca94ef 0x213a3cdc7cf0f35 0x1eb42e44a7b8a8a 0x178c35747ad8656)) (q (w 0x29fe298817e94fb 0x22aa540c6cd064d 0x15044d84a838a8a 0x26c652a84310132) (w 0x23fa542c1b705b5 0x129c3574a878a82 0x2a2e2a288dc9513 0x1d6a546c2f9149d))) (q (q (w 0x2a3e39e875b8f8e 0x239a3a7c7c70e9d 0x26c5044a918c8a 0x99c3fa409b8132) (w 0xf0254ac8871527 0x130c25f8a9787ae 0x2a6e23e850e9533 0x73a3c6c7c50f19)) (q (w 0x16c0ae496b92d6 0x2a7e01484c2953b 0x12fc550c4a30735 0x111a551c42307aa) (w 0x1302552c0250052 0xf5c25f4aa78052 0x2aae20e850a9553 0xdb2556c12302c1)))) (q (q (q (w 0xeec2614aaf846e 0x2ace13f82ee9563 0x15b255ac19f0639 0x2ade2f0856d8c12) (w 0x19a255cc49d0735 0x2aee343868f059a 0x9ee13e819f04f5 0x1a1a13eca650b8d)) (q (w 0x7c42dc4a658c86 0x172a55ec6870d16 0x78c0e74abf8f3e 0x2b0e4b582ee9583) (w 0x2b1e0ad8ac5818a 0x1cf2400c801001d 0x1cf61c68001145e 0x28be308860d0ad5))) (q (q (w 0x2b2614082891461 0x2b2e35282d10cd5 0x2aea0ccc199001d 0x572566c6870b02) (w 0x157c31d4acf810a 0x2b4e15182ee95a3 0x188256ac2a30681 0x12943544ad784c2)) (q (w 0x23cc2a588e095b3 0x23a4082882c95b7 0x1fac133887895bb 0x15aa56fca950c0a) (w 0x151446f456b8af6 0x2b8e2a2887895c3 0x14f24eec9dd0aad 0x12fa29dc53b072a))))))) (q (q (q (q (q (q (w 0xfe4286453d88fa 0x253c2604ae58a5a 0x2ba6253863895cf 0x2bae34381f10d15) (w 0x2232554caa90985 0x1afc0cb4aed8d5a 0x108c21580ac8d7f 0x2aae555850e95df)) (q (w 0xba2578c2a30c81 0x19144b342998532 0x2bd64ae855695e7 0x13e457bc76f0fa9) (w 0x150428b8af98d6a 0xfa41f7873c95f7 0x141c02e840495fb 0xd6c1bf405d8a16))) (q (q (w 0xb1c31a866695ff 0x17fe21485fe9603 0x18c2581c1290675 0xd02582c5cd064a) (w 0x27142ad45df8bbe 0x117c39e49c5896e 0xb4419c4b0788d2 0x7c01f4b09858e)) (q (w 0x13f201fc0b1015e 0x1f5435a4b0b8a2e 0x13ec4d285568fab 0x25564aa8770961b) (w 0x244587c17b02bd 0x2c4e151863a9623 0x5e458ac11502b9 0x2c664ba82dc962f)))) (q (q (q (w 0x21458dc17b02ad 0x1f663ec86b4963b 0x2b5258fc16d1045 0x11342ad4b218426) (w 0x2c9626c85569647 0x1f6e35a87db0ecd 0x208a593c52515e9 0x145c28c888d06ce)) (q (w 0x2bb628b8aed1653 0x1f52595c0fd1005 0x1f363e687cf8f9e 0xc2c1764b2d8d36) (w 0x145c57a4b2f8386 0x2bb62888aec9663 0x5823a3c7470719 0x187c3434b33812a))) (q (q (w 0x2cd60b1815a8c3f 0x25f23b3c77f0ecd 0x1b343ee4b378426 0x26ca59cc6b5065a) (w 0x1ce457f49b39086 0x1cec38e4b3b8f02 0x1cee0b1815e8e3b 0x1a2a59ec17315e9)) (q (w 0xd441944b3f861e 0x2d0e0818b349683 0x208a5a2c601110d 0x1f6c2594b47822a) (w 0x2d2e0f482ec9693 0x2d3632d829b0c75 0x1c823a0c7410719 0x1f3e19587218f9e))))) (q (q (q (q (w 0x1a1a5a7c2d10675 0x195c3544b518b56 0x2d5634182e896a7 0x1a7a5abc1e70b71) (w 0x1d141c64b598c86 0x2d6e1fc85068e8b 0x19aa5aec55f0c71 0x2d7e31c8641058e)) (q (w 0x200a5b0c39d0985 0x16a25b1c4e5167a 0x7662c4858f03b2 0x3a5b2c4c5097d) (w 0x4440af810f0112 0x5d40ad88230fca 0x210e421816302da 0x12fa547ca8f0719))) (q (q (w 0x139c3454b6789ba 0x1dc63bf877096d3 0x12b25b5c12d0a1d 0x1c8419444ad81a2) (w 0x2cee59d85568e43 0x145c5b6c6a91119 0x25742ac4b6f8a22 0x2dc613f832692bb)) (q (w 0x2bde35a8af709f5 0x1a7a5b9c3a50871 0x40c0ad4b7594ba 0x2de602a815e96ef) (w 0x2740b04b7b82b6 0x2dfe1ce843c96fb 0x261a5c0c32b10e9 0x304505498783ca)))) (q (q (q (w 0x15ae0c8856a9417 0x199a156c18f0559 0x160433446678b02 0x15be0c8856e8cd3) (w 0x852155c18f0555 0x63410c4215831a 0x85e0c682168433 0xaa2332c5810cc9)) (q (w 0x16044c242a9831e 0x19ae2c0866a930b 0x17f210dc18d0435 0x15f42db45fd8afe) (w 0x16e62be85b88b6f 0x16ea2dec57d0b79 0x63c4c445bb8afa 0x26e04a809a9313))) (q (q (w 0x29aa0e6c18b0399 0x6445174a6b8b02 0x2c062c08b00945f 0x81a565c4a71595) (w 0x15d42d34207830a 0x194e2bc86528b4f 0xfca1d7c385075d 0x15d42d443f3870e)) (q (w 0x19562bc86548b53 0xa52328c5790ca1 0x61c1494295830e 0xa460c382908527) (w 0x17aa0ddc1830375 0x15dc2f445eb8aee 0x11ce1c484728bd3 0x11c2237c38908dd)))))) (q (q (q (q (q (w 0x60c0de44718712 0xeb61c283ac837b 0x158a2b2c1890ac9 0x6242b345638312) (w 0x283e0378a0e8acf 0x25fa585c5411615 0x614519497f830e 0x27162a189c49467)) (q (w 0x2cc257ec38715f9 0xe245834b318a82 0x2c362a08b0c960f 0x2360c6c10001) (w 0x1aec00046c38d86 0x635e80008d77 0x65a35ec6e9032d 0x1bb40cb46e98dd6))) (q (q (w 0x1bb637781968dd7 0xe320cbc6f1032d 0x1d0c1c646ef8e7e 0xf4e3a683d2871b) (w 0xf4a35ac7dd0d69 0x1dfc37343d38f8a 0x1bc63e387828dcf 0x1b4a39fc7c70e91)) (q (w 0x1f1c36d46d38f8e 0x1b7e3e386de8db7 0x1aea37ac7c70de9 0x1f2437446bb8f92) (w 0x1bbe3e486ee8dd3 0x1baa000c7bf0001 0x1efc3a046eb8f7e 0x1be63d586f88e83)))) (q (q (q (w 0xe32376c7ab0dd9 0x1ddc368438d8f56 0x1b8e3bb86e28da3 0x1b023a1c7770ebd) (w 0x1ddc3a246c18eee 0x1bee39686fa8e8b 0x1b0a389c72d0e25 0x62c00746c38e5a)) (q (w 0x6760ce800e8317 0x3a0c8c191001d 0x63400741818302 0x63e0c7800e831b) (w 0x3a0cdc19b001d 0x21a4007472d90ba 0x1d36432800e8e93 0x3a3afc821001d))) (q (q (w 0x2184007477790da 0x3e3f1800e8eff 0x6aa003c0070355 0x340d5400b8016) (w 0x6ae1c58564801b 0x159a2b1c38b0ac5 0x15cc0d545658716 0x158e2b985628357)) (q (w 0x15ba2b2c5730ac9 0x15ec51745678af6 0x1e0e24f8b008adf 0x29223d5c5811595) (w 0xfb45b947bf9286 0x1f1e0828b408f8b 0xbba3e4c56b0c71 0x1c0c747dd804a))))) (q (q (q (q (w 0xd241bf47e38016 0x121c064863a9043 0x21861e5896490bb 0x21962d185a512c9) (w 0xbba434c05b042d 0x14561486d9582 0x28be11883729287 0xcec560c231042d)) (q (w 0x240638acb8682 0x2dce4ab872e9603 0x2ba25c1c1ad05d9 0x127c3204ae9893a) (w 0x8fc2fe4b858c76 0x44c19d4b878d5a 0x2e2e1ac86c49713 0x2e361d3839f0e79))) (q (q (w 0xe0a5c7c55f0b8d 0x157c3204b9196e6 0x27664ec82169727 0x1b125cac057042d) (w 0x1c5044b9783ba 0x18f25ccc00b001a 0x2e7613f8b9b88ba 0xcec19c85fb10d1)) (q (w 0x2e7e002812e90d3 0x2e4e13f845d1725 0xcaa568c27f15a1 0xba252ec6a114ba) (w 0x9fc4b64ba1854a 0x2e9622e850a9747 0x130a5d3c4810985 0xea421e4ba9877e)))) (q (q (q (w 0x11b457e407b80f6 0x2eb639c837e9757 0x1a7a5d7c6011109 0x2dcc1bf4bb18f9a) (w 0xbc41828b2a9767 0x2ed606f84b49657 0x1e525dbc6430c55 0x1d143d34bb98e8a)) (q (w 0x1e4c2d34bbb8bd2 0x180c4414bbd8dd2 0x2f06044815e977f 0xf9c5e1c1290a19) (w 0x2e1e5c386a8978b 0x12fa5e3c6610d51 0x190c3454bc988ba 0x2bfc5e5c69f05e2))) (q (q (w 0x2f3e1a587d0979b 0x2db6321864516d9 0x199a4a1c0c91285 0x9fc19d4bd185a2) (w 0x9c2614bd38206 0x2be61f68af897ab 0x2f463548bd10d5d 0x2c05781eb0155)) (q (w 0x197c1b5840900b2 0x1ac35486af085e 0x102622e84ba8157 0x112422780ab0fc9) (w 0x208c30188830f8a 0x21e444085110a32 0x2ae2fa888510fa 0x5745ebc075087d)))))))) (q (q (q (q (q (q (q (w 0x40c3018883074a 0x21f41f680ab09fa 0x254c3ab87d50ede 0x12ca055c879110a) (w 0x11743a281ab0746 0x1af431c81970de2 0x171c0fe855f05fe 0x2bb42f188750b96)) (q (w 0x21dc43f851516de 0x169a5ecc8891082 0x18e43c9856b0b06 0xf34225845d0dde) (w 0x19745ec855509f2 0x77c055839b091a 0x1dbc3cd877d0cee 0x254c4b387650f86))) (q (q (w 0x22141f687d70faa 0x21e443b887f1102 0x222c300888910fa 0x41c5c640ab90f6) (w 0x9fc22e83290966 0x8142af8b850c72 0xd0c2e585c70736 0x1ab42f185f510ea)) (q (w 0x145424c8b6f15da 0x21dc43f88810a22 0x2bb61f686431082 0x17342e382250bd5) (w 0x1d042af87a5171b 0x117c226844b0c72 0x2bb427c855508ba 0x1d943b7879b0efa)))) (q (q (q (w 0x1f5c3ea89530d9a 0x21dc43f83ed0d6a 0x2ac5d78643111a 0x223443e887910f6) (w 0x1efc5b740ab9112 0x2e3a3dfc2f10bea 0x11dc5b786390bc6 0x22043df839b0cba)) (q (w 0x2bb45e484f895db 0x1f544b3876f0f36 0x22045cc4aed87da 0x2e660b689dc971f) (w 0x2222238ca8f08e1 0x2bb64458baf15da 0xe6c23b86030f91 0x14445b78a690bea))) (q (q (w 0xfb427c47c99102 0x1dbc25f888508ba 0x1f245ecc7d50c02 0x180c2b547c990f2) (w 0x2bb432187c897b7 0x21f443c88870156 0x1aba3e4c889111a 0x259a576c5111652)) (q (w 0x2f445b684ab1656 0x10cc2aa4b2996de 0x1dbc3be84b309f2 0x1f5c3ea89530eca) (w 0xebe00d83ae96db 0x178c2e38561177d 0x188c5944bdd87da 0x2212594c5111116))))) (q (q (q (q (w 0x2ca45efc5ed17ba 0x21e444387d50f36 0x169e0ef85a69653 0x158431289670cee) (w 0x1e945c687d70f86 0x118c37787410f26 0x1f543cd83ed15f2 0x11342258baf0c4b)) (q (w 0x21fc4a9877d0aaa 0x222c4438b8d90ee 0x2ca644688791652 0x22141f685610b8d) (w 0x2db25d7c5e30bda 0x2ca43e44be188ce 0x2cac1bf47c990fa 0x2f4435784ab0686))) (q (q (w 0x2ca6288888b16de 0x10ec21c8561075d 0x17b444283ed0b8e 0x1d5c59485e3110e) (w 0x1f544a987390f36 0x1bbc3a586230d6a 0x21fc28a854f0a9a 0x134426584d510ee)) (q (w 0x14d41cd4b2b9116 0x1d40ac4be38a66 0x2f665ec888697cb 0x21e45958be790f2) (w 0x21f2595ca1510fa 0x13025f3ca1517ce 0x11dc2564be9873a 0x1efc1bf44ad8cba)))) (q (q (q (w 0x14442fa86af0686 0x221c256839b16e6 0x14442a785191046 0x200c595888917ce) (w 0x22043e48a1509b2 0x12b6446887d1116 0x2f723dfc6c50f51 0x17b444287d50f36)) (q (w 0x2b662518ad88f93 0x2cae2628b8d1115 0x1f543cd8b5d0b8d 0xe6c32e849b07da) (w 0x178c5a285f5110a 0xe745eb4b5d9102 0x117408184c302b2 0x22141f68af909fa))) (q (q (w 0x254c3b787570c02 0x9cc5c74b8d8faa 0x2b645c684ea97af 0x21e4595888916ba) (w 0x21f42568887111a 0x1f2456c8bd09657 0x1e642e347c98c46 0x200c2af8173060a)) (q (w 0x2ac440894f0c72 0x197424d86ad0686 0x17d4442839b07da 0x222c44085e3168a) (w 0x2224262887d10f2 0x7f45b840ab911a 0x168c3a2819705d2 0xbc452482ff0cee)))))) (q (q (q (q (q (w 0x1f5c4b386cd0f86 0x74444188850d6a 0xdac5c786030c02 0x21d4321865f0686) (w 0x2ac5768b6f0d5e 0x146441187c91112 0x2cac28885150a26 0x21fc25684c5110e)) (q (w 0x21e4445884110ee 0x13fa055c88d10fa 0x1d2c1d744ad960a 0x1534377843b0872) (w 0x112c31243af89aa 0xdfa312c555089a 0x1e942f4474b82e6 0x13145ec8a148bd3))) (q (q (w 0x77c2f381968f33 0x19dc34d869f056e 0x118c3228af30e8a 0x18044428af90c4a) (w 0x1e642aa844d0896 0x1f543be87c3138e 0x21dc43f89530fae 0x1896443888b1082)) (q (w 0xeba3e4c1771409 0x17b45d7888507da 0x144c28a887710fe 0x29262658517111a) (w 0x145c44681771651 0x153c26285191046 0x292444584d91006 0x1f543ab87390f36)))) (q (q (q (w 0x222c31189530d6a 0x2232524c8870c4a 0x127c25f4b0597be 0x29cc3548ad91653) (w 0x22343118881160a 0x2cae1d28bbe960b 0x2c1443d84670966 0x254c3ea87670f36)) (q (w 0x221c31285170a22 0xd640cb46259492 0x2c1613083829493 0x2bd25aec3bf0981) (w 0x1e663cc88439086 0xe9c25b8017087d 0x17341d281aa96e3 0x5dc0ac4b8d887e))) (q (q (w 0x2f2427f8103175f 0x1dbc3ab843b00ea 0x22141f687d512a6 0x145c44688870bda) (w 0x153426285191046 0xa4a5eec4d91006 0x87c1958327020e 0xe0417f82f9032e)) (q (w 0x1ad439c86cd06fe 0xda443a8b8f03a2 0x1abc576834306d6 0x208c288884117ba) (w 0x153c28b888d0a32 0x1c3c3a28625142a 0x21fc44584d5071a 0x1e64289851510ee))))) (q (q (q (q (w 0x19f415d865283a3 0x1c3e23b86388527 0x1c3a5eec603110d 0xa4c33b470f8cba) (w 0x194c15f837e8527 0x2f7e35a873912ce 0x138c0be80390201 0x2f9e17883051006)) (q (w 0x113c2a887e517be 0x1ee414985850872 0x1c3c1cd83c3071a 0x22142b583ed0b8e) (w 0x22042f185ed0bea 0x1454444887710fe 0x223428c88230a26 0x1e6c3eb87c30a2e))) (q (q (w 0x220c4a987570faa 0x2ac5f387e497bf 0x2ae445816302ea 0xe045f3c44915ad) (w 0x19dc2d080ab0ab6 0x2dbc1a1864312ce 0x1f0c3be8bdf0d5e 0x1ad43eb89530e72)) (q (w 0x222c218888717ba 0x1464411851109e2 0x18943cc8517111a 0x2efc44340ab83a2) (w 0x17b42e588848c4b 0xd0c5c04bdf8bc6 0x11c5ef86af15da 0x10e421f844d160e)))) (q (q (q (w 0x12cc27984f516e2 0x1b343b2879b0eae 0x1ad43eb87d512a6 0x21ec4438625074a) (w 0x1444420887f0156 0x1e6428b888d0a2a 0x197c31d40ab83a2 0x17b42fa805c83a3)) (q (w 0x6ea3ccc43109eb 0x19f40eb801305b2 0x168c1e9843d0b1a 0x21fc37c838d089a) (w 0x4e3e1878d10ee 0x168c15b87451491 0x2bcc33b869d03be 0x4c3ae84730c8a))) (q (q (w 0x178c3cc888d0a42 0x21f4420887710fe 0x1f544e387c30a22 0x124422e89530eae) (w 0x1d9425984b70172 0x10e20ebc3a50fae 0x17216cc413081e 0x2f441ca83d38c02)) (q (w 0x2dc40dd858e8df3 0x22141f3856105f2 0x117444586010a0e 0x21ec1d28a150966) (w 0x12400b86c28377 0x6ea3ccc43d0872 0x77c2d186ef0dee 0x22343228af30cee))))))) (q (q (q (q (q (q (w 0x1d7423986230df2 0x2e40eb82d90026 0x12cc25b845d0922 0x1d943c687c30eae) (w 0x21fc1d287d712a6 0x21f4445843110ee 0x285443d85110156 0xd5c18181968027)) (q (w 0x2e3c1c08383055e 0x210443f826104ea 0x12dc05c84728377 0x1e643b041d78966) (w 0x12cc25b80b908e6 0x1bde20f840488e7 0x142a3b0c44d0e89 0x2e0622e8a49822a))) (q (q (w 0x1be4354849f17a1 0x4e0098bbe8df3 0x6ea547ca8f03ad 0x169c33d41bb84e6) (w 0x1dd429345a78cee 0x117431c45278e82 0x4e00988868eeb 0x18b431580bf08dd)) (q (w 0x11be4a784be817f 0x143423f811d1411 0x8ac1c04a098a0e 0xbfc0cb83590d3a) (w 0x2f7e420887f0aa2 0x10f421c804907e5 0x2fc2c2856107e7 0x27343a8875b17be)))) (q (q (q (w 0x16942d187410e8a 0x21fc57986450cee 0x1ecc35a873910ee 0x1f544e387d70f86) (w 0x147429089530eae 0x144423e8a488b0b 0x220a524c5251046 0x12bc44586030b0a)) (q (w 0x21f40098a491112 0xaa2c2c8870156 0x26cc04483b70066 0x10cc3f2858f035a) (w 0x149c0b6855b089e 0x191c1f383eb0a1a 0x220c2b0862b0b8e 0x11d41cd83c30c06))) (q (q (w 0x17d4442805d08ba 0x220437c85e30bda 0x222c218887710fe 0x1ecc3c680130a22) (w 0x1df43ea879b0fae 0x21f42c2888d12a6 0xce44386230156 0x1742fa81bb0c41)) (q (w 0x1eec14985a10c02 0x21dc43f85270e8a 0x6ee446887d0a22 0x1f940dd851f168d) (w 0x112c2278551110e 0x222c2188449089a 0x222423e85110a16 0x2d8421c41bb90fa))))) (q (q (q (q (w 0x11f428383e70376 0x1d5c2c280331112 0x1f5c4a987390f86 0x21f400985110d6a) (w 0x2d7450440338156 0x21fc44183af07ce 0x131426884af10ee 0x2fa41f941bb8a22)) (q (w 0x1d442a681bb0ac2 0x134443b887f0e82 0x148443e84c509aa 0x1d5c05f85251046) (w 0x1d6c3eb89530f66 0x21fc2908645139a 0x134426a84af10ee 0x1ab41a1837e8377))) (q (q (w 0x1d6c05f86430ce6 0x158443b887f139a 0x106420785c6875f 0x12bc1d7888a8b0b) (w 0x1f5c3d986b50e72 0x22142b08585110a 0x1f543cd8625168a 0x4c28881bb111a)) (q (w 0x153c26884d50156 0x14f4444888b0066 0x21f40098033098a 0x1b143cb40138156) (w 0x4e00988428067 0x1a7c0ddc9930aad 0xdfc4ce8556875f 0x19bc5f485888c4b)))) (q (q (q (w 0x13145b2845d0c56 0x1ecc30188830ac2 0x180444287d70f1a 0x222c0098a151112) (w 0x21f450a84c50a7a 0x4e44380130156 0x3fa055c3ff0a19 0x190c31d46f99416)) (q (w 0x210e04481588ea3 0x264e1a08365042d 0x282635686350675 0xcea50ac98505d1) (w 0xd245cc4b61823e 0xcf416182aa9733 0xcf25f4c34117bf 0x31c2444beb8236))) (q (q (w 0x3141744bed8a1a 0x2fc61d284b297df 0x1a7a5f9c45d0965 0x3245804bf58ce6) (w 0x2fde22e862e9603 0x10142864bf984fe 0x122400480c717f7 0xa8c1734bfd80ba)) (q (w 0x1d462af875097ff 0x30064b38a6706fd 0x562601c6c50f79 0x156403a8525168e) (w 0x254c3aa877d087a 0x208a5a3c3a50fb2 0x1d9429284b31702 0x30161d287d715ea)))))) (q (q (q (q (q (w 0xe6a603c2f106fd 0x56a295c52f0a56 0x58c0b68823022a 0x1bac37e82069813) (w 0x1bf61db84c0840f 0xfce1f9874f1399 0xf9c34ac6950b8d 0x4543ad850d017e)) (q (w 0x153441189cd180a 0x21dc43f85250a3a 0x1f5c3d9856110fa 0x112c22687d50f36) (w 0x30160bc815a8e9f 0x28145e64c0b822a 0x1ce43ea89c7111a 0x302c5e6c8230d6a))) (q (q (w 0x1f943a78af5098a 0x4c446887d089e 0xf9c34a862a8e9f 0x454285850d08ba) (w 0x1562606c5251046 0x1e6c3be8c0d0e9e 0x1f5c3ea89530f66 0x21f45ee88830ac2)) (q (w 0x208a3a7c88d110a 0x113c3f28525180a 0x303e2668802981b 0x13140ad81791799) (w 0x22340098c0d15ea 0x22225e6c44f0fca 0x21f46048b450e9e 0x30362fa86a88e9f)))) (q (q (q (w 0x18b422e864300ba 0xf9c13e4c118c62 0x9f6285850d08ba 0x21cc17482f11041) (w 0x9f409488750516 0x304413f8c0b1046 0x1ad43d9879b0e72 0x220c2b087d70faa)) (q (w 0x113c44387e50c06 0x582608c8850862 0xb041564c1380ea 0x72c60ac2ef05da) (w 0x13041d2887a982f 0xbbc0d680290b1e 0x306613f828b10e6 0x30641948a670c59))) (q (q (w 0x4a44d984c510ea 0x1df413e855b0206 0x1e343d989a70f36 0x15843eb87d512a6) (w 0x22246088bdd1106 0x2c7a608c87d110a 0x1ecc3cd827d022a 0x220c2b087d70faa)) (q (w 0x22243a78c1117ba 0x1d3e5a2888510fa 0x21d44118c191681 0x40c09489b3022a) (w 0x156457a8bcd098a 0x269c3eb878d111a 0x2c7e4a9877d0faa 0x2c7a5a0c1151669))))) (q (q (q (q (w 0x2f7444185611812 0x130258fc511110a 0x1a2a5e6c3b509c2 0x30661788c11898a) (w 0x188260dc37f15ea 0x1a3c35182f1160a 0x131444385b10d0e 0x14442ac8af50892)) (q (w 0x1ce44a9877d0026 0x14c4411816d0d6a 0x2d143a78b1f0a52 0x1a8e43e88891102) (w 0x584260807516fd 0x138426e839a8e9f 0x85602d82149047 0x2c1628e84c70aa9))) (q (q (w 0x2c7e27484e70735 0x251625184231289 0x2aee1c885b11575 0x2e3a5bfcbed0a0d) (w 0xd2c1bf4bed8592 0x46608c850a983b 0x2fa60fc34b0701 0x7641d284330d2a)) (q (w 0x198c18486888d2b 0x17cc1b286ae9843 0x198c1b086ac9847 0x1abc19985e0984b) (w 0x309e1fc8ae50be2 0xce419e80c50555 0x15b62b68c269853 0x30ae3eb87b30c55)))) (q (q (q (w 0xa841774c2d8ac2 0x30c61688668985f 0x17cc619c36b0d5d 0x30de186868e986b) (w 0x117423384bf10f5 0x145c442888915f2 0x30e65a2888d0d46 0x30ee00985ab110d)) (q (w 0x12b4102846d0d85 0x144c576874710ea 0x210443b887f0a2a 0x12b62e385e30b9a) (w 0x21ec256840915f1 0xe741d283a90742 0x30ec44185610b12 0x1dc43c687b30f36))) (q (q (w 0x22244a987d70faa 0x1a8c5a2888507da 0x200a61ec5a11872 0xa2c439830f0e96) (w 0x190c178862d0642 0x2bb443a86870d1e 0x15842e385cd0bc6 0x1ecc3cd8bdd1106)) (q (w 0x255c3eb87d50e5e 0x2d1444283ed1112 0x30f40098c390d46 0xc941a0887495db) (w 0x1a1c321862d04fe 0x13f42e6810303ee 0x1f543b887b30f36 0x220c2b089530fae))))))))) (q (q (q (q (q (q (q (q (w 0x4c61e8aed17ba 0x2d1444283ed1112 0x118c5d54aed8d46 0x200c0b98b309757) (w 0x2f8443d8c3989ca 0x2bb426288890026 0x27725f0c6a30a2e 0x5cc2ad4c3d8696)) (q (w 0x2fc62338bf0987f 0x1d9c5f88b6310f5 0x13145ee888312a6 0x4c57688890d46) (w 0xea41d084ac95db 0x12b21d0c56107da 0x10fc2c7844d0032 0x223457683a10872))) (q (q (w 0x22141f6856117c2 0x1e343d9879b168a 0x1f5c3ea87570ee2 0x1a8c5ee888312a6) (w 0x1f6c5f843a19112 0x1a8e5aa863a895b 0x1f6e151820d0671 0x1882576c52916a5)) (q (w 0x17e62fc8b5584e6 0x252a5b1c23f0d59 0x1db443a84fd0546 0x26bc3bc83430696) (w 0x200c26681730aae 0x1a3c32182f1061e 0x145c00983a10d0e 0x10a420f85069297)))) (q (q (q (w 0x31062968b5297c3 0x2f8623e8be11045 0x30fa621c4230735 0x30fe1878803099a) (w 0x4a622c2a30675 0x2e3261cc4c51872 0x1d1402580450f0a 0x2c2c226844b160e)) (q (w 0x1dc43cd855516e2 0x1f543bc87570ece 0x22141f6895712a6 0x21ec5b6845f168a) (w 0x21dc43f85171872 0x13141d086231082 0x200c5248b3c96db 0x21f4262801309ca))) (q (q (w 0x18e2524c3a116da 0x220c2b583a517e6 0x196c14f863c971b 0x2c16582847297e7) (w 0x2a3a604cc0915e9 0x11342258c090a3a 0x221c5df83a5160a 0x254c3bc87570ece)) (q (w 0x21f4524887b12ae 0x21dc43f888d16da 0x13141d086231082 0x2dbc2fa86149493) (w 0x15ac31c845d15f2 0x10c4440882317ba 0xe8452480130cae 0x2e325b6cb45110a))))) (q (q (q (q (w 0x1d9c5b6887b17ba 0x4c32b84c512a6 0x2db65a283a11492 0x2dbe4118be11881) (w 0xe9431c845d1691 0x21ec5ee88830ad6 0x2d145b6887d16de 0x22042628a490cae)) (q (w 0x2be2524c0130742 0x2d26442856b0eea 0x21ec28b8a4917b1 0x7a45eb4b6d911a) (w 0x112422786210fca 0x11400c873c971b 0x117c234844d0896 0x2be43e28b0b087e))) (q (q (w 0x1dc43ab851707da 0x2212234c3a512a6 0xe942c68469168a 0x30ec3eb88830f1a) (w 0x210443b887f0b42 0x190413f82da8f8b 0x180c441856b08d2 0x1a3c4a582f110e6)) (q (w 0xfb457c845d110e 0x1f5c3638b45110a 0xe84420887710fe 0x1f1428b8a490026) (w 0x14f2234c88d16da 0xe84234887d1492 0xd542a9837e8f8b 0x6cc07086c50f32)))) (q (q (q (w 0x1d1c401830f10e6 0x131c266840b043a 0x12e41cd8b8f0992 0x117423d82c10966) (w 0x1a2c31c863b05e2 0x210443b887f1102 0x21f44468a490026 0x1e661d283a108d2)) (q (w 0x28142ab817d181d 0x187403680af02c6 0x112422780750fca 0x2e3c2e08439087e) (w 0x196c34d869f0736 0x16343cc86430cb2 0x220c2b583a50b12 0x221c2d585b30b62))) (q (q (w 0x22042d08b45110a 0x1cbc44683a10026 0x1d5c4ab87cb0ef2 0x1f5c3c689530ece) (w 0x56a30ec7c510f6 0xd2c5028875023e 0x2e34446855902c6 0x196c34d869f0bc6)) (q (w 0x221c343868f0c86 0x255c3bc87cb0c3a 0x223452480130742 0x2d1a30ec46910fa) (w 0x1704401869d0f92 0x11cc21c84cd0a9e 0x1f2c311884110ee 0x190c2c488850a3a)))))) (q (q (q (q (q (w 0xe942c68799111a 0x1e34300856b0b42 0x16cc2d588830fae 0x1d9c30e853d10f6) (w 0x255c39789530eae 0xe84524846910fa 0x11ce00988870b62 0x11cc226854d151d)) (q (w 0x221c2d58883074a 0x1d9c311887710fe 0x2234290851d12a6 0x4c30e853d10f6) (w 0x29241d0846910fa 0x21dc5958b0488e7 0xa523ccc6231082 0x74c16d82df01c2))) (q (q (w 0xdfc1a583550d8a 0xc4c5c7821d0706 0x153c3a388030e26 0x21cc3cc84c9099a) (w 0x210443b887f187e 0x255c3bc872f0c46 0x1a1c32d87d70d8e 0x11cc443868f05e2)) (q (w 0x1474290853d10f6 0x254c3ab8767111a 0x4c524887d0c3a 0x75a239c3a108d2) (w 0x15341c6875d1656 0x21ec4438473089a 0x1d9c28e85210a7a 0x21dc43f89530c3a)))) (q (q (q (w 0x11a443e888d0c46 0x14e2234c3a11492 0x195c5a986ab06ce 0x18762fb86aa88e7) (w 0x1a1c44385ab1691 0x11a41d08a490cae 0x17d45a947998026 0x11ee23d85290736)) (q (w 0x18e423d879910f9 0x16ac2d886010ad6 0x195c3438881110e 0x4c1d08a4908d2) (w 0x1ab411f8bec8f33 0x1a2c3cc851116a6 0x2924234865715d6 0x18e2009c0130742))) (q (q (w 0xa8c17443a190ba 0x2440bc815c88d3 0x7b60f685b88f33 0x4c43c8605110d) (w 0x9b4374870a8027 0xe443308abc84db 0x1f1624f839a8e17 0x1f262d985ab039d)) (q (w 0x18ac31882b50ca9 0x200e2f986aa8fcb 0xe6a420c4cd1769 0x143242ec529178e) (w 0x741d648758a56 0x1ac21d6c4b50966 0xe4429c48798f06 0x16940d9858a90ff))))) (q (q (q (q (w 0x2206158897e8367 0x220e3a287bb0ca1 0x2bea442c0910e75 0x300c328488d88ba) (w 0xafc24a88828ca3 0x281624084be9297 0x1a6e350894b0d35 0x5824a5c3b90981)) (q (w 0xe542754a498206 0x131457a44eb871e 0x2c161538340951f 0x19f255cc41d1571) (w 0x16b4343495992b2 0x1eee3a287ba9657 0x156a5a2c27f0c75 0x8142e64b478996))) (q (q (w 0x4662418118840b 0x18ba5a4c49b0915 0x17d45e84b6d8c86 0xc4c3474b8d872a) (w 0x1eec3f24b8f8b5e 0x1f961ca85fc8f77 0x5625dac4670969 0x119c2594bbf821e)) (q (w 0x2f5e4be833a978f 0x1d1a5ecc6cb0655 0x1c4e15a82910e26 0x1a1a5eec6630d15) (w 0x19a25f0c6a9128a 0x57a5f6c689094a 0x41427d4c038122 0x2b6c54d89029813)))) (q (q (q (w 0xeec2604adb8a92 0x229c1b38824981f 0x30f261cc5170a32 0x83c19e4c3b8a2e) (w 0x105c24b86f2987b 0x4d409981db0452 0x22451288468453 0x1f9c412815f010a)) (q (w 0x105e0b1817502da 0x1f4224bc10f108d 0x149459d46f38692 0x130c221850e9677) (w 0xc14452444388fe 0x31061088340987f 0x267e28b899f183d 0x1a825b9cb731305))) (q (q (w 0x44424b4c4786a2 0x31261098340892f 0x25fa625c4d915e9 0xc143124c4d8176) (w 0xd541bf462589b2 0xaec34f4c4f85fe 0x1af215dc35506fe 0x17aa628c26304ca)) (q (w 0x14645cc4c53882a 0xd1417e837e9733 0x98c132819698ab 0xcf4161834098af) (w 0x34005884698b3 0x113c3f34c5b9136 0x317e08f833c98bb 0x316a630c5191619))))))) (q (q (q (q (q (q (w 0x126c31c4c5b800e 0xd9c19e4c63894a 0x5d4133899e98cb 0x31a624d848698cf) (w 0x13e2635c2c30d59 0x316a4d2c557134a 0xa9c19d4c5b9136 0x7cc1f2803e98db)) (q (w 0x196c31d403f8162 0x9c2604c6f853e 0x3172639c15f18e3 0x26664398999011e) (w 0x10262ec1051435 0x2eda020c0f703de 0x111a5dbc6ad0f66 0x142a63ac3bb011a))) (q (q (w 0x128c2854c778a52 0x9f263dc39b18f3 0x1a3213ec79b0f62 0xb1c155468d8c86) (w 0x31463c84be98fb 0x31fe384824e98f3 0xe0a4c6c98d0701 0x2d2426049b7936e)) (q (w 0x143424e8c429903 0xb1c1544c438a1e 0x1a72641c6410c72 0x11fc54c4c858bce) (w 0x18e41638640990f 0x8845184c8988fa 0x322415486409917 0xbc45164c8988fa)))) (q (q (q (w 0x28b617782ed04fe 0x32362a2860711c1 0x31ea647c20f17d1 0x130c25f8aab07ae) (w 0x49c0918a7a9923 0x2aac63d4c9394aa 0x26de17b89b698f7 0x2952646c6131919)) (q (w 0x31c4d84c958c1e 0x56c272815f097e 0xbdc17c880d120e 0x1cd40af497992f2) (w 0x5d460187ee8e6b 0x5cc40647358e6a 0x29544bc8734992f 0x2b1239acc95150e))) (q (q (w 0x57c0ad89b10132 0x25e664a8a55191a 0x225a4d8c2010499 0x1cd62a089790e6a) (w 0xeec558849b0981 0xa2c1778a4c92f3 0x1c7c1948a8784fe 0xc9a562ca4b0e5e)) (q (w 0xd2437f478b8f16 0x454425875f0402 0x1dfc0ba815b0252 0x1d439a809b001e) (w 0x27c404c8091012a 0x3234048860b15be 0x2b1264ac5450e6a 0x2b7c261838108fa))))) (q (q (q (q (w 0x94013816d0692 0x324c455882b0112 0x56c0818129022a 0x1cd46468c9511aa) (w 0x1cd60af85450a86 0x1ae2562c12702b9 0x182c3bf82010ac2 0x117431846b9836e)) (q (w 0xe7439184c30f66 0x8042b086b914ae 0x182c307877f0e5a 0x1d244f188470516) (w 0x64442589e31912 0x4a409381231366 0xab417446b98206 0x30540e781a103c6))) (q (q (w 0x150430289029367 0x1ae664686b9192b 0x28c2516c1631459 0x14e264cc1b90362) (w 0x326e35686ab0852 0x18aa64ec63b0662 0x18ba50fc32b143e 0x190c50f4c9f8516)) (q (w 0x287e35786a90686 0x24e429289611435 0x8042b08425143e 0x20e449a88b90736) (w 0x24544968925110e 0x183c223844907aa 0x1414281860b0c0a 0x3254094811508fa)))) (q (q (q (w 0x25e40818163191a 0x13042628ab108ba 0x1ae639a86b90776 0x18ba4b0ca111239) (w 0x1c241264ca18f62 0x329614582da9947 0x28c61c585731461 0x236a35cc6b902c1)) (q (w 0xf546214ca78a8a 0xf841ec84c09887 0x32ae6448a4a9953 0x2382516ca2d0e69) (w 0xd4452e4cad8a8a 0xd0c5db4a5d8a4a 0x17243d688e70f3a 0x1faa3cec54514ba))) (q (q (w 0x27c0318449015a 0x94c09a855d04c2 0x1b24373877d049a 0xd4450d87250e4e) (w 0x178c50f8a510a4a 0x2b8410085610f3a 0x13145258cad0c02 0x2a2c22e850308fa)) (q (w 0x72c0148a9f0982 0x58c51681ad0042 0x40c6468ae30e6a 0x20ac09488ab1926) (w 0x29540b081150a8a 0x180c54540638d72 0x1c8c3d986310ac2 0x3234571820114ae)))))) (q (q (q (q (q (w 0x1804570409f8516 0x117423e8a4b013e 0x29d4655409f94aa 0x2a2c3008ae10ad6) (w 0x27c261839d077e 0x22ac6468ae314aa 0x18c4708a4d0a8a 0x40c6498a550252)) (q (w 0x2ab435c854502c2 0x30c2031c6b914aa 0x2a8c310409f8d4a 0x32b425f8a4f0d0a) (w 0x117432282ed0a12 0x9840d683e70bc6 0x17342e486310c5a 0x1e7c3d9824f04a6))) (q (q (w 0xc9c39287230d92 0x1cd4031815500ea 0x2b8c1008ca714aa 0x2b0a284c34b191a) (w 0x142413f8a87004a 0x2a2c2b08063191a 0x2964145878a8a13 0x8041a58509149a)) (q (w 0x3234571806300ea 0x287431845099516 0x1c043cd87b10b9a 0x28fa2aec56114b2) (w 0x11fc5388c791556 0xd0419e82c30556 0x1d4526855d03ee 0x2b8c39a806302aa)))) (q (q (q (w 0x1ae652a8a4b191a 0x130c25f8027152d 0x1304272817e8e03 0x1ca41c78a4f0782) (w 0x143428881430a7e 0x55453d808500b2 0x18c39a870108ea 0x1c8e1a18a5514a2)) (q (w 0x1c8c0128c0705d9 0xd0419e82a10686 0x2a0c35c815502c6 0x1edc39c8a510a12) (w 0x117431887af0f96 0x158403187350e02 0xdfa391ca4b1516 0x1c96178873502c6))) (q (q (w 0x19ec52786850c41 0xbc426287250d2e 0xbb46218cad0982 0x8bc0d683e7004e) (w 0x17342e48a7b046a 0x7dc02b821704a6 0x1c243cf87c10e46 0x1edc3da87af0e72)) (q (w 0x55403a86b90c62 0x11746538c8d15c6 0x18c39a870108fe 0x2a0c54585610b7e) (w 0x29545288a4b0a12 0xcec02b8ac08d2f 0x2a0c34b827f0682 0x5546468a4b0a12))))) (q (q (q (q (w 0x16fc528873500c6 0x2b843008cac8a13 0x1c0423e85090d2f 0x1782284ca5500c6) (w 0x1ae61fc850d0852 0x1c8e4d980251829 0x1d454687030d2d 0x1c8c5268ae31516)) (q (w 0x11f45258c8d08fe 0x2a0c52a80630e02 0x18bc6548a648d2f 0x2b943d8839b1046) (w 0x1c0c16d8ae10e2e 0x1174653815500ea 0x2b8c54581b708ea 0x11fc3918a4d0516))) (q (q (w 0x1c0423e8a4b191a 0x2a0c52a80630e6a 0x1a3a381c5090d2e 0x1c5e1cd88231952) (w 0x2b842aec2010ab9 0x1c0c178871715ca 0x1c8c526828b0d2e 0x2b8c0aa80751506)) (q (w 0x11d45458ca7191a 0x1c0423e8a4b08fe 0x295428480630e6a 0xe042a28ade8d2f) (w 0x1cc41a18a7b0112 0x143413e86af00b2 0x5540b1852d0bea 0x9f639a8a55191a)))) (q (q (q (w 0x15c286809f0679 0x1a1c0138a7b00b2 0xe6c4118ca90982 0x11fc23a8ca702aa) (w 0x18c39a870108fa 0x9f204fc69714aa 0x2b9457086150ac2 0x2a2c0aa8c8d013e)) (q (w 0x1c0423e8a4b08fe 0x295428480630e6a 0x14b45c68cac813f 0x1424031870108fa) (w 0x143204fc09f14aa 0x9c2028ae714fe 0x18c0aa80030112 0x29542848ca70e6a))) (q (q (w 0x1e0c355427d813e 0x1c0e19e833b0ba6 0x253c13b81eb01fd 0xd940bf86210016) (w 0x14c438c86a70586 0x15c2868341067a 0x9f453d808500b2 0x1a5c23f8155191a)) (q (w 0x32a41ea8cad0c02 0x11d4653809f0736 0x1cd40318a550e02 0xed463d409f8a12) (w 0x27a0f5c4c3097e 0x16da04fccad0c06 0x325404f42779952 0x1426145855c84fb)))))))) (q (q (q (q (q (q (q (w 0x1cb428483411095 0x63404d88470efe 0x110c3a489e3031e 0x183c222827d1536) (w 0x1cd40aa80750c16 0x18c04f8099012a 0x26e1528ac280c7 0x143204fc267183d)) (q (w 0xcea13ec1150a62 0x183c2b544439326 0x122424e850c888b 0x133c4ad450996d6) (w 0x16de24e84888abb 0x23ca34bc56b0c75 0x298430280630a86 0x6b4126406380c6))) (q (q (w 0x1c6625286888e2f 0xd36140834d064d 0x2402392c1ad1565 0x158431647358ac2) (w 0x1e7632b8b128f17 0xb0c2f0832f0551 0x17c435486ab083a 0x140419785e08f5b)) (q (w 0x29b23d7c6a90d56 0xcc428647b58d4e 0x17442e987b50d5a 0xe8434489890f5e) (w 0x1eb41cd882307c2 0x195c31d86390192 0x1ebc23945d198c6 0x17440d4857f0552)))) (q (q (q (w 0x18e406487ad18c6 0x1aaa239c6570c76 0x15f43f185f306ca 0x2bac34389890582) (w 0x18e406484730d16 0x10f2239c6570c76 0x1c1412945d1874a 0x1c1460982528ba7)) (q (w 0x22844928adb036e 0x18c00947ad91c2 0x177430587ad0f5f 0xaa40fb8211066a) (w 0x3241f085b90342 0x240a2eec63b0c72 0xdca3d6c9391662 0x58c3d647b58296))) (q (q (w 0x10a421687b58f6a 0x107421087b48f6f 0x139406987b70bc2 0x11cc35c833d0742) (w 0x684154819f098a 0xe6c31d80c90b72 0x15f431c8c6307c2 0xaa409483a08d73)) (q (w 0x1ae431d80c90342 0x18e463185b90bba 0x11f43d647b587c2 0x18e426284730f6a) (w 0x1ede0ba87f48f6b 0x57c02a818f0112 0x58c31d86390192 0x17762ee86b90f6a))))) (q (q (q (q (w 0x4a35cc9150735 0x44c0ad47b5950a 0x24944ba87b492b7 0xbc4031860d1142) (w 0x18ec13f85dd0d12 0x25d629285568bbb 0x177630086090bb9 0x18043048ca91579)) (q (w 0x264e2ee86870afa 0x238449283a5087d 0x28765d687589437 0x18c50e8a1b11e5) (w 0xac07d807502c6 0xc541a183631416 0x14141ff833d031e 0x1f8c10682f107ce))) (q (q (w 0x3244c4857d0582 0x4a419e41cd839a 0x7342f0823f1417 0xf641f289930742) (w 0x182c3048abd0722 0x1f8c10686010c1a 0x1a1c4c482c10afa 0x3242ee868b15d6)) (q (w 0x1ad20e6c63b0c72 0x264e1a585dd9502 0x246400580070e91 0x287609483409437) (w 0xcf250fc09702bd 0x12742454a2d824a 0x129c3334a3f8a06 0x1592525c6af0d56)))) (q (q (q (w 0x71c1774a4d8de2 0x18ec5c28984949f 0x29460908160930b 0x57a52ac0c505dd) (w 0x296625f8a5781ea 0x2f0252ec2c90671 0xd946144a6182f6 0x29b624e848694cb)) (q (w 0x17f253aca890ccd 0x1aac10b84290c0e 0x85a53dc98b0d5a 0x1abc11a85fd0c0e) (w 0x29ee53d8395094e 0x1aa253fc09704bd 0x25c0b04a8196c6 0x167c30485669507))) (q (q (w 0x29761608a5c8b3f 0x97a542c6131125 0x1992543c1e903c6 0x113c470466594ea) (w 0x145c28c883e94eb 0x9452b84c09513 0xcd40c682ef0052 0x4ba545c05b0242)) (q (w 0xab40bb8a5908fa 0x145278a1f012e 0x15bc31d4a8d860e 0x241c26c880c952f) (w 0xac27080409547 0x1a0c31c40418982 0x14644134ab3897e 0x1d4e3a9843a9583)))))) (q (q (q (q (q (w 0x10e256dc6111531 0xfb421d443987da 0x2b8e2408a9895c3 0x25c0478093001d) (w 0x2a7c0148c8096c7 0x2eb6064834096d7 0x2ede042808913c5 0x2422609c02702c1)) (q (w 0x2a26544882f0a4a 0x2f6a548ca9111c5 0x195c3554bdb8c02 0x310e2b0889c9863) (w 0xfbe1f783e9160d 0x17f2583c25714b9 0xd8419c45fd8852 0x2e6e3218b9a98f3))) (q (q (w 0x17f635585fd0d59 0x9c40e0808b04bd 0x108c29485388117 0x2d5a138c4a717c6) (w 0x31ee344868b07c2 0x12941c88b570d1d 0xb2334cc7b0cd2 0x65a00ac3d1002a)) (q (w 0x29411180150da2 0xe940ec40158146 0x28e01c80fa805b 0x1aba052c36718bd) (w 0x16ea0ecc6ab04e2 0x2cf2111c6210c06 0x17b4355427180c6 0x1b460b68af487a3)))) (q (q (q (w 0xe6a62fc3ed09f9 0x47c2854c8d88b6 0x130400283c09927 0x18c61d4c958916) (w 0x329e1b486ac9877 0x1a140f883e10b79 0x16f610085c883e3 0x1af2655c9a104a1)) (q (w 0x6941b8470d8e1a 0xdac359436f86de 0x183c2dc437197c6 0xbdc5c84cad8c0a) (w 0x25a43ec4caf82e6 0x132c4b049698ac2 0x132c266881a9963 0x32d626c880a9967))) (q (q (w 0xab252aca5502b5 0x32de16386350192 0x32e609181270315 0x32ce6598cb511ed) (w 0x235265ac3ed1265 0x206265dc809099a 0x15ac3204cbd899a 0x49409089e2997f)) (q (w 0xe944e24cc182c2 0x15f42768686938b 0x330e1c985810732 0x3316288850b1511) (w 0x331e1c7839509d9 0x17fa51fc0c7147d 0x15f45ab45ff8afe 0x17e622c85f896af))))) (q (q (q (q (w 0x2ed23f1c00d0fc5 0x15245f84bb58a8e 0xe4e1c98aba97e3 0x2d7a518c1891461) (w 0xe242384abb941a 0x1c2e1cc870a88e3 0x220a5afc005182d 0x152425648838af2)) (q (w 0x305e5088c7a895b 0x319a1b8c1a706e1 0x152c5b84c678a82 0x267e2a0899e96e3) (w 0x219263dc1831931 0x150c42048658aea 0x2f1e2a38bc69083 0x309a56dc61315b5))) (q (q (w 0x15045cc4c278a5a 0x323e0048c8e9733 0x189257cc54915f1 0x14b42b6462582e6) (w 0x2a360018a8c8adb 0xe94227807d0879 0x19ac31d4c998a86 0x71c60a466b970a)) (q (w 0x332e288850a9993 0x2e7a666c5610b15 0x333e0b08b9f8006 0x1fea668c77d0aad) (w 0x20aa669c8e7089e 0x163266ac7e1089e 0x3141564cd7874a 0xab400281ce99b3)))) (q (q (q (w 0x239c1d2892a99b7 0x337e1e084c099bb 0x1902670c1c9182d 0xb1c66c4ce3818e) (w 0xbb266cc16105d2 0x25c3a64ce199c2 0x339e5f7815a99cb 0xbb2674c72302c1)) (q (w 0x71c0c54ceb8316 0xb443444ced85da 0x2c006877699df 0x23e2678c91d000e) (w 0x1732679c8f50c8a 0x113c4e24cf587da 0x33de1518984938b 0x187267cc4670c55))) (q (q (w 0x2482332c5f70cca 0x247648e89190c8a 0x1c005800d0321 0xa5c3f149218af6) (w 0x33f6006818a99f7 0x33fe49c86451269 0x2292395c6ed0e55 0x11f431c4d018c8a)) (q (w 0x341608f850c9a07 0xd0467d83630679 0x70c67d82e89a0f 0x1e0c51f86ac9a13) (w 0x130c1eb8aa0947f 0x140c2434d0b897e 0x292c3f286669a1b 0x9417647e58bfa))))))) (q (q (q (q (q (q (w 0xf7c1ee868e9a1f 0xece1d9844687bb 0x8ee3f2823b1495 0x1ca2665c45d1995) (w 0x2e6c34f47cd8f9a 0x255c3b887cb09f6 0xa2c16e4b9b92a6 0xc2418689209a23)) (q (w 0x34561b0833a9a27 0x2a6a5a7cb4f1625 0x1a2a68bc05b00be 0x2c0431e4d19862a) (w 0x34003818c9a37 0x2c003884e9a3b 0x224a68fc8db001a 0x1a22690c8dd036e))) (q (q (w 0x2ee42d44d238cae 0x349603e88e29773 0x349e4478201113d 0x34a60318c4b100d) (w 0x312e0318c4b1031 0x34ae3af851910ad 0x34b63af816b001d 0x5ae0b581670fbd)) (q (w 0x2b8644f8ae11125 0x2c00680070e59 0x3450d4d2f921a 0x93c4d0843a9437) (w 0x328e65186b49343 0x34c645281b71251 0x322a648c47d1921 0x322e128824d008e)))) (q (q (q (w 0x26042c5864315a1 0x1f0c363878d0cf2 0x34ce14f81d095a3 0x327a69ac28905c1) (w 0x14c43564c9f88ce 0x34de47c88e9105a 0x1a1a608c6431821 0x248a69cc5810afa)) (q (w 0x10f421d83a507da 0x227c0db89229a77 0x9e269ec25112f6 0xbe45c8427983d2) (w 0x309c30682149723 0xa8c31e42158bc2 0x2ad60d28ab4984f 0x255a5eccbd909f9))) (q (q (w 0x1ce43a54d3f80c6 0x350e28e87449a83 0x2e2a6a2c3050e95 0x23c0af4b8b86aa) (w 0x352669f872e9a8f 0x278a6a5c16312b5 0x14743a34d4d80b2 0x12544414d4f8a42)) (q (w 0x2d163218b449aa3 0x350a591c4d51645 0x6bc4c04d438a42 0x35560e582ec9aa7) (w 0x93412780190379 0x35666a483829aaf 0x11c26adc1130679 0x1bd46ab4d5d817a))))) (q (q (q (q (w 0x23c0ae46f58d7a 0x357e28c895c9aaf 0x265a6b0c79f0b91 0x2fd457a4d6394c2) (w 0x353c5fac9570f96 0x313c1bf8b230d8a 0x2b3a6b2c9570ef2 0x2fd45154acf8222)) (q (w 0x1cbc6b24a2b92ae 0x16ac3444bf592ae 0x17a637585e89acb 0x23ca375cd3f0f95) (w 0x2e142434d678c0e 0x113c3f64d698c82 0xda41b588529ad7 0x35be65989669adb))) (q (q (w 0x19526b8c5191811 0x16cc3484d738926 0x190c5fb4d758626 0x35de03186b497ef) (w 0xbdc6bccd4906fd 0x35f61308d589af7 0x35e26b7c0631add 0x18c3904d7f937a)) (q (w 0x360e32b86ac9b03 0x23ca6c2c28b0e41 0x36264778d878c06 0x94c2c782010ac9) (w 0x1b6c0738017003a 0xa041448c510de2 0x6dc16d82df194a 0x362e30188ee81cf)))) (q (q (q (w 0x23526c6c60111e5 0x23cc35b80810c0a 0x94c1448c51008a 0x9344c9834d0656) (w 0x230c6c688f10402 0x6dc1a5885111d6 0x23bc35a86cd0e12 0x1ad439c8c1a9b1f)) (q (w 0x163c1e485a89837 0x361c6c74d918b16 0x2254456806311f2 0x1a726c7cd6710f6) (w 0x94a3a8c5bd0ea2 0x13542aa4d938d92 0x177610085dc9b2b 0x1e346a280e706f9))) (q (q (w 0x1f5c39c87090e3a 0x23ac47b89bd0d6a 0x365e44a806310a2 0x36661be874b01cd) (w 0x27b4478827f0bb9 0x16842c5855f08e6 0x1e340db86570d12 0x23c26cdc8950fae)) (q (w 0x23d414585dd1b1a 0x1e346cc82f11b36 0x1f5c39c87090e3a 0x18c42888eb0d6a) (w 0x21ec4568d97112a 0x18c26cbcd8f1ace 0x158c6b9c62d1ae6 0x1af436286f10f7a)))))) (q (q (q (q (q (w 0x11ca6ccc2f505e6 0x365c6c44d9b8ad2 0x2cf424c86529b2f 0x1ef407384d91472) (w 0xc8412682650d8a 0x1f0c3c68981194a 0x1ad43eb87090e3a 0x39e1a28347036e)) (q (w 0x17342e484110bd5 0x26f40738d888ca7 0x1a4c0318d9711ee 0x22546b3887b1b1e) (w 0x39e4758851115a 0xe842b585ed11e5 0x30c46c185330a62 0x2c3251cc5830cae))) (q (q (w 0x195469b84950932 0x1b0405c862f0c86 0x1ef40ff8323002e 0x65c362824d04a2) (w 0xb8417a837706ea 0x28e447a828b194a 0x1ad43d887090e3a 0x23ac46181b70faa)) (q (w 0xd0c031869310a2 0xd244168345068e 0x33443d043238cda 0x23c440585bd02e6) (w 0x157c2b484c5163e 0x14c42d683a10d0e 0x14442998be30a6a 0x195c6188d830bc6)))) (q (q (q (w 0x1956477806311da 0xb6c1ba89b11b31 0x29f23d0c28b068e 0x23a42e589b18a62) (w 0x34da51cc109009a 0x1b0408380bd16da 0x158c1008b391472 0x1b1437887bd1ae6)) (q (w 0x6d40d781970d7a 0x1ec4384871d0f42 0xa2c3ea86b50f36 0x230c191865511ea) (w 0x18c349885111d6 0x20b41a283470686 0x365c073866d0692 0x359c43d8895115a))) (q (q (w 0x192431640e79b1e 0xc8e3c281970ac6 0xaa22b1c1f90499 0x197435646558192) (w 0x44408789e28f0b 0x5b4530815b105a 0xdfc3f6880b02c6 0x2dcc39782671a8a)) (q (w 0x22b41a5806312ae 0x359c43d88f701ce 0x2c7404489968f43 0x1e8447c415782ae) (w 0x28e66a18c568f43 0x20b4586c1150fa5 0x2db628b852511d2 0x1fb4044805513c5))))) (q (q (q (w 0x58c0ba815b02be 0xd2c0318b6d1456 0x39c5d080e7115a 0xc1440582f111f2) (w 0x1f32515c8f70f42 0x202c51588f516da 0x18c47b87a1060a 0x1e8645688f90696)) (q (w 0x28ae184830d10a5 0x136e377876b09b5 0xc9a3b5c4591919 0xad45dd8b6d8402) (w 0x105424a8883032a 0x1c7c4e386a10d3e 0x30ec39787310796 0x145c1a58381133e))) (q (q (w 0x9d41398852832b 0x1bfc03e87ed16e7 0x18c5e74d3784c2 0x17e464686209b13) (w 0x18ec3a886810bc6 0x271c193827f170a 0x1cbc398871f142e 0x23b41788a2b06fe)) (w 0x22b410080e70696 0xbf3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,11677712430),(10,203543699398976242476939802418115188018589915515330574),(22,7302553858654304753029742290657352),(25,13318999609771288756258),(31,70427603630808318149271692),(32,616559126632667573607080247431),(46,8634067138824709456076),(49,95),(61,100949106390483070995275783),(69,788223404620783751),(77,8966153548354129387654),(79,11806479189566281744401),(81,7969898751338826858641),(82,1139531114798727325),(85,1058466873409224843),(95,916177787583101432530488442964),(115,117660227911766),(140,1094495670428213395),(171,64683435001124712956960854),(181,83572547657757),(192,80273610948643),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(202,20771621605572304174734618822762160160),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(213,194621209362531),(217,13208413748962376736809),(221,1715923141249400864),(222,10847144912192706764806),(230,9187577560622870315190),(231,1035923583082487942),(232,1139544311555596466),(235,6937420966373282454330931436748870),(236,9335115476167445512380),(245,8523422703179806687386),(246,1080992019110232241),(248,131957033476281),(258,13355924648406880313355),(259,2150183021712667094620374800023562),(266,5132034008455146133830219586699419),(267,1053937981860438154),(268,1053944578930204810),(269,1053944579064422538),(273,74962293209714411527602344),(276,212523165492200682788326650029407069528578917757329434),(285,626472622208523650349258932401),(310,247603725700719154157431570448),(312,6174736409),(315,1117024664621465815),(316,1080965627274182828),(317,131953275027600),(318,139102919409821),(328,11289668611578937106450),(329,931043344219167655751412547668),(330,11289920815357093109778),(332,101167352160403),(340,837769598330101906),(341,1089971177462849682),(342,1089973376486105234),(349,14020966716625668972576),(364,12322848430735546228806),(396,136351858475160),(397,1441182670238515217),(401,549957784193497929607120731413282958934050),(422,11585118260682304167978),(439,138551150198940),(440,9335151509361906786461),(454,14794739153262386675778),(457,9298280542513911234761),(464,9003105606939157643476),(470,6937391252185562137352696987500616),(471,37783211930971210739318816),(473,7674777890850203615367),(488,1139544862318485692),(489,8892321555856643178700),(490,14430118089),(494,136903225057464),(503,2028466291749516073564784185065478),(505,3724368744495445259213762556098501381221564482),(516,118761685827667),(523,12214255649),(540,100949253964441708053258310),(545,76473192009122789901680778),(546,15705333967),(554,1026937277300465809),(555,120960977617043),(564,133603213639863),(567,1026938926634991769),(568,282280555275775397087943393298),(569,9335174031210683580598),(573,626472924476876542457144828104),(587,819741454247182390),(598,4243215057748501389391),(621,2434136767347830231678982132613144),(629,136354006221005),(634,76473450488742895968469198),(644,599229175598864247485581377675),(659,2515266406971510306941989988876316),(660,1139536064883155144),(661,1026942225773822109),(669,138553297944732),(670,133605361385687),(686,1693419988130127897),(689,11142099159290017587238),(690,194621209395299),(691,16242262243),(693,15705358563),(694,9335142501614171562171),(695,1859759),(706,1630361895557636173),(719,1089998668676251814),(723,113652309244507546731610184),(724,1621361843598065704),(731,1089992620221554834),(732,1080992019110232232),(733,1117020816129196200),(734,13355929156955920621615),(744,100949106390486919353589774),(745,423364206314962958),(750,3948026603128125538351),(751,8670992143371883397274),(756,269902968788123804504984715298),(757,1639378441399271468),(764,186346119983706561567280080866546743305731038884782112),(766,9335151511563211866284),(767,1135037413930541228),(782,1139544862318100653),(783,9187577559523492823249),(786,544987238132842521),(808,2434178864865468816020628893401122),(809,110025605586145804856688682),(810,950361788171845811),(818,76473708765689468830515373),(819,1117027414004367540),(820,5111783787408652626005323712725159),(821,9298276039463032750258),(838,1121523865061097589),(842,1247046469598402444111371694857564723497525701960879218163743306932296),(843,1099011915446534322),(845,517249969341432039186687935647780430217282),(849,9187573047676185796786),(858,3539038),(859,14351864145614343323654),(860,131955624083656),(861,14499438098204019736582),(862,14315123789751604543522),(863,2312442300355490579888528234397714),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,3449143),(868,3481903),(869,2842939),(870,3547451),(871,66528238821432),(872,51683221241885),(873,3186959),(876,3514641),(877,3186967),(879,3186971),(881,3318043),(883,3514653),(884,14499591230488700059682),(885,381),(886,14794739135668052885538),(887,14499591248083033849922),(888,3187043),(889,423370803787333661),(890,411078048925814595148352666896638757109794),(891,1067481768373346442),(892,65289816507437976481112200),(893,3350823),(894,118761685852295),(895,2213825487468602064910),(896,1035946125889749135),(897,76473708734147778764562586),(898,2482270),(900,3547439),(901,9335174029561080512725),(902,11326751249810657181730),(903,1139544311555875029),(905,19441987887311658655405553198144315410),(906,3383607),(907,1360178899908419626),(908,1121523865128444088),(910,3547447),(911,3383611),(912,423371354281492506),(913,73148498426729119146459279),(914,12281339943),(916,14020088512500852293692),(917,11695686131284848214050),(918,1035908187906162790),(922,8634058074443668545626),(924,3547457),(925,1163297),(926,2028448957264014187361744988487686),(927,3187015),(928,14647165200672710262850),(929,3318099),(930,14942313105852063088706),(931,15052993570294320398402),(932,1089951383434608754),(933,175925887434777),(934,131951194357894),(935,100953275899619967203147855),(937,15237433987234829778958),(938,3481935),(939,3514703),(941,3187027),(943,702641815480746012),(944,122407428963142850071593026),(945,3383639),(946,3449175),(947,3514711),(949,1085492868750647441),(950,3383643),(951,3416411),(952,3514715),(954,134156727894099),(955,1116972981198831736),(958,3514721),(959,1053922586415644778),(961,136355885244595),(962,1139544311153205436),(964,3383655),(965,13651113095330943262770),(966,3449191),(967,3481959),(972,113809990828177),(973,3416427),(974,9335174031210079281335),(975,3481963),(976,1135043459902029910),(981,136355885326525),(982,1135039062123151392),(983,1425454),(984,3416435),(985,3449203),(986,93698170950993854387904562),(987,16107307041),(989,503638508511097500995821946896978467684418),(991,13466573562360965169186),(993,3449209),(994,1103507267192979656),(995,11585118278274758623261),(996,9187564044322335940742),(998,4612231017210527318076),(999,423371354281426970),(1000,51681073430560),(1001,10537353369),(1002,3407966),(1003,3440734),(1004,3473502),(1005,8966176069101918019757),(1006,100617260490887),(1009,1026919683100868776),(1010,626472622208523650349258932396),(1024,684627416971264024),(1025,1139544861915447469),(1040,1441184320109936669),(1041,1121521666105204940),(1056,1540278906819895321),(1057,87971266175111),(1059,819735405792378934),(1061,837749804301860922),(1063,927821796849270862),(1065,963869287847886934),(1067,981864992377716826),(1070,76473745632148873740386504),(1072,16617155289764583561958767352223170594),(1074,2454431560583041301546289728946210),(1076,626469297367214153663883133102),(1078,8486335540454718029958),(1080,1135006073687965820),(1082,8412701696994047139994),(1084,76473708738656327737770163),(1087,995415378108162204),(1088,282280554205729115229634494482),(1089,297140974714950986839901093940),(1090,13892722721),(1094,116006866083914),(1166,1135043461781430389),(1168,124806650757288),(1184,1504246261309063238),(1185,1035943925054292115),(1186,125359158403281),(1187,136351858475181),(1188,136355549216857),(1189,127008090284239),(1190,1117012018828288152),(1191,1026940026482163865),(1192,3383599),(1193,3506270),(1194,2842718),(1195,3383390),(1196,544992735825428536),(1197,12550668445),(1198,51683221176352),(1199,51682952740896),(1200,15369437304),(1201,96218006110347),(1202,2028448957264014187371642338213922),(1203,544999332895195192),(1204,4243233078744483151910),(1205,8486326530506415726726),(1206,12282380345),(1207,11142297321521979711530),(1208,1094478076094898346),(1209,131956026343517),(1210,12987070829527897997341),(1211,131951864815675),(1212,118211795869831),(1213,11142315338119512449038),(1214,1094477525801844870),(1215,282280554095039643588122443794),(1216,1396182408629731366),(1217,1441220604195176496),(1218,9298276039463032791218),(1219,109962371203209),(1220,837771247731761298),(1221,139104596893867),(1222,2213875027614258954266),(1223,1121523864993988761),(1224,1139547611231568050),(1225,563001634427650090),(1226,1139513522008596634),(1227,963850593868234838),(1228,819733752699076654),(1229,7933005263191407755400),(1230,2892097),(1231,4612095889977903546400),(1232,232756908816962640674497576974),(1233,3121473),(1234,28413151371729298268962848),(1235,3416379),(1236,3468402261007605825568),(1237,1134987379708313724),(1238,837755852756664378),(1239,4612208486565724749856),(1240,1139531114865729645),(1241,73148498426729119146459270),(1242,1445686270402904086),(1243,2029358041783033077782),(1244,16980418780),(1245,423364756406321166),(1246,1117010367546572857),(1247,127005875388591),(1248,9335079442422691348680),(1249,1117010367546597430),(1250,31133086873890274567962641),(1251,3416445),(1252,136901480038553),(1253,113810192154763),(1254,14315123807345938333762),(1255,16980418748),(1256,12550668435),(1257,1139547611231617208),(1258,133606032556210),(1259,16309330098),(1260,70729097265498520043225259),(1261,842270997189091467),(1262,3468402265405652336672),(1263,14698373262),(1264,120411020517523),(1265,100615112966278),(1266,102814740168794),(1267,11745312907),(1268,12550791307),(1269,13892968602),(1270,1139547611231699122),(1271,2213825487468333629454),(1272,14698152083),(1273,2892111),(1274,1139547611231748312),(1275,1121524414682021974),(1276,8486484121853924925523),(1277,8929260079443331440723),(1278,138548934582331),(1279,563001633689305117),(1280,1035930179346415677),(1281,1089973374874959933),(1282,133605160050835),(1283,1135035759427665981),(1284,76473524199153047258488986),(1285,120409141239978),(1286,16309330130),(1287,9334975834338937225364),(1288,16711983288),(1289,102816686727315),(1290,9298276040561604878514),(1291,3383659),(1292,11585037196439035699226),(1293,8929251051358054056050),(1294,120409074057386),(1295,11745362055),(1296,8634062630277010899082),(1297,8486484158686758821927),(1298,10738704531),(1299,1135037413930401964),(1300,102816753819802),(1301,9187442420744721891414),(1302,103366643761291),(1303,1135011022027186332),(1304,29922832695026112912244742),(1305,2170465435547780508135207559380998),(1306,13872496542212319518776),(1307,842258352066740240),(1308,2535548816574497813501294720442402),(1309,11142315338119445266446),(1310,1117021357562339383),(1311,76473708765672976156090523),(1312,1135028616293875868),(1313,136349642858551),(1314,2213875032012305465370),(1315,9150422825756194070571),(1316,1163291),(1317,9335169527061367193780),(1318,213862662881379),(1319,100617260753031),(1320,12550561934),(1321,120960977617083),(1322,100616455323795),(1323,119309428007054),(1324,968389381021966478),(1325,13208332681418425950255),(1326,102816753819818),(1327,13892845703),(1328,10268844167),(1329,1441218404903419936),(1330,76473487157030168680571050),(1331,139102985822269),(1332,1139544862318485724),(1333,1117027414004408500),(1334,995415378779332754),(1335,139100838338653),(1336,990912328639144083),(1337,76473708765686722736128212),(1338,131955220422673),(1339,11585073225236054728730),(1340,13355929156954310008879),(1341,9335106460720444039306),(1342,139102986403949),(1343,792729753094504583),(1344,139104597278893),(1345,11745312903),(1346,100067302817846),(1347,833262149740863630),(1348,138553096110173),(1349,64986662719836433367130265),(1350,532370438769445160685260710023),(1351,119303320600608),(1352,9298248997517256466510),(1353,131951059410991),(1354,131953073455153),(1355,134156727500975),(1356,1035946125889749126),(1357,1094495120404332698),(1358,94018982756491),(1359,118211594215559),(1360,1026942225639637192),(1361,1117012564556595289),(1362,936862535503896711),(1363,118761685573767),(1364,14430126281),(1365,120410617782426),(1366,14698045582),(1367,851282596235452572),(1368,118211594543239),(1369,9187573047676051800249),(1370,136351858401432),(1371,1090000867967975594),(1372,1026942225236975816),(1373,9298276039463033012434),(1374,75264635363109006095352008),(1375,1914089222441615402),(1376,837755298839748666),(1377,1035928531555958918),(1378,120407261823115),(1379,8486326528306452783238),(1380,16616688732438838669006218255830958086),(1381,8633918497494601515146),(1382,9298280542513307254996),(1383,87971467501707),(1384,1042418959786412277014991396902),(1385,133603213631654),(1386,1094477526070542490),(1387,1085497268139327537),(1388,139104060383445),(1389,118211594281094),(1390,8043744272225300602907),(1391,95667175931953),(1392,6774904225824438227951665614864398),(1393,8966153565948462915718),(1394,1139539913039519898),(1395,1026938926232289433),(1396,133605831188693),(1397,136905573990569),(1398,76473745663678469782593736),(1399,8154384215269987958920),(1400,1094498968359362743),(1401,4612231017210527285304),(1402,51683221241888),(1403,423388948615282714),(1404,481935743771099215),(1405,68725584314442),(1406,2028466290842674116885172300431366),(1407,1441220603993653277),(1408,1053958323832209555),(1409,120409141239986),(1410,1094477525197996179),(1411,842274847292006575),(1412,134702725243050),(1413,1558314196654440474),(1414,14698127513),(1415,10268844174),(1416,13892788369),(1417,1099011914909311159),(1418,120407261945998),(1419,120407060521102),(1420,423369154989801494),(1421,84672664182926),(1422,84672664182923),(1423,1121521666105114777),(1424,8966176068551893532811),(1425,12987052815128784871456),(1426,12987052815129656950809),(1427,563001636373659677),(1428,134704671678677),(1429,1121530463137759433),(1430,563013732344250460),(1431,100616656593031),(1432,68725584363552),(1433,13892796555),(1434,1261601),(1435,8966176068551625236614),(1436,423370803921633306),(1437,4612109405174630711325),(1438,51683221241881),(1439,1121530462130856089),(1440,14698127393),(1441,270363),(1442,133605830336563),(1443,12987052815129321799712),(1444,1089990971155439762),(1445,100617193595046),(1446,1121529913046130869),(1447,73450582312183786861117594),(1448,1121530463808970968),(1449,1139547611231781084),(1450,8892393620597372199057),(1451,1080992019110232231),(1452,1711502556964552764),(1453,1058466873409683661),(1454,127008090284167),(1455,1089998115900416135),(1456,986391685037965469),(1457,96217066496016),(1458,14430126169),(1459,136903627808978),(1460,1121530461929537689),(1461,8929206034602898112647),(1462,11585037196439035723823),(1463,76473745663674071132086487),(1464,103375480398456633684475911),(1465,8892294512816187121750),(1466,1418702609883824188),(1467,1310747),(1468,10738688139),(1469,1310859),(1470,7600842269375557877894),(1471,8929215044004330766538),(1472,120960977182803),(1473,12349530151),(1474,133605831123122),(1475,9335151511563212128460),(1476,103366643826845),(1477,15089999657227509891106),(1478,9335169527061703000269),(1479,1121523315305160857),(1480,544987235649716256),(1481,133597307232307),(1482,1053937981860438159),(1483,123616539322239865447612450),(1484,409875948562153501),(1485,601692660903777071975251804186),(1486,134156726722611),(1487,981886983818403975),(1488,133603012305043),(1489,12281389107),(1490,120960977158227),(1491,133605092802707),(1492,127008023134343),(1493,2332724719933924086383570313297926),(1494,950362337122140307),(1495,86321998798990),(1496,563013731404709948),(1497,51681073496096),(1498,12618090910408166268950),(1499,100615113023631),(1500,297137347420983308888509530152),(1501,269902968788159846498022473772),(1502,259998239548003133278107533346),(1503,87971467518094),(1504,10738606215),(1505,120960977551547),(1506,120960977428555),(1507,12618090910408166268998),(1508,14497275987),(1509,114857140314784724117061689),(1510,136904701567177),(1511,563001634427633696),(1512,9335169527061367455956),(1513,103366642786331),(1514,118211594018951),(1515,8965964399367460831366),(1516,232760536037143348928926007322),(1517,1974499),(1518,1139547609419415733),(1519,73146911988722182323912850),(1520,76473745668182069678473425),(1521,1139536064882999453),(1522,10738679823),(1523,1085497268138287153),(1524,8929066404872709161106),(1525,846779545692643467),(1526,76171514204269013099806900),(1527,101167351947411),(1528,103367400792108542938767439),(1529,1121529911972421813),(1530,170161290062379195555537845530902453829664),(1531,1666466566462398514),(1532,1666447872617250931),(1533,70730278001249820706291850),(1534,599233709292125307270466224332),(1535,1094477526137757862),(1536,792358097817846380900806754336),(1537,13892845713),(1538,10537353361),(1539,175934276075552),(1540,104575551798932480008347677),(1541,14698127505),(1542,1139544862318362829),(1543,118761685901447),(1544,136901546647641),(1545,13355925639),(1546,1089973376687325330),(1547,9187577558973266985127),(1548,136905572950073),(1549,9187577478699656118304),(1550,1441220604195176480),(1551,1441220604195110944),(1552,1139547610493149365),(1553,1139539913106481325),(1554,1139547609687875765),(1555,1099011913835569335),(1556,8929070911221921120426),(1557,522480785271013458),(1558,4280162597888548651090),(1559,102816619479187),(1560,1139547611231781052),(1561,1139540462862180509),(1562,1139539913106366621),(1563,1121523865061089449),(1564,6973711533054328791094),(1565,4612095894375950057504),(1566,846779546028163211),(1567,1116992766971658265),(1568,1058448728716075162),(1569,8486321992267675230262),(1570,1094478076094898330),(1571,14020088505352482938909),(1572,1058448728715903115),(1573,8928908745346887942176),(1574,282280554095039643588122443803),(1575,1441220608355901472),(1576,14315123789751940145186),(1577,1639378441399312428),(1578,1441184319908610073),(1579,14905419600110645796898),(1580,102816485294234),(1581,819754099772031030),(1582,94905289007702009469853725),(1583,104576031423286146071388186),(1584,3357703783264471457818),(1585,133605831155925),(1586,1139513521471725722),(1587,4612095889977903538193),(1588,981904030141407378),(1589,1139544860908757171),(1590,1094478076094660755),(1591,1121529913046163637),(1592,118761685377159),(1593,118761685516423),(1594,7933036814230610911367),(1595,9335079442422691332250),(1596,1139513522210095274),(1597,2089335797133173826439968242941962),(1598,1103514961828012178),(1599,1950085030084952078),(1600,8929206034605851328658),(1601,8966135548799832473746),(1602,14020088509751536091181),(1603,8486488680436113498246),(1604,73450582456316567458594962),(1605,3367548648892260790728930442054176270729756678),(1607,8929066404873044705419),(1608,1094500068475199642),(1609,990912328639144093),(1610,4908912642396202648349303235002568),(1611,119856968712225),(1612,12322888959833657434129),(1613,9335151499467107565724),(1614,5132053817913626334644123978662043),(1615,111829918476942290041921591),(1616,1878064824006098994),(1617,423364756406353958),(1618,11437499272096421175334),(1619,1139544860908757149),(1620,15638126793),(1621,1508732266602610702),(1622,128106997809320),(1623,51680737886233),(1624,125906430140503),(1625,136353804386393),(1626,9298212923638247186507),(1627,134704335896755),(1628,120407731691654),(1629,963883580156223566),(1630,1089954680358510679),(1631,1094503367748239538),(1632,102816619282566),(1633,136904567341208),(1634,1135022565288525917),(1635,119311374590104),(1636,8929061901823173083271),(1637,120406858768467),(1638,13208386729564038815782),(1639,981886983818297479),(1640,1932095923363184672),(1641,1135020365459718225),(1642,927827294809628700),(1643,13208337187767973437478),(1644,9039994569494434865294),(1645,599232499111751435999570624679),(1646,9298194954321929101383),(1647,8486475169637231820934),(1648,9187577558970179969199),(1649,1094498966211616915),(1650,1080960127635415178),(1651,101167351988371),(1652,73148498426729119146524818),(1653,828762946549137542),(1654,828762948495360138),(1655,1121523863249158325),(1656,1116991675178483832),(1657,9298249001915302977622),(1658,13355924648408021327914),(1659,76171477315281164759933111),(1660,13651113095330339184727),(1661,8412557571359201657000),(1662,68915413320611904489603206),(1663,1135040163111444597),(1664,9150404784419448447030),(1665,1099011914909573335),(1666,990912328102273181),(1667,68915671624569631903293594),(1668,68915671629080378624761991),(1669,1026942225505468620),(1670,8154424767462272884882),(1671,101167351849095),(1672,11437499272096421175318),(1673,1121521114201645228),(1674,1139513522210095258),(1675,1094495120404078731),(1676,75264635254996223537774744),(1677,73753441168057331587858579),(1678,8412526040113959207050),(1679,927840490828922958),(1680,8486430115490425069607),(1681,1139547611231748280),(1682,8929151935873978343439),(1683,8633913996085943459883),(1684,6862873409089941487648),(1685,8043483057952845250653),(1686,5756041755717075517473),(1687,1035926881885814886),(1688,9150620988537844391975),(1689,1139544311555645621),(1690,11437247068317056942099),(1691,40047334254387684412148556744494497824),(1692,16711983320),(1693,6774904233074746505169469876854798),(1694,747786514375139103323181146126),(1695,413),(1696,238048294404121),(1697,14942425704639981224002),(1698,175929981108249),(1699,11745362065),(1700,321),(1701,12550643745),(1702,914331339469217926),(1703,15053106169082238533698),(1704,297140974714973504838037946420),(1705,11437526291494759424041),(1706,127005942538375),(1707,96218006110353),(1708,3758489632),(1709,103366643761309),(1710,282280555275775397087943393307),(1711,423388398120861725),(1712,1914089222441812010),(1713,7895895594564756521046),(1714,1121530463808970936),(1715,14362730582),(1716,8966135553199758000274),(1717,963849490866511951),(1718,9335016375532414804054),(1719,9150548914451199721528),(1720,12765570287405265018909),(1721,921139219441970303187357696050),(1722,9187577559522083152025),(1723,432),(1724,4026990624),(1725,32989040082969),(1726,11878727712),(1727,9150548930941524869152),(1728,32989308665882),(1729,1139547611231649980),(1730,4243174508307478405146),(1731,15503900758),(1732,68723436552224),(1733,132505513279574),(1734,15772336214),(1736,108816532174561988472799270),(1737,1914055682974597134),(1738,12987052815129657344073),(1741,9335174031210683621558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9c398c27f05d1 0x2b723a8c72f0e3e 0xfb45ec8103180a 0x18c45688e90a2e) (w 0xc9c05d888095bb 0x112c6a848818656 0x155c15d869f089a 0x302c4164c8d8ab2)) (q (w 0x1df43e58c8d0a4a 0x2b7444087270e3e 0x1fb42fc875106fe 0x3624133826504c6) (w 0x235447882011a6e 0x2f6c3008b4d10f6 0x23ac46186070c0a 0x23e41a5806305a6))) (q (q (w 0x188c3d0866d115a 0x4446b145f981ce 0x1fb41878ba102ae 0x5cc0ba882d1016) (w 0x1e842fc816302da 0x306a2fcc8f301ce 0x350c3ca475196b2 0x25a42c58d910792)) (q (w 0x1f2c3a84add8ac2 0x31ea3a8c34b12ae 0xcac2e68add009a 0x994131879b0f1a) (w 0x1f5c14782850d9a 0x177435a8bcf0faa 0x23c42b087510402 0x23cc301860111de)))) (q (q (q (w 0xd2c03188eb1186 0x359c43d88f50cda 0x17e43d088f9115a 0x305c16386688bf3) (w 0x2dec6738d628ea3 0x5d440587ed061e 0x1e842fc816302e6 0x158431845f981ce)) (q (w 0x348c1f081ec8f43 0xf845f141ed93a6 0x2b764e98d231b06 0x198c2dc83e10d15) (w 0xa6c0e84b599842 0x306e440837e9817 0x28aa3dfc7bf0bd5 0x23b432b8add0c3a))) (q (q (w 0x10440d887be95bb 0x1b242de85cd049a 0x15843ea87d90f36 0xd144168add11ea) (w 0x1f441a183470692 0x1a4c073885111d6 0x17aa610c8ad0402 0x1b14646c4110f52)) (q (w 0x17f269bc5bd0b9a 0x1544cb4d518cc6 0x28940ad815f14c2 0x1f543cd85cc9ac7) (w 0x358c3f64d8f8ac2 0x5cc0ba882d1016 0x21ea6cbc16302da 0x32342de4d999ace))))) (q (q (q (q (w 0xa142b08d8f0d8a 0x1cbc4d3879b1836 0x255c3ea826504c6 0x23ac47785dd0fa2) (w 0x80407382d310a2 0x306e6cc8d87115a 0x202c3f6817d1ac5 0xe0c4bd830500fa)) (q (w 0x104c4324c8d915a 0x2bd44af867d0932 0x5e46b18cb31ade 0x323413383750fda) (w 0x1f04364860511aa 0x255c3ec88f30e5e 0x18c42888c311de 0x20b41a2834711ee))) (q (q (w 0x36646c388ad0692 0x363447886931836 0x6fc1764c1b80c6 0x10d46c94c8d861a) (w 0x363c3ec81ad12be 0x30dc47a82ed098a 0x35b418685b31a46 0x358e456820101ce)) (q (w 0x155c17884c513a5 0x1df4397851106fe 0x17dc393871f16a6 0x302c13f836d064e) (w 0x36426b6c34313da 0x31ec6b7c6c50f2e 0xfc414782850f1a 0x15846c785dd0fae)))) (q (q (q (w 0x23546b18d6d11ea 0x99413188f30c0a 0x230c477856b0fa2 0x19b4073885111d6) (w 0x359c43d82011836 0x17e46c688f1115a 0x31ee6c3834300c6 0x1e6c47489b10b79)) (q (w 0x15846c787d507da 0x8040738add11ea 0x28ac69149b1915a 0x195c618861d0c2e) (w 0xa143df85bc9457 0x1f542ee83eb0f36 0x28ac47a85611b1e 0x98c4d8882d0692))) (q (q (w 0x181461088d504ca 0x214447588ef11e6 0x22b4100869301ce 0x1c5c17649b191e2) (w 0x26c2382c7050e2f 0x359c43d8c7b1b0e 0x17e40318d8d1836 0xfb453c45f99b2e)) (q (w 0x28ae1338a629363 0x542531c20f17d5 0x113c4724a798466 0x2b762ab85590996) (w 0x28be19d8a2f0681 0x132426384510e8d 0x306e135838297d7 0x1cac1ae4c2185ea)))))) (q (q (q (q (q (w 0x1cae28b869e86bb 0x20aa63dc46715ed 0xe9452d4d6386b6 0x18d431b81cc9adb) (w 0x155c26587f8839b 0x33545a34add95ba 0x334c5a34d87907a 0x2b746c38525127e)) (q (w 0x2d1e1f2803c95bb 0x1fc253aca750fe9 0x2fb43474d87889e 0x255c397831a97db) (w 0x367622788d69b27 0x367e2ab855b0a2e 0x1a2425183e109d9 0x145c5d84da18d16))) (q (q (w 0x290c61f88049763 0x368e22787ee987f 0x1a2a68ec00b1a39 0xe826d2c6630622) (w 0x17d43574da78cae 0x26ee0db89ba9b53 0x36ae3fa85ed0fe5 0x25a26d6ca0d1231)) (q (w 0xce26d7c1b7074a 0x246450d49d993b2 0x131c29189649437 0x1f437f4db18992) (w 0xbe43f346ff84ce 0xdfc1338db38ff2 0x175c37b4db58702 0xfb458545d780be)))) (q (q (q (w 0x1fec28b87ee8def 0x20e41ad89389b6f 0x36ee3a28c569b73 0x36f6291851f0e8d) (w 0xe244628af91195 0x37061a986c49b7f 0x13f427c80bd0d6d 0x10d6040807f086a)) (q (w 0x17426e1c2f10d1d 0x1c82655c1b71956 0x4144154dc584fe 0xf140eb4dc791ae) (w 0x15e42ba86769b93 0xc0c1a381969b97 0xc6c3e8874505fe 0xbc41764dcd88a6))) (q (q (w 0xe0c6e8c1ad1b9f 0x26c46d54dd384a2 0x16ac3474dd58bc6 0x2fae3628bea9baf) (w 0x25743b7840d09f9 0x53a6ecc5150faa 0x36e41bf4ddb80d2 0x2c67d8d149bbb)) (q (w 0x1c1e66887069bbf 0x90a668c2c70fc5 0xdac6ed4de18686 0x378e06780f89bb7) (w 0x263a523ca471261 0xc1e04de58b66 0xd7415989809bcf 0x17cc1b58c309bd3))))) (q (q (q (q (w 0x37b606780fc9bd7 0x600086e10215 0x1f82085c3ed106d 0x24a2370c16d02ea) (w 0x146463d4def9932 0x31ee47b883d1276 0x642382c1f70e09 0x36526f8c56b0396)) (q (w 0x2eac27d4d95889a 0x196c3454bab89fa 0x6dc66b4df38622 0x29f653e85ca9beb) (w 0x37de17c84cb0cf9 0x1f426fcc3a50b1d 0xd7c4294dfb82ea 0x224c17c88e49bfb))) (q (q (w 0x316c17c8cf09bff 0x380617986c499e3 0x380e18985af0d11 0x381654a8b1d0e99) (w 0x1bca703c1111639 0x11344af4e0982da 0x343a64e0b8992 0x20aa706c00b000e)) (q (w 0x23144b24e0f82da 0x2592708c8fb10aa 0x25964318913119a 0x18e431d80c91311) (w 0x41c08486c09313 0x38561b287e29c27 0x333270bc22f1a39 0x132c4b34e19836e)))) (q (q (q (w 0x248c64c87f29c37 0x22d464c87e89c3b 0x22f410089309c3f 0x388e10087f29c43) (w 0x241a168c2d10c75 0x24c449f883d18ba 0x8044964c5d917a 0x1be41744e259172)) (q (w 0x389e0d681f48df3 0x215a714c173102d 0x38ae006800b000e 0x2492706c9151c19) (w 0x13644724e2d874a 0x23f47154e2f9012 0x38c626c88bc9c57 0x113c3fc84d90fbd))) (q (q (w 0x38ce2ab85591c5e 0x1f8271ac30917b9 0x5ae0b587fd02e2 0x38de40e84d9127d) (w 0x20f2718ce31100d 0x14944734e398a4a 0x145c6694e3b9056 0xeca71ec55b0aae)) (q (w 0x145c71b4e3f880e 0x133447c4e419c66 0x38e449f4e43903a 0x39067208e3c9c73) (w 0x20e2722c9490aad 0x23da723c81702ce 0x34a6f7c7f91bde 0x5260a4814f0952))))))) (q (q (q (q (q (q (w 0x32b2724c7e313d9 0x16d42764e4b87c2 0x16d669189d318c6 0xbb426180291531) (w 0x318e6318aba9c9b 0x36dc4848aa31b3d 0x13ba6cfce331c82 0x113c3fb4e41872a)) (q (w 0x2bcc49a4e4f91c6 0x8044994e519272 0xa44d94e53917e 0x24da72ac943182a) (w 0x113c3a94e579ca2 0x1c67e47538ef2 0xf5c277400b8016 0x22ba67ec4bf0986))) (q (q (w 0x2ca43334ac19582 0xa40e74b2994d6 0xba466d82ec9cb3 0x24b467f878a99b7) (w 0x4bc0b04e5b926a 0x11f40e780031a1e 0x39765d08e4d05da 0x335272fc3fd19d5)) (q (w 0x23ca730ccd30a4a 0x272a731c817099a 0x387c45549cb8222 0x13344564e1f915a) (w 0x13344164e65900e 0x343c6754e678ffa 0x56c0af81111cd3 0x2145624e6b9742)))) (q (q (q (w 0x39b66aa8cea958b 0x2bd2737cbb702bd 0x387446f4e719c8e 0x1fe403e88e49c3b) (w 0x349669287f69ce7 0x10e22e8c54b0ba1 0x15046b844398a92 0x39d60bb8bbe9ae3)) (q (w 0x2d3a567c179159d 0x15145914b4f852e 0x19960d286649647 0x346a5ddc5771775) (w 0x15dc2f44d1b854e 0x1efe2bb87be8bd3 0x2b222a3c5471a75 0x5ec0ab4ac9830e))) (q (q (w 0x152e2a58dae82af 0x1d42334ca110cd1 0x150c56e47519422 0x10d62a484348a87) (w 0x365200ac1850029 0x152462f45458a8a 0x15062a08bb095bb 0x85259dc16d1675)) (q (w 0x15245d542158be2 0x2eae6f788e48a93 0x17425d8c44f0875 0x1642844c5f889e) (w 0x24dc72d89249a77 0x12741ca8bfa9b2b 0x230a244ca210912 0x2fee1c288cf178e))))) (q (q (q (q (w 0x5540948b6b1981 0x2f540138c8096d7 0x31860828c609903 0x36be4928c9911c1) (w 0x2a622e7c5cf0ad5 0x20da667c701199e 0x1b341944def820a 0x1546738e689cb7)) (q (w 0x34ea734c15b02be 0x16843104d3b8012 0x39e631485cc9cef 0x39b273dc7550ba1) (w 0x41441f4e7d99ce 0x324e22e8c929cff 0x2ed4740c3a511fd 0x41447f4e83896e))) (q (q (w 0xa840c74e85906a 0x22b626588ac9d0f 0x328a744c4cb11f1 0x2e7460445878b0e) (w 0x2e7638f876d0652 0x2aea745c4c51791 0x80459c4e8d95d2 0x24dc26588f29d1f)) (q (w 0x3a4e45688bc9d23 0x219274ac519120d 0x1c942c74e978c92 0x130422e839d0c62) (w 0xfb44d04725897e 0x3a6e2b087249d33 0x3a7672b8305102d 0x201a5b1c17516c5)))) (q (q (q (w 0x96c5844e9f82e6 0x2a5c67b866b17fe 0x19aa54bc2a30ade 0xa8c590856b169e) (w 0xa8c4b58ad2969f 0x185254bca9712d7 0x3512750c3ff07fa 0x24e445c88170696)) (q (w 0x3a964ab872f1d47 0x58c5bd8ac70e99 0x3aa61508ac29d4f 0x3a9454b89491d39) (w 0x58c5b1815e9d3b 0x1432755ca131d4b 0x240c288811b1d42 0x2c9c5988af51072))) (q (q (w 0x20e456787f49d43 0x24e4750816d02ea 0x2742750cea90e9a 0x315c3e84ead82f6) (w 0x2bd46a78d431716 0x240c6498c2a9d5f 0x2cc42b085111072 0x24944968af5164e)) (q (w 0x39441788eaa9927 0x33fc49a860d1926 0x2b0a649cea11272 0x24d474884bf17f2) (w 0x13143ea87b119fe 0x3a6c4994bf99926 0x24b422e8c2c9ca3 0x24d4748860d097e)))))) (q (q (q (q (q (w 0x13145fc892519fe 0x33dc6754bf99926 0x2a5c5fc4c2d8322 0x58c5bb832a952f) (w 0x219475781f917f3 0x19dc290851d0b46 0x249467f834b0d3e 0xbfc43188cd1272)) (q (w 0x22e472b8dcb0606 0x255c3e587c10026 0x324e54b86b50d9a 0x12fa175c2f105d5) (w 0x132c2fc84c11caa 0x2a5c6498e55898a 0x3a6e0478b0e9927 0x1f42750ca251d49))) (q (q (w 0x2194115822517f2 0x148428e86770d3a 0x1f043e586cd05fe 0x255c35a8e570f9a) (w 0x33fc49288cd10c6 0x89649c834b126a 0x6ee28b81bb0e55 0x89654b82251171)) (q (w 0x2fe617780c91829 0x24d44b4860d1259 0xe745fc81ad124a 0x132c2fc84bf0982) (w 0x2a5c6498225098a 0xffc08e8874844b 0x22043a683c31c4a 0x99413181191d5e)))) (q (q (q (w 0xdfc28888391206 0x2c9c5988bcf189e 0x2334431862315ea 0x1cbc1a589151226) (w 0x22e435a86cd12ae 0x21d6567874c823b 0xb4c0098ea70239 0x21c03280ae823b)) (q (w 0x1d343098a7502fa 0x20e448182610232 0x2cc45e785110892 0x21e57a895f164e) (w 0x21c0ba8e9b0fe9 0x3a7449c88b9023a 0x29d2043c225152e 0x6c44b241199d36))) (q (q (w 0x16344c1822b0822 0x19bc339864f0d42 0x150439787cb0f1a 0x4c57d89570fae) (w 0xd2c49284d509a2 0x162208ec5171172 0x1e3433786a10b82 0x255c3eb85410f96)) (q (w 0x474306892d15f6 0x22e4481834b0a2e 0x11f41ce8939124a 0x17e425f84c108ba) (w 0x89404384c50996 0x1a942864087952e 0x15ac02f8b131ad2 0x476590833b0682))))) (q (q (q (q (w 0x6c619e83651bbd 0x472112c08f02fd 0x82c6ef411d8546 0x2408e41b18362) (w 0x15c632817e823b 0x193e0b0815b010a 0x632337c7050679 0x1a9619e833b0542)) (q (w 0x1c1609081130ebd 0x193c0434a97824a 0x19bc1a18dfa9643 0x4c58e8e050fea) (w 0x24540d8830b0012 0x1d32043cb21010e 0x1d32043c0871d52 0x21c337c1250242))) (q (q (w 0x2c7631189b2810f 0x376c0a683690019 0x33401b803917c6 0x132c25f85f8801b) (w 0x48c4f14b21898a 0x1fd45498dcc97f3 0x104c4b98513159e 0x2334431895f15ea)) (q (w 0x240c4ab872f1226 0x5dc704883898cb 0x324e4a4815b1c0a 0x143467fc05902c1) (w 0x2bd463285111b9b 0x2445c80131926 0xae462b4c93810e 0x3824099874506fe)))) (q (q (q (w 0x25cc26884d50692 0x218c0888c651072 0x1b943978913119a 0x40c4818dd912ae) (w 0x324c09388b90026 0xc1418d4133810e 0x30140bb87f5102e 0x5ec40b42b982b6)) (q (w 0x38246a28a9318cb 0x56c15c88390692 0xae645c89570e5e 0x324e091810f12e5) (w 0x31c6eccb2115ea 0x4c099874d0572 0x289443a4087810e 0x5b40ba88390fea))) (q (q (w 0xba2043c08702c6 0x6341a041338616 0x142a6edc18f0573 0x5cc3fe4ddf8a62) (w 0x1d3c7484dfb82da 0x254c4af8757098a 0x27ac04788e114ea 0x4d2702c08702c2)) (q (w 0x38246af86e50142 0x3a6c3fa834912ae 0x25cc1a48625102e 0x49c45c88391206) (w 0x28608181250222 0x1d3406381211bb1 0x2860438e050142 0x31544ac834710c9)))))))) (q (q (q (q (q (q (q (w 0x255c39783051a8a 0x301e1a18c06826b 0x58c0b68ea11071 0x284a043c0870142) (w 0x1a941a1837f05e2 0x2863bb89570e5e 0x1dc457a8e8b09f5 0x3cc18e4dd992a6)) (q (w 0xbbc06581bf0596 0xa942408ba1140a 0x21e04389369743 0x1dda702c11d169d) (w 0x35aa74ec121024a 0x132c65988d502ae 0x24302895d15ea 0x12b4302882a82af))) (q (q (w 0x20d4416883b0996 0x5ec3274d6b8a32 0x235c22787ef02b6 0x23a4265895f0c0a) (w 0x38140ab8a891ad6 0x144255815082af 0xcf419d82c70cce 0x38f428883670d5a)) (q (w 0x1464ab877915ea 0x2b3c0288605010d 0x38140ab87d31966 0xe944714051810e) (w 0x181c6c9887c9c7b 0x14440687ef060a 0x21c0ab8acf0fa6 0xe4424d8cde80a3)))) (q (q (q (w 0x25ac38081578916 0x240b089e7012a 0x18c2028c051012b 0x2b266fc1870312) (w 0x3aa44f14037806e 0x3a9e23387a09d43 0x21a028c0511d41 0x1460288eab8c0e)) (q (w 0x19dc18185a31d5d 0x1f0c3228af3189e 0x3ac64ab872f0fae 0x2ed425b8e3d124d) (w 0x20ac3e988089c7b 0x3ad600489b29d67 0x3ad20abc1571531 0x1f4c40a4eb580a2))) (q (q (w 0x306e1818c1a9d6f 0x207275ac9e71d69 0x234c54481350fa6 0x132c45f8eb990de) (w 0x387a75dc5150a26 0x1aba70fcac1159e 0xd0c1338adf1baa 0x21470e85dd12f6)) (q (w 0x9fc70f816100ea 0x2475d8d690c0a 0x2cc43ea879b0ad6 0x1ad43848af50a22) (w 0x17e426589530eae 0x41c39e4dd58026 0x2ce470583ed16e2 0x35a4302827f11ba))))) (q (q (q (q (w 0x232445a89230402 0x10c0048dd510b6 0x254c3b387570ad6 0x144c3eb87c31b96) (w 0x17e42658af50a2a 0x13dc53e40438026 0x8042ee8b390686 0xbfc62b44f78a22)) (q (w 0xd0c53ecbb30fa2 0x1e0c59186ad0e8a 0x18145618a991156 0x21c4548849117e) (w 0x2cc44a9877d0026 0x14443eb87c31b96 0x375657a85150a26 0x387628a85131d71))) (q (q (w 0x232c41b81351d6d 0x2b0c13f84f710be 0x146428a8dd51c3a 0x1e6c5988af50a26) (w 0x375602880130faa 0x22ac57c854d0871 0x254c3ab88b70c0a 0x27f43e98e369c3b)) (q (w 0x387e10085dd1326 0x387c71bceb7106d 0x387e4a987711ae2 0x35c47598af91c6d) (w 0x38da759c9530ee2 0x387c3028eb309ee 0x9fc1ce8e1d1ae2 0x2c8456184c108ba)))) (q (q (q (w 0x3ad402184c509b2 0x1e6c4a98771010e 0x387602880130faa 0x24ac561827f09ed) (w 0x2bd46ea88b51246 0x3ad40218e1d1662 0x4c3ea879b010e 0x10e043860700a2)) (q (w 0x10e0218601010d 0x18c461583c50e25 0x254c3b38467178e 0x2a6227bc7d70f66) (w 0x17e4389c9430c0a 0x156c289851509ee 0x255c3bc82d30aae 0x158405988a91162))) (q (q (w 0x13de04388b5116e 0x13dc26287251d25 0x212c3eb87b30f1a 0x22ec45a88b70ac2) (w 0x207c09a87fc89ef 0x58404e8c0502f6 0x1464289860502b6 0x255c3bc85570a2a)) (q (w 0x13dc4a9876717f6 0x4d602880870086 0xeb408483f109fd 0xf144e6873f0d6e) (w 0x2cc5da8bc7003a 0x1cb449389fb1246 0x17e45fd813510b6 0x13dc4a987710ece)))))) (q (q (q (q (q (w 0x1f046e5855b0086 0x1de42ab85150a26 0x278a09ac05112ae 0x21c02181350e26) (w 0x190209ac0511caa 0xeb64f182a51286 0x180409a856b0086 0x10e0438607010e)) (q (w 0x29f209acba113c5 0x12341a18e0b0e8a 0x181453986af11ae 0x8042b085c90bc6) (w 0x24043cd85110826 0x18043ea8af512be 0x23ec4628eb11212 0x22bc47f88fd10aa))) (q (q (w 0x4a27bc4cb120a 0x17e427b87258c0e 0xc1c17444f7810e 0x14402184f68e7f) (w 0x26cc389808694fb 0x1c4e0288a7d1d56 0x315c75787431b91 0x2f3c28e8c4f04ca)) (q (w 0x1cbc265895f15ea 0x1d0e4a9876712ae 0x19dc2de83750b0d 0x1abc32185e31c36) (w 0x1f0426583430d5a 0x8043ea879b12ae 0xc0c1318c4c8b0f 0x1f442ee832b05fe)))) (q (q (q (w 0x240410085871766 0x14443a189090c02 0x231435a8af50d9a 0x188c457885511f6) (w 0xf142c64a7d8996 0x215446288651c22 0x17e453e87249743 0x2e82392c8ff05a6)) (q (w 0x98c1328881048e 0x2f3c627851d06fe 0x255c39788fb0696 0x1ad436687d70f1a) (w 0x29f657a895f0826 0x2e864ab872f1801 0x6b42ee83751945 0x80417482ed04fe))) (q (q (w 0x24045d08bb385e2 0x144453e89090c02 0x23fc31182d315ea 0x19cc6a1869e94fb) (w 0x2f3c627837f18ae 0x255c3e5872f0696 0x2b3c3f74bcf89aa 0x2ecc1a18d931936)) (q (w 0x9fc3c189010bba 0x21c23b8ac30c02 0x215c5908bcf1212 0x4c53e84c5140a) (w 0x22bc42a88fb118a 0x4d23c1c0870e4a 0x1c4c392878313ce 0x10e04380510086))))) (q (q (q (q (w 0x1a9402f80090a11 0x30f435240519416 0x233c4338bf4826b 0x3aba284c6451522) (w 0x18bc1e688cf10ce 0x1ecc4af85090cee 0x98c3e08dcb0fae 0xdfc17f87d104ca)) (q (w 0x24ca284c9570e5e 0x1424495893d0f42 0xcf41a0834304fe 0x143422e83fd00be) (w 0x1f5c28887b30a16 0x10c750801315ea 0x21c30080870c0e 0x1a7c51c87d08a13))) (q (q (w 0x23ac6798c4f0686 0x3a2402888511186 0x1f2c39784d50996 0x15c0b0464592ae) (w 0x238a389c33d0d4b 0x18bc467886717ea 0x397c02f834104fe 0x15dc285850d08ba)) (q (w 0x1f2c34f869d0a22 0xdfc17887d70f66 0x24f23d0c9570e5e 0x19cc3d0892b1ca2) (w 0x1f441bf826304ca 0x3aa475087130686 0x1cbc3c687b30c8a 0x10c00989570fae)))) (q (q (q (w 0x30aa322c509098a 0x1f342b08511174a 0x23bc47a8cf311e2 0x279c4f147a19d12) (w 0x4d41a187a113c2 0x132c26280430c8a 0x142604386010a12 0x2062322c18f0885)) (q (w 0x191201bc7f7006e 0x142c2868b0119fe 0x10c2848af50a22 0x23c23d0c0870c02) (w 0x1d6c05f85610c02 0xdfc33982ff18a2 0x255c3eb872f0f66 0x23d447583430fa2))) (q (q (w 0x13c402888ef10a2 0x18ba028c4d10996 0xdfc17886730e62 0x255c39787130686) (w 0x1be2389c7d70f66 0x6c4294830b0072 0x144448c8c4b1c9e 0x14444ae87130a62)) (q (w 0x143c286845d093a 0xda37cc605098a 0x6c43178a730c32 0x142c4dc845d08ea) (w 0xdc28084be806f 0xdfc13082670ce6 0xd041a1827f0fa2 0x16402f8053067a))))))) (q (q (q (q (q (q (w 0x1f5c39787b30df2 0x4c0288ea112ae 0x10c3d084c509b2 0x21c30380870a12) (w 0x307c6278a38806f 0x14642d88b51256 0x31aa029c9431365 0x14c2854501858e)) (q (w 0xdc0218af50a22 0x13144f089b28a13 0xdc28484cb0bf2 0xde04386070086) (w 0xf5e1eb83db01fd 0x142284cb4f1859 0x1461c285f9074a 0x337442687431155))) (q (q (w 0x6043a14619870a 0x18641fe89ab1096 0x12cc1c283c500a2 0x1cbc3e087671b96) (w 0x255c4a98af512be 0x4c2fc84cb09e2 0x120c23e85091d56 0x188c285850d08ba)) (q (w 0x309a028c043006e 0x142419d84830f56 0x14f42fc45098546 0x186657a84c50996) (w 0x144402180370a12 0x345c08e405180a2 0xa8c56a86010886 0x63c1758ba0823b)))) (q (q (q (w 0x17e42658dcd0316 0x474285848308fa 0x21c021803700a2 0xbac288861885d7) (w 0xdc0288087023a 0xde04386070086 0x25fa021c12717f1 0x4944f14051843e)) (q (w 0xdc0908037023b 0x21c6b584f685d7 0x18140ab44f785d6 0x21c57a84f70a13) (w 0x13dc08889e289ef 0xfb446e44f7806e 0x132c28485f88c33 0x13de175808709ee))) (q (q (w 0x314303886d17dd 0x1be66ce87ee8a13 0xdc27b8509010d 0xbc465c82e489ef) (w 0x1cbc390837f04fe 0x212c3af89570692 0xb960818127022a 0x1cb410085870f9d)) (q (w 0xda2c3c77f1096 0x48c17584f705ca 0x472172c4f7006e 0xb9401b8af1018e) (w 0x444544411d8ad6 0x3a3c41b42eb9356 0x13de13f81111582 0x15ac17585871ad2))))) (q (q (q (q (w 0x146428881031662 0x132c009872515ea 0x25b470d42eb8bf2 0x314063863f0c86) (w 0x181c2fc856b05d6 0x4741728037010e 0xeb427b8ac285d7 0x1464009856b0206)) (q (w 0xbac01b81031bb2 0x181c08e82e50f06 0x314671411d810e 0xdc021811c85cb) (w 0x1f7a01bc0870c02 0xda08ec17502e6 0x5b438242eb966a 0x58c5bc43ad824a))) (q (q (w 0x161e300877e89ef 0x58c27b8ac713c5 0x1d7a31fc03705d6 0x13dc08a870582da) (w 0x1c4e2b08cf489ef 0x43c0af808f0dc1 0xdc17581631d4a 0x2ccc5d540378c7e)) (q (w 0xbac04a8ce885d7 0x222c3bb87d90eaa 0x25470242eb806e 0x39cc2278e98812b) (w 0x18144988a4711ca 0x99c17580950c02 0x1ddc48380870ff2 0x58204ac0371116)))) (q (q (q (w 0x1ddc04a82eb810a 0x2560438607006e 0x99c1278601148d 0x376463d463f9116) (w 0x5e441e8519020a 0x3aa445e863f0ff2 0x2cd404386b50e12 0x58403a815b120e)) (q (w 0x25404d8037012a 0x10f41e38afc8137 0x1d5c2898bb100f6 0x21ac4a9895d12be) (w 0xdc49480b31236 0x23c47287f9089e 0x58403a809b13d6 0x2cd401b8907012a))) (q (q (w 0x26e3528a0a812b 0x1f4413382eb0ff1 0x222c3bb809b0686 0x20f41fe827c878f) (w 0x18fc704893f1ce6 0x222c3fc8267013e 0x1cbc38482eb117a 0x21c1e389570d6a)) (q (w 0xdc3bb8095166a 0x2bd21e3c0870c0e 0x23dc6598e0b1b7a 0x1c021fec91b11a2) (w 0x99436283fd08fe 0x23947048c5504c6 0x5ec048883d1036 0x1c2431f87f902f2)))))) (q (q (q (q (q (w 0x22f44ab86b50e5e 0x246c43580871d52 0x1d404a89f1166a 0xdc44583c702c2) (w 0x2459a80a087fb 0x17444f085f88143 0x254c4af8757098a 0x1d404a8b350142)) (q (w 0x23c3fc844f1252 0xff44f588e502c2 0xca204ac037078e 0x1cdc393837f1746) (w 0xf1e13f8b6c8143 0x209a1feccf708d1 0x2ac231fc34b06b6 0x1c8600289790916))) (q (q (w 0x2cca392c0051901 0x12043204743824e 0x2a1c18e475f854a 0x1e8615084428f07) (w 0x107c5bf486d8256 0x11fc6a6497f872a 0x10c54c81610a1a 0x28e61ec83c09367)) (q (w 0x159e2b38ba70321 0x276a539c47f14e1 0x276e66082a3024a 0x1c253ec9f113c5) (w 0x6dc4c04071809e 0x2c86094815a9523 0x24925a7c2831301 0x115a5bcc8a11522)))) (q (q (q (w 0x371c19544578906 0x2ae09380aa974b 0x2842443cb79110d 0x2de60d481a3062a) (w 0x130230fc61f0d65 0x30c06945958b2a 0x2eae04c81608d67 0x24cc4738add1211)) (q (w 0x2f3e73f89089767 0x2be2200c41d0801 0x113c4cf4bef88ba 0x31c41e04bf58fe6) (w 0x5845fdc4c117f3 0x2fd657c8bf49803 0x237c69082011945 0x58c2ac4c2d80c6))) (q (q (w 0x5d43f54c3d80c6 0x31ae0ba87ee989b 0x255263dc1750fe5 0x5cc40a4c8180c6) (w 0x124c2f386509973 0x1a840ed88631226 0xd2c15d8c1d0e56 0x1ce41f684f91876)) (q (w 0x271c3bc876d0f02 0x194603185570ef6 0x1dee0318dc51735 0x1fac31282670329) (w 0x23640bb81791012 0x656031834b1182 0x2b3c0578c71109d 0x14dc211842b15be))))) (q (q (q (q (w 0x281429d8bdb15d2 0xe4429b462584c2 0x18946c448c1871e 0x14ec3118511032a) (w 0x18c303801311ae 0x180c3128c2c832b 0x6540b18c4d1cde 0x18c50286070026)) (q (w 0x99c57c87f2832b 0x80437f4b9b97ea 0x11745cd89010fde 0x14ec2888179097e) (w 0xd2c3038013032a 0x2e4c27c4bf580c6 0xfb41008b6d0b9a 0x18c50b876d0e3e))) (q (q (w 0x2e4e638809c8e3f 0x2e6e0318b9b0025 0x9845cd8bfb015d 0x2e6e30186071b12) (w 0x1fbc5678c7310ad 0x2e6c48082010dfe 0x14dc22e84230856 0x2fd45ed8ae9097e)) (q (w 0x2814460853b0a22 0xd2c3038013032a 0x37b467846ff80c6 0xbc4321868b187e) (w 0x1cbc3e5837d0d3e 0x98413a827312ae 0x2054530877e9737 0x2be463d8173159e)))) (q (q (q (w 0x14ec28884bf08ba 0x65637f8195140a 0x2e6e031834b1735 0x2e6c057860317f1) (w 0x127429b84230856 0x31ac25f8e6f0982 0x144437f8163032a 0x2be50288c10a76)) (q (w 0x113c03e87530ab1 0x223425f419580c6 0x57c0888b928dff 0x22360b1875382b6) (w 0x2ba3a9c1770ea5 0x2fbc25f40af8c02 0x144449988e71727 0x2be30080af1212))) (q (q (w 0x174e03181b70ba5 0x112c22682bb1105 0x257439c89c7092a 0x1ad43ea85411662) (w 0x25545d94b9b80c6 0x2fd62d98c3692ab 0x1a7a5fdc34b0ef5 0x24b25a2c329168a)) (q (w 0x31ca5c9c8e11726 0x2e4a09cc3c10272 0x2bc4818b938a22 0x13045fc8158985b) (w 0x40c18f8ea302ee 0x18c35a87390ef6 0x230430489370696 0x30b405785110a76))))))))) (q (q (q (q (q (q (q (q (w 0x1dfa3bdc0af1206 0x2bc5c94bf9810a 0x190c55e4b938c12 0x18c3ea89c70d3e) (w 0x127429b83970696 0x2e4c4608511097e 0x13023bdc0af0ef6 0x2af209ccc010272)) (q (w 0x164c31c4abd9a72 0x25722c9c4bb0d0e 0x1dec4814b9380c6 0x2be0578939015e) (w 0x1dee0bb8b7717f5 0x13bc29d8bfb8a22 0x30b605788c10946 0x30b661686031205))) (q (q (w 0x24b43118e290ca1 0x1ce417b874a8ca3 0x240a639c7811877 0x139430188e10ca2) (w 0x14443048c2d0cda 0x63a328c0af098a 0x56431d80850112 0x2d1434f81030c86)) (q (w 0x269c4e3816318d6 0x1dec1a587d515ea 0x13142b58abb0902 0x13ba3bdc06309de) (w 0x240a5a2c4a317f6 0x14443bd8b450c02 0x2bc25188c10a76 0x1b341e3477b8ca2)))) (q (q (q (w 0x190c3c080130c76 0x5cc1d785570c0e 0x237c47083af8696 0x2be21e3c0631012) (w 0x205432187758eea 0xd2c0318b3d0a82 0x19442b583c70ad6 0x2bc262877b09ca)) (q (w 0xebc48143c78a22 0x14441e3880d1202 0x2bc3bd84e5098a 0xebe03186510ad6) (w 0x22021e3cb3d1019 0x2894737465185ee 0x2cc43008e28968b 0x1dec1d784e5098a))) (q (q (w 0x131428883c7015e 0x18c057877b09ca 0x56c0818954875f 0x24e21e3c06302ee) (w 0x144427783c70c02 0x2bc25188c10a76 0x2cf440e43c7875e 0x131428883c709ca)) (q (w 0x2be03180af075e 0x18c57c8c09106d 0xebe03187d50ede 0xf1e3108aaf0d55) (w 0x30040978de70981 0x1c3c29c838f0ef7 0xc7c50286030ad6 0x24c4592881492ab))))) (q (q (q (q (w 0x18c4a98af90efa 0x38bc59e8808955f 0x1dbc27d81030fa6 0x18c28888d70faa) (w 0x2fee2888aae964b 0x18c4068aa31679 0x2fec57c8cb89547 0x1fca5fdc5111546)) (q (w 0x113c1db815917f2 0x13ec2ac8be30206 0x2be43b7877d1222 0x18c28887d512a6) (w 0x5dc73787529803 0x98c1a288648ea7 0x1344225837f0b1a 0x156417c81b71722))) (q (q (w 0x241c47f88970aae 0x36fc1ce8c0110aa 0x1ce44a9877d0a22 0x18c3eb878d0d6a) (w 0x5641db8bf8985b 0x24440818be318f6 0x18c2888af909f6 0x9941318ac897f3)) (q (w 0x328c16d808100fe 0x80417c81b70ba6 0x241c48088ff112e 0x1c746168bf911f6) (w 0x36fc3ea86b50ede 0x2fec0bb84c10ea6 0x180c25f845d164a 0x1444303801312aa)))) (q (q (q (w 0x1d4e0318a05015e 0x18c4a9877d1c89 0x12fc22e83ae92ab 0x20ba592c90311c2) (w 0x35c44154c2d82da 0x14445924ce391ae 0x1f4c7224b258ea6 0x2144274ce980c6)) (q (w 0x20245738159076e 0x33a40b18c4d02e6 0x1dbc3be84fb0206 0x236c5f187d512a6) (w 0x33a603185350a22 0x1f54600876f17f1 0x2fec0bb84c100c6 0x1d4c50280af19d2))) (q (q (w 0x240c25f845d164a 0x33407d47538ea6 0x21fe1c7887e964b 0x21fc18f8a050ef5) (w 0x2c25fcc7530c12 0x4040a2894704f2 0xe4737899b0c1a 0x18047228a7502ee)) (q (w 0x25744a984490efa 0x4e40318a050a22 0x5165fc87530c12 0x20024a3c6090271) (w 0xf6c1db813b01f6 0x223456784c102b6 0x28140b9860d02c6 0x1d4c0a28bf9128e)))))) (q (q (q (q (q (w 0x195c2ca86868277 0xc7c43f8a050ef6 0x2f8a0a2c0af0276 0x1a1c69c81451952) (w 0x4ee057813b0cae 0xebc22e8603199d 0x14442628af51c1e 0x516031813b063e)) (q (w 0x18040a286d1105d 0x18c09d84c50a22 0xebe1388808828b 0x165657c845d1a15) (w 0x2bd44a78cb9075e 0x1b460318511098a 0x236c5068bef1221 0x14d428886d10ea7))) (q (q (w 0x1b460a2813b015e 0x1b4447e894f1545 0x14440a285350c02 0x20e20a2c13b015e) (w 0x18c57a86d182da 0x223626285110ef7 0x38a24a3c13b028a 0x13143a98af5129e)) (q (w 0x38a457a475380c6 0x253a4cdc063098a 0x4ec288899b122a 0x2bc4a38535028a) (w 0x251e61f8382828b 0x266e2d986071cb9 0x12041e382a90d0a 0x15ac4f686390586)))) (q (q (q (w 0x195c64d831f0c06 0x14e42148423015e 0xaa609d81450946 0x1de4366871f1749) (w 0x155a1e3c2010f02 0x24b2342c0631c52 0x42c67143c7878e 0x18e422e8c0909f2)) (q (w 0xf1c00986110ad6 0xaa434287790eda 0x326c1a184e5098a 0x4ec0a286570946) (w 0x42e0318511015e 0x266a154c1051739 0xbc4691831f0c06 0x1ce43a582f7112e))) (q (q (w 0x20bc0b385570f02 0x326c1a18511098a 0x203405786570946 0x18c09d814509ca) (w 0x42e08583c79206 0xd0c27c8d410ee5 0x273c22e82f107da 0x283450889111022)) (q (w 0x42c5f188fd11b6 0x138427280af0a22 0x42e031813b028a 0x1de441c80630551) (w 0x195c26286010d0a 0x326c1e3834309ca 0x2bc08586570946 0xaa609d81450a22))))) (q (q (q (q (w 0xaa429a86010d71 0x128c0a284e10216 0x1f42057c0af0276 0xa8c50a410b80c6) (w 0x358c473413b9626 0x2b4c553896a828b 0x12ec2cc8e8c8553 0x12ee4ed89e2878f)) (q (w 0x1c7e3f881b70fcd 0x2f5a3b9c09300c1 0x38bc1d747d194c6 0x2bd47458af89337) (w 0x18c45588b7141b 0x2a8e4be8aca942b 0x266a553c1cb15a5 0x117428887d317f6))) (q (q (w 0x1f543b784fb0206 0x14ec2888abb08ba 0x18c301856b15d2 0x2bd47458afa973b) (w 0x22ac45b83ed00c6 0x3a7c27286fe974b 0x22dc1f68511174a 0x2e7405788bf1156)) (q (w 0x2b7c0bc86248dff 0x20241d78caf098a 0xebe03185111126 0x2e6c269822d1775) (w 0x24cc48788150d36 0x36fc57c89c70796 0x18c3ea8af512ba 0x12fa312c66d0c46)))) (q (q (q (w 0x18c312845d151e 0x102c3038511075e 0x180c2b58ae90a6e 0x1bfc29d81130fa6) (w 0xa8c35143af973a 0xeba09cc1390c4b 0x23040898139166a 0x180c2b58b9d0dfe)) (q (w 0x8b438641398a76 0x2cb434f82950b4a 0x19ac32182af0cf2 0xb7c13f80b70c76) (w 0x271c3e086c71302 0x255c3eb82f9036e 0x21f409d88970faa 0x188c28889070c0e))) (q (q (w 0x242442a88fb15d2 0x4ee03188ff115e 0x135c26982bb1b75 0x203464b8caf167a) (w 0x18c42a88fb118a 0xebe08987d2852b 0x255c4e3872f052a 0xa5603188af0faa)) (q (w 0x1a0419c822f0c41 0x2fd4715846906c6 0x225c1518b130d46 0x10a4303887d052a) (w 0x31bc29b840b0846 0x4e448488af0276 0x1444301856b15d2 0x57209cc53b015e))))))) (q (q (q (q (q (q (w 0xd8c0a18341172a 0xf1c31b8b89027a 0x14ec09c88b90c22 0xebc277413b815e) (w 0x230409d84a3052b 0x2bc29d81391172 0x5cc56788008277 0x2d744cd8aaf023a)) (q (w 0x11742408295075e 0x230409d8ae91576 0x14ec05785111172 0x44c3b9413b8272) (w 0x45c0c68338852b 0xf1e53187d112fa 0x1de450b8cf51259 0x5240fb81630aae))) (q (q (w 0x157c0c8811b067a 0x31b208dc063098a 0x1444470811b022e 0x208c21584e517e6) (w 0x22e425f8ba90af6 0x2bc09c853b0276 0x45c31b8b88822f 0x2bc09c853b1172)) (q (w 0x344c0e282e6822f 0x4f40ad411b8546 0x14ec08b82e78286 0x9341788e26822f) (w 0x1e0439c87090706 0x34742d78a75187a 0xec4be81f70416 0xcf40b1827b1526)))) (q (q (q (w 0xebc0ad81790676 0x31bc03180130226 0xe5c28888b90077 0x18c4d446a396ba) (w 0x2b3c5498a75023a 0x5745ca834112fa 0xd0c0318013075e 0x4f40a18b5d06c6)) (q (w 0x1a8e28888b90d46 0x7dc03a8707049d 0x5e419e8a9302c2 0x44c0a4806302c6) (w 0x144401d80050026 0x1314637842b072e 0x56a01dc06309ca 0xb9c01d41498286))) (q (q (w 0x2ba429b88b90d46 0x4ec4608611022e 0x240c09c853b015e 0x44c0b0403b8272) (w 0x4ee0898a82822f 0x632173c97d0681 0x83c14a46a3841e 0x25f44e882b8852b)) (q (w 0x4ec1e382950286 0x14dc21584010226 0x2bc45c856b15d2 0x185429d81390076) (w 0x180401dc1390076 0xa5674f8d288273 0x4e605781391171 0xae624e84a3097d))))) (q (q (q (q (w 0x45a1e3c2f915a1 0x176c335440198e2 0x1bfe19d834106be 0x18dc2f08401166d) (w 0xebc27784bf0dfe 0x10a420e82b90226 0x4e429d82b90a6e 0x309a200c03b1182)) (q (w 0x22e237fc49d094e 0x1c3605787078c02 0x52608981490679 0x1dce49281b71141) (w 0x7dc08b807504a6 0x1ad438480130292 0x183429d860100c6 0x52601d86090272))) (q (q (w 0x129c5f98aeb1a31 0x4f456a47d1893a 0xaa431285db12e2 0x18240a4860d0a76) (w 0xee09c803b0802 0x11ba09cc16d1429 0x117409c88270a6a 0x144445e8af9052a)) (q (w 0x4e645588b71166 0x4f645b856b0ee9 0x201c3c083431875 0x128c27285571936) (w 0x209c0b68511098a 0x2d4445c414980c6 0x52632b888f0292 0x14d45f188231655)))) (q (q (q (w 0x4e432b813d0292 0x22bc459803b0a22 0x4e638680af1156 0x165209ec0630fad) (w 0x18c5c841498a22 0x11745b2877a8803 0x11be288892d15f2 0x1f543b78b7715b9)) (q (w 0x20da29dc0630a22 0x58c29d862582da 0x238423789028a77 0x180c450446f8c06) (w 0x98473b83c68eeb 0x34847078b910fae 0x18c472889311ba 0x21f60318a0c8faf))) (q (q (w 0x1fc05b84d10e79 0xb7c2d185570102 0xf1c3be82511302 0x1ccc39b89510e2a) (w 0xbe40db83830e5e 0x2c143bf473380c6 0x2e540aa8089010a 0x7cc0cf8aef0162)) (q (w 0x99c31082230fe6 0x102c288873304c2 0x4c21584290846 0x24c4031890f10be) (w 0x14ec288887d1246 0x21458286449183 0x2bbc51b8b950112 0x88c3f781f3033e)))))) (q (q (q (q (q (w 0x1ccc13082670c42 0x20bc48388ff02da 0x4e446088fb10aa 0x4c3eb8dbf0816) (w 0x108c214887f0c0e 0xec2b5870f0a72 0x2156031846f0a22 0x209444f816d10f9)) (q (w 0x4c3eb8855112e 0x10a421185110c0e 0x11bc2b5870f0a72 0x24b2237c0630076) (w 0x30b23ebc90310fa 0x11bc47087d70a76 0x31c4577446f8a22 0x14ee26083c10046))) (q (q (w 0x2a4c29d84c50ef5 0x2334492873304c2 0x144449b891310c6 0x228443f88e10816) (w 0x183429c80130c02 0x18c23786090572 0x14ec30086d08a77 0x180c470446f88de)) (q (w 0x2be43a984088a77 0x14ec3018903125a 0x2f8c1da85350a22 0xec2378367139e) (w 0x37a41bf44098272 0x994131872f0e3a 0x34845c889570d6a 0x236442688e51bfe)))) (q (q (q (w 0x1ed43f8453b80c6 0x1e0439c871d1456 0xcec0bc827f1c66 0x144408983af02b6) (w 0xbe4009803b06ce 0x24c235ac60700c6 0x14ec35a8907141a 0x2bc28886070026)) (q (w 0x102423781310d26 0x102603181390076 0x238448181491259 0xd9c4e785350812) (w 0x52601d846f0272 0x225c4498595113d 0x273c29a85110292 0xec237813906ce))) (q (q (w 0x1c0c5ea81168293 0x44c19e833b166e 0x11bc09c814906ce 0x11bc09c8d4b0076) (w 0x10260318af68293 0x8960ad822502c1 0x8920f4c1e903d9 0x1c3c64e8abd09ca)) (q (w 0x4e430386110ad6 0xec0a4887f0cae 0x664044817e83db 0x584327815b0fc6) (w 0x31bc64e8c9b06ca 0x195c5ed82b913da 0xec0a4813916f2 0x14ee25187d088df))))) (q (q (q (q (w 0x2142cac0890331 0x348c13c81ef015a 0x165213cc5911242 0x32743f181610c9e) (w 0x2de40bf827913da 0x195c64d836506c2 0x2a4c0b589dc8b2b 0x1a1c0b5c4c500c6)) (q (w 0x4c32b859104f2 0x56a13cc0630c2a 0x18542ca8279193a 0x7b42888d1b08de) (w 0x326c1b283610686 0x14e421584230cae 0xec0a481390a76 0x27b470a8c9a83db))) (q (q (w 0x195c09c856b0572 0x392213cc03b0292 0x326c1b2846f9242 0xc4413c8593093a) (w 0x139469c89d315d6 0x52432b813903da 0x22417341ed8076 0x2c4577808502aa)) (q (w 0x14440f9816b02ab 0x4a13cc42b0846 0x554031834302d6 0x176c13c8d2303de) (w 0x4c288860103d2 0x10ac21183430c1a 0x248457584e50a72 0xae464d836106ca)))) (q (q (q (w 0x7b423981390c12 0x18c0a4803b0cae 0x208c65486868027 0x195c1b389cf02ab) (w 0xd9c4e78be30a6a 0xec09c81490026 0x5b443e88aa8027 0x22dc45788270a22)) (q (w 0x180c01b4139815e 0xa520a4c0630dfa 0x22e445e814909c6 0x1444459813917c6) (w 0x526009803b015e 0x85c2348a8b1569 0x1eac622897100b6 0x5ae3038bdb1626))) (q (q (w 0x7b6622805b12e1 0x4c0a48aa70975 0x1eac0f689e284f3 0x15ac30a8b13149e) (w 0x5240b582a304f2 0x166454c41498026 0x24240875f0ace 0x5260098149000a)) (q (w 0x13ba0b5c0af0e0e 0xaa4174802514ae 0x9e61518ad312d6 0x9e214ac3650fb5) (w 0x1bfc43f86090c1a 0x526009816b0292 0x5241b381131889 0x52601d801302d6)))))))) (q (q (q (q (q (q (w 0x4e429a815517c5 0x22cc01d81490cae 0x2482057c70d015e 0x7b41b083650236) (w 0x12043ce8aa70322 0xba208dc657184e 0x46c2b582951a26 0x524057879d0546)) (q (w 0x3252009c03b0026 0xee00984bf0572 0x156a057c0630965 0x18c2ab411b80c6) (w 0x52603184fc8273 0x13e20aac06309f5 0x18c2ac416b80c6 0x9e6031855483db))) (q (q (w 0x12e2154c063096d 0x18c25a42e780c6 0x12d603184fe8967 0x10f221dc0630875) (w 0x18c21f443d80c6 0x12de03189fe887f 0x277225cc06315e9 0x18c57944bb80c6)) (q (w 0x13ee0318b1889f3 0x1f5227ec06312cd 0x18c4a944ff80c6 0x155603187d88a77) (w 0x75a2abc0631671 0x18c03d41d780c6 0xb6603182d880f7 0xfca2acc0630e9d)))) (q (q (q (w 0x18c4af43f380c6 0x159e03189928ab7 0x25a22c9c0631811 0x18c615459580c6) (w 0x193e0318cae8b33 0x2b8235ac0630de5 0x18c4d046f380c6 0x1bfe0318b2c8dfb)) (q (w 0x2f62381c0630f99 0x18c2ee470780c6 0x1c360318d5e8bbb 0x328a399c0631b1d) (w 0x18c4dd474f80c6 0x1d7e0318caa8ea7 0x1f3a3d5c0631675 0x18c70447b580c6))) (q (q (w 0x1f3e0318d848f9b 0x3a0a3e8c0631cad 0x18c5d847d580c6 0x1f6603189748faf) (w 0x256242ac0631b3d 0x18c593487d80c6 0x25460318e709183 0x364a01bc063006d)) (q (w 0x18c0dd495380c6 0x255e0318e3c8377 0x2e82043c063010d 0x18c4d2495980c6) (w 0x18e031809492bb 0xbb204ac7670551 0x414383495f8052 0x164e36585928e0f))))) (q (q (q (q (w 0x151e1f6854711e1 0x1b2e26984d70e8d 0x1bf24b3c39d0879 0x46a37ec3ed0402) (w 0x18443d74969933a 0x1a2c2d887c492eb 0x87450d47c58d1e 0x112c28a81ec9327)) (q (w 0x268665485b89337 0x46a4d2c11f1a0d 0x75412649a98efa 0x26ee4f981ec83ab) (w 0x277600289431531 0x30124b4c9690635 0x75437a49ff8226 0x1ce43848dd283ab))) (q (q (w 0xf645ab82ec8deb 0x139418784c10d1e 0x56c0878748941b 0x285e7038a61142b) (w 0x65c179834506f9 0x6d40fc81ff0d82 0x1c24128824f035e 0x2143a44a378e72)) (q (w 0x34fc3bc4a578112 0x1fda553c279151f 0x5b441d8175142e 0x285e0b181731032) (w 0x3122553c4cb154d 0x35241be4aaf824a 0xcde0fb833686fb 0x155a55dc2631101)))) (q (q (q (w 0xf341494ad18402 0xbfc36287bd0e8e 0x1f04209826304ca 0x156c25c810b12b2) (w 0x245c50b86931a7e 0x12342628867119e 0x129425186ad0686 0x13cc12385ca8527)) (q (w 0xf3405781d70b1a 0x315c3ad8745078a 0x180c17e892718a2 0x1e7c3b3841306fe) (w 0x12e4085872f0f1e 0x34fc2aa853b0ab6 0x139c47a881902e6 0xd0c149893b1046))) (q (q (w 0x24bc35486ad0bc6 0x245c48c893514d2 0xe542628867119e 0xa4e25184a5091a) (w 0x2daa246c7dd1585 0x129609082ed08d2 0x12d23eec4670811 0x8f40584a6988ce)) (q (w 0x10742014adf846e 0x107608181548807 0xc4618983111a39 0x22e252eca5d1851) (w 0xd9419e4ae18672 0x2bd614588b895e7 0x2bde4808b6d1bdd 0x2292582cb6d0652)))))) (q (q (q (q (q (w 0x121258cc81b01be 0x1b12593c661192a 0x17dc6194b2b84d2 0x2b0c0628160965b) (w 0x3160048005013a 0x223a59bc1250361 0x2ce669e88b50ea6 0x1ab259dc46702a9)) (q (w 0x26740f64b3d8a52 0x2d960028c1496a3 0x28620b7c16f12a5 0x5bc3f54a19820a) (w 0x2e463d9813c96d7 0x14ea1d1c3a30b11 0x2e443184b9b8ece 0x2e763b382e69723))) (q (q (w 0x10ea5d0c71d1aed 0x328427f45478a8e 0x2ec63aa8554974b 0x143a5ddc2670215) (w 0x3ab44cb43fb87f6 0x15525ebca61159e 0x44c2fc4abf957e 0x145c09c4bd98fa6)) (q (w 0x1a0c166831697df 0x2fee1b18dfc97f3 0x12e20a5c0cd0295 0x2f5c0734c01898a) (w 0x30261648cee97af 0x1552613cbd71015 0x2c7c6d04c2b8f3e 0xd0c6bc4c3393a6)))) (q (q (q (w 0x30f63c785549877 0x309e41682f7184d 0x22546cb84b71ab2 0x325617b8d589893) (w 0x1afa64bc0c90555 0xacc35f4ca1816e 0x32ae28c81489947 0x355a657c1a51aa1)) (q (w 0x2c243554ccf82f2 0x7745de4b0986c2 0x338e16a8d90977b 0x309a674c2f91af1) (w 0x365c1c0838306b6 0x2e2c3a54c27912a 0x2f5c40582f70d96 0x23ac2908525105a))) (q (q (w 0x33be44a88c310a2 0x19843568c070d15 0x20b46e08dbc980f 0x32cc591837f17ae) (w 0x23e460388f7137a 0x23ac132826319de 0x21ec6cb88c310a2 0x144447988ed0ed6)) (q (w 0x301c47b4851898a 0x2144624840111f2 0x34fc3bc872f112a 0x2e4c28888ed0ed6) (w 0x365c479855b098a 0x3862428cd670892 0x230e47a88f1187a 0x17fe51385ff12fd))))) (q (q (q (q (w 0x17fc0d2823f1851 0x171c0fb83ed11d2 0x235407385e30b92 0x23bc47885610c0a) (w 0x15543cf88f50c06 0x1fb22ffc8f30c02 0x9843a9807d184e 0x235447c85ff0c42)) (q (w 0x23bc46185a10c0a 0x1cbc44a887b0c06 0x359c47986011a7e 0x1fb45848b728bff) (w 0x1d4c126807d03ee 0x181446a82610c36 0x186e30188ef036e 0x2f0c4bfc5111725))) (q (q (w 0xf9c1f6843311d2 0x186c31085e30b8e 0x23546cb80e70bfe 0x23c42ca85610c0a) (w 0x230c2d088f5036e 0x225443d860311de 0x15543cf8d770e12 0x17fe6b388f30c02)) (q (w 0x1fb403e826704a1 0x35dc38485ff10a2 0x181447788d5036e 0x21ec47988950c06) (w 0xfb455f45ff9ace 0x26f42d98d228c37 0x21462ff88f305e2 0x276413f8ba105b5)))) (q (q (q (w 0x214461d80e7112a 0x23bc69981b710a6 0x21ec301860117b6 0x23cc44a8d971ace) (w 0x3432428c0e70bfe 0x230e19d864105ca 0x168455fc76b0c41 0xc6c33c82610fda)) (q (w 0x1c5439787c10706 0x6dc461827f05b6 0x26f43018bdb11de 0x190c32e887b11ee) (w 0x18743038c310d5e 0x365c42883650bee 0x17fc47988ed112a 0x31c243485181ce))) (q (q (w 0x35fa243c49d0a06 0x12764798d970b66 0x23e46cb8d4915fd 0x230243dcbfb105a) (w 0x26f43458b09898a 0x2fec416887b05e2 0x214447c8d97093a 0x1f6224ec34301ce)) (w 0x365c4de868b098a 0x43dc85111f2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073959),(6,5132014178744612506526785484234889),(7,657604719695413264),(9,1094496220117393614),(10,24846642993039092099235815724867576661325478240270),(22,7302553858654304753029742290657352),(25,13318999609771288756258),(27,1117019163707097209),(29,69521389070625237620080840),(31,70427603630808318149271692),(32,616559126632667573607080247431),(33,120408805433478),(40,2312442299146564760276648040136722),(41,73148498539320759702372486),(46,8634067138824709456076),(49,1117019163707261062),(56,774704908217745549),(61,12322888955985366491143),(67,1117024664419754118),(69,788223404620783751),(74,1932092624492609558),(77,986391685037768843),(79,11806479189566281744401),(80,15791237118816493502490),(81,7969898751338826858641),(82,1139531114798727325),(85,129207382007947),(87,1540279456911474758),(95,916177787583101432530488442964),(98,8486430116046624153744),(115,117660227911766),(133,4026925088),(139,12550643854),(140,1080977172011884625),(141,193519952724000),(142,10201727009),(153,100617260703897),(154,6936818045462168944774),(156,193520221224992),(157,102816082534535),(158,420),(162,1135020366264647741),(164,1558296054712582170),(165,66496823744058005826723980),(170,1558296054712647706),(171,73148498570861901555843206),(181,1558296054712647754),(183,30789479899153),(192,80273610948643),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(202,3394556734618204373009),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(213,194621209362531),(216,76472970648196653763477643),(217,13208413748962376736809),(221,4612208486017848016928),(222,10847144912192706764806),(230,9187573052623585460403),(231,1035923583082487942),(232,1139544311555596466),(234,411078048925822023393198867443441444667426),(235,846853145309220565352855535686),(236,9335115476167445512380),(244,76473745663680668939722921),(245,8523422703179806687386),(246,193520221159456),(248,131957033476281),(258,13355924648406880313355),(259,2150183021712667094620374800023562),(266,626468692609219500911581560987),(267,1053937981860438154),(268,1053944578930204810),(269,1053944579064422538),(273,74962293209714411527602344),(274,96217737674904),(276,212523165492200682788326650029407069528578917757329434),(285,626472622208523650349258932401),(310,247603725700719154157431570448),(312,6174736409),(315,1117024664621465815),(316,193520221225040),(317,131953275027600),(318,139102919409821),(328,11289668611578937106450),(329,9335142491718163513391),(330,9335147005211651268781),(332,101167352160403),(340,1540279456911376406),(341,1089971177462849682),(342,1089973376486105234),(348,14832820437),(349,14020966716625668972576),(360,1094498966950027442),(364,1504253408134668358),(370,133605830647955),(371,1540278906820018198),(373,10335953035),(392,9187505471138766872729),(396,136351858475160),(397,1441182670238515217),(401,549957784193497929607120731413282958934050),(411,846779546229489707),(422,11585118260682304167978),(430,2515266397298923014271456770277404),(439,138551150198940),(440,9335151509361906786461),(446,4026990640),(454,14794739153262386675778),(457,9298280542513911234761),(464,9003105606939157643476),(465,13208337187768711700553),(470,102814740168737),(471,12550643865),(473,7674777890850203615367),(483,127248408177052279909048358),(488,1139544862318485692),(489,8892321555856643178700),(490,14430118089),(491,905332938857717908),(494,136903225057464),(503,2028466291749516073564784185065478),(505,454634856505781752285016908601761049657410),(509,1058466323049865370),(510,9298276039463032807607),(512,66524144861216),(513,995415378242396298),(516,50583642456090),(523,12214255649),(526,1558330689396105298),(538,64640729236572871077548868048787881999),(540,12322906976431257542726),(541,1504246261309063182),(542,1504246261309030414),(543,1504245711217672206),(545,76473192009122789901680778),(546,15705333967),(554,1026937277300465809),(555,133605428519059),(564,133603213639863),(567,76473745663674068514472104),(568,282280555275775397087943393298),(569,9335174031210683580598),(573,626472924476876542457144828104),(579,121510397894811),(580,599233709255209296722970951818),(582,1035928531555958927),(587,819741454247182390),(590,9003060564343867752534),(594,7932942225992777474203),(598,4243215057748501389391),(601,1540279456911474710),(602,1558295504352788506),(603,68722698223645),(604,6174736416),(605,414379548256632864),(621,2434136767347830231678982132613144),(629,136354006221005),(634,76473450488742895968469198),(635,986373540344283169),(636,563016481593032760),(637,30790016974870),(638,66528238829624),(639,416),(640,139102986346675),(644,8892366572058016112774),(659,2515266406971510306941989988876316),(660,1139536064883155144),(661,1026942225773822109),(669,428),(670,133605361385687),(672,68727262109756),(673,871585959134056323021737222176),(674,1585333595462557769),(675,827014676889547573699134742542),(676,57491443542417847953778846112267059206),(677,34760565381070958293868591),(682,424),(683,32438948806682),(684,12323397936965327913039),(685,5906235424),(686,1693419988130127897),(689,11142099159290017587238),(690,194621209395299),(691,68723436568618),(693,15705358563),(694,9335142501614171562171),(695,1859759),(706,1630361895557636173),(707,1085447783807238250),(713,11621863147636018077725),(714,517972787932479526),(716,63779392733266),(719,1089998668676251814),(723,113652309244507546731610184),(724,1621361843598065704),(730,626472924476808980763803721880),(731,1089992620221554834),(732,1080992019110232232),(733,1117020816129196200),(734,13355929156955920621615),(743,15906685155),(744,12322888959833724805134),(745,463901001343385614),(747,130305953980587),(750,481918149437308975),(751,8670992143371883397274),(756,32947139636544433371283490),(757,1639378441399271468),(764,14362820694),(766,9335151511563211866284),(767,133055269748822),(780,8486430074260350001227),(781,486447589735653418),(782,1139544862318100653),(783,626472924513770026206316077244),(786,128653330300961),(799,102265051390013),(802,626468388938715869480406302854),(807,3691380761),(808,52174511276858908223245561588657487897),(809,110025605586145804856688682),(810,950361788171845811),(818,9335169527061702738093),(819,1117027414004367540),(820,623997044361407791257462669479),(821,9298276039463032750258),(823,131953945960582),(834,1585399020431048792),(838,1121523865061097589),(842,1247046469598402444111371694857564723497525701960879218163743306932296),(843,1099011915446534322),(845,517249969341432039186687935647780430217282),(849,842269349062525062),(850,11476877451),(857,954879131560116373),(858,32438814507037),(859,14351864145614343323654),(860,131955624083656),(861,14499438098204019736582),(862,14315123789751604543522),(863,2312442300355490579888528234397714),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,3449143),(868,3481903),(869,15052993573043099418649),(870,3547451),(871,66528238821432),(872,16107405345),(873,3186959),(876,3514641),(877,3186967),(879,3186971),(880,10470162465),(881,3318043),(883,3514653),(884,14499591230488700059682),(885,381),(886,14794739135668052885538),(887,14499591248083033849922),(888,3187043),(889,827014676003959742973000204302),(890,15975704552955713945614),(891,12765709907790410670106),(892,981897978128842833),(893,3350823),(894,264946674421302480245042307086),(895,68727262249052),(896,1035946125889749135),(897,563016481593065532),(898,702641815480746017),(899,27808651491857247890653213),(900,3547439),(901,9335174029561080512725),(902,50033148035101),(903,1139544311555875029),(905,109412029908202684592807978),(906,3383607),(907,11142662183460540899370),(908,1121523865128444088),(910,3547447),(911,8486322008206566809616),(912,1089990971021189255),(913,73148498426729119146459279),(914,1089990971020664967),(916,14020088512500852293692),(917,1711436585662898236),(918,1035908187906162790),(920,12349530163),(921,517972787932512298),(922,8634058074443668545626),(924,3547457),(925,1163297),(926,2028448957264014187361744988487686),(927,100617462104217),(928,14647165200672710262850),(929,14698537099),(930,14942313105852063088706),(931,15052993570294320398402),(932,1089951383434608754),(933,175925887434777),(934,131951194357894),(935,26391433527334),(936,623997044361407791257462661287),(937,463901001410535438),(938,3481935),(939,3514703),(941,3187027),(943,255041945181199821217651351566),(944,122407428963142850071593026),(945,3383639),(946,3449175),(947,3514711),(949,1085492868750647441),(950,3383643),(951,3416411),(952,3514715),(953,1080990366620311591),(954,15503638582),(955,1116972981198831736),(957,131951865069656),(958,3514721),(959,1053922586415644778),(961,74960226922158432969752718),(962,1139544311153205436),(964,3383655),(965,13651113095330943262770),(966,3449191),(967,3481959),(972,113809990828177),(973,3416427),(974,9335174031210079281335),(975,3481963),(976,626468388938756412872705859722),(981,68725382774813),(982,1135039062123151392),(983,1425454),(984,3416435),(985,3449203),(986,32989308600346),(987,16107307041),(989,503638508511097500995821946896978467684418),(991,37480722140563735033741346),(993,3449209),(994,75264524628593670587252920),(995,11585118278274758623261),(996,9187564044322335940742),(998,3959816221),(999,517946946456313882),(1000,9298276038914215706680),(1001,10537353369),(1002,846820508149126327687409426454),(1003,1504245711217238030),(1004,1585335794216992797),(1005,8966176069101918019757),(1006,517964540790104090),(1009,1026919683100868776),(1010,626472622208523650349258932396),(1024,684627416971264024),(1025,1139544861915447469),(1040,1441184320109936669),(1041,1121521666105204940),(1056,1540278906819895321),(1057,87971266175111),(1059,819735405792378934),(1061,837749804301860922),(1063,927821796849270862),(1064,139102583701590),(1065,963869287847886934),(1066,871585959134110393705593700384),(1067,981864992377716826),(1070,76473745632148873740386504),(1072,16617155289764583561958767352223170594),(1074,2454431560583041301546289728946210),(1076,626469297367214153663883133102),(1078,626468390119366052937771147402),(1080,1135006073687965820),(1082,1080950232030781574),(1084,76473708738656327737770163),(1085,871583540027939431849094750237),(1086,66527433523256),(1087,121510666248348),(1088,52174511276858908223245567086349860904),(1089,297140974714950986839901093940),(1090,13892722721),(1091,93700606493217123155779634),(1094,131956228169884),(1110,963872582959571002),(1120,68725382578205),(1121,601707171555927807610074914994),(1166,1135043461781430389),(1168,124806650757288),(1184,1504246261309063238),(1185,1035943925054292115),(1186,125359158403281),(1187,11807033199947459985440),(1188,136355549216857),(1189,127008090284239),(1190,1117012018828288152),(1191,1026940026482163865),(1192,1080949682677186648),(1193,30789479956497),(1194,1117024659184517152),(1195,846824135369716858559388114966),(1196,9335043359741414146080),(1197,12550668445),(1198,3394610785512663367712),(1199,109413756493959),(1200,15369437304),(1201,96218006110347),(1202,72538648572195291275821096),(1203,1504311682318065678),(1204,3246987275732550680593),(1205,8966153550553756844166),(1206,12282380345),(1207,11142297321521979711530),(1208,1094478076094898346),(1209,131956026343517),(1210,1892398),(1211,131951864815675),(1212,118211795869831),(1213,11142315338119512449038),(1214,1094477525801844870),(1215,14831714336),(1216,1396182408629731366),(1217,1441220604195176496),(1218,9298276039463032791218),(1219,109962371203209),(1220,9003105606937009922230),(1221,139104596893867),(1222,2213875027614258954266),(1223,1121523864993988761),(1224,1139547611231568050),(1225,1089970077145382957),(1226,1139513522008596634),(1227,963850593868234838),(1228,819733752699076654),(1229,1585317101915709472),(1230,2892097),(1231,4612095889977903546400),(1232,1080992019110355112),(1233,3121473),(1234,68916852234211894783967389),(1235,3416379),(1236,235851150393376),(1237,1134987379708313724),(1238,837755852756664378),(1239,4612208486565724749856),(1240,109411771653779054783848495),(1241,69521352181640139468365958),(1242,1445686270402904086),(1243,2029358041783033077782),(1244,16980418780),(1245,184174372323360),(1246,1117010367546572857),(1247,127005875388591),(1248,9335079442422691348680),(1249,1117010367546597430),(1250,31133086873890274567962641),(1251,3416445),(1252,136901480038553),(1253,113810192179339),(1254,14315123807345938333762),(1255,16980418748),(1256,12550668435),(1257,1139547611231617208),(1258,133606032556210),(1259,16309330098),(1260,8633923006042299809964),(1261,1094477526070288518),(1262,8486470661088258408595),(1263,14698373262),(1264,120411020517523),(1265,100615112966278),(1266,102814740168794),(1267,11745312907),(1268,12550791307),(1269,13892968602),(1270,1139547611231699122),(1271,2213825487468333629454),(1272,14698152083),(1273,2892111),(1274,1139547611231748312),(1275,1121524414682021974),(1276,8486484121853924925523),(1277,8929260079443331440723),(1278,138548934582331),(1279,12550643857),(1280,1035930179346415677),(1281,1089973374874959933),(1282,133605160050835),(1283,1135035759427665981),(1284,76473524199153047258488986),(1285,120409141239978),(1286,9187559539076192723097),(1287,9334975834338937225364),(1288,16711983288),(1289,102816686727315),(1290,8928944793936727162994),(1291,16241279009),(1292,94904624852840719457837085),(1293,1089970077414260850),(1294,120409074057386),(1295,11745362055),(1296,8634062630277010899082),(1297,8486484158686758821927),(1298,10738704531),(1299,1135037413930401964),(1300,102816753819802),(1301,11806461172968749006865),(1302,103366643761291),(1303,9298001285247925452954),(1304,29922832695026112912244742),(1305,2170465435547780508135207559380998),(1306,13872496542212319518776),(1307,71946493676244855658828510660783128590),(1308,1049465170840576134),(1309,11142315338119445266446),(1310,1117021357562339383),(1311,76473708765672976156090523),(1312,1135028616293875868),(1313,136349642858551),(1314,2213875032012305465370),(1315,9150639005139001606187),(1316,1163291),(1317,9335169527061367193780),(1318,213862662881379),(1319,100617260753031),(1320,12550561934),(1321,120960977617083),(1322,100616455323795),(1323,1089951383904444530),(1324,968389381021966478),(1325,13208332681418425950255),(1326,8929070911222122463402),(1327,13892845703),(1328,10268844167),(1329,846779546028187787),(1330,76473487157030168680571050),(1331,139102985822269),(1332,12765664862997775466522),(1333,1117027414004408500),(1334,995415378779332754),(1335,139100838338653),(1336,990912328639144083),(1337,990912328974688403),(1338,131955220938833),(1339,11585073225236054728730),(1340,66497856833793073716871316),(1341,9335106460720444039306),(1342,986388934446628998),(1343,792729753094504583),(1344,139104597278893),(1345,11745312903),(1346,100067302817846),(1347,833262149740863630),(1348,138553096110173),(1349,64986662719836433367130265),(1350,532370438769445160685260710023),(1351,353),(1352,11437526317883374059567),(1353,131951059410991),(1354,131953073455153),(1355,102814740168732),(1356,1035946125889749126),(1357,1094495120404332698),(1358,94018982756491),(1359,118211594215559),(1360,1026942225639637192),(1361,73450877460084016599351430),(1362,936862535503896711),(1363,66526628208720),(1364,14430126281),(1365,120410617782426),(1366,14698045582),(1367,129205167079563),(1368,118211594543239),(1369,9187573047676051800249),(1370,136351858401432),(1371,1090000867967975594),(1372,1026942225236975816),(1373,427413596380028176164827685574127175155752),(1374,9187577558973267247304),(1375,72846488539944670788452497),(1376,981886983817895994),(1377,1035928531555958918),(1378,120407261847691),(1379,8486326528306452783238),(1380,2028404386284037923462673126735878),(1381,8633918497494601515146),(1382,9298280542513307254996),(1383,10537279627),(1384,481917599077490714),(1385,133603213631654),(1386,1094477526070542490),(1387,1085497268139327537),(1388,139104060383445),(1389,118211594281094),(1390,12765628834750780792858),(1391,7674696810111240904840),(1392,1080967276608700474),(1393,8966153565948462915718),(1394,1139539913039519898),(1395,1026938926232289433),(1396,133605831188693),(1397,136905573990569),(1398,76473745663678469782593736),(1399,8154384215269987958920),(1400,1094498968359362743),(1401,1139513521673158810),(1402,1080966172868272179),(1403,52176945458194211648724393209652174875),(1404,481935743771099215),(1405,68725584314442),(1406,2028466290842674116885172300431366),(1407,1441220603993653277),(1408,1053958323832209555),(1409,120409141239986),(1410,777497074875149279111913291823),(1411,842274847292006575),(1412,119305400483869),(1413,1558314196654440474),(1414,14698127513),(1415,10268844174),(1416,13892788369),(1417,1099011914909311159),(1418,120407261945998),(1419,120407060521102),(1420,9150404799263056519191),(1421,84672664182926),(1422,69520097640890996618215539),(1423,1121521666105114777),(1424,14698373280),(1425,1585333594590093344),(1426,7969714102104837218440),(1427,42041886293353041494925658299154677960),(1428,1117027414004392116),(1429,123616354638624696366809105),(1430,1139543211641249949),(1431,100616656593031),(1432,68725584363552),(1433,13892796555),(1434,1261601),(1435,9335079424828693086347),(1436,747786514375157185341655736334),(1437,12765664863547799822362),(1438,9335151504965135564988),(1439,1121530462130856089),(1440,14698127393),(1441,270363),(1442,100616052646033),(1443,1049431081818857606),(1444,1089990971155439762),(1445,100617193595046),(1446,1121529913046130869),(1447,11437526324480443850790),(1448,176477790928928),(1449,1139547611231781084),(1450,8892393620597372199057),(1451,1080992019110232231),(1452,626472924366146514227314466984),(1453,1058466873409683661),(1454,127008090284167),(1455,1089998115900416135),(1456,986391685037965469),(1457,96217066496033),(1458,1089973376687325319),(1459,136903627808978),(1460,1121530461929537689),(1461,7600707119599388581913),(1462,11585037196439035723823),(1463,76473745663674071132086487),(1464,103375480398456633684475911),(1466,1418702609883824188),(1467,1310747),(1468,136904567079064),(1469,1310859),(1470,7600842269375557877894),(1471,8929215044004330766538),(1472,120960977182803),(1473,12349530151),(1474,133605831123122),(1475,9335151511563212128460),(1476,103366643826845),(1477,15089999657227509891106),(1478,9335169527061703000269),(1479,1121523315305160857),(1480,63228495937586),(1481,6174670880),(1482,1053937981860438159),(1483,123616539322239865447612450),(1484,409875948562153501),(1485,343),(1486,1932092074401251350),(1487,981886983818403975),(1488,311),(1489,12281389107),(1490,63779392602162),(1491,133605092802707),(1492,127008023134343),(1493,13892796551),(1494,950362337122140307),(1495,86321998798990),(1496,335),(1497,856730678146176996341057290266),(1498,12618090910408166268950),(1499,100615113023631),(1500,297137347420983308888509530152),(1501,32988503212049),(1502,259998239548003133278443110434),(1503,87971467518094),(1504,10738606215),(1505,120960977551547),(1506,120960977428555),(1507,12618090910408166268998),(1508,14497275987),(1509,114857140314784724117061689),(1510,136904701567177),(1511,9298140883638609731611),(1512,9335169527061367455956),(1513,103366642786331),(1514,118211594018951),(1515,7896026205001801146454),(1516,117658281517142),(1517,1974499),(1518,1139547609419415733),(1519,73146911988722182323912850),(1520,76473745668182069678473425),(1521,1139536064882999453),(1522,10738679823),(1523,1085497268138287153),(1524,8929066404872709161106),(1525,16617155297192223428673112734328700945),(1526,9298280542513306992820),(1527,1585335794418778144),(1528,103367400792108542938767439),(1529,1121529911972421813),(1530,1121528812863414441),(1531,1666466566462398514),(1532,1103501218134016168),(1534,599233709292125307270466224332),(1535,1094477526137757862),(1536,14563377184),(1537,13892845713),(1538,10537353361),(1540,136904768463029),(1541,1139544311555612853),(1542,1139544862318362829),(1543,118761685901447),(1544,136901546647641),(1545,13355925639),(1546,1089973376687325330),(1547,9187577558973266985127),(1548,136905572950073),(1549,1441218403963764753),(1550,1441220604195176480),(1551,1441220604195110944),(1552,1441182120080048145),(1553,1139539913106481325),(1554,1139547609687875765),(1556,8929070911221921120426),(1557,363),(1558,119857237147681),(1559,102816619479187),(1560,1139547611231781052),(1561,5132066197616877877689982276698296),(1562,1139539913106366621),(1563,1121523865061089449),(1564,6973711533054328791094),(1565,12684034080),(1566,359),(1567,136351656902713),(1568,1058448728716075162),(1569,8486321992267675230262),(1570,1094478076094898330),(1571,14020088505352482938909),(1573,8928908745346887942176),(1574,113259361976353),(1575,1441220608355901472),(1576,14315123789751940145186),(1577,1639378441399312428),(1578,1441184319908610073),(1579,14905419600110645796898),(1580,102816485294234),(1581,819754099772031030),(1582,6369300612288459218998474782474287),(1583,12322888959833657188366),(1584,3357703783266283421725),(1585,9298276039463033053394),(1586,131952201048088),(1587,4612095889977903538193),(1588,981904030141407378),(1589,119856431841313),(1590,1094478076094660755),(1591,1121529913046163637),(1592,118761685377159),(1593,194067829284889),(1594,7933036814230610911367),(1595,9335079442422691332250),(1596,1139513522210095274),(1597,128652524994593),(1598,1103514961828012178),(1599,1950085030084952078),(1600,347),(1601,8966135548799832473746),(1602,14020088509751536091181),(1603,8486488680436113498246),(1604,73450582456316567458594962),(1605,3367548648892260790728930442054176270729756678),(1606,136901480013993),(1607,8929066404873044705419),(1608,1094500068475199642),(1609,131951798411357),(1610,30239791251481),(1611,1089987120515678387),(1612,12322888959833657434129),(1613,9335151499467107565724),(1614,5132053817913626334644123978662043),(1615,111829918476942290041921591),(1616,2312442300355490579888528234397719),(1617,2312442301262406305528384630046738),(1618,11437499272096421175334),(1619,1139544860908757149),(1620,15638126793),(1621,1558295503815548954),(1622,128106997809320),(1623,9335174029561348718773),(1624,125906430140503),(1625,136353804386393),(1626,9298212923638247186507),(1627,134704335896755),(1628,128653061865505),(1629,963883580156223566),(1630,1089954680358510679),(1631,1094503367748239538),(1632,102816619282566),(1633,136904567341208),(1634,1135022565288525917),(1635,119311374590104),(1636,8929061901823173083271),(1637,120406858768467),(1638,13208386729564038815782),(1639,96217804783761),(1640,1103507265045233832),(1641,1135020365459718225),(1642,927827294809628700),(1643,13208337187767973437478),(1644,9039994569494434865294),(1645,599232499111769452597506064552),(1646,9298194954321929101383),(1647,203417369329699),(1648,9187577558970179969199),(1649,7302553858654304744000000899833896),(1650,1080960127635415178),(1651,101167351988371),(1652,66524480462880),(1653,828762946549137542),(1654,828762948495360138),(1656,9150404814659709632569),(1658,13355924648408021327914),(1660,13651113095330339184727),(1661,8412557571359201657000),(1662,1117010919316668568),(1664,9150404784419448447030),(1665,1099011914909573335),(1666,990912328102273181),(1668,68915671629080378624761991),(1669,1026942225505468620),(1671,101167351849095),(1672,11437499272096421175318),(1673,1121521114201645228),(1674,1139513522210095258),(1675,1094495120404078731),(1677,9003105611335123452051),(1678,1026919682631098536),(1679,927840490828922958),(1680,8486430115490425069607),(1681,1139547611231748280),(1682,8929151952371149299727),(1683,8633913996085943459883),(1685,8043483057952845250653),(1686,5756041755717075517473),(1687,1035926881885814886),(1688,9150620988537844391975),(1689,1139544311555645621),(1690,11437247068317056942099),(1691,4036603678768488501333539082732380446903304226),(1692,16711983320),(1693,73148092724462484783751307),(1695,413),(1697,14942425704639981224002),(1698,175929981108249),(1699,11745362065),(1703,15053106169082238533698),(1705,11437526291494759424041),(1706,127005942538375),(1708,3758489632),(1709,103366643761309),(1710,282280555275775397087943393307),(1712,1914089222441812010),(1714,1121530463808970936),(1716,8966135553199758000274),(1718,108202661326189092844003375),(1719,59485386955573298366970991795922845730),(1720,1558295504352665629),(1721,921139219441970303187357696050),(1722,9187577559522083152025),(1723,432),(1724,4026990624),(1725,32989040082969),(1726,11878727712),(1728,32989308665882),(1729,1139547611231649980),(1731,1035907085978181711),(1732,68723436552224),(1733,132505513279574),(1734,15772336214),(1736,108816532174561988472799270),(1738,916151800548492188690220367922),(1739,14362001441),(1740,14362001454),(1741,9335174031210683621558),(1744,9187577548526832779416),(1745,981863889644429391),(1746,1139547609419391129),(1747,76473745663672971553325268),(1748,1139543211641512124),(1749,1139541007517171728),(1750,15369650290),(1751,100954161410918086504472593),(1752,16617236431784211581225751566692401181),(1753,1116992772810154000),(1754,96723215973965194959642656),(1755,1135026962529230864),(1756,138554572505149),(1758,15052993575241854238749),(1760,123616354679154344234074141),(1761,136904768684089),(1765,206716307021912),(1767,12282282041),(1768,12281389095),(1771,1121528813870317752),(1773,842257802512646278),(1774,11807051246232075173920),(1775,1139531116342124698),(1776,8707655931444491026493),(1777,6789217058629136621704),(1778,9187564034427402395801),(1781,9335174031210683146397),(1784,8634098644228005576842),(1785,1121529912375025817),(1786,108202698242195238399959087),(1787,1693419987324821559),(1788,13208332681419566997542),(1789,10470228001),(1791,1117005969499996217),(1792,123616354661145993307029538),(1793,1121530463137374361),(1798,131953476337832),(1799,113260167282721),(1801,122407096840672632358789126),(1803,1026919682966642856),(1804,108203104088588605979025455),(1808,9150639005135377129515),(1809,8633724777281158995984),(1810,1080992565912002603),(1812,16107372577),(1813,981883686357368922),(1814,1080990360245231687),(1816,1116994972370542650),(1818,1139547609419407541),(1820,1135043456009175133),(1821,1135020366264770638),(1823,4746623651983399795855580090941575),(1824,1117012018358452376),(1825,1135024764043100249),(1827,131951865561121),(1829,128107668955304),(1830,8486470663288825249975),(1831,1089984369185931345),(1833,9298212957725321977899),(1836,1035937327380496551),(1837,1950091627960090650),(1840,9298086840444423741521),(1841,131955757875289),(1842,963872585039945786),(1843,963856092365529116),(1844,12349530272),(1845,1094475876803018909),(1846,1040432681274458250),(1847,100616052555921),(1849,9150512881256066572303),(1850,86321931640974),(1851,1085497266528452713),(1852,109412029908191688335450154),(1853,15680196381248863199246),(1854,1040432681274572938),(1856,8486484108109022879815),(1858,8486484144393913065499),(1859,842273747645841542),(1864,136355549724761),(1865,1117010367815032890),(1866,1117012562409136157),(1867,20106946762928426961919654196513439778),(1869,11745304721),(1870,1116995522328051832),(1871,102264782405665),(1874,11745247265),(1875,111829881547431942942285874),(1876,8486344547653704114310),(1878,102814606057617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145c4168b1711d1 0x1d403e87ed0a4a 0x1a7c2c585c30ba6 0x15543e5878f0d3a) (w 0x23c446a81b71a7e 0x180c300860511de 0x214447c88950b87 0x190c1a185a111e6)) (q (w 0x181c3d7449d893a 0x1276479849d162f 0x1cbc57f89ff1059 0x365c4a98d3f0fda) (w 0x26f4073885111f2 0x53a5b9c8f3162e 0x14ac037815101e2 0x20b41cd880b023e))) (q (q (w 0x21ec24d8c6905ee 0xa9c16d82f10d16 0x225431d863904fe 0x214c2d8849d11da) (w 0x16cc2ff80e718de 0xdd42e1406f91e6 0xd6c5ec882c829f 0xbdc405814f0702)) (q (w 0x23e444a85a11b2e 0x20b20a7c8f310a2 0xb6c57f827f1712 0x1c740378643029e) (w 0x34fc6bb872f0ef2 0x365c0db8d8d0ad6 0x39c42888f9112a 0x27dc47985ab093a)))) (q (q (q (w 0x1be4798b1716e6 0x45a0a7cd970215 0xd6c0a7411780ea 0x23e43a98117105a) (w 0x53e44a80e710a2 0x13145eb87d91059 0xbc417b868f1016 0x1c744c082db11ee)) (q (w 0x365c69f8d770ef2 0x6dc037885111f2 0x53c13387ed112a 0xd0c5c4414f84fe) (w 0x2f5c40582f706fe 0x127644a80e71b2e 0x1fb4133811704a1 0x22540db80e7093a))) (q (q (w 0x1a3a073c7090e72 0x2bfc17889bd1802 0x365c073882d0a4a 0x1ce4037885111f2) (w 0x2762037c14f1aee 0x6943008bdb05a2 0x1bc6c540e7853e 0x12d2037cd9911e6)) (q (w 0x227c08bc46707da 0x1a820a7c8971126 0x179443042d18dd6 0x2e4c25c864b0bce) (w 0x34fc3e5869f0d42 0x131c2648746893b 0x16ae4d384fe8a57 0x32aa2e1c5251725))))) (q (q (q (q (w 0xd243da45e5820a 0x5a435a45ff820a 0xe9404a853a8c97 0xb461a582d0812b) (w 0x6e62b281b90b1d 0x21a350c5611249 0x19bc09a47d98c22 0xd94706480b838e)) (q (w 0x6fc405885186c2 0x383416482e89017 0x6fe0df891519f6 0x1272430c1c70cdd) (w 0x18b422e864d198a 0xbc4174827f0c62 0x1ce42c5837f03ba 0x35dc25b878d0f66))) (q (q (w 0x23344968561027a 0x24940d6891310c6 0x24d441c83431272 0x218456a860d0da2) (w 0x7240df823106c6 0x71c09a41bf9016 0x4d60e3866f037e 0x30bc67241bf85da)) (q (w 0x12764f48135150e 0x8ec09e87b31b29 0x1f94197849c8477 0x6fc14b891519f6) (w 0x184409e87b31b2a 0x9fc09a8ad30c1a 0xd9411d8a7e865f 0x1ecc6ca832f0412)))) (q (q (q (w 0x2b4c308860d027a 0x1d3414b827f026a 0x29fa11dc9e90542 0xbc47528d5904c2) (w 0x8ec1868e0d0412 0xa843a68297037e 0x4d4177813513d2 0x24cc28d8836826b)) (q (w 0x8ee61585cc837f 0x2f7a197c2f91179 0x8ea24ecaaf0426 0xa2c2ab44b78402) (w 0x19364a987f68aaf 0x22ec49782010e9d 0x4ac5808a208fcb 0xd407f480b8012))) (q (q (w 0x28e0be80a290c3 0x2a820bec3671ab5 0xf8e07c80fd07c6 0x28b243dc3671711) (w 0xbdc16f48958426 0x1434520850e91db 0x237475388d4937b 0x27de46b88e311be)) (q (w 0x1cae1c089a30e55 0x12ca4d1c4cd0fbd 0x4f43b284b91996 0x24143c58900945b) (w 0x1e2e3c588369483 0x290253fca930215 0x235a520c62f08ce 0x127c24547d58faa)))))) (q (q (q (q (q (w 0x2abe6dc83809543 0x330a5b9c35b0fc1 0x1cfa5c4ca11061e 0x28a468e473f8536) (w 0x196c6b24a2983c6 0x37c154465b8612 0x2f6655282ec97af 0x336c6918e4b13a5)) (q (w 0x165c5ab4bdf8c1e 0x230c28180128b2f 0xd942fb86af188a 0x230e1518b8515e2) (w 0x385c310876b16d5 0x236c3d78971046a 0x18ec34082f1170a 0x230c335830f1012))) (q (q (w 0x67c17480e717b6 0x8d630286070546 0xd0c1b18e3b135d 0xc3c4048173046a) (w 0xbc446188e70cd6 0x181430380e705d2 0xa8c5ed863b0c86 0x1cbc4b6837e846b)) (q (w 0x18044ec83431a7e 0x5cc1518607046a 0x230c09988089187 0x181407382351a3e) (w 0x2ba099c2a30c0e 0xee45d3423588ba 0x230e0b18bc08773 0x2b4a4b6c16314bd)))) (q (q (q (w 0x9456949af8052 0x28a449089d496d7 0x78c1518ad50462 0xba41778c450592) (w 0x166c4b542318546 0xbbc11882e50ade 0x23824b5c2a3000a 0x4cc2cd856b0c16)) (q (w 0x35a22cdc2a305de 0x1a0c26089d58252 0x8c44b5836507fa 0xb342c08007135e) (w 0xbbc17481e30c76 0xa8c4ea43fd8546 0x1a0c545831c93ab 0x1f6c30a89d5181e))) (q (q (w 0x72c00383fd12e2 0xbbc0f1823112d6 0xba431d82cd0b02 0x4940c543fd8546) (w 0x25ac09983fd12e3 0xa8c2cd82ef0462 0x4cc0e389708267 0x25ac15182ef0462)) (q (w 0x20c36987908267 0x1ccc2b080491b22 0x94c46e826504ce 0xbbc0d681cb049a) (w 0x238c0fb866d0022 0x4f43c68d770e12 0x71c090819a838f 0x83419d805b11be))))) (q (q (q (q (w 0x29ec6ee41c78672 0x1ce454980ad08aa 0x44c0b18d770e9e 0x12340d6802114be) (w 0xba41788ac305de 0x8cc0e386050c1e 0x7dc02d820d045e 0x1ebc099833b0672)) (q (w 0x2c7c4304021834e 0x1404155405b861e 0x2c045f4805f0886 0x71e52981291786) (w 0x111a119c1a514c9 0x198459e424d87ea 0x132c09c43fd8722 0x24b455f87f2888f))) (q (q (w 0x24436448d84ce 0x8d61d282348b37 0x2a0a369c17b02b5 0xc3417647918252) (w 0xd9c5b048618386 0x25ae32b863890db 0xa62073c60701cd 0x147544299860e)) (q (w 0x27562968b8c92e3 0x321a514c10f1809 0xe641fe4a65800a 0x276e00189da87fb) (w 0x1e82284c0050a11 0x181c3ec47a18012 0x7664e781d88fb3 0x2b1a10ac3f90429)))) (q (q (q (w 0x6141034a8b800a 0x2afe2ba8bbc840f 0x127204dc1250135 0x984246449d8012) (w 0x2b1e33f8b26891b 0x142201bc66d006d 0x129473445098c06 0x2b561848b58894b)) (q (w 0x1232593c12d1a75 0x195c563448d9222 0x1f4633687d0958f 0x15aa59ec4e50a79) (w 0xd844904b598b5e 0x4dc06a492186ca 0x1ab42148c30826f 0x16bc2d689210736))) (q (q (w 0x24843564b618cae 0x2e9e2ba858a970b 0x13f21a7c34f1909 0x4c3544bbd8c86) (w 0x2fee2c0857f1232 0x151c21e8e8111d1 0x165e1ec85968a8f 0x305a603c07d0fe9)) (q (w 0x170c7334c27996e 0x1552615c55b1c86 0x26a43934c499cf6 0x1fcc63389008e4f) (w 0x12ea4d4cb6d1266 0x1fa445782670a2e 0x1c9e39389a9117e 0x26a62ad8e610971))))))) (q (q (q (q (q (q (w 0x2e943d88a4113f5 0x290622e815493f7 0x319e40383051179 0x30da642c2fb09f9) (w 0x7845a54c379046 0x2d2e65a890883c3 0x11c605e848f08e1 0x360c5a9823f0fc5)) (q (w 0xcbc447448f93da 0x228417c8936865f 0x360c11f8b52990f 0x32d617c8c1c9957) (w 0x239a592c94f1649 0xd6c45f4cc38a2e 0x329a4fec9fd104e 0x330c46b465f8cbe))) (q (q (w 0x330e4328abe994f 0x2f02662c3a5015d 0xc041c14ce582f2 0x14342db850e99df) (w 0x33ce03a85d28b6f 0x23820b8c1710ab5 0x37c4094cf79c5a 0x33fe66284b3113a)) (q (w 0xc3c01a81370201 0xf9407f403580b6 0x23843af8924826f 0x34360bb8b149a0f) (w 0x353a68cca950215 0x34a609c811b089a 0xc9c025821f040d 0xf2c11442078652)))) (q (q (q (w 0x2f8c6d4839a843f 0x2e6e5cd8bb48453 0x32fa5c1cb830b19 0xee615284810772) (w 0x10ea65fcc3d1be9 0xb2c07d4d3b87da 0x195c57540fb8202 0x34f61a4882a8597)) (q (w 0x192a6a0c20111bd 0x8043da464b84ce 0x29dc5338c9e9a93 0x11ba533c7b1134e) (w 0x186c4964c9f8596 0x15744064d4b9206 0xdfa2aec8e9120e 0x3a9c4924d4d990e))) (q (q (w 0x23cc49a8903125a 0x1f745e98ba49aa3 0xc3c6aa4bd388ce 0x355e0ba87f89aab) (w 0x1be2571c00515c5 0x12e42ad8cd50a32 0x20f40bc87f88df3 0x357e18287fc9ab7)) (q (w 0x1af21c9c6230725 0xbcc17a8c510ac6 0x7fc03f85d28ac7 0x34d60708d349ac7) (w 0x171a6b2c45d02d5 0x11ba2e3c40d082a 0x274c1658d390592 0x15a417242c99b06))))) (q (q (q (q (w 0x11dc26f84be8ad3 0x14ce29987849a73 0x1d3c39782d51305 0xd2c1008d3f0bba) (w 0x26264c4868a8f0b 0xdb26b3c16d0ff9 0x302c6558d830f3a 0x22dc2b088b49ad7)) (q (w 0x310e621889e9aff 0x25ba6c2c4cb0ab5 0x2dd41954d8b8402 0x36363ab843e96eb) (w 0x4f42e2878d1ad9 0xe945d8843f0ba6 0x363e23e8bd48b8b 0x1cf2164ccab0591))) (q (q (w 0x118c67a804b0752 0x10fc2e383c508da 0x34ec57c856115ba 0x15543cf875507da) (w 0x30ca1d4c53b0ee2 0x5b425d44638cae 0x1cf60f98b4688db 0x5c25a3c30f05d9)) (q (w 0x4a45d54171889e 0x364e21881329867 0xbc0f782970639 0xae01582ef05da) (w 0xbe495835b1069 0xc1c783df1c7d 0x245c67c88ea83df 0xf7e2bc857311f6)))) (q (q (q (w 0xbc4549896d1ab1 0x33e630987ae91d7 0x27ec27f48eb91d6 0x13fc3d88d5093f7) (w 0x10c4099860f1b2b 0x182c47587311866 0x2a546ac47318c0a 0x3a5a6ccc2f111d7)) (q (w 0x233443182270932 0x35146ac867b126a 0x35dc39c83050cfa 0x12e42098d3f0f82) (w 0x339441e467d8ab6 0x1cc433e89070a32 0x25b440b8c330972 0x18146c989251966))) (q (q (w 0xaa33ec73114c2 0x23433e81cb077a 0x18146ca402b8e62 0x9fc2348c330c16) (w 0x182c6a843bd85d2 0xa8c27f87b104fe 0x8233ecc330c0a 0x1c33e8d790686)) (q (w 0x21841de82f10612 0x183c015896d0862 0x845c4802a8043 0x50408040218c26) (w 0xe6c29f83e500b6 0x1c9a015cb1f061e 0x141c12184c50686 0x108c21384250d1e)))))) (q (q (q (q (q (w 0xe6c656896d04f6 0x112422083dd08aa 0x86c50886050f5e 0x297a02dc0030c16) (w 0x9ec121836f02ee 0x298401080030436 0x2f643058421083e 0x2c334865900b6)) (q (w 0x32dc1638bdf1422 0x9fc0e58605182e 0x845a381c305d2 0x142a0a0c30f0c26) (w 0x101c34780350056 0x2f640a08b1f0736 0x2c334865900b6 0x9fc65b82c717be))) (q (q (w 0x18141748a11182e 0x2d1c0e581c30c16 0x840018005061e 0x4544fe402b8c26) (w 0x16ac19488b8806b 0x9c201ac103006a 0x144440b805b899a 0x7bc5ef80350a16)) (q (w 0x1a2c6568cb7058e 0x182c01085f90d1e 0x9fc687802b0c0a 0x142a0a0c61305d2) (w 0x1a242038cb7006a 0xc1ee83e10766 0x32b438c403584fe 0xe3c01a41ef89da)))) (q (q (q (w 0xb1c5ef84b90a22 0x13140f783e10d12 0x8468782e90282 0x25b4302860b0c26) (w 0x33944bb402b8056 0xbc44758d791172 0x181430980210056 0x159c49c402b92da)) (q (w 0xae430802a806b 0x33220a0c1f11cd9 0x32dc34441ef800a 0x183c17682e916ae) (w 0x182c34b41f18c0a 0x7c4020868305c6 0xeec6c9860f0132 0xac60784e11562))) (q (q (w 0x1c841fa86b88083 0x25e42248bd90082 0x18140158c0f09c2 0xac60784c50ab6) (w 0x10630282451b32 0x156c224824d0d71 0x25e439084c509c2 0x2343028c0f0776)) (q (w 0x3782046c02b0082 0x7c61c1837f04c2 0x1df409c8ce51511 0x107c65581f10e6e) (w 0x11540368c751572 0x86c48a80071046 0x1314270847d0c16 0x303c55889790266))))) (q (q (q (q (w 0xc24186808d0056 0x1814001843105e2 0xba2020c041048a 0x183c55882ed184e) (w 0x2842015c02b0c0a 0x14b4357408d8082 0x1d4441185fb06ca 0xba460787211a12)) (q (w 0x183c010846905da 0x104046802b0c0a 0xae4b686130f5e 0x1ac2020c3071bc5) (w 0x2361b581530482 0x9063568a8106d9 0x2bc46b480c70461 0x3964260424d8546))) (q (q (w 0x108c214862084f7 0xdbe27289e0860f 0x35da1d9cc63097d 0x43c3bb43bd8dea) (w 0x139425f43dd8222 0x137423b84be87eb 0x107e6b88836880f 0x1a42210c6071141)) (q (w 0x4943a444258e7a 0x2e2c17e8d78884f 0x110648b88670d8a 0x295c530842702b9) (w 0xfc310442793a2 0x1d2201fc23f047a 0xf34661423d93e2 0x21f415f82270932)))) (q (q (q (w 0x104c6bc8d5909fa 0x219c54781390236 0x13641828173119e 0xf342258cc2847f) (w 0x156c15f82270932 0x312c6ac84fd10fa 0x5cc46788671af2 0x115640c84d9060a)) (q (w 0x341211fc23f1031 0x33bc36245ab8a62 0x1a6c15d85e718ae 0x222448b88cf10ce) (w 0x1b142d989928bcf 0xc0417e868f17ba 0x17ee48b886705e2 0x34c202806502a1))) (q (q (w 0x8a45398d05071e 0xd4c41d811f0a62 0xd0c62b83fd055e 0x24f42fd8d791ab2) (w 0x1b2c3a2892f0bce 0x271c397844b0c02 0x2e4c26284d309ae 0x238c25c84ff1a7e)) (q (w 0x245c46788670c0a 0x20640b988891232 0x19611f89351276 0x2064032805b11e9) (w 0xe0c2fd893c80b7 0x1b2c3a28c570bce 0x222448b88cf10ce 0x134c262893b02e6)))))))) (q (q (q (q (q (q (q (w 0x10542e5406589ae 0x24bc1008065081a 0x271c3978c550c02 0x13fc69f8b930f3e) (w 0x16c45d84b90aaa 0x20640b98889126a 0x5f445d405b847e 0x24f42e581f70402)) (q (w 0x148c29084191076 0x2f1421d4065881e 0x277a069c53b0eae 0x181447180d300ea) (w 0x1ad460f852681a7 0x34c45d8c5518ae 0x135c2a680650e8a 0x245c467886709a6))) (q (q (w 0x1444278881902e6 0x1e7c6bb873900b6 0x196444892f0aaa 0xe0c3f28dd11145) (w 0x35dc39c81730c9e 0xdd444040d39112 0x38d45968a1a82a3 0x35e460e8a03127a)) (q (w 0x245c4518bf502a2 0x1242e5440d863e 0xa2400b87bf1462 0x174c16f8c1d1b22) (w 0x103417b81b705b6 0x180c37489270f26 0x219c069826304ca 0x1b3438e893b122e)))) (q (q (q (w 0x15543cf813d0f1a 0x31544978201063e 0x5cc4448d770e72 0xd0c6d4893c881b) (w 0x54220acd79183a 0x98c132841505ee 0x35dc3668739122e 0x546444892f0402)) (q (w 0xd0c50182291279 0x13840a88381183e 0x1ce448c84dd1046 0x34a20ac31f1aee) (w 0x18145fe40d3863e 0x3072149c8890526 0xa4c49e834b0ca2 0x34c131826502a2))) (q (q (w 0x245c100840d082a 0x1ce449781731276 0x34e4448d770d9a 0x245c46784411a51) (w 0x1814471415182e6 0x98c29d877d02a2 0x1aba0a8c88904ca 0x71a149c3650bee)) (q (w 0x117466288f5186e 0x16cc31084f50bea 0x181447182931436 0x249c0a8893d184a) (w 0x24ec48c82610c06 0x34c45d853b0ece 0x5cc2ad84490826 0x7dc50541518a22))))) (q (q (q (q (w 0xbc417681ad0e9e 0xe041c188a30686 0x34c45d81510c9e 0x1444032855b0826) (w 0x8fc40c817300b6 0x18044448d770e72 0x91c30d405b926a 0xacc30282db11c6)) (q (w 0x35e4131826506ba 0x24bc6bb871d0c9e 0xd9c35785e30bda 0x144448b8867063e) (w 0x145c49e85191076 0x5cc44482f7126a 0x1b2c226855a80cb 0xd1462b86c50e8a))) (q (q (w 0x193c6bc826304ca 0x24d20a8c2f702e6 0x8fe47181c78c0a 0x145403288bb02a2) (w 0x245c46788670a26 0xacc16d40659112 0x1d1c49386c5036e 0x112c13182650c06)) (q (w 0x35e426984d70d8e 0x12e409e8b930c9e 0x24d448b88cf10ce 0x20640b9888905ee) (w 0x20644828065047e 0x2e2c365406580b6 0x18720a8c17317de 0x8fe2fb86210d02)))) (q (q (q (w 0x198428884c50c3d 0x11243b58b930ab6 0xd0c0a8893d047e 0x1d2c50d826104ca) (w 0xbc4184830d0706 0x246448b88cf10ce 0x14ec3be81731112 0x35720a8cd3f0e5e)) (q (w 0x2b742698cbd09ae 0x1444497813915f2 0x286c2fb86af0c02 0x1df44cd8771122e) (w 0x71c47181730a76 0x103640c805b120a 0x23d42d4824719ad 0x178c61b87930c36))) (q (q (w 0x249c3108da90dde 0x1dac2888513089a 0x198425c855b0c06 0x180434484c5125e) (w 0x245c46785b317ea 0x266c09e878d1232 0x98449d853b0efa 0xd7220ac88904ca)) (q (w 0x12e449785191362 0x198c3df84c507a2 0x105420682af1c6a 0x1e7c48b88670686) (w 0x115449d81510aaa 0x5cc29d877d1336 0x19445181c711c6 0x24f440c805b120a)))))) (q (q (q (q (q (w 0xabe444826504c6 0x12e42ad85130ec1 0xbf462b86c50d96 0x98c13282af06fe) (w 0x1cbc48b88cf10ce 0x14ec3be899b1a7e 0x241440c81731112 0xabe0e388e300b6)) (q (w 0xf4644482210e2d 0x156c289844d0e8d 0x1df44cd86cb0972 0xf44085440d8a76) (w 0x1554364888904c6 0x1d2c5c582ae87a3 0x219c36282fd0706 0x245c2068d3f0e5e))) (q (q (w 0x266c0a883d1119e 0x24ec482853b0efa 0x228c0e388e308aa 0x20640b9805b00ca) (w 0x9941808d5880b7 0x19402d893480cb 0x16e40c81731112 0x3ac365841b014d)) (q (w 0x14ec36c8b930ab6 0xd7430080d2814f 0x147428f8511120a 0x1b2c3a284b90a26) (w 0x65c053845108a6 0xbf445183d10d8a 0x193c08582f1060a 0x245c467886712a6)))) (q (q (q (w 0x22243fb826702e6 0xc1426c8968814f 0x29c40c40d382e6 0x1932053c93500b6) (w 0x16c053830102e6 0x10ea02dc8891032 0x142c1f385111376 0x2b3c50a40a78a1e)) (q (w 0x3ae02d8a6102f6 0x5ec5308ac50479 0xebc41d415180b6 0x16c1a5835b1176) (w 0x8f65dd87f6838f 0xabe50b888901d6 0xc0650b81c70215 0x8f2157c1c7055d))) (q (q (w 0x285c444823d82a2 0x1b9c10f4383838e 0x14ec46085c31af2 0x22ec08283d18a4a) (w 0x99c3fb817b084e 0x20ec1c189050602 0x233c43381c7055e 0x16c50b8889122e)) (q (w 0x20ec50c88ba838f 0x5ec07586cd084e 0x18043fb892f1aee 0x24d4482805b04ce) (w 0x8f450b810b1112 0x24d211eca171112 0x19d45dc42af8c02 0x172180c1df079e))))) (q (q (q (q (w 0x1abc2fa86050f8a 0xdc4af8ae68707 0x132c45188f50c06 0x17d41c1893b0802) (w 0x156c28884c50d5e 0xd0c02d89191726 0x254c49a82f104ce 0x5443fb82af047a)) (q (w 0x71c49e8889142e 0x71c3028e4e838f 0x280a0a8c151126a 0x16c0bd80eb084e) (w 0x349469d405b847a 0x16c48288e31c9e 0x544444853b0eae 0xabc49a892f0c0a))) (q (q (w 0x3ae2eb86ae80b7 0xb7a0a8c11112c5 0x133c5eb41c785f6 0x16e303805a847b) (w 0x1c32157c4f31281 0x16c49a42fb82da 0xe0e5d8843880b7 0x105618284cf12b1)) (q (w 0x25ea20cc6711af1 0x1194318441b9526 0x1e9435b8741050e 0x7742f587bf0f46) (w 0xf24024801b0456 0x1c2466682530e9e 0x1ec42aa878f1aee 0x158411d841109fe)))) (q (q (q (w 0x2744a58970850f 0x3072213cc7113c6 0x26c221cc34b1796 0x320456e44418bc6) (w 0x154c1f7894088a3 0xe9404a82e70992 0x115629d87670eae 0x5562a784b102a9)) (q (w 0x2bf404083a70879 0x154c263854f02d6 0x158c65243a78992 0x144c28a89cc88cb) (w 0xb9c05a8154899f 0x5561d28cc5074e 0x12c42e8808108a9 0x1d9c3b881550aa6))) (q (q (w 0x9e20aac53b0eae 0x6e41f742af855e 0x1bc421a843f07da 0x11342258551139a) (w 0x1dc43be878f055e 0x117c233853b0aaa 0x289440041b9874a 0x4746b388c3159e)) (q (w 0xde43da42af82c6 0x1fc0ff8109146e 0x5ac21982788213 0x741cf86b7099e) (w 0x1dc41d384b3015e 0x4243bc87570ece 0x4266bb8d3f0a76 0x42608481070811))))))) (q (q (q (q (q (q (w 0x9e613182650bd1 0xc9a173c47300b5 0xe9e1458ca5048e 0x22821f7c7590879) (w 0x1b7221ac81701be 0x1f4683445f8e2a 0x11ce21888a10fea 0x3fc1eb80230079)) (q (w 0x1c040b043d7897a 0x13765138620897b 0x38aa270c58119a1 0x16a27acd1f19ea) (w 0x157c31485518c82 0x1444533455388ba 0x172e4c8805a8b87 0x2b922f3c01316a5))) (q (q (w 0x11cc4704215842a 0x27a4541897c88e7 0x184c25e45eb8682 0x1ddc0648ea711ee) (w 0x17ac02d89291506 0x17ee13f813d0f66 0x24c42fd8a21120d 0x184c54187770192)) (q (w 0x1f6464745fb8c1a 0xd042f585fb1506 0x17ee04781608bd7 0xaba30ecae300b5) (w 0x5cc157461f81be 0xa2c17982068c53 0x1f4690420783b6 0x301c47046418e3e)))) (q (q (q (w 0x321453784b88c9b 0x11f402d465189b2 0xab631182ac88fb 0x16a14dc29b00b5) (w 0x18ec02d429f853e 0x18e631c805a8c77 0x199a31ec63d00b5 0x25f402d46638c46)) (q (w 0x18de31b805a8ccf 0xaaa319c63300b5 0x188c24542ab8c46 0x195e32b805a8917) (w 0x16a32ec65d00b5 0x188c242447788ee 0x120e241805a890b 0x16a240c48100b5))) (q (q (w 0xa8c02d46358c6a 0x196632c805a8547 0x16a153c2a700b5 0x2a6c02d42a5854a) (w 0x19d63118a6a8cd3 0x16a33ec6231599 0x2b4c02d468196a6 0x1a5e3118bd08d23)) (q (w 0x16a35cc70f00b5 0x188c5fe46dd95d2 0x1bbe3118b5e8dd3 0x2dfa386cb6f00b5) (w 0x188c2b6470f8c46 0x11ee23d805a8adb 0x16a1d0c3a100b5 0x188c5c647179412))))) (q (q (q (q (w 0x1c9e644805a8e33 0x16a398c6231829 0x31bc02d473d8f3a 0x1d263118c8e8e83) (w 0x1c8a3a8cc9d00b5 0x2acc02d47238c46 0x1d86636805a8eb3 0x16a3c9c98500b5)) (q (w 0x19ac02d479d93da 0x14f629e805a8cd7 0x24723d1cd0300b5 0x188c33247a58c46) (w 0x11a6234805a8ccb 0x16a3eccb1300b5 0x30c402d47e597fe 0x20063118cd88fef))) (q (q (w 0x292a0e8c1d100b5 0x188c51f48198c46 0x219e691805a9077 0x16a444cbf300b5) (w 0x345c02d48a39906 0x230e576805a9177 0x16a3edc7db00b5 0x34cc02d48cf9922)) (q (w 0x23d668d805a91c7 0x16a47bc623156d 0x360c02d4905969a 0x24664e9805a922f) (w 0x16a48ecc0b00b5 0x366c02d49279ad2 0x24d63118c28925f 0x336a3e8c6230fa1)))) (q (q (q (w 0x188c594493b8c46 0x257e735805a927b 0x2c9a2dac5b500b5 0x188c4ab49638c46) (w 0x14e311805292af 0x1c924b4c62313a9 0x188c39047258c46 0x55e31181568e43)) (q (w 0x16a4b6c9db00b5 0x4c02d42e585ca 0x25e66f5805a8027 0x16a14ac29500b5) (w 0x281402d43c7878e 0x7360e6805a92fb 0x16a4c2caa300b5 0x7a402d445788ae))) (q (q (w 0x26463118b6483d3 0x12222cfc6230b3d 0x188c52e44898c46 0x266e6d3805a9327) (w 0x16a4b5c96b00b5 0x188c63e49b193ea 0x274e622805a9377 0x1272073c0e700b5)) (q (w 0x4cc02d449d8c46 0x196e32d805a8267 0x27da4eac62317d9 0x2d8402d49db8c46) (w 0x8c6118805a93db 0x2d224fac62317d1 0x2cf402d49f78c46 0x28165b5805a9407)))))) (q (q (q (q (q (w 0x2a824ebc9d700b5 0x26bc02d4a098c46 0x8ce3118232935f 0x16a2dbc6230b6d) (w 0x11bc02d4a119956 0x285664f805a88df 0x16a32fc65f00b5 0xb2c02d448f891e)) (q (w 0xee61dc805a8597 0x16a299c53300b5 0x15a402d446388c6 0x27ee31189fa8ad3) (w 0x7ba1efc62307bd 0xb2402d41ef8c46 0x285e69c805a8593 0x16a311c623192d))) (q (q (w 0xecc02d49899312 0x28666b5805a8767 0x16a203c40700b5 0x363c02d424d849a) (w 0x179e2f3805a9437 0x16a513cdf300b5 0x25dc45c405b8e7e 0x7940bd803c8e7f)) (q (w 0x30400280fd01fe 0x30409b403d85c6 0x38d434782ad007a 0xd246bc403d861e) (w 0x2c1b283388183 0x238c3a88bfb0c6a 0x11dc12d86130ade 0x4dc54484b8826f)))) (q (q (q (w 0x25c0af81630276 0x2a7c4fb84c50382 0x13045418129000a 0x181c4b941378052) (w 0x184c3038a751726 0x25c0af81630276 0x1e0a0e0ca830252 0xbb452782c1066a)) (q (w 0x96e6be825e83cb 0x122c47142ad866a 0x273c53d800719fa 0x2552171c0050006) (w 0x7d2171c2e31512 0x82419982e30062 0xc6461f825b04ae 0x58c09d827703ca))) (q (q (w 0x183430886070ade 0x3a6c09b8a830252 0x79604b815f0382 0x96e33f8ac7097d) (w 0x28240fa8683097d 0x142fe879d04b6 0x12fc22e840884ef 0x2a2425c84c51206)) (q (w 0xedc13b42e38c0e 0x282400384c30062 0xb8c2fe879d195e 0x1412b82090666) (w 0x1834303856f0206 0x1a12bc6130c22 0x22c13789a11812 0x4ec12b825f0672))))) (q (q (q (q (w 0x181c0b18a830252 0x57c5bc81370c22 0x70474d81e5012e 0x1c58386888277) (w 0x22c13789a109c2 0x2de409d833504be 0x4dc30886071506 0x79404b81c11d36)) (q (w 0x293c17882ac8117 0x2a0c09b808b05da 0x22e04b815f02c6 0x4de3b086a30679) (w 0x12d209dc51b08a1 0x40c2a8845d1902 0x1dfc4f2884f07da 0x63c0c886130c1a))) (q (q (w 0x70609081250116 0x704094861302ad 0x706308808b0242 0x376a0f2c47d1441) (w 0x2b6a12bc08b0382 0xb4c1a086230116 0x5fa12fc1c118b2 0x32c09f84bf01e2)) (q (w 0x58412e825e81e3 0x1204078413f8382 0x274409f82a70ec2 0x70412b8161011e) (w 0x9745d68ada81e3 0x95e4f18846827f 0x7040b0808b027d 0x22e04580f104ae)))) (q (q (q (w 0x22a078c2610215 0x164c3e3408b93d2 0x70622481ec827f 0x97e54189e70315) (w 0x3582137c61b1125 0x35da13bc5550ac2 0x9bc44f42ad8e12 0x196c2b5890484df)) (q (w 0x20dc2ca883485c7 0x22dc2ca88b48633 0x3b622f80ec8667 0x2b5219acd711079) (w 0x3864447445f8342 0x12e228dc8b7116a 0x2b0425c45938a22 0x196e3dc8d728c37))) (q (q (w 0x18f23a8c28b15a1 0x30fc27c4783977a 0x1df42a285488f8f 0x1eba2a2c53b0ee2) (w 0x13142c948e38c1a 0x28c6412816d1413 0x1aba51fcb091049 0x309453982ab10d2)) (q (w 0x15b644d88230ada 0x2282434c5f51141 0x156c085844915ae 0xd0c43486a90cfe) (w 0x226c41184c50ada 0x225c28c84b88adb 0x22c51884c50ada 0x2094272880502ce))))))))) (q (q (q (q (q (q (q (q (w 0x15b446088a68adb 0x2094272880502ce 0x183c4494167898a 0x253c61f89588adb) (w 0x19fe45284c51136 0x19fc434c7191141 0x59c0b68a3f114e 0x225a0b3c8251462)) (q (w 0x223c2ff88a112d2 0xbf413187be8cff 0x35e43e6806504ee 0xd244228603113a) (w 0x5b444f840b111e 0x201445087af1a4e 0x229c412867f09ca 0x19fe3d781671a4e))) (q (q (w 0x19fc518c6011141 0x5b46bc44218842 0x208c4a78c3f0cff 0x223c41283491136) (w 0x5b4460416782ce 0x59c2108825098a 0x10861c78e4082cf 0x181402e849b0dd1)) (q (w 0x14440b384eb0c02 0x1ba64128519112e 0x180c44e8c430059 0x1bc44c813d0f1a) (w 0x224c33688a102ce 0x224c22687450f2a 0x148c44888990c0a 0x228437486010a3e)))) (q (q (q (w 0x2a3c41284c50236 0x12e2016c82502da 0x1314412816782da 0x126c387402d805a) (w 0x1f1c45245078a0e 0x2e5c6ac46e9898a 0x10643388747068e 0x173220cc6470c92)) (q (w 0x1ebc2c48d270866 0x181c44f8c430b42 0x180c3008621113a 0x1e7c09e878d1142) (w 0x13142ad84490aaa 0xe5425483e28867 0x21404488468b13 0x18e622e86388c8f))) (q (q (w 0x211a338c07d0df9 0x145c5c9470f9cea 0xe046108dc08e8f 0x21ac41e87f90a56) (w 0x1cbc26588d11236 0x1f1e3708d3f0972 0x20f435a8a0b1179 0x385c11b86e10802)) (q (w 0x67c0d2826104e6 0x1d7a51fc531034e 0x39cc2278a4b84ce 0x32fa52bc8e50ff2) (w 0x295c22d86210b42 0x1bc445892911ca 0x180c303860505a6 0x39dc2c6488b8bee))))) (q (q (q (q (w 0x4f4553878d0892 0x1ebc0db8511074a 0x12e252bc5f70c0e 0x20d252ec4cb1c1e) (w 0x132c52e8a5702ce 0x28fc30286031116 0x14c428882d300de 0x251a0b3c1a70a52)) (q (w 0x342a445ca43136a 0x14b40d3816708fa 0x228c172850a82cf 0x251e17c84fc9147) (w 0x26d6169806f0996 0xdfc2b180810d6d 0x28ec6b18d3502da 0x23944948d31117a))) (q (q (w 0x246c435883d1262 0x1c2439c82d311a2 0x1bc4da8d770e3a 0x11f416986070f5e) (w 0x18143008bdb1146 0x2a043218343165a 0x59c35782d30526 0x18820b3c6030bee)) (q (w 0x8dc42e85b117c2 0x284432b87f70a5a 0x59e2fb81a702ce 0x8e434782f103e1) (w 0x2e4c22486211c2e 0x16c40d3819f034a 0x35f20f8cd770e72 0x16c42fb86211b86)))) (q (q (q (w 0x14440f885288473 0x4e20f8c5f7034e 0x1de428881f1098a 0x116c5aa41f19a7e) (w 0x116c37081f088b7 0x17dc0d385290b62 0x117463b41f18a62 0xa2c3e7862f0206)) (q (w 0x16c430387af0a36 0x190c0d382d30b42 0x180409e87b30f1a 0x1abc1a18a810c06) (w 0x59c0f882930bee 0xe042ee848c8c5f 0x2eec3f4485d8516 0x181c37087af10ba))) (q (q (w 0x1ce431786210ed6 0x8dc33086011aee 0x2cb41498a810686 0x17dc0d381f10d5e) (w 0xcbc33f41f182ce 0x2a44491462f904e 0xa2c19385dd148e 0x35dc38e86cd0c5e)) (q (w 0xb4c30386010f5e 0x19941b583650686 0x59e301816703e2 0xa2c45e88ad09f9) (w 0xc5c07e41f189f6 0x18be0cf82d3034a 0x1d9c3e08bb50ab9 0x187c688871b0e2a)))))) (q (q (q (q (q (w 0x58c3178e9f1966 0x21fa2aec2d300de 0x59c2ae462f86d6 0x199431786968abb) (w 0x59c1c8c3910bee 0x116413982228c5f 0x198c1cd83710dc2 0x17dc0d3819f034a)) (q (w 0x19fe0b6883c8cc7 0x22b4258828b1749 0xdc433f84fd03e2 0x157431786630956) (w 0x7c6169806f0bee 0x11245408511154d 0x1b8433f82730446 0x1bc2fb819f06e2))) (q (q (w 0xe440f8864305a6 0xdac33241f182ce 0x188411b866486e3 0x128c275839b07c2) (w 0x2a042fb81a7128a 0x7c60d281f10cea 0xe460d283651031 0x1ba0f8c5f703e2)) (q (w 0x17dc35586430d9e 0x86a1f0cd5705a6 0x1a41218acf12b6 0x21fc22c82228957) (w 0x181c255455d8a72 0x157413986010bee 0x1abc355865d04e6 0xf840cf85f702ce)))) (q (q (q (w 0x88a1f0c16303e2 0x67c01f8adf0072 0x16246fd4039846e 0xe43b5865d0d52) (w 0xf841b583170dc2 0x67c0d282d303e2 0xfe0b185f7034e 0x253c07e84a1097d)) (q (w 0x11646fd876b02c6 0x17dc0d386e10072 0x69418b836b02c6 0x4a01cc2d3033e) (w 0x17dc33286af0c0a 0x59c01f803901fb 0xfe0b18b7a8073 0x66a0f8c11102b5))) (q (q (w 0xbe433f403f807e 0x86c1218069046f 0x17dc13986070c02 0x58c01c89d10012) (w 0x283c1f1814c80d3 0x1a437080cd021e 0xe452182f1034e 0x113c553406982c6)) (q (w 0x2cb42888605189a 0x1bc6d986e11aae 0xe4169816701fa 0x290c034803f14c2) (w 0x2a74121403f8072 0x17dc139808500ce 0xe41b5823680cf 0x5b44134039807e))))) (q (q (q (q (w 0x4240aa81b8807f 0x207c4188829106a 0x1bc034cc2d02da 0xb4c50885e70a22) (w 0x3f670785550eaa 0x1f3c30085dd15ed 0x1b3401f80fd0516 0x181430387af1aee)) (q (w 0x180c1a181670bee 0x3f601c836506d6 0x4264e88a610335 0x1a4037894f0075) (w 0x383c169851110fe 0x86c121806d0d5e 0x19c3d78109007e 0x15543aa81630c0e))) (q (q (w 0x180430286031bf6 0x3f40d386e104e6 0x116a01dc5f702ce 0x2f8c59640678b62) (w 0x1a62fb81a700ce 0x117423384bf00dd 0x16c43438643174a 0x2cb429a8be3163e)) (q (w 0x5cc15787e90516 0x1fdc0d382d302ea 0x31ac0b1895b0bee 0x59c01d80fd00d2) (w 0x8e45f140398072 0xee5968039034e 0xe401d844912fd 0x2cb42888c01165a)))) (q (q (q (w 0x119c5d2403b8072 0x22f46c5892880d3 0x42601d837081fb 0x35f42d081c10c41) (w 0x1f0c3bc82f90cf2 0x144401c813d1a7e 0xdac35586430d5e 0x37d403741558bee)) (q (w 0x116c47280130b42 0xd720dcc2d30c0a 0x99c61082f31b16 0x6e46da87f90636) (w 0x4f439c87090f1a 0x24c449482291aee 0x1ebc0aa891b10d6 0x69c16986930c0e))) (q (q (w 0x4c401c8167043a 0x42435785330076 0x1804301836b0bee 0x22f4456861a8077) (w 0x55619a89068213 0x2e4c6c28e951079 0x20ac06088aa8373 0x86e1a487ce8183)) (q (w 0x1ee43cb8ce31ae5 0xbcc17a86ed0d8a 0x33d412483a8846f 0x181430388ab0f5e) (w 0x35e41a186af0a22 0x22dc45782371ab2 0x1a4c45888a91092 0x1e3401c85f7043a))))))) (q (q (q (q (q (q (w 0x15543cf813d0f66 0x9946b7423982ce 0x2e9c157c1b70487 0x356430387af036e) (w 0xcd609e878d043a 0xcd411b82d5174d 0x190c31681870506 0x1a4c11c83650d56)) (q (w 0x1e3401c85f7043a 0x237a11cc13d0f66 0x16c412d43358c0a 0x7dc037874f091a) (w 0xcd4218823317a6 0x190c33087af036e 0x1abc35586070a22 0x15846bf890106ca))) (q (q (w 0x19b42fb82d30472 0x30ea11cc1670c02 0x17dc3328391065e 0x188412d806e866b) (w 0x1814033876b17a6 0x69c6be89530fe2 0x190c357851111fe 0xd942fb86ab0cc2)) (q (w 0x27e41fa806e80cf 0x96e47f8af908ba 0x204c12d860511b9 0x14443d7806705ee) (w 0x248c1b286af0c0e 0xcd43008239116a 0x59c01c85f705a6 0x3a1410d883480cf)))) (q (q (q (w 0x180439a82368437 0xbe4082818511f6 0xd244108a77064e 0xa2c01c821d0d26) (w 0x1e346bb86cd0e72 0x19c10d813d0f66 0x20da11cc1670076 0x18043c5425b8ac2)) (q (w 0xcd62fb86ab0c86 0x180417c825b046d 0x20c419a83431af2 0x1ecc10d8239103e) (w 0x19c145813d0f1a 0xec01c821d0d26 0x414483406782ce 0x19e30180668437))) (q (q (w 0x262210dc21b1079 0x8e65ed84b9098a 0x96e50885110cae 0xb4c12d8ce90435) (w 0x19c01d803902ce 0x28f46bc421b863e 0x181c3d786011a92 0x8e210dc21b0072)) (q (w 0x28442888657063e 0x19c01c82d30436 0x14e407883068437 0x3c643f86dd0b76) (w 0x3c4149832f1af1 0x67c169860317b6 0x19c01d803902ce 0x1f1c03740f18436))))) (q (q (q (q (w 0x1fdc1b2825a8437 0xe42fb82d301e2 0x4c10d403980ce 0x102c288821d0c0a) (w 0x88c13982d304c2 0x1aac25385390846 0x1abc0b3887f033e 0xe41a187f70076)) (q (w 0x28ca01cc0670bee 0x5b441a403b836a 0x1c9c17288ce80cf 0x59e44d812901e3) (w 0x59e0b3889b119d 0x59e0b38bdb1141 0x224c10dc6051141 0x180c5c08cfe843b))) (q (q (w 0x2cc444b821d1142 0x105c25c8511005a 0x1bc09e8765098a 0x88e44d8b1f1046) (w 0x33fc5f884610a4d 0x180c4488899113a 0x4c4262844d1142 0x1bc58f8413005a)) (q (w 0x166211cc89b1046 0xe8a12dc4610932 0x8e410e42e5879a 0x105c2ad84b90446) (w 0x88e09e8765098a 0x11ac432834f0521 0x166431686770562 0x1d1468084f90e22)))) (q (q (q (w 0x310c12d82e50a4e 0x22444228899113a 0x12e4209802d0262 0x1f0c26284170ab6) (w 0x271c09e87b30f1a 0x8e644f88a509fe 0xf343a287950b4d 0x226428e8d010cee)) (q (w 0x229420984c51122 0x1ab428086748523 0x14440168c3910f6 0xa3c083832c8563) (w 0x1b6c0cb80e503fa 0xf1444f84cf0e8a 0x2e6c5e38601003a 0xbfc4a7806f1142))) (q (q (w 0x226461f83050606 0x156c44d8891108a 0x4f43b285150a26 0x223c45284ff134e) (w 0x88c59888a70562 0x225c20b84c50972 0x13f41e6841881cb 0x211444c80e510fa)) (q (w 0x229428a855b1122 0x2cc445382b1111e 0x105c26284b90446 0xf3429340e5912e) (w 0x1ba461f8a3510fa 0xb409888911132 0x156c209813d0f86 0x229420b84c50972)))))) (q (q (q (q (q (w 0x15b43058238820f 0x88c07284f10862 0x227411a850a8473 0x1bc11c88930eea) (w 0x12e4288889b129e 0x4f43b28417098a 0x41c072802d022a 0x39607284f10446)) (q (w 0x852083c7751885 0x18ac2af8107186a 0x226429384990922 0x14d420581311122) (w 0x229c27880e5005a 0x1ecc20b84c50972 0x113410e4215827a 0x105c262855b042a))) (q (q (w 0xb429a8868842b 0x13cc3dd421d81ca 0x8ec22985130f66 0x310c2ad84b9027a) (w 0x227c20b88911132 0x46c4f986f28447 0x183c449844f00fa 0x21cc20b8d270446)) (q (w 0x88e336840b1462 0xda462d82750865 0x228459685f50d5e 0x3940168535082e) (w 0x1dd4621823a846b 0xf9c1fb889f1a4e 0x9da11cc87301ca 0x178c2f8889f1a4e)))) (q (q (q (w 0x8e4307842f113a 0x1ac22482351126 0x87426282230fce 0xb429a8215112e) (w 0x156c0728873114e 0x228210ac417098a 0x229c10a83670452 0xe541c7802d1136)) (q (w 0x1584148421581ca 0xf341c6875d017e 0x156c45287c30cee 0x1ecc448840b1132) (w 0x340425c851d027a 0x12bc20b84c51662 0x227a05fc0e509d6 0x2fe10a80bf1462))) (q (q (w 0x41e4508601020d 0x227c3ba86951139 0x1ecc3c680bf0cda 0x41c27f879b027a) (w 0xe343ae8d430f2a 0x2cc410d8893089a 0x12e428e88990ab6 0x102c10a8417098a)) (q (w 0x10ba05fc89101ca 0x1ac05f83f90bde 0x86c449844f0fce 0x225c28884491142) (w 0x131459884b90ab6 0x854072802d082e 0x5dc50f8496817f 0x1f9a083c4210fa6))))) (q (q (q (q (w 0x57c449817902e2 0x201426280970c26 0x39405f810709ca 0x5c45424215805a) (w 0x201426281790fce 0x39405f810709ca 0x289412b4107805a 0xb410a810702a2)) (q (w 0x26643874107817e 0x5dc2ad8151143e 0x105c262810709da 0x3941ca838f005a) (w 0x19d2016c0bf048a 0x5d43f440bf8d06 0x41e0ba8db681cb 0x3a10ac1250e91))) (q (q (w 0x318441c400f82ea 0xc144a9421b9172 0x88e17c837e843b 0x212a11acb9d0a75) (w 0x1cc211cc123024e 0x2674223428f804a 0x180c48642918446 0xc0e178837c8563)) (q (w 0x331416d82f11961 0x236c3638765036e 0x181409e87af1a5e 0x226c42986070c06) (w 0x1f643d1827f08ba 0x15ec0d489d71b5a 0xc1e0d385810346 0x7dc2e684370ba5)))) (q (q (q (w 0x27641b9811f13ea 0xb4c0db82ab0b2a 0x15843d781a70352 0xcb627f879b1222) (w 0xd040b18b951629 0xdcc178811f1af2 0x6a44ec82e90686 0x9c4408432f834e)) (q (w 0x19f41878511098a 0x11743d2805d13aa 0xcbc13f86310c5a 0x4f43d9832d1136) (w 0x34bc46d880b0ac2 0x181c30186051222 0x15f41cc83970c02 0x6a40d381a3060e))) (q (q (w 0x2b7403a8a48860f 0x15c430288db0752 0x23f428b88c710b2 0x69c0d18871060e) (w 0xc1e27f876f0352 0xac418386011221 0x260417889608563 0x6dc09e86c705b6)) (q (w 0x181c3d786031a5e 0x226c0d381a90346 0xac44eb87d904fe 0x24ea158c5810af6) (w 0xc0e0d481a30606 0xc1e4eb827f0acd 0xd2c3c2889b0606 0xc0e3d788b30402)))))))) (q (q (q (q (q (q (w 0xc1e4598201060d 0x26f437181310219 0x1341f684f518ae 0x2ec142810307ce) (w 0x17746a4823b0f36 0xc0c183856109fe 0x244469788db0402 0x1ebc30086030c0a)) (q (w 0xac4459834b0c0e 0x21642b8839710e2 0x2ee0d381a90346 0x14c427f879b09e9) (w 0x26e4697836d0ac2 0x6a43018605139e 0x80405d81a70346 0xc7c3d786011222))) (q (q (w 0x177448841a38c0e 0xd0c30387af0c02 0x68c4eb89cf04fe 0x2f9c5c941a38176) (w 0xd0c2bf857d0216 0x20cc0b689b90a22 0x68c45989cf06ce 0xc3c4c740bb8176)) (q (w 0x2ee05d89148347 0x2af20d3ca950701 0x55445e41a98cae 0xac6245801282ab) (w 0x1c2421e8d2104a1 0xc0e29d8d770eae 0x1d3c6bb864118fd 0xcb605d839a860f)))) (q (q (q (w 0x14a2197c0bb129d 0x2ec57343358176 0x1e05d800686d7 0x1c321b6c0bb1045) (w 0x2ec23d43718176 0xe3605d8b1e86e7 0x1f8a1c8c0bb17c5 0x2ec4e043958176)) (q (w 0xe6605d8c76872f 0x33ea0f5c0bb03d5 0x2ec684439b8176 0xf3605d8d0a8747) (w 0x233a1f0c0bb1185 0x2ec68e43e38176 0x6c605d81b087eb 0x2692188c0bb0621))) (q (q (w 0x2ec59b43f78176 0x106605d87c487f3 0x27b2005c0bb0015 0x2ec237442f8176) (w 0x10de05d8a148867 0x8a222cc0bb091d 0x2ec23142298176 0x3605d800c88b7)) (q (w 0x3c2231c0bb1649 0x37c0e340bb8176 0x71e296845a81e3 0xbb2217c42f0ad5) (w 0xc260d283090746 0xe2c1c384b70f5d 0x81c60f43a39152 0x163a103c34b183a))))) (q (q (q (q (w 0x21dc0db846f987a 0x23241c583850c0e 0xe8a23dc8cd0c06 0x123646588cd0c0e) (w 0x224424681290461 0x1236466860108f6 0x123e1c4838715f5 0x181c1d186011195)) (q (w 0xe8c15189948747 0x12d428c81031052 0xe1c29d877102d6 0x224424688c50712) (w 0x30341b6438788f6 0x10e21d1c6570592 0x123c46944a1898a 0x233424688c5070e))) (q (q (w 0xe241c58b90870f 0x11ba1c3c27f070e 0x23321c2c38b070a 0x6b41c288c90c06) (w 0x11ec448838705de 0x17629f805c870b 0x57a1c3c6431831 0x4c1d1438982f2)) (q (w 0xe8e43080068717 0x7b2237c1351171 0x2240b0447b8896 0xaaa247c129091b) (w 0x5e45a244a78a02 0x12fc2518cfc8957 0x16d45ac88668947 0x1fd40ba8400896f)))) (q (q (q (w 0x1efa267c9371142 0x2df2275c22b04ca 0x43c00480051452 0x98c15986c489db) (w 0x103427d8d7900ca 0xe140b982f70c9e 0x13ce0b2882082e7 0x240a27acacf1355)) (q (w 0x22e227cc4b90a32 0x24e44508937196a 0x34fc3978d4c8a53 0x20403f86b68a67) (w 0xc84570455d870a 0x1574129856d83ee 0x9fc05b82b318a2 0x321c16f82db0802))) (q (q (w 0x218c4508773126e 0x4f436388e11226 0x14cc1a185550d92 0x9fc1a1856c8ae3) (w 0x240c4b981488adb 0x1141c4873f13be 0x174c00b86b70092 0x23ac49280910ada)) (q (w 0xb7c05b84ff0ede 0xacc6288773190e 0x14cc09e86c7110e 0x228412284011226) (w 0x5e1c28863126e 0x1b12022c179177d 0x244c1c2840d00ca 0x126714881710c6)))))) (q (q (q (q (q (w 0x228421a892f1115 0x1bec0de414993a6 0x1034327874f01ba 0x21ec13f81491736) (w 0x22e441c8d4b0226 0xd5c110822d1272 0x64c1ac834704c6 0x13c440b88f31226)) (q (w 0xe1473183430b06 0x10d407682dc81bb 0x44c03489d31142 0xaf415f88391172) (w 0xbf41a983450566 0x23cc73180dd0092 0x15aa024c343102e 0x18342b540698c02))) (q (q (w 0x3b618483a281bb 0x5260b5854d1281 0x216a0b5c6430c75 0x64e0c181891bf2) (w 0x46a0dec4cb0235 0x29d42e84221899a 0xe6c63c422d91c2 0x40c38b42bd800e)) (q (w 0x1dc44b984b506ce 0x2bec49c853b15f2 0xfb41df84c308ba 0x4c304892d1206) (w 0x183c47043098862 0x2a5412743098612 0x1d321acc7af0c9a 0x35e2095c12b025a)))) (q (q (q (w 0x76c44043a38e7e 0x1ce4366838106fe 0x15ee09a8aca8adb 0x28b22bec12307c5) (w 0x23cc09184351cc6 0x9fc01a457f8afa 0x8ec2af855112d6 0x27ac49687af1c4a)) (q (w 0x29d22c0c8b907f6 0xf9c5c985810da6 0x15fc28585110a1e 0x1a7a2bfc4830246) (w 0x27c22c0c6430dd6 0x15fe2bf858982c6 0xa442cccddf0e7d 0x1e0439c88a10a52))) (q (q (w 0x142c2888937088e 0x15f447984830246 0x48c6ef86d10afe 0x16246bc42918906) (w 0x321c14889390696 0x1602148c2d31172 0x120c152863d0696 0x15fc14845299272)) (q (w 0x14a445c42919142 0x15f674884b88a53 0x142c28885290b96 0xa44152812307c6) (w 0x1542148c5890906 0xa4400286670bbe 0x2409184830a1e 0x15ac3078a208a53))))) (q (q (q (q (w 0x199c24185510a52 0x48c00280090522 0x1d453a80a68523 0x27c40b0816302f6) (w 0x29e47080c90246 0x1444294ce630d09 0x48c69f87790a16 0x29922bfc0a70192)) (q (w 0x15fc0f5c12303d6 0xf34285457f8192 0xf3606481231556 0x24e22c0c9eb0f5d) (w 0x17742cc85898696 0x9fc2c0892d1172 0x324091857f07f6 0x166609189ea8aff))) (q (q (w 0x93c12882f30075 0x1fd454989531842 0x244c4ef80750122 0x15543648d3f0e5e) (w 0x16643d78b35070a 0x228405983fb125a 0x48c064857f0542 0x169e2b888e28077)) (q (w 0x35e417b8c6502b5 0x48c49a8343034e 0x34fc39788a10522 0x2884150829d0c1a) (w 0x3242bf803b166a 0x14a22ddc1230012 0x1b241ac815b02f6 0x84429d85550efa)))) (q (q (q (w 0x29c428885bb03ee 0x324004803b1442 0xee1e6857f0246 0x84600482a10af5) (w 0x158411d8e250b01 0x48c1fd892d124a 0xf9c108860f0522 0x84609183fb0a1e)) (q (w 0x2c0c1a185991a31 0x2444ef43598192 0xf3459a8358879b 0xab44bd43598246) (w 0x183c02942ad925a 0xa441ac8599000a 0x183c350863080a7 0x1ec402988a10516))) (q (w 0x22e422e892d09fe 0x14e305829106b2 0x377c01a42118422 0x177439f812300a6) (w 0x389410888a10516 0xfec49682910f5e 0x184c45c812300a6 0x6b))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,98967590600839),(5,98967590600871),(6,626446022704158281875865084041),(7,657604719695413281),(9,995415378846400626),(10,24846642993039092099235815724867576661325478240270),(11,74962256289204115379445792),(16,963884132261617799),(21,136903090692231),(22,119309226369078),(23,1135033560404377661),(25,13318999609771288756258),(26,1080984320985219219),(27,126456119214201),(28,139104395567159),(29,131956093640851),(30,5132066189152294008878099034480755),(31,102265050841121),(32,6752323570481717518472),(33,120408805433478),(34,86321528971406),(36,4868350297857690316886413148545056),(40,2312442299146564760276648040136722),(41,1080984321253826707),(45,100617461899378),(46,623992510040907897224212086940),(49,1117019163707261062),(50,25841274978329),(51,126454307012641),(52,16175120611),(55,14362787926),(56,774704908217745549),(61,12322888955985366491143),(67,1117024664419754118),(69,14429937839),(70,76473561092620302077370516),(74,463919145969901590),(77,120409141239947),(79,11806479189566281744401),(80,15791237118816493502490),(81,7969898749689559416977),(82,1139531114798727325),(83,8855423556960690315411),(85,129207382007947),(87,1540279456911474758),(93,8338914727845095194738),(95,1103501218133999731),(96,7600896313666168094752),(98,8486430116046624153744),(105,544979538531262481),(110,15436898479),(114,102264245534753),(115,132503701987442),(117,9335043406478376927403),(118,1121499123834781831),(120,11437526309087280939033),(125,972877036053012616),(126,6125901788082387373775800200724527),(131,1135026962529230881),(132,74961444560395731504414752),(133,4026925088),(139,104576326629737570555781146),(140,1080977172011884625),(141,193519952724000),(142,10201727009),(149,1080984319642787974),(153,102816619053134),(154,131953946189999),(155,6936818041062712983666),(156,193520221224992),(157,4612167953620597448730),(158,420),(159,37782326473739374294351901),(160,72544146400066922349740170),(162,1135020366264647741),(164,856755455849129258633535242310),(165,66496823744058005826723980),(167,7018293144695921571928420030791706),(168,96218006134923),(170,104581233963612967367802962),(171,69521278376644494291419251),(179,986406528108871734),(181,124256760275058),(183,30789479899153),(184,48383813427217),(185,247615513834305575259969101846),(190,139100771664029),(192,80273610948643),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,1612415116274950179),(202,3394556734618204373009),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(209,1121523864993980569),(211,11806997166751857737760),(212,76473745650164371560136818),(213,194621209362531),(216,9334894775043940892811),(217,13208413748962376736809),(220,9150566931046450462752),(221,4612208486017848016928),(222,1585333595127021600),(223,9298212941231439978587),(224,193528072994848),(227,76473745564589931191795826),(230,9187537010630480781426),(231,1035923583082487942),(232,1139534962686836850),(234,411078048925822023393198867443441444667426),(235,846853145309220565352855535686),(236,1139540462124204220),(240,12282372265),(242,70730241089747271422132338),(244,76473745650164368942637170),(245,986406529988673683),(246,193520221159456),(247,837770147750010995),(248,10738704523),(258,13355924648406880313355),(259,53175488817531951890484527190117826592),(266,842273197621600371),(267,1053937981860438154),(268,1053944578930204810),(269,72542412068284745990684704),(270,544961395582771217),(271,25942769225122153660669548427196984680334556897306),(272,1585314902959194137),(273,1441218405239021600),(274,96217737674904),(276,9335137985368885264541),(278,100954161302797611661189134),(280,102816619380850),(281,9334894774494520754291),(282,47834259308566),(283,4126125166683064173639764228620411048397471778),(284,986390583378493498),(285,58830449360938),(286,12618117929805699014681),(287,626472924402940925382088851629),(288,9335151500564874297500),(289,487304289940056460222226387314046782455842),(294,8338910223695779127410),(299,80273610948662),(301,517967839459205205),(303,96218475872402),(310,247603725700719154157431570448),(311,70729761325728686972256298),(312,6174736409),(315,517973337956999210),(316,32947139636544433706885154),(317,8486475169635084075175),(318,139102919409821),(323,1382802750310584181911351040286974821047517218),(327,6863013034425708503155),(329,1139543211641364653),(330,9335110950026084720754),(332,100617461899411),(333,100617462112370),(335,102816485367922),(337,102816619585650),(338,100617327632498),(339,102816350888050),(340,1540279456911376406),(341,819754100241612915),(342,8855491030132204101646),(343,487304289940056460222337081290387634880546),(344,66801195282514881545879698),(348,14832820437),(349,14020966716625668972576),(350,76471457997162163891142791),(356,1139547609688113266),(357,1139547609419292786),(360,68726725247035),(364,1504253408134668358),(369,9187564044872695849074),(370,13208332681419567013961),(371,9335174026812032729202),(373,10335953035),(381,6107562013),(384,31737992514565309171515449),(385,569514684465960249142689521678),(387,69520835506133846121111594),(388,72544072554542733112434802),(392,1121498023584948377),(396,70730646652354481600380956),(397,1441182670238515217),(401,549957784193497929607120731413282958934050),(406,14228750536),(407,119311441690777),(409,70730646787462470421659686),(410,139103053766856),(411,846779546229489707),(422,11585118260682304167978),(423,14020088509751536082989),(430,2515266397298923014271456770277404),(437,118211191816345),(438,136903762043084),(439,1121516718168154259),(440,9335174018015335997554),(441,76473745654661923538010226),(446,4026990640),(449,481935193277063238),(450,67),(451,136897050124345),(452,10537279630),(453,76473745654661374050680946),(454,136903761952921),(456,139103053611165),(457,9298280541962477576307),(458,98968060395688),(459,1139531116342493384),(460,1139531116342476954),(461,842273747646120104),(464,9003029041347177382002),(465,1080966175619743776),(467,6369444173129812637842476311650351),(468,19109822912281631034617071769791774734),(470,102814740168737),(471,12550643865),(473,9298276030116445962354),(476,8634044614227690414194),(478,824185123242246158),(483,127243907139973097386860582),(488,2535548808413805732673688350990362),(489,8892321555856643178700),(490,14430118089),(491,534855084482549830733255573648),(494,1116979029653635192),(495,1666451723256750181),(496,9335174027361318928498),(497,120410952908914),(503,1945599024791339022),(505,454634856505781752285016908601761049657410),(506,98967590625448),(507,8080516178031825715357),(508,1139513522344231051),(509,1058466323049865370),(510,1139547609620979900),(512,66524144861216),(513,995415378242396298),(515,136903627808882),(516,50583642456090),(518,123314123359377918959812633),(522,9335043359741346840601),(523,12214255649),(524,9187564034978970435768),(525,91282754466637057448337422),(526,1558330689396105298),(527,104580717175511741775888443),(528,136354006147224),(530,75264635254997320633229446),(531,534855083633995103040919691402),(535,626472924144799119783128162418),(537,9335173996571838972018),(538,1080963976328306711),(539,9335174016363585175666),(540,940931153109909574209830871072),(541,1504246261309063182),(542,1504246261309030414),(543,1504245711217672206),(544,109416530913750071848165423),(545,76473192009122789901680778),(546,15705333967),(547,1585333595462623264),(552,481935743771074586),(554,2089335804690251615226250368565254),(555,120960977100914),(556,76473745587108476802629746),(557,76473745564587181741637746),(559,9335174029561080242357),(561,64987289796530653948436616),(562,64473846090296095888964230058988584994),(564,102816686727282),(566,414379548256632861),(567,131953677688890),(568,282280555386464868729455443995),(569,4868347819560867150236207146205231),(571,118211795902578),(573,1585317651671523360),(574,120410953375858),(576,118211661160562),(577,120410684416114),(578,981902380739747955),(579,121510397894811),(580,579422134970316159343226077299),(581,981901281160478835),(582,10335953031),(583,120409073787015),(587,819741454247182390),(590,8670811987839701573747),(592,940931153109499728501596971040),(593,1117014218052878488),(594,968376736571383963),(595,9335043393282626437235),(597,12282208401),(598,4243215057748501389391),(601,1540279456911474710),(602,1558295504352788506),(603,626472924144713527747822157938),(604,6174736416),(605,414379548256632864),(606,1035946125889749146),(615,1117024661198209072),(621,2434136767347830231678982132613144),(622,623994626214584615929455706284),(624,134702188298408),(629,37480722140563735369343010),(630,113261375889555),(633,1441184320109912089),(634,9297866158565191893116),(635,986373540344283169),(636,1080983763242188829),(637,30790016974870),(638,66528238829624),(639,416),(640,139102986346675),(643,8117553800061971415155),(644,132503433339027),(653,7261682063565781206096727329161263),(659,2515266406971510306941989988876316),(660,1585399024592289884),(661,15052993573043837698114),(665,1117024661197520928),(669,428),(670,120411020517490),(672,68727262109756),(673,871585959134056323021737222176),(674,2454456318477427859907135211257862),(675,827014676889565655717609332750),(676,57491443542417847953778846112267059206),(677,34760565381070958293868591),(680,124258908258418),(681,97863179329587),(682,424),(683,517946396431958042),(684,12323397936965327913039),(685,5906235424),(686,14351922699557398528015),(689,7870322672225898957079418149060642),(690,194621209395299),(691,68723436568618),(692,1058472916428152946),(693,15705358563),(694,8782565638935489725668479102959648),(695,1859759),(696,74962256289203565623631904),(702,1117024663345266720),(706,1630361895557636173),(707,1085447783807238250),(708,138554571726907),(713,14831779872),(714,517972787932479526),(715,131957033328807),(717,76473192153242926384005267),(719,1044962120431878259),(723,74962256311734759511736352),(724,1621361843598065704),(725,1139531115805499549),(730,626472923849565622568469332082),(731,8080637785666051260531),(732,1080992019110232232),(734,13355929156955920621615),(737,8458391237142673787398800298926106),(738,32342566095827116572925966),(739,1630361895557537869),(743,15906685155),(744,12322888959833724805134),(745,463901001343385614),(747,130305953980587),(750,481918149437308975),(754,1558295503815794717),(756,32947139636544433371283490),(757,74961887160650264221007992),(764,14362820694),(765,11745312913),(766,9335151511563211866284),(767,50031738830877),(780,8486430074260350001227),(781,8043618171435868438560),(782,1035946125620830322),(783,684594975807381527),(785,950359589014364275),(786,128653330300961),(788,1245217),(793,134705409843314),(794,134704335839346),(795,124808731189362),(796,134155586125907),(797,134155586650226),(798,134154512908402),(799,102265051390013),(802,626468388938715869480406302854),(803,819735406262214710),(805,32438747373585),(806,1080977169930641423),(807,3691380761),(808,9334899244551123501081),(809,110025605586145804856688682),(810,950361788171845811),(811,139104933027954),(812,136905641074802),(813,990463861641951598581708652594),(815,1139531664151781490),(819,842271545871089778),(820,986406529451376754),(821,9298276030114096889970),(823,131953945960582),(824,264946674421302480245042307089),(831,136349911810081),(832,1139547610761887858),(838,1121523865061097589),(840,102816619479154),(845,517249969341432039186687935647780430217282),(849,842269349062525062),(850,11476877451),(857,954879131560116373),(858,32438814507037),(859,14351864145614343323654),(860,1139534964968824946),(861,14499438098204019736582),(862,14315123789751604543522),(863,2312442300355490579888528234397714),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,3449143),(868,3481903),(869,15052993573043099418649),(870,3547451),(872,16107405345),(876,3514641),(878,124259646742642),(879,3186971),(880,10470162465),(883,3514653),(886,14794739135668052885538),(887,1040433780785995891),(888,3187043),(890,15975704552955713945614),(891,12765709907790410670106),(892,8043708243432174190624),(894,264946674421302480245042307086),(895,68727262249052),(896,1035946125889749135),(897,563016481593065532),(898,702641815480746017),(899,27808651491857247890653213),(900,3547439),(901,9335174029561080512725),(905,109412029908202684592807978),(906,3383607),(908,9335169526510537777267),(910,3547447),(911,8486322008206566809616),(912,981902930159394931),(913,69520097640890996618289267),(914,981902925864427635),(916,14020088512500852293692),(917,4612208486015968870432),(918,1035908187906162790),(920,837770147146121331),(921,517972787932512298),(924,3547457),(925,1163297),(926,9335174021861613166706),(927,131953878859837),(928,1121520564580032626),(929,14698537099),(930,14942313105852063088706),(931,68725584298016),(932,6899902034917157068915),(933,175925887434777),(934,131951194357894),(935,26391433527334),(936,4243233054552609906714),(937,463901001410535438),(938,3481935),(939,3514703),(940,9187496480434736799858),(941,3187027),(943,255041945181199821217651351566),(944,846779544618819698),(945,3383639),(946,3449175),(947,3514711),(950,3383643),(951,3416411),(952,3514715),(953,1080990366620311591),(955,1116972981198831736),(957,131951865069656),(958,3514721),(959,1053922586415644778),(961,7748434218219788238904),(962,4612167936026800947247),(964,3383655),(966,3449191),(967,3481959),(968,120409074032775),(969,9298276030114432434290),(972,113809990828177),(973,3416427),(974,1139547610090455154),(975,3481963),(976,76473192009125538680750227),(981,68725382774813),(982,1135039062123151392),(983,1425454),(985,3449203),(986,32989308600346),(987,16107307041),(993,3449209),(996,9187564044322335940742),(998,3959816221),(999,517946946456313882),(1000,9298239943588354654264),(1001,10537353369),(1002,6937153602761000305435512970862614),(1003,1504245711217238030),(1004,1099002566443196530),(1005,8670816494190054449266),(1006,517964540790104090),(1010,842274297670320242),(1019,1139547610761625714),(1024,9039742366815723044979),(1025,1139544861915447469),(1029,8634062628076712738963),(1040,1441184320109936669),(1053,76473708626048742719709299),(1056,1540278906819895321),(1057,87971266175111),(1059,819735405792378934),(1061,837749804301860922),(1063,927821796849270862),(1064,1139542659805175976),(1066,871585959134110393705593700384),(1067,981864992377716826),(1072,136901479964807),(1074,2454431560583041301546289728946210),(1075,1139547610493157490),(1078,1139531114798792861),(1082,1080950232030781574),(1084,76473708738656327737770163),(1085,139100771729565),(1086,66527433523256),(1089,297140974714950986839901093940),(1090,13892722721),(1092,1121511768487010418),(1094,131956228169884),(1098,129205234262155),(1117,986406527370879090),(1120,68725382578205),(1137,1925166),(1141,1080959577744670752),(1142,1396146123604959254),(1146,9003065053099081228402),(1147,1062978718233084019),(1154,1121520564311597170),(1163,1139547609687883890),(1164,1139547609419415666),(1166,1139534962821079154),(1168,1139535512979595432),(1171,8338910223695174844530),(1175,9335174026812368273522),(1178,6936818044912748806259),(1181,569508639911113083534869594227),(1182,1117027412192166003),(1184,1504246261309063238),(1185,1035943925054292115),(1187,66528238829623),(1188,136355549216857),(1189,127008090284239),(1190,1117012018828288152),(1192,1080949682677186648),(1193,30789479956497),(1194,1117024659184517152),(1195,846820507706404471567714803734),(1196,9335043359741414146080),(1197,12550668445),(1198,3394610785512663367712),(1199,828762947488817266),(1201,8080637777418975797363),(1202,72538648572195291275821096),(1203,1504311682318065678),(1204,9335169526510470668403),(1205,1139547610090717298),(1206,102816619257970),(1207,11142297321521979711530),(1208,1035930730914758803),(1209,131956026343517),(1210,1892398),(1211,131951864815675),(1212,9335174026808475754610),(1213,11142315338119512449038),(1214,118761685409906),(1216,1396182408629731366),(1217,1441220604195176496),(1218,70729060313450380912541810),(1219,109962371203209),(1220,75264635300050911911919730),(1221,139104596893867),(1222,2213875027614258954266),(1224,837770147146031219),(1225,6936818046562150465651),(1227,963850593868234838),(1229,76473745587107379573063794),(1231,4612095889977903546400),(1232,1080992019110355112),(1233,684626314170916880),(1235,3416379),(1236,9298086840444423700512),(1237,1134987379708313724),(1238,837755852756664378),(1239,896319142465953906),(1240,1139547610493419634),(1241,69521352181640139468365958),(1243,2029358041783033077782),(1245,1103481976277581939),(1246,9298145413631751454874),(1247,127005875388591),(1249,1117010367546597430),(1250,31133086873890274567962641),(1251,3416445),(1252,136901480038553),(1253,113810192179339),(1254,14315123807345938333762),(1256,12550668435),(1258,9298280537012527595635),(1260,8633923006042299809964),(1261,7505070978810781986970028349177906),(1262,8486470661088258408595),(1263,14698373262),(1264,120411020517523),(1265,100615112966278),(1266,102814740168794),(1267,11745312907),(1268,12550791307),(1269,13892968602),(1271,2213825487468333629454),(1272,14698152083),(1274,6899902032168378056819),(1275,981904029939548275),(1277,70730646931578211273465906),(1278,138550948626493),(1279,12550643857),(1280,1035930179346415677),(1281,1121516718168154226),(1282,842273745229897842),(1283,1135035759427665981),(1284,14832836640),(1285,120409141239978),(1286,9187559539076192723097),(1288,1139547609687761010),(1289,102816686727315),(1291,118211795427442),(1292,76473745587108477003858034),(1293,986406525491798130),(1294,120409074057386),(1295,11745362055),(1296,8634062630277010899082),(1297,8486484158686758821927),(1298,10738704531),(1299,1121515066619011186),(1300,10537296017),(1301,11806461172968749006865),(1302,8080367507011749019670),(1303,9298001285247925452954),(1305,2170465435547780508135207559380998),(1307,71946493676244855658828510660783128590),(1308,1049465170840576134),(1309,11142315338119445266446),(1312,1558361475721682970),(1314,2213875032012305465370),(1317,255041945181199821217583996942),(1318,213862662881379),(1319,100617260753031),(1320,12550561934),(1321,120960977617083),(1322,100616455323795),(1324,968389381021966478),(1325,13208332681418425950255),(1327,13892845703),(1328,10268844167),(1329,846779546028187787),(1330,1035948325248549011),(1332,12765664862997775466522),(1334,995415378779332754),(1338,131955220938833),(1340,66497856833793073716871316),(1342,986388934446628998),(1343,1080943079433035808),(1345,11745312903),(1347,833262149740863630),(1348,138553096110173),(1349,1035928531287408787),(1350,532370438769445160685260710023),(1353,131951059410991),(1354,131953073455153),(1355,102814740168732),(1356,1035946125889749126),(1359,118211594215559),(1362,936862535503896711),(1364,14430126281),(1365,120410617782426),(1366,14698045582),(1367,11807051246232075108384),(1368,118211594543239),(1370,136351858401432),(1373,427413596380028176164827685574127175155752),(1375,31738066224962816346259490),(1377,1035928531555958918),(1378,120407261847691),(1380,2028404386284037923462673126735878),(1381,8633918497494601515146),(1383,10537279627),(1384,481917599077490714),(1388,139104060383445),(1390,12765628834750780792858),(1394,1139539913039519898),(1397,136905573990569),(1399,8154384215269987958920),(1401,1139513521673158810),(1402,1080966172868272179),(1404,481935743771099215),(1405,68725584314442),(1407,1441220603993653277),(1408,1053958323832209555),(1410,777497074875149279111913291823),(1413,1558314196654440474),(1414,14698127513),(1415,10268844174),(1416,13892788369),(1419,1974318),(1420,9150404799263056519191),(1421,84672664182926),(1422,69520097640890996618215539),(1424,14698373280),(1425,1585333594590093344),(1429,123616354638624696366809105),(1430,1139543211641249949),(1431,100616656593031),(1432,68725584363552),(1433,13892796555),(1434,1261601),(1436,747786514375157185341655736334),(1437,12765664863547799822362),(1439,1121530462130856089),(1440,14698127393),(1441,270363),(1443,136901479940249),(1445,9298212975317508284491),(1447,11437526324480443850790),(1448,176477790928928),(1453,1058466873409683661),(1454,127008090284167),(1457,96217066496033),(1459,136903627808978),(1460,1121530461929537689),(1462,11585037196439035723823),(1464,103375480398456633684475911),(1465,702640715096104976),(1466,37783211921946417352228890),(1467,1310747),(1473,13208697519719769235526),(1474,9335151504415446753448),(1475,9335151511563212128460),(1477,15089999657227509891106),(1479,1121523315305160857),(1481,6174670880),(1484,409875948562153501),(1485,517963990832963606),(1487,981886983818403975),(1488,311),(1489,12281389107),(1490,63779392602162),(1492,127008023134343),(1493,13892796551),(1495,86321998798990),(1496,335),(1497,856730678146176996341057290266),(1498,12618090910408166268950),(1499,100615113023631),(1504,10738606215),(1505,120960977551547),(1508,14497275987),(1510,136904701567177),(1511,9298140883638609731611),(1514,118211594018951),(1517,1974499),(1522,10738679823),(1525,16617155297192223428673112734328700945),(1527,1585335794418778144),(1530,1121528812863414441),(1531,1666466566462398514),(1532,1103501218134016168),(1537,13892845713),(1538,10537353361),(1542,1139544862318362829),(1543,118761685901447),(1544,136901546647641),(1545,13355925639),(1549,1441218403963764753),(1550,1441220604195176480),(1552,1441182120080048145),(1553,1139539913106481325),(1557,9298122869241979469856),(1558,119857237147681),(1559,102816619479187),(1565,12684034080),(1566,359),(1567,136351656902713),(1568,1058448728716075162),(1569,8634112154473641828406),(1571,14020088505352482938909),(1572,463918595744325646),(1574,113259361976353),(1575,1441220608355901472),(1576,14315123789751940145186),(1577,1639378441399312428),(1578,1441184319908610073),(1579,14905419600110645796898),(1580,102816485294234),(1582,6369300612288459218998474782474287),(1583,12322888959833657188366),(1586,131952201048088),(1587,1116994972370288697),(1588,981904030141407378),(1589,119856431841313),(1592,118761685377159),(1593,194067829284889),(1597,128652524994593),(1603,136355549462585),(1605,3367548648892260790728930442054176270729756678),(1606,136901480013993),(1609,131951798411357),(1610,30239791251481),(1612,12322888959833657434129),(1613,9335151499467107565724),(1616,2312442300355490579888528234397719),(1617,2312442301262406305528384630046738),(1618,11437499272096421175334),(1619,1135026966689980494),(1620,15638126793),(1623,9335174029561348718773),(1625,136353804386393),(1626,11806479223651947700256),(1628,128653061865505),(1629,963883580156223566),(1632,102816619282566),(1634,12618036865563303231567),(1635,119311374590104),(1637,120406858768467),(1638,13208386729564038815782),(1639,96217804783761),(1641,1135020365459718225),(1642,927827294809628700),(1646,9298194954321929101383),(1647,203417369329699),(1648,9187577558970179969199),(1650,10537279623),(1651,101167351988371),(1653,828762946549137542),(1654,828762948495360138),(1656,9150404814659709632569),(1657,644071375254183978),(1658,13355924648408021327914),(1659,1080990368231252039),(1660,1695790),(1662,1117010919316668568),(1663,846820506821127387566534443087),(1670,120407060586638),(1671,101167351849095),(1673,1121521114201645228),(1674,1139513522210095258),(1680,8486430115490425069607),(1683,8633913996085943459883),(1684,1010265462141132818458998226976),(1685,8043483057952845250653),(1686,5756041755717075517473),(1688,9150620988537844391975),(1690,11437373171306787553299),(1691,4036603678768488501333539082732380446903304226),(1694,927827290380279867),(1695,413),(1696,8634004010904221769771),(1697,14942425704639981224002),(1698,175929981108249),(1699,11745362065),(1700,481918149437284378),(1703,15053106169082238533698),(1705,11437526291494759424041),(1706,1121523313090437255),(1707,136349106503713),(1708,3758489632),(1709,1116981226327212048),(1711,702645112874147868),(1713,3800385095994014294027),(1714,1558361475721683018),(1718,108202661326189092844003375),(1719,59485386955573298366970991795922845730),(1721,921139219441970303187357696050),(1722,9187577559522083152025),(1723,432),(1724,4026990624),(1725,32989040082969),(1727,8634112156672665083962),(1728,32989308665882),(1730,66526292607008),(1731,1035907085978181711),(1732,68723436552224),(1733,91277847448039477437923375),(1734,1932087675817869326),(1739,14362001441),(1744,9187577548526832779416),(1745,981863889644429391),(1746,1139547609419391129),(1749,1139541007517171728),(1751,100954161410918086504472593),(1752,16617236431784211581225751566692401181),(1753,1116992772810154000),(1754,96723215973965194959642656),(1756,138554572505149),(1758,15052993575241854238749),(1765,206716307021912),(1767,12282282041),(1771,1121528813870317752),(1774,11807051246232075173920),(1775,1139531116342124698),(1778,9187564034427402395801),(1784,8634098644228005576842),(1786,108202698242195238399959087),(1787,1693419987324821559),(1789,10470228001),(1791,1117005969499996217),(1792,123616354661145993307029538),(1793,1121530463137374361),(1799,113260167282721),(1801,122407096840672632358789126),(1804,108203104088588605979025455),(1808,9150639005135377129515),(1809,8633724777281158995984),(1810,1080992565912002603),(1812,16107372577),(1816,1116994972370542650),(1820,1135043456009175133),(1825,1135024764043100249),(1827,131951865561121),(1830,8486470663288825249975),(1833,9298212957725321977899),(1837,1950091627960090650),(1841,131955757875289),(1842,963872585039945786),(1843,963856092365529116),(1844,12349530272),(1846,1040432681274458250),(1847,100616052555921),(1849,9150512881256066572303),(1852,109412029908191688335450154),(1854,1040432681274572938),(1859,842273747645841542),(1864,136355549724761),(1865,1117010367815032890),(1869,11745304721),(1870,1116995522328051832),(1871,102264782405665),(1875,111829881547431942942285874),(1878,102814606057617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4004803b1595 0x48c02983fb0c26 0x48c01d833a806b 0x27475680d680a7) (w 0x277c16784a9028e 0x294c00480050196 0x112413080b081af 0xd406b8052828f)) (q (w 0x288206bc2450246 0x2406b87af1882 0x5c206bc123006a 0x8463fa88171cc6) (w 0x2492148c9ff161a 0x1404e8611045a 0x1d5c23f88f30012 0x2ab403a80350a76))) (q (q (w 0x1944b2422d81ae 0x147c13182fd078a 0x1d2c110844b015e 0x205c7318529049e) (w 0x8b42fd8ead0f5e 0x7dc0b182911072 0x2ab450e815b00ea 0x1cbc3bc87670d92)) (q (w 0x23cc69f853b0aaa 0x48c06b845d08fe 0x14c1a1803511c2 0x1584496403b8076) (w 0x26fc4e4808680a7 0x11fc01a81ea81af 0x24e4298814c83d7 0x30741a180cd02ee)))) (q (q (q (w 0x34fc3978d790746 0x336091803b1172 0x9a42ad8db103d9 0x244c4318a750f9a) (w 0x5ec41c83850fea 0xbcc17a815b02ee 0x5341b788f2829b 0xb4c59a80cd190e)) (q (w 0x22e469f8779006a 0x35a066c1230076 0x5ec556809d014e 0x1406688a113e2) (w 0x2592053c0350012 0x147c2918263089a 0x20e429487cd0442 0x23843d784ed00ca))) (q (q (w 0x58c62a8779006a 0x22e469f872f13e2 0x23cc05388170076 0x29d4110403b83d6) (w 0x7ac479803b0bf6 0xd409189f102c6 0x29c40b8d3f0ef2 0xee2628558806b)) (q (w 0x87a053ca931929 0x2440ac40cd8dca 0xd5c5f5412382f6 0x308409c81ed05e6) (w 0x1cbc3bc831b034e 0x1fd43d7891310c6 0x20e44b98d3f070a 0x48c0ad816302ee))))) (q (q (q (q (w 0x53647988a1006a 0x69c04e8a510e7d 0x140b1817b02ee 0x34fc397815b0012) (w 0x2e4a0a6c14d034f 0x5dc0f5ca7512e6 0x27ac74d815b02c6 0x53601a814d0443)) (q (w 0x69c110c0350441 0x1adc23288b8834f 0x1d403b807914a2 0x4f43a986c90d8e) (w 0x252c49287730aaa 0x244c43180b312fa 0x1de1c288a10f5e 0x1df409c87d312e5))) (q (q (w 0x321c0ba831b0e6e 0x2a5403b84c509ca 0x1ebc0d381230fea 0x1de01a814d0442) (w 0x3d42368a130e7d 0xd44b98839098a 0x252c506808680f3 0x24e203cc00500f2)) (q (w 0x119c45c803d027e 0x9fc1528e8705da 0x2400289c9061e 0x15f201ec0351206) (w 0x86a09fc03512e6 0xa9474384c508ce 0x23cc09f89c9007a 0x144f58a9500f2)))) (q (q (q (w 0x5ec0b189030012 0x1f4c4b9883902b6 0x396a01ec03500ee 0x1e0439f810504fe) (w 0x7b409a846f01ae 0x25cc01e8a75013a 0x58c0bd81611072 0x1403b815b0fa6)) (q (w 0xf601a89030012 0x33417d40779926 0x1dec69f83a30f9a 0x20e403b873f0da2) (w 0x40c337810f1172 0x244c4318005007a 0xf61c280351206 0x1de4b98e470271))) (q (q (w 0x1e628b8b511839 0x2892066c60b0771 0x2e8c6c040d782c6 0x20e439f810509e6) (w 0x4fe69f872f063e 0x1ebc0a6c0750de9 0x27ac0b08163152a 0x4fc0878a251452)) (q (w 0x240c01e88171aee 0xbdc27941a7806a 0x1cbc01e88171072 0x69c450821b9a7e) (w 0x56c0b180a68443 0x43c4f587af0f32 0x205c0d388a10442 0x398c03b41a7807a)))))) (q (q (q (q (q (w 0x3154595840c8443 0x5e43fa864f1842 0x34fc3978a2502c6 0xf440b891310c6) (w 0x69c47080351206 0x74418e422d870a 0x28a410841d18f3a 0x8460d388e1007a)) (q (w 0x12ac53a803b0ab5 0x14ec3ab80d70422 0x2384087822d1142 0x4fc40b403b834e) (w 0xd4481803b007a 0x228401d821a827f 0xd5c4b2403b827e 0x134c26b844b06a6))) (q (q (w 0x25445c980651af6 0x2744ff883912e6 0x205c004800511c2 0x4840b08035007a) (w 0x27440b1808b0f5e 0x29a09fc03b1172 0xf440b813f0122 0x22c3d7812102c2)) (q (w 0xec45c89d102c6 0xd0c19b8252814f 0x6b46bb8d790e12 0xa845098c2f05e2) (w 0x58c03a80a71142 0x22c4e881610f5e 0x29e01d88b90242 0x12e449c887b12e5)))) (q (q (q (w 0x240c1508e291662 0x398c01d88b9006a 0x2cc209fc03d014e 0x69e43d89391c52) (w 0xd0c0d38c730441 0x10d45cd86670ec2 0x23cc731813f1142 0x240c0048005014e)) (q (w 0x48401e8817006a 0x3c201dc03b1172 0xe1451940a7836e 0x4fe1c286c081e3) (w 0x149a0d3c3850d85 0xe143a24211870a 0x8b61c289cc8437 0x1aea148c3850d6d))) (q (q (w 0xe1434d42a5870a 0xcde1c28882859f 0x21921abc38507e5 0xe146a14359870a) (w 0xee61c28c8a86df 0x2b221e6c3851a9d 0xe146de43f3870a 0x10361c28e1287f7)) (q (w 0x1b2a000c3850001 0xe1451b4465870a 0x11be1c284da88cf 0x87a254c3850a55) (w 0xe14694421f870a 0xea61c283a889b7 0xf42180c3850601 0xe1414343d1870a))))) (q (q (q (q (w 0x1ebc13182ae850f 0x266c217855f0c1a 0xbcc40b84e509ce 0x1f9449288a105ee) (w 0xbc434481e70b5e 0x1de439c878906fe 0x2bac23681390f02 0xd9c428883912e6)) (q (w 0x19b443189130686 0x164c48b41e78cae 0x2cc4278893903ce 0x35dc38e82de83cf) (w 0xabe45087af0ee6 0x5946ee86570ae1 0x157c4ff863b1072 0xb6c2c787f504fe))) (q (q (w 0x22c3d7877302de 0x249417b84c1073a 0x1c7469f872f1142 0x59609e878d1aee) (w 0x277a095c12b07c5 0x20e2095c12b1436 0xeec0b2438593fe 0x5a441c4165935e)) (q (w 0x1b441d78e2882d3 0x2bec2e082ce8777 0x6a41e789390a2e 0x24b400b866d03ce) (w 0x1dcc2c7858d0c16 0x4f43d789c70f1a 0xcb4309840b09fe 0x252c1d88133124a)))) (q (q (q (w 0x4ac48189130862 0x29d21d8c39d0776 0x2be41c1897313fe 0x240c1e08609125a) (w 0xec4470839d0256 0x12fc260845d08ee 0x298c4b98af88707 0x169c3d78343125a)) (q (w 0x22842b887390446 0x240c49b80871aee 0x18cc34343cf91c2 0xb3c10985e30bc2) (w 0x271c1f383e9125a 0x244c27f8afb15f2 0x24e428b866d08ba 0xf641e781e70592))) (q (q (w 0x1d341c183c3076a 0x4c47083bb1206 0x117424084770762 0xb3e09584c1097e) (w 0x24e43a38b0f14e9 0x4ac1dd89030352 0x5244ac87ac8353 0x321c2d3892d07da)) (q (w 0x1d5c3b881a9126e 0xedc0b288170a76 0xb3c1848c71135e 0x11dc1d888e10026) (w 0x130425f839d08ba 0x5261dd812b1206 0x156c27c838514e9 0xeec0958149098a))))))) (q (q (q (q (q (q (w 0x6a604587ae82cb 0x10c4099860f002e 0x52426281e702ca 0x5e1dd812b1206) (w 0xc0205fc2cd017d 0xac4536412b8aea 0x22e0458a8c8293 0x24c20b2c1cb0e61)) (q (w 0x24cc44f88b7196a 0xac623e850a83cf 0x26aa167c2910459 0x344061832d076e) (w 0x15ac31b8ba881a3 0x99c03e824e8603 0xe0e61e8ccc8613 0x37c47c8e431389))) (q (q (w 0x292a1c2c8f9103a 0x1d40af43b180fa 0x113c5d885d10777 0xbec48443c391f2) (w 0xf3e2278177107e 0x10ac4d586a300c1 0x4a45e18a83137a 0x38042544061955a)) (q (w 0x35e42ad826904d6 0x247c49986b507d6 0x9a645f844f10de 0xd5c135c40f1725) (w 0x250448f84c9098e 0x16fc2ad88f9074a 0x13c403089fd04d2 0xe944a083e7079e)))) (q (q (q (w 0xec43d78177107e 0x23e422783850786 0x1d462440619762 0x18647c844f00c2) (w 0xc3c556812719d9 0x156c49f8e4302c2 0x183447c8b4b1b0a 0x17444a087af00ea)) (q (w 0xe942278bb11932 0x18603088a711f2 0xbe433d862705b9 0x336066861c84d3) (w 0x18e216ecc1d0ff5 0xfc410243578c86 0xc9c0258328840b 0x1e3c3d98236870b))) (q (q (w 0x4f46ac8561068e 0x10046c4810b0aaa 0xec64318913125a 0xf0e4d882cb1341) (w 0x42a143c28704ed 0x14ea1e7c35b07a2 0x8f21e8c3a51b1a 0x228211ec81719ee)) (q (w 0xbc46ac43d995ea 0xfc61e5846e87d3 0x10ea207c51112b1 0x14ec3ab844b04d6) (w 0x10be62b897484d7 0x10ee16682c10c79 0x1ed40fc81ff07e5 0xca66bb86cd0652))))) (q (q (q (q (w 0x3692236c54f09f9 0x286c009446f89ca 0x11742a84481813a 0x19aa278c1910812) (w 0x102227cc191031e 0x2f5422e8c6b020e 0x2c340b1815b0206 0x1c7a083c0890dc2)) (q (w 0xfb40ba8c7b0c12 0x9445ea845d096a 0x14ec3b88c6b00ea 0x12d66268d770e12) (w 0x30342628643128d 0xc2408c7106d6 0x12d45498725004e 0x120620b87af1aae))) (q (q (w 0x23225ac4e518e1 0x1c31a84770292 0x2f544c88c7101e6 0x12041768b2f05de) (w 0x1b8458683af020e 0x940448a1f000a 0x56c08184b50132 0x10b4358408d82c6)) (q (w 0xe4407c8bf902a6 0x41c067804106d2 0x3ec271832f0dc2 0x2240b1808d0342) (w 0x27dc261401f803e 0x5d43f840418982 0x58c00f815e811b 0x1cec044811c803f)))) (q (q (q (w 0x214382401f803e 0x7c5a086e102b2 0x27c427b816313e2 0x260204cc01f02c6) (w 0x160c191813f036a 0x19fc6e58a991aa6 0x1f0400f84c509ca 0x1ecc6bb871d1a7e)) (q (w 0x7e40ff87af027a 0x155c1458751030a 0x4bc06380b30206 0x942059c7af0132) (w 0x1d5c384843d028e 0x2c036853b1aee 0x6b40e280f7073a 0x29546738a8b0986))) (q (q (w 0x58c05984170532 0x1d474d87af007e 0x24425f832f1c1e 0x1b8404c812f018e) (w 0xfb4312400b9bf6 0xe7429d8757087e 0x2c30e85690986 0x1b8403a80911c1e)) (q (w 0x264616812f018e 0x58c0ad816302be 0x1b6042815e8017 0x2e0b186e10016) (w 0x55c059c6030e99 0x285c26f84bf08f2 0x2b3c04c8629003e 0x33e0b18c030016)))))) (q (q (q (q (q (w 0x13c2079c10f0295 0x3de3bb8cf108da 0x2dd430482010efd 0x26ac1e085170696) (w 0x3dc272879d0982 0x3a6c3d7801f0322 0x215c1c784ab02d6 0x66c0c7819d0322)) (q (w 0x58c03580f30332 0x1dfa07bc01f159e 0x3dc0ab87510c12 0x212c25584170132) (w 0x2b3c0b1806b01e6 0x3a6c3d78885003e 0x1dfa035c16316ee 0x1784145834b0bba))) (q (q (w 0x6440c6884b1356 0x4c29a8429144a 0x3a6c3d7806b0806 0x105c00f81630c52) (w 0x2644428acf0956 0x3cc74f406b8016 0xcb2079c1631096 0x26424580f79552)) (q (w 0x2be4208827881f3 0x145c1688afb1306 0xb6c22c828101a2 0x34fc6bb872f0e3a) (w 0x1cb41788317036e 0xf6c22e81010146 0x6740cc832f076a 0x3e41b580f7065a)))) (q (q (q (w 0x213c3148e9b0f5e 0x35c42b81910302 0x105c04c801f02c6 0x28e56788850956) (w 0x3cc02280a908c5 0x58c051884b1d3e 0x2c0678acf003e 0x34231404580d6)) (q (w 0x14dc31480f9021e 0x221403580450026 0x33c005809902c6 0x7c06b800e801b) (w 0x2c006816303e2 0x36063848a8017 0x56a022c4e50591 0x2c00f8163075a))) (q (q (w 0x7e0ce84f88017 0x174c10085870e99 0x289442583bb0e5a 0x2b3c42387af0166) (w 0x12ac0bc8bc1144a 0x1ae4ff81791a8e 0x1dfa04cc5f10d01 0x29840ad8111021e)) (q (w 0x32e463d816d106e 0xf1408d40a382c6 0x14841e684a90552 0x6400d85948153) (w 0x12c026823a8037 0x13610487ae8097 0xcd2059c12d0361 0x33e16489b10b5a))))) (q (q (q (q (w 0x35ea068c21b085d 0x9fc2a940d78696 0x6dc6b682e101e7 0x3ee5da890681f3) (w 0x224c44b84ad1139 0x41e20784b88203 0x12e427e86991af1 0x9a4259410f860a)) (q (w 0x4be3e186c70eca 0x11340eb875b0459 0x1d943aa82d90a3a 0x4f42aa84b90ab6) (w 0x1d945cd87d4828f 0x406080813d01be 0x3ee3b2812f01f5 0x1ddc107812d0bd5))) (q (q (w 0x5262568da2825f 0x269c69f872f040d 0x60c129414b89fe 0x17c41f04153830a) (w 0x15b20b5c4e9071a 0x8046bb818184c6 0x1e1a0c8c34b1b12 0x246a0ccc565034e)) (q (w 0xc14279419b9b96 0x6c637b88b6833b 0x23944498cb511cd 0x3a4c5f741d79156) (w 0x35dc0c08d8883e3 0x65c289821a83ff 0x75610081d4840f 0x7b2104c6c50951)))) (q (q (q (w 0x136a107c44b0a42 0xbf4362822d88ca 0x14943814269841e 0x9e645f882713fa) (w 0x136a14cc447126d 0x39e456842a98952 0xe641cb810307ce 0x1b1216cc45d0402)) (q (w 0x18ea18bc337069e 0x8042b643238abe 0xd2c0c0432f84c6 0x244c49c8e251b12) (w 0x240219bcd771172 0x45c472434f883e 0x18c01b8103120e 0x86c1fd847a822f))) (q (q (w 0x65e1a981970d8a 0xda628c83490e0d 0x248c485885b03a9 0x18603087fa83ab) (w 0x1ef46b983210ca5 0xd141a386c50f52 0x17221b5c13d0f66 0xe0a0fec1fd0456)) (q (w 0x35641b581dd03a6 0x34da0e9c5611af2 0x207c41885610402 0x1e9a115c837106a) (w 0x314c26883838436 0x2e4c25c85c70796 0x1a603480ba8723 0xe5e2bc85770d39)))))))) (q (q (q (q (q (q (q (w 0x27ba1dac3ed07a1 0x7e410343bb8696 0x1120fcc98d0976 0xdb416440458026) (w 0x323422c42078132 0x28041fe82288783 0x11d45b342298686 0x12a421c891e878b)) (q (w 0x1f2c39784b9098a 0x3744b543cd9a7e 0x11f41b884be81bb 0xf6e20c84be86e3) (w 0x15840e981fd046d 0x243c0a5893287c3 0xff62b3892a8297 0x2da21f0c3e10761))) (q (q (w 0x15cc2c5440f8cb2 0x6240cc44198aea 0x20c15286d48313 0x22bc0f888be8107) (w 0x297c4f887768333 0x2e4a0f8c7430996 0x16da08cc9550232 0xa96004812707fe)) (q (w 0x62407180f90469 0xe946b68d631a6a 0x35dc38e85bf036e 0x111a07cc13d0f1a) (w 0x186a11ac8e5194e 0x2cc40a3441f9c62 0x10b62928c46828f 0xd444608c110d3d)))) (q (q (q (w 0xd4669f87cb0a4a 0x10be3ce865512d5 0x22fc4138e311181 0x22ac71881708873) (w 0x20220b8c8070fd2 0x2e4a21ec84119fe 0x33dc52d443f889e 0x11962e187dc88c7)) (q (w 0x1eba0c4c0e30311 0x91404e4097812e 0x85e1228216813b 0x1eba0e4c1c90f5d) (w 0x23c3d740938126 0x97612e87ae811f 0x1eba12cc2590f5d 0x91430a425584aa))) (q (q (w 0x73e12281ce88db 0x2c0223bc56f0f5d 0x9144a14479848a 0x12061228b1c88f7) (w 0x1eba245c2451585 0x91422144b58e92 0x137e12287228887 0x1eba271ca1f0f5d)) (q (w 0x2a1c3d7408b8116 0x13ce52787ae89e3 0x1f2227bcced0f5d 0x33843d744f9848a) (w 0x148612288f48a3b 0x25c2291c2451275 0x279c3d74527848a 0x14de12286448a57))))) (q (q (q (q (w 0x1eba2a7c9e90f5d 0x9145654225844a 0x154e12289848aa3 0x3122acc24513b9) (w 0x9143d040c5848a 0x15a612289d88acb 0x202a09ac1350f5d 0x3a6c3d7456f848a)) (q (w 0x15f63c887ae8af7 0x166a2bfca830f5d 0x9144754581848a 0x9ee122827a8b0f) (w 0x1eba0a8c1510f5d 0x914213458b8bd6 0x164e35187ae884f 0x1eba12fc25f0f5d))) (q (q (w 0x8543d74137826e 0x16665b187ae842b 0x1eba276c24509d9 0x914157459b999e) (w 0x4be09787ae848b 0x1eba08cc1190f5d 0x3743d742af8782 0x7be0f787ae81bb)) (q (w 0xcb21e0c00b1b2d 0x358c0c445ad8b62 0x138c69641899ada 0x29843a645af82c6) (w 0x169e16985a68b77 0x138c2bd89f1001d 0x2d0403345c182c6 0x187c15285c1036e)))) (q (q (q (w 0x13ec2d3800b0782 0x35dc38e898105f2 0x40c23240678516 0xf044718b351446) (w 0x1c744c080670b4e 0x22e41458d7709fe 0x180449b860b05a6 0xe8c048838880cf)) (q (w 0x15c2232c2f90b0e 0x169e471860b05a6 0x23841228d350311 0x1c743c689250ee6) (w 0xb4c45c8d77027a 0x169c1e0818985f2 0x16fc033860b11c6 0x35e2033c601126e))) (q (q (w 0x19c17c88b90b12 0x1f440c488e28b13 0xbe41e085bf0996 0x24dc30580670b12) (w 0x1ac3f840678c02 0xc9467981588313 0x38c0acc3290206 0x1c740db898105be)) (q (w 0xbe41be82651aee 0xca651286e0864b 0xb6c071826502b1 0x35dc38e82df06fa) (w 0x1626271874c82b3 0x169e3458bf7097d 0x17064bc8a27086d 0x81e10383710025)))))) (q (q (q (q (q (w 0x170e2888343122d 0x17041c685350131 0x61407183b88a6b 0x6dc4b782e11a6a) (w 0x15cc31641858642 0x13942d343218af2 0x34d407182908ae7 0xbdc40b857300de)) (q (w 0xb842b18d6305e2 0x1dcc47083d9194a 0x218c48989251172 0x35dc38e870905a6) (w 0x24921ecc13d0f66 0x157c103806f08c6 0xb4c30583d905ce 0x19c471813d0f1a))) (q (q (w 0x34d40ba808287b3 0x22ac42683ab008e 0x35b452d875312de 0x35dc38e8709036e) (w 0x11e1e0813d0f1a 0x16345d285a10d19 0x130425f839d08ba 0x1fa2041c13d0f1a)) (q (w 0x139404143ab80d6 0x205c08181228107 0xd2c06b8a7f0f9e 0x48e45c83d91272) (w 0xb4421685170219 0xbcc36f85e9016a 0x358c3e7826304ca 0x30742b182e1041e)))) (q (q (q (w 0x1dcc470834b1b12 0x48c49c8863124a 0x1c2438e87b30642 0xa2c39787790f96) (w 0x22e469f8d77027a 0xf642df82d311c6 0x1fa44d6859a816b 0x58c01f817509c6)) (q (w 0xd2c5a187ce8247 0xf6405a88b91272 0x3e4501806e816b 0x35c49288e1102e) (w 0xb4c1ec860b1272 0x19c47188b9016a 0x145c2f482d080cf 0x98c13282f3041e))) (q (q (w 0x307443188e11206 0x19c30589391b12 0x34fc39787791172 0x19e1ec85bf11c6) (w 0xb4649580f911cd 0xdec2b18a4d008d 0x6dc07c8159109a 0x35dc38481630b7e)) (q (w 0x22e4168834b072e 0x19c1e088e30c16 0x34fc3e583d9016a 0x12845984047924a) (w 0x34fc3e5872f0a2e 0xadc17a818480cf 0x1c240858d5912de 0x1a3a05acd770e3a))))) (q (q (q (q (w 0x3e61c6840f0b5a 0xdb41c983c50659 0x11e3008046830b 0x34d407181a70551) (w 0x35b445541a7841e 0x254c16e42a9916a 0x11e304804685a3 0x119a16ec0df1035)) (q (w 0x36042ab83790496 0xc840c18b350206 0x1c743d980e1194a 0xf046bb813d09f6) (w 0xe9c4c1424b8516 0xd2c39c871d0d9a 0xe4e03587f4865b 0x7f44b243a78746))) (q (q (w 0x23840d986491646 0x4642c289370762 0x1e6c3c68d3f0ef2 0x18b4318849309fe) (w 0x4f43d989250ac2 0x24920d9c92d0516 0x1e6c3c6886307c2 0x1ecc145832109fe)) (q (w 0x6cc336892d027a 0x22e4023869319f2 0x136c1e5807a8367 0x2f44b2826d0522) (w 0xbd435e86c50926 0x18b410287cf05e6 0x30740fe820f0c62 0xec447085610696)))) (q (q (q (w 0x1cbc43189251272 0x14ec3ab8d3f0ef2 0x1ecc19084ff0f36 0xa2c67c814b027a) (w 0x1ee45c80470366 0x58c4f8859902bd 0x23c53a8546817b 0x1d5c4ed873b00ea)) (q (w 0x2c09e87b30a76 0x48c67c80bd0516 0x249203dc04700f6 0xa3432d405380a6) (w 0x24b205ec0f10dda 0xdd4652414b808e 0xa2c2ee81b71b16 0x22e40a589250367))) (q (q (w 0x1ec6bb871d0e12 0x8040d983fc80f7 0x25d403d414b8516 0x58c194859883fb) (w 0x2eba102c73b011e 0xc241c9426d80ea 0xd2441c860f11c2 0x1c2449682010bba)) (q (w 0x7f403d828b1aee 0x32ba03dc8b9008e 0xb4c3ce842f0586 0x11dc0fec07b008e) (w 0x2c8c60d89648653 0x238428a85130fea 0x33e408c806b1206 0x1de42b5807b0176))))))) (q (q (q (q (q (q (w 0x89c1698c870746 0x24dc11183450802 0x22e40238d3f0e5e 0x104c24c83588233) (w 0x111c0de8df709fa 0xd1408c806f1d22 0x321c2008223044e 0xb4c4318925126e)) (q (w 0x1f043bc872f1172 0x11942b841199a7e 0x4661698119126e 0x5442c441bd840a) (w 0xe4e36881518076 0x24dc19283791b15 0x28c0de8913124a 0x1c2408c81630782))) (q (q (w 0x46602388b91aee 0x321c4ba8953074d 0x15720dec11905a6 0x272c2dd40e181c2) (w 0xe7c05743a78076 0xa043c18abf08ba 0xde41318b6d04fe 0x35dc366887d0782)) (q (w 0x1af407084fa8503 0xd141a380e187e6 0xdf4040807f035e 0x238414082ad0e9e) (w 0x14ec7128767074e 0x38a40ba87f502a2 0x1b4449b8c871d22 0xf0405188631226)))) (q (q (q (w 0x11c0de81630016 0xb4c08c85831172 0x5d6194811980f6 0x11c08c844503f9) (w 0x33c13e888c837b 0x178c48183e70d02 0x23842de8cf50476 0x13fc3cd892d1c4a)) (q (w 0x157c03d88b9037a 0x5d408c81fd0ad6 0x6f649c8175808e 0x15ec4818a750e8d) (w 0x131c18b41fd8176 0xe940a384a90992 0x238410781fd00de 0x2494496881719f2))) (q (q (w 0xe5c17982f510c6 0x6f41a580d7183a 0x34fc39787790f96 0x22e403d82d30ad6) (w 0x25d408c866d008e 0x94c03a8b1a80f7 0x1c2440b82d50206 0x35c2b38d491af2)) (q (w 0x1e14549834b1aee 0x22e449c892d1c4a 0x1ee023807b02ea 0x21d208cc1630725) (w 0x1b44081803b1086 0xd2c3c28d491526 0x4640518163037a 0x1ee03d80471172))))) (q (q (q (q (w 0x5a208cc34314fd 0x5460b187f502a2 0x2d3a0b4cb1700f5 0x22c445a835d036e) (w 0x5e45bb41759092 0x3294123871f0aae 0x254c34982d302ea 0x35dc38e82f91af2)) (q (w 0x5a4200826504c6 0x5d603d86030262 0xfec078839104ed 0xa0c36285a3003a) (w 0x209c28d8333016e 0x212445888b71afe 0x6dc65282df1302 0x35e402382d31402))) (q (q (w 0x1e346bb871d05f2 0x98c27f879b027a 0x209a0dec40104ca 0x65e42488b1032e) (w 0x1a4c0ba86030379 0x1ea0bac16900f6 0x110435741bd8c0a 0x4c3f987eb0fde)) (q (w 0x11c169806b0176 0x132c08341fd82d2 0x6f40fe806f04a7 0x1e6c02382d30ad6) (w 0x5d41d5834309fe 0xbe46bc816912a6 0x28ea0fec07b0c06 0xacc62883178aba)))) (q (q (q (w 0x65c1a780b7030e 0x117416f89810aea 0x12fc0db83c70182 0x11c50081bd00d2) (w 0x1df43b88d79027a 0x35dc38e87090a76 0x5a4200826504c6 0x41c26a84d1098a)) (q (w 0xbe40fe825300de 0x180c0ba82d300f6 0x1ac3fc406980f6 0x18146ff40c184ce) (w 0x17742b182890aba 0x30441e83491042 0xb4c07e8d311476 0x21ac498891b117a))) (q (q (w 0x1c2469f872f02d2 0x1ec02380691aee 0xa2416a831680d3 0x1c2408585dd18a2) (w 0x1ea0bac2f31aee 0x1a603481978c06 0x7f66bf86050551 0x11c1e0807b0496)) (q (w 0x3c4131874e8497 0xad405b80e30d7e 0x13f42d2898105be 0x22d47498df7036e) (w 0x1f0417c88491162 0x2de6bb871d1a7e 0x66c192828111b9 0x34fc3e083c102c6)))))) (q (q (q (q (q (w 0x17740c382f906fa 0x3c605183c10996 0x6403f81af01c1 0x1d3c42d890b11ba) (w 0xd1c1a28d8b12f6 0xbe41e080f106f2 0x28c1008d770e12 0x1e3412580b70c0a)) (q (w 0x1ec29d813d0ece 0x1a405183c10016 0x65c17c8169008e 0x16f413f83228033) (w 0x1aa41a185e30bba 0x30407e40b78d5a 0x19fc3018d770e12 0x11c03480a30032))) (q (q (w 0xd7200cc16900f6 0xcc2d440698506 0x89c13280688067 0x1c746bc8d5905b6) (w 0x98c4b740699aee 0xd4c12140c183f6 0x8dc6bc8d5900d2 0x212433686931afe)) (q (w 0x1ecc3c681b71162 0x35dc38480c1027a 0x11c45b88b50032 0x2624504850080d3) (w 0x1a432b879d085e 0x6402382d30ad6 0x3861b8838a80d3 0x1ec0b4860300d1)))) (q (q (q (w 0x18141c7840480d3 0x23fc567822904fa 0x91c62b8557081a 0x6d43f88835068a) (w 0x35e46ac8183036e 0x1cbc65289531042 0xc846bb871d1a7e 0x5a409e87b30516)) (q (w 0x11c00c806900f6 0xa441ba838481e3 0x1bc0718d35016a 0x217c40a85630106) (w 0xb4c0db81b305c2 0x35dc366871d0e12 0x4f43d9828b0642 0x25ea041c2f705e2))) (q (q (w 0x40c1ba8a0104da 0x248c4098ad10bba 0xa2c07882f70106 0x1a46bb8709008e) (w 0x219a034c1690032 0xb0c16087f70c2e 0x15ac034879d085e 0x6403d804705a6)) (q (w 0x8da034c07b0c06 0x35fc45a824b0182 0x1a4c42488b10246 0x1c2402380a30cda) (w 0x4f43d9878d1aee 0x81205ac0690032 0x1a409e878d0496 0xddc2ee820481c7))))) (q (q (q (q (w 0x28c05a828b01c6 0x266a05ac069008e 0x126c1608501038e 0x25ac3ce842f1312) (w 0xb4c2b580b50cae 0x1a40058019008e 0x9e200cc07b0c06 0x6445e8a2b0756)) (q (w 0xb4c0f381690296 0x1c743848d3f0e5e 0x1a602380191aee 0xdfc6ac83550485) (w 0x4f43c68d3f0e5e 0xbcc17a8d6e816b 0x22fc0db80c1016a 0x22c445b8d7f116a))) (q (q (w 0x1e346bb87091092 0x2d60238019027a 0x24cc49180830659 0x19b40b480b50296) (w 0x35dc384871d00d2 0x48a034c0470032 0x1a41e0807b03fa 0x20e023813d0f1a)) (q (w 0x20c0a5820500d1 0x646bb87090e3a 0x1a602380690146 0x88c3f4806b13f9) (w 0x20e00c88bd1456 0xb7c1aa82651941 0x1cbc1bf8d5905b6 0x2d66bb871d1a7e)))) (q (q (q (w 0x190c05d8541115d 0x1314254868b00de 0xb4c30288ab09b6 0xbd436287790ad6) (w 0x201c07c840b05e6 0x30405a82f105ee 0x6dc45b8d770e12 0x212445888bf116a)) (q (w 0x5a4041807b00d2 0x11c00c8d3f0e5e 0x22ac03e83aa8107 0x27f41ba8b390c0a) (w 0x2d403d82d30106 0x1a445888bf036e 0x35dc38481690182 0x11c45b88b50032))) (q (q (w 0xe940a340839092 0x27f4686881c81c7 0x174c11180a700ea 0x35dc38e892b127e) (w 0x34fc39781e70402 0x1bc0b480830032 0x1a4023856b0176 0x7c40eb40a785a6)) (q (w 0x40c0ba817b145a 0x3524435881b05ae 0x35c60e85671b6a 0x29c1a58397196a) (w 0x1a42b580bb00de 0x1cbc0f382010f96 0xb4c02380191a7e 0x27f2053c1690106))))))))) (q (q (q (q (q (q (q (q (w 0x88c03a87fb0712 0x24ac49f85d31456 0x34fc39781e70402 0x20c16980470032) (w 0x1ac62e40d782d2 0x35c1a58cb51b6a 0x34fc39782d3014e 0x11c00c8d770d9a)) (q (w 0xb6a053c1690106 0x2042ae83f30ac6 0x181469a88e71ac6 0x15ac16980bb00de) (w 0x21bc03d871d00d2 0x99406081b7123e 0x1c2404189331b16 0x394c49585d31aee))) (q (q (w 0x35e0b480470032 0x24242ff806b107d 0x362c13387fb01ae 0x1c244998e531256) (w 0x20c02380191aee 0x2a41e640d782d2 0x6dc1078d63034e 0x217c49188df0d8a)) (q (w 0x1d9c6bb871d0ef2 0x1f2c1a583970a76 0xbcc6c4826504c6 0x3c669f872f183a) (w 0x18ec32180a90d3d 0x61c13f82d70d8a 0x1bc30280f10bba 0x1de42b582d30176)))) (q (q (q (w 0x29c03d853b0ece 0x1f2c1a5839700d2 0x5a46c4826504c6 0x1cbc06b8c1d05e6) (w 0x20c02380191a7e 0x2ee03389008153 0x5d4078c06711ad 0x181405d85dd030e)) (q (w 0xd2c1cb8c1d0152 0x1cbc03d80a701ae 0x20c0238d3f0f96 0x6dc0ac408382d2) (w 0x2053c3c102c6 0x11540d88af90172 0x1d468688af0a2e 0x22ac2e2807f0102))) (q (q (w 0x3a7c01f816d037a 0x22c409188b5117e 0x6429d87711092 0x20c02380a30782) (w 0xde41bd81588003 0x247c4958d8b036e 0x432054c3c102c6 0x1814025823b0c32)) (q (w 0x1bc436f81ab02da 0x61c1448c51014e 0x159c1a68d4906f6 0x2a41a583970f0a) (w 0x28c00081690402 0x34fc3e5806900f6 0x646bb86cd0e12 0x1ec3018083008e))))) (q (q (q (q (w 0x12346728b9e8003 0x11e00088a08033 0x11242ad404b810e 0x26442628505154a) (w 0x2eac3908c0f1562 0xb941c18c5280d3 0x2494029827704b6 0x804195834b068e)) (q (w 0x36140cd84131172 0x1a42fc84cb088e 0x14ec3be860b125a 0x35dc3668d3f0f82) (w 0x40c67c813d0f1a 0x24dc02580471756 0x40c13f8ad080a7 0x106a034c1610916))) (q (q (w 0xc7203dc0750122 0xcdc0e18177123a 0xd2417782e91072 0x22e45688d4904fe) (w 0x40c496856b0002 0x14c0258bab14be 0x14e023860b19f2 0x14c0b18a5f0095)) (q (w 0xbec10f81388097 0x1f344108519020a 0x14ec3be86e70692 0x20f4029cd3f0e5e) (w 0x246c435890707ba 0x1bd2041c03700c6 0x99c127409184ce 0x20f2053ce210ff2)))) (q (q (q (w 0x5b46ab87771452 0x181402540a9806e 0x1dc4050404b8c1e 0x58c60186e08173) (w 0x31a453682c881af 0x2ee05d893281fb 0x1a2086c34b03fd 0x35dc384892d00f6)) (q (w 0x182c023802b19f2 0x1814307804b1172 0x272c601800e8097 0x58c52f80d7144a) (w 0x2994021825e801f 0x7bc39881c902ae 0x6b439840698096 0x33dc471892d0b2a))) (q (q (w 0x1a42fc804b124a 0x1a64ba80470076 0x143423f805904ad 0x22aa03dc3350732) (w 0xfba06bc04b1a82 0x351463241238dea 0x4542ad897714ea 0x57c2608041098a)) (q (w 0x21c26f802902c2 0x1a469f872f126e 0xec39888b90096 0x2a4c37a414b808e) (w 0x20e20acc075176e 0x10c088890300a6 0x1bbc3a6815902c2 0x244c43180470296)))))) (q (q (q (q (q (w 0x1a46bb803b1172 0x25dc6a288168297 0x3420b4cce514c2 0xe8c085851f05fe) (w 0x21c56789771072 0x29d422581690e9a 0x52c2fc8d850532 0x34fc39787791646)) (q (w 0x244c4318047126e 0x12c470803b1172 0x147c131896481a3 0x25dc41c844d0216) (w 0x4542ad84b90816 0x130402084c506da 0x584397806518aa 0x137c69f88170052))) (q (q (w 0x22e40348a0d0902 0xec398804b11c2 0x24e20a5c04701a2 0x2edc03d8a930776) (w 0x4021816100ea 0x7020b6c03b1172 0x13c05080ad0efa 0x5844bb89730206)) (q (w 0x9845498bb70956 0x1934091404f8076 0x1522091c8e114ea 0x2e64040877109ae) (w 0x25cc08189ef0142 0x12ac0b089771072 0x261c0278123176e 0xe742cb81a3102e)))) (q (q (q (w 0x1d340b689030082 0x6b40a586ef179a 0x244c43180690e62 0x12c470803b1172) (w 0x3602027c04701a2 0x25dc0818cc501e6 0x3394246858f1cc6 0x1cc424081ad14c2)) (q (w 0x249467b8daf0fea 0x1d5c470803b1172 0x4f43c6853b0ece 0x1fd2040c04b0bf2) (w 0x49c712830905d6 0x35dc38488e1054a 0x204377874d0096 0xec0238069009e))) (q (q (w 0x1f4c0248a7e81a3 0x14c41c8111159e 0x1bbc3a680d11206 0xec470804f0102) (w 0x11c43189131172 0x13c2023c04b00d2 0x22c55a831d0432 0x238c27984f70536)) (q (w 0x21c00180970afe 0xaba024c975019a 0x13e471845f0ad6 0x1d64471830109e5) (w 0x1a623e8e4d1532 0x278c22e841d0a55 0x140c11240819532 0xc3c18684590a62))))) (q (q (q (q (w 0x32407e86570a3a 0x117c06e856b0c76 0x12ea045c8e30cae 0x15ac5ad89fd0a22) (w 0x1d6407b84c5022a 0x11f429e83e31c9a 0x326025840706e2 0x10a066c20708d9)) (q (w 0x10e23e83e31752 0x1d341828acf0745 0x1ce42bd8169102e 0x17e46c28d7714ea) (w 0x11c02589370092 0x4450803b1172 0x1db400180808093 0x7b4178877909ee))) (q (q (w 0x179203cc51700f2 0x58441c81030172 0x1e453a808f0956 0x13c1f689390696) (w 0xec03480131206 0x4ac5c1404f91c2 0x131c60e820f061e 0x1e3c39c87791cc6)) (q (w 0x35dc69f8939028e 0x17e40458cf70aaa 0x22e44898925009e 0x11c00088a111c2) (w 0x238c496804b0092 0x193437a404992ea 0x22e439c81691526 0x13e00088a10096)))) (q (q (q (w 0x445080871aee 0x1bf2034c9370092 0x12ac53a8a930c9a 0x38941f683691072) (w 0x10c3048903125a 0x238445c80011142 0x49c4b940438096 0x1d340428acf02c2)) (q (w 0x35dc25c8a75009e 0x24dc025803b1b0a 0x1a40218e910bf2 0x2d6a021c0470092) (w 0x984549802315de 0x130c54c870101ee 0x2284024847d0192 0x10c02384070002))) (q (q (w 0x2a4c4cf404f8096 0x12445c804b14ea 0x2a643b88a4080d3 0x5840828b9f0142) (w 0x1a42558bb71072 0xd2c01d89030a2e 0x228402180cd1272 0x12c02380490002)) (q (w 0x15ac3ac40699172 0x1a423e804f1c9a 0x445080470096 0x49c17540438086) (w 0x42c06d8050809f 0x315404a87b51b02 0x398c081897700ca 0x29842468ce5102e))))))) (q (q (q (q (q (q (w 0x249445c8913008e 0x35dc39c800111c2 0x15543aa8daf0fea 0x12c02185f90092) (w 0x1460bd8220808f 0x214567804f02be 0x36bc3fa80470e9a 0x155469f87550ef2)) (q (w 0x12401d80430bf2 0x19341de40438096 0x12c00088a11526 0x25dc52240478092) (w 0x123467282f10206 0x3894027874d1cda 0x228401d88b90c12 0x11c02180490002))) (q (q (w 0x20e4672887480d3 0x24b471283ed06d2 0x11c03489030c12 0x12c470803b1172) (w 0x2022021c0430092 0x1cc2023c8e5082a 0x156402081570052 0x2f0404340498096)) (q (w 0x4021841702c6 0x28a456789e280d3 0x10c03487b680f3 0x2f04036874c80d3) (w 0xab2036c03b02c6 0x5443268a930c12 0x12c45c806900da 0x15467540698086)))) (q (q (q (w 0xc3c0ad815f19ce 0x1b60b18bc10c52 0x13dc4af8e7d09bd 0x1f4c088830f02be) (w 0x1b4370811d144a 0x1b6000841702c6 0x315a021c04300d2 0x313c1a5872906de)) (q (w 0x1b141fd40699b12 0x22e58b80428103 0x13946f2827b05d9 0x98c13440a1861e) (w 0x8b205ccd89183a 0x180402140c9841e 0x138c01b83dc819b 0x356a068c1770fa6))) (q (q (w 0x25c01b88e5089e 0x4c408d815b02c2 0x25e69f8779022a 0x376025877910a9) (w 0x1fcc079c44f1b09 0x1dda082c93111be 0xbfc275411b806e 0x9f441288210f9a)) (q (w 0x1c4c20883e7112e 0x227c69385bd0b9a 0x1a445386011886 0x1de43e5879f1646) (w 0x229469f85550e5e 0x211444c8893113a 0x12c0218001111e 0x13c4f8811a80d3))))) (q (q (q (q (w 0x2e208dc17b14c2 0x239440d893f00ca 0x48e45e891b10d6 0x2052093c4df02c1) (w 0x52e45b8837033a 0x5466338e31020d 0xd243fe80650455 0x2b446a48285068e)) (q (w 0x1234081814b02a2 0x34fc397803719ca 0x5a634985550f3e 0xdac1f584eb0701) (w 0x9dc0328c550b9a 0x206c4988e210ac2 0x246c43588e51252 0x1cbc3498169117a))) (q (q (w 0x12c2aa879f1a7e 0x35240a541698236 0x12344fe84390206 0x34fc397803719ca) (w 0x1df408d81690246 0x12c69f872f0a76 0x156c17f80148247 0x254c60d830904a2)) (q (w 0x1fa403e8267089e 0x1b6402588b11156 0x1c2469f872f0a76 0x192c41b414b9aee) (w 0x192c41541698fe6 0x2e8c193416d8fd6 0xc243f083491042 0x1cbc0b4820102da)))) (q (q (q (w 0x35dc36687091a7e 0x3a40a541698096 0x101413e816902e2 0x48c02580370006) (w 0x52e021896900d2 0x29e0258e73014d 0x12c13c8b0d02e1 0x5a408a812682db)) (q (w 0xdc0a5800502da 0x35dc3848123014e 0x48e0458069019a 0x180401b81171261) (w 0x1dc402485f90086 0x1a400c804b0a76 0x49e26f815e822f 0x140bb828f02bd))) (q (q (w 0x202410e87ea8297 0x5260a48d8682d3 0x1be40a4814b02d1 0x29c01b84cb1b0a) (w 0x35dc3848117019a 0x1a409180490bf2 0x10c301804b0116 0x45e10d8c5680d3)) (q (w 0x48e0bd804f14f9 0x12fc0ad80c71cdd 0x107c30d817b098a 0x1cbc16840c78212) (w 0x1f41da41099a7e 0x1fa445788b5116e 0x2420a4c04b1156 0x22ac3f4809180fa)))))) (q (q (q (q (q (w 0x58c093414b8096 0x420b804b09da 0x105c0b289e2824f 0x49c0b2c00100d2) (w 0x13b431487d30222 0x49e034808b0096 0x6b451d86010145 0x1d4021816514aa)) (q (w 0x58c0ad815f00aa 0x35dc3848001082e 0x49c034803f0116 0x56c0af80550152) (w 0x105c0b186e11782 0xfe09380690002 0x20243ef8c5f1025 0x1f4227896680d3))) (q (q (w 0x17e403587e70982 0x2a6000804b1126 0x49e00084970fa5 0x173420884eb0215) (w 0x227c69385bd06d6 0x315405c86011886 0x1e7c093880500ca 0x34fc2aa872f0ef2)) (q (w 0x2114447806d0cda 0x224c021803f1132 0x180c04580010096 0x2ec405440b98086) (w 0x1aba054c001005a 0x32646eb81d50bda 0xd0c1a388a70a22 0x1c243aa82f1056e)))) (q (q (q (w 0x254c0858d891726 0x113c0548d770aaa 0x1b453087e704ce 0xb4021803f111e) (w 0x22c000804b1126 0x113c18140a98172 0x1f9c1ce807d04ce 0x17e40358b5d0982)) (q (w 0x40258893005a 0x180408a8488824f 0x12bc26686030202 0x140548805024e) (w 0x12c00080b90006 0x1202054c08b0086 0x12c27680430c06 0x104c23082108173))) (q (q (w 0x255c2598453013e 0x32ec3f584b90ab6 0x1d9c39788ab11b2 0x17e40258d3f0a76) (w 0x22c05c80a8824f 0x14541dc81f88173 0x3154133845301b6 0x235c25c855b00ca)) (q (w 0x32ec40487eb024e 0x1c2439788ab109a 0xf7c2fc8d3f1aee 0x36e025813d0f66) (w 0x1fc44d184ad0fdd 0x36c048c091024f 0x4540248d770bf2 0x57c0b081770206))))) (q (q (q (q (w 0x33944c884df035a 0x13b405c80110dde 0x4c4036808b0152 0x20da054c03f0096) (w 0xb6431540b983a6 0x229c3008c43113e 0x1a3c1a886430b62 0x10c02988970d16)) (q (w 0x1e7c0168899108a 0xbc409e87b30aaa 0x2a441283491af2 0x22c20b803f111e) (w 0x14c46b402d8002 0x12c455884d1056 0xba4163852281b7 0x4c60218bf50d16))) (q (q (w 0x596287847b0b6d 0x18c205fc0bf1001 0xba413f8d811afe 0x30344fe8d7905e2) (w 0x1174281836d017e 0xa454f81030982 0x137c240873102c2 0xb405480430ab2)) (q (w 0x22c01f813d0f66 0xa1427540bf8096 0x16f42ee87330822 0x237c06b87cd0ac2) (w 0x213446e882b1a7a 0x12c2aa879f1156 0x3564123873282d3 0xbb40b282f107ce)))) (q (q (q (w 0xccc0d689910472 0x17e445a88b7074a 0x20c405c883482cb 0x1e7c69f872f1042) (w 0x243c16740b98aaa 0x1654235849100fe 0x1fe1d28cc507a2 0x99413182850d89)) (q (w 0x248c1fd810b0bba 0x1fc4858a01106a 0x113428383e716e2 0x12e42ad85110826) (w 0x64c29d87670eaa 0x13142fc85550f1e 0xbc409882ed035a 0x5a40c981650172))) (q (q (w 0x15543c7866d0d26 0x239a03fc5f9019a 0x16520b2c82b1182 0x5a6495893319ba) (w 0x5b641a83a50631 0x373c0d681691182 0xbc409884c502ca 0x17e403f89fd1af2)) (q (w 0xb4066804b017e 0x1fe01f80a90116 0xc3c05c8e650c35 0x36c0c9866d05e2) (w 0x1e3c09e87b307be 0x2c1205cc5f90aaa 0x5b41a482e904fe 0xbb426281ad0c36)))))))) (q (q (q (q (q (w 0x2fe6bb86cd0262 0xbc405c863f1af1 0xf7c2fc80db017e 0x1ecc066807f0092) (w 0xfc04580a9027a 0x180c01f806d005a 0x542ad402d8086 0xc241a2825101a6)) (q (w 0x1f41338c1b089e 0x229444c87e71b6a 0x1c2469f86d70e5e 0x224c447806b1aee) (w 0x5604580010096 0x99413182ff0101 0xd243e68d790972 0x270c2ad844d007f))) (q (q (w 0x224c44c884502ce 0x2094452808b0096 0xb4000888f002a 0x223c02988968093) (w 0x1240008899108a 0x560008015104a 0x1d466287d70fe1 0x56c0b0804702f2)) (q (w 0x155429d87550ece 0x117465985f90096 0x14c46ef83e70562 0x4543e9802d04fa) (w 0x14e02580968093 0x42400f82f11a1d 0x5840bc805902e2 0x12e4288850d02b6)))) (q (q (q (w 0x13b401681150fa6 0xf8c65980530096 0x5408a87d3005a 0x10841e9401f8092) (w 0x39343808a590946 0x54021853d08fa 0x29a024c02d0096 0x17e42658cb30236)) (q (w 0xd2419787cc80a7 0x466a814b020a 0x1f66bb802d0096 0x41c01fc03f1abd) (w 0x34fc3e0819b02a2 0x1ad41a48aba80ff 0x388441e882100ca 0x113403f88bd1036))) (q (q (w 0x1f408d80470326 0x66c25c855b0a22 0x1cbc2fc800100a6 0x1b343848d3f0f82) (w 0x18042aa878f1aee 0x7c0248043162e 0x11e01680150096 0x11340c9803f1c71)) (q (w 0x30ac0b2819b0972 0x150c08d8cb318ce 0x1f043bc85f90096 0x35e42aa878f1a7e) (w 0x2984091403f93fa 0x11c01f808a80a7 0x7e024801f002a 0x1aa405b831b1b55))))) (q (q (q (w 0xbb4177863505e2 0x1c59781c319fa 0x29c0a586b9006e 0x197c58b8b2d17b6) (w 0x34fc39780430c02 0x15543cf8d770e12 0x12c016801f0026 0x42201fc06b002a)) (q (w 0x5dc0a58e6905e2 0x34fc6bb80dd01a2 0x5400f803f00d6 0x6404180c6807f) (w 0xdc5cf8c12808f 0x12fc260845d02aa 0x12c02386f9098a 0x7c01f853b0ee2))) (w 0x3f802a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(3,98967590600839),(5,1761313),(6,981901281160552563),(7,1695777),(9,995415378846400626),(10,136351925583904),(11,131955825270898),(12,119859250864263),(13,517972787932028935),(15,1117019166123442208),(16,963884132261617799),(21,136903090692231),(22,1523827),(23,1135033560404377661),(25,297137347420929252496962289698),(26,16107921555),(27,126456119214201),(28,139104395567159),(29,1966227),(30,16107380883),(31,1117019165855006752),(32,981902929555505267),(33,1966266),(34,76473745551076932749303922),(35,614087780763794643811350749216),(37,1695930),(38,102815948431406),(39,14698029195),(40,106394327545145125275664529),(41,120408805417105),(45,100617461899378),(46,623992510040907897224212086940),(48,76170222490771708669714464),(49,1117019163707261062),(50,25841274978329),(51,1121465032799379488),(52,827013467078005049492532035598),(53,1286289),(54,16711630881),(55,14362787926),(56,774704908217745549),(59,12987588811659330912344),(60,100615851221126),(61,626463856500027076338846318646),(65,74961887300266248299307040),(67,1117024664419754118),(69,1523758),(70,126453501706273),(71,9731956782),(72,589407279233962660644847731736847657066528),(73,9597706286),(74,463919145969901590),(76,9335174026811630264434),(77,120409141239947),(78,7600707155339020124207),(79,11806479189566281744401),(80,75264524637600318206713903),(81,15704342561),(82,1139531114798727325),(83,91283050019909639678656559),(85,129207382007947),(87,1540279456911474758),(89,9335038892432046751883),(90,170160126987793745119591157619397316853792),(91,896345062003707906889892716591),(93,76171514168232512049340448),(94,2268186199260011093222982293004695722995455806136694095878),(96,11142315362309238022189),(98,8486430116044812189743),(100,123323420671525001648930841),(102,1925306),(103,9335174024612539990130),(104,9150620989090084102190),(107,1053944572620955691),(110,1020138763848356015698372329504),(112,9335174030109829611634),(113,309519468007683773187515605024),(114,102264245534753),(115,132503701987442),(117,9335043406478376927403),(118,1121499123834781831),(120,75263675979237051439996960),(121,544983388969500689),(123,118211728785612),(124,9187564028380088311922),(125,1042420474522404676952757035030),(126,76473745551076383328977010),(128,569518312129322200471960215577),(130,74962034820154200091713568),(132,9297807563935306866720),(133,4026925088),(134,309519467896818642466153775136),(135,563016479780634649),(139,247613398103517349160107237410),(140,1080967824081805344),(142,10201727009),(147,569518310136902703725421387792),(149,472926894779105337),(151,614087780800692615215955509294),(153,102816619053134),(154,131953946189870),(155,6936818029516498550830),(156,193520221224992),(157,4612167953620597448730),(158,420),(159,1823976541990764550),(160,72544146400066922349740170),(162,1135020366264647741),(163,309519467896949264999437090848),(164,579425459663803974669067305007),(166,15975704605182583496736),(167,7018293144695921571928420030791706),(169,166029410197518),(171,69521278376644494291419251),(172,130875075234677994501300256),(181,76473745627640326176055410),(183,30789479899153),(185,247615513834305575259969101846),(190,139100771664029),(192,71946777714159531832676183560560132128),(194,76171514199758266512801907),(196,126454374121488),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,309519468155257709832058560544),(201,1612415116274950179),(202,3394556734618204373009),(204,871585959134110398105921208352),(212,14429937710),(220,9150566931046450462752),(221,4612208486017848016928),(223,9298212941231439978587),(230,9187537010630480781426),(231,1035920284480225327),(232,76472896852210410891444338),(236,1139540462124204220),(240,12282372265),(242,70730241089747271422132338),(244,76473745650164368942637170),(245,8855419053359519367200),(246,193520221159456),(258,376865),(260,247614909666638251466359636002),(263,1585335793613381664),(266,842273195205484590),(267,1053936882281431087),(269,1824012830304206920),(272,12987588811663223259288),(273,1441218405239021600),(280,102816619380850),(281,9334894774494520754291),(282,871585959134110393701231083552),(285,58830449360938),(286,846823530906807084782120001591),(287,626472924402940925382088851629),(288,9335151500564874297500),(290,8855473083354196598806),(294,8338910223695779127410),(297,1139477232017145888),(298,97318255845422),(299,80273610948662),(300,94019452526638),(302,11476787246),(308,58488567363348641111710952743778910233),(309,43435876941838),(311,70729761325728686972256298),(312,6174736409),(318,139102919409821),(323,20605366676720917908702815054700265506),(329,1139543211641364653),(330,9335110950026084720754),(332,12987624852546682282016),(335,102816485367922),(337,102816619585650),(339,102816350888050),(341,819754100241612915),(344,990912328974418034),(348,14832820437),(349,14020966716625668972576),(350,76471457997162163891142791),(356,1139547609688113266),(357,1139547609419292786),(366,9150269673679834505239),(369,9187564044872695849074),(371,9335174026812032729202),(373,10335953035),(381,6107562013),(387,69520835506133846121111594),(388,1360130521329647633),(392,1121498023584948377),(410,139103053766856),(424,9187307279762229297181),(427,124252666609747),(428,299613227610234533879222730786),(438,136903762043084),(441,76473745654661923538010226),(451,136897050124345),(454,136903761952921),(458,98968060395688),(459,208915598712892),(461,842273747646120104),(464,9003029041347177382002),(468,2332742054721878788405404268511246),(470,102814740168737),(471,12550643865),(473,9298276030116445962354),(480,704545),(481,76473745650164371560259698),(487,4612136397083970347034),(490,14430118089),(491,534855084482549830733255573648),(493,9187564034979238871224),(495,1666451723256750181),(500,12415533088),(504,297135835857889432578336325656),(506,98967590625448),(507,8080516178031825715357),(508,1139513522344231051),(512,66524144861216),(513,995415378242396298),(515,136903627808882),(516,50583642456090),(519,1121513417552896114),(523,12214255649),(524,196819494412326),(528,136354006147224),(530,75264635254997320633229446),(531,534855083633995086548178124847),(535,76473745587089785239273586),(537,9335173996571838972018),(538,1080963976328306711),(539,9335174016363585175666),(541,115461137539186),(542,6937153599133337569508174022197303),(543,50582836740113),(545,76473192009122788559372335),(547,1585333595462623264),(552,481935743771074586),(555,120960977100914),(556,76473745587108476802629746),(557,76473745564587181741637746),(564,102816686727282),(566,1080992568866095151),(567,1139547609352282265),(568,282280555386464868729455443995),(569,4868347819560867150236207146205231),(572,1053958323831988271),(574,120410953375858),(577,120410684416114),(578,981902380739747955),(579,121510397894811),(580,579422134970316159343226077299),(581,1035928531555631151),(582,10335953031),(583,120409073787015),(590,8670811987839701573747),(593,1117014218052878488),(594,968376736571383963),(595,9335043393282626437235),(598,4243215057748501389391),(602,6899902023371278147630),(603,626472924144713527747822157938),(604,6174736416),(605,414379548256632864),(606,1035946125889749146),(615,1117024661198209072),(622,623994626214584615929455706284),(624,134702188298408),(625,10738524206),(630,113260234956847),(634,9297866158565191893116),(636,9187564044321865908271),(637,30790016974870),(638,66528238829624),(639,416),(644,132503433339027),(656,9003065053097269018671),(659,1035930730914537519),(660,1585399024592289884),(665,1117024661197520928),(666,9335174026807401980018),(667,626468388938625793089275478063),(669,428),(672,68727262109756),(673,871585959134056323021737222176),(674,2454456318477427859907135211257862),(675,827014676889565655717609332750),(677,34760565381070958293868591),(679,12550496302),(680,8633918497493259206703),(681,70729060223369592003510319),(682,424),(690,76473192009125537338515503),(692,8633923006042299793455),(693,15705358563),(694,8782565638935489725668479102959648),(695,8634062628076712517679),(696,74962256289203565623631904),(702,120409073705006),(703,10335871022),(704,76473192153242926383783983),(707,1080943079164600352),(709,74961887160647514367918126),(713,842267148361449518),(714,517972787932479526),(716,80273945772065),(719,1044962120431878259),(725,1139531115805499549),(727,5756041755717074796577),(730,626472923849565622568469332082),(732,1080992019110232232),(737,1139547602573566013),(743,15906685155),(745,463901001343385614),(747,130305953980587),(764,14362820694),(766,9335151511563211866284),(781,8043618171435868438560),(782,1035946125620830322),(785,950359589014364275),(788,1245217),(794,134704335839346),(803,819735406262214710),(806,1080977169930641423),(807,3691380761),(808,9334899244551123501081),(811,139104933027954),(819,842271545871089778),(820,986406529451376754),(823,131953945960582),(824,264946674421302480245042307089),(832,1139547610761887858),(840,102816619479154),(850,11476877451),(857,954879131560116373),(860,1139534964968824946),(867,3449143),(868,3481903),(870,3547451),(878,124259646742642),(880,10470162465),(892,8043708243432174190624),(895,68727262249052),(900,3547439),(901,9335174029561080512725),(905,109412029908202684592807978),(906,3383607),(908,9335169526510537777267),(910,3547447),(912,981902930159394931),(914,981902925864427635),(917,4612208486015968870432),(924,3547457),(926,9335174021861613166706),(928,1121520564580032626),(929,14698537099),(931,68725584298016),(934,131951194357894),(935,26391433527334),(937,463901001410535438),(938,3481935),(939,3514703),(940,9187496480434736799858),(943,255041945181199821217651351566),(945,3383639),(946,3449175),(947,3514711),(950,3383643),(951,3416411),(952,3514715),(953,1080990366620311591),(958,3514721),(959,1053922586415644778),(966,3449191),(969,9298276030114432434290),(972,113809990828177),(973,3416427),(974,1139547610090455154),(975,3481963),(981,68725382774813),(985,3449203),(987,16107307041),(998,3959816221),(1001,10537353369),(1004,1099002566443196530),(1005,8670816494190054449266),(1006,517964540790104090),(1019,1139547610761625714),(1025,1139544861915447469),(1040,1441184320109936669),(1053,76473708626048742719709299),(1061,837749804301860922),(1063,927821796849270862),(1066,871585959134110393705593700384),(1072,136901479964807),(1075,1139547610493157490),(1078,1139531114798792861),(1084,76473708738656327737770163),(1086,66527433523256),(1092,1121511768487010418),(1098,129205234262155),(1117,986406527370879090),(1120,68725382578205),(1137,1925166),(1142,1396146123604959254),(1147,1062978718233084019),(1154,1121520564311597170),(1164,1139547609419415666),(1168,1139535512979595432),(1171,8338910223695174844530),(1175,9335174026812368273522),(1178,6936818044912748806259),(1182,1117027412192166003),(1188,136355549216857),(1190,1117012018828288152),(1193,30789479956497),(1196,9335043359741414146080),(1197,12550668445),(1198,3394610785512663367712),(1199,828762947488817266),(1201,8080637777418975797363),(1205,1139547610090717298),(1206,102816619257970),(1209,131956026343517),(1210,1892398),(1216,1396182408629731366),(1221,139104596893867),(1225,6936818046562150465651),(1227,963850593868234838),(1229,76473745587107379573063794),(1236,9298086840444423700512),(1237,1134987379708313724),(1239,896319142465953906),(1240,1139547610493419634),(1241,69521352181640139468365958),(1243,2029358041783033077782),(1245,1103481976277581939),(1251,3416445),(1256,12550668435),(1258,9298280537012527595635),(1261,7505070978810781986970028349177906),(1263,14698373262),(1264,120411020517523),(1265,100615112966278),(1266,102814740168794),(1272,14698152083),(1274,6899902032168378056819),(1277,70730646931578211273465906),(1278,138550948626493),(1282,842273745229897842),(1283,1135035759427665981),(1285,120409141239978),(1286,9187559539076192723097),(1288,1139547609687761010),(1292,76473745587108477003858034),(1294,120409074057386),(1296,8634062630277010899082),(1299,1121515066619011186),(1302,8080367507011749019670),(1303,9298001285247925452954),(1308,1049465170840576134),(1320,12550561934),(1321,120960977617083),(1324,968389381021966478),(1328,10268844167),(1332,12765664862997775466522),(1334,995415378779332754),(1338,131955220938833),(1340,66497856833793073716871316),(1343,1080943079433035808),(1348,138553096110173),(1353,131951059410991),(1355,102814740168732),(1365,120410617782426),(1366,14698045582),(1367,11807051246232075108384),(1370,136351858401432),(1378,120407261847691),(1383,10537279627),(1384,481917599077490714),(1388,139104060383445),(1390,12765628834750780792858),(1394,1139539913039519898),(1401,1139513521673158810),(1404,481935743771099215),(1405,68725584314442),(1407,1441220603993653277),(1413,1558314196654440474),(1416,13892788369),(1419,1974318),(1420,9150404799263056519191),(1424,14698373280),(1430,1139543211641249949),(1433,13892796555),(1434,1261601),(1437,12765664863547799822362),(1439,1121530462130856089),(1440,14698127393),(1443,136901479940249),(1454,127008090284167),(1465,702640715096104976),(1474,9335151504415446753448),(1475,9335151511563212128460),(1477,15089999657227509891106),(1479,1121523315305160857),(1481,6174670880),(1488,311),(1490,63779392602162),(1493,13892796551),(1497,856730678146176996341057290266),(1499,100615113023631),(1504,10738606215),(1505,120960977551547),(1508,14497275987),(1510,136904701567177),(1511,9298140883638609731611),(1517,1974499),(1522,10738679823),(1527,1585335794418778144),(1530,1121528812863414441),(1538,10537353361),(1553,1139539913106481325),(1559,102816619479187),(1565,12684034080),(1567,136351656902713),(1574,113259361976353),(1579,14905419600110645796898),(1580,102816485294234),(1603,136355549462585),(1612,12322888959833657434129),(1613,9335151499467107565724),(1617,2312442301262406305528384630046738),(1620,15638126793),(1623,9335174029561348718773),(1625,136353804386393),(1632,102816619282566),(1634,12618036865563303231567),(1635,119311374590104),(1637,120406858768467),(1641,1135020365459718225),(1647,203417369329699),(1659,1080990368231252039),(1660,1695790),(1663,846820506821127387566534443087),(1671,101167351849095),(1673,1121521114201645228),(1674,1139513522210095258),(1680,8486430115490425069607),(1683,8633913996085943459883),(1685,8043483057952845250653),(1688,9150620988537844391975),(1695,413),(1706,1121523313090437255),(1708,3758489632),(1714,1558361475721683018),(1722,9187577559522083152025),(1723,432),(1724,4026990624),(1725,32989040082969),(1730,66526292607008),(1744,9187577548526832779416),(1753,1116992772810154000),(1754,96723215973965194959642656),(1756,138554572505149),(1774,11807051246232075173920),(1775,1139531116342124698),(1778,9187564034427402395801),(1784,8634098644228005576842),(1786,108202698242195238399959087),(1789,10470228001),(1791,1117005969499996217),(1793,1121530463137374361),(1804,108203104088588605979025455),(1809,8633724777281158995984),(1830,8486470663288825249975),(1833,9298212957725321977899),(1841,131955757875289),(1842,963872585039945786),(1843,963856092365529116),(1846,1040432681274458250),(1859,842273747645841542),(1870,1116995522328051832),(1875,111829881547431942942285874),(1878,102814606057617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xbb405b81c309c1 0xbc40828149165a 0x111c12980190a22 0x1e7c69f8779006e) (w 0x249c30085f90aaa 0x10c58b84ed17b6 0xb400a801f0096 0x640414037807e)) (q (w 0x2c5c01b88bd014e 0x1c2400f80430c02 0x257a01bc0151aee 0x3440bb810905e2) (w 0x664041801901ba 0x34fc3bc801f006e 0xde01f802d002a 0x180426580a7162d))) (q (q (w 0x10c01b80470df2 0x546bb8709003e 0x5601f85f90096 0x5200fc01900f1) (w 0x19c200ac0430c06 0x145c0ca403784ce 0x22dc45f87e907da 0x334c01b403f915e)) (q (w 0xde48489330ff6 0x27f45e78e530655 0x1265a08014808f 0x12437080531bf5) (w 0x1260008015082e 0x3340518ad101c9 0x278c01282ef04fe 0x1f4c0af81030222)))) (q (q (q (w 0x12c00f84ed023a 0x420b804902c6 0x278a00fc0150116 0x56c0af80550a12) (w 0x10c00f86e10032 0x5420b804902c6 0x14c405b40158002 0x4343cf88a70cae)) (q (w 0x349c20b88990aaa 0x10c58b80cd113e 0x4447802d002a 0x1fdc161842e803f) (w 0x229c2f1855f0f3a 0x54033826f0476 0xfb420b888f005a 0x40258893113e))) (q (q (w 0xdfc2e181388093 0x334693804880a7 0x400f88970116 0x35dc0c087cc803f) (w 0x33458b8d270692 0x2264447802d0086 0x400f8825082e 0x11f43ac8e4c803f)) (q (w 0x9c46658cc48093 0x22ac4038e65116a 0x14ec3b385f90096 0x116418685b480ab) (w 0x43203cc9050a62 0x446c88e701ae 0x15458b806d0c02 0x12408a87d300f2))))) (q (q (q (q (w 0x10c5ed804b0c06 0x1f60168015003e 0x432030c0611255 0xd2c04f83971c46) (w 0x18040008c0500c2 0x1f2c3978b1700da 0x1f4c03c80551a7e 0x12c3018049022a)) (q (w 0x5400f804317b6 0x15203cc07d005a 0x14b4281845b061e 0x2f6c0248a1912d6) (w 0x5400f80430c06 0x15603c804b005a 0x76c13182bb0411 0x42c29288c1041e))) (q (q (w 0x1544fe88bf1af2 0x212445888ab104e 0x1242fc8b1700da 0x1cbc025860317b6) (w 0x7c69f87cb0ef2 0x1e400a8043005a 0x208473384b880ab 0x14b422d82f1061e)) (q (w 0x1240368a190a22 0x1cbc025860317b6 0x10c016801f1a7e 0x12602a8079002a) (w 0x448f8e530ad9 0x1b4021802d0c02 0xd4441b407d802a 0x1f41cb810d0402)))) (q (q (q (w 0x35e408582f104c6 0x1e402a804913fa 0x469f8d770f96 0xb458b806d0c02) (w 0x239a024c043002a 0x1ac01f405581e2 0x124036860101c2 0x22ac0168043002a)) (q (w 0x2b3c425403f8096 0xfc2fc81490032 0x13b402480430c02 0x19c3fd403f8096) (w 0x15410083090fde 0x1804070806b0176 0x35dc384804900da 0xb402580430116))) (q (q (w 0x3f44b54067802a 0xdc00c84f480f3 0x13b402480430c02 0xe5c08640198096) (w 0x6469f87cb0696 0x1e405d80550402 0x42b5803f00ce 0x54024806d0c02)) (q (w 0x22c276802d0086 0x6602186030096 0x22fc6bc83870a81 0x5403688af0c36) (w 0xde00c89fd0092 0x38432b8b3f1cc9 0x1b430d8037098a 0x5400f80190092)))))) (q (q (q (q (q (w 0xde016804b0086 0x9045ed86dd1335 0xb8c02580e10cae 0x10c00a802d0c02) (w 0xe5c0c8401f803e 0x7c4fe80470176 0x35dc3e586cd006e 0x400c808b1a7e)) (q (w 0x1b4021802d0c02 0xc7c000c049002a 0x377c2eb8878802b 0xd9c2d5886d0a62) (w 0x288200cc001023e 0x31641a084b50c46 0xa5c000401f8002 0xde14e8000805b))) (q (q (w 0x201fc29f0001 0xd7c000404386c2 0x1261068000808f 0x2025c2130001) (w 0x4b400040558cce 0x1b6094800080cf 0x203ec1250001 0x44c000407f8662)) (q (w 0x20e09080008103 0x2045c3390001 0xcfc0004097867a 0x28e19d8000813f) (w 0x2053c3670001 0xa8c00040a98682 0x1360268000816f 0x205cc2a70001)))) (q (q (q (w 0x82c00040bb8542 0x31e1b28000817f 0x2066c3630001 0x279400040d193a2) (w 0x35e348800081a7 0x206dc4790001 0x1cf400040dd9846 0x3c63a0800081cb)) (q (w 0x207ec4430001 0x294400041079416 0x29605280008213 0x2085c39b0001) (w 0x1f64000410d9982 0x44e44480008223 0x208acd150001 0x1484000411b8fb6))) (q (q (w 0x47e4b18000823b 0x2090c5270001 0x3ab400041238a6e 0x4a62a78000824b) (w 0x2096ce9d0001 0x28bc0004131952e 0x52e33780008293 0x20a8c95b0001)) (q (w 0x15440004155875e 0x59e2a9800082cb 0x20b4cc2f0001 0x24d4000416d9326) (w 0x5d6529800082e3 0x20bcc3f70001 0x129400041819786 0x6462b280008307))))) (q (q (q (q (w 0x20cbc3f90001 0x5f400041999642 0x66e2b4800082fb 0x209ac1350001) (w 0x39c000419d8ade 0x68e24e800081cf 0x20d3c8950001 0x248400041338266)) (q (w 0x6be2be80008357 0x20d8c2310001 0x281400041b393ea 0x6f62c08000836b) (w 0x20e0c9af0001 0x2e1400041c78466 0x74e23480008393 0x20eac2930001))) (q (q (w 0x8400041d7849a 0x76e4b680008043 0x20f3c58b0001 0xa5400041ef98b2) (w 0x7e650e800083e3 0x204dc09b0001 0x109c00041fd875a 0x8062c9800083ff)) (q (w 0x209bc1370001 0x85400041a98352 0x8267438000840f 0x2076c0ed0001) (w 0x277c000420b891e 0x8465798000841b 0x2109c2bd0001 0x4bc0004017802e)))) (q (q (q (w 0x60598000825f 0x2d2059c0151945 0x14c40754015802a 0x20e2053c0a704fa) (w 0x218c4898939079e 0x3ae23e83b2816b 0x224a030c06111cd 0x85644e88970e26)) (q (w 0x3625f870b0019 0x86648382f904a5 0x8762bc85770dfd 0x23a2082c10511e1) (w 0x3ce46b87ef01e6 0x2c5c67c80350911 0x6a4471820700da 0x81e28c87dc806b))) (q (q (w 0x240c49284ad11c1 0x1bc58b89370996 0xd601a8cf90352 0x87e4728dff04a5) (w 0x1b4265857f025d 0x117467b80ae825f 0x144422b850b025e 0x6a40378b170532)) (q (w 0x34fc3b2877900da 0x2be01a8cf9027a 0x58c0ae89f10b31 0xea057c06d015e) (w 0x4be2bf8201162e 0x88a112cb171141 0x4bc09b81e70686 0x34fc39780350afe))))))) (q (q (q (q (q (q (w 0x34ac2234035844a 0x20c03e8081025a 0x2c5c530823c825b 0x14ec3b384cb0df2) (w 0x4de28c8adc825f 0x241c49888e5107a 0x40c040812d025e 0x1de43b88225006a)) (q (w 0x6a40378d3f0a76 0xd64718cf9015e 0x4c4069813b109d 0x2be041807d0206) (w 0x20b201ac2050069 0x23c447488d5026e 0x235c103882a825b 0x4d658b8134825f))) (q (q (w 0x9745564035806a 0x238c036801f0402 0x8040fc401f99f2 0x24c51080550906) (w 0x238c036801f041a 0x29c052401f99f2 0x7e0d7801e8127 0x121424f842501fd)) (q (w 0x16cc01d40a78186 0xfd406580ef03ea 0x30e188815b022a 0x151c3218d7514e9) (w 0x276c4fd83f50197 0x29c061827f006e 0x80412c82550622 0x1d401a81a9009a)))) (q (q (q (w 0x27ea01bc161011e 0x9fc1ca89db0196 0xdc05481ef038e 0xd40bb86f9098a) (w 0x1ecc29d875700de 0x7c67c88e3027a 0x23c03a815b0352 0x1334080403782c2)) (q (w 0x1d40478068809b 0x14ec3ab8161006e 0x1bc00f8cf9009a 0x2c5c53a40378352) (w 0x1a40bb8a891726 0x56c0b08075011e 0x33e4026853b0eae 0xdc0d4806f003e))) (q (q (w 0x15401d8926806f 0xdc58b81a90252 0x15fc00f88e30ad6 0x34c6958b3a806f) (w 0x20c03e80810206 0x1de402881ea80d3 0x138c0408b171a7e 0x33e429d877100d2)) (q (w 0x6a4037801f006e 0x203453087ee80a3 0x298473140a7889e 0x1545c984b914ea) (w 0x2c5c03c89271512 0xd4471856b00a2 0x1f4040801f0352 0x7e67c80370106))))) (q (q (q (q (w 0x23c0af4035966a 0x20400f81630b5e 0x7e01a808300fa 0x5e402380cd07e9) (w 0x7e09a801e806b 0x227a01bc069132d 0x7cc2dc4047842a 0xd0c0fb809680a3)) (q (w 0x29a41f681be811f 0xd0c05140c38fba 0x71c0f783948197 0x25d400f40a98152) (w 0xa0c17982da803f 0x3be1898de4819b 0xca047c08f0e9d 0x1d4c2e981dd03f6))) (q (q (w 0x1554364824e8067 0x165208ac0750203 0x77c05e4129850e 0x6c12484011ab2) (w 0x4f43c68e190f66 0x6dc066812903f6 0x4fa00dcd770e3a 0x260416f828d003a)) (q (w 0x94462b803305f2 0x1c7438480cd0036 0xf2409482031aee 0x165409e878d1c32) (w 0x12c47b401b836e 0x64052401d87fe 0xc340e282ec8033 0x17cc20188f68067)))) (q (q (q (w 0x296076804901ba 0x19c00e86a7012d 0x84200ec04b0156 0x167426140498092) (w 0x167a033c0db02d2 0x32ba055c1cb077e 0x2e2c1bf40438086 0x324131826504d2)) (q (w 0x3263978779017b 0x13e40e781a113a9 0x2fbc49f40cd85da 0x6340d940dd920e) (w 0x82c1b689e10253 0x60209ac06d00de 0xcd40d9812300be 0x7c036819d0416))) (q (q (w 0x57404281228277 0x2f040a5813f803e 0x32c6bd416981a2 0xec40b88a10556) (w 0x52a065c6090086 0x32c0418041077e 0x18240378bcd0276 0x6f410581228277)) (q (w 0x1020bbc01f00da 0x19c4f181a9877e 0xcc0cb817711e6 0x5a20d7c609003e) (w 0x6bc09d816982f6 0x7409a413b8c12 0x4a200ec06d15ca 0x4d60d1803b091a)))))) (q (q (q (q (q (w 0x1df400684c500ed 0x29840ab40778a76 0x7409a808300ee 0x4ec00f806f08da) (w 0x31c401401d80d6 0x60c00680ed0d06 0x2edc0b0810d041a 0x7423688f30242)) (q (w 0x2a200ec01f0276 0x5845c7809d00ae 0x7400f80cb09ca 0xaac07e40a980de) (w 0x2a4065c003000a 0x2a63048043003e 0x6a406982fb0261 0x1bc054806d0106))) (q (q (w 0x5fa054c01d14ea 0x6440ad81231aaa 0xcc0cb8609003e 0x2ac0a08b5c81fb) (w 0x65c479806713c6 0x7c30480a90066 0x2a601d81b280cf 0x1b403b84e50019)) (q (w 0xc1c0fb817d0152 0x632006ca9300de 0x5f4049804b0e4a 0x28340b0815b02fe) (w 0x12e00f846d018a 0x278c0bf872502bd 0x12c03e806d0102 0x3406288f3141a)))) (q (q (q (w 0x3600f801d00ce 0x7600f82eb0245 0x12e00f80cb0076 0x1a4033ca610441) (w 0x1ac025806d00ef 0x14ec3be8771095e 0xaac08c80a28097 0x7c04e81608153)) (q (w 0x2a400480050157 0x193408040c5803e 0xd0c0b881f70197 0x7c0258a9314fe) (w 0x64424681228203 0x3554110410d803e 0x1ac0bb810d00d2 0xcc0cb8609095e))) (q (q (w 0x7dc08a8160821b 0x3f600f80fd02fa 0x3f404183e91cd9 0xcc0cb810d1526) (w 0x14ec3b8877d0202 0x3400f86090086 0x34021804a8067 0x1dc43be80768097)) (q (w 0x12c09a806d0a76 0x12e00684af00d6 0x7c04e81090251 0x6cc0fb830680ef) (w 0x68c03b800501fb 0x10c0624077803e 0x12c549803300ee 0x2040f54077803e))))) (q (q (q (q (w 0x12e025807700da 0x123403bc03b0e99 0x29403440c585d6 0x1f4036853b0ee2) (w 0x1dc08c81a6814b 0x3b203bc01f08da 0x29406280770092 0x34019804b08da)) (q (w 0xec094400d803e 0x69410b403385d6 0x5940d982ab0093 0xbac01980050097) (w 0x32a03bc01f0c12 0x240d981f71526 0x29603b801f0156 0x140d980490151))) (q (q (w 0x1dc30480a50006 0x12340194049803e 0x6cc00480aa8067 0x2a4c024830703ee) (w 0x3f203bc01f0066 0xcc03b80051526 0x2d2019c01f0092 0xcc024c1030102)) (q (w 0xec0ac4077801a 0x42a052cd7702c2 0xd0c04b80a3017e 0x1ce41758a930702) (w 0xbc46ee40a39aee 0x2a605d84ed05d2 0x12340b08a930299 0x6b432682508157)))) (q (q (q (w 0xbac1868a9305da 0x2a4384874d0146 0x3403b8d770e72 0x7c6bb80ab003e) (w 0x36006804900ee 0x1266ee82f7102d 0x27a03bcb330251 0x32051c18d031e)) (q (w 0x345d5803b00ee 0x1c84040806680ef 0xb54450406780da 0x7dc321874f13f6) (w 0xd0c0cd81711316 0x19c5498a7f0b0e 0x183c155853b0efa 0x1bc041860b0086))) (q (q (w 0x1b400f814b0e42 0x40c05a800d00ee 0x1d32033c0770102 0x34015803b1666) (w 0x20c4f1407780ce 0x19c015807700fa 0x1dc4034400d801a 0x1b846fd853b14c2)) (q (w 0x56c1e0806d0102 0x36006802b82c6 0x24092809d0211 0x2ccc01d80a28013) (w 0xcc00685330686 0x1512019c0331756 0x1d3448189730022 0x218c4708913126e)))))))) (q (q (q (q (q (q (q (w 0x12e458889488077 0xec64389730b0e 0x1f403680810106 0x3400f80330206) (w 0xcc052801e8067 0x240c4b985448077 0x23844898863126e 0x44040806d0206)) (q (w 0xec03e808313c6 0x82006c00d0066 0x20c4f1800d0e42 0xcc01d807d00da) (w 0x14bc0c2400d8056 0x1a9409440118126 0x180c0ab40218366 0x348447688088067))) (q (q (w 0x1fc42a587f28077 0x11c18382670fd6 0x12f430080da808f 0x152c40a40678c06) (w 0x32034c8051026 0x180400640778c06 0x10f422e8174813b 0x1a440440a38a22)) (q (w 0x1dc300819d009a 0x24006806700de 0x12a004c01f0042 0x14001801f013a) (w 0x1f4c2a140098012 0x32a4310402190aa 0x1ec0f086a707aa 0x180c16981611366)))) (q (q (q (w 0x19e08f81608097 0x48c04d80010096 0x343a000c01f033a 0x56c0ff817f01ea) (w 0xc246848902c2 0x2400680930002 0x600f809d033a 0x15e424a867307e1)) (q (w 0x2e946bc89a91726 0x14fc0bf840b01d2 0x11d4288814304fe 0x6040fc834308ba) (w 0x16402b809b0a1e 0x58412b815b009e 0x12e0ce82d3095e 0x67402580670911))) (q (q (w 0xd453c81788097 0x4643080ed0022 0x2ad465481e109b9 0x10844a684ef063a) (w 0x3d40bf86b30022 0x7fc23a802d1a1e 0x12240b2816102b6 0x12c001848d1442)) (q (w 0x3400f819d0002 0x1be2000c09d0012 0x584042805702fa 0x18c0cb8bf5098a) (w 0x180c00f81910246 0x844117823e8023 0xd607682ed018e 0x1fc43f78ea70fd9))))) (q (q (q (q (w 0x1ecc4ed8105089e 0x151c2248035027a 0x4f43ab87b313b6 0x9c01280410a76) (w 0x5940b0827f00ea 0x180c0088003091a 0x482001c01f0322 0x3400f80330c06)) (q (w 0x1fb2008c0090002 0x2144ed809112a6 0xc3c0b0827f0412 0x35dc09e87b30916) (w 0x7c30180cd05e2 0x2404e80010006 0x18a008c011001a 0x3400480110c06))) (q (q (w 0x1fac09387ec8023 0x2d1c1788d5904ce 0xea2019c60305da 0x235447488ef1512) (w 0x215401081050fa6 0x1c240a9853b0efa 0x4f43d983df1aee 0x9402080330c06)) (q (w 0x12340b08075004e 0x40018011000a 0x3400f8009013a 0x1dfa000c00d0c0a) (w 0x14ec3b8860115ba 0x40c069884f1a56 0x1b4041808100fa 0x161e7882e8007)))) (q (q (q (w 0x30fc07d825305b9 0x26037813d1966 0x14443ee80f3120d 0x36d41a1819b094e) (w 0x1ce401c800914c2 0x1dc4037814f1aee 0x158400d40098a76 0x203c40a88130ffe)) (q (w 0x129c15c8c9a8023 0x35ec1a1819b1376 0x6e34980390022 0x209444b8137113d) (w 0x11bc00340219126 0x6e01c801b01de 0x194413f8d3105b5 0x446bc83430336))) (q (q (w 0x1a4c6bb871d187e 0x68416283d68023 0x66c0b8816d1076 0x36d437c8343098a) (w 0x1ce4040801114c2 0x1f410b806d1aee 0xc041801b0072 0x20429d87710042)) (q (w 0x12008c10300da 0x4f43d98cdf0812 0x12e42628bc9043a 0x1dc40088a891766) (w 0x40c03680810a76 0x924135821a8023 0x35e41c082f318ae 0x23fa00dcd770e72)))))) (q (q (q (q (q (w 0x16842888df50fba 0x66c0b6868f094e 0x1324263801b0686 0x298402386f9098a) (w 0x4bc026819300d2 0x13fc3cd813d0f1a 0xf7c01080090072 0x11c0fb813d0f66)) (q (w 0x4bc026806914c2 0x1dc427f879b00de 0x30c00240098a76 0x64c0048a891766) (w 0x4403783df025e 0x4f43b8878d0f66 0xc04e80770a76 0x204081800d003e))) (q (q (w 0xe000806d0106 0x3b42fb81d9047d 0x1ab452c84a2800b 0x60c392893d1076) (w 0xa4177802d00fe 0x1f412b806d0082 0x5fa004c08305a6 0x3b4050800504e6)) (q (w 0x204006801f0012 0x1c940af83b70306 0x10401482ef00fe 0xb4c03e825700da) (w 0x2bfc41740058106 0x5145038bb315ba 0x35dc6bc87710e72 0xbc40028a890a76)))) (q (q (q (w 0x1b404081030306 0x1dc04e80030002 0x20c03e8036800b 0x1334053400980da) (w 0x4e409687dd025e 0x14ec3be877103da 0xc413a80ac8023 0x11242a686f90112)) (q (w 0x14ec3b8812d0372 0x84c38c80730037 0x2a240ea80ed042e 0x1dc400480110a22) (w 0xc04e80050a76 0x1f4081800d003e 0x1814000806d0102 0x1fea000c02b001a))) (q (q (w 0xe4a98d7916e6 0x2bc4d5400585e2 0x26041807d0efe 0x365498c871ab1) (w 0x44c2ea8487013d 0x6ac18a86ab007e 0x195c48c82cb0592 0x2f4495401185ce)) (q (w 0x2f445340259216 0x322013c899100a 0xa64db82df0e2a 0x3684015c1c908b1) (w 0x193a016c657096e 0x2cd2018cd3f0192 0x344c0e940338102 0xd600081f101ca))))) (q (q (q (q (w 0xde000806d0361 0x7e2020c001002d 0x14e4036850f039a 0x331c56c868102fa) (w 0x442ec85cf0bb6 0xa2008c92f05ce 0x10d43b9893905ee 0x228440b891310c6)) (q (w 0x1bc00f815b02c6 0x4430488e100da 0x240a008c0010082 0x218c21a802982e6) (w 0x7c45088171226 0x104037801111c2 0x11e2b8801e8023 0x4600886090c52))) (q (q (w 0x174083814302b9 0x794555805f00b2 0x1b423e86690562 0x1cdc3be85288097) (w 0xd0c5c3837f0a22 0x67c16585fd198e 0x10c01682f1062a 0x10431480010cae)) (q (w 0xc449c40118022 0x228440b891310c6 0x7c314801111c2 0xa40368a2c8023) (w 0x205c4898863086a 0x18a465988e11142 0x7c008804100de 0xa60c4802e8023)))) (q (q (q (w 0x3640c384190165 0xa40db82df05b6 0x5bc0328d7b04c6 0x400f82f70c9e) (w 0x1e346bb871d0016 0x11342384029827a 0x1d1c5f78afb1616 0x2054406820f07da)) (q (w 0x1dc4014880f103a 0x469f853b0ef2 0x12fa018c00b095e 0x1cbc262876d1aca) (w 0x145c0058aff0f56 0x102c08b872a809b 0x135c34583db0c86 0x13e00584c509a6))) (q (q (w 0x13c4ae83570375 0xd6c02682f105fa 0x6543f3806b104a 0x229c44b83ed0a2e) (w 0x211444c889f100a 0x2c5ed801f0062 0x38430184070096 0x224a025c0010c02)) (q (w 0x38402588090052 0x14a025c0010c06 0x1da43b187390ef2 0x117416584c519fe) (w 0xb44b582f1062a 0x61c012402d80de 0x13ec04a872f0ef2 0x37c17b8d3f0c9e))))))) (q (q (q (q (q (q (w 0x4ac00a4025899a 0x163410780c1098e 0x1df4384878d028e 0x35dc09e83a5036e) (w 0x207440a88130a76 0x4012880f0ffe 0x13340714015803e 0x2264402889d114e)) (q (w 0x39c5ed802d002a 0x12c300862900de 0x5600880010c06 0x224c06f8ba10075) (w 0x1bc00f80151012 0x5600886030096 0x1b408388bb03c9 0xb63018010804b))) (q (q (w 0x66c2fa863501ed 0x1ae435786ad0077 0x12e000801f0072 0x12c01880291011) (w 0xd0c01280130ad6 0xa6000800b1af2 0x229401384d912b1 0xa44228893100a)) (q (w 0x34fc3bc872f1ab2 0x35e41a180250026 0x4300801f0016 0x5461f8011005a) (w 0x9e30080108017 0x1bc31480a30271 0x1d9c69f87791966 0x5400586030a76)))) (q (q (q (w 0xd6449540298022 0x126434c82bf0326 0x111c13182350826 0x35646c284fd10fa) (w 0x34fc3bc80dd1af2 0xb600f813d0f1a 0x6640bf86470419 0x229408788a70032)) (q (w 0x32cc0ce8029100a 0x9c314801f002a 0x94c58c40198016 0xd0c0cd827f09f6) (w 0xa600f80391af2 0xa601486030059 0x229430182530059 0x9c31480190052))) (q (q (w 0x30fc005806f1966 0x912005c011002a 0xdc0054011886a 0x175453686b0802b) (w 0x84c0d582cd0876 0xba409081c3063a 0x1040eb808701ae 0x7c0f880350c12)) (q (w 0x54000800b016e 0x37c40f181d08033 0x59406b82e90106 0x2c05b801f03b6) (w 0x6600c80278002 0x377439b877d0441 0x6c4174808105e2 0x640208001016e))))) (q (q (q (q (w 0x66314800b002a 0x1302013c601004d 0x70408887930d06 0xba4041818b1be2) (w 0x7c0ed816501ae 0x75a014c001016e 0x1804014801517b6 0x40058019004e)) (q (w 0x46008806e8017 0x2a00ac60f0015 0x2eac09140198c16 0x9e00f806d0e86) (w 0x474013801700f1 0x18142b5801f0cae 0x2eac0b340278002 0x400f806d0e86))) (q (q (w 0x2a4c0478a7e8053 0x12404087990ee6 0x430284310266 0x2c0138d3f0e5e) (w 0x228400a801f0032 0x430284310266 0x10400840198016 0x5400c8c3f003e)) (q (w 0x400584310266 0x2e314800b0c0a 0x10dc0d585f30fed 0x2c0008a270596) (w 0x4173816b0023 0xf9402840158016 0x400882e68033 0x2c00085348023)))) (q (q (q (w 0x380c296802a804f 0x10c0678657071a 0x26c2015c00b0002 0x25ac1b984e90b62) (w 0xf0a016c00b0002 0x1e7405c807909ca 0x34c2018c00b0002 0x1b1c27d82e105f2)) (q (w 0xe344d84035827a 0x1e43fb85910852 0x10cc0228a11018e 0x10c701811d0c1e) (w 0x2c00f802b0cae 0x240ad402b8002 0xbac3a6400994c2 0xde01e8a610296))) (q (q (w 0xdc5498155155d 0x18240158d3f0e5e 0x32015c00b003e 0xac005801f006e) (w 0x260bd8008801b 0x2a006c6030019 0xf63db802b8012 0x1b8453081fd0039)) (q (w 0x340b180d102a2 0xf200ec6090016 0x3c304801d0c06 0x5ec058400d801a) (w 0x7454984ba803b 0xc4c0f488670032 0x326c28883430356 0x139c04c84230856)))))) (q (q (q (q (q (w 0x4417384c5071a 0x2c00f8027002a 0x460008657001a 0x15ac23680290061) (w 0x46006801f0022 0x11a00ac1550015 0x663058011001a 0x133a00ec1690015)) (q (w 0x4400c801d1526 0xdc0054011803e 0x5c239806e8033 0x64549800114ea) (w 0x5e305801f001a 0x440058b110055 0x546dc4017802e 0x7c00b801114fe))) (q (q (w 0x1d7c0408be48023 0x2a4c3708c4d14ea 0x105c0078019011a 0x7c00881630782) (w 0xb403c400f801a 0x2b140b340118002 0x5ec000801f00da 0x114200bc00b14c2)) (q (w 0x34c3bf884f1a56 0x5409f810300fa 0x2c0928a6102f6 0x3c3008009002e) (w 0x2600786050016 0x3a00bcdb30005 0x47400840198c02 0x400f80e10cae)))) (q (q (q (w 0x3fc0118a388023 0x130406a80050d1e 0x55427284070c3a 0x3c400f80090016) (w 0x342b580110002 0x26a2002c00f0032 0x2aac31a868b098a 0x1f8200ec06d0292)) (q (w 0x514017835b1932 0x2a241d086430d3e 0x1d5407c801d081e 0x13fc2aa82f1138e) (w 0x3c400f800b0006 0x14030806f0002 0x3c00c856b0022 0x2c0aa8009001a))) (q (q (w 0x75401d86ae800b 0xd0c0128c9b0026 0x1ae46bb87391b6a 0x15ac00f80090002) (w 0x3c00680050032 0x94c3fc4011802a 0x1b24183830906ea 0x35dc39c8db50aaa)) (q (w 0x12c457c4013803e 0x41437c82190036 0xe401a800700e2 0x9fc01f802100aa) (w 0x25c045810300fa 0xd0c00981f7020e 0x35dc3b787391b6a 0x44037821f09fe))))) (q (q (q (w 0x240078001002a 0x340028019003e 0x5c21f8dfe8023 0x55407580031512) (w 0x442b5801f0016 0x340048019000a 0x542a140038002 0x34fc3bc800300de)) (q (w 0x181400480050022 0xcc3704003801e 0x46a001c0090006 0x13040eb856b1876) (w 0x72c0af86e101ea 0x1c0da81c114c2 0x20c178830b13c6 0x16c03e806d0102))) (q (w 0x2dc06b81b105d2 0x580010006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h31 h32 h48 h55 h56 h59 h61 h75 h79 h95 h96 h97 h111 h112 h119 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3921,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1038,(R Z1899 u97 97),(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z319,Z4027,Z319,Z319⟩,Z1236,Z2106,Z3112⟩,⟨⟨(R Z616 u75 75),Z4128,(R Z616 u75 75),(R Z616 u75 75)⟩,(R u32 Z1411 32),Z2307,Z3538⟩,⟨Z830,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3942,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1081 18),(R u98 Z1938 98),(R Z2911 u128 128)⟩,⟨⟨Z369,(R Z4046 u56 56),Z369,Z369⟩,Z1273,(R u98 Z2152 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u79 Z656 79),Z4152,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1452,(R u48 Z2343 48),Z3591⟩,⟨(R u82 Z907 82),Z1752,Z2647,Z3808⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3981,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1121 82),(R u119 Z1987 119),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4079,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1316 82),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3325⟩,⟨Z710,(R (R Z1499 u95 95) u125 125),(R u63 (R u48 Z2385 48) 63),Z3635⟩,⟨Z949,(R Z1795 u97 97),Z2706,Z3858⟩⟩,⟨⟨⟨Z244,Z4008,Z244,Z244⟩,Z1182,Z2067,Z3003⟩,⟨⟨Z528,(R Z4110 u56 56),Z528,Z528⟩,(R (R Z1367 u31 31) u59 59),Z2257,Z3445⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),Z1533,Z2499,Z3706⟩,⟨(R u82 Z997 82),(R u98 Z1839 98),(R Z2751 u125 125),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3928,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1051,(R Z1904 u97 97),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R u79 Z331 79),Z4031,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1247,(R Z2114 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z638,Z4132,Z638,Z638⟩,Z1424,(R Z2324 u111 111),Z3543⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),Z3784⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3947,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1088 18),(R u98 Z1948 98),Z2932⟩,⟨⟨Z380,Z4051,Z380,Z380⟩,Z1282,(R u98 Z2161 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u79 Z660 79),Z4156,(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R Z1470 u31 31) u61 61),Z2361,Z3596⟩,⟨(R u82 Z914 82),Z1765,(R Z2673 u56 56),Z3817⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3985,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1132,Z2011,Z2969⟩,⟨⟨(R u65 Z452 65),Z4091,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1325 82),(R u48 Z2228 48),Z3335⟩,⟨Z718,(R u32 Z1503 32),(R u63 Z2396 63),Z3642⟩,⟨Z961,(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨Z287,Z4012,Z287,Z287⟩,(R u32 Z1196 32),Z2077,Z3016⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2269,Z3488⟩,⟨(R u32 Z791 32),Z1545,Z2525,Z3724⟩,⟨(R u82 Z1007 82),Z1854,(R Z2776 u56 56),Z3902⟩⟩⟩,⟨⟨⟨⟨Z88,Z3933,Z88,Z88⟩,Z1064,(R u34 Z1911 34),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨(R u79 Z335 79),Z4036,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1256,(R u34 Z2122 34),(R Z3123 u128 128)⟩,⟨⟨(R u79 Z646 79),Z4144,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1436,Z2329,Z3560⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1736 98),(R u119 Z2621 119),Z3793⟩⟩,⟨⟨⟨Z173,Z3953,Z173,Z173⟩,(R u82 Z1107 82),Z1958,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z405,Z4057,Z405,Z405⟩,(R u18 Z1290 18),Z2174,(R Z3228 u125 125)⟩,⟨⟨Z671,Z4160,Z671,Z671⟩,Z1479,Z2365,Z3615⟩,⟨Z924,Z1777,Z2690,Z3835⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3995,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1154 u31 31) u55 55),(R u48 Z2026 48),Z2989⟩,⟨⟨Z498,Z4099,Z498,Z498⟩,(R u82 Z1332 82),(R u48 Z2235 48),Z3357⟩,⟨Z722,Z1510,(R u48 Z2450 48),Z3665⟩,⟨Z970,(R u34 Z1814 34),(R u119 Z2729 119),Z3880⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4016,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1214,Z2088,Z3086⟩,⟨⟨Z604,Z4119,Z604,Z604⟩,Z1394,Z2276,Z3495⟩,⟨(R u48 Z795 48),(R Z1550 u96 96),Z2541,Z3739⟩,⟨(R u82 Z1011 82),Z1868,Z2787,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3937,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1074,(R u34 Z1922 34),(R u119 Z2888 119)⟩,⟨⟨(R u79 Z344 79),Z4042,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1264,(R u34 Z2134 34),Z3196⟩,⟨⟨Z651,Z4148,Z651,Z651⟩,(R Z1443 u96 96),(R u48 Z2333 48),Z3575⟩,⟨(R u82 Z901 82),(R u98 Z1742 98),(R u119 Z2632 119),Z3801⟩⟩,⟨⟨⟨Z185,(R Z3957 u56 56),Z185,Z185⟩,(R u82 Z1114 82),(R Z1979 u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),(R Z4061 u56 56),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1302 18),(R Z2196 u59 59),Z3318⟩,⟨⟨Z701,(R Z4164 u56 56),Z701,Z701⟩,(R (R Z1495 u95 95) u125 125),(R Z2377 u112 112),Z3619⟩,⟨Z936,Z1789,Z2696,Z3847⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4002,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1167,Z2053,Z2994⟩,⟨⟨Z515,Z4106,Z515,Z515⟩,Z1349,(R u48 Z2242 48),Z3397⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R u32 Z1515 32),(R (R u48 Z2459 48) u64 64),Z3688⟩,⟨(R u18 Z974 18),(R u98 Z1828 98),(R u119 Z2738 119),Z3884⟩⟩,⟨⟨⟨Z306,Z4022,Z306,Z306⟩,(R Z1230 u96 96),Z2094,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z612 u75 75),Z4123,(R Z612 u75 75),(R Z612 u75 75)⟩,(R u32 Z1401 32),(R Z2297 u61 61),Z3503⟩,⟨(R u79 Z805 79),(R u32 Z1620 32),(R u34 (R u18 Z2561 18) 34),Z3758⟩,⟨Z1025,Z1886,Z2795,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3922,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1039,(R Z1900 u97 97),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨(R Z322 u15 15),Z4028,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1239,Z2109,Z3113⟩,⟨⟨Z618,(R Z4129 u56 56),Z618,Z618⟩,(R u32 Z1412 32),Z2309,Z3539⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2594,Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3943,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1082 18),(R u98 Z1942 98),Z2912⟩,⟨⟨Z377,Z4047,Z377,Z377⟩,Z1274,(R u98 Z2154 98),Z3220⟩,⟨⟨(R u79 Z657 79),Z4153,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1455,(R u48 Z2344 48),Z3593⟩,⟨(R u82 Z909 82),Z1754,Z2655,Z3810⟩⟩,⟨⟨⟨Z194,Z3982,Z194,Z194⟩,Z1126,Z1997,Z2965⟩,⟨⟨(R u65 Z441 65),Z4081,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1319 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3327⟩,⟨Z713,Z1500,(R u63 (R u48 Z2388 48) 63),Z3637⟩,⟨Z951,Z1799,Z2707,Z3860⟩⟩,⟨⟨⟨Z247,(R Z4009 u56 56),Z247,Z247⟩,(R u32 Z1184 32),Z2070,Z3004⟩,⟨⟨Z532,Z4111,Z532,Z532⟩,Z1369,Z2258,Z3447⟩,⟨Z777,Z1534,Z2511,Z3716⟩,⟨(R u82 Z998 82),(R u98 Z1840 98),Z2753,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3929,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1057,Z1905,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z332,Z4032,Z332,Z332⟩,Z1248,(R Z2115 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z639 u15 15),Z4141,(R Z639 u15 15),(R Z639 u15 15)⟩,Z1428,(R (R Z2325 u111 111) u125 125),Z3546⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),Z3786⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3949,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u18 Z1089 18),(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z401,Z4053,Z401,Z401⟩,Z1285,(R u98 Z2163 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z663,Z4157,Z663,Z663⟩,(R (R Z1471 u31 31) u61 61),Z2362,Z3602⟩,⟨(R u82 (R Z916 u66 66) 82),Z1766,Z2678,Z3823⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3986,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1141,(R u48 Z2013 48),Z2971⟩,⟨⟨(R Z455 u75 75),Z4093,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u82 Z1328 82),(R u48 Z2229 48),Z3337⟩,⟨Z719,(R u32 Z1504 32),(R u63 Z2399 63),Z3644⟩,⟨Z963,(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨Z288,Z4013,Z288,Z288⟩,(R u32 Z1199 32),Z2080,Z3017⟩,⟨⟨Z585,Z4116,Z585,Z585⟩,(R (R Z1391 u75 75) u123 123),(R Z2270 u112 112),Z3489⟩,⟨(R u48 Z792 48),Z1546,(R Z2537 u97 97),Z3726⟩,⟨(R u82 Z1008 82),Z1855,(R Z2779 u56 56),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3934,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1069,(R u34 Z1916 34),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R u79 Z340 79),Z4038,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1259,(R u34 Z2125 34),Z3177⟩,⟨⟨(R u79 Z647 79),(R Z4145 u56 56),(R u79 Z647 79),(R u79 Z647 79)⟩,Z1440,(R u48 Z2330 48),Z3561⟩,⟨(R u18 Z890 18),(R u98 Z1737 98),Z2623,Z3794⟩⟩,⟨⟨⟨Z174,Z3954,Z174,Z174⟩,(R u82 Z1108 82),Z1959,Z2946⟩,⟨⟨Z406,Z4058,Z406,Z406⟩,(R u18 Z1293 18),(R Z2191 u59 59),(R Z3229 u128 128)⟩,⟨⟨Z694,Z4161,Z694,Z694⟩,Z1481,Z2374,Z3616⟩,⟨Z926,Z1779,Z2691,Z3837⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3996,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1155 u31 31) u55 55),(R u48 Z2029 48),Z2990⟩,⟨⟨(R Z509 u66 66),Z4101,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1341,(R u48 Z2236 48),Z3382⟩,⟨Z723,(R u32 Z1512 32),(R u48 Z2453 48),Z3680⟩,⟨(R u18 Z971 18),Z1824,(R u119 Z2730 119),Z3881⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4017,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1224,Z2089,Z3087⟩,⟨⟨Z607,(R Z4120 u56 56),Z607,Z607⟩,(R u32 Z1395 32),Z2281,Z3496⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z1552 u96 96),(R u34 (R u18 Z2551 18) 34),Z3741⟩,⟨(R u82 Z1012 82),Z1877,Z2788,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3938,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1075,(R u34 Z1923 34),(R u119 Z2889 119)⟩,⟨⟨(R u79 Z346 79),Z4043,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1265,(R u98 Z2145 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z652,Z4149,Z652,Z652⟩,(R Z1445 u96 96),Z2339,Z3578⟩,⟨(R u82 Z902 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u119 Z2633 119),Z3803⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3958,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1115 82),(R Z1982 u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4062,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1303 18),(R (R Z2217 u111 111) u123 123),Z3319⟩,⟨⟨Z704,Z4165,Z704,Z704⟩,(R (R Z1496 u95 95) u125 125),(R Z2378 u112 112),Z3620⟩,⟨Z938,Z1790,Z2697,Z3848⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4005,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u119 Z1168 119),Z2056,Z2995⟩,⟨⟨Z516,Z4107,Z516,Z516⟩,(R (R Z1363 u31 31) u59 59),Z2247,Z3422⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),(R u32 Z1516 32),(R (R u48 Z2460 48) u64 64),Z3697⟩,⟨(R u18 Z981 18),(R u98 Z1829 98),(R u119 Z2739 119),Z3885⟩⟩,⟨⟨⟨Z307,Z4023,Z307,Z307⟩,(R Z1232 u96 96),Z2096,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z613 u75 75),Z4125,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1404,(R Z2299 u61 61),Z3506⟩,⟨(R u79 Z808 79),(R u32 Z1623 32),(R u98 (R u82 Z2577 82) 98),Z3759⟩,⟨Z1027,Z1892,Z2799,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1043,(R Z1901 u97 97),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨(R u79 Z328 79),Z4029,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1242,(R Z2111 u97 97),Z3117⟩,⟨⟨Z628,Z4130,Z628,Z628⟩,(R u32 Z1413 32),Z2320,Z3540⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1663 1) 34),Z2597,Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3944,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1083 18),(R u98 Z1943 98),Z2920⟩,⟨⟨Z378,Z4048,Z378,Z378⟩,Z1277,(R u98 Z2157 98),Z3222⟩,⟨⟨(R u79 Z658 79),(R Z4154 u56 56),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1464,(R u48 Z2345 48),Z3594⟩,⟨(R u82 Z910 82),Z1763,Z2656,Z3813⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3983,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1129,(R u119 Z2000 119),Z2966⟩,⟨⟨(R u65 Z449 65),Z4083,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1322 82),Z2223,Z3328⟩,⟨Z715,(R u32 Z1501 32),(R u63 (R u48 Z2390 48) 63),Z3639⟩,⟨Z952,(R u34 Z1800 34),Z2719,Z3861⟩⟩,⟨⟨⟨Z275,(R Z4010 u56 56),Z275,Z275⟩,(R u32 Z1187 32),Z2074,Z3013⟩,⟨⟨(R Z533 u15 15),Z4112,(R Z533 u15 15),(R Z533 u15 15)⟩,(R (R Z1388 u75 75) u95 95),Z2259,Z3451⟩,⟨(R u32 Z789 32),Z1535,Z2512,Z3719⟩,⟨(R u82 Z999 82),(R u98 Z1841 98),Z2761,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3930,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1058,(R u34 Z1906 34),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z333,Z4033,Z333,Z333⟩,Z1251,Z2117,(R Z3121 u123 123)⟩,⟨⟨(R Z640 u15 15),Z4142,(R Z640 u15 15),(R Z640 u15 15)⟩,Z1429,(R (R Z2326 u111 111) u125 125),Z3553⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3787⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3950,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1094 18),(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z402,Z4054,Z402,Z402⟩,Z1286,Z2166,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z664,(R Z4158 u56 56),Z664,Z664⟩,(R (R Z1473 u31 31) u61 61),Z2363,Z3613⟩,⟨Z917,Z1769,Z2681,Z3830⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3993,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1151 u31 31) u55 55),(R u48 Z2016 48),Z2972⟩,⟨⟨Z486,(R Z4095 u56 56),Z486,Z486⟩,(R u82 Z1329 82),(R u48 Z2230 48),Z3339⟩,⟨Z720,Z1507,(R u48 Z2446 48),Z3654⟩,⟨Z965,(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨Z289,Z4014,Z289,Z289⟩,(R Z1205 u56 56),Z2083,Z3071⟩,⟨⟨Z588,Z4117,Z588,Z588⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),(R Z2271 u112 112),Z3491⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z1547 u96 96),(R Z2538 u97 97),Z3733⟩,⟨(R u82 Z1009 82),Z1866,Z2781,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3935,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1070,(R u34 Z1917 34),(R u119 Z2855 119)⟩,⟨⟨(R u79 Z341 79),Z4039,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1260,(R u34 Z2131 34),Z3194⟩,⟨⟨(R u79 Z648 79),(R Z4146 u56 56),(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z1441 u96 96),(R u48 Z2331 48),Z3572⟩,⟨(R u18 Z894 18),(R u98 Z1739 98),(R u119 Z2626 119),Z3799⟩⟩,⟨⟨⟨Z176,Z3955,Z176,Z176⟩,(R u82 Z1109 82),Z1962,Z2948⟩,⟨⟨(R u1 Z417 1),Z4059,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1297 18),(R Z2193 u59 59),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z695,(R Z4162 u56 56),Z695,Z695⟩,Z1490,Z2375,Z3617⟩,⟨Z934,Z1780,Z2693,Z3839⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3997,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1158,Z2041,Z2991⟩,⟨⟨(R Z510 u66 66),Z4103,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1343,(R u48 Z2240 48),Z3384⟩,⟨(R u79 Z752 79),(R u32 Z1513 32),(R (R u48 Z2456 48) u64 64),Z3684⟩,⟨(R u18 Z972 18),(R u98 Z1826 98),Z2733,Z3882⟩⟩,⟨⟨⟨Z300,Z4018,Z300,Z300⟩,Z1227,Z2091,Z3091⟩,⟨⟨Z610,Z4121,Z610,Z610⟩,(R u32 Z1399 32),Z2283,Z3498⟩,⟨(R u48 (R u32 Z797 32) 48),(R u32 Z1617 32),(R u34 (R u18 Z2557 18) 34),Z3745⟩,⟨Z1021,Z1880,Z2793,(R Z3914 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3939,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R u98 Z1936 98),(R u119 Z2892 119)⟩,⟨⟨Z349,Z4044,Z349,Z349⟩,Z1267,(R u98 Z2148 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z653,Z4150,Z653,Z653⟩,(R Z1446 u96 96),(R u48 Z2341 48),Z3579⟩,⟨(R u82 Z903 82),Z1746,(R u119 Z2639 119),Z3805⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3959,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1119 82),(R Z1983 u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4063,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1305 18),(R (R Z2218 u75 75) u111 111),Z3321⟩,⟨⟨Z707,Z4166,Z707,Z707⟩,(R (R Z1497 u95 95) u125 125),(R Z2379 u112 112),Z3632⟩,⟨Z941,Z1791,Z2699,Z3849⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4006,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u119 Z1171 119),Z2064,Z2997⟩,⟨⟨Z521,Z4108,Z521,Z521⟩,(R (R Z1364 u31 31) u59 59),Z2252,Z3432⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1525,(R (R u48 Z2461 48) u64 64),Z3703⟩,⟨(R u18 Z983 18),(R u98 Z1836 98),(R u119 Z2742 119),Z3886⟩⟩,⟨⟨⟨Z310,Z4024,Z310,Z310⟩,(R Z1233 u96 96),Z2102,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z614 u75 75),Z4126,(R Z614 u75 75),(R Z614 u75 75)⟩,(R u32 Z1406 32),(R Z2300 u61 61),Z3521⟩,⟨Z814,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3762⟩,⟨Z1032,Z1893,Z2802,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3924,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1046,(R Z1903 u97 97),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z329,(R Z4030 u56 56),Z329,Z329⟩,Z1245,(R Z2112 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z637,Z4131,Z637,Z637⟩,Z1423,(R (R Z2323 u111 111) u125 125),Z3542⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1666 1) 34),Z2598,Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3945,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1087 18),(R u98 Z1944 98),Z2922⟩,⟨⟨Z379,Z4049,Z379,Z379⟩,Z1280,(R u98 Z2160 98),Z3223⟩,⟨⟨(R u79 Z659 79),Z4155,(R u79 Z659 79),(R u79 Z659 79)⟩,(R (R Z1469 u31 31) u61 61),Z2354,Z3595⟩,⟨(R u82 Z912 82),Z1764,(R Z2670 u56 56),Z3816⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3984,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1130,(R Z2006 u111 111),Z2968⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1323 82),(R u48 Z2224 48),Z3333⟩,⟨Z716,(R u32 Z1502 32),(R u63 Z2394 63),Z3641⟩,⟨Z960,(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨Z276,Z4011,Z276,Z276⟩,(R u32 Z1190 32),Z2076,Z3015⟩,⟨⟨(R Z534 u15 15),Z4113,(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R Z1389 u95 95) u123 123),Z2265,Z3456⟩,⟨(R u48 Z790 48),Z1536,Z2513,Z3722⟩,⟨(R u82 Z1000 82),Z1852,Z2762,Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3932,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1063,(R u34 Z1910 34),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨(R u79 Z334 79),Z4034,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1254,(R u34 Z2119 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u79 Z645 79),Z4143,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1430,(R (R Z2328 u111 111) u125 125),Z3559⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨Z172,Z3951,Z172,Z172⟩,(R u82 Z1103 82),Z1955,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z403,Z4055,Z403,Z403⟩,Z1288,Z2170,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z669,Z4159,Z669,Z669⟩,Z1478,Z2364,Z3614⟩,⟨Z922,Z1770,Z2682,Z3833⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3994,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1153 u31 31) u55 55),(R u48 Z2020 48),Z2978⟩,⟨⟨Z497,Z4097,Z497,Z497⟩,(R u82 Z1331 82),Z2233,Z3341⟩,⟨Z721,Z1509,(R u48 Z2448 48),Z3661⟩,⟨Z966,(R u34 Z1813 34),(R u119 Z2727 119),Z3875⟩⟩,⟨⟨⟨Z293,Z4015,Z293,Z293⟩,Z1211,Z2086,Z3085⟩,⟨⟨Z602,Z4118,Z602,Z602⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2275 u112 112),Z3493⟩,⟨(R u32 Z794 32),(R Z1549 u96 96),(R Z2539 u97 97),Z3735⟩,⟨(R u82 Z1010 82),Z1867,Z2782,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3936 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1072,(R u34 Z1918 34),(R u119 Z2886 119)⟩,⟨⟨(R u79 Z343 79),Z4040,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1262,(R u34 Z2132 34),Z3195⟩,⟨⟨Z650,Z4147,Z650,Z650⟩,(R Z1442 u96 96),(R u48 Z2332 48),Z3574⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1740 98),Z2630,Z3800⟩⟩,⟨⟨⟨Z184,Z3956,Z184,Z184⟩,(R u82 Z1113 82),Z1971,Z2958⟩,⟨⟨(R u1 Z420 1),Z4060,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1299 18),(R Z2195 u59 59),Z3317⟩,⟨⟨Z698,(R Z4163 u56 56),Z698,Z698⟩,(R Z1494 u95 95),(R Z2376 u112 112),Z3618⟩,⟨Z935,Z1781,Z2694,Z3841⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3998,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u119 Z1159 119),Z2044,Z2992⟩,⟨⟨(R Z511 u66 66),Z4104,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1344,(R u48 Z2241 48),Z3392⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R u32 Z1514 32),(R (R u48 Z2458 48) u64 64),Z3686⟩,⟨(R u18 Z973 18),(R u98 Z1827 98),Z2736,Z3883⟩⟩,⟨⟨⟨Z303,Z4020,Z303,Z303⟩,(R Z1229 u96 96),Z2093,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z611,Z4122,Z611,Z611⟩,(R u32 Z1400 32),Z2285,Z3500⟩,⟨(R u79 Z804 79),(R u32 Z1618 32),(R u34 (R u18 Z2560 18) 34),Z3756⟩,⟨Z1023,Z1881,Z2794,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3941,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1077 18),(R u98 Z1937 98),Z2897⟩,⟨⟨Z356,Z4045,Z356,Z356⟩,Z1268,(R u98 Z2151 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z654,Z4151,Z654,Z654⟩,Z1447,(R u48 Z2342 48),Z3589⟩,⟨(R u82 Z906 82),Z1751,(R Z2644 u123 123),Z3806⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3960,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1120 82),(R Z1984 u55 55),(R Z2962 u123 123)⟩,⟨⟨(R u1 Z426 1),Z4064,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1306 18),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3324⟩,⟨⟨Z709,Z4167,Z709,Z709⟩,(R Z1498 u125 125),(R Z2381 u112 112),Z3633⟩,⟨Z948,Z1792,Z2700,Z3854⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4007,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1176 u95 95),Z2065,Z2998⟩,⟨⟨Z522,Z4109,Z522,Z522⟩,(R (R Z1366 u31 31) u59 59),Z2253,Z3441⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),Z1532,Z2488,Z3704⟩,⟨(R u18 Z985 18),(R u98 Z1837 98),Z2745,Z3895⟩⟩,⟨⟨⟨Z316,Z4026,Z316,Z316⟩,Z1235,Z2103,Z3111⟩,⟨⟨(R Z615 u75 75),Z4127,(R Z615 u75 75),(R Z615 u75 75)⟩,(R u32 Z1407 32),(R Z2302 u61 61),Z3536⟩,⟨(R (R Z829 u96 96) u112 112),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3763⟩,⟨Z1037,Z1898,Z2804,Z3920⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
