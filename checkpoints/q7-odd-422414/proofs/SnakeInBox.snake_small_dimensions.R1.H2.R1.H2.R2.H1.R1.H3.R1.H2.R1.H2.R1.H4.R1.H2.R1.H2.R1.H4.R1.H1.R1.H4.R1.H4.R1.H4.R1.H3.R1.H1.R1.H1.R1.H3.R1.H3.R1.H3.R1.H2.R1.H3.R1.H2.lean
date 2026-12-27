import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2575554 : Store4 := (node (node (node (node (node (lf 90119) (lf 101717107957911) (lf 15101305037) (lf 3440993)) (node (lf 10403094675) (lf 1581121) (lf 15906660555) (lf 13087473688)) (node (lf 2342938) (lf 6241755211) (lf 1693419988130267192) (lf 13087801408)) (node (lf 7315365933) (lf 119311441748167) (lf 3260709) (lf 7315365933))) (node (node (lf 4764917767) (lf 66524816023577) (lf 1843423) (lf 3342697)) (node (lf 5838659591) (lf 1630403) (lf 16980484301) (lf 126454307012636)) (node (lf 123158188490896) (lf 22414966854) (lf 8389566525) (lf 16241942642)) (node (lf 26941189365777) (lf 66526426882073) (lf 3522863) (lf 26941189365777))) (node (node (lf 1812045835) (lf 4094124059) (lf 13060808269526108487714) (lf 3424633)) (node (lf 48932092846089) (lf 6912925767) (lf 64329148424243) (lf 105564793733166)) (node (lf 100617059360903) (lf 123159329734856) (lf 1958111) (lf 16241279077)) (node (lf 12886352016) (lf 136904298930389) (lf 3473729) (lf 12886352016))) (node (node (lf 96216999387271) (lf 68723839311931) (lf 1071984270166999238) (lf 102264245534736)) (node (lf 12550627475) (lf 7047028745) (lf 68727597867123) (lf 12214640694)) (node (lf 32438747488267) (lf 6241853525) (lf 3211529) (lf 32438747488267)) (node (lf 1548467) (lf 14967005339) (lf 3457359) (lf 1548467)))) (node (node (node (lf 1138823) (lf 101167352135830) (lf 14832803997) (lf 3539297)) (node (lf 12013756563) (lf 175926223011888) (lf 16040878251) (lf 126454038577176)) (node (lf 12953297049) (lf 6241755149) (lf 136905574121688) (lf 126456722931776)) (node (lf 166029477404714) (lf 8191327264458147414166) (lf 3211559) (lf 166029477404714))) (node (node (lf 10134610055) (lf 12416639129) (lf 53332555800657) (lf 3375473)) (node (lf 100615582834823) (lf 696397) (lf 16040911023) (lf 11677319203)) (node (lf 811043) (lf 6510223433) (lf 68727329366109) (lf 16913031292)) (node (lf 35737416622097) (lf 53332287234073) (lf 3424567) (lf 35737416622097))) (node (node (lf 5033517067) (lf 11584825526706189451290) (lf 860261) (lf 3187075)) (node (lf 7969822186296669536392) (lf 127008023060679) (lf 63228563054643) (lf 123156980039726)) (node (lf 100067236438150) (lf 12470512450370236071954) (lf 3195139) (lf 136354877866086)) (node (lf 11289920815357025861650) (lf 123709622395033) (lf 3178821) (lf 11289920815357025861650))) (node (node (lf 1225023082331250700) (lf 68723839311901) (lf 1908841) (lf 9664503824)) (node (lf 33537051025421) (lf 13490512009) (lf 139104933028083) (lf 138550679928886)) (node (lf 12550791339) (lf 16443416787) (lf 3522833) (lf 12550791339)) (node (lf 2007225) (lf 122060556353690) (lf 3277139) (lf 2007225)))) (node (node (node (lf 1597579) (lf 35737953558569) (lf 139103322218709) (lf 3342691)) (node (lf 954848893111279762) (lf 12953559217) (lf 130857723248810) (lf 95667980976156)) (node (lf 15101075613) (lf 13758980237) (lf 1121530463204868280) (lf 14362001475)) (node (lf 97318524510351) (lf 1777753) (lf 3195179) (lf 97318524510351))) (node (node (lf 13355901063) (lf 136901614297241) (lf 193520556769360) (lf 3506545)) (node (lf 118209782145159) (lf 1745091) (lf 202317388120112) (lf 1597475)) (node (lf 30239724216359) (lf 663569) (lf 139104664527069) (lf 133055269191766)) (node (lf 4362477613) (lf 136903762043093) (lf 3211577) (lf 4362477613))) (node (node (lf 11476787339) (lf 103366643826858) (lf 57731273252903) (lf 3342715)) (node (lf 3959660571) (lf 963880284776317062) (lf 134706483585203) (lf 136351119769646)) (node (lf 3825541159) (lf 16309215443) (lf 3326211) (lf 138555109113976)) (node (lf 12550824083) (lf 9150593986187708924056) (lf 3293509) (lf 12550824083))) (node (node (lf 114910844559501) (lf 139101174472891) (lf 108807751456828358694338600) (lf 138548129792016)) (node (lf 12684861595) (lf 8560262142083443769480) (lf 16980549875) (lf 117660227125306)) (node (lf 3288703019) (lf 14832803989) (lf 3408159) (lf 3288703019)) (node (lf 1098981675520901268) (lf 1810525) (lf 3424599) (lf 1098981675520901268)))) (node (node (node (lf 1543577607) (lf 66524279136297) (lf 139103322218653) (lf 3506535)) (node (lf 47832447000599) (lf 581699) (lf 1941613) (lf 13087506460)) (node (lf 15101075601) (lf 5436432455) (lf 207816020082746) (lf 1597541)) (node (lf 1071953480082833550) (lf 53332287348809) (lf 3408175) (lf 1071953480082833550))) (node (node (lf 9740205152083657170950) (lf 136902151184537) (lf 15101305049) (lf 3309941)) (node (lf 963870386017198214) (lf 116561924391106) (lf 1990771) (lf 16643981347)) (node (lf 56628540203047) (lf 5436416017) (lf 139104597409980) (lf 133055940280416)) (node (lf 4362477585) (lf 123709622509721) (lf 3350935) (lf 4362477585))) (node (node (lf 13624500363) (lf 102816283967642) (lf 1612345298024710182) (lf 83572547584016)) (node (lf 10537361555) (lf 5436416071) (lf 134156727763122) (lf 12214362166)) (node (lf 7046897705) (lf 8929188018558074372242) (lf 3514795) (lf 7046897705)) (node (lf 133603213631667) (lf 14832787659) (lf 3244363) (lf 133603213631667))) (node (node (lf 1812127763) (lf 12953559197) (lf 16644907208) (lf 100065759117336)) (node (lf 8117414155484147122316) (lf 1679563) (lf 16980549845) (lf 133053390143546)) (node (lf 4094042157) (lf 1540279456911474710) (lf 3522847) (lf 4094042157)) (node (lf 1396146674501828646) (lf 53332555702301) (lf 3211609) (lf 1396146674501828646))))) (node (node (node (node (lf 155659) (lf 100617327796375) (lf 16980386013) (lf 3473761)) (node (lf 10403111059) (lf 35738222010417) (lf 15906660523) (lf 117657945423896)) (node (lf 2342934) (lf 7315529805) (lf 1693419988130136120) (lf 117660629778496)) (node (lf 1433647) (lf 122610110881943) (lf 3309861) (lf 1433647))) (node (node (lf 4765048839) (lf 66524279021593) (lf 15101321431) (lf 3244397)) (node (lf 5838921751) (lf 1663171) (lf 16913375436) (lf 133051376877596)) (node (lf 319523) (lf 1712209) (lf 8389501021) (lf 16643981379)) (node (lf 3288719405) (lf 66526963769429) (lf 3277107) (lf 3288719405))) (node (node (lf 2885787659) (lf 3959840811) (lf 16309346531) (lf 3449251)) (node (lf 10268893333) (lf 5839052807) (lf 7718330451) (lf 11677491246)) (node (lf 127005875364007) (lf 114912656949392) (lf 1949918) (lf 16643981413)) (node (lf 1466419) (lf 123709622493337) (lf 3506497) (lf 1466419))) (node (node (lf 79174434898054) (lf 68723570860061) (lf 1071984270166999206) (lf 105562780467216)) (node (lf 12550627467) (lf 14027399367) (lf 68727597867093) (lf 126456051843126)) (node (lf 10994466657705893576714) (lf 7852499029) (lf 3326217) (lf 10994466657705893576714)) (node (lf 1466517) (lf 14966939803) (lf 3490127) (lf 1466517)))) (node (node (node (lf 1204359) (lf 101167352037526) (lf 16980353229) (lf 3162467)) (node (lf 14161240211) (lf 175926222979120) (lf 16040681643) (lf 133051108442136)) (node (lf 15100780697) (lf 14027432139) (lf 136905574121656) (lf 133053792796736)) (node (lf 166029477404710) (lf 999917878962176150) (lf 3309863) (lf 166029477404710))) (node (node (lf 11208351879) (lf 16711622839) (lf 1585320401323098192) (lf 3441009)) (node (lf 118207768879239) (lf 11953940565911115726914) (lf 7315529777) (lf 12214255651)) (node (lf 368681) (lf 663625) (lf 68727329235005) (lf 123159664394326)) (node (lf 4362477615) (lf 66526963769369) (lf 3473719) (lf 4362477615))) (node (node (lf 11476770955) (lf 103916399648923) (lf 893029) (lf 3219847)) (node (lf 1269787) (lf 118210990497927) (lf 13651113095330339110962) (lf 11677769774)) (node (lf 126456052433063) (lf 14430150867) (lf 3227907) (lf 138553901154406)) (node (lf 12550856883) (lf 136904298930329) (lf 3195205) (lf 12550856883))) (node (node (lf 1225023082331250696) (lf 11658900734477227884572) (lf 8121032807) (lf 126453501706256)) (node (lf 51129237069837) (lf 14564335817) (lf 136905641320661) (lf 105565599039546)) (node (lf 11745452171) (lf 14832836821) (lf 3244315) (lf 11745452171)) (node (lf 1548437) (lf 122060556288154) (lf 3293523) (lf 1548437)))) (node (node (node (lf 1597587) (lf 35737953558553) (lf 123709890928797) (lf 3359079)) (node (lf 1237015) (lf 12953526449) (lf 130857723052202) (lf 100066027552796)) (node (lf 12953264273) (lf 15906513101) (lf 1024115) (lf 14362894422)) (node (lf 97318524477583) (lf 53332287348821) (lf 3244331) (lf 97318524477583))) (node (node (lf 13356032135) (lf 12953526425) (lf 1585320401323098192) (lf 3539313)) (node (lf 819738705199775878) (lf 1679561) (lf 1657384043480219696) (lf 14362001443)) (node (lf 56628003282983) (lf 6510223437) (lf 139104664527037) (lf 136353804124246)) (node (lf 35737416572945) (lf 119311441764505) (lf 3359035) (lf 35737416572945))) (node (node (lf 13624270987) (lf 103366643826842) (lf 1612345848116297798) (lf 3391869)) (node (lf 3959644179) (lf 1035937878814244998) (lf 133605898215603) (lf 138550143057966)) (node (lf 2751782921) (lf 14430134419) (lf 3350935) (lf 2751782921)) (node (lf 16308986035) (lf 14967087315) (lf 3342661) (lf 16308986035))) (node (node (lf 11879456905) (lf 12685107357) (lf 136904835915977) (lf 85772107743256)) (node (lf 14832345243) (lf 1663051) (lf 16443662549) (lf 123157785346106)) (node (lf 4094009387) (lf 1761367) (lf 3440927) (lf 4094009387)) (node (lf 1499191) (lf 68725987057749) (lf 3473751) (lf 1499191)))) (node (node (node (lf 2617319431) (lf 66524279136281) (lf 139103053717661) (lf 3539303)) (node (lf 3691175955) (lf 614467) (lf 8389501005) (lf 117658213859356)) (node (lf 105563586494608) (lf 183623811153990) (lf 2072701) (lf 15435874371)) (node (lf 1071952929991475342) (lf 66526963769431) (lf 3440943) (lf 1071952929991475342))) (node (node (lf 110510650499207) (lf 1531963) (lf 15101305041) (lf 3342709)) (node (lf 1253401) (lf 1630279) (lf 7852679267) (lf 16912449571)) (node (lf 56628540137479) (lf 6510223377) (lf 139104597278908) (lf 136354475212896)) (node (lf 106114751783057) (lf 136903762043081) (lf 3375425) (lf 106114751783057))) (node (node (lf 7453250302387237781643) (lf 1548349) (lf 131407277777123) (lf 85771570872336)) (node (lf 102814874558603) (lf 5973286983) (lf 1099011914909499570) (lf 13087719478)) (node (lf 7046766601) (lf 1744981) (lf 3547567) (lf 7046766601)) (node (lf 133602945163411) (lf 14832787611) (lf 3342667) (lf 133602945163411))) (node (node (lf 5570224147) (lf 16980123837) (lf 16040960227) (lf 102264782405656)) (node (lf 19193348118) (lf 1663115) (lf 2039929) (lf 136351925076026)) (node (lf 3288702989) (lf 1540279456911376406) (lf 3178789) (lf 3288702989)) (node (lf 1396146674501828630) (lf 68725987057693) (lf 3244381) (lf 1396146674501828630))))) (node (node (node (node (lf 286739) (lf 828762948696850582) (lf 15101304989) (lf 3490145)) (node (lf 12013723795) (lf 1441187618913452080) (lf 15906463915) (lf 123155503644696)) (node (lf 19193348118) (lf 5436448781) (lf 1693419987324829752) (lf 123158187999296)) (node (lf 1360113478899417126) (lf 122609976533143) (lf 3326245) (lf 1360113478899417126))) (node (node (lf 9597689991) (lf 11511308765289750265880) (lf 1827031) (lf 3342701)) (node (lf 100615582834835) (lf 1728707) (lf 1958119) (lf 136349911810076)) (node (lf 352291) (lf 6510223437) (lf 8389500989) (lf 16644595832)) (node (lf 35737416622121) (lf 53332287332377) (lf 3309875) (lf 35737416622121))) (node (node (lf 2885902347) (lf 3959840795) (lf 133056343859394) (lf 3506553)) (node (lf 14563877015) (lf 6912794631) (lf 7718330419) (lf 13087653934)) (node (lf 127005338427527) (lf 1728595) (lf 3162371) (lf 16912449637)) (node (lf 32439284424723) (lf 136903762026649) (lf 3522881) (lf 32439284424723))) (node (node (lf 1187857) (lf 35738221912093) (lf 1071984270166769830) (lf 117657408552976)) (node (lf 837755303000948874) (lf 14564270279) (lf 13724918087124272316500) (lf 133053121708086)) (node (lf 10994520700901422022666) (lf 14564368595) (lf 3457297) (lf 10994520700901422022666)) (node (lf 2007219) (lf 14161633435) (lf 3539279) (lf 2007219)))) (node (node (node (lf 1597575) (lf 100617260679318) (lf 14832738461) (lf 3260771)) (node (lf 14161436819) (lf 106115557171377) (lf 15235375275) (lf 136349643374616)) (node (lf 12953297041) (lf 14832738507) (lf 136905573990584) (lf 136352327729216)) (node (lf 166029410254886) (lf 999917878962077846) (lf 3326247) (lf 166029410254886))) (node (node (lf 13355835527) (lf 106115288719513) (lf 193520556802136) (lf 3457393)) (node (lf 118209782161559) (lf 1646787) (lf 7047094321) (lf 12482723875)) (node (lf 1315106069726691362) (lf 794705) (lf 68726792364093) (lf 14362124374)) (node (lf 3288719377) (lf 103972048106303450790821912) (lf 3506487) (lf 3288719377))) (node (node (lf 13624254603) (lf 103916399583387) (lf 958565) (lf 3277179)) (node (lf 1946378259) (lf 127007083520135) (lf 134706483716307) (lf 126455514972206)) (node (lf 126455515504774) (lf 133605092925651) (lf 3285391) (lf 136355683172466)) (node (lf 12282388627) (lf 136903761928345) (lf 3227973) (lf 12282388627))) (node (node (lf 11879456911) (lf 12953559227) (lf 7047274537) (lf 133050571571216)) (node (lf 51131384569883) (lf 15638077641) (lf 16712114419) (lf 12482797626)) (node (lf 12550758539) (lf 16443449557) (lf 3391773) (lf 12550758539)) (node (lf 2007229) (lf 120960373571738) (lf 3342675) (lf 2007229)))) (node (node (node (lf 106662426919046) (lf 66524816023607) (lf 139103322218701) (lf 3424615)) (node (lf 3691192343) (lf 106115490054320) (lf 129757540335786) (lf 102265050841116)) (node (lf 15100747921) (lf 15906611405) (lf 1024059) (lf 15033172035)) (node (lf 1071953480082866342) (lf 66526426882133) (lf 3309867) (lf 1071953480082866342))) (node (node (lf 7305658333200028598407) (lf 16711688377) (lf 15101321437) (lf 3359091)) (node (lf 963853893275631750) (lf 1745097) (lf 202317387923504) (lf 15435874339)) (node (lf 56628540153895) (lf 53331750395921) (lf 139104127525053) (lf 138552827412566)) (node (lf 4362477609) (lf 123709622509769) (lf 3391803) (lf 4362477609))) (node (node (lf 11476885643) (lf 103366643761306) (lf 1612345848116297766) (lf 3416479)) (node (lf 3959644171) (lf 1035945575395639430) (lf 134156727894226) (lf 102266795671606)) (node (lf 3825606697) (lf 133605092909203) (lf 3449251) (lf 3825606697)) (node (lf 16308920467) (lf 14967087307) (lf 3162439) (lf 16308920467))) (node (node (lf 7674638247921714299016) (lf 16980091067) (lf 16644907238) (lf 10200834072)) (node (lf 14832345237) (lf 5167996939) (lf 139104933028053) (lf 12483076154)) (node (lf 3020251149) (lf 48934106488855) (lf 3473695) (lf 3020251149)) (node (lf 31339772796951) (lf 53332555767837) (lf 3490135) (lf 31339772796951)))) (node (node (node (lf 4764803079) (lf 35737953443865) (lf 139103053652125) (lf 3211625)) (node (lf 5838659603) (lf 680003) (lf 8389500973) (lf 123155772080156)) (node (lf 123155772539024) (lf 22415016010) (lf 8389566573) (lf 15436636262)) (node (lf 1450033) (lf 53332287348761) (lf 3457327) (lf 1450033))) (node (node (lf 110511187370119) (lf 4094124083) (lf 1013431976714764496) (lf 3252619)) (node (lf 31337759301641) (lf 5839069255) (lf 7852679251) (lf 100067235512366)) (node (lf 88858040197222780681601030) (lf 123709085556881) (lf 139104060407996) (lf 138553498501216)) (node (lf 105564995960976) (lf 119311441666201) (lf 3408193) (lf 105564995960976))) (node (node (lf 112159850864778) (lf 35738222026797) (lf 128108608643239) (lf 95667175669776)) (node (lf 10537361547) (lf 7047159881) (lf 133605831098546) (lf 117659958689846)) (node (lf 1400875) (lf 5973385299) (lf 3383707) (lf 1400875)) (node (lf 133603213598867) (lf 14832722075) (lf 3359055) (lf 133603213598867))) (node (node (lf 5570453523) (lf 139101174472861) (lf 16040960203) (lf 105563317338136)) (node (lf 19193348118) (lf 1679437) (lf 66527500640313) (lf 138550948364346)) (node (lf 7315267629) (lf 1540278906820018198) (lf 3195173) (lf 7315267629)) (node (lf 1396146674501730326) (lf 12839492372788570325020) (lf 3318163) (lf 1396146674501730326))))) (node (node (node (node (lf 9518817198302440800262) (lf 101167352135846) (lf 16980353237) (lf 3514795)) (node (lf 14161207443) (lf 175926223011896) (lf 16040878283) (lf 10201374744)) (node (lf 10537345169) (lf 7315628109) (lf 136905641238713) (lf 12885729344)) (node (lf 1360113478899417126) (lf 999917878962176198) (lf 3162407) (lf 1360113478899417126))) (node (node (lf 13355786375) (lf 12953526455) (lf 1843297) (lf 3285391)) (node (lf 118207768879251) (lf 1859779) (lf 1958063) (lf 138548935098396)) (node (lf 417827) (lf 663629) (lf 8389369917) (lf 16912449603)) (node (lf 3288719401) (lf 66526963769417) (lf 3359031) (lf 3288719401))) (node (node (lf 5033385995) (lf 3959775259) (lf 827491) (lf 3539321)) (node (lf 14564139161) (lf 98531217821732469624815622) (lf 7718199347) (lf 117659421818926)) (node (lf 127005875298439) (lf 63227757748243) (lf 3187075) (lf 133056342933606)) (node (lf 63225878470707) (lf 136904298930377) (lf 3547567) (lf 63225878470707))) (node (node (lf 1225005488064790536) (lf 68723839311917) (lf 1071983720075411622) (lf 123154966773776)) (node (lf 1286173) (lf 15638012103) (lf 13724936101522781798484) (lf 136351656640566)) (node (lf 102816082649227) (lf 14832804051) (lf 3490065) (lf 102816082649227)) (node (lf 1548473) (lf 122060556353738) (lf 3162451) (lf 1548473)))) (node (node (node (lf 1204363) (lf 1515577) (lf 16980353181) (lf 3309923)) (node (lf 10537345173) (lf 12953559225) (lf 130857723248842) (lf 138548666662936)) (node (lf 15100780689) (lf 15906480331) (lf 136904768684216) (lf 138551351017536)) (node (lf 97318524510375) (lf 999917328870719638) (lf 3162411) (lf 97318524510375))) (node (node (lf 11208417415) (lf 136902151184567) (lf 193520556802128) (lf 3482023)) (node (lf 118209782145171) (lf 1679555) (lf 202317388120144) (lf 12885426211)) (node (lf 1368103) (lf 6510223377) (lf 14020088509751603462204) (lf 126458199326806)) (node (lf 35737416605713) (lf 123709622509781) (lf 3522871) (lf 35737416605713))) (node (node (lf 10403045515) (lf 102816351084699) (lf 1892455) (lf 3309947)) (node (lf 1946378251) (lf 127008023044231) (lf 134706483716275) (lf 133052584837166)) (node (lf 126456052375686) (lf 16309199059) (lf 3293443) (lf 138554706460786)) (node (lf 16308953267) (lf 8265118743802991411352) (lf 3260741) (lf 16308953267))) (node (node (lf 97316510998665) (lf 106115557187741) (lf 8121032777) (lf 136349106503696)) (node (lf 10478164998020038606860) (lf 15638143177) (lf 139104664576213) (lf 13087752250)) (node (lf 102266259726474) (lf 16443482325) (lf 3359007) (lf 102266259726474)) (node (lf 2007189) (lf 122059885199514) (lf 3359063) (lf 2007189)))) (node (node (node (lf 1105927) (lf 31339772715033) (lf 123709890863261) (lf 3457383)) (node (lf 5838675991) (lf 1597507) (lf 130857051963562) (lf 105563585773596)) (node (lf 15101075609) (lf 15906480269) (lf 942139) (lf 15033983072)) (node (lf 1071953480082866318) (lf 48934106603545) (lf 3359023) (lf 1071953480082866318))) (node (node (lf 1122313) (lf 16711622809) (lf 15101321433) (lf 3277173)) (node (lf 963870386017198226) (lf 1745101) (lf 202317119488048) (lf 16241279011)) (node (lf 30239724199943) (lf 6510223433) (lf 139104597410012) (lf 126458870415456)) (node (lf 3288670225) (lf 136904298930391) (lf 3277117) (lf 3288670225))) (node (node (lf 13624369291) (lf 846779546229620890) (lf 1612345848116068390) (lf 3383707)) (node (lf 10404224881745549475850) (lf 1646665) (lf 134156727894194) (lf 105565330604086)) (node (lf 3825541129) (lf 16309182611) (lf 3482023) (lf 3825541129)) (node (lf 102816619585683) (lf 14967087259) (lf 3162443) (lf 102816619585683))) (node (node (lf 1204243) (lf 139100906021021) (lf 15638249672) (lf 95667712540696)) (node (lf 14832607389) (lf 1486229663507824650) (lf 16980582645) (lf 126456320278586)) (node (lf 7315234859) (lf 1540279456911474758) (lf 3490079) (lf 7315234859)) (node (lf 31339772698647) (lf 68725987057741) (lf 3539287) (lf 31339772698647)))) (node (node (node (lf 2617434119) (lf 66524816023593) (lf 9298167940976408625308) (lf 3309929)) (node (lf 3691175943) (lf 811075) (lf 13429788191944442740780) (lf 10469810204)) (node (lf 123158188490904) (lf 22415016006) (lf 8389566557) (lf 16241279043)) (node (lf 35737416622125) (lf 66526426882121) (lf 3506479) (lf 35737416622125))) (node (node (lf 1138699) (lf 4094124075) (lf 1859683) (lf 3375481)) (node (lf 48929945346057) (lf 6912811079) (lf 7852679219) (lf 102266258800686)) (node (lf 88859811084653856798556166) (lf 123709085524113) (lf 1139544861982818492) (lf 15435874405)) (node (lf 11879694480) (lf 136903762043033) (lf 3440961) (lf 11879694480))) (node (node (lf 96216999387275) (lf 35738222026781) (lf 131407143526567) (lf 100065222246416)) (node (lf 12550643867) (lf 5973286921) (lf 2007157) (lf 123157516910646)) (node (lf 32438747504683) (lf 7852433491) (lf 3178761) (lf 32438747504683)) (node (lf 1515699) (lf 14967005387) (lf 3440975) (lf 1515699))) (node (node (lf 10134659219) (lf 16980091037) (lf 16040960171) (lf 10201096216)) (node (lf 19193348118) (lf 5436448843) (lf 1693419988130267224) (lf 12885450816)) (node (lf 4094009357) (lf 122610110882003) (lf 3227941) (lf 4094009357)) (node (lf 1396146124410372118) (lf 15101305045) (lf 3375457) (lf 1396146124410372118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b223a9c351070d 0x127a3aac667035a 0x6e436047578896 0x6ac3314759835a) (w 0xc6a3acc7590cba 0x1d6425b475b865a 0x1d7e32b86128ebb 0x16ec3b0c6570add)) (q (w 0x166a3b2c0ff0ec7 0x11ac39d47678c86 0xeac34447698e6e 0x1db632b85ba8ed7) (w 0x17123b7c08304a5 0x1dac39b45c58ab6 0x15642e1476b8e92 0x94a3b8c5770516))) (q (q (w 0x190c32047738196 0x14043bbc5bf0eeb 0x1904321862a8ef3 0x1df622184608ef7) (w 0x165a3bfc3bd0571 0x190c30047818cae 0x10c43c2c6410f07 0x13fa3c4c5030f0f)) (q (w 0x1d842ff478b88d6 0x10c43c7c1030f1b 0x1e4e32b863e8f23 0x19062aa86410a05) (w 0x10c23cac6570bfd 0x1d7c31f47978f1a 0x1e66235878b08a6 0x160a2d9c6570b65)))) (q (q (q (w 0xaac09685d10bfa 0x1e762ab86168f37 0x165a3cfc79701fd 0x1e4c2d3476d8eda) (w 0xa8c153848e8f43 0x1e961a883e68f47 0x140a3d3c6570c51 0x17fc21847a98f0a)) (q (w 0x15e23d6c55d0f57 0x1ec608087af8ab6 0x15fc311c63d0c45 0x17323d9c12d093e) (w 0x127e155849f0c46 0x18c42b3c6070acd 0x1ed60b4819a8c47 0x32c3dbc15d04a9))) (q (q (w 0x15bc2cb81010312 0x76410445978aba 0x2a40a0820a8f73 0x1ef60ec82508f77) (w 0x15d23dfc1ab0515 0x10c23e0c59d0c5e 0x2ac1c647c38676 0x1d76235875c8f8b)) (q (w 0xa2c21884fd096d 0x1f1e2dd85ff0c52 0x7e23e4c1dd0029 0xbac1c647cb842a) (w 0x1e9c30947cd85c6 0x1dec25847cf895e 0x1f0408047d18a0a 0x9043eac18d0fa7))))) (q (q (q (q (w 0x96c3b947d7847e 0x1f6604a81028ee7 0x1f6e084810b0e09 0x1f7638284030e1d) (w 0x1f7e2ab859d0315 0x1f8e08187e18aea 0x40a3f2c4e909b1 0x1fa614487e78ec6)) (q (w 0x18123f5c7130029 0x1fbe2e187ed8c0e 0x1fce14487f1885e 0x178a3fac62f0bc1) (w 0x1fde2cf85e38c0e 0x10ba2aac5550b51 0x37400a47f98f1a 0x19542da47fb81b2))) (q (q (w 0x37c37787fa8b6b 0x1ff639480148ff7 0x523ffc7010029 0x1bbc00a48018e2e) (w 0x105420882b89007 0xece1d9877e8823 0xa2220ac1430329 0x155c2ce477f8fde)) (q (w 0x1f7e3ef85c0900b 0x392403c20f03f9 0xf9a404c0110026 0x169a405c2a3054a) (w 0x1ddc281480d8cae 0x20462e28288901f 0x7f4409c80d0b75 0x205e2ac85ac902b)))) (q (q (q (w 0x17c240cc57703fa 0x20762b9881b8c86 0x195c2f7481f86f6 0xdec411c63f1043) (w 0x12dc3d3856e904b 0x209e2aa85728adf 0x20a625b855b0c65 0x205e2bb881703fd)) (q (w 0x1682415c6db0029 0x206c2ef455b8ab6 0x1b7410a8732905b 0x50c106482f8e06) (w 0x20ce20582b89063 0x1b7c36e839b0dcd 0x20de41085fe906b 0x20ee217883986f6))) (q (q (w 0x15da329c6550ca5 0x85439d45598ab2 0x15f22bbc6df0e0a 0x16c609685b10c96) (w 0x168a41ec26d0de1 0x15362c081c90a9a 0x16122d1c5c90555 0x66a2a9c12d0aa6)) (q (w 0x177418f4585809e 0x2106274850c907f 0x1432421c0e304a9 0x9c4129484589da) (w 0x94c02a8250908f 0x212e1a9838a9093 0x213615082a5071d 0x124a2aec55d107d)))))) (q (q (q (q (q (w 0x15742ff483f82d2 0x214627484d6909f 0xa22429c1c304a5 0x195c2ee48558fbe) (w 0x3ea42cc5ff10af 0x12a42a1485b904e 0x217e274850890bb 0xc7c430c7f50ae9)) (q (w 0x21963ce85f290c7 0x16a207dc7e101f5 0x218c08145a98ece 0x155c2ba81028ecf) (w 0x784103459d8b3a 0x218e40f81028fc3 0x190c2ef48678d8e 0x1f860a187e090d3))) (q (q (w 0x21ae0a184a908c9 0x1a9a436c1430335 0x1a82437c26104be 0x1be2438c6f704be) (w 0x1b4a439c6a304be 0x119a43ac69104d2 0x115a43bc2a1054e 0x1dc4081487988d6)) (q (w 0x8962d8822490f7 0x15040b3858504a9 0x16c636280148b0b 0x65a43ec84d0029) (w 0x344350487f82ce 0x75c10448818dee 0x155c3164883814a 0x1b1c1cd86d0910b)))) (q (q (q (w 0x22260d4828a910f 0x18d2445c34507dd 0xd2c15c46358cae 0x223e0e18250911b) (w 0x1e14219489182ba 0x77c0f382528867 0x22562dd82869127 0x151244bc5a90319)) (q (w 0x1c2bd88998c92 0x11a4280489b825a 0x227e1d58502913b 0x22860c4876d0511) (w 0x15162a38545000d 0x151e0fe87a10a09 0x1e8610982150d19 0x1af4451c2150d81))) (q (q (w 0x1ede12d87b6914b 0x227a453c21b0a05 0xeac219889f8436 0x22a609c84588867) (w 0x125a2abc5570b55 0x12da455c05500ae 0x1412456c33b035a 0x1e9c2ee48af88d6)) (q (w 0x22c626f85368f4f 0x22ce26f825b0a75 0xf9c419c4071065 0x3841a983ee916b) (w 0xa1c40981fa916f 0x216e42d81fa9027 0xe2245cc21b012a 0x22ee00983b3014e))))) (q (q (q (q (w 0x22c245ec1e50a75 0x137c29d48b18932 0x230607083e8917f 0x230e29e81ed0a6d) (w 0xd622abc5570c2d 0x126429e48c586d2 0xfba464c25b118f 0x179a465c2a3054a)) (q (w 0x19242eb45e78c92 0x2336138853a8baf 0x1c32467c19d0969 0xd441f748d18436) (w 0x2356321861491a7 0xae246bc40107d5 0x10041f348d98802 0x98e131869691b7))) (q (q (w 0x23760178033071d 0x177246fc36b0571 0xc341f445dd8f26 0xebc1da82b88f27) (w 0x86c10586d691c3 0xdac1f448e3841e 0x16a40c348e58572 0x239e1e382b88b53)) (q (w 0x23a628481e90a1d 0x140a475c3ff11b1 0x203431448ed8742 0x115c2ab81fc91df) (w 0x83c234850e8aaf 0x23ce23b850891e3 0xfba47ac16b0335 0x20140c448f785f6)))) (q (q (q (w 0x168641485a091f3 0x52414c14d0419 0x15540fd48fb8d02 0x1c44c85c891fb) (w 0x71444d48998556 0x24060ec820c91ff 0x962481c4690a15 0x96c29e490583b2)) (q (w 0x24261b283e6920f 0x10b2485c2e505a1 0x181c318477f8efe 0x243e48086bc921b) (w 0xfaa488c3510715 0x1f12489c40b05f2 0xe7421647c58766 0x245e201853a922b))) (q (q (w 0x24661c782e50715 0x12fc2a6c54d0259 0x3fc40e83789237 0x247e3c6842c923b) (w 0xf9c06583f101fe 0x24861a8842511a6 0x3fa3c9c79307dd 0x76426e4923812e)) (q (w 0x249e0e68208924b 0x40a494c44309a9 0x1432495c1fb104e 0x9a4143492d83ce) (w 0x203e4078286925f 0xad421e810f0685 0x20dc2184931856e 0x4f2499c37b106f))))))) (q (q (q (q (q (q (w 0x24d622c845308da 0x24de1e483c30571 0x942473c3c111cd 0x40249cc1e503da) (w 0x24ee19787978f2e 0x141249ec0d101fd 0x1e1e23583ab0f0e 0x248c04b839d103d)) (q (w 0x2236151888c927f 0x123a4a0c7590515 0x243430249438942 0x25160ec84d6921b) (w 0x251e28983510d9d 0x13524a4c2fb092d 0x2536221894b89e6 0x253e21888590635))) (q (q (w 0x184a4a8c82703f5 0x14323d6c4530f5a 0x83c0fd495383be 0x186422984690a16) (w 0xdec2fa86070b5a 0x255e0e186bd12ab 0x255c1e280990ced 0xe441d886c70582)) (q (w 0x135426c843f12a6 0x255e36686bd09d6 0xdec2f887830859 0xfc416088870146) (w 0x10841f686c70d92 0x25343668957084a 0x207408147838d7a 0x13624acc37912af)))) (q (q (q (w 0x13ac1d8895b92a6 0x257e19684ae92bb 0xf1433b809912a9 0x13640e189530722) (w 0x255635e86cd09d6 0x28c4b0c81f01fd 0x258e36388870196 0x258c4b2c4210d91)) (q (w 0x109436382c112aa 0x15424b843f0d7a 0x253436685410f06 0x25560b689048f07) (w 0x1b4a4b1c3290861 0xfb420389678a2a 0x25544b5c6bf12d3 0x24fc33b496d8f06))) (q (q (w 0x254c47383c50d92 0xadc36284eb09b2 0x253436682c10196 0x181c30c893492df) (w 0x17b41a483770bea 0x15442fe85b90b16 0x28404e80070a9e 0xfc4b086a90d86)) (q (w 0x221c36382c10196 0x7cc1ad84b912ca 0x150402a8497087e 0x25b44b7894d0d9a) (w 0xfe3c184250d8e 0xfa1adc0f90d21 0x120c12c403f85f6 0x1b144b587c909ba))))) (q (q (q (q (w 0x25ae28a86be8f07 0x136427786d301c2 0xfc00a87830112 0x1f244b547838d8a) (w 0x135427786d309ba 0xfc3c186c50902 0xfb4065893e807f 0x19dc36382c10d92)) (q (w 0x254c47383c506d6 0x1b14275895d09b2 0x12ba3c1c6cd056e 0x13624aec42d121a) (w 0xaaa4b6c1d909e6 0x25be19285d38ba6 0x24ec33b81070cb9 0x25a406580e5127e))) (q (q (w 0x25b435f800b0012 0x25a636382c10d7a 0x10b24b6c0cb01fd 0x25b41f6497187e2) (w 0x190c2ff857312e2 0xdec2f785f10cae 0xb0444389690146 0x1e0c21289650d8e)) (q (w 0x252a01fc6cd007e 0x118a01fc03f0902 0x253401f47838066 0x252e21f8496807f) (w 0x7ec21687950b4d 0x1e563e784528b4f 0x24ca3e7c0a30205 0xcb43ca494d8132)))) (q (q (q (w 0x181c2fa496988d6 0x25ce08a834292e3 0x17144974975887a 0x171c2d749778c12) (w 0xe1c018838a8b5f 0x25de4bb842c92f3 0xdbc26a847b0a85 0x25aa4bdc03f07ce)) (q (w 0x11f42a1497d83b2 0x17ca01fc03f12f6 0x5ba4bdc37b0c5e 0x28c3cf497f849e) (w 0x25e416983869303 0x2616196842e9307 0x12d23c6c78d0201 0xedc4794987865a))) (q (q (w 0x262e1db843c9313 0x81c104802f0299 0x25ee4bd8616931b 0x125c4bfc05512fd) (w 0x37c348498f89ba 0x260606589809323 0xe444c0897d0d79 0x1b1c36484cf11e6)) (q (w 0x25f627684d8899f 0x10fc4b486d1099e 0x1b24160832d131e 0x150421284210d8e) (w 0xc3c24c83e707da 0x1b3425086d3062a 0xfe362803f0572 0x133e26a81e509b9)))))) (q (q (q (q (q (w 0xfe01f89818886 0x10ba4c7c33b085d 0x12bc316862f0c06 0x18bc30184309327) (w 0x2656257862d8c5a 0x20de196883706ed 0x3fa4cbc4ed11e5 0x15e449a89998146)) (q (w 0x182430385c70c32 0x5c1fd842f0c0a 0x38c06f80150d22 0x162c22085150d7e) (w 0xaac2e885fd0c1e 0xb0441b83990726 0x1b2c35486c3065a 0x1b341ab83450972))) (q (q (w 0x32c17e83510d8e 0x1b4c18a830f07d6 0xfc1a782b90942 0x10f22bcc6c90d8a) (w 0xedc15c83150626 0x32c4914935869a 0x190c2b9899b87d6 0xda4479499d8be2)) (q (w 0xdda4cfc2b911ce 0xf2c33b82c1133a 0xc54189843d0722 0x1b1c1a2899f061e) (w 0x1b1401f8579126a 0x251c36949358d9a 0x268608a8676933b 0xaac30586490b91)))) (q (q (q (w 0xcac27184410b93 0x1864257878b08a6 0x195c30386290c7e 0x11ac1bb85ef0bea) (w 0x11043ca432b8582 0x19742fe83310c1e 0xaac33b81150ba2 0xcac1cf83950742)) (q (w 0x1b4c4a386c70582 0x1aa436182fd0942 0xd1424c84b90d96 0x1b442358579007e) (w 0xae2195c6cd126a 0x1b141958579869e 0x12844ce432b807e 0xfc362834d0572))) (q (q (w 0xe444cb88868beb 0xfc1a282c1106e 0x17d62fa86c70d9a 0x25923cac46b08a5) (w 0xde2195c32b0bea 0x8322fac6011036 0x135a49ac4670062 0x14ea4a3c4ed039e)) (q (w 0xd941b38965925a 0x267625084e90572 0xc5424b897f07d5 0x110c1a782b9061e) (w 0x110c27684d7094a 0x25fe362803f0656 0x10b22e6c5cd0555 0x7841ad49a38bfe))))) (q (q (q (q (w 0x13b41fd84d703c6 0xaec230846912ba 0x110c1a28499106e 0x2674369832b094a) (w 0xd6e19686c5007e 0xe7442282370ced 0x1b2418b835b0722 0xf4c21086c70572)) (q (w 0x25fc1f08351069e 0xb421adc03f0d8a 0xb4623084630066 0x20da4bfc47908c1) (w 0xd141a886c7110e 0xd6c4bf82bb007e 0x26761958443094a 0x15400a84790f05))) (q (q (w 0xc3c18a849707d6 0xd3c1ab84210572 0xd6c4bf899d0d92 0x1294221803f0d8a) (w 0x21d4143403f8656 0xd6e27485368657 0xb4c1c780931241 0x1e0e36289830722)) (q (w 0x243a4cec92f0d81 0x1afc4908093012a 0xe443c1851511ba 0xefc33b86c51306) (w 0x20cc36986c51306 0x1b1415c82f907ce 0x1b241db89828f07 0x1e0e21286c50f06)))) (q (q (q (w 0xcb405187f912d9 0x1e4c17c83e707e2 0x1af436386c50572 0x236e17c88da91bb) (w 0xae446e890f8d92 0xd6a46ec7830d8a 0x269636989219066 0x19dc11880a90411)) (q (w 0x3840ec8015127e 0x1b1c28a86bf01c6 0x1b1415c87930196 0x1b343c186c70582) (w 0x73c26c48dd91ba 0x237448749a789da 0x1b144d286c50572 0xe444cb48dd807e))) (q (q (w 0x26441f6490f9076 0x1afc48783f107f6 0xb0419680a30a2a 0x7644be490f8d9a) (w 0x1b2448786bd12d6 0x1b1415c842105f2 0x269446e87830d8e 0xf423c1c6c5007e)) (q (w 0x23761c3838f015a 0xafc2e8c5d10555 0x10fc2c184530bfa 0x138c0aa84d5025a) (w 0x1e2c28284b709be 0x181c32286190c62 0x2574215849d0c0a 0xf9a302c32d08d6)))))))) (q (q (q (q (q (q (q (w 0x18141f8860785f2 0x1b0c36489830722 0xbf436686cb0d52 0x1e0c36886c50572) (w 0x191636282b911b6 0x100436488870c09 0x191417c83e707e2 0x1b3436586a90d86)) (q (w 0x1b4436282b905fa 0x11ac3d646058f06 0xa1a322c32d0d9a 0xbe445a47ad8442) (w 0x1b1415c86050da6 0x243e0be849e8c0b 0x12bc25b83a70746 0x1b2c36186290f56))) (q (q (w 0x1e1427f496b88d6 0xfc426f842b12fb 0x10aa4c8c53d0a72 0x195c2ff896b0a52) (w 0x114c4b487990c26 0x221c21f82c1065a 0x108417c86c9091e 0x18142a084250d8e)) (q (w 0xfc3c186d108d6 0x1b1415c82fd0d9a 0xe2c05386768a53 0x14e2302c3910756) (w 0x2164217478383c2 0x14324b4c31d0f33 0x15d4080496b886e 0xc7c2f0c5e10c5e)))) (q (q (q (w 0x26964278430932f 0x26ae1cd89a98582 0x23cc4d6c36b07cd 0x38c1f749af890e) (w 0x26ce1f8842e9363 0x13ac26a89af0a85 0x25c49949af8a52 0xf144dbc677136b)) (q (w 0xb04479832d0722 0x28c0fd49b98d9a 0x1b1c4dc86c89377 0x13ac4d784250842) (w 0x17743c549af8a52 0x1b1c44382c10eb6 0x1b141f382f31306 0x137c36689af0da2))) (q (q (w 0x1776294836f06da 0x13fa4dcc6c51305 0x11ac1d08097104a 0x1b1c4ba86770582) (w 0xadc2ee86c91372 0x137c36689af0da2 0xdbe294836f06da 0x13542eec48707cd)) (q (w 0xdbc294854306d6 0x221c196842a904b 0xf9c1f883ff0d92 0x114c30986570bfe) (w 0x260c363846b0582 0x14a436686c5090e 0x135421f89af0da2 0xdbe2a1882506de))))) (q (q (q (q (w 0x1b32412c2210f0d 0x21a430a49758f2a 0x21a64ba875b0c2b 0xb0426a843f0c89) (w 0x108436488870d9a 0x26bc1b786c70da2 0xdbc212852909e6 0x9be137825286df)) (q (w 0x1d6a279c4110a6d 0xbe415c45298582 0x26be04280148c8b 0xd3c1b7c98106dd) (w 0x26f636288d91373 0xcf44dfc1170eb9 0xe8421e86770646 0x18a42f983770722))) (q (q (w 0x184c30b86570c5e 0xd4436382c112ea 0xd144dc82b9137a 0xdbc21f85410d9a) (w 0x10044cd46138d8a 0xddc2f886430ae6 0xf2c36386770582 0x23cc4c4899f0722)) (q (w 0x133424386130da2 0x1b341b783450d8a 0x208c1bb44cd8a82 0x185e109828a8c27) (w 0x93c27989670d7d 0x81a479c6c509a2 0x265a4b3c209005e 0x1b34160843d0646)))) (q (q (q (w 0x19da4c4c0cb0802 0x1e2c36883cb1246 0x195c321863f0ae6 0xe441bb85ef0be2) (w 0x23cc26b84df1312 0x100424a83eb0196 0x1b1c15c82c105f2 0xfc3628351069e)) (q (w 0x1504366836f068a 0x8bc28643cb899a 0x11161538444899b 0xd6216ac2a105a9) (w 0xa841694359854a 0x17be21288d285a7 0x23122f8c2810eb1 0xa844854643854a))) (q (q (w 0x2316211898a8caf 0x139a0b1c12502c5 0xa6416344e7889a 0xbde14d82f6858f) (w 0x11c20b2c12502c9 0x113427244718892 0x72609381c889cb 0xd2209ec1230279)) (q (w 0x48c09f4349853a 0x11060948440827f 0x238a146c28d0fc1 0x104c49847e18442) (w 0x238e226891a91a7 0x1a2a7c54f000d 0x152400345518aa2 0x1e2a580068a93)))))) (q (q (q (q (q (w 0x4b22a5c57b0259 0x15fc096457b8afa 0x15fe2c0812c8afb 0xaaa096c5830259) (w 0x173c15545818b96 0x160e32685188557 0x14622e5c64f0a31 0x19542b645198ca2)) (q (w 0x159631785648adb 0x182a2b4c5c70ad1 0x19242ea45c78c92 0x161e32485868b9f) (w 0x16422c7c6490b1d 0x192c2a445918c96 0x15ee325857a8a93 0x1a2c0c64b0b01))) (q (q (w 0x18f42be40078c7a 0x173631e85cc8afb 0x15fa2eac6270c19 0x189c155457f8c4e) (w 0x17ae2fe85ea8557 0x17422a7c5fd0a9d 0x16e42b145d18bfa 0x16362dc858c8ac7)) (q (w 0x11022a8c5b90aa1 0x52220c447053e 0x1ac400a4447854e 0x17f614b80148b73) (w 0x52305c7190029 0x1c8400a460d8e3a 0x18be34c80148c4f 0x238a31ec7250029)))) (q (q (q (w 0x21942294649824e 0xdbc36285788c97 0xe7c1ca85d08c9b 0x184e309878a8c9f) (w 0xf2e1e584210a85 0xdbc36282f90af1 0xfc221848f0af3 0x14021e5c3cb094a)) (q (w 0x97c14346518506 0x1a66110828a8cab 0x1ac600580871051 0x1c66281882306f1) (w 0xc82411c82d0641 0x2742a848658bc2 0x154a471c1030142 0x21d414448f384ce))) (q (q (w 0x221425a490b8eb2 0x24c62a886109237 0x1dde14587770a09 0xc724c4c12f08c9) (w 0x262e19885e18bc2 0x14f24cdc1470b61 0xd141f4499f84e2 0x24724dcc3790196)) (q (w 0xb3c1c749bd812e 0x270e15d831a9383 0xae2195c5c50655 0x1c624e2c6c507fe) (w 0x1d8c14347198132 0x233e24c88ce8ec7 0x14ea4e3c499091d 0x270c1c349c986d2))))) (q (q (q (q (w 0x272e049838c9387 0x524e6c499095d 0x86c38c49cf8056 0x187e2e8861e8e33) (w 0x25661d0809712b1 0x274614388b30a05 0x17dc41085c50c7e 0x2756252854293a7)) (q (w 0x25ce1d089730ced 0xe2c4bc80830b61 0xf9c1f4805713af 0x1b1415c834b13b3) (w 0x19024edc9c50842 0x248c4de8573097a 0x17dc4e9832a8c83 0x32c1f4834506f2))) (q (q (w 0x19dc04b82210c82 0x234c08c81150d82 0x1b3c36282b90686 0x276c36389730796) (w 0xcae4e28421087a 0x1b421a1c5130da5 0x1304281432b8656 0x256433b44c183f6)) (q (w 0x144c36748d3822e 0x26f628b86be92e7 0x144c369891704e2 0x32c110864093b7) (w 0x27744ed86c093bb 0x19dc1c8842107d2 0xd941e1836d0d8e 0x1b1415c832b075e)))) (q (q (q (w 0xf2c36786d1138a 0x276e0df82948657 0x22ee45d80ab0b61 0x127624e849b0f35) (w 0x25924eec1e70a75 0x83c49749df89ea 0x278e06583ea93c3 0xcac1e089df0685)) (q (w 0x1b3c36282b9138a 0xbcc1f3432b8796 0x32c4cc4343868a 0x1ac604686b0938b) (w 0x1b043ac86990ced 0x1a6608781110216 0x107620d841d0571 0x1df24efc1e504a5))) (q (q (w 0x110c247477d894a 0x13fa4f3c4a513cb 0x13c426b49e989ce 0x99410f812c93d7) (w 0xdec03d834893db 0xb5c155407b86ee 0x1ec1a285e906de 0x1b3c36186cb06ee)) (q (w 0xd5c16685b08557 0x17ec1fe45e98efa 0xecc4eb43fd8b9a 0xf9c1f482fb05f2) (w 0x10c22fdc4250d8a 0x2c44e049ef865a 0x12dc183890e9383 0x1b2c487c46b095e))))))) (q (q (q (q (q (q (w 0x27624f8c6d10d86 0x18824ecc42506a2 0x1fbc21646218aa6 0xbbc1c349f3850e) (w 0x27d61b782c90efa 0x20ca45dc8bb0711 0x1b141c385fb0592 0x3742f745fb884a)) (q (w 0x27e6056891093ef 0x27ee0fd84c706f1 0xfc41f480cb0f2d 0x266e441899a93fb) (w 0x1afc47bc0e311ed 0x266c23249ff8a2e 0x140c27f820f08d2 0x11a44c487ca9403))) (q (q (w 0x22942818505097e 0xbec1f548a58d7a 0x1294452498981c6 0x12f43c548a58d82) (w 0x1804410877506ee 0x1e744ba4a038bfe 0xddc30985f30976 0x280c21589fd068a)) (q (w 0x275436682c1065a 0x1b3c44386c70da2 0x27f64ef85388c27 0x137c502c2750a75) (w 0x145c35f85130da6 0x38c17d83ec940f 0x1afc5038a009413 0x121412a4a0b8a2e)))) (q (q (q (w 0x9c44b6853d07da 0x282c35e88a50146 0x1afc50485130da6 0xaec18f4a0b8a2e) (w 0x16bc42b87751416 0x18242ff86010f5e 0x283619683f10862 0x140c107899b0415)) (q (w 0x24c05184bd0d7a 0x282c15d883b06ee 0x1ebc28b86bf1412 0x17fc41086090b5e) (w 0x266e21586010eea 0x954234848308c1 0x282624c8535095e 0x137c505c2750a71))) (q (q (w 0x5b428986d31402 0x27f2507c5170d7e 0x124c50788a504e2 0x144c36986d11412) (w 0x229636785170d7e 0x83c10481e30191 0x28c25e86bd0a06 0xba441d83770126)) (q (w 0xf5c45282bb05ca 0x1dd44cd883307aa 0x18042d78821110a 0x10ac30485ff0c06) (w 0x1b1c36886c5141a 0x1b3c28986d3110e 0x20ee19686130a82 0x1e42452c7af0205))))) (q (q (q (q (w 0x132a4cdc32d012e 0x125c12c843f0386 0x1af45038a0102da 0xde41bb80a30576) (w 0x180441086350eea 0xf7c1f084310bfe 0x19dc41d834507a6 0x1b1c368832d1336)) (q (w 0x1b3c28b86bf110e 0x10c2265c6130a82 0x184e160832d1406 0x1b1c36884cb0d9a) (w 0xde2265c6cf110e 0xf741294635897a 0xfc15984a29077 0x1df24fec4a513ca))) (q (q (w 0xddc25782bb08d2 0x17fc3018821110a 0xf7c4f284990862 0x12944ea8981068a) (w 0x132c44386c7065a 0x26041ec89fc8997 0x119c17384629403 0x27941ea85429407)) (q (w 0x110c25284d50a62 0x281e138825493cb 0xcb410787a90855 0x136422f84df040e) (w 0x1ea62a181d9124a 0x4022fac5f50859 0xfb43d78a098196 0x253c21882f30c12)))) (q (q (q (w 0x132c36682c1065a 0x1dfa506c6c7110e 0x213c2154a0f84be 0x284e1608a11865a) (w 0x107c0f680df04a5 0x76415982b509b2 0x1b4c28a86bf06de 0x285e13d8538942b)) (q (w 0x221c50683f11425 0x283636384cb0d9a 0x10b2509c1ed09ad 0xcb418f4a1987f6) (w 0xb041a288369437 0x132c4438a0d0d9a 0x24c1c744cb8d8e 0xbcc4a7879f0576))) (q (q (w 0x10941f483e70196 0x230c24c8994910f 0x1b44366846b065a 0x144c369842513aa) (w 0x10ba4a7c4cb0d9e 0x215c301862913e2 0xe2415d831b0fea 0xbcc36685b10156)) (q (w 0xfa41f385fb01c2 0x1b4c2128989065a 0x27c6167838c8bf7 0x964506c1e104a9) (w 0x287e165838c943b 0x1b4c36284a10572 0x26242d883910a26 0x1b3c21285170d7e)))))) (q (q (q (q (q (w 0xd2c2d880ab1186 0xeac33b85fb06a6 0x253c1c883a70746 0x145c36986bf1312) (w 0x109436886cf0a26 0xcb43cf45fb8996 0xe441968886929f 0x132c2fd835113b2)) (q (w 0x1d5c15489e88bf7 0x5542a986250c76 0x1dd425b850502fa 0x25743018601110a) (w 0x3fa154c46b0856 0x24c06887f98ff2 0xcb415483910716 0x279420786cd0d22))) (q (q (w 0x145436786d306a2 0x109435486cb0a2e 0x10942a1488787e2 0x9c4451813c93cb) (w 0xb142a589910b0e 0x11540be849902aa 0x12dc257850512ea 0x1b343c5846b0976)) (q (w 0x1b4c35486cb13aa 0x22143ba832d0a26 0x17fc30186010ebe 0x228e19682c58856) (w 0xfbc17987990eb5 0xaec16585b101c2 0xe441d586771176 0xcb421289ff1146)))) (q (q (q (w 0x1b3c1f882c48f33 0x1f142d842c5865a 0x12bc24c849502da 0x2754366844508d6) (w 0x10bc30188850d8a 0x273424a48a387e2 0x1b34222816d08d6 0x228c16582c90b62)) (q (w 0x19dc2178603110a 0xd4c1ec82c50756 0x20cc205832d0f32 0x1b1436785130da6) (w 0x221c35f83f1084a 0xb1636884cb0bf6 0x76435e821b03f5 0x86c3c347998386))) (q (q (w 0xaec1c383bd0cee 0x37c2f782f310d2 0x1b34267841f087e 0xdbc4fa82b3056a) (w 0x109c3688a150d7a 0x21a61968351084a 0x10cc36687a90d79 0x1e6426c84df0f16)) (q (w 0x182430085af0eea 0xef4049842b0cee 0xfc41c3838f0722 0x1b2c1544433865a) (w 0xaa6366832d0d52 0x38c354c2fb0bdd 0xb2415486050b62 0x146c41984330596))))) (q (q (q (q (w 0xb1425c835110d2 0x17ec1f888870d7e 0x132c36886c5084a 0x13c40e984d68553) (w 0xfac0458358858b 0x100417c88db0867 0xdda265c421056e 0xd141bb45fb8582)) (q (w 0x1e6648586c08c0b 0x26843d4c8750f59 0x1b32434c6c10f32 0xb8c3ae88758efa) (w 0xf2c191833f05da 0x1a6634c8868910f 0x19dc32385c50f51 0x1ea61c883c90a0a))) (q (q (w 0x18122f4c5e91301 0x37c31f83e91042 0x19dc11087a90a0a 0x181621083910792) (w 0x10f23d4c4a3091d 0x1b442f4888705de 0x1d722f4c3cb0842 0x181421e8323067e)) (q (w 0x17a436682c108d6 0x144c36783cb0d8e 0x1a642e088850d82 0x1b2421089890da2) (w 0x1b4c28a86bf0552 0xc9c24d84ae8bd3 0xaac271878a8c0b 0x110430786050c9e)))) (q (q (q (w 0x1b34160846b12ea 0x1dd444285e91402 0x16fc2e088210ebe 0x1b0c36586990b76) (w 0x144c36786c70da2 0xaae15486c90da6 0xd1416089810d99 0x25c19888d30ece)) (q (w 0x45c08c86770cba 0x1b1c28986cf0556 0x1b4c15486c90da2 0x17a64b986d28557) (w 0x25d2307c0e313ad 0xe1c21f82bb0592 0x23543688351099e 0xe2c04981030ae6))) (q (q (w 0x17a41e583b506a2 0xaa436482ab0846 0x17a625088c28557 0xaa4364832b0556) (w 0x79450482528657 0x1ebc144825b122e 0x1d6425a86330b8a 0xaac15486c90d82)) (q (w 0xf9c24289388c9f 0x234c1388345122e 0x145c35f864f0d33 0x1b3c21e8323067e) (w 0xaac46184990da2 0x21a619582a90d92 0x274c04b89b90c81 0x19dc15586c10442))))))))) (q (q (q (q (q (q (q (q (w 0xaa4364832b0792 0x1b3c36888690722 0x230c28b86bf0d32 0x1b3c15486c90556) (w 0x26f2320c6c70da2 0x276a327c6cf0c9e 0x1afc138891703d2 0x230c24c864f0a2e)) (q (w 0x10f419f83230d9e 0xcac1558641076a 0xaac20182a90d92 0x1b2421082a90d92) (w 0x764103432b8552 0x193e45982868c83 0x215c33b8629137d 0xb043b3831f012e))) (q (q (w 0xc8c368877d0d9a 0xf2c19f82e305da 0x10f415486c90656 0x1a6615486c90842) (w 0xcac34c89d90d8d 0x25c16088668d33 0x19dc1da86c70722 0xcac1e586990792)) (q (w 0xbbc43a82a90d92 0xcac1e5869905ca 0xaac20182a90d92 0x10ba154c2a90d92) (w 0x102415c42ab87f6 0xc54251432b881a 0x175c2d14409891e 0x219e160831e8d33)))) (q (q (q (w 0x187c2384869865a 0x221e11782948c3f 0x228e10681df0415 0xdf2459c53504a9) (w 0xae21a3c347013a 0x5ba1d8c3bb0762 0xb9416848bb80aa 0xf1415c48d388c2)) (q (w 0xf644e1490b879a 0x10cc1f3497385e6 0x25d611c850e8867 0x2fe03580bf0205) (w 0x14f24c8c261050d 0x8ac28549a184fa 0xbe44a149b989ee 0x26f627b8a049287))) (q (q (w 0x23a24dfc42513a9 0x1b144de883308e6 0x93424a49c38552 0xbe448984a10a7a) (w 0x276e13b811e93af 0x1afc4f4c9bd0551 0x144c36989f58a2e 0x13dc28449ff8d9e)) (q (w 0x270c43386cc9403 0xcb421785ff10ae 0x24c08149c387e2 0x2804173838d142b) (w 0x1ebc4e186c7084a 0x20cc196842f0c12 0x1b2436289ff07e2 0x144c36985170d7e))))) (q (q (q (q (w 0x275a4e1c2a90d9e 0x11124ebc9430a82 0x28062a189ff894a 0x26e435e4a2193ae) (w 0x1294232812f03fe 0xde416084c70d9a 0x25c4da85af1042 0x19dc36386090bfe)) (q (w 0xf3417783bb0856 0xfc4419832d05ca 0x1afc4e1839113d2 0x1b2428985170da6) (w 0x10ae36782a90d8a 0x144c369840313e9 0x832215c42b0d9e 0x8ac28649c383ae))) (q (q (w 0x27d60e5825293d3 0x25043604a2384e6 0x234c1c0836e9283 0x1df422184a505ca) (w 0xb9c1c343818d8a 0x27a2513c36f144b 0x109451349e989da 0x15e44fe4a2786a2)) (q (w 0xd5c26e457988e6 0x28a604a80fe93fb 0x28ae18a830f07cd 0xec2516c40b06b5) (w 0x28ae1a884251456 0x94a517c2310a19 0x28944194a3183b2 0x1b144ec8351084a)))) (q (q (q (w 0xd441dd836e8d8b 0x20da512c42b0552 0x279c36688378582 0xfc326834505f2) (w 0xe4436482ef06de 0xfe51286c70856 0xe441b783cd136d 0x17cc3fa831e86df)) (q (w 0xcb41b7834506ee 0x1b3416083910d92 0x10ac154803f0702 0x136201fca250d8e) (w 0x27721b7c4ed03a6 0x28ac516438187e2 0xb0443a464d8762 0x172422048758576))) (q (q (w 0x235431484530c0a 0xe4c18f85df10ae 0x1b341608a110732 0x1b0c365832d0af2) (w 0x1b1c23486d30972 0x8dc28645c9944e 0x12bc2ae86288c0b 0x172436685230582)) (q (w 0x289c3638579065a 0x14222bcc6d308d2 0xfc2bc85c989da 0x15e6154842b0d92) (w 0x14e2365c4991325 0x257424c899383ce 0x96c3f8828692bb 0x1b2c29c47f1841e)))))) (q (q (q (q (q (w 0x19dc11c86c10fe2 0x1b14363895d073a 0x11a428686c9065a 0x10ac01f84e90a12) (w 0x14341c082a90af2 0x10ac01f857909d2 0x77c26b403f8552 0x16ec3af8453087e)) (q (w 0x83c11a86c1125e 0x10ac1e583c70a1a 0x26321c0c2a9007e 0x13b41c0457983b2) (w 0x1b1c16084690da6 0x1a4423986cd144e 0xbb4210843d080a 0xaa421583cb078e))) (q (q (w 0x1d840814381807e 0x17ba365c0970d8b 0x16ec42b89730c1e 0x1a4411a86c1125e) (w 0xf1c1a889d9080a 0x183e210820f0796 0x183c36388750ab9 0xf1c28785150d7e)) (q (w 0x1b4c154803f0796 0x26722aec42b0702 0x10f42028691046a 0x1e62307c421041e) (w 0x4444a046bf846a 0x16ec307833f0d7e 0xe04287820f0aba 0xaa421583cb078e)))) (q (q (q (w 0xe2a2aec03f0da6 0x1b1a307c351142a 0x16ec3b0860f0d96 0x1a4433b86c1125e) (w 0x197420281150232 0x15741918331087a 0xe04287820f0842 0xfc21583cb078e)) (q (w 0x152a1c0c6d30552 0x10f22aec4410b8e 0x13a428482ed0806 0xfc1e583c70702) (w 0xfa154c2a90856 0x201a01fc2a90842 0x33c47142a98146 0x243425a43818202))) (q (q (w 0x17a415c43cb885e 0x171e3c2842c8857 0x183e0d881b50aa5 0x19762e8863909c9) (w 0x14ea348c35109a9 0x38c4aa46bf881e 0xd54057838a8d97 0x1b4e1a784d48d9b)) (q (w 0xfa20eec1dd04b1 0xd3c29d84db0496 0xe6c21844db89de 0x1e664be84308f0b) (w 0x1f0c3f8c90d096d 0x138440748078676 0xedc200843289c3 0x1044215487591ce))))) (q (q (q (q (w 0x238e27b850c8857 0x14ea4a0c0951255 0x13c429c495d89e2 0x25f6046835892e7) (w 0x10c24cec19d0529 0x110c26b49b78fe2 0xc46188805c93b3 0x25fa508c469096d)) (q (w 0x21c00a4a258886 0x5b412a4a27805e 0x25de1fd89769457 0x28b613483fb0efd) (w 0x962519c2210dcd 0x110c24b4a3582d2 0x28e628a86d4946f 0x27ca51dc2690511))) (q (q (w 0x6224f9c3ab0442 0x104c15c4a3d8eda 0x6940964413882e 0x37c12a4417833e) (w 0xdb41b284d4947f 0x290e0b482549483 0x2902522c445092d 0xdac46c4a478886)) (q (w 0xfac04583e691b3 0x218e04b88629493 0xc72525c1d304a1 0x11ac3bb4a4d90b2) (w 0xbbc15c47778356 0x129452388d3149f 0x1f244fe4a518886 0x135a529c6db1056)))) (q (q (q (w 0x94252ac1d309da 0x139a52bc2550112 0x169431c81c90a2a 0x1bcc0ec87388393) (w 0x1a122d2c5150a26 0x18e61098577077e 0xfa252cc56900d1 0x4bc0c54a5b9066)) (q (w 0x297e23b88e894bb 0x62a530c55b14b9 0x204430d45a18b42 0x23963c988e49023) (w 0xa2a531c2131025 0xb941694815902a 0xd4c169c38f0716 0x299e1a884dc94cb))) (q (q (w 0x226a534c351099d 0x50c1054a6b82e6 0x2056109881494db 0x1b7a0a4c14908cd) (w 0x9b412a46398c72 0x29c60b7849694df 0x228a539c40f0d35 0x6b43304a75829a)) (q (w 0x185e0d5861694ef 0xe323b6c76d030d 0x7e253cc2ef05ce 0x26b253dc5bb101a) (w 0xc5424a49ad890e 0x239253ec2f907d6 0x21341c7838b0592 0xb26164838c91cb))))))) (q (q (q (q (q (q (w 0xfaa53fc25b1141 0x26c64d8835906ce 0x226e0af81611135 0x1cda540c36706b1) (w 0x272452d4a838272 0x272646582b5080e 0x142a542c2670f35 0x1e0a527c1df149e)) (q (w 0x77c28547838942 0x1e0c1528a4e950f 0x290427484d709aa 0x1e0e27484d712a6) (w 0x293e248830f092d 0x1c3a544c331132d 0x14543384a8b8a2a 0x16762ce818c951b))) (q (q (w 0x12da547c32d096d 0xbbc23b4a918662 0x265619689949527 0x10c2541ca830dbd) (w 0x21ea526c32d149a 0xb044314a958356 0x2a660518378952f 0x235e21082f911ad)) (q (w 0x2a1e26b8a93150d 0x1bcc54dc5150e79 0x74c2348995153b 0x10844f388d30932) (w 0x2754252837f07be 0x135c26a82a50f06 0x24aa1bfca870722 0xcb418e48d38146)))) (q (q (q (w 0x2a7e1608320950f 0xdfe26b837f12a5 0x254e52784a30921 0x1d7c1bb84c308a5) (w 0x23d2261c2c11042 0x153c2ca48f5894e 0x19b40dd870a9543 0x65402789ce9547)) (q (w 0x95452b89cf832e 0x2a9e0f484d6954b 0x119a2e3c5c70a05 0xb043814aa98886) (w 0x110c2314aab8e12 0x2abe0f38250955b 0x10c2558c2bb08cd 0x77c5574ab390b2))) (q (q (w 0x2ad62538542955f 0x119255bc35505a5 0x235c4704ab9894a 0x2af627485389577) (w 0x1ed255fc2c10dc5 0x5a424b47b5894e 0x2b0e26c870a9583 0x2b161c589790165)) (q (w 0xae2142ca7b0509 0x66219ec33d067e 0x150453dc029005e 0x2b1e1058207135e) (w 0x142c564ca930a19 0xbec06e83ea9597 0xb7c00d8038959b 0x24e402a82528037))))) (q (q (q (q (w 0x12c2567c1e503da 0x2b4e0d58ad188d6 0x20b61bb882d0635 0xa5251fc277147d) (w 0x232425a4ad584e2 0x180c2e288850512 0xe2464c4310c12 0x10c418f82df003a)) (q (w 0x39200ec32f00d6 0x13dc5054ad780ae 0x2b66419853a9417 0x11e256dc0df07d1) (w 0xb943be4add85de 0x10944724adf85de 0x1fde3fb818a91cb 0x14f238cc3a10e31))) (q (q (w 0xe8433d4ae187e2 0xe8433c4ae38df6 0x8bc2874ae58dce 0xe6c1d0868495cf) (w 0x1a341ce873a95d3 0xeac3414aeb95d2 0x22145484aed8e56 0x2bac576873295df)) (q (w 0x21f643e87ea95d7 0x2bc61c382e71305 0x2bce345839d0e71 0x1460cc80510329) (w 0x143a0ccc31700b9 0x2baa57ac38705ce 0x26ba57bc3910a1e 0x2be6129825502ce)))) (q (q (q (w 0x112414c82bd0c3d 0x2bee0b489388c3f 0x23623f9c25f0fe5 0xa9451348d9876a) (w 0x1360268310944f 0x20fa188c4250ea5 0x2ba45764753894e 0x6e0a9801a907f)) (q (w 0x18e20a9c4bf0391 0xeec57a41c98502 0x1f1600687c48c73 0x26d2226c44d0cb9) (w 0xb0430f465d873a 0x1276225849c8c3f 0x21d2203c40709b5 0x2c05c44db8782))) (q (q (w 0x108446d40b7816e 0x21d620589d68173 0x288246dc4a51449 0x108426d49b58816) (w 0xb04197831e89b7 0x2400580e493af 0x21b6254886c81cb 0x4f2510c1150cf5)) (q (w 0x9ec14a40238046 0x28961978670827b 0xa52574c32f0cb5 0x239c2664aed844e) (w 0x2bf6160845695eb 0x11e257fc2c10e95 0x21aa231c4631406 0x11ac3a84b018576)))))) (q (q (q (q (q (w 0x1640b74b038e96 0x11c2582c491091e 0x117c26b46218c42 0x2c260f6850a960f) (w 0x1d32585c3310ccd 0x2ca586c74708d6 0x10841f54b0f8106 0x2c4e05682089623)) (q (w 0x2a9a58ac4230a85 0xce424e4aa783b2 0x188e311806a8673 0x19b258bc15d04a1) (w 0x15fc2db4b198662 0x2c6e57286dc8b6f 0x2a9258ec46b0a01 0x25e258fc169094e))) (q (q (w 0x3342a84b2186a2 0x37c1f54b23819e 0x2c9e0e58258964b 0x1252594c0610335) (w 0x9624ffc49313fe 0x2cb61048b2b8106 0x822597c0310415 0x2cc60ec8641005e)) (q (w 0xbc599c1cb0411 0x213417288de966b 0x1e2246fc38b071e 0xdac2864b378676) (w 0x5040cd44f589ea 0x2cb60eb8b2c9673 0x82259dc4a7092d 0x50c1034b3d815e)))) (q (q (q (w 0x2d0607089ce967f 0x151a5a1c2c108b1 0x151e10d83a10132 0x17ba5a2c27504a5) (w 0x1e6a02cc05500b2 0x10bc184817f02ae 0x1a403582890516 0xe4c2b285bb0bfe)) (q (w 0x24ec2ba87610732 0x1e6a5a3c32f0202 0x5fc0ab82df0726 0xa2c218842f0612) (w 0x17fc034806b0512 0x15d43b085650b76 0x2d2e0e682069693 0x200a5a6c4e90a15))) (q (q (w 0x2d463138b4f8a2e 0x14e25a9c27104a1 0x145c3a34b5584e2 0x1a0a5acc6f716af) (w 0x155a5adc0a3012a 0x25c37845578272 0x25c36e4b5d8cf6 0x1a225afcb5b0cf2)) (q (w 0x1f8a5b0c139012a 0x4e43a44b638272 0x237c1f44b658dce 0x2d9e21283510f26) (w 0xb9e17382ef0621 0xbae17182eb0621 0x7f25b4c78f1309 0x3445144b6b8146))))) (q (q (q (q (w 0x12ee25d845496db 0xa225b7c2210eed 0x84c1434b718356 0x1e40e281fe96e7) (w 0x2dd618b84a2838b 0x1ce25bbc22f040d 0x145428b873d09e2 0x1dbc00a4b798de6)) (q (w 0x82401781ed159e 0x2dee0f281e9040e 0x1ce25bec71716f2 0x9445bc4b7f8a2e) (w 0x15d4402818902ba 0x109439580a30206 0x2df436f86c903ca 0x7b40f48295033a))) (q (q (w 0x1c1454a86c896f3 0x2de45be857716f2 0x2e06289873896f3 0x13dc2768b838e7a) (w 0x6a443d4b7996f2 0x1094051872a970b 0x2df436f8b79170f 0x1cd435f869a96f3)) (q (w 0xa9c15284ce96fb 0x21d425388ba9713 0x136245dc48f092a 0x14543784b8b83b2) (w 0x2e3e2898730971b 0x28fa5c8c3f30ba1 0x9742ae4b9382d2 0x42c341455d8a2e)))) (q (q (q (w 0xccc487842e972b 0x2e5e1d183a70ba6 0x2e6611081150d05 0x174a5cdcb8f0e69) (w 0x289a5cec3f707e6 0x24943dc8641159e 0x258a3dccaa7128a 0xfdc5c84945874e)) (q (w 0x51c054820a92c7 0x2e460a18462954f 0x10ba5cfc2190aa5 0x170444284b50a46) (w 0x210a5d0c5c30fda 0x2e3439a484382da 0x1e5401184549747 0xc1c24f402388d6))) (q (q (w 0x2e960b58196893f 0x1fb43148b970861 0x161c01186190ebe 0x6ac0d8860f0a96) (w 0x145c3984587836a 0x21fa5d3c443172f 0x42434d487f80be 0x2eae1fd869a9753)) (q (w 0x1a6a5d6c10b0e55 0x6e45484baf81a2 0x2ece09781fe9763 0x1a6a5dac1170e55) (w 0x14325dbc0d10222 0x298a5dcc4ed046a 0x298e36e868316be 0x1cd25ddc09f0a89)))))))) (q (q (q (q (q (q (q (w 0x12645704bbd84fe 0x22143f684b5085e 0x242a570c5c10b86 0x2af429d8bbf862a) (w 0x83c41784e90a1a 0x2f0619d8ae10516 0x2ef244ec4df1139 0x6e45e04bc3971a)) (q (w 0x41c39586651786 0x1cd438187130216 0x27643974bc1971a 0x221419684af08d6) (w 0x1ccc41782870b82 0xe8c2e944af8e06 0x2f0e3b0810093b3 0x110c23b4bc58b76))) (q (q (w 0x8dc5a6850d05de 0x14dc24c84af10a2 0x1a6c12f8b8d0e6a 0x1cd2257c7030de2) (w 0x1fca428cb8d09e2 0x1e342174bc7865a 0xfc4068832d1793 0x1a6c3958851095e)) (q (w 0xa22257cbc10de2 0x19940dc8851978a 0x97c06884af022a 0x1bc43818bc10d36) (w 0x2f061e984d8895f 0x12c25e5c7ed1309 0x22c623585011162 0x2f363b0824501fd)))) (q (q (q (w 0x2d7c14385bb14c6 0x298e36e86830426 0x3fc2b9823d11f9 0x298c5e7c24111fb) (w 0x1a0c5af86dd0426 0x12be3788703095e 0x28a43b085bb16e5 0x2dce13f895c94c7)) (q (w 0x2e5a5e8cb970de1 0x25725e9c6f1095e 0x4024aec735177a 0x78445e4bbd81a2) (w 0x2f445c6895c97ab 0x20bc5e2828692bb 0x14ea5ebc0d10e06 0x2e5c5eb84e903c2))) (q (q (w 0x2f4c39a895d0d36 0x22f24aec6f1171a 0x1cd45e9895d04b6 0x12bc398495d971a) (w 0x1b7437881c3038e 0x12be21083e8838f 0x58c04d809f1541 0x3bc0ba8043127a)) (q (w 0x1d842d9856d0492 0x10e06885bb0b7a 0x14340b1c40b1215 0x20bc5cb871309d2) (w 0x10c3818287041e 0x1acc388840f0d36 0x10e1f881830dba 0x1c0c021825f14e5))))) (q (q (q (q (w 0x1a6c12f88128087 0x1a0c5af8213081e 0x1bc40e3895d0086 0x1c0c5c687350dba) (w 0x71e274853a8087 0x9ec29d84f1172d 0x1e1e19687868b67 0x10f429b83231399)) (q (w 0x29ca4aec39109be 0x10b430487af16da 0xfc436e868315d6 0x9ec39a49cd8e56) (w 0x1cd42d9804294e7 0x2f222d9c6f1171a 0x44c3328bc98676 0x42434d80d107e2))) (q (q (w 0x10c2d989cd0de2 0x1cac3788b8d0e6a 0x10d655a85b3086a 0x27360218b8d14e5) (w 0x47429c8bbf0a19 0x9ec27b8235081e 0x20ca539c7130376 0x2efe4208b4d05de)) (q (w 0x3445e9c32d0ff1 0x8e45af840f0d36 0x1cac53989cd052a 0xfc402184350de2) (w 0x100c5c687350b66 0x10e2d98b8d0e6a 0x7e221ac1f70205 0x6322d9c2190262)))) (q (q (q (w 0x3445d449cd8272 0x2e3604d8bba94e7 0x11525d4c8050319 0x4c447f4bbb8882) (w 0x23fe0af8161026e 0x20343e582431399 0x4e414385bb0f02 0x1b743818733105e)) (q (w 0x10c3ea86c697af 0x11a41078b4c8fab 0x23542dd8455050e 0x6ac0c3859b0f02) (w 0x10fc36e81390486 0x2f5c28b87310f06 0x10c3638ba30e06 0x12844904bd98de2))) (q (q (w 0x1a0c5edc3cd1216 0xa1410782131082 0x145c3988bd90356 0x1bc4389813917ae) (w 0x2e8c02186c70dba 0x90c3ea42858e06 0x1b743e586f1048a 0x1ccc14385bb101a)) (q (w 0x1b4a3eac703105e 0x4bc50182b909de 0x110c4a187d50da7 0x1c4c28b8731094a) (w 0xa143978ba30de2 0x2f5e22187828fab 0x1cbc3ea85170e62 0xa165d186f1050a)))))) (q (q (q (q (q (w 0x4e456988ef0f95 0x4bc2d487ca8fab 0x1cbc25284431406 0x128415c81ab0faa) (w 0x14ec29e84ef0932 0x8f411f8731081e 0x1b7438987330a2e 0x96c5d180430d8e)) (q (w 0x1bc4142825f0d36 0x13a439845a98e06 0x97c2d4851716fa 0x1bc4381828504b6) (w 0x24c2142cba30a36 0x115422b84410042 0x175431b84e68043 0x140428284410746))) (q (q (w 0x1dd446a84e788aa 0x1e7431f84e68b53 0x2732273c5ab101a 0x1ccc28d85a90b36) (w 0x156408245a98272 0x91409c818d0b3e 0x11ac12185a903ea 0x1b1c5d1872b0a2e)) (q (w 0x1b7439986f10086 0x139e27381f883eb 0x1b7409c872b0a36 0x145c23580430d8e) (w 0x7d45d187330de2 0x71406a80208b53 0x155446a824903fe 0x27342cc859b0b6a)))) (q (q (q (w 0x8609c86b30e22 0x186c2d78b8d03fd 0x152c308844108aa 0x840b0815f173e) (w 0x11ac0fa85a90432 0x1acc39687110272 0x1ccc02186c70dba 0x27aa010c6f10a2e)) (q (w 0x2e8c39784430386 0x71637885170e62 0x1ebc0828b8d0a95 0xbcc0d38a870bca) (w 0x5740b08247146e 0x1c440c5818d0346 0x129439586b30e5a 0x9220b0c5170e62))) (q (q (w 0x2d7c04d889b14e6 0x15542d981ff013e 0x5842cc859b0b6a 0x1acc3968711038a) (w 0xa1439986c70dba 0x10c37880210e5e 0x129422189430da6 0x145c39880210e5e)) (q (w 0x865d186f10e26 0x1d7c24c862912bd 0x11a417784551242 0x4e411a8841169a) (w 0x1e0c5eb843f0e5e 0x1c4c01085170e62 0x10c36386dd0de2 0x86142872b1746))))) (q (q (q (q (w 0x57e0bc815f030d 0x58625c846b1775 0x20cc15c84ef0a75 0x1e0431484b0838b) (w 0x57e0bc818102be 0x58430d855b0319 0x57c2738b9f0c22 0x1acc396813908d6)) (q (w 0x57e398851b0dba 0x1f5c0978a030389 0x1cbc25284431286 0x10c363871302be) (w 0x8f412d872b1746 0x145c3988021047e 0x2efc0e3415f8de2 0x1cc40af8733046a))) (q (q (w 0xa14010825b0a2e 0x865d186f10e26 0x57e08b88b90d05 0x2db40b0c7c10311) (w 0x1994341869b035a 0x90c08c81170222 0xa1402186c70dba 0x1b740af86f10042)) (q (w 0x841428bb70e66 0x128447340438de2 0x10c11a835b1082 0x145c3988403050a) (w 0x1bc43898ba30042 0x16042fc83ac8087 0x1e0452e820a82bf 0xa243f485bb0126)))) (q (q (q (w 0x7160e7898c82f3 0x81c0288a7b135d 0x2b2a0fac14314da 0x7a44c9421983ca) (w 0x73c2788bc08493 0xeb60288ac6850b 0x1faa273c22b0085 0x16240114581814a)) (q (w 0x87c12e857b0aba 0x18cc2e2828b0512 0xcb43e384b70ebe 0x7cc37886b30e5a) (w 0x1842011c46b0086 0xcb42c384410c1e 0x1c4439780230a2e 0x7cc37886b30e5a))) (q (q (w 0x2e42011c7330086 0x1cac3788023174e 0x1c0c28d80430d8e 0x2a4c5a640239746) (w 0xbbc20e425d9082 0x10764208b4d038e 0x157627384f71595 0x7842bdc47315b1)) (q (w 0x157459f89b909ee 0x139e021871309ce 0x2b222aec2ef0a19 0x8a2c3c9b909ee) (w 0x8e5d186c709ce 0x110c273c1cf13d5 0x17044428a8e8b13 0x6ac395825b0512))))))) (q (q (q (q (q (q (w 0x166623580230e06 0xfc42078bc70d35 0x16ae09784568b53 0xa242d9c23f0311) (w 0x18cc2e2855b0b6b 0x16a429e849915a6 0x8c37881ab0b32 0x1cbc381872b1746)) (q (w 0x162402145998e66 0x2e8c3788599172e 0xfc424c835a8b33 0xe44234877f0962) (w 0x8ac2d4c841169a 0x221402185170e62 0x1bc412d82890b82 0x1c0c2cc81ab0e56))) (q (q (w 0x1cc22fccba30046 0x170428b88850b52 0x10745cb45a98512 0x16a412f869b0c23) (w 0x1cac37887130456 0x16642fc81ab0086 0x8e01187031746 0x8c423983cd0a1d)) (q (w 0x18cc2e285b48b33 0x11ac3e384b70f02 0x6ac252872f0e66 0x16d619684a70d8e) (w 0x10c378822b0b51 0xa2c10786108b53 0x96c12f8ae10d36 0x6ac19685b50b52)))) (q (q (q (w 0x1bc438984a70d8e 0x8c5d187030e56 0x7840f382068047 0x16d65cc86648b53) (w 0x97c1108b950d35 0x27f22fcc2890516 0x6ac2fc461183b6 0x8ac47388408bf3)) (q (w 0x108401146378942 0x1944568463f8a86 0x24c105465188d6 0x1f2e08186d3825e) (w 0x221454885b51161 0x16fc2e0846b0eea 0x1ccc25285f90e5e 0x18fc37884a70d8e))) (q (q (w 0x1c0c5d180230806 0x129c0d586c68b6b 0x16d631f87030b6a 0x145c398863706b5) (w 0x100c02186f10e26 0x8e0118ba30b6a 0x16d638781a90311 0x1ba42fcc215050d)) (q (w 0x147c40746378e1e 0x1eae19787aa8c7f 0x9523eac169032d 0x1eaa3ebc16904e6) (w 0x203e3e787ab8ec2 0x3e23ebc0df0fad 0x6bc09641998332 0x6be14382890422))))) (q (q (q (q (w 0x99c2a981b31691 0x10bc5ce8963035e 0x1f3c3b085ff0b76 0x1f5e3eb8120835f) (w 0x156c14487b70311 0xcbc21886090b8a 0x203c06f86d70352 0xcd41088a848f6f)) (q (w 0x28c0d7887b0fd2 0x1ae438687510352 0xe4c41a87230e86 0xfc3db839b0732) (w 0xcd609083730fae 0x40c3dbc0931665 0x57409781848faf 0x32c04982550416))) (q (q (w 0xa24080810304b6 0x6162e2855b0f5e 0xeb23d5c7ab0fad 0x2c9a1d6c00d0282) (w 0x1c2a06dc16701b6 0x36c31e489b8a26 0x1fa2458c3ad01b7 0x10bc18f83750a4e)) (q (w 0x6142f28609065e 0xe6c458803f0352 0x220c3dd80da9163 0x1c343a888b1037a) (w 0xcd444187ab0736 0x14ac21640db8242 0x16ec2ff8503050e 0x6f62b987610eea)))) (q (q (q (w 0x1eae10a852b8f9e 0xe6c33186710cbe 0x23be289866c9163 0x288a498c27304a5) (w 0x22c4090899381be 0x2daa06dc0db0cde 0x22c43374827904e 0x37c5934335866a)) (q (w 0x36c11483349163 0x10b4076828681b7 0x15643f685bb1332 0x1b9219ac5ad101a) (w 0x74c51a45ad8a26 0x144c3728a0913fb 0xfec21686090f5e 0x288e1cd82150d26))) (q (q (w 0x9a44fe84e10dc9 0xe6c0de87cf0d26 0x6f44bb8693138a 0xa2a270c39b1446) (w 0x1dd42dd8505095a 0x3fc3cf85730ec2 0x16ec3b087ce938b 0x94c12d863713fb)) (q (w 0x7ec0e189c50196 0x1a9c10a80a3066a 0x13861cd84e10dd2 0x182431bc7af0f9d) (w 0x1b9c52ec42d1447 0x28d2539c75107f6 0x18402f863d03a2 0xccc22647d58faa)))))) (q (q (q (q (q (w 0x1fb4297842f0a26 0x16f42e1849d0ca6 0x1ae4391819d0512 0x41c27087d4889b) (w 0xc143cd449d81b6 0x127406580ef02f6 0x16ec2ff8289085e 0x1f3c2b887610ada)) (q (w 0x1d0c3918211089a 0x9a41fd86e70d72 0x29cc1c983990ea2 0x36c08384e10d4a) (w 0x5ee4fe892e81df 0x1d4435286e701de 0x3be06d810709c2 0x2aac28989810e15))) (q (q (w 0x208454c837b068a 0xfec051842d0bfe 0x1c3434b86d70736 0x153a182c3730e1e) (w 0x404050809d019e 0x4b4226c7af0206 0x10b40d2819f0c12 0x1a4c1fd8a2d093b)) (q (w 0xe6c37086ab0db2 0x1c2b580d68adb 0xe6c3d5856c81af 0x153c20b887a8ad7) (w 0x2dac06780cd026e 0x8540518335138a 0x1d1437486bb0d4e 0xcd61cd856b0e4e)))) (q (q (q (w 0x13922b6c3fb14b9 0x18ec181852f0a26 0x84420b85530ba2 0x10bc4978303833e) (w 0x194c2dd85ff0512 0xe4c3e785710ec2 0xfec134856d0732 0x1ae43a886a50dce)) (q (w 0xfc19a87230e86 0x36c083830501de 0x72c071825881df 0x16f631784e582ce) (w 0x1ebc50481cb1469 0x16f41fd842d0c12 0x1ff22dec7bb1106 0x220c1cd85bd09ca))) (q (q (w 0x24c4b645bd8f76 0x82412c87610c77 0x67414481cb0b76 0x9a40b3805f032e) (w 0x16f43a886a50c7a 0x1a8a0b3c8830f76 0x1e6e0ec85bd8a26 0x16723d5c7c10319)) (q (w 0x4bc04987c182ba 0x1f56103820904b2 0x16f23cdc03f0f36 0x1e6c071862f1662) (w 0x1f5a2dec1671106 0xfec21686090f5e 0x213a2dec39b0b7a 0x1e6e15e89450652))))) (q (w 0x59c01f81cb0fa9 0x93c0a38a4482cf 0x2cc405482090416 0x59c07183e30ffa) (w 0xb3c8830b7a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(13,1188999232510689289),(14,7140235206648326674794322409488401),(16,1008923976758902870),(17,117660630597718),(31,1425454),(33,117660227911766),(38,13624279181),(40,1071953480082833547),(44,133605092581515),(61,103375628089503363965288518),(91,117659959230615),(92,15101214925),(95,86448231532086434510086161),(107,163425615864559321056148537350),(109,343045836751943453774537869069825241522263),(114,102265051635847),(119,343045836751943453774537869085768764104791),(125,216198623187386390),(150,1819509227992186914),(158,139101174431920),(159,10847144907794660253702),(164,71939609680754869359984774),(169,1819518576525467666),(175,2434136767347830231678982132613144),(176,157783140196394),(177,9335174019114847453337),(178,1342104577746755594),(179,188591443184453288684418837896141174565298371073597505),(188,6789226013595078623279),(189,4612077867332855586845),(194,130873119884330116646830127),(204,586850076478031976435410927754),(215,170157800778025700482319309307364327571473),(222,86745039788356957804961848),(226,1094501165637755054),(227,1139547611231649980),(228,67707852753721205614714937),(238,1094477525197996179),(250,71939609536631984769859759),(268,136904634204339),(274,297135834677153674679864803352),(292,16980476089),(302,1139547611231731896),(305,7084252354570109820987),(311,869297544366366874),(322,1139544311354597559),(326,8523265060698026549423),(340,1396217595149344806),(341,1585335794821365789),(354,139104530219195),(355,12027736550504451858438),(356,8523395679932774949014),(360,71939646596776410226426050),(361,8486502191235264069766),(362,126458200121478),(371,133606300901577),(373,133605092892873),(379,181424519471114),(385,19083155613149738475282599925326104287671187353715767102529570),(386,623996740285017230763056881728),(392,133605160050886),(405,121509458231453),(410,623976791680553264061052624943),(412,309517956149347399609381830673),(414,1013426478418247825),(417,122060555313227),(419,1540294300318351379),(420,1522279351851835410),(428,1089988771796639890),(429,1139547611231781084),(439,136905506832571),(447,136905574211810),(448,15090724729621026455581),(470,71939314343690258917744775),(472,1121515618656944322),(473,977399330331181209),(485,486442092244631600),(510,307039356319737415769300418588),(515,9335147000266197999803),(516,1135037963149484234),(520,1139534415615557826),(521,1013431425616593053),(522,8781690611216795689130),(523,14905419607257471377442),(526,76473745663655377353769117),(533,1139534415011578050),(537,8929224051753341321418),(538,157233988427815),(544,23757471843),(546,16242229475),(547,124804368777350),(550,15976704373514742022173),(561,1117023564975587494),(568,13282196222757367775272),(590,136129065524023864769748547161673726967837),(591,307042076661126502511570075692),(599,123709823795354),(605,13208395741161340067878),(608,7626953570371634206016490371997718),(609,15237528576022754820183),(613,133056008208589),(614,1121530462130938039),(615,16309305554),(621,9187568543526802768066),(624,41874576552913338391779062577975976001),(626,102816619552907),(627,139104530219191),(633,9335151509363584729282),(634,1139547609755197624),(652,224308694499386),(660,1504258906900848714),(661,309521583406453126157295878199),(674,14351864145614343323654),(675,4464580488031405129753),(676,14499438098204019736582),(677,1747451633954258978),(678,282280554242609088729612304402),(679,14942159955973048975366),(680,15089733908562725388294),(681,1842027226129039394),(682,3449143),(683,31435871654542306642878486),(684,3514655),(685,3547439),(686,1121530463271854264),(689,3350793),(690,3481873),(691,3514641),(692,3547409),(693,450657327019074397915547443247),(694,4612122915975593386013),(695,157786898563120),(699,9150593972441799458873),(700,8966153550553824026798),(701,76473745668180420343644348),(702,1787984030600593442),(703,1805998429110075426),(704,64684283546847403920375894),(705,219910647988282),(706,8228094636420488282251),(707,1139547610358939831),(708,139104530260151),(710,3350823),(711,3186987),(712,3219755),(715,1860090012746776623),(716,1121523314298642585),(718,25841342136342),(720,468418344933253158),(721,14315123807345938333762),(722,1008906933858443360),(723,29319845722911877269700630),(724,12685074598),(725,1612380482799722566),(726,133053121798198),(727,3547447),(728,783706608773414958),(729,1360120626530353199),(730,91283197404676953634848785),(731,1427696060410953762),(732,80273610948643),(738,3547457),(739,4464634536726975152184),(740,136905507012824),(741,222109671243834),(742,14647165200672710262850),(743,3187015),(744,14942313105852063088706),(745,15052993570294320398402),(746,3285347),(747,3187019),(750,1076485120411271378),(752,5369315354),(753,3514703),(755,3187027),(756,16980345037),(757,3318099),(759,133605092835482),(760,95667175825457),(762,3579082729849721864214),(764,1441218405574606903),(765,1540287703315832914),(766,80273610948675),(770,136905573990553),(771,122060556353741),(773,80273610948709),(774,1035908187906162790),(775,1842027227538399266),(776,133605830877331),(777,4464630036426218209367),(778,2941263),(779,1441187618577834009),(783,36271648796553706417479720),(784,297137347494842340576483147810),(785,1661872246186188808),(787,1089951383434608754),(790,202866405605456),(791,702641815480746012),(794,12618099930801560543254),(795,29058850871),(796,9187478466036227449016),(797,19194405015),(798,1116972981198831736),(799,37783396393906147640705080),(800,1094477526137757862),(801,1103514963975757970),(802,116561857282242),(804,4316799350066922192914),(805,1544791853705740358),(806,9335174031209475530946),(807,11807055738833969094712),(808,931042135182645055383241498685),(809,3416445),(810,1441187618846343197),(811,119311374540934),(814,436896997980028953),(840,134156727894231),(844,12212194982943049449538),(852,133605092442251),(856,1035943925054292115),(863,139104597016733),(866,3383318),(869,133603213631627),(870,8966117537701804040339),(873,101167350997015),(908,4464634531228745654297),(937,129755929600175),(938,1008901983707070513),(939,1639378441399271468),(940,105564794388529),(941,183624952004678),(942,111228259737975696661471312),(943,3383655),(944,3383583),(945,157784281153592),(946,21542158358),(947,5369282582),(948,1117019166458323040),(949,9150621011629736509529),(950,1445681871819456550),(951,846779546229465235),(952,157784281120816),(953,102816283074587),(954,3449209),(955,4464575984982204809263),(956,1445722008624889912),(957,3088753),(958,133606233923782),(959,3579082729848245289008),(960,3383599),(961,139104933011682),(962,1585333595798167632),(963,544992186270679065),(964,4464634536726706651192),(965,1693419988130259032),(966,2891802),(967,2891798),(968,53332220182550),(969,122059885224090),(970,1612355193965133894),(971,53332220182554),(972,4464634540575601393744),(973,66526963753033),(974,3481959),(975,436897547735482390),(976,1116976274834137143),(977,15973843139),(978,1094496770007425226),(979,3023183),(980,1135037963149344970),(981,157783073046566),(982,1441218405574606873),(983,3547423),(984,3547162),(985,37480722248663320230166562),(986,102816082608270),(987,102816686727191),(988,133605830910135),(989,828762948495417479),(990,1094478076094898346),(991,175926222979119),(992,94011398602774),(993,193520556769297),(994,8191322754810400415879),(995,15200662105623265550384),(996,8965991420966902775942),(997,157242512302119),(998,999917328803635350),(999,19193847863),(1000,4464598511777978187824),(1001,2482202),(1004,19193585689),(1005,86321931223104),(1006,995401079087431744),(1007,176474837868582),(1008,7084297404314104045593),(1009,26391433494550),(1010,1139547611231568050),(1011,2629654),(1012,35738154827798),(1013,963850593868234838),(1014,3514721),(1015,2892097),(1016,194070782279728),(1017,29319845686888028321480733),(1018,3481935),(1019,184171419263014),(1020,436899746758737942),(1021,86322065752122),(1022,1134987379708313724),(1023,864771402066083904),(1024,1008886590141939808),(1025,837749804301860922),(1026,3481903),(1027,468427693466451985),(1028,107214867234971),(1029,14899970243),(1030,3383607),(1031,436897548205482001),(1032,197366699753520),(1033,2398346976349900914710),(1034,2398324453952576495638),(1035,1292563332980850710),(1036,1292563883072208918),(1037,3449175),(1038,2810143),(1039,1292581477405999126),(1040,3383639),(1041,23018946630),(1042,4464575989931013840921),(1043,1292580925569687590),(1044,8486326530506415587462),(1045,819735405792378934),(1046,3247018815225808371782),(1047,9150548936445525671993),(1048,1040432131183337622),(1049,139103053611202),(1050,9150593984536427307062),(1051,463924093839401042),(1052,1589819052812451862),(1053,995407130697097394),(1054,963876435813646394),(1055,1008923974476701785),(1056,1139547611231617208),(1057,12617998475),(1058,136905506881720),(1059,1139516821147631770),(1060,103366643826827),(1061,999917878961684627),(1062,122060220686486),(1064,35738154827802),(1065,103366643630131),(1066,292766964349526054),(1067,3383631),(1068,2892111),(1069,252231819058167830),(1070,15503966383),(1071,1139547611231748312),(1072,2744607),(1073,48384350666777),(1074,4966629402),(1075,183625354764368),(1076,183625354846295),(1077,1044962120432017583),(1078,1040432130981970062),(1079,1134992872366907451),(1080,8486340029205837258813),(1081,8929061886975671803965),(1082,139103389196475),(1083,130857387450534),(1084,1612355193964904486),(1085,35737886392342),(1086,8191029988944757440598),(1087,8781492448984833335435),(1088,1035930179346415643),(1089,842274297670213779),(1090,3481969),(1091,1121502422705299632),(1092,1441187618644942865),(1093,122059347935315),(1094,968389932053258440),(1095,103366643761203),(1096,103366642786347),(1097,12550873242),(1098,226503757889592),(1099,170977212579878),(1100,2028448957264014187361744988487686),(1101,133053792886848),(1102,1693488165703065656),(1103,13872496542762679066649),(1104,292766964349526058),(1105,12282282134),(1106,3547158),(1107,13872496542762075086873),(1108,13208332681418425950255),(1109,130857051578507),(1110,1657381843986931729),(1111,1693419987257720888),(1112,102816619511965),(1113,9335119975917305544858),(1114,9335052415876587913410),(1115,999917328333758611),(1116,544965794837250073),(1117,9335115475067665465499),(1118,139102986404019),(1119,139102986403957),(1120,999920077649698963),(1121,16980476124),(1122,1121520017039089872),(1123,139102986403949),(1124,76472675094915275238678576),(1125,14899765402),(1126,1139544860908855483),(1127,202326045761616),(1128,9150449786876590481433),(1129,47832514355250),(1130,3449191),(1131,15101173914),(1132,1013431426757615810),(1133,1117026313754443974),(1134,5030592245946530158944270576828599),(1135,8191349782456284315798),(1136,1013429227600052418),(1137,139104932790456),(1138,1040449725516693654),(1139,1121520016837673154),(1140,16712007896),(1141,123709890822338),(1142,13872496542762007986201),(1143,133050571661328),(1144,136903694032953),(1145,123617277192009961460531234),(1146,96218408665227),(1147,122059885076619),(1148,233649442512938),(1149,684627416971264024),(1150,2250768520160596934678),(1151,2028404386284037923464322595741730),(1152,1094477526070509718),(1153,136905573728361),(1154,1094477526070542490),(1155,139104060407869),(1156,999920078119674058),(1157,1121515617918664857),(1158,3023201),(1159,61147003124509605997392493151005507650),(1160,1094496769738989718),(1161,139103120760986),(1162,1585320401323089945),(1163,139104597319868),(1164,999917328870744214),(1165,233653469315120),(1166,396364601467551766),(1167,157786428899416),(1168,9335174031210750476482),(1169,157236001456153),(1170,1094498968359362743),(1171,101167351906451),(1172,134156727935186),(1173,30790016974870),(1174,136905573990589),(1175,1441220604597829661),(1176,102816283861146),(1177,3579064714900986707990),(1178,71939609680746622754275463),(1179,1013429226861772953),(1180,16443203754),(1181,53332219740177),(1182,157234122432534),(1183,436896997308579865),(1184,30790016974873),(1185,139104194674893),(1186,193522167455817),(1187,136905506963639),(1188,130857051701387),(1189,130855441088611),(1190,29319698144468883112124441),(1191,53332219740182),(1192,1292563883072307222),(1193,138554438860970),(1194,1094477526070411403),(1195,2809878),(1196,66526292623385),(1197,1121530463943065810),(1198,911200341774165260861761716313),(1199,202317388120161),(1200,396364600662245398),(1201,122408351372412926619615298),(1202,1139547611298758872),(1203,101167352135815),(1204,53332488618058),(1205,1121530462735163576),(1206,19194404886),(1207,123314123386402266510065730),(1208,3514711),(1209,139104530301116),(1210,1121523865061171353),(1211,4612122915974116999197),(1212,999917878962176135),(1213,1616840650576674838),(1214,1089988771796639923),(1215,9150657044280013029574),(1216,16309346514),(1217,69521425955105635693035714),(1218,23623114844),(1219,202317388062768),(1220,122060556165259),(1221,4966268945),(1222,1035929081647349934),(1223,193520556802065),(1224,1441220604597854264),(1225,12550856861),(1226,59380608016472),(1227,5369282586),(1228,157236001693722),(1229,53332220239897),(1230,106115490054193),(1231,1139540462862344379),(1232,1139540462862344349),(1233,226505905635416),(1234,53332220182598),(1235,136905506832567),(1236,463924093839401040),(1237,544992186270933072),(1238,8818566106408933826770),(1239,873796744135131270),(1240,599230082293228958457462407307),(1241,193528878342224),(1242,1139543761531543739),(1243,468427693466714160),(1244,139104932921527),(1245,1396163716999209010),(1246,139104932823227),(1247,1892567),(1248,8523395679382683443335),(1249,842273746773524627),(1250,36573585108045337282691094),(1251,130857051963501),(1252,1139532765811146906),(1253,999917878962077719),(1254,1360143716006092842),(1255,71938244396500788295458962),(1256,931027632943218496799532130360),(1257,103674724075314193145274424),(1258,1892574),(1259,1504258906900848657),(1260,1010195645752699359689353789506),(1261,9335061413179365482648),(1262,139104597278905),(1263,134702792401050),(1264,1441253593973268509),(1265,122060556288027),(1266,1949911),(1267,133606502359242),(1268,136905506881719),(1269,139104530219186),(1270,1000292125438272186907646771229),(1271,23623114840),(1272,8523395679932774531207),(1273,4464548965583463874585),(1274,103366643867802),(1275,1094492920508293259),(1276,8966117537701804040345),(1277,846844682865367743344960528406),(1278,21542658103),(1279,133056746307754),(1280,16242204894),(1281,1071983720075436198),(1282,139104597278907),(1283,1139516821147566234),(1284,2343067),(1285,139104932954299),(1286,102816351076506),(1287,29319845722916825340444701),(1288,202325776531504),(1289,133605830926514),(1290,2343063),(1291,139104597409985),(1292,1585335794821431325),(1293,22415155270),(1294,12550750362),(1295,8191327264457543041159),(1296,1013412180471005208),(1297,23690141751),(1298,1134986279256858705),(1299,116009685147786),(1300,157233853972505),(1301,103366643630219),(1302,4612122915974116933661),(1303,1121530462130856089),(1304,1094478076094898330),(1305,9150404751430072582169),(1306,102816284008602),(1307,1094505566838538410),(1308,102266796220470),(1309,1441220604597764125),(1310,176474837868586),(1311,139100771664029),(1312,133605831155925),(1313,103366643802266),(1315,133606166700245),(1316,122060556288147),(1317,133603280773290),(1318,6510280778),(1319,130857051988138),(1320,8966158070648139251906),(1321,73450582312183234219262006),(1322,136905506963643),(1323,103366643761299),(1324,1950102622337900556),(1325,9335052415876453646490),(1326,436899747296108599),(1327,136904634466504),(1328,238055474987055),(1329,292766964819116057),(1330,8486502191231237513350),(1331,133605831139506),(1332,16309305559),(1333,2028404386888058061867123749240838),(1334,1040432681274695830),(1335,106115422830746),(1336,8781668103664690380938),(1338,1035928531287326854),(1339,837748699420827695),(1340,1049460773398061206),(1342,1017935575335125146),(1343,851216066922537002),(1344,1089992620221554834),(1345,8486511180284925698087),(1347,22415155274),(1348,4697833489),(1349,138551350526011),(1350,138548129259536),(1351,202317119627312),(1352,202317119225873),(1354,35737886384150),(1355,56630755123225),(1356,1540279456911474743),(1357,138553498271803),(1358,138553499009120),(1359,183625354764362),(1360,11031450212346624032774),(1361,8929021365024385925136),(1362,71938244450550581296488618),(1363,1040432681274515591),(1364,1094505566838505638),(1365,1035945574924869696),(1366,1094505566905884838),(1367,12550873258),(1368,1071983720075149383),(1369,184174707933264),(1370,1818799),(1371,73450730043779953600913542),(1372,127558852591782),(1373,1013429227599970458),(1374,1139547611231781052),(1375,1035927975692394550),(1376,1071980969685639343),(1377,9002956969457071571008),(1378,67103352950441142543122578),(1382,122060555919499),(1383,16443203723),(1384,1657391190574424112),(1385,13577348633185682464815),(1386,1139516821147680944),(1387,914332989407846546),(1389,999920077649698973),(1390,16644907225),(1391,133606166700233),(1392,11843949209387860099120),(1393,9150422813659485626426),(1394,9150404799260976144438),(1395,1121523865061171383),(1396,702640713217220636),(1397,1117015867252736089),(1398,106115490046128),(1399,233653200617489),(1400,70428415494743934782554306),(1401,8929233021562488823895),(1402,75264635295540715751743671),(1403,8560298174177856389209),(1404,58639839069350577686372486),(1405,16443203759),(1406,1612345848116207654),(1407,1135033558256771143),(1408,1044962119425318983),(1409,1135043460975263849),(1410,1071986468854382766),(1411,9003105614086855344295),(1412,136904768463032),(1413,123154966773841),(1414,1117025763930816617),(1415,819740354534367366),(1416,123709823729818),(1417,968375087236792473),(1418,15973753047),(1419,103366643826731),(1420,133050571571281),(1421,9150548930945954291766),(1422,1693419988130259000),(1423,873801694353686703),(1424,1094496769738989703),(1425,15089733908563463725062),(1426,999920077112828061),(1428,8781438402490166026375),(1429,842270998262898835),(1430,842274297670353043),(1431,896317493198766215),(1432,1094477526137757831),(1433,102816686727318),(1434,842274297670328455),(1435,4464634536726706454545),(1436,8781474434036232470663),(1437,124258371362986),(1438,968375087236792467),(1439,1040432681274720431),(1440,71938244446040934288015515),(1441,1612345298024849446),(1442,139100771729562),(1443,2028481147029360245764336109436945),(1444,47688082829930886817183189633950040081),(1445,101167352037523),(1446,1139547611231748280),(1447,837749804301860979),(1448,1089973374204067974),(1449,1139516821147631786),(1450,1139544861982597307),(1451,133056342835259),(1452,133056343523430),(1453,117657945169943),(1454,963872585039691799),(1455,117659959230487),(1456,8486186851289478258711),(1457,463901001410535446),(1458,9150620988537844391975),(1459,133605092442262),(1460,6510313494),(1461,1396163716999208998),(1463,4464575984982204735513),(1464,175926223011887),(1465,139104530170013),(1466,16913375373),(1467,1121502422369714342),(1468,1103505068974784608),(1469,134703195054263),(1471,133055940132923),(1472,133055940370528),(1473,138554707279968),(1474,292764765258956817),(1475,1008928918520389655),(1476,1990851),(1477,1099011913835569335),(1478,14351864157160289263626),(1479,133055269281878),(1481,139100771704989),(1483,133055268962363),(1485,138554707198038),(1486,123315045737123898500644930),(1487,123617129618052973334986786),(1488,1445724206372880432),(1489,138552827920470),(1490,1071953480082636939),(1492,233649375363110),(1493,7895909093815544946774),(1494,963856642188509270),(1495,963856087936098331),(1496,202317119365137),(1497,1396207697397170198),(1498,963876433397809238),(1500,136905506881729),(1502,19193618461),(1505,3383322),(1506,2629658),(1508,53332488175633),(1509,28790497372),(1510,227053110976534),(1511,274752016621166614),(1512,133055269781590),(1513,53332488175638),(1514,16980345011),(1515,139104933011687),(1517,9335174031209475358873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575554,get4 s2575554 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575554 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9459889550029 0x1f56289874c8b7b 0x59c3a888830b7a 0x38c00a45bd820e) (w 0x16f43ea87251662 0x220c08381670ea2 0x144c1a28ac282cf 0x94c04981ed06f2)) (q (w 0x226a2dec70f0412 0x18ec2de47d783b2 0x18243d787d70412 0xe6c21685ff1042) (w 0x1c34387869707f6 0x41c077816782ce 0x1f3c34940ef81b6 0x83c1cd8977037a))) (q (q (w 0x8a418241bd8452 0x32c44941bd837a 0xe6c10780a3138a 0x8a437445bd8e1e) (w 0x1b9a0dec1bd0b7a 0x1d8411485bd8f9e 0x1d44352892f0b76 0x3bc10781bd0e1a)) (q (w 0xa1a06dc0db020e 0x70c129825b13fa 0x1b7c2bb80df11a6 0x169449840ef8e0a) (w 0x36c39e80ef01be 0x15dc0bd40ef8242 0x1cf4382869d0dbe 0x2a40b6801482f7)))) (q (q (q (w 0x220c38b82590412 0x8a439e85a5037b 0x2a407188008c77 0x1cf42d288830412) (w 0x41c0bd863b0452 0x197a06dc0db01de 0xa741be40ef865e 0x48c0ff417b8532)) (q (w 0x5a401f463b824e 0x226e0d488a0909f 0x57432f8169007e 0xfa4e2c7cf1263) (w 0x19a633481690352 0xd240028417109d 0xb644b185a30bce 0xdec21883f707e6))) (q (q (w 0x28c0bd842d1532 0x10ba002c2890cd2 0x213a16cc52f0956 0x18ec2a944ab833e) (w 0x137c16c8b9d0956 0x141c883990a1a 0xa2414381550cd2 0x206c2dd85ff02f6)) (q (w 0x15cc3b086530aaa 0x24c405189c50ae2 0x964129825b0a26 0x12ae1ac83ec800b) (w 0x3e4286804d078a 0x23c0e981e503a2 0x16002837304e6 0x1363b083911345))))) (q (q (q (q (w 0x1606d81070009 0x23e10881b30515 0x2662002c0df0009 0x120d9c0a312a2) (w 0x9aa002c0db046e 0x11a45d8426b8b6e 0x10c41c8850f0a5f 0x15d43b088850bfe)) (q (w 0x19c406d8a250f9e 0x8dc00286e9020e 0x2652002c99301b6 0xe4423489ff0932) (w 0x22a22dbc50d0a16 0x24e42db463b8582 0xa241c983028b6f 0x194c2dd856d125e))) (q (q (w 0x15c43b0803f0652 0x28c4cc81690ff2 0x1adc3a083fb04d2 0x144c35186e50e3e) (w 0xf8c1f0836f0b6e 0x1406580db09f6 0x15b60d5803e8607 0x253a2dbc5d10b95)) (q (w 0x622334c50d0722 0x5a401f884f8356 0x2014334893902ba 0x1ba405189990aea) (w 0x8dc06580db0606 0xe442fa430381b6 0x13b41b7850d068a 0x15d414188f88cd3)))) (q (q (q (w 0xfc081892b0507 0x96c12a815d02d2 0x143426f82d89263 0x17fc144842d0722) (w 0x15c43b086530b76 0x15c6051866885b3 0xfc329c1691439 0x9a416c87ce92a3)) (q (w 0x15c62b885130d46 0x11da4b1c1691651 0x14342858443079a 0x1a8c4e2c4ed14aa) (w 0x142b883fb0a26 0xb64081457181b6 0x144c4e286e493fb 0x36c11b80db0ae2))) (q (q (w 0x24ac14187ce8ae3 0x214c49842838146 0x1343e7485384b6 0x24c60f2804d8a1a) (w 0x24c412981ed0099 0xe641948932809b 0x105c3f44399857a 0x6ca498c169007e)) (q (w 0x94c09681c30422 0x271612d826501da 0xfb415182f91215 0x74428683c506b2) (w 0x9621e2c1d303ca 0x17444e283c51262 0x1341fa83f90732 0x1aec3a2872706e6)))))) (q (q (q (q (q (w 0x1ba411b80a30d4e 0x36c00283030ae2 0x82406289e88607 0x14321e2c23103b2) (w 0x94c10481ed018a 0x2cc431743ed8462 0xfec16c45718d46 0x72c104809301fe)) (q (w 0x32c071857104d2 0x15c628982311106 0x15c4498c1cb07d9 0x2a407187fc8ae3) (w 0x15c411888830412 0x1ff45538444938b 0x93c07183e3092e 0x8c444189c503b2))) (q (q (w 0x1418189310ae2 0x288c217400581b6 0x110c52a4303865e 0x15d43fa88670e12) (w 0x144c385832f0f9e 0x1b5c38781070cc6 0x24c61f0836e8ae3 0x144c38582370cd1)) (q (w 0x15c434b83fb0146 0x1438780db0dae 0x143456787fe8ae3 0x220c10480c50152) (w 0x1c3c06d87d70462 0x2eca002c0050ae2 0x6a43f445718aaa 0x6540e18bb28cd3)))) (q (q (q (w 0xfc2aa816904b2 0x1fa43348573033a 0x48406f88530f9e 0x1b7c3828667170e) (w 0x6ac3f447d7800a 0x2716051826910a7 0x1cf428981d30e71 0x288c49882589447)) (q (w 0x1ce44e2803f02d2 0x1f5c083869d0a26 0x1cf438280db0dbe 0x2cc440047d7800a) (w 0x16940de873901c6 0x220c002873d0a26 0x163eb80db0462 0x19ba06dc5710ae5))) (q (q (w 0x6f64c7842d0736 0x15c63528ae90f09 0xfec3a88a250f09 0x2ac20dec1bd0ae2) (w 0x1a8418f85718886 0x26141fd8ae90d46 0x17fc0ff812f0272 0x15d43b085550fea)) (q (w 0x1f5e05187cf0ae6 0x1f5c498c1d30dc9 0xbcc51b47d78386 0x219c0b4831d0dc6) (w 0x215c3e780ef0dca 0x271630485ff0f5e 0x26141fd81d30d45 0x144c3eb803f138a))))) (q (q (q (q (w 0x740d6813e8faf 0x219c18f81510586 0x15943fa85ff03fe 0x1d842b1858d0aaa) (w 0xfe42e985730aea 0xe643e788d307ea 0x19c451280a30606 0x1c9c3a286a70dd2)) (q (w 0x7605d81c30fae 0x1f3c3b085ff1309 0x163613682528ac7 0x1ebc08087d78196) (w 0x158c077842f0c12 0x1ba4181867081df 0x10c41c888448ac7 0x1a8c3e787610bfe))) (q (q (w 0x144c1fd869315d2 0x5f40db8552938b 0x25d4234895f096e 0x22142ff84310722) (w 0x1f3c2e985750ec2 0xfd41fc80a30732 0x1a9c3748671144a 0x271439387450d76)) (q (w 0x44c084801d01de 0x1f3c498401d8472 0x1f3c37440ef8a26 0x197c3eb893a836f) (w 0x6dc07787cf106a 0xdcc0de86090f5e 0x760898109003a 0x1f5e00280ef8396)))) (q (q (q (w 0x25d63fe85130c4d 0x2a42668845159e 0x220c3eb8209018a 0x1f5e002801d045a) (w 0x24c4e2c78f0379 0x1f5c0e58a458412 0x7411681130212 0xd144c047d7800a)) (q (w 0x110c23382bb06fa 0x29ce585886694ab 0x29cc39b8a551701 0x206c3fa81ff025e) (w 0x1f3c2b985750aaa 0x70c36f80a30e7a 0xbcc0ae894a94ab 0xb0454f818d08b2))) (q (q (w 0xf842c6494b8272 0x29cc39b844309ba 0x2e043e785750fea 0x1f5c52a86df0e7a) (w 0x1cf22c6c0050226 0x9b44244a558b4a 0x220c10480a91002 0x1f5c2c68a55045a)) (q (w 0xc0c3724005800a 0x16361f8851303a6 0x163428981d30cd9 0x158e00283f10ac6) (w 0x28c1cd82150b4d 0x163638786e90ea2 0x74c351826913f9 0x169e051851307e2))))))) (q (q (q (q (q (q (w 0x144c2d381d30e15 0x158c08385131262 0x13437445a7800a 0xf5c1f885a7009b) (w 0x138401f45a7800a 0x1d322b5c3050ad6 0x16342b5851303a6 0xfc42b181070b4e)) (q (w 0x94a2b1c1c3000a 0x297207bc0f701e6 0xe4402685ad07e2 0xf4c1f8836f0a1a) (w 0x158c1eb825303da 0x15ac3ea404d800a 0x138419a803e8ad7 0x134182856b0ea2))) (q (q (w 0xf5c12981ed09b2 0x142b180f707a6 0xc161eb8892809b 0x72c026c005009a) (w 0x13863ea8750866b 0x4841eb83ed02cd 0x1419a80f7060a 0x3be077804d809a)) (q (w 0x31452281ed0a19 0xf5c077820904a6 0x424089801d045a 0x288c00ec005009a) (w 0x7b426c8b80809b 0x1341e983d704a6 0x16002801d0e7a 0x7610980991025)))) (q (q (q (w 0xdac026c2ef079d 0x40a077c50d0a16 0x28cc33c40f796be 0x234433e41678f42) (w 0x144c34743358f42 0x158e289868a87db 0x1a3a2b5c0970205 0x13dc302458d8ac6)) (q (w 0x4b6132812c8b4f 0x6ac3df89ed0511 0x61410788888b5b 0x822302c1a90b8a) (w 0xb043b347a18452 0x20ac196860d0146 0xa8400880130292 0x169c48582a7001a))) (q (q (w 0x462a080050942 0x4e26a82a71215 0x150400280111415 0x1d9e44289868023) (w 0x1f560d582890b82 0x1c5c250890b0b4d 0x442a080051416 0x6ac19688c88023)) (q (w 0x26f40b185a68faf 0x19bc10a865e82c7 0x37c4ef853a9027 0x15d2468c40f04ee) (w 0x6ac196891b9236 0xe6c3eb45bd8b7a 0x2b843df493187ae 0x6224efc1ab065a))))) (q (q (q (q (w 0x6ac19687c70f02 0x1f5a4f6c25502ba 0xe6c49889ed0a6a 0x16f601f84990b7a) (w 0x2da43f483f1120d 0x1f5e37380a30356 0xcb43bf83f11191 0x24c44f6825b0356)) (q (w 0xfc2de87d70736 0x1d842ff89ee8b7b 0x1b5c3e7839b0faf 0x2a522dec5bd0e1a) (w 0x1c1436f85770146 0x150400280110b7a 0x6ac4c34011807e 0x16f40c286328b7b))) (q (q (w 0xbec24948c98356 0x14f424c88c8920f 0x232601f89f507ae 0x23242a082750009) (w 0x259a464c541000a 0x210c3ff89318396 0x1446482751106 0x7c2421c0110a82)) (q (w 0x72c5bc82090186 0x14008884304ea 0x1600882290a82 0x462de890d1309) (w 0x210e4c2890d12bd 0x1fc619687f11309 0x1efa464c4250e55 0x62a3f7c9850fde)))) (q (q (q (w 0x156c3d78889086a 0x57a21ac1a90b8a 0x10c418083f305b6 0x182418e831f085e) (w 0x199419784350bca 0x1cb438186dd0e6a 0x1405d84250e22 0x14464803f09f6)) (q (w 0x14342768b8e82bf 0xe440d58a2c85b7 0x1a6c11b873505b6 0x41c46484250e06) (w 0x57e01f800502be 0x2e7444d80490aa1 0xc744a2842f0a4e 0x1794304809b013e))) (q (q (w 0x20bc21a832f170a 0x1b7439a86650e66 0x1cb4359872b0e06 0x226216dc4250e22) (w 0x334067809f064a 0x1fb40808103085e 0x170c1d183a70ec2 0x24bc1fd89770b76)) (q (w 0x1cd4399882f0d36 0x1cb435987030dba 0x41c46484250e22 0xfc002815f05b6) (w 0x87c0b9826a82bf 0x156c44482890312 0x234409041738b8a 0x16ea1f9c15f05b7)))))) (q (q (q (q (q (w 0x1c4c0b144358b2e 0x165e2ad818a82c7 0x10bc5b4860903ee 0x126448d41f7865a) (w 0xfc4076853d0202 0x277c570828903ee 0x58a0fbc1ab065a 0x10d41454899884a)) (q (w 0x232619289d8886b 0x2514217842d1646 0x170c3b087ed0202 0x7dc36e490d8b76) (w 0xfd42e94987807e 0x232421649d987f2 0x2c8c4ec88c9885e 0x40c0808945013e))) (q (q (w 0x16ec2e187610fda 0x1a6c4c3825b050e 0x1c0c36e8733105e 0x1c4439686b30e56) (w 0xfcc0838899084a 0x2e3a0afc00502be 0x140b18735078a 0x226a0b1c42502be)) (q (w 0x95410f815d11e6 0x2e7413981a9086a 0x18143048945085e 0x1acc396871101be) (w 0x1c0c090872b065e 0x298410542738cca 0xb6c39a43c58c12 0x58c399815f04e6)))) (q (q (q (w 0x2322139c005007e 0x6142a98609128a 0x99421a820f043e 0x7c0c5418584b6) (w 0x1fa42dd890d0f02 0x1c442b681850512 0x41c34d86b30e5a 0x25144ec4185807e)) (q (w 0x87c3b085530bfe 0x99407684350202 0x15444ec42db84b6 0x251403c80cf003e) (w 0x1e043f681010316 0x1fa42dd85c30ec2 0x6140d582db0512 0x1ccc13981070d36))) (q (q (w 0x1cb4359872b0e06 0x1401f815f0e22 0x6a40b9400582c6 0x58e0e587a082bf) (w 0x19a2002c4250009 0x143a0b9c2610146 0x5cc3794185841e 0x5ce39e86df0cce)) (q (w 0x9ce2ba823f11f1 0x6ba16dc5150de5 0x1bf4051832f0732 0x1ab437686f50cc2) (w 0x8fc33441af8daa 0x145440286710b6a 0xfce05187cf0aea 0xfcc21ac5150dd1))))) (q (q (q (q (w 0x5ce0118173035e 0x1f3c19781a91691 0x1ab437686f50cc2 0x19a20d7c6d50de6) (w 0x19aa1f9c1a90b66 0xfcc336894b17ae 0x145c46a88050fea 0x28c3e785730aea)) (q (w 0x12643ea45b38a82 0x1b940e3835b04b6 0xd6e20785b30a2e 0x6bc1ad85b30dbd) (w 0xfc0b980230242 0x1fdc4334173800a 0x16ec4f0435b8272 0x9a4081876105b2))) (q (q (w 0x1bf434a80a307f6 0x28c42942d98daa 0xb6421a886f0b67 0x7de12d81f685b3) (w 0x10b4217839312dd 0x67c0d2855313b2 0x1d842ff81f70fd2 0x1a5405187cf0732)) (q (w 0x1b5435686ed0dea 0x8fc11e828283ef 0x28c141c853047b 0x1d842dd8b70886b) (w 0x344302c1010b6b 0x7dc21a869304be 0x7de083803f05b2 0x1bcc34e825f0b65)))) (q (q (q (w 0x41c01f81f70dbe 0x5ce002802302e6 0xfcc337823d0bf1 0x15d43b088050b76) (w 0x226a0fbc0a30f9e 0x20d449d82470482 0x6bc0fb86df0cbe 0x5cc002803f0046)) (q (w 0x7de03e8648835f 0x1dd440d85031532 0x234c2b9819f034a 0xe6c10a87cf10f6) (w 0x28c14180a30df6 0x2f3c5e68894847b 0x8f42bb86f311a6 0x154c4ec423d8146))) (q (q (w 0xa24216821f033e 0x1d842dd85ff050e 0x97c068879b0202 0x1b5437388350d26) (w 0x1b8435586d90dbe 0x6bc0838023047a 0x5ce002803f02e6 0x6be5eb894b0e11)) (q (w 0x1c2c46a88050fea 0x145c2b985750e1e 0x1b5c2a087cf0a2a 0x1c341cd880e847b) (w 0x1bac36b803f047a 0x5cc38280230cc6 0x6bc385423d800a 0x150428a85170e1e)))))))) (q (q (q (q (q (q (q (w 0x1fd4402857311aa 0x1b5c06889990aea 0x1c341cd894e835f 0x1a5c06880a3035e) (w 0x1bac11e81070dae 0x8c01f81730e0a 0x27a437c4173800a 0xf1421841af8a26)) (q (w 0x1bf211ec391018a 0x8c411e81af0b4e 0x19840b9832f0352 0x59211ec005007e) (w 0x63408080451542 0x1824097855b0f5e 0x82c050809d033e 0x3144fe8a2d085a))) (q (q (w 0xfec13481af0722 0xfc37686ad0462 0xa0e1c885a6835f 0x10c4216832913b1) (w 0xb662ac87ed0702 0x62c13281510449 0x167c2e182890516 0xa0c16c81ab0703)) (q (w 0x7cc05d81af0dfa 0x1bd437686ad09f6 0x8f401f81070d2a 0x6be0b980050046) (w 0x19c411ec241168d 0x98439387450d76 0x2a32130c23102f2 0x5e2130c2610352)))) (q (q (q (w 0x98408381ab10de 0x8f2130c03f0462 0x19b435b871f0e82 0x5e428b825b038e) (w 0x8c4090840f0be2 0x5cc0d78261007e 0x4a11ec0050046 0x210427483d30816)) (q (w 0x145c12d8873038e 0x822009c23102f2 0x6ac0094283839e 0xfc130823d020e) (w 0x6bc0b980050046 0x96c20e87388027 0x4840d481790a2e 0x5e20d7c7170cce))) (q (q (w 0x41c34e825f0356 0xfc28a873d035e 0x4c37981730462 0x91c5e14013800a) (w 0x5e614488a10b76 0x62c081820f0da5 0x17142ad87af1112 0x198419784310c12)) (q (w 0x6be5168695020e 0x41c34a83fb0939 0x1ab40d781a90cc2 0x6be1cd86f50dda) (w 0x39c218815f0c11 0x1ab43308121065e 0x1e3c21641218dea 0x82c4ec809302bf))))) (q (q (q (q (w 0x83c10f812f0aa6 0xa24145818b04ca 0x10b42268608843f 0x69420b855313b2) (w 0x170c2cf821f033e 0x484083869505b2 0x1bd41cd879b035e 0x8c37d86ad0dda)) (q (w 0x6be12081008243 0x5e60d5817904e6 0x5cc002803f0242 0x1f4c0c440138026) (w 0x4c0bc86f28243 0x2102009c005007e 0x145c387870b17b6 0x1c040b982310a2a))) (q (q (w 0x5ce00280130dd6 0xc7c09785710e11 0x156c42b818d13ae 0x145c30485ff0e16) (w 0xcbc49d8431048e 0x40210fc39b0a82 0x986068823d8fae 0x87c33181070d2e)) (q (w 0xfc0b9870d0736 0x4c37587050046 0x83c1054005800a 0x4e0c5828b025e) (w 0x152a002c4250009 0x11820abc54502ae 0x143a0b9c2a70542 0x87e1c884291422)))) (q (q (q (w 0x2632139c5270c7d 0x72c5a242d98396 0xfce4778670878b 0x1fa220bc89703fd) (w 0x8dc422441d8126 0x10d642b88668853 0x18a2226c13915f9 0x127623584b7086a)) (q (w 0x70c0ff4545865a 0x16ce276850a8ae3 0x1baa2b8c57104a1 0x1454375463f8a2e) (w 0x1bdc58e86fa8c93 0x1e6e0f08a128da7 0xa1627882850a75 0x1cd434d83fb16d1))) (q (q (w 0x1a723e9c093015a 0xc0a3fbc109177a 0x198434a86fd07f6 0x15d409c8ba8901f) (w 0x265c2218afe908b 0x1a9c3a780d10f36 0x214e28a8517144a 0x214c407c80f0da9)) (q (w 0x12429c4250042 0x44c0df4889827a 0x22264448005112b 0x4c41cd861f096d) (w 0x1f8c3cf8997110a 0x3441fa83f90aea 0x1a9c0db80a30606 0xcb428a8a8d0dd2)))))) (q (q (q (q (q (w 0x6742128021101e 0x4244448853052a 0x86002803f0226 0x126455c84690965) (w 0x4e415d84930e6e 0x265c179815d025e 0x2c2c4c581890316 0x15d444288050eaa)) (q (w 0x1a7433387f701a2 0x44c01086df0de6 0x1401f85410212 0x145c28a874e8043) (w 0x1bf428986f8836f 0x8cc0104303836e 0x3444c54021800a 0x12ce28a86710d4e))) (q (q (w 0x9b43aac8950529 0x141198021000a 0x1f4c26689c48043 0x7841048093018a) (w 0x44c084822d03da 0x1984068865a8fef 0x9ec3fb480f835a 0x9ec54e80050042)) (q (w 0x2ebc37847f7800a 0x1fb408081bd10a7 0x1fdc3aa48898ab2 0x1d560028021045a) (w 0x24c09787e30b61 0x82410389671092 0xa540ce81cb0b63 0x8b43aa888304da)))) (q (q (q (w 0x14ea002c0050042 0x1d5627b802181de 0x98633982610cf5 0x9823fbc8530201) (w 0x1dbc2d848499336 0xa540ce81cb0412 0x16c44248bd08b63 0x14575827b050a)) (q (w 0x1d5244bc4270306 0x60c002889704f6 0x1d562128227084e 0x14ec26f832d0f11) (w 0x266c399489784fa 0x225c2138aeb0d1a 0x109c0c1800515d6 0xeac37d4897881e))) (q (q (w 0x8bc21288969133 0x62a44bc755041e 0x1f2e2ad87af0f96 0x43444dc183037d) (w 0x225c464c27d052a 0x11ac40347558eaa 0x1ebc2b480be900f 0x15ac2128702817f)) (q (w 0x79c0f486be912f 0xeac471870c91df 0x1d842ff89ef0722 0x143aa867d112e) (w 0x225e47784270306 0x47a477c22b11c5 0x60c0028755112e 0x11ac3844755884e))))) (q (q (q (q (w 0x1a3c1d58750912f 0x226644c867a91e7 0x2baa47cc56b0d1d 0x1fda486c427084a) (w 0x2eac39a494b884a 0x1ebc4a5494f884a 0x252e4a7842d0c12 0x23e428a856b0cf5)) (q (w 0x24f247cc6090f5e 0x23e44a5496f812e 0x109c0c18005121a 0x27161fd86a4930f) (w 0x275e0ce87cb0c11 0x277e19784250cc9 0xcbc4f0c5150cc1 0x10c4512810d13db))) (q (q (w 0x109c0c18005121a 0x87c21749f5821a 0x1f2c4ef86330862 0x27b4512421f833a) (w 0x11a454749df8862 0x1f2c31989df15ee 0x6742138183000a 0x275c4fa821f06e6)) (q (w 0x87e1138295021a 0x19ec3e5c5170d15 0xe441ce89e913bf 0x109c0c180051092) (w 0x141b9884915d6 0x2612424c4270306 0x87c4eb8849129e 0x16c210fc227052a)))) (q (q (q (w 0x1cd210fc21f0306 0x1d422d8c68f073a 0x89c10f4849938a 0xadc2518b04843f) (w 0x11742398383079e 0x8244c684cd0a16 0x15040f081ed0b52 0x87c2138183000a)) (q (w 0x1bf41fd869488bb 0x2d404384d9036e 0x24344a5842d06e6 0x261c2138183000a) (w 0x7840f6820912ce 0x9b422e821f04f2 0x1bea10fc227043e 0x91c0c6445d8a2a))) (q (q (w 0x1926324870e921b 0x1a5a4a5c755043e 0x15aa4a7c3fb1326 0x1094381839d123e) (w 0x109c0c180050cfa 0x1d5410f870f129e 0xcb43c8421f9296 0x1e4613d81c68eab)) (q (w 0x19042bc845f128d 0x249248fc543045e 0x20c0ee894b8912 0x1e420eec0b50d62) (w 0x27524a7c4e901de 0x266a4c3c281043e 0x110c3dc49c5873a 0x275e11782d88f73))))))) (q (q (q (q (q (q (w 0x2b6c12989c912f9 0xb4a4bec0df081e 0x27b6105838f0066 0xf9c06583f117a5) (w 0x7a426c49f587de 0xcac2ee8a4093fb 0xb4c07282cb07a2 0x8045b3838f0716)) (q (w 0x150c5c489d513fa 0x27540e2420186a2 0x17760c18281043e 0x2e8c11784270401) (w 0x2ec140821f0bba 0x14543944201938a 0x27542bc45dd8dde 0x60c10089fd844e))) (q (q (w 0x19b2100c281043e 0x14543a84a11865e 0x29d2511c6fb1427 0x28ce4518a2d8066) (w 0xb62100c2010605 0x29761138a458306 0x2632100c9870402 0x1cd2530c22f0432)) (q (w 0xd444f64a738a26 0x22f613d88bc94eb 0x27d41f48057135d 0x24c1a8880b131a) (w 0x1d5253dc3f10162 0xa0e1418a858126 0xe2c1c782e507a1 0xa0e113828287a3)))) (q (q (q (w 0x2bac53dca7b16d1 0x87c21381831082 0x89c04983910502 0x210453a8aea951b) (w 0x89c547c391084e 0x261c5468281043e 0xa0e10080bb0506 0x10b41f888bd1319)) (q (w 0x24c08187610bfe 0x165c3044a8d8306 0x2bb41f8819d085a 0x82c09788bd04f6) (w 0x89c2cbca8d0412 0x2a3628b874c917b 0x8bc4714a939132 0x22f41c883ab1526))) (q (q (w 0x261c14182010176 0x1ef424484e68403 0x261c52e428384e2 0x22f61f889888913) (w 0x17fa100c4890401 0x122619684310986 0x1a3a261c10d0ce5 0x80452ec67b0a2a)) (q (w 0x130e26186589527 0x2a4a493c0a5124d 0x203c0c54a998226 0x82c080812f101f) (w 0x1824049855b0f5e 0x2982550c4310eaa 0x22b2530c9870306 0x28b410548ad88d6))))) (q (q (q (q (w 0x1d2a516c0ad071a 0x151628a87510a8a 0x2a82558c1091525 0x22b2550cab1065a) (w 0x2224332872f0c62 0x1f4c105814d1642 0x87c0c18a230736 0x2a4c1c889870502)) (q (w 0xc0c5508ab114c2 0x8b452e46319532 0x2324318c2010c62 0xe4413047d3844e) (w 0x1f4c10086311082 0x2a3c0498a7a9113 0x60c4ea826115d6 0x18c4140821f084e))) (q (q (w 0x1f2c44482010fa6 0x98611382010cf6 0x29d212ec22d04b9 0x20cc3c847cb815a) (w 0x11cc22d84d5054a 0x8b45a684e904ba 0x1ccc1c8831084bb 0xc7c43384310576)) (q (w 0x15d43b087f50bfe 0x27543a4832d0202 0x97437d86a501a2 0x87c2a182610fa6) (w 0x243222dc6310502 0x10c4304878d0ab6 0x24c105812f065a 0x1e46130822d0eaa)))) (q (q (q (w 0x26142ba8885121d 0x1cbc196878d0202 0xe6c42987110e5a 0x146c3c883a3074e) (w 0x18c44c3845b0fa6 0x1f2e11687ca8f23 0x1bdc378832d1355 0xa0410f87cb0f22)) (q (w 0x116e4c3845b04c2 0x1bda3c8c8690e8d 0x1e463c8851710d2 0x4bc089880f0201) (w 0x1ebc08180930416 0x2f423e5c22d0ab6 0x261c3e585e50f22 0x116e3e9826108b6))) (q (q (w 0x116c51683910b2d 0x8b4140821f0306 0x986318898704c2 0x150a22dca8d0df5) (w 0x27f42b1425d84ba 0xa0410f81830d1e 0x275a100c2610402 0x1b2c00a45978306)) (q (w 0x262454088f68c63 0x8b44c38a448f23 0x482100c2610402 0x94c3e5c15d0196) (w 0x2b540ce81cb16a6 0x89c100826104e2 0x19ec1ce86f08403 0xf444d68a4084c3)))))) (q (q (q (q (q (w 0x2c823e9c3511642 0x60c3ac480f884a 0x214e2528a368eb3 0x1dba1d6c5410759) (w 0x12a40fa476f810a 0x1e46007879083eb 0x127a310c4490c41 0x49c47f444b8896)) (q (w 0x222613b897c893f 0x258a456c3dd04a9 0x1e4418148c9894e 0x22ee25088ba8f23) (w 0xc7247fc79112e9 0x6fc576490d865e 0xaec178496384f6 0xd443e982d292fb))) (q (q (w 0x261e1008b828fa7 0x12dc27182230671 0x88e27f85050962 0x218a19cc5170de5) (w 0x144c4ea868f15fe 0x27545868222935b 0x15cc2ba8775110a 0x1a2c0d680970206)) (q (w 0x1c7c3a7866d0d6e 0x88e2708b9b135a 0x88c5cd83a10b19 0x261c08c811709c2) (w 0x9be06f826e8447 0x26b628a85a50de6 0x1bcc3dc82271319 0x60c39e85150b4a)))) (q (q (q (w 0x1bda3dcc2010446 0x14544fe8a2d8582 0x15cc40d837b15fe 0x150c0c184a50206) (w 0x14544fe8b5c946f 0x1a3a520c0970d1e 0x2b8c28a87510742 0x60c5208a3713fa)) (q (w 0x1ee611187b9022e 0x1cd428a89fd0de1 0x88e11181830f72 0x2b523dcc8890239) (w 0x1ee41168889837e 0x1a123dcc2230306 0x44c57589fd952e 0x1cac4ea87370f72))) (q (q (w 0x80439c83390402 0x88c0c189628f73 0x19823dcc7b90232 0x29163368a378a2e) (w 0x1cda530c5170cf5 0x218c3424a7b93aa 0x265a546c72b15d6 0x1f6c585869d01a2)) (q (w 0xb043798a8d0226 0xa043958a7b0506 0x88c3dc85430402 0xf9c0ed8ad68fb7) (w 0xf9c24384dd07d2 0x1d224cbc3450806 0x265c4ac837d0582 0x25c08185731036))))) (q (q (q (q (w 0x3441608a88932f 0x19cc32c86890cf6 0x6b45774997932e 0x1cbc2ba846b14f7) (w 0x265c39986650fee 0x46408b89d50506 0x1ee42a187db0222 0x12944eb42238446)) (q (w 0x1ce428b85430de6 0xa0e10082230306 0x60c39e891f05b5 0x1ee610082230506) (w 0xa0c3dc825d129d 0x88a12ec223045e 0xa0e4ea83030b2e 0xa0c12e811912c5))) (q (q (w 0x1fd443342838306 0x12dc19886608b2f 0x11a41f782f30966 0x239c57a8ae709a2) (w 0x2d400680e511ae 0x4bc5bb820b03b6 0x247c088822f0fc6 0x29040818575110a)) (q (w 0x4641118183022e 0x6b4338400d84ba 0x2e8a259ca770a2a 0x247c08c84b3001a) (w 0x60c111825d0506 0x12ce15284d4801b 0x14dc250847b11ce 0x150c42084e90872)))) (q (q (q (w 0x88c1178283001a 0xcc4433400d84ba 0x5ee0bd87108447 0x976568877b0f15) (w 0x1bca141c1d70029 0xfa268c6f10736 0x360068537956a 0x1cd23bdc4a70921)) (q (w 0x14123dcc73d0736 0x1dd4081806b017a 0x18ac3d78569017e 0x2f61988a910c66) (w 0x1f6e345866d161a 0x1a3c58180bd0ce1 0x1d4205ec7db0a26 0x2f427047db8a26))) (q (q (w 0xfca05ec9870232 0x2f45c18119035a 0x30427f40bd8402 0x15a43ba806b0a02) (w 0xcc454886330c56 0x2f605e803e8183 0x18c21f9c1ad0cd5 0x2e241138b31167a)) (q (w 0x2f600680bd03b2 0x138615082b111b9 0x2f2280c2bb1395 0x261c01f40bd956a) (w 0x2c4c0ec8ab5022e 0x2f600680bd045a 0x1ebc50a45698606 0x2a441a8863313da))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc08c866114ee 0x1bdc235803f0402 0x342b48ab50a2a 0x46439e400d817a) (w 0x19c453d85748ad3 0x1cf406881190202 0x2ad401f82010c57 0x3458186fd0d4e)) (q (w 0x2fc3e8400d817a 0x2a4406086330a3a 0x4643308a770662 0x1bdc33d86f308d6) (w 0x260a05fc20f0a2a 0x3061a880b911c2 0x804006822d017d 0x3605e8ab5007e))) (q (q (w 0x2c0c37e862b0d4d 0x2ad401f8201001a 0x4444d6400d817a 0x2ad4006803f0402) (w 0x2fc088873c817f 0x3455a803f0402 0x1d4405e845c801b 0x2a22006c9d5001a)) (q (w 0xa4c16c40bd81a2 0x2ad4006827115da 0xb665bf86f2817f 0xfc10081bf0232) (w 0x3413d80bf15da 0x2bb2006c227038a 0x2ad400640bf84f6 0x71628b86f6801b)))) (q (q (q (w 0x134228ec5170df5 0xb6422d839b172e 0x18c626886fa8c57 0xf9a006c9d50019) (w 0x63c12847d18806 0xa9427047f7840e 0x72c3fb44e1855a 0xd4417d89f48fef)) (q (w 0x247e02f8ba491bb 0x2bc26c836d07a1 0x76e1aa86cd03b6 0x23ea1aac0af1095) (w 0xf4630687ff16de 0x109c575800d0f22 0xfc45b4494f807e 0x24c04388c112c7))) (q (q (w 0x261e3f689ee9183 0x4bc0c689978b3e 0x9640ae88c1040a 0x253c01f81d701c2) (w 0x1412460c42715d6 0x17143ba87bf112e 0xcb421886090c02 0xc0c460820f007e)) (q (w 0x225e2138aeb001a 0x23fc0eb80e11469 0x240244bc303112e 0x129c0ee88c1829a) (w 0x27ba0eec8970a86 0x774006802311f2 0x128a0eec42715d6 0xbec0b689ff14fa))))) (q (q (q (q (w 0x20a244bc44501c6 0xf42414c1d7015e 0x23ca47cc03f112e 0x20a447c83ab0ac6) (w 0x158e55a81dd001a 0x23ea47cc6cb07a1 0xfc47c83ab0d96 0x158c2a184a703b6)) (q (w 0x158e0ee800d084e 0x1f4c17d809313e9 0x27941a881db07a2 0x774181800d084e) (w 0x76e55a8563007e 0x76c44c851511e5 0x5344e141db8ac6 0x225c4ba40a5814a))) (q (q (w 0x77655a81db014a 0x147e290851f0efd 0x2943658b890029 0x76c0ee8543094e) (w 0x1dfa2b1c30303bb 0x1bdc12e85250a46 0x8a28fc5150a3e 0x1bf400680ad0a8a)) (q (w 0x151453a80228fa7 0x1ddc10787d3001a 0x6ac28f874b0dfa 0x158c006803f0c92) (w 0x147e55a81dd03b6 0xe441cd89f90045 0x76c0ee85630a3e 0xbec4d841db801a)))) (q (q (q (w 0x24c45e8b6883bb 0x2714381451f8ffe 0x147e33e851f015e 0x262417d88b313fd) (w 0x147c3ff88c102da 0x1c0a2a2c7ff01c6 0x1c2c2a288290912 0x1c24235851f1182)) (q (w 0xf1228fc67d0756 0x147c05287ff01c6 0x1f1a052c1db001a 0x147e0d5832d0d8a) (w 0x22f43bf45458126 0x96c51545638356 0x158e052803f0ac6 0xf440eb89db04a5))) (q (q (w 0x76c213800d0ac6 0x3841e84649807e 0xfc006864901c6 0xc7c42b87c687a3) (w 0xe3415d81ab065a 0x15141c8842715d6 0xf46052803f07a2 0x964129815d14fd)) (q (w 0x255400781dc8a8b 0x1926141825283bb 0xa243bbc9870b85 0x158c465864904b6) (w 0x158e01f80a50356 0xd8c2e8464981c6 0x17fc3c585ad085a 0xccc19b87750b76)))))) (q (q (q (q (q (w 0x3fc3cf85730ec2 0x21f424486268667 0x11ac19980931182 0x182c2dc85fd0c5e) (w 0x192407080df0c1a 0xfc05285630196 0xcce1e281da814b 0x21f219bc0ad0b01)) (q (w 0xccc071833701c2 0x2961e880a50736 0x1d52199c76d0511 0x24c33e83638756) (w 0x24c01f800d0a3e 0xd141f885f4878b 0xe6c17d83ef07d6 0x24c1e280ad0046))) (q (q (w 0x1efa1e2c0a5001a 0x3443c643d18b8a 0xfc4207842d0d2e 0x1c2a244c2fb07d6) (w 0x8c5b3851f8a2e 0x122637584890736 0x11ac0d5832d136d 0x1606519838c8ac7)) (q (w 0x158c1c8839b0046 0x21c43bf45ad807e 0x29322dcc3f1081e 0x16e41f585f585e6) (w 0xd445ab460b8356 0xe441cd80230716 0x12242d686f70c16 0xfc0ed800d078a)))) (q (q (q (w 0x2b442543c5814a 0xe6c1d580230cfa 0xd5c38544898722 0x2934179851707de) (w 0x343ff86eb0912 0xfa244c3c5014a 0xd5400a45ad8ac6 0xe441cd802309c2)) (q (w 0x1386213800d0b5a 0xe441cd86cd0045 0x1d1c1ab83e90b72 0x138437b860d0a2e) (w 0xf1405281db001a 0xf1601f84890356 0xeac01189f90cf9 0x1c2c11e83910736))) (q (q (w 0x122637580cb0a2e 0xe441cd838b0045 0x2942b1848889c3 0x16b61e2800d007e) (w 0x32c2d6887110a1 0x29424480dd0356 0x16b61e2800d007e 0x24c05688dd13bd)) (q (w 0xe6c1d580230b02 0x3405285ad0722 0x16e42fa8a488b03 0xfc0d585630c1a) (w 0x20c19b88fa8b5b 0x22c1a88b508b73 0xeac01185b909c2 0x12242c085ad0736))))) (q (q (q (q (w 0x340ed80a5078a 0x76e2438542814b 0x129c1e2c16b1291 0x29655a80a48913) (w 0x13860b481d704b1 0x247a2c0c40f07d1 0x19bc36885ad894e 0x1fcc0ce81b90356)) (q (w 0xfc420786a5065a 0x145417d875107d6 0x77638681dd0df6 0x138436881ab0a89) (w 0x1c340ee863d03ae 0x14a22dcc0a5001a 0xfc4179898510b2 0x116c1ab83e907de))) (q (q (w 0x1ccc0ee863d0b72 0x77600680a50e92 0x6ac294cab50da1 0x261430485c50512) (w 0x28ac12d898907e2 0x16e4354845a8b73 0x17d627088288b73 0x2bc2fa8b6708b5)) (q (w 0x1c340ee85b90c7a 0x18f20eec00d014a 0x77405280e101c6 0x219c2f183808b73) (w 0x204422c43818356 0x65c21f812f033a 0x1b442538b3b0336 0xcb4160865d0702)))) (q (q (q (w 0x1d0c35c81f30e66 0x24c46e43818e92 0x22d41f382b311be 0x1a9412f838106a2) (w 0x15c027805501ba 0x376006870d0e4a 0x3438686050a51 0x18f406c86a504be)) (q (w 0x116c28a875101ba 0x77406585b90df6 0x29600680a50e1a 0x5a424b82a30029) (w 0xba406440d989c2 0x145451640dd85ca 0xfec34b41dd95fe 0x22c26e425f8e1e))) (q (q (w 0x3c429d408b8112 0xd141f883e681e3 0xe06179886485d3 0x13ca102c1e70409) (w 0xe1a270c2b30942 0x10ca279c2a50542 0x2992187c2b7061e 0x6ac3ef4529815e)) (q (w 0x6ac25845b98f7e 0x182e17d83e68beb 0x197a317c3af0855 0x24b40e346499762) (w 0xb8c1c346a989d2 0x1b365ba84928d73 0x1b5a368c3350dad 0xe323a1c70916c6))))))) (q (q (q (q (q (q (w 0x46a3b6c02d0052 0x2545b4478d815a 0x1f4e16587c48f8f 0x287a3efc81901fd) (w 0x4bc01a47f38162 0xa5408681be9023 0x10461da84109053 0x2a42425c1670515)) (q (w 0x4e432f48598c66 0x96c55248718cd6 0x1d4a43ec287033a 0x260a186c315061a) (w 0x1b7a1b3c36706d6 0x2f2c2cf4897930a 0x205604a88149167 0x168240cc8190205))) (q (q (w 0x22f633187590662 0xa2a46ec0951031 0x4e446e487d90fa 0x25410d881891e7) (w 0x28c402a87bc91f3 0x107612d841c80ab 0x1fa23b1c2210ec5 0x2abc10447bd84b6)) (q (w 0xa40cd48ff8396 0x24b60eb8203002a 0x12ca4a4c0291671 0x192c1bb44b3854e) (w 0x253e0198b2e8c97 0xdf24aac139082d 0x234c371481d903a 0x202446549758e5e)))) (q (q (q (w 0xae015814e930f 0x26b636e8b630e5d 0x19b2280c501063d 0xea42e949b1820e) (w 0x7d401f49c3874a 0x2dc4143820f033a 0x285410549db8512 0x1684319812f0f5e)) (q (w 0xcec03549ed9522 0x27e64308a8693eb 0x14a250fca7908ed 0x5840814529884a) (w 0x5fc00c815682c3 0x1ac08080790082 0x29aa00cc10300d2 0x1e4022801f02a2))) (q (q (w 0x40c080818b0312 0x15420abc7af0ab6 0x62403c801f008a 0x1e0408181010316) (w 0x1ac4169417f8ec2 0x14f43a745518016 0xfc412d84990a5a 0xa2c0ab82888a5b)) (q (w 0x156c00941578b8a 0x2b6c1814a2b8b8a 0x2906573800c9467 0x1c2a189c31313fd) (w 0x96c13e89230ec6 0x245c345874d0e62 0xdb41e183c1075e 0xf0452687388783))))) (q (q (q (q (w 0x22d42c082f30196 0x28cc15a83910e42 0x1ddc3d643c186ca 0xec434587390e9a) (w 0xe4439083b311c2 0xbcc1c88a4c8b03 0x2c6418e47638e72 0x25c08185750fea)) (q (w 0x16ec32788ec8f5b 0x8842b987610eea 0x42c3d6868a8c9f 0xbcc3988763021e) (w 0x1dd42dd89d08f5b 0x1f624e8c5730ec2 0xbe41d84a338f5e 0xbe4470876294cb))) (q (q (w 0xc0a3b1c7210f5a 0x1ddc3df47ad964a 0xecc34582210eef 0x2c92535c3910e42) (w 0x2543aa4a758ec6 0x1ce400686e514f7 0xecc47083b10d16 0x1c8413e853d0942)) (q (w 0x1d8c21987ad0722 0x29ac3a64a7f8782 0x1c8447083b10e72 0x29ac25089fe94d7) (w 0x1e22535c6cf02de 0x1604196825b117e 0x1a2c39c874d0442 0x1c841d988e10762)))) (q (q (q (w 0x28044a145818722 0x1c2c53584a70b02 0x1eb453a843314fe 0xf0656683c10ec6) (w 0xfac1a588bb0571 0x1c84419842507ce 0xcb421e87388b03 0x278c09047638646)) (q (w 0x126417989ff02ba 0x40412385188f5b 0x156c3d7817f0312 0x1eb425a86330c52) (w 0x1eb618e86b70e3e 0x2dc245dc32d1349 0x6b40c448bf84d2 0x278e086870a934b))) (q (q (w 0x2bcc1cd85a70e99 0x1cc2500c7390722 0x22c43514a6b884a 0x25c3c78a759432) (w 0x5a439c868b15e6 0xc0c0b48a7494ff 0x24e42864a758a36 0xe6c3a68231151b)) (q (w 0x109439881690722 0x2a4e22283c4951f 0x1eec4418a6d0c4e 0x24bc3854a998a82) (w 0x1a8c54c820f045a 0x1e3c2e280931162 0x29fc5478a750c12 0xc0c21281690e62)))))) (q (q (q (q (q (w 0x2aba116c4270a36 0x6743f448b182d2 0x281c0fa825b0e16 0xf14071844504aa) (w 0x220c54c86270126 0x150439088b10f76 0xfd42e843c582d2 0x1e3c1cc891507f2)) (q (w 0x1a8c1e2868b012e 0x109451f85cb0e62 0x8b43a7871f0e82 0x108439c81690476) (w 0x26540fa8b0c845b 0x14ec24c81e909ee 0x1c8413f8a010a7a 0x1094398840f0e72))) (q (q (w 0xf1611683030842 0x1d3429d83f113e5 0x8ac0f481e70d16 0x24fc34545cb8452) (w 0x189c3a389270582 0x247c2e583ad03ea 0x21cc500893b0cda 0x150439080bf0e16)) (q (w 0x108439c84250e62 0xf1435180d10606 0x2a8a1d6c22d0df2 0x1a8c0688a0f1276) (w 0xf160ce83f1081e 0x1264196862d0969 0x67450083c51186 0x10843988739075a)))) (q (q (q (w 0x8b437c8303084a 0xeb64108378845b 0x2caa1e2c8610445 0x252405a41d783ae) (w 0x17463d3831c8b97 0x24d210fc21f0e09 0x6ca316c541028e 0x13dc4b2487381a2)) (q (w 0x1a3408a866e926b 0x9e01380749293 0x1b5a03ac2ef0a15 0x1b424b2c67d0132) (w 0x79c48b46d182ce 0x22942f2491789ee 0xbcc06585e09403 0xc82507c3e714b6))) (q (q (w 0x206c3fa837d0686 0x1f3c05185730aea 0x29d60658864947f 0x1a7253fc3d70a85) (w 0x2a3e38286f30caa 0x2a6637785170e41 0x1432283c5071319 0x1182550c4f7155e)) (q (w 0xde2168c2d105c6 0x12d2171c3a1012e 0x150423144618372 0xa1c3b989229563) (w 0x13623b9c5c50f5e 0xa52561c1ed03c2 0x4023fbc26d0fee 0x79c58447718ee2))))) (q (q (q (q (w 0x16ce11a85b2958f 0x1efa564c1170009 0x137251ec1ab147a 0x74c3cd825307c2) (w 0x2b2e021844313aa 0xae0cb802b0329 0x24e451a83e109b1 0x2b3e021816903a6)) (q (w 0x2e3240ac1ab1029 0x1acc4d68101019e 0x152c568c6dd0e22 0x1564083869b04ca) (w 0x84c108859f0d06 0x6ac2dc818b10aa 0x113c359872d0e06 0x84636386dd0272))) (q (q (w 0x2b5439a83fb0f8d 0x1a0c5af89ad033a 0x1cac08681130d36 0x113c02182110232) (w 0xe256cc6c70dba 0x16840ad8ae185c2 0x167c2b3833b13ea 0x4b20adc1ad0316)) (q (w 0x1cb43818855011e 0x62c3c085bb0d66 0x153c0ad8bb5035a 0x1acc56880cf0abe) (w 0x156408080790e22 0x2d7c09c818b0b3e 0x6b44d68095013e 0x113c3638ad90cca)))) (q (q (q (w 0xcec5d6408f8dba 0x1c0c2dc88550032 0x2d7c047869b0212 0x1c44359872d135a) (w 0x167c2ac8567089e 0x2b6433281ad0316 0x6636386dd0272 0x643978acb171d)) (q (w 0x23c4448734811f 0x5740b0408f8086 0x18820adca07025b 0x4c441f83a902ee) (w 0x1d540b084b5096e 0x15d4442832d0fc6 0x6740ad80cb01fe 0x44c34186b315aa))) (q (q (w 0x2d7c5cd81190e56 0x10c565808f0226 0x6439786c70dba 0x2d7c109887a811f) (w 0x1cba0adc6dd0d06 0x56a00cc01913aa 0x642acc421000a 0x1b1c04787030356)) (q (w 0x1f0c00d89f48033 0x1084063843c8037 0x2b84035408f8646 0x100c04740c7896e) (w 0x157c00d872b018e 0x27c04a8131171a 0x26940ad85b9008a 0x1c443598101170a)))))))) (q (q (q (q (q (q (w 0x1e043b081ab0dba 0x17042b288850b76 0x83c3df85c30fda 0x6e33286c70032) (w 0x4e40fe811516bd 0x1efc2dd880d0dba 0x6c3638019041e 0x6ac2ac89d4811f)) (q (w 0x23e047872f0d8e 0x23e047800513a9 0x1cba04fc2810421 0x3dc00d809f011e) (w 0x1b1c3df85bb0ec2 0x2aba00dc019041e 0x10c00c816102ba 0x23e3638665035a))) (q (q (w 0x6b42d0833b1769 0x44c399866508d6 0x2d7c40c409f8472 0x1cbc09c809f018f) (w 0x83c36386dd1596 0x27e00d87030032 0x1dd444f81190e55 0x250408184bf0ae6)) (q (w 0x1cc410786dd0e66 0x6c3818019013e 0x8d45af808f0d06 0x8cc00d87030032) (w 0x6e00d87030032 0x62047c0c70db9 0x2b2c5cd409f8466 0x1b1c36e81390e5e)))) (q (q (q (w 0x27c047801b8036 0x16e2047c019041e 0x83c04787030036 0x2ad200cc6c70032) (w 0x64398801b959e 0x5a4253887c811f 0x1d4a063c5bb013f 0x2a8207bc4a105f2)) (q (w 0x56e0b480f71216 0x1a0c41780190e26 0x10c38186dd0426 0x84604784b91736) (w 0x20340fc8169111d 0x84438980c683f3 0x31e02180190e06 0x1b74063827503f1))) (q (q (w 0x2e6c10880430032 0x62047c08f0972 0x1caa00dcb9b0036 0x1d8420185ff131e) (w 0x19941f880cb0202 0x1c4c2538aa50376 0x6c5ea81691486 0x23c0b4826d04a2)) (q (w 0x2d52047c0430032 0x12d45cd80c78932 0x4042ba88850662 0x199449c80cb03a6) (w 0x20f40dd8a4304a2 0x5a42538195033a 0x4bc02180190476 0x126432841f9811e))))) (q (q (q (q (w 0x26f4021421189be 0x143c16686568503 0x13d415c84731572 0x5a43898445155e) (w 0xa04186808f025e 0xb3602180190036 0x5a416683d5092d 0xa0400c8043094e)) (q (w 0x6455a8acf0036 0x1fac46481c08037 0x7e45218a57009e 0x10c0b481950f6a) (w 0x64253808f025e 0x28240f08a34811f 0x27c2dd8761011e 0x7e4381801b105e))) (q (q (w 0x6602187130032 0x6e13a89390a71 0x2c92021c90b0a21 0x192436b408f85f2) (w 0x1b9c45786e283f3 0xd7c25e807a8503 0x10c203dc5ed06ee 0x145c36a42cd873a)) (q (w 0x10c42b28602861b 0xed4317435f80d2 0xf9c56b83e889eb 0x156647588c48a23) (w 0x7022afc3a110c5 0x146028819b00be 0x24b2310c765050d 0x80e101819b009e)))) (q (q (q (w 0x18be37d82150dd5 0x1fda0c3c1ab030d 0xd741a44649844e 0xc0a1aec37b06fa) (w 0x34435146518806 0x48412088a08caf 0x40411f85b48ccb 0x12d211fc1ab0cca)) (q (w 0xfc43e345b58ba2 0xff41808a868ba3 0x1c7c3cf87f9074a 0x15d43fa851b0e82) (w 0x444385466581fe 0x1d8c33281790e72 0x1f4c1c6868b0126 0x27542228b3b0d9e))) (q (q (w 0x190c15c82d70596 0x1be440580e706d2 0x32c1f38a490782 0x27fc250840f07d6) (w 0x292431383eb01e2 0xf406440f1881e 0x3c455a816e86d3 0x14f413e870a81e3)) (q (w 0x150c367847d02f2 0x3c437c840f156a 0x2264110878881e3 0x128429e416f93be) (w 0x9f6207880b0572 0x103c13e84f90a75 0xcb40b7427d84fe 0x116c07c805d020e)))))) (q (q (q (q (q (w 0x5be0b7845a8783 0x11f6207827f0a79 0x13e649d81071489 0xe4431580ab0191) (w 0x32c3fd803d09f2 0xf615984270782 0xb6401e81090dd5 0x3c428b840f0216)) (q (w 0x7a423e853309be 0x5ba01ec27d03de 0x86c59b416f865a 0x3408686d5148a) (w 0x145c44c816f0dd6 0x277c22d84df01e2 0x32c5e2410d807a 0x6e407c82210516))) (q (q (w 0x444522805d0dd6 0x277c08682d9021e 0xacc22d81ef007a 0x3c428b840f04fa) (w 0x1afc27b847d0a66 0x55c304403d84fe 0x21ea02ec1ab130a 0x1eb2078c213012a)) (q (w 0x1c7c35b81570bca 0x24e429d40f98e82 0x5be0548336821b 0x15140f7c7cb04a1) (w 0x32c12d860484fb 0x9f60d5854504fa 0xcde1e183c90855 0x1c621e0c63511d9)))) (q (q (q (w 0xbda1e1c4bf098e 0xc9c51e85db0092 0x10a193c17f0642 0x8dc50584f70942) (w 0x215c193831e8087 0xc9e0d5828b0b76 0x11f6051881d0f9d 0x13e601f820114a9)) (q (w 0x2d2299c4a71581 0x1caa2a2c005084a 0xc4a2edc73713fa 0x96c12a43138616) (w 0x19ac13486688c0b 0x18d6384874b0d42 0xc82332c1ab0e1d 0x2c2a359c10310c2))) (q (q (w 0x5a43bd46bf865a 0x15143e08b2c8d8f 0x4bc4b38649007e 0x72c1048093040e) (w 0x11142484545844e 0x7941038b3f031e 0x15042788249017e 0xf4c26a44918a72)) (q (w 0x124613d849089ab 0x2da21e5c32d0795 0x2f541f8820b0126 0x125a324c227040e) (w 0x150424bc2a70546 0x7c429881988dbb 0x82408e808300fe 0x1fe00a81cd124e))))) (q (q (q (q (w 0x150429d84f11525 0x3d4061811c8333 0x8240cc853103e2 0x2f541f883ca8187) (w 0x1fc0a1819d0186 0x19240a0818f0dba 0x126411380bf0376 0x284c03fc49104f6)) (q (w 0x1e82061c5450df6 0xb0445d40f5839e 0x1bf45de86a6831f 0x1cf414282d88333) (w 0x9ec2a286f30a2a 0x151437985150e7a 0xa160a188f4839b 0x8240e7807f0605))) (q (q (w 0xf2e11381cd0a8a 0x124637b85150e95 0x14c63dc88070ce1 0x14543308631100d) (w 0x30c21284910a62 0x6740e6854500fe 0x31402640c38376 0x27a42d98425069e)) (q (w 0x1362a28303134e 0x13dc1c180c50041 0xa44061804d11de 0x2e8a061c3cb044e) (w 0x40c3b085ff037a 0xc0c5618a27123e 0x16a40e685450a82 0x30c05f829504f2)))) (q (q (w 0x13411383cb0126 0x109406180bf0796 0xadc18a84aa809b 0x64402984930946) (w 0x54142804f00fe 0xf2c0e687bb015a 0x150443b81f51696 0x13459f81cf0286)) (w 0x53844e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,123160269013145),(3,14647012050793696149510),(6,136354341593271),(8,486442092244508719),(9,96725208226832054089023535),(12,14362787926),(13,139104060137642),(14,3210026235790281293849),(16,626472924513693461712236642456),(17,117660630597718),(19,62871485216815312027091079),(21,8781686107067412504746),(30,9335142494465130995850),(31,1425454),(33,9335174025160617844889),(38,8486511202831424741551),(40,8781514966432879001739),(41,8265145753853937180825),(42,1094478076094898315),(44,133605092581515),(46,30226724573083482984931362),(58,1121530462198112440),(61,15054083459546891345990),(69,133605830647955),(71,999920077314154653),(79,11806790008317904691256),(82,9150621010532305518689),(91,117659959230615),(92,15101214925),(94,38486866632721),(95,139101174423728),(96,73450730057294605136232642),(99,1139544859096866925),(107,163425615864559321056148537350),(108,589327769908555775917138460806),(109,1292624905967648790),(110,7416487435122425118868),(114,102265051635847),(119,75264635291046463315312792),(120,35737819283481),(122,133602944950422),(123,139101979762863),(124,4908892835956642336226516947828783),(125,216198623187386390),(134,1139531664621789354),(144,26391433527322),(150,94011465785366),(158,139101174431920),(159,10847144907794660253702),(164,71939609680754869359984774),(169,1819518576525467666),(171,130869909619371662828232738),(173,9335174004269427056793),(175,53332488683542),(176,26391433527318),(177,102816619372694),(178,1342104577746755594),(179,1116992773347090489),(183,824242854582894678),(185,130857454854339),(188,4362559535),(189,188030850195478),(191,15238852613418789494818),(194,136904768684089),(195,1360122824748253222),(199,56631359111255),(204,1288168044376588412),(215,19193634875),(217,391843957598208026),(219,16913416251),(226,126456320385126),(227,1139547611231649980),(228,67707852753721205614714937),(235,842273747041968275),(237,15235530955),(238,1135033562417520711),(247,6936818042712046829615),(250,8523269561548874842287),(251,4316911943906366947368),(252,13577668429443907780662),(256,106115153797167),(257,4827693862928374670001550256201879),(258,851280946833703062),(264,931042139757982528364947710013),(268,136904634204339),(271,8265145753304180457519),(273,183625354764305),(274,297135834677153674679864803352),(278,1089993717652512882),(286,6510280730),(287,35738087710746),(292,16980476089),(302,4464634542775027302448),(303,9298023790046486437952),(304,7896044216647773003834),(305,7084252354570109820987),(309,307039355139028683867243692060),(311,106115422896285),(313,4612231005115496538168),(318,102816283107375),(320,113648177664763678119362614),(321,7158178974346951868550),(326,8523265060698026549423),(340,1396217595149344806),(341,1585335794821365789),(354,139104530219195),(355,12027736550504451858438),(356,8523395679932774949014),(358,1585320400987488281),(360,71939646596776410226499778),(361,8486502191235264069766),(362,126458200121478),(364,133055940870240),(365,123157785583712),(369,1540297598853333017),(371,133606300901577),(372,122059347435603),(373,133605092892873),(379,181424519471114),(385,16913416378),(386,122610379088057),(390,102266796138550),(391,8929291606847666176205),(392,133605160050886),(393,133054934393002),(403,2582841443632630063138),(405,121509458231453),(409,2398346971951317467174),(410,1116998270905163831),(411,1139534415347073177),(412,123157785501792),(414,1013426478418247825),(417,122060555313227),(419,1540294300318351379),(420,1522279351851835410),(426,999917878961954963),(428,1089988771796639890),(429,3800421136335905357871),(430,103375628089502813068115986),(431,3579064711050548092940),(433,66526963245078),(435,69521425977623634031214786),(436,65289410679054060817121415),(439,136905506832571),(447,136905574211810),(448,13623672858),(460,53332153016342),(470,1860035030454779926),(472,1121515618656944322),(473,977399330331181209),(480,7627032798534148470356282938957846),(481,4464630027627306311705),(482,157786831511569),(485,8265145753853937180822),(488,238048629948463),(502,138548666589208),(505,1035907085977919535),(510,307039356319737415769300418588),(515,9335147000266197999803),(516,1135037963149484234),(520,9335065932723790733506),(521,1013431425616593053),(522,8781690611216795689130),(523,2029367053930761338902),(526,103913982795824),(532,136905506881689),(533,1139534415011578050),(537,8929224051753341321418),(538,227056064061520),(544,23757471843),(546,16242229475),(547,124804368777350),(549,37480722217142522764345388),(550,13208337187767973240879),(557,136355683713144),(558,136351925117048),(560,1657384041869484049),(561,1117023564975587494),(568,13282196222757367775272),(574,47834259308599),(580,15168037003),(584,138553901662310),(587,15973507242),(590,544992185599787056),(591,247607957310063223079140941863),(599,123709823795354),(601,16376553667),(605,13208395741161340067878),(608,7626953570371634206016490371997718),(609,869278292845461520),(613,133056008208589),(614,1121530462130938039),(615,16309305554),(616,8265105217604838694970),(618,1099011914909606109),(621,9187568543526802768066),(624,1139544861244498114),(626,102816619552907),(627,139104530219191),(633,122060287959235),(634,1139534415347245250),(636,9298167925581299474606),(640,12323424959116941590551),(643,75264672225071953102651566),(648,8191345276106266869906),(652,224308694499386),(654,136351925076083),(655,133053792387131),(660,1035946124077326470),(661,309521583406453126157295878199),(662,1089933789302071357),(663,202325776408593),(665,124258371461295),(667,1818670),(674,1008928925031030967),(675,4464580488031405129753),(676,14499438098204019736582),(677,1747451633954258978),(678,282280554242609088729612304402),(679,14942159955973048975366),(680,69521425950584441463292051),(681,1842027226129039394),(682,3449143),(683,31435871654542306642878486),(684,9187491976834975334594),(685,3547439),(686,1121530463271854264),(687,66526292525081),(689,4464575989931550711855),(690,3481873),(691,3514641),(692,1135013218701246560),(693,19193847833),(694,11677474865),(695,157786898563120),(696,93698687838172068329078806),(699,9150593972441799458873),(700,8966153550553824026798),(701,76473745668180420343644348),(702,1787984030600593442),(703,1805998429110075426),(704,76473487332688697566494834),(705,219910647988282),(706,8228094636420488282251),(707,1139547610358939831),(708,139104530260151),(710,138554706690072),(711,3186987),(712,3219755),(715,233653133828176),(716,1121523314298642585),(718,25841342136342),(720,468418344933253158),(721,14315123807345938333762),(722,1008906933858443360),(723,139104932790425),(725,1612380482799722566),(726,96768768483467),(727,3547447),(728,9298122867041077305433),(729,136905507012801),(730,59378997215280),(731,307043587818360484003345612858),(732,35737886384166),(734,1657384043010334767),(738,3547457),(739,4464634536726975152184),(740,136905507012824),(741,589324142983486947894005784722),(742,14647165200672710262850),(743,3187015),(744,121502544879641),(745,15052993570294320398402),(746,3285347),(747,3187019),(749,8486511197880870240344),(750,16913031354),(752,5369315354),(753,3514703),(755,3187027),(756,16980345037),(757,3318099),(759,133605092835482),(760,95667175825457),(762,1657384043480096815),(764,1441218405574606903),(765,1540287703315832914),(766,80273610948675),(770,102815746965565),(771,122060556353741),(773,122060556353675),(774,1035908187906162790),(775,1842027227538399266),(776,133605830877331),(777,4464630036426218209367),(778,2941263),(779,1441187618577834009),(783,36271648796553706417479720),(784,292766964886224918),(785,1661872246186188808),(787,1089951383434608754),(789,9150675054829426393177),(790,8523413698177427456135),(791,9150449853946866901047),(792,9150593984536695742522),(794,623991300118711864744724520982),(795,29058850871),(796,9187478466036227449016),(797,13208332681419566800943),(798,1116972981198831736),(799,105565599457344),(800,1094477526137757862),(801,1103514963975757970),(802,116561857282242),(805,31435871780660690543067206),(806,9335174031209475530946),(807,86749762600709384632279065),(808,133056008265914),(809,12550791322),(810,1441187618846343197),(811,1089956879381520411),(814,436896997980028953),(818,1135012667535532079),(820,292766964282212369),(840,134156727894231),(844,12212194982943049449538),(852,1139547611231650008),(856,1035943925054292115),(857,4966629398),(860,8191327264458147504329),(863,15033565265),(866,3383318),(867,129757540212911),(869,133603213631627),(870,1135037961538453645),(872,1116998272919207993),(873,113648177664765879021682744),(929,69520318997255801788555286),(937,129755929600175),(938,6510280726),(939,1639378441399271468),(940,105562780344367),(941,183624952004678),(942,111228259737975696661471312),(943,3383655),(944,3383583),(947,233653469454384),(948,1117019166458323040),(949,9150621011629736509529),(950,999917878961627271),(951,103366643605651),(952,35737886392346),(953,130873119857255742324539417),(954,3449209),(955,436897546729095215),(956,1445722008624889912),(958,133606233923782),(959,3579082729848245289008),(960,3383599),(961,139104933011682),(962,1585333595798167632),(963,544992186270679065),(964,4464634536726706651192),(965,1693419988130259032),(966,7932964743439346491536),(967,2891798),(968,1135040161904246923),(969,122059885224090),(970,1612355193965133894),(971,53332220182554),(972,4464634540575601393744),(973,16309305533),(974,3481959),(975,436897547735482390),(977,15973843139),(978,1094496770007425226),(979,3023183),(980,1135037963149344970),(981,157783073046566),(983,3547423),(984,3547162),(985,37480722248663320230166562),(986,102816082608270),(987,102816686727191),(988,9298167937122211668057),(989,828762948495417479),(990,103908211294230),(991,175926222979119),(992,94011398602774),(993,193520556769297),(994,8191322754810400415879),(995,53332488413209),(996,8965991420966902775942),(998,999917328803635350),(999,19193847863),(1000,1139534415682748618),(1001,8191322754810601742471),(1002,486442090432528431),(1003,19261038680),(1004,19193585689),(1005,138555109081203),(1006,995401079087431744),(1007,252231818252861462),(1008,7084297404314104045593),(1009,26391433494550),(1010,1139547611231568050),(1011,2629654),(1012,35738154827798),(1013,963850593868234838),(1014,3514721),(1015,436899745752350767),(1016,57181114957872),(1017,8191327264457543311495),(1018,3481935),(1019,869297544769233071),(1020,436899746758737942),(1022,1134987379708313724),(1023,864771402066083904),(1024,1008886590141939808),(1025,837749804301860922),(1026,3481903),(1028,107214867234971),(1029,14899970243),(1030,3383607),(1031,133605160050823),(1032,7305586271207541497895),(1033,9150404794861318774800),(1034,292764215503274009),(1035,1292563332980850710),(1036,30790016876566),(1037,3449175),(1039,1292581477405999126),(1040,3383639),(1041,23018946630),(1042,4464575989931013840921),(1043,1292580925569687590),(1044,869298094524973213),(1045,819735405792378934),(1046,3247018815225808371782),(1048,1040432131183337622),(1049,139103053611202),(1050,9150593984536427307062),(1051,463924093839401042),(1052,1589819052812451862),(1053,995407130697097394),(1056,1139547611231617208),(1057,59380608016476),(1058,1292589721595535402),(1059,1139516821147631770),(1060,9298275991627162722397),(1061,11807033199947460124720),(1062,122060220686486),(1063,166030618255402),(1064,35738154827802),(1065,133606166577322),(1066,292766964349526054),(1067,3383631),(1068,237501491314705),(1069,252231819058167830),(1070,15503966383),(1071,1139547611231748312),(1073,48384350666777),(1074,4966629402),(1075,183625354764368),(1076,183625354846295),(1077,1044962120432017583),(1078,1040432130981970062),(1079,1134992872366907451),(1080,8486322008206566809616),(1081,3209999211993493815325),(1082,139103389196475),(1083,130857387450534),(1084,1612355193964904486),(1085,35737886392342),(1087,8781492448984833335435),(1088,1035930179346415643),(1089,842274297670213779),(1090,3481969),(1091,1121502422705299632),(1093,122059347935315),(1094,968389932053258440),(1096,103366642786347),(1097,12550873242),(1098,106114751774873),(1099,1585390226351292470),(1100,9150422813660022513722),(1101,11879448623),(1102,1693488165703065656),(1105,12282282134),(1106,3547158),(1107,13872496542762075086873),(1108,13208332681418425950255),(1109,130857051578507),(1110,995407130697097386),(1112,12550873263),(1113,20334780508),(1114,9335052415876587913410),(1115,999917328333758611),(1116,544965794837250073),(1117,6510280774),(1118,7084198299829709168678),(1119,1441220604597755933),(1120,73450729886136376067539078),(1121,16980476124),(1122,1121520017039089872),(1123,139102986403949),(1124,842269348726972551),(1125,14899765402),(1126,1139544860908855483),(1127,202326045761616),(1128,16980074653),(1129,47832514355250),(1130,3449191),(1131,15101173914),(1132,1013431426757615810),(1133,1117026313754443974),(1134,30790016876569),(1135,8191349782456284315798),(1136,1013429227600052418),(1137,139104932790456),(1138,1040449725516693654),(1139,1121520016837673154),(1140,16712007896),(1141,123709890822338),(1142,13872496542762007986201),(1144,136903694032953),(1145,463901551636111385),(1147,122059885076619),(1148,66524144779289),(1149,684627416971264024),(1150,2250768520160596934678),(1151,102816619511958),(1152,1094477526070509718),(1153,136905573728361),(1154,1094477526070542490),(1155,130857722790027),(1156,999920078119674058),(1157,1121515617918664857),(1158,183624952004625),(1159,61147003124509605997392493151005507650),(1160,1094496769738989718),(1161,139103120760986),(1162,1585320401323089945),(1163,139104932864185),(1164,999917328870744214),(1165,157787166998576),(1166,396364601467551766),(1168,9335174031210750476482),(1169,157236001456153),(1170,1094498968359362743),(1171,101167351931027),(1172,134156727935186),(1173,30790016974870),(1175,1441220604597829661),(1176,102816686727303),(1177,3579064714900986707990),(1178,139104932823256),(1179,1013429226861772953),(1182,157234122432534),(1183,436896997308579865),(1185,139104194674893),(1186,193522167455817),(1187,136905506963639),(1188,1117016410699268112),(1189,8966194095595055407275),(1190,29319698144468883112124441),(1191,109413756493959),(1192,12550619182),(1193,138554438860970),(1194,3800277004654618165270),(1195,2809878),(1196,66526292623385),(1197,1121530463943065810),(1198,911200341774165260861761716313),(1199,202317388120161),(1200,396364600662245398),(1201,14831853590),(1202,7084369463005371957271),(1204,53332488618058),(1205,1121530462735163576),(1206,19194404886),(1207,1288077326143430681),(1208,3514711),(1209,139104530301116),(1210,8486466144289054720050),(1211,4612122915974116999197),(1212,999917878962176135),(1213,1616840650576674838),(1214,8560262142083443261511),(1215,9150657044280013029574),(1216,16309346514),(1217,69521425955105635693035714),(1218,23623114844),(1219,122058878435484),(1220,122060556165259),(1221,4966268945),(1222,1035929081647349934),(1223,193520556802065),(1224,1441220604597854264),(1225,12550856861),(1226,59380608016472),(1227,20334780504),(1228,157236001693722),(1229,53332220239897),(1230,106115490054193),(1231,1139540462862344379),(1232,1139540462862344349),(1233,226505905635416),(1234,166029410254865),(1235,136905506832567),(1236,463924093839401040),(1237,544992186270933072),(1239,873796744135131270),(1240,1089957431755030544),(1241,193528878342224),(1242,1139543761531543739),(1243,468427693466714160),(1244,139104932921527),(1245,1396163716999209010),(1246,139104932823227),(1247,1892567),(1248,8523395679382683443335),(1249,123314123386405014953541657),(1250,6510272537),(1251,130857051963501),(1252,1139532765811146906),(1253,999917878962077719),(1254,1360143716006092842),(1255,71938244396500788295458962),(1256,86749762600709384699387960),(1257,103674724075314193145274424),(1258,1892574),(1259,9187514482737074856110),(1260,123314123386407213708361757),(1261,11806956645352944967740),(1262,139104597278905),(1263,133053390454808),(1264,102264246083600),(1265,1089957431218159680),(1266,1949911),(1267,133606502359242),(1268,136905506881719),(1269,139104530219186),(1270,55617339679022264665628689),(1271,23623114840),(1272,8523395679932774531207),(1273,4464548965583463874585),(1275,1094492920508293259),(1276,19261038666),(1277,846844682865367743344960528406),(1279,133056746307754),(1280,2744342),(1281,1071983720075436198),(1282,139104597278907),(1283,1139516821147566234),(1284,2343067),(1285,139104932954299),(1286,102816351076506),(1287,76472749435901402506870864),(1288,1089950282312065105),(1290,2343063),(1291,139104597409985),(1292,1585335794821431325),(1293,22415155270),(1294,12550750362),(1295,1049465171914449046),(1296,1013412180471005208),(1297,138555109621880),(1298,1134986279256858705),(1299,116009685147786),(1300,157233853972505),(1301,15975704609032015052847),(1302,1035930174715650106),(1303,1121530462130856089),(1304,1094478076094898330),(1305,29058588697),(1306,102816284008602),(1307,102264246001680),(1308,102266796220470),(1309,1441220604597764125),(1310,35737886384170),(1311,999920069394350135),(1312,1044957173837734071),(1313,103366643802266),(1315,133606166700245),(1317,133603280773290),(1318,6510280778),(1319,130857051988138),(1320,8966158070648139251906),(1321,73450582312183234219262006),(1323,103366643761299),(1324,1950102622337900556),(1325,9335052415876453646490),(1326,138550948593688),(1327,136904634466504),(1328,102264782872600),(1329,292766964819116057),(1330,1121515618656936130),(1331,133605831139506),(1332,16309305559),(1333,133055873171542),(1334,1040432681274695830),(1335,106115422830746),(1336,8781668103664690380938),(1337,138552827338838),(1338,10402480198),(1339,837748699420827695),(1340,1049460773398061206),(1341,53332219977753),(1342,1017935575335125146),(1343,15973720219),(1344,1089992620221554834),(1345,8486511180284925698087),(1346,10134233176),(1347,22415155274),(1348,4697833489),(1349,138551350526011),(1350,1121515067021918378),(1351,96722330575308749361905720),(1352,202317119225873),(1354,35737886384150),(1355,56630755123225),(1356,16241942714),(1357,138553498271803),(1358,138553499009120),(1359,183625354764362),(1361,8929021365024385925136),(1363,1040432681274515591),(1364,1094505566838505638),(1365,1035945574924869696),(1366,1094505566905884838),(1367,12550873258),(1368,1117019716349321382),(1369,184174707933264),(1370,1818799),(1371,73450730043779953600913542),(1373,1013429227599970458),(1374,1139547611231781052),(1375,1035927975692394550),(1377,16309174461),(1378,67103352950441142543122578),(1379,16712007869),(1380,122608499933337),(1382,122060555919499),(1385,13577348633185682464815),(1386,1139516821147680944),(1389,999920077649698973),(1390,16644907225),(1391,133606166700233),(1393,9150422813659485626426),(1394,9150404799260976144438),(1397,1117015867252736089),(1400,70428415494743934782554306),(1401,8929233021562488823895),(1404,58639839069350577686372486),(1405,16443203759),(1407,1135033558256771143),(1408,1044962119425318983),(1409,1135043460975263849),(1411,9003105614086855344295),(1413,123154966773841),(1415,819740354534367366),(1416,123709823729818),(1418,15973753047),(1419,103366643826731),(1421,9150548930945954291766),(1422,1693419988130259000),(1423,873801694353686703),(1425,15089733908563463725062),(1426,999920077112828061),(1432,1094477526137757831),(1433,102816686727318),(1434,842274297670328455),(1439,1040432681274720431),(1440,71938244446040934288015515),(1441,1612345298024849446),(1442,139100771729562),(1445,101167352037523),(1446,1139547611231748280),(1447,837749804301860979),(1449,1139516821147631786),(1450,1139544861982597307),(1452,133056343523430),(1453,117657945169943),(1454,963872585039691799),(1455,117659959230487),(1456,8486186851289478258711),(1457,463901001410535446),(1458,9150620988537844391975),(1459,133605092442262),(1460,6510313494),(1461,1396163716999208998),(1464,175926223011887),(1465,139104530170013),(1467,1121502422369714342),(1468,1103505068974784608),(1469,134703195054263),(1474,292764765258956817),(1476,1990851),(1477,1099011913835569335),(1478,14351864157160289263626),(1481,139100771704989),(1486,123315045737123898500644930),(1487,123617129618052973334986786),(1488,1445724206372880432),(1496,202317119365137),(1497,1396207697397170198),(1500,136905506881729),(1502,19193618461),(1508,53332488175633),(1510,227053110976534),(1512,133055269781590),(1514,16980345011),(1515,139104933011687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575554 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119c24185390605 0x151405a85cb0062 0x73c0f28b4b051a 0x7d41e58053167e) (w 0x1340a1854110ee 0xc7a026c425044e 0x2641bd40538662 0x30e044801480ff)) (q (w 0x9c45a988ad17a9 0x89c13c8828818b 0x6f611787f68323 0x320e6c4030a79) (w 0xc448041f58842 0xa9449240338066 0x9e63b78015088e 0xa160eb80871295))) (q (q (w 0x76410481e71461 0x129c22f88c0851b 0xa14106828d0116 0x1efa106c1d90016) (w 0x38c31342858ef2 0x2bcc3aa429181c2 0xf2e1cd842c8707 0x296a22fc1cb040d)) (q (w 0x28fa249c2b50696 0xec43f944ab8582 0x11ac25d45318572 0x246c08044bb8f16) (w 0x15413c45a98372 0xd5c1a880b480ab 0x13bc1a784d884f3 0xbb41e4843c8b97)))) (q (q (q (w 0xfc2f888548793 0x108459f80048be3 0xd5621283548c4f 0x2ab2324c4250f49) (w 0x8a449346dd894a 0x14a600585288e33 0x1f4a187c315061d 0x13cc4c147638566)) (q (w 0x13ce2798af08ecb 0xd9a06cc4a701b1 0x5cc1684367856a 0x80e127820285a3) (w 0x16a2283c4730a0d 0x108c06045a98662 0x1de64198a0e8183 0x65e0b484a7032d))) (q (q (w 0x13823bdc4fb0149 0x109424944e1855e 0xac615883668927 0x15421b3c22b0b0d) (w 0xee44074551815e 0x1e2e0d488508b0f 0x7de1bc81f70a05 0xeb23d0c2c108f9)) (q (w 0xde21d6c5bb0722 0xe6c2e347a593a6 0x1f2e4fc81028f5b 0x2d22e3c21b0b8d) (w 0x2d2c1058031070a 0x11a43b4812f08ca 0x221440284b10316 0x67424c8bbd0aea))))) (q (q (q (q (w 0x150413d80bf0a72 0x64434e8005044e 0xfc10086f316f2 0x2a6c0068545009a) (w 0x13401f82010de6 0x360fa800d0a8a 0x11dc4c681e50a15 0x341e3822f0306)) (q (w 0x297a05fc4370a6e 0x34117850f05da 0x6b419889ec8323 0x2ad428a803f0ce2) (w 0x11a408c800d045e 0x2fc006822f0a1e 0x2ad428340bf8842 0x13340c881e50ab2))) (q (q (w 0x3421183b71482 0x1bc41e281028323 0x198437b819116ba 0x46408b80bf0dde) (w 0x64621089d4817f 0x9b444340bf817e 0x6f44eb41f5801a 0x2fe0c880bf001a)) (q (w 0x2fc0dec3670019 0x13dc4b589d4844f 0x89c05f800d045e 0x1360268ab4817f) (w 0x9ec2bd4227817e 0x6f400684f71372 0x89c01f82010e2e 0x16945bb41bd817e)))) (q (q (q (w 0xfc100873d001a 0x13e2113c1bd017e 0xb6a13dc1bd017e 0x24c3f1819d03ea) (w 0x89c097827b0412 0x8bc01f82010e7a 0x1340de80bf001a 0x34407d400d817e)) (q (w 0x2fe16086b2809b 0x3ee3af81dd08a5 0x6f633d82210df5 0x7d6005800f00c5) (w 0x19f2100c62f0da9 0x1c14384870d0f0e 0xc745438b0a844f 0x9ee10d8786845f))) (q (q (w 0x21bc34a82690df9 0xfac54083ee85b7 0xc7c30a8878870b 0x1c643dd8014878b) (w 0x28c37144378452 0x13e6196894c899b 0x239c48582d913be 0x24ca283c7210722)) (q (w 0x132c16c832d0146 0x141e1b983910a0e 0x1516250840b1185 0x28c3aa45598606) (w 0x275421082d90af7 0xe4428382c10e8e 0x111417c85808a0f 0x10944ea83b10776)))))) (q (q (q (q (q (w 0x8b400245818e42 0xbe420583cf0866 0x169615982b70996 0x8b430ac179007d) (w 0x18be006870b0df2 0x18bc4ea89a916b1 0x169447382d9065a 0x16045e885070dca)) (q (w 0x141e1c883030e42 0xcb44ea886716b1 0xe444f785ff10ae 0x1bbc2ac83b117a2) (w 0x239c16c85070a2e 0x141c28b86ef0ab2 0x103c566803c8ab3 0x2d743aa403d8606))) (q (q (w 0x145c37783911216 0x108416c84250a0e 0x141e18185450ab2 0x7fc2c58151027d) (w 0xb0c2d7854f1376 0x35412280d30582 0x10c43cf89330c12 0x145c35b871f0146)) (q (w 0xb641f8884281a7 0x245c234853b0932 0x238c28481e70492 0x35618184f70a0e) (w 0x1ba209fc51f0dd5 0x13b406a41519472 0x12440ee864a8587 0x8c006801885b3)))) (q (q (q (w 0x13a425988328047 0x2b1c5eb84768a0f 0x147e28380d488ef 0x15b22a2c1df0fc9) (w 0xdf44b284b1156a 0x18643af89710c52 0x1cda2acc2c108a6 0x1e0c21f85591086)) (q (w 0xd145dc822b046e 0xb9c23985450046 0x35442f884108d2 0x17fc2168a8e85cf) (w 0x15662fb88210b8a 0xde437180990d11 0x15141a285590bf6 0xfc406a85b31372))) (q (q (w 0x8c077820f0806 0x2b7c1e683bb05de 0x13a41f882e70722 0x100c24c851f01aa) (w 0x15661a888de85cf 0xb9e06a82e71579 0xb9a2c0c3cd0b4d 0x14d412442e7881e)) (q (w 0xbbc42042e785ce 0x147c1738b4d05df 0x25c1bd42e781aa 0x19c228fc5ff1042) (w 0x222c1be458b93c2 0x1d1428a86f48b4b 0x354276855c8b67 0x110c22984908abb))))) (q (q (q (q (w 0xeec1884453887e 0xaec3be81dd0046 0xbec4fb462f81aa 0x297428f80228c97) (w 0xe441e683bb085a 0x18bc1f88a9d0a1e 0x143a1ddc2e70aba 0xacc2ae83bb11ce)) (q (w 0x1ebc0cc43bb855a 0xcac28a89850c12 0xeec1f885150e52 0x8a0ccc2e7153a) (w 0x1f3c04980cb16ce 0x340a88b690202 0x261430487af01aa 0x17429b451f953a))) (q (q (w 0x1ab42d9851f0dd6 0x66428fca9d0dda 0x1c3a0ccc2e707e2 0x18242e28655046a) (w 0x6641078515130a 0xcac47586a7153a 0xb9c28a85dd07e2 0x83c0d782868333)) (q (w 0x261430487af0b8a 0x5443e38a5c835f 0x6bc387800d0472 0xeec1f88a9d0a2a) (w 0x21ca0d7c2e70332 0x6440d742398386 0x77418880228abb 0xb6c53145b38576)))) (q (q (q (w 0x46408a870f14ba 0x1a9c0688a890ce2 0x15742d98515080a 0xb9c0cc81af078e) (w 0x1854387419981aa 0x6640a8800d156a 0x15620ccc51505ce 0x1f3c08180230126)) (q (w 0x5441188b5c835f 0xfc428f43c796ce 0xf1a28fc2e70332 0x40c0d780cb0126) (w 0x10041dd80d50202 0x66428f85dd11d6 0x11a431741af85ce 0x198453b80531522))) (q (q (w 0x1bac55a8119007e 0x22143fa85bb125e 0x1bf40d785750ec2 0xeec10784050d2a) (w 0xb9c2ee851f11d6 0x11c06b41998332 0x40c18e809d0142 0x17fc3d788570202)) (q (w 0x39c196842f0c12 0x2a7415982b5083e 0x8c35686ed0842 0x2761f88199084a) (w 0x5420d7c8391229 0x4bc04980a30416 0x77411b845906f6 0x123c4f3843f0922))))))) (q (q (q (q (q (q (w 0x17fc18a88210ebe 0xdac1e7842d0572 0x8c2a083f10722 0x2741ea80d5084a) (w 0x6642108a9d0dde 0x28c4d38150813b 0xad606a84250046 0x27604e82c30a19)) (q (w 0x8c52e8261035d 0x10941f8809d046e 0xf4c15a8421153a 0x110c204409d8332) (w 0x15041ea809d03ba 0x3540cc84250046 0x13a422184d4813b 0x28b406a8199013a))) (q (q (w 0x6be0cc84250046 0xcb432e85810cf5 0x6bc20185070de6 0x2740cc84250046) (w 0x1514420409d81aa 0x242c2a280ee835f 0x13a42598425035e 0x6641e9840b0806)) (q (w 0x77c07741af81aa 0x10941e984d90842 0x268a130c19901aa 0x142c23480fb81f6) (w 0xfc41c88261046e 0x108454e84250046 0x24a424884d5087e 0x6bc0cc83d301aa)))) (q (q (q (w 0x11a42d880fa84c3 0x9842868509046e 0x1354494843f0922 0x354212802307e2) (w 0x2a741e9809d0a2a 0x13b40d781990842 0x240c16c409d81aa 0x7744bd845281f7)) (q (w 0x5441bf80a30886 0x110c16c419981aa 0x269c4a38345087e 0x13b428584690332) (w 0xefc011823701aa 0x13b41bf41998722 0x54431d8536835f 0x142c2f9822b0f3a))) (q (q (w 0xb6424884690bf6 0xd140d7843f0886 0xadc1e784210172 0xdcc27683910566) (w 0x13e211bc0d50332 0x29440ee8a5d0722 0x239c54e819906e6 0x66606a85dd046e)) (q (w 0x269c115834501f5 0x6bc21f819902a2 0x8dc52884ed0722 0x3ee2ee837301aa) (w 0x3ec0118a650c91 0x3ee2ee809d01aa 0x26bc041844709b9 0x25e417d838b07d2))))) (q (q (q (q (w 0x666212864906a2 0xc8c21e832d1539 0xbcc07d809d0636 0x774239862e846f) (w 0x177407d81990046 0x133a130c0d5013a 0xdf20edc0d503b6 0x8dc2ef881b012e)) (q (w 0x27407d81990046 0xd3c15c8261068a 0xbe42ee80d503b6 0x11a42d542b594ba) (w 0x1664287820b0922 0x542161c0fb0462 0xdf404982c30146 0x8dc2ef881b11aa))) (q (q (w 0xd3c15c8261056a 0x66401181db068a 0x35404e85dd01f6 0x172406a41db85f2) (w 0x114c0d7423781f6 0x11a43ad85df11aa 0xbcc06a8261046e 0x8de0ed8421153a)) (q (w 0x8dc15c84eb12b5 0x3ec17c81db07be 0x19720edc0d50bba 0x6640118237865a) (w 0x35404e85dd01f6 0x1a9a130ca5d153a 0x162a15ac6950a2a 0x32c1a7833d1512)))) (q (q (q (w 0x108421e8b1107ce 0x2742ee80fb04c2 0x6ba0edc1db01aa 0x520d7c1dd0886) (w 0x6bc0ed4261828a 0x177407d81990046 0x3520d7c0d5013a 0x3ee0d780fb0852)) (q (w 0x79c56382ef08ed 0x35404e80fb038e 0xddc16084cc813b 0x5ac02840d586f2) (w 0x10c41948b9c80a3 0x2cc446040fb885a 0xe6c4078022835f 0x28c2ab41c78722))) (q (q (w 0x6b41ad41db8582 0x11a401b897c83cf 0x1fd45d8806b00a6 0x6e419888850aca) (w 0xb0e08b8b5e806f 0x12d216cc33108c1 0x7a44ee42e78356 0xc6e5d0828a85df)) (q (w 0x25bc34680f508b5 0x3fc04984250e66 0xca635286fb01a2 0x1b9c4cc84250045) (w 0x1a9437d80d10652 0x2c2128ab68653 0x27c0b4849686b7 0x188c25b436b894e)))))) (q (q (q (q (q (w 0x1a216ec2dd05be 0x159c3f6898f01d6 0x165c2ba40eb8676 0x29ea16fc103065e) (w 0x19f436b870d0756 0xdfe2528aa886ef 0x15342c7800302c9 0x1f2451a43bb8a96)) (q (w 0xf7e1368a4a878f 0x10065238adf0571 0x55a204c71f02ad 0x9a435044538352) (w 0x1e1439b445b8e96 0x191a230c72f0e92 0x26da1e8c50507a2 0xe841e844778356))) (q (q (w 0x51423143d18442 0x125e35c8764891f 0x1cea259c7a71521 0x133636f86850a8e) (w 0x1f40a985eb0691 0x5a4253895280fb 0x6740968a1c82a7 0x1b943678095052a)) (q (w 0xd2600681df03c2 0x167a275c39b1431 0x6b44d2812101d6 0x1a8c50e815d01d7) (w 0x1ce408981090cda 0x1b3c1a4868b022e 0x1cc15d88108693 0x1a2c49f87e300da)))) (q (q (q (w 0x2dc39c811d033a 0xa54564873116be 0x78436784250842 0x37c065800d03be) (w 0x1d1a039c3490522 0x7fc09c80b793aa 0x25451485730aaa 0x1a2a148c00d0dca)) (q (w 0x70c3678291112a 0xa5403983490196 0x12039c1e103be 0x28c39843498842) (w 0x9b458b80ea89f3 0x1a8c33681170e72 0x1cc36781090226 0x68c0d383ba80e7))) (q (q (w 0x1adc3f1859d03fe 0x40c2b985550e82 0x1cc41c187388777 0x2544ea84250842) (w 0x1d1c345800d0dca 0x1b9404a83bb0272 0x1cc345823b001a 0x6b40b040738d9e)) (q (w 0x1f6271807c8707 0x19b40d680950099 0x13600686e50232 0x25404e83630e99) (w 0x2da1b1c00d0dca 0x27bc4c283a3121e 0x22142ff8945065a 0x1a8c5de85750ec2))))) (q (q (q (q (w 0x145404e803d0e9a 0x1437c87410e3e 0x1cc21383630d16 0x269424f8290816f) (w 0x1b943a0871f009a 0x2014068866d001a 0x1a8c2108bbd0aea 0x45c34581190222)) (q (w 0x1be436780b70e72 0x1ddc367404d80e6 0xeac026870b0442 0x154c28c40738d16) (w 0x442928181016f 0x1adc3df8b71043a 0x13438586cf0e82 0x4604e823b0b8a))) (q (q (w 0x1a2c00886091309 0x3e2008c0730e9a 0x1c2c0d583f10a4e 0x2da148c6cf009a) (w 0xccc3ea852302ee 0x87422f812f0522 0x8ec3a086b7041e 0x13438581ab013a)) (q (w 0x1d3a05bc32d0d9e 0x1c2c0d5831b137a 0x87619686cf009a 0x4bc39880970fc5) (w 0x83c05b845f084a 0x1c2c36781ab043a 0x2de04e83f1009a 0xc1c1d283a90b6d)))) (q (q (q (w 0xcb42de89ef0636 0x1c2c0d587410e3e 0x22143f686cf009a 0x84c30b85c10b86) (w 0x27411d80b70dca 0x1b3c039874d0022 0x46026870b0d16 0xaec0658abb1395)) (q (w 0x40c19381010e62 0x1c8438f86b70ad6 0x1efc2dd87610842 0x1a2c00887390d9e) (w 0x9f2039c04d0e16 0x27421089d50432 0x4439c820f0d9e 0x1a2c03982210e9a))) (q (q (w 0x132a008c04d0e16 0x19a039c9370772 0x59409581750072 0x1c2a485930ac2) (w 0x17c400f8079019e 0x6ac4d287e90f16 0x17043c08565003f 0x19b445f82690b76)) (q (w 0x101416b81150d46 0x1c8438f86b711d6 0x13438580110176 0xe60db874f0d9e) (w 0x159400f82e100d5 0x12dc2dd85c10f02 0x1a8c31988bf04d2 0x19b408583230812)))))))) (q (q (q (q (q (q (q (w 0x6dc01c8115087a 0x1d0438f86b70e9e 0x4403984210176 0x13438581ab0e42) (w 0xc8c07c401f8d9e 0x7c28d8403087a 0x13438586cf0356 0x1c8400880730842)) (q (w 0xfc41fd80f8803f 0x1c7c35b832d00ba 0x7c00287390e82 0x13438581ab0022) (w 0x41c00840398d9e 0xdea008c0390d46 0x25a201cc2c10736 0xfbc1f482f307e2))) (q (q (w 0x17fc4d983e680cf 0x4042f0876105e6 0x3aa035c0670196 0xc1c22583fd02ee) (w 0xb9c16e83610a46 0x6a419d87c3131e 0x1adc22986090c66 0x7c39c80110cda)) (q (w 0x1d04367804d0e16 0x14b425a40118e3e 0x2ad4008401f8c52 0x2de52186f8809b) (w 0x3ae0b480c50a65 0x1ed207cc9af1469 0x7f2014c02f0052 0xe8403f412b8436)))) (q (q (q (w 0x5d621282d280ff 0x8220dbc4211569 0x8ec04e421d8462 0xb5e31589ee8523) (w 0x8b421284f90dc9 0x27416b42dd8022 0xdcc08087610bfe 0xb5e53584210e72)) (q (w 0x1432170c01102d2 0xe441cd874d15f6 0x17fc557801113de 0x1ce416e80ff0ec2) (w 0xb5c53582e10842 0x70c06d810285af 0x28c0b48a35032a 0x21fc39884370dca))) (q (q (w 0x1a8c06886f9084a 0x44390866d1362 0x36e16b80cb0a82 0xb8617b83930d31) (w 0x10bc21880470602 0x1d843fa85ff063a 0x28441cc81030aea 0x19421282dd0e62)) (q (w 0xb5c3a0871f01b6 0xb82032c4210e72 0x10bc21880410612 0x1fd42ff8069063a) (w 0x40c2ba87610aca 0x7c2174041865e 0x1b142dd85ff0512 0xe640208aa3065a))))) (q (q (q (q (w 0x1c7c21282dd0e62 0x1ce416b80110e82 0x19400fc19d0842 0x4412080b68083) (w 0x19616b825b0196 0xc0c51a81e1163d 0xb5c06580110e42 0x195c37c401f803e)) (q (w 0x2842034c27504fe 0x34c351801d13c6 0x290c37c80d1048a 0x1094372873115e6) (w 0x32c0088183045a 0x1a2c210873905ae 0xb5c032801f00d2 0xbda008c04d0082))) (q (q (w 0x175c163831d0002 0x243c2d1831f0b9e 0x10bc4a283a307f2 0x215c44287ed0862) (w 0xcb42dd85c10b86 0x7613681c08003 0x2cfa00fc1451191 0x1060b481cb155e)) (q (w 0x50c0ca800d0381 0x1ffc436805f0952 0x1b4031404d801a 0x21b40ca804d001e) (w 0x4fa007c4a90286 0x1ffc04381e91252 0x34020800f02d6 0x4fa007cb3f1062)))) (q (q (q (w 0x20c4007803106fe 0x73c0208143001a 0x343608041027e 0xc62598052801f) (w 0x3405880af0ffd 0x1a041da80c08083 0x1a04215858c809b 0x1361d783b5009a)) (q (w 0x136026842313a9 0x662032c34b0ef1 0x1343408a5d0806 0x2d041e3406993be) (w 0x6740b488f7094e 0x16ec5b88289007e 0x244404980ff0ec2 0x108c340880f06a2))) (q (q (w 0x1634034867d009a 0x2de17986b2810f 0x24442f782bb0126 0x108c02680cb0622) (w 0x19ca043c0870b1a 0x1a3c0438269080a 0x192043c4030cfa 0x1a0419e833f0d02)) (q (w 0x108c043843d0646 0x114c29b4065809a 0x34e0dc84b50c66 0xc8c0698277118d) (w 0x19421e86590236 0x19f4343867f0cea 0x108c0268069010e 0x1a040cc858c80cb)))))) (q (q (q (q (q (w 0x134043806501a7 0xcc40d685a080cb 0x1a2433b813908d6 0x19e421189d5156a) (w 0x21e3468065001a 0x196206dc11900c9 0x26f2043c0db010e 0x163406dc0870806)) (q (w 0x18e4147876e8237 0x23ac1a88911158a 0x3402684230d02 0x19608d8065010e) (w 0x34a043c5010205 0x13602680db00ca 0xdfc008406580d2 0x34e3c1801080d3))) (q (q (w 0xf7a06dca670021 0xa8c299411b82d2 0x38c521413f854e 0xe443cb422d84e2) (w 0x1b7c48d899884db 0x47435f80c904da 0x5143da80250806 0x111411680150052)) (q (w 0x295c0f1813f01d6 0x5a406580f304a2 0x2d5446684991486 0x46c138800d0032) (w 0x2bec14981bb033a 0x3ac458829481d7 0x46407740eb84e2 0x3ac0ef8ad5037e)))) (q (q (q (w 0x204048411b89ee 0x8d40f8408186e2 0x46c12980f30102 0x199a040c27109ee) (w 0x1b2439b86df03ce 0x2044de40918d7e 0x584448892a8103 0x4e410d868881e7)) (q (w 0x3ce3f180f316ca 0xa5409c85550551 0x40c0ce83f30ae6 0x31a079c00d01e6) (w 0x221427f84b109be 0x6b42b985750eea 0x197c371810308d6 0x2d7c0798ae50dce))) (q (q (w 0x3ac1388019007e 0x15c2063c00d0102 0x16742b9815d0aaa 0x31a079c1390206) (w 0x11fc53f40c78232 0x9245578893119a 0x7bc129411b83d2 0x2da42ed4145807e)) (q (w 0x2d7c0a28bd507e2 0x9c408d8ad5033a 0x31c0408aeb001a 0x11ac26640c781d6) (w 0x46e39d8a830e6e 0x10c436f84210fa1 0x5161a282f30632 0x17fc0a283310639))))) (q (q (q (q (w 0x25642ba87610fea 0x2b945af810310c6 0x19e404086e70032 0x516006865f001a) (w 0x46436f8b5f0ea9 0x3400c8ae5028a 0x4bc23141458102 0x92406584830fbe)) (q (w 0x12941078893155e 0x31624280c48377 0x4b412a83d70219 0x6ec56a819d13aa) (w 0x5145af803f04e2 0x340758081018e 0x14e40f2883a8103 0x31613880c5133e))) (q (q (w 0x44c56a80eb037d 0x62a040c0810466 0x15540988b6b02aa 0x31e2ba88050ae6) (w 0x1365af80950099 0x3ae3a581ad16c5 0x12ba086c09500c9 0x1374008412d8806)) (q (w 0x1084201880a828b 0x10fc26481448377 0x5cc38e41bf868a 0x79e15d886482e7) (w 0x2d6a0f7c7e50021 0xec4471410d821a 0x18cc519868c83e3 0x11a456e8a910192)))) (q (q (q (w 0x2c7c0ce84a708ca 0x2abc33780290e4a 0x72c0b481e30dce 0x54c06281c08193) (w 0x2c7c0e984450a66 0x32439286530496 0x64c030802d004a 0x92c0448b1f0c7a)) (q (w 0x96329804f0e4a 0x1c940fa801d139d 0x941288653094e 0x38431e401d82d2) (w 0x194c027801d00c2 0x961ad8010803b 0x24c04b80f50cf9 0x24ca016c4250e06))) (q (q (w 0x1c0c555802d065a 0x87c00784250e0a 0xe6c4f4870c805b 0x1c14381802d0722) (w 0x19f2016c421084a 0xe6c1ce870d0852 0x1c0c21087050722 0x1b5c0518755084a)) (q (w 0x1c0c2108705005a 0x150420a402d884a 0x49c0918416818b 0x1e5437b40c9824a) (w 0x20425081f0824f 0x64e04e82351416 0x420e0c3510021 0x74c00841cf839e))))))) (q (q (q (q (q (q (w 0x7560ea801083a7 0x420fac4ed0021 0x135c008422d89e2 0x92626c80108467) (w 0x42125c4430021 0x134c00842538f92 0x9fe274801084db 0x42147c4ef0021)) (q (w 0xd3c0084293869a 0xb1e25c83588553 0x4216bc3570021 0x17bc00841d983b2) (w 0xb8625c864285bb 0x42173c4b90889 0x133c0084307924a 0xc664d380108613))) (q (q (w 0x4218dc77d0021 0xc44008432793ce 0xcce32680108623 0x26d219dc4b90865) (w 0x15e4008433f8972 0xd3e46d8010869b 0x421a8c4b909b5 0x29a40084357880e)) (q (w 0xd6e529801086b3 0x421b1c80f0021 0x2cc400843718d22 0xe4e320801086ff) (w 0x421ccc9eb0021 0x2e2c00843a59712 0xdbe1b780108753 0x4202cc0590021)))) (q (q (q (w 0xbac00843ab9242 0xeee5b3801085d7 0x27fa162c2c50021 0x162400843c78972) (w 0xf9e273801087bf 0x421fccbd70021 0x1e6c00843fd90a6 0x10264948010880f)) (q (w 0x42181c4b90605 0x12e43c840c18182 0x105e5838010882b 0x42219c8c10021) (w 0x12e418744438c22 0x111625c862a861f 0x42045c08b0021 0x2414008445f8c92))) (q (q (w 0x11fe25c865088c7 0x4224fc6dd0021 0x2b0c00844b19462 0x132626a80108967) (w 0x42146c28d0021 0x12e4189405580aa 0x83610680108627 0x42265c5cb0021)) (q (w 0xcc008427984f2 0xe1625c83848067 0x420ccc1990021 0x12e401e44cd96e6) (w 0x71e0e38010807b 0x42267c64b0021 0x12e454c41af835e 0x1006200801089a7))))) (q (q (q (q (w 0x1ca26ac5870021 0x1aa400840738972 0x135e36580108973 0x4226cc9110021) (w 0x10a400844db92e6 0x3d607a80108853 0x42016c02d0021 0x204c33140119302)) (q (w 0x138e40b810489bb 0x1ba2273c1170219 0xec420584e98a26 0x27c01f44ed8db6) (w 0x1b6c36b86d10fde 0x83c4ce87f089df 0x2754371828108d6 0x20cc1de84ef04e2))) (q (q (w 0x180421285c50eea 0xe441f8842d0c12 0x1b6c20886df0dce 0x2332138c4ed09d2) (w 0xa0613884e915f6 0x1ba436d80f70765 0x436f43bd8a26 0x1b6437084f5013e)) (q (w 0x1ba437383730db6 0xef40b386930a26 0x1ba2140c2810dae 0xa041d8851301ee) (w 0x109419f42818db6 0x13a436d83b1067f 0xebc21584e8877b 0x972208c6db076a)))) (q (q (q (w 0x12640f48ad5033a 0x1ba4466899f09be 0x97637383910a26 0x1b7c12e85630dad) (w 0x1b9c4df86e30822 0x9c4140803f077a 0xcea12ec30d0722 0x20418642719212)) (q (w 0xe444f7428184ba 0x994237844a877b 0x104614484b7096a 0x154c45d82bd13b1) (w 0xcb420881b50362 0x1b6435586e10dce 0xfd428d80190722 0x1b544de80810dae))) (q (q (w 0x180c2e28517110a 0xfc412e83bd0c12 0x3a41af41b18d26 0xcb40dc8bc90efe) (w 0x521afc3910cbe 0x295c37180e3003e 0x12dc12d846b1486 0x180c44286db0efe)) (q (w 0x7e0b48391085a 0x7c0ce8275163d 0x1b9c196805d007e 0x1b6435586e11216) (w 0x1b5c186835f0db6 0x7e34981b10502 0xadc17c840b0675 0xdec4ea8abe8503)))))) (q (q (q (q (q (w 0x17fc410801f16be 0x640d88281085a 0x290a15bc39104ba 0x19e449180cb04ea) (w 0x6418680f7003e 0x10b430487af04ba 0x19e200fc1b10722 0xadc00f80050ad6)) (q (w 0xe4421686090f5e 0x6c4213825d0032 0x1b6c0398b5e803f 0x1ce12e801f0dbe) (w 0x1e941a2896d095d 0x20436b86d10c9e 0x1b9c2018019061a 0x230c18789370cf2))) (q (q (w 0x108420183910db6 0x1cc12e801f0dbe 0x1cc14088e680e7 0x1b6c00f86df0842) (w 0x95a00fc4e904ba 0x12144e482c7011a 0x37c59284f515b6 0x106401e88c304ee)) (q (w 0x144c37486db0842 0xebc1a04073803e 0xbac18582b90332 0x1b444c8408d88be) (w 0x218c00c40f78dae 0x1b8c05c84008363 0x6c44ac82c1068a 0x1cc1c886db0032)))) (q (q (q (w 0x97617c845e8363 0x1cc36d81b111c2 0x6c620286e70cf2 0x2c9424c82f30b69) (w 0x6e418682770a7a 0x10f432f86d70646 0x108420c810f0222 0x2d7a140c07309d2)) (q (w 0x215c04342b78216 0x28241f442c78ec2 0x108420280190382 0xadc08142eb8502) (w 0x3da15bc2eb06e6 0xadc3b085bb0216 0x3de08886d5013a 0x19e45af864f0205))) (q (q (w 0x1b5c37383730216 0x3dc37484190222 0x23421e42b7813a 0xa0420c84210362) (w 0x1b6c04e80f70dd2 0x23608582b70032 0x280207bc2c70b75 0xbcc0e0831d16be)) (q (w 0xade2108b2515b6 0x42c0d880f71095 0xcc408886d70372 0x3de211810f0cbe) (w 0x18a414588f103f1 0x3dc1db82c70b76 0x44436b81b90846 0x3de087865f0662))))) (q (q (q (q (w 0xcc40468281056d 0x236085810f0cbe 0x104c21c843b006d 0x2d7c081808d0aea) (w 0x44408586d701ee 0xde36d810f0cbe 0x69c23681330b41 0x3de2128386811b)) (q (w 0x10d20d8c0ab1001 0x2141dd41f9865a 0x2a12042c0db0116 0x97447086df0722) (w 0xe3a045c3630db6 0x117c179808b03ce 0x10940e083e90196 0xb941b686448117))) (q (q (w 0x2241c784d90492 0x15c045882b0106 0x109436d845f07d2 0x28541dd40578382) (w 0x10b430487af07ba 0xe4436d88d90dbe 0xb72044c05707e2 0x18243d780891412)) (q (w 0x1b6c46c86df085a 0x22602b83f10722 0x14543748403112d 0x1a4c49e87610bfe) (w 0x20ac47b84cf0daa 0xd8c02b83f10106 0x109404484d90126 0xaec35940578382)))) (q (q (q (w 0xb7417983110126 0x22421284d900ae 0x1a4c05e865e80af 0x20d2044c037022a) (w 0x109c02b88bb013a 0x22c04486de8117 0x22602b8b5f0daa 0x22e21084030791)) (q (w 0x8cc1ec81e10a7d 0x126426f83270812 0x1b7c19689950f32 0xfe4373834f0116) (w 0x92c1ba8b5f02a2 0xb04371831b08d2 0x22415d80570032 0x6040ac826a8113))) (q (q (w 0x16f43df8b7108ee 0x221430485c5065a 0x2332045c9ef0c06 0x22c36b826f03ca) (w 0x1ba42078b930d7a 0xe4418685170a26 0x7c07386ab0dc2 0x5ca00fc0730dbe)) (q (w 0x1ce2a082ad08f2 0x1c3a045c21f001d 0x59205ec2db04c6 0x101440540e782ee) (w 0x1ee43a841519012 0x2f416d86ea82b3 0x5ce1c18670817b 0x4aa025c04b0d99))))))))) (q (q (q (q (q (q (q (q (w 0x109455a40998132 0x5de11589308257 0x60638880a302f5 0x1c420f2c1ed0491) (w 0x1bb210fc47d084a 0x1454393425d8a2a 0xa6c14c882284c7 0x9be04e872284d7)) (q (w 0x178c14d82990641 0x178c19042818c32 0xa6445442b78c32 0x87c2a142c7853e) (w 0xb1a10fc29d0532 0xa64252871b056e 0x2ad410f86c30536 0x206c0c0421f884a))) (q (q (w 0x87c14d83210bbe 0xa3c13141818532 0x17f40a38a030572 0x2e4183860b0dda) (w 0x129421082970812 0x60436c824b0886 0xae417c8a70843f 0x51c0348a030066)) (q (w 0x110c25282970bfa 0x51e0c086d90496 0x51c17d88ab1621 0x92c252821f0552) (w 0x51c26b825c843f 0x87c20183ff0e4e 0x108442e81810db2 0xa6415b8794828f)))) (q (q (q (w 0x87e38d829f0536 0x1efc04e820f0725 0x1b6400686ff0b82 0xa6c19087f50302) (w 0x1b0c1408459025e 0x1c8c14f871b0532 0x51e0a381b7043e 0x19fc39180930439)) (q (w 0x206c1ce839b02f6 0x1d6c19685df105a 0x1b6414e829b0532 0x1b640ec87110302) (w 0x87e0a387150302 0xcb4416839b04dd 0x87c14e829b0532 0x87e38881470e2a))) (q (q (w 0x60436c81c10631 0xbec1fe425d843e 0x92c22185fd00b2 0x1c8c3ca871b1382) (w 0x1d6c2ef88d504ba 0x1b6414f829b0532 0x10940a387150302 0x1aca0a3c21f0382)) (q (w 0xa641a4867f012e 0x9ac0bd421f8536 0x5a447f417b884a 0x60436c85170dda) (w 0x51e0bd8093028e 0x51c212821f0e21 0xa6404986b2828f 0x6ac515417b8536))))) (q (q (q (q (w 0x2ad436183210bca 0x3437f829b0532 0x5ec0a381810db2 0x3640708014828f) (w 0x5ee0a08489027e 0xcb433d81150671 0x145c06588671246 0x18642f1861b0f5e)) (q (w 0x1d7c3148bb1146e 0x11ac09782c108ae 0xb8a0c0c09d0a3a 0x454096867b068a) (w 0x27428e83030a2e 0x87c50d8338843f 0x18a45d88a370302 0x18643af85e312e2))) (q (q (w 0x8c23582c108ae 0x27437585290a3a 0x4bc0a0817b1006 0xb9c244800d0a2e) (w 0x12f43cc4141889e 0xce4222832d106e 0x8c04e851d08d6 0x3620c0c12b036e)) (q (w 0x1cac03082c114ea 0x6dc2da832d0d7e 0x65424c82f3033a 0x1b1c29989e50f6a) (w 0x12240a0818102d2 0x36622782e7094e 0x14fa0a0c4a50291 0x18120a4c36d0836)))) (q (q (q (w 0x81c10582890406 0x1dc43b0820f0b76 0x5a40ca819d0202 0x50c43b8183001e) (w 0x8141284181894e 0x122403181cb0052 0x1b40bd81690f6a 0x5ec0b487b5032a)) (q (w 0x3640e24029894e 0xa6173802900c7 0xcb43cf80931145 0x275421083390c62) (w 0x27428b81430256 0x2872014c0290302 0xfb2095c0e302da 0x2ac1f5873d0ba2))) (q (q (w 0xae43fe82f911ae 0x1ca4212834b06a6 0x1f0453741958a26 0x2ac1f688150e1e) (w 0x144c37483030ffa 0xaec05b42038126 0x80c1a980f707de 0x4e41c884250126)) (q (w 0xc0c1738153007e 0x144c37489bf0e96 0xe44212838a816f 0xfc4459818c81ef) (w 0x235c1f5815d0e7a 0xb2c15c82f914fa 0xe443948425071a 0xfc09c80f70696)))))) (q (q (q (q (q (w 0x1d2c18182e702a6 0x1ff428986e9137e 0x144c05b80f706a6 0xe343b68026816f) (w 0x12541898671062e 0x62c0ae819d035a 0x4042ba8805031a 0x4e41738391084a)) (q (w 0x9e28989bf0e96 0xe341a582cb0571 0x1ca421280270716 0x54c01f85130722) (w 0x9e18189bf05ce 0xbcc1f281e70711 0x32c1c88425004e 0x11a40c28b02804f))) (q (q (w 0x131446a84551032 0x24c08284e30ae6 0x32c07087fd004e 0x54c01f8139016e) (w 0x1d2c17383910606 0x4ac28986e9137e 0x128c24a40278606 0x2de0b682fb14fa)) (q (w 0x2c41c68893129d 0x144c21280b70ffa 0xd5418189bf05ce 0x1dc205bc391004e) (w 0xfc4a7820f0cca 0x1ff40588029071a 0x1c3c05b80cb01c6 0xe44013800d06aa)))) (q (q (q (w 0x9e2898303084a 0x3438786650025 0x15d43b088050b76 0x2c4014803f0202) (w 0x32c07080e30ffa 0x52009c5130606 0x2392014c16d166a 0x2be2a88353015e)) (q (w 0xfa205bc8930605 0xc0a07bc34b0562 0x82c0148105941a 0x144c39480b70412) (w 0x4c00580b10606 0xa605787fc8017 0xa40b6810504b1 0x4c18184250016))) (q (q (w 0x4c4a885130306 0x2874181400b8606 0x2384526873c8027 0x9c394842512f2) (w 0x1ff428982f905e6 0xc0c00980e107ca 0x229a009c51305f6 0xa62b984bf0eea)) (q (w 0x2be00984a3078d 0x32c51480291171 0x32c11e873c8053 0x1a3c1dc843c816f) (w 0x2dc46287db0052 0x9c189831507d6 0xf1c289800b0dd2 0x4e05784250026))))) (q (q (q (q (w 0xe341f680290405 0xd2c15c82cb0ec6 0x1ba4013842512f2 0x540b4803f0016) (w 0xc0c0b685130e52 0x9ec1f640298026 0xa447083b30e7a 0x4e421288b70e52)) (q (w 0xfc4f284a50e96 0x1ba4181801302d2 0x3ca014c5130016 0x29e40498203049a) (w 0x25e41a582b911d2 0x4e401487db0762 0x1ba44f284a50e96 0x540b4803f0016))) (q (q (w 0x144c3948425116e 0xa6009830302da 0x9f43aa85690e1d 0x574013809302e6) (w 0x4c1818169007e 0x21143a540af8a26 0x1ba405789f10202 0x5a401f815d0016)) (q (w 0x1ca421288b7002a 0x144c009830302da 0x4c18180cb049e 0x297a057c42507d6) (w 0x2c374819513e2 0x544bc83db0566 0x5b42898729116e 0x2bc21280130606)))) (q (q (q (w 0x265c4e640af8052 0x1cf44f284a50e96 0x1ba401380af06a2 0x5a401f815d0016) (w 0x4c18185130e52 0x23543ba84ba815f 0x1d5c5cf8624816f 0xcb44af84b702fa)) (q (w 0x2c544f7873c81e7 0x9c05b874b094a 0x166c05787db0a26 0x141205bc59f0fda) (w 0x2c54234873d01e6 0x1d2c25282cf08ca 0x18a405b812f0272 0x1aec2cd87810eea))) (q (q (w 0x2c37480270e8a 0x22dc00a8169007e 0x5b42898729084a 0x1f6c01482fd0026) (w 0x1eca057c303015e 0x144c4ca89b702fa 0x2c54234873d065a 0x1d2c25282cf08ca)) (q (w 0x1aec09781310272 0x2c37480270e8a 0x22dc00a8169007e 0x5b42898729084a) (w 0xc0c01482fd0026 0xfc0ae80af031a 0xa6009830302d2 0x4c014848b1629))))))) (q (q (q (q (q (q (w 0x24345128ab2815f 0x9c33880af0e7a 0x2be289802905e6 0x4bc09c84670e95) (w 0xbcc0138a4c816f 0xaec05b40278052 0x454026859d0d66 0x1ba405780270e7a)) (q (w 0x1234179815d0016 0x4c0b4803f0916 0x2e28980290606 0xa94009c32d00d5) (w 0x66405c88e0804f 0x227411940298382 0x70c097824b093e 0x15543ba81fb03fa))) (q (q (w 0xae420082c8815f 0xe3a05bc425109a 0x3ce21282cf0382 0x100405b82930715) (w 0x36a05bc425109a 0x213402c83bb0186 0x3cc05b8a4f084a 0x21e202cc24b094a)) (q (w 0x121446140b78576 0x4a45a186b48187 0x75400a41058246 0x92c24784890732) (w 0xce435f822308c2 0x1d843fa85ff153a 0x27406881010aea 0x1c5c379869d0cce)))) (q (q (q (w 0x1421280230a82 0xb5c18441298842 0x123c0398489002a 0x1ce2a0844f0496) (w 0x1d24440839b0f2d 0x17fc3c283288257 0x4c62f288570f5e 0x4c4095c8670255)) (q (w 0x108435f84250046 0x4a4210800500e6 0x21ac297800e80e7 0x14c3e782bb061a) (w 0x180c3d78885146e 0x11140c184310c12 0x4c401186bf0256 0x4a400284250046))) (q (q (w 0x27403984210d7e 0x1ce210811d001f 0xd6c06d84430fd5 0x32c32940db84a6) (w 0xb3c034411d9332 0x1ca034c0f3005e 0x20c01240f38226 0x4a610685428107)) (q (w 0x1a095c0a70715 0x51c2a74007828e 0x54e0a385cc8263 0x174a0b9c1470b45) (w 0x51c591417d828e 0x6560a38b8c830b 0x35a0f3c14713b1 0x51c0ab40d7828e))))) (q (q (q (q (w 0x80e0a389c282af 0x1720bfc14702fd 0x51c07d405d828e 0x8160a3845281f7) (w 0x57a000c1470001 0x109426c414787e2 0x22e006808a82bf 0x123a103c39d152d)) (q (w 0x109407b420b8952 0x146253805081ef 0x83636f898f0cbd 0x87e34785b11335) (w 0x1eec44184e50029 0x1bf2118c3490462 0x8c639482310522 0x1cf400285b10ea9))) (q (q (w 0x8ce39a86e90146 0x27bc30487af0239 0x93639a85b1047b 0x1c3c04f820f1519) (w 0x27e0b487290226 0x3844e788cf0ea5 0x27c117865305e6 0x1d8444287f50b76)) (q (w 0x1ca408e81690aea 0x1ba4119824d0a82 0x27e39e832d0e6a 0x1cf4212823d0e69) (w 0x8cc04f83910842 0x108421286e9013a 0x27c118821e813f 0x108439e84250e6a)))) (q (q (q (w 0x144cd868e813f 0x87e39e81590e6a 0x1a3a117c78f0599 0x1ea118c735138a) (w 0x183c2348b031602 0x1d143c4828b0a0a 0x3438787510d76 0x161412086fc80f7)) (q (w 0x96c04989af0f3e 0x50c4ed8a6d0c4e 0x1ec10787bb0e52 0x17fc41086010eea) (w 0xcb44f786090b8a 0x1c3c10f82310e6a 0x1cf404f8159001a 0x1d2a03dc4250842))) (q (q (w 0x27bc2ff807b03f2 0x109404f81590e6a 0x29b203dc4210e7a 0x1cd20a1c83103be) (w 0x27c0ac873d0af6 0x108403d86e9084a 0x27e0e083e880f7 0x3438781d904f9)) (q (w 0x22c401f41f98dfa 0x150a0fcc6fd03f2 0x7b420b821f80f6 0xdfc0a681d90726) (w 0x53611d81f90726 0x7641bf80550411 0x15411d81f880ab 0x6740cb414d829a)))))) (q (q (q (q (q (w 0x13c3b085bb0512 0x75c06587fd01fe 0x24c0b4825b08c6 0x7641bf820900aa) (w 0x7e40a6800d0e1e 0x28c16f404f8476 0x87a0cbc735029b 0x1794102803f094e)) (q (w 0xcbc35d874510ce 0x1ba4006870f0e6a 0x8542604197832e 0x7e60d5815683af) (w 0x520a0c1690281 0x275210fcb4f074a 0x25fc5a289bd07ae 0xabc15684a50f52))) (q (q (w 0xa8410f81cb0546 0x502118c015088e 0x8c400a84470542 0x93c4654141843e) (w 0x541528447028a 0x9c40041458a82 0x144c40587290806 0x9e0a280150a82)) (q (w 0x5401384d30749 0x5164f28080804f 0x23ec10384250fd5 0x18342108801000a) (w 0x8c601385430282 0x232a119c015027e 0x1faa0a8c42102a2 0x26541f8839b08be)))) (q (q (q (w 0x200424c846b1086 0x2740a887a30e4a 0x54151823309a6 0x9e0a0860d004e) (w 0x506405840f130d 0x19ea119c16b120d 0x8f637d88990b8e 0x9220d8c0a70361)) (q (w 0x1a120f4c1e903be 0x246415c424180ca 0x92126c425109a 0xf41ac4025814e) (w 0xbda053c447084a 0x1432003c0070bb2 0x8c389822b16f6 0x2baa127c4250032))) (q (q (w 0x1a1421285b109ee 0xb9c4e3884284a3 0x15041ea883308e6 0xfc428484690d02) (w 0x1a142d88251126a 0x94e1c8842515d6 0x966212809d15d5 0x96444983db06dd)) (q (w 0xe44286893504a6 0x2bac34285b104a2 0x146c1f64251884a 0x224c286425184a2) (w 0x94e1b781f507c2 0x2bac1c8825984b2 0x93a128c251084a 0x10945758251073a))))) (q (q (q (q (w 0x144c03d424f8722 0x24d418288e284a3 0x27428983910e7a 0x964212824f15d6) (w 0x93e1c8842515d6 0x18ec0ff81c3037d 0x108412741bf8272 0x51c4e88102849f)) (q (w 0xc1417741478442 0x51c04980231666 0x1ccc00687030e6a 0x10943958513084a) (w 0x93c4cd873a828f 0x1dd440d83c084b3 0x9742b9856a84bb 0x96412ec24f0442))) (q (q (w 0xb0440f42598116 0x93c12e87490ad6 0x1c14555823684c7 0x34212825904c6) (w 0x51e1278147012e 0x1b442aa881b13f5 0x1b9c2b580810ae6 0x145c5af80190df6)) (q (w 0xf0c10d88d2846f 0xddc3824259861a 0x8dc12c808104ba 0x645af851300f6) (w 0x51e212824f028e 0x23b426f83450751 0x1dcc2fb864705c6 0x1d2211bc22103b2)))) (q (q (q (w 0x109439983df040e 0x1ea12ec14704b3 0x97637d825d0a2a 0x17fc21689931091) (w 0x1094399856b0ec2 0x51c127825d04b2 0x92c31680da84b3 0x135c0ec871303e6)) (q (w 0x1cba06dc4250046 0x8840a380db0f0e 0x964212800d0e06 0x7ce196822e81b7) (w 0x133206dc9c501b5 0x14843d6422f881e 0x966110827313e6 0x34412ec40f0d39))) (q (q (w 0x1cac1bd896113a6 0xf7c39b4263884a 0x1bcc54e82630582 0x51c1278097046e) (w 0x1cec11084250e56 0x36e00680db0e0a 0x10945af81f30031 0x81c371422181b6)) (q (w 0x1fc2288736846f 0x206c05785050132 0x26610d87750aaa 0x1cec04c85730205) (w 0x93c5af82210dbe 0x109406d8019028e 0x93c3aa40998842 0xfa057c4210d0a)))))))) (q (q (q (q (q (q (w 0x2ba06dc8b10eee 0x75c1bc40af8132 0x51e3ba85551036 0xea20ebc9570071) (w 0x154104827903da 0x27ba0ecc1d906fe 0x1edc5af41ed8c02 0x93c06d4209884a)) (q (w 0x83c33e84210d0a 0x2640578a610412 0xf7c0c7868881b7 0x1a14341824f01b6) (w 0x2bc5af80990842 0x2641f640db884a 0x83c0ec8a5c8413 0x2642128b5f0412))) (q (q (w 0x297406f828c83b3 0x8240ec89770ce6 0x24c5af80db00f6 0x93c2108685015e) (w 0x2be04c867d084a 0x16bc5e68bb31561 0x92c4f786090bfe 0x2d7c0eb868914c2)) (q (w 0x19e4341868d049e 0x19ec2108685001a 0x26421280af0102 0x13ac19784c281b7) (w 0x40c3b085ff0862 0x1a145af868f0d1a 0x1094341824f0842 0x26406d80af001a)))) (q (q (q (w 0x3ba057c09d0133 0x26f427b83d71126 0x2bc2108099084a 0x224c03a40af84a2) (w 0xdbc1b283e1079e 0x26421281f504a6 0x26404e80af0842 0x144c040807a80eb)) (q (w 0x412d89da8133 0x23fc0658aa715f2 0x1cac34d81811162 0x64399872d0e06) (w 0x5645c98169027e 0x1421284450a26 0x6743de40af80ea 0x32c553809315f2))) (q (q (w 0x60445888ff018a 0x140b4813f0116 0x38c130408b80ea 0x7432987b501c2) (w 0x15dc1b5401d827e 0x31608e87610b76 0x1d4002808b106a 0xe6c3828425088a)) (q (w 0x109422280af003a 0x8a00ec075000a 0x2be21280190116 0x1ebc08180930285) (w 0x22c19c89ef0c12 0x7b2045c075000a 0xc3428e863f028e 0x3fc0658a1c81b7))))) (q (q (q (q (w 0x36e06d87d702d2 0x2bec50e83d71409 0x36c051830d02d2 0x16fa06dc51300f6) (w 0x1bcc1b580a3028e 0x1cec38285770dbe 0x1d4002808b01b6 0x760578517003a)) (q (w 0x144c09f815b00f5 0x1d4002801d013a 0x8c0b78162803b 0x109400c8075084a) (w 0x122421b80748117 0x1b540a68660815f 0xf8c32940db8dee 0xb9c06d80ef8a66))) (q (q (w 0x2bc09f86ee81b7 0xb9c244808b01b6 0x7428b8075000a 0x1407786f28117) (w 0x22c173851700ea 0x232407c408b803a 0x14cc0bd816307c6 0x18c2448075027e)) (q (w 0x2be1738075000a 0x1bdc37d84d10c25 0xb9c03a800501de 0x7404580af0032) (w 0x31436f40db884a 0x6406d87050de6 0x1d40028425015e 0x22e28b808b003a)))) (q (q (q (w 0x22c04e82e701dd 0x108400e8075000a 0x494091818c803b 0x7407980748117) (w 0x3160848074815f 0x1d400e8109015d 0x76212801d0132 0x101c11684c90a75)) (q (w 0x82c10f4099803a 0x92c008848905ae 0x27403a8005003a 0xbc41d682888023) (w 0xae4038806f04b6 0x12840ce805b0a76 0x5ac1a283e107a6 0xbec119805f0b5a))) (q (q (w 0x132c153824905aa 0x8b43dd84470126 0x1c6407a81cf07ce 0x7421285410452) (w 0xb423a8075000a 0x8c03a801d001e 0x741178011084a 0x774318896080df)) (q (w 0x5ac02d85150196 0x24c17d805f0096 0x8c2a080f5086e 0x741d2807b084a) (w 0x1d40078075000a 0x162a007c06f0022 0x1094011849105be 0x3d40498a9d0022)))))) (q (q (q (q (w 0x41c00e806f00ea 0x1ca007c075001e 0x222025c01d045e 0x6e426e405b8146) (w 0x92202fc289050e 0x14422382d703aa 0x1400e822d0132 0x180a028c14f00ea)) (q (w 0xda41c8842d0ece 0xac0cd819d005e 0x136c0f184990906 0x20cc25981e90492) (w 0x8b42a083f107a6 0x1402880610132 0x3c1d2804b00ea 0x352017c011003a))) (q (q (w 0xe442dd806f9042 0x289c0ce83690512 0xac0cd82b9068a 0x132c124825b03d6) (w 0xbbc5ea853b0906 0x142a088c30bd2 0x26400e822d00ea 0x15dc11c40098012)) (q (w 0x924379869d0dbe 0xb400483d3005e 0x18411684250046 0x3c00e83a500a2) (w 0x12c03a80050022 0x1242004c01d045e 0x117445285f70072 0x16c03d84250046)))) (q (w 0x442128023003a 0x2454e8009001e 0x242c25083aa8013 0x274004400f879a) (w 0x28741f082488013 0x5a400e81d315f6 0x24002c075000a 0x4641387ce8013))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,97020872361594808242454557),(2,15034212539),(3,2804242887868810346502),(4,15034212544),(5,16913195123),(6,1581239),(7,9335174016914280358002),(8,47832514355238),(9,14899888225),(12,14362787926),(13,139104060137642),(15,119309226369078),(16,626472924513693461712236642456),(17,14362820694),(18,1035946122064060530),(19,94018043199622),(20,1013430876867412082),(24,57179302658065),(25,896319142465953906),(27,123707273224246),(30,122058274218099),(31,1425454),(32,968374535333167168),(33,9335174025160617844889),(38,8301877106365375635479),(39,1135009922716500082),(41,22414934033),(42,846779546632380530),(43,118209714733110),(44,127008022642802),(45,837769593900163095),(46,3689785714487662600226),(47,96723216019022087591567420),(49,1035930181158953075),(50,123709487775768),(51,999914576332726352),(52,127008022519922),(53,122059884339280),(55,15238046532859849269330),(58,1826968),(62,4612231018311381049395),(63,12618117929805699014681),(64,139102583791803),(65,1035946122198278258),(66,124259243548786),(67,12323713192791696400464),(69,20267261987),(70,56630217924649),(71,999920077314154653),(72,69521499588936998782238807),(78,2039994),(79,999920077984972914),(82,9150621010532305518689),(83,7932937707547259912326),(91,1612398076126617638),(92,15101214925),(94,1135012671697158205),(95,56630687907862),(96,8486515702033475453042),(97,139102986526891),(98,14966857885),(99,1292580925502513193),(100,30239724167190),(105,139104932872306),(107,17530678889124769464139782),(108,100617058934887),(110,7416487435122425118868),(114,102265051635847),(115,1342132616232787978),(117,76170812696472137918234641),(120,35737819283481),(121,1004408832259227801),(122,100615582826610),(123,126458267345050),(125,15054128499942016950360),(130,196828017123363),(134,123705259122711),(141,614087780985137541250898649135),(144,26391433527322),(147,108207347195519275251580986),(148,999901933895573618),(149,8191327264458147045523),(150,139103322128538),(152,1823976541990764550),(158,139101174431920),(160,139103120679098),(162,139104194404539),(164,9335115470120399896733),(168,15101092026),(169,1787984033285242952),(171,15975330763532558262306),(175,118761685434482),(176,26391433527318),(178,1342104577746755594),(179,1116992773347090489),(185,1747451636638908488),(186,1035946125889290374),(187,136901748514951),(188,4362559535),(190,1837523629186318408),(191,1860211499453505570),(194,1841990941238583302),(195,1360122824748253222),(199,56631359111255),(200,1892577),(201,139104932610241),(202,1751930493898776586),(203,9298122851646505230353),(204,990910679707304050),(215,69520134538887693346193522),(216,8265109703064537874528),(217,391843957598208026),(219,1843375),(221,16980385987),(222,9150422813657874776121),(223,886458763679773548573985464342),(224,14430134386),(226,126456320385126),(227,6862796847897752903769),(228,67707852753721205614714937),(230,139104060448956),(231,12282388594),(233,12550824050),(237,3837386685925720252463),(238,1135033562417520711),(242,115461405950066),(243,15052993577442286829597),(247,1139547609016713330),(248,9335174015815440154808),(249,53332152623126),(251,511841506800300719987525046715560516452374),(252,1950113618595274786),(256,9150449853955188408377),(257,15052993577442018426905),(258,15975330763532491046929),(259,56631359103001),(262,12987516734273277886518),(264,931042139757982528364947710013),(268,136904634204339),(270,1121496924475826326),(273,183625354764305),(274,297135834677153674679864803352),(275,74961887327292795073855544),(278,16980549746),(280,783720353205665926),(283,8486321982370728034329),(286,614074480144493365903556558903),(287,35738087710746),(288,118207701319704),(293,15504007282),(294,968390482211733654),(300,37783396411920547626623001),(302,1139533865858891804),(303,9298023790046486437952),(310,124808731189362),(312,8191345279956436992115),(318,102816283107375),(319,139104933027954),(321,7158178974346951868550),(322,4464634540573453647919),(326,842273745968218226),(341,1585335794821365789),(346,138550948626460),(353,1013427576856035351),(354,139103389048946),(360,8781695141208057888977),(361,8486502191235264069766),(363,14161174642),(364,202317387800593),(366,118211057238130),(367,463924093771759633),(368,1103499570611110003),(369,1540297598853333017),(371,15436898419),(372,122059347435603),(379,181424519471114),(385,16912957555),(388,15168323698),(390,102266796138550),(405,121509458231453),(409,9335174016915689980018),(410,1116998270905163831),(411,1139534415347073177),(412,123157785501792),(414,1013426478418247825),(415,1139528916983570547),(417,122060555313227),(419,1540294300318351379),(422,8486344548204064129138),(427,9335070436872905252978),(428,15168364658),(430,103375628089502813068115986),(433,118761685311602),(435,139104932905143),(439,136903292051570),(440,134155586953330),(447,842274297670066290),(448,13623672858),(450,8191318250108308570227),(466,1597554),(472,1121515618656944322),(473,977399330331181209),(477,118207835979890),(482,544992185129943078),(483,129755929460851),(485,1585333595798208599),(488,4464580488032076292121),(502,138548666589208),(505,1035907085977919535),(508,139104932913266),(512,1040450824625995890),(522,1135029166250483827),(526,103913982795824),(532,136903694426226),(533,1139534415011578050),(537,69520134534379144305754226),(544,23757471843),(550,13208337187767973240879),(557,9298194926832661831741),(559,120960709116018),(561,842273747041992818),(568,13282196222757367775272),(574,47834259308599),(575,123709890707571),(585,1139528917520498842),(587,8486502191785355919569),(590,544992185599787056),(597,999920070468231223),(599,123709823795354),(600,846779546565034098),(604,1139547609688113266),(615,118208037216370),(618,1013428123927109746),(619,102816619257970),(624,139104597319885),(625,247725469846421526),(627,123708010586135),(633,8597218688323234226386),(634,1139534415347245250),(648,8191345276106266869906),(652,224308694499386),(654,136351925076083),(660,126458267099283),(661,309521583406453126157295878199),(664,616561242880162815798276448391),(667,1818670),(677,1747451633954258978),(678,282280554242609088729612304402),(680,8486502191233452327059),(681,1842027226129039394),(682,3449143),(685,3547439),(687,66526292525081),(693,19193847833),(694,11677474865),(695,157786898563120),(699,9150593972441799458873),(702,1787984030600593442),(703,1805998429110075426),(705,219910647988282),(709,138550948528144),(712,3219755),(718,25841342136342),(720,468418344933253158),(722,103371348841231314441519126),(723,139104932790425),(724,59377990189073),(732,35737886384166),(734,1657384043010334767),(738,3547457),(746,3285347),(747,3187019),(752,5369315354),(755,3187027),(762,1657384043480096815),(764,1441218405574606903),(765,1540287703315832914),(771,122060556353741),(775,1842027227538399266),(777,4464630036426218209367),(783,36271648796553706417479720),(784,292766964886224918),(792,9150593984536695742522),(794,623991300118711864744724520982),(795,29058850871),(797,13208332681419566800943),(798,1116972981198831736),(799,105565599457344),(807,86749762600709384632279065),(810,1441187618846343197),(818,1135012667535532079),(820,292766964282212369),(856,1035943925054292115),(863,15033565265),(872,1116998272919207993),(873,113648177664765879021682744),(929,69520318997255801788555286),(938,6510280726),(940,105562780344367),(942,111228259737975696661471312),(944,3383583),(945,999917328266371207),(948,1117019166458323040),(949,9150621011629736509529),(952,35737886392346),(954,3449209),(955,436897546729095215),(957,8486502173637977514081),(960,3383599),(962,1585333595798167632),(963,544992186270679065),(965,292766964282245137),(966,7932964743439346491536),(967,2891798),(969,122059885224090),(971,53332220182554),(975,436897547735482390),(976,56630687973431),(981,157783073046566),(983,3547423),(984,3547162),(991,175926222979119),(992,94011398602774),(994,8191322754810400415879),(995,53332488413209),(997,6510166038),(998,999917328803635350),(999,19193847863),(1004,19193585689),(1005,138555109081203),(1006,995401079087431744),(1007,252231818252861462),(1008,7084297404314104045593),(1009,26391433494550),(1011,2629654),(1012,35738154827798),(1014,3514721),(1018,3481935),(1020,436899746758737942),(1023,864771402066083904),(1024,1008886590141939808),(1025,837749804301860922),(1026,3481903),(1030,3383607),(1033,9150404794861318774800),(1036,30790016876566),(1037,3449175),(1042,4464575989931013840921),(1045,819735405792378934),(1049,139103053611202),(1050,9150593984536427307062),(1057,59380608016476),(1059,1139516821147631770),(1062,122060220686486),(1063,166030618255402),(1067,3383631),(1068,237501491314705),(1069,252231819058167830),(1073,48384350666777),(1074,4966629402),(1075,183625354764368),(1076,183625354846295),(1080,8486322008206566809616),(1082,139103389196475),(1084,1612355193964904486),(1085,35737886392342),(1088,1035930179346415643),(1090,3481969),(1094,968389932053258440),(1097,12550873242),(1101,11879448623),(1105,12282282134),(1106,3547158),(1107,13872496542762075086873),(1108,13208332681418425950255),(1114,9335052415876587913410),(1116,544965794837250073),(1117,6510280774),(1118,7084198299829709168678),(1128,16980074653),(1130,3449191),(1134,30790016876569),(1135,8191349782456284315798),(1139,1121520016837673154),(1145,463901551636111385),(1147,122059885076619),(1148,66524144779289),(1150,2250768520160596934678),(1157,1121515617918664857),(1161,139103120760986),(1164,999917328870744214),(1166,396364601467551766),(1173,30790016974870),(1175,1441220604597829661),(1185,139104194674893),(1188,1117016410699268112),(1194,3800277004654618165270),(1196,66526292623385),(1198,911200341774165260861761716313),(1200,396364600662245398),(1201,14831853590),(1210,8486466144289054720050),(1211,4612122915974116999197),(1212,999917878962176135),(1218,23623114844),(1220,122060556165259),(1221,4966268945),(1228,157236001693722),(1232,1139540462862344349),(1234,166029410254865),(1237,544992186270933072),(1239,873796744135131270),(1246,139104932823227),(1258,1892574),(1271,23623114840),(1273,4464548965583463874585),(1283,1139516821147566234),(1285,139104932954299),(1291,139104597409985),(1293,22415155270),(1294,12550750362),(1295,1049465171914449046),(1296,1013412180471005208),(1297,138555109621880),(1303,1121530462130856089),(1309,1441220604597764125),(1310,35737886384170),(1324,1950102622337900556),(1326,138550948593688),(1337,138552827338838),(1339,837748699420827695),(1345,8486511180284925698087),(1347,22415155274),(1348,4697833489),(1349,138551350526011),(1352,202317119225873),(1354,35737886384150),(1355,56630755123225),(1358,138553499009120),(1359,183625354764362),(1365,1035945574924869696),(1370,1818799),(1378,67103352950441142543122578),(1385,13577348633185682464815),(1393,9150422813659485626426),(1397,1117015867252736089),(1407,1135033558256771143),(1409,1135043460975263849),(1415,819740354534367366),(1416,123709823729818),(1418,15973753047),(1421,9150548930945954291766),(1422,1693419988130259000),(1426,999920077112828061),(1434,842274297670328455),(1449,1139516821147631786),(1454,963872585039691799),(1455,117659959230487),(1456,8486186851289478258711),(1458,9150620988537844391975),(1460,6510313494),(1461,1396163716999208998),(1474,292764765258956817),(1496,202317119365137),(1514,16980345011)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575554 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1d407980c50011 0x1621080050012 0x2ad2004c3a302f9 0x42c571401d800a) (w 0xc941fb842e8057 0x154c10180fa805b 0x7401f402d805a 0x43f68784805f)) (q (w 0x1e3a000c32d0b86 0x3b40678985032a 0x1e7c1d381e68073 0xe9c004404b8ff2) (w 0x6542f0879705ea 0x183c2a580390096 0x17e41458265036a 0xe600289d48013))) (q (q (w 0xae421e82ed05a1 0x129420189430802 0x8a025c0050496 0x48c0c340518776) (w 0x168409788a280c3 0x1dec01f80a90356 0x209433d846b00c6 0x1c600286f7065a)) (q (w 0x1c436a82010011 0xcb401e86950002 0x1ab437a851d0a36 0xce428b80050072) (w 0x1c60cb86708013 0x2292004c0090605 0xfc06c830d021a 0x6f436982850c8e)))) (q (q (q (w 0x137c0e2846b0a2e 0x1ce181847f0a76 0x16a431980e914b1 0x198419881b91522) (w 0x14f424c8073022a 0xf434a847f04b6 0x71423585170606 0x2574282403d800a)) (q (w 0x17043ba8885163a 0x1423582870b7e 0x1984102885880e7 0x18c08a803f0ada) (w 0xf40398201037a 0xc0c37a86ad08d6 0x147428b81c508fe 0x2631f80090072))) (q (q (w 0xf629e82110a75 0x1792031c40304b9 0xfc0d58a9f02ae 0x1435686f5156a) (w 0x14058877a80e7 0xbcc3e586f280eb 0xeec16e812d0126 0x1ee37e80cb0382)) (q (w 0x1ca044c39b1175 0x1bcc20183eb05e6 0x1bf406582c10112 0x1bec03d80230dee) (w 0x1ce00280390012 0x14da03dc0750775 0x14039808982f2 0x24c051805080e7))))) (q (q (q (q (w 0xf612d803c80a3 0x1cdc34481150cd5 0x2be47e86208133 0x932062c4030051) (w 0x144417c84810292 0x17e441988b504b6 0xeec0af89190106 0x5040e0805706b2)) (q (w 0x140094083800a 0x100c08785108027 0x2ec433080130de6 0x140808575110a) (w 0x1bec0e0852908d6 0x17542c140cf8dee 0x15cc46a81270882 0x33c01182c10202))) (q (q (w 0x14da067c6fb0dee 0xe40678005047e 0x117a067c00900e6 0xe3c19582bb0702) (w 0x1ec03a80e51232 0x1ee00281c10ef6 0x71c1e582e90bf5 0x1bf206ac0050ef6)) (q (w 0x22600280cf0112 0x1bca067c0130e75 0x20c04980af0026 0x1d842dd80cf042a) (w 0x20e02b81c10202 0x26141c883f10331 0x31404140d993de 0x1cea041c0050282)))) (q (q (q (w 0xcd440981151436 0x1b9c16080af0446 0x22401c87490df6 0x1cc07f85750fea) (w 0x3a61cd89ee81b7 0x1bcc36f8577015d 0xf408a805e81db 0x146201ec6e30cf2)) (q (w 0x2bc14586f50c1e 0x100c327803d042a 0x41406d80e901da 0x235444285bb0bfe) (w 0x15cc2ba87610eea 0x20c011805b01fe 0x2404480730072 0x18242e28654807b))) (q (q (w 0xfc4206842d056a 0xecc39e82f908be 0x1a3c0af83910772 0x24c05180950046) (w 0x1ca43748215015e 0x22401e86fd0ea2 0x200a01ec00900e6 0xb7429480b105f6)) (q (w 0x2a407a405f8776 0xc8417980d480e7 0x1d8440d87f50bfe 0x2972041c5730aea) (w 0x18c43bd825900e6 0x17c01186fb153a 0x226002851b0196 0x15cc179881b0b49)))))) (q (q (q (q (q (w 0x77437b8103017e 0x146c065805f0046 0x11c00340af800a 0x1e433832105fe) (w 0x179410281150b15 0x2840db803f000e 0x224057807916ba 0x32c02f802303ba)) (q (w 0x1bdc35686f50a36 0x1bec1d2807a808f 0x2f40de862080bf 0x237c2028093015a) (w 0x17c54e80290172 0x11c1d2851b0382 0x1401c8009007a 0x2a7404181008053))) (q (q (w 0x8c0ee86f70df6 0xbdc001835c80bf 0xbfc0b985d70bce 0x15cc40d886510ce) (w 0xe5407f85750fea 0x1bdc37a8961073e 0x198203dc51b03ba 0x42c08a80bd0f16)) (q (w 0x2d7428d81b7007e 0xa4011805f00f6 0x146c01c86fb008e 0x1a014c009007a) (w 0x145401440478142 0x940534029807a 0x14844f9405f8156 0x107c02f8a5d047a)))) (q (q (q (w 0x1b5437d851b0de6 0x1f9c2fc405f87e2 0x3dc02f8405017a 0x27c3c9809305f6) (w 0xe40e083bb05ba 0x1bec004803d0a36 0x1406580290daa 0x1bcc318852a80bf)) (q (w 0x297203dc0230df6 0x12bc1a289590216 0x6142f64083880a 0x2dac0ee813b06ba) (w 0x18dc2dd85f7101a 0x2f434a85f9019a 0x8c051807b0106 0xf428d80cb00be))) (q (q (w 0x1bdc37d86ad0012 0xa410086d50072 0xe441b1801480bf 0x133c2a6850300ee) (w 0x99c29081350eea 0x1f7c42d8573017a 0xf428d80ff0c42 0x1bec35686f50dde)) (q (w 0x17c10086d50dee 0x1de01c80290012 0x25dc22f840d0d29 0xee41d986f305f2) (w 0x2540af867b0722 0xf400480770126 0xa410086d50dde 0x206c01581f680ef))))) (q (q (q (q (w 0x2f413381350eea 0x6cc31087df0ae6 0x8c03d80a31332 0x1b54100805f00ee) (w 0xf428d86fb0dee 0xf428a80390052 0x240e080128053 0x1c3419689ab0046)) (q (w 0xa438280390e12 0x42c2af867c8057 0x258201ec0d10d2e 0x45433e80970742) (w 0x2aac01e8a890cc6 0x1bac38080c50046 0x70448c80c0807b 0xf4545405f800a))) (q (q (w 0xe438686eb0012 0x55a004c0290056 0x21a014c55b0116 0x17fc42b86090f5e) (w 0xafc0a9402b800a 0xbdc3fa85d9063e 0xf608187cb0aea 0x142203bc3910971)) (q (w 0x70413f833309e6 0x14303407b800a 0x3f412187aa8107 0x103c4d0408789c6) (w 0x25e38e80d88113 0x25a050c0cb00a1 0x40c4aa87610bfe 0x1d242ff80e8812f)))) (q (q (q (w 0x8c3e789550ec2 0x284122809d012e 0x1cda04bc517048e 0x91c050809712aa) (w 0x1a3a04bc517048a 0x20c24083b30112 0x2260e0832b08be 0x246404480e505a5)) (q (w 0x1441ac81c102be 0x24c42680950072 0x145c00280a30046 0x145c06c40518a2a) (w 0xe9407f87610bfe 0x3a45b240898a2e 0x3fc3b085ff010e 0x27401f80890046))) (q (q (w 0x22454180868113 0xfc006809700a2 0x1d52028c039003a 0x15c011883500b6) (w 0x145c04e80510dbe 0x44c53b4051801a 0x11ac379832d0b42 0xfc09c809d0df6)) (q (w 0x19ec01c86f7003a 0x14400686d5012a 0xc04024803c80b7 0x1d542ce87cb06c2) (w 0x1bd402d832d16d2 0x7401f81390de6 0x14437b800d0daa 0x146273803d8072))))))) (q (q (q (q (q (q (w 0x29da02dc00d0daa 0x4e43f188f91442 0x1bec02d801d007e 0x3437b86d5013a) (w 0xf200ec03d0072 0x15c161405b822e 0x14601e800d00a2 0x46401f80eb0b15)) (q (w 0x145401c80c5156a 0x54400e851700a2 0xf201fc005007a 0x18c25540878222) (w 0xe40688881056a 0x14043803d084e 0xb8c1a1898a80c7 0x143a486890cd6))) (q (q (w 0x206c20181190956 0x21e00280ff0ae6 0x288c0ee807f14b9 0x15cc40d805b010e) (w 0xfc011806301fe 0x145c028809d0072 0x197a01fc03d003a 0xb0454480518232)) (q (w 0x15c349802301a2 0x3401f86e3006e 0x7428b803d0072 0x141a9812a803b) (w 0x6b409c818a8047 0xe3201ec65b0d42 0x141c7403f800a 0x18e002843c80b7)))) (q (q (q (w 0xfba03fc0050f99 0x143e24087800a 0x25e00287928113 0x25e2050c0051225) (w 0x144c440a7800a 0x2be0028356815b 0x23da058c0051589 0x1420a40b9800a)) (q (w 0x2fe002877a817b 0x2c92066c0050ec5 0x1405240d1800a 0x3560028a1e814b) (w 0x12aa06dc0050aa1 0x1429840e5800a 0x3ae002838481d3 0x19a076c005092d))) (q (q (w 0x140354067800a 0x3be002827080d7 0x4a2047c005011d 0x1404f40f3800a) (w 0x27e0c1814a800b 0x1ac207ac1830eb9 0x60c1a640f78306 0x3ee0c1843281f3)) (q (w 0x6ba06dc18301b5 0x60c04840fd8306 0x3fe0c182308123 0x187a082c1830ad9) (w 0x7400441078936 0xaec01f4009813a 0x27619180f4803b 0x1d2a07ac0bf1001))))) (q (q (q (q (w 0x8ec004407180e2 0x4460a28008821b 0x2208ec8d10011 0x74400441238396) (w 0x4a60e98008824f 0x22095c2750011 0x38c004412d82da 0x386070800881c7)) (q (w 0x2206fc0df0011 0x95c004412f84aa 0x4ee13b8008826b 0x2209fc10d02c9) (w 0x4342c140ad815a 0x50e08685188283 0x2207cc0f90011 0x26f4004414590ea))) (q (q (w 0x2be0578008828f 0x220a4ca070011 0x224c004414b9416 0x2e605c8008829b) (w 0x220a7cb350011 0xb14004415186de 0x5665a9800882a7 0x2206bc10d01ad)) (q (w 0x34400440fb81f6 0x56e231800881a3 0x2200dc01b0011 0xa3400441638962) (w 0x5a6086854c82cb 0x22021c0430011 0xcc004416b84fa 0x3f607e80088067)))) (q (q (q (w 0x220b6c8470011 0x204004416f89ae 0x13602680088103 0x220b9ca1d0011) (w 0x434073417986fe 0x43619f800881cf 0x22047c08f0011 0x5dc004417b8506)) (q (w 0x3ce079800882ef 0x22027c04f0011 0x1bc2ff400980aa 0x1d2202ac7850736) (w 0x15635f80550f42 0x18f2037c0710e79 0x30c588407181ea 0x77c14a40c38806))) (q (q (w 0x28ec37440f583c2 0x5f636b80370d26 0x24c5af83b702bd 0x60e10a80108303) (w 0x3fa0c2c2d703c9 0x2232075c0eb019a 0x3fe1a980ff019a 0x6436b8aab08f9)) (q (w 0xecc00e8878830f 0x166c33e801911aa 0x63404980950146 0x1c3436b81390b3a) (w 0xf1200ec02f0e12 0xfc38282bb065a 0x6404981150766 0x23740ed88190cfa)))))) (q (q (q (q (q (w 0x11ac01786d70272 0x12402285e0832b 0x26407382d88093 0x1cfc09880010b2a) (w 0x26c02280d7110a 0x1dc42e08139026e 0x8543df85b910f6 0x6ac07881250a36)) (q (w 0x24c06a4001805e 0xec4107850903fa 0x10a022c4f703e2 0x17d4344804388d2) (w 0x126401480f10c66 0xbc0c9814b0e12 0x1b401a40998e7e 0x226c165803b0126))) (q (q (w 0xa5415c802702c2 0x124c093815d025a 0x2040b68149029a 0x9e050812b005e) (w 0x16ec3c080010311 0x9c38482150f7e 0xbc04f80990e92 0xee0a6813c806b)) (q (w 0xd40ce81ab0e12 0x1f8a01ac02f0e96 0xbc0058a730146 0xfc05b870c80db) (w 0x26e33e83b30b4e 0x4d40f180dd007d 0x3fc075403f8256 0x4b406180cf06a6)))) (q (q (q (w 0x7c434683b3007e 0x26c145820f042a 0x16ec00c84930572 0x24c04a80a311aa) (w 0x1f8c013859b0f02 0x4e403680a10316 0xd4017809f005e 0x28c3e0403f8a26)) (q (w 0x1b60058a7302e6 0x1f1c42180430cf9 0x51c24c83f10fba 0xcb438240438296) (w 0x4fc19a8049022a 0x10c386801d032a 0x69c0d1857d0b26 0x1d6405086af0e0e))) (q (q (w 0x6ac017819d0076 0x4e4036802f006a 0xfc0178513006a 0x100c2de86de803b) (w 0xd60a581470932 0x126419681cd0dbd 0x1b9c2358ad3096e 0xa4319812b006a)) (q (w 0x9c36b80298dc2 0x9e28986e9005e 0x6740d5803b0dad 0x7437186e9004e) (w 0x76017809f0a26 0xdf2013c1bf06f9 0x206c0ff84c715fe 0x4e44cc85730aaa))))) (q (q (q (q (w 0x29cc3a586e90146 0x32c01785130016 0x4643b54035803a 0x1a2445c84bf114e) (w 0x3d40ac403b8226 0x62c0c6819d02ba 0x12d424c801a807f 0x19ac090833102ba)) (q (w 0x64c5b2803b07e6 0x2214402803f0272 0x4042b985750eea 0xcd200dc0cb005e) (w 0x2643a4403b8112 0x1c2442781ab0002 0x7401a801b005e 0x138c262863a8003))) (q (q (w 0x28c01780010272 0x15d4402857311aa 0xfe00e80cb1332 0x10e17381450089) (w 0x21e40ca82bb0075 0x6ac3ff80430e1a 0x409c818b0eb2 0x15d42aa88d5100a)) (q (w 0xfc00c81010ae6 0x384071801b028a 0x7406582e7005e 0xf6c0534001806a) (w 0x6e040815917aa 0x19e436f87870dcd 0x44c08c820f046a 0x26940ce865f027a)))) (q (q (q (w 0x201400d815d0312 0x7c06581010aea 0x38c070882b005e 0x6ac01486e28037) (w 0x1b8c00d86d7005e 0x600e80350002 0x6e09280610d5d 0xf1a000c0390001)) (q (w 0x80a00ec2fb025a 0x1f1c3aa87cb0602 0xfc40688692803f 0x2a1c4c283fb05e6) (w 0x2b2014c6090bca 0x3a44c287ff07e2 0x1ac1d8834b0056 0x34382832d021a))) (q (q (w 0x4017803901b6 0xd6091816a8057 0x4015803b805e 0x53c3f0402b8016) (w 0x334113867d041e 0x1d4009834b0572 0x343868705017e 0x7429a812e807f)) (q (w 0x7609680ad01c6 0xbc0868035007d 0x2c01c80010056 0xcf43c6807e8057) (w 0x18c076834b0856 0x3408e84f50806 0x2c01c80010056 0x19f41c88a2e8017)))))))) (q (q (q (q (q (q (q (w 0x81c45d80f705c2 0x1c143818aab0026 0xba015c00d0e12 0x40bb817b02d6) (w 0x2c017801d0056 0x21a200ec0390002 0x1cf439a81570bca 0x1aec3a2870f0cca)) (q (w 0xbc289801d0e96 0x2c01c8001001a 0x1c0c1cd8612803b 0xec384870d0e0a) (w 0x2c01c8001001a 0xd9c000401d803a 0x1c3b8402b8072 0x17dc00b820f068e))) (q (q (w 0x55c0bd82190bca 0x1c3c3328aff02d6 0x2f43a586bb0e8a 0xbc006851314e6) (w 0xe400580010056 0xc8c0778062800f 0x5e54f886705e6 0xcdc08a809d00c5)) (q (w 0x1ebc314856b0cfa 0x1c0c00b85e510ae 0x3401787090e1a 0xe401d84030002) (w 0x7400080070016 0x19c408a83ec802f 0x2c0c57f803107a2 0x1f6c539870f0cca)))) (q (q (q (w 0x1c00b802f0a26 0x4006800b003a 0x69401640018072 0x2e2ff8007833e) (w 0x5e03c82c1008d 0x1c1200ec10f08b5 0x4d2015c00d014a 0xb040134031891a)) (q (w 0x21c1368134806b 0x9fc29c84810906 0xfe09d811e8077 0x19e201dc0010076) (w 0x24ac4ba86df040e 0x2d7c13f8021041e 0x40f781c30032 0x41fc807b007e))) (q (q (w 0xf6c03b891c8043 0x841a2803b0196 0x34c03d801916be 0x3ea010c00107f2) (w 0x3cc03d8177016a 0xee000802f0072 0x54424183db0269 0x12e409585390252)) (q (w 0x8201fc0d304fe 0x138447340218076 0x413f803f0042 0x2140c280308043) (w 0xeec05c80b3135e 0xc600081c105ba 0x92c02c80850165 0x40bf81428077))))) (q (q (q (q (w 0x1e0400d802f0356 0x1a411387bf0b76 0x146c01780310037 0xc600080210da2) (w 0xec58781c102e9 0x400d80310002 0xbc01086d10a36 0x89c3bb811a8037)) (q (w 0x92c0a940318da2 0x6c00c8aeb0062 0x6e0108001005e 0x92c05780c50095) (w 0x23cc38440318002 0x4062403b8dae 0xec33e403f8036 0x2d7c3688a950077))) (q (q (w 0xbc00d8031007e 0x83c0bc401b8042 0x56a015c02b044e 0x28f43b8815d0196) (w 0xfe01781ab0002 0x83c07e841d0011 0x401781ab007e 0xae000802b0013)) (q (w 0x40404980cb02c9 0xaa01fc0010206 0x6c0008039018a 0x157c381402b8042) (w 0x10e33e8aab0e1a 0xbc00081cf02d5 0x6c01c802b0086 0xa4374401b8042)))) (q (q (q (w 0x17142dc8b611506 0x6c01d8a950f7e 0x12010c02f0072 0x1f1c1f8825f01be) (w 0x438286d70cfa 0x2a0c2ff80d8800b 0xbc08187e30ec2 0x4c0e4402b8002)) (q (w 0xac04981c102be 0x1401781ab0002 0x1601c801b0042 0x16742ff81710059) (w 0x25409c87610e86 0x1c2401d87d9042e 0x1c1436b867d0e1e 0x1d2a010c6af0e0e))) (q (q (w 0x4e4344873f000e 0x17fc43d88191506 0x1ba2016c1030ec2 0x1b8436f8679000e) (w 0x20142ff808b005a 0x21ec08185750ec2 0xd43444007805e 0x206c2aa802f0426)) (q (w 0x8dc33c402d91aa 0x15cc01680458dbe 0x645af80070206 0x6c0178021000a) (w 0xc09f40058072 0x15f40ff859302d2 0x15cc2ce81710aaa 0x1343ec81390e86)))))) (q (q (q (q (q (w 0x19f4384803b042e 0x435787070dae 0x24bc3494003805e 0x21c2003c6e9006e) (w 0x1c40c8139003a 0x2e143b085bb050e 0x15c5af40078206 0x40178007009a)) (q (w 0xe400280030036 0xb40328682800f 0x6ac0be401d8426 0x15cc3b085bb003a) (w 0x40c0802f0206 0xc003801b02ce 0x16a001c0050072 0x70402087ff0066))) (q (q (w 0x81c38180db02de 0x19f4384802f0002 0x1600180390e0a 0x1a74339869f0015) (w 0xa2c12d816301be 0x1d842dd892f050e 0xfc2ba88050116 0x3e2003c02f0002)) (q (w 0x1a005c02f0002 0x4027800b041e 0x6c00180050072 0x5bc020805e800b) (w 0x8ac02140078002 0xe40058005000e 0xc01c80090006 0x1600987368007)))) (q (q (q (w 0x44450b847b06e1 0xc000822d0102 0xb742438084800f 0x57c1b180b1161e) (w 0x40e08003001a 0x6e00982408013 0x7600081c102a1 0x32404681a30aa5)) (q (w 0xbc196802b003e 0x11542248769012a 0x4e404a88a50c36 0xd6421f801b005e) (w 0xe400681c1000a 0x15c00e80010006 0x6e001800d0002 0x23540f980350e6d))) (q (q (w 0x15ac2b985551036 0xc0068019005e 0x2da41f880e4803f 0x6400f86890d0a) (w 0x640228003001a 0xc006801b16be 0xed4004401b8072 0xe40008b150182)) (q (w 0x41c25a40098036 0xfcc1988053096e 0xbc1cb81190cd6 0x39c2c8861c803f) (w 0x12dc25a804908e2 0x19ac1f98331134a 0x7c43182bd0232 0x201444284fb0e96))))) (q (q (q (q (w 0xbc2b585750fea 0x8601a802e803f 0x155440d88d5003e 0xbc2b58573018e) (w 0x206c46a8020803f 0x7c2b986890aaa 0x6400d80070206 0xe4006800916be)) (q (w 0x88c028401f8006 0x1b8c08185750fea 0x2d7c00c801b003e 0xe4001800d0012) (w 0xb8c03e81fa8037 0x1d241d0821b114e 0x206c2aa87750e96 0x219c25687e2803f))) (q (q (w 0x1fd400f8139089a 0x40c2b9857511aa 0x640038001005e 0x340048b5f0036) (w 0x1132003c0390006 0x17dc30d837b09fa 0x4e416088a50022 0xbc003868d0d12)) (q (w 0x340048b5f0032 0x1e00d80390006 0x19e43718b1b152d 0x2400c801b000e) (w 0xe001800d0072 0x3c00180010851 0x6c2003c0030002 0x2e4004c09312c6)))) (q (q (q (w 0xefc0e0815f0332 0x1f8a007c0010006 0x6e3828a830356 0x15ba00fc25f16d1) (w 0x11a408181ab065a 0x6ac43d820f0a1e 0xbc00d801f0043 0x7c1c88754803f)) (q (w 0x6401780a30036 0x7e01c8007001e 0x1b7c37483fb00b9 0x1aac37086d70d26) (w 0x7e003802f003e 0xae0c383450025 0x6c01c802f0042 0x28c01c800f005e))) (q (q (w 0x23a007c00f0032 0x242c0074021881a 0x3e001801f0042 0x1b7c37481f90051) (w 0x3c35586e10dae 0x52007c007005e 0x8740b780f30152 0x7e0008003039e)) (q (w 0x9a010c0b90029 0x15cc2fb861b0aaa 0x1c2455587cf114a 0x3a013c0a3005e) (w 0x240cc400f803e 0x70405c800302be 0x1ec430d40098002 0x2ac02d82bb1152))))))) (q (q (q (q (q (w 0x32c1ac8015087e 0x1400483b3012e 0x160e080250172 0xe401780030002) (w 0x8545b287e2802b 0xac00fc1ab10f6 0x6401780a30036 0x560078039002a)) (q (w 0x6ac196849d0031 0x1b7c02b86e70dc6 0x401780150dae 0x40200ac00f0072) (w 0x17fc3d78857002e 0x1cc038401b8c12 0x3c00a816f01e6 0x3e00180010072))) (q (q (w 0x241d9840b0105 0x2600180010382 0x21ec09982670449 0x2ec01787e30fd2) (w 0x9c36b40158006 0x3c0c8801d0032 0xbc0858634804b 0x1f8a013c003022a)) (q (w 0xc08a802f0eb2 0x28c0138139001e 0x9e0078191005e 0x5e2f280170f15) (w 0x6a41028269002a 0xdc371865f0d26 0x9c35586e10dd2 0x64427d802f004a)))) (q (q (q (w 0x3c0038003022a 0x502003c01d0032 0x440aa81a10afe 0x198c05181390fc6) (w 0x1abc38386d70e12 0xba008c001005e 0x127200ac0a3003e 0x1b9c371865f0662)) (q (w 0xc40088105002a 0x146c08a80c50032 0x3c0018001005e 0x45445e4011800e) (w 0x1c2409c800308d6 0x1c34007802f0dae 0x8200ac039000e 0x13541dc81c10046))) (q (q (w 0x252200fc0030002 0x4e40c187e30352 0x28c08581150c6a 0x8601780030176) (w 0x197c10280170cd1 0x1b8c3498269022a 0x1aac37086e9006e 0x64001802f0042)) (q (w 0x4401c8015003e 0x2a003c007001e 0x1c01c80030452 0x1c0048080800f) (w 0x1c08980028013 0x17fc155803c8017 0x1f3c2ba8761100a 0xfec00d820c801f))))) (q (q (q (w 0x197c371869305be 0x64048800f0d56 0x42400e806f0d7e 0x24003800d0006) (w 0x46017800b0072 0xc000800500ad 0x1c0068039005e 0x37c1a280668003)) (q (w 0x24435f800f00aa 0x1c006802f0016 0x20d40c740058072 0x2403780050dc6) (w 0x400c80910022 0x1c006802f0016 0xc00381170072 0x2001c2a70003))) (q (w 0x4c38b4005854a 0xc22003c001000a 0x40dd87290a26 0x38003000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h39 h55 h56 h59 h61 h79 h80 h90 h95 h109 h117 h123 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575554 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1370,(R u109 Z2357 109),Z3760⟩,⟨(R u65 Z437 65),Z1606,(R u117 Z2732 117),Z3927⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u34 Z1910 34),(R (R Z3093 u59 59) u64 64),Z4066⟩,⟨(R u18 Z1094 18),Z2198,Z3493,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z103 1),Z1413,(R u127 (R u109 Z2411 109) 127),Z3800⟩,⟨(R u15 Z530 15),(R u98 (R u65 Z1689 65) 98),(R u117 Z2787 117),Z3955⟩,⟨(R u80 (R Z827 u79 79) 80),(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),(R u61 Z3184 61),Z4098⟩,⟨Z1185,Z2233,Z3543,Z1185⟩⟩,⟨⟨(R u1 Z199 1),(R u61 Z1457 61),(R Z2513 u53 53),Z3860⟩,⟨Z585,(R u39 Z1763 39),Z2922,Z4019⟩,⟨Z960,(R (R Z2058 u103 103) u120 120),(R u127 Z3260 127),Z4147⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),Z2261,Z3617,(R (R (R Z1234 u84 84) u86 86) u120 120)⟩⟩,⟨⟨Z332,Z1504,(R Z2641 u123 123),Z3902⟩,⟨(R u109 Z663 109),(R u34 Z1815 34),Z2966,Z4042⟩,⟨Z1037,(R u34 Z2128 34),Z3352,Z1037⟩,⟨(R u90 (R u82 Z1319 82) 90),(R u109 Z2315 109),Z3684,(R u90 (R u82 Z1319 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1390 u95 95) u123 123),(R u109 Z2362 109),Z3764⟩,⟨(R u65 Z449 65),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u117 Z2739 117),Z3934⟩,⟨(R u80 Z815 80),(R u34 Z1923 34),(R (R Z3118 u123 123) u128 128),Z4073⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z2218,Z3500,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z125 65),(R u90 Z1423 90),Z2446,Z3826⟩,⟨Z546,(R u34 Z1723 34),(R u127 Z2850 127),Z3981⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2016 39),Z3194,Z4102⟩,⟨Z1190,Z2241,Z3575,Z1190⟩⟩,⟨⟨(R u1 Z213 1),(R Z1468 u31 31),(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨Z615,Z1780,Z2932,Z4025⟩,⟨(R (R Z964 u81 81) u84 84),(R Z2089 u45 45),Z3319,Z4156⟩,⟨(R Z1260 u26 26),Z2267,Z3632,(R Z1260 u26 26)⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z1516,Z2647,Z3910⟩,⟨Z679,(R u98 Z1829 98),Z2992,Z4049⟩,⟨(R u117 Z1064 117),(R u98 Z2151 98),Z3399,(R u117 Z1064 117)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R u109 Z2325 109) u125 125),Z3703,(R u90 (R u82 Z1329 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1399,Z2367,Z3774⟩,⟨(R Z507 u66 66),(R u80 Z1646 80),(R (R u117 Z2748 117) u125 125),Z3943⟩,⟨(R u80 Z819 80),(R u98 Z1938 98),(R Z3123 u128 128),Z4081⟩,⟨Z1158,Z2223,Z3519,Z1158⟩⟩,⟨⟨(R u65 Z129 65),Z1430,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3831⟩,⟨Z558,(R u98 Z1732 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3990⟩,⟨Z922,(R u56 (R u39 Z2021 39) 56),Z3220,Z4121⟩,⟨(R u56 Z1197 56),Z2252,Z3582,(R u56 Z1197 56)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1495 u95 95) u125 125),Z2604,Z3872⟩,⟨(R u15 Z621 15),(R Z1794 u103 103),Z2948,Z4032⟩,⟨(R u18 Z972 18),(R u109 Z2102 109),Z3327,Z4167⟩,⟨(R u90 Z1267 90),Z2275,Z3639,(R u90 Z1267 90)⟩⟩,⟨⟨Z395,Z1530,Z2671,Z3917⟩,⟨(R u80 Z700 80),Z1850,(R u90 Z2998 90),Z4054⟩,⟨(R u18 Z1077 18),(R u98 Z2161 98),Z3462,(R u18 Z1077 18)⟩,⟨(R u90 Z1337 90),Z2329,Z3719,(R u90 Z1337 90)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1403,Z2371,Z3791⟩,⟨Z522,(R u34 (R u1 Z1663 1) 34),Z2753,Z3948⟩,⟨(R u80 Z823 80),(R u39 Z1959 39),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4089⟩,⟨(R Z1180 u95 95),Z2228,Z3538,(R Z1180 u95 95)⟩⟩,⟨⟨(R Z165 u2 2),Z1439,(R u80 Z2474 80),Z3848⟩,⟨(R Z563 u79 79),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2912,Z4013⟩,⟨Z935,(R u56 Z2030 56),(R (R Z3225 u125 125) u128 128),Z4138⟩,⟨(R u56 Z1202 56),Z2256,Z3613,(R u56 Z1202 56)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3895⟩,⟨(R u109 Z651 109),(R u34 Z1800 34),(R (R Z2961 u123 123) u125 125),Z4036⟩,⟨(R u18 Z985 18),Z2114,Z3337,(R u18 Z985 18)⟩,⟨Z1274,(R u109 Z2307 109),Z3665,Z1274⟩⟩,⟨⟨(R u1 Z417 1),(R u90 Z1538 90),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3923⟩,⟨Z722,(R u117 (R u109 Z1886 109) 117),(R u90 Z3010 90),Z4062⟩,⟨(R u18 Z1087 18),(R (R Z2193 u47 47) u59 59),Z3467,(R u18 Z1087 18)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2344,Z3726,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1381,(R u109 Z2358 109),Z3761⟩,⟨(R u65 Z443 65),Z1617,(R u117 Z2733 117),Z3929⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u34 Z1917 34),(R (R Z3094 u59 59) u64 64),Z4068⟩,⟨Z1129,Z2203,Z3495,Z1129⟩⟩,⟨⟨(R u1 Z104 1),Z1414,(R u127 Z2414 127),Z3813⟩,⟨(R u15 Z531 15),(R u98 (R u65 Z1692 65) 98),(R (R (R Z2805 u86 86) u114 114) u120 120),Z3958⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,(R u61 Z3185 61),Z4099⟩,⟨(R u56 Z1186 56),Z2235,Z3559,(R u56 Z1186 56)⟩⟩,⟨⟨(R u1 Z200 1),(R u61 Z1465 61),(R u117 Z2525 117),Z3861⟩,⟨(R u80 Z592 80),(R u39 Z1764 39),(R u61 Z2929 61),Z4020⟩,⟨Z961,(R (R Z2060 u103 103) u120 120),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4149⟩,⟨Z1235,Z2262,Z3618,Z1235⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1510,(R Z2642 u123 123),Z3903⟩,⟨(R u109 Z664 109),(R u98 Z1826 98),Z2977,Z4044⟩,⟨(R Z1046 u53 53),(R u34 Z2134 34),Z3359,(R Z1046 u53 53)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R u109 Z2317 109),Z3686,(R u90 (R u82 Z1322 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1392 u95 95) u123 123),(R u109 Z2363 109),Z3765⟩,⟨(R u65 Z450 65),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u117 Z2742 117),Z3937⟩,⟨(R u80 Z816 80),(R u98 Z1932 98),(R (R Z3119 u123 123) u128 128),Z4076⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),(R Z2219 u123 123),Z3505,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z126 65),(R u90 Z1424 90),(R (R Z2456 u47 47) u64 64),Z3828⟩,⟨Z547,(R u34 (R Z1729 u2 2) 34),(R u56 Z2875 56),Z3983⟩,⟨(R u18 Z890 18),(R u56 (R u39 Z2017 39) 56),Z3196,Z4115⟩,⟨(R u56 Z1191 56),Z2242,Z3577,(R u56 Z1191 56)⟩⟩,⟨⟨(R u65 Z226 65),Z1479,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨Z618,Z1781,(R Z2936 u59 59),Z4026⟩,⟨(R (R Z965 u81 81) u84 84),(R u109 Z2091 109),Z3321,Z4157⟩,⟨(R u90 Z1262 90),Z2268,Z3633,(R u90 Z1262 90)⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R Z1525 u26 26),(R u56 Z2652 56),Z3912⟩,⟨Z680,(R u98 Z1836 98),Z2994,Z4050⟩,⟨(R u117 Z1065 117),(R u98 Z2154 98),Z3445,(R u117 Z1065 117)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R u109 Z2326 109) u125 125),Z3704,(R u90 (R u82 Z1331 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1400,Z2368,Z3784⟩,⟨Z512,(R u80 Z1649 80),(R (R u117 Z2750 117) u125 125),Z3944⟩,⟨(R u80 Z820 80),(R u98 Z1943 98),(R u63 (R u61 Z3125 61) 63),Z4082⟩,⟨Z1161,Z2224,Z3521,Z1161⟩⟩,⟨⟨(R u65 Z130 65),(R u90 Z1432 90),(R (R Z2461 u16 16) u64 64),Z3832⟩,⟨(R Z559 u79 79),(R u98 Z1735 98),(R u56 (R Z2882 u55 55) 56),Z3995⟩,⟨Z924,(R u56 Z2025 56),Z3221,Z4122⟩,⟨Z1199,Z2253,Z3589,Z1199⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3874⟩,⟨(R u15 Z630 15),(R Z1795 u103 103),Z2958,Z4033⟩,⟨(R u18 Z973 18),(R u109 Z2103 109),Z3328,(R u18 Z973 18)⟩,⟨(R u90 Z1268 90),(R u109 Z2303 109),Z3641,(R u90 Z1268 90)⟩⟩,⟨⟨(R u80 Z396 80),(R u90 Z1532 90),Z2681,Z3918⟩,⟨(R u80 Z701 80),Z1852,(R u90 Z3001 90),Z4056⟩,⟨(R u18 Z1081 18),Z2170,Z3463,(R u18 Z1081 18)⟩,⟨Z1341,Z2341,Z3721,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1404,Z2374,Z3792⟩,⟨(R u15 Z524 15),(R u34 (R u1 Z1666 1) 34),(R u56 Z2767 56),Z3950⟩,⟨(R u80 (R Z824 u79 79) 80),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3177,Z4091⟩,⟨(R Z1181 u95 95),Z2229,Z3539,(R Z1181 u95 95)⟩⟩,⟨⟨Z174,Z1447,(R u80 Z2476 80),Z3849⟩,⟨Z565,Z1746,(R u61 Z2917 61),Z4015⟩,⟨Z937,(R u56 Z2031 56),(R (R Z3226 u125 125) u128 128),Z4139⟩,⟨Z1216,Z2257,Z3614,Z1216⟩⟩,⟨⟨Z244,Z1500,Z2621,Z3896⟩,⟨Z652,(R u34 Z1801 34),(R Z2963 u125 125),Z4037⟩,⟨(R u18 Z986 18),Z2117,Z3339,(R u18 Z986 18)⟩,⟨Z1277,(R u109 Z2309 109),Z3670,Z1277⟩⟩,⟨⟨(R u1 Z421 1),(R u90 Z1539 90),(R u117 Z2727 117),Z3924⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R u117 (R u109 Z1898 109) 117),Z3071,Z4063⟩,⟨(R u18 Z1088 18),(R (R Z2195 u47 47) u59 59),Z3488,(R u18 Z1088 18)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2345,Z3745,(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1388 u95 95),(R u109 Z2359 109),Z3762⟩,⟨(R u65 Z446 65),(R (R Z1628 u31 31) u64 64),(R u117 Z2736 117),Z3931⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u34 Z1918 34),(R (R Z3096 u59 59) u64 64),Z4070⟩,⟨(R (R Z1150 u7 7) u31 31),Z2214,Z3496,(R (R Z1150 u7 7) u31 31)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1418 u26 26),(R u127 (R u109 Z2420 109) 127),Z3817⟩,⟨Z541,(R u98 (R u65 Z1694 65) 98),(R u127 (R u117 Z2843 117) 127),Z3959⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2013 39),(R u61 Z3186 61),Z4100⟩,⟨Z1187,Z2236,Z3560,Z1187⟩⟩,⟨⟨(R u1 Z211 1),(R u61 Z1466 61),(R (R Z2538 u81 81) u114 114),Z3863⟩,⟨(R u80 Z598 80),(R u39 Z1765 39),(R u61 Z2930 61),Z4021⟩,⟨Z962,Z2064,Z3317,Z4151⟩,⟨Z1247,Z2265,Z3619,Z1247⟩⟩,⟨⟨Z353,Z1514,(R Z2645 u123 123),Z3907⟩,⟨(R Z665 u79 79),(R u98 Z1827 98),(R Z2989 u26 26),Z4047⟩,⟨(R Z1048 u53 53),(R u98 Z2145 98),Z3395,(R Z1048 u53 53)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u109 Z2320 109),Z3688,(R u90 (R u82 Z1323 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1393 u95 95) u123 123),(R u109 Z2364 109),Z3771⟩,⟨(R u65 Z452 65),Z1643,(R u117 Z2745 117),Z3938⟩,⟨(R u80 Z817 80),(R u98 Z1936 98),(R (R Z3120 u123 123) u128 128),Z4077⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R Z2221 u123 123),Z3506,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z127 65),Z1426,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3829⟩,⟨Z548,(R u98 Z1730 98),(R u56 Z2878 56),Z3985⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u56 (R u39 Z2019 39) 56),Z3197,Z4116⟩,⟨(R u56 Z1192 56),Z2247,Z3578,(R u56 Z1192 56)⟩⟩,⟨⟨(R u65 Z227 65),Z1481,(R u34 (R u18 Z2561 18) 34),Z3870⟩,⟨(R u15 Z619 15),Z1782,Z2946,Z4028⟩,⟨(R (R Z966 u81 81) u84 84),Z2093,Z3324,Z4165⟩,⟨(R u90 Z1264 90),Z2269,Z3635,(R u90 Z1264 90)⟩⟩,⟨⟨(R u80 Z387 80),(R u90 Z1527 90),(R u56 Z2654 56),Z3915⟩,⟨Z681,(R u98 Z1837 98),(R u90 Z2995 90),Z4051⟩,⟨(R u117 Z1069 117),(R u98 Z2157 98),Z3452,(R u117 Z1069 117)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R u109 Z2327 109) u125 125),Z3706,(R u90 (R u82 Z1332 82) 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1401,Z2369,Z3787⟩,⟨(R u15 Z518 15),(R (R Z1654 u95 95) u128 128),(R (R u117 Z2751 117) u125 125),Z3945⟩,⟨(R u80 Z821 80),(R u98 Z1948 98),(R u63 (R u61 Z3128 61) 63),Z4085⟩,⟨(R Z1177 u95 95),Z2226,Z3524,(R Z1177 u95 95)⟩⟩,⟨⟨Z139,(R u90 Z1433 90),(R u80 Z2465 80),Z3833⟩,⟨(R Z560 u79 79),(R u98 Z1736 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4005⟩,⟨Z926,Z2026,Z3223,Z4123⟩,⟨(R u56 Z1200 56),Z2254,Z3591,(R u56 Z1200 56)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨(R u15 Z632 15),(R Z1798 u103 103),(R (R Z2959 u123 123) u125 125),Z4034⟩,⟨(R u18 Z981 18),Z2106,Z3333,(R u18 Z981 18)⟩,⟨(R u90 Z1271 90),(R u109 Z2304 109),Z3642,(R u90 Z1271 90)⟩⟩,⟨⟨Z402,(R u90 Z1533 90),(R (R (R Z2695 u84 84) u114 114) u120 120),Z3920⟩,⟨(R u80 Z710 80),(R u39 Z1856 39),Z3003,Z4057⟩,⟨(R u18 Z1082 18),Z2179,Z3464,(R u18 Z1082 18)⟩,⟨Z1344,Z2342,Z3722,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1411,Z2375,Z3794⟩,⟨(R u15 Z525 15),(R u34 (R u1 Z1668 1) 34),(R u56 Z2768 56),Z3952⟩,⟨(R u80 (R Z825 u79 79) 80),(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),(R u61 Z3182 61),Z4092⟩,⟨Z1182,Z2230,Z3540,Z1182⟩⟩,⟨⟨Z176,(R u61 Z1454 61),(R Z2482 u128 128),Z3854⟩,⟨Z573,(R u39 Z1751 39),(R u61 Z2918 61),Z4017⟩,⟨Z938,Z2052,(R (R Z3227 u125 125) u128 128),Z4140⟩,⟨(R (R Z1229 u84 84) u86 86),Z2258,Z3615,(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1502,Z2624,Z3900⟩,⟨(R u109 Z653 109),(R u34 Z1813 34),(R (R Z2964 u123 123) u125 125),Z4039⟩,⟨Z1023,(R u34 Z2119 34),Z3341,Z1023⟩,⟨Z1280,(R u109 Z2311 109),Z3680,Z1280⟩⟩,⟨⟨(R u1 Z426 1),Z1542,(R u117 Z2729 117),Z3925⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),Z1905,Z3091,Z4064⟩,⟨(R u18 Z1089 18),(R (R Z2196 u47 47) u59 59),Z3489,(R u18 Z1089 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2354 u45 45),Z3756,(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1389 u95 95) u123 123),(R u109 Z2361 109),Z3763⟩,⟨(R u65 Z447 65),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u117 Z2738 117),Z3932⟩,⟨(R u80 Z814 80),(R u34 Z1922 34),Z3112,Z4071⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2217 u123 123),Z3498,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z118 65),(R u90 Z1421 90),Z2435,Z3823⟩,⟨Z542,(R u98 (R u65 Z1695 65) 98),(R u127 (R u117 Z2847 117) 127),Z3960⟩,⟨(R u18 (R u1 Z838 1) 18),(R u56 (R u39 Z2014 39) 56),(R u61 Z3187 61),Z4101⟩,⟨(R u56 Z1189 56),Z2240,Z3572,(R u56 Z1189 56)⟩⟩,⟨⟨(R u1 Z212 1),(R u61 Z1467 61),(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨(R u80 Z610 80),Z1770,(R u61 Z2931 61),Z4023⟩,⟨Z963,Z2080,Z3318,Z4155⟩,⟨Z1248,Z2266,Z3620,Z1248⟩⟩,⟨⟨(R (R Z374 u7 7) u16 16),Z1515,(R Z2646 u123 123),Z3909⟩,⟨Z671,(R u98 Z1828 98),(R Z2990 u26 26),Z4048⟩,⟨Z1063,(R u98 Z2148 98),Z3397,Z1063⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R u109 Z2323 109) u125 125),Z3697,(R u90 (R u82 Z1325 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1394,(R u109 Z2365 109),Z3773⟩,⟨(R u90 Z497 90),(R u80 Z1644 80),(R (R u117 Z2747 117) u125 125),Z3939⟩,⟨(R u80 Z818 80),(R u98 Z1937 98),(R (R Z3122 u123 123) u128 128),Z4078⟩,⟨Z1156,(R Z2222 u123 123),Z3517,Z1156⟩⟩,⟨⟨(R u65 Z128 65),Z1427,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3830⟩,⟨Z554,(R u98 Z1731 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3987⟩,⟨Z917,(R u39 Z2020 39),(R Z3203 u64 64),Z4118⟩,⟨Z1196,Z2250,Z3579,Z1196⟩⟩,⟨⟨(R u65 Z231 65),Z1490,Z2594,Z3871⟩,⟨(R u15 Z620 15),Z1792,Z2947,Z4031⟩,⟨(R (R Z967 u81 81) u84 84),(R u109 Z2096 109),Z3325,Z4166⟩,⟨(R u90 Z1265 90),Z2271,Z3637,(R u90 Z1265 90)⟩⟩,⟨⟨Z391,Z1529,(R u56 Z2664 56),Z3916⟩,⟨(R Z695 u16 16),(R u98 Z1839 98),Z2997,Z4052⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2160 98),Z3460,(R (R Z1070 u81 81) u86 86)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R u109 Z2328 109) u125 125),Z3716,(R u90 (R u82 Z1334 82) 90)⟩⟩⟩,⟨⟨⟨Z88,Z1402,Z2370,Z3789⟩,⟨(R u15 Z519 15),Z1659,(R (R u117 Z2752 117) u125 125),Z3946⟩,⟨(R u80 Z822 80),(R u98 Z1950 98),(R u63 (R u61 Z3137 61) 63),Z4086⟩,⟨(R Z1179 u95 95),Z2227,Z3536,(R Z1179 u95 95)⟩⟩,⟨⟨Z141,(R u90 Z1436 90),(R u80 Z2468 80),Z3847⟩,⟨(R Z561 u79 79),(R u98 Z1739 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4011⟩,⟨Z934,(R u56 Z2028 56),(R (R Z3224 u125 125) u128 128),Z4135⟩,⟨(R u56 Z1201 56),Z2255,Z3602,(R u56 Z1201 56)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1498 u125 125),(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨(R Z643 u45 45),Z1799,(R (R Z2960 u123 123) u125 125),Z4035⟩,⟨(R u18 Z984 18),(R u109 Z2109 109),Z3335,(R u18 Z984 18)⟩,⟨Z1273,(R u109 Z2306 109),Z3661,Z1273⟩⟩,⟨⟨Z406,Z1536,(R (R (R Z2696 u84 84) u114 114) u120 120),Z3922⟩,⟨(R u80 Z713 80),(R (R Z1877 u45 45) u53 53),(R u90 Z3004 90),Z4059⟩,⟨(R u18 Z1083 18),(R (R Z2191 u47 47) u59 59),Z3465,(R u18 Z1083 18)⟩,⟨Z1349,Z2343,Z3724,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1412,Z2381,Z3799⟩,⟨(R u15 Z529 15),(R u34 (R u1 Z1669 1) 34),(R Z2778 u53 53),Z3953⟩,⟨(R u80 (R Z826 u79 79) 80),(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),(R u61 Z3183 61),Z4097⟩,⟨Z1184,Z2231,Z3542,Z1184⟩⟩,⟨⟨Z194,(R u61 Z1456 61),Z2488,Z3858⟩,⟨Z574,(R u39 Z1752 39),(R u61 Z2919 61),Z4018⟩,⟨Z940,Z2055,(R Z3228 u125 125),Z4141⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z2259,Z3616,(R (R (R Z1231 u84 84) u86 86) u120 120)⟩⟩,⟨⟨Z329,Z1503,Z2633,Z3901⟩,⟨(R u109 Z654 109),(R u34 Z1814 34),Z2965,Z4041⟩,⟨Z1025,(R u34 Z2125 34),Z3351,Z1025⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u109 Z2313 109),Z3683,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R u65 Z434 65),(R u90 Z1545 90),(R u117 Z2730 117),Z3926⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z1906 34),(R (R Z3092 u59 59) u64 64),Z4065⟩,⟨(R u18 Z1093 18),Z2197,Z3491,(R u18 Z1093 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u109 Z2356 109),Z3758,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
