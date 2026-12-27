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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 119860592590926) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1450033) (lf 7852499029) (lf 3129438)) (node (lf 13892706439) (lf 3825655833) (lf 8389369941) (lf 3244363)) (node (lf 14698111115) (lf 680003) (lf 66527500755017) (lf 3473791)) (node (lf 127004935774343) (lf 6241787981) (lf 64329148555347) (lf 14630469667))) (node (node (node (lf 1368199) (lf 136353804124246) (lf 1368199) (lf 1368199)) (lf 63225610018867) (lf 1540282755446358086) (lf 3375385)) (node (lf 1220755) (lf 33539064487979) (lf 1135028616763637916) (lf 3244381)) (node (lf 1319055) (lf 56630151012359) (lf 59930565173291) (lf 136349106503696)) (node (lf 15637815465) (lf 12322848423588720623686) (lf 66528306159701) (lf 100067235512366))) (node (node (node (lf 11476770955) (lf 16241279077) (lf 11476770955) (lf 11476770955)) (lf 8929043885775664726162) (lf 136903762043093) (lf 3522863)) (node (lf 1499283) (lf 4094124085) (lf 1585317652275527712) (lf 3391851)) (node (lf 88521156264080) (lf 5973286921) (lf 68726792478797) (lf 16107372568)) (node (lf 102816082649227) (lf 132505178595473) (lf 2039929) (lf 113261912113206))) (node (node (node (lf 918828892453707914) (lf 16644964472) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685058197) (lf 12765570287955625000986) (lf 3350935)) (node (lf 119307817394325) (lf 139100906021037) (lf 1908965) (lf 3309941)) (node (lf 1482921) (lf 99740291233316286277107722) (lf 1974479) (lf 128653330300956)) (node (lf 15906218155) (lf 133605361361107) (lf 68727329366109) (lf 15369453626)))) (node (node (node (node (lf 1204363) (lf 128656685744206) (lf 1204363) (lf 1204363)) (lf 3288702993) (lf 14295916693) (lf 3293443)) (node (lf 82209907429036952849072136) (lf 8120639541) (lf 8389369885) (lf 3539279)) (node (lf 1286173) (lf 1745097) (lf 136905372803303) (lf 85771570872336)) (node (lf 8486285992611741450374) (lf 6241755149) (lf 1666395641519685682) (lf 15435874339))) (node (node (node (lf 92918464454791) (lf 126458467762266) (lf 92918464454791) (lf 92918464454791)) (lf 63225878470707) (lf 118761685926086) (lf 3490077)) (node (lf 12013756563) (lf 1414163272302936090) (lf 778319) (lf 3440993)) (node (lf 2214830105) (lf 127008023060679) (lf 1630362445917274154) (lf 10939990040)) (node (lf 8560118009301034123400) (lf 14027448463) (lf 112434676557187076642734132) (lf 117659421818926))) (node (node (node (lf 11476885643) (lf 16912449637) (lf 11476885643) (lf 11476885643)) (lf 4094074931) (lf 136903762043033) (lf 3326259)) (node (lf 1761415) (lf 68723570860085) (lf 106994141352965631956762658) (lf 3539307)) (node (lf 417827) (lf 13490512009) (lf 139104396091627) (lf 10469269532)) (node (lf 8633913991695749628042) (lf 50033618231379) (lf 1693419988130267224) (lf 15369420854))) (node (node (node (lf 43433863553039) (lf 138555109113976) (lf 43433863553039) (lf 43433863553039)) (lf 1396146674501828646) (lf 121510733439131) (lf 3473729)) (node (lf 50031738707979) (lf 851282596235411612) (lf 57731273482311) (lf 3408249)) (node (lf 1876149) (lf 120410282221707) (lf 1925295) (lf 138548935098396)) (node (lf 15906349229) (lf 133605361344659) (lf 1711436585663037500) (lf 133053390143546)))) (node (node (node (node (lf 1105927) (lf 138552290541646) (lf 1105927) (lf 1105927)) (lf 97318524493969) (lf 16443482325) (lf 3482023)) (node (lf 7674638247921714299016) (lf 136901614297269) (lf 139103053766861) (lf 3359063)) (node (lf 121508719763613) (lf 1876181) (lf 136905372803273) (lf 102264245534736)) (node (lf 3825541159) (lf 14832771277) (lf 134706483585203) (lf 1966115))) (node (node (node (lf 900812294652502150) (lf 136354072559706) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816619602099) (lf 8120901719) (lf 3260709)) (node (lf 1253523) (lf 103916399583387) (lf 6241853521) (lf 3162467)) (node (lf 2214797329) (lf 1035945575462789254) (lf 15906726059) (lf 10201096216)) (node (lf 58827831877675) (lf 5436465229) (lf 139104664576213) (lf 126455514972206))) (node (node (node (lf 86321394720907) (lf 133056342933606) (lf 86321394720907) (lf 86321394720907)) (lf 7852204085) (lf 977398781112287384) (lf 3473719)) (node (lf 1253401) (lf 8389107765) (lf 1089997568963535010) (lf 3342701)) (node (lf 1466531) (lf 14564270217) (lf 139104396091597) (lf 102265050841116)) (node (lf 3020251149) (lf 63228026216531) (lf 136905641238745) (lf 133053121708086))) (node (node (lf 9731956875) (lf 101717107957927) (lf 120960977551514) (lf 3178821)) (node (lf 12550643867) (lf 4094042145) (lf 1612345848116068390) (lf 3219847)) (node (lf 56628003282983) (lf 129207314768011) (lf 1080992568866095278) (lf 12215148598)) (node (lf 26941189349415) (lf 1089990970819895442) (lf 139104664395965) (lf 14362001475)))) (node (node (node (node (lf 9597689991) (lf 126458199326806) (lf 9597689991) (lf 9597689991)) (lf 1080961229026328720) (lf 48934106587207) (lf 3293449)) (node (lf 1204243) (lf 136901614182553) (lf 139103053652125) (lf 3359067)) (node (lf 8117414157133615939724) (lf 56630151028807) (lf 9150634525732254580904) (lf 126453501706256)) (node (lf 7046897705) (lf 1695823) (lf 134156727763122) (lf 16643981347))) (node (node (node (lf 5033287691) (lf 15704342629) (lf 5033287691) (lf 5033287691)) (lf 133603213631667) (lf 5973385241) (lf 3359023)) (node (lf 1761433) (lf 103366643761306) (lf 1585318752055656528) (lf 3211625)) (node (lf 10805813401) (lf 7047028807) (lf 15772442795) (lf 10201374744)) (node (lf 90068884478223274941366282) (lf 5436416017) (lf 9298276040563618513076) (lf 136351119769646))) (node (node (node (lf 112710479126669) (lf 133056611369066) (lf 112710479126669) (lf 112710479126669)) (lf 12685058227) (lf 51133398278171) (lf 3391803)) (node (lf 12416458905) (lf 95509714816837451367415836) (lf 860261) (lf 3424627)) (node (lf 1384611) (lf 58829174317131) (lf 8855504637150434525356) (lf 119857237147676)) (node (lf 7315267629) (lf 102157552558725185994768402) (lf 136905573990584) (lf 113262180548666))) (node (node (lf 13892722831) (lf 101167352135846) (lf 6241869901) (lf 3293509)) (node (lf 120409073885339) (lf 175925887369248) (lf 15504007367) (lf 3359103)) (node (lf 56628003266567) (lf 1679437) (lf 16175145137) (lf 13825064995)) (node (lf 1360113478899384334) (lf 6241820755) (lf 139104597278908) (lf 1966147))))) (node (node (node (node (node (lf 1138823) (lf 13825253454) (lf 1138823) (lf 1138823)) (lf 3288719405) (lf 14564368595) (lf 3162371)) (node (lf 13892968591) (lf 8120639543) (lf 6241820701) (lf 3359055)) (node (lf 14698373275) (lf 811075) (lf 66527500754985) (lf 3506559)) (node (lf 100617059360903) (lf 7315529805) (lf 63228563054643) (lf 14631067738))) (node (node (node (lf 1630343) (lf 138552827412566) (lf 1630343) (lf 1630343)) (lf 63225878454323) (lf 14564384979) (lf 3162395)) (node (lf 1269907) (lf 32439015923739) (lf 1135028616360984732) (lf 3318163)) (node (lf 1269903) (lf 56630687883271) (lf 58830516477995) (lf 138548129792016)) (node (lf 12416524425) (lf 12322848423588720623630) (lf 66528306159669) (lf 102266258800686))) (node (node (node (lf 13624254603) (lf 16242221170) (lf 13624254603) (lf 13624254603)) (lf 8929061900174174208146) (lf 119311441764505) (lf 3211569)) (node (lf 1761427) (lf 4094124077) (lf 1859683) (lf 3441003)) (node (lf 1335331) (lf 14027399367) (lf 68726792478765) (lf 133051108442136)) (node (lf 129205167022219) (lf 132505178579089) (lf 66528306077753) (lf 117659958689846))) (node (node (node (lf 918828892453732493) (lf 16913399932) (lf 918828892453732493) (lf 918828892453732493)) (lf 16443220149) (lf 12765570287955624935450) (lf 3375425)) (node (lf 1269787) (lf 139100906021021) (lf 1941733) (lf 3342709)) (node (lf 1876137) (lf 120410416455883) (lf 1974447) (lf 16107405340)) (node (lf 12685025453) (lf 133605361377491) (lf 68727329366077) (lf 126456320278586)))) (node (node (node (node (lf 1335435) (lf 16107814990) (lf 1335435) (lf 1335435)) (lf 3288670225) (lf 14832836821) (lf 3326211)) (node (lf 82209907429036952849055752) (lf 3825541145) (lf 105181121517887267174711324) (lf 3211601)) (node (lf 85837127663781805736280084) (lf 1876169) (lf 136904835915977) (lf 10939924496)) (node (lf 8486322021408760414342) (lf 14832738507) (lf 1666395090623021106) (lf 15436374118))) (node (node (node (lf 92919001391241) (lf 128657491050586) (lf 92919001391241) (lf 92919001391241)) (lf 63225878437907) (lf 1777753) (lf 3178789)) (node (lf 14161240211) (lf 1414162721943142426) (lf 6376087639) (lf 3490145)) (node (lf 2214830105) (lf 127008023044231) (lf 1630361895557480490) (lf 95667712540696)) (node (lf 1400875) (lf 13893197967) (lf 139104933028083) (lf 119858445107246))) (node (node (node (lf 13624369291) (lf 16913309820) (lf 13624369291) (lf 13624369291)) (lf 7852171315) (lf 136903762026649) (lf 3359031)) (node (lf 1761463) (lf 68723570860077) (lf 106994141370980030466244642) (lf 3178861)) (node (lf 811043) (lf 14564335817) (lf 132507057873101) (lf 10940022812)) (node (lf 1417261) (lf 63227757764691) (lf 1693419988130267192) (lf 126456051843126))) (node (node (lf 43433863536651) (lf 170428060852274) (lf 120410684874907) (lf 3506497)) (node (lf 10404368996933625331722) (lf 1135011022027194524) (lf 57731273482279) (lf 3424633)) (node (lf 1026919682631073954) (lf 129207314800843) (lf 1892559) (lf 11677319203)) (node (lf 15906218125) (lf 1089990970954121427) (lf 1711436585662906428) (lf 136351925076026)))) (node (node (node (node (lf 2617319431) (lf 119861129461846) (lf 2617319431) (lf 2617319431)) (lf 132503030833297) (lf 14832803989) (lf 3514795)) (node (lf 7674638256168252850316) (lf 136901614297257) (lf 121510733389981) (lf 3424599)) (node (lf 6936696433977169445004) (lf 125358554317000) (lf 136905372803241) (lf 113259361976336)) (node (lf 7046766631) (lf 15906611405) (lf 133605898215603) (lf 1966243))) (node (node (node (lf 1138699) (lf 138553095848026) (lf 1138699) (lf 1138699)) (lf 133602945179827) (lf 5973401625) (lf 3309861)) (node (lf 12282175635) (lf 102816351084699) (lf 6241853473) (lf 3309923)) (node (lf 2214797329) (lf 1646665) (lf 130307900334251) (lf 113259898847256)) (node (lf 32438747488267) (lf 5436465225) (lf 139104664576181) (lf 128654538260526))) (node (node (node (lf 95117487743115) (lf 136354877866086) (lf 95117487743115) (lf 95117487743115)) (lf 4094074901) (lf 1117012018828214424) (lf 3506487)) (node (lf 48932092846089) (lf 4094009373) (lf 1089999767986790562) (lf 3285391)) (node (lf 1859747) (lf 15638012041) (lf 139104396091565) (lf 10469531676)) (node (lf 7315234859) (lf 50033618214931) (lf 136905641238713) (lf 136351656640566))) (node (node (lf 9731956871) (lf 12416639155) (lf 120410617757850) (lf 3195205)) (node (lf 14698127515) (lf 3825606689) (lf 1612345298024710182) (lf 3375485)) (node (lf 56628540153895) (lf 1053962173398221003) (lf 16175177961) (lf 12482723875)) (node (lf 26941189349391) (lf 1089990970954113170) (lf 139104127525053) (lf 14630469699)))) (node (node (node (node (lf 11208302727) (lf 128657222615126) (lf 11208302727) (lf 11208302727)) (lf 1080961229026295952) (lf 12617996333166656897094) (lf 3211535)) (node (lf 3422773267) (lf 833265998702641304) (lf 1135028616763703500) (lf 3391835)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 9150666052578913616040) (lf 128652524994576)) (node (lf 12416524455) (lf 44535523139655) (lf 133605831098546) (lf 16644333688))) (node (node (node (lf 2885902347) (lf 15705350250) (lf 2885902347) (lf 2885902347)) (lf 133602945163411) (lf 8120901705) (lf 3408175)) (node (lf 12282175623) (lf 846779546229620890) (lf 1585318752055656480) (lf 3309929)) (node (lf 10805813393) (lf 5973352521) (lf 129207851638955) (lf 15369175064)) (node (lf 102816082665643) (lf 12396576851988690042896) (lf 9150688575524852891828) (lf 138550143057966))) (node (node (node (lf 112711552868493) (lf 136355146301546) (lf 112711552868493) (lf 112711552868493)) (lf 16443154611) (lf 51133398212635) (lf 3506491)) (node (lf 14563942553) (lf 103916399665309) (lf 893029) (lf 3506547)) (node (lf 1417379) (lf 58829979639883) (lf 9298226494919463764140) (lf 10469810204)) (node (lf 7315365933) (lf 102158438002440724053245970) (lf 1121530463204868280) (lf 117660227125306))) (node (node (lf 11745222795) (lf 1515577) (lf 8389369947) (lf 3342661)) (node (lf 12550627475) (lf 175925618933792) (lf 15504007335) (lf 3383707)) (node (lf 96218610196615) (lf 5436448843) (lf 132507057856721) (lf 13825761358)) (node (lf 1360112928808026126) (lf 7852433491) (lf 139104060407996) (lf 16241279043))))) (node (node (node (node (node (lf 1204359) (lf 15369617486) (lf 1204359) (lf 1204359)) (lf 3288719401) (lf 14832804051) (lf 3187075)) (node (lf 7600842263877932630150) (lf 66524279136281) (lf 8389369933) (lf 3457359)) (node (lf 120409073868947) (lf 11953940565911115726914) (lf 13282128667113555558440) (lf 3539327)) (node (lf 127005875298439) (lf 5436448781) (lf 1666395641519816786) (lf 1876003))) (node (node (node (lf 9740205152083657170950) (lf 14630559834) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 63225475784723) (lf 14564384967) (lf 3293467)) (node (lf 1466515) (lf 1414163272303001642) (lf 778331) (lf 3375457)) (node (lf 10738679950) (lf 98531217821732469624815622) (lf 1630362445917470794) (lf 85772107743256)) (node (lf 15637881001) (lf 12322848423588720590862) (lf 112434528969722038816768052) (lf 11677491246))) (node (node (node (lf 11476787339) (lf 16643981413) (lf 11476787339) (lf 11476787339)) (lf 1482805) (lf 136903762043081) (lf 3162419)) (node (lf 14429905043) (lf 4094124061) (lf 63229100089443) (lf 3457387)) (node (lf 319523) (lf 14564270279) (lf 13429720636300764741676) (lf 136349643374616)) (node (lf 6862972516324592599178) (lf 132505178546321) (lf 66528305946681) (lf 119858981978166))) (node (node (node (lf 1171471) (lf 136355683172466) (lf 1171471) (lf 1171471)) (lf 1499191) (lf 12765570287405265141786) (lf 3408193)) (node (lf 50031738724379) (lf 139100905971869) (lf 2007269) (lf 3252619)) (node (lf 1482925) (lf 129206509478091) (lf 1925351) (lf 133051376877596)) (node (lf 11879686285) (lf 120410953375891) (lf 68727329235005) (lf 128655343566906)))) (node (node (node (node (lf 1335443) (lf 133054732320846) (lf 1335443) (lf 1335443)) (lf 11215841098488869093392) (lf 16443449557) (lf 3350935)) (node (lf 6493974569610265067656) (lf 8120639529) (lf 139103053766869) (lf 3162451)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 136904835915945) (lf 95667175669776)) (node (lf 8486322024707295297670) (lf 15906480331) (lf 134706483716307) (lf 15704342563))) (node (node (node (lf 110511187435657) (lf 16107913306) (lf 110511187435657) (lf 110511187435657)) (lf 92484965266054652776169490) (lf 5973401685) (lf 3195173)) (node (lf 14161436819) (lf 103916399648939) (lf 6376087631) (lf 3514795)) (node (lf 2214830097) (lf 963883583378350214) (lf 15906726115) (lf 100065759117336)) (node (lf 32438747504683) (lf 936862535504150670) (lf 136905641320661) (lf 11677769774))) (node (node (node (lf 13624500363) (lf 128658296356966) (lf 13624500363) (lf 13624500363)) (lf 4094107701) (lf 136903761928345) (lf 3408183)) (node (lf 14429905031) (lf 68723570860061) (lf 133606435250403) (lf 3244397)) (node (lf 1368227) (lf 15638077641) (lf 139104127639757) (lf 95667980976156)) (node (lf 3288703019) (lf 63228026200147) (lf 1693419988130136120) (lf 128655075131446))) (node (node (lf 43433863536647) (lf 170428060852262) (lf 120960977617098) (lf 3522881)) (node (lf 10537361555) (lf 4094107697) (lf 1612345848116297798) (lf 3449251)) (node (lf 1368103) (lf 120410416439435) (lf 1892527) (lf 11678277678)) (node (lf 8707709976289488486540) (lf 981902380739747986) (lf 1711436585126035516) (lf 138550948364346)))) (node (node (node (node (lf 2617368583) (lf 14362124374) (lf 2617368583) (lf 2617368583)) (lf 132503030800529) (lf 16443416725) (lf 3547567)) (node (lf 7674638256168252850312) (lf 136901614297241) (lf 139103053766813) (lf 3490135)) (node (lf 8117288054694580748428) (lf 1630279) (lf 136904835670185) (lf 117657408552976)) (node (lf 3825606697) (lf 14832738445) (lf 134156727894226) (lf 16241279011))) (node (node (node (lf 1812062219) (lf 15435874405) (lf 1812062219) (lf 1812062219)) (lf 133603213615283) (lf 66526426882073) (lf 3326245)) (node (lf 1253511) (lf 103366643826858) (lf 6241787937) (lf 3424615)) (node (lf 270361) (lf 5436416071) (lf 130307900137643) (lf 117657945423896)) (node (lf 58827831894059) (lf 5436465169) (lf 139104933028053) (lf 16107552814))) (node (node (node (lf 95118293049483) (lf 138553901154406) (lf 95118293049483) (lf 95118293049483)) (lf 7852236853) (lf 1794139) (lf 3522871)) (node (lf 10330573028833030774804) (lf 8389107757) (lf 1876069) (lf 3482023)) (node (lf 434221) (lf 1663051) (lf 132507057627309) (lf 113260167282716)) (node (lf 4094042157) (lf 63227757748243) (lf 136905574121688) (lf 138550679928886))) (node (node (lf 96216999387271) (lf 12416639143) (lf 1810525) (lf 3227973)) (node (lf 102814874558611) (lf 175925887434800) (lf 15638257891) (lf 3391869)) (node (lf 30239724199943) (lf 1053955576194228362) (lf 16175177905) (lf 12483584058)) (node (lf 1360113478899417126) (lf 1744981) (lf 139104597410012) (lf 15435874371)))) (node (node (node (node (lf 1171591) (lf 16107880534) (lf 1171591) (lf 1171591)) (lf 1466419) (lf 1540282755513507922) (lf 3375377)) (node (lf 5570256915) (lf 1116994424494424216) (lf 995415378645057692) (lf 3490139)) (node (lf 1319067) (lf 56630687948871) (lf 1925227) (lf 16107307024)) (node (lf 11342766217) (lf 44535523139599) (lf 2007157) (lf 16912449571))) (node (node (node (lf 5033385995) (lf 1966181) (lf 5033385995) (lf 5033385995)) (lf 133603213598867) (lf 5973286937) (lf 3457327)) (node (lf 14429659271) (lf 102816283967642) (lf 1585318752055590944) (lf 3342697)) (node (lf 10805780625) (lf 7047094345) (lf 1062978719843958954) (lf 126454038577176)) (node (lf 102815948431499) (lf 114912858316945) (lf 9298262528114529304756) (lf 102266795671606))) (node (node (node (lf 112711552966797) (lf 138554169589866) (lf 112711552966797) (lf 112711552966797)) (lf 12685090997) (lf 50033349713947) (lf 3522875)) (node (lf 14563877001) (lf 139100906021045) (lf 958565) (lf 3539315)) (node (lf 1482915) (lf 50033081278475) (lf 1974507) (lf 15369207836)) (node (lf 11879686315) (lf 120410953392339) (lf 136904768684216) (lf 119859250413626))) (node (node (lf 13892706443) (lf 3825655861) (lf 6241869853) (lf 3211591)) (node (lf 14698111123) (lf 581699) (lf 1044962122311188646) (lf 3408255)) (node (lf 100616656707719) (lf 6241755211) (lf 1085497268139327664) (lf 14362001443)) (node (lf 11745452199) (lf 7852466261) (lf 1139544861982818492) (lf 16643981379))))) (node (node (node (node (node (lf 1335431) (lf 126457662455886) (lf 1335431) (lf 1335431)) (lf 3288719377) (lf 16443416787) (lf 3195139)) (node (lf 82209907429036952849072140) (lf 3825639449) (lf 6241755165) (lf 3490127)) (node (lf 120409073868939) (lf 1679561) (lf 13282196222757233557544) (lf 83572547584016)) (node (lf 6715398561535624495238) (lf 7315628109) (lf 1666395641519816754) (lf 1335397))) (node (node (node (lf 84122371432583) (lf 15369715802) (lf 84122371432583) (lf 84122371432583)) (lf 32439284424723) (lf 14430134471) (lf 3375389)) (node (lf 1728659) (lf 1414163272303001626) (lf 778327) (lf 3408225)) (node (lf 1318945) (lf 118211393167559) (lf 1630362445917470762) (lf 10200834072)) (node (lf 15637749897) (lf 12322848423038629232654) (lf 112434676543674628493180980) (lf 113261375242286))) (node (node (node (lf 13624270987) (lf 16644874360) (lf 13624270987) (lf 13624270987)) (lf 3825639475) (lf 119311441666201) (lf 3309875)) (node (lf 1499271) (lf 8389107771) (lf 106993846205060452603936802) (lf 3506539)) (node (lf 352291) (lf 15638012103) (lf 13429788191944442740780) (lf 138548666662936)) (node (lf 8633859947400709554314) (lf 1728595) (lf 66527500640313) (lf 12214640694))) (node (node (node (lf 43431850270727) (lf 138554706460786) (lf 43431850270727) (lf 43431850270727)) (lf 31339772796967) (lf 121510733439179) (lf 3440961)) (node (lf 50031738707987) (lf 139100905906333) (lf 1892455) (lf 3375481)) (node (lf 1876141) (lf 129207314784459) (lf 1925327) (lf 136349911810076)) (node (lf 12684992653) (lf 133605092909203) (lf 1711436585663037532) (lf 16107651130)))) (node (node (node (node (lf 89070240874630) (lf 136353267253326) (lf 89070240874630) (lf 89070240874630)) (lf 97318524526737) (lf 14564368533) (lf 3449251)) (node (lf 7674566190327676371080) (lf 8120639513) (lf 121510733455517) (lf 3277139)) (node (lf 121508719730843) (lf 1876173) (lf 128108608430249) (lf 100065222246416)) (node (lf 3288670247) (lf 13758980237) (lf 134706483716275) (lf 15704809578))) (node (node (node (lf 900803498022609030) (lf 133055537627226) (lf 900803498022609030) (lf 900803498022609030)) (lf 92487031301390908245950482) (lf 5973401673) (lf 3227941)) (node (lf 954862087250813074) (lf 103916399648923) (lf 6376054863) (lf 3539297)) (node (lf 270365) (lf 1035941177416278150) (lf 15906726091) (lf 102264782405656)) (node (lf 58827026571307) (lf 1712209) (lf 136905641320629) (lf 15369355310))) (node (node (node (lf 7453250302387237781643) (lf 16108011622) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3825639445) (lf 1117012018962530504) (lf 3424567)) (node (lf 963870386017157254) (lf 4094074909) (lf 1053968771944571042) (lf 3309933)) (node (lf 1400995) (lf 15638143177) (lf 139104127639725) (lf 100066027552796)) (node (lf 4094009387) (lf 63227623530515) (lf 1693419987324829752) (lf 16107618358))) (node (node (lf 9961593089371192508422) (lf 170427993702438) (lf 120960977617050) (lf 3547567)) (node (lf 10537361547) (lf 4094107681) (lf 1612345848116297766) (lf 3187075)) (node (lf 30239724216359) (lf 129206509461643) (lf 1695919) (lf 12214255651)) (node (lf 1433647) (lf 1089988771796639890) (lf 139104664527069) (lf 13825065027)))) (node (node (node (node (lf 4764852231) (lf 15369683030) (lf 4764852231) (lf 4764852231)) (lf 1080961229026328744) (lf 1761367) (lf 3383707)) (node (lf 7674638256168252833928) (lf 136901614280857) (lf 139103053717661) (lf 3539287)) (node (lf 8117414157133615939732) (lf 47834058006599) (lf 8855486620552901755048) (lf 119856431841296)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 134156727894194) (lf 16241680498))) (node (node (node (lf 2885804043) (lf 15436914790) (lf 2885804043) (lf 2885804043)) (lf 102816619585683) (lf 8120901717) (lf 3244331)) (node (lf 1499289) (lf 103366643826842) (lf 5973352481) (lf 3457383)) (node (lf 270353) (lf 5973286983) (lf 15772442827) (lf 119856968712216)) (node (lf 58827831861259) (lf 5436448785) (lf 139104933028021) (lf 133052584837166))) (node (node (node (lf 95118293082253) (lf 16108044394) (lf 95118293082253) (lf 95118293082253)) (lf 12416622771) (lf 51133398278219) (lf 3359035)) (node (lf 12416393365) (lf 8389107741) (lf 827491) (lf 3391859)) (node (lf 10773348927599370633250) (lf 50033081294923) (lf 139104127393965) (lf 117658213859356)) (node (lf 3288702989) (lf 63228026183699) (lf 136905574121656) (lf 12482797626))) (node (node (lf 11745239183) (lf 12282388647) (lf 6241869909) (lf 3260741)) (node (lf 102814874558603) (lf 175925887434784) (lf 128108608643271) (lf 3416479)) (node (lf 56628540203047) (lf 1053962173263995018) (lf 16175145169) (lf 1335363)) (node (lf 1360113478899417102) (lf 5973385299) (lf 139104597409980) (lf 15704342595)))) (node (node (node (node (lf 11208351879) (lf 133055269191766) (lf 11208351879) (lf 11208351879)) (lf 32439284441139) (lf 1540282755513507910) (lf 3490065)) (node (lf 5570453523) (lf 1531963) (lf 1135028616763703452) (lf 3539291)) (node (lf 10805797007) (lf 47834057990151) (lf 59930565173323) (lf 133050571571216)) (node (lf 12416589993) (lf 43435743043599) (lf 68727597867123) (lf 16912769148))) (node (node (node (lf 9597722763) (lf 1966309) (lf 9597722763) (lf 9597722763)) (lf 6863008549520194945170) (lf 8120901657) (lf 3506479)) (node (lf 14429905049) (lf 1548349) (lf 1585318751787155488) (lf 3359083)) (node (lf 88521223381137) (lf 7047159881) (lf 1941613) (lf 128653061865496)) (node (lf 129205167038635) (lf 114912858284177) (lf 9298276040562678857908) (lf 12214362166))) (node (node (node (lf 918828891648401546) (lf 16242311282) (lf 918828891648401546) (lf 918828891648401546)) (lf 16443187381) (lf 12765570287955625001034) (lf 3277117)) (node (lf 14564139161) (lf 103916399599773) (lf 1876195) (lf 3277173)) (node (lf 1417385) (lf 58829174300683) (lf 1974503) (lf 126454307012636)) (node (lf 12684992683) (lf 133605092925651) (lf 2072701) (lf 12483076154))) (node (node (lf 11745222791) (lf 3825655849) (lf 68725718605853) (lf 3162443)) (node (lf 12550627467) (lf 614467) (lf 1908841) (lf 3441023)) (node (lf 127005875314855) (lf 7315497035) (lf 1990771) (lf 14362632278)) (node (lf 792729753094504590) (lf 5973385237) (lf 1139544861982818492) (lf 117661569302606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe82435c3e30851 0xd2c189486d8952 0x21c621f873c90df 0x1d02439c6fb0cc5) (w 0xada43ac861087e 0x185433648778146 0x21c643888528cdb 0x1baa43cc0e3056d)) (q (w 0x30c007487b8dda 0x111c189487d8192 0x21fe37d8638888f 0x1bae37586ed0d51) (w 0x184c440c7030c01 0x185c37c86009107 0x1a92443c6e7110b 0x1bec37c48898df6))) (q (q (w 0x12fc445c6010d4a 0x195e37d8656911b 0x55c33c86a30c65 0x1732448c305111f) (w 0x184435b4893910e 0x18e244bc4f3112b 0xefc189463990e6 0x40423843bd877a)) (q (w 0x1ab430f489986da 0x226e0bb81f48c3f 0x1d8a44ec2390569 0x1c1244fc82d08fa) (w 0x1d8a450c6010c2a 0x129c30048a3858a 0x229e0518124914b 0x1b9c30b86f91149)))) (q (q (q (w 0x204a30bc4310b9a 0x7da452c4a5094e 0x8f400748a9836a 0x1bbc32248ab82a2) (w 0x8be0ab822f0c56 0xbd2322c28304d1 0x97c2df48ad858e 0x6e00d8030915f)) (q (w 0x198a458c257047d 0x16ac2cc48b38cae 0x1bd437b86a6916b 0x22e605c87a8916f) (w 0x22ee05b80b90f85 0x3a45ec0830249 0x230603d88bf8efe 0x19ac355c6ad0d55))) (q (q (w 0x1a12462c4bd1187 0x1ab434346858daa 0x193a463c63f0d0f 0x1bdc332460f8c1e) (w 0x1bec34c464f8dea 0x196a464c6a50d33 0x1bdc32c48cb8c26 0x232e465869c919b)) (q (w 0xbe23c1c783001d 0x1e7c00748cf918a 0x1dd63ba800e91a3 0x1802469c0ed01de) (w 0x228432a46ff8dfe 0x110e22184469143 0x111e3d580831001 0x7e446ac6110c79))))) (q (q (q (q (w 0x1f400746698cd2 0x12a4253877f0ffe 0x3f4080800e91af 0x236e37d864a91b3) (w 0x237e13688dd8cc6 0x17d2309c6130ca5 0x1a4a329c4e309ca 0x1bec34846938dda)) (q (w 0x23863b8800e8d23 0x180431e86d50e01 0x1902471c1f90c7b 0xa0c41046418c2a) (w 0x124418948e58f86 0x1f0c21887d291cf 0x23ae34886a491d3 0x492476c6f70de9))) (q (q (w 0x23c607f88ef80fa 0x5aa479c0ff001d 0xc1247ac8170efe 0x13942fb48f78ce2) (w 0x1e7c0b548f989c6 0x183431a479f9096 0x93c447460d82ae 0x1ec0924635860a)) (q (w 0x23ee2d585d8911f 0x165a3bfc77f11e5 0xad2479c4df09ca 0x1a9247ec2b70092) (w 0x230c17c48ff90fe 0x240e25387da9203 0x40c07f80fb0f05 0x241e466864c920b)))) (q (q (q (w 0x1a0a484c5ab0b2d 0x242e35286838df6 0x166a34dc6f70d35 0x16ac2ea490d899a) (w 0x20742848818921f 0x244e1e888289223 0xb143b4491590a2 0x21cc37c4917858e)) (q (w 0xb5c37cc60105f2 0x1f8c162875e90e7 0x1d9416287e89233 0x1d3416b87ba9237) (w 0x1d8416b885c923b 0x24863b6800e923f 0x16523bdc77b001d 0x622491c4df09ca))) (q (q (w 0x1ab43814189829a 0x138427285d68e07 0x1ea421887b8924b 0x24a62cf85cc924f) (w 0xaa235fc6fb0d7d 0x24ae16686fb836a 0xbea496c20705f5 0x1b62334c2070cd2)) (q (w 0xe2c1ba46d98dda 0x1b72497c46f08e6 0x19a438b46dd8c2a 0x2004223807902ee) (w 0x111e03284a9094a 0xbda498c081001d 0xb5c499c5eb0c9e 0x19a60bb8668926b)))))) (q (q (q (q (q (w 0x24de36b86f70c99 0x1ba249cc4e30ab5 0x198c17b46e991da 0x24f637786029277) (w 0x24fe0ab80010c56 0x1c5a4a0c5a10b99 0x250e081890500e6 0x7ea36bc6f70dad)) (q (w 0xa0c42d4945836a 0x7dc31c82f8928f 0x181430180009293 0x18162ce85e88c07) (w 0x9ba4a5c59f0b11 0x10142514907920e 0xa041418744929b 0xbdc45982a8929f))) (q (q (w 0x1fac0da87b89167 0x254e14187a092a3 0x1f024aac4a91019 0x12a440749578952) (w 0x256e254881092b3 0x20024aec10308dd 0x9b24afc4a50952 0x8a4155496182ee)) (q (w 0x185630a865c92c7 0x1cd232ec59f0bd5 0x5dc27949658502 0x54c26f84d092cf) (w 0x1846308865089a3 0xbea4b4c4a70ffd 0x16742fa496b8506 0x167415f85f892db)))) (q (q (q (w 0x123624688e692df 0x12a44b448e788da 0x3f4053847292d3 0x25ce20685ba92e3) (w 0xbdc4bac8dd04d5 0x161429f896c92ef 0x25e623482b892db 0x1b124bdc10508dd)) (q (w 0x184435b46c58daa 0x17d413185ba8c23 0x8a415346b78bf6 0x25f60da85288dab) (w 0x1dea360c6f70d81 0x101c1f7497f8952 0x260e262852a9303 0xa924c2c53f0bf5))) (q (q (w 0x1f449849878c2a 0x1f623b8c77112ae 0x5dc13449318952 0x262e25288289313) (w 0x201a4c6c4110bf5 0xa0c4ac498f8952 0x1a36377868c9323 0x1bbc33f49938ce2)) (q (w 0x26562cf88108cff 0x20e04080831241 0x1ed44cbc2070e39 0x266e1f184729333) (w 0x49235ac6ed0d69 0x102c18946ed8092 0x195436e858a933b 0x11ba36ec26f098a))))) (q (q (q (q (w 0xd44189499f8716 0x159426849a1881a 0x177412f85bc89a3 0x57c10c49a38baa) (w 0x25b429242198436 0x25b627f85dc8437 0x145a4d2c2570535 0x269e2ea85d9034a)) (q (w 0x3a4d4c6c50a51 0xc404747298e52 0x449e8670811f 0x15a42674671860a) (w 0x89c49f493d8ada 0x98c2df49ab843e 0x56400749ad8be2 0x175427289a282b3))) (q (q (w 0x26c60388124935f 0xaf24d9c4c30b2d 0x8042be49b58472 0x26e620685f4936f) (w 0x26ee40980e50ead 0x158438982070f4d 0x98c17549bd9332 0x137c26749bf8be2)) (q (w 0x27062548808899f 0xcb24e1c4a90f4d 0x240425d432d868a 0x127c18684a0868b) (w 0x12441b38470893f 0x240620885948943 0x17524e2c3e108de 0x17624e3c515088a)))) (q (q (q (w 0xbea0d2c5d5034a 0x24246ec26b11ba 0x11ca4e4c391072a 0x8e42cd499f933e) (w 0x27362cf88929397 0x1bf24e7c88b0975 0x180422f89d18d36 0x2756252847b13a7)) (q (w 0x275e1ab835d0ce1 0x11bc236804b06e9 0x276e16b82f693b3 0xada2adc3930ab5) (w 0xa8c2c549dd8206 0x14ec15e49df8a56 0x107c47584be8a77 0xf4c1e4867091d7))) (q (q (w 0x96c13182b493c3 0x229e09d88a693c7 0x25c04980190061 0x279623d84628033) (w 0x12ea37ec6fd0c01 0x1a724f3c4611192 0x8e42cb48839106 0x4ec078812493d3)) (q (w 0x3cc09249eb80f2 0x9aa4f7c13b13db 0x27c610e88a19142 0x184e13586130d29) (w 0x1d32380c7010c01 0x70c4da49f3825e 0x27de1d984be93eb 0x1a524fcc43f0975))))))) (q (q (q (q (q (q (w 0x107c381c6010e06 0x273a4fec31d13f7 0xb8c3a649ff8912 0x280623d847d0f76) (w 0x1bd437bc6f70df9 0x273a501c5e70deb 0x19ec1824a0588f6 0x281e05f872a8cf7)) (q (w 0x1752325c8890c95 0x1ab434a457b8af6 0x22260e188aa8d2b 0x180415586150e09) (w 0x23663b688d89413 0x282e357866d13b5 0x10a232ac66f0ca9 0x4d44e7466f8046))) (q (q (w 0x283e14a85d8941b 0x27ea508c2cd054d 0x27ee3d4831d124e 0x284e337832f0851) (w 0x9e450ac0210311 0x9e40b08a14942f 0x10fc45c872a942b 0x15743da4a19882e)) (q (w 0x2876381841a9437 0x287e35486930839 0x28862d782330b2d 0x196233ac6750609) (w 0x1bde15486598dee 0x1752511c263056d 0x222c25c4a258a12 0x28a62d585f4944f)))) (q (q (q (w 0x273a3b6c76d10f9 0x17aa43ec74d0256 0x19e41824a2b8b3a 0x166c12d85be8cf3) (w 0x2e42294a2d8b2a 0x1124506872a945f 0x13cc0c985069463 0x264c182419389da)) (q (w 0x28ce22585d89327 0x11ca34ec6ad0d39 0x19641534a35820e 0x282e50584ba8cb3) (w 0x254e4a9828f140d 0x11d423d85f50f75 0x222e44584bc940f 0x274630089d108c1))) (q (q (w 0x1e8a51bc31d0741 0x67400d4a398552 0x6760a984ce8037 0x61a121c1510485) (w 0x5340c64187829a 0x133e27285ba831b 0x134a2ddc4e50b79 0x54412044d382a6)) (q (w 0x7160a781c48483 0x62a0e3c14f038d 0x13942dc418b829a 0x8fe0a8823e8b73) (w 0x16fa2dec4e5115d 0x53c0e445bf89ca 0x156627185588393 0x146a28bc4e10a2d))))) (q (q (q (q (w 0x138428c451b89c2 0x22be0a888b08a33 0x2682041c07d0105 0x13944b948b189ca) (w 0x24f60a9893c92e7 0x6e24d0c4111359 0x136428241b9828e 0x169e26e85a68a0b)) (q (w 0xd82192c2fd0649 0x1364283436185fe 0x16a626e85a88a0f 0x8b22d2c4dd0b49) (w 0x136c2a3422d8292 0x151626d85448a8f 0xf6a1ecc30107b1 0x52c26443db8602))) (q (q (w 0x131e0a584c68993 0x2792265c14b0995 0x52411749ad894a 0x23ae25388ea845f) (w 0x281217fc2ff13ad 0xc044f049d7894a 0x279625289e693c3 0x2304c6090001)) (q (w 0x181c000460b8c16 0x181e31581568003 0x55a315c62d02ad 0x18c40ab462d8c5e) (w 0x55e31981568c5f 0xc12318c6730609 0x1c1430043058cee 0x18a635686288c03)))) (q (q (q (w 0x188a319c6ef0d61 0x1bc400046238dde 0x18ae378862a8003 0x18b2318c6f10c61) (w 0x1b9433a462d8dca 0x18be369862e8ce7 0x1862182c6d30609 0x1a8c31246198d46)) (q (w 0x182635186088c4b 0x192233ac6a30cf1 0x198430546498cc2 0x5360a6800e8c17) (w 0x3a0aec15d001d 0x50c007415382a6 0x53e0a7800e8287 0x3a0a8c151001d))) (q (q (w 0x1ddc007415b82b6 0x19de3c3800e8cc3 0x3a33cc78b001d 0x1e4c00746a38f2e) (w 0x1ac63a5800e8d5b 0x3a369c79b001d 0x1c2c00746e58f1e 0x1e003816a801f)) (q (w 0x5aa005c00b02d5 0xc0c264400d801a 0x131e18184c682d7 0x5aa264c3030995) (w 0x135c263416b89ae 0x132626b84c8898f 0x24f2265c4df09a5 0x13944d044d389be)))))) (q (q (q (q (q (w 0x1bc61ad8a368ddf 0x542382c273115d 0xbda385c00b000e 0x2b42cb474b858a) (w 0x140c448477787da 0x7406747878a02 0x1e3e02481c68f17 0x71a3c9c1df05d5)) (q (w 0xaf43cbc2b703be 0x24f600480ab0f37 0xeb24d0c8850cc5 0xda423849e7862a) (w 0x24062028900940b 0x28de2cb84070b35 0x28ee2fc81e90ab1 0x183251ec0f1056d))) (q (q (w 0xc5c3384a3f85aa 0x3040a94a41863e 0x268417d4a43818e 0x291e05383ec948b) (w 0x2ba524c4c30b35 0x45408c80a104c2 0x98647e81c68143 0x1832525c045038d)) (q (w 0x1c4904a4d832e 0x1662527c00b001a 0x1e3a528c21d078e 0x155e15b82b50aae) (w 0x1e3e10e83c71491 0x11ba4d9c21d1365 0x1e5c4da4a49878e 0xc841d247978472)))) (q (q (q (w 0x254c17b406780ce 0x295637a85ea94a7 0x179a4d0c9a105ed 0x23b422f85850a3e) (w 0x296633a86ba94af 0x15162a286750d9d 0x296e31586b90a09 0x11c252ec55f0f61)) (q (w 0x28c4904a5f8206 0x11b4237804b0cde 0x28ee51d85f494c3 0x11b2531c5b50be9) (w 0x10841d083c706aa 0x1bfc44086930d0e 0x9ec2ce85d894cb 0x29a64ed8a678bd6))) (q (q (w 0x133a535c2c70df1 0x87415b4a6d84c6 0xd6c4e94a6f81c6 0x17d453685fa93a7) (w 0x29c61e3842894db 0x14ac29281d30a8d 0x293e3d78a4e83a7 0x117a1edc99307b5)) (q (w 0x284c3d983c706b6 0x264e37e855d0d36 0x17ea539c55f0339 0x12e2500c4751402) (w 0x1aac20d845f0736 0x1bf444086930d36 0x5c1924a758dfe 0x14942628a5c864b))))) (q (q (q (q (w 0x15243d9835b0a7e 0x14160cc850494ef 0x13142c088930b92 0x1b340e986ff10f6) (w 0xf3431886730d72 0x1bf4360835b13a6 0xd6c262852483a7 0x160629f85490f66)) (q (w 0x294a53cc3d114e9 0x11d43dc85fb057e 0x125c24c831294a7 0x29f605c872a94f7) (w 0x1ee453fca19124d 0x2a0e30686d09503 0x293a4dcc40b1371 0x277c2324a858426))) (q (q (w 0xe8433e832488cb 0x10ec25886310746 0xecc1d881d2864b 0x4d417b41d38972) (w 0x277e1e8841c8cfb 0x2a1e21480a707e1 0x9340cc854302ad 0x19d42e485e70bd6)) (q (w 0x74c1e6859f139a 0xec42ae87b313a6 0x23b454084b90766 0x1bfc37e86ab10f6) (w 0x1dac3d287ad1102 0x29f20e9c7b50f72 0xd6c192424d826a 0x1eb42a485810f66)))) (q (q (q (w 0x1eec23b84790f4a 0x1eea192c43108f6 0x12cc493847b14a6 0x1a1c33686c1064a) (w 0x1ee444086010dfa 0x1eea192c7b503a6 0x101c509458194ee 0x1adc2fa83091372)) (q (w 0xe643d785810abe 0x29722c0c7bb0afe 0x1ea41e8841b063a 0x1bf434a86c10b02) (w 0x74c23d84751102 0xbea0e9c3250f6a 0x9344e743258402 0x1ec22c0ca81049b))) (q (q (w 0xc7c20f492793fa 0x14ac18e816a94a7 0xd401d8a77874e 0x23dc3598a530c06) (w 0x12e41d983b10cea 0x1b0434386ab08c6 0x1bf444086930d36 0x15743d9835b0dfe)) (q (w 0x1ea453a83d30792 0x1dac3d287ad0b02 0x16063da8a8103a6 0x29f62e782510b4d) (w 0x1ed2544c3df0b29 0x16c45444a8b8abe 0x29f653e85c89513 0x224c2d3825505ed)))))))) (q (q (q (q (q (q (q (w 0x12d44a986010cda 0x1b7c53e84e90742 0x2a241898333060a 0x1ecc0ce835b0a4a) (w 0x1ebc29f85490aa2 0x11e43db87a50f5a 0x21ec23d87bb08ee 0x1a1c37e86c10dfe)) (q (w 0x1ee22d3c7b11102 0xebc4db495392a6 0x16744a98892951b 0x1ed454585a7140e) (w 0x2a040e985810f72 0x169e52e87b483a7 0x14fc2a485290f65 0x280415f8a3892a7))) (q (q (w 0x278401b89530bf6 0x294c1d083a70766 0x1a1c20d845708b2 0x220430a86930d82) (w 0xc7430086ff0dfa 0x74c3d487b50b4e 0x11e423a876b0f5a 0x2a042c0847b0f76)) (q (w 0x16062d9859683a7 0x16ce2a4855113b1 0x29b4186855d13b1 0x28e61c6837492a7) (w 0x11ba540c3b30ce9 0x2a461e38a8f81e6 0x254c2fa840714d9 0x27ee4fd8a5c92a7)))) (q (q (q (w 0x14162e485050b99 0x11c03980a71241 0x2a4e092846f08e2 0x122e33986a10915) (w 0x1ed2350c3c70b29 0xc7420f49fb93f6 0x161404f83d8952b 0x76417c409f8b0e)) (q (w 0xa240ab82d50bd2 0xf663b587ad096a 0xe941d0803906c1 0x27c27484c506c3) (w 0x23dc340868d07b2 0x140c28086730cea 0x1eb44e6859f0b92 0x1b64300866d0f4a))) (q (q (w 0x1bf447686ff10f6 0x120424288810d0e 0x11d41f18a8e87b3 0x1ec2274c4890e9a) (w 0x105c3dc855f07b2 0x1eac4fd84e90f6e 0x23621ecc7b503a6 0x14941aa84710192)) (q (w 0x1ecc2af87b1098a 0xe644a9853f0a92 0x1bf436089fb08ea 0x74c3d583d90f76) (w 0x1db21ecc7b50afe 0xf8c236846f0096 0x27ec23a83d90f6e 0x1ee450c81d30f56))))) (q (q (q (q (w 0xdf429241d393f6 0xf8c5304387870e 0x1ea454a85a687b3 0x10a22d3c6ff0d26) (w 0x74c12646818652 0x22dc25d41d38b4e 0x12ea45bc5eb049b 0x74a4a9c2f71186)) (q (w 0x24820e9c7b914fe 0x16742cb49fb803a 0xaf417081c69433 0x16642f882b694c3) (w 0x287e50f84ba94ff 0x28562df85bd1429 0x2a3e15c82590481 0x8741354a97857a))) (q (q (w 0x70c07b82b89533 0x11c405583ee9537 0x2a7e18e841a953b 0x17aa550c3c70835) (w 0x2b449e4aa38b8a 0x2a961ba8470927b 0x27641f780090156 0x2aa611c8278954f)) (q (w 0xbda50cc4c31431 0x1b8a555c89312de 0xc745324aad8c1a 0x106c548874c94cb) (w 0x1bfc4e786930912 0xf1c2104aaf863a 0x2ace13d82f69563 0x123e249848f0625)))) (q (q (q (w 0x6e631686370371 0x1cac03881330e19 0x1ea445c81250eda 0x19fc47b462d824e) (w 0x1784292436186c2 0x11c404f83550bc3 0x23dc55780f30d1a 0x122424084b10e9a)) (q (w 0x13143d587a50f5a 0x1bf436086ff0db2 0x2a4a31bc3b10766 0x29a233fc0f30276) (w 0x1bf447687bb123a 0x1db63a686010cda 0x18dc4e7842b0cfe 0x1eec3d583b50e1a))) (q (q (w 0x17842c2463783a6 0x11bc23883c706aa 0x19fe244874d01e6 0x1aac33f86370979) (w 0x1bf444086d90d82 0x2a2c3d884c50dfe 0x18de3dd87b30f56 0xc7449080c30f51)) (q (w 0x4940c9801d00e2 0x1d3433a813b0d76 0x1e943d684890902 0xed438683b10766) (w 0x22e6219872a8cff 0x248406180b10f52 0x29a6092801d00e2 0x10ac534813b0ed9)))))) (q (q (q (q (q (w 0x74c2e0867f139e 0x1c3437f86b50f76 0x18dc3db467f876a 0x11c4fd46379436) (w 0x11bc2388125014e 0x1db609389f301e6 0x4924f9c0650749 0x1db431b49fb80ca)) (q (w 0x15442fa46378f56 0xf1c1aa821a8edb 0x1e8210dc46f08e2 0x161a549c229018e) (w 0x1e8c54982a712de 0x86c071810311b2 0x1bf436c88cd0d82 0x2a2c3d884c50dfe))) (q (q (w 0x18dc3d587b30f6e 0x2a4c50846379436 0x236407987a30e9a 0x19fc46cc0e30206) (w 0x1bf446687bb097a 0x18b233fc8810d56 0x4bc3a680f3152a 0xc744f9496f896e)) (q (w 0x2364093862d024a 0x2334342867f12de 0x1bfc37e87010d26 0x1eec54587b1098a) (w 0x1762316c4750f66 0x236613d867f8856 0x15f24b7c2f7139e 0x17742f7827b064a)))) (q (q (q (w 0x10ac3da85110baa 0x11d425e89cf075e 0x19b444086ab03a6 0x12543a6812f0c02) (w 0x286c31b862d091a 0xc963d587b70f5e 0xc4a316ca690e19 0x71231bc4450882)) (q (w 0x112c18941c58092 0xe44437474d889a 0x14444d1486f8816 0x2a7423649f38612) (w 0x29a612e8a4e9423 0xbe2549c2c705ed 0x178404f4a9d858e 0x17860c9831d0736))) (q (q (w 0x840cd8275030d 0xa442eb419b89fa 0x66c2ee42758b6e 0x16dc16e85f88337) (w 0x17ec158853c955f 0xac61b384a10a9a 0xad415c80a90481 0x134626882b0956b)) (q (w 0x2ade37f86d90b09 0x17ea55cc2630b75 0x2af62a78abb85ce 0x143455fc2930bb9) (w 0xec2a086709583 0x14ac29283210632 0x14243d884c509da 0x1ad436089ad0f6a))))) (q (q (q (q (w 0x1bf41e683d70d3a 0x1eb44e988810dfe 0x1edc0e9876b0f4a 0xc9423d87b306b6) (w 0x157c5094ac389fe 0x1ea44d183090f6a 0x1ebc4e983c707a2 0x1ecc3db81d30732)) (q (w 0x1eec561832508f6 0x14243da49a39436 0x182a562c1d31587 0x1e8c23281b707ae) (w 0x11e423b8a010cf6 0x14ac3b587a50f5a 0x274a232c5250a7e 0xc643d4846514e2))) (q (q (w 0x13b418a831d0642 0x1b0456287b1098a 0x1bf434e86b50db2 0xd6c3db88810dfe) (w 0x268c1928a1b0f66 0x19f4395460b89fe 0xa8411487a1052a 0x17742ce827b0b0e)) (q (w 0x14fc50087a30baa 0x1ec426285250a56 0x198c36c86c11516 0x1edc44286ff0dfa) (w 0xc9450d87b306b6 0x268e30581d31346 0x87415182bd0f45 0x6ac2ea859d0b0e)))) (q (q (q (w 0x1b04231852b01c6 0x1bfc37e869d0db2 0x2a2c3d884c51102 0x1edc0e9860b1346) (w 0xc9450d87b306b6 0x1cac09a89d68547 0x29e43d4860b8892 0xa8c21587b703a6)) (q (w 0xd124d1c32508f6 0x4d425f4a01858e 0x2a7e1e88a9e94f3 0x1a5454f8a310f51) (w 0x10ac54587b11102 0x74c15187b7064a 0xc8418c84648547 0x119218cc4c506b6))) (q (q (w 0xe9c27983b3002a 0x1eec15183190742 0x1ecc1ad84c51346 0x1ad436c86c11436) (w 0x1bfc37e86870d3a 0xc9454587b11102 0x1c0c54f42a38f6e 0xc961f4859a8633)) (q (w 0x15f2232c48d1451 0x15562aa89a38426 0x21e2518c1e90bf1 0x1a643d184630472) (w 0x24cc35282bf058e 0x1cac21981350976 0x17742ce827b052a 0x11ec0e982a30baa))))))) (q (q (q (q (q (q (w 0xe4c1c6846c90f3 0x2b262488a28958f 0x2b1e1f18ac70c6d 0xe641a38ac31425) (w 0xe441894ac38852 0x1cac2198a789597 0x8e415b4a79852a 0x10ac30581d2959b)) (q (w 0x10ac2b289268c17 0xd43598a76924f 0xec44f086750076 0x12e452989ad0766) (w 0x1a1c34a869d0d82 0x221444086fd0d4a 0xf2449387b306b6 0x11ec30587a914ea))) (q (q (w 0x15fc3b587a50f5a 0x2832305c42b0546 0x74c224872b09d2 0xa8c30587ab0856) (w 0xc74550859489d3 0x1ea2305c7b1033a 0x8d42cc46b3924e 0x2a5452e49278b5e)) (q (w 0x1eec27485a694bb 0x126443e44e98856 0x15343958a2908ea 0x10ac3d786370892) (w 0x1acc15184e903a6 0x281c2a885708b4f 0x6742ca83c713a6 0xe643d786371516)))) (q (q (q (w 0xa8c27481d30b56 0x182a359c5a70f66 0x1a5435987a91516 0x74c2d5842b1102) (w 0x182e2d382a309d2 0x1ace31b8ac71591 0xc742ca83c71439 0x1ea454587b1033a)) (q (w 0x169c30587ab0d66 0x1ebc21584e90b56 0x274a274c1d30546 0x169e3d9819d0d42) (w 0x87413988a10f41 0x1ed428889928c17 0x11ec27481d30732 0x21f63dd8a8b0f52))) (q (q (w 0xe841fb833707b5 0x67c54243378972 0xebc1da857d0e1a 0x26b404e83371327) (w 0x1ecc1ad89d30a82 0x179c29f87b50aba 0x17542ee859d0b5e 0x1bcc343869d10fa)) (q (w 0x1eb444288810d4a 0x74c151857f0f4a 0xcde3dd847b09d2 0xec401a80150ce1) (w 0xe9c1e483d30766 0xd6c4e986f1135a 0x220434e868708f6 0x286c3d94541863a))))) (q (q (q (q (w 0x1ad418e84f10a82 0x13fc56286ff0f62 0x1bc63b587a50f5a 0x15042cd821d04d1) (w 0x1e842af87b1033a 0x1ed42ee887904f6 0x1ecc1ad89d3078e 0x1eb437f860f1436)) (q (w 0x74c151876b0f4a 0xcdc378847b09d2 0xf8c56143378f76 0x674305859a8a83) (w 0x9ec50d87b50abe 0x74c1f185410bba 0xa8c19b87ab09d2 0xa8c55885948a83))) (q (q (w 0x4fc45c460b863a 0x24c093891d0976 0x194386857900b6 0xe841d383af076a) (w 0x17ac1898a4f0a3e 0x16742d685af0bce 0x67418e84ed0c16 0x142428985110f62)) (q (w 0x13fc50d87b30f6a 0x1eec15181d30f5e 0x1a1c44286f30d4a 0x1bfc35a88810d2a) (w 0x18b202dc5410f52 0x247409b87a301f2 0x12e425e8127058e 0x17ac29f89930f76)))) (q (q (q (w 0x17742ce85af0bce 0x1bcc02d87b50baa 0x74c15188850d4a 0xcdc3d587bb09d2) (w 0x142453287b080b7 0x16c23a83d90f52 0xa8c27483370f56 0x107a1d0c1d30f6a)) (q (w 0x1ec418e83a10962 0x220434a87b50a12 0x16c23a83d90f52 0xa8c19b87ab03a6) (w 0x63c13643a189d2 0xbec17b82d10c1a 0x1cac14c8a4f0396 0x10bc21984b30cf6))) (q (q (w 0x1eb453c87a114ba 0x1a94331876b0f4a 0x16bc37f860f110a 0x1ed42ee827b0baa) (w 0x11d41ec87a90742 0x1a543dd8481090a 0x13a43d5805b1102 0xe86151833703a6)) (q (w 0x1ed41d084b114b9 0x1a5423a83d90f52 0xcdc3d5888100b6 0x127202dc2a309d2) (w 0x16ac51485f705c6 0xe862a985f6866f 0x17543da85090b4d 0x16c15184e90b56)))))) (q (q (q (q (q (w 0x154451443d983a6 0x147e1f0848d0626 0x165428f83d90f55 0x1424288855d033a) (w 0x16ac2ea87af0f6a 0x74c15184e900b6 0x17e40f48a6887b3 0x17641ec84751452)) (q (w 0x13a402d85ab034a 0x165202dc1d30546 0x8e450b41d38eee 0x1e409d81248547) (w 0x13a60d0851687b3 0x1ed22a0c6950839 0x16e02d87a70ac2 0x836106862b0c85))) (q (q (w 0x6222d3c4070625 0x16a2305c5130a12 0x18ae2c2858b0496 0xc4a316c4330839) (w 0x12ea321c48d14c6 0xc2424e46eb8dd6 0x140c0b984ee8de3 0x140e123822e82e7)) (q (w 0x1c3633a86e10b49 0x16923b5c38b1339 0xff438645a5955a 0x179e2f685e704aa) (w 0x113e183830d089d 0x8fa3bbc42b139d 0xb1c2f547a384b2 0x1eb611e82bc8f4f)))) (q (q (q (w 0x17523d7c8870b9d 0x19d437047bb8a16 0x21e621884be8dc3 0xfc20dbc1b70a55) (w 0xafc17c487d8806 0x1b6e34a86da910f 0x29b245cc59d0b11 0x18aa48ec30d0aa2)) (q (w 0xa4c2eb462b8dc2 0xf4420d46e18a1a 0x232e46582a89327 0x9e2193c32710d5) (w 0x192433d499d843a 0x16dc2ec4649845a 0x17d443785d4940f 0x175c20685ba90df))) (q (q (w 0x287607284609437 0x293e01080a70299 0x229c09280ef11c1 0x2c403888e0914f) (w 0x1c3c3a7872d114e 0x49c09b812f026a 0x1f54171874e94bb 0x2802531c47b08fa)) (q (w 0x70415c4a0188f6 0xe141ff863494cb 0x434085819503ae 0x75e05a88a6821b) (w 0x1cb40eb807314b9 0x4bc09a870f0e9e 0x1be20ebc127026e 0x12245054385858a))))) (q (q (q (q (w 0xb5c244834487ff 0x229e14787d28c6b 0x2a72505c0b90e59 0x282a462c47b118a) (w 0x282e3e988e9087e 0x273a52ec1c30579 0x26c1174a69887e 0x10fc1478952845f)) (q (w 0xa2416882f692a7 0xbdc12885ea94eb 0x814303425185a2 0xa1c17b4a778406) (w 0x8140ab4a798582 0x96415e4a858406 0x2c4704a8b8572 0xae254ac7c9001a))) (q (q (w 0x1c54a4aa181f2 0x10342018594952b 0x2ac620183ec955b 0x291a561c2590bf1) (w 0x232422f4a478806 0x3ec47048c98976 0x1f2454a4ac581fe 0x2b1e11e82b6952b)) (q (w 0x25c0d383530031 0x8d42d785968033 0x45c0f3805e9593 0x394495405f822a) (w 0x45e246846e822b 0x9ec2c2893704d9 0x24ae2ea85dd0b3a 0x54249bca4f0851)))) (q (q (q (w 0x13ca527c0a5003a 0x19040fb46118c22 0x19a61408668959f 0xbaa4bbc28112ed) (w 0x2b4e0f18ad184b2 0x25da56ac2c512ed 0xae415e82bf043a 0x2b6613b82bc95af)) (q (w 0xbea46ec28111b9 0x2940a84adb91be 0x11c42028aca95bb 0x96c11f4acb88e6) (w 0x17a256fc59b0b2a 0x237c17b4ae18a86 0x25fa46fc2c50502 0x30c09280c90202))) (q (q (w 0x7fa571c96912be 0xf8c2cd4ae58402 0x165412d859a95cf 0x8fc2cd4ae987c6) (w 0x202a575c3e315d2 0x2a5a576c4a90ac6 0x26444944aef8382 0x256421f892992b2)) (q (w 0x4ec46f875495e3 0xafc4bb4af3824e 0x2bde1408ada95eb 0x1846262861104dd) (w 0x1e0a576c56f15d9 0x257a57cc0c90186 0x2e439b4afb8ad6 0x2bf257fc13515fb))))))))) (q (q (q (q (q (q (q (q (w 0x1d6257ec8a50502 0x1cdc07787dd11be 0x49405c8af9120a 0x1cda223caff088e) (w 0x32422348df826a 0x1eac452817715fa 0x111e57d898b15da 0x7d2452c0cb1149)) (q (w 0x111c3e2498b836a 0x258a223c4a5114a 0x1dc2452c229120e 0x2e406587290cd2) (w 0x3c46b8679026e 0x1e403e80650106 0x15ac1d589710102 0xaf43ec4669888e))) (q (q (w 0x23744aa821d0452 0x11409a89bd1336 0x1dc43998071008e 0x7406580b90ef6) (w 0x19a43ff80c315da 0x48c22384a70952 0x1dc606187288cd3 0xb1445948d78e6a)) (q (w 0x38c0818903036a 0x111c2b381251036 0x2bb43d489690cd2 0x2592459c12b094e) (w 0x27b43ab48dd894e 0x2d439a88dd1166 0x22ce2538669088e 0x1f0a46ec1010249)))) (q (q (q (w 0x237445f80c71166 0x22ce33484a7088e 0x2bac0da88a50d45 0x38c08181770eea) (w 0x15ac09286e50cf2 0x248447081530ace 0x229606480cb11ba 0x2b8a481c3290625)) (q (w 0x111c57688b3114a 0x3f409248a58cd2 0x111e2238669114a 0x19a60bc8171127d) (w 0x17e42fb83930939 0x22ce2628584914b 0x211a483c11d088d 0x5dc57b4921924a))) (q (q (w 0x24ae262892a927f 0x7d24b1c6d70b11 0x8a413449658c82 0x2b5e0938ad692e3) (w 0x7d2571c4a51059 0x158457146398c72 0x1304325826c95c7 0x24ac4308875050a)) (q (w 0xeb41d78acb069a 0x11d41e38423084e 0x266c238847310be 0x1d0442b817706da) (w 0x20fc42787b50d5a 0x15ac05c85610f9e 0x159c06580c30192 0x2bb42238127120e))))) (q (q (q (q (w 0x12a4402434d95c6 0x192e2af898e8983 0xc4c215832910d5 0x16642ce84110b9a) (w 0x25644c8826b043a 0x11bc06589570982 0x4741a6895f133e 0x22bc2ed47b5888e)) (q (w 0xca418984110b32 0x1ed431b886b09ee 0x1b24361865510f6 0x2bac261819d0a56) (w 0x267c23780cb0982 0x270c0da829f06aa 0x11cc1b889c115da 0x3244bf8447023a))) (q (q (w 0x1b0e1a6895f0186 0x1d8a364c4a90e65 0x193446682a5059a 0x256c2af828104d6) (w 0x257c1948117091e 0x2e43648447023a 0x8a457689c3036a 0x10a4065895712aa)) (q (w 0x1ed61a684c10c6e 0x1ed44c781770c21 0x270c31b8429062a 0x255411484c115da) (w 0x18461a680cb12ae 0x257c08b8af112b5 0x17dc4ad47b58982 0x10ac2e689290b3a)))) (q (q (q (w 0x263c3da83290852 0xa9429f84c5057e 0x233437385290a56 0x194432688db0d8a) (w 0x18444ac899104d6 0x6d436189550452 0x32c4ab8aed1386 0x267c23780b90d92)) (q (w 0x11cc1b889c106aa 0x3244bf8447023a 0x18461a6895f0186 0x1343088ad71261) (w 0x111c08e895f08e6 0x3244bf80cb12ae 0xd3405c86c90186 0x19342cf89628c23))) (q (q (w 0x26442fb826b12b6 0x157c285855912b2 0xf1c065895709fa 0xf8c2658955084e) (w 0x18441ee84c10626 0x1b72361c34d12be 0x176428d46dd82ee 0x13f4361855f060e)) (q (w 0x270426586dd131e 0x96c0c382b90386 0x5840b2825904ae 0x2bb44e1821d0482) (w 0x32c4ab8447023a 0xf1c06180c912fe 0xf8c4aa84270846 0x61e1a6895f0c22)))))) (q (q (q (q (q (w 0x111c09388db1275 0x143c005451b857e 0x172a287c48d05ba 0x256c2cf865d0dd2) (w 0x5b427e84ff0a1e 0x25644c8851b04da 0x11d415f84c112be 0x69412e829a8a1f)) (q (w 0x17c455c46c38bb2 0x146c4b0898e8dd3 0x2bb44e189910a1e 0x132c23886e90d86) (w 0xadc0e1804d037a 0x47405c8187057a 0x25fc0658957088e 0x109c21180c30192))) (q (q (w 0x18441f1895507ba 0x2bd20c3c34d12be 0x8a43648447024e 0x66a287c95712aa) (w 0x29b44ad419b8a16 0xa942c4853f0bc6 0x1b1446686d70a52 0x264413586510c9a)) (q (w 0x6d436e898f0336 0xdc418989c10996 0x270c238835506d2 0x111c08e84c115da) (w 0xf1c06180c912fe 0x8a41ee84270846 0xf8c4aa81871262 0x32c4ab895f0c22)))) (q (q (q (w 0x7ac027419b869a 0x1b74325451b83c2 0x2bb44e189c10ab2 0x16242cf895b0922) (w 0x2644135864d0dae 0x61c4988229078e 0x25544ac80cb12ae 0x66c233851b07c6)) (q (w 0x3244bf895f0c22 0x111c08e80c3069a 0x18c2548af28bc7 0x14c44c7804f02ee) (w 0x17dc28d85e30aca 0x143c3648aed1386 0x47406180c912fe 0x12442ce84670172))) (q (q (w 0x16242cf895b092a 0x2644135864d0dae 0x24c411483c7088e 0x25640658957030e) (w 0x257c30883e312aa 0x25da031c19b069a 0x111c093895b058e 0x1774285898e8a1f)) (q (w 0x9ac137827b02ee 0x1d8a28dcaed1386 0x16742ea851115aa 0x146c32686d70b12) (w 0x18c2878495091a 0x61c49882290336 0xf1c21183e312aa 0x13044af81270c22))))) (q (q (q (q (w 0x1b240658957088e 0x14f2031c34d0172 0x61e1b384710726 0x18a0cdc8870571) (w 0x2a72031c4470242 0x1254238434d840e 0x30445f444781e6 0x298415b44c1818e)) (q (w 0x146e2b5819c8a1f 0x28d41f7840508e1 0xc00480ce8bc7 0xa940b6899c8c23) (w 0x192e320861503ea 0x193613c80c715b9 0x2072328c40507dd 0x25a42b08063094e))) (q (q (w 0xf8408b406380c6 0xb2415246c38626 0x131441542c9843e 0x1b7607781248d93) (w 0x27a2374c4c50b0d 0xab411f47b58b56 0x17dc1c582590a7a 0x14f2443c54d0bea)) (q (w 0x17d42fb8467055a 0x17ce2f98978920f 0x17cc2fc82af08e1 0x22bc483852f0a62) (w 0x18dc1a781d30bae 0x165405688870626 0xabe55685ab0b2e 0x138c11f8907066d)))) (q (q (q (w 0x221c55682af02d2 0x16ac2cb8595015a 0x153c17085f6855f 0x22bc12b84e10e16) (w 0xabc2ec81a50baa 0x16ac2cb8595015a 0x14be18e83a4855f 0x1142298c63d03f5)) (q (w 0x2ab41a780c9016a 0x18f6031805a8be7 0x58411f85f31111 0x1654056834f0a2e) (w 0x108c0e945f38b2e 0xd3c1898187110f 0x61e2708595155a 0x241e2ca8aad110d))) (q (q (w 0x58411f810303a5 0x17cc0c38597015a 0xd3c2ca8aad0a2e 0x1c720c3c5950846) (w 0x37c22845f3826e 0x184e309862c81bf 0x24a640c87cb0e7a 0x1ffc2b386130e65)) (q (w 0x262402d46138f82 0x1a5c32a87cf1257 0x2074215831d0836 0x15a42b389290c26) (w 0x8741f180df089a 0x18c13d8aad078e 0x165c2ca81870bae 0x37e5568595110e))))))) (q (q (q (q (q (q (w 0x37a0c3c4890975 0xa6a06fc55d0aca 0x176412b86138172 0x221e06f8597034a) (w 0x202c427831d074d 0x54405a829a9253 0x24c6056825706e2 0x7a449dc1030571)) (q (w 0x221c0e989310a7a 0x15742b289a70612 0x95c270870b037e 0x17640d285d5115e) (w 0x165c2ca80ad01be 0x6fe4c3860081bf 0x1c3514887858e 0x1dd2498c8430016))) (q (q (w 0x25563f0800b000e 0x62a4abc1030579 0x27920c5c1ff0ada 0x344aa495987a2) (w 0x256e07f82b892ab 0x17ec2fb8411099d 0x25a631984c892bf 0x16f62cb8a370b79)) (q (w 0xad2375c6eb0b99 0xb8455a497784ba 0x25fe20283ec92f3 0x17d24c3c98d099d) (w 0x159426549899462 0x95c4bb498d89fa 0x263e2b787c092ef 0x202a2dcc9870b71)))) (q (q (q (w 0x11f43b44987876a 0x134c2cb499188f6 0x20c421f8736933b 0x270e23e87509383) (w 0xe8a4f2c6830745 0x1ec0074a3186b6 0x20ca530c07f00ee 0x2ae64c887590912)) (q (w 0xae24cac9951019 0x2b2e07f8125008a 0xada539c55d14e5 0x17da527c125149e) (w 0x13143e54ad58b56 0x293e5658a4e95af 0x2b2e1ae835713c1 0xad22acc3930ab1))) (q (q (w 0x29c4974ae385ba 0x17e2578c00915db 0x7fa2acc5f70ab2 0x8440bd807580ea) (w 0xd04009802482f7 0x4c30c81568027 0x4e043808903a2 0x2a82012c31d0325)) (q (w 0x157c28c408785c6 0xb742fb40898afa 0x1b642c541938b6e 0xd060318a0c83a3) (w 0x118a30cc5490bed 0xf141894aa186b6 0x2a1c002832e95e7 0x18c500432f87e2))))) (q (q (q (q (w 0x2a1e0da85269403 0x17fa57ac8c703f1 0x291257dca7b05ce 0x1c0257ec1350502) (w 0x248244bc4c5112e 0x10cc3a249218862 0x10fc39a4b018862 0x164405682429607)) (q (w 0x2c0c4104b0584b6 0xd6c42e4b039602 0x1ccc21987fe960f 0x2c2e12d82789613) (w 0x2c3621483471425 0x90a587c4330e85 0x162a588c279014a 0x1b6e1e889df0db6))) (q (q (w 0x2c0a589c31d11d5 0x2ae258ac42b0bba 0x238258bc47508de 0x114258cc0b1016a) (w 0x291a58dc307061a 0x138c2ad4a478846 0x130606584c08ab7 0x155258ec0b71631)) (q (w 0x3438545558786 0x277e25589de8e17 0x27ca54fc4ad153d 0x248c516430b8616) (w 0xf6e18083da93e7 0xc62386c4dd0e19 0x4bc31a4319895a 0x28b60b38afa8c6b)))) (q (q (q (w 0x294a578c0fd15e1 0x12944624a53895e 0x19a60a28668918b 0x18b23c3c4d90f0d) (w 0x12ac4c9462d894e 0xac624882b09327 0x274a577c00915dd 0x4d44a949d3895a)) (q (w 0x134624884d092a7 0xc741da80690749 0x1f844aa4afb894e 0x28dc2df859692ab) (w 0x2c7e23a846e8b7f 0x12ea590c4c509dd 0xed43914b238d56 0xed43aa4b259022))) (q (q (w 0xc742784b278e12 0x90c00281889653 0x204418e88548487 0x2cb6055859a9657) (w 0x1b0e361848d1409 0x1932502c4fb0b2d 0x60c0a64b2f829a 0x34369414d8c9a)) (q (w 0x60e42380070016 0x2cc640f859f1045 0x2c4a599c35b0a55 0xd4c0184b13876a) (w 0x16f611c85bc966b 0xe8259bc3d10b09 0x212a2dcc5530b72 0x212e42388430b3e)))))) (q (q (q (q (q (w 0x9c60ff82710569 0x1c005800d02a5 0x8c43854b3989be 0x2cf620385ba9677) (w 0x1f4a32fc62f0cbd 0xf8c2ca4b3f8b3e 0x2d0e1f1866e9683 0x28d25a2c0f908e1)) (q (w 0x845544a3586e2 0xa76068829c968f 0xfb25a4c43513bd 0x8c42dd4b4b88d2) (w 0x28c15e45bb8472 0x2c7e1e38b1e969b 0x9aa37ac6f50cb9 0xb7415b4b4f8452))) (q (q (w 0x288e51189e896a3 0x2d4e024804d1335 0x235a5aac29b0bb1 0x1ca246bc4170192) (w 0x1ca25abc0c1018e 0x1c39d800b001a 0x24f42cc4b598e76 0x34003814e96b7)) (q (w 0x2c003877a96bb 0x1f025afc805001a 0x175a5b0c80702ee 0x29642834b638b56) (w 0x2d96034880c94b3 0x2d9e3de81b50f99 0x2da60318a690e5d 0x29a60318a690e85)))) (q (q (q (w 0x2dae358847d0f05 0x2db6358812d001d 0x2dbe005800d000e 0x4b6096812b0e0d) (w 0x28c63e68a310f81 0x2c00680070cf1 0x344984b71906e 0x7dc46383a29263)) (q (w 0x25964b28600918f 0x2dce3e9817710a5 0xd1e1a3834f10d5 0xd0e1a1834b10d5) (w 0x2940a8836d1619 0x2d0c435859909ee 0xc4c3b584111202 0x11bc4cf899b068e))) (q (q (w 0x16744d9476b87c6 0x1ad42e5864509de 0x16024d9c87b0c1e 0x740924b75846a) (w 0x2de6113826e96ef 0x204c3ab84950bf1 0x167433f4b7b9046 0x139427085d48cff)) (q (w 0xc741ad884c96fb 0x21325bfc3a50746 0x7e445487cd02ee 0x2e0e0cf82169703) (w 0x712522c2831489 0x71629e82b10ad2 0x71a158c2390b31 0x118a5c2c4d30a72))))) (q (q (q (q (w 0x18c44248cb9196 0x2e26336867c970f 0x19f25c5c4810ce9 0xb4451f4b8d851e) (w 0x49407788be947f 0x2e465c38662971f 0x49c5c9c0f1149d 0x1214240867a972b)) (q (w 0x2e661fe870c972f 0x2e2a4fbc43b13ed 0x15fc5884b8b890a 0x2e765c882fa9737) (w 0xf6a5cfc0f10571 0x3d415b4ba1813a 0x2e961f4897a9747 0x222a5d3c0770249))) (q (q (w 0x1b142934ba988fa 0x1bcc55189ce9757 0x27dc3068b97110a 0x22143528a7505ee) (w 0x2eb607789b09547 0x2a8e44286631545 0x175a04ac13f0129 0x158c40e413f8a12)) (q (w 0x166c51b83ec975f 0xb9417388f49763 0x2ed658188929767 0x16a25dbc47d1439) (w 0x18c30045a987f6 0x2eee5c882f69773 0x2c44604bbd8502 0x2d45c748c1824a)))) (q (q (q (w 0x3b445f4b8f8162 0x2d45c788c100f6 0x8045ce48c18272 0x2ed60318bb4971f) (w 0x17e25dfc8e51775 0x8a432c4bc18b56 0x2f0e2af881c8cb3 0x14fc3024bc59032)) (q (w 0x2f1e2af88188c0b 0x2074300865512c2 0x2ebc3d488e500c6 0x157440e4bc98f86) (w 0x1b42b087fe9797 0x29dc01a881d0c06 0xb2415481fb044e 0x206c0da81f5110e))) (q (q (w 0x1df440a87f11796 0x18543208177058e 0x25ba5e6c8190c02 0x141a4b7c6010cda) (w 0x2f3e27784f30672 0x18c4118bc31799 0x2ebc3d487c30fb6 0x2a1c50c85e8979b)) (q (w 0x2f4646a81fa9433 0x6fa5e9c43b0971 0x19544b041bf836a 0x1f0c03188e50c02) (w 0x206c10e81be97ab 0x13bc26182af1212 0x5dc2d585d709fe 0x2f5e3e186ff0d6a)))))))) (q (q (q (q (q (q (q (w 0x2f6640f822904dd 0x19544b0827b17ae 0x1f0c0bb80630c02 0x2ebc3d487db17aa) (w 0x19541364bd5979a 0x161c2d4858a97af 0x18cc37184c70b53 0x9fc13e86070c1a)) (q (w 0x2f7626682ae97b7 0x151a5e2cbd51789 0x2f56295852706fe 0x74c0ce85491039) (w 0x2b545e08497092a 0x19545ec84e70b56 0xafc03181770c02 0x1b1a5ecc2c50eae))) (q (q (w 0x1cd454381351646 0x1334215874d1036 0x142c0e985d50986 0x125c53d8499092a) (w 0x2b545e0853f08ea 0x206403188170b56 0xbb44c58bda899b 0x1b1e11482c304d2)) (q (w 0x14a44c2c4951309 0x262e074803d1026 0x39c04e88b916f5 0x6d4504898b0c12) (w 0x18cc37185a9098e 0x5bc0ab86070c1a 0x190432a86c702ea 0x1bf430086c10dae)))) (q (q (q (w 0x2f64266881f0452 0x177c3be88150fe2 0xb0416182bf00c6 0x2f242e082c50eae) (w 0x1ea43e187db178a 0x7d2263cbcd175e 0x2b411f44cd835a 0x22e62d885f88d8f)) (q (w 0x2e344c5c0b70e69 0xb1c03188850cc6 0x208c41084c70fb6 0x2dee5c58a849647) (w 0x2f16148829311e9 0x15f25e4c3c315e5 0x252302c5d70c0a 0x22fc228801d004e))) (q (q (w 0x11c458283690bb2 0xc4c247823b133e 0x18142898511142e 0xa92013c4c7102e) (w 0x92c2a28095836a 0xe0c1fe870d02aa 0x195c47685ed0bd6 0x280433186650676)) (q (w 0x11ec16382f9118a 0x85410988f482ab 0x252403487150497 0x18c53543698402) (w 0x1554579857c960b 0x165c50c85d30a7e 0x23b4152821d146e 0x198c33286570d7e))))) (q (q (q (q (w 0x205c13d8bc505ee 0x1f6c0da84c7058e 0x18141a584508aab 0x28dc05b8513157e) (w 0x23b4152821d142e 0xd2e33186650cae 0x4ec09280710981 0xd6c46580e31376)) (q (w 0x18c3ed881308f6 0x26c2814605898e 0x2e62281c2a9054a 0x9442f583b30762) (w 0xdd2332c4bd0976 0x11c405083c30086 0x3cc09d89c5004e 0x11d424488bb0eae))) (q (q (w 0x195c35586f30cca 0xbdc30285030cb6 0x80c38a85550696 0xda45828207040a) (w 0x1ea43ff881b036a 0x157c539855d1442 0x20543f885630ac2 0x208c163806304ca)) (q (w 0x15fc59185c10fb6 0x4d44c54027898e 0x207426380270143 0xd2e515896e804f) (w 0x2f3c19c8b8b0d75 0xda6262889709de 0xb1c44286f30695 0xda401e86688697)))) (q (q (q (w 0x1b0435a82a90a56 0x88c30a82050406 0x29ac37e86ff0456 0xd2c0da81bf0c02) (w 0x157440c881b098a 0x20543f8881d0abe 0x207c2e082c700c6 0x208c3ed8baf0f52)) (q (w 0x131c05080271646 0x97c12e85f6804f 0xda6262858a8697 0x23ec5b1834f09d1) (w 0x2f041a78a7a89d3 0x16022aac8fb16c6 0x140c17b42338466 0x181654185468b03))) (q (q (w 0x16ac2aa83a11789 0x5c43024665902e 0x2a1c29581f506fe 0x1bf438086c111aa) (w 0x1d5c332881f098a 0xafc16182c50582 0x131c3be88150df2 0x5c63ed81b50bbe)) (q (w 0x25be1bf86d10a8d 0x14aa4ddc5b70ab1 0x286626286fd0d82 0x2a1a515cbaf0f51) (w 0x131450c860d12de 0x233436085810446 0x1bf410282030cc6 0x20640df86f9110a)))))) (q (q (q (q (q (w 0x131c132877d102a 0x28ac5e187db036a 0xbec147898a8b03 0xe043c3496f898e) (w 0x273c44685cf0802 0xbb405b8b03176a 0x221433186e712de 0x131c3be87f11032)) (q (w 0xb04161882100c6 0x177c2c08bc30fb6 0x16060318bcb1036 0x5b4446839d17a1) (w 0x2c442158a190e02 0x144c5b18abf103e 0x131c5d982e50526 0x23ea4b7c7db036a))) (q (q (w 0xbdc25d827b0856 0x28a4355866308ea 0xa942a9865b0cae 0x2424119821d05d2) (w 0x1af45e7465b857e 0x1ad4334898b8c1a 0x1bfc1af822b0446 0x207c2628a19037e)) (q (w 0x15843ff896f0cb6 0x1be41028203103a 0x20543f88819033a 0x16042e084c70efa) (w 0x1f6c5d787a9036a 0x18c0138bcb1036 0x2a1a115cbc3057e 0xd6c3608813130a)))) (q (q (q (w 0x207c2628a190dfa 0x1f6c0da84c70cca 0x15cc5e28b628cb7 0x19962d58ad50742) (w 0x1b041118605150d 0x286437e81bf06b2 0xb14332881f098a 0x814101865b0eae)) (q (w 0x20742b081710ffe 0x131c3be88151032 0x206c3ed81b50bbe 0x2ebc3d4822b1786) (w 0x9c0318bcb0b02 0x9e2013c4c70142 0x25f2050c25904ba 0x16dc588417186b6))) (q (q (w 0x160656982b88457 0x196e434847b1061 0x203a332c20712d5 0x12ec25e8431076a) (w 0xadc3c982bc8cd3 0x19d41c185ec8f27 0x10824b5c27d150a 0xbea4b7c2fd0602)) (q (w 0x261613f897d8416 0x17aa16cc65f05b1 0xb5c3aa465f88f6 0x2bce18e89669507) (w 0x37e2c8859301bd 0xc5c21783b311d5 0x2c8e218872091d7 0x21e2334c6690976))))) (q (q (q (q (w 0x21e25ccc767164e 0x2e642448869164a 0x261c38e46698cd2 0x261e50d85dc90f3) (w 0x273a50dc4110b75 0x198c4964b998862 0xed44004bb3910a 0x102c1a78450976b)) (q (w 0x29521a7c5d90bae 0x229c3964a5588f6 0x2c5ae48a7929e 0x2f0e2d581d296bb) (w 0x238a5e2c5510bf5 0x85438548e382ee 0x248c4214bcd8426 0x5dc18e889697a3))) (q (q (w 0x98613082b497b3 0x2522498c8431261 0x1c3a4a4c20700d2 0x81c5edc7210506) (w 0x28e25efc2f905ee 0x218a29ac04d0a6a 0x2a1251cc76305ae 0x120c33d4be18cea)) (q (w 0x274c3fb4be3890e 0x18323fbc3010fe6 0x2743014be5859e 0x1ac1ce846308be) (w 0x9ec2ee439d80da 0x5dc57a852e97cf 0x2004072875495eb 0x2fae19a841e97d3)))) (q (q (q (w 0x2fb626e84d90b91 0xa2414682c302ad 0xee449686f90cea 0x1a6c1bd846297df) (w 0x2fc623c86fd1116 0xbda5f9c1531761 0x2cec5a84bf59472 0x4143bd4b518016)) (q (w 0xafc0f64bf7820e 0x25464a8885a97f3 0x2fee16c82490c89 0x2ff62a782e715a9) (w 0x1c225ffc35b0ec1 0x214a600c12f026e 0x130c2794c0395f6 0x2f4e1d98bd2980b))) (q (q (w 0x301e14b85af0bb1 0x173a604c1771651 0x13ca605c2830862 0xb6c47a4c0d863a) (w 0x1f04141880e981f 0x2a5414181829823 0x305613e860c9827 0x2c003800d0d61)) (q (w 0xa6428685d6982f 0x306e09783849833 0x307621783b31119 0x2c003800d0d59) (w 0x30860978754983f 0x1e4441e87f91121 0x217423d882a9847 0x165c05688ae984b))))))) (q (q (q (q (q (q (w 0x3a43044c278b2a 0xb843854c2981ce 0x30b60ee8b5c9857 0x224a617c1771641) (w 0x6d442d4c318862 0x6d438d4c338fd6 0x30de3858bb0986b 0x20c261cc2630b2d)) (q (w 0x216c4348767022a 0x6d442b41158fd6 0x5b40d44c3b8fce 0x30fe1a785f8987b) (w 0x30da620c1350e81 0x1e0a61bc00d1672 0x36006800b000e 0x213a60fc83f183d))) (q (q (w 0x10fc4074c43863a 0x209c0064c458e66 0x311e21f87ea801b 0xed4390843f0e0d) (w 0x312625d84bd188a 0x1c22625c291140d 0x4b609687250266 0x305e5ac812b182d)) (q (w 0x1d9a623cc470e5d 0x12244084c4d8912 0x11ec5924c4f8eaa 0x1d8a628c4bf0976) (w 0x208a629c8630912 0x21a262ac7470866 0x21d425d4c4d989a 0x3166219873c98af)))) (q (q (q (w 0x316e3a0812b0ec5 0x305c5ac812b0eb9 0x305e0508b1096b3 0x300e3908c031041) (w 0x208c4108b310bd5 0x46420980ae98bb 0x1c2c48444138226 0x2ab428a845098bf)) (q (w 0x1e5a28acb6311f6 0xed438f47978a72 0x273442f4aad901a 0x6d442e4c6190c6) (w 0x31844304c638fda 0x1a941da89e498c3 0x16ac48388fa93cb 0x270e4e187dc920f))) (q (q (w 0x319601184250659 0x90e50b82431621 0x2c9a10dc4c50435 0x2072633cb250912) (w 0x23ba634c7410866 0x10cc3ed48ef81de 0x10cc3ab4c6b8e5e 0x1c446e4c6d8e4a)) (q (w 0x2cbc0c2864c98df 0x193662d89ce830b 0x31c63908069101d 0x2cd25b2cb650e3d) (w 0x2e446b4b35834e 0x2d5e05b8b5691af 0x14ba3b5c4e10ed5 0x12945db452f895e))))) (q (q (q (q (w 0x2eb609d8bac976f 0x288a43bc0a510ed 0x12a44fb4a238462 0x16e60b285b893ef) (w 0x2d6a2a2c4db0a89 0x136c3024b5b847a 0x2dfe2558b7e8c0b 0x2f624d5c1491355)) (q (w 0x129c33444af895e 0xe76256839c894f 0x2f4a009c1470025 0x12b455044a98952) (w 0x12ae25586da895b 0xffa252c4a514a9 0x15340e243ff825e 0x19a6601880e838b))) (q (q (w 0x178a36dc3b50a5d 0x3040a74a55808e 0xc345524aa1818e 0x2a9649783ef080a) (w 0xbf43fd89930fe1 0x22fc4ac86a29327 0x3fc071890516d6 0x22462d0889092b3)) (q (w 0x1d825e9c52d0339 0x2452a4bd981ca 0x1a6c36b8a569807 0x31ce27f857c94af) (w 0x203a63ac5830a55 0x1a142974c77863a 0x12ae26284aa98f3 0x20a263dc0e50ed1)))) (q (q (q (w 0x107c4ef8c7d863a 0x25be4b787f098ff 0x32063af80e51051 0x1f6a641c23702a1) (w 0x10c441147db8862 0x13ae2758964990b 0x1a641538a511439 0x1a041894a518cae)) (q (w 0x321e48089f28d03 0x60a644c1b51411 0x20720c1c8f50862 0x1faa645c8610862) (w 0x11f44184c8d8fb6 0x32461ad88c6991f 0x2c0c630828f0e81 0x2566078895898c3))) (q (q (w 0x1cba530c13714c1 0x7f44f14c93826a 0x26742de85bf1552 0x16fa0fec23909a6) (w 0x8e44fa819d1446 0x325635680ff1447 0x28c4e587971369 0x7f464a8009014e)) (q (w 0xdb42b841fd98c2 0xb1c5c6479786e2 0x318643187e70e82 0x7f60fe88850cc6) (w 0x1ab24f3c3af13cd 0x32c0fe4c958182 0x2a1437c41fd816e 0x273c5cb8b8b147e)))))) (q (q (q (q (q (w 0x54c2de8b2e992f 0x11ec126865e8b7b 0xbdc16387e8849b 0x1ab264cc5c50b3e) (w 0x1d8c38e80c1175a 0x11c264dc12f026e 0x1344f48bb10be2 0x27d415b82bd033a)) (q (w 0xae41708b508be3 0x17c611c85f0993b 0x2d4664e81bd16a1 0x17f22f8c0090be1) (w 0xb8c5c945fd8a7e 0xadc11b814e993b 0x3c43584c9f8572 0x328e07f8ca181f6))) (q (q (w 0x19f2381c7031691 0xae444282bf0cc6 0x1c0c41685e3009a 0x2440e85f110be) (w 0x7f43a080cb051e 0x29c2374703816e 0x2d264a98475113e 0x1d0231cc63905f1)) (q (w 0xafc1718b490166 0x7f438186ad193e 0x3fc07d86ac8167 0x287a059c0b303fb) (w 0x11cc23883c708ea 0x2dc4d887068e07 0x287e0938137026a 0x1c925a4c0b70e51)))) (q (q (q (w 0x4bc652c0ef016e 0x28c5a44ca7826a 0x265c5f74ca9826a 0x227c23b8bad0e3a) (w 0x1e4444689cf0702 0x2214331883d0ff2 0x22ec43a4bef905a 0x9a45dc2650862)) (q (w 0xf1c0658cab883a 0x273c5f7847508de 0x1a543f3805b1176 0x2a1245dc0b31102) (w 0x42c33a82f7049e 0x10dc21d82c51836 0x3bc5f78763113e 0x198c41e87f90f22))) (q (q (w 0x20b45f888850c4e 0x4043f3805b01c6 0x326c64a80b31176 0x10c406580268167) (w 0x93e1ef85988217 0xaf2313c0bf0e51 0x2fbe0a888bb829e 0x2cbc0ac815d0539)) (q (w 0x1254237429d8c4e 0x2cbe09a8b488c4f 0x1c925a4c2e3193d 0x202a5f8c12f026a) (w 0x322c20f831d0ade 0x22040658695103a 0x1d02059c0b3109e 0xb0c3c34c95816e))))) (q (q (q (q (w 0xa3c5c68a790f5e 0x2aca64dc8850cc6 0x2cc4304ab3857e 0xc9611d83248167) (w 0x1b4a656c5f11445 0x2c0a657c0fb01fe 0x32ce4e78cb1816e 0x10c418c85610ea9)) (q (w 0x11f43af87570eca 0x158463f8800996b 0x20bc21888810d2a 0x32b46598cb51026) (w 0x105620a811a9967 0xadc12d84cf0082 0x11d417185f90572 0x221435289cf18a2))) (q (q (w 0x133c2b080b2899f 0x32cc05b8b03175a 0x2032267c0b3195a 0x2ecc3d54c51863a) (w 0x1cdc38b828f0ac6 0x32cc5d680b7099e 0x1922267c0cb0166 0x280c2c383d70706)) (q (w 0x321459882d114ae 0x1bfc36c86fd18ba 0x20543f888850de6 0xac0484a03903e) (w 0x206c2628a028057 0x10c421b843b1032 0x295e55c89cf1116 0x2e665b58b99117d)))) (q (q (q (w 0x295c4e78431103d 0x2e6411b850f1572 0xa7252bc29f04ca 0x168c3244b99818a) (w 0x26455b858b066a 0x234426283d10836 0x3094411886710aa 0x264c5f6847708f2)) (q (w 0x1a544e7888d13ae 0x1bfc36c887b1102 0x1314501888a8c93 0x206440f881b08f6) (w 0x10c421b843b190a 0xda2324c2650c92 0x2d24324499387a2 0x133c5cc829f14ae))) (q (q (w 0x2ca324c0b30aba 0x19263248a038ac6 0x77c2b1855d038d 0x192411c82b7057a) (w 0x325a324c4cf0166 0x29d42e4828d0a02 0x1bfc43d859f139a 0x1e0a280c8850cc6)) (q (w 0x133e26786490182 0x277c20f8c5110a1 0x25f252bc5610c93 0x28243b9497d851a) (w 0x22a25a4c1470292 0xeec3f1884d040e 0x27845298323002e 0x1164318868b1692)))))))))) (q (q (q (w 0x25bc20f841d066a 0x2fb423b8479004e 0x273c44686ff10f6 0x220434a86010c82) (w 0xcc02d80270862 0x1be41448a848777 0x32c1dd468b9342 0xeee0598563099e)) (q (w 0xeee1dd855d0165 0x220434a8a57004d 0xeec5cc84cf0166 0x166a52bc4cf0216) (w 0x1dd4612c23b014e 0x50c64d4c51833a 0x1a540608b5712de 0x11e423b8c5d9102))) (q (w 0x19e444286a50976 0x295c628819d184a 0xa72628c4cf0776 0xeec6288c25984a) (w 0x9a628ca57033a 0xeec6288431184a 0x157452b84cf033a 0x3bb8166))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,981883686357368922),(7,657604719695413264),(9,24846642993039092099235815724867576661325478240270),(12,70427603630808318149271692),(13,109962371203209),(18,7302553858654304753029742290657352),(19,14362820694),(21,62870636635067122243977356),(45,11677712430),(47,544755278406032920444406988938),(49,95),(51,100949106390483070995275783),(58,6494042137350181625991),(65,113809252540462),(67,1139531114798727325),(68,74962293209714411527602344),(71,4219236424356049666835867795292294),(74,11585037196439035723823),(79,916177787583101432530488442964),(80,103916131229862),(89,9150666050926625734750),(111,9187573052623585460403),(133,102266863296601),(134,212523165492200682788326650029407069528578917757329434),(138,6369300612288459218998474782474287),(139,9335079442422691332250),(150,85772108693537),(159,1121530463808970936),(161,80273610948643),(166,828762948495360138),(167,94018043199622),(168,98416089710726),(169,124804368777350),(170,20771621605572304174734618822762160160),(171,14905419600110310195234),(172,92918531571846),(173,95117554827398),(174,99515601338502),(181,194621209362531),(184,109411771653779054783848495),(185,13208413748962376736809),(189,788223404620783751),(193,9150548929847785488473),(194,1040432681274458250),(195,12987070829527897997341),(196,1035923583082487942),(197,55012618834602977764950150),(198,1035927981531652230),(201,1139547610761617589),(205,11806758473773254836256),(206,15705358563),(210,136905573990569),(219,13355924648406880313355),(220,2150183021712667094620374800023562),(223,3948026603128125538351),(226,626468692609219500911581560987),(227,1053937981860438154),(228,1053944579064422538),(232,1896078671618916402),(233,9003105606939157643476),(235,12214255649),(254,131953945960582),(262,247603725700719154157431570448),(268,131953275027600),(269,7505387898412236316570225952514151),(277,626472924550667999259517182118),(278,11289668611578937106450),(279,282280554095039643588122443803),(281,1139544311555612853),(287,837769598330101906),(288,1089971177462849682),(289,599232499111769452597506064552),(293,8892294512816187121750),(294,37783211930970660983504928),(295,1099011914171326642),(296,14020966716625668972576),(304,8633923006042299809964),(312,465521978879489530049099808910),(314,1139547610493149365),(334,9150553435094935224454),(337,73450729886136926427529384),(343,9335174031210683580598),(344,1099011913835569335),(356,11585118260682304167978),(364,2515266397298923014271456770277404),(383,2028466290842674116885172300431366),(386,14794739153262386675778),(389,9298280542513911234761),(396,4243215057748501389391),(402,1094498968963309715),(403,8966104026902922125513),(406,977398780709625990),(407,4908912642396202648349303235002568),(411,626472924476854018960980017339),(416,6174736409),(417,1094495120404390089),(418,3468402265405652336672),(419,1094502817254269129),(421,139104060121269),(422,11806479189566281744401),(423,9187577548526832779416),(432,3724368744495445259213762556098501381221564482),(436,13651108587333000773682),(450,423370803787333661),(451,1630361895557636173),(462,64640729236572871077548868048787881999),(464,1139544862318100653),(477,41210733363338403111089419456619438112),(478,1026937277300465809),(492,113809990828177),(493,282280555275775397087943393298),(511,563001636373856285),(521,465519862336850895076083253388),(522,74054823978158554413744268),(545,1026940026482163865),(547,139102919409821),(551,136354006221005),(562,76473745663678469782593736),(581,2515266406971510306941989988876316),(582,1139536064883155144),(583,1026942225773822109),(591,138553297944732),(592,1139539913039519898),(594,68727262109756),(595,871585959134056323021737222176),(596,1585333595462557769),(597,34760565381073157921366066),(598,12765628834750780792858),(599,34760565381070958293868591),(608,12282052694),(611,117660227911766),(612,194621209395299),(613,16242262243),(614,11142099159290017587238),(615,41210733363339613106910269502133092384),(616,9335142501614171562171),(617,1859759),(628,76473745663680668939780273),(629,31738103240071243381465130),(640,170161290366637628878913735492874973495328),(641,52174511276858908223245567086349860904),(642,113652309244507546731610184),(643,1621361843598065704),(647,76473192009122789901680778),(650,626472924476808980763803721880),(651,1080992019110232232),(652,1117020816129196200),(653,15705333967),(655,626472924476876542457144828104),(663,12322888959833724805134),(664,423364206314962958),(666,130305953980587),(669,8670992143371883397274),(672,1932095923094741074),(674,32947139672586426409041964),(675,1639378441399271468),(682,76473745663674069051441309),(683,626469297367214153663883133102),(684,9335151511563211866284),(685,1135037413930541228),(701,9187577559523492823249),(704,76169226524246856866955418),(722,2434178864865468816020628893401122),(723,1103507267192979656),(724,921139219441970303187357696050),(729,76473450488742895968469198),(732,9335169527061702738093),(733,9298262511619103187123),(734,623996742166607659126263726214),(735,9298276039463032750258),(752,1247046469598402444111371694857564723497525701960879218163743306932296),(753,599229175598864247485581377675),(755,517249969341432039186687935647780430217282),(760,626471110608410154864590667915),(761,16107307041),(766,1139544860908814445),(768,3539038),(769,14351864145614343323654),(770,37480722140563735033741346),(771,14315123789751604543522),(772,14942159955973048975366),(773,9187564044322335940742),(774,15089887040847405711394),(775,3449143),(776,117659959230603),(777,968375636925513896),(778,3547451),(779,66528238821432),(780,1139544862318485692),(783,3514641),(785,3186971),(786,3318043),(787,1139531116342124698),(788,3514653),(789,503638508511097500995821946896978467684418),(790,188022327492633),(791,14794739135668052885538),(792,14499591248083033849922),(793,3187043),(794,563001636373790749),(795,1121521666105204940),(796,2213825487468602114080),(798,1425454),(800,3547439),(801,76473745632148873740386504),(802,1396182408629731366),(804,846824135369716860208856891479),(805,1072111691360620170398830813226),(806,8855139800491647271000),(807,3121473),(808,1089992620221554834),(809,16980418780),(810,3547447),(811,3383611),(812,4243174508307478405146),(813,1135043460169924701),(814,14020088512500852293692),(815,1711436585662898236),(816,80273610948675),(818,11806461172968749006865),(820,827018908129916288127460114479),(822,3547457),(823,118761685926023),(824,2028448957264014187361744988487686),(825,14647165200672710262850),(826,14942313105852063088706),(827,80273610948709),(828,1035908187906162790),(829,15052993570294320398402),(830,175925887434777),(831,136901546647641),(832,69823878770938177635631308),(833,3383631),(834,3481935),(835,3514703),(837,1000292125438402790746413613088),(838,3187027),(840,3383639),(841,3449175),(842,3514711),(844,3383643),(845,3416411),(846,3514715),(848,134156727894099),(849,1089951383434608754),(853,3514721),(854,131951194357894),(856,702641815480746012),(857,76473745663674071132086487),(858,3449191),(859,76473708765686722736128212),(863,3383659),(864,3416427),(865,76473524235186243129000075),(866,3481963),(867,950361788171845811),(868,8634058074443668545626),(873,1116972981198831736),(874,11585073225236054728730),(875,3416435),(876,3449203),(877,12322888959833657188366),(878,87971467477131),(880,1121530463137489065),(882,1053922586415644778),(884,13651113095330943262770),(885,36574286111356581564579872),(886,94018982756491),(887,136355885326525),(888,995415378108162204),(890,4612231017210527318076),(891,423371354281426970),(892,51681073430560),(893,11585037196439035699226),(894,3407966),(895,3440734),(896,3473502),(897,66196141802112751541870624),(898,102266997989522),(901,1026919683100868776),(902,297140974714950986839901093940),(916,684627416971264024),(933,1441184320109936669),(934,1121521666105114777),(949,1094502817254269082),(950,1139544862318362829),(952,968357492030488600),(954,837749804301860922),(955,119303320600608),(957,927821796849270862),(959,7896048721899956518998),(961,981864992377716826),(963,2454431560583041301546289728946210),(965,963870386017157263),(967,133597307232307),(969,9298001285247925452954),(971,8855473103705027756171),(973,8633918497494601515146),(975,1135006073687965820),(977,851282596369686674),(979,1711436585662906427),(982,1094477525197996179),(983,544992735825428536),(986,9335174031210079281335),(989,1121530463137759433),(1005,963872582959571002),(1019,1053962165746786371),(1061,1135043461781430389),(1077,1094495120471548102),(1078,1504246261309063238),(1079,76473745668182069678473425),(1080,1117019161626460249),(1081,563001633689305117),(1082,136355549216857),(1083,12617998483),(1084,131955220938833),(1085,3449209),(1086,1089990971155439762),(1087,3383599),(1088,3506270),(1089,2842718),(1090,3383390),(1091,563001634427650090),(1092,8966176068551625236614),(1093,51683221176352),(1094,51682952740896),(1095,96218006110347),(1096,164716107881897286110960904074880293863458),(1097,544999332895195192),(1098,3481959),(1099,4243233078744483151910),(1100,120960977592459),(1101,11142297321521979711530),(1102,1094478076094898346),(1103,131956026343517),(1104,51680805052466),(1105,131951864815675),(1106,9335151499467107565724),(1107,136351656902713),(1108,11142315338119512449038),(1109,1094477525801844870),(1110,1441220604195176496),(1111,837771247731761298),(1112,134704738697353),(1113,13651113095330943262802),(1114,1139547611231568050),(1115,37783211930971210739318816),(1116,1139544311153205436),(1117,6899884008973238616198),(1118,113811198836890),(1119,963850593868234838),(1120,963866538062061654),(1121,2892097),(1122,4612095889977903546400),(1123,232756908816962640674497576974),(1124,28413151371729298268962848),(1125,232760536037143348928926007322),(1126,3416379),(1127,3468402261007605825568),(1128,1134987379708313724),(1129,837755852756664378),(1130,3481903),(1131,14429536280),(1132,136905572950073),(1133,3383607),(1134,120407261823115),(1135,119856968712225),(1136,819735405792378934),(1137,3800452647788931833870),(1138,1117010367546572857),(1139,9335079442422691348680),(1140,1117010367546597430),(1141,47834058006560),(1142,3416445),(1143,113810192179339),(1144,113812004143243),(1145,16309330098),(1146,963869287847886934),(1147,14315123807345938333762),(1148,16980418748),(1149,1139547611231617208),(1150,103366643826827),(1151,2892079),(1152,133605831188693),(1153,8523422700980582056135),(1154,102814740168794),(1155,9335174031210079535288),(1156,1139547611231699122),(1157,2892111),(1158,1094503917571162290),(1159,1139547611231748312),(1160,1121524414682021974),(1161,8486484121853924925523),(1162,8929260079443331440723),(1163,138548934582331),(1164,1035930179346415677),(1165,1089973374874959933),(1166,9335169527061703000269),(1167,1135035759427665981),(1168,125906430140503),(1169,16309330130),(1170,16711983288),(1171,1121529911972421813),(1172,827016490278240968495615000590),(1173,93698170950993854387904562),(1174,1441182670238515217),(1175,8634062630277010899082),(1176,1089970077414260850),(1177,4612208486565724749856),(1178,4612208486565456117789),(1179,972895730300936330),(1180,1135037413930401964),(1181,120409141239978),(1182,1053958323832209555),(1183,3800277003555106455577),(1184,13872496542212319518776),(1185,842258352066740240),(1186,11142315338119445266446),(1187,1117021357562339383),(1188,2914855805465093472273),(1189,13651153631026661179442),(1190,1135028616293875868),(1191,136349642858551),(1192,9150639005139001606187),(1193,544987238132842521),(1194,837768498281513018),(1195,120409074057386),(1196,4908882930625263798199534633025568),(1197,103366643761291),(1198,120960977617083),(1199,9335169527061367193780),(1200,1396172513092231215),(1201,1878064824006098994),(1202,423364756406353958),(1203,13208332681418425950255),(1204,213862662881379),(1205,284361177655804617240852458975203653532041354454360098),(1206,136903694680169),(1207,188030850416707),(1208,11437499272096421175334),(1209,1117027414004408500),(1210,176475374805042),(1211,102816753819818),(1212,76473487157030168680571050),(1213,990912328639144083),(1214,1441218403963764753),(1215,995415378779332754),(1216,1103514963975757970),(1217,13355960682153647882282),(1218,1441182120080048145),(1219,9298280542513306992820),(1220,139104597278893),(1221,59485386955573298366970991795922845730),(1222,1089998668676251814),(1223,100067302817846),(1224,138548934844507),(1225,111829881547431942942285874),(1226,9298248997517256466510),(1227,131951059410991),(1228,131953073455153),(1229,1094495120404332698),(1230,134156727500975),(1231,120410617782426),(1232,51681073496096),(1233,8892393620597372199057),(1234,833265998635532440),(1235,75264635363109006095352008),(1236,1914089222441615402),(1237,2028404386284037923462673126735878),(1238,1558314196654440474),(1239,9298280542513307254996),(1240,87971266175115),(1241,1042418959786412277014991396902),(1242,1094477526070542490),(1243,1085497268139327537),(1244,139104060383445),(1245,76473745650166568704188588),(1246,95667175931953),(1247,1103503417425625244),(1248,1117012564556595289),(1249,981886983817895994),(1250,1094498968963555482),(1251,1121530462063894697),(1252,8154384215269987958920),(1253,1094498968359362743),(1254,4612231017210527285304),(1255,51683221241888),(1256,423388948615282714),(1257,481935743771099215),(1258,68725584314442),(1259,68725584363552),(1260,8634067138824709456076),(1261,1441220603993653277),(1262,120409141239986),(1263,1540294300586934359),(1264,2028466291749516060052333485178886),(1265,134702725243050),(1266,13023824697839591759886),(1267,932356183070220359),(1268,1099011914909311159),(1269,113812004118673),(1270,120407261945998),(1271,120407060521102),(1272,98412599377975),(1273,9298276039463033012434),(1274,8966176068551893532811),(1275,1585333594590093344),(1276,12987052815129656950809),(1277,10738679823),(1278,463922444571959375),(1279,563001636373659677),(1280,4612095894375950057504),(1281,9150620989091291906142),(1282,1099011915244781735),(1283,1139547609419415733),(1284,423370803921633306),(1285,136351656386614),(1286,51683221241881),(1287,1121530462130856089),(1288,8929215044004330766538),(1289,8486475169637500305608),(1290,623996742240588306150480822446),(1291,8486331036855090659496),(1292,4243233078744483184682),(1293,9298262516566905512115),(1294,104575551798932480008347677),(1295,100615649845281),(1296,1121529913046130869),(1297,623996742166801316111747072139),(1298,1121530463808970968),(1299,51683221241936),(1300,1139547611231781084),(1301,14362001454),(1302,9335151509361906786461),(1303,1117012019029639368),(1304,6774904225824438227951665614864398),(1305,1121530461929537689),(1306,1058466323049701515),(1307,133605831123122),(1308,138554572505149),(1309,9335151511563212128460),(1310,103366643826845),(1311,15089999657227509891106),(1312,16617114724944771795730637837180223498),(1313,15235211402),(1314,544987235649716256),(1315,14631510227),(1316,120960977158227),(1317,1053937981860438159),(1318,123616539322239865447612450),(1319,103366643679386),(1320,68626344792006845190309010120823250970),(1321,1540279456911450119),(1322,599229175598796675348692066443),(1324,297137347420983308888509530152),(1325,259998239548003133278107533346),(1326,1058448728715903115),(1327,120960977551547),(1328,96217066496033),(1329,6973711533054328791094),(1330,846779546028163211),(1331,114857140314784724117061689),(1332,8928908745346887942176),(1333,563001634427633696),(1334,9335169527061367455956),(1335,103366642786331),(1336,118761685827667),(1337,1974499),(1338,1441220608355901472),(1339,14315123789751940145186),(1340,1441184319908610073),(1341,1139536064882999453),(1342,931043344219167655751412547668),(1343,76473524203656097062863002),(1344,122407428963142850071593026),(1345,927827293534535741),(1346,14905419600110645796898),(1347,13355929156955920621615),(1348,1139544311555875029),(1349,102816485294234),(1350,1085497268138287153),(1351,73146911988722182323912850),(1352,120960977182803),(1353,1441220604195176480),(1354,819754099772031030),(1355,8929066404872709161106),(1356,170436315250743),(1357,1058449279075721355),(1358,1441220604195110944),(1359,103367400792108542938767439),(1360,12282323082),(1361,170161290062379195555537845530902453829664),(1362,599233709255209296722970951818),(1363,599233709292125307270466224332),(1364,1094477526137757862),(1365,792358097817846380900806754336),(1366,1089984369185931345),(1367,1139547609687875765),(1368,981904030141407378),(1369,175934545535008),(1370,8929070911221921120426),(1371,522480785271013458),(1372,138553096110173),(1373,1139540462862180509),(1374,1139539913106366621),(1375,1121523865061089449),(1376,1121523315305275561),(1377,1139544860908757171),(1378,842273196279382070),(1379,1094478076094660755),(1380,1121529913046163637),(1381,2028466291749516073564784185065478),(1382,1094478076094898330),(1383,1950085030084952078),(1384,1135011021960085660),(1385,1135011021960126620),(1386,1139547611231781052),(1387,8486321992267675230262),(1388,842273747042099354),(1389,252231818924048416),(1390,12013617286),(1391,8966135548799832473746),(1392,14020088509751536091181),(1393,1139513522210095274),(1394,788223404419432497),(1395,1094498968963571890),(1396,1094498968963571893),(1397,73450582456316567458594962),(1398,8634062628074497925258),(1399,8929066404873044705419),(1400,128657558978707),(1401,108202661326189092844003375),(1402,2089320948200596116642836349575182),(1403,247724370334842905),(1404,119861196963930),(1405,12322888959833657434129),(1406,51680737886233),(1407,119861196570657),(1408,136349643120727),(1409,136353804386393),(1410,68723436552224),(1411,9298212923638247186507),(1412,963883580156223566),(1413,1103483076057931942),(1414,8597218685024632193230),(1415,1089954680358510679),(1416,8929061902373466046630),(1417,3800425643785433907217),(1418,1044952773643403353),(1419,1135022565288525917),(1420,100065826914358),(1421,119311374590104),(1422,10268786742),(1423,120406858768467),(1424,13208386729564038815782),(1425,1116971878398484496),(1426,1135020365459718225),(1427,927827294809628700),(1428,13208337187767973437478),(1429,9298194954321929101383),(1430,1094498966211616915),(1431,824239005419749409),(1432,9298249001915302977622),(1433,13355924648408021327914),(1434,128103306305670),(1435,13651113095330339184727),(1436,124806650757288),(1437,8412557571359201657000),(1438,1135041812513841332),(1439,9150404784419448447030),(1440,1099011914909573335),(1441,1094495120471548039),(1442,990912328102273181),(1443,1094477526137757831),(1444,102260889903130),(1445,8154424767462272884882),(1446,102816283967635),(1447,1396179110363332663),(1448,76472970648196653763477643),(1449,1094495120404078731),(1450,75264635254996223537774744),(1451,12282052632),(1452,6641602578040793268257),(1453,9003105611335123452051),(1454,1026919682631098536),(1455,927840490828922958),(1456,8486430115490425069607),(1457,1139547611231748280),(1458,8929151952371149299727),(1459,8633913996085943459883),(1460,6862873409089941487648),(1461,8043483057952845250653),(1462,5756041755717075517473),(1463,68915413320611903751454753),(1464,1035926881885814886),(1465,9150620988537844391975),(1466,1139544311555645621),(1467,10738679943),(1468,1396148323769171987),(1469,2535548816574497813501294720442402),(1470,16711983320),(1471,827014676888993628745944915982),(1472,747786514375139103323181146126),(1473,1080965627274182828),(1474,124806113878154),(1475,413),(1476,238048294404121),(1477,14942425704639981224002),(1478,175929981108249),(1479,11878727712),(1480,321),(1481,103366643679389),(1482,103366643654689),(1483,15053106169082238533698),(1484,1117010917369921670),(1485,6863017558368784269427),(1486,3758489632),(1487,103366643761309),(1488,282280555275775397087943393307),(1489,846779546229514387),(1490,1094495670428459155),(1491,96218006110353),(1492,423388398120861725),(1493,1914089222441812010),(1494,10537279627),(1495,14362730582),(1496,8966135553199758000274),(1497,423369154452783121),(1498,981897974504890385),(1499,1558295504352665629),(1500,432),(1501,4026990624),(1502,32989040082969),(1503,9150548930941524869152),(1504,1139547611231649980),(1505,76473745663672971553325268),(1506,1139543211641512124),(1507,132505513279574),(1508,1085492868750647441),(1509,15772336214),(1510,8892357563211104788625),(1511,108816532174561988472799270),(1512,15369650290),(1513,15906685155),(1514,110025605586145804856688682),(1515,238048025960486),(1516,8633778846318163615771),(1517,1116992772810154000),(1518,9335174031210683621558),(1519,96723215973965194959642656),(1520,2028448957264014187371642673815586),(1521,15052993575241854238749),(1522,123616354679154344234074141),(1523,136904768684089),(1524,8043708243427744768027),(1525,12617996333166656888905),(1526,206716307021912),(1527,842257802512646278),(1528,10470228001),(1529,73450287285873046319087750),(1530,11807051246232075173920),(1531,8080601748622762098766),(1532,8707655931444491026493),(1533,3456784305932841200669348157319092847493005340),(1534,9335174031210683146397),(1535,8633778838071021232156),(1536,10470162465),(1537,73148092724462484783751307),(1538,1612413468081176614),(1539,1121529912375025817),(1540,108202698242195238399959087),(1541,1693419987324821559),(1542,13208332681419566997542),(1543,64684505060910222651138134),(1544,1117005969499996217),(1545,9150404814659709632569),(1546,123616354661145993307029538),(1547,8929075414271926919334),(1548,1121530463137374361),(1549,51681006321693),(1550,423386199030833184),(1551,131953476337832),(1552,113260167282721),(1553,72538648572195291275821096),(1555,9003105606937009922230),(1556,122407096840672632358789126),(1557,76472970657206052846985384),(1558,1026919682966642856),(1559,108203104088588605979025455),(1560,544999332895187000),(1561,9150639005135377129515),(1562,8633724777281158995984),(1563,73450656238788712510881960),(1564,1094498966950027442),(1565,1080992565912002603),(1566,8560118009301033877543),(1567,76473745668169972097417368),(1568,16107372577),(1569,1080990360245231687),(1570,1117005967486820430),(1571,1116994972370542650),(1572,871584748658467005220657004576),(1573,1139547609419407541),(1574,1135043456009175133),(1575,1135020366264770638),(1577,138554572505181),(1578,1135024764043100249),(1579,106394622792095407073361952),(1580,1035911484024758359),(1581,131951865561121),(1582,2386428845867263872888887992114847493009137696),(1583,626472924476817994559859818664),(1584,11807051246234089226361),(1585,9298212957725321977899),(1586,14564311239),(1587,9298086840444423741521),(1588,131955757875289),(1589,963872585039945786),(1590,963856092365529116),(1591,120407261847691),(1592,9150512881256066572303),(1593,1085497266528452713),(1594,109412029908191688335450154),(1595,9150512868060786516039),(1596,15680196381248863199246),(1597,9297861642867312123931),(1598,8486484108109022879815),(1599,846820508149126330986011484239),(1600,8486484144393913065499),(1601,842273747645841542),(1602,1135024762164027481),(1603,9298276039463033086162),(1604,3948026602577765720090),(1605,136355549724761),(1606,1117010367815032890),(1607,1117012562409136157),(1608,2170450587824128617949406171578382),(1609,102264782405665),(1610,16107626520),(1611,170157800717180945133369805577638113460256),(1612,792354772017481872902189686816),(1614,139100771582109),(1615,6936818045460759527558),(1616,842258351731556380),(1617,102814740168732),(1618,824243953288314904),(1619,100615716954145),(1620,824243953222074401),(1621,12618536818998480928850),(1622,614091710215556352115599425675),(1623,1116995522328051832),(1624,136353804640345),(1626,599235825281221964455631102043)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafc60e86750d15 0x1adc2fd880107ea 0x1314293853f0ac2 0x1b0423a8381036a) (w 0x1bf44e7888d1056 0x1fcc28088330aba 0x20a44138781104a 0x1a2e218882f0fba)) (q (w 0x1a2c35bc56300b5 0xeec345c0b3004e 0x10ec5bd4a57899e 0x14045358a750dea) (w 0x30764428663058e 0x325a52bc0cb14ad 0x29ac53a820517d6 0x22143318431111a))) (q (q (w 0x13aa5f5c8810d2a 0x30c42e48a8705da 0x17e42fd859d0a7e 0x22143738431057e) (w 0x13ae0da86fd0d82 0xa241468203045d 0x268437c81bf0552 0x157441581b509d6)) (q (w 0x185423a8beb1066 0x20943f98601139e 0x10c42bf87dd0f02 0x20a413280270d6e) (w 0x22143318aaa845f 0x17145c585ea8d6f 0x29ac53a82f7150a 0x22143798663058e)))) (q (q (q (w 0x32c11749a18876 0x133c1dd8a570166 0x13400485e28777 0x327a267c93b193e) (w 0xdc42f14a5794ca 0x207c280882294cb 0x10744b788190efa 0x1fec3ca8aa292df)) (q (w 0x325a4cac59f132a 0x162419e87fb0f2a 0x1b6444689950b92 0x80c3738bed0dfe) (w 0xbdc14486f9040a 0x106a4cac8850cc6 0x8744ca88231656 0x13415c82bd057e))) (q (q (w 0x2a8e440869506da 0x1984351850111a1 0x24f455186790286 0x11bc2388bed078e) (w 0x273c44284750dce 0x14061dd8a0300b6 0x1402532c00914c9 0x2172280c0b30aba)) (q (w 0x265442a886706d2 0xae415e82bf043a 0x11c41e3836d009a 0x1bfc23a86d908de) (w 0xeec5cc805b139e 0x157405985630a02 0x2dec37c43698166 0x2cc453a82bf0bd6))))) (q (q (q (q (w 0x133c3be87f1102a 0x198c21d8431190a 0xda406588850de6 0x2ada280c05b0776) (w 0x1bd426284751492 0x206440f8b311036 0x295c15f80cb190a 0xda421883bb0a02)) (q (w 0x1cd21b4c0b30aba 0x140634a80b7083a 0x14024cac1510a1d 0xac3a14501878e) (w 0xc0c448402b8e3e 0xac2c585890296 0x14041ee83130666 0x1be41008203040e))) (q (q (w 0xae415e82bf043a 0x2d44023804d0086 0xa24146828f132a 0x1adc5f683c7127a) (w 0x11bc238891d0ca6 0xe041d786e70db2 0x221444086ff08ea 0xda402d89cf111a)) (q (w 0x2cc2ae80b30776 0x13142ae881a8057 0xa2453b868d013e 0x198c36c82f70b8a) (w 0xafc37c88850dfe 0x20643be881f102a 0x10dc2188455099e 0xeec015805b0196)))) (q (q (q (w 0xae05985630166 0x2fb4440869512dd 0xf1c02d88850dce 0x29d45bd428d8196) (w 0x1e243f18855153a 0x11d4146846e8667 0x1f92146c3bb139e 0xb1c3f187e91166)) (q (w 0x1d1a1b4cc990bd6 0xf1c23a8369017e 0x1bcc331847308e2 0x140637f86d9110a) (w 0x135c2628c1d0fc9 0x252c2c281490606 0x1fec3ca89a08b8b 0xcca346c7e91082))) (q (q (w 0x16142e2830309ae 0x10ec64c83690d1a 0x1b6444286f30cc6 0x260c42e43698dfe) (w 0x10ee42a886718c6 0x2fc37a82c7188d 0xda41e3846f08ea 0x14041aa843b0d1a)) (q (w 0x9c21f86fd0d82 0x16c146855d0862 0x158c05983bb0056 0x86c39f428d8166) (w 0x32aa10dc73d0e86 0x96c56140bf817e 0xa3c05f821a86d3 0x11d423786b7078e)))))) (q (q (q (q (q (w 0x220434a83bb139e 0x1bf436086ff0db2 0xac059828d0aba 0x16f2015c02b0216) (w 0xc7419940bf9446 0x1f6210dc2fd004e 0xbf4595877917d6 0x1dd40a18bea851b)) (q (w 0x86c146836d11a2 0x2fb420d82fd066a 0x223433186e70d2a 0x10c44428881139e) (w 0x2fc501805b004e 0x11c41e383e907c6 0x86e1dd802b08de 0xadc1f486ef0561))) (q (q (w 0x273a146c239017e 0xac14683338216 0x86e10d84750776 0x15742878b530be1) (w 0x150221dc239136a 0xf8c01388810862 0x86c21d846f078e 0x140605983bb0056)) (q (w 0x10ec28084750665 0xeec015821b0166 0x2e92015c0b30ac6 0x130205fc0bf051a) (w 0xa744ac421b8202 0xac07d802b01fe 0xcce14e88be851b 0xa34218802b01fe)))) (q (q (q (w 0xac081802b01f6 0x2cc65a868a851b 0xeee4e780cb051a 0xccc18c85610ef5) (w 0x3bc3c186a30cf2 0xcce059802b0776 0xcca1ddc35b100d 0x1c5a085c28d0216)) (q (w 0x28c0854333976a 0x121c62e410b8056 0x19e435889cf0906 0x140608080f30eea) (w 0x19e40da84eb0ded 0xaa275c6e50eea 0x3f4146810b0a02 0x86a280c10b0056))) (q (q (w 0x1404015821b882e 0x86c01345018216 0xa3401585010862 0x3fc14e410b8216) (w 0x272c51b80ab07da 0x674085802b0472 0x23440778ab8851b 0x270c6448760853b)) (q (w 0x13ac5d8821d01de 0x38c4eb819d053a 0x8bc4e7847d08ea 0x28c013843100b6) (w 0x42c01580b30ac6 0x2cb2117c0cb051a 0x40c01540a98152 0x19845f5428d845e))))) (q (q (q (q (w 0x2d2446887750cee 0x107214ec0e30202 0x13ac025846d078e 0x1bfc4e7869308ea) (w 0x8bc14e843101c6 0xa3402d80270056 0x67411780a90436 0x2cc2b1802b0216)) (q (w 0x1c1a015c0b30aba 0x2cba085c137026a 0xac10dc0c1143e 0x3fc0978ca0845f) (w 0xa762ae86e4851b 0xac1178ca71951 0x8be2628b328057 0x208405b8b0313bd))) (q (q (w 0x219437f86930196 0x32b2275c02b1062 0xed464845018196 0x216c4a8880f18e2) (w 0x13ac280855d0ac2 0x20c40598721040e 0x13ae01587b90da6 0x1d14581847d1419)) (q (w 0x2eb409e80cb0ece 0x1b4c41884eb1362 0x13ae05985630056 0x81c0fb855d12a1) (w 0x30427545018f72 0x150606584ce89d7 0x178c20f836d18ed 0x4f40658b031042)))) (q (q (q (w 0x1a5410387211362 0x150415f88810df2 0x111a2dec7b90da6 0x21a4638876706da) (w 0x81c1a685011836 0x14063f587b90e42 0x29dc19183d50c05 0x306c53c841f083a)) (q (w 0x1d9c3a28b031042 0x26c45d6813d0196 0x198c34a86410a02 0x1fac44288810c02) (w 0x1e6405988650b7a 0x13ac10d88450ffa 0x214c3dc86d30066 0x10ec05f45018056))) (q (q (w 0x15841f18668817f 0x21a43b386870c4e 0x2cc5358c1b1102 0x1c8410384eb0436) (w 0x10ee01587eb0056 0x1c0c1b689fd101d 0x10ec4d8813d1606 0x140405f80cb1042)) (q (w 0x86c42980b30f72 0x158c01586d309d6 0x25205fc0c10166 0xb5c3a8421b843a) (w 0x16c4127443b858e 0x13ae11b850e849f 0x41c2f14501820a 0xe3450845bd8012))))))) (q (q (q (q (q (q (w 0xf944bd438d861a 0x17161b685bc87cb 0x19122f1c1770c89 0x2fa415446618442) (w 0x1a2e481886a8cd3 0x17640d289a50b2d 0x15ee2bd85fe8d1b 0x53a2ffc83f0625)) (q (w 0x12b441948918386 0x20ca459c85d1022 0xe2c1b9490398f6 0x25661e389d29297) (w 0x274c38d83b51189 0x2d840da8964918b 0x12f24b7c0631012 0x12f24bdc063024e))) (q (q (w 0x1c4a4c1c063026e 0x4dc38b49a1826e 0x27f609b871a934b 0x1cfa441c0631105) (w 0x150c2d24a03826a 0x6543c8883d07f6 0x944549865f0bda 0xd6c22f8a01058e)) (q (w 0x1a9434c86af0cda 0x18c25d86a711da 0x17b60648adc8b4b 0x552353c0b91925) (w 0x1ccc3898953040e 0x1fbc40181390276 0x1dea0aac063058e 0x26f45d68093003a)))) (q (q (q (w 0x240424d8391072a 0x804061849f14e6 0xc1c184849a8127 0x5540498b048fdf) (w 0x200424f857f08ea 0x556031856300b6 0x32c2af809312dd 0x158c02d8155024e)) (q (w 0x274c38d415580c6 0x2522462c8c5040e 0x23144158717036a 0x4ec2af8a13078e) (w 0x5543f7849f08ea 0x18c163856300b6 0x14ac3c7845e92df 0x195c1ad81b5012a))) (q (q (w 0x195e03186bf0d32 0x1e3e03188c500b5 0x15f43c780b90031 0x1e3e2b18b050402) (w 0x252438b8bad15f1 0xe543c7882b036a 0x126c1e383910726 0x29cc2af89011426)) (q (w 0x1fbc24f847512de 0xb1c2b1805b02aa 0x2d4372478f80c6 0x27f409a8bad0e7e) (w 0x157c50983c713a6 0x30c3f7849f08ea 0x1e3c57f878f02aa 0x1a44f284bc82ab))))) (q (q (q (q (w 0x42a3c7c063076a 0x15740aa48c58172 0x20444ac8a1282ab 0x1fbc23a885d0abe) (w 0x5562ae81551066 0x252659289830e45 0x14c603181770a61 0xec41d982510e19)) (q (w 0x222c33688ed07fa 0x180437e84a513ae 0x144c55f43fd80c6 0x1a06491868092df) (w 0x31824c1c0b91881 0x180433688610172 0x27960aa8063053e 0x260e2bf898307f9))) (q (q (w 0x280609a80b90e7d 0x202c3fb82c71305 0x27942e0815508ea 0x16744d349838aca) (w 0x18c37e88ed0bd6 0x101424d830f058e 0x260c3f784751426 0x269a4c1c15513ca)) (q (w 0x13dc2ca49a796fa 0x222a4f2c4290baa 0x260c4164a1f80c6 0x5560aa886302aa) (w 0x1fbc4c1c40b145d 0x31042d24a2382aa 0x19f22d2c8570afe 0x1abc524c66d0502)))) (q (q (q (w 0x202c2d2882c94d7 0x288c2e084490abe 0x55421584750aca 0x165c30a821a8b4b) (w 0x158c2ce86af00b6 0xb1c09a88b70976 0x1ccc404880b0437 0x1a844e948b780c6)) (q (w 0x129439f859d0d43 0x6741638063141a 0x11242d2819d116e 0x11d40aa842b1446) (w 0x20ac10d882c916f 0x10ac23a88b70e6e 0x6740aa8a230892 0x1cda10dc0630b4a))) (q (q (w 0xa0428145a5941a 0x275c2ae8c40916f 0x288c10d84490856 0x10ac23a85a502aa) (w 0x18c0aa8a230892 0x112450687468437 0x86c21584751446 0x2b7a0aac06302aa)) (q (w 0xf1c10dc0c30196 0x216c4fc873e8b4b 0x18c44089d30d56 0x3114506873293f3) (w 0x288e03184750172 0x2832551c47513f1 0x270603187371382 0x270455189d31405)))))) (q (q (q (q (q (w 0x288c551c0b908ea 0x67410d8aab878e 0x315a561c29f0abe 0x2e403188810d56) (w 0x12b4072876295ff 0x280403186fd0d36 0x2cb609787589403 0x28064058aff1402)) (q (w 0x2cbe4008bb70ea9 0x280656184751401 0xf1c23a89d310ad 0x288c24c84970d02) (w 0x1a0405c89c08d03 0x5545008ac308ea 0x2b0c551880a8d03 0x1a040ce821b078e))) (q (q (w 0x2942cd421b853e 0xc1c378468195be 0x157405c8c568de3 0x18c23a88810d56) (w 0x28743b14a018436 0x2cb403188810d3a 0x15943788a13078e 0x86c50084750aba)) (q (w 0x23145d688d68437 0x86e500821b026a 0x93c452825d0c25 0x69447d80cb115e) (w 0x86c14f80c30b56 0xf9c382424f82aa 0x142c0ce8b0d0b2e 0x23ec14f824f14f6)))) (q (q (q (w 0x86c2d585d516fa 0x14b41a5424f82aa 0x2e406582af0536 0x16ac0d288fb049e) (w 0x28ba10dc1550436 0x93e10d840b0de2 0x1a021a5c3410e65 0x274c29583c70986)) (q (w 0x280c0da834b06b6 0x10ac4e7829f0886 0x18c37e86c108ea 0x248c4ac883a8a5b) (w 0x32c2964613900a 0x11d4309856300b6 0x86c0aa849900c6 0x110c4e0452d849e))) (q (q (w 0x12642ae852d104e 0x86c0aa8475049e 0x1a0609787628a5b 0x10ac23a8063139e) (w 0x273c2218c408e0b 0x184e031842b0c26 0x18c2158c41139d 0x22bc41f8442915f)) (q (w 0x1264296821b08ea 0xbea127c155049e 0x32c11f452d914e 0x24242ca825907ce) (w 0x229414f855f033a 0x93c20581550b56 0x195c334423f8436 0x6d435786a50c2a))))) (q (q (q (q (w 0x18c62084ba8caf 0x195e32b88568cd3 0x287422f8bff165d 0x15b40ce8595078e) (w 0x1a9434c865700b6 0x1124215823f0cd2 0x16ac20588a5057e 0x11d40aa821b049e)) (q (w 0x394528423f80c6 0xa0406587c48caf 0x12ec357866d0cfa 0x11d421587590256) (w 0x16ac20588a5057e 0x93c224873702aa 0x8fc457c0630436 0x117c5c4869e847f))) (q (q (w 0xf1c13d835b057e 0x249441d873b11f2 0x29ec41388051246 0x11240aa8475047e) (w 0x18c10d824f088a 0x1d8c0318656847f 0x10ac2ae86690d4a 0x22bc15f84490b56)) (q (w 0x8fc2d5840b114a 0x86c127847502aa 0x12642ae85fe8caf 0x93c222823f0cae) (w 0x5560aa821b0816 0x285210dc0630df1 0x204211fc9e90472 0x13e4643424f9506)))) (q (q (q (w 0xa0439b44f98852 0x1c640bb870e8bff 0x1a7e03d804e8caf 0x1e6a1a5cc450695) (w 0x2aac4f948af9156 0x23162af819d1202 0xd6c0ce85a513a9 0x5543f687d90fca)) (q (w 0x4ec04945a58abe 0x1f043998afd137a 0x76c2a2409380c6 0x1cfc2f383fd0872) (w 0x23b419d885d1072 0x273c44587f713a6 0x17042bf80630dfa 0xf1c3bb8a1287fb))) (q (q (w 0x24c03183fd0a8b 0xde43f7856308ea 0x157c0ce89010936 0x24e462849f0172) (w 0xaf456e8bad0215 0x293c16f80c91496 0x32c0498127024a 0x16942b180f10172)) (q (w 0x183c1364093893e 0x1bfc141817707fb 0x158c3d5823f0f8a 0x20a43ee89011062) (w 0x9445f0423f80c6 0x2bf4506843d0872 0x20943f9873711be 0x198c05c80630f02)))))))) (q (q (q (q (q (q (q (w 0x18c37e888511da 0xad40ee857c8b4b 0x3415182df0ba6 0x272c4f48a4712de) (w 0x1eac2d287c50472 0xde41c883930ac6 0x1f7411f8ac90936 0x67448080931066)) (q (w 0x127c0aa84750abe 0xaf452581248127 0x28f408782df0222 0x1f9c2b684f90b26) (w 0x260c0aa849f0126 0x2eb439441dd8fde 0x27e40858135047f 0xf9c05c80c90696))) (q (q (w 0x77448089f3078e 0x1a7a0eec49f08ea 0x3dc45542a381e2 0x1c7227cc2b50572) (w 0x21fc0fb85a580d2 0x49c4cb82fb0cc6 0x9ec14c8413175a 0x23f4020858f0bb6)) (q (w 0x2ce443b81c701ee 0x18c0d5805b124e 0x22ac5d1814e8d3f 0x19bc27c869f037a) (w 0x1f9c21484f71016 0x554049849f0ada 0x2ccc42b44f783ba 0x49c25d86a50d7e)))) (q (q (q (w 0x3dc15c84130356 0x18c21584c302a6 0x104c07a8ac68827 0xe9c1ad885681eb) (w 0x3d4405441380c6 0xe54224892708ea 0x13dc06484df0c6e 0x24c24f81dd0fce)) (q (w 0x164c51e40f582aa 0x24c24f87e701ea 0x19b417a40f582aa 0xc5413d84130d12) (w 0x164c2c784290bb6 0x292c5d682bd132e 0x30c092815300ca 0x202c286806300b6))) (q (q (w 0x289a209c1550fce 0x30c0a98bad10f2 0xafc209842b00c6 0xb6c59c8111021e) (w 0x127c3f380f505be 0x77423a81550126 0x43c0888b770ada 0x30f207ac49f01ea)) (q (w 0x190417d81f504f6 0x21e44bd86af0cda 0x6ac0de8b5d0a1a 0x8644cb802f1156) (w 0x4ec15b82b9024e 0x16c07880b9149e 0x1f9c10ccac900c6 0x104e064830f08ea))))) (q (q (q (q (w 0x21e40858063119d 0xaf44558bad132e 0x16c05c81251496 0x13de16f82bf00c6) (w 0x1c49b850d09f9 0x44427b80030656 0xc3c209810f05be 0x104e23a87e71592)) (q (w 0xc3c23a80c90431 0x1aac2f589488433 0x7e431d863f11da 0x14342ce84fd02da) (w 0x2eb40058595132e 0x22bc0328425148e 0x18c02d8ac9024a 0x13de52389ca884b))) (q (q (w 0x1c286818109f9 0xb7c08884250656 0x104c10c82bf021e 0x126c18787e71592) (w 0x1fbc2b680f51202 0x127c0aa847503ba 0x3d6049882d0126 0x53a0c0c8ab0579)) (q (w 0x70415141dd8382 0x22ac06188ba8433 0x252c07880c90432 0x674480849b072a) (w 0x24c07a81550fce 0x24c07a8571093e 0x1a9c05c8b688127 0x55407ac7eb08ea)))) (q (q (q (w 0x10142058a128433 0xcae14189b28547 0xaf416d85390b7d 0x32444442db856e) (w 0x284c16d85930a7a 0xa8c07880b908a6 0xa8c24d83930716 0x15943f78219093e)) (q (w 0x104415842198126 0x15743f342b1880a 0x104e04982db82aa 0x14f40e180c9029d) (w 0x284c4d383e70b1a 0x266408586f887cf 0xafc0648153175a 0x3c415c87ad0a7a))) (q (q (w 0x44443b442580c6 0x3c40648125029e 0x213c0bb87ce88a7 0x114c03281fb09f3) (w 0x16c21281ab0386 0x112403186010c82 0x16344d343e787ce 0x15741f344259426)) (q (w 0xe2c1c98219093e 0xa8c24d84130ad2 0xf9e04987ef0aca 0x104449381a516a9) (w 0x224429e458d880a 0x31621280c5019a 0x14e444e810f1369 0x1fbc24f80c509ee)))))) (q (q (q (q (q (w 0x126c2ae838b0726 0x8642b283e70562 0x1a82049c4130126 0x2922062c7e5033a) (w 0x229439786af057e 0x10ac20584490976 0x18c3a8812f08ea 0x33451287e6819b)) (q (w 0x1eea066c5ab0f7a 0x33424c8a7b0c6e 0x11d407a85ab018a 0x1f643ee87e10126) (w 0x1bfa062c2db02aa 0x195454c40cd80c6 0x274c1e386010b36 0x291207ac06308ea))) (q (q (w 0x2e41a5410f80c6 0xac623a8afe8433 0x12b407189f114fd 0x274c1e386fd0d36) (w 0x1d8216dc06308ea 0xac416d834b825e 0x24c430882d0506 0x157c06284750432)) (q (w 0xe2e2af87ce8563 0x31cc19542b18562 0x308452286ff0402 0x203c3e0880716c2) (w 0x15144e9432b80c6 0x5dc56d43e780c6 0x1eb437244138506 0x292c08f807300e2)))) (q (q (q (w 0x69c0af89c9012e 0x81c2be80890e36 0xe4c1c884130402 0x216c031805b072a) (w 0x109623a83e7109a 0xd2c16d80b9129d 0x26521a5c42505b7 0x292c03980710f5a)) (q (w 0x69c0af89c91286 0x81c2be80890e2e 0x20a409784130402 0x3141a587591062) (w 0x1bc42b1805b0656 0x2a2424e83910726 0x18c1588093033a 0x1f3409783e68697))) (q (q (w 0xcac1a587c50e9e 0x11d4378856300b6 0x2a2424e83930722 0x18c04982b1033a) (w 0x20b41f388568657 0xd2c16d8b2c8697 0xcac10c80930de2 0x1f3c23a80c50562)) (q (w 0x10dc61142198656 0xbdc25d84a9059e 0xff403186670d52 0x5dc20982050406) (w 0x21843b1884f0506 0x1f3c405837908ea 0x15a424e805b0aba 0x1bc410c85650546))))) (q (q (q (q (w 0x2e4392421980c6 0x864158c12f026a 0xb6e2af880a8433 0x215c4e9861314e1) (w 0x11d416d855f105a 0x23e453d83290932 0x314049821905c6 0x19545fd82f685b7)) (q (w 0x180410282030cc6 0x30445b08a45110a 0x18c4018779101e 0x199449587188653) (w 0x3124357866d0caa 0x293c15b813b043a 0xb8c23a80f10172 0x18c141805b0126))) (q (q (w 0x2f342be432b8ac6 0x16542cd8b0d0bde 0xf1c1d7842b0e42 0x274c44589cf0f1e) (w 0xcac418885b06b6 0x11d42b1805b0652 0x23e408485df02aa 0x6745ba821905c6)) (q (w 0x18c062809305b6 0x20b407a885682ab 0x202c430819d0506 0x273a07ac2db02aa) (w 0x18c23a80f51416 0x222400e845281eb 0x3c415c82b71536 0x86406280f505c6)))) (q (q (q (w 0x3141718b950126 0x274207ac0930432 0x67c274415580c6 0x165452389a6833f) (w 0x16ac2b1856d033a 0x86604980f50de2 0xb6e2ca8a470d19 0x24c07a85ab14e6)) (q (w 0xcae205858c8653 0x244038807302b1 0x2ce45b18b830346 0x4b41a2434b89ea) (w 0xf9e2158063132e 0x16ac27a834b0baa 0xb6c031857100b6 0x86423a8b5b0652))) (q (q (w 0x229417082dd057e 0x12741ca83910b56 0x24c07a80c50656 0x242461588a48433) (w 0x16ac062819d0546 0xb6e378809301ea 0xb84194cb3918bd 0xb6c4f28405114a)) (q (w 0x2df447d81a5052e 0x16ac06282190892 0x60210cc09301ea 0x2724038811f00e6) (w 0x69c1f3811f812e 0x6061ca839108ea 0x18c15f83e700b5 0x6045b181a3023e))))))) (q (q (q (q (q (q (w 0x11d42ae819f0a72 0xe4415f856900b6 0x694224849d072a 0x229416e82e11672) (w 0x3142b286f10546 0x24c2d58219055e 0x44a02dc06301ea 0x35c06c815101ee)) (q (w 0x2424346823d017a 0x15542ac819d03d6 0x18dc2ea850b0a22 0x2f62d582e311f2) (w 0x153c29989771671 0x15544e380bd055e 0x23e453d85ab0932 0x126424b833705c6))) (q (q (w 0x24c06280f500b6 0x2b34024889c80b7 0x16e065805a8093 0x106a049c0630dd5) (w 0x18c25f40bd80c6 0x35e03184ba818b 0x118207ac06308c5 0x18c22f40f780c6)) (q (w 0x47e03184bc8227 0x107a0c0c0630971 0x18c21041eb80c6 0xa5e031841c8433) (w 0xe92151c0630745 0x18c1d342db80c6 0xcde03188728657 0xd121a5c063139d)))) (q (q (q (w 0x18c4e6434580c6 0xe9603188a08747 0x1bf21d3c0631125 0x18c44043e780c6) (w 0x104e031870087fb 0x19a20dc0631411 0x18c1b0406780c6 0x1076031895286c3)) (q (w 0x223220fc0631251 0x18c443442180c6 0x10de0318634884b 0x2ada229c063112d) (w 0x18c57e445f80c6 0xe16031838488c3 0x231a231c0631461 0x18c37a449b80c6))) (q (q (w 0x12a603188ca893f 0x2ea20dfc063037d 0x18c50c44b980c6 0x12f603189648977) (w 0x2bd225fc06311c5 0x18c1ff44e980c6 0x13de03186f687ff 0x196229ec0631835)) (q (w 0x18c63f454580c6 0x61e03181868aab 0x27fa2c6c0630f5d 0x18c326458f80c6) (w 0xae031802a8b27 0x9322f7c0631765 0x18c324424d80c6 0x2ce03180b28c03))))) (q (q (q (q (w 0x1ada309c0630e05 0x18c464463580c6 0x18e03180be8c77 0x12a205fc69503d5) (w 0x2dfc40d44a981ca 0x10f433d463f86b6 0x97c14d46498872 0x236038808c84bf)) (q (w 0x126e1ad81b50935 0x18f2326c8c30189 0x2c2c2ec46598ada 0xcb427e46678522) (w 0x2c42196c50d1582 0x14442d346678cce 0x24c22d3c5dd0bb2 0x11e408f466f8396))) (q (q (w 0x2b640ff46898762 0x24b2346c1c1020e 0xb0417a464d8c9a 0x6cc304815704fa) (w 0x7dc0b78175035a 0x6b6336864103f2 0x182603980710d45 0x60434fcb870d49)) (q (w 0x2d45d686a28d43 0x1d9438f86a78162 0x4d409781370e86 0x1a8621886a08d53) (w 0x297235bc0b10d45 0x2e4417a46bf81fe 0x1bae101850285eb 0x29f220dc1b50835)))) (q (q (q (w 0x1834371867b067a 0xe0410182050512 0xd2c10d86350dce 0x1aa42ef8b870842) (w 0x10ac3ca87fb1082 0x102c2fc82bf07ea 0xcd40f546f5881a 0xbdc1438a850cea)) (q (w 0x86c33186950702 0x2e1c1fe84210696 0x112c40f8743026a 0xafc37a88650c6e) (w 0x1fec42088430bf2 0xfd4186842b0f2a 0x2d321fac40b081a 0x444238440d846e))) (q (q (w 0x6742f88bb105d6 0x5422f8cacd0472 0x77c15e823714aa 0x62a37ac103099e) (w 0x62e5688ad302be 0x23ea37bc16d15c9 0x55237cc9070d66 0x79c04b46fd87a2)) (q (w 0x8a43f346ff83c6 0x20ac04a8bd88e03 0x1d6658685d48e07 0xcbc1f54777944a) (w 0x824306432f8b6a 0x1e062a98aba87d7 0x1ef23d6c0ff16a1 0x1ebe5c087e3097e)))))) (q (q (q (q (q (w 0x17e207bc3d101ed 0xf4410c47bb891a 0x1fce1d78a1e8fdf 0x1bea3fbc1310bdd) (w 0x1fdc38946fb81ca 0xc6e18d84ec90e7 0xe9243fc69507f9 0x1a5410c48818452)) (q (w 0x221e32a8bb8910b 0xf9a31fc63f0545 0x1a14209488992c6 0x2236103821a9117) (w 0x2d45d680b1117d 0x4d4449c7351123 0x22864d48412912f 0x225e09788970ead))) (q (q (w 0x225e44b81370e29 0x66a45dc0f1004d 0x208a0cdc2070cda 0x297c171881308f6) (w 0x1aba462c4750232 0x231444b811f0336 0x11402387ff076a 0x2d445f807d007e)) (q (w 0x2c444881250e2a 0x23043d48139004e 0x11ec06b419b9176 0x230616f8c0e9177) (w 0x85a462c42b0695 0x177210bc16102ca 0x104a12fc5d504be 0x1d341a748c78d8a)))) (q (q (q (w 0xafc5dd48c991f6 0x233e44a84129197 0x7c0c648df89de 0x63657b8734803f) (w 0x4f405a877f0249 0x1d3447d477f8162 0x1d5c140889291c7 0x225c19b8b9d1127)) (q (w 0x2b412043378f86 0x23f65eb8bb8815b 0x17da483c1651375 0x296a491c2dd13c6) (w 0x99c5e74929832e 0x24de1418bba9257 0xbe417d82d71125 0x19f2449c7c3112e))) (q (q (w 0x1cd41408649147e 0x121424487571122 0x1f0c3f8877d102a 0x17e455985d89287) (w 0x2f945f149498b6a 0x27dc17b88910eae 0x252441088e51606 0x81410189431046)) (q (w 0x225c3f8877d102a 0x207440b8bc90f52 0x20824a1c42b08ea 0xcdc08788231292) (w 0x1a9433187c31286 0x11d440b8bc9170e 0x2074210842b143e 0xcde5d783af112e))))) (q (q (q (q (w 0x207c40d88cf185d 0x24e42ad838c9287 0x5940f48ab4871b 0x6ac1ad8813071a) (w 0x131c29f85270a4a 0x206c26285610ffe 0x1b1440f855f1032 0xe3640e855d0826)) (q (w 0x12fc03488930e29 0x208c1c6857d0402 0x250c27f85610ffe 0x1f0c3d4855f1032) (w 0x20742ae8b870cc6 0x248c125438d975e 0x7d403481ab0e2a 0x1ffc1008575097e))) (q (q (w 0x157c40c81770ac2 0x156e23a8a1e8497 0xd6c1cd881314be 0x15f429f852506aa) (w 0x225c263838d0496 0x114c26285610ffe 0x13fc40f81771036 0x1ea42af88191286)) (q (w 0x1b145dc86410f86 0x2ebc40e855d0826 0x1a410381f88497 0x190412583370e2a) (w 0x20643ff81771772 0x20743e1855f0ac2 0x2282125cbaf0f52 0x144c5b1433786b6)))) (q (q (q (w 0x92c40e827b11ca 0x8744438268871b 0x232c26387c304c2 0x2dd40bb88f5071a) (w 0x157c2ae8a731032 0x1f0c44b8baf0f52 0xe36263824b103a 0xadc2cd80a91695)) (q (w 0x224e5e4857c8aeb 0x172c100871509fe 0x198c37382fb125a 0x15d410e826911b6) (w 0x157c539881902ee 0x16c43d4882111ca 0x158c56a85fb0b3a 0xe3417085530742))) (q (q (w 0x207440b87c3112e 0xfb21c6c4c70496 0x2ae20284690156 0x207444b8513177d) (w 0x225c5c889da9143 0x23043ab89239046 0x250e215858e9273 0x24e413d88e50bb2)) (q (w 0x225c45088c10eae 0xafc263838d1046 0x176421581869143 0xe34411889711ca) (w 0x1d5c4f788129183 0x1a438a848908f6 0x13bc290853100ca 0x1bcc44a85e90bd6))))))))) (q (q (q (q (q (q (q (q (w 0x1ffc0bb8b870826 0x15742b088191036 0x208c3e185218abe 0xafc27f881d071a) (w 0x18f2450c8a10b3a 0x207445089398ac6 0x1d5c1c689229143 0x228426382b701e2)) (q (w 0x252610e83a49247 0x248e47287c31246 0x17408d80e10231 0xc4c39a80f9091e) (w 0x100c55882810eae 0x9a413d85d91182 0x165c2ca821d047a 0x144445088170f86))) (q (q (w 0x92c2638ac911ea 0x148202ec81d0a26 0x66c3ab40e185da 0x1cd407082f905ae) (w 0x1f0c27f88970502 0x38640e838d1046 0x276c10e8a3d0ead 0x1742ce80e104d2)) (q (w 0x2ee433186a50caa 0x5dc5e5819d170e 0xe3441187c3112e 0x207428488a1098e) (w 0x207449c89231222 0x38644b821a80bb 0x46644b819b0319 0x4643ab82d701c1)))) (q (q (q (w 0x1f0c1c6882302ee 0x22440c3875681c3 0xa042ee87350856 0x1914134882104f6) (w 0x2e1c5dc86a50caa 0x1741c68823112e 0x81c38a87c302ee 0x28f2070c21d01c2)) (q (w 0x1cd414082f7057e 0x1f0c26388971122 0x1c541038118831b 0x19b43e18177031a) (w 0x239446285dc8233 0x1d5c24489db04f6 0xe3441188970232 0x3845dc866d00ba))) (q (q (w 0x29cc61c826080bb 0x38611a81650aba 0x28ac40e805d178d 0x10b4217867a80bb) (w 0x6362448a1e8233 0x66e07282c509ed 0xc7405fc0bf07f9 0xe364f080bc8497)) (q (w 0x5e6264817909e5 0x1faa247c8c70a55 0x70c54744c78506 0x17bc38f44c98d7e) (w 0x21640da84bc8a13 0x24f449745218fd2 0x2e7a322c009020a 0xb8c51e47c385c6))))) (q (q (q (q (w 0x2246140826c902f 0x2286238894d08e5 0x202440389930ffd 0xd3a460c801101a) (w 0x193c32f48c79436 0x100c2ec464f85f2 0x1c1a32fcb3d07de 0x2c7c14b48e58866)) (q (w 0x244606686930696 0x320a3f7c31d0fdd 0xf0c2be4923818e 0x374458802f0aa2) (w 0x1d82017c1a906a2 0x10542dd43518dd2 0x103c08d44159436 0xb7c02a8451118e))) (q (q (w 0x248c07f80b70196 0x261c289870b0a22 0x8c413989250472 0x2441e08372881f) (w 0x4840a0804f179a 0x2c5c096834a8243 0x11bc090408d811a 0x102c4ad81e3011a)) (q (w 0x8dc32f80ff061a 0x32c00180b7166a 0x1c2c49181bd0aba 0x8c449289870a26) (w 0x103c215823904e6 0x1ec425587aa8243 0xdce3db87a90f66 0xf0638c824b0e29)))) (q (q (q (w 0x102e1258915052d 0x114409081e70571 0x32c28880ff016e 0x144c3858923037a) (w 0x9cc1188925130e 0xfc09241218472 0x6f407f8580807f 0x261c289870b1246)) (q (w 0x9cc11c8231124a 0x1bcc2f58c54881f 0xae415f808d170e 0x49437a8ab9081e) (w 0x197c07f8141007e 0xc05b8b35046e 0x1c2c49181bd0196 0x8c449289870a26))) (q (q (w 0x4842ec859d0472 0x15420a403f84e6 0x15dc048405585be 0x2cd45e6807100a6) (w 0x8c43858003016e 0x4842ec8055007e 0x8e44c385130e16 0x3fc13989250462)) (q (w 0x225c17c403f9246 0x1b6433188c10816 0x25740668b870d26 0x1584632898d0aba) (w 0xae43e182bf137e 0xf0202ac42b0196 0x1584460408d80d2 0x1b6432081f7011a)))))) (q (q (q (q (q (w 0x133c1b980cd1772 0x6ac15681c30abe 0x2604100821500aa 0x25bc2eb842b005e) (w 0xfc3d6815f0a26 0x24942b180cb01fe 0x9cc11b8239043a 0xbe491800304ee)) (q (w 0x31a201fc9970435 0x1f0c0a04055816e 0x1c2c0d08211130e 0x1554400408d83c6) (w 0x1a5463489de8243 0x217c416881d07fa 0x2dc065802f0472 0x197c463895c8343))) (q (q (w 0x24943cb832d0f5a 0x9dc1398231046e 0x132c05b802f0006 0x17142de80ff14ca) (w 0x248c0d082390196 0xbc046868c805f 0xab452a8125124a 0x2dc07f81a1099e)) (q (w 0x8c411b82390196 0xbe491800304e6 0xbe2046c40707e1 0x2342ec41a19472) (w 0xb5c38441c390fa 0xa442d7813e8423 0x8c621981ea827f 0x9ce02685f10249)))) (q (q (q (w 0x2b342ba846900b5 0x272c17085530bf6 0x21ca13bc239146e 0x784616857d1792) (w 0x28dc402863d113a 0x1ccc2cb85d304f6 0x29cc13b85bf052a 0x8e40af8a1701c2)) (q (w 0x7862b0855f0ac6 0xafc16f8c4f1265 0xa54399813503c2 0x9ec13b88110b7e) (w 0x3842af815f142e 0x165c2ce85610ac6 0x1ffa0f0c23914e6 0x108c58a8bf71222))) (q (q (w 0x2d1c289896f148e 0xbdc5c6827b101e 0x98415f8b870cc6 0x3840f08b5f0aba) (w 0x8e453989cb0ac6 0x3462b0813501a2 0x158406880b70e65 0x7861e380bc81a3)) (q (w 0x9de20681df10ed 0xab644e8877029d 0x29c13b8b851395 0x2fca13bc009081a) (w 0x3fc08180c70196 0x59417082df0f26 0x622196c2770472 0x98c050899d140a))))) (q (q (q (q (w 0x114139426382c2 0x9ce4da82390d7e 0x346068856b1015 0x9ce4da8273029d) (w 0x9cc07f810317e5 0x31c065826301a2 0x34619682770472 0x34402480c70559)) (q (w 0x143c1b4824081a3 0x297c49e8a97009a 0x25e2131c95d0206 0x16d43dd427382ca) (w 0x10c406b42778612 0xdce0178278865b 0x81c42b88930e35 0x103600485008817))) (q (q (w 0xdca0f0c31d03c1 0x16520bec17d0526 0x158c070440f8b56 0x1056248891c81c3) (w 0xab2255cca516ad 0xc4413b42ad8092 0x132e00484ea84ef 0x712267c0b90efd)) (q (w 0x51c0dc41c586ce 0x13ae26c89288373 0x1322280c0ff0a81 0x80420544c98012) (w 0xcbe2e8832e8817 0xaa2a0c2ed12d5 0x41c601402b8b82 0x102e41d840a8aab)))) (q (q (q (w 0x672197c5ab065d 0xb7459c450d8a1a 0x80c275457585c2 0x16062ba85f88aef) (w 0x24a2d7c4d909dd 0xb2c5704093914e 0x16ee2ce83a68597 0x18fc16d8c7d1025)) (q (w 0x16fe0b683728b7b 0x108462a818d18d9 0x17c663c84128b8b 0x18fe2108c670695) (w 0x10cc62a847b0e6d 0x197e20b80c5023e 0x1a36397828f0fd5 0x20ca374c637157d))) (q (q (w 0xfdc1ed46f5960e 0x7a438543db813a 0xfde4848bc11452 0x2182263c4c70f79) (w 0x28a2385c7cf0506 0x2a4a38acbc103d2 0x11ec408477f8506 0x1d4416b87ec8f2f)) (q (w 0x1e5c40047a9922e 0x1eae3c384ea8f2f 0xbea3d8c31d0179 0x194423947b38516) (w 0x4cc210465188e2 0x21ce621880a8f77 0x2e5a43ec13913d9 0x224e06b80c50766))))))) (q (q (q (q (q (q (w 0xa9401d81cd0371 0xcec08641b9854e 0x29ec5e28312821b 0xa9e43f89de839b) (w 0xa8a43fc8cf1811 0x16ac0d242a386b6 0x22761628754834b 0x13da458c1b51011)) (q (w 0x69419448c7836a 0x20b419b8856922b 0x248e38582f6922f 0xf4437e8a6f1111) (w 0x24ce09b87209253 0x1084593847d0665 0xa3c39243338696 0xc2e2bf830a927b))) (q (q (w 0x9fc53b84cd0c0d 0x1ac29844cd84fa 0xf1c089494b8366 0xdec1c18524929b) (w 0x6640c884ee8a4b 0x2df412e83288323 0x9765e088fb034a 0x22b224bc4971171)) (q (w 0x6fc25e866304ce 0x13be16381b5170e 0x1c92456cc270bb1 0x1ed41744725825e) (w 0x8ce11987151782 0x22e63f284c50fc5 0x10824a9cad70f99 0x6d444d49598862)))) (q (q (q (w 0x258e343832a92b7 0x33429186b515e5 0xc74445832b0a62 0x97638a825c8a47) (w 0x2ccc01d83210ce1 0x149419a83d7079a 0x274c26284ad0656 0x1b14342835b0546)) (q (w 0xc861fe869d0826 0x1eea1e6c5ab1191 0x744f643d7876a 0x215416b875e8a4b) (w 0x210459b88148ce3 0x1eee26e84d7104a 0x2e7240ac56f0c79 0x841b948c99332))) (q (q (w 0x25ae219834092cb 0xbec17b820117f1 0x17e44c482e892ef 0x272c0538bb092f3) (w 0xe4c2be497b8472 0x4d425549838722 0x2d0437782b88957 0x26361f1846f15be)) (q (w 0x1e8e3d186ef0b31 0x264e07780ed0da5 0x32446b8133001d 0xf7c50941338186) (w 0x21b21efc3090882 0x1f3a341c6a50d06 0x3fc35149998ac6 0x28fc1438bba8d47))))) (q (q (q (q (w 0x267642087950c1a 0x182405a86a30249 0x642be46098162 0x1eaa00cc1e903ce) (w 0x9540ea8401067a 0x2eec5ce83a70b1a 0x1a7c06b80c50702 0xa3c09a87fb0f2a)) (q (w 0xec43d541e7887e 0x9540ea8401067a 0x2e741d3858d0842 0x1fec3ca8bbb14d2) (w 0x1d0c21f828f026a 0x79e0f3874283d3 0x150c54287b30c19 0x1fec3ca85e704a2))) (q (q (w 0x19ba2a1c7b71082 0x1774503860d0a26 0x1e5413d828b050e 0x14408d45e79082) (w 0x2d1418380af06ea 0x3e424a81cd07ca 0x9dc12282cf0eca 0x2eec5ce82bf150a)) (q (w 0x21642a188670bce 0xec42ae86490cea 0x10e421e88ed0cc6 0xf9c5c38a1f0856) (w 0x1e542b0880d0696 0x1edc42188410ff6 0x217c4328743026a 0x25ac40f405183ce)))) (q (q (q (w 0x219a028c74300a2 0x2a142a182fb0bce 0x1fec3ca86490cea 0x219409a87b71082) (w 0x2be21e84390856 0x2bc1bd83830a51 0x29e42ae8859036a 0x287c36288ed0cc6)) (q (w 0xd2c20983e7170e 0x1edc42f80510fd2 0x1460f38743026a 0x1f44057c28112c1) (w 0x19542af88510196 0x2c3c40f87b71772 0x5b4333411b8e86 0xbec29087d104f6))) (q (q (w 0x2ee4336813508c2 0xbb428143758f6e 0x312c3c0893086f7 0x2eec549891b10ce) (w 0x21043e8896f06f6 0x157c42880af053e 0x21941ba8203040a 0x6d414f86150caa)) (q (w 0x1edc5dc866d10b2 0x2f1443340af826a 0xdd65dd8a93057e 0x8141ba828106f5) (w 0x185433688410406 0x1edc42c81b51772 0x246c0e6886686eb 0xdd417c8a9d057e)))))) (q (q (q (q (q (w 0x210c2208637088a 0xdee14f8bb90cda 0x5b4433822b0bf1 0x2a743e882bf04f6) (w 0x118417c82fb0a42 0x1edc5dc866d026a 0x1584553422b853e 0x2a4a1c1c7b707ea)) (q (w 0xe0c43382c7116e 0x8ac101820506ea 0x21040da80af06f6 0x19b442c813510ca) (w 0x2be3db8bb90c2a 0x21043fd899d1125 0x1584406422b826a 0x80c1fe86ab0456))) (q (q (w 0x17ea115c7b7040a 0x98a1bac2e10aa6 0xf1c3d8881f0dd2 0x144c2be85b30aa2) (w 0x158440683751262 0x21441158867155e 0x219442182010abe 0x2bc3f483fd0d2a)) (q (w 0x11d409a8421075e 0x12f40d5893a8457 0xafc13d837302da 0x118417c82fb0fa2) (w 0x46c05787e90456 0x1d0c09a805108ea 0x2ee433681e710ca 0x14642f855d0f6e)))) (q (q (q (w 0x9a440681f1066d 0x81416c82490ac2 0x19542308bbb0406 0x14fc2a488591772) (w 0x1e5414f82e30bf6 0x11f43b284751082 0xa0442f847b10ce 0x108208dc1350f6e)) (q (w 0x183433a86490766 0x80c10282c1150a 0xa0409a84611776 0x8ae2b0885e83cf) (w 0x1fa40f38263901a 0x1e5423b84790236 0x46e3db88410ff6 0x18340bb824904d1))) (q (q (w 0x8142af867b10a2 0x10f430783b10406 0x287c2308bbb0872 0x1fec3ca834b019a) (w 0x1edc140885f1082 0x46c1318743026a 0x46e0288743105e 0x4d445d8a3f0c91)) (q (w 0x15f42e983a083cf 0x10ac2bd42638aa6 0x287c21085b508ea 0x219c13183af1792) (w 0x80410282bf03ce 0xa4c17d867d1262 0x1fec3ca827b0522 0x4d43db88431082))))) (q (q (q (q (w 0x2e1c33183fd0d56 0x2c3c21e8ba083cf 0x35c4e984ad0872 0x17ec2ae847510b2) (w 0x1a7442089310aa6 0x4d41fe86ab0d12 0x144417822b101a 0x7c459442638e86)) (q (w 0x1ae419b881f0a0e 0x2f14318853f0dd2 0x11dc1d988510afa 0x10842af8bc908ea) (w 0x10ac42c85b50696 0x144c4b7855d0bae 0x1ad442188410ff6 0xff43558689019a))) (q (q (w 0x1edc102820110ca 0x11f40b882d886f7 0x10ac30c834b10b2 0x91462585b70c0a) (w 0x1e5415f837b04c6 0x79c20986c51082 0x1aac34481e910ca 0x8ac406813507fa)) (q (w 0x144417811b0fa2 0x81410188670e86 0x11dc54042458f6e 0x1834324834b0842) (w 0x91417b8287150a 0x1fec3ca8203040a 0x1a245c386631082 0x4d43db83fd0d56)))) (q (q (q (w 0x2034028882f0e86 0x16fc0fa42458456 0x1edc16181cf0fd2 0x11dc1d9867a83eb) (w 0x1a24324834b0842 0x86a131c3fd0d56 0x23543db820303ea 0x28fc12241f58826)) (q (w 0x183414382fb0cfa 0x98c5c386630f2a 0x79c0fa87fb1082 0x20bc1fe86ab0d12) (w 0x8ac40681e910ca 0x4d4028811b0fa2 0xa2c5ce40518e86 0x14442f411b840a))) (q (q (w 0x1d0c09a87b70236 0x19241c4808a80a3 0x187c50f842101a6 0x1574057408b87fa) (w 0x120c23a882f05b2 0x19d41a584770902 0x22c1db83b90c92 0x21940fa860d02ae)) (q (w 0x9ec14782870fa2 0x1e542f784610436 0x81c09a88410ff6 0x1932045c7b70e3e) (w 0x2be09a828f087e 0x217c028808b0e85 0xa2c09a85088117 0x1edc3a180510116)))))))) (q (q (q (q (q (q (w 0x1ada045c6a700a3 0x14409e80b518de 0x1d9409c8b9281a7 0xafc16382d70fd2) (w 0x223438f41e780a2 0x1aa43db808b03d3 0x1aa40f3821a83eb 0x7d60f381f48457)) (q (w 0x1edc0f4c0d303d1 0x432122c1e70d52 0x163c0c68bbb0c52 0x394145c48907fa) (w 0x1c7c09e86090fd2 0x914417822b040e 0x1e540f381f50eca 0x1aa43db88410ff6))) (q (q (w 0x1bec3f441e780a2 0x22c30a86090eca 0x1c7c42c8bb9027a 0x20bc02882070aba) (w 0x1aa410d87b710be 0x7a635487b703d2 0x29620fac55d10bd 0x6660cc833f0b8e)) (q (w 0x15442b085a713b1 0x2e440f422b8bf6 0x10ac11588650862 0x210c50f842108ea) (w 0x217c13d82bf00a2 0x1c7c0fa81e90bde 0x219c3db86a901a6 0x158455641e783ce)))) (q (q (q (w 0x34e069885f03ce 0x4f404586091235 0xa8a028c1e900a2 0x20bc4068aad16ca) (w 0x1edc1fe868700a2 0x217c42c856101a6 0x14d42fd405183ea 0x34e077888e8117)) (q (w 0x7aa0f3c28504d9 0x158c02841e9886a 0x7d622b886c80a3 0x217a115c12f0971) (w 0x10d431a405180a2 0x170c5dd4245851e 0x8941e7858a850b 0x1b2c36686030ce6))) (q (q (w 0x7640cb85470c0a 0x12f419c8039002e 0x2ee43208b2103f6 0xf9c36b8413112a) (w 0x5e262848f06fe 0xe61638a671525 0x12b2112c53f02e1 0x2b2c43642a39106)) (q (w 0x92c10c842f096e 0xff434a8687063a 0x1b418f82da8433 0x10b4259811305fe) (w 0x23da16dc42f096e 0x86219cc47708f2 0x1a1c25b852f00da 0x7d40c0433f87fa))))) (q (q (q (q (w 0xd6c0bc8aca83eb 0x23dc319839d0656 0x7d41d983b1096a 0x104c34e86ab112a) (w 0xc741e483d107fa 0x1ca4008821882f3 0x1c9c0698ba701da 0x49c08587250e72)) (q (w 0xff434381788023 0x1cc439380110e56 0x2eb43b841f58e72 0xe0e39a837b8192) (w 0x7d6085872503ea 0x34c00888d70e69 0xe0a008c725024e 0x7d4008872b067e))) (q (q (w 0x42c39287390e4e 0x42c1bd87248023 0x6b417884f683eb 0x6b603581b301d2) (w 0x60623c83b10301 0x2ddc45788ab1219 0x7bc0d68c9301e2 0x49c39c87310e4e)) (q (w 0x6b42b6872a835b 0xc7c20c818113c2 0xf1c39c8727062e 0x6b61e8805107a6) (w 0xcac25a803501e9 0xe3201ac35d10da 0xecc1d884b714a6 0x159439f40f590da)))) (q (q (q (w 0x6b401a80f506b6 0x1a1c34a869d0c22 0x2ee45c383fd0d4a 0x1c9439c87270e5a) (w 0x7d439a80110e7a 0x31c060823e8023 0x1a7416d8296806b 0x26407ac6870d2a)) (q (w 0x1cd4039872907fa 0x1ce4393837b024a 0x6b60938ba70e56 0x6b207ac0f507f9) (w 0xa5c39a41ad975a 0x55434a84b306f6 0x440d680e307fa 0x460858725006a))) (q (q (w 0x39e07a80e702a9 0x1d0207ac2af00a1 0x4600887330ac2 0x4439b80f307b1) (w 0x1cf20aac10b0e4a 0x12dc49785650be2 0x6b605387330e6a 0x1cf20d9caed0e51)) (q (w 0x6b40d985650496 0x55439487330e6a 0x184429289ed00ca 0x3cc093810b006a) (w 0xdec00887370e4a 0x14201ac10b0e4a 0x236c310415595ce 0x2d7c599800c835b)))))) (q (q (q (q (q (w 0x6ce2cd8050801b 0xa920fac3d10225 0x160c0d9423f9356 0x142157c3c70986) (w 0x16c51442db916a 0x7160e284a086bb 0x9ba1c1c101111d 0x158c4304389910e)) (q (w 0xe7609a8034871b 0xe861e8859f08bd 0x654114827d0371 0x195c0348b608373) (w 0xf3e2d2880a876f 0x1421f1c3e300a1 0x165c0284235846a 0x10662ca805087eb))) (q (q (w 0x14221ac59900a1 0x15fc12044459156 0xfc62bf83f08483 0x142250c5ab00a1) (w 0xf8402844b38b62 0xfbe2bf83ee87c3 0x1421f9c57f07e5 0x164402843e987d2)) (q (w 0x8e611c8050896b 0x14225bc5ad00a1 0x8ec028423d847a 0x12e64cd80508477) (w 0x25ca283c57f1301 0x15fc4d745098afe 0x14964e280508a43 0x1422a1c9f500a1)))) (q (q (q (w 0x15fc53645499452 0x15ee48080508adb 0x1422c1ca3700a1 0x15fc553459190d6) (w 0x165e35980508b2b 0x13422ccc57f1421 0x147c02844d18afe 0x74e0e980508a3f)) (q (w 0x1422cdc57f1239 0x2bac0284327864e 0x16ae57480508b4b 0x1422d6c7b500a1) (w 0x15fc57745b19592 0x16fe56380508b67 0x1422e3c90900a1 0x2d0402845d39686))) (q (q (w 0x179e36180508baf 0x16e2304c57f1095 0x27a402845b98afe 0x187e55480508c33) (w 0x257a310cad500a1 0x2d8c02846318afe 0x195e49380508c9b 0x142333cadf00a1)) (q (w 0x1194028466f96a6 0x19ce3b5805088cb 0x1421a1c34300a1 0xd1c028467d96b6) (w 0x1a265108050868f 0x142351cbc100a1 0x2ec402846a791f6 0x1ace5ee80508d53))))) (q (q (q (w 0x90a35bc57f1569 0x15fc60b42438afe 0x145628a80508d73 0x18022aac57f0aa9) (w 0xc9402846018afe 0x10562bf8414864b 0x142280c57f0a01 0x16c02840a98152)) (q (w 0x126024805080b7 0x142361cbfd00a1 0x37c028468b8d16 0x1b2e457805081bf) (w 0x1420cfc19f00a1 0x15fc55246cd936a 0x1ba661b80508daf 0x14237dcbc300a1))) (q (q (w 0x243c028440f881e 0x1be637c80508e3f 0x142392c8e300a1 0x2b340284727921a) (w 0x38607080508e57 0x142264c57f0991 0x4fc02840d181a2 0x1cc62bf8986827f)) (q (w 0x23020e1c57f0385 0xab402847358afe 0x1d0e2bf8a96855b 0x2323b2c8f300a1) (w 0x15fc139408d8afe 0x19462bf865084e7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,7342772080645354432000200985559082),(7,657604719695413264),(8,83568990887960),(9,24846642993039092099235815724867576661325478240270),(11,1382802750310584181911351040286974821047517218),(12,596749970051835241733584781457),(13,109962371203209),(15,1035927981531652239),(18,7302553858654304753029742290657352),(19,14362820694),(21,126456119214201),(23,136901748514995),(26,10200817688),(28,940931153109909574209830871072),(31,1080943079433035808),(36,846779546564911218),(40,1982578),(42,131955758129241),(45,995415378846400626),(46,14362787926),(47,544755278406032920444406988938),(49,1117019163707261062),(51,12322888955985366491143),(58,6494042137350181625991),(65,113809252540462),(67,1139531114798727325),(68,74962293209714411527602344),(69,9335043406478376927403),(70,1103501769634365555),(71,4219236424356049666835867795292294),(73,614073271218696279717879414816),(74,11585037196439035723823),(79,916177787583101432530488442964),(80,103916131229862),(84,124255217016946),(85,121510397894811),(86,1089987120515678387),(87,544979538531262481),(89,1117024664419754118),(94,1540279456911474758),(95,5906292806),(98,193519952724000),(102,420),(104,102816619053134),(105,96218006134923),(107,193520221224992),(111,9187537010630480781426),(112,132503701987442),(115,16617216154326368677114264514489237537),(122,9335174026812032729202),(123,12765664863547799822362),(133,10201727009),(134,25942769225122153660669548427196984680334556897306),(135,66524144861216),(137,1558296054712647754),(138,6369300612288459218998474782474287),(139,9335079442422691332250),(140,15052993573043837698114),(141,25841274978329),(143,193520221159456),(144,846820508149536170097108516951),(150,85772108693537),(153,118207164792865),(159,9187564043223428407410),(161,80273610948643),(166,828762948495360138),(167,94018043199622),(168,98416089710726),(169,124804368777350),(170,1017933926738837618),(171,14905419600110310195234),(172,92918531571846),(173,95117554827398),(174,99515601338502),(181,194621209362531),(184,109411771653779054783848495),(185,13208413748962376736809),(188,3724364661106981355772536688495589173554855969),(189,788223404620783751),(190,1121499123834757255),(192,1585317102519705677),(193,9150548929847785488473),(194,1040432681274458250),(195,1585335794216992797),(196,1035923583082487942),(197,5111635216467800335646038409986182),(198,68724845707293),(200,1612345298024603689),(201,1139547610761617589),(204,31737992514565309171515449),(205,50031738830877),(206,15705358563),(207,76473745650164368942637170),(208,11807051246232075108384),(210,1139547611231617193),(214,2547993),(217,124258908258418),(219,13355924648406880313355),(220,52174531574135881641439197620817240110),(223,481918149437308975),(225,9187460449436949430387),(226,9335110971468977643692),(227,1053937981860438154),(228,1053944579064422538),(230,76473450448206100000374941),(232,1896078671618916402),(233,9003029041347177382002),(235,12214255649),(238,842269349062525062),(240,12618523262569463603279),(243,1396182408629633049),(244,1540297598853234713),(245,188022394642502),(250,12765664863547799822410),(254,131953945960582),(262,247603725700719154157431570448),(264,702640715096104976),(267,131953543487662),(268,255045874595977980374298140678),(269,4026925088),(274,109416530913750071848165423),(277,6107562013),(278,11289668611578937106450),(279,109412029908202684592807978),(280,188022327394329),(281,76473745663672971687288988),(282,102816485367922),(284,102816619585650),(285,100617327632498),(286,102816350888050),(287,427411269541433626037819477481425268195334),(288,819754100241612915),(289,569508639911113083534869594227),(290,9335043359741346840601),(293,56630755123279),(294,4612208486017848016928),(295,1135020366264647741),(296,14020966716625668972576),(302,1139547611231650008),(303,9187523502580377649304),(304,8633923006042299809964),(305,123314123359377918959812633),(312,465521978879489530049099808910),(313,9334894774494520754291),(314,1139547610493149365),(315,1139547609620979900),(322,544999883388977184),(325,2535548808413805732673688350990362),(326,102814740168737),(331,188022394642514),(334,1085447783807238250),(337,481935743771074586),(339,63228026224727),(342,846779546564870258),(343,97863179329587),(344,14429683745),(356,11585118260682304167978),(357,14020088509751536082989),(364,2515266397298923014271456770277404),(365,1139547609016713330),(378,4026990640),(383,2028466290842674116885172300431366),(386,14794739153262386675778),(389,9298280541962477576307),(396,4243215057748501389391),(397,13208337187768711700553),(400,19109822912281631034617071769791774734),(402,1017933924591100018),(403,8080646800015688802418),(404,76473745663674068514472104),(405,1504245711217672206),(406,1585333595462623264),(407,5132066197918740406717715165331656),(409,8043708243432174190624),(411,486447589735653418),(412,14315123812294747291714),(415,2089335804690325438256082176983073),(416,6174736409),(417,986406529921523826),(418,414379548256632864),(419,1049459124130619506),(421,6174736416),(422,11806479189566281744401),(423,9187577548526832779416),(424,916146356987535491015058538524),(430,76473745663678469111472334),(432,454634856505781752285016908601761049657410),(436,139102986346675),(441,1121499123901980838),(442,1139543211641364653),(445,968360241749172248),(449,120408268603531),(450,32438814507037),(451,1630361895557636173),(452,3691397158),(453,15503638582),(454,16644431992),(462,1245217),(464,4612231017210795745367),(465,563016481593032760),(466,3758546994),(467,66528238829624),(475,69520835506133846053937167),(477,8486430074260350001227),(478,1026937277300465809),(480,8486466123397394456592),(486,626472924476817991813362712760),(487,1080977169930641423),(491,48383813427217),(492,113809990828177),(493,282280555386464868729455443995),(495,9187573049875075080398),(496,120410819158130),(497,120410953375858),(498,990912328974688403),(499,416),(500,120410684416114),(501,123616354638624696366809105),(503,963886882650996851),(504,981901281160478835),(505,981902380672106611),(506,134155586650226),(507,626472924476817994562544238760),(510,428),(511,68725382774813),(517,71335257478441286274261039),(518,76473192153242926384005267),(519,1139547610090717298),(521,424),(522,9335169526510470668403),(524,134155586912370),(525,481917599077490714),(526,66526627987481),(527,100954161410918086504693774),(528,5906235424),(530,68723436568618),(538,134154512908402),(539,68725382709277),(541,102265051390013),(545,1026940026482163865),(546,842271545871089778),(547,139102919409821),(551,136354006221005),(553,517972787932479526),(559,63779392733266),(560,3691380761),(561,827014676003959742973000204302),(562,76473745632148873740353650),(581,2515266406971510306941989988876316),(582,1139536064883155144),(583,58830449360938),(587,1139544310683238557),(589,264946674421302480245042307086),(591,563016481593065532),(592,139104933027954),(594,68727262109756),(595,871585959134056323021737222176),(596,27808651491857247890653213),(597,100615716085788),(598,12765628834750780792858),(599,34760565381070958293868591),(601,139104664330354),(602,134704335839346),(603,136905641074802),(604,986406529451376754),(605,517972787932512298),(606,26391433527334),(607,463901001410535438),(608,12282052694),(611,1116994974383554617),(612,8670811987839701573747),(613,76473192009125538680750227),(614,7870322672225898957079418149060642),(615,842257252689756246),(616,9335110967619747274867),(617,1859759),(628,255041945181199821217651351566),(629,31738066224962816346259490),(631,4612167936026800947247),(635,32989308600346),(636,1080990366620311591),(640,66195625441946407068024947),(641,52174511276858908223245567086349860904),(642,113652309244507546731610184),(643,1103499570611110003),(644,1117027412326383731),(646,1121524965713928361),(647,76473192009122789901680778),(650,626472923849565622568469332082),(651,1080992019110232232),(652,1117020816129196200),(653,15705333967),(655,626472924403031014418811519090),(656,9298280537014675341427),(657,32342566095827116572925966),(658,1017933926604423282),(662,11807033199947459985440),(663,12322888959833724805134),(664,463901001343385614),(666,130305953980587),(669,8670992143371883397274),(670,3959816221),(672,34712057819312087065533747433496526225899220492322),(673,8670811988389457387634),(674,517946946456313882),(675,1639378441399271468),(676,1139547610761887858),(682,8080637777418975797363),(683,626469297367214153663883133102),(684,9335151511563211866284),(685,14831714336),(694,9335169523761758765171),(698,1139535512979595432),(699,31738066224962816346284066),(701,124259646742642),(704,9335151504415446753448),(705,124259109585010),(710,66527433523256),(711,68725382578205),(712,986407080079966322),(713,1080949682677186648),(714,579422437386274564424498511987),(715,76473745596115128784969842),(716,8117553798412569755763),(717,9335169526510537777267),(722,68312389450507019835555954),(723,75264524628593670587252920),(724,921139219441970303187357696050),(725,1017933926738862194),(726,9335174021861613166706),(727,1612345298226266150),(728,1121520564580032626),(729,6899902034917157068915),(732,9335169526508390031475),(733,134698295296056),(734,827014676889565655717609332750),(735,846779544618819698),(738,9298122869241979469856),(739,1139547610090455154),(745,986407080079450226),(747,1099002568590942322),(752,1247046469598402444111371694857564723497525701960879218163743306932296),(753,11437526317883374059567),(755,76472970792321186748522610),(758,14429872266),(759,30789479956497),(760,463918595744325646),(761,16107307041),(766,1139544860908814445),(767,981868287690743863),(768,103371644007129452095668311),(769,14351864145614343323654),(770,37480722140563735033741346),(771,14315123789751604543522),(772,1135043460908097651),(773,9187564044322335940742),(774,15089887040847405711394),(775,3449143),(776,117659959230603),(777,8080583716077814079520),(778,3547451),(779,66528238821432),(780,1099002566443196530),(783,842274297670320242),(784,1139547610761625714),(785,3186971),(786,3318043),(787,1139531116342124698),(788,3514653),(789,503638508511097500995821946896978467684418),(790,188022327492633),(791,14794739135668052885538),(792,9335169523759611019379),(793,3187043),(794,9335043359741414146080),(795,1121521666105204940),(796,2213825487468602114080),(797,3394610785512663367712),(798,1425454),(799,9298086840444423700512),(800,3547439),(801,76473745632148873740386504),(802,8634062628076712738963),(804,15052993573043099418649),(805,1072111691360620170398830813226),(806,1139547610493157490),(807,4612208486015968870432),(808,8080637785666051260531),(809,16980418780),(810,3547447),(811,1121511768487010418),(812,1892398),(813,1135043460169924701),(814,14020088512500852293692),(815,106394770266968804477763616),(816,11437526324480443850790),(818,11806461172968749006865),(819,8338874179505261527154),(820,1585399020431048792),(822,3547457),(823,986406527370879090),(824,1135033560404377661),(825,1049459124130234482),(826,14942313105852063088706),(827,80273610948709),(828,1035908187906162790),(829,15052993570294320398402),(830,9003065053099081228402),(831,136901546647641),(832,16107405345),(833,1589814654229102662),(834,3481935),(835,3514703),(836,1121520564311597170),(837,571997215002210520882378014834),(838,1116994972370288697),(840,3383639),(841,3449175),(842,3514711),(844,3383643),(845,3416411),(846,3514715),(847,353),(848,66526628208720),(849,1139547609687883890),(851,1139547609419415666),(852,8338910223695174844530),(853,3514721),(854,131951194357894),(856,702641815480746012),(857,9335174026812368273522),(858,3449191),(859,6936818044912748806259),(860,6973707030560253460595),(863,129205167079563),(864,3416427),(865,9335174026808475754610),(866,3481963),(867,950361788171845811),(868,8634058074443668545626),(869,70729060313450380912541810),(870,842273747041992818),(873,1116972981198831736),(874,11585073225236054728730),(875,579422134970316159343226077299),(876,3449203),(877,12322888959833657188366),(878,87971467477131),(880,1121530463137489065),(882,1053922586415644778),(884,68916815462319288170643570),(885,427413596380028176164827685574127175155752),(886,94018982756491),(887,136355885326525),(888,121510666248348),(890,9298212975317508284491),(891,788223402808057895),(892,76473745596118976941195378),(893,76473745587107379573063794),(894,517964540790104090),(895,7674696810111240904840),(896,1080966172868272179),(897,52176945458194211648724393209652174875),(898,131956228169884),(901,136355549462585),(902,297140974714950986839901093940),(906,1139547611231649965),(911,1139547610493419634),(914,76473745596106880232661106),(915,1058472920119394418),(916,684627416971264024),(917,846779546565034098),(920,9298280537012527595635),(922,7505070978810781986970028349177906),(929,6899902032168378056819),(933,1441184320109936669),(934,1121521666105114777),(940,75264635318065312367788238),(946,15369388146),(950,1139544862318362829),(954,837749804301860922),(955,75264635367604908268863694),(957,927821796849270862),(959,11806479223651947700256),(960,1139543211641249949),(961,981864992377716826),(963,2454431560583041301546289728946210),(965,963870386017157263),(967,3394556734618204373009),(969,9298001285247925452954),(971,1135026966689980494),(973,8633918497494601515146),(975,1135006073687965820),(977,614091709883496945490031198354),(979,1711436585662906427),(980,138550948626493),(982,9335079424828693086347),(983,747786514375157185341655736334),(984,12618036865563303231567),(989,1666464917665529957),(993,139100771664029),(1005,963872582959571002),(1015,12618090917005437362255),(1017,14026506272),(1019,30789479899153),(1034,1695790),(1035,139100771729565),(1078,1504246261309063238),(1079,76473745668182069678473425),(1080,1117019161626460249),(1081,1080990368231252039),(1082,136355549216857),(1083,12617998483),(1084,131955220938833),(1085,3449209),(1086,120407060586638),(1087,3837386685927263756335),(1088,63225878478903),(1090,235851083300934),(1091,311),(1092,63779392602162),(1093,335),(1094,32988503212049),(1095,96218006110347),(1096,170427993604121),(1097,1010265462141132818458998226976),(1098,3481959),(1099,14362001441),(1100,120960977592459),(1101,11142297321521979711530),(1102,927827290380279867),(1103,131956026343517),(1104,9298145413631751454874),(1105,131951864815675),(1106,9335151499467107565724),(1107,136351656902713),(1108,11142315338119512449038),(1110,75264635376617605148655798),(1112,8634004010904221769771),(1113,856730678146176996341057290266),(1116,8634112156672665083962),(1117,1585335794418778144),(1118,113811198836890),(1119,963850593868234838),(1121,2892097),(1122,14563377184),(1123,481918149437284378),(1124,1080959577744670752),(1125,12684034080),(1126,3416379),(1127,359),(1128,1134987379708313724),(1129,837755852756664378),(1130,3481903),(1131,14429536280),(1132,136905572950073),(1133,3383607),(1134,120407261823115),(1135,57181517660198),(1136,819735405792378934),(1138,684626314170916880),(1139,9335079442422691348680),(1140,1117010367546597430),(1141,47834058006560),(1142,3416445),(1143,113810192179339),(1144,113812004143243),(1146,963869287847886934),(1147,14315123807345938333762),(1148,16980418748),(1150,3758546982),(1151,2892079),(1153,9298140883638609731611),(1154,102814740168794),(1155,9335174029561348718773),(1157,2892111),(1160,986372986695770144),(1161,8486484121853924925523),(1162,76473745663674070930456748),(1163,8855491117547405303850),(1164,1035930179346415677),(1167,1135035759427665981),(1168,125906430140503),(1169,11807033231835310555168),(1170,16711983288),(1172,56826413126651923451830359),(1173,7302553858654304744000000899833896),(1174,1441182670238515217),(1175,8634062630277010899082),(1177,136349106503713),(1178,4612208486565456117789),(1179,66524480462880),(1180,1974318),(1181,120409141239978),(1182,702645112874147868),(1183,3800277003555106455577),(1184,13872496542212319518776),(1185,119305400483869),(1186,11142315338119445266446),(1187,1117021357562339383),(1188,12012945463),(1189,3800385095994014294027),(1190,1558361475721683018),(1191,136349642858551),(1192,9150639005139001606187),(1193,8634112154473641828406),(1194,837768498281513018),(1195,120409074057386),(1196,66526292607008),(1197,91277847448039477437923375),(1198,120960977617083),(1200,1396172513092231215),(1201,1932087675817869326),(1202,1121499123901980807),(1203,13208332681418425950255),(1204,213862662881379),(1206,136903694680169),(1207,1121528812863414441),(1208,11437499272096421175334),(1210,176475374805042),(1211,96722773211589328304013344),(1212,9335151500564874297500),(1213,8966135553199758074039),(1214,1441218403963764753),(1215,995415378779332754),(1217,1085495068377850032),(1218,1441182120080048145),(1220,139104597278893),(1221,59485386955573298366970991795922845730),(1222,5030639288877096410457339300364434),(1223,100067302817846),(1224,138548934844507),(1225,1116979029653635192),(1226,626468388938715869480406302854),(1227,131951059410991),(1228,12215246902),(1231,120410617782426),(1232,113259361976353),(1233,8892393620597372199057),(1234,119856431841313),(1235,9187577558973267247304),(1237,2028404386284037923462673126735878),(1238,1558314196654440474),(1240,87971266175115),(1243,1085497268139327537),(1244,139104060383445),(1247,1103503417425625244),(1249,981886983817895994),(1257,481935743771099215),(1258,68725584314442),(1259,68725584363552),(1260,8634067138824709456076),(1261,1441220603993653277),(1262,120409141239986),(1263,1540294300586934359),(1267,932356183070220359),(1269,113812004118673),(1270,120407261945998),(1275,1585333594590093344),(1277,10738679823),(1278,128652524994593),(1281,128653061865505),(1285,136351656386614),(1287,1121530462130856089),(1289,8486475169637500305608),(1291,8486331036855090659496),(1295,6174670880),(1302,9335151509361906786461),(1303,1117012019029639368),(1305,1121530461929537689),(1306,1058466323049701515),(1308,138554572505149),(1309,9335151511563212128460),(1311,15089999657227509891106),(1312,16617114724944771795730637837180223498),(1313,15235211402),(1315,14631510227),(1317,1053937981860438159),(1318,123616539322239865447612450),(1321,1540279456911450119),(1323,6936818045462168944774),(1327,120960977551547),(1328,96217066496033),(1329,6973711533054328791094),(1333,194067829284889),(1337,1974499),(1338,1441220608355901472),(1339,14315123789751940145186),(1340,1441184319908610073),(1341,1139536064882999453),(1346,14905419600110645796898),(1347,13355929156955920621615),(1349,102816485294234),(1350,1085497268138287153),(1352,120960977182803),(1353,1441220604195176480),(1354,819754099772031030),(1358,1441220604195110944),(1359,103367400792108542938767439),(1360,12282323082),(1367,1139547609687875765),(1368,981904030141407378),(1372,138553096110173),(1374,1139539913106366621),(1378,842273196279382070),(1383,1950085030084952078),(1384,1135011021960085660),(1388,842273747042099354),(1390,12013617286),(1393,1139513522210095274),(1398,8634062628074497925258),(1400,128657558978707),(1401,108202661326189092844003375),(1403,247724370334842905),(1404,119861196963930),(1405,12322888959833657434129),(1407,1117024663412375584),(1408,136349643120727),(1409,136353804386393),(1410,68723436552224),(1412,963883580156223566),(1414,8597218685024632193230),(1417,3800425643785433907217),(1420,100065826914358),(1421,119311374590104),(1422,10268786742),(1423,120406858768467),(1424,13208386729564038815782),(1425,1116971878398484496),(1426,1135020365459718225),(1429,9298194954321929101383),(1430,119857237147681),(1433,13355924648408021327914),(1434,128103306305670),(1437,8412557571359201657000),(1439,9150404784419448447030),(1447,1396179110363332663),(1452,6641602578040793268257),(1454,1026919682631098536),(1456,8486430115490425069607),(1459,8633913996085943459883),(1461,8043483057952845250653),(1462,5756041755717075517473),(1463,68915413320611903751454753),(1464,1035926881885814886),(1465,9150620988537844391975),(1468,1396148323769171987),(1475,413),(1477,14942425704639981224002),(1478,175929981108249),(1479,11878727712),(1481,103366643679389),(1483,15053106169082238533698),(1485,6863017558368784269427),(1486,3758489632),(1491,96218006110353),(1493,1914089222441812010),(1494,10537279627),(1500,432),(1501,4026990624),(1502,32989040082969),(1508,1085492868750647441),(1510,8892357563211104788625),(1512,15369650290),(1513,15906685155),(1514,110025605586145804856688682),(1517,1116992772810154000),(1519,96723215973965194959642656),(1521,15052993575241854238749),(1522,123616354679154344234074141),(1523,136904768684089),(1526,206716307021912),(1527,842257802512646278),(1528,10470228001),(1530,11807051246232075173920),(1536,10470162465),(1538,1612413468081176614),(1539,1121529912375025817),(1540,108202698242195238399959087),(1541,1693419987324821559),(1542,13208332681419566997542),(1544,1117005969499996217),(1545,9150404814659709632569),(1546,123616354661145993307029538),(1548,1121530463137374361),(1551,131953476337832),(1552,113260167282721),(1553,72538648572195291275821096),(1556,122407096840672632358789126),(1558,1026919682966642856),(1559,108203104088588605979025455),(1561,9150639005135377129515),(1562,8633724777281158995984),(1565,1080992565912002603),(1567,76473745668169972097417368),(1568,16107372577),(1571,1116994972370542650),(1574,1135043456009175133),(1577,138554572505181),(1578,1135024764043100249),(1580,1035911484024758359),(1581,131951865561121),(1585,9298212957725321977899),(1588,131955757875289),(1589,963872585039945786),(1590,963856092365529116),(1591,120407261847691),(1592,9150512881256066572303),(1593,1085497266528452713),(1594,109412029908191688335450154),(1600,8486484144393913065499),(1601,842273747645841542),(1605,136355549724761),(1606,1117010367815032890),(1607,1117012562409136157),(1609,102264782405665),(1610,16107626520),(1614,139100771582109),(1617,102814740168732),(1623,1116995522328051832),(1624,136353804640345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14238ac71500a1 0x245402843298652 0xfde1fb80508ed7 0x1420d2c1a500a1) (w 0xf340284497892e 0x1dc63d18050879b 0x1423cac57f0f75 0x15fc056425d84ba)) (q (w 0x15fe4568050815b 0x142119c23300a1 0x25ec02843df87be 0x1eae4c680508f47) (w 0x1421aec35d00a1 0x228c3f34051980e 0x16fc0ee82b88f67 0xa8e23f82a28f6b))) (q (q (w 0x2b1414081291775 0xafc65180cb11ae 0x54415a80c901fe 0x3fc06480fb03ba) (w 0x1ede1f1892e88ff 0x30c064847f17dd 0x1f4606588e08f77 0x80410d47e98186)) (q (w 0x1f3a406c1270ff7 0x5b4066860f04de 0x1ec2b1880d03fe 0xafc15e821d111e) (w 0x1eec06581c10572 0xebc08f41ff88fe 0xcde19b87c088ff 0x1eee20984c51755)))) (q (q (q (w 0x1f32406c6411771 0x6743444337866e 0x114c3af413f827e 0x114c3f1481f8ec2) (w 0x6b406a482f8fca 0x25412a888881ab 0x6b65dc86150446 0x1f943f18c2f0f79)) (q (w 0x210e23a834a9083 0xd2a008c1350021 0xa04440484b9386 0x106a428c7410f9e) (w 0x16ec21a48598452 0x217e45383a28b77 0x210a432c5690c79 0x1d3c09788438856))) (q (q (w 0x21ae4a1874e90cf 0xf9412085570bf5 0x1f2431b84d1155e 0x13462a887ce87cb) (w 0x86c1d789b70f9d 0x13442fa85d10842 0x18dc21583e5057e 0x11f41a543e58f92)) (q (w 0x219c21583e50f8a 0x1124396812b03fe 0x163c3ea43e58e9e 0x1124396812b07ca) (w 0x1f02095c42b0e9e 0x229c31a43e58ad6 0x1f4c21587c90886 0xc1c1868a2e89a3))))) (q (q (q (q (w 0x21ac3ea84d10aaf 0x1d3c433812b025e 0x1f3c20a87c48257 0x18120cdc7bd0336) (w 0x46c3dd82870406 0x157c3e58bbb0a7a 0xde43de82c50ede 0x18f45b3812f0f9a)) (q (w 0x66c224872d0f9e 0x4ac5b387d50e9e 0x15743e7419b8c7a 0x66e4cc819b082b) (w 0x229c268c12f1775 0xb143e486370886 0x4ae09587bd0e9e 0x1d3c215812f0b1d))) (q (q (w 0x1652095c12b0336 0x15742b089d90806 0x1f1423a812b089e 0x920cdc74f08fa) (w 0x1ad42af87cb12a6 0x4ac02e87c7019a 0x1aec3e085c10f9e 0x15843e083b30cea)) (q (w 0x120c24387bf0f8e 0x3143e7819b0aba 0x4bc34f874f0856 0x4bc1a540258e9e) (w 0x94215874f0257 0x11b42018598804b 0x10ac42f87d28337 0xb0c5268b9c88db)))) (q (q (q (w 0x168c14285c30cf6 0xe6c29542858b42 0x13fc31e84ed16ce 0x1f2c2b187cd12a6) (w 0x1f3c2af855d0afa 0x104c36280cd0d6a 0xe6e2158421075e 0x10622cacbad1639)) (q (w 0x1a424d4419878e 0x166623d8a1e8937 0x46417c898517c9 0x21143cc87670e42) (w 0xd2c33184310ffa 0x1faa2d0cc01170e 0x43c3b383851276 0x84c61681e31802))) (q (q (w 0x59c0af81650402 0x81c27445c3892a 0x1c8463883b50cf7 0x13fc43f469f901e) (w 0x203c34f83c50afa 0x99402e87b910a6 0x154c2af85630ac2 0xebc63984f08d3f)) (q (w 0xc7406686a10d6a 0x158c31e817708ea 0x30841a547b98aa6 0x4ac3af485f8862) (w 0x1a7c218885f0f72 0x1742e185610abe 0x123424a847504ca 0x25d4296412b82ce)))))) (q (q (q (q (q (w 0x30b449d452d929e 0x2942be86ef0cce 0xd1c1a185d702aa 0x1234539812b07c6) (w 0x59c0af816504ca 0x2a4237412b8aa6 0xa0c1d340a98cce 0xd1e132805d0862)) (q (w 0xbdc266806d0c05 0x25144a58b79025e 0x203c4298b730fd6 0x21143cc876710b6) (w 0x190433682650ffa 0x18f41a38bb90caa 0x29cc05483e30ac6 0xafc3c085610aba))) (q (q (w 0x9941ba89890b3a 0x157c2a9812b0bf6 0x1444437857c8153 0x188424881e30c86) (w 0x59c05487150942 0x9ec4bb40a98aa6 0x15f461681e50bba 0x57c0b28a1f075e)) (q (w 0x2ee4336851102ce 0x15f45f38b8e8257 0x12320f2c5110aa6 0x154c0b384750256) (w 0x4ac21580d68257 0x4ae5c386a508ea 0x4aa1a3c3c51345 0x123428883471802)))) (q (q (q (w 0x4ae24a855302ce 0x162407183c7022d 0x18f442082290a8a 0x99427f85110ac6) (w 0x1b6435a859d02ce 0x26242af855d019a 0xdd42a985fb057e 0x102a1e2c0a90256)) (q (w 0x162611482f9037e 0x18f42c4888d0e21 0x15f45e485631802 0x15745dc866d078a) (w 0x262415f81e30b6a 0x4ac2fd878106ea 0x4ae054855302ce 0xf163a884c709a1))) (q (q (w 0x6fc4a885e31099 0x18541e28229054a 0x157431e8bb90caa 0xb8415f82650ac6) (w 0x2a409585b905ce 0x1f6c1d340a98abe 0x4ae1d282290fd6 0x16e42b682e70de1)) (q (w 0x1d9a1e2c3090aa6 0x11d435044d1825e 0x84c04483af1312 0x57c5168c0109a2) (w 0x1674132805d0aa6 0x4ae05483c50256 0x18c21e2c2e70b71 0x4ac2b6c16505c2))))) (q (q (q (q (w 0x185c02e412b8aa6 0x9942a985f70b3a 0x2e4c0e445899266 0x15e02b81ed175a) (w 0x127437883c30111 0x154c2b180568393 0x84c0e482130aba 0x2a42fd85f70966)) (q (w 0x4ac2c4815f0aa6 0xb40444057824e 0x78c0af80190dfe 0x1dc405284348033) (w 0x2f2425985f5080a 0xb841738c010032 0x59c132812b00ae 0xac200cc1270aa6))) (q (q (w 0x158402d402d85ce 0xb42a985b90bf6 0x134200cc0a90032 0x1bb40f6402d8506) (w 0x154c109807100a6 0x14c09b8bda80a7 0x253c05a80b102b6 0x15e13281270032)) (q (w 0x15c00c82e70059 0xb609787508033 0x1d7c073833f02f1 0x4bc3a4875b0ea6) (w 0xd7423a805d165a 0x104c34282650e2a 0x6fc38140579842 0x15c11485450aba)))) (q (q (q (w 0x18f45dc8615005a 0x2a42a985610ac6 0xb84173855f057e 0x2d40ad40578032) (w 0x2fc409380530162 0xd1a029c0571802 0x29ec3c040e78a22 0x4ae2a9816701ce)) (q (w 0xf440bcc0b900b9 0x14442ea859d1112 0x1e0424c8a7b0e9a 0x4d401a87110452) (w 0x18840b38265026e 0x26940938c9d0aa6 0x2a402980570256 0x79453d40198032))) (q (q (w 0x14e3c0801902ce 0x6402983af0ab5 0x1e0423a88c50f02 0xf4444440538032) (w 0x1fac4ad885280af 0x72602983c48257 0x2e3c27f847f0af9 0x21ec35282830b96)) (q (w 0x11d400c80cd170e 0xb9c2fb859d0bf6 0x302402e41e38aa6 0xd1c407805b09fe) (w 0xb620f2c2650ac2 0x81c4c2827d12b6 0x7945ef8721125a 0x33433686410d6a))))))) (q (q (q (q (q (q (w 0x216c42981cd1772 0x18f40f188450f32 0x59c13285df0ac6 0x42400c80a90396) (w 0x7242fd849700a6 0x15742af82e70aa6 0x2564647876680a7 0xb142a241c9943e)) (q (w 0x1af449585a883c7 0x9fc317860d0dbe 0x7cc19041e584fa 0x158c3ec863d1666) (w 0xafc2fd84750ac2 0x1f740f28b9d1776 0x1f7c3eb87730fca 0x642a981cb0bbe))) (q (q (w 0x1b1406686d90d6a 0x262a0f6c0a90826 0x16bc0bb81f3840a 0x2e742b1863d02ee) (w 0xb9e06686b50396 0xb9c0f282670b5d 0x16742c381490442 0x177c0f682e10bee)) (q (w 0x1ad400c85530396 0x20220f6c0cd0db2 0xcbc58642e78ac2 0x102c28883218ba2) (w 0x24a40d5805d097a 0x5dc173839904e6 0x11d42ce85b50c7a 0xb842fd85f70ac6)))) (q (q (q (w 0x7b426288b91056 0x15742e0855304ca 0x131c46541ed8152 0x9ce2a985b90ada) (w 0x24a42be832100b9 0x1c642b080e71792 0x20a40b38b8f0bde 0x16d42ce85fb08ea)) (q (w 0x39e17085530bee 0x20a44e9891302f1 0xb9c2b0880685cf 0x18f407382810e7a) (w 0xb842fd856308ea 0x15740f687e3109a 0x642a9826504e6 0x78c3af40e78152))) (q (q (w 0x1b240f241e39902 0x3940a388250aba 0x1d2c36a82a50506 0x640e585df058a) (w 0x2ee430a866d0452 0x78c06686d90d6a 0x51e054805301ce 0xd420f6c4c50ec1)) (q (w 0x154c2fb859d0aba 0xa0c0f681e484e7 0x9cc15f8bbb0aba 0x78c0a387490eb6) (w 0x8a406686b50db2 0x640e585df01ce 0x20c2073c0a900a6 0x157c073414781ca))))) (q (q (q (q (w 0x51e0a3876681cf 0x29cc1a5842b0afd 0x1c5423a84a103c7 0x7b449b814683db) (w 0x14c00c80a904ca 0x2eea0a3c29f01ce 0x18f42ae88c7128e 0x51e0a380190ac6)) (q (w 0x11d4250829f03c5 0x6413281470e2a 0x1fec4c1414781ce 0x1bc42bd8519093a) (w 0xdd42638bba83c7 0x9942af8a7303c6 0x14c00c80a902be 0x1720a3c14701ce))) (q (q (w 0xb840f641e38b42 0x154c13281470c42 0x78a00cc0e70032 0x11d40e5856100b6) (w 0x84c132820106f2 0x104424e83910112 0x2a4378815f0bee 0xafc31080530bf6)) (q (w 0x6607385530032 0x14e2d280a502a9 0x110c31b80930fa5 0x175c2ce81d70856) (w 0x11d44cf819d0f92 0x242044c3e308de 0xed43e7870f179a 0x1a0c08f40938f92)))) (q (q (q (w 0x11c02181d70126 0x238418a83490f82 0x2242e98591064e 0xc4c23a83550686) (w 0x149423784b9133e 0x55411e85ab07c6 0x10e3e4819d00a6 0x22602983e312b9)) (q (w 0x1a2c4708a350085 0xf8c4cf86370ba6 0x1f240298155047a 0x2a608180528127) (w 0x8c27e84150085 0x1eaa021c6730042 0x24c02188e10cde 0x15ec0298155047a))) (q (q (w 0x1f3a021c0890152 0x1f3a021c04314e6 0x2a4414b40898ac2 0x11d401289d70f8a) (w 0x1a4c21581d70696 0x1f2431b805d019a 0x2a7c1e5848a8127 0x1efc3e387cb052e)) (q (w 0x10ac1d987cf0abe 0x1741c080250212 0x117a054c7c90c6e 0xc6a073c3cb0802) (w 0x2243e04147867a 0xd2c04980a903c7 0x1a4c21581d70842 0xb2c1164093819a)))))) (q (q (q (q (q (w 0x172412383d50f0e 0xe8c323845f0b0e 0x51c2458675167e 0x1f1c3e5895301ce) (w 0x9408487bf0ede 0x75c210834b0702 0x1b6435a887b0856 0x1f4c1f388ed019a)) (q (w 0x1aec28240a98f9a 0x2cfc2e4833d0cea 0x10ac3df87c70902 0x1422073c7d30702) (w 0x298c40b85f906d2 0x1720a3c475004a 0x1f244538443054e 0x7b63e2842b0126))) (q (q (w 0x16341d3833d0509 0x1efc3b787c703da 0x1ef43e984790842 0x24c4eb87d5028e) (w 0x1f140eb842b0696 0x163419e848a828f 0x1f1c23688a71282 0x21ec01281090f7e)) (q (w 0xd2c2108381019a 0x7b63e981d70856 0xe641f285670151 0x2a6049814708aa) (w 0xe2c3e581e108dd 0x110c02e80a90f82 0x10ac1a584750f92 0x3cc066869303ae)))) (q (q (q (w 0x24c0f68147004a 0x254a049c14708aa 0x2af40e240a98716 0xfe42c284c30152) (w 0x1efc3e3848b0802 0x9424c83790212 0xd2c3ea84550126 0x33436c81d70856)) (q (w 0x51c1d981e2828f 0x51e0eb842b0842 0x9424c859b0f9d 0x115c31541c58126) (w 0x123c1dc84770db2 0x254c210834b019a 0x1f340eb87bf0f8e 0x314485846283c3))) (q (q (w 0x15ac3e083b500d2 0x1e840eb8b6703c2 0x7862e08379082a 0xb9454a82150735) (w 0x1f3c3c085510bf6 0x24c012849903ae 0xe2c4a9848e83c7 0xd541b287cd16ce)) (q (w 0x1eea0f6c7a10126 0x14fc2a687cd16ce 0x7b42b583970f96 0x1641d781e30f82) (w 0x71421581e10e1e 0x9424c81470f8a 0x108404987a10faa 0x1f3a0a3c1d70856))))) (q (q (q (q (w 0x1f540a382e3039a 0xc3418380250f92 0x131407341478126 0xcf4182868f013e) (w 0x10843e9887b0b92 0x1b643df83790f8e 0x2cfc1a58481019a 0x105c0eb842b13ae)) (q (w 0x1f3204fc093089e 0x27e0a3809f082a 0x2a63e7855d0151 0x1f341c585e10f95) (w 0x1b6435a809f0b82 0x2a41f386c1019a 0xc143478b8b0d76 0x275c04487c10766))) (q (q (w 0xd2c24087c70842 0xde40a381d70856 0xe5a04fc7bf0126 0x16404f83670a96) (w 0x2243e083b50e1e 0x1f1423a83af0f9e 0x10ac4eb834b0842 0x51c049802503ae)) (q (w 0x2262ab844e80b3 0x4ec38783d7131d 0x224224872d0856 0x226012809300b2) (w 0x32404480d30fd1 0x2c62044c059004a 0x224228813901a6 0x24c1868307004a)))) (q (q (q (w 0x3fc2d9402580b2 0x22609b800e80b3 0xff2049c28305ed 0x17fc136409f910a) (w 0x22443a340a98f8a 0x4043ba40e78faa 0xa9c413414781fa 0x24c461832c838b)) (q (w 0x148421581c4839b 0x2dc426283a1108e 0x209c3cf84e10622 0x58c0b4816711ea) (w 0x71626f84e50c32 0xbd20f0c55f106d 0x9ec49041e384f6 0x1a4c0bb87b104d2))) (q (q (w 0x18f45b888050c1e 0x158c2af8561019a 0x8741e387c911ea 0x1d945e886190bae) (w 0x13940b184df02d2 0xe7c29841ed82ce 0x3e43a181ab0a56 0x904229826105d6)) (q (w 0x59c0b4826502ee 0x1b0441d84c50c7a 0x292c4f6421387ce 0x3e45dd82bd024e) (w 0x285c15f82eb04f6 0x59c0b4816304c2 0x10ac1a0873a81f3 0x1cc4290829508ea)))))))) (q (q (q (q (q (q (q (w 0x161c1e3860913b2 0x1f2407c821d0b16 0x131406686d90426 0x20ec5b888050c8a) (w 0x15742b1855f0ac2 0x7b42708311061e 0x3e60b4816702c6 0x139c07c80cb0389)) (q (w 0x3e42ae883a81f3 0x3e44b087c881f3 0x33430785630c7a 0x3e40f041c583c2) (w 0x71413d89251826 0x3e60b4816702c6 0x5a40b181e30485 0x1d9410e8424838b))) (q (q (w 0x13bc3e481c503c3 0x18f43f081b5058e 0x1f840da81e0838b 0x189408480ea83c3) (w 0xd6c0068a851142 0x88c0718355007a 0x231c24786c10136 0x78426283e7037e)) (q (w 0x2dc440281b5038a 0x15742af85611076 0x1f8416385630c7a 0x1354187879f01f2) (w 0x59c0b481630f0a 0xf9c360800c8137 0x2dc417484c5092a 0x157c2b088f90ca6)))) (q (q (q (w 0x26c0b3816302d2 0x18f42ae883b036a 0x20ea006c563053e 0x158c31e855d037e) (w 0x1d9447c821d057e 0x287a006c09b001a 0x138c270821b151a 0x4bc3298475057e)) (q (w 0x1f8447c82e30eba 0x3641f809b001a 0x130409a84330c25 0x14c458e88e10e52) (w 0x20c03e801d00ca 0x26c2b58b708137 0x25542b386e5036a 0x56c0ae8159057a))) (q (q (w 0x1f40418add029e 0x119c041c0a7003a 0x71c0b282408137 0x17a07cc7430f36) (w 0x2dca02fc30d080a 0xa5c474826f0862 0x2ee410e86950caa 0x18f40ce858307fa)) (q (w 0x15bc2b58567134e 0x7420b1c30900ba 0x1dd426280cd0452 0x23840b3c6e50cf2) (w 0x71620389a682d3 0x29c52383ed0612 0x49c634834a83a3 0x40444c812508ea))))) (q (q (q (q (w 0x2dc2b580b303a2 0x1ab4065807d018e 0x7862b080c7014e 0x1ab20f1c3c7013d) (w 0x1be20f6c0c9014e 0x39c00680a70386 0x2a413d88a713aa 0x1f3c27c83c704da)) (q (w 0x67440a80cd0c1e 0xdb41b7856b03c2 0x2a62b0835503da 0x1f5442a893f0e8d) (w 0x2444219874081cf 0xddc235856100ba 0x70e0f080a90c22 0x7b6186836307d9))) (q (q (w 0x2a40f685670385 0x57437440a9814e 0xdbc1f9815b02b2 0x2e405a80a706d6) (w 0x7220e1c00d0152 0x3455c84b10e4a 0x44c2ec88308427 0x1a7414b84310426)) (q (w 0x1741aa83fd0d2a 0xf1c092813901b2 0x101c1f98a4703c2 0xddc025807d07da) (w 0x29c05480b903da 0x81c00741138386 0x19403c87751152 0x15bc31e812512ae)))) (q (q (q (w 0x3c10383848427 0x255c1098775027a 0x1904235863d029e 0x2b742b786e51772) (w 0x2d4089836d0386 0x84a007c0a9014e 0x190400786b10272 0x53c56e86e51772)) (q (w 0x70c089836d08d6 0x3e05380a9016a 0x3c21387f30759 0x279c50f40a988ea) (w 0xf1c054805d013e 0x3c238847503c2 0x26e00784710136 0xfd40c184a111a1))) (q (q (w 0x2164210818d02aa 0x56c0ac815d0dca 0x2b7447081470d62 0x18f407980e3014e) (w 0xebc08181010ade 0x15ac2b3819d075a 0x78404d8123001e 0x2c0c12e85c48153)) (q (w 0xff434a82970856 0x269a089c3af078e 0x44c1f785070612 0x1a5414b842b1606) (w 0x32405a805d07fa 0x15841d6856b0152 0x3c0f080a7078e 0x26c07984690246)))))) (q (q (q (q (q (w 0x109c04f805c8137 0xf1c04d80a9862a 0x4e4069409b83c2 0x17418a81e28227) (w 0x1ab20aac1e1084e 0x20b20c1c0a70ac2 0x4e44cb80e708f6 0x2ae407783d90dba)) (q (w 0x39e31e807d143e 0x97443a80b91915 0x291c50f842108ea 0x15841d683af01ce) (w 0x5542b7856b00fa 0x6360f0809b001e 0x58e1f6840702c5 0x6340c180c90ac2))) (q (q (w 0x291c0f080a7078e 0x166446841838136 0x3242b780e715f2 0x28ec0f0856b07e6) (w 0xc3404685610ace 0x26c0c183f1080a 0x3e40b4408d814e 0xebc1d6812300fa)) (q (w 0xf1c2b58567011a 0x3c0aa856f03c2 0x26c0c183f30192 0x102402f400f814e) (w 0x48c0998b6f07de 0x56c007812700f2 0x34053815d02b2 0x236235812480bf)))) (q (q (q (w 0x1f4007812711b9 0x4cc0ac808e8137 0xe3c0f680b90192 0x4940258377060e) (w 0x3c09380a70756 0xc241f6404b8ace 0x29c21380230662 0x2b7409986a88047)) (q (w 0x15ac0ce800f00be 0x29c00e80790ace 0x12c01183ad00fa 0x48c04140238ad6) (w 0x12c05483ac8097 0x12e0f08023078e 0x8c02583ab0119 0x2db2011c00f024e))) (q (q (w 0x2b740b38583077a 0x15ac0ce81d7078e 0x159c08189ed0136 0x49c01183a9024a) (w 0x3405381e1001e 0xefc0e283bc8097 0x10ac581812d001a 0x3241e3805d052e)) (q (w 0xff434a804b016a 0x15842b581e113da 0x3c09380230752 0x17e158800e8097) (w 0x15841e383f302c5 0x3bc0088af880fb 0x291c03e80b900be 0x8c1d481250096))))) (q (q (q (q (w 0x29c0f0800f024e 0x2ee41db8ace801f 0x341894011897a 0x12e006848c8047) (w 0x1a005c00d0015 0x3431b4007801a 0x1f6006859680bf 0x1d32041c00d0a3d)) (q (w 0x34473408d801a 0x26e0068116811f 0x179a054c00d1675 0x3423240e7801a) (w 0x3e60068b5c81df 0x2f2208bc00d0d15 0x343744123801a 0x55600687ac8267))) (q (q (w 0xca20b1c00d0b4d 0x343b54167801a 0x60e00683f682d3 0x1244006c00d0799) (w 0x70e1488964831b 0xb1c54981b91539 0x5dc46784f28373 0xc0c17e85630f4a)) (q (w 0x7163fc855f0fea 0x78618082fd013d 0x7160e280cb0f7d 0x7160e281e10fe1) (w 0x128412e876d00bd 0x78e215803883c3 0x3e60e1817d01f1 0x23620f6c4a313b1)))) (q (q (q (w 0x16c0f042138b3a 0x5f60be800683c3 0x13aa03ac20f00e9 0x83e2e785cd0b46) (w 0x8b628a850d0c99 0x1812123c3a50f9d 0x1832139c1d9040a 0x2eec08d82030492)) (q (w 0xa042308263074a 0x1d2a142c1c5026a 0x4c449641298252 0xac65d688d08263) (w 0x1f3c430877f0fcd 0x198c49142e590c6 0x1ac30142e7970e 0x9b2174c1c500da))) (q (q (w 0x183c3e784f90e16 0x46c30642fd819a 0x1e4441e81c504c6 0x14b2180cc410e82) (w 0xa9c39587cf0d66 0x245c0788817043a 0x76c43187e70ec6 0xb0c10182d3039e)) (q (w 0xafc22a881d05aa 0x35413541cf98d2 0x3c402b872b0f9e 0x94c12a87630fce) (w 0xa1c16782c10492 0x207463481cf0602 0x5f202bc2bf0e82 0x74420740d58386))))))) (q (q (q (q (q (q (w 0x52c606878882fb 0x316440c4145828a 0x70e21880c48297 0x29020e7c4330189) (w 0x2a457141d1838a 0x41c3564007800e 0x1ecc5dd4105820a 0xbdc0ca8502820f)) (q (w 0x926336861505f2 0x167425087a710c5 0xfa407e846f08ea 0x94c56e843484a7) (w 0x2400283e711da 0x1eca129c7e707d2 0x1f3c17281cd0c4e 0x218419686af0cda))) (q (q (w 0xfa407e846f08ea 0x1a0412980c3103a 0x7361f480fd0c4e 0x2eec169c0b11881) (w 0x1c2c0e68863058e 0x1f3c12982650fce 0x14ec0d941cd8182 0x11cc0e68005088a)) (q (w 0x94e00480fd07d2 0x94c0ce856b125d 0x73422283e90366 0x73607e80050012) (w 0x2b72129cc690cd1 0xb9600282d58012 0x22a2180c00515b9 0xada181c857101a)))) (q (q (q (w 0x1d0207ec0fd05ca 0x2a8405887cf177a 0x3f415f800912ae 0x31a41eb40fd85a6) (w 0x3f2169c71d0e82 0x131442b40fd85ca 0x2c4060885085cb 0x3f60e680fd0fce)) (q (w 0x9b41ab842d0331 0x13e420f8c090496 0x1a1c405883d109e 0x183c209889507fa) (w 0x7360e287cf019a 0xc1644f8c5b01ad 0x4c2184c13b174d 0xa0409441318502))) (q (q (w 0x2c43a087630253 0x2052186cb870cc6 0x1d8c1ec871d0262 0xc12094c7410252) (w 0x2c4094413198d2 0x1f3c5c386630146 0x76c2a340a38182 0x5c436789ad09ee)) (q (w 0x30ec33a82ff01d2 0xc5c18f81d110ae 0x277c0c087270792 0x31a40e6862d0462) (w 0xa7c3a0883d0f22 0x1a545c386a51016 0x104c36283fd0d3a 0x18f40e28265103a))))) (q (q (q (q (w 0x2e9c05380a500ca 0x3b40518099024a 0x2c406180fd105a 0x202c05880c305a6) (w 0xfac13140998146 0x1c74230898514f2 0x198c04c81270276 0x1d0441e8791170e)) (q (w 0x202c07e882d0162 0x1f3a04cc1c50146 0x1f3c18680990182 0x205c44f40998182) (w 0x31044eb834b10c6 0x1f9c07e882d046e 0x2c40618c690132 0x218c62089d68147))) (q (q (w 0x29ac09840e9902e 0x11142df82bf01d2 0x31a405187cf054e 0x2400280c3103a) (w 0x2c43a080fd105a 0x26604c87e701f6 0x122a051c17703cd 0x71433a40e9838a)) (q (w 0x4a60e288f681db 0x20b8c1c50c05 0x7143864001838a 0x7360e283608303) (w 0x2e2a0e8c1c50f0d 0x7145cb41db838a 0x8c60e289aa83cf 0x150211bc1c517c5)))) (q (q (q (w 0x7146144263838a 0xb4e0e28648853f 0x43208cc1c50231 0x714449410d838a) (w 0x6660e2819885ff 0x5a145c1c50515 0x71411f4017838a 0x7160e28338847f)) (q (w 0x1f3c31e84f911f9 0x57c14d85da860b 0x1c7c08b8ad10822 0x1074430830500be) (w 0x1d0415f81110502 0x4944ab893b1516 0x19cc4cf81ff0172 0x11bc23a8473008e))) (q (q (w 0x19bc36687cf07c6 0x32408280fd0d5a 0x45e0ff863c820b 0x10a40d983151809) (w 0x1d041378449043a 0xa04385860f0d6a 0x18f418284f9019a 0x1f3c007884f0ade)) (q (w 0xc362b5839901a2 0x20f414280b90e81 0x1f3c082882d0f22 0xc3440581ff0c7a) (w 0x13640cc41058196 0x12628080488333 0xdb4080800f08e5 0x1f943bf885a861b)))))) (q (q (q (q (q (w 0x11ba187c85d0f9a 0x5c4094431187c6 0x81c03481f68253 0xc564678b208627) (w 0x2c4a18dc27b1775 0x19ea18fc82318aa 0x40437a432180d2 0x49405888d10ad2)) (q (w 0xed4190863d016a 0x222c297886d00ca 0xc7c411831d076a 0x1da41158832864f) (w 0x13a194c3b50272 0x22841ca88d103ba 0x2c40818a5f016a 0x82c60a8118809f))) (q (q (w 0xd645dd84210412 0x1e74424885d070a 0x287a104c7ed076a 0x10bc21681cd06fa) (w 0x208c18e886d1092 0x1ea4104851d0842 0xd541948455009e 0x4e43b4831d10da)) (q (w 0xc7c19383210c7a 0x13e4458823076a 0xed402780650be1 0x2dc18f404f9046) (w 0x1062027c04f0faa 0xd7c0db41cd8b3a 0x225436c81e4836f 0x3345ce84c50586)))) (q (q (q (w 0x43c582821b0826 0x8263c8883d10ae 0x1aac14b8b1f01ad 0x82e331866b0d22) (w 0x18545a782ef0549 0x8a40668bb90c1e 0x5e00b87ba854b 0xa2e16b828b0435)) (q (w 0xc7e18e896307f9 0x7a63a0887303d1 0x2e72190c7010f9d 0x11d431a432784f6) (w 0xcbe09b87188653 0x2202198c0b90739 0x97219cc54505de 0xa143c1433f8892))) (q (q (w 0x19dc0ff863d0687 0x255a0ffc0c30286 0x7fc1bd43478bda 0x1dec06588e10172) (w 0x30c0a7834713d6 0x23f20ffcbad0192 0x19e446b81770502 0x15bc2b5863d068f)) (q (w 0x235a1a4c0c911c2 0x50c33b89ed0686 0xa7435641438186 0xa7633c8531036a) (w 0x1dd414e80650285 0x1ab20a1c0c30ef6 0x238431e81430abe 0x3240618bad0692))))) (q (q (q (q (w 0x9b20a1c0cb0276 0xa0423086550dee 0x2e403b837b1772 0x2eb4470814f0286) (w 0x7fc06580c90186 0x7fe2a685488287 0x2cd42ee81a304bd 0x2c45d686e48347)) (q (w 0x27f40978761016a 0xcd4062429d9406 0x12140f3811903d6 0xec01e848e818b) (w 0xf60dd863c8077 0x12a0ddc31d0295 0x12e12e871f0a16 0xaba0f3c2c71779))) (q (q (w 0x5dc579826f043a 0xabe194834a83d7 0x33434982a70241 0xca62db8c3e8243) (w 0x6e207ec0fd0d59 0xf9c4668b870cc6 0x2342a680ee8373 0x80c12440ef889a)) (q (w 0x2c140da8bb9066b 0x2fb44224343858e 0x1f043bf88108693 0x1fb21a8c7d9101e) (w 0xd5e3f584c70746 0xd765dc83351609 0x47a1afc60d0231 0xbfa08fc3b1090a)))) (q (q (q (w 0xa1c30682d385a6 0x122424f4361823e 0xd8e3f687510f52 0x106a1b2c32d10c1) (w 0x23c071835518ea 0x23e1e381b50136 0x26e0c082cb0c19 0xfd20c0c4eb0b19)) (q (w 0xb1c19a42cb8986 0x20f44318c3b160a 0x12a21b3cbb90fce 0x9aa1b5c47d058a) (w 0x183c3e582290506 0x13c391426b819a 0x16a41508bd4809f 0xb0c30686d10dc6))) (q (q (w 0xa8606686d90582 0x6c60d881d90a4d 0xa840cb818f0629 0x63e2628bbb173a) (w 0x65e26e84db0bd1 0xcfa0ecc35b063d 0x17c12e431580b6 0x1104509433f83fe)) (q (w 0xe4424436d87ba 0x198c1a5842b0232 0x1dda01ccb870de6 0xdbe1f184a100fa) (w 0xf8c250807d0eb1 0x17740b18b0c80fb 0x63c0d881e482c7 0x6e442e4377898a))))))))) (q (q (q (q (q (q (q (q (w 0x109442a41b99072 0xdde1bb820886f7 0x186a1bec4b71465 0x17f2000c06f0002) (w 0x116c44485290b3a 0xf9c360847508b2 0x2d405886d280df 0xe2e1868b030862)) (q (w 0x88c0d6845d0555 0x19420d6cbb90c2a 0xaae004810106e2 0x195418e81eb013d) (w 0x7ae06686b51772 0xdc640787970659 0xb342c7867f0bd5 0xb365c386f30912))) (q (q (w 0xe3e2e386c7081d 0x18f21cbc87312cd 0x7bc042407f80fe 0x71e0f781c6810b) (w 0x18f20e0c1c10c79 0x1dc31e407b80f6 0xe6e0f7857080ef 0x18f20c4c1ef0311)) (q (w 0x16cc31e439f89a6 0xe8e0f7850e8743 0x18f20bdc17b0c79 0x7bc305414d829a) (w 0xeae0f78a168753 0x90a1d6c1ef0cf9 0x9c431e424383de 0xec60f78a4a84e3)))) (q (q (q (w 0x26521dbca570c79 0x7bc3cd43bd83de 0xf0e0f786ca877f 0x18f21e2cba70c79) (w 0x7bc265418b8316 0xf3645e863c8793 0x7a130c1ef04c1 0x7bc322401f83de)) (q (w 0x85e0f7821687a3 0x23221ebc1ef0819 0x34c31e43e583de 0xe361c6863c81a7) (w 0x18f20eec1dd0c79 0x1ed431e41138226 0x16602c863c87d7 0x18f21f6ca610c79))) (q (q (w 0xc2431e407580ea 0x7be0f783048613 0x225a182c3830c79 0x144401143838662) (w 0x4b405a8b6c87e3 0xfce05a86ac825b 0xcc4093878b0249 0x1016581859287ef)) (q (w 0x2194203c26505f9 0x50c64644098aba 0x10360a187188817 0x1f8c208c17711f9) (w 0xa0c20844158506 0x1b0c02881688833 0xcfc03e805a883b 0x11d415f86a280fb))))) (q (q (q (q (w 0x23424c81fe867f 0x5dc137441d883a 0x137426b8586883f 0x13e4190826e884f) (w 0xc865dc865504ca 0x1f402e8397109d 0x159c19080f50986 0x219406686b504ca)) (q (w 0x5dc46f407d8812 0x2de409b8000872f 0x1f643bc8323006e 0x2bcc4b384bf1136) (w 0x2ee432a864102ee 0x61c180cd0d6a 0xe2201bc1430e21 0x13e4137432382ee))) (q (q (w 0x1f9c5dc82290caa 0xc22204c26510ca 0x4dc05a871111a6 0xfb2214cc93005a) (w 0x49421ac10b0162 0x7ac0bc43c5878a 0x79c427880b0e82 0x99403e856710c6)) (q (w 0x20420bcc8650fce 0x2220c85503d6 0x1de417984cd12d2 0x14740bb81eb11fa) (w 0xb1c0cb8bb90c82 0x21942b387e70882 0x1f420481790706 0x64278b870de6)))) (q (q (q (w 0x198c23d81e313ad 0x177203ecb870de6 0x5e6046837d07e2 0x17c185836d0045) (w 0x62ae80008047 0x17e3f18af30fb1 0x1842000c5650001 0xb040c041e3827a)) (q (w 0x2eec3c88c8b0406 0x16320c0c283021e 0x6046458959067a 0x606141826500ba) (w 0x1bcc217842d04c5 0x275c2cc8b051776 0x1c720f5c2c7170e 0x172131c1070286))) (q (q (w 0x214a185caff06ca 0x6c4611426b84d6 0x202c0b985a313ee 0xc2c1c388610412) (w 0x1b0435a8b870d4a 0x161c2c583fb07ce 0x1b64132826b098a 0x5ce42b8229019a)) (q (w 0x1ad43c88377109d 0x8a421383e70d82 0x170442b80cd0db2 0x42ef881502e6) (w 0xcec03341738fce 0x308c106817105fe 0x181c30683fb013a 0x6dc2a2827d04fe)))))) (q (q (q (q (q (w 0x6c408f858b0b0e 0x202c26282c71526 0x1e4442788630412 0x1a1c5c386a50cc6) (w 0x109c1f386c107fa 0x20540dc80cd0db2 0x1f9c00081730452 0x276071833880cf)) (q (w 0x49c1828af10dae 0x27409241718662 0x21e42de409d824e 0x1cd404e806500ee) (w 0x33436c83fd0d0e 0x20540b882290662 0x19e00080670852 0x25c20b8c2e5109d))) (q (q (w 0x6fc0bb895b05da 0xc8403341738452 0x6c6141896080cf 0xdea0dbc1b50549) (w 0x5ce11481b502e6 0x8a40b9841f1099 0x82632c80668373 0x27403bc0770869)) (q (w 0x265a106c429013b 0x218408781810286 0x99417382c50ec6 0xfbc313426b89ce) (w 0x1bc0fa427784ee 0x17413b882d06b6 0x202c189871d0286 0xb143b180990ad6)))) (q (q (q (w 0x21640df80e3057e 0x9941358857036a 0xff434e8bb90c82 0x410480670452) (w 0x109443140678fce 0x19c42b8229036a 0x19e10480010fce 0x19c00081b70539)) (q (w 0x241a033c7e70412 0x9942e3838f04b2 0xe7c037c0670002 0x27dc4be8c22836f) (w 0x202c23c84770e3a 0x205457f8143105a 0x1a940ce806700a6 0x754132870b020e))) (q (q (w 0x218404982c1021e 0x1f9c0008b870cc6 0xe0420081d083eb 0xcb40e18c0b074e) (w 0xb040fa805d1916 0x1c2c087809303aa 0x9943c8884f10c2 0x1b9c35286630fce)) (q (w 0xfca0e1c407170e 0x26462080d381a6 0x70c0fac1270d02 0x98c0c041c3880e) (w 0x218438586590bde 0x70c27387e704ca 0x34e04c80d28303 0x82604c88ef07e5))))) (q (q (q (q (w 0x13ac1e383170179 0x25410e821f0b76 0x16341c182f10406 0xe9204acbb90c2a) (w 0x5bc161821f8462 0x12f417a806d00d6 0x82440580950606 0x34c1fe8c3b0d2a)) (q (w 0x21843858c8b1882 0xa743c8883d0d02 0x40c081270662 0x9940e184e70fce) (w 0x6060db80d380ce 0x4069851b00dd 0x12c2238704836f 0x14fc41683550a92))) (q (q (w 0x202c5438b33091e 0xf9c36088571876 0x130c03387e7036e 0x604069806f033a) (w 0x606431806f8002 0x464217842d0135 0x2e402e831d017e 0x1d0440a880b023e)) (q (w 0x9fc3c8884f10ae 0x79c549819704fa 0x1a943798181058e 0x19c1328b870cc6) (w 0x34c2e080010fce 0x4f409240678cb2 0x99c07181fb00ca 0x231c5dd86410e82)))) (q (q (q (w 0xb1c5dc81e7084a 0x215c61d84ef132e 0x19c03787e710c6 0x5d413640678002) (w 0x2d43568033047e 0xbcc10182050132 0x60416384ef032e 0xa740da8135006a)) (q (w 0x185432a8b870de6 0x43f381f51772 0xafc01f403380ce 0x19e49c8032806b) (w 0x1f8c16c81770cc1 0x177c5a787730fbe 0x2ee432a82831776 0x19c08782050406))) (q (q (w 0x1be019855f0212 0x26e5dd89611231 0x157c5dc86550506 0x1be033803300de) (w 0x34e388840b055d 0x17ea087c5610065 0x1c6c3898717044a 0x9940a1805300b6)) (q (w 0xaba09ac0670002 0x4d402e81758862 0x4132819d021e 0x34c15f83e70d82) (w 0x2eec03385ef00de 0x1be019855f0506 0x26a069c2e91289 0x1bc0338bb90caa))))))) (q (q (q (q (q (q (w 0x1be019855f0506 0x1b453b82c1047d 0x2de440782e91296 0x2dcc3cc88450ac2) (w 0x814101885304ca 0x9940958b73128a 0x30cc42d87eb0137 0x185432a864100ce)) (q (w 0xcc000806f1772 0x89c13380d280df 0x190410d81bf14ee 0xca069c27d1772) (w 0x1be037812b8abe 0x17e45c856100bd 0x41c180331102 0x106404a8806826b))) (q (q (w 0x6fc0a4828305ea 0x25614e83830862 0x54035816f043d 0x22a425e8835100e) (w 0x25417882c312b6 0x6d45dc86410506 0x4d420a8561053a 0xff406686950d6a)) (q (w 0x19c000806f0066 0xb2a04ac12b0506 0x14fc0df8a87043a 0x4ae2fc85f5057e) (w 0x185432a86410135 0x30cc3f580331772 0xa7404a855f0002 0x19c019800100de)))) (q (q (q (w 0x81411082d880df 0x2eec5ce826903aa 0x226a04acbb90caa 0x7ca04dc1af0406) (w 0x2eec5ce8095059e 0x17042ef88b903ca 0x1ad40bb87df0ee6 0x190404d80cd0db2)) (q (w 0x1f943f1806f1772 0x210c1b440958002 0x12842e3838f0afe 0x4132819d012a) (w 0xdbc0f0409580de 0x19c2af809482df 0x60644080958066 0x20a20d7c2290645))) (q (q (w 0xa7c05c80b104ee 0x55c45484bd002a 0xafc16182ed1232 0x6d420d81bf01c6) (w 0x6bc42687890e7a 0x60413e828104fe 0x19040008229084e 0x25406686d91772)) (q (w 0x193200ac06700de 0x96412b86210ae6 0x67400a85c7071e 0x1bc019800104ca) (w 0x79200ac0330abe 0x22e43f181350136 0x177c3b987df0852 0x1904000829d0b82))))) (q (q (q (q (w 0x33436c86b51772 0x27204ac01500de 0x5406686b5026a 0x6fc04e4135812a) (w 0x254114813505de 0x25600a8001053a 0x95c1b4818d0df5 0x171c1c7857f0806)) (q (w 0x67404a84a1081e 0xcc4037800104ca 0x56019855f002a 0x1994646803706c5) (w 0x5413287eb06ae 0x994187806702e6 0x19543208b870cc6 0xde00080151772))) (q (q (w 0xbdc5ce82d103e5 0x33435a8b870cc6 0x9f413f898a80df 0x1fb40bb809b00de) (w 0x1f7c3f288b90fc6 0x1ad45dc86410ee6 0x6e40008015019a 0x195401b85c100ce)) (q (w 0x400a8bb90c82 0xcc02f8428806f 0x33435a80370706 0x83401b405f8002) (w 0x190432a805f02e6 0xdc14e80151772 0x10543f540378002 0x14c25287dc80bf)))) (q (q (q (w 0x4642ec805d0b3a 0x15843ec82ff0856 0x1834352819d04ca 0x5e41bc827d04fe) (w 0x23f413d82810e5e 0x1f945dc86410136 0x1f7c3f687e302ee 0x17c01980370ee6)) (q (w 0x400a8b8700ce 0x1c440a1805c80df 0x1f6417f80690232 0x1ea417687af0ac2) (w 0x17c0bc837900de 0x2e1c352803304ca 0x1834140872f04f6 0x5dc47e827d04fe))) (q (q (w 0x26c01b87df0fda 0x545dc864100ce 0x1dcc00087e50fc6 0x1ea443e874680bf) (w 0x14c404980a300ca 0x2ee432a885510d2 0x2e1c331830f036a 0x4033805f002a)) (q (w 0xe2c1a8406f84ca 0x1e6407180d31222 0x65c3bf8a93118e 0x14c02e806f058e) (w 0xc3c3798037033a 0x400a8b870cc6 0x1be033805f04ca 0x195442a81b110d1)))))) (q (q (q (q (q (w 0x25603380151772 0x20c40a181eb00b9 0x2f7c3cc81150cb6 0x25416381970efe) (w 0x1bcc331826500de 0x545dc8615170e 0x1be033805f0002 0xba411884cd04d1)) (q (w 0x2de4408894b00da 0x1e7401986550ac2 0x81404d81771092 0x190402f885d12b6) (w 0x318c42a85311772 0x2560338001002a 0x183408f80c50071 0x1a54352878d1012))) (q (q (w 0x1bcc163819707fa 0x9f458282050406 0xe65c386631526 0xfd42ce80c50bd5) (w 0x6fc0a4821d0c1a 0x14c02e85610072 0x1a54352819d04ca 0xdc037803307fa)) (q (w 0x80c37982c7032e 0x9f40338b05040a 0x2e1c33180951526 0xe602f8001002a) (w 0x2002029c07d1055 0x524069809b80fa 0xe42b08053037e 0x25416381971526)))) (q (q (q (w 0x1bcc331803300de 0x19c02f8001170e 0x21f410c87dc8073 0x1f64291806d00ca) (w 0x1f8c649802d021e 0xe0c3b987df0852 0xb601c8001053a 0x256c0bb82f311f9)) (q (w 0xeec075405f90aa 0x4bc2b0803b091e 0x1044319862302d6 0xbcc0a4822714ee) (w 0x13bc21282c9118e 0x6d402f82c7032e 0xcc14e802d00ce 0x19045c386f3006e))) (q (q (w 0x400a8bb90c2a 0x6019855f0072 0x31c05980158f9e 0x43406b402d802a) (w 0x1d2c23e80e50456 0x1aac31482c50a7a 0xce5c3866307fa 0x1e6441889930ece)) (q (w 0xde0158063108a 0xb62b585610059 0x1aba01cc2490d5d 0x2dc5f8403b866a) (w 0x2ac44bf825c80bf 0x8ec1f482da80cf 0x54c0a883f480db 0x1284063830d00da))))) (q (q (q (q (w 0x14c42e406d82fa 0x1be163835c80a7 0x54063830d01f9 0xa84139864a812b) (w 0x6441bf81ad04f6 0x5c43dd848f031e 0x213c4168c3b10ae 0x1b043c88095107a)) (q (w 0x2ee406683e70d6a 0x159c00a88150b82 0x2562ef802d0fce 0x20b44318c6913ad) (w 0x30405b86ad061a 0x25400a80c70196 0xb4065806c812b 0x20540008366805b))) (q (q (w 0x159c0ce8015005a 0xb62b0856b012a 0x23bc04484ab07b1 0x31c02f81090182) (w 0xb400081d7024e 0x2dc634824a805b 0x9c016880b109e 0x1b600a80cb00bf)) (q (w 0x32c00a40958cb2 0xb445887d8813b 0x121c2418c228147 0x94c47582030446) (w 0x4f410d81bf032a 0x31bc4518763020e 0x30ec189871d175a 0x1a9440582ab10ae)))) (q (q (q (w 0x2ee432087e7170e 0x31c356802d004e 0x26400a8095013a 0x2dc02b803e818b) (w 0x20b40198763175a 0x17c06386ad018a 0x1f9c04c880b013a 0x25400a8791107a)) (q (w 0x2eb40834015805a 0x31c3a086ad051e 0x9c4ac8879016e 0x1f3c04c8861013a) (w 0xe202bc02d0002 0x11d460f82530396 0x2c6c2858a3b04ea 0x128402580e70dc2))) (q (q (w 0x30ec05b87e7107a 0x15c036809d0aca 0x1ab40808015012a 0x26400087cf018e) (w 0x10dc01d81868073 0x228c3b1803910c6 0x2dc63487e7107a 0x1b404e85651876)) (q (w 0x25400a80010f9e 0x73c47f8312802b 0xe640588790e3a 0x54416835b06d5) (w 0x30ec01c8bad0ec6 0x1ab43a0856510ae 0x27401380c7016e 0x264405809500da)))))))) (q (q (q (q (q (w 0xb400087cf0fce 0x203c1228732802b 0x1e0c3f7877a8073 0x15e05b839c8077) (w 0x1b6000805f83ae 0x76c5424015802a 0x29d4163865d012b 0x183411b409d960a)) (q (w 0x34e49c8014818b 0x2c14549820306c1 0x39e08f82d281cb 0x2442075c55d0029) (w 0xa2413940fd81e6 0x111c3a7874b0a7a 0x8bc1bf83550f8a 0x1f345b38a870a56))) (q (q (w 0x2743ea855d12a6 0x1a9437986c513ee 0x1f4c5c384130cc6 0x1dbc3e387c10f96) (w 0xb400a80010f7a 0x21a408d80e4813b 0x21143cc880f0e8a 0x311c15741018fd6)) (q (w 0x31c01541078d1a 0xd6413982f8821b 0x46c53c852b0542 0x216c61984c50f76) (w 0x1e6440788530e8a 0x177c08687eb108a 0x104c3628b870cc6 0x402087c0b7005a)))) (q (q (q (w 0x1aac05b810f021a 0xb45c3866307fa 0x157c069809d01d6 0x3b4542409d802a) (w 0x1f9403481d881db 0x1f6438887dd0fc6 0x17c04e4101805a 0x1b6c39e405f8002)) (q (w 0x1cf204ec7330e0e 0x43e39987370fde 0x1c3a08ac0b9004d 0x1f2c08a8afb0b2a) (w 0xb43e084130d0a 0x86a08ac0d30002 0xa84295837f04e6 0x254c3e68b67150e))) (q (q (w 0x46c53c80e50aba 0x1a9436281150e5a 0x17045c384130cc6 0x1f1c3b787bd00da) (w 0xb43e0801500be 0x542af80d30002 0x456219824a81cb 0x4663bd87290cf2)) (q (w 0xd341c083cb01d1 0x108430082970772 0x200c58487130696 0xff434a86630fb2) (w 0x3a6013802d170e 0x272097c8e50781 0x4bc03483b5039e 0x42408c8bad01d2))))) (q (q (q (q (w 0x104c3428b870d4a 0x32c0608027005a 0x5403680b70abe 0x39406380d301ca) (w 0x3960c78760813b 0x254c3e6808f0b09 0x167428887d50aba 0x1f142ec85dd059a)) (q (w 0x1f1c3b780150066 0x1b6420986c5004a 0xb145dd827b019a 0x17c3de809d0e9e) (w 0x9600080d303ae 0x1de43aa80331001 0x90a047c02d0fb2 0x25bc2ec83ab04b6))) (q (q (w 0x29c32840e9802a 0x32c012410988e6 0xdfc1118272825f 0x131454381bf0976) (w 0x227440480a30a7a 0x1f643bc88070eaa 0x4d601684130d8a 0xd545ce81f10975)) (q (w 0x51c5cd810904f6 0x5b427f80c704ea 0x1f9418e882f09da 0x104c44a87e31172) (w 0x2dc1944109804e 0x1d7a0a3cb9b0d72 0x198c3a5875b01ca 0x39620986c5170e)))) (q (q (q (w 0xfe403588390251 0x1ec418f845307aa 0x88c306406b863a 0x86c0df82050406) (w 0x24643af884d046e 0xd54529806b106a 0x11d41c083b30336 0xff434a834b0842)) (q (w 0x9c2098895028a 0x3a40a3816d0856 0x51408480e504f6 0x22542e085df026a) (w 0x1ae01380eb0826 0x4263aa858f1021 0x1cf4213836110a9 0x9e405b821d0496))) (q (q (w 0x2cac229412984f6 0x207a09ac85510ba 0x4d42c7875f063a 0x4240a2812902da) (w 0x80c13d80e90856 0x1ea410d8bbb040a 0x1a94097802700d6 0x1b642098895170e)) (q (w 0x94075802d019a 0x1ae02f809d01a6 0xb4074842b0241 0x394635884a81d3) (w 0x5142e0827b052a 0x33436c8795011e 0x23e0138413112a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(3,76471457997162163891142791),(5,98967590600843),(6,76473745564587181741637746),(7,1728719),(8,69520835506133846121111594),(9,24846642993039092099235815724867576661325478240270),(10,1966266),(11,20605366676720917908702815054700265506),(12,139104395567159),(13,109962371203209),(15,1035927981061693487),(17,5111783787106052186673450977951859),(18,126456320934003),(19,14362820694),(21,126456119214201),(22,1695930),(23,136901748514995),(25,3689758674745876021277),(26,1080967824081805344),(27,74961887300266248299307040),(28,626472621396713743631952494624),(29,6937123888571066491783165218971735),(30,102815948431406),(31,1080943079433035808),(33,986406528108871734),(36,8080520683831348519046),(37,9335174024612539990130),(39,76170222490771708669714464),(40,1121515066619011186),(41,76171514168232512049340448),(42,131955758129241),(43,1499169),(44,842273195205484590),(45,995415378846400626),(46,14362787926),(47,16644522099),(49,1117019163707261062),(51,76473745551076383328977010),(53,1035948323301646368),(54,1523745),(55,309519467896818642466153775136),(58,6383339152709354840110),(59,9596944417),(61,9597706286),(62,1121465032799379488),(63,9597673518),(65,76473745654661923538010226),(66,7600707155339020124207),(67,1139531114798727325),(68,657604719695413281),(69,9335043406478376927403),(70,136903761952921),(71,2776761319732227553527484744588540314402054176),(73,1441218405239021600),(74,309515236398254119927887028258),(76,1966227),(77,75263675979237051439996960),(78,12483534963),(79,5839142982),(80,103916131229862),(81,1053944572620955691),(84,842273747646120104),(85,121510397894811),(86,950359589014364275),(87,544979538531262481),(89,1117024664419754118),(94,1540279456911474758),(95,5906292806),(98,247616118038947453094875906077),(102,420),(104,102816619053134),(105,1523758),(106,1121499123834781831),(107,193520221224992),(111,9187537010630480781426),(112,132503701987442),(115,123323420671525001648930841),(116,5050889509620657397044973610393647),(117,1925306),(118,247613398103517349160107237410),(119,76473745627640326176055410),(122,9335174026812032729202),(123,12765664863547799822362),(124,9187320822454533054599),(126,986374635963211808),(128,579425459663803974669067305007),(130,131955825270898),(131,76473708513438956933038112),(132,9298086840440665522208),(133,10201727009),(134,15436537977),(135,846820508149536190439751344152),(137,86321931575342),(138,56630687948825),(139,14429937710),(140,69520835371026962852134999),(141,25841274978329),(143,1585335793613381664),(144,8486484171882576412759),(145,132505379938449),(149,896345062003707906889892716591),(150,702641815883431969),(152,12987588811663223259288),(153,8043744285425212391538),(159,9187564044872695849074),(161,14429692049),(162,1612415116274950179),(165,1035945572240769113),(166,828762946549137454),(167,94018043199622),(168,98416089710726),(170,1139513522344231051),(172,92918531571846),(173,95117554827398),(174,99515601338502),(177,616566985831226327944771764408),(179,9335173996571838972018),(180,9335174016363585175666),(183,9335174030109829611634),(186,1139477232017145888),(188,9187564028380088311922),(189,765704855117422638),(190,626472924366146537319407730802),(193,76473745587108476802629746),(194,1040432681274458250),(196,1035920284480225327),(197,5111635216467800313120342752149550),(201,1139547610761617589),(203,208915598712892),(204,472926894779105337),(206,15705358563),(207,76473745650164368942637170),(208,11807051246232075108384),(209,9187451426292628529286),(210,1139547609419292786),(217,124258908258418),(221,69521130518900802700566599),(224,102815813951534),(226,1747451637243011144),(227,1053936882281431087),(228,9150566931046450462752),(230,124252666609747),(232,299613227610234533879222730786),(233,9003029041347177382002),(235,12214255649),(238,842267148361449518),(241,963870386621128843),(244,103372013050147349216567383),(246,623992510040907897224212086940),(247,1080990366620385327),(254,131953945960582),(255,9335174026811630264434),(261,11843796068308227907616),(263,62476170258210127769589112657001414690),(264,702640715096104976),(265,136897050124345),(267,131953543487535),(269,4026925088),(277,6107562013),(278,626472924144713527747822157938),(279,109412029908202684592807978),(281,76473745587108477003858034),(282,102816485367922),(284,102816619585650),(286,102816350888050),(288,819754100241612915),(291,131953609605170),(292,8782565638935489725668479102959648),(293,56630755123279),(294,4612208486017848016928),(295,1135020366264647741),(296,14020966716625668972576),(297,1585399024592289884),(302,1139547609688113266),(303,9187523502580377649304),(304,8633923006042299793455),(312,465521978879489530048764035118),(322,30226503153601754792476697),(325,4612136397083970347034),(326,102814740168737),(331,188022394642514),(334,15704342561),(337,4612167953620597448730),(339,63228026224727),(342,846779546564870258),(343,1139477232084254752),(344,9297866158565191893116),(358,9187307279762229297181),(362,12013691014),(371,1117024661197520928),(372,14351922699557398528015),(382,1117024664419745839),(384,12013691018),(388,86321998733358),(390,14698537099),(392,990912328974418034),(393,1360130521329647633),(394,76473745551076932749303922),(396,4243215057748501389391),(397,12415631392),(402,1017933924591100018),(403,12415533088),(405,1504245711217672206),(406,1585333595462623264),(407,126453501706273),(408,1761313),(409,8043708243432174190624),(410,71946777714159531832676183560560132128),(411,70729761325728686972256298),(415,1139547602573566013),(416,6174736409),(417,309519468155257709832058560544),(418,414379548256632864),(419,69521167385394293544247343),(420,206724829847640),(421,6174736416),(422,11806479189566281744401),(423,9187577548526832779416),(431,247614909666638251466359636002),(432,58488567363348641111710952743778910233),(434,12987624852546682282016),(440,871585959134110393701231083552),(441,1121499123901980838),(442,1139543211641364653),(446,1121513417552896114),(449,704545),(450,32438814507037),(452,3691397158),(454,16643981358),(455,76473745587089785239273586),(459,468430992672481327),(461,1080992568866095151),(462,1245217),(463,1859630),(464,6899902023371278147630),(465,76473192009122788559372335),(466,3758546994),(467,66528238829624),(468,9187564044321865908271),(470,9003065053097269018671),(472,1053936882281472047),(475,6936818045460759494702),(478,626468388938625793089275478063),(479,8633918497493259206703),(481,70729060223369592003510319),(482,87971265364001),(484,76473192009125537338515503),(486,113810192154670),(487,1080977169930641423),(488,8634062628076712517679),(491,76473192153242926383783983),(492,113809990828177),(493,282280555386464868729455443995),(495,9187514494833447780466),(496,120410819158130),(497,120410953375858),(498,1080943079164600352),(499,416),(500,120410684416114),(501,6936818029516498550830),(502,80273945772065),(507,819739804778512417),(510,428),(511,68725382774813),(514,9150666042128720920668),(518,1035946122332127248),(519,1139547610090717298),(521,424),(526,9335174026807401980018),(528,5906235424),(541,102265051390013),(546,842271545871089778),(547,139102919409821),(553,517972787932479526),(560,3691380761),(583,58830449360938),(589,264946674421302480245042307089),(591,563016481593065532),(592,139104933027954),(594,68727262109756),(595,871585959134056323021737222176),(598,12765628834750780792858),(599,34760565381070958293868591),(602,134704335839346),(604,986406529451376754),(606,26391433527334),(608,12282052694),(612,8670811987839701573747),(615,842257252689756246),(628,255041945181199821217651351566),(636,1080990366620311591),(650,626472923849565622568469332082),(651,1080992019110232232),(657,32342566095827116572925966),(666,130305953980587),(670,3959816221),(673,8670811988389457387634),(676,1139547610761887858),(682,8080637777418975797363),(684,9335151511563211866284),(698,1139535512979595432),(699,31738066224962816346284066),(701,124259646742642),(704,9335151504415446753448),(710,66527433523256),(711,68725382578205),(716,68725584298016),(717,9335169526510537777267),(726,9335174021861613166706),(728,1121520564580032626),(738,9298122869241979469856),(739,1139547610090455154),(759,30789479956497),(761,16107307041),(767,981868287690743863),(775,3449143),(776,117659959230603),(778,3547451),(780,1099002566443196530),(783,842274297670320242),(784,1139547610761625714),(794,9335043359741414146080),(796,2213825487468602114080),(797,3394610785512663367712),(799,9298086840444423700512),(800,3547439),(806,1139547610493157490),(807,4612208486015968870432),(808,8080637785666051260531),(810,3547447),(811,1121511768487010418),(812,1892398),(815,106394770266968804477763616),(822,3547457),(823,986406527370879090),(824,1135033560404377661),(828,1035908187906162790),(834,3481935),(836,1121520564311597170),(838,1116994972370288697),(840,3383639),(841,3449175),(842,3514711),(844,3383643),(845,3416411),(846,3514715),(851,1139547609419415666),(852,8338910223695174844530),(853,3514721),(854,131951194357894),(857,9335174026812368273522),(858,3449191),(859,6936818044912748806259),(863,129205167079563),(864,3416427),(866,3481963),(875,579422134970316159343226077299),(876,3449203),(882,1053922586415644778),(885,427413596380028176164827685574127175155752),(887,136355885326525),(893,76473745587107379573063794),(894,517964540790104090),(901,136355549462585),(906,1139547609687761010),(911,1139547610493419634),(920,9298280537012527595635),(929,6899902032168378056819),(933,1441184320109936669),(954,837749804301860922),(955,75264635367604908268863694),(957,927821796849270862),(967,3394556734618204373009),(969,9298001285247925452954),(970,1666451723256750181),(977,8338910223695779127410),(980,138550948626493),(984,12618036865563303231567),(987,70730241089747271422132338),(993,139100771664029),(1000,968354193495605302),(1019,30789479899153),(1021,11878760480),(1034,1695790),(1035,139100771729565),(1061,8043618171435868438560),(1074,1925166),(1080,1117019161626460249),(1081,1080990368231252039),(1082,136355549216857),(1083,12617998483),(1084,131955220938833),(1091,311),(1096,170427993604121),(1098,3481959),(1103,131956026343517),(1106,9335151499467107565724),(1107,136351656902713),(1113,856730678146176996341057290266),(1117,1585335794418778144),(1119,963850593868234838),(1125,12684034080),(1128,1134987379708313724),(1130,3481903),(1133,3383607),(1140,1117010367546597430),(1142,3416445),(1144,113812004143243),(1150,3758546982),(1153,9298140883638609731611),(1154,102814740168794),(1155,9335174029561348718773),(1160,986372986695770144),(1167,1135035759427665981),(1175,8634062630277010899082),(1178,4612208486565456117789),(1180,1974318),(1181,120409141239978),(1182,702645112874147868),(1188,12012945463),(1190,1558361475721683018),(1195,120409074057386),(1196,66526292607008),(1198,120960977617083),(1200,1396172513092231215),(1206,136903694680169),(1207,1121528812863414441),(1212,9335151500564874297500),(1214,1441218403963764753),(1224,138548934844507),(1227,131951059410991),(1231,120410617782426),(1232,113259361976353),(1238,1558314196654440474),(1240,87971266175115),(1244,139104060383445),(1247,1103503417425625244),(1258,68725584314442),(1261,1441220603993653277),(1262,120409141239986),(1263,1540294300586934359),(1275,1585333594590093344),(1277,10738679823),(1285,136351656386614),(1287,1121530462130856089),(1295,6174670880),(1308,138554572505149),(1309,9335151511563212128460),(1311,15089999657227509891106),(1313,15235211402),(1327,120960977551547),(1337,1974499),(1338,1441220608355901472),(1349,102816485294234),(1360,12282323082),(1372,138553096110173),(1388,842273747042099354),(1390,12013617286),(1398,8634062628074497925258),(1400,128657558978707),(1403,247724370334842905),(1405,12322888959833657434129),(1407,1117024663412375584),(1408,136349643120727),(1409,136353804386393),(1412,963883580156223566),(1421,119311374590104),(1423,120406858768467),(1425,1116971878398484496),(1426,1135020365459718225),(1452,6641602578040793268257),(1456,8486430115490425069607),(1459,8633913996085943459883),(1461,8043483057952845250653),(1465,9150620988537844391975),(1475,413),(1478,175929981108249),(1481,103366643679389),(1486,3758489632),(1494,10537279627),(1500,432),(1501,4026990624),(1502,32989040082969),(1513,15906685155),(1519,96723215973965194959642656),(1528,10470228001),(1530,11807051246232075173920),(1536,10470162465),(1544,1117005969499996217),(1548,1121530463137374361),(1561,9150639005135377129515),(1562,8633724777281158995984),(1574,1135043456009175133),(1577,138554572505181),(1585,9298212957725321977899),(1588,131955757875289),(1589,963872585039945786),(1590,963856092365529116),(1601,842273747645841542),(1605,136355549724761),(1610,16107626520),(1614,139100771582109),(1617,102814740168732),(1623,1116995522328051832),(1624,136353804640345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9ec047843b1775 0x1ac065802701d2 0x17c069809d01d6 0x542af806d004a) (w 0x2bc0098420804b 0xed418982c103f2 0x2f7c034820712fa 0x198c3e987c70e1e)) (q (w 0x2ee43208b870c3a 0x115c174832a8027 0xcb405e81c507a6 0x50c01388e9063a) (w 0x1a1434a89f70026 0x2e1c20983fd0d4a 0x1f1c3b787bd0f8a 0x43e9802d0f82))) (q (q (w 0x9c474824a8027 0x1f0401280130086 0x4e00080d3005a 0x81410182890189) (w 0xb1429e8bbb0696 0x23a421083b300bf 0x1f043e3876f0086 0x1d3c3e980d3005a)) (q (w 0x9400087bd0026 0x1ef401987c48087 0x10c00087c70ede 0x1f2c00080130e9e) (w 0x3f401340138002 0x4c05b80cb1606 0x10e06580128067 0xabc02fc05f1279)))) (q (q (q (w 0x2e1c3738349020e 0xe1416286ea80d3 0x30cc3b3874b0236 0xecc03487eb0e8a) (w 0x11d405b8039028a 0x32c41a4834b0842 0x1b9c33180270002 0x22545dc8615170e)) (q (w 0x5449c855d0826 0x4c01680330086 0x17c6264039804a 0xd241a583b3028a) (w 0x2c0c34685c50212 0x1b9c013802d016e 0x2eec2098895170e 0x4c01c80d30f52))) (q (q (w 0x4a019c0430066 0x31c01b4039821a 0x4c01980390fd6 0x126a009c0150abe) (w 0x11ec3c74033840e 0x1f943f6871106b6 0x2c9401940378fba 0xce419885d0e46)) (q (w 0x1ea44818c630551 0x4e03680128073 0x1f5425084950255 0x1f1c209806f0d8a) (w 0x3ac3e68b6703ae 0x9400980151272 0xe3a021c0010f7a 0x130c2e3862104b2))))) (q (q (q (q (w 0xcdc24787d50a7e 0x1ef4012801300fa 0x1f043e6835b03ae 0x35a02fc001005a) (w 0x17a034c2f7067e 0x1f1406980eb16ce 0x14f2021c0010086 0x2d9c1628bb9066a)) (q (w 0x9400a80eb1272 0x1d3c0eb87c70f7a 0x1ec2021c0010086 0x31ac3f18341163e) (w 0x9c01687d90e5e 0x145202fc3fd0d2a 0x1a2424a81830526 0x2044051806e80d7))) (q (q (w 0x1b42ae80011006 0x2dc035805f1272 0xb42af80cb01e6 0x4c021801514e6) (w 0x2eb408c408f804a 0x215204ec0b7018e 0x30d4037404f809e 0x13c163834d032e)) (q (w 0x1b42ae8001013a 0x198c01383251272 0x1ac02f8b870de6 0x157c06580f3016e) (w 0x10c00a8a73005a 0x1ae04780250026 0x11a4006829500bd 0x32c119840f0922)))) (q (q (q (w 0x10c00a855f14e6 0x17e03580250026 0x654101825106bd 0x86c244858f023e) (w 0x17c3d487ed1776 0x1dcc3ef87d90ea2 0x32c013893900da 0x1bcc3528663005a)) (q (w 0x1ac00a8043170e 0x1d2c636834a80bf 0x1244006827b052a 0x32c036823308ea) (w 0x10c5c3866314e6 0x1ac0098015004a 0x318c124400d80be 0x942ae80011092))) (q (q (w 0x1d82047c06d002a 0x65c03781b5059a 0x86c13d8203011e 0x17c00687a91776) (w 0x2e1c5dc86f300d6 0x24e4036855d0002 0x3600a8013004a 0xda02fc09b1021)) (q (w 0x1b42ae816f0286 0x9400a8013001a 0x1dd201bc02d0fb2 0x9c08080c7175a) (w 0x3400a855d006e 0x1c8a013c0430182 0x6d4189871700fa 0x5bc0a1805300be)))))) (q (q (q (q (q (w 0x1904006806d0aba 0xb400a80d31772 0x103a01bc013004a 0x31c158406780ce) (w 0x3400a855d0066 0xce021802d0182 0x1bcc163819700dd 0x17c0da8033170e)) (q (w 0x9c01b806700a6 0x1b42ae8001033a 0x9400a8013001a 0x10c01680d30182) (w 0x1292013c0150abe 0x212c3f68bbb0426 0x34009806d0fba 0x31aa019c0270f52))) (q (q (w 0x10ac0b784a1141e 0x34036884b0066 0x540098043004e 0x1bea019c025005a) (w 0x12844bc8a730af6 0x157409f802d02de 0x10c00a8013004a 0x14c0cb8342805b)) (q (w 0xcc01687a90072 0x2e1c5dc86f30c2a 0x1574000802701a6 0x4c0368015004a) (w 0x2b44974001801a 0x454582bd0742 0x4e11a8000801b 0x200ac2dd0001)))) (q (q (q (w 0x40c0004025888a 0xb607f8000804f 0x2019c2b30001 0x3ec000403781e2) (w 0x10e15a80008073 0x2029c2b90001 0xadc000405f8576 0x1b6171800080d7)) (q (w 0x2037c2bd0001 0xf4000407d8472 0x23e0e08000807b 0x204dc23d0001) (w 0xb84000409d837a 0x2b616f80008147 0x2057c9050001 0x16b400040c58a86))) (q (q (w 0x3962d8800081a7 0x2074c3a30001 0x64c00040eb9276 0x21e043800081e3) (w 0x2054c0a90001 0x186400040f390ee 0x3f630f800081f7 0x207fc6570001)) (q (w 0x9c40004101875a 0x41e2aa80008207 0x2084c3b70001 0x32bc000410d877a) (w 0x46e65180008233 0x2094c7930001 0x2e4c000412b83fa 0x4d61df8000825f))))) (q (q (q (q (w 0x209fc3c30001 0x1afc00041478d6e 0x55e4ae800082a7 0x20b5ca5f0001) (w 0x55400041718792 0x5ce3e1800082ab 0x20c0c2610001 0xf440004187899e)) (q (w 0x3860708000831b 0x20c7c4c90001 0x15d400040d181a2 0x64e1b980008323) (w 0x2017c02f0001 0x1d0c0004195855a 0x6b640b80008337 0x20d7c9dd0001))) (q (q (w 0x160400041b187ae 0x6de1ba8000836b 0x20dcc7a30001 0x255c00041bd993a) (w 0x1260248000837f 0x20e0c28d0001 0xfac00041c383ba 0x45e08b8000838b)) (q (w 0x202cc0590001 0x320c00041cb91e2 0x3e607c8000839f 0x206ac0d50001) (w 0x1c00041d595b2 0x60828000800f 0x1b422384950115 0x218c145876280db)))) (q (q (q (w 0x2042045c791107a 0x8bc3e0404f809e 0x70a082c7cb0f8a 0x1b5a0ecc03d01f2) (w 0x9c40a892f014e 0x76e08b886500b2 0x202a0eec47d0df9 0x10c4416884f0632)) (q (w 0x45c02e893910c2 0x5d20edc1db102a 0xe320f0c80f1822 0x21cc05e41e58862) (w 0x11d423781e5078e 0x45c02e893906ca 0x2e1c34986a5004e 0xfb205ec815019a))) (q (q (w 0xf3409281e595e2 0x9c43280bd024e 0x874465806a817b 0x79e05a88a7074a) (w 0x24a0f5c9390f9d 0x79c0e2838d057e 0x7ac5c3866303b6 0x4645b5832c8127)) (q (w 0x46601c802d006e 0x1a5449c80b503d1 0x11f425641db87fa 0x216c407876703cf) (w 0xdc08c81db1062 0x1a9434e809301c6 0x45c02e8b8707fa 0x24e4328815017a))))))) (q (q (q (q (q (q (w 0x49408cc0b50381 0x49c0de807717e2 0x76e09383c480ef 0xa8c3bd41e98126) (w 0xb4071811b015e 0x24e420241eb8072 0x1a7445981eb016a 0x2ae4071811707fa)) (q (w 0x2054432829d006e 0x24c03b80bd03d2 0x31c49c80b280ef 0x79c3ab407780ee) (w 0x24e40d88130ffe 0x2ce40081dd0ea9 0x3402c8aed0385 0x3640a8865004e))) (q (q (w 0x4e406c86a70315 0x70c067842b037e 0x1740928af11222 0x16601381c5022e) (w 0x941f481c3037d 0x3402c807b125e 0x2054432802700ee 0x24440dd8b08801b)) (q (w 0x21a02cc05d013e 0xf1c02c406d80da 0x3400180b5125e 0x9c08b881510ca) (w 0x1662198120801b 0x66a01dc03b0cf1 0x16408780b10386 0x45c1fe869500ba)))) (q (q (q (w 0x62a043c00d102a 0x1aa4012807b0226 0x1ee08b80b10386 0x33c04d80a70365) (w 0x24e40e2817d00f6 0x67408b8077010e 0x43a03dc00d10ca 0xc244c8408780b2)) (q (w 0x31a443c882d0696 0x21c49c80670cbe 0x1a9434a8005016a 0x6745c383fd00f6) (w 0x17403b881510ca 0x3da03dc00d022e 0xdc07180af16d6 0x21a04fc039005a))) (q (q (w 0x227c50f40a7816a 0x1a5405340bd90f2 0xff434e809f01b3 0x174006807b102a) (w 0x2d439b40f7822e 0xd2c05a8c68821f 0x19c3548ab9004a 0x21940ce80f71272)) (q (w 0xdc006811700ee 0x3603d8039005a 0xf34092886503c9 0x1ee0068127004e) (w 0x1a740ed80a7013d 0x45c02e83fd0d2a 0x76c00640f7902a 0x8403a8b588227))))) (q (q (q (q (w 0xcc012817b016a 0x21940ce80e50d52 0x1ec07b8117025a 0xb401b8077001a) (w 0x2a82006c1130072 0xbc0df4021811e 0x7640ea40218042 0x2eec13d80c10326)) (q (w 0x42401e80f88067 0x1dc01982bf00a6 0x3040a64033801a 0x1d604f88be807b) (w 0xafc100810300fe 0xff45dd8b9d0d3a 0x9ec01c802d022e 0x1ec1cf81b880f7))) (q (q (w 0xb401c803d03b2 0x3401081170066 0x36006805700ee 0x145a010c1050f99) (w 0x6ac0294033834e 0x564099403d857e 0x1aa03bc15b02ba 0xec260407b857e)) (q (w 0x1964006407f818e 0xf601e84bc801b 0x23e20988d503ed 0x64a00bc01708a5) (w 0x241a07bc29302fe 0x28fc17b4015802a 0x39c101820506c2 0x3e633186a501cf)))) (q (q (q (w 0xbb424f81970129 0x1aac4fb85770b96 0x2e1c37986e707fa 0x167c5dc866d14ea) (w 0x11cc026806e812b 0x5843984103925e 0x4160c983a90312 0x3418681cf0269)) (q (w 0x20c445d88688213 0x45e0a7819a8227 0x4ce064812d8186 0x216092801d0109) (w 0x3409280710219 0x30c064812b029b 0x56e56e80e882b3 0x1f3c120807b1779))) (q (q (w 0x5403dc0990e82 0x56408e815d8aca 0x43208ec56500ba 0x9c0d886d70192) (w 0x554260417b801a 0x4f40ac417d81ee 0x15940be805d023a 0x5f609d81bc823b)) (q (w 0x4aa099c18f0265 0x1741cd81330192 0x207208ec11d001a 0x47608e81338196) (w 0x57602e80b902b9 0xc002824101d1 0x2bc115811a8313 0x1740ae811b8192)))))) (q (q (q (q (q (w 0x576099811d10f2 0x6ac08d80c30335 0x21e44cb805d0022 0x3408e815d0266) (w 0x5340f1810c8237 0x240ad411d801a 0x340c4800d023a 0x53605a81308267)) (q (w 0x4cc013815b813e 0x1aac34e841702fa 0xd4035413387fa 0xc0407440358482) (w 0x57600680350012 0x6ac047c3cf011d 0x265c01f82bf028e 0x3a20a3c00d0266))) (q (q (w 0x4c2074c00d005e 0x5ec074809f0176 0x5542b2841702fa 0x159407440bb81ee) (w 0x612074c0f702aa 0x265c0748039064e 0x51c07b81550176 0x541fe869d0d56)) (q (w 0x2ee08d800d0aca 0x3a60c78099022d 0x31a4140820b05ed 0x1ac15f87410f9e) (w 0x194429a80f10482 0x3a400280b50336 0x45a074c11b082e 0x2641fe8695014e)))) (q (q (q (w 0x2ec08d818f01d2 0x46c00a8132814f 0x36606c83fc81d3 0xff434e86ab02b5) (w 0x5f407480a7004e 0x502053c11b082e 0x2b7408b81ad0162 0x42074c00d010a)) (q (w 0x14078c19b0356 0x3a6006818f01d2 0x2ec074801502b9 0x3a600680a7132e) (w 0x3a401380370179 0xbc0a940a7814e 0x31c04c86ac817b 0x2ec053839b017a))) (q (q (w 0xa043a040a7801a 0x19b45fa87cf0177 0x1c40c380bd9772 0x3240a180a7025a) (w 0x29408b40e980ba 0x492052c00d026a 0x29207bc07103c6 0x3a420b80f70aca)) (q (w 0x46e0b281c6814b 0x4b609a819b0482 0x159407b80a5000a 0x29600680e9082e) (w 0x3a60068add0269 0x66c0d58997011d 0x29400680e90012 0x46c01a40098aca))))) (q (q (q (q (w 0x2400180050336 0x2600680a50aca 0xff43558c5304a5 0x2d406481250276) (w 0x63c04c811700e6 0x2e405e4035814e 0x26408b8bad01ee 0x1b5c06c408f814e)) (q (w 0xc00280c900ba 0xd60048035011e 0x6ac0cd82d500dd 0xd44cb80090022) (w 0x265c078408f801a 0x2401a808f000a 0xdc0454009801a 0x29c004803581c6))) (q (q (w 0x13432881308013 0x26c409e802f00de 0x274054408b975a 0xbe415f805300d6) (w 0xff4355808b132e 0x23e0658bb90cda 0x64c0b683cf03f1 0x23c0458293132e)) (q (w 0xff435580cb0d5a 0x245dc80c10c82 0xd400480c7001a 0xd62b58009814e) (w 0x1ee00a80b900f5 0xafc03d811d007d 0x159c00a824100d6 0x2fd2035c009001a)))) (q (q (q (w 0x13e425e407b8176 0x1f3c03d813b132e 0x72c0d580b90117 0x19b400681170336) (w 0x54402f408f9772 0x23c00440a5829e 0x1ab2047c06b006a 0x25b41cb40a781ee)) (q (w 0x19c448f84c50f9e 0x72c30880db0272 0xafc13d80a5031e 0x23c053803f07ca) (w 0xd4004800d00d6 0x54120406b8132 0x22a047c567026a 0x2ee4336819b0356))) (q (q (w 0x20405a8125011e 0xd40358003000a 0x53201ac009001a 0x1aac01380c9006e) (w 0xd601a812b07fa 0x1ae44f86fd1059 0x2dc01781ad0261 0x159c08483fd0d56)) (q (w 0x2401a80cb018e 0x22e2b381088103 0x218c41680551175 0x22c06583fd0d56) (w 0xd40048081018e 0x32c37e88be8013 0xdc01c80af16d6 0x24071802d004e)))))))) (q (q (q (q (q (q (q (w 0x66a004c035018e 0x1c438e40358356 0x49400e86ad026e 0x2c41ce4055824e) (w 0x1c6004805580aa 0xff405a869d013d 0xe0c013803717e2 0x2600480710103)) (q (w 0x564107813d10e9 0x63c4cb820310c6 0x1ab44fb8b9d012a 0x202c273870b10c2) (w 0x1b9c1fe86ab05fa 0x340048791170e 0x108407b887880e3 0x240388c8b0d5a))) (q (q (w 0x322c10740718132 0x27dc17d82030192 0x1e44385886109ce 0x202c355866d0dce) (w 0xff45dc8b8705fa 0x1c6004800d00e2 0x2e4453856b03dd 0x23e07980a48117)) (q (w 0x1c4004808b0019 0x265c3858b9c80e3 0xafc04780f70117 0x24006807105ce) (w 0x20b410e81ae80e3 0xa9c1738247057e 0x2d402e8b01114e 0x1c600480710192)))) (q (q (q (w 0x1ac44f8aff00b9 0x1c40718027006e 0x2e3464a406b8012 0x2ee4024866d057e) (w 0x2404c88610d5a 0x322c4ef404980d6 0xff434a80cb103a 0x1ac0048049105a)) (q (w 0x152004c06b018e 0x97a004c0090102 0x12604882150af2 0x157c03684930045) (w 0x50409180488047 0xf7405c81a30046 0x11cc0b581250846 0x13402080450ca2))) (q (q (w 0x8e004819b022e 0x1262af83470fa1 0x1e2441482850e79 0x22443994055906a) (w 0x8bc39f406b96c2 0x5dc13685ff0502 0x1954010806b00aa 0x1561f386c11772)) (q (w 0x157c05c818f006a 0x8c004800d0092 0x1c64257871a8093 0x8400882070e26) (w 0x63c07b855f006a 0x1741f386c1022e 0x2400680230092 0x842ae818c8043))))) (q (q (q (q (w 0x21a011c00d0012 0x1cfa01ac3fd0d2a 0x126396873d095e 0x174011855f0069) (w 0x2401080b10186 0x282c4b088708043 0x157c5dc86550696 0x5ac23a80b9114e)) (q (w 0x66c08b804d0ca2 0x45a011c009001a 0x157c0044035831e 0x6ac05c805480db) (w 0x8c01a800d0336 0x2c8a01ac06d0042 0x72419981e1076a 0x4940678139094e))) (q (q (w 0x66c08b804501ee 0x8401183fd0d56 0x22010c03500ba 0xf1c0ab40238aba) (w 0x1cca01ac475052e 0x15740c680590092 0x24061805d00da 0x8600680210162)) (q (w 0xc00680230259 0x2082010c021000a 0x2c0c2af802b1222 0x1340df80b7005e) (w 0x63406586d70ca2 0x84004800d018e 0x5c40c402b8046 0x4840d5877d1036)))) (q (q (q (w 0x33436c879503aa 0xa4c215819302da 0x157c0aa85df12de 0x5c408680cb00c6) (w 0x5e063855f001a 0x1fc005809d00dd 0xff434a80c1005e 0x157c08282910526)) (q (w 0x8c0158017001a 0x18a00bc0090042 0x2401080170abe 0x242b08021018e) (w 0x157425686e4802f 0x1dec5b583fd0d3a 0xdc01680e3015e 0x1f32010c0270072))) (q (q (w 0x1f043a787c503ce 0xbe06480208057 0x2cc02c80b50091 0x8c036802f00ba) (w 0x38c004800d0042 0x8600b8027006e 0xb403a402f8196 0x43a024c0270072)) (q (w 0x35c04986fd0866 0x1561fe86ab0d3a 0x1cc01482150121 0x7241d784b10666) (w 0x1841fe869d0126 0x3540e380070b36 0x15423a8ab9036e 0xbc1fe869d0092)))))) (q (q (q (q (q (w 0x2400680210046 0x9c01b802d01c6 0x1e0048561002e 0x260c681070dad) (w 0xe0c4d08523065d 0x52c2578b08802f 0x5c07b803b0162 0x1941c1833103ae)) (q (w 0x15c0938125003a 0x1a54004806d0242 0x494011829d07fa 0xe0c1988127001a) (w 0x260038081000e 0x1e408580b10111 0x49c0e58125003a 0xdc08c8bf0802f))) (q (q (w 0x1e0038009002e 0x17bc5dd82110e45 0x1b940f588d08013 0x17a00ec039005a) (w 0x4c07f85330156 0x9740c8829b0bee 0x3d425086a7034a 0x20d407388548027)) (q (w 0x1cb407387d48043 0x236c07c40238f8e 0x60a014caf704da 0x8b41a7802f836a) (w 0x3e423040398942 0x1409f403b970e 0x42c01b80f707ee 0x16003800d17e2)))) (q (q (q (w 0x1c03e8aa1037d 0x15600380008093 0x9c23980df037d 0x26e42a48173093a) (w 0x14dc5e985391636 0x4e35980f50026 0x218c1fb82810051 0x1d0441e879109f2)) (q (w 0x9c00680990f9e 0x15400985651016 0xa144164013800e 0x1d0441e87910053) (w 0x4c405800d0f9e 0x16617e800c8027 0x492009c0130aca 0x11c0f680eb0222))) (q (q (w 0xc443db899f009a 0x11e01383e30972 0x11d433586ab04a5 0x2c6c15f8a3b05ee) (w 0xa6c0af81a50ab2 0x128400a803904f6 0x4c02a8005000e 0x1e4401d886280bf)) (q (w 0x202c3e78741107a 0x3402a800500be 0x9c488403b8026 0x1d0441e87910052) (w 0x14581880b0f9e 0x4c01d805500ba 0x10343384013801a 0xa043fb8bbd12c2))))) (q (q (q (q (w 0x2ee432a8331001a 0x26b41d983da8053 0xd6c2cc88bb13aa 0x1d1c39f8737023e) (w 0x1a9434e80290e72 0x105c0038b8707fa 0x25343bb403b8662 0x198c215859d0d32)) (q (w 0xcc44ed83ff126a 0x3b4327405f88f6 0x17640b1859d06f2 0xcc42158439087a) (w 0x18ec0e6824c80c3 0x17c13d828700c2 0x1c3c0a1874f05ae 0x1f141ad847b0f1e))) (q (q (w 0x1f1c3e6872d0faa 0x29cc006803b0ede 0x157c1ef80470662 0x11e003855d02de) (w 0x11c39980290f81 0x11e003855f02de 0x1a4433686a500d1 0x69421582970d2e)) (q (w 0x103c13d829b078e 0x8201cc05d0072 0x92c33186a50292 0xa045c38461074a) (w 0x66447e40218866 0x2fc278811f085a 0xc740bb86ab0d6a 0x1d1c39e83fd019a)))) (q (q (q (w 0x1f2a010c00d0042 0xe4010872d022a 0x1402e80e114e6 0x1c2af80470aba) (w 0x221c03540218026 0x157c00680210f82 0x19bc3db40218026 0x4a01cc02701d6)) (q (w 0x25240c040478abe 0x186006801900bf 0x18401d80290e65 0xcc45dd82bf0072) (w 0x10fc31a4029800e 0x1f0439687d30046 0x198c5ce80290ede 0xe402d8b870d4a))) (q (q (w 0x341988bbb057e 0x4c02380070aba 0x4a011c021114e 0xd406b40298aba) (w 0x1a94581805d073a 0x8c1fe8695170e 0x74442a40358042 0x10042f28255028a)) (q (w 0xcb410183710702 0x2e744ac83a70b1a 0x2e1c35281131776 0xe600680cd0d6a) (w 0x645dd82bf00bd 0x157c01c4019801a 0x5d401c40198032 0xd400c87d30abe))))))) (q (q (q (q (q (q (w 0x1745818029000a 0x4c01088a70046 0x4e18d80fc800b 0x66003815502fe) (w 0x58410b80310121 0x128c17583070722 0x26fc07d819d0032 0x4941f081110282)) (q (w 0x10415f810302d6 0x3140ef804d0762 0x6fc0d780570006 0x1f400680270092) (w 0x12001c007000a 0x13ec00940198196 0x290c15f8153033a 0x32c0dc80c7032a))) (q (q (w 0xc003800500fa 0x11c2001c00500ae 0x6fc0d7804d0dde 0x6e406980270092) (w 0x157c00c819d01f6 0x1c002807d0aba 0x5b410086388027 0xe44050801b0122)) (q (w 0x128c0a08129060e 0xf840b581250222 0x1341d88041057e 0x6bc08181ab03be) (w 0x1f40138049037e 0x4c2ae800d000e 0x6e2009c0050006 0xc065801314e6)))) (q (q (q (w 0x1402b8007000a 0xa002c56b0007 0x3c20740138ace 0xfa00cc007033a) (w 0xf6427c8997007a 0xe64068807b006e 0x2e1c33180070ac2 0x3400980030032)) (q (w 0xe6406887cf000a 0x4e00180070ac2 0x4c45381ef0019 0xc1cc80d1000a) (w 0x160018561000e 0x1400b803717e1 0x153c31040038006 0x1440d281690322))) (q (q (w 0x3bc002c003000e 0x4e001800701ea 0x3d200cc3530065 0x1072002c007000a) (w 0xba00dc003000e 0x12840468c190922 0xc00380150096 0x1134288871e8043)) (q (w 0xc003840f0106 0x19c00783148047 0x1c2e3840f0136 0xa0c5b9400f8006) (w 0x33430783a504de 0xe4c046871e8053 0x28c033862109ea 0x15ac0b383150e2a))))) (q (q (q (q (w 0x128400a8c190202 0x1c001800d0042 0xc3405a813e802b 0x2d409580a68043) (w 0x4e4097402f8162 0xfc0d082bf0063 0x2e1c331802f132e 0x342b280150002)) (q (w 0x22a00ac003000e 0x154001800d005e 0x9c0104015802a 0x860018007001a) (w 0x4fa00ac55f0029 0x3405a801d01ee 0x17cc1988003000e 0x5e08c8016803b))) (q (q (w 0x300405a81c10239 0x49c0588331037a 0xce2b28003002a 0x1594019855f0039) (w 0x560018015002e 0xd1200ec13d012d 0x193400c801d132e 0xafc0c88299033e)) (q (w 0xe441ca88a508ea 0x10ac046844b03fe 0x6c009800501ea 0x128400a8003001a) (w 0x840074005800e 0x34002819d0736 0x9c03b4005802a 0x6f2007c007005a)))) (q (q (q (w 0x162009c0030272 0x53a002c005002a 0x94001806f0162 0x40174019800e) (w 0xa000c003000e 0x3dc00c401b8172 0x2c405a801b001e 0xc4001400f8006)) (q (w 0xfc15f8a390033 0x160068001000a 0x21e4274803713f5 0xcbc4cb8c011342) (w 0xe0c0eb80170002 0xc0068005024e 0x8c0334001802a 0x15740004005800e))) (q (q (w 0x12840808004803b 0x16003800d02de 0x12d42ec842b0c7d 0x860138129133e) (w 0x19c416b8afb0e11 0x74c2ce85eb049e 0x5e4010837d1572 0x104c13d88ed0d0a)) (q (w 0x34001800907ce 0x13c02e800701ca 0x740ce80050036 0x1600780150002) (w 0x177406e87fb0351 0x7c00582990a26 0x21409282bf015a 0x1401b8139025e)))))) (q (q (q (w 0x4001800701ca 0x740ce800d001e 0x5d43904005802a 0x2354008831305da) (w 0x2ee43368bdf0826 0xa40154007801a 0x14c02180e3043a 0xafc00381ab01d6)) (q (w 0x2ee434d866d17be 0x6c02e81e107ce 0x74006800f0026 0x129a003c015000a) (w 0x1745ef82bf0032 0x2e1c33686a50036 0x3400280071772 0x60008561001e))) (q (w 0x114037821d0711 0xdc0bb8085024a 0x300409381d7002e 0x540078001065e) (w 0xc05b8003001a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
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
  have u11 := (R u75 Z512 75)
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
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4104,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1182,(R u34 Z2134 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u79 Z344 79),(R u32 Z1400 32),(R u48 Z2341 48),Z3665⟩,⟨(R u79 Z659 79),(R u34 (R u1 Z1668 1) 34),Z2655,Z3884⟩,⟨Z953,(R u34 Z1916 34),Z2920,Z3997⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4122,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1239,(R (R Z2196 u11 11) u59 59),Z3432⟩,⟨(R u75 (R u65 Z434 65) 75),Z1452,(R Z2379 u112 112),Z3745⟩,⟨(R u79 (R u75 Z755 75) 79),Z1765,Z2707,Z3916⟩,⟨(R u82 Z1009 82),(R Z1979 u55 55),Z2968,Z4017⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4147,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1285,Z2252,Z3543⟩,⟨(R u79 (R u75 Z550 75) 79),(R u32 Z1501 32),(R (R u48 Z2461 48) u64 64),Z3803⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1814 34),Z2761,(R Z3936 u56 56)⟩,⟨Z1063,Z2047,Z3071,Z4038⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4163 u56 56),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1331 82),(R Z2299 u61 61),Z3613⟩,⟨Z604,Z1535,(R u98 (R u82 Z2583 82) 98),Z3848⟩,⟨(R u82 Z907 82),Z1877,(R u127 (R u119 Z2840 119) 127),Z3956⟩,⟨(R u82 Z1109 82),Z2096,Z3194,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4109,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1196 32),(R u98 Z2152 98),Z3325⟩,⟨Z378,(R u32 Z1407 32),(R u48 Z2345 48),Z3688⟩,⟨Z671,(R u98 Z1736 98),Z2678,Z3896⟩,⟨Z966,(R u34 Z1923 34),(R (R Z2935 u59 59) u61 61),Z4005⟩⟩,⟨⟨⟨Z173,Z4127,Z173,Z173⟩,Z1248,(R (R Z2217 u111 111) u123 123),Z3456⟩,⟨(R u65 Z449 65),(R (R Z1471 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3760⟩,⟨(R u32 Z789 32),Z1780,(R (R Z2724 u55 55) u61 61),Z3921⟩,⟨Z1021,(R u119 Z1994 119),Z2991,Z4023⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4151,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1293 18),Z2259,Z3561⟩,⟨(R u79 (R u75 Z556 75) 79),Z1507,Z2512,Z3809⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),Z2781,Z3941⟩,⟨Z1075,Z2065,(R (R Z3092 u59 59) u64 64),Z4043⟩⟩,⟨⟨⟨Z310,Z4167,Z310,Z310⟩,(R (R Z1363 u31 31) u59 59),Z2309,Z3617⟩,⟨Z638,(R Z1547 u96 96),Z2597,Z3859⟩,⟨(R u82 Z914 82),Z1887,(R u127 (R u119 Z2847 119) 127),Z3960⟩,⟨(R u82 Z1120 82),Z2109,(R (R Z3199 u61 61) u64 64),Z4062⟩⟩⟩,⟨⟨⟨⟨Z88,Z4113,Z88,Z88⟩,Z1214,(R u98 Z2160 98),Z3335⟩,⟨Z402,Z1424,Z2363,Z3716⟩,⟨Z713,(R u98 Z1742 98),Z2690,Z3902⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),Z2948,(R Z4009 u56 56)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4131,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1262,(R u48 Z2229 48),Z3493⟩,⟨(R u79 (R u75 Z539 75) 79),Z1481,(R u48 Z2446 48),Z3765⟩,⟨(R u32 Z794 32),(R Z1796 u97 97),(R u119 Z2730 119),Z3926⟩,⟨Z1032,(R u48 Z2013 48),Z2997,Z4028⟩⟩,⟨⟨⟨Z275,Z4155,Z275,Z275⟩,(R u18 Z1303 18),(R Z2271 u112 112),Z3577⟩,⟨Z565,(R u32 Z1513 32),(R Z2538 u97 97),Z3817⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1840 98),Z2793,Z3945⟩,⟨(R u18 Z1082 18),Z2076,Z3111,Z4047⟩⟩,⟨⟨(R u79 Z328 79),Z1369,(R (R Z2326 u111 111) u125 125),Z3632⟩,⟨(R u79 Z647 79),(R u32 Z1620 32),(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨Z924,Z1898,(R u119 Z2855 119),Z3984⟩,⟨Z1130,(R Z2115 u97 97),Z3222,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4118,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1232 u96 96),Z2172,Z3357⟩,⟨Z406,Z1440,Z2375,Z3733⟩,⟨Z721,Z1752,Z2697,Z3912⟩,⟨(R u18 Z985 18),Z1958,(R (R Z2961 u123 123) u125 125),Z4013⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4143,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1274,(R u48 Z2236 48),Z3536⟩,⟨(R u79 (R u75 Z545 75) 79),(R (R Z1497 u95 95) u125 125),(R (R u48 Z2456 48) u64 64),Z3794⟩,⟨(R u79 Z804 79),(R u34 Z1802 34),(R u119 Z2739 119),Z3932⟩,⟨Z1046,(R u48 Z2029 48),Z3013,Z4032⟩⟩,⟨⟨⟨Z288,Z4159,Z288,Z288⟩,(R u82 Z1319 82),Z2283,Z3591⟩,⟨(R u75 Z597 75),Z1525,(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨(R u82 Z901 82),Z1855,Z2802,Z3951⟩,⟨(R u18 Z1089 18),Z2086,(R (R Z3120 u123 123) u128 128),Z4053⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1389 u95 95) u123 123),(R u48 Z2331 48),Z3639⟩,⟨Z654,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u119 Z2632 119),Z3880⟩,⟨Z936,Z1905,(R u119 Z2892 119),Z3993⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128),(R Z4095 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4106,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1184 32),(R u98 Z2145 98),Z3317⟩,⟨(R u79 Z346 79),(R u32 Z1401 32),(R u48 Z2342 48),Z3680⟩,⟨(R u79 Z660 79),(R u34 (R u1 Z1669 1) 34),Z2656,Z3885⟩,⟨Z960,(R u34 Z1917 34),Z2932,Z3998⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4123,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1242,(R u75 Z2200 75),Z3441⟩,⟨(R u75 (R u65 Z443 65) 75),Z1464,(R Z2381 u112 112),Z3756⟩,⟨(R u79 (R u75 Z761 75) 79),Z1766,Z2719,Z3917⟩,⟨(R u82 Z1010 82),(R Z1982 u55 55),Z2969,Z4018⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4148,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1286,Z2253,Z3546⟩,⟨(R u79 (R u75 Z551 75) 79),(R u32 Z1502 32),Z2488,Z3805⟩,⟨Z830,(R u98 Z1826 98),Z2762,Z3937⟩,⟨Z1069,Z2053,Z3086,Z4039⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4164 u56 56),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1332 82),(R Z2300 u61 61),Z3614⟩,⟨Z618,Z1536,(R u98 (R u82 Z2586 82) 98),Z3849⟩,⟨(R u82 Z909 82),Z1880,(R u127 (R u119 Z2841 119) 127),(R Z3957 u56 56)⟩,⟨(R u82 Z1113 82),Z2102,Z3195,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4110 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1199 32),(R u98 Z2154 98),Z3327⟩,⟨Z379,(R u32 Z1411 32),Z2354,Z3690⟩,⟨Z694,(R u98 Z1737 98),Z2681,Z3899⟩,⟨Z967,(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61),Z4006⟩⟩,⟨⟨⟨Z184,Z4128,Z184,Z184⟩,Z1254,Z2223,Z3488⟩,⟨(R u65 Z450 65),(R (R Z1473 u31 31) u61 61),(R u63 Z2394 63),Z3762⟩,⟨(R u48 Z790 48),Z1792,(R (R Z2726 u55 55) u61 61),Z3922⟩,⟨Z1023,(R u119 Z2000 119),Z2992,Z4024⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4152,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1297 18),Z2265,Z3572⟩,⟨(R u79 (R u75 Z557 75) 79),Z1509,Z2513,Z3810⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),Z2782,Z3942⟩,⟨Z1076,Z2067,(R (R Z3093 u59 59) u64 64),Z4044⟩⟩,⟨⟨Z316,(R (R (R Z1364 u11 11) u31 31) u59 59),Z2320,Z3618⟩,⟨(R Z640 u15 15),(R Z1552 u96 96),Z2598,Z3860⟩,⟨(R u82 (R Z916 u66 66) 82),Z1892,(R u127 (R u119 Z2849 119) 127),Z3981⟩,⟨(R u82 Z1121 82),(R Z2111 u97 97),(R (R Z3200 u61 61) u64 64),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4114,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1224,(R u98 Z2161 98),Z3337⟩,⟨Z403,Z1429,Z2364,Z3719⟩,⟨Z718,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2691,Z3906⟩,⟨(R u18 Z974 18),(R u98 Z1948 98),Z2958,(R Z4010 u56 56)⟩⟩,⟨⟨⟨Z194,Z4132,Z194,Z194⟩,Z1265,(R u48 Z2230 48),Z3495⟩,⟨(R u75 Z541 75),Z1490,(R u48 Z2448 48),Z3773⟩,⟨(R u48 Z795 48),Z1799,Z2733,Z3928⟩,⟨Z1037,(R u48 Z2016 48),Z2998,Z4029⟩⟩,⟨⟨⟨Z276,Z4156,Z276,Z276⟩,(R u18 Z1305 18),(R Z2275 u112 112),Z3578⟩,⟨Z585,(R u32 Z1514 32),(R Z2539 u97 97),Z3823⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),Z2794,Z3947⟩,⟨(R u18 Z1083 18),Z2077,Z3112,Z4048⟩⟩,⟨⟨(R u79 Z331 79),(R u75 Z1370 75),(R (R Z2328 u111 111) u125 125),Z3633⟩,⟨(R u79 Z648 79),(R u32 Z1623 32),(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨Z926,(R Z1899 u97 97),(R u119 Z2886 119),Z3985⟩,⟨Z1132,(R Z2116 u97 97),Z3223,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4119,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1233 u96 96),(R Z2191 u59 59),Z3384⟩,⟨(R u1 Z423 1),(R Z1441 u96 96),(R Z2376 u112 112),Z3735⟩,⟨Z722,Z1754,Z2699,Z3913⟩,⟨(R u82 Z998 82),Z1959,(R (R Z2964 u123 123) u125 125),Z4014⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4144,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1277,(R u48 Z2240 48),Z3538⟩,⟨(R u75 Z546 75),(R Z1498 u125 125),(R (R u48 Z2458 48) u64 64),Z3799⟩,⟨(R u79 Z805 79),(R u34 Z1810 34),Z2745,Z3933⟩,⟨Z1051,(R Z2034 u56 56),Z3015,Z4033⟩⟩,⟨⟨⟨Z289,Z4160,Z289,Z289⟩,(R u82 Z1323 82),Z2285,Z3595⟩,⟨(R u75 Z598 75),Z1532,(R u34 (R u18 Z2560 18) 34),Z3840⟩,⟨(R u82 Z902 82),Z1866,Z2804,Z3953⟩,⟨(R u18 Z1094 18),Z2088,(R Z3121 u123 123),Z4054⟩⟩,⟨⟨(R u79 Z340 79),Z1394,(R u48 Z2332 48),Z3641⟩,⟨(R u79 Z656 79),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u119 Z2633 119),Z3881⟩,⟨Z949,(R u34 Z1906 34),Z2897,Z3994⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128),Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1187 32),(R u98 Z2148 98),Z3318⟩,⟨Z349,Z1404,(R u48 Z2343 48),Z3684⟩,⟨Z663,(R u34 (R Z1729 u2 2) 34),(R Z2670 u56 56),Z3886⟩,⟨Z963,(R u34 Z1918 34),(R (R Z2933 u59 59) u61 61),Z4002⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4125,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1245,(R u75 Z2205 75),Z3447⟩,⟨(R u75 (R u65 Z446 65) 75),(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3758⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1770,(R (R Z2721 u55 55) u61 61),Z3918⟩,⟨(R u82 Z1011 82),(R Z1983 u55 55),Z2989,Z4020⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4149,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1288,Z2257,Z3553⟩,⟨(R u75 Z554 75),(R u32 Z1503 32),Z2499,Z3806⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),(R Z2776 u56 56),Z3938⟩,⟨Z1070,Z2056,Z3087,Z4040⟩⟩,⟨⟨⟨Z300,Z4165,Z300,Z300⟩,Z1341,(R Z2302 u61 61),Z3615⟩,⟨Z628,Z1545,(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨(R u82 Z910 82),Z1881,(R u127 (R u119 Z2843 119) 127),Z3958⟩,⟨(R u82 Z1114 82),Z2103,Z3196,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4111,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1205 u56 56),(R u98 Z2157 98),Z3328⟩,⟨Z400,(R u32 Z1412 32),Z2361,Z3697⟩,⟨Z695,(R u98 Z1739 98),Z2682,Z3900⟩,⟨Z969,(R u98 Z1937 98),Z2946,Z4007⟩⟩,⟨⟨⟨Z185,(R Z4129 u56 56),Z185,Z185⟩,Z1256,(R u48 Z2224 48),Z3489⟩,⟨(R u65 Z452 65),Z1478,(R u63 Z2396 63),Z3763⟩,⟨(R u48 Z792 48),(R Z1794 u97 97),(R u119 Z2727 119),Z3923⟩,⟨Z1025,(R Z2006 u111 111),Z2994,Z4026⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4153,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1299 18),Z2269,Z3574⟩,⟨(R u75 Z558 75),Z1510,Z2525,Z3813⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),Z2787,Z3943⟩,⟨(R u18 Z1077 18),Z2070,(R (R Z3094 u59 59) u64 64),Z4045⟩⟩,⟨⟨Z319,(R (R (R Z1366 u11 11) u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3619⟩,⟨(R u79 Z645 79),(R u32 Z1617 32),(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨Z917,Z1893,(R u127 (R u119 Z2850 119) 127),Z3982⟩,⟨Z1126,(R Z2112 u97 97),(R (R Z3201 u61 61) u64 64),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4116,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1227,(R u98 Z2163 98),Z3339⟩,⟨Z404,Z1430,Z2365,Z3722⟩,⟨Z719,Z1746,Z2693,Z3907⟩,⟨(R u18 Z981 18),(R u98 Z1949 98),(R (R Z2959 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4141,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1268,Z2233,Z3496⟩,⟨(R u79 (R u75 Z543 75) 79),(R (R Z1495 u95 95) u125 125),(R u48 Z2450 48),Z3787⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z1800 34),Z2736,Z3929⟩,⟨Z1038,(R u48 Z2020 48),Z3003,(R Z4030 u56 56)⟩⟩,⟨⟨⟨Z281,Z4157,Z281,Z281⟩,(R u18 Z1306 18),Z2276,Z3579⟩,⟨(R Z588 u11 11),(R u32 Z1515 32),Z2541,Z3830⟩,⟨(R u18 Z894 18),Z1852,Z2795,Z3949⟩,⟨(R u18 Z1087 18),Z2080,(R (R Z3118 u123 123) u128 128),Z4049⟩⟩,⟨⟨Z332,(R u75 Z1375 75),Z2329,Z3635⟩,⟨Z650,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u119 Z2621 119),Z3874⟩,⟨Z934,(R Z1901 u97 97),(R u119 Z2889 119),Z3986⟩,⟨(R (R Z1151 u31 31) u55 55),Z2117,(R (R Z3224 u125 125) u128 128),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R Z4120 u56 56),(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1235,(R (R Z2193 u11 11) u59 59),Z3392⟩,⟨(R u1 Z424 1),(R Z1446 u96 96),(R Z2377 u112 112),Z3739⟩,⟨(R u79 (R u75 Z751 75) 79),Z1763,Z2700,(R Z3914 u56 56)⟩,⟨(R u82 Z999 82),Z1962,Z2965,Z4015⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4145 u56 56),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1280,(R u48 Z2241 48),Z3540⟩,⟨(R u75 Z547 75),(R (R Z1499 u95 95) u125 125),(R (R u48 Z2459 48) u64 64),Z3800⟩,⟨(R u79 Z808 79),(R u34 Z1811 34),(R Z2751 u125 125),Z3934⟩,⟨Z1057,Z2041,Z3016,Z4034⟩⟩,⟨⟨⟨Z293,Z4161,Z293,Z293⟩,(R u82 Z1325 82),Z2294,Z3596⟩,⟨(R u75 Z600 75),Z1533,(R u34 (R u18 Z2561 18) 34),Z3841⟩,⟨(R u82 Z903 82),Z1867,(R u127 (R u119 Z2834 119) 127),Z3954⟩,⟨(R u82 Z1103 82),Z2091,(R (R Z3122 u123 123) u128 128),Z4055⟩⟩,⟨⟨(R u79 Z341 79),(R u32 Z1395 32),(R u48 Z2333 48),Z3644⟩,⟨(R u79 Z657 79),(R u34 (R u1 Z1663 1) 34),(R Z2644 u123 123),Z3882⟩,⟨Z951,(R u34 Z1910 34),(R Z2911 u128 128),Z3995⟩,⟨(R u119 Z1168 119),(R u34 Z2131 34),(R Z3228 u125 125),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4108,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1190 32),(R u98 Z2151 98),Z3319⟩,⟨Z377,(R u32 Z1406 32),(R u48 Z2344 48),Z3686⟩,⟨Z664,(R u98 Z1735 98),(R Z2673 u56 56),Z3895⟩,⟨Z964,(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),Z4003⟩⟩,⟨⟨⟨Z172,Z4126,Z172,Z172⟩,Z1247,(R u75 Z2211 75),Z3451⟩,⟨(R u75 (R u65 Z447 65) 75),(R (R Z1470 u31 31) u61 61),(R u63 (R u48 Z2388 48) 63),Z3759⟩,⟨Z777,Z1777,(R (R Z2722 u55 55) u61 61),Z3920⟩,⟨(R u82 Z1012 82),(R Z1984 u55 55),Z2990,Z4022⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4150,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1290 18),Z2258,Z3560⟩,⟨(R u79 (R u75 Z555 75) 79),(R u32 Z1504 32),Z2511,Z3808⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),(R Z2779 u56 56),Z3939⟩,⟨Z1072,Z2064,Z3091,Z4042⟩⟩,⟨⟨⟨Z307,Z4166,Z307,Z307⟩,Z1343,Z2307,Z3616⟩,⟨Z637,Z1546,Z2594,Z3858⟩,⟨(R u82 Z912 82),Z1886,(R u127 (R u119 Z2846 119) 127),Z3959⟩,⟨(R u82 Z1119 82),Z2106,(R (R Z3198 u61 61) u64 64),(R Z4061 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4112,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1211,(R u98 Z2158 98),Z3333⟩,⟨Z401,(R u32 Z1413 32),Z2362,Z3703⟩,⟨Z707,(R u98 Z1740 98),Z2683,Z3901⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),Z2947,Z4008⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4130,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1259,(R u48 Z2228 48),Z3491⟩,⟨(R Z509 u66 66),Z1479,(R u63 Z2399 63),Z3764⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z1795 u97 97),(R u119 Z2729 119),Z3924⟩,⟨Z1027,Z2011,Z2995,Z4027⟩⟩,⟨⟨⟨Z244,(R Z4154 u56 56),Z244,Z244⟩,(R u18 Z1302 18),(R Z2270 u112 112),Z3575⟩,⟨(R u75 Z562 75),(R u32 Z1512 32),(R Z2537 u97 97),Z3816⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),Z2788,Z3944⟩,⟨(R u18 Z1081 18),Z2074,(R (R Z3096 u59 59) u64 64),(R Z4046 u56 56)⟩⟩,⟨⟨(R Z322 u15 15),(R (R (R Z1367 u11 11) u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3620⟩,⟨(R u79 Z646 79),(R u32 Z1618 32),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨Z922,Z1894,(R u127 (R u119 Z2852 119) 127),Z3983⟩,⟨Z1129,(R Z2114 u97 97),Z3220,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4117,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1230 u96 96),Z2170,Z3341⟩,⟨Z405,Z1436,Z2374,Z3724⟩,⟨Z720,Z1751,Z2696,Z3908⟩,⟨(R u18 Z983 18),Z1955,(R (R Z2960 u123 123) u125 125),Z4012⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4142,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1273,(R u48 Z2235 48),Z3521⟩,⟨(R u79 (R u75 Z544 75) 79),(R (R Z1496 u95 95) u125 125),(R u48 Z2453 48),Z3789⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z1801 34),(R u119 Z2738 119),Z3930⟩,⟨Z1043,(R u48 Z2026 48),Z3004,Z4031⟩⟩,⟨⟨⟨Z287,(R Z4158 u56 56),Z287,Z287⟩,(R u82 Z1316 82),Z2281,Z3589⟩,⟨(R u75 Z594 75),(R u32 Z1516 32),(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨(R u18 (R Z900 u2 2) 18),Z1854,Z2799,Z3950⟩,⟨(R u18 Z1088 18),Z2083,(R (R Z3119 u123 123) u128 128),Z4051⟩⟩,⟨⟨(R u79 Z334 79),(R u75 Z1381 75),(R u48 Z2330 48),Z3637⟩,⟨Z652,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2623,Z3875⟩,⟨Z935,(R Z1903 u97 97),(R u119 Z2891 119),Z3991⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2119 34),(R (R Z3225 u125 125) u128 128),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4121,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1236,(R (R Z2195 u11 11) u59 59),Z3397⟩,⟨(R u1 Z426 1),Z1447,(R Z2378 u112 112),Z3741⟩,⟨(R u79 Z752 79),Z1764,Z2706,Z3915⟩,⟨(R u82 Z1007 82),Z1971,Z2966,Z4016⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4146 u56 56),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1282,(R u48 Z2242 48),Z3542⟩,⟨(R u75 Z548 75),Z1500,(R (R u48 Z2460 48) u64 64),Z3801⟩,⟨Z814,(R u34 Z1813 34),Z2753,Z3935⟩,⟨Z1058,Z2044,Z3017,Z4036⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4162 u56 56),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1329 82),(R Z2297 u61 61),Z3602⟩,⟨(R u75 Z601 75),Z1534,(R u98 (R u82 Z2577 82) 98),Z3847⟩,⟨(R u82 Z906 82),Z1868,(R u127 (R u119 Z2837 119) 127),Z3955⟩,⟨(R u82 Z1107 82),Z2093,Z3177,Z4057⟩⟩,⟨⟨(R u79 Z343 79),(R u32 Z1399 32),Z2339,Z3661⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1666 1) 34),Z2647,Z3883⟩,⟨Z952,(R u34 Z1911 34),Z2912,Z3996⟩,⟨(R Z1176 u95 95),(R u34 Z2132 34),(R Z3229 u128 128),Z4103⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
