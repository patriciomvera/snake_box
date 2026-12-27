import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2577435 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 119858981978166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167022219) (lf 6241820755) (lf 13872528070710125199448)) (node (node (lf 43433863553039) (lf 123159932829786) (lf 43433863553039) (lf 43433863553039)) (lf 1482805) (lf 12765570287955625001034) (lf 3359035)) (node (lf 118209782161559) (lf 2072757) (lf 63229100089443) (lf 3506547)) (node (lf 10335993998) (lf 58829979607051) (lf 139104396091627) (lf 10469531676))) (node (node (node (lf 9597689991) (lf 12483076154) (lf 9597689991) (lf 9597689991)) (lf 25841409253391) (lf 12617996332616565440534) (lf 14020102025498824900700)) (node (node (lf 3288473609) (lf 138553498501216) (lf 3288473609) (lf 3288473609)) (lf 1396146674501828646) (lf 68725987057755) (lf 3457359)) (node (lf 119309428007063) (lf 1728707) (lf 2007269) (lf 3383707)) (node (lf 1482915) (lf 7315497035) (lf 1892559) (lf 12214255651))) (node (node (node (lf 92919001325703) (lf 1597541) (lf 92919001325703) (lf 92919001325703)) (lf 11879702697) (lf 66526963769429) (lf 3293443)) (node (node (lf 10134659219) (lf 138553901154406) (lf 10134659219) (lf 10134659219)) (lf 66524279136281) (lf 139103053766813) (lf 3473755)) (node (lf 10537361547) (lf 56630687899719) (lf 1908841) (lf 123154966773776)) (node (lf 100617059377319) (lf 13893165199) (lf 134706483585203) (lf 1876131))) (node (node (node (lf 13624369291) (lf 126457662455886) (lf 13624369291) (lf 13624369291)) (lf 63225878470707) (lf 136903762026649) (lf 3178789)) (node (lf 954862087519273109) (lf 172627285393450) (lf 6510338127) (lf 3506535)) (node (lf 10478164982626875818004) (lf 598087) (lf 58830516477995) (lf 117657945423896)) (node (lf 11879653513) (lf 102158438002440724053245970) (lf 112434676557187076642734132) (lf 117659421818926)))) (node (node (node (node (lf 1597575) (lf 126456051843126) (lf 1597575) (lf 1597575)) (lf 8633913991695749628042) (lf 14832804051) (lf 136905641238713)) (node (node (lf 9731956871) (lf 128657491050586) (lf 9731956871) (lf 9731956871)) (lf 12416622771) (lf 121510733439179) (lf 3506491)) (node (lf 12282159239) (lf 16980025501) (lf 133606435250403) (lf 3375481)) (node (lf 53328528744465) (lf 129207314784459) (lf 139104396091597) (lf 119857237147676))) (node (node (node (lf 10134610055) (lf 16107651130) (lf 10134610055) (lf 10134610055)) (lf 1360112928808026126) (lf 118211661586583) (lf 139104664527069)) (node (node (lf 79724123619464) (lf 15705350250) (lf 79724123619464) (lf 79724123619464)) (lf 101717107957911) (lf 53332555767837) (lf 3293523)) (node (lf 972878684850667668) (lf 1679555) (lf 1612345848116068390) (lf 3506559)) (node (lf 1482925) (lf 15906480331) (lf 16175177961) (lf 1597475))) (node (node (node (lf 900812294652502150) (lf 15705071722) (lf 900812294652502150) (lf 900812294652502150)) (lf 16174686381) (lf 103972048137830297449857048) (lf 3449251)) (node (node (lf 14161207443) (lf 138554169589866) (lf 14161207443) (lf 14161207443)) (lf 12416639129) (lf 123709890863261) (lf 3318163)) (node (lf 120407060603019) (lf 56630687883271) (lf 13282196222757233557544) (lf 16107307024)) (node (lf 127005875298439) (lf 6510207049) (lf 134156727763122) (lf 15704809578))) (node (node (node (lf 86321394720907) (lf 136353267253326) (lf 86321394720907) (lf 86321394720907)) (lf 92487031319405306755432466) (lf 136903761928345) (lf 3440943)) (node (lf 30238247673863) (lf 12550824107) (lf 1843297) (lf 3309929)) (node (lf 121506572230805) (lf 7047159881) (lf 1630361895557480490) (lf 15369175064)) (node (lf 15637749897) (lf 118211795902611) (lf 139104664576213) (lf 15369355310)))) (node (node (node (node (lf 1335443) (lf 136351656640566) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 16443449557) (lf 136905574121656)) (node (node (lf 11745222795) (lf 138553095848026) (lf 11745222795) (lf 11745222795)) (lf 1515701) (lf 120960977617098) (lf 3178821)) (node (lf 7896026202252887867526) (lf 1507504) (lf 1876069) (lf 3506553)) (node (lf 811043) (lf 129206509461643) (lf 9298240007367613317292) (lf 126454307012636))) (node (node (node (lf 13355901063) (lf 13825065027) (lf 13355901063) (lf 13355901063)) (lf 11745452175) (lf 118761685827734) (lf 139104597410012)) (node (node (lf 96766755176584) (lf 16242221170) (lf 96766755176584) (lf 96766755176584)) (lf 101167352135830) (lf 68725718491165) (lf 3424599)) (node (lf 32437539397651) (lf 1876169) (lf 128108608643239) (lf 10939924496)) (node (lf 1368103) (lf 1695823) (lf 64329148555347) (lf 13825761358))) (node (node (node (lf 5033517067) (lf 16241942642) (lf 5033517067) (lf 5033517067)) (lf 132503030800529) (lf 123709622509769) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 136355683172466) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711622837) (lf 9298167940976811344076) (lf 3490145)) (node (lf 12550627467) (lf 118210990497927) (lf 136905372803273) (lf 85772107743256)) (node (lf 7046766631) (lf 1728595) (lf 2007157) (lf 16241680498))) (node (node (node (lf 112711552868493) (lf 14362124374) (lf 112711552868493) (lf 112711552868493)) (lf 133603213615283) (lf 9150562459341049888920) (lf 3162419)) (node (lf 47832446984199) (lf 1532085) (lf 6510288929) (lf 3457387)) (node (lf 14832345229) (lf 14564270217) (lf 129207851638955) (lf 133051108442136)) (node (lf 58827831877675) (lf 133605092909203) (lf 136905641074869) (lf 133052584837166)))) (node (node (node (node (lf 1543626759) (lf 113262180548666) (lf 1543626759) (lf 1543626759)) (lf 1417357) (lf 1761367) (lf 2072701)) (node (node (lf 13892968591) (lf 128657893703776) (lf 13892968591) (lf 13892968591)) (lf 1499191) (lf 120410617757850) (lf 3293509)) (node (lf 84628054252200188107210772) (lf 680003) (lf 958565) (lf 3391869)) (node (lf 1859747) (lf 8634058123378647646346) (lf 1974447) (lf 136349911810076))) (node (node (node (lf 40133852274697) (lf 14630469699) (lf 40133852274697) (lf 40133852274697)) (lf 26941189365777) (lf 53332287348809) (lf 8658067553)) (node (node (lf 5570224147) (lf 128658296356966) (lf 5570224147) (lf 5570224147)) (lf 31339772813337) (lf 139103322218715) (lf 3178841)) (node (lf 50031738724379) (lf 1026937276964864194) (lf 15504007335) (lf 13087408144)) (node (lf 30239724199943) (lf 43435743043599) (lf 1666395641519816754) (lf 14631067738))) (node (node (node (lf 10403045515) (lf 119860592590926) (lf 10403045515) (lf 10403045515)) (lf 32439284441139) (lf 119311441666201) (lf 3178773)) (node (lf 10182981059645553156114) (lf 136901614182553) (lf 9298154428528259072156) (lf 3309923)) (node (lf 120409073868939) (lf 7896134315035445444742) (lf 9150634525732254580904) (lf 100065759117336)) (node (lf 12416524455) (lf 63228026216531) (lf 68727597867093) (lf 102266258800686))) (node (node (node (lf 25839664226315) (lf 16107880534) (lf 25839664226315) (lf 25839664226315)) (lf 6863008549520194945170) (lf 52233044189267) (lf 3424567)) (node (lf 12282175639) (lf 16980074677) (lf 1843420) (lf 3285391)) (node (lf 10335993998) (lf 58829174317131) (lf 68726792478765) (lf 10940022812)) (node (lf 58827831861259) (lf 8929206032956583854226) (lf 2039929) (lf 12214362166))))) (node (node (node (node (node (lf 1138823) (lf 123157516910646) (lf 1138823) (lf 1138823)) (lf 6862972516324592599178) (lf 7852433491) (lf 13872528070710125068344)) (node (node (lf 43433863536651) (lf 14630559834) (lf 43433863536651) (lf 43433863536651)) (lf 3825639475) (lf 12765570287955625000986) (lf 3391803)) (node (lf 12282159251) (lf 1417373) (lf 106993846205060452603936802) (lf 3277173)) (node (lf 18143888220177) (lf 99739700883462732043010058) (lf 132507057873101) (lf 13087506460))) (node (node (node (lf 10134560903) (lf 15369453626) (lf 10134560903) (lf 10134560903)) (lf 1360113478899417126) (lf 119311441748167) (lf 1711438235534524524)) (node (node (lf 3288604689) (lf 15435874405) (lf 3288604689) (lf 3288604689)) (lf 1396146674501828630) (lf 53332555816989) (lf 3490127)) (node (lf 119309428007049) (lf 1859779) (lf 1892455) (lf 3408255)) (node (lf 1417385) (lf 761933) (lf 1892527) (lf 12215148598))) (node (node (node (lf 110511187435657) (lf 1876163) (lf 110511187435657) (lf 110511187435657)) (lf 11879702673) (lf 53332287332377) (lf 3326211)) (node (node (lf 10403094675) (lf 16108044394) (lf 10403094675) (lf 10403094675)) (lf 12416639157) (lf 139103322218709) (lf 3490139)) (node (lf 12550643867) (lf 56630687948871) (lf 66527500755017) (lf 15369109520)) (node (lf 127005875314855) (lf 113813011087502) (lf 133605898215603) (lf 15435874339))) (node (node (node (lf 15944059559947) (lf 128656685744206) (lf 15944059559947) (lf 15944059559947)) (lf 63225610002451) (lf 136904298930377) (lf 3309861)) (node (lf 1237015) (lf 172627285393434) (lf 6376087639) (lf 3539303)) (node (lf 10478164982626875817996) (lf 7047028807) (lf 1630362445917470794) (lf 119856968712216)) (node (lf 15637815465) (lf 102158438020455122562727954) (lf 139104933028083) (lf 119858445107246)))) (node (node (node (node (lf 1204363) (lf 128655075131446) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 16443416787) (lf 136905641107641)) (node (node (lf 96216999387271) (lf 16107913306) (lf 96216999387271) (lf 96216999387271)) (lf 1482931) (lf 121510733439131) (lf 3522875)) (node (lf 14429642887) (lf 16979959965) (lf 8634112179769926238370) (lf 3408249)) (node (lf 319523) (lf 120410282221707) (lf 139104396091565) (lf 123155772080156))) (node (node (node (lf 11208351879) (lf 133053390143546) (lf 11208351879) (lf 11208351879)) (lf 97318524510351) (lf 118761685926086) (lf 16980549869)) (node (node (lf 792713258540826760) (lf 1966181) (lf 792713258540826760) (lf 792713258540826760)) (lf 100617327796375) (lf 68725987057741) (lf 3342675)) (node (lf 972878684850667656) (lf 1745091) (lf 1612345298024710182) (lf 3539327)) (node (lf 1876141) (lf 15906611405) (lf 16175145137) (lf 1335363))) (node (node (node (lf 1138699) (lf 1966147) (lf 1138699) (lf 1138699)) (lf 132503030833297) (lf 123709622509781) (lf 3482023)) (node (node (lf 12013756563) (lf 16242311282) (lf 12013756563) (lf 12013756563)) (lf 16711622839) (lf 139103322218653) (lf 3375457)) (node (lf 120409073885339) (lf 118211393167559) (lf 136905372803303) (lf 133050571571216)) (node (lf 8486285992611741450374) (lf 5302198289) (lf 1099011914909499570) (lf 1966115))) (node (node (node (lf 95117487743115) (lf 138552290541646) (lf 95117487743115) (lf 95117487743115)) (lf 102816619602099) (lf 9150593986187843240136) (lf 3457327)) (node (lf 47830433718279) (lf 12550824091) (lf 6510321753) (lf 3342697)) (node (lf 10537361549) (lf 14564270279) (lf 15906726091) (lf 126454038577176)) (node (lf 1400875) (lf 133605361361107) (lf 139104664576181) (lf 126455514972206)))) (node (node (node (node (lf 1597587) (lf 138550679928886) (lf 1597587) (lf 1597587)) (lf 1417387) (lf 14564368533) (lf 136905573990584)) (node (node (lf 13892706443) (lf 15033213024) (lf 13892706443) (lf 13892706443)) (lf 16443187381) (lf 990912328639266970) (lf 3195205)) (node (lf 1253401) (lf 1597507) (lf 827491) (lf 3187075)) (node (lf 1368227) (lf 129207314768011) (lf 1974507) (lf 128653330300956))) (node (node (node (lf 13356032135) (lf 13826023502) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 118211594469526) (lf 1056863)) (node (node (lf 1204243) (lf 16643981413) (lf 1204243) (lf 1204243)) (lf 101167352037526) (lf 105181121517887267174711324) (lf 3473751)) (node (lf 50029725442067) (lf 1745101) (lf 15638257863) (lf 95667175669776)) (node (lf 30239724216359) (lf 5302214727) (lf 64329148424243) (lf 14362001443))) (node (node (node (lf 9597722763) (lf 16644595832) (lf 9597722763) (lf 9597722763)) (lf 16174686353) (lf 136904298930391) (lf 3424519)) (node (node (lf 15944596496403) (lf 138554706460786) (lf 15944596496403) (lf 15944596496403)) (lf 12416524441) (lf 8265136760400524181660) (lf 3514795)) (node (lf 14698111115) (lf 127008023109831) (lf 136905372803241) (lf 10200834072)) (node (lf 7046832169) (lf 50033618231379) (lf 68727597867123) (lf 16644333688))) (node (node (node (lf 918828891648401546) (lf 15369683030) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213631667) (lf 9150593986187843141784) (lf 3309875)) (node (lf 10268893331) (lf 1532077) (lf 106390194929471084095537184) (lf 3244397)) (node (lf 990878240020267148) (lf 15638012041) (lf 1062978719843958954) (lf 136349643374616)) (node (lf 32438747488267) (lf 133605361344659) (lf 9150688575524852891828) (lf 136351119769646)))) (node (node (node (node (lf 2617368583) (lf 117660227125306) (lf 2617368583) (lf 2617368583)) (lf 1941677) (lf 12617996333166656897094) (lf 70926889558125)) (node (node (lf 7600842263877932630150) (lf 16107962464) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 31339772796967) (lf 1810525) (lf 3342661)) (node (lf 84628054252200188107210760) (lf 811075) (lf 1876195) (lf 3416479)) (node (lf 10773348927599370633250) (lf 8634058124478159274122) (lf 1925351) (lf 138548935098396))) (node (node (node (lf 84122371432583) (lf 14631329882) (lf 84122371432583) (lf 84122371432583)) (lf 26941189333009) (lf 66526963769431) (lf 8658034785)) (node (node (lf 3422773267) (lf 16108011622) (lf 3422773267) (lf 3422773267)) (lf 66524279136309) (lf 123709890977949) (lf 3359067)) (node (lf 50031738707987) (lf 1630279) (lf 127008828350631) (lf 113259361976336)) (node (lf 56628540203047) (lf 12322848423038629232654) (lf 1666395641519685682) (lf 15033172003))) (node (node (node (lf 11476787339) (lf 123159127523406) (lf 11476787339) (lf 11476787339)) (lf 63225610018867) (lf 136903762043033) (lf 3375385)) (node (lf 86321931657363) (lf 9150418326558640242840) (lf 9298167940976408625308) (lf 3342691)) (node (lf 8043618171440365453450) (lf 8486430125394151096454) (lf 9150666052578913616040) (lf 102264782405656)) (node (lf 11342766217) (lf 50033618214931) (lf 68727597867061) (lf 11677491246))) (node (node (node (lf 43431850270731) (lf 133055269191766) (lf 43431850270731) (lf 43431850270731)) (lf 8929061901273753084066) (lf 51133398278219) (lf 3473719)) (node (lf 14429659287) (lf 16980074669) (lf 1843416) (lf 3482023)) (node (lf 1261718) (lf 58829979639883) (lf 59930564993069) (lf 95667980976156)) (node (lf 129205167038635) (lf 8929206034056095482002) (lf 70926621122665) (lf 13087719478))))) (node (node (node (node (node (lf 1204359) (lf 12214640694) (lf 1204359) (lf 1204359)) (lf 8633859947400709554314) (lf 7852499029) (lf 13872528070709319761976)) (node (node (lf 43433863536647) (lf 15369715802) (lf 43433863536647) (lf 43433863536647)) (lf 7852171315) (lf 12765570287955624935450) (lf 3440955)) (node (lf 14429642899) (lf 2072749) (lf 106994141352965631956762658) (lf 3309941)) (node (lf 53328528777241) (lf 120410416455883) (lf 139104127639757) (lf 113260167282716))) (node (node (node (lf 11208302727) (lf 126456320278586) (lf 11208302727) (lf 11208302727)) (lf 1360113478899417102) (lf 119311441748119) (lf 1711438235534524508)) (node (node (lf 97316511015049) (lf 15436914790) (lf 97316511015049) (lf 97316511015049)) (lf 1396146674501730326) (lf 68725718605853) (lf 3162451)) (node (lf 828746454143238280) (lf 11953940565911115726914) (lf 1612345848116297798) (lf 3441023)) (node (lf 1482921) (lf 893005) (lf 1695919) (lf 12482723875))) (node (node (node (lf 110512261177481) (lf 15435874371) (lf 110512261177481) (lf 110512261177481)) (lf 16174686383) (lf 66526963769417) (lf 3350935)) (node (node (lf 10403111059) (lf 133056611369066) (lf 10403111059) (lf 10403111059)) (lf 136901614297269) (lf 123709890928797) (lf 3539291)) (node (lf 14698127515) (lf 47834057990151) (lf 66527500754985) (lf 126453501706256)) (node (lf 100617059360903) (lf 6510207053) (lf 134156727894226) (lf 15436374118))) (node (node (node (lf 24740957921293) (lf 16107814990) (lf 24740957921293) (lf 24740957921293)) (lf 63225878437907) (lf 123709622395033) (lf 3326245)) (node (lf 30238247673875) (lf 172627285327898) (lf 6376087631) (lf 3211625)) (node (lf 86322065875085) (lf 729161) (lf 1630362445917470762) (lf 123155503644696)) (node (lf 12416524425) (lf 120410953392339) (lf 136905641320661) (lf 123156980039726)))) (node (node (node (node (lf 1335435) (lf 16107618358) (lf 1335435) (lf 1335435)) (lf 7315234859) (lf 14295916693) (lf 136904835801273)) (node (node (lf 11745239183) (lf 133055537627226) (lf 11745239183) (lf 11745239183)) (lf 12148170901) (lf 121510733373595) (lf 3350935)) (node (lf 14429905047) (lf 1135009372759752860) (lf 8929260084949279064226) (lf 3424633)) (node (lf 352291) (lf 129207314800843) (lf 8855504637150434525356) (lf 10469810204))) (node (node (node (lf 13355835527) (lf 136351925076026) (lf 13355835527) (lf 13355835527)) (lf 11879702695) (lf 972895731106496662) (lf 16980549853)) (node (node (lf 96766755192972) (lf 1966309) (lf 96766755192972) (lf 96766755192972)) (lf 828762948696850582) (lf 53332555702301) (lf 3359063)) (node (lf 972878684850651272) (lf 1679561) (lf 15638257891) (lf 83572547584016)) (node (lf 1876149) (lf 14832738445) (lf 132506990739632) (lf 1597603))) (node (node (node (lf 1812062219) (lf 1966275) (lf 1812062219) (lf 1812062219)) (lf 11879653521) (lf 136903762043093) (lf 3514795)) (node (node (lf 14161240211) (lf 16644964472) (lf 14161240211) (lf 14161240211)) (lf 136901614297257) (lf 139103053717661) (lf 3408225)) (node (lf 12550627475) (lf 113812943986823) (lf 136904835915977) (lf 136349106503696)) (node (lf 8486322021408760414342) (lf 6510206993) (lf 1099011914909499570) (lf 1966243))) (node (node (node (lf 95118293082253) (lf 119861129461846) (lf 95118293082253) (lf 95118293082253)) (lf 100617462112403) (lf 8265118743802991411352) (lf 3506479)) (node (lf 47832447000599) (lf 12550758555) (lf 53332555800609) (lf 3359083)) (node (lf 14832345243) (lf 13490512009) (lf 15772442827) (lf 128653061865496)) (node (lf 32438747504683) (lf 133605361377491) (lf 139104933028053) (lf 128654538260526)))) (node (node (node (node (lf 873787397950750854) (lf 12482797626) (lf 873787397950750854) (lf 873787397950750854)) (lf 1450157) (lf 16443482325) (lf 136904768684216)) (node (node (lf 11745222791) (lf 15369764960) (lf 11745222791) (lf 11745222791)) (lf 1482901) (lf 120960977617050) (lf 3227973)) (node (lf 31338296188951) (lf 581699) (lf 860261) (lf 3219847)) (node (lf 1400995) (lf 8043708269824413548682) (lf 1974503) (lf 16107405340))) (node (node (node (lf 7305658333200028598407) (lf 14362001475) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 792729753094504590) (lf 1777753) (lf 25636634718)) (node (node (lf 1812127763) (lf 16644874360) (lf 1812127763) (lf 1812127763)) (lf 100617260679318) (lf 123709890978005) (lf 3490135)) (node (lf 32437539397643) (lf 1876173) (lf 15638257831) (lf 100065222246416)) (node (lf 56628003282983) (lf 5302214671) (lf 63228563054643) (lf 14362632278))) (node (node (node (lf 10403029131) (lf 16913031292) (lf 10403029131) (lf 10403029131)) (lf 8855234388183685070992) (lf 123709622509721) (lf 3522823)) (node (node (lf 29139004497941) (lf 138555109113976) (lf 29139004497941) (lf 29139004497941)) (lf 16711622825) (lf 9298167940976811344028) (lf 3162467)) (node (lf 14698373275) (lf 118211393151111) (lf 132506789159081) (lf 10939990040)) (node (lf 7046897705) (lf 63227757764691) (lf 66528306159669) (lf 16912769148))) (node (node (node (lf 918828892453707914) (lf 126458199326806) (lf 918828892453707914) (lf 918828892453707914)) (lf 133602945163411) (lf 9150593986187708924056) (lf 3359031)) (node (lf 118207768879251) (lf 1532061) (lf 15101296856) (lf 3309933)) (node (lf 10403111055) (lf 1663051) (lf 1941613) (lf 138548666662936)) (node (lf 58827831894059) (lf 8043744303020015894674) (lf 9298262528114529304756) (lf 138550143057966)))) (node (node (node (node (lf 4764852231) (lf 119859250413626) (lf 4764852231) (lf 4764852231)) (lf 1433647) (lf 12617996333166656897046) (lf 70926889492573)) (node (node (lf 1187857) (lf 133055940280416) (lf 1187857) (lf 1187857)) (lf 31339772796951) (lf 53332555817045) (lf 3162443)) (node (lf 101715094462613) (lf 1630403) (lf 1908965) (lf 3539325)) (node (lf 1384611) (lf 1679437) (lf 1925327) (lf 11677319203))) (node (node (node (lf 92918464454791) (lf 15033983072) (lf 92918464454791) (lf 92918464454791)) (lf 11879702701) (lf 53332287348761) (lf 3162371)) (node (node (lf 5570256915) (lf 133056342933606) (lf 5570256915) (lf 5570256915)) (lf 31339772715033) (lf 139103053766869) (lf 3391835)) (node (lf 50031738707979) (lf 47834058006599) (lf 15503777959) (lf 117657408552976)) (node (lf 56628003266567) (lf 113813078204559) (lf 1666395090623021106) (lf 15033720928))) (node (node (node (lf 13624270987) (lf 13825253454) (lf 13624270987) (lf 13624270987)) (lf 63225878454323) (lf 136904298930389) (lf 3490073)) (node (lf 954862087250813074) (lf 1531963) (lf 6510338139) (lf 3424615)) (node (lf 1286173) (lf 8486466154191170060422) (lf 1925227) (lf 13087473688)) (node (lf 15637749927) (lf 63228026183699) (lf 112434528969722038816768052) (lf 13087653934))) (node (node (node (lf 25839664226311) (lf 136353804124246) (lf 25839664226311) (lf 25839664226311)) (lf 8929043885775664726162) (lf 51133398278171) (lf 3506487)) (node (lf 100615582834823) (lf 16980074653) (lf 15101296856) (lf 3391859)) (node (lf 1261710) (lf 50033081278475) (lf 13429720636300764741676) (lf 100066027552796)) (node (lf 102816082649227) (lf 1744981) (lf 66528306077785) (lf 113261912113206))))) (node (node (node (node (node (lf 1335431) (lf 15369420854) (lf 1335431) (lf 1335431)) (lf 8633913990596238000266) (lf 14564368595) (lf 136905641238745)) (node (node (lf 9731956875) (lf 126458467762266) (lf 9731956875) (lf 9731956875)) (lf 7852204085) (lf 12765570287405265141786) (lf 3473723)) (node (lf 118209782145171) (lf 2072733) (lf 106994141370980030466244642) (lf 3252619)) (node (lf 53328528777233) (lf 129206509478091) (lf 130307900154029) (lf 117658213859356))) (node (node (node (lf 13355786375) (lf 128655343566906) (lf 13355786375) (lf 13355786375)) (lf 1360113478899384334) (lf 119311441649815) (lf 1711438235534458972)) (node (node (lf 792713258540826760) (lf 15704342629) (lf 792713258540826760) (lf 792713258540826760)) (lf 1396146124410372118) (lf 68725987057749) (lf 3277139)) (node (lf 972861642219094152) (lf 1646787) (lf 1612345848116297766) (lf 3473791)) (node (lf 1876137) (lf 14832738507) (lf 1080992568866095278) (lf 12483584058))) (node (node (node (lf 900812294115631238) (lf 15436636262) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686289) (lf 66526963769369) (lf 3416479)) (node (node (lf 12013723795) (lf 136355146301546) (lf 12013723795) (lf 12013723795)) (lf 12416639145) (lf 139103322218701) (lf 3244381)) (node (lf 120407060603027) (lf 56630151012359) (lf 13282128667113555558440) (lf 128652524994576)) (node (lf 127005875364007) (lf 5302231057) (lf 134156727894194) (lf 15704342563))) (node (node (node (lf 9887797121270329483274) (lf 133054732320846) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 92487031301390908245950482) (lf 136904298930329) (lf 3408175)) (node (lf 47830433718291) (lf 1414162721943142426) (lf 6376054863) (lf 3228009)) (node (lf 10537361557) (lf 860233) (lf 1630362445917274154) (lf 10201374744)) (node (lf 15637881001) (lf 133605092925651) (lf 136905641320629) (lf 11677769774)))) (node (node (node (node (lf 1597579) (lf 133053121708086) (lf 1597579) (lf 1597579)) (lf 7315267629) (lf 14832836821) (lf 136905574121688)) (node (node (lf 13892722831) (lf 136354072559706) (lf 13892722831) (lf 13892722831)) (lf 16443154611) (lf 120410684874907) (lf 3547567)) (node (lf 118209782145159) (lf 1515697) (lf 8929278099347788546210) (lf 3449251)) (node (lf 417827) (lf 120410416439435) (lf 9298226494919463764140) (lf 15369207836))) (node (node (node (lf 11208417415) (lf 138550948364346) (lf 11208417415) (lf 11208417415)) (lf 11879702671) (lf 118761685926038) (lf 16980484317)) (node (node (lf 96766755192968) (lf 16241279077) (lf 96766755192968) (lf 96766755192968)) (lf 101167352135846) (lf 68725987057693) (lf 3408215)) (node (lf 1269787) (lf 1745097) (lf 128108608643271) (lf 85771570872336)) (node (lf 1026919682631073954) (lf 1062970472097464460) (lf 1990771) (lf 13825064995))) (node (node (node (lf 2885902347) (lf 16241279043) (lf 2885902347) (lf 2885902347)) (lf 16174686377) (lf 119311441764505) (lf 3547567)) (node (node (lf 14161436819) (lf 16913399932) (lf 14161436819) (lf 14161436819)) (lf 12416622745) (lf 139103053652125) (lf 3440993)) (node (lf 14698111123) (lf 127008023060679) (lf 136904835915945) (lf 138548129792016)) (node (lf 1384489) (lf 6510157841) (lf 133605831098546) (lf 16241279011))) (node (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 133602945179827) (lf 9150593986187843240088) (lf 3522863)) (node (lf 47832446984211) (lf 102816283967642) (lf 6510321697) (lf 3391851)) (node (lf 14832345237) (lf 15638143177) (lf 15772246187) (lf 16107372568)) (node (lf 58827026571307) (lf 120410953375891) (lf 139104933028021) (lf 16107552814)))) (node (node (node (node (lf 1105927) (lf 13087752250) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 14832803989) (lf 1121530463204868280)) (node (node (lf 13892706439) (lf 126458870415456) (lf 13892706439) (lf 13892706439)) (lf 2007221) (lf 120960977551514) (lf 3260741)) (node (lf 48932092846103) (lf 614467) (lf 893029) (lf 3375485)) (node (lf 1466531) (lf 8634004080183119200394) (lf 1974479) (lf 133051376877596))) (node (node (node (lf 13745036271623) (lf 14362894422) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 53332287348821) (lf 8658067577)) (node (node (lf 3422740499) (lf 16913309820) (lf 3422740499) (lf 3422740499)) (lf 1515577) (lf 123709890977997) (lf 3539287)) (node (lf 50029725442059) (lf 1876181) (lf 15504007367) (lf 102264245534736)) (node (lf 56628540153895) (lf 5302181903) (lf 1666395641519816786) (lf 14630469667))) (node (node (node (lf 13624254603) (lf 117661569302606) (lf 13624254603) (lf 13624254603)) (lf 1466419) (lf 136903762043081) (lf 3178765)) (node (lf 46731190542357) (lf 16711622809) (lf 9298167940976811278492) (lf 3260771)) (node (lf 120409073868947) (lf 127008023044231) (lf 8855486620552901755048) (lf 95667712540696)) (node (lf 11879653543) (lf 63228026200147) (lf 68727329415221) (lf 100067235512366))) (node (node (node (lf 1171471) (lf 128657222615126) (lf 1171471) (lf 1171471)) (lf 133603213598867) (lf 1794139) (lf 3408183)) (node (lf 10268893319) (lf 2072763) (lf 15101296856) (lf 3342701)) (node (lf 10335993998) (lf 50033081294923) (lf 68726792478797) (lf 10469269532)) (node (lf 58827026554891) (lf 8929188018558074372242) (lf 9298276040562678857908) (lf 102266795671606)))) (node (node (node (node (lf 79187223900077411688054791) (lf 123157785346106) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 26941189349391) (lf 12617996333166656798742) (lf 68727329366109)) (node (node (lf 2214731791) (lf 136354475212896) (lf 2214731791) (lf 2214731791)) (lf 30239992635415) (lf 53332555817037) (lf 3440975)) (node (lf 101715094462601) (lf 1663171) (lf 1941733) (lf 3359103)) (node (lf 1417379) (lf 630859) (lf 1925295) (lf 11678277678))) (node (node (node (lf 110510650499207) (lf 1876035) (lf 110510650499207) (lf 110510650499207)) (lf 97318524526737) (lf 66526426882073) (lf 3187075)) (node (node (lf 5570453523) (lf 136354877866086) (lf 5570453523) (lf 5570453523)) (lf 66524279136297) (lf 139103053766861) (lf 3440987)) (node (lf 10537361555) (lf 56630151028807) (lf 1044962122311188646) (lf 119856431841296)) (node (lf 56628540137479) (lf 13893197967) (lf 134706483716275) (lf 1335397))) (node (node (node (lf 11476885643) (lf 15369617486) (lf 11476885643) (lf 11476885643)) (lf 32439284424723) (lf 123709622493337) (lf 3490077)) (node (lf 954862087519248530) (lf 32439015923739) (lf 6510338135) (lf 3457383)) (node (lf 51129237069845) (lf 1646665) (lf 59930564976683) (lf 113259898847256)) (node (lf 12416589993) (lf 102157552558725185994768402) (lf 112434676543674628493180980) (lf 113261375242286))) (node (node (node (lf 43431850270727) (lf 138552827412566) (lf 43431850270727) (lf 43431850270727)) (lf 8929061900174174208146) (lf 52232909905947) (lf 3522871)) (node (lf 118207768879239) (lf 1482909) (lf 1859683) (lf 3424627)) (node (lf 1228942) (lf 58829174300683) (lf 13429788191944442740780) (lf 102265050841116)) (node (lf 129205167055019) (lf 5973385299) (lf 66527500640313) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a246bc3ed0855 0x236e36e88d98e1e 0x233444d84470edd 0x1c36387870c91bb) (w 0x1b3a46fc4590671 0x1c7c31a46cf8e1e 0x1c8438f48e18ca2 0x238e31a86cb0e3f)) (q (w 0x198a472c7210d01 0xc940cd86990d92 0x23a632586de91cf 0x76415848eb8a56) (w 0x1c7e38f870891db 0x6ec11148ef8c6a 0x222c251879491e3 0x23d6394863491e7))) (q (q (w 0x21b247bc0f702fd 0x220247cc4dd09be 0x23e647c886f09c6 0x5247dc1f50449) (w 0x19c247ec19704ee 0x99c33086718e26 0x4340c048ff8336 0x240e14985f69203)) (q (w 0x13e2482c28904f1 0x178c2e449078972 0x242e16781ae9213 0x13ea486c46509f5) (w 0x3ec0bf490f88ce 0x244e07d817a9223 0x5ec07c80fb0ffd 0x245e04c817c922b)))) (q (q (q (w 0x246641b87b50029 0x246e22a80fb024d 0x24763eb80990ff9 0x1b4248fc0910029) (w 0x1bec35046d18da6 0xb5c23386168d43 0x248628e8521116a 0x1a8a491c24f0621)) (q (w 0x192433c46a38da6 0x1aee39086ba8c93 0x1a0a492c64d0d11 0x249436149278e36) (w 0x20ec3dc8014924b 0x24a635d87168f73 0x24ae3ea88550029 0x1ef63de883d0029))) (q (q (w 0x1e9e40b87a70029 0xc32496c13f0282 0x24c6188892f842a 0x13e2392c7250c69) (w 0x117c19c8933898e 0xce249ac4fb08ca 0x242a49bc4c70986 0x113c46f490b85a6)) (q (w 0x1394273886c91bf 0x1ee404988589273 0x24f6325866a9277 0x24fe3de809310b5) (w 0x1ed442b80930029 0x250649f84df106e 0x250e27084e710dd 0xadc15249419282))))) (q (q (q (q (w 0x251e3e08014928b 0x54c00a49498672 0x1ed4436894b829e 0x253627284e7106e) (w 0x253e18f83210921 0x18c24a8c64d0cf9 0x1ac24a9c51f0a42 0x1c8435649558e1e)) (q (w 0x255e32786b68d5b 0x25663fd87a30029 0x18d433586fb0e4d 0x4924adc2270cd7) (w 0x19ba4aec2c901f2 0x1adc113866f8c9e 0x1a7e4aa869e92bf 0x20424b0c4bf0671))) (q (q (w 0x258e40187ff0876 0x6ba4b2c71b0e31 0x2640c0496783ba 0x25ae049817c92d3) (w 0x1f54485496d82a2 0x242e17982f7116e 0x524b7c23d035d 0x1fec3d187fd12da)) (q (w 0x21cc3da81ae92e3 0x25d6348832492e7 0x1f5645b87d5035d 0x19160cd86450cc9) (w 0x5ea332c09102f9 0x25e60a6897781e6 0x25ba4bdc5e30c25 0x179c4b3496f8482)))) (q (q (q (w 0x64c30986150a42 0x146c29085c692cf 0x5f402d82ee92fb 0x26060aa818092ff) (w 0x260e40f84df1035 0x26160c981970569 0x5540a8814d0f71 0x5440488180930f)) (q (w 0xc7419084329313 0x5440a680149317 0x1640658014931b 0x4340bf817b0562) (w 0x26464938676931f 0x171a4c9c2a705c6 0x41448f49958bc6 0x5ea48fc17b02fa))) (q (q (w 0x1c6c35e4997829e 0x120c4cdc6af1333 0x267e49b84f4933b 0x24dc27c49a18aa2) (w 0x18e431b889e9347 0x19fc4ab841e934b 0x200c31d881092af 0x19e646c8678934f)) (q (w 0x185414b81e3035d 0x13e246cc2150c26 0x65c15749a9874e 0x248446c89ab8326) (w 0xb2418885f908ce 0x105c0b780de935b 0xc741ae49af852a 0x8b414582ae86bb)))))) (q (q (q (q (q (w 0x26ba116c9ab12de 0x4b409584f70182 0x25be0b380de825b 0x5ec20982950186) (w 0xb2407c895d025a 0x26ae1c78490825b 0x22f44d7c3d9110d 0x1e7c3ee80149363)) (q (w 0x262c4c280149367 0x105c0b480de936b 0x1ec400a41698186 0x140444c49b79066) (w 0x225c31d88be9373 0x146c29085c49377 0x113c1f4842e937b 0x26fe0c981ca87d3))) (q (q (w 0x2332394c6d30e51 0x18424e0c89b0c76 0x1fca4e1c51d0a42 0x22024e2c7e10876) (w 0x271e3c588a1094a 0xb92376c7210dd9 0x6a416d472183ea 0x1c3c37f49c98346)) (q (w 0x272e04b80148dff 0x273640081bb110d 0x273e37e871b0ced 0xc324e8c13f02f5) (w 0x239438449d38522 0x42c082801493ab 0x276628f858e93af 0xa82385c9650e15)))) (q (q (q (w 0x8a24edc2290cf2 0x7d44ed49dd8cf2 0x139444049db84c2 0x1c4c31e49df90b6) (w 0x66c000866113c3 0x27960f781f713c7 0x180a4f3c0890e7d 0x25c49f49e9888e)) (q (w 0x27b638d86fc93d7 0x27be2dc89cf0545 0xa9a4f8c1f50451 0x4924e7c5b9139e) (w 0x68418649f3814a 0x37a4fac015033e 0x4ac17884138826 0xdc402349f7824a))) (q (q (w 0x18fc31e800093f3 0x18fe0a2817c8c7b 0x82610482f30409 0xa9a4fdc5d30b75) (w 0x53c3de49fd9322 0x846108820693ff 0x1a0c500c71b0ccd 0x68c0d2830c9407)) (q (w 0x20b40fa87f2940b 0x22742708866940f 0x200c27087fc9413 0x137427088589417) (w 0x98417349df93be 0x283e0dd8228941b 0x2834327c64f0d15 0x174c312468b8e3a))))) (q (q (q (q (w 0x27a616089e88e3b 0x14aa508c0e30301 0x146c2864a138376 0x239438b450d8332) (w 0x285e04b817e942b 0x207a325c64b0cf5 0x286612b826105de 0x215a50dc5750c45)) (q (w 0xa8250ec85b09be 0xb043b04a1f9322 0x288e02d817c9443 0x12f44b04a2580be) (w 0x2872513c49112c3 0x3240bd49439286 0x28a60dd89da943b 0x1bc237eca010df9))) (q (q (w 0x1bee34386f18df6 0x207c0fa8a0d0ad2 0x192c36f4a01913a 0x18c414b85f28c97) (w 0x28ae13082e28dbf 0xb92516c1f50acd 0x1bba37dc5670df6 0x28be33b86ef8e36)) (q (w 0x28c63de84e1136d 0x2802519c24d014d 0x193c1704a018a02 0x282c04989ca946b) (w 0x24ea3d1c7fb0f46 0xec404b893f09ba 0x6ec150493b93be 0x207426e881e9397)))) (q (q (q (w 0x221a51bc14f029a 0x126251cc89709ba 0x218251dc31f0642 0x283c51ec89709c2) (w 0x29065148a3c947f 0x1a44352c7130d49 0x1a76389869c9487 0x291604b80991365)) (q (w 0x23da523c38d0931 0xdc405848f7812e 0x292e2fb85c69493 0x5ea526c02f02fd) (w 0x102427a4a4f8206 0xfb424c4a51880e 0x1b7638786dc94a7 0xce2476c8ed137d))) (q (q (w 0x103c19c4a55896e 0x29661b5842e94af 0xce252dc14f0301 0x10ca52ec44b08a2) (w 0x19e41114a5f86aa 0x118c19c4a61854a 0x17d2532c40714c7 0xa4e30786150526)) (q (w 0x5ea533c4b514a9 0x32c0bd4a69819a 0x180a536c2b514d7 0x10a41e14a6f887e) (w 0x29ce12b82ee94e3 0x13ea53ac9910545 0x192c1524a7794ba 0x184c0f385568c97))))))) (q (q (q (q (q (q (w 0x78c30a4a798c1e 0x29f6378856694f7 0x252c0ba80310785 0x5d41e14a7f8932) (w 0x25241b58a818932 0x4427c84fb096e 0x29fe53f8007001a 0x13e2540c31d1501)) (q (w 0x29fe5408a7f096a 0x68424884b90619 0x5140aa894b033e 0x2a0e2cb884c9503) (w 0x5fc0bd80971502 0x6ec4234a7f94fe 0x23b647682b49503 0x40c0bd8a858196))) (q (q (w 0x1d743aa8014950f 0x2a2611b83108eab 0x52545c45309f5 0x165c54187cd8f9a) (w 0x1ee427289b7151b 0x109c1e14a8f820a 0x24c0be806109f6 0x217c27288849523)) (q (w 0x28341308a749527 0x2a56148831094eb 0x2a5e0d281a904aa 0x2b412680490151) (w 0x19e41524a99810e 0x7d40dd8a0f1537 0x1f8c44488870102 0x222c2cc85930b2a)))) (q (q (q (w 0x27843484a9d89ca 0xdc348c3250002 0x46c06b80d30072 0x194432d80398232) (w 0xbbc12b82a30cea 0x20744c3817d00b6 0xb0439f8183153a 0x20043b18789111e)) (q (w 0x139441c88830f6e 0x60c01c40d78096 0x174c2e488668073 0xa8c30182570ba2) (w 0x194432686750e22 0xb0401c865b0cba 0x1cec434878510d6 0x20c442e87fd0ebe))) (q (q (w 0xeb454c80d70f5e 0xe7427c89370992 0x114c22584510672 0x4340718633086a) (w 0x2a4c025800f01f6 0x29d201cca8f1522 0x219c40c82c103ea 0x1d7c43488630fbe)) (q (w 0xe427d40d78ffa 0x193614582788073 0x19d62d1859f0a15 0x20c612c825f13c5) (w 0x217631682970bed 0x278643484e5111d 0x19d44c6864d0b8d 0x109427d491f923e))))) (q (q (q (q (w 0x5201cc039131b 0x67448f4a75833a 0xb6c48180cd07f2 0xd6c18884330522) (w 0x262c0bd85a3045e 0x1ee427289b6833b 0x189450a82e0923f 0x22442e9826103ea)) (q (w 0x22343f1881d1112 0x189250ac6331002 0x20642e981f50d16 0x219c3ef886310d6) (w 0x166c50a84e50ffa 0x217421985c906b6 0x247c066814d0196 0x2a4c4f08937033a))) (q (q (w 0x164097898b0c66 0x115427c840f0936 0x5fc0bd84fb08a2 0x3343e6419d8072) (w 0x6742cb83c10866 0x5fc0bd80591316 0x8cc4df419d8072 0xb1c21982b50a7a)) (q (w 0x26144c780cd0196 0x5ec02c898b136a 0x33448f423382fe 0x114c218842f0782) (w 0x5ec02c8233033a 0x13e201cc03902fe 0x854188419d8916 0x1a2e18689c90467)))) (q (q (q (w 0x247e30785210525 0xe40ce898d02f5 0x263e043817c930b 0x5ec0be805d13ad) (w 0x29743e0894b0932 0xb8a4ebc4b709f6 0x174c130860313aa 0x193416085c910a2)) (q (w 0x1fec3ae885d102e 0x3ec21a812f02aa 0x21542158499021a 0xc7c421898b10a6) (w 0x275c00987ad063a 0x2a2c31984b50972 0xe627c8039130a 0x222a0cec19d02f5))) (q (q (w 0x171a4c2c86509ca 0x164c2ca850b05d6 0x2616549885d130a 0x56a4eac2730569) (w 0x297427c84c9130a 0x114c0ce8a9307f2 0xb42198431080e 0x42c0bf817b012e)) (q (w 0xc00280070012 0x11c427d40398072 0x26161968333033b 0x24e442c84e310ad) (w 0x16744d483989273 0x275e2a086109353 0xe449c85971115 0x138c2cb887893c3)))))) (q (q (q (q (q (w 0x24e601c893913c2 0x5f44f0c0c502fd 0x21cc273885e942b 0x21942738878951f) (w 0xefc1cb85931523 0x32424c8495074e 0x4c0a7817b02fa 0x2a4e49c80390016)) (q (w 0xa44db84e71231 0x17427c848d02f6 0x2a7601c8a931272 0x24ba54fc27305dd) (w 0x72c1574aa184de 0x24bc0e5c1a50586 0x2192551c7b10a46 0x2a8c4308aa58b2a))) (q (q (w 0x16b44324aa19542 0x2a8418889d30436 0x11941b78111153e 0x26dc048805b09f6) (w 0x12ec0bd802909ce 0x12641fb84f90972 0x2a4c1978939153a 0xc42550c039064e)) (q (w 0xc9c53282cb11b2 0x165428548d9865a 0xaa42e388790b26 0xc9c18685f70466) (w 0x72a532c7b5065e 0x29941378a970b2a 0x24340888a9f11b2 0x2464048808700b6)))) (q (q (q (w 0x12e41fb8aa10f6a 0x13e424c80290976 0x2a3c549893902f6 0x2a7419783270072) (w 0x15d411b85ac8397 0x1c5c3338627044a 0x1a0434186510c8e 0x7d424d836f05ca)) (q (w 0x21dc323c4f909f6 0x13ea328c6330b26 0x194443c468188c6 0x21fc40d80950fc2) (w 0x1dc54980391232 0x72c0aa8153025e 0x191c43146519272 0x2543ef88650b26))) (q (q (w 0x139c4db886b1032 0x1dc54986330ca2 0x72c0aa8153025e 0x72e49c89071272) (w 0x952319c4110c61 0x1242323c23303c6 0x139c4194651880e 0x12d425b8339106e)) (q (w 0xe454781cb09f2 0x118c52541cb9272 0x25240cb81990f82 0xfdc25c84b7002a) (w 0x13e427d8321080e 0x24c04b8a9714fe 0x16942cb808f077e 0x2a4c49c80390396))))) (q (q (q (q (w 0x12342458a7e8397 0x24e40e5817d09f2 0x1f7c27387e08d07 0x9840dd89928f83) (w 0x21d443d81090ffe 0x4bc273894d1036 0x153448f48d981c6 0x21842cd80d708c6)) (q (w 0x1ff413089930376 0x219c08480f70672 0x2a4c4db88331032 0x5f40aa8153025e) (w 0x2a3c0e5817f01c6 0x12e425a80390d06 0x87449c84f9096e 0x14fc1b784fa81af))) (q (q (w 0xc42cd83390a1e 0x23643da8837005e 0x5fc06b84e7129a 0x2a3c0e5817d02aa) (w 0x12dc25a80390d06 0x217206bc93909f2 0xce432685c90d02 0x1ed441b850f8212)) (q (w 0x5fc54984e7129a 0xe43418a8f02aa 0x13e424584b7096a 0x35c0e5817d1272) (w 0x1ec4419850e8f6b 0x2a4c06b87b5136e 0x2a3c0bf815502a6 0x12dc25a80390d06)))) (q (q (q (w 0x5f449c84f90916 0x166454840d78396 0xe434180d70f82 0x21b409c87868073) (w 0x1f8427187e281af 0x142e28d850a8397 0x1160d380450671 0x143e43184e11131)) (q (w 0x135a1acc36b06b1 0x5fa26ac4d50666 0xe2424b44d78126 0x17123d8c4bf0d07) (w 0xfac24a87b5882a 0x183c0f386128f83 0x24e652c843291b3 0x252624c83a70929))) (q (q (w 0x23324a6c26d0561 0x1c7c3014a4b88a6 0x29662e9871f8c6a 0x1c8a532c8e309e5) (w 0x18d42408a7f9332 0x137431c84a11523 0xddc1be86909527 0x2a86229842e953b)) (q (w 0xe5a551c21b0c61 0x2a9e24a849100c2 0x16f22c7c3ab0b1d 0xbba554c56905be) (w 0x2aae0aa84990ae2 0x794013836d0091 0xf6c1e98690804f 0x119422f8338955b)))))))) (q (q (q (q (q (q (q (w 0x298e22e8a62955f 0x2c405680210091 0x2ace1a984329563 0x1c0255ac4a10909) (w 0x1c0636185b70da6 0x171a55bc08f02fd 0x21c0bb4ab984e6 0x25464a886b49577)) (q (w 0x1b3c2794abd8546 0x80454f46b18d62 0x2a7e12683108d9f 0x1ad255fc1d7137d) (w 0x18d2394c6350e52 0x12bc5324ac18e46 0x1fd417e877a9587 0x2b02562c4a10946))) (q (q (w 0x1c6631087190e36 0xc92563c4a114c9 0x47c053469b8d36 0x47e36986b4814f) (w 0xb9c35ac64f0e55 0x1a3c33f4ac98c6a 0x18d4151872b0cff 0x3b4566c2c11597)) (q (w 0x1f743cf894a959f 0x10ac018842e8f3f 0x2b4603a80ac9297 0xc42569c2b70621) (w 0x19fc1534ad583ce 0x252c1ad842a95af 0x2b6e21a842a95b3 0x1f9256ec45309e9)))) (q (q (q (w 0xbc4df4adf89f2 0x1fba570c2af0562 0xb1c1574ae38b26 0x2b9e06482b095cb) (w 0x2ba62f3826f0b8d 0x18c234ac6950649 0x10d427d4aeb8bc6 0x2bbe24d84f895db)) (q (w 0x2bc61c484b70921 0x13f20eec1dd0aad 0x1a641924af38936 0x173c14785f68d33) (w 0x23bc3024af58b8a 0x18d257cc2c115ef 0x7442a447278e4e 0x1d5a0e8c5250a56))) (q (q (w 0x10d4223842f01ea 0x290e521832495f7 0x1262361c6d30d85 0x1ad431a4afd82b2) (w 0x2bfe27d87e48d6b 0xb8a580c44b15b1 0x130c31846b58d6a 0x18d453f84829607)) (q (w 0x13ea582c13914ff 0x29a2583c4f9081e 0x4bc0bd4a698192 0x1c6c35e84831613) (w 0x5fa35ec6350e46 0x1f5a38dc17b00b2 0xb2c30947238596 0x1436191850c9617))))) (q (q (q (q (w 0x9fa285c1990a15 0xc841fa427f832e 0x17ce29085f287eb 0x9f22fac5210be9) (w 0xc841fc427d832e 0x80e0ca820287f3 0x812103c195040d 0xc7c1ca4205832a)) (q (w 0xfde19083f6872b 0x7321fdc32107f5 0xc741ad41cd8326 0x9ee0cb827a86b7) (w 0x240a13cc19704f1 0x14842fb49038a42 0xe6618f83988bef 0xe5a2c6c51f0b19))) (q (q (w 0xc7c1cd4397863e 0x155e28e85568737 0x16422adc51d0ab5 0x14742ac45918a3e) (w 0x24160cb89048ab3 0x842522c0931489 0x66433a4211832a 0xd6618e83588ceb)) (q (w 0x151a42ec41510b9 0x14642ef45478a2a 0xe0e18b83828bbf 0x17822a4c5150a91) (w 0x14642ee45e18a32 0x9a60c782688bbb 0x15fa133c18f04cd 0x145c2be457f8a2e)))) (q (q (q (w 0xf8e18c83e28afb 0xf821efc31907bd 0x64428243e18632 0x140e0c885028a0b) (w 0xfa2283c1910a0d 0x18ec4f443e981ea 0x2ad626e8ab493d3 0x1932104c1950411)) (q (w 0x63c47f464d832e 0x27960c689e491ff 0x2b1a18bc3171539 0xc645564a9d89ba) (w 0x19063208000955b 0x7a000c6430001 0x195400f46438ca6 0x194e330819a803f))) (q (q (w 0xc920cdc6630335 0x1a5c19246558d26 0x18d63958634864b 0x1972321c70f0c85) (w 0x1b4c32f465d8da6 0x7e347801e8cbf 0x1952330c7130da9 0x1c1c37346558e2a)) (q (w 0x1a3e38386948cc7 0xc92349c6f90dad 0x1b2435443258df2 0x190636486408d2b) (w 0x234bc6c90d31 0x64c00a40018d1a 0x6860d080148327 0x520ccc1990029)))))) (q (q (q (q (q (w 0x65c00a4195832a 0x67e0cf8014832f 0x52346c7ab0029 0x1f1400a46998f7e) (w 0x1b263e880148d53 0x52369c7790029 0x1f2400a46d58fa6 0x5639880148daf)) (q (w 0x6ba003c007035d 0x440d7400d801a 0x6be3d681ae8023 0x140a282c31b0a09) (w 0xc6c28345038636 0x141628985048a0f 0x141a281c5130a05 0x210c4a345078a26))) (q (q (w 0x1be6191850a8dcf 0x217233ac51b0ce9 0xc8c0cc47078a42 0xc4e189868c8333) (w 0x6ba346c8410d31 0x211c35441af9086 0x1aa642886c88d33 0x1b4a364c84d0f99)) (q (w 0x214c36a46d38f06 0x1b5e42486d68dab 0x8b200ac7390029 0xc7c4d4422d861e) (w 0x1c4e31c8a9c8e1f 0xce238ac3a709e9 0x1cae3ee87e9160e 0x2412398c13905c5)))) (q (q (q (w 0x142c2e247798552 0x56a3d5cae30fba 0x5ec27c84c905d6 0x13ec21285c70e36) (w 0x1f742858a6907ea 0xac15a47ad8666 0x1cac3d687aa8f7f 0x1c0cb47ab95c6)) (q (w 0x29a41fa47ad801a 0x132427c47c58b8a 0x1c3e38783c28f93 0x13943ef84d7148a) (w 0x24cc3fa44d78fc6 0x1f464cc8ac08f9b 0x2bd23e9c37b1521 0x1f7428587e91266))) (q (q (w 0x210e571872b0666 0x21762a1854511cd 0x4424a3c2970bed 0x26a60be817b0052) (w 0xc34139827705d6 0x119c30584c90466 0x179c27d84f908a6 0x1f7428585cf0bc6)) (q (w 0x1eac4218ae30e56 0xabc0848abe9087 0x126c3124a698562 0x2a7638384f89523) (w 0x334563c20905dd 0xcec1e14b0d8016 0x108c21284d6961f 0x1c5c47081cb07e2))))) (q (q (q (q (w 0x1f7449b87f51522 0x210c2e884f90fd2 0x1f320e5c4fb0f56 0x1cac211c7f30c6e) (w 0x8cc12787ac89af 0x13ec303860b0b5a 0x13e43f487dd0756 0x1f7428585cf04ee)) (q (w 0x1f3639585e715c6 0x132427d860b1261 0x178c3f787cd09f2 0x135e39584d70bce) (w 0xfd4119824f0021 0x181c229860b0b5a 0xccc3f483ab09f6 0x108c2f387ef09f2))) (q (q (w 0x1cac3d581cb09ae 0x108e25b84f88397 0xeea0e5c1cb0e56 0x10243da44d78d3e) (w 0x171c20585ce8d3f 0x1ed64cd84868f57 0x1dc3e6c12f02f9 0x163610d858c9087)) (q (w 0xcf43484b039606 0x14c0b94b11868a 0xfd2589c14102fa 0x13fc2e74b158192) (w 0x30414a80dc962f 0x1b6a060c17b02e6 0x16c10240dd8002 0x5f417782f31633)))) (q (q (q (w 0x1aae00086aa9637 0x2c763f785950395 0x3400880071365 0x2c861e885c8963f) (w 0x1caa591c33d1559 0x56a499c7f51266 0xf4458b4b25800a 0x1f442424b1784ae)) (q (w 0x2ca608182b0964f 0xf4420e4b2b84ea 0x2cbe1d98562965b 0x2b72598c1450ef5) (w 0xd5c2194b33896e 0x2cde2ca87ee966b 0x120a59cc9650c49 0x1b0c37049299252))) (q (q (w 0xdec1a185250902 0xb4416a8b1e8dc3 0x8dc5694b3b8fd2 0x4e44948624967b) (w 0x2ce659c8ac09253 0x189439885b30905 0x2d06076841c967f 0x1bd25a1c6970dd1)) (q (w 0x1aca2bec57d0d2e 0x140420d85630de2 0x1bd61ec837b0686 0x49a5a2c08902fd) (w 0x98401d87d701fa 0x52c0a487d91366 0x526084817e81fb 0x5fa0a5c4a51251))))))) (q (q (q (q (q (q (w 0x85412a492981c6 0x38c0bd4b478622 0x18c25a5c12f1693 0xf44217458d8b1a) (w 0x2d3e2e88612969b 0x2cfe2528139167d 0x12022f9c2970be5 0x1c5c31247018e02)) (q (w 0x2d4e178827c96a3 0xc4410a81e104a9 0x10ca5aac12d0592 0x174c59c4b57805a) (w 0x1fc427c849b16b3 0x18c25adc7f3163a 0x2d6c49945f38be6 0x158c106857e9267))) (q (q (w 0x94c2d64b5b8ad2 0x2c7e3f48b1e96bb 0x290c1f04b5f8602 0x106c1d9848096c3) (w 0x1c9456089551332 0x2d962ca87ea96c7 0xdec2ba85630a02 0x151a5b3c5810fda)) (q (w 0x1c7c300854783aa 0x1c9438685010b62 0x1a3c37286f316b6 0xdec3e983d70caa) (w 0x1cca2d8cac10dde 0x3ec217465584a6 0x133426783388dcb 0x4bc03b8178899b)))) (q (q (q (w 0x2da61e886e496b7 0xb4c58f4b6b8fa6 0x1bda5b6c3010622 0x103c31946f78c8a) (w 0x121a5b7c5f30c67 0x2d2c20e4aa99552 0xf142d84b71890e 0xf4421545b18792)) (q (w 0x10ac06483f896e7 0x2dde1a78b758862 0x1d5c5b58ae30fd9 0x1fcc21a89c5088e) (w 0x1fb438e85b096d7 0x2b044b28b6b0b26 0x1fbc3f987db0fce 0x2de61e884828b63))) (q (q (w 0xc1c3bd4b7b825e 0x13ac2d84b7d830a 0x2d9e5b387f496ff 0xcbc319840b15b1) (w 0x2d9c2ca86df0c62 0x16bc1d887e90fba 0xd0c5b246338fea 0x1f841ec86df8836)) (q (w 0x2b0408f86ef0c66 0x16c4250849b11ea 0x1fd22d8cb7f0fde 0x100c19c86210b12) (w 0x15d43f487dd07fa 0x1d5c22c86e48c67 0x18cc31087f516fa 0xf241e28b610806))))) (q (q (q (q (w 0x26644b28485017a 0x1f4c5608a6507a2 0x15d42c987ed06f6 0x188620c87db0fce) (w 0x100c300854116b9 0xf141e68b610e66 0x266424280bd0792 0x1f4c3928ac10e1a)) (q (w 0x188457187ed06f6 0x1fcc3ed87e70832 0x18863f78b6b0b62 0xd1420f80190775) (w 0x15a41a185048033 0x18f4026804f0776 0x1a5c4ba86d90032 0x1a8c24283c9078a))) (q (q (w 0x23d44aa89990dde 0x1fb41bd87251582 0x2d8c1ed83d30b26 0x1f6c3f386210fc2) (w 0x1fbc5b585b10f3a 0x181414385de8033 0x17a41f385c4850f 0xa1e14386008b63)) (q (w 0x128c3bd83070fe9 0x171a00cc0190942 0x162455346218bd6 0xec43ee85810c67) (w 0x1f9c1e4832496c7 0x174c3114b678fb6 0x12ac5b386a707c6 0x1f8c2ba8b630fea)))) (q (q (q (w 0xf4456089650936 0x106c20f80b90802 0x2dae1a1872512aa 0x17cc1998593154d) (w 0x19542d64b7f8fba 0x18042a083cd0cab 0x16bc5bf87f50ba6 0xe8c5b386a707c6)) (q (w 0xf4420080b916d6 0x2554386841b083e 0x1fcc1d883430e4a 0x1f8424d80190fc6) (w 0x2e41f14b67938a 0x2d925b5c41b083e 0x94c5b64b6796ce 0x2df43ab81870e66))) (q (q (w 0x1dc0a2817896db 0x102c2f94b8181c6 0x2daa5bfcb7f0c62 0x51424a4a439486) (w 0x18042a386029707 0xc041268b1e8a8f 0x61c39983050622 0x1a3c36384b2970b)) (q (w 0x1a3e5b387ee8967 0x16e42db80bf07bd 0x2d9e17f800c8d8f 0x1ccc5c3c2530621) (w 0x2e2652c82b7079a 0x1dec24d83ed1705 0x2e243f74b8b895e 0x1f8c3f98b8b0fe2)))))) (q (q (q (q (q (w 0xd25c4c68f0032 0x42c0448351007e 0x1ccc29581b10f3e 0xdd424b83cd0766) (w 0x16543f585010ac6 0x1fb455383e50672 0x2dfc2ba85810b12 0x126c1d887e90fba)) (q (w 0x1bbc39286dd0d1e 0x1f8c5c487f51582 0xd63f785af0032 0x164c553858916b9) (w 0x1a5c38282870a82 0x126c3ed87e70fba 0x2cc201fc7f50fc6 0x1fbc399803f0952))) (q (q (w 0xec41e483c5079a 0xfb424d84950fe6 0x2e2401a87e30fe2 0x6434787250e1a) (w 0xfe0878b34806b 0x1bca01ac4eb0069 0xf4436f410f8cc6 0x2dfc2c08589154e)) (q (w 0x25544b2871d0fea 0xec43ee87251582 0x1f8400c87e30fe6 0xa1e2d780350fde) (w 0x13043bd830516d9 0x259438e87f506a3 0x1fcc1438ac114ca 0xd43f780190fc6)))) (q (q (q (w 0x13ae32286ea850f 0x290a331cb650fdd 0x198c1a18b390bb2 0x643f987db0fce) (w 0x1c944aa82870fc2 0xa1e01a83c50792 0x2e041dd83750921 0x18c2347cb850ef6)) (q (w 0xadc38f85d116c6 0x106c20f83d10d1e 0x255453286630686 0x1fd447a86a30e4a) (w 0xa1c3fa83510fde 0x1fcc3f087ef14ca 0xa1e01a80190fc6 0x17142ca85930a15))) (q (q (w 0x174c3f883ed0cc7 0x1a3e3ee8b390ba2 0x18ce3ee863316fd 0x1dec24b816701f9) (w 0x2db446f85bd06ea 0x16241e883ef0ac6 0x2dfc31985750b16 0x2df43ab87e90fba)) (q (w 0x14041a887ed0b5e 0x16543f585930fda 0x2b0437787250dfe 0x12545c28b3081fb) (w 0x18a45ae435187da 0x164c28585c506a2 0x165430082b70a82 0x1c9438687dd0e3e))))) (q (q (q (q (w 0x1744331435187da 0x3f43f883ed06a2 0xf34399868f0fea 0xec43ee87ef14ca) (w 0x1f8c14380350fe6 0x2fc35540358032 0x6fc2db85b90d8e 0x1494295804b0bfa)) (q (w 0x40419d89b30fae 0x2bec217842b1296 0x10ec21a879d0fb6 0x2fe22387570882) (w 0x194c1bc857b0ac5 0x12c000863d0d36 0x1f5c4d98263036e 0xd1c218810101fe))) (q (q (w 0x175429285270676 0xfbc2db85bd0bfa 0x1f6c3f380bf07a2 0x110422284350f3a) (w 0x140422387570fc6 0x1bfc37785950fd6 0x1fb43928ac10dba 0xd44e287f10b26)) (q (w 0x1b9205fc0190fe6 0x271421a80bf07da 0x111c3ab80190fc6 0x663f787f3006a) (w 0x10c201ac15502f5 0xa2c13e40bf86ae 0x4065a982ee81fb 0xa1e24b80cd07ed)))) (q (q (q (w 0xccc25b838915e2 0x2a4400c8ade86a3 0x1fc42e98ac112ca 0x16b21bcc7f30fea) (w 0xd0c20d44418aea 0x2bd41e8841a888b 0x16543f5850b0686 0x1f843f487dd086a)) (q (w 0x1c944aa84fb065e 0x1f941bc8b1d0b26 0x33c58643798032 0xde61bc87ee8af7) (w 0x1faa2fec343083d 0x114427d46338b36 0x2dda347c9330cc7 0x1a3c1bc46ab865e))) (q (q (w 0x125a1bcc0190fca 0x38c2fe46df872e 0x4bc2ca817b0fd6 0x2b044aa8999090a) (w 0x1f843f6837b0e4a 0x13ec3478593086a 0x13e425c87e30936 0x661bc80190fca)) (q (w 0x1fba09bc1371559 0x9cc15740198032 0x1a3e08580be86f3 0x2ac230fc61f0ac5) (w 0x86c10c85ad0aa2 0xc4416a8b3b05ae 0x641e6873304a6 0x5f2375c7e50fde))))))))) (q (q (q (q (q (q (q (q (w 0xa2413f46f380ee 0x724399c2b50566 0x113419c477b8212 0x17c101479f88ae) (w 0x11a423083389267 0x290e16b8310938b 0x1242548c5f50c25 0x51c24a4287850e)) (q (w 0xecc30f86c6828f 0x184230fc1d10686 0x15ca56fc5ef058a 0xe243d8858505da) (w 0x2c3627d86ea95f7 0x2cc639286ff0b6d 0x1fa459ac42314c5 0x6458687e30fba))) (q (q (w 0x15042944b0d8dd6 0x2d8e14b85f496bb 0x1caa5b2c2cd0c29 0x17d2395c32f0666) (w 0x2b725b6c557034a 0x15dc3484b77926e 0x158c1a3833f009e 0x1fac28085250ad2)) (q (w 0x1bbc55a87ef0a96 0xf5c1ee86c30dba 0x1f4c47a87251582 0x643ce87db0fce) (w 0x12843f6837b0fe2 0x1fba5bfc541161a 0x2e1600c8b818a96 0x2aa40fc83dd0001)))) (q (q (q (w 0x1274562869b0fb2 0x1e743ed87e7093e 0x2dcc3e9479d8ad2 0xd1c19f87e10f3a) (w 0x1404292833b0686 0x1bfc3778b850fd6 0x1c9456086c30dba 0x1fb41bd87f111ea)) (q (w 0x15043f28b0d15c6 0x16e413087229553 0x1f6430786150ba2 0x2cdc3f58501158a) (w 0x1fb43f887250dfe 0x643f28b0d15c6 0xbbc3ec47239552 0x17442dc825705be))) (q (q (w 0x15a409781eb0c1e 0x1b0c37f86ef090a 0x140447a87251582 0x2aa43918b370fd6) (w 0x1fb41bd87f10032 0xa4a391cb0d15c6 0x1cac00c87e91702 0x2dd43f047d98e46)) (q (w 0x247a554c33b0686 0x1b7455485250a82 0x1f643f585010e4a 0x2b8c3f687f108ee) (w 0x1c8c3958019161a 0xf6457987d28fb3 0x1fb458687230fe2 0x1aac5bb491f95c6))))) (q (q (q (q (w 0x11dc3f4891f0fc2 0x1c8c3ec8b0d0fba 0x43c2bf46ab8032 0xd9c1d2820d03a2) (w 0x1bbc29285630ad2 0x2aa43928ac10dba 0x186435587eb0a02 0xdec391872b0fb2)) (q (w 0x17e43f38ae30fda 0x1fc458684770032 0xcf40778316821f 0x18665be84f283a3) (w 0x1862222c3d90889 0x14941a3833f0f3a 0x2dfc1bd85010fea 0x1f942a08ae30fda))) (q (q (w 0x1b7436188e10d96 0x2b0437787250dfe 0x11143f0845b0eae 0x2cdc3f588f5023e) (w 0x643f88b0d086a 0x62432a46ab821e 0x1d5c3f287ef0e26 0x47c22287e108b6)) (q (w 0x43c00c843511ea 0x14042b185750d56 0x1fac3f88ac10dde 0x2b8c3f6837b166e) (w 0x18643f24655961a 0x116c3ab88e10d96 0x23d408f84450fc2 0x2c3421a8b370fd6)))) (q (q (q (w 0x19543fa810f0fe2 0xcfc3ce46198032 0xcfe280837b068e 0x14ac1e4801b0f39) (w 0x140430c833f0776 0x1bbc57187ed06f6 0x1a8c36186dd0dfe 0x1fac47a87251582)) (q (w 0x1fc458687e5166e 0xcfe39484448037 0x6c22987e10c66 0x1fc4586810f086a) (w 0x1b0c5b846198032 0x1fb41bd88f5023e 0x114c3f083d90c32 0x2c3408784350036))) (q (q (w 0x185200dc0190fe2 0xecc292410f8596 0x1bac3408b1c8c33 0x15ca00cc0190036) (w 0x9cc570401b89fe 0x1956047817c8c67 0x120a340c1e30aad 0x4144e846ab9696)) (q (w 0x1c8e2cb87ee8dd7 0x184a00cc0190fbe 0x17b453c45f18be2 0xa142f045ed865e) (w 0x2d022f0c5b70b7a 0x96c2dc4729887a 0xd2c5ba45d78bae 0xc145af472b865e)))))) (q (q (q (q (q (w 0x1f6619784d28f3b 0x6de2a281b70a4d 0x1f9e34b87050bb9 0x2cb248fc3a714ad) (w 0x41c21749d181c6 0x17942e24aa987e2 0xfcc0ab8498958b 0x2bce1278b1e95c7)) (q (w 0x11aa586c3f1085d 0x5f2596c32d0666 0x1a5c3824b3780c2 0x2d7e12b85c69683) (w 0x15a25b8c0a5008d 0xfcc0a34b7383f2 0x2dde20383f8828f 0x2df606680c51565))) (q (q (w 0x17ce19985890be5 0x10722f0cb410bc1 0x4fc0bc4b4187b2 0x2e061ec841a96ff) (w 0x10aa492c92505c9 0x268a1a5c3ed0696 0x95c1574b8588c6 0x1e762a9879c9713)) (q (w 0x2cec58f85ef0c21 0x18425c5c249049e 0x16b42c58b3b0c56 0x1fbc3fa879d1716) (w 0x1e7631d86390fe6 0x2e1427d4b3b8fca 0x2e2e3f487dd170b 0x1c025c6c1e30621)))) (q (q (q (w 0x1bd4280861b0c3a 0x2c743f087f107b2 0x1fcc21a846308a6 0x1fb427d837b0c6e) (w 0x1fbc2ca85930fd6 0x2e2c3fa461d8032 0x17ec38046f58c3a 0xdec28083d90dc2)) (q (w 0x16b41248af28bf7 0x1fc43e285eb0c52 0x11441b787e10bf6 0x13e424d84c3126e) (w 0x164c3f587ed0a16 0x1bd43f987ef0b2a 0x18743fa87e90fba 0x1f8c3ef80191676))) (q (q (w 0x17ae00c8b3b09f6 0x17aa2fdc64f05c9 0x1e7400c45eb8e46 0x18dc59a87f28c3b) (w 0x1fd2370c7e90fba 0x18743f286e1120e 0x2bfa2f5c5eb0032 0x662f580190f3a)) (q (w 0x2d8a30ec2d50c29 0x17d2370c613082a 0x1c0630886f58822 0x9fa391c2970c21) (w 0x1e7615782b30206 0x120a3eec5070a49 0x3240c947eb8272 0xf343fe47ed805e))))) (q (q (q (q (w 0x1fd609f89588fe7 0x247404683cd0e69 0xef424c4af38fae 0x1d621f7c3ef0866) (w 0x7fc1774aff81f6 0x258c2238afe83ff 0x1fd257fc4e91022 0x80417747f58282)) (q (w 0x2cee05d88fe8403 0x131626484c50671 0x25625c5c1550931 0x1c4038011001a) (w 0x2e4609782e4971f 0x2e4e20884070b89 0x200a5cac40707e9 0xf644ce4b9789f2))) (q (q (w 0x103c52a499d9702 0xdac018835c94ab 0x101e2038b149733 0x135e1a184d70889) (w 0x1ed61ec87b50889 0x2c560a8814d12b1 0x11be237832f08e5 0xc42239c807171d)) (q (w 0x2e6e1268b8f85a6 0x2e7618182ff08e5 0x2c40f483731561 0x9c42f385c683d3) (w 0x2e860168430973f 0xbc42394ba382fe 0x18e45324ba585e6 0x5cc10c8072974f)))) (q (q (q (w 0x5ce09c872080e7 0x2ea616782d308e5 0x29e25d5c2610b71 0x892149c29316da) (w 0x4144cb4b6d8cde 0x5ea5d7ca31175b 0x2545d74bb1820a 0x296e0828a5a975f)) (q (w 0x297c5d9cb770861 0x42c3de435586aa 0x28dc0a888f914bf 0x207c0bf817d02aa) (w 0x2ed60638196946f 0x173c2e2828f04f1 0x188e2bc8622976f 0x5f408581531461))) (q (q (w 0x250c4ef8a5b02fe 0x2ee40488bae9773 0xd6a5d7c94313be 0x10cc2178bbb86d6) (w 0x2efe1f685ce977b 0xfb42e2828f0b9d 0x2f0413c85ce9783 0x16945d74bc387da)) (q (w 0x2f160fe8100975f 0x277c0a9814f1461 0x42c08287b8978f 0x2f2e2d089de9793) (w 0x5ec49d80971509 0x277c5d7810d02fe 0x10ca542cbcb11f2 0x5ec1e0c0cd0782))))))) (q (q (q (q (q (q (w 0x277c049893b1792 0x16744444bcd91f2 0x24f440e8a0f03ea 0x38c15b82a50cf6) (w 0xb925e7c1bb02fe 0x7d4111421f843e 0x2f3c2ce821f1112 0x19ec33b893d124e)) (q (w 0x1f8c0dd82b7054a 0x5f4097817f01c6 0x280c1724bcf903a 0x7d45e9c22317a3) (w 0x8dc2ce888917ab 0x261c40e8bcf0622 0x5fc0be810b025e 0x2a1440081bb179a))) (q (q (w 0x2ebc3f18bcb1472 0x22623f1c8f913be 0xc4411b859d17aa 0x28dc5d787e513be) (w 0x5f409787e309ba 0x87e10f8a0e979b 0x167444c81f50446 0x19ec33b893d124e)) (q (w 0x4bc5e682b7054a 0x41449f817d146e 0x277c1d888f90216 0x1f8c26e87e50376) (w 0xf0449d4a37975e 0x28dc1e0c17f02f6 0xf0249dc8f913be 0x23e44ef893b01c6)))) (q (q (q (w 0x23e6085817e8783 0x28e454283c11005 0xf063f184dd1796 0x5f23f1c15313fd) (w 0x24ee1d88a4f13d6 0x24ec3f180970291 0x13fc2b441498782 0xb8e50f82e29277)) (q (w 0x226a4efc2b51415 0xeac2c849eb8b26 0x280e50182e093ff 0x143c0fa8a1f844a) (w 0x28645d787e513d6 0x28664a18a531412 0x165415b8a410a1d 0x8dc44d83110b26))) (q (q (w 0x282c03b8baf0fca 0x294c080881f1412 0x42c518805b00ba 0x5ec08681051772) (w 0x207c50c83c11286 0x17402d8a530202 0x282c08581051462 0x1dc4a1817b021a)) (q (w 0x277a505c3c11772 0xa4451e827f1452 0x226c1888595056e 0x1dc5d787e5046e) (w 0xac0aa881f029e 0xb421983ed1412 0x2ee45058175178e 0x277a50cc9430782))))) (q (q (q (q (w 0x249c1738a0d04ae 0x7d450c82250cce 0x4bc03b8baf0fca 0x28240158155103e) (w 0x2f1c016843307da 0xf045dc8a0b02ea 0x27ac44c49df9286 0x282e2ce89df93be)) (q (w 0x27f613089fd1419 0x1f8c01883c313bd 0x28660bf83c102fa 0x142c2e78a011139) (w 0x20f42d0864d112e 0x5244018baf0fca 0x4bc505889913be 0x123c1ba814f02aa))) (q (q (w 0x5261e0817d1432 0x5ec06483bf0931 0x24c04b87bd0fc6 0x5261e089df0292) (w 0x6ec15b89db0f4d 0x1b5c34c8b471636 0x168453a81970d52 0x2914047859d0b2e)) (q (w 0x5ec01480770126 0x283c33c82a68a17 0x2a9451e46798376 0x2ebc3ef81f50cf2) (w 0x219233cc14909c2 0x19e428787e58b26 0x16c080881904c2 0x1e8c28589b71412)))) (q (q (q (w 0x3244a08a53021a 0x5242708baf0932 0x38c1e08a3b00ee 0x28c2285c17b0052) (w 0xefc02e8857020a 0x137c0bd80290a16 0x1f92285c14909c2 0x28fa33cc14909c2)) (q (w 0x1a1c432893d0b2a 0x19e428781f5141a 0xfb43998a090f46 0x2064015802d0866) (w 0x2ebc42b87df178e 0x1dc0a484e109be 0xf040a78155025e 0x2a32270c50b02ea))) (q (q (w 0x54c0a784e1012e 0x1d52270c3c10a16 0x5fa285c761020a 0x249c10f450f89c2) (w 0x19ec33b8a61127a 0x6ec4c182a503ea 0x21dc43a812f02aa 0xf042ce85a102fa)) (q (w 0x2ebc3f0894309c2 0x2f4a10fc14909be 0x21dc43a81f50376 0x8dc2ce85a11306) (w 0x5f4188812f02aa 0x250c27083c1056e 0x52426f8baf0fc2 0x5f210fc0e3043e)))))) (q (q (q (q (q (w 0x87c3ff467982a6 0xf0433c89190212 0x143c270814909be 0x7d44fe86a88293) (w 0x5540dd87a71786 0x5f436b8699025e 0x25640cc859d0b42 0x43407186791366)) (q (w 0xd3c19c421f8216 0x52410f8bb8869f 0x13841e08baf0a1e 0x5240a7817c8293) (w 0x1a620a4c3c109c2 0x9fc158421f8376 0x1ccc4df81a503b2 0x6f40da89e28783))) (q (q (w 0xa9c0f58a72836b 0xdd41e144e18446 0x1e8e4e188b48a1f 0x88a3efc9ed0b75) (w 0x98415047e58cde 0xc6c28989e29283 0x260e3168b629287 0x10cc217802d1775)) (q (w 0xf0401587329367 0x276e50182288783 0x277e0a780c90301 0x13060a284c1092d) (w 0x27f608481031231 0x2bf41fb8409092d 0xc00581109403 0x28264fe81809407)))) (q (q (q (w 0x88c17081b11711 0x2ed2505c66f0c9e 0x283615982af0212 0xc3250cc1bb112d) (w 0x28144df4a298346 0x28c615882af0212 0x2aba51bc25905c1 0xe40a44a398f92)) (q (w 0x40c53582b08073 0x7d42808564947b 0x29061b5835c947f 0x5f2530c093166d) (w 0x1944f14a738282 0x14042dc406380c6 0x2a162f18ab880cb 0xa2c2b982e904f1))) (q (q (w 0x2a362c28631074e 0x18c424482e90ae5 0x18bc175849685d3 0x184448282e90ad6) (w 0xce43cf836f0f8a 0x17140678a8d0642 0xba65c985e30b8e 0xba40d682f704f1)) (q (w 0x178c2e385c5019e 0x147417d87ac85d3 0x236430789050512 0xc8406782e90c26) (w 0xba62f185c70b8a 0x256a2b5c66b0451 0x2864401495b8376 0x78c30683109433))))) (q (q (q (q (w 0x298a546c36f0aae 0x2a3c0aa8a550d06 0x167423184530f8a 0x2e4c2e283210292) (w 0xe2425b84968d07 0x3b44ab82a6892f 0x1da443981bb0686 0x255e40388a510be)) (q (w 0x255c5318155092d 0x1674233859f0396 0x10d4190825708c6 0x2a3430889050d06) (w 0x17141f685c7019e 0x161c0fd85728397 0xe2423682d90f5a 0x7ee144832d066a))) (q (q (w 0x24140fd88ad0671 0x1ca20fdc321019e 0x1dac16cc0ed157a 0x125e43a88971012) (w 0x167442d82d90ebd 0x17aa16cc7fd10ae 0x19fc40685879396 0x10d41a1841b0d6e)) (q (w 0x167424b82d910f2 0x72c0fd84690b3e 0x2e4c1e8825707da 0x18444828683056e) (w 0x171c2e280cf151a 0x233c31c87248397 0x22ec2c386491136 0x1f14229859f101a)))) (q (q (q (w 0xadc48286830396 0x95c1748a8d0c22 0x2e4c2e385c5019e 0x7ee25784f28397) (w 0x72e2c9859b0395 0xa243d682f31209 0xc8406788d90c26 0x183c28e85c70b8a)) (q (w 0xd0c1dd41cb8396 0x18d2144c8651176 0x1c35442d9946a 0x1a174c8b1001a) (w 0x81a234c241047a 0x1c3d344978426 0xbba2f5c823001a 0x2540bf468382aa))) (q (q (w 0x25da51ac0f712af 0x168c0e64a8d829e 0xf3439b41cd846a 0x17aa552c819151f) (w 0x10241fc45eb8022 0x1eac48143f98916 0x2540d0448b8b8e 0x3e40bd4ab98122)) (q (w 0x2cde20483f49637 0x1ef25b1c0950301 0x76411a4baf879a 0xf3443241d983be) (w 0x1284251879a9773 0x5440a687bc9777 0xfc4d94bc7903e 0x5344118010807f)))))))) (q (q (q (q (q (q (q (w 0x2f361f6815a9797 0x1dfa5e7c10d02fd 0x171a5e9c75b030a 0x111c3a84bd58cea) (w 0x111c3b14bd78f32 0x16945de4bd9911e 0x128c3bf4bdb8b46 0x29340e64bdd903e)) (q (w 0x191436d8504949b 0x13ec22889a297bf 0x2f8e3e48a7697c3 0x5f40ec805f040d) (w 0x2f961f88bbc840f 0x2ec20e6c1d90399 0x25241cb4bb1829a 0x4344da43978932))) (q (q (w 0xb4416a800697cf 0xbb6176817c97d3 0x43404380891369 0xb45d9803e97d7) (w 0x5440aa89b5012e 0x182630485ac97db 0x22425f7c3cd0e8d 0x2eee5dd8789095e)) (q (w 0x1d2a5f8c3cd10b1 0x1be25f9c74f0ba6 0x2d025fac5930b2a 0x140440446b18d62) (w 0x2fe61a1880897ef 0x4025fdc089015d 0xd145914bfd80b6 0x4ac20981249647)))) (q (q (q (w 0x2ab2209c0f70082 0x1d7a5ffc37d06ee 0x7840924c01879a 0x30160a8817c9807) (w 0x5ea603cbb502f5 0x17445904c098222 0x215c1e6873c9643 0x30361e6889a9817)) (q (w 0x226c5dccbb90e91 0x2c50e8396981f 0xcb419784d89823 0x3056063817a9827) (w 0x13e24e3cbbb138d 0xb541884c179826 0x22e04582349833 0x1844309836f03b9))) (q (q (w 0xcbc0ee86149837 0x307660d85f50822 0x307e2d685950ab1 0x1212610c6ff0b79) (w 0x1e7c5ca4c2386f6 0x79c1b7855a984b 0x7d42b2455b8c1a 0x228431d88d4984f)) (q (w 0xb2c1574c29934a 0x140447587269857 0x2c9e09c8b2691d7 0x30b6416843f0eb5) (w 0x30be408843f0eb1 0x30c63aa843f0da9 0x1d92619c1931419 0x227a61ac43b087e))))) (q (q (q (q (w 0x30de61a8773087a 0x30e643784470ec1 0x90461dc2c70621 0x29b60818a6c987b) (w 0xa3c2e080cf04fd 0x30dc61c887c987f 0x1d7c21e8856986f 0x310e14782ae9883)) (q (w 0x1db2622c9b51231 0x2272623c899087a 0x13ea624c771087a 0x4436b4c4b955e) (w 0xb444548be9001a 0x12544e34c4d85aa 0x9242394c4f8936 0x9342394c51849e))) (q (q (w 0x12ec27c4c53848e 0x315e2648c4a98ab 0x256262cc45114a9 0x19d262dc0f301ee) (w 0xc843f646758646 0x101e21284068fdb 0xfe24c1c4151305 0x147c2c743f9819a)) (q (w 0x77628e81dc8b1f 0x2ea24fec10d13f9 0x30d461c4ba98592 0x247e18f891e986b) (w 0x1eb261cc0f918b5 0x18dc38e47ad8022 0x2d062718b408e3b 0x111262dc0f71689)))) (q (q (q (w 0x52400c444589ca 0x28264808a0898bb 0x30924a1c1911285 0x253c5534c258642) (w 0x2a9e4de8af4929f 0x17b218cc31916c1 0x143bd45ed866e 0x1f9e28c87e68ef7)) (q (w 0x306a19fc4e5067d 0xa401f4af59386 0x104e0d28412807f 0x2a625b0c14f1821) (w 0x18dc52c4a998006 0x1ed627287b494b3 0x21720dac18b0369 0x6bc3d6485d8a2a))) (q (q (w 0x1ca626f87288f5b 0x1caa5c0c4e31701 0x2c5e2445788ae 0x104e00284128e57) (w 0x26723e9c4e50fa5 0x139c26b499d89c6 0x20242fe87fc89af 0xe622fec5a30b4a)) (q (w 0x17aa030c061091a 0x17dc2e3448d9046 0xa45ab45eb8f56 0x2f1624b823496af) (w 0x284211aca4d0469 0x126c24a4a1180ee 0x30462808526949b 0x604592c0031649)))))) (q (q (q (q (q (w 0x21ac1e6874e9837 0x1cbc1e6878498bf 0x318e5318b0a98c3 0x14a2632ca6309f5) (w 0x40c4a645298686 0x9fc00289be929b 0x21ac1a188c098cf 0x31ae14582b098d3)) (q (w 0xc42636c0290565 0x4fc5274c6f8596 0x71e0e38af498e3 0x31ce00681af0325) (w 0x65263ac1c70565 0xf344344c778206 0x1c6c04a86c898f3 0x247c27c4c7b82fe))) (q (q (w 0x25364a6801098fb 0x676193832b0339 0x171a63fc08d02fd 0x15454c4c818a72) (w 0x32162a586109907 0x2ab2643c28b1461 0x4436a4c898682 0x322e45a8007001a)) (q (w 0x2448c89fd1315 0x21ec2e9887e991b 0x32461bd8568991f 0x1be2649c2730915) (w 0x16da64ac5eb0386 0x132452e4c9787b2 0x326e57786249933 0x327631981d706f1)))) (q (q (q (w 0x22d445885d3116d 0x24ac2e982e8993f 0x1c00680110daa 0x440cc4c9f993e) (w 0x328628d8007001a 0x64a651c26b0f59 0x102c2fa4ca58022 0x233c2e988ca8817)) (q (w 0x1e64252888e8beb 0x1e5c252888c994f 0x32ae2e988109953 0x18a617cc2f0ffd) (w 0x58c0b080d301aa 0x34e1f685c480c7 0x2bf206ac3ed1295 0xbc15841618726))) (q (q (w 0x295a1c9c27306f2 0x10bc219898b06d6 0x2bf621f8b4094af 0x2932636c02b18d9) (w 0x18dc5ac4a4d87a2 0x120c5908624995b 0x23d447086c30e2e 0x32be380810e9643)) (q (w 0x1bd430a4cb18aa6 0x32ce16a854f0c22 0xa8a65ac2d50c21 0xb446504cb784c2) (w 0x328265ac611196a 0x24da65cc2c5059a 0x42c2854cbb8cc6 0x4243aa450b8832))))) (q (q (q (q (w 0x443aa4cbd8206 0x1da40038769001a 0x3400386d6997f 0x652660c8a90022) (w 0x17aa661c011000e 0x331616582c71942 0x440068007136d 0x6ec3fe4cc790be)) (q (w 0x1bf41114cc990c2 0x19bc47d46fd8b72 0x331c5d780149997 0x15a25d7c00d000e) (w 0x1bc4114852b0772 0xb84343893d11d2 0x331c28081bb03ea 0x165c58f86991982))) (q (q (w 0x9842cc85950b26 0x265417482f7091a 0x340038ca10f5a 0xc142fc87a30022) (w 0xabc23943b98602 0x4400381930772 0x17e43d1800d0f5a 0xee61808305035e)) (q (w 0x154c308862b0b59 0x18421dcc3b9049e 0x7d437d4ccd8bc6 0x333e5a185488df7) (w 0x334642d837b1101 0x14742a8860d133d 0xc1418781af0b5a 0x15461dc82d505a2)))) (q (q (q (w 0x298c307862909e9 0x162c0d7851f0b12 0xee416882d50aa2 0x16240d78a631342) (w 0xb442a8851f0b16 0xa822a8c3b905aa 0x267e0dd8c27145e 0x162c4d0c599163d)) (q (w 0x28be1dc82d505a2 0x267e1308501133d 0x1a644cf82f70919 0x26543548a2f0b2a) (w 0x1eb400880071982 0x162c2398ca1001a 0xadc28f85750b02 0xee416a82cb05a2))) (q (q (w 0xe842018b428b03 0x16e41b181d30a92 0x149c29585690b7a 0x14040fa899f0446) (w 0x19ec37888e9127a 0x984150867713da 0x164c62643a18376 0xbdc24685278742)) (q (w 0xc4c34c899505d2 0xadc2fc81970d1a 0x6bc65082cb08e6 0xc4e1dc82d105aa) (w 0x24144ca852705d1 0xadc2fc82dd0a4f 0xb5465082cb08e6 0x208a2c5c3b905a2))))))) (q (q (q (q (q (q (w 0x20fc452858b05ee 0xb4418980070a22 0x1232189c3b905aa 0x20fc45282f70a4e) (w 0x17e4189800d0a22 0x32841658473056e 0xc4e1dc82d105aa 0xe8426980d31161)) (q (w 0xc1c2c98cc10c62 0xb2c23982b70bf2 0x20fc28883351942 0x183c19b846d114a) (w 0xb5c2a883310a3a 0x4429082f7091a 0xb4416a85810626 0xb444d085950772))) (q (q (w 0x219a189c3b905aa 0xc1418943a18102 0x1fdc0fa880a8627 0x18ec2238a648773) (w 0x14460a4881f0eb6 0x1b4c3de84a30f71 0x3400880070a4f 0x4400387bc8aa3)) (q (w 0x61c00a4581801a 0x44003858b8da6 0x614396467b801a 0x3400a483f830e) (w 0x160644a8580933f 0x3400880070d31 0x4417449a1914a 0x28be12b8ae085d3)))) (q (q (q (w 0x22fa3f2c7e50c69 0x18d258fc8110376 0x2f42de4b439996 0x252452b849499a7) (w 0x10444814cd587da 0x3366014817a99af 0x187266dc25f054d 0x14743074cdd8a9e)) (q (w 0x6ec45c4cdf8a42 0x89c47d880b19c3 0xc841958aa699c7 0x167c4994ce58646) (w 0x1722499c57315f6 0xd343874afb84e6 0x2494242434d812e 0x249625386968e1f))) (q (q (w 0x339e0be81411231 0x33a625584a70d35 0x24925afc5d116bd 0x176c5ef44ab8956) (w 0xaec32249258ba6 0x50c32a4645857e 0x33b609f897699d7 0x2eae43d8c8f1755)) (q (w 0x173a677c08d02f9 0x1592573c27515ce 0x5044c74cf18de2 0x17342b8849899e7) (w 0x119c309457187e6 0x17ee2fd863499eb 0x2dfa67bc7c91895 0x1eac1fa4b7f81e6))))) (q (q (q (q (w 0x157c2424cf98b9e 0xc0c4b9455f8c4e 0x33f6169897299f7 0x33ea67fc59910f1) (w 0x33ea680ca951832 0xb443094cfb85fe 0xe435a4d038bce 0x341e1e688569a0b)) (q (w 0x29aa684cc5510d9 0x342e1458279018e 0x4a4092802513f1 0x1c7a012c291052a) (w 0x26645bc4d0d986e 0x343e26584f896f3 0x3432688c4a30fd5 0x98435a4d0d8292))) (q (q (w 0x3456501815a9a27 0x21e268bc30512e5 0x268cc8750b2a 0x6e405a86db03e6) (w 0x32dc515850305c2 0x21ec5d582611282 0x309a05ac7b3106a 0x34762bc8d1b8a0a)) (q (w 0x1cf268fc1e90b59 0x6ec68c4d218476 0x6cc4184d238452 0x34960f681f30372) (w 0x21d407181bb054d 0x20c2693c59b02f6 0x246400b80891a42 0x5ec0bf8059029e)))) (q (q (q (w 0x34863d98871106a 0x3406680824f19f5 0x6ec694c59510e9 0x5f403b8d229a57) (w 0x18e431a866f0ffe 0x349c43b4d23825e 0x4bc69181f505be 0x52431a867f0ffe)) (q (w 0x21e2691c86f0c72 0x7d443b8d2d8b26 0x52440d8d230bf6 0x1f8443f886f0c72) (w 0x1284312414999fe 0xb660fa82d89a47 0x283a508ca11054d 0x166c693887505be))) (q (q (w 0x283e33f866f025e 0x441886db1a39 0x8a40dd81b90366 0x283c43b81f505b2) (w 0x2b0431a86ef0cde 0x16bc3d98871106a 0x21b401c813b027a 0x5f403b887d0c6e)) (q (w 0x6e431e4d1d825e 0x17640fa89750452 0x189c31288770aee 0x18d44b2866f141e) (w 0x1ecc43888351582 0x4c41af80390c6e 0x12d43c38339026a 0x13e424d84b70976)))))) (q (q (q (q (q (w 0x4bc0be80771a3a 0x283e43e883710e6 0x38c1138b3d0549 0x34760be817b00ee) (w 0x24640e780171061 0x21c441a813f19f6 0x12945904d278f66 0x5fc02c8d270f0e)) (q (w 0xc4415b82a501c6 0x34740f681f304ae 0x2b0449382e51a4a 0x21c43d98a0f0d6a) (w 0x18d4337867f106a 0x52443f887d0c6e 0x206c3ff8cff0fc2 0x34be283852a9a4f))) (q (q (w 0x191441886db003a 0x5fc07182a5057e 0x38c690401d80ee 0x349c15b886d054a) (w 0x7411382370622 0x349443b859b10ea 0xb940fa81f303da 0x249c337867f0dba)) (q (w 0x2b0431a87250d6a 0x16bc3d98871106a 0x524507887d0c6e 0x1ffc67f87e110fe) (w 0xadc151401d9036 0x283e03b82268c8b 0x5fc18880e31289 0x8a41118077046e)))) (q (q (q (w 0x7601c801c928b 0x3192690c0390c69 0x35c693c4f9096e 0x249c17288791a02) (w 0x34c641b88730cce 0x19dc0be89271721 0x7d4114894500ee 0x21dc0fa8d31128b)) (q (w 0x2e4668c81bb1a5a 0x72696c4c918c9 0x206c0a487ff1722 0x13e200eccff0fc2) (w 0x4bc68e4b919a5a 0x34b631a86b50cfe 0xa9a698c0390376 0x249c3248a2b1696))) (q (q (w 0x34c4699c6670cd2 0x1ffc43d82610376 0x21ec1308d2c9a63 0xf7a696c87f0c6e) (w 0x11fc05e84010d2a 0x140c2dd871d0db2 0x19dc4e789ed12ca 0x4bc0bd8d1d01c6)) (q (w 0x5fc11b8a0e87bf 0x264c15b80e30622 0x25141ef82e385c6 0x21ec130887f1a5a) (w 0x2f44a143df991e 0x16ec0f981ed0576 0x19fc17080b51756 0x18d435a892713da))))) (q (q (q (q (w 0x21ec13082d91582 0x6e4647887f0c6e 0x191418840b58366 0x287c34282370c92) (w 0x34243c3447f85c2 0x27ba098c1310276 0x194c36c82bb0a06 0x7b4098863d0c82)) (q (w 0x1dc071847f03e6 0x20d4097817d02f6 0x4c613087b310e2 0x10d45578a210c05) (w 0x126c43684f706a2 0x1c5c2dd871d08f2 0x1a14472870d0dfe 0x21cc43b81311456))) (q (q (w 0x18dc43d8261106e 0x11e6577871c8263 0xb84472847f8e2e 0xf7a2ddc26103ea) (w 0xf7e43d82611a66 0x6e40d981310169 0x21ec69885bb07be 0x323c43f86370ffe)) (q (w 0x98469940b590fa 0x35c1a88c648263 0x340440d883710e6 0x251443b887905c6) (w 0x21ec13081bb0262 0x1f8400e80b50ffe 0x7667f81491036 0x2d60be8a1502b5)))) (q (q (w 0x345a00ec01d1a31 0x153c65a41318602 0xb8e18082788293 0xa921efc0cf04f1) (w 0x249c32482e51696 0x23822ddc6670cd2 0x16ec4a246458072 0x164c43b8d2b03ea)) (w 0x21e23d9c7ff10f2 0xc440988835849e 0x1f8440d87b3056e 0xec01d19fe))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,11677712430),(13,1062978718233084003),(14,117660227911766),(15,130868802688602808906743815),(18,6678478051239745732752),(19,109413823348873),(26,14698373270),(28,95),(31,7933045820878834753671),(34,7822338328240803946633),(48,1053963822531436699),(49,3166841946425577551089311086220187494791651334),(50,13651113095330943262770),(57,66498447057536491931697290),(69,6494042137350181625991),(83,55919313100224310939861132),(90,981886983818297482),(95,1040450275608019079),(96,8117522241875204046988),(105,1099011914909573335),(106,1094495120471548039),(107,8043744272225300602907),(110,13097485548602093813766),(126,133053122240658),(128,8929066404872709161106),(135,136904768684215),(143,3514711),(150,123707340300424),(152,139102583586902),(155,16617195862012035563948715911860674566),(163,1094495670428213395),(164,9187577554025263235241),(165,316950433268988321034756644893),(176,1058466323049701515),(180,121508115734677),(185,11585037213481465929757),(201,873790146729820294),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(205,14905419600110310195234),(206,1117016417008902296),(207,873793445264703622),(208,873797843311214726),(215,107214464712872),(218,2089335797133173826439968242941962),(219,13208413748962376736809),(227,75264635363083714307678375),(229,9187577560622870315190),(230,55919534564749182701256838),(232,136128068501605072126751663333406916403206),(236,833262149740863630),(238,1080992019110232231),(244,1049435480402305164),(253,871548477895258300936769241117),(255,1058448728716075162),(256,1058448728715903115),(257,837765199746654346),(258,1053937981860438154),(259,70729023469513376548593806),(260,128654538793098),(264,1053944579265749130),(271,69518621698681120282239015),(278,125356607938735),(281,1507501),(282,6715407572583371309198),(307,11289920813158069854226),(308,11289920815357093109778),(316,837769598330101906),(317,1089973376620331187),(318,1089971177462849682),(319,1089973376486105234),(323,8929215044004330766538),(324,827016490278240968495615000590),(329,5111783787408652626005325860470984),(364,4722848419710780194863),(369,1139512972521398418),(372,8929251051358054056050),(374,12550758542),(393,16980582641),(395,2028466290842674116885172300431366),(396,282280555275775397087943393298),(402,14794739153262386675778),(415,38689869442725882091987023),(421,8966104026902922125513),(422,8302016731701008482439),(423,69823878766432928203858114),(424,8929282601297611768013),(426,73148055835488931839885447),(428,977398780709625990),(429,1035941177416278150),(430,1035945575462789254),(444,1094477526137757862),(449,12175256455500821782538),(457,1094477526137757831),(458,981897982156300426),(459,8634062630277010899082),(460,1053962173263995018),(461,1053962173398212746),(464,8929151935873978343439),(476,8633913996085943459883),(480,599232499111764944048062873743),(495,950361788171845811),(496,12470512451469814947858),(497,12470512453668838203410),(500,118211795427475),(503,66196621656182437750923407),(506,981902380739747986),(507,1089988771796639890),(508,133055739748507),(509,1089990970954113170),(515,119861331779735),(517,1135041812513841332),(521,828755250638954631),(529,15101288653),(544,132506721845357),(546,103367400792108542938767439),(555,9187568539678377894089),(564,1026919682966675591),(567,1117015867454570648),(569,819754099772031030),(572,1711491561848512627),(575,1855606749924368499),(581,9298276039463032791218),(582,837768498281513018),(587,128655344099466),(597,122408351372412926619615298),(601,2515266406971510306941989988876316),(608,139102919409821),(610,8412728729037172129949),(614,9335079443521531822237),(618,1135030266232520860),(619,284757342233196325944452268046),(624,6288294749438710112992674367979542),(629,13318999609771288756258),(641,194620672491619),(642,194621209362531),(643,194621209395299),(645,968357492902936600),(646,16242229475),(647,113812742193227),(648,67706708771828323725033504),(659,67707889381477186628796509),(660,13208337187767973437478),(675,931039717589282765552942252104),(676,1621361843598065704),(680,564568365803622983227350941789),(683,1080992019110232232),(684,1117020816129196200),(685,131957033476281),(687,63145347830456800377844449370605707290),(693,4722789847075960176654),(696,604188190085763263703031169171),(701,1053958323832209555),(702,269902968788159846498022473772),(703,1639378441399271468),(704,1008905284121591904),(707,767588415002580724163533004850),(709,47153494062834282639663137),(710,9335151511563212128460),(711,1135037413930541228),(712,1135039063399170220),(728,1139544311555875029),(733,11178992651836020047910),(747,13651153627726985224245),(750,13724918087124272185396),(751,13724936101522781667380),(752,503638508511097500995821946896978467684418),(757,9298276039463032750258),(758,9335174029561080512725),(760,1121515068766748853),(761,9335169527061703000269),(762,1135040163111444597),(763,1135043461982617780),(765,576512433309696026),(766,846805999452776386206116528150),(772,9187582063123052830896),(780,13208337187768711635019),(782,136904768684201),(783,152227352245898735853438927594917568786319055415146388936003805256),(784,1139544311555596466),(785,14020102025498824892461),(793,73450729886136926427529384),(794,28992077918),(798,14351864145614343323654),(799,14698127502),(800,14942159955973048975366),(801,127242025229758921382625287),(802,3383424),(803,8855486595260711551120),(804,3449143),(805,1616823056242884630),(806,102266796662930),(807,3547451),(808,990912329109119178),(809,14315123789751604543522),(810,13892796561),(814,3514649),(815,3514653),(816,3187043),(817,15101255881),(818,11745312907),(821,20335034462),(823,3547439),(824,3186995),(826,1859759),(828,14698004619),(829,564555065922452715531917860897),(831,3547447),(832,1080992019110232241),(833,120409074057386),(837,76171477058551796274004120),(838,80273610948709),(839,127008090284167),(840,2028448957264014187361744988487686),(841,3285347),(842,3318099),(843,14942313105852063088706),(844,1035908187906162790),(845,15052993570294320398402),(846,3187019),(847,133605831188693),(848,3481935),(849,3514703),(850,3187027),(852,1089951383434608754),(853,12765570287955625000983),(854,3383639),(856,21269980649851854681295169527417667606),(858,576512433309761562),(861,3383643),(862,5534599734548390174802),(865,3514715),(867,916177787583101432530488442964),(868,131951194357894),(871,8966176068551893532811),(872,3514721),(873,702641815480746012),(874,1116972981198831736),(875,1053922586415644778),(878,3449191),(879,70730278001249820706291850),(880,9298280542512569057464),(882,118761685926041),(883,125903880405126),(885,14429692051),(886,3383659),(887,3416427),(888,3481963),(889,1261583),(890,1135041812513890484),(891,13466573562360965169186),(892,15705358563),(893,3984978645767281827866),(894,287236849347309189185243791398),(895,3449203),(896,76171514204269013099806900),(899,16645005533),(901,3121529),(902,3449209),(903,28413151371721600143802394),(905,563003285842886688),(906,123709555318987),(908,4722929496601989464156),(909,1228939),(910,1711436585998639196),(911,4722911482202540408888),(912,1414189110826229786),(913,136904768422069),(914,28186771550),(915,28455207006),(916,12618009843415447429145),(917,8929066404873044705419),(920,1414180314733232157),(921,8929061901822569136274),(938,684627416971264024),(956,837771247530205330),(957,1089998115900416135),(974,8929061902373466046630),(975,9187505488733838868674),(977,15369437304),(979,837749804301860922),(981,133605831123122),(982,1026919683100868776),(984,1139539913039519898),(986,284757342233196325944452268058),(988,981864992377716826),(990,1008886590141939808),(991,824256598411174023),(992,1094498968963555482),(994,9003105606939157643476),(996,15101173917),(998,1163291),(1000,23287824478),(1001,4722848418613416312911),(1002,1135006073687965820),(1004,8265136760399987286172),(1006,108211921663782136115421254),(1007,1878064824006098994),(1009,1008926723457204320),(1010,4722789847626051567654),(1011,297140974714950986839901093940),(1013,104575551798932480008347677),(1014,116009685147786),(1017,927841585306451985),(1018,819741454247182390),(1048,16616688732438838669006218255830958086),(1050,117659623825494),(1055,684626314707345437),(1057,221199),(1070,2454431560583041301546289728946210),(1131,1094495120471548102),(1132,136905573990569),(1133,2941231),(1134,1117024664016846937),(1135,8412692696941886718105),(1136,27717009502),(1137,23690477662),(1138,3383611),(1139,2028448957264014187371642338213922),(1140,3481959),(1141,38689869460746878073749542),(1142,8486326530506415587462),(1143,25301090398),(1144,11142297321521979711530),(1145,1080983767806124125),(1146,28723642462),(1147,13892788359),(1148,14429569159),(1149,11142315338119512449038),(1150,8965991420966902775942),(1151,282280554095039643588122443794),(1152,118209782169742),(1153,1135043461982617785),(1154,837771247731761298),(1155,16980386011),(1156,1139547611231568050),(1157,102816753590396),(1158,15101141145),(1159,16711950489),(1160,14429659278),(1161,14429667481),(1162,84672663699510),(1163,13892968602),(1164,963850593868234838),(1165,1013428123927216264),(1166,819733752497750062),(1167,1026942225639629000),(1168,125909182128248),(1169,16174743721),(1170,2535600817310809674953263623241762),(1171,3416379),(1172,1163287),(1173,1134987379708313724),(1174,837755852756664378),(1175,1135009372759793820),(1176,1135009373028253852),(1177,5132034008455146133830219586699419),(1178,1139536065151385753),(1179,9335079445721964413122),(1180,118211594494102),(1181,1630427866859126826),(1182,3481903),(1183,8264798949191549976654),(1184,11437499272096421175334),(1185,29922832695026112912244742),(1187,138555110105300),(1188,120410617782426),(1189,118761685926023),(1190,8412544060559849750675),(1191,8634067138824709456076),(1192,2810167),(1193,16980418780),(1194,3449175),(1195,11745280135),(1196,819735405792378934),(1197,38689426680315922522431502),(1198,100615582810248),(1199,1544761063621574670),(1200,9335079443522806939842),(1201,9150593984536427307062),(1202,3416445),(1203,9187573042176412975271),(1204,113811198787734),(1205,13892796555),(1206,13893066891),(1207,954862087452139666),(1208,6899902018972895789110),(1209,963869287847886934),(1210,14315123807345938333762),(1211,10336018579),(1212,12550611091),(1213,1139547611231617208),(1214,16309330098),(1215,102816283836555),(1216,120409073827982),(1217,16443654365),(1218,1117016417008984216),(1219,102814740168794),(1220,102816082477195),(1221,14430003350),(1222,123709488259223),(1223,10335953035),(1224,2580791),(1225,2176963526167573512214),(1226,1139547611231699122),(1227,14698070163),(1228,3416411),(1229,2842967),(1230,34760011924706101771681818),(1231,564555065922452710034360025104),(1232,1035926881885814886),(1233,1139536065151434946),(1234,136354475286653),(1235,1117015865105063990),(1236,963870386151424146),(1237,990912328639307915),(1238,136904298651801),(1239,8486484121853924925523),(1240,8929260079443331440723),(1241,8486470663288824971407),(1242,7932924192900087103622),(1243,927821796849270862),(1244,8634085096041432768608),(1245,1117019166458519654),(1246,16309330130),(1247,1035923583082487942),(1248,136355549806721),(1249,16711983288),(1250,9187505488733100589209),(1251,1135030266030686301),(1252,1116994424628682904),(1253,11437445227251558137903),(1254,8486484158686758821927),(1256,12618523288958145331287),(1257,1135009373095297180),(1258,1094477526070509718),(1259,136905573728361),(1260,1135037413930401964),(1261,2176941006520437751822),(1262,1400645325454360590),(1263,120410684416142),(1264,10403078286),(1265,2028404384168011861222355525255174),(1266,2170465435547780508135207559380998),(1267,981863342908588048),(1268,13872496542762679066649),(1269,15772418144),(1270,3416435),(1272,11142315338119445266446),(1273,55617118538808251510825103),(1274,76169484810177539709419654),(1275,56524071171448703609356424),(1276,977373487780929670),(1277,13651153631026661179442),(1278,100615448510550),(1279,1135039063399309484),(1280,599229175598864247485581377675),(1281,963870386017198219),(1282,138550948733084),(1283,9150422825756194070571),(1284,824243403734728790),(1285,130873009199293903900368938),(1286,873799495061913738),(1288,11437674910282462576655),(1289,13208332681418425950255),(1290,1204366),(1291,13892763783),(1292,8486511180284925698087),(1293,1711498159119638644),(1294,14161232019),(1297,11476877451),(1298,1400971),(1299,76472970792326687528386754),(1300,1135009372759728284),(1301,1414193508872806426),(1302,13355929156954310008879),(1303,8486331036854822174771),(1304,623991299897477058095354331292),(1305,761188061149233288),(1306,11745304711),(1307,1414162722278776874),(1308,8412728726837745918105),(1309,14698438810),(1310,12349530259),(1311,109412029912708484048576559),(1312,1035947225669755014),(1313,16711549081),(1314,113809252540462),(1315,1058466323049865370),(1316,977391631870337164),(1317,1080987620191428728),(1318,120406858768467),(1319,12282183827),(1320,15101239507),(1321,1094495120404332698),(1322,68917073748282960992862402),(1323,8412710711340798935190),(1324,4612231017210527285304),(1325,120410952851598),(1326,8412728726839155589314),(1327,8265109701964690702432),(1328,13893197963),(1329,9187505493132019597506),(1330,4722803383716721393696),(1331,8412728729038447247554),(1332,8486331036855090684078),(1333,12013715603),(1334,12282282131),(1335,113643749955257344492765209),(1336,7933050325029493072014),(1337,10537255051),(1338,873791246241448070),(1339,1026944424528675010),(1340,75264635363109006095352008),(1341,1121515066820534441),(1342,1914089222441615402),(1343,4722789871818260496410),(1344,1035935120370294823),(1345,1695939),(1346,9335174031210079281335),(1347,1035928531287302278),(1348,1507377),(1349,16711950551),(1350,14698094739),(1351,837748702038319162),(1352,76171514204260216671240372),(1353,563003285842837578),(1354,1482928),(1355,131953543463056),(1356,900803498089742475),(1357,1364621477110136854),(1358,16645005537),(1359,12349415569),(1360,1121520016703504534),(1361,139104597278893),(1362,927843787484176442),(1363,9298276039463033012434),(1364,1094493471136735379),(1365,8670992152169519997106),(1366,2028466291749516060052333485178886),(1367,8412728726838417309849),(1368,7379490355387416322188),(1369,1040449725517127830),(1370,12765709902292852490266),(1371,13892763793),(1372,873797845257437327),(1373,84672462856331),(1374,1544765462205054998),(1375,1035925232752582790),(1376,27918336094),(1377,38690238350587407785787421),(1378,1121529913046376658),(1379,8633918497494601515146),(1380,4722789853673566847002),(1381,4722789852024635015190),(1382,38690090763102576200327190),(1383,38690090763120168722120729),(1384,61661710828964941218824330),(1385,1441849),(1386,15637807273),(1387,1950088878576943126),(1388,69521204589670402503540930),(1389,118211594469465),(1390,136904298954967),(1391,1139547610493149365),(1392,8486331036855090659496),(1393,1094495119531794579),(1394,100617260703910),(1395,1094498966614499475),(1396,1121529913046130869),(1397,1139547611231781084),(1398,1843289),(1399,1843293),(1400,1058469622188753101),(1401,819733753772818478),(1402,9187577558973266985127),(1403,4722911475605470642232),(1404,38690090808160015501156377),(1405,1099011913835569335),(1406,103367622207080622914215958),(1407,9150404798711757217846),(1408,569520428081687583222958457026),(1409,76473561182725834091962572),(1410,38689094629935189986861085),(1411,1843413),(1412,1228827),(1413,136905573990583),(1414,1094493471136465043),(1415,113813010628679),(1416,16617114724944771795730637837180223498),(1417,120956816359563),(1418,842273196279382070),(1419,133597307232307),(1420,1053937981860438159),(1421,12282183833),(1422,1094498417932353582),(1423,9150620988537844391975),(1424,601692661014597149105536589850),(1425,2028466291749516073565333873770506),(1426,981886983818403975),(1427,38689094629935189449990173),(1428,101167352135827),(1429,133603012305043),(1430,1117015867454570701),(1431,13355929156955920785479),(1432,4722888963654916227154),(1433,1121520016971981005),(1434,9187505493132153921730),(1435,995415378779332754),(1436,576529479565557852),(1437,282280554095039643588122443803),(1438,466993),(1439,63145348290971402350547985950191345693),(1440,12618090910408166268950),(1441,38689574254270711222099982),(1442,10067517575),(1443,1080965077316993168),(1444,1261591),(1446,118761685434451),(1447,136903694680181),(1448,1855553423610380380),(1449,1089973926376136850),(1450,8855450565913735274640),(1451,118211594018951),(1452,4722929499351238295644),(1453,10066550799),(1454,1612416766616059942),(1455,133605830336563),(1456,128657558978707),(1457,96217603424391),(1458,1121523865061089449),(1459,1026915284316037259),(1460,118761685459027),(1461,6937420966373282454330931436748870),(1462,1950085030084952078),(1463,9335169527061367455961),(1464,7379494858986439647366),(1465,13355924648406880313355),(1466,8929206035155875692742),(1467,1089990971155439762),(1468,15385534868678362488858),(1469,12766097243746845032539),(1470,1040449725315375251),(1471,86321931640974),(1472,12618090910408166268998),(1473,120960977617053),(1474,1139547610225057986),(1475,16174743697),(1476,101167352037427),(1477,120410617757883),(1478,15637872809),(1479,11812544665),(1480,1121521666641903773),(1481,133605831155925),(1482,981904030141407378),(1483,120958493655094),(1484,1035947225669755031),(1485,11342651537),(1486,100066833702966),(1487,1121529913046163637),(1488,972895727079514247),(1489,118761685434503),(1490,102816552386614),(1491,4612122919274464084000),(1492,101716369547318),(1494,14698602643),(1495,564568365360901125458321621136),(1496,14429937811),(1497,73148055835491134084399250),(1498,873796744135131270),(1499,8966135548799832473746),(1500,131955220938849),(1501,1135026963334570077),(1502,8486470663288824971398),(1503,1094498968963571890),(1504,1094498968963571893),(1505,73450582456316567458594962),(1506,70729023428980979499384970),(1507,1008891537675518010),(1508,981902926401323098),(1509,6641602578040726118458),(1510,601703846640862854327546560650),(1511,14429905038),(1512,166579971375130),(1513,6862891440531216744481),(1514,1099011912761753775),(1515,9150287705671201398812),(1516,9150566928848098377817),(1517,968389380350853254),(1518,8264979100320718872634),(1519,282281160255261575416230772770),(1520,1139536065151557826),(1521,1026944424528593053),(1522,73450730012249808406995078),(1523,968374534997622918),(1524,1121521663957368967),(1525,968374534997680271),(1526,599227965676834866890716364943),(1527,1053921484756230223),(1528,981897974974726161),(1529,9298248963432396005392),(1530,1974499),(1531,8486321992267675230262),(1532,8486321976872633163830),(1533,96766755143815),(1534,73146911988708436817862795),(1535,2028466291749516073564784185065478),(1536,927825092631789585),(1537,6789199049178161004692),(1538,12550520971),(1539,873796744336457862),(1540,7896026203352466604166),(1541,963883579619418198),(1542,131956428365841),(1543,131956429406352),(1544,13208386729564038815782),(1545,1135028616763613340),(1546,12013748371),(1547,1135030815786868892),(1548,16711549097),(1549,8043618171440029876359),(1550,5111783787408652626005323712725159),(1551,9150670557825929183400),(1552,1896078671618916402),(1553,104576031423286146071388186),(1554,75264044968212307621019794),(1555,13355929156955920621615),(1556,138555109933185),(1557,136901480038566),(1558,9150422813659485626426),(1559,9150548930945954291766),(1560,74959009283906837427200087),(1561,7158165463545855164550),(1562,1008923974476701785),(1563,1117015867252736089),(1564,84122774093878),(1565,12282364073),(1566,12282355881),(1567,134704335896755),(1568,7896134288640320413774),(1569,1103483076057931942),(1570,6752183951195412414550),(1571,8634085116382599127127),(1572,8929233021562488823895),(1573,1026944423790395545),(1574,1121524962492252266),(1575,9298167934925336166493),(1576,1085467577835462710),(1577,819754100107386934),(1578,15101288605),(1579,8412728729036769173657),(1580,68917073748282960992985282),(1581,10268844167),(1582,15033810990),(1583,1135020365459718241),(1584,927827294809759772),(1585,75264635309063060177043639),(1586,1121521666641985730),(1587,599232499111751435999570624679),(1588,9298194954321929101383),(1589,101167352160406),(1590,101167351849095),(1591,16711606448),(1592,12282208403),(1593,68915413320611904489668742),(1594,75264635363083714307678358),(1595,7158160953349493571718),(1596,1117005965339402257),(1597,131953140613266),(1598,1026944424662884552),(1599,11745280145),(1600,1099011915244781735),(1601,900805147826987147),(1602,1121530463808970936),(1603,623991299897477058095555657884),(1604,17115838912022541379696567684838801414),(1605,1116991675178483832),(1606,878302542450212950),(1607,9298249001915302977622),(1608,13355924648408021327914),(1609,76171477315281164759933111),(1610,5111781311830583937523975525310631),(1611,13651113095330339184727),(1612,68917073748281861346967709),(1613,1711491562049871988),(1614,73450729886136926427553966),(1615,76171477310752275358351477),(1616,124806650757288),(1617,8412557571359201657000),(1618,564559297457987292910505246854),(1619,9150566931049000927325),(1620,8929206002164486258781),(1621,9150404784419448447030),(1622,563016481593081948),(1623,76171514204269010885206196),(1624,623997044361412269568255492265),(1625,9298280542513239851177),(1626,1121530463204958380),(1627,11437499272096421175318),(1628,1121521114201645228),(1629,9335079445721964536002),(1630,824242304827080728),(1631,810742502202212376),(1632,1053941280395296874),(1633,68915929865476964667949194),(1634,76171292586608009307111596),(1635,927840490828922958),(1636,8486430115490425069607),(1637,15975362285431414972430),(1638,1139547611231748280),(1639,297137347420983308888509530152),(1640,8265123242997524987979),(1641,13651108582381641228307),(1642,8966144560948835467414),(1643,1135043461982658745),(1644,10335936647),(1645,11437247068317056942099),(1646,136904701575337),(1647,16711983320),(1648,8634112112688173015079),(1649,747786514375139103323181146126),(1650,138555110088899),(1651,7895913608963064643670),(1652,123315045737123898500644930),(1653,113812004118673),(1654,10537345171),(1655,11745312913),(1656,1914089222441812010),(1657,10537279627),(1658,1121530462734844057),(1659,1026944423119003801),(1660,8966135553199758000274),(1661,117659019747414),(1662,7896039728446342111318),(1663,14362730582),(1665,136905506881717),(1666,70372704010266),(1667,963883576465211409),(1669,12483739827),(1670,614085967227338116651662868536),(1671,16980385949),(1672,104575662488404121520398365),(1673,4722884448507799199770),(1674,4422095188154644224748008728879250),(1677,896375582583995310105178890287),(1679,8892393589807288295564),(1680,3539072),(1681,14020102025498824810587),(1682,2028404386284037923464322595741730),(1683,1121521666642108610),(1684,132505513279574),(1687,108211921663782136048042022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577435,get4 s2577435 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577435 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b823d9c1f505c1 0x92c4b9494584de 0x28bc16c49cf84a2 0x2bd41478c1c93df) (w 0x287e28085bc941f 0x25ec666836f0d01 0x155c1b786128d03 0x18822f7cadf0bde)) (q (w 0x1bdc2bf462184de 0xa2c14882ae8aff 0x28861bd8a2c8def 0x23ea516c1c10f39) (w 0xab2517c1f517a2 0x9614581a5004a 0xb2c2a5824515c1 0x741638130855b))) (q (q (w 0xc44126813095bf 0x10ec63c4adf95be 0x2eae38988009697 0x2f4646a84a1111d) (w 0x331a63cc7130f71 0x2d2c2794d01879a 0x1a5c33982689697 0x19ce1a18a1284d3)) (q (w 0x34262e085c30395 0x2d2c279843b0e99 0x31842578c5e9697 0x1d2a5a5cb4b1a2f) (w 0x184a68cc867079a 0x12845f84d1d9306 0xf346204d2b89e6 0x128459c4d2d94ca)))) (q (q (q (w 0x2eae5d588129673 0x330e0d7800d1985 0x92e12582510f59 0x23aa698c9bd1161) (w 0xba2699c1bb0686 0x128444542e99162 0x128439f4d35919e 0x12a434d4d378e9e)) (q (w 0x95c35a469b895a 0x216409c87849a73 0x34f60e1879c9a77 0x34fe28c85150c01) (w 0x12126a0c54b0c29 0x127c5608999073e 0x328e6518ae0893f 0x267a6a1c3b11771))) (q (q (w 0x1eb24cfc0070022 0x8dc0584d45851e 0x76e0ed82b29a8f 0xd6a503ca07118d) (w 0xf246744d498006 0x279e1e689e699d3 0x14aa294c1bb0a51 0x2240bb4d4b8686)) (q (w 0x1c00886d282ef 0x50455d4d4d801a 0x1c00886c89577 0xf642de4d4f801a) (w 0x20e44734d5184c2 0x239a3dbc8830f6e 0x20e63e588ab1096 0x239e46484a11111))))) (q (q (q (q (w 0x4aa6a9c13d0c81 0x4ec6a941db83b6 0x35561e28aac9aa7 0x18426abc5e70c21) (w 0x322420f4d598b7e 0x6ec6084c89883a 0x35765f788629ab7 0x23244618313118d)) (q (w 0x1eb40088cf89abf 0x358e21d871e9ac3 0x359618283011941 0x359e18283011915) (w 0x171a6b4c7ad19f1 0x5cc4474d6b852e 0x35b641688c70f32 0x230a6b7c639119d))) (q (q (w 0x9526b8c82903ea 0x276a6b9c1a50352 0x32846b449db83ea 0x1c3dc4d698022) (w 0x353a6bac011001a 0xd0c45d4d77915a 0x1d7c22388689af3 0x35d64428d749af7)) (q (w 0x1cb26bec4471059 0x35ec1e6874d088e 0x62439e4d7f89e6 0x1c00a4d818ec2) (w 0x1d0c4cf4d83801a 0x1d440c4872e933f 0x6146a6472f907e 0x111c46a483f997e)))) (q (q (q (w 0x35f43ad4d858eea 0x1e14257886a9afb 0x13cc2508c5e9b0f 0x233c25787949b13) (w 0x36361e687429b17 0x363e6bf84a11b09 0x364612382531aed 0x30626c4cd8f1b11)) (q (w 0xde46574d8f849a 0xb1c0d281d703c6 0x13a446e84f29b27 0x248a471c8e31b2b) (w 0x10f43b54923858e 0x2164040873e9b2f 0x1d7c0c287849b33 0x367652c82e89b37))) (q (q (w 0x367e3b781850f29 0x20fc65f81850f1d 0x368637b879c907f 0x21fc43e8c8f0c49) (w 0x2b8457487ac991f 0x1eb26d1c59517ea 0x1eb44ca4da58f46 0x2a8c1808da79aca)) (q (w 0x35945c94aa38bc6 0x33344bd836f08da 0x18cc5fa8c929b53 0xcc5de4dab8b2a) (w 0x173a019c2b30866 0x36be6158dad8a72 0x235a6acc52d1ab1 0x10ca299c10f0a66)))))) (q (q (q (q (q (w 0x109c29f453d8a7a 0x34c29986070556 0xaae1f68daf1ab2 0x2a9a299cdad055d) (w 0x104456c46079726 0x253a6acc903065e 0x36b64818333082a 0xe6a6d7c3950ae5)) (q (w 0xacc1d789bf0006 0x86c2128c2509aa 0x30fc58583030432 0x270c2ca8da315c2) (w 0x43a1cdc3f10596 0xac461584070a6a 0x14d4159410f8596 0x30fc5858611084a))) (q (q (w 0xb2c1cd85a7021e 0x22445ec8d2a821f 0xe6e6bf8d891a6e 0x309616187ad1989) (w 0x13ca61fc4110b95 0xbfc6394d2b9a6a 0xdc42184c738466 0x11d2013c049004e)) (q (w 0x32545724d358666 0xb0c6624c95834a 0x324c29c86f8998b 0x9cc15889d50596) (w 0x1f546ce8c8a9b13 0x2d9e1818b669b3b 0x368e4678a591195 0x36c641781f51191)))) (q (q (q (w 0x1cce39981c91889 0x328a69ec1a51a79 0x328e16589c305e6 0x2a426d1cda31199) (w 0x32bc2ab832f06de 0x9ae1658ae104d6 0x2a4616381a51961 0x340d780071949)) (q (w 0x17141558406994b 0x14d42968da90566 0x178c666897b0a9e 0x14dc2d884748557) (w 0x16c6217843306d6 0x178c4bd84070b89 0x10cc1b584749963 0x2f7440e436b885e))) (q (q (w 0x2a465488ca297bb 0xbfc6d4c3031aed 0x440c98c2a9b67 0x6bc3d680070327) (w 0x36d617f8303001a 0xd66018842706b1 0x36de3cc8cad0f2d 0x152c6428297195d)) (q (w 0x32164e18db48a97 0x290a6dac5a11771 0x2ee26dccc8503c6 0x36e46574dbb8b3a) (w 0x30743ce4db985fe 0xa2c5704dbd9386 0x9344a2830c9b7f 0x1e724a2c3110466))))) (q (q (q (q (w 0x1d1a633cae118ce 0x12326e0c73705b2 0x95c1378cc105b2 0x1926e1c21d15c2) (w 0x19646588c30bea 0x371616486811485 0x1f1419089611545 0x14b4230845b0b8a)) (q (w 0x178c6e2854f0a9a 0x11861648ccd12f6 0x1fb22a6c24d1b21 0xbcc1788533001a) (w 0x70c13982b10f46 0x14e42f5453386f2 0xde6139837905e2 0xbc42f582f31941))) (q (q (w 0x14e6139859b192a 0x23843658b4b1815 0x2a8e3c78d4c8fdb 0x21e2605cd8b14c9) (w 0x33026a6cc0b0876 0xc0c127848d13de 0x27be10e82ff0622 0x43401983ed021d)) (q (w 0x34b41e68d86821f 0x13a42cb810f1b82 0x27bc51882570e5e 0x43e2ca821d0b26) (w 0xc636815b1411 0xcc15983ed137e 0x1fb45958419021a 0x1cbc10e810f0b2e)))) (q (q (q (w 0x28a42c9859513de 0x16544f78a3104de 0x319a019c21d0b26 0x43e17f8311049e) (w 0x28c4502828b18cd 0x2f5a087c21d021e 0x43a4f7cd85095e 0x21e2019c5950066)) (q (w 0x21da087c76f087a 0xcc6dd4a09988e 0x311e0a0896a9453 0x18d44148d711415) (w 0xcc18882371452 0x1d6c21e881a8067 0x34b656187949453 0x13a46c2cc371815))) (q (q (w 0x80a6ddc72f1b23 0x75c3ce4203944a 0x37063918cae944b 0x5fc0a08c6d1865) (w 0x4344c58dc582f6 0x4246194dc798e2 0x6ba6e2cb2b1b8a 0xc4417f8dc9849a)) (q (w 0x37161198cf31b8a 0x1bdc14b8c811461 0xc44123830d04de 0x372e0198dc5043a) (w 0x28326e6c0870cf1 0x2d126e7cc330392 0x367c5324dd18212 0x375617f81ae9ba7))))))) (q (q (q (q (q (q (w 0x37446798b870d91 0x18426ebc03318e2 0x1bdc14b8a310a6a 0xc44123830d0516) (w 0x1b542578cac9463 0x3766354892b0da6 0x29940c28db70f35 0x13a44e38c370ede)) (q (w 0x31ac0868dd91b9a 0xc441238253061a 0x375c5188a3d1ba2 0xce10e80331b96) (w 0x290a518cbeb179d 0x11a5e7cc8503ae 0x24ba0edc12b03b6 0x76c2358a43179e))) (q (q (w 0x9bc4da83270656 0xac41598c6d1866 0x5ec0bf80591656 0x11ac09441db81f2) (w 0x9fc14683270656 0xac46368c331b8e 0x3e40bd817f00b2 0x24ba13fcdb918e2)) (q (w 0x76c13f8311004a 0x34e43d341db81f2 0x1640978a3d0562 0x76c62d817b02fe) (w 0xce274803301f2 0x9fe0cc82a90915 0x9fc0bd814518f1 0x5449584470312)))) (q (q (q (w 0xb2c16487550daa 0x331213fcc710066 0x5040bd82a90606 0xb9c0fa8d5c851b) (w 0x164c31a864f154a 0x95c0bd812f142e 0x4240bf802b056a 0x2ee4019828d04fe)) (q (w 0xa3413f8109142e 0x14ec61f427f8066 0x1e12146c43306d6 0x11ae3c487931442) (w 0x34c1f685971ab1 0x20b2497c5930df2 0x26f466a45118a22 0x14fa5e7c3ed02a6))) (q (q (w 0x16546da45c38b86 0x26c5be89b497d7 0x165c3f64b7d80b2 0x26fc5364c3f8e5e) (w 0x1640ad4c6b800a 0x32160bd817f18f3 0x30fc086898b125e 0x31ac13f82cb0592)) (q (w 0x87401982c717d6 0x35761f68b569ab3 0x5fc02c815b136a 0x35646dd810d02f6) (w 0x87413f8beb18d6 0xcc16382cb0592 0x33940cf8c2484ff 0x1b9e37382c70596))))) (q (q (q (q (w 0x2fae6e88c7119e6 0x1b9c612c14f149d 0x374a6accdd11b9a 0x13a461b8db5938e) (w 0x165413f8beb1ab2 0x2fae01982cb0592 0xfc4554828d14d9 0x2fac0868a3104ea)) (q (w 0xcc16582c909d2 0xaa438d428d84fe 0x164c37c848b0dce 0xa346358dd10596) (w 0x9fc10e8033058e 0x1b9e3898d748553 0x2b412387d5107e 0x21c679817d00aa))) (q (q (w 0x28c461b82a90d92 0x37446ac828d18d6 0xb0c274821d04fe 0xcc16382cb0592) (w 0x1b5452c892a84ff 0x2df40bf428d8d52 0x3672154c10d02f6 0x1cbc6054beb8606)) (q (w 0xaa461b859517d6 0xadc274821d0ef6 0xb1c16582c90586 0x1c7a605c27f0066) (w 0x32fc6458c9f088e 0xb2416182b70606 0xcc165827f058e 0xcc16482cb187e)))) (q (q (q (w 0x31ac1e0817e987f 0x285c5dc4d59821a 0x2fac6dd4db78212 0x302c6ac8c37187e) (w 0xb0c15b84e9043a 0xcc16382cb0592 0x33cc1464c0b84fe 0xa3261fcdd118e2)) (q (w 0x864056808718d6 0x356461b8c3f13a6 0x13a410e82530b2a 0xb1c16582c9056e) (w 0x302c6e8827f0066 0x2fac5188c36987f 0x53c6da4beb98e2 0x302c61f8beb149e))) (q (q (w 0x30dc15b82c3058e 0xcc16582c909d2 0x91c6ce4db584fe 0x21c0be8055015a) (w 0x374461b8db51bb2 0xb0c1638c0b17d6 0xb24165827f09d2 0x368a5f5c033056e)) (q (w 0x5ec066842f086a 0x30fc5f5810d1462 0xadc165827f1816 0x27642d640338066) (w 0x154c4b3846d065a 0x328c1798c2b193a 0x1eac08680f90596 0xbc45fa8d890bd6)))))) (q (q (q (q (q (w 0x9fe13985950b26 0x1aa44fe86b10f71 0x1d2a358c10301c6 0xe9c03043a18742) (w 0x142e07d850a80c3 0x32323d5c0f91979 0x13746884967801e 0x2fae0d28cb293fb)) (q (w 0x31ea156c5530559 0x145c2be4c0b8b32 0x24960c889248afb 0x3492012c2910049) (w 0x145c2bf4c3f831e 0x20c60c788308aff 0x34ca59cc6391671 0xb2c65744e789ce))) (q (q (w 0x81e0d1820698f7 0x283a60ec9c31839 0x137c5a54a0f9386 0x138e2718c8889bf) (w 0x259a031c18300c5 0x18e469149678026 0x13962728c229697 0x24922f4c5e91605)) (q (w 0x137459c49258a32 0xd36001834c89bb 0x2a42499c5851265 0x28022a5c2cb0a96) (w 0x12bc5ac4a0180ba 0x1f541748c8b1546 0xc4417a82f1049e 0x20fc0fd4a9185e6)))) (q (q (q (w 0x1c4436882f51546 0x322c64f8c370c06 0xb1c1618ba90faa 0x152c14c8a91056e) (w 0xbcc10e84e904fe 0x2fb40bf454b8066 0x434388cbb102f6 0x13a410e827f0a96)) (q (w 0x42463b427f8066 0x23342fa86248a97 0x233403288ba9523 0x102419986de80cb) (w 0x25c36fc39707ee 0x280410482ef032e 0xbac1584b039476 0x21e42fa8a6e9673))) (q (q (w 0x36122fac76f119a 0x2d66274817b01f2 0x233a5f6c27f1b21 0x1b344b2827f1522) (w 0x13a44e3827f1a56 0x1b5421d89188d9b 0x1b3421a812b0042 0x5345f680f902fe)) (q (w 0x9fc0198b5902a2 0x5f45278b028d9b 0x844fb4a9182aa 0x5ec0bf81510b16) (w 0x1b3439780f912f2 0xcc10e82f51522 0x370432383108d9b 0x9fc10e86cd0c8f))))) (q (q (q (q (w 0x3e461b86b08d9b 0x13a40be817b010e 0x5343644b039ba2 0x37445818b5982a2) (w 0x1eac0c286d297db 0x5f40bd8a4f010e 0x271c5f68b591ba2 0x13a417a8a910f57)) (q (w 0x346e74a919ba2 0x364c13581af17db 0x270c51e831105e2 0x87436682f31522) (w 0x1fb2366c27f0066 0x3e461b86b10126 0x271c0be817b0052 0x34b449546b189d2))) (q (q (w 0x2ce23f6c14d02a2 0x13a461b87ed0212 0x2a46019827f0d62 0x1b5448c843b0fd9) (w 0x2d1a3f6c14d02a2 0x2a443f68b398826 0x9fc019821d0d62 0x152c0cb82ee9523)) (q (w 0x5ec52780291402 0x152e0aa8a3b02fa 0x5ec0a88b390b15 0x2ce639780f912f2) (w 0x87459c86471521 0xcc2a5827f05ea 0x246421d8a648c8f 0x2c0c0a8814d0daa)))) (q (q (q (w 0x13a43d54a919ba2 0x364c13547ab9ba2 0x191c3d5859b0622 0x87436682f50a96) (w 0x3252135c27f0066 0x30cc31981510d9e 0xe4c1398ce50a72 0x327418843939656)) (q (w 0x9ac1c985f90a66 0x1fb2135c033043a 0x6143aa45339b6e 0x14cc35846338da6) (w 0xb2413f82f50e5e 0xcc2a5826b0596 0x2a44179883e84ff 0xb0c16384e9138e))) (q (q (w 0x152c13582c90596 0xcc17a827f0066 0x14ce1798cc484ff 0x9ac13f864784e6) (w 0xb45d9426b8066 0x1c44019427f96ae 0xac2358c26b021a 0x43435882730a66)) (q (w 0xbdc019c03304d6 0x14ce09785fa84d7 0x1d6a358c3051aed 0x1cba366c7370312) (w 0xc1c41f46cf860e 0xc145128d768e23 0xcc180831104d6 0xb1c1618d768f57)))))))) (q (q (q (q (q (q (q (w 0x1eae01983050f56 0x1bce09786f311f5 0x7d431a85fb0cde 0x8dc127848d1982) (w 0x1fb618283110602 0x1c2ba8a3f0d31 0x254c3188011001a 0x1744377849b0b2a)) (q (w 0x33046b18ac114ca 0x1234645897305d2 0x30dc16182c7056e 0x1eac2c987ed0592) (w 0x1c44274803304d6 0xb1c16182c9060a 0xcc3d585930fda 0x25345f6463184d6))) (q (q (w 0x1e740eb8c67035e 0x270c1888301060a 0x87413586310596 0xb64461426b8066) (w 0x16742c98bb88c63 0x75c5c486308e23 0xc0435882c70622 0x1eae01982f71052)) (q (w 0x360a4a6c24d1875 0x31ac6638953079a 0x1fb453282c70936 0x165c2ca83050602) (w 0x1b3c019821d05ee 0x322c3f6843b0592 0x1eac182892312e6 0x1b3e01982f70602)))) (q (q (q (w 0xadc1708b5f1ac5 0x7d43278d770fda 0x32846458cc10c6a 0x2b7c182894d091a) (w 0xc0413582f70d9e 0x1c4638886cf8066 0x1c44182894d1aed 0xcc18086cf0b26)) (q (w 0x118415586808d9f 0xb2c18989c30622 0xcc274826b0d9e 0x26cc60d8bbc84d7) (w 0xf041638a3c8557 0xf06086817f1ab2 0xb241b583370021 0x28f40668305129a))) (q (q (w 0xf043bd873316fa 0x164180841905ee 0xdae086817b02fe 0x16451e8c6d1369) (w 0x1186086817b02fe 0xfb4367c30702b5 0x5fc02c89b516ae 0x31aa388c10d02f6)) (q (w 0xbdc38883f10b62 0xb24163810d06d6 0x9ac23082cb08c2 0x9ae10e84e90066) (w 0x1f121b5c00b1401 0xc842e247338972 0x76e16481da8f57 0x373a3f6c26b1135))))) (q (q (q (q (w 0x21c3de49b5947a 0x28066e8817d149e 0x31c451fccf30f79 0x22041ec814b0f16) (w 0x37445008bc70fc6 0xbcc17885808297 0xbfc6434a019246 0xadc18882150b02)) (q (w 0x22842e9821d1a1a 0x9ac5008923113e 0x76c2ca826b113a 0x174c0a587ed1402) (w 0x227c437889d1142 0x2c1c238414b84d6 0x11c660b81db89f6 0x2d543f6c54b05ea))) (q (q (w 0x2892500c14b043a 0x28041888b471ae6 0x23bc2fa4a01843a 0x23be616881a8beb) (w 0x8740a58b550be9 0xa322faca01056e 0x1fb40a5428d9862 0x5fc05283108fdb)) (q (w 0x280607c82c9025a 0x1e6a527c2ff08e1 0x1bdc6334a918272 0x25346e8821d137e) (w 0x52c2fa8a010fda 0x6bc67989b49607 0xf645824b2b861a 0x2c164478ca7105a)))) (q (q (q (w 0x25345818a4f1655 0x8542fa8a010fda 0x1b223f6c14b0622 0x37443f68dcd184a) (w 0x10fc38f47ed8bea 0x32fc64f8c8b12e6 0x86460b8ab09607 0xb0c1878b030606)) (q (w 0x28044a687ed056e 0x2462595c14b0bea 0x37446e68c25051a 0x28043f682b71656) (w 0x2bf2146c14b0bea 0x1c5c35686bb0d56 0x25cc25283d90e3a 0x1f5465f8c8b1aea))) (q (q (w 0xbd41788aa305d2 0x8450080468beb 0x3e4486812d02fe 0x152c2fa412d9246) (w 0x152e096892305e6 0x32b22fac0590135 0x248c3ea8c8b15de 0x2352355c311042a)) (q (w 0x5fa356c799160a 0x1aaa3f6c10918da 0x52c146812d149e 0x1aac52782e88d57) (w 0x4b44918311042a 0x11c2355c14b051a 0xadc1618b030606 0x52c146812d1246)))))) (q (q (q (q (q (w 0x17424c46ab8d56 0xc9c0d0815302fa 0x280658381db07ee 0xc32249c05d0925) (w 0x1fb410a8c551402 0x2806612812d0622 0x13ec2d6836f03b5 0x2c0c1248a4f8436)) (q (w 0x1aac50082b70586 0xa34491812d0a96 0xb1c581414b8296 0xbc4645428d856e) (w 0xbc4174454b85e6 0x12dc62546ab85e6 0x340c94a0189f2 0x364c0d78da5000e))) (q (q (w 0xb2c4e185f905e2 0x78c63d4193842a 0x446394b05834a 0x2cae186879d000e) (w 0xa5c30885350ded 0x64c595828b15c2 0xc4458289c3042a 0x52e0a5821d0596)) (q (w 0xa2c14b82ad0c21 0x28942c042ad8596 0x13e2595c31104d6 0x28941884b398c5e) (w 0x221a512c2f70602 0x2d5620f8b410686 0x17d60bf85f502f5 0x13da512ca250295)))) (q (q (q (w 0x2e2625c8b5f96de 0xf643f5849b16bd 0x266459c8b891aea 0x12341748aa31582) (w 0xc1c5958a250262 0x52c18082f7060a 0x2cae16386b0944b 0x28960a58301144a)) (q (w 0x17ec09c89071ae9 0x12345518cc103ea 0x160417b83070b26 0x9ac51283051246) (w 0x3292512c14b0602 0xbdc182879d03ae 0x289416589c30622 0xad20a5c14b0602))) (q (q (w 0x32724e8c5cb13a2 0xb6440f437986f2 0x18c44144a259132 0x75c57282570c63) (w 0x8740a5830f06f2 0x1bdc6408ae09673 0x12345afc26f052e 0x52c1878379042a)) (q (w 0x320437b4b89843a 0x7d4660826f052e 0x2e2431a8dc31416 0xc3c1bc8b39046e) (w 0x2ce60a58215043a 0x25545c4caed083d 0x22ec43283430e4a 0x27ac15980e310f2))))) (q (q (q (q (w 0x1674187826b03ae 0x25125d9cb390b36 0x166c5d98b471b8a 0x87418783791672) (w 0x191c41443798296 0x25160a583790622 0x230c6b886f305c9 0x1c9c49e8ac1124e)) (q (w 0xde41888647128a 0x12c431346f38296 0x2bdc0e988fe9673 0x82c21f85db0176) (w 0x35dc3b78a6f05ca 0x21e44558d710c62 0x249c37988cd119e 0x25144708ac10e12))) (q (q (w 0xadc54a85af0532 0xc4432382c9058e 0x13ea05dc14b06f2 0x2ac2379caa71726) (w 0x86447fc4fb1492 0xf8c1be8b26928b 0x3ac34a84b10c7a 0x66c329883901ce)) (q (w 0x176c2ec841f0836 0x1c7c4aa85450a86 0xd0c392879515ee 0x21941058303087e) (w 0x20a46bb876f1176 0x21e442587cb1156 0x166c2ce88cd119e 0xb1c16486470176)))) (q (q (q (w 0xde454a8311056e 0x2b8205dc14b0b5e 0x854246826f0b2a 0x2ec4918dab0622) (w 0x1232073c21d0296 0xb0c164830f149e 0x36ac135881f01ce 0x8740a580bb1246)) (q (w 0x7d45af8cc081cf 0x52c10e86351416 0x164c1888215046e 0xde607380bb1246) (w 0x17443f281b113a1 0x289468681f504ae 0x227c4378899186a 0x33121f1c72512aa))) (q (q (w 0xb0c66082d904ae 0x248c0a58593149e 0xc3c16480e70176 0x2cec2fd44b186f2) (w 0x82c57b81d30bb6 0x28941f18d0d03ea 0x228444c8581186a 0x1be4258889f1126)) (q (w 0x36ac2d7826b0532 0x2ec2c9821d1246 0xb0c15b80e70296 0x2ec2ca83790592) (w 0x95c17b86308177 0xb1c18881d715ca 0x2a742e340e78176 0x330416c825706f3))))))) (q (q (q (q (q (q (w 0xc146b2848d0b02 0xc0413580e705ee 0x221a073c14b0176 0x2e221f1c7910272) (w 0x35c69d83e30686 0x12e439286b512aa 0x38c44d882909f2 0x75c57282b304ae)) (q (w 0x9ac1638311060e 0x39c2cd859d05ee 0x241c67c40d78176 0x254a073c7ad0022) (w 0x12c629083370e66 0x160425887ad06f1 0x9ac06b83051aca 0x35e05d83010296))) (q (q (w 0x2fd42c084b101cd 0xc0406b83051246 0x2ee0a5826b0176 0x35e40d843b103d) (w 0x39e43a843f0ed5 0x52e3b8871d0ee9 0x126c0a5843f191d 0x10d4470871709ea)) (q (w 0xde66a6889a8297 0xbc4258c2f31aed 0x367234ac2410c63 0xc4417982b7058e) (w 0x1ad661b8695152a 0x1ad416486950621 0x2c0a35ac0bb18ba 0x8f412082b70586)))) (q (q (q (w 0xde4397889a8e3b 0x921bcc243119a 0xde4012c30d01f2 0x368a07cc243047a) (w 0xc4415b82c9186e 0xbfc6bb40f981f2 0x8f412080f906f3 0xc0c164828c8e67)) (q (w 0x3e43998a950622 0x3e605d8c5d0d6a 0xa3634a80bb0031 0x18c618882c70c61) (w 0x11e4467428d851a 0x3e447087171196 0x1b5455c867888f3 0x214c3568c250fda))) (q (q (w 0xc3423c88d110fa 0xa3400c871d047a 0x8f412083790176 0x9223cc0bb0032) (w 0x9046d9823d0486 0x11e405d828d0032 0x23340a58da2804b 0xc4416482b701f2)) (q (w 0x166400c4025804a 0x9605d802501f3 0x17aa0a5c6470725 0x9cc0a5867505e2) (w 0x228421d887e8297 0x2ee4046863e851b 0x1c4c3ca888b0b4a 0x64467889b1586))))) (q (q (q (q (w 0x353a1c9cc370176 0x2a546bb44798606 0x1d24121894d0606 0x1dbc44d81891b3e) (w 0xe4e05d80190726 0x5f40a98a5107e9 0x9bc55c81a10b96 0xc3451e87ed052e)) (q (w 0x1be4188823d033a 0x2ec0a580190b3e 0x11e2012c393004a 0x2ce20a5c2c3058e) (w 0x1764105885d0aee 0x29bc6a786050bb6 0x9415b82c3058e 0x238438b87090f2a))) (q (q (w 0x233c456884b0f96 0x642cf88c31176 0x23343b7843f0176 0x8f41bc402590f2) (w 0x940a583110482 0x9605d8019115a 0xb2418881ad0459 0xc44120823d1aee)) (q (w 0x642d180250592 0x325457040258176 0x1be41398c930b32 0x2ec07c414b8b26) (w 0x6762308025804a 0x226a116c631061e 0x13ec46e437989f6 0xb2415b8da3086a)))) (q (q (q (w 0x16946d642c9833a 0x222a1c9c0d307da 0xb640b98257177e 0x4e42af85fa88f3) (w 0x1fbc1c9888b094a 0x193c46188cf08f2 0x266447087170c6a 0xc0c3ca43939582)) (q (w 0xb1c4148d770726 0x1be4012819d0586 0xc32164c2c9045a 0xde21c9c233152e) (w 0xadc6d1843504d6 0x167c00c419d833a 0x2b620cec2c9033a 0x11e61f68af114ba))) (q (q (w 0x4e459082570e61 0x198c23c888b094a 0x1e5444d86350c9e 0x33942ce88ad1052) (w 0x167c00c826b004a 0x233c11682c9033a 0x8b60d28a2c833b 0x118416182c71b51)) (q (w 0x34f20cec025033a 0xfb424842c9858e 0x18c629b84328aef 0x2df401f8b77017d) (w 0x5ec0bf8a3102aa 0x6742d0810d1762 0x33429e403f804a 0x5ec1548a3114da)))))) (q (q (q (q (q (w 0x940ce877b021a 0x2f345ab403f807e 0x172a323c059000a 0x9d4219853b19ae) (w 0x31141f88a6d1552 0x5ec0bf80590c8e 0x14e42308419021a 0x168c0ce8025007e)) (q (w 0x170c15a453b833a 0x2fc0e483570ab6 0x5040bf8c4516ae 0x4342308c7102f6) (w 0x674012803f0832 0xfe0ce85a30a76 0x2d3205fc77b0551 0x10d45d0419d886a))) (q (q (w 0xb0c0a88d9d188a 0x2ec40bd817f056e 0xbcc20c810d08c2 0xf0401f80251246) (w 0xaa601f8595004a 0x31e215ac69f154d 0x5ec0bf8c6b125e 0x1064086896708c2)) (q (w 0xaa401f814b1246 0x14cc0bd453b804a 0x14ce66081f5021a 0x14ec18182ff091a) (w 0x164c0a580191246 0x165401f80250552 0xb1c1164025807e 0xfc2cc80248297)))) (q (q (q (w 0x2ea01fc2f7004b 0x8b601f80190782 0xaa600c84610175 0xaa41638c6b0e21) (w 0x8b401f80190176 0x10ec2c0422d804a 0x226a154c9731916 0xf0646688790876)) (q (w 0xc4229dc0d71059 0x4e4272455b8482 0x172e18086b08b87 0x30f46bb46478296) (w 0x1be43238621060a 0xfc012822d0b3e 0xfc2cc822c807f 0xc142998bca807f))) (q (q (w 0x43405f817b1462 0x166c00c80bb0602 0xbdc01f82c9004a 0x14f453640bf804a) (w 0x2fc086871107e2 0xfc17b80190176 0xfe01f85a3004a 0x1b2205dc0911809)) (q (w 0x5340bd40bf99e6 0x5340a186d2845b 0x27e4092453382a2 0x54436a453d8252) (w 0x33cc36a4621829a 0x19e61a188668c8f 0x63e0c781910b79 0x22f22dec3d9143d))))) (q (q (q (q (w 0x19e65a0841f0cf2 0x1a5606580cd0b9d 0x9fa1aac00506a9 0x54c4b5427f800a) (w 0x1ad60a986648d5b 0x114c2258407154d 0xcec1e88ada8e23 0x1cce2298cde8e3b)) (q (w 0x10aa1c5c38b0921 0xa1a18ec321063a 0x5f21d4c3330752 0xe2c4a7449180ba) (w 0x22d442983388717 0xc723bdc45308a2 0x42c5a247ed88a6 0x20e6085817a9037))) (q (q (w 0x1252497c1051619 0x85c03a49d182aa 0xd3a10bc0a9015e 0x1fda1a7c8d7063a) (w 0x5fa4fcc80b0e42 0x2e8a505ca150222 0x27244e94a1f8216 0x213419c4a258622)) (q (w 0x4c5db4a2d915a 0x263a51ec3230642 0x42c50b4a4982a2 0x294654a82da949f) (w 0x2242536c637119d 0x2a76464886b09ca 0x1392548ca911121 0xb043b64aa98fa2)))) (q (q (q (w 0xb4014843095b7 0x2c0e31b88cc95cb 0xd6a586cbef1131 0x434480843115ca) (w 0x35ec0c48a6486b7 0xe442d873b0ebe 0x1f4c6cc8b429203 0x240601c8901161a)) (q (w 0x2ee2586cc5f1141 0x2ce642d89b719e6 0x1c3a05fc0bf1771 0x2d0e01c8b3b8272) (w 0x1e643a88af90ef9 0xdec5a14af98072 0x177638185dc968b 0x1c0e01c8d6f14c9))) (q (q (w 0x2ed25a6cd8f1aed 0x34e45904b5f8216 0x24ec5db4b7d8072 0x24ee56083d10dde) (w 0x13425c4c1f51689 0x12025c9c32d065e 0x7d43d98569162e 0x1bb435d88e506f6)) (q (w 0x2b9404d46bb8072 0x23961e887d28ddb 0xe416e893b1525 0x5fc0a086ec9277) (w 0x1c3a376c0fb02f6 0x8dc54a4b1786f6 0xfc32689010bd6 0x1be416e80191852))))))))) (q (q (q (q (q (q (q (q (w 0x93c60c49018072 0x240417f8baf1743 0x1664181892f0dda 0x7a2376c5930b2a) (w 0x94c2d6816d1226 0x134419a83ad0dda 0x1be456c869f07a2 0xc0c2ca85930b1e)) (q (w 0x13ec5c984d50936 0xe40dd856a82db 0x216c55488988ad7 0xcc07c46ed8072) (w 0xbfc2c040338072 0x7a2480cba10606 0xeac12985ad1486 0x2aa662f81e9875a))) (q (q (w 0x2ce25bec13916f9 0x2b3250fc92f143e 0x10bc16f876f01c6 0x20341e8893b0dca) (w 0x1f4c272889b119a 0x2c0c560899906f6 0xfc4618039125e 0x135450f80391606)) (q (w 0x222c0b6849b09f6 0x146c2f5493b82da 0xfc413c4b39835a 0xa405f889a9747) (w 0x120c097817d02f6 0x2b044cc8ad907a2 0x2b641f880391606 0x166c5c984d50936)))) (q (q (q (w 0x2fe0b6893b09f6 0x2fc49dc16d1115 0x2ebe04386d6817f 0x230c3ca8d711689) (w 0x33cc36b4bb385ba 0x1de606387789797 0x29e2101c2130405 0x14b42e34a7999be)) (q (w 0x2f36585860f0c9a 0x189438b86bb1185 0x6450f8bcd0ba2 0xb7424d85a30b36) (w 0x1aee01c84d5125e 0x29e42e8864516a1 0x126c27d8b930d76 0x171205fc0bf02da))) (q (q (w 0x2e8a297c60f0a5e 0x184c2e285c705a2 0x29ec60c460f9616 0x18e41bc46bb85aa) (w 0x233c49d816d017e 0x29b446a40bf82da 0x2c0c5be879482db 0x165444543798b2a)) (q (w 0x2fc229849b06f2 0x18dc01f827886f3 0x26f445a8b3907e2 0x2df249dc039035a) (w 0x216443487850c6e 0x1e4c2bc846a943f 0x16642c9885d0032 0x180c3ca85db0bb2))))) (q (q (q (q (w 0x2be437787090582 0x1ddc3c087510efa 0x2b0447087990f22 0x11ae01c803f16fa) (w 0x281c3cc8b45118d 0x2c0c31b85990b26 0x11ae50f82dd08d6 0x1edc2c985791111)) (q (w 0x17642a285431116 0x189c31286050bb6 0x20044b287090582 0x18dc01f8ac111c2) (w 0x11ac4478763110e 0x326452e8379073a 0x126c22984551276 0xe405f843505ba))) (q (q (w 0x11ae6388a3086f3 0x2b04097899909c9 0xe423a80fb02f6 0x1dde480889a8c0b) (w 0x18123c0c2411831 0x126c44c885b0eee 0x1ddc4d24605881e 0x2e4c26a88810c0a)) (q (w 0x2b045bc8b568c0b 0x2d5a3dbc039136e 0x139424186d707a2 0x1edc3e888e18072) (w 0x279c3dc47d18072 0x50409f87d110b2 0x244407d817b025e 0x135424d84750fa3)))) (q (q (q (w 0x181431c840f1726 0x331a480c0bf06f2 0xbfc5d0893b8606 0x1cec6c7893a934b) (w 0x1d7c4d287030312 0x20400a470385fe 0x7d4239856b0e77 0xcc4d08cc1000e)) (q (w 0xc0c008800d0032 0x16540f48ba10b32 0x2ac2019c039066a 0x26965dc854d1b1e) (w 0x126c17f87030066 0x135421a8639075a 0x181420784d11726 0x2fc1bc890108b6))) (q (q (w 0x26cc5bd817a8c0b 0x1c0e01c891101f6 0x222a480cac11332 0x164c56089990e06) (w 0x11d461487038072 0x18142cd877713cf 0x103c1bc84d51726 0x26823bbc49b017e)) (q (w 0xbfc6c78a1f8606 0xbfc2c989a49463 0x1ddc1d6845b134b 0x2e4c268859b13ce) (w 0x2fc207837909aa 0x156a1bcc6050936 0x36c4172460585a6 0x2a4416e85990032)))))) (q (q (q (q (q (w 0x29b456047778072 0x1b144cc864f0eee 0xe454888d5153a 0x279e2c988ce8eef) (w 0x126c2298c990eee 0x1dde1bc88b7017e 0x11d461489e70fa1 0x22845c984d50936)) (q (w 0x2fc207877706f2 0xbfc01988ce8fa3 0x2aa46b7403390d6 0x269445040338066) (w 0x1f4422d8033075a 0x13545c988a109a2 0x2fc20783790eee 0x10bc0868bb68067))) (q (q (w 0x352421840bf925e 0xd6e1ad810d02b6 0xe44408bd914c9 0x170e2e1878a86f3) (w 0x1dde27281390f29 0x1f4601c8ac11332 0x13ec3ecc32d0fb1 0x1b0c3f58794934b)) (q (w 0x1c3a4f3c03911ea 0x22a409c837b03ea 0xe4442885f0f1e 0xc041ad82788e1f) (w 0x1be42e283f10b8e 0x269401982dd0b2a 0x131c2618a2c86b7 0x22643e8885a8987)))) (q (q (q (w 0x14dc05f47d19382 0x2ee43e840bf8856 0x220439783788fa3 0x10c407d8a990fa2) (w 0x9e42e385370332 0x102426983ad0602 0xb7424d868f017e 0xe449789c1007e)) (q (w 0x1be417185c6817f 0xfc16e892f017e 0xd6c26180391382 0x2e8c2e240bf8066) (w 0xb8e2d186f917aa 0xca05fc9a5017d 0x21a205fc0bf060e 0x322a1adc85b0c76))) (q (q (w 0x22621bcc5810c76 0x640fa8a070c76 0x2fa347c03905ba 0x27044f340bf8e0e) (w 0x3ec54c8bc88fa3 0x1f4444549a5990a 0x1f642cd8ad907a2 0x2fc24d859309f6)) (q (w 0x183a05fc033060e 0x2fc2f188d91aca 0x24da05fc03305ba 0x2394454460f88a2) (w 0x216a3e8c85f137a 0x183c4cc88990b86 0xe424d87d11582 0x95c56588028b87))))) (q (q (q (q (w 0x295c2e480e3021a 0x1f4c38f83d10ba2 0x226442d88950936 0x334459d410d8072) (w 0x183c44c878b0d1e 0x166400c85c30e1e 0xe401980bf0936 0x43416088028e1f)) (q (w 0x43601c889f007e 0x1c3e01983070e1d 0x170a261c4510985 0x2fc38784c31382) (w 0x4343b245c38066 0x170c26684cf08b2 0x1c3c26189c1112a 0x43601980bf086a))) (q (q (w 0x4344f585930985 0x2402086c033017e 0x1f642ca84750936 0x43427480bf081e) (w 0x4e458b44c38072 0x1a3c1ad8799118e 0x126c2cc84c30c76 0x130e01c810d09d2)) (q (w 0x5ec1f886310d29 0xb742e1c0fb190a 0xe427489c11202 0x126c3ec84750986) (w 0x43427480bf081e 0x1c0a261c033060e 0x11d42c984e91382 0x103c24d859b0fb2)))) (q (q (q (w 0x130c08684e9017e 0xaaa086c033060e 0x16544d280fb07e2 0x29940c3888b0e7e) (w 0x220431d84350936 0x11d43c482dd111e 0x103c26983ad0fb2 0x2fc08688850c1e)) (q (w 0xcc18380390066 0xaae5d98864821b 0xb2c37c8cb118e9 0xc4c18082e30b46) (w 0x52437c42e38bc6 0xaac17180188987 0xcc16e849b0626 0x222a155c039021a))) (q (q (w 0xcc08682ab0626 0xc42155c033060e 0xc4c2c082d50d02 0x2d345dc42e3860a) (w 0xc4c182830105c6 0x434019859b08a6 0x1342019c2ab017e 0xca41958ce50fda)) (q (w 0xcc4b38a3c817f 0x1eda019c41905ba 0x5fc4cc812f11c2 0x1c44560898902f6) (w 0xe455383f109f6 0xaae22a84fa821b 0x1c42171c4091601 0x13ec0bd85950df2))))))) (q (q (q (q (q (q (w 0x2b044cc84e5025e 0x209c40c881d0936 0x20a401c84d50066 0xcc417882d0c6e) (w 0x18c601c86bc89a7 0x1af660f8ad50b59 0x94c2fa82f1000d 0x13ec20386bd049e)) (q (w 0x2a9c19a83ab05e6 0x16545fa82e309b2 0x13542698c130b32 0x10ac29b82b48e07) (w 0x1dbc566880c856b 0x172412b88cd0072 0x14dc21980e30e0e 0x14e427d8455154e))) (q (q (w 0x101c318453789aa 0x126c27d853707a2 0x112c15a453789aa 0xad626a85370812) (w 0xad40b6cb0302d9 0xb8c08685a6856b 0x1c0c0b682b50df2 0x13542698c130936)) (q (w 0x434381888a821b 0x2dc2ec8268821b 0x1c7c1528543050a 0xb040dd8af70b0e) (w 0x212c3b788bb101a 0x19fc21a88cd1156 0x167c2d780390c6a 0x2c741ce8033119e)))) (q (q (q (w 0x9460984d90b3e 0xe426a845502da 0x166c171859309f6 0x2a2c60984d5021a) (w 0x6ec39a40b789aa 0xe4335410d8e8a 0x1f4c21a8b6884d3 0x2064413851114ca)) (q (w 0x2b1a15ac039103e 0x239455342e391fa 0x18dc2ca86f90d3e 0x2064413882f105a) (w 0x2dc17a80330936 0x13440f48aa489a7 0x21aa0f4ca8b103e 0x7a2268c85b0c72))) (q (q (w 0x165437c869f05ea 0x7a605b84d30066 0xcc0f482f51039 0x2c640be41e9816e) (w 0xeec1bd88c289a7 0xbd441445118072 0x7a60f480b70066 0x20a229bc1fd0329)) (q (w 0x7a401985398b26 0x10242078ad883d3 0x22ec0dd880c8bb3 0x18d66b7889a8c63) (w 0x2de05b82f503d1 0x32ea0f4c41514f1 0x105601980b71046 0xad40c285c30eb5))))) (q (q (q (q (w 0x207c416863b103a 0x3d45de42b58efe 0x2b645db8475000a 0xad437c85d911ca) (w 0x206440e88270936 0xcc40f882d0c76 0x2dc18384150fb2 0xad6189882881eb)) (q (w 0x14e407a8033016e 0xe439240f58066 0x11d601c88e2882b 0x3d605b82f701e9) (w 0x1a0229cc03914fd 0x32ec40f45c383be 0x20b4411803f0c76 0xcc07a80b70072))) (q (q (w 0xac22ecc0b705ee 0xbec65c897b080e 0x178c542827315f6 0x2dc07a85d9056a) (w 0x18b42e240338066 0xcc1918321017e 0x2de01c841a8067 0x121205fc03909e5)) (q (w 0xe424140f58072 0xad601c848084e7 0x108217dc039083d 0xe420e44078072) (w 0x107601c84868837 0x29921ddc0390775 0xe452c441f8072 0x120601c8aca8843)))) (q (q (q (w 0x1c7a241c039159d 0xe456044858072 0x13ce01c88f4890f 0x2b222ecc0390e4d) (w 0xe45b5466b8072 0x1c3e01c8b3e8e07 0xa2200cc0390031 0xe42c342898072)) (q (w 0x1c4601c8b268b0f 0x23aa38fc0390fd5 0xe459847258072 0x17f601c85fc8e4f) (w 0x32b238cc0390e31 0xe459047b78072 0x157e01c855e8fa3 0x2e9a16cc03905b1))) (q (q (w 0xe43f247eb8072 0x1fb601c895a8fcb 0x17ea24fc039093d 0xe46bf45fb8072) (w 0x238e01c8d9491c3 0x9aa472c0391a25 0xe46d1426b8072 0x23d601c8b5491d7)) (q (w 0xe6a0fdc03903f5 0xe407c439b8072 0x240601c8af681f3 0x374a4adc0391585) (w 0xe401f49678072 0x9601c8024807f 0x2ab201cc0390cf1 0xeec1e3807b00fe)))))) (q (q (q (q (q (w 0x234a03dc34306f6 0x1fe31c88cb0626 0xba233cc99901e9 0x2e84181898985fe) (w 0x18762a9861c934b 0x1222f8c2d10be1 0x13ec05784630046 0x94c5d08a4302fe)) (q (w 0x8a24f3c0770742 0x20ac0dd81f50b76 0xadc16582f3101e 0x2a545d0831105d2) (w 0x165445e8593118a 0x165c2cc87f113ce 0xb54380861c8b77 0x1c0618981a50aa6))) (q (q (w 0xb5c23386e109ed 0x279e4c186108dc3 0x92427c82e905a2 0x16ee38085bb0b56) (w 0xbea3d5c3230f55 0x2af420d4a2d823e 0x29661378da494af 0xbea532c4a51685)) (q (w 0x257e07681bb12be 0x68c0ef858f0b59 0x8ec32f806283bf 0x18e3908a2f0d12) (w 0x179c30582331ac1 0x2fd45d087c50a42 0x13ec229845d0b76 0x182c11987ac88bb)))) (q (q (q (w 0xc843d585cf0bce 0x295a305c46314aa 0xf4412b8c5101da 0x171c2d682b70596) (w 0x270c4de88730ed2 0x6b4290851d0a3e 0x11745fa8ba10c16 0x13ec21a845308ce)) (q (w 0x1d0a22ec5bb09f2 0x8dc129895f0102 0x31ec2d68343100e 0x2294439876910be) (w 0xc4c0d6851d0a3e 0x183410d85ac8a3b 0x279a28fc2490466 0x6bc1688a950b56))) (q (q (w 0x118c28e8a550a3e 0x16542cb843508a6 0x16bc18986e10e02 0x13ec2cc801908ba) (w 0x2664139451d89f2 0x16ee68e84f48a3f 0x182e16a82d11aed 0x290a13fc02904fd)) (q (w 0x24440958b47014a 0x29616b845b01f6 0x4ae1628c430c25 0x5ec0bf80591369) (w 0x305c54c46e18596 0x5ec09f86a88e03 0x1aa23a1cabb18b6 0x34623d5c089010e))))) (q (q (q (q (w 0x26f66798a730126 0x279e07b80f30d51 0xbfc0b58a3305d1 0x1aa40be80230606) (w 0x1dc40c4874b0f56 0x189a0b5c9bd13ce 0x240438b85410882 0x234432288cb0582)) (q (w 0x234c1268d8f0c72 0xc0c17f830705d2 0x128424a888c945f 0x28bc24d830711a6) (w 0x31443d880f1892 0x5ac08280c90206 0x279c3b881890e96 0x2e1a0b5c4e9137a))) (q (q (w 0x2312053c253014e 0x29c46549bd8b3a 0x279c043817d00aa 0x6140c387710e96) (w 0xba20b5c16b0f2e 0x5ea517c2d3059e 0x25c68c4a3382d6 0x16409f87430d52)) (q (w 0x15f4313474382fe 0xddc1bd84030792 0x14e438884dd0e2e 0x290c4698c290c8a) (w 0x213c1058247060a 0x232a52ac4a309d2 0x223452a8a2f170e 0x219c0a6814f1056)))) (q (q (q (w 0x61c3a5808f0f56 0x4bc0bf87430f2e 0x5fa3a1c16b1466 0x28ce0bd813f0f56) (w 0x6240c2874b0f2e 0x5ae0b587430ee2 0x79427c81710161 0x5ac27c889c82e3)) (q (w 0x295661f82a48e87 0x93c188859303bd 0x13cc08f803894af 0x203c07685950b2e) (w 0x234c4468637007e 0x326426584bb10f6 0x232c4d288d10e86 0x227442888b1086a))) (q (q (w 0x227427d877102d6 0x18bc2d6403982d6 0xc440f38a570e87 0x26944a282e8934b) (w 0x232c12984f9152a 0xe43cb81830e96 0xe60b5889d0ee2 0x34841d0866f19c5)) (q (w 0x20ac2ca85970b26 0x93c12287f10d56 0xfc35e823704a6 0x23441d588d30c6e) (w 0x13e42338aaf126e 0x243442888b109f6 0xe601c816b113a 0x49e27b8169024d)))))))) (q (q (q (q (q (q (q (w 0x80201cc0391195 0x191438b416982a2 0x806486893682d7 0x19aa4a2c1b91061) (w 0x26b40124a5783ea 0x18ec03f88d094db 0x24a603b892880ff 0x2c23dfc7bf11d9)) (q (w 0x16740304a7b8432 0xf6429c40618786 0x2a164a882fa94ff 0x29ea548c3d90839) (w 0xe9c1ca4a7b842a 0x26640978272872b 0x2a9613088289533 0x1bf2554c6c309c9))) (q (q (w 0xb9237ec1bb04c2 0x2d6c3da420d841a 0x14b437c44d789ae 0x2ac618e88368f6b) (w 0x18f255ec6f90f89 0x4c00a404d809a 0x1fb43fb4ac1801e 0x9ca561cce3104a)) (q (w 0xf642034ac987b2 0xd061a085249597 0x101a566c4a516f9 0x1f7c2434acf823e) (w 0x21f431b80248fbf 0x94c43f83110596 0x13e2012c01d15be 0x1d840c2886f134a)))) (q (q (q (w 0xbd44b9878705a6 0x94c1798a950622 0x2c2012c879004a 0x29f42ec49a580ea) (w 0x1e1c5bf8ce694fb 0x21bc6c0873d030e 0xbd400e4ad5804a 0x2b5448c80591636)) (q (w 0x1cf40c3878719da 0x2466012886f1b02 0x8400e816712b9 0x3dc0bd817f0286) (w 0x61c6c087871232 0x2466012873d10de 0x29b24aec92310f1 0x1d8409689ad02da))) (q (q (w 0x33ec09887870306 0x2464012873d12ba 0x1d8441a8b8e8263 0xbcc3c389730306) (w 0x4c400e82f505e2 0x2fa012c0250e7a 0x105c06f41318942 0x1c8e14887228ec3)) (q (w 0x25ca41ac2d11aad 0x176248cc2f105e6 0xbdc00e495d8de2 0x2b5647485d894db) (w 0x1386337867f09c1 0x2b7e188824d1231 0x7257bc2f710fd 0x33c13e4af995be))))) (q (q (q (q (w 0x2c061678cfc95f7 0x31fa581c4a301e9 0xb042424b1781c6 0x2043f68d289637) (w 0x1ffc11b82530e7a 0x2c7667f87e110f2 0x356a590c12f01e9 0x2b5643d887715aa)) (q (w 0x86c4ec858f0751 0x15d42b1837b10da 0x21dc280859710ae 0x1bc443d859510ea) (w 0xea643c85930bb2 0x215c1d48b1d0b59 0x21d456a85410b2e 0x164c3ff87e10b2a))) (q (q (w 0x273a1d4ccff10f2 0x1fb4040873d05f2 0x21d42cb8857046e 0x15d459742f98b2a) (w 0x741d482f90b5a 0x1c94280859710ae 0x150443d81bb10ee 0x1f842ca887515aa)) (q (w 0x164c2ec86f10ffe 0x246217cccff10f2 0xea631b887d1742 0x21e400e82f915ee) (w 0x273e1bd8a7c85f3 0x154c53ec5550d79 0x16a42d5891910f2 0x24622d4c01d10f2)))) (q (q (q (w 0x16ae00e8879049e 0xa8256ac2b715bd 0xea4690867f15a6 0x16ac43c8a6d10fe) (w 0x7412b87ff0376 0x2b7e2cb8d0695a7 0x29b443f83a91a41 0x2c0257bc01d10f2)) (q (w 0xd44364b0185e6 0x24645d08c370e26 0xa940718af91602 0x21fc43c802515aa) (w 0x13a43ff81bb14da 0x2b7c39e4035803a 0x21e457b867f006a 0x17445778718806b))) (q (q (w 0x16b45fa85750b8e 0xd4437887f0752 0x29b42d485ab15a6 0x7600e887905f2) (w 0xd61388bf51ad5 0x7643c801d1a51 0x21e400e85990fc1 0x9c66b88228803b)) (q (w 0xc4217cc39f0705 0x4e407a43839752 0x16a609c8b028753 0xd0c2d5ca2d09e5) (w 0x1f863fa817a8e7b 0x2da3ffc09511f1 0x1840be486f955a 0x13ec5cc887f89f2)))))) (q (q (q (q (q (w 0x21fa48cc5a102fe 0x13ec0bf8919084e 0x1afc4aa82fa90ff 0x222c22980f510f2) (w 0x213449b8a6702da 0x246621a849b115a 0x12e435786791115 0x118c43c816d05f6)) (q (w 0xedc1da891908a2 0x5f443280e3025e 0x126c21a887f02fe 0x19e603b84f909f6) (w 0x141c516c1bd0a55 0x167c33088bb0fde 0x2ffc46189750b36 0x9cc272839f07a6))) (q (q (w 0x1a8447489990776 0xbec4ce86b30d5e 0x29b645587cb1096 0x18f428281f71921) (w 0x7dc06e4aad8cc2 0xe942b185670a0a 0xf4c1ed8aad12ea 0x1bc44aa841b1682)) (q (w 0x1b0435f88c30fde 0x22ec07a859b0b46 0x29b41a283430766 0x21e40b684b91116) (w 0x212c1af845108c6 0x126c33c88ab0f96 0x2ab44ba40dd886a 0x106c5a083d307b6)))) (q (q (q (w 0x230c3f786f112aa 0x166c2d186c10d7e 0xd0c1d988bb01ea 0x1f2c425834506c2) (w 0x1b643ee41f79156 0xdf45ff864106ce 0x6a35fc3db06f6 0x6f4364852b00be)) (q (w 0x22ec3f786bf002e 0x26642cd859f04e6 0x1acc35788c311d2 0x246417d899d06f6) (w 0xeac229887903ee 0xce40b6888b073a 0x37449b8a67123e 0x5f443280e3025e))) (q (q (w 0x212c43f8a1502fe 0x22b442688ab0f96 0x5b200dc4350936 0x22b442684cb1722) (w 0x118c0b6405f89f2 0x22b442684b914ce 0x114c307816c8fbb 0x9c250ac8ad109a)) (q (w 0xb0407682f71536 0x1b24543880d0376 0xd3404987ef1176 0x23342d285a10b3a) (w 0x1a54605434d8ede 0x29b60bd85a70df2 0xbdc3df827502b5 0x26744658a6d0b3e))))) (q (q (q (q (w 0x219444585230686 0x26d23dfc17b0e36 0xc043df88bb1656 0x38c076871b101a) (w 0x19e41a6886501ba 0x21e43ee84350936 0x2c1c02f801b142a 0x24dc232876f170a)) (q (w 0x13ec456884d09f2 0x4e417b882881bb 0x222c02f879501ba 0x37627c84fb0fba) (w 0x260c04d859d05c5 0x15340c986111406 0x182c60c822f03c6 0x213417882f31aee))) (q (q (w 0xd360bd802902da 0xd240de80370c85 0x230c39080630d0a 0x16743a487ef1176) (w 0x212c04785a50b42 0x28b20dec8ab0f96 0x1fbc2b986bf09fe 0x166c2cf81eb1176)) (q (w 0x266446182e504e6 0x1abc1bd864f11d2 0xbec48c86b70d66 0x6f443281f7133a) (w 0x38c1a688290272 0x22ac3e5884b02f6 0x1e5421a849b0cf2 0x6c50a88791116)))) (q (q (q (w 0xe744568c13123e 0x1f7458384d90756 0x119c3b784f900be 0xd3627d80dd02da) (w 0x257c11b8c1911fd 0x1fbc2fa8343101a 0x166c2cf88bb11da 0x13e450a8879086a)) (q (w 0x219427d84670ede 0x168c350828888cb 0xdec27287ef0d82 0x219423288c31766) (w 0x1f74445805f0936 0x13e427d8a1510f2 0x230c075806288cb 0x16740de87490fde))) (q (q (w 0x32c232808f0b4a 0x212c414815b164a 0x1e5424d88ab0f96 0x285443c87dd00be) (w 0x13ec233876f09f2 0xeea031c059025e 0x203435080ed03ee 0xdec27286e10d82)) (q (w 0x19e442688c30b4e 0x2ffc28f41bd90ca 0x3b417d89190d5e 0x267446589d5101a) (w 0x6f42cd88bb0686 0xac3a488650796 0x5c04a8089012e 0x4bc0ba806316b2))))))) (q (w 0x19e445587cb069a 0x21e444584350936 0xe74609801b142a 0x1f7458384d9075a) (w 0x119c3b784f900be 0x6e27d80dd02da 0x2b9136 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1425454),(13,16107970689),(14,14362787926),(15,130868802688602808906743815),(18,14362001441),(19,64986588856281901023961222),(21,16107184224),(25,1094496220117393614),(26,133606837543093),(28,16241279009),(31,16644497536),(34,7822338328240803946633),(38,117570471080877648846643206),(47,131956496113793),(48,995409330391179406),(50,916151800548492188690220367922),(57,66498447057536491931697290),(61,454635022720153215127120197213664087130129),(63,133049564938337),(69,6494042137350181625991),(82,9187559530827103928473),(83,8892019777293851410572),(90,981886983818297482),(91,1540279456911474758),(93,12550791307),(95,12987084341976316444704),(96,8117522241875204046988),(105,1099011914909573335),(106,1094495120471548039),(107,8265105217604838694970),(115,8486466127797655748697),(122,1558296054712582170),(124,1974318),(126,133053122240658),(128,8929066404872709161106),(134,8486322008206566809616),(135,1080981568514433113),(143,3514711),(147,68010047157495888950247560),(149,1121515066753458342),(150,132506252140697),(152,106390195055573522862243872),(155,16617195862012035563948715911860674566),(163,1094495670428213395),(164,9187577554025263235241),(165,1089973376687399081),(176,1058466323049701515),(180,129205167079563),(181,3121280),(182,138555110064257),(184,8301868095868727697553),(185,11585037213481465929757),(187,84672462856327),(199,203417369329699),(201,1135044007845879985),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(205,14905419600110310195234),(206,118207567044691),(207,873793445264703622),(208,873797843311214726),(215,107214464712872),(218,2089335797133173826439968242941962),(219,13208413748962376736809),(227,75264635363083714307678375),(229,9187577560622870315190),(230,55919534564749182701256838),(232,136128068501605072126751663333406916403206),(236,833262149740863630),(237,1117016417008943256),(238,1080992019110232231),(239,76171219020335036996460713),(244,75264487744115471537578184),(253,106390195055573522660458525),(255,1058448728716075162),(256,9335079445721964363929),(257,12483674283),(258,1053937981860438154),(259,8633913997743332073614),(260,128654538793098),(262,1414190210337841178),(264,1053944579265749130),(267,7526974223339490459784),(271,69518621698681120282239015),(278,12550586515),(281,1507501),(282,6715407572583371309198),(293,8892357563211104788625),(307,11289920813158069854226),(308,2482304),(309,100613904670767),(312,91282754872004453815599118),(313,1558296054712647706),(316,837769598330101906),(317,1089973376620331187),(318,1089971177462849682),(319,1089990971020664967),(323,8929215044004330766538),(324,100954161410918086504693774),(326,9298167937122211668057),(329,5111783787408652626005325860470984),(340,74961665921321318558793817),(341,15101255833),(342,1121528810648805553),(346,1558296054712647754),(356,1089998115900416169),(364,576519580135342127),(369,601709588411321238805166506118),(372,1089970077414260850),(374,12550758542),(380,1486237360290619402),(381,1540279456911376406),(393,16980582641),(395,2028466290842674116885172300431366),(396,282280555275775397087943393298),(398,14497276099),(402,14794739153262386675778),(415,38689869442725882091987023),(416,13208337187768711700553),(421,8966104026902922125513),(423,601708682971479263127449272524),(424,8929282601297611768013),(426,8929206034605582499975),(428,119310837670039),(429,1117015866715676750),(430,1035945575462789254),(437,73148092724462484783751307),(444,9150593965844059193473),(449,96768567222326),(453,8634067138824709456011),(457,76171181910647716030152848),(458,995415378242396298),(459,8634062630277010899082),(460,1053962173263995018),(461,58491143595840572172175143684769849376),(464,8929151952371149299727),(468,12765561280205473407005),(476,8633913996085943459883),(477,1504245711217672206),(480,1117024664017354841),(495,950361788171845811),(496,12470512451469814947858),(497,8486484144393913065499),(500,118211795427475),(503,66196621656182437750923407),(506,981902380739747986),(507,1089988771796639890),(508,133055739748507),(509,1089990970954113170),(515,1540278906820018198),(517,1135041812513841332),(521,828755250638954631),(522,3440768),(525,1540279456911474710),(526,1558295504352788506),(527,576514084792107040),(528,563016481593032760),(529,15101288653),(544,132506721845357),(546,103367400792108542938767439),(555,9187568539678377894089),(558,136905372737650),(560,14429913271),(564,1026919682966675591),(565,118209782194321),(567,1117015867454570648),(568,76171477234211975232454808),(569,819754099772031030),(570,74962255937879908031365152),(572,40380067307745012927016967075641491650),(575,1855606749924368499),(576,576491542320398358),(577,4722911466257004249113),(578,576527280542253112),(579,3408000),(581,9298276039463032791218),(582,837768498281513018),(584,13624361099),(585,8117553796209653702795),(587,128655344099466),(591,576514084724908058),(597,122408351372412926619615298),(600,131953946165416),(601,2515266406971510306941989988876316),(608,139102919409821),(609,9187577555674530676905),(610,8412728729037172129949),(614,9335079443521531822237),(616,1135030265225158734),(617,1053937981860438170),(618,1135030266232520860),(619,371416772203367158193119158346),(622,68727262158939),(623,58491143595836943550005854831098126368),(624,1072112596985051201050039861270),(625,465523393786755840861655188370248951742470),(626,12765628834750780792858),(627,316947410622438421332469669935),(629,13318999609771288756258),(633,3506304),(641,194620672491619),(642,194621209362531),(643,194621209395299),(645,118207634554904),(646,16242229475),(647,113812742193227),(648,100954161428869262558674958),(654,136905372737755),(659,67707889381477186628796509),(660,108202698242195238399959087),(663,75264635376620353927921863),(665,102814740168732),(667,7158178969948368552070),(668,576511335945879578),(669,9150593984536695742522),(670,55616786497414924738887814),(675,931039717589282765552942252104),(676,1621361843598065704),(677,136351992578168),(678,12081045649),(680,564568365803622983227350941789),(683,1080992019110232232),(684,1117020816129196200),(685,12349464745),(687,7708172342585058639872490431930394),(693,4722830383870988599310),(696,604188190085763263703031169171),(699,1094495670428688586),(701,1053958323832209555),(702,32947139672586426409041964),(703,37480722140563735033741346),(704,1008905284121591904),(707,93699757690744714754973746),(709,47153494062834282639663137),(710,9335151511563212128460),(711,1135037413930541228),(712,1135039063399170220),(724,12765583798203610259485),(725,576509136654090262),(728,5132063721434125112150308842307734),(733,1121529363223478456),(734,111829881547431942942285874),(737,76473745663680668939722921),(741,16980508840),(747,13651153627726985224245),(748,3473536),(750,14757935755252007075892),(751,13724936101522781667380),(752,503638508511097500995821946896978467684418),(756,76473524289237686672859340),(757,9298276039463032750258),(758,9335174029561080512725),(759,626472924366146514227314466984),(760,136903694917813),(761,9335169527061703000269),(762,927837190817448070),(763,1135043461982617780),(765,70372703944730),(766,103369872980071943854538774),(770,11745435801),(771,9298276039463033053394),(772,9187582063123052830896),(773,136905305301164),(775,76472970819354333613318338),(780,13208337187768711635019),(782,136905372663977),(783,152227352245898735853438927594917568786319055415146388936003805256),(784,1116995522328051832),(785,14020102025498824892461),(792,1080990366620311591),(793,47153715432770366409023521),(794,138554573062273),(798,14351864145614343323654),(799,14698127502),(800,14942159955973048975366),(802,3383424),(803,9150292205975515480184),(804,3449143),(805,1616823056242884630),(806,102266796662930),(807,3547451),(808,990912329109119178),(809,14315123789751604543522),(810,13892796561),(814,3514649),(815,3514653),(816,3187043),(817,15101255881),(818,11745312907),(821,576493191252230170),(823,3547439),(824,3186995),(825,108202661326189092844003375),(826,1859759),(829,564555065922452715531917860897),(831,3547447),(832,76473745663680668939780273),(833,120409074057386),(837,76171477058551796274004120),(838,80273610948709),(839,74962034901235487602073643),(840,2028448957264014187361744988487686),(841,3285347),(842,133605830647955),(843,14942313105852063088706),(844,1035908187906162790),(845,123314123386407213708361757),(846,3187019),(847,133605831188693),(848,3481935),(849,3514703),(850,3187027),(852,1089951383434608754),(853,133053457694834),(854,14698537099),(856,139104328515752),(858,14698274955),(861,16711876777),(862,1117025214578360496),(865,3514715),(867,916177787583101432530488442964),(868,131951194357894),(870,6862873421734660751393),(871,9335034388280784339082),(872,3514721),(873,702641815480746012),(874,1116972981198831736),(875,1053922586415644778),(878,3449191),(879,599233709255209296722970951818),(882,118761685926041),(883,539796265136745092988350955552),(885,14429692051),(886,579423645832091459789945266202),(887,3416427),(888,3481963),(889,9298276039463033118930),(890,1135041812513890484),(891,12282405030),(892,15705358563),(893,3984978645767281827866),(894,2353044271366085089298874074783786),(895,3449203),(896,623989789920668042692085776523),(897,846853145309220565352855535686),(899,16645005533),(901,3121529),(902,3449209),(903,7708172398800220013494626989596701),(904,4722780864068108902429),(905,563003285842886688),(906,123709555318987),(908,576529479565672540),(909,1228939),(910,118203473354823),(911,12765561280206010277917),(913,16712007861),(914,4722884455657577693222),(915,576524531696156754),(916,12618009843415447429145),(917,8929066404873044705419),(919,702645114417979425),(920,1414180314733232157),(921,136904567431383),(925,44131105699797614385815567),(926,4722830402015615115286),(929,1139543212446949552),(938,684627416971264024),(944,995394484165582994),(955,856727048490526114721827512379),(956,102266997989527),(957,8302012232500166361208),(960,16711540905),(974,8929061902373466046630),(975,9187505488733838868674),(977,15369437304),(979,837749804301860922),(981,1089951383904444530),(982,1026919683100868776),(984,1139539913039519898),(985,1414189110826254383),(986,15705383139),(987,68727597850716),(988,981864992377716826),(990,1008886590141939808),(992,1094498968963555482),(994,9003105606939157643476),(996,15101173917),(998,1163291),(1000,73448811159008440918695962),(1001,4722848418613416312911),(1002,1135006073687965820),(1004,1008927827197239452),(1007,576524531696025650),(1008,819741453911638070),(1009,1008926723457204320),(1010,576487143736950822),(1011,297140974714950986839901093940),(1013,563003285909995552),(1014,4722830383871055749134),(1017,927841585306451985),(1018,819741454247182390),(1023,14429839495),(1037,14429593735),(1048,2028404386284037923462673126735878),(1050,136905507012789),(1052,14429667463),(1055,54408008319310178454085665),(1057,221199),(1070,2454431560583041301546289728946210),(1079,465522895143708307142464802077541291606022),(1087,15101190286),(1131,1094495120471548102),(1132,136905573990569),(1133,2941231),(1134,1117024664016846937),(1135,8412692696941886718105),(1136,7140022261010161706786314215194656),(1137,871584749912845593437014818848),(1138,576523978181894170),(1139,9298212975316300472413),(1140,3481959),(1141,9298276038914215706680),(1143,9150548933144977547322),(1144,11142297321521979711530),(1145,1080983767806124125),(1146,846820508149126327687409426454),(1147,13892788359),(1148,14429569159),(1149,11142315338119512449038),(1150,8965991420966902775942),(1151,8301827559072893902988),(1152,576527279736946744),(1153,1135043461982617785),(1154,837771247731761298),(1155,16980386011),(1156,1139547611231568050),(1157,102816753590396),(1158,15101141145),(1159,16711950489),(1160,14429659278),(1161,14429667481),(1162,84672663699510),(1163,13892968602),(1165,1013428123927216264),(1166,819733752497750062),(1168,125909182128248),(1169,16174735529),(1170,37783396502000237560561704),(1171,3416379),(1172,188431),(1173,1134987379708313724),(1174,837755852756664378),(1175,133605160050835),(1176,1135009373028253852),(1177,626468692609219500911581560987),(1178,1139536065151385753),(1179,9335079445721964413122),(1180,118211594494102),(1181,927840490560397390),(1182,3481903),(1183,8264798949191549976654),(1184,11437499272096421175334),(1185,29922832695026112912244742),(1186,16616688732438838669019731254139215882),(1187,138555110105300),(1188,120410617782426),(1189,118761685926023),(1190,12282306705),(1191,8634067138824709456076),(1192,2810167),(1193,16980418780),(1194,3449175),(1195,11745280135),(1196,819735405792378934),(1197,4722929486155286315037),(1198,2973824),(1200,9335079443522806939842),(1201,9150593984536427307062),(1202,3416445),(1203,72541305245646266477281368),(1204,113811198787734),(1205,13892796555),(1206,13893066891),(1207,954862087452139666),(1208,6899902018972895789110),(1209,963869287847886934),(1210,14315123807345938333762),(1211,10336018579),(1212,12550611091),(1213,1139547611231617208),(1214,16309330098),(1215,102816283836555),(1216,120409073827982),(1218,1117016417008984216),(1219,102814740168794),(1220,1089965679099224178),(1221,14430003350),(1222,123709488259223),(1223,10335953035),(1224,2580791),(1225,2176963526167573512214),(1226,1139547611231699122),(1227,14698070163),(1228,3416411),(1229,2842967),(1231,810742502202146832),(1232,1035926881885814886),(1233,1139536065151434946),(1234,61661710828964941218791560),(1235,1117015865105063990),(1236,963870386151424146),(1237,990912328639307915),(1238,136904298651801),(1239,8486484121853924925523),(1240,8929260079443331440723),(1241,8486470663288824971407),(1242,1040438178900009098),(1243,927821796849270862),(1244,8634085096041432768608),(1245,1117019166458519654),(1246,133054799429738),(1247,1035923583082487942),(1248,136355549806721),(1249,16711983288),(1250,9187505488733100589209),(1251,1135030266030686301),(1252,1116994424628682904),(1253,11437445227251558137903),(1254,8486484158686758821927),(1255,4722852930459380867114),(1256,120960977617083),(1257,1135009373095297180),(1259,136905573728361),(1260,1135037413930401964),(1261,3947868971642804027406),(1262,1400645325454360590),(1263,120410684416142),(1264,10403078286),(1265,2028404384168011861222355525255174),(1266,2170465435547780508135207559380998),(1267,1089955232597753970),(1268,13872496542762679066649),(1269,15772418144),(1270,3416435),(1271,76171476923427309207920729),(1272,11142315338119445266446),(1273,55617118538808251510825103),(1274,76169484810177539709419654),(1275,56524071171448703609356424),(1276,94909310753744476157894682),(1277,13651153631026661179442),(1278,12765583798204147130397),(1279,1135039063399309484),(1280,1026944424797028505),(1281,963870386017198219),(1282,138550948733084),(1283,9150639005139001606187),(1284,8634085150470546735193),(1285,963870386017124486),(1286,873799495061913738),(1287,623997044361407791257462661287),(1288,11437674910282462576655),(1289,13208332681418425950255),(1291,13892763783),(1292,8486511180284925698087),(1293,1711498159119638644),(1294,14161232019),(1295,1035926881617289318),(1296,109411771653779054783848495),(1297,11476877451),(1298,76171477058551796005568664),(1299,76472970792326687528386754),(1300,7896044216647773003834),(1301,1414193508872806426),(1303,1089972826193207410),(1304,1121522761589727334),(1305,1089957431553958002),(1306,11745304711),(1307,1414162722278776874),(1308,8412728726837745918105),(1309,14698438810),(1310,133603750527158),(1311,8264848490437457002592),(1312,1035947225669755014),(1313,16711549081),(1314,113809252540462),(1315,1058466323049865370),(1316,12550545547),(1317,1080987620191428728),(1318,120406858768467),(1319,14430101639),(1320,9150418326558371807384),(1321,1094495120404332698),(1322,51509613241051774149857492653679403030),(1323,4722848400468722704410),(1324,73449032767664997121982584),(1325,120410952851598),(1326,8412728726839155589314),(1327,8265109701964690702432),(1328,13893197963),(1329,9187505493132019597506),(1330,4612095886679368613917),(1331,8412728729038447247554),(1332,8486331036855090684078),(1333,12013715603),(1335,113643749955257344492765209),(1336,7933050325029493072014),(1337,10537255051),(1338,873791246241448070),(1339,1026944424528675010),(1340,9187577558973267247304),(1341,11611021448),(1342,9150670557828143775913),(1343,4722884447410435317786),(1344,1035935120370294823),(1345,1695939),(1346,1400667868462891030),(1348,1507377),(1349,16711950551),(1350,14698094739),(1351,837748702038319162),(1352,12765664862997775466522),(1353,563003285842837578),(1354,1482928),(1355,131953543463056),(1356,1878086262939410514),(1358,856730678146176996341057290266),(1359,12349415569),(1360,1121520016703504534),(1361,810742502202245148),(1362,1080966172868272179),(1363,9298276039463033012434),(1364,15827788350986566361114),(1365,8670992152169519997106),(1367,8412728726838417309849),(1368,14497112150),(1369,1040449725517127830),(1370,12765709902292852490266),(1371,13892763793),(1372,873797845257437327),(1373,86321730297995),(1374,73753441168080973772538068),(1375,1035925232752582790),(1376,107212048482320),(1377,6125867125761287662362824324538382),(1378,1121529913046376658),(1379,8633918497494601515146),(1380,12765664863547799822362),(1381,12618090910408099020822),(1382,8965694149300729634845),(1383,1932092074401251350),(1384,61661710828964941218824330),(1387,1950088878576943126),(1388,69521204589670402503540930),(1389,8633760840166997958711),(1390,136904298954967),(1392,8486331036855090659496),(1393,1094495119531794579),(1394,118761685377159),(1395,1094498966614499475),(1396,1121529913046130869),(1397,1139547611231781084),(1398,1843289),(1399,1843293),(1400,1058469622188753101),(1401,819733753772818478),(1402,9187577558973266985127),(1405,1089987120515678387),(1406,103367622207080622914215958),(1407,9150404798711757217846),(1410,9298280542510018601129),(1411,1843413),(1412,1228827),(1413,136905573990583),(1414,1135030265225281660),(1415,113813010628679),(1416,16617114724944771795730637837180223498),(1417,120956816359563),(1418,842273196279382070),(1419,11745239063),(1420,1053937981860438159),(1421,4722911482202137485337),(1423,9150620988537844391975),(1424,1558330689396105290),(1425,2028466291749516073565333873770506),(1426,981886983818403975),(1428,101167352135827),(1430,1117015867454570701),(1433,1121520016971981005),(1434,9187505493132153921730),(1435,995415378779332754),(1438,466993),(1440,12618090910408166268950),(1441,3394610777814538207261),(1442,32342160285471893740666909),(1443,1080965077316993168),(1444,1261591),(1445,1711436585662947419),(1446,1121528260691591313),(1447,136903694680181),(1449,1089973926376136850),(1451,118211594018951),(1452,131953945960582),(1453,10066550799),(1454,1612416766616059942),(1455,968380584526274698),(1456,128657558978707),(1457,96217603424391),(1458,1121523865061089449),(1459,125355601141899),(1462,1950085030084952078),(1463,9335169527061367455961),(1464,7379494858986439647366),(1465,13355924648406880313355),(1466,8929206035155875692742),(1467,1089990971155439762),(1472,12618090910408166268998),(1473,120960977617053),(1474,1139547610225057986),(1475,16174743697),(1476,32342160285471893740707869),(1477,120410617757883),(1478,15637872809),(1479,11812544665),(1480,1121521666641903773),(1482,981904030141407378),(1483,120958493655094),(1485,11342651537),(1486,100066833702966),(1487,1121529913046163637),(1488,16712081577),(1490,102816552386614),(1492,101716369547318),(1493,76170370235846239772393504),(1494,14698602643),(1495,8633733831765856927850),(1496,14429937811),(1498,873796744135131270),(1499,8966135548799832473746),(1500,131955220938849),(1501,1135026963334570077),(1502,8486470663288824971398),(1503,1094498968963571890),(1504,1094498968963571893),(1505,73450582456316567458594962),(1506,70729023428980979499384970),(1507,1008891537675518010),(1508,981902926401323098),(1509,8633783371911648034922),(1511,1094495120403906699),(1512,9298276025712023183453),(1513,6862891440531216744481),(1514,1099011912761753775),(1515,9150287705671201398812),(1517,968389380350853254),(1518,8265123232005697019962),(1519,282281160255261575416230772770),(1520,1139536065151557826),(1521,1026944424528593053),(1522,73450730012249808406995078),(1523,968374534997622918),(1524,1121521663957368967),(1525,1135044011537260713),(1527,1053921484756230223),(1528,981897974974726161),(1529,9298248963432396005392),(1530,1974499),(1531,8486321992267675230262),(1532,8486321976872633163830),(1533,96766755143815),(1534,73146911988708436817862795),(1535,2028466291749516073564784185065478),(1536,927825092631789585),(1537,6789199049178161004692),(1539,873796744336457862),(1540,7896026203352466604166),(1542,131956428365841),(1543,131956429406352),(1544,13208386729564038815782),(1545,1135028616763613340),(1546,12013748371),(1547,1135030815786868892),(1548,16711549097),(1550,623997044361407791257462669479),(1551,9150670557825929183400),(1552,1896078671618916402),(1554,14698340499),(1555,13355929156955920621615),(1556,138555109933185),(1557,136901480038566),(1558,9150422813659485626426),(1559,9150548930945954291766),(1563,1117015867252736089),(1564,84122774093878),(1566,12282355881),(1567,247607957310063223079140941863),(1568,7896134288640320413774),(1571,13892821131),(1572,8929233021562488823895),(1573,1026944423790395545),(1574,1121524962492252266),(1575,9298167934925336166493),(1576,1085467577835462710),(1577,819754100107386934),(1578,15101288605),(1579,8412728729036769173657),(1580,68917073748282960992985282),(1581,10268844167),(1582,15033810990),(1583,1135020365459718241),(1584,927827294809759772),(1585,75264635309063060177043639),(1586,1121521666641985730),(1588,9298194954321929101383),(1590,101167351849095),(1591,16711606448),(1592,12282208403),(1596,8043618171440365453455),(1598,1026944424662884552),(1599,11745280145),(1601,900805147826987147),(1602,981886983818363026),(1605,1116991675178483832),(1608,13355924648408021327914),(1611,13651113095330339184727),(1612,68917073748281861346967709),(1613,1711491562049871988),(1615,76171477310752275358351477),(1616,124806650757288),(1618,1026919682631073959),(1620,8929206002164486258781),(1621,9150404784419448447030),(1626,1121530463204958380),(1627,11437499272096421175318),(1631,810742502202212376),(1632,1053941280395296874),(1633,1026919682631098536),(1635,927840490828922958),(1636,8486430115490425069607),(1637,15975362285431414972430),(1638,1139547611231748280),(1639,297137347420983308888509530152),(1641,13651108582381641228307),(1642,8966144560948835467414),(1644,10335936647),(1645,11437247068317056942099),(1646,136904701575337),(1647,16711983320),(1648,8634112112688173015079),(1649,747786514375139103323181146126),(1650,138555110088899),(1652,123315045737123898500702274),(1653,113812004118673),(1654,10537345171),(1655,11745312913),(1656,1914089222441812010),(1657,10537279627),(1658,1121530462734844057),(1659,1026944423119003801),(1660,8966135553199758000274),(1664,7600869300870537027601),(1665,136905506881717),(1666,70372704010266),(1668,9187573052623585460403),(1669,12483739827),(1671,16980385949),(1674,4422095188154644224748008728879250),(1675,9298086840444423774301),(1676,1089984369185931361),(1677,896375582583995310105178890287),(1679,8892393589807288295564),(1680,3539072),(1683,1121521666642108610),(1687,108211921663782136048042022),(1688,15369650290),(1690,9150593986187239162008),(1691,9298140877039728304144),(1693,8043708243427744768027),(1695,1693423836756484184),(1696,1121528813870317752),(1697,131951059804239),(1698,1103507265045233832),(1699,79723989368881),(1701,13208332681419566997542),(1704,111829881506892948957519927),(1705,122407096840672632358789126),(1706,16617317566374386972359879544117739526),(1709,108203104088588605979025455),(1710,1094495120403849351),(1711,128651182932074),(1714,16980402344),(1715,139104865288312),(1716,73450656238788712510881960),(1717,133605830860978),(1718,777501306706093033125370069039),(1719,138554572284001),(1720,1080992565912002603),(1721,1080963428250927248),(1722,981883686357368922),(1723,131953476337832),(1724,1080990360245231687),(1726,9150422813660022513722),(1731,9298086840441269624910),(1733,1135039057962475613),(1734,125903745851471),(1735,16711491729),(1739,8486186877131357364311),(1741,7600761203479598972961),(1743,1080949682677227553),(1744,1089973376754573478),(1746,6789212565475876470904),(1747,76473745663674068514472104),(1748,131953476305053),(1751,584378731273512068515273982090),(1752,9298212957725321977899),(1758,5111783787408652625982233968566452),(1759,8486331036855291986088),(1764,878300895263424657),(1766,14698029195),(1770,107213927809181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577435 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71a031c37b09ad 0x25742b440dd852e 0x7de1348226837b 0x163a134cb5302d1) (w 0x1d321a6c21b0c5e 0xc42232c72d0582 0x32da0c9c2cb0326 0x155a26bc2fb12a2)) (q (w 0x1174468451f86de 0x1d22c7c6371196 0x18be05780b100a6 0x2c0ab857b072d) (w 0x61454687748c87 0x5f233cc8a10f36 0x2db469046b385d6 0x1b064dc88968d7f))) (q (q (w 0x106a370c43d0e59 0x10544aa841f149a 0x1efe1a18aca8e43 0x106a055c24b0155) (w 0x226a125c73d1362 0xbdc0c9410f821e 0x1f7647a88588327 0x1e72035c06b0159)) (q (w 0x1e2a3f7c1d70b86 0x220444c885b1712 0x207a476c9c7103e 0x1a3e503868f0c76) (w 0xd6e1ad831309a1 0xbea268c2430621 0x246621e88f581da 0x26604c89e1122d)))) (q (q (q (w 0x2192213c4271481 0x2afc188491f8b4a 0xbc01f82cb0b42 0x91c52c8da092a3) (w 0xb2c2fc8311049a 0x257e01f895d9856 0x326a4c1c26b1135 0xb64464416b82d6)) (q (w 0x17444c1816b105e 0x78c2ce8611199a 0x257c1888b471b42 0xb2c4a88c2b04ae) (w 0x36920b5c019007e 0xc440eb8951842a 0xac4159828b0bf2 0x5ae0b5803f0596))) (q (q (w 0x257e18881d7168d 0xc444a6828b12a1 0xc324a8c2cb0bf2 0x8540f18ccd1722) (w 0x270c5a3895f1b42 0x5ac42d88330596 0xfc48f801904d6 0x247c01f8c6f1ae6)) (q (w 0x216469d8a7e933b 0x219c42b849b096e 0x14c4574845309f2 0xa5c3918b0b18c6) (w 0x8545348cc705fe 0xc444ae894d12a2 0x20cc40c885b133a 0x247c00c826b02d6))))) (q (q (q (q (w 0x5ae01f82cb1386 0x134418885a114d1 0x172a298c8650596 0x14c248fc16d129a) (w 0x14c60b5891f12a2 0xb1c29881c112bd 0x1e745c68ccc8383 0x70616381a50382)) (q (w 0x70431a805f1261 0x17e16381a502d6 0x16842ce8abd0f39 0x13e4483860f0c5a) (w 0x30f44af8b0709f6 0x270442682c7034a 0x17c43281a702da 0x5b202fc53102d6))) (q (q (w 0x5ae02f816b0b96 0x8ca0e0c9c31709 0x37437b42c78596 0xb2c1638d77168e) (w 0x17e0b5805f0a62 0x3761828301198d 0x20d4615836f03b9 0x1f520b5c26f1a06)) (q (w 0x9be64581dd8c6e 0xfa298c58f11a5 0xc041bc458f9852 0xc4c4918379860a) (w 0x247e2cb805e8f3b 0x247c02f892301b9 0x253631b886881bb 0x9246634951807e)))) (q (q (q (w 0xb2c4918311055a 0x17c06e886b12a2 0xbdc0b6405f923e 0x17c0c9805f007e) (w 0x247e0c9805e81bb 0x77617881dd0a95 0xc044a8c597198d 0xfc49182f303ba)) (q (w 0x17e48f80dd00be 0xd4c1f881070865 0x41e21d80be81bb 0x29d21a9c0970301) (w 0x4240c0491f81ee 0x373436b4109812a 0x26765468c5b12bf 0x17123bdc44b0ef5))) (q (q (w 0xccc2f449b18bc6 0x7ee31c81fa8bd3 0x4c24dcc4bf0be5 0x26ac1c541318c72) (w 0x26ae2528b448717 0x2b620eec2f703b9 0xe2449949d5863a 0x9e0f280269267)) (q (w 0x256a0efc1e703bd 0x2c134495b8c72 0xa4e66f829284d3 0x1684018842709f5) (w 0x278604783c302fe 0xacc29f835916c9 0x153c0e185a1059a 0xd660188426859b)))))) (q (q (q (q (q (w 0x17ba213c60b02d9 0x5641b542c5858a 0x14fe2fc88ea86d7 0x17be16982cf000d) (w 0x66250ac0f716c5 0x3354219814f06ae 0x16b2516c3ed179e 0x4e43c54a418aaa)) (q (w 0xfc3ce89c0949b 0x36fc498458f8b1e 0x1e7418785ac8f3b 0x16541a684fb06de) (w 0xfc0b68a050b1e 0x22dc19c84bb0f3b 0x18dc42a84b7096a 0x28162c7803f0972))) (q (q (w 0x1f54534c24f1481 0x2814178834d05e6 0x18dc45b88550672 0x12e40b684b7096a) (w 0x29a245bc58f007e 0x22d419c854b069a 0x22dc42984b7096a 0x163c01f84b902da)) (q (w 0x22d442983390f3a 0x12dc25d84b5116e 0x5b42cc858f0972 0x164c2c7803f0972) (w 0x163c01f84b902da 0x1daa2a5c58f09f2 0x18dc448479d8686 0x18dc3a648b7911e)))) (q (q (q (w 0x86c68f4a058e9e 0x305c35e4a698432 0x92410d83050606 0x20b431b882e94db) (w 0x152c536858e950f 0x4b6096858e94db 0xb0c096846108e1 0x152c2c7803f04de)) (q (w 0x2d0a096ca6d1246 0x2bbc27242c395de 0xdec0fa82c288c3 0xbdc24685931982) (w 0x4b41808d751546 0x3e4491854b0b1e 0x9ba096c05f14da 0x4b417f803f060e))) (q (q (w 0xfa096ca6d1246 0x163c274812d0056 0x1fba096c2c7007f 0xb0e0d2803f0596) (w 0xb2c2a78ccd0591 0x329415742c7807e 0xb2c2fc87a31b4a 0xb1c16142af807e)) (q (w 0xc4418082af0587 0x1d22164c03f0596 0x35bc015454b8102 0x1c8c29a8af48057) (w 0xb2449886f7052e 0xb2c0ae81930466 0xc141644535807e 0xb2601f81930c6a))))) (q (q (q (q (w 0x14d629a83070f29 0x16aa164c01b0591 0x320c4da454f876e 0x1dc2a7883702fa) (w 0xdbc02f89ad0592 0x10d414582b101c6 0x2bd40e38b4708a6 0xa5c58587230dee)) (q (w 0xb2c1888215055e 0x71c00c81f7007e 0xabc37b81b1052e 0xb2c1888237042a) (w 0x22ea0d8c2c9007e 0x16fc16688790e7a 0x2c1461581e30c22 0xc440eb82b301c6))) (q (q (w 0x1aec21a84530596 0x17c164803f0362 0x71e637803e8363 0xb0c1628305055d) (w 0x6c40e38193007e 0x64c01f41f7807e 0xc1416382ae8563 0x6c40fb830105ee)) (q (w 0x2b8452c8a0e8363 0x14d401f82cb0bf2 0x7dc0eb831083ef 0x283401f82cb025a) (w 0x9ac41e803f0596 0x4b60d882c918ba 0x20f401f82cb1419 0x6c41648c5d04d6)))) (q (q (q (w 0x9b4119801083af 0xfc16585f90f46 0x70c0e487bd1652 0x3174135812d03ae) (w 0x6c4164803f0596 0x18420e1c59f025b 0x52c147812b0a3e 0x168c29a82cb1b7a)) (q (w 0xfc0c98c2b025a 0x70c2348bc48257 0xb2c2fc87a318da 0x168c095816b0326) (w 0x31c364803f025a 0xfc1658c2b0566 0xfc1658ae68257 0x1be409581c50d92))) (q (q (w 0x30720a5c12d0b46 0x2bd429a814b052e 0x4ac01f85a30596 0x4ae096859f025a) (w 0x6c444d8d4300bd 0xfc16584d080bf 0x257401f412d80be 0x52c6c789be8297)) (q (w 0xfc02f82b1025a 0x317202fc12b0006 0x168c0d882c91306 0xab4157405f80be) (w 0x71c02f8249049e 0x345c20f403f807e 0x4ae3bc85c880bf 0x173a096c5e50a5d))))))) (q (q (q (q (q (q (w 0xc620a5c3f104ee 0x2f605e816b87fe 0x2baa0c9c4110bed 0x128443541b18436) (w 0x15c417741c390b2 0x2da0abc15704ee 0x31f427d40b78686 0x234a0e2cc1713c2)) (q (w 0x35e443241c79952 0x75e01f801c8393 0x106c40480ed0ed5 0xf4420d41f7816e) (w 0x7a620781e884d7 0x9b607b802102fd 0xa3e06680cb1211 0x173a156cce9017d))) (q (q (w 0x9d41f880dd0df2 0x1e3c3c1893681bb 0x2e6c0d742758996 0x934022862e855f) (w 0xace2f188d88563 0x28aa161c1f50bf5 0x1a842ec42c5924e 0x230c2de88ba858f)) (q (w 0xb2643c88cb1116 0xb2e1a481bf0a55 0xf645a0899b0e3d 0x11a65298032859b) (w 0x15aa28fc00517c9 0x336a297c1f30106 0xe942b1453581de 0xa446d3439f873e)))) (q (q (q (w 0xace4bd82b319be 0x10ba284c5090d29 0x1c62227c3e7089e 0x3a44a1454f8c72) (w 0x209c28088248ae3 0x16ae5fb880a8b1f 0xeea2dfc1f511e1 0x1b74339462f8d46)) (q (w 0xeec2b584150ac2 0xaca163c343058e 0xd1c34841b18362 0xf741eb8c91009e) (w 0x13941dd839f06c2 0x1a841bd87d30a02 0x13cc36185d90de2 0x341461f85fa809f))) (q (q (w 0x51466c863e8567 0x22bc64b887086c3 0xf5e28c85131106 0x291a1eec11f0835) (w 0x357a2b0c0c9018a 0x1b4a348c63b0c72 0x181c4a546a19b9a 0x53c0aa8bc28c0f)) (q (w 0x34a37bccd5145a 0x1c661f684950e0e 0x1fbe32687070b91 0x52438c12f1225) (w 0x414085850b0312 0x10bc09586129107 0x290a095c3e70bca 0x2043a343e78492))))) (q (q (q (q (w 0x54c0cc45e590c6 0x1bdc4a4810b020a 0x1aa37bc51b07da 0xc0c008406b810e) (w 0x4b421548d985fe 0x225a096c79f0672 0x2543d349099b2e 0xa9a491c17d0cca)) (q (w 0xbcc517495d9692 0x42c0a886a892f7 0x1aa24c1c17f02fa 0x5540a8899b84fe) (w 0x26b65d8898302f6 0x5d40148bfd0d51 0xfc5d88983135a 0xfc00581009307))) (q (q (w 0x1afe1d086be935b 0x206c67986eb0d51 0x9f4063822c936b 0x279c02d89ac845b) (w 0x27da4d6c17b02fa 0x5fc010814312f6 0x26b40a886a913ce 0xbdc469497b92f2)) (q (w 0x165c46549ad895e 0x10fc2ca824a937f 0x3b43558ba111a2 0x260c43d803f101e) (w 0x26fc433841512aa 0x92e465897b0ee2 0x111c468861d0d55 0x260e44e8771086a)))) (q (q (q (w 0x22744c189ad083d 0x25ee4bd80391196 0x15542d6859313b1 0x232c3558555849e) (w 0x22c44288a67096e 0x92c27c82f30972 0xbd44bd87968497 0xbdc298424b8496)) (q (w 0x92e125807f113a 0x2d0c2ba849b16dd 0xdec0fa84fb0df6 0x4e42cb886708ba) (w 0x22742988d0f0f2e 0x1fe446882b00fe 0x1fc403f85931189 0x346a03fc8cb0496))) (q (q (w 0x20c4320820d0db2 0x5f4097866b04be 0x6e40d9807700f2 0x1f3c3f285bf044a) (w 0xfc40788af109e 0x3484327866f03ea 0x8a2320c5d90de2 0x4f441881b900fa)) (q (w 0x8ec11c82d90586 0x203c457884f0c82 0x348433781f5007e 0x1aae0ef84f88c83) (w 0xc1c18188cb05d2 0xc4416181390f2e 0x250a37dc55d152a 0x273c6488083041a)))))) (q (q (q (q (q (w 0x19ac12f85a110ce 0x22f403b82810f9a 0x89417481b90366 0x93412387e50b7e) (w 0x19043a586fb046e 0x7d4446803f101e 0x3484327866f1056 0x1dc212fc5d90de2)) (q (w 0x214445880ed19ee 0x89a320c03f101e 0x19ae690866f0566 0xc4415b82b30549) (w 0x19fc33582370df7 0x5044cd466b9a42 0x5ec0bf887b027e 0x213c33580e30c82))) (q (q (w 0x190601f880f115e 0x2314320859d0741 0x66a320c82b04be 0x6cc2408d530572) (w 0x89c0f682df0372 0x66e690866f044a 0x22c420c8cf71405 0x251415248bd90a2)) (q (w 0x8e418882b70902 0x1dc40cd82370476 0x26c45e887b01f6 0x1dc0718029137e) (w 0x4bc09e87cd02f6 0x1f3c690867f0c82 0xfc40788af109e 0x20ac03f874b111a)))) (q (q (q (w 0x26f20cdc7f10496 0x1fc4125807f04be 0x5ec59285f48477 0x8ec1d0866b01c6) (w 0x213c0cd87970272 0x20ac01f880f115e 0x1fc4125807f111a 0x6cc14089e28337)) (q (w 0xba40f981ed0372 0x9341238225044e 0x22bc42787cf046e 0x20c211dc03f101e) (w 0x28bc0e7877101d2 0x203c457884f05d2 0x3c41f041cf807e 0x19c32b86a50c7a))) (q (q (w 0x58c312840306ee 0x234c0e385390e22 0x7cc0f681cf060a 0x2a5418885fb1a0a) (w 0x56c03b80b30476 0x38c0bd817f00b2 0xfc407884f0f9e 0x19bc279865f013a)) (q (w 0x4e424389651a42 0xe4446882b0f2e 0x348433f86fa80cf 0x1dc448788d082c7) (w 0x20c415282bd057e 0x17ec68282b303da 0xfc4078d210cfe 0x214041884f115e))))) (q (q (q (q (w 0x22bc42780670cd6 0x1e5c09c803f101e 0x28ca033c88d1056 0x9344c441c781c6) (w 0x203c457884f02c6 0x71e0e38303007e 0x2a54188817105b5 0x1eac11d8ced1722)) (q (w 0x71c09d87cd00ee 0x22c4690866f00ce 0x2234415803f10a2 0x19c2ce886680cf) (w 0x1fc412f88c50336 0x219a033c07f0496 0xa04174413b937e 0xe9430b87e703c6))) (q (q (w 0x8545a586270ba2 0x10dc4688a4305ae 0x10d421c8c490876 0x213c243871312ca) (w 0x5aa0b8c89d0942 0x128c4fe841f0792 0x13cc1e286c3115e 0xec44da8d1882d7)) (q (w 0xed405c866a8337 0x128c38889fd02d6 0xe40cd87970272 0xfc40788af109e) (w 0x2e643d84f30d86 0xedc335813d1aa9 0x246439483c9068a 0x213c3e7877101da)))) (q (q (q (w 0x47c01f880f115e 0x5ae44e80b909e6 0x232c1828a2f170d 0x234c0b583b11a32) (w 0x4ec05c803902e2 0x223403f8067113a 0xe6125882b0fe2 0x2bc2c98b610f55)) (q (w 0x19e129831103ca 0x29a401d8a8d0d51 0x2a5403382e914f6 0x34644658dcd04a6) (w 0x2802033c3b10072 0x1afa03fc8b110a2 0x94c076848314aa 0x29dc512887b046e))) (q (q (w 0x22bc42784b70976 0x241c2988d210cfe 0xb0445888511056 0x1dc401f880f11a2) (w 0x227403f88cb09f2 0x92c01c83b100ce 0x21444588d270fe2 0x4ec01c8067113a)) (q (w 0xd0c21d82fa8073 0xda42ff8cce80cf 0x244539407f83aa 0xe42cc88ca8173) (w 0x4ee16082a48073 0x1dba0b5c43f11e9 0x13e20b8c75f0b2e 0x164c3b7419b8066)))))))) (q (q (q (q (q (q (q (w 0x1da43ae89a2838f 0x16543b741cf88a2 0x8ee069819a83ab 0x9143ab80810fd9) (w 0x92e01f8759046e 0x1cb41258a1b0b59 0xadc3008b870a82 0x191424287090e2e)) (q (w 0x7543b58171086a 0x73c3ba86370ede 0xe2125c4530ee6 0x92c2e885d30476) (w 0x75437c81cf0eea 0x1dcc0b883b1038e 0x1f7a0e7c4fb08a6 0x9843db88e508fa))) (q (q (w 0x1bac3aa41d58ba6 0x2aea11dc81b19e6 0x2efc01c424b9406 0x1dcc189876e84bf) (w 0x24c60042b38c76 0xd845d6863f0eaa 0xafe3b2823b0e5a 0x373440d8bad0ea9)) (q (w 0xafe3b282bf0e5e 0x1cc2159c2b30ee9 0x1db427286c50c9e 0x1d6413084a3038e) (w 0x1d6c0978171007e 0x21c0be803902a2 0x18e415941718eca 0x2edc5fa876e838f)))) (q (q (q (w 0x4bc01f853907a2 0x5c43aa817d02a2 0x1d943b184a3038e 0x5c640d8755010e) (w 0x1c441bd85930ed9 0x5fc047875f0ede 0x5c45d881050eb6 0x1d940e387510946)) (q (w 0x20320b8c2bf0ec6 0x35c20e3c76f01da 0xace00c868f0626 0xafe348890f1131) (w 0x2a2c4c980ed0039 0x6ec5c887930272 0x22242ca876d1172 0x11741308d27057e))) (q (q (w 0x22a4424803f1016 0xafe46186911132 0x6ec1a18a850549 0x7407685951172) (w 0x13ec5f08863086a 0xfc40582c10b2e 0x1a4444c88a91092 0xba449a876c85d3)) (q (w 0xafc50386371b62 0x22a4424821d104e 0xba646186911132 0x2e8417982f11981) (w 0xbdc4648637118e 0x36c2174c8c305d2 0x874159881f0c72 0x26a159c2e903ea))))) (q (q (q (q (w 0x5ec0be8a030052 0x3140884345807e 0xfc1a28b250bea 0xda4129874286d3) (w 0x132c49b8aaf06de 0x241c27d84f9098e 0x874414859717c2 0xba40fa8823102e)) (q (w 0x18dc42943a185ee 0x69c13743a590aa 0x93c0ee43b5835a 0x297427c83ab0d7a) (w 0x5b417983a5076a 0xf861d0845308a2 0x9bc12781df0621 0x100e0b682f305e2))) (q (q (w 0x1adc3578a9909c1 0x14746ba83d91682 0x32fc4d080ed0376 0x11745d08c510b2a) (w 0x6c11b849b007e 0x7421a83110466 0xf842018467007e 0xf8618782338742)) (q (w 0xbcc1a685ad084d 0x100c119860d07c2 0x8ce27c82f10742 0x19ca1f0c94d10d5) (w 0x14040dd80ed0c96 0xb5c23989a1197e 0x100e01f82b705a2 0x13ea21cc03f1019)))) (q (q (q (w 0x2bb45a042338466 0x17fe33e811f0a63 0xb2c1a4801f0dc5 0x279439b807d006e) (w 0xae415e8263170e 0x17fc15282a7056e 0x7d440a882101da 0x243c3ad42cb8376)) (q (w 0x208c693881d0596 0x2094543845d102e 0x2a2c00e42cb83ea 0x16542c782cb0693) (w 0xee4543882908ba 0x7d401f83a10466 0x18e43ea423385d2 0xba617882cb8b02))) (q (q (w 0xe8617983131742 0x17fe1d082f71851 0xacc2ff82f70c69 0x18e446042338466) (w 0x26cc0c042b3912e 0xba617982e88bff 0x356a306c6911131 0x204a320c8f111b6)) (q (w 0x192e01f88030c72 0x351232bc9d70c81 0x18dc408465f8a42 0x29ac482468f9026) (w 0x143a348c03f0ef2 0x119c47f450f8676 0xbdc68546a989f6 0x9ea35bc03f0d5f)))))) (q (q (q (q (q (w 0xbcc348422d845a 0xa2c60c83111aee 0xfc357869182da 0xa2c5c889308d7b) (w 0xd1404b81108d7f 0x114c233817b0d66 0x87401f82770d76 0x305413e46b382da)) (q (w 0x93435f82eb0d66 0x5b44268d77034e 0x1af418782150d6e 0x8b2359c28b007e) (w 0xa2c01f845d0b5e 0xbcc68546b78d66 0x1adc145803f04de 0x193406786f28d7b))) (q (q (w 0x1afe2ca86f9007e 0x66a347c03f0d1d 0xa408885970e32 0x9dc5c7817b02fa) (w 0x1be401f86bf05d6 0x1adc35986bd0b2a 0x8b6145803f045a 0x11742ca86571341)) (q (w 0x31441378cc10cbe 0x8dc1878215049e 0xa2c119803f045a 0x8b601f86af0d66) (w 0x18ee40f863b1059 0x18e640f8639105d 0x26c437c81491941 0x193413d80cf0bc6)))) (q (q (q (w 0x270431a82f7060a 0x276a0a4c28b007e 0x26ec0dd827b9422 0xb8434286490b2a) (w 0x19344d3863b0196 0x95c01f82f70626 0xb844c8827a8517 0xfc32686390196)) (q (w 0x6ec1d0864b04ae 0x30a432585950566 0x8b430681490516 0x2e8461441498466) (w 0x23c459e8940845b 0x1a1c342893d0c92 0x9ee0dd826105c2 0x192411489290549))) (q (q (w 0xa2e3438685127a 0x38c03b89dd0549 0xb94097817b02fa 0x6ec18882b70516) (w 0x192c11682e90c72 0x35ac165428b8466 0x9ec01c828b042a 0x1be432581490466)) (q (w 0x8b417486390a46 0x8b42ca82b2845b 0xa2e2458038845b 0x1a3c54382b384f6) (w 0x52411983111486 0x1a3a165c5230df2 0x1be40a482330566 0x165c3fe42b38a46))))) (q (q (q (q (w 0x20041d0c9ab05d3 0x204c5ce8d270efa 0xafc13d88070ff6 0xfc159845d05aa) (w 0xda2159c22d0466 0x123418185971516 0x205c41182d51a4e 0x87414882b3150e)) (q (w 0xace18882cb045a 0x16dc00e83d11541 0xa9430d80e301da 0x1bbc4f686490aca) (w 0xb2e01f86670cd2 0xb2c114808112a1 0x267c65f85010376 0xb546268ba50faa))) (q (q (w 0xbcc01f845d05ae 0xacc18882b705e2 0x11c2165c233045a 0x5ec0bf815504fe) (w 0x192415280e30bea 0x20424582290cd2 0x6ec5c7859707c2 0xb2c34781dd140a)) (q (w 0xbd41798311056e 0x87429186f90566 0x77611681490466 0xace4608637117d) (w 0x16544d042cb8b2a 0xbcc17882cb1742 0x16b42a989a08917 0x28843c885750606)))) (q (q (q (w 0x2a542cb88611356 0x221c17086870de2 0x211c45c8d2704c2 0x229446088251012) (w 0x8cc01f845d0b2a 0xb2c11681dd0916 0x1aac11641dd83ba 0x331c20183488597)) (q (w 0x11742cb85950622 0x8b401f826f1982 0x1654521855884df 0x29a453d85ad06e6) (w 0x77454a826f0436 0x774165831083bb 0x26ac2cb886083bb 0x22e441282ff0f22))) (q (q (w 0x92412789a11182 0x9be2ca823303ba 0x229469389cd05e2 0x92412789a1108e) (w 0x77401f822d0b2a 0x1fdc1d0877c8597 0x349c4e682f105fe 0x1fec4058c511026)) (q (w 0x77416581bb100e 0xfc11685950466 0x20041bd82e88597 0x202c2d58d270ad2) (w 0x117401f88070ff6 0xafc178882685d3 0x32446ba42bf9982 0x14741788349998e))))))) (q (q (q (q (q (q (w 0x123430d86fc86e7 0x165c1b987230faa 0x140432085650a82 0x88c33386ef08ba) (w 0x221c245826e86e7 0xdcc42388a51a4e 0x199c37782e9057e 0x93c2ca82cb0446)) (q (w 0x77411682370492 0x18dc463426f8466 0x66c00e42bf9192 0xeec28083430072) (w 0xfc23b837b1922 0xb2e2e780388337 0x2dc33983d10a02 0x13ec53b8435003a))) (q (q (w 0x66c45b84f9096e 0x1a8c2cb83e10102 0x19b437789550dba 0xacc47886670cd2) (w 0x8dc0a4803f0df2 0x1a3c1d28233045a 0x94c5028249076a 0x165413782bf03ba)) (q (w 0x7762cb88328337 0x16b45fa86290b8d 0x8b41298368845b 0x3b440c82cd0072) (w 0x183c1b7801d05ee 0x1e143af84fb086a 0x312c2cb87fd10b2 0x52410e803f126e)))) (q (q (q (w 0x12e4263849b03ba 0x217a0eec19b0996 0x13e40ee822d8b2e 0x7742cb835a83bb) (w 0x93c53e85ac83bb 0x171a137c19b0626 0x66c13781490c56 0x26ea159c5230df2)) (q (w 0xc4c15982bf8b2a 0x140415f42b38336 0xb8434386f10aca 0x269c17b863b04c2) (w 0xacc01c803f0626 0x1834119826f0aea 0x66c18983790336 0xbdc5c4881684df))) (q (q (w 0x66c424883b0f06 0x2e246ba42b383ba 0x2a8c27c849b0972 0xc141808cc1091a) (w 0x7740cd82f7060e 0x290449b41dd84de 0x126c25c834d0566 0x77412781a704de)) (q (w 0x9ba0cdc19b060e 0xac0cdc19b09f2 0x9be41882e083bb 0xf4427f85b50595) (w 0x26543da8ccc8567 0x24f45448224857f 0xe413082e10d0e 0x20a46bb82d5057e))))) (q (q (q (q (w 0x524119803f101a 0xc0418282f70336 0x6c4e041dd83ba 0x27020eec19b03ba) (w 0xb2a15fc19b09f2 0x1be445d83d104f6 0x219436185a104e6 0x2d0c172837b0d12)) (q (w 0x126c25c888b0272 0x5241198829057e 0x343c3ca88c30872 0xbdc0cd816d1382) (w 0x21920b6c19b02da 0x9343a4808110fe 0xc440ee80770336 0x2c9215fc16d05aa))) (q (q (w 0x114c2318a0b14ce 0xbc427c8cf50c26 0x35dc4e182ff052e 0x5f401f884d084e) (w 0x32dc15b81c0859b 0x98417386850c92 0x6bc65089950072 0xc0417b848d08e6)) (q (w 0x5fc09780e3059a 0x8cc01f82bf02fa 0x77403b819b0292 0x86435441af82da) (w 0x2043a482470383 0x1dc0cd887f10ca 0x6bc0d1816d03ba 0x91c1268d76835f)))) (q (q (q (w 0x18d41828b4c857f 0x18d460c86b0859b 0x6bc31a830105ab 0x14aa173c19b02da) (w 0x1bbc36e85690a1e 0x8dc11186670cd2 0x265401c850105ce 0x168437c86311176)) (q (w 0xb343a4808110ca 0x6bc30686350602 0xfc0ee807702da 0x5260cd81490466) (w 0x26542f184c31b4d 0x35da0b6c03912fa 0x66e0d681a70356 0x27520d7c4fb0c69))) (q (q (w 0x164c00d41dd88a6 0x164c0a442238292 0xb9e1e883dc8467 0x1ec2174c24f171d) (w 0xb34607434d9266 0x88c0a481a90b3a 0x167460742cd8466 0xc4418082bf06b7)) (q (w 0xb3430586350292 0x2702119c2230466 0x88c11981490b26 0x88e2cf80188293) (w 0x6412282410b95 0x166400d42338292 0x270200dc1490032 0x6c0a480190b32)))))) (q (q (q (q (q (w 0xafc18982d4857f 0x6e11983010036 0x62119c14901f1 0x91401542cd8f02) (w 0xae00d81490032 0x6460c803f0469 0x135a11ac2bf0292 0xe41a184fb086a)) (q (w 0x168c33a85cf1176 0x38c0648105003a 0x169443286910872 0xbcc414803f056e) (w 0x8d404a8091033e 0x6431a8311084e 0xb5600d884d0292 0xe427d843500c5))) (q (q (w 0x19d42e788bb1186 0x2a8400e85a30b3e 0x5ec0a780cd1116 0x254048819f05aa) (w 0xc444328427046a 0x18d442686910b4a 0x6c0a48019007e 0x642cc802b057e)) (q (w 0x6c0d7402b8292 0x84c21340638466 0xac00d82330622 0x5fc50180b4835f) (w 0x119c01f82ff05e2 0x6c15f80630c6a 0x20d42d185568467 0x18d40cd8cc308c6)))) (q (q (q (w 0x641228241047a 0xac15f801b0292 0x84211ac1af00c6 0x8d411983510d6a) (w 0xac1208cc30456 0x66c4268a63047a 0xafc031863508a6 0x52400c81af048a)) (q (w 0x66c66182f10036 0x6bc1228241047a 0x6e0a480190056 0x13e419a833709b1) (w 0x2540be402b838a 0x214c177866511fa 0x18c08480fc80c7 0x2f6c43e40fd800a))) (q (q (w 0x33c4298bb50b7a 0xe445f80fd0daa 0x95c20a86ff00c6 0xe5c44741098036) (w 0x1b5406788c70212 0x3f62cf85a501fa 0x18c07e803f0e55 0x147c01c406385de)) (q (w 0x4260c4875481fb 0xc5a0a4c2431485 0x1cda0cdc7c31146 0x1cec4db41af8102) (w 0x4340408cc8838b 0x8ae2a588648423 0x1852119c2ff1b35 0xfb401c423596ba))))) (q (q (q (q (w 0xb562f38038857f 0xe219ac5c70071 0x172401c43698b8a 0xdce2e6803886df) (w 0x9f21bcc8fd0071 0x6c05f427d8b5e 0xe862f18038817f 0x18021d2c01b0c05)) (q (w 0xfac01c43b58036 0xfae2d783f687c3 0xe21f6c5af07f5 0xfc401c43f387e6) (w 0xfde2e0803887e3 0x18921fdc01b0c4d 0x9dc01c44038036 0x109e529803884ef))) (q (q (w 0x107a22ec5af0a19 0x1f0401c441f8036 0x122e553803888c7 0x120a240c01b0901) (w 0x17a401c44838036 0x135e2d78b748987 0x1212286c01b0c89 0x6c2a344858036)) (q (w 0x147600d8d208a1f 0x121a20ac01b0829 0x6c27944878036 0x147e00d85d889e7) (w 0xe22a3c01b0fa5 0x6c387454b8d3e 0x156646b80388aa7 0xe2143c5af050d)))) (q (q (q (w 0x2b8c01c45b58f8a 0xd462d783508b83 0x2dba19fc01b067d 0x16bc2f945c58b5e) (w 0xd2e1a580388b8f 0xe222bc5af08ad 0x2f0c01c4147828e 0x172e5e080388b93)) (q (w 0xa4a0e5c1cb0071 0x2e7c01c42938b5e 0x4062d781008b9b 0xfe22e7c5af0e55) (w 0x6c38843f98b5e 0x178e00d87248bb3 0xe22f3c01b0e4d 0x2f5401c45e9932a))) (q (q (w 0x18062d78bf28be7 0xe22f5c5eb0071 0x34c01c40d581aa 0x180e2d78c9e81a7) (w 0x29ba305cce50071 0x16bc5f5460d8036 0x186e5db80388c2b 0xe2312c01b1a09)) (q (w 0xe2313c01b0fa2 0x16bc37a462999aa 0x157e00d855e8c57 0xe216cc01b05b1) (w 0x33e401c46358d02 0x18e600d87e48c6f 0x1fb231dc01b1a7d 0x6c24f46418036))))))))) (q (q (q (q (q (q (q (q (w 0x17ee00d85fa893f 0x139a26fc01b09bd 0x6c47044e78036 0x192e00d88e28c8b) (w 0x14fa32bc01b11c9 0x16bc475453f8b5e 0x11e623c80388cbf 0x1921cdc01b0735)) (q (w 0x6c48040658b5e 0x16c62d880388ccf 0xdaa334c01b12cd 0x16bc4dc436b8b5e) (w 0x9fe2d7827e8cdb 0xe21aac5af06a9 0xcc01c46758d2a 0x15ae00d856a8067))) (q (q (w 0xe22bbc5770071 0x6c29c434f869e 0x1a0651e80388a73 0x2b32342c92f0071) (w 0xe2343c0390036 0xb8c01c46899a12 0x170e2e1803885c7 0x1b7a347c01b14fd)) (q (w 0x35a401c46918b5e 0x1a7e00d8ac28d2b 0xe22ddc5af0b75 0x340c01c46ab9362) (w 0x102e2d7840a8d5f 0xe2358c01b0e79 0x6c0de46b3906a 0xd601a8038837b)))) (q (q (q (w 0x41a134c5af04d1 0x6c39041078036 0x1af62d78b768d6f 0x17a35fca2d0071) (w 0x6c3ef405f8036 0x1b7e4be80388d8b 0xe2311c01b0c45 0x16bc16446e3958a)) (q (w 0xa3e14780388593 0xe223ac01b08e9 0x6c52b446988d2 0x1bd600d8b1a8de7) (w 0xe2156c01b0559 0x52c01c40dd81ba 0x55e0ab80388297 0x58a297c01b0a5d))) (q (q (w 0x6c16141638036 0x142628480388587 0x1bb237dc7ef0071 0x6c02746ed8036) (w 0x4b60968038809f 0xf5a163c01b058d 0x6c401c43d78b5e 0x4ae09580388363)) (q (w 0x19aa227c44f0071 0x16bc57d466b8036 0x181e30380388b5f 0xe237bc6f70071) (w 0x357401c46fd8e32 0x6e00d81d48073 0x1b220eac6490829 0x1ffc0be80911762))))) (q (q (q (q (w 0x2aa4279470f8b32 0xbdc4954711894a 0x261c299812f0e22 0x16944db859f0dae) (w 0x1c3c0a687ff02a2 0x1c6615f83968e1f 0xb92390cbe712b1 0x157e09c84a50abe)) (q (w 0x33c2391c2610901 0x223a392c51f0a02 0x1eca393c8810876 0x97628e864f04ba) (w 0x209c4128d5b0fed 0x1cee40d8a3e8e57 0x1cf640f8bdd083d 0x25623a1c2610de5))) (q (q (w 0x1d2e3758cf31036 0x33cc62d8c390fc1 0x1d5e2e884848eab 0x206c39a477186de) (w 0x200c3ec83cd0fea 0x1e060c2841e8ef3 0x1d643bc81450efa 0x126c22884591006)) (q (w 0x1e043ac4451886a 0x200c3db881108b6 0x51453388130efa 0x126c3fd880712c2) (w 0x164c4054779886a 0x1b0c3cbc80d09ca 0x126c3fe812f09e6 0x204a3bcc7791002)))) (q (q (q (w 0x1ec640887ab8f6e 0x11441fc8779085d 0x11461fc87fd085e 0x1cd412983050705) (w 0x107c1c1c187101a 0x126c401846f09b6 0x12fc3be840f086a 0x5143db8813120e)) (q (w 0x114400e868f1002 0x103e408849b025e 0x1cd412981210621 0x6140c3880d0eb2) (w 0x3452090c435083e 0x12e4263860f155e 0x103c06281211006 0x126c40387fb0efa))) (q (q (w 0x1842d083588243 0x165c406406182ea 0x1edc409812106b3 0x1a3a090c49b1022) (w 0x24543ac440f8272 0x183c401841f030a 0x204409087b71026 0x10d424d87fb100e)) (q (w 0x200a090c77d0832 0x116c22987590f02 0x10d424d812108a3 0x256c40941218efa) (w 0x10d424d8450897f 0x6144ad44518efa 0x204417b87aa8c1f 0x12fa228c49b08a2)))))) (q (q (q (q (q (w 0x1d64401818505ee 0x1df421a845b08a6 0x1de62d087fc897f 0x13e23c0c5951019) (w 0x12bc3db445188a2 0x20443dac77d0f57 0x1f0417b88128f83 0x114625f84511006)) (q (w 0x34d2090c4f90242 0x217430c44bf865a 0x7e40f885d505f2 0x16ac39286c70ac6) (w 0x1bfc36e87a11012 0x1a9c28f86f1082a 0x20144ba869d064a 0x10643c0855d0ff2))) (q (q (w 0x164c40642f986be 0xbe430cc80b0bab 0x158c2ca85aa85f3 0xdd42ea880b0b1a) (w 0xce420883e5144e 0x17142ba84bf05f2 0x128c25684a91002 0x107c37888130936)) (q (w 0x201c408851f0c1e 0x11443fb84350ff6 0x48440181850226 0xc4c40642f98efa) (w 0x200c21a860f1026 0xbe617c877d0242 0xc145d48b871019 0xe0e1c180be87cb)))) (q (q (q (w 0x128c400866d1019 0x1b2c3d588130706 0x237c22d88110a1a 0x48440182f90eb2) (w 0x1df421a87fb100e 0xbe62d180188243 0x159c2b183b90b56 0xe0e2ba880b06ea)) (q (w 0x1bc41c18651050d 0x171409082f70a3e 0x126c40685930626 0xa1e3be84a31002) (w 0xe0e5468dcd12b1 0x61c3ac873518b6 0x107c228c1850823 0x12fe143877d086a))) (q (q (w 0x200420782f70fed 0x743be8287097e 0x2bbc20742878242 0x1df440082f70fee) (w 0xa1c4018121003a 0xa1e1438803120e 0x200440387fb1669 0x10d4279811f1682)) (q (w 0x256a25fc121003a 0x12fc401860f0822 0x1df421a8b411002 0xa1c40984f3023e) (w 0x2032208c121003a 0x1cd452184bf84a6 0x183c4ad8759030e 0x204c3be84351006))))) (q (q (q (q (w 0x1636584868e8acf 0x298c2118801094a 0x201c20880e30ace 0xa1c409877d0ff6) (w 0x11fa090c121003a 0x204c09088110a1a 0x1ed44094411850e 0x4860908811050e)) (q (w 0x48609084111005 0xa1e3fd88071471 0x2d04208c9550829 0x132c5c887b08847) (w 0x1fec40384f90936 0xecc2b4447f8242 0x150400c85250772 0x20242cc880b0b56))) (q (q (w 0x20342ca85930b5a 0x147c37884150dba 0x159e6c78b9c8a4b 0x24dc3be81851005) (w 0x13363fd8807099a 0x6142b4c3070ef9 0xac418084728b8b 0x1df40c18735060a)) (q (w 0xcbc2e288030996 0x1fec3ac84cd065a 0x61c1008802899b 0x1fec40383e50e6a) (w 0x30e2100c569099a 0x5e60bc80a900d2 0x1df4266c185172d 0xc1c1f287590402)))) (q (q (q (w 0x1df40c38b9687cb 0x8041f28735060e 0x1fdc2a986868403 0x1cd45d48a9f174a) (w 0x200c0c28759030e 0x13cc361850d0e2e 0x804409851d0c9e 0xebc1ba85a887cb)) (q (w 0x1c4179821b0fee 0x1cd427986c307ca 0xe0c4008803030e 0x1d640c3873518b6) (w 0x1df427c8803030a 0x10c60f880c80e3 0x2e3c5d48a7b0436 0xf92021ca430622))) (q (q (w 0x20043be8043048e 0x10e27c8c5b0706 0x1df402184cd0eb1 0x200c55784f68087) (w 0x1cd40c181870eb2 0x1df43fd88070086 0x114426a404380e2 0x1df402182011006)) (q (w 0x201c3fd8c4a80e3 0xc4409180b08707 0xeb427d84bf0247 0xe0e03880430706) (w 0x261425f8c190d51 0x13ec015847f0066 0x10c10084b7075a 0x31921f2c38300e2))))))) (q (q (q (q (q (q (w 0xf9403887fb100e 0x80458384d888a3 0x13361f280710086 0xb6c26684b50561) (w 0xc4454a84511392 0xe0c03880430ff6 0x202a1c1c4bf07ca 0x1ac438888090b36)) (q (w 0x13ec03084350ffa 0x30e409781531002 0x5fc0be801d01c6 0x1d6410088131222) (w 0x1c41c187350306 0xbea1f2c77d0086 0x1ff4071841b1646 0x12c04980910bea))) (q (q (w 0x12e3d088050006 0x27e2228c49b0f2d 0x247447b8b150b3a 0x5ec09784510ffa) (w 0x1b0c327804b1872 0x74279851d023e 0x12dc21a84551002 0x201c62584fb073a)) (q (w 0x1cd40c187590ff6 0x1df402180710706 0x314c058404387ca 0x1c661c81248097) (w 0x1a4038816502f1 0x2562034c0430152 0x1c2058c0870112 0x2c20b2c069010e)))) (q (q (q (w 0x10c034816501b6 0x1b4167804a80d3 0x12e03480431752 0x10c05887f512ed) (w 0x5f2034c04b0076 0x12c01d80430fea 0x784038403b80d2 0x10c5ce8b8f1626)) (q (w 0x12c1818ba88097 0x25ac4ac404b8086 0x10c67688f70fea 0x12c62b88030fe6) (w 0x1cd440387fb0086 0x5ec0b3803b8076 0x2032025c0431872 0x1a61888b9d049e))) (q (q (w 0x12c0a0817b023a 0xdba01dc03b0086 0x1554406404b84ae 0x1fec40384c50992) (w 0xc0c27c80430402 0xda2038c043173a 0x165437c81f707a2 0x121408f85d10b26)) (q (w 0x1d2c61b801d09e6 0x165c3fe82b71022 0x314c2b38311101a 0x200c02181890e6a) (w 0x108401d875900e2 0xc4461b8811056e 0x1cd4629874b0ace 0x204c03888030312))))) (q (q (q (q (w 0xec3ac80430402 0x1c623f84fa8077 0xee01d82ff0085 0xc5c1dd8b5b01e9) (w 0xf4c1ed80e301d6 0x20140fb83430d62 0x47c35187590f42 0x10e40484f30d86)) (q (w 0x166c021859d0ff9 0x10a06dc01d185e 0xe644f087fd0f02 0x36c00e8c2f0496) (w 0x76c1af84bb1002 0x2e443e484f90936 0x201c3fd8cf717c6 0x99c09e86248087))) (q (q (w 0x36432c86710c7a 0x46c08c85db006e 0xec3fc87a1090a 0x1a201bc50d0cb6) (w 0xf6c0ae8037056e 0x47c211841b07a6 0x285c3fa403789e6 0x204401b80e302f6)) (q (w 0xde617801d0eb2 0x1fdc01b8d0f1025 0xde021873505ea 0x2f8c01b8c551001) (w 0xeea01bc7fb100e 0x5fc05b807717fe 0x38c07586a3023e 0x741a186b109e6)))) (q (q (q (w 0x20142628c9906be 0x1d643fd88070f42 0x202427c8801086a 0x1a601b87fd0b36) (w 0x32642ca8bf90039 0x1a8c1dd84f9101a 0x1a4405837b09e6 0x1ff43fd88071002)) (q (w 0x17f2034cc55006e 0x42c279801d023e 0x5fc0be80e30fea 0x1a403b80810fae) (w 0x1ff40218735086a 0x2e4427d8287006e 0xca01bc7fb100e 0x23a428f40438976))) (q (q (w 0x36e28281bc80d3 0x35e41680d70e79 0x223a075ca4d1101 0x3208dc7990272) (w 0xca08ec2cf05a6 0x1b3440f41658b3a 0x7860828a5e82f3 0x806130812f0c49)) (q (w 0x2eb43de424f82f6 0x2ef2133c81b1b9a 0x60c3c542878b36 0xda639787410eca) (w 0xe0e4cf81871545 0xf963bf81870e6d 0x402228c3050705 0x5442e7816909a6)))))) (q (q (q (q (q (w 0x19d406386288977 0x1c1a25fc5c904be 0x201c06987fb0f3e 0xafc24a89490df2) (w 0x20340558734898b 0x122a055c807079a 0x2ac40184b918ca 0xdb43fe805d00ae)) (q (w 0x3542ac834b12b2 0x109c4a48339098a 0xafc3fd8463092a 0x12fc12f82770b96) (w 0x274202bc8070df2 0x2ae40384bf057e 0xd3c4ac816100ad 0x1fec4a4879f01aa))) (q (q (w 0x12fc12f8277057e 0x55425f4057900e 0x15c37e40d5900e 0x15e05580d50a96) (w 0x2032025c5d10095 0x1ff202bc05717ea 0xf445c140ab86b2 0x2ac406859503ee)) (q (w 0x126c09087131002 0x200c21a803b083e 0x7420a895508fe 0x1fec40389c50f3e) (w 0x11141ea84b281ab 0x1fe4402880903ee 0x10d41e4880d0b2a 0x11fc401812102ba)))) (q (q (q (w 0x1e7c00e89c50746 0x179a1a5c8070ff6 0xd021b6c3d5080a 0xd2c055434186ce) (w 0x10d401d841f01aa 0x10544aa847f1006 0xa0c311885c81ab 0x32ac21085b9076a)) (q (w 0x16ac1b683410966 0x1fe43d088051012 0x107c1d1812102ba 0x11fc40184350076) (w 0x105437f86dd0e1a 0x202c408848712ca 0x1a5c374850e8507 0x129c65583b506ce))) (q (q (w 0x200c21a87f9100a 0xd0640883a308fe 0x1c4c40983070241 0x10d4400847f1006) (w 0x1674141434b8076 0xd2c23b83b10ef2 0x1d5439a428381aa 0x7414187fd079a)) (q (w 0x200c40387fb11be 0x1c82141c12108fe 0x5ec1b084250926 0xa0c23786eb0c7e) (w 0x107c06a849b028a 0x200c090803b086a 0x16aa06ac34b08fe 0xc2c1a642838f02))))) (q (q (q (q (w 0x10042db84ff0506 0x1fe440284b3080a 0x354090839d02ba 0x200c20f881308ee) (w 0x1bfc01d843508fe 0xf24055434b882a 0x2ae23f88030696 0x48426785c71019)) (q (w 0x11ec2f0434b81aa 0x6f41e7849d0dfe 0x20142d5841f082a 0xd36405803b0ff2) (w 0xee41a685a10fe5 0x17e41ce85d50fae 0x11cc1288524869b 0x203418585890612))) (q (q (w 0x6f2128c0d50242 0x202c1dc87810b56 0x1f5c06a8375070e 0x202c1dc8724837b) (w 0xebc40485750b0a 0x9443fe81bd0b42 0x10d41a6873500de 0x133c05588010696)) (q (w 0x3543eb88130242 0x204c17e847f1006 0x14041a040ab8242 0xd9c19286a70d8e) (w 0x2014408870d076a 0x105437f87f9073a 0x1c4c655841f094e 0x106401d84351006)))) (q (q (q (w 0x186423f80d5165a 0x164c14141bd8156 0x187c4044251901a 0x6f42fc880b0f02) (w 0x1bbc20a86ff0dba 0x12ac3748251090e 0x1ff41e483250d4e 0x129c402871306b2)) (q (w 0x200c01d8435083e 0x3541ce80ab08fe 0x160c1d741bd8ff2 0x1cd403781bd0712) (w 0x20341ac87fd079a 0x1c4c20f88010936 0x200c090803b086a 0x1be05580d508fe))) (q (q (w 0x1bac39040ab8ffe 0x1bc09080ab0172 0x30e43fa81808157 0x11b405c8a3515e6) (w 0x11fc40181210156 0x87406a8333065a 0xc4c607406f80de 0x2a541298d9e8157)) (q (w 0x486160842081ab 0x3b42118891111e 0x108414e86c4837b 0x1dcc1ec84230ba6) (w 0x9463ac87630eea 0x173a141c49b0c89 0x104092429d82a2 0xbf6620885a8083)))))))) (q (q (q (q (q (q (w 0x1ca2184c6e10e81 0x2f4444f430b87b2 0xcb656784f2864b 0xd060a781530f4d) (w 0x2b221a5c2971261 0x12e44a9434d894a 0xed622a86e4870f 0x34c21dcc2570dbd)) (q (w 0xf3e0d686df07be 0x22b21eac5991159 0x6416c88a90b26 0x201c1e7826107aa) (w 0xf5601f82f71046 0x621efc2d71385 0xf442f344058b4a 0x10d415489d50a02))) (q (q (w 0x13a419885d30842 0x164c45483d50faa 0x6ac45685951342 0xcc62fc81ad034e) (w 0x19fc19883b90541 0x16544d081bb0a3a 0x201c0d681a70356 0x22b42cc8019007e)) (q (w 0x2e1c45a82b70663 0x363445683b107be 0x1e3c17a88228773 0x10d419a860f1282) (w 0xb6c1508cdf04ae 0x6ec290851b056e 0xf543ea851d0cfe 0x69c0d585951342)))) (q (q (q (w 0x22b42cc87e9035a 0xee43b4803f100e 0x1e8c160833087ab 0xec41dc876907aa) (w 0x22b4116803f100e 0xbdc01f83ce845b 0xee62cb88ac8663 0xa9439980ed12e5)) (q (w 0x69c0d682b705b6 0x8b444a88070356 0x2b1a1eac769007e 0x98441181550976) (w 0x14042e9827d0b72 0xfc40384150dfe 0x164c1dc8b611152 0x22541c387d5115a))) (q (q (w 0x6b40d581a7045a 0x95c0aa895c870f 0x146c1c38335079e 0x147433f81bb0a42) (w 0xe1e01f8019100e 0xf443c784a50a8d 0xf3c69887d505ea 0x6ac0d381ad0662)) (q (w 0xcc61dc885f007e 0xbdc3b486030de9 0x135c411843508aa 0x21cc1a4833b03ea) (w 0xcc427385010bc6 0x164c4548387110a 0xcdc0d581a7035a 0x22b424386ef0376))))) (q (q (q (q (w 0x8b444a8019100e 0x17e41dc885f007e 0x1e8c49083d4834f 0x6ec28e867f034e) (w 0x8b444a8019100e 0x98416c41a7807e 0x22942ca88ac8357 0x69e4568599034e)) (q (w 0x1dc2b5803f12b1 0x6b652280930052 0x7d40d685a11341 0xbbc246859d0dae) (w 0x6540cf81a114ea 0xa40498a45176a 0x106a0d6c0c90642 0xa3446a422d8822))) (q (q (w 0xccc2048072851b 0x8b621a822c80e7 0x140420a82611841 0xcc636b86990f4e) (w 0xcde1e187150731 0x13ec27c8a671729 0x3241908111121a 0x122419b4349834e)) (q (w 0xc411683c309ea 0x741a48003012e 0x16741e880e3131a 0xe141fa422d807e) (w 0x123c0be43378666 0x25c2ce83990693 0x3240888a03066e 0x2b1c1984385807e)))) (q (q (q (w 0x16845af85a512b2 0xc8415f838f091e 0x42c01f80c907a2 0x6c44f48d668663) (w 0x2a4c20a892b0e1a 0x2f2419a83a70ba2 0x256453a81990732 0xc840f08b5f0a16)) (q (w 0xfc11680c907a2 0xcc4212810b06ea 0x109421484d714c2 0xe621bac3850662) (w 0xdd4199838794c2 0xcc62ce83850662 0x67c53a81a10d29 0xc841c6839107da))) (q (q (w 0xcc407d80f70192 0xcdc1c34333834e 0xccc064833101f6 0x23ec11b8a42866f) (w 0x5f434180770f4e 0xaa40ca85a50032 0x1ef424780e30d6e 0x29d40d0819f045a)) (q (w 0x2ed436b851d0cde 0xcdc1c783330642 0x3ec00e80c901ee 0x29c4198c03f0662) (w 0x74587832c8667 0xfc1e880e30666 0x27ea199c1ad0662 0xcc41e1437584c2)))))) (q (q (q (q (q (w 0x72198c33302ea 0xcce19d8429065a 0xfc1e880e30662 0xfac20680728663) (w 0x23c0ba88830cf6 0x67c11687bd0662 0x32419081a114ea 0xcbc1fa4073834e)) (q (w 0x324214803106ba 0x2ed444186368063 0x1be4198832100e6 0x24fc047859d0b42) (w 0x8b41d880c90052 0xcdc01883c30126 0x5d40d640318b42 0x1cc19983c280e7))) (q (q (w 0x1ce01f83d101c6 0xc403983bf0691 0x1b5c0dd85e28063 0x2d9a039c9590d32) (w 0x69c5f141ad834e 0x14741088b6c845b 0x2eac40142118c72 0x94612881bd0076)) (q (w 0x24d2198c1a70671 0x69c52e4333834e 0xce60d38aae866f 0x32008c1a70021) (w 0x69c003400d834e 0xd260d3879e800f 0x1eb21aec1a71709 0x69c5f44385834e)))) (q (q (q (w 0xe360d38550870f 0x312a1c7c1a70c51 0x69c5c84391834e 0xee60d38cf68733) (w 0x11e21dfc1a71985 0x69c1a743c3834e 0xf3e0d38a66869f 0x1a521eac1a71931)) (q (w 0x69c53b43df834e 0xfb60d386be87d7 0x4b21fac1a70bdd 0x69c46c412d834e) (w 0x10360d38a008813 0x2f82212c1a71a4d 0x69c6324429834e 0x4760d3811c888b))) (q (q (w 0x3162236c1a7097d 0x165450c41a7834e 0x4ea237c019007e 0x4bc161413b81da) (w 0x11ee03b817d08f3 0x2264237847f93e2 0x166428e866f0032 0x122644d846f903e)) (q (w 0xbea247c5991135 0x3d45ff83b301e2 0x47c27783c90a72 0x14aa249c4f30d86) (w 0x16643ed81bb00d2 0xc6c18a8595108a 0xcc56e40699096 0x1a401f87f8862b))))) (q (q (q (q (w 0xc6e26d894e80d3 0x5da045c23f0115 0x85a0bbc1550216 0x42c1a9421786e2) (w 0x1bac40d8646847f 0x1276223841e86e3 0x233a255c213077d 0x222a259c10f0e26)) (q (w 0x18f225cc41f0946 0x20e03480850106 0xfc2128c551449 0xf441b944bb848a) (w 0x13435c44bf8ba2 0xc5c22483bb083a 0x352c3e1404d80d2 0x21d220ec18b0322))) (q (q (w 0xf3418444499212 0x1a4588430980be 0x132617b88ce898b 0x13360a78105071d) (w 0x17441d08403119d 0xfcc0a784950936 0x133c603836e899f 0x4c002848712ca)) (q (w 0x133e0a783f30016 0x1dbc21f83f30ee1 0xb044668879151a 0x5ec54680c70ede) (w 0x133c266814f119a 0x265a266cc25101a 0x140058013176a 0x178c14f8406899f)))) (q (q (w 0x135e2678ac689a7 0x230a277c0c9132d 0x53c2778a4705b2 0xfc40682610032) (w 0x13d62d28829099a 0x26427a800b09ad 0x135e0a784ef148e 0x105c0b7897901c1)) (w 0x3464e880d1052a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(12,1425454),(13,4612231017210325721143),(14,14362787926),(15,130868802688602808906743815),(18,14362001441),(19,7932933201199121899654),(21,9298172442926432616593),(24,14161666199),(25,995415378846400626),(26,132503701987442),(27,123707273224246),(28,986406525491798130),(29,12214255649),(31,183),(32,6789163011584847675527),(33,8302030246898272804978),(34,7822338328240803946633),(37,115456573587507),(38,17377065107396725235215872413134773559489896203139951542550534),(39,19109822912281631034617071769791774734),(43,986406528108871734),(47,76169927396920719559032864),(48,995414828553298071),(49,74961887160650264221007992),(50,916151800548483178192161366066),(51,103367622153040725921095702),(52,67),(53,96768634265739),(55,119309226369078),(56,123707272880182),(57,4746653354684074017435684610555951),(61,454635022720153215127120197213664087130129),(63,31737992514565309171515449),(65,14351922699557398528015),(69,6457139642003507781767),(76,13892968595),(82,9187559530827103928473),(83,8892019777293851410572),(85,1139547609956466832),(88,819735406262214710),(90,981886983818297482),(91,12618036865563303231567),(92,11745337483),(93,12550791307),(94,282280555386464868729455443995),(95,1585320401323098144),(96,8117522241875204046988),(104,66196437098682902515990675),(105,1099002568590942322),(106,6678423999797342773281),(107,614085967375191324306421792800),(109,13060808273374600577066),(110,8634044614227690414194),(115,8486466127797655748697),(117,8265123215508995792923),(122,1558296054712582170),(124,1974318),(126,8486470661086043594866),(128,6899902032168378056819),(131,12987052816778924843040),(132,45944568216195854193926161),(134,8486322008206566809616),(135,1080987070233772121),(141,9150566931048664883227),(142,101716369547403),(143,3514711),(144,4612231017210124361753),(145,977377886431486092),(147,68010047157495888950247560),(149,9187451444438664429682),(150,616563962963247941515067539570),(152,12987070831177367224352),(155,16617195862012035563948715911860674566),(157,11437526309087280939033),(163,990912325082046578),(164,136900942962833),(165,1017931725836279922),(171,9003069574291767058546),(176,1058466323049701515),(177,435785119409180182841259147286),(178,1058467423098429554),(180,129205167079563),(181,12618117929805699014681),(182,76473745623115283454853234),(184,67707778701016043375304728),(185,11585037213481465929757),(187,986406528444670087),(188,8264979098125117898785),(199,203417369329699),(201,1135043461982658740),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(205,4665206776114060220146751226658822),(206,118207567044691),(207,873793445264703622),(208,873797843311214726),(211,8302030249098034733250),(213,517972784979566639),(214,11275575435),(215,6862837357200896548879),(216,1139547609688113266),(218,2089335797133173826439968242941962),(219,13208413748962376736809),(222,623996741243946144036853047321),(224,9187491955392149520529),(225,9298140911124588765262),(226,62265066808017147323080719),(227,1080963976328306711),(228,1080990368231252039),(229,9187577556224219463794),(230,55919534564749182701256838),(231,123709487775768),(232,136128068501605072126751663333406916403206),(234,311),(235,1753174),(236,833262149740863630),(237,1117016417008943256),(238,75264118786712700272099528),(239,9298244509317503328425),(240,1008924524165546080),(244,9187559539076595622088),(251,846820506821127387566534443087),(253,12987070831177165439005),(255,1058448728716075162),(256,85219869155383),(257,12483674283),(258,1053937981860438154),(259,8633913997743332073614),(260,128654538793098),(262,1414190210337841178),(264,69520835506133846121111594),(267,65591752890985002965254282),(271,69518621698681120282239015),(273,1925166),(277,1080977169930641423),(278,123709488119965),(281,7600873793470283235361),(282,108208048306936699987476518),(285,968360241749172248),(287,118211392782471),(293,7896026205001734037643),(295,82471090085943),(296,5111781306087595994025131221123159),(302,517972784979550255),(303,1017933926738837618),(307,1008926727483826272),(308,1058448728984215667),(309,1540347076943732758),(310,10268778631),(311,52174227238944232049366363492227039238),(312,91282754872004453815599118),(313,1558296054712647706),(314,1139534415615557660),(315,102816350888050),(316,837769598330101906),(317,4243215040154100424746),(318,819754100241612915),(319,981902925864427635),(321,871584749212112526213223555104),(323,8670938104025920487558),(324,100954161410918086504693774),(325,9298276030114432434290),(326,9298276029016866521177),(327,1139547605325471858),(329,623997044287575771271648575603),(334,842273197621600371),(340,74961665921321318558793817),(341,15101255833),(342,8276094665860160089353458796740640),(343,878300894927724689),(344,64080595584950316809027729),(345,97863179329587),(346,1558296054712647754),(351,120410953375858),(353,58827831894042),(354,1878064270491967514),(355,32342566095827116572925966),(356,916148173254470455447329333298),(357,124258908258418),(358,16711491630),(362,136905640812658),(364,58827831918639),(369,579414578187675272741955616882),(371,1932160244524965910),(372,16174620825),(374,12550758542),(380,1892398),(381,1540279456911376406),(382,8265105228602035347534),(388,41875225637054517871645300465569751072),(389,103367400765086945107173401),(393,16980582641),(394,9187491978484712587378),(395,2028466290842674116885172300431366),(396,282280555275775397087943393298),(397,5111746643766533032005462230925468),(398,14497276099),(402,9298276029017134923869),(406,47834259308566),(408,116561924391106),(409,139103321997465),(410,134155586650226),(411,1013429227600052418),(412,1013429226861772953),(415,4243215057748501389391),(416,986390583378493498),(418,7896134300738774040720),(420,1121515618656944322),(421,1135041808755523740),(422,104576695600647841765367834),(423,69823546729544850863652978),(424,8670983144970533838963),(425,113809789468807),(426,8043748803866770071667),(428,13893025846),(429,131957167751312),(430,139104932864194),(432,14698127495),(436,1008892088639684641),(437,8080637777418975797363),(438,517967839459205205),(439,134154512908402),(440,1117010915625148536),(441,1099002567986659442),(442,111830250545370408382062647),(444,7158178972145177116786),(449,54408008319310177917214753),(450,98968060395688),(451,136901614207111),(453,1053963273782313099),(454,67707889489577873350295645),(455,986406526230118514),(456,123708749922457),(457,76171181910647716030152848),(458,995415378242396298),(459,8634062630277010899082),(460,136904298741917),(461,7140032177226632345236223594078240),(463,199018786078797),(464,139104933027954),(466,1693419988130136120),(468,12765561280205473407005),(474,123709488251033),(476,123708078530713),(477,1504245711217672206),(479,98967590625448),(480,1117024664017354841),(481,4766935777286371820168416515866738),(487,1013431426891710658),(490,8302030247998388715677),(491,1666451723256750181),(494,1932092624492707862),(495,8043744285425212391538),(496,120410819158130),(497,8486484144393913065499),(498,6862891436133170233377),(499,136905372311705),(500,118211795427475),(501,123709488201922),(502,8523418199580178825330),(503,66196621656182437750923407),(504,118211661160562),(505,120410684416114),(506,101716369547399),(507,134704335839346),(508,121510196109427),(509,208915598770268),(513,208915598835804),(514,1695790),(515,1540278906820018198),(516,11275575443),(517,1135041810433212531),(518,123709756555417),(519,4243165518152532975645),(520,343),(521,828755250638954631),(522,420),(525,1540279456911474710),(526,1612415116274950179),(527,53332488683552),(528,563016481593032760),(529,517963990832963606),(530,136904298946754),(531,986406529451376754),(532,139103322169538),(540,1966134),(544,132506721845357),(546,136904298823874),(548,8486511197880870289497),(551,968391028141899890),(552,76471199675182339708428321),(555,9187460451637516640371),(558,15436898419),(560,12766160267753147719706),(561,1017933926604423282),(562,9150269686871960772624),(564,8154429267762761384050),(565,118209782194321),(566,8338914727845095194738),(567,1085496168090648672),(568,76171477234211975232454808),(569,819754099772031030),(570,9150666008039900545056),(572,85219332284463),(573,58827831894031),(575,1360145915297783846),(576,30790016974870),(577,544983387359035417),(578,66528238829624),(579,416),(580,128657894359136),(581,9298276030116244635762),(582,837768498281513018),(583,15033819232),(584,13624361099),(585,16617317566374689351388726445239181338),(587,128655344099466),(590,544988887400054809),(591,53332421484570),(597,12080996520),(600,131953946165416),(601,623994323614113735211171405856),(604,8855418993431571333149),(605,623994625882484668109738598552),(607,1017911380173275219),(608,139102919409821),(609,9335133493865563725938),(610,2028456387322359838346022978994186),(612,16107659388),(614,131956093378674),(615,14698307731),(616,12349464721),(617,6936868843000473018281953585455155),(618,1135030266232520860),(619,131956093870227),(622,68727262158939),(623,7140032177226189398194071995605024),(624,1072112596985051201050039861270),(625,465523393786755840861655188370248951742470),(626,12765628834750780792858),(627,34760565381070958293868591),(629,13318999609771288756258),(633,428),(641,194620672491619),(642,194621209362531),(643,194621209395299),(644,1058472916428152946),(646,413),(648,100954161428869262558674958),(654,432),(655,424),(659,67707889381477186628796509),(660,108202698242195238399959087),(663,3800385095994014294027),(664,12618586319561517883414),(665,102814740168732),(666,11437373171306787553299),(667,7158178969948368552070),(668,50583642456090),(669,9150593984536695742522),(670,55616786497414924738887814),(671,9298239943588354654264),(675,481935743771099215),(676,1621361843598065704),(677,124259646742642),(678,12081045649),(679,563013732344275036),(681,940939013525403965817992208413),(683,1080992019110232232),(685,12349464745),(687,940939013525403961419945697309),(688,1058466322848080019),(692,139100435169308),(693,463901001343385614),(696,2008094739883495912427413026521098),(699,990912328974811250),(701,1053958323832209555),(702,32947139672586426409041964),(703,37480722140563735033741346),(704,1008905284121591904),(707,93699757690744714754973746),(709,47153494062834282639663137),(710,675603172198932567),(711,8634112156672665083962),(712,1135039063399170220),(724,12765583798203610259485),(725,8634112154473641828406),(727,950359589014364275),(728,5132063717807089358354240066732146),(730,9003029041347177382002),(733,1121520016770400371),(734,111829881547431942942285874),(735,91277847448039477437923375),(736,986399381619105906),(737,76473745650164368942637170),(741,1017933926738862194),(742,1121520564580032626),(743,6899902034917157068915),(746,15772074038),(747,13651153627726985224245),(748,414381198463688733),(750,14757935755252007075892),(751,13724936101522781667380),(753,517972787932479526),(754,8634004047191259602959),(756,1139547610090455154),(757,9298276030114096889970),(758,9335174029561080512725),(760,136903694917813),(761,1098984973653106802),(763,1135043461982617780),(765,3959767066),(767,8486470663288825004182),(768,9297807598024261525520),(770,11745435801),(771,76171477238713925323776114),(772,9187582063123052830896),(773,138555109695602),(774,13872496542762007986201),(775,563003285641076761),(778,1135044010798555251),(780,12214681654),(781,8338874179505261527154),(782,136905372663977),(784,1116995522328051832),(787,6567603902872359231514),(789,1135041810835865715),(791,1932087675817869326),(792,1080990366620311591),(793,47153715432770366409023521),(794,76473745650164369412464754),(795,8338910223695174844530),(797,206716307021912),(798,14351864145614343323654),(799,14698127502),(800,463901001410535438),(801,8634062628076712738963),(802,871584748658467005220858331168),(804,3449143),(805,106394622792095407274688544),(806,102266796662930),(807,3547451),(809,14315123789751604543522),(810,13892796561),(811,63225878470682),(814,3514649),(815,9298276037806315470904),(816,3187043),(817,15101255881),(818,11745312907),(819,66527433523256),(820,8855139800491848597592),(821,247607957310063220878708228110),(822,9335169526510470668403),(823,3547439),(825,108202661326189092844003375),(826,124255217016946),(828,76170591763440750052737057),(831,3547447),(832,107214867447922),(833,120409074057386),(834,118761685409906),(835,563012631691485213),(836,9187537010630480781426),(837,76171477058551796274004120),(838,80273610948709),(839,517964540790104090),(840,579422134970316159343226077299),(841,3285347),(843,14942313105852063088706),(844,1035908187906162790),(845,123314123386407213708361757),(847,747786514375157185341655736334),(848,8080376546100734115868),(849,3514703),(850,3187027),(853,1139547610090717298),(854,14698537099),(855,136903694655602),(856,463919145969901590),(857,136904768397426),(858,14698274955),(859,66194370657973198062354454),(861,16711876777),(862,981904029939548275),(864,8634112177563386011744),(865,3514715),(868,131951194357894),(871,9335034388280784339082),(872,3514721),(873,702641815480746012),(874,1116972981198831736),(875,1053922586415644778),(878,3449191),(881,1121520566325100658),(882,118761685926041),(883,539796265136745092988350955552),(885,14429692051),(886,70730425516595134570651674),(887,3416427),(888,3481963),(889,481917599077490714),(890,544999332492271641),(891,69823841890960828628648050),(892,15705358563),(893,74961555222845776997793906),(895,3449203),(896,623989789920668042692085776523),(897,846853145309220565352855535686),(899,16645005533),(901,3121529),(902,3449209),(903,14429937839),(904,4612167953620597448730),(905,563003285842886688),(908,70730241089747271422132338),(909,1228939),(910,118203473354823),(911,12765561280206010277917),(912,968354193495605302),(913,517946396499173398),(915,9150593986729276547159),(916,12618009843415447429145),(917,7261682063565781206096727329161263),(919,702645114417979425),(920,1414180314733232157),(925,8265109705263225643104),(926,67707889516590669651984416),(929,4243233054552609906714),(939,134698295296056),(944,995394484165582994),(952,7748434218219788238904),(955,856727048490526114721827512379),(957,1013429227600052344),(960,15503638582),(974,8486186868883812048920),(979,837749804301860922),(985,1414189110826254383),(987,68727597850716),(988,981864992377716826),(990,1008886590141939808),(991,103367400792108542871592982),(996,15101173917),(1002,1135006073687965820),(1006,6937153602761000305435512970862614),(1009,1008926723457204320),(1013,563003285909995552),(1017,927841585306451985),(1023,14429839495),(1037,14429593735),(1048,2028404386284037923462673126735878),(1052,14429667463),(1055,54408008319310178454085665),(1057,221199),(1079,465522895143708307142464802077541291606022),(1080,14429659163),(1089,7932780074412939157537),(1134,1117024664016846937),(1139,9298212975316300472413),(1140,3481959),(1142,5111746643766496111482519551737903),(1143,9150548933144977547322),(1145,1080983767806124125),(1147,13892788359),(1148,14429569159),(1149,11142315338119512449038),(1151,8301827559072893902988),(1153,1135043461982617785),(1155,16980386011),(1157,102816753590396),(1159,16711950489),(1160,14429659278),(1161,14429667481),(1163,13892968602),(1164,12618009843414642122777),(1165,1013428123927216264),(1167,7158097893059105800330),(1169,837765748294303802),(1170,37783396502000237560561704),(1171,3416379),(1173,1134987379708313724),(1174,837755852756664378),(1176,1135009373028253852),(1180,118211594494102),(1181,927840490560397390),(1182,3481903),(1183,8264798949191549976654),(1184,11437499272096421175334),(1185,29922832695026112912244742),(1187,138555110105300),(1188,120410617782426),(1189,118761685926023),(1191,8634067138824709456076),(1194,3449175),(1195,11745280135),(1196,819735405792378934),(1197,563003285641101341),(1199,8634062595088545005674),(1201,9150593984536427307062),(1202,3416445),(1204,113811198787734),(1206,13893066891),(1207,954862087452139666),(1208,6899902018972895789110),(1210,14315123807345938333762),(1211,10336018579),(1212,12550611091),(1215,102816283836555),(1216,120409073827982),(1218,1117016417008984216),(1219,102814740168794),(1221,14430003350),(1223,10335953035),(1228,3416411),(1230,1053962719596781674),(1231,810742502202146832),(1232,1035926881885814886),(1234,61661710828964941218791560),(1236,963870386151424146),(1239,8486484121853924925523),(1241,8486470663288824971407),(1243,927821796849270862),(1251,1135030266030686301),(1253,11437445227251558137903),(1254,8486484158686758821927),(1256,120960977617083),(1257,1135009373095297180),(1263,120410684416142),(1264,123708951314577),(1266,2170465435547780508135207559380998),(1268,13872496542762679066649),(1269,15772418144),(1270,3416435),(1271,76171476923427309207920729),(1273,55617118538808251510825103),(1274,76169484810177539709419654),(1276,94909310753744476157894682),(1277,13651153631026661179442),(1278,12765583798204147130397),(1279,1135039063399309484),(1281,963870386017198219),(1283,9150639005139001606187),(1284,8634085150470546735193),(1285,963870386017124486),(1289,13208332681418425950255),(1290,96217603448967),(1291,13892763783),(1292,8486511180284925698087),(1294,14161232019),(1295,1035926881617289318),(1296,109411771653779054783848495),(1297,11476877451),(1298,76171477058551796005568664),(1300,7896044216647773003834),(1301,1414193508872806426),(1304,1121522761589727334),(1306,11745304711),(1307,1414162722278776874),(1309,14698438810),(1313,16711549081),(1316,12550545547),(1317,1080987620191428728),(1319,14430101639),(1320,9150418326558371807384),(1325,120410952851598),(1330,4612095886679368613917),(1332,1085464278830612625),(1337,10537255051),(1338,873791246241448070),(1340,9187577558973267247304),(1341,11611021448),(1344,1035935120370294823),(1345,1695939),(1348,1507377),(1349,16711950551),(1350,14698094739),(1351,837748702038319162),(1352,12765664862997775466522),(1354,1482928),(1355,131953543463056),(1358,856730678146176996341057290266),(1359,12349415569),(1360,1121520016703504534),(1361,810742502202245148),(1362,1080966172868272179),(1365,8670992152169519997106),(1368,14497112150),(1369,1040449725517127830),(1370,12765709902292852490266),(1371,13892763793),(1372,873797845257437327),(1376,107212048482320),(1379,8633918497494601515146),(1380,12765664863547799822362),(1384,61661710828964941218824330),(1387,1950088878576943126),(1389,8633760840166997958711),(1394,118761685377159),(1398,1843289),(1399,1843293),(1400,1058469622188753101),(1406,103367622207080622914215958),(1407,9150404798711757217846),(1414,1135030265225281660),(1419,11745239063),(1420,1053937981860438159),(1423,9150620988537844391975),(1424,1558330689396105290),(1426,981886983818403975),(1433,1121520016971981005),(1435,995415378779332754),(1440,12618090910408166268950),(1443,1080965077316993168),(1444,1261591),(1445,1711436585662947419),(1447,136903694680181),(1451,118211594018951),(1452,131953945960582),(1455,968380584526274698),(1456,128657558978707),(1464,7379494858986439647366),(1465,13355924648406880313355),(1472,12618090910408166268998),(1475,16174743697),(1477,120410617757883),(1479,11812544665),(1482,981904030141407378),(1485,11342651537),(1486,100066833702966),(1488,16712081577),(1494,14698602643),(1495,8633733831765856927850),(1496,14429937811),(1498,873796744135131270),(1500,131955220938849),(1501,1135026963334570077),(1502,8486470663288824971398),(1507,1008891537675518010),(1508,981902926401323098),(1509,8633783371911648034922),(1513,6862891440531216744481),(1515,9150287705671201398812),(1519,282281160255261575416230772770),(1527,1053921484756230223),(1528,981897974974726161),(1530,1974499),(1533,96766755143815),(1535,2028466291749516073564784185065478),(1536,927825092631789585),(1537,6789199049178161004692),(1539,873796744336457862),(1540,7896026203352466604166),(1542,131956428365841),(1543,131956429406352),(1544,13208386729564038815782),(1545,1135028616763613340),(1547,1135030815786868892),(1548,16711549097),(1554,14698340499),(1555,13355929156955920621615),(1558,9150422813659485626426),(1563,1117015867252736089),(1567,247607957310063223079140941863),(1568,7896134288640320413774),(1571,13892821131),(1574,1121524962492252266),(1575,9298167934925336166493),(1576,1085467577835462710),(1578,15101288605),(1581,10268844167),(1583,1135020365459718241),(1584,927827294809759772),(1588,9298194954321929101383),(1592,12282208403),(1596,8043618171440365453455),(1599,11745280145),(1602,981886983818363026),(1605,1116991675178483832),(1608,13355924648408021327914),(1616,124806650757288),(1626,1121530463204958380),(1627,11437499272096421175318),(1631,810742502202212376),(1632,1053941280395296874),(1635,927840490828922958),(1636,8486430115490425069607),(1637,15975362285431414972430),(1641,13651108582381641228307),(1646,136904701575337),(1648,8634112112688173015079),(1649,747786514375139103323181146126),(1653,113812004118673),(1654,10537345171),(1655,11745312913),(1657,10537279627),(1664,7600869300870537027601),(1671,16980385949),(1687,108211921663782136048042022),(1691,9298140877039728304144),(1696,1121528813870317752),(1699,79723989368881),(1704,111829881506892948957519927),(1705,122407096840672632358789126),(1709,108203104088588605979025455),(1711,128651182932074),(1714,16980402344),(1718,777501306706093033125370069039),(1720,1080992565912002603),(1722,981883686357368922),(1723,131953476337832),(1726,9150422813660022513722),(1731,9298086840441269624910),(1733,1135039057962475613),(1735,16711491729),(1741,7600761203479598972961),(1743,1080949682677227553),(1748,131953476305053),(1751,584378731273512068515273982090),(1764,878300895263424657),(1766,14698029195),(1770,107213927809181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577435 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f403b8d470449 0x7ac10e8345008a 0x43c30740458d06 0x12f425a88cf1136) (w 0x147c49e80450ede 0x35dc03a81050f2a 0x34407982f105ea 0x274434189490426)) (q (w 0x53c26b800b0026 0x640ff8396808b 0x53c26b800b008a 0x116267814f143a) (w 0x102203ac3991199 0x38c24082b70ab6 0x2034130814f02f6 0x13340228829184a))) (q (q (w 0x2194184889a81a3 0x35dc180842510f2 0x23341888241047a 0x21e42408483056e) (w 0x5ec5d68cef01c6 0x1dbc26b814f0026 0x30944068261151a 0x34426680451052)) (q (w 0x60c677874881c3 0x53c068879501c2 0x5f2068ca8d0ede 0x166c1cb40e18136) (w 0x38c06482a70c62 0x135c0a7800b02f6 0x203413084150c92 0x13340228829184a)))) (q (q (q (w 0x1fa022c0d10032 0x1ac41528377086e 0x22ec31882890a52 0x13cc35188651156) (w 0x1054324851f11d2 0x226a03fc069101a 0x11424d88f309f2 0xdca068c977027e)) (q (w 0x19cc20184ff0ba2 0x31fc1998019119e 0x19840df8d2e82df 0x1d241e5897517fe) (w 0x131428488bb02de 0x13941be83771186 0x1c5c36188e901ea 0x1434279851f07a6))) (q (q (w 0xed443c840f0a72 0x1f2c059801310ca 0x4bc079888b1156 0x2d6441480cd0196) (w 0x4fc3ca8045000a 0x34401f880d12ee 0x16746b840d180d2 0x64414812f0bf6)) (q (w 0x2d64068816f8132 0x5ba068c977000a 0x5be4bb800516b2 0x10d41e082d70251) (w 0x6fc24984b8837f 0x222c45587cb0832 0x219444d8795025e 0xcec3518510837f))))) (q (q (q (q (w 0x3f4219850909e6 0x219402280cd1116 0x1dc0df88790cae 0x30c09780f302fe) (w 0x1140028b591052 0xfc4068977027e 0x2fa068c16f01a2 0x1e520b7c8f31b3e)) (q (w 0x193c13086eb0e62 0x114445880d0a3a 0x167406e41bf807e 0x7b40f9857081bb) (w 0xae42b582a70a56 0x161c03b8631057a 0x32c4b481810032 0x3443b780b304ae))) (q (q (w 0x10cc19d88bb0d0a 0x23a428e867f101a 0xfc455980dd0a3e 0x1bac0b74181837e) (w 0x1bd44668aa11136 0x1dbc0c0836f0ba2 0x2034342843501a2 0xfc406e850d0d96)) (q (w 0x20c206ec045037e 0x16fc03c807d0472 0x1d242ce88c304e2 0xa9415382bd156e) (w 0x22ec16e88ab0c62 0x60603480ed0532 0x1dbc0c080990031 0x19fc337887901a2)))) (q (q (q (w 0x168421c80dd0a3a 0xe0433080da81bb 0x8e446186531062 0x6e40d982250b36) (w 0x96461f86310376 0x1f2c65b82a3054a 0x19fc337880d1156 0x12ca06dc0690a3a)) (q (w 0x23341cc889b0312 0x1dc06d82c1060e 0x1d2404c817d0032 0x222c3b780130caa) (w 0x40c4068105008a 0x34406e80e3018a 0x226c087816e81b7 0x1dc33580188303))) (q (q (w 0x1e5409c80b50132 0xb74455800b01b6 0x374081880d01c6 0x26603480451116) (w 0x13146b8813d0bf5 0x24641e2859b07a6 0x1f2c44d807f0e52 0x219416e876f1156)) (q (w 0x21e40e384f3023e 0x17441b7407f8532 0xb0457e860d01b7 0x6403f8399119a) (w 0x33bc06480c700ee 0x2cc009817b02fa 0x1c2409f80990ede 0x222c279811f0a1a)))))) (q (q (q (q (q (w 0x1bac43c81c7008a 0x324203fc29901a2 0x25d40fc86610a0a 0x166c46183c7098a) (w 0x1ac419e81c907a6 0x1f2c5a082fb0836 0x13cc08f88651156 0x1a4445851f0de2)) (q (w 0x37421f807481bb 0x71c03f8749181a 0x2cc00986eb10f2 0x219402280d10ede) (w 0x203203ac2990132 0x27f203ac07518e2 0x226c0c0816f033a 0x197a03fc7951116))) (q (q (w 0xb0427c8033098e 0x2a8421a8337119a 0x4140bd80cd085e 0x264068876f0026) (w 0x40e01f880d008a 0x2343a48aed01b9 0x2d403b866b0032 0x2c0818879038e)) (q (w 0xb7406888ab0166 0x1d43ca81390132 0xfc40680451116 0x43c25c409980d2) (w 0x1b0c03f40dd9136 0x41428684f30d96 0x26444d8d9f01ba 0x34402280750f2a)))) (q (q (q (w 0x1d45d8882880eb 0xbd4479866880ff 0x11444d807f021e 0x1fe03a882901a2) (w 0x100a04cc1bb0275 0x233c0bd80c901b6 0x1d4414814d05ee 0x13cc38b811f0a62)) (q (w 0x233c43c84a50a1a 0x5ec17b8bb101c6 0x20a40a680451116 0x301c3ca807f00ea) (w 0x5340058013000a 0x20a417a80751052 0x1a44f2404580ea 0x6034800080eb))) (q (q (w 0x25d203fc0690d2d 0x1a431e40db80d2 0x40e03481b481bb 0x20c20cec0690af9) (w 0x1a461f41b580d2 0x7e6034869a837f 0xab20ffc0691aa5 0x1a40b1423980d2)) (q (w 0x13e034804e82c7 0x9ba120c0690cd5 0x19fc152406980d2 0x203400c86310a3a) (w 0x1abc66e84b084df 0x120214cc2c1119a 0x203414c8b591692 0xb045254299807e))))) (q (q (q (q (w 0x233c30784811136 0x5ec07182f7086a 0x1e54489876f0532 0xfc40682f516b2) (w 0x138214cc00304ae 0x18c428e82b71512 0x6401f880d04de 0x2d6414c897e84df)) (q (w 0x9ba14cc0450d92 0x38c5ac82990e1e 0x5ba137cb5902f6 0x1294264429991ba) (w 0x5fc5ab83d10a72 0xbd43ca810b025e 0xa8e13781551116 0x9be151883904dd))) (q (q (w 0x12e242804b0901 0x1932151c03f18a1 0xfc08042ad807e 0xaf601f8b9c8573) (w 0x1a2a19bc03f1415 0x68c158437d807e 0xe0601f8a248563 0x1d1c08685e30e89)) (q (w 0xf1e15f84948783 0x11b2204c0dd01b5 0x16cc1ee440f8296 0x3b437a848109e6) (w 0xdfc5b943dd8582 0x83610683fa86ff 0x105e3a281890ed5 0x2332084c1090029)))) (q (q (q (w 0x6241608465170e 0x79c2204495856e 0xc4454a82db07f6 0x1c5c1e6872d04a6) (w 0x1d8c250876f0a1a 0xfc3fd41e78eea 0x166c2d182088963 0x15ac03b82ec8413)) (q (w 0x64104869903d6 0x1b22176c1950962 0x125a176c2ed0b32 0x1a0224bc2ed0b3e) (w 0x9ec4ac44b1807e 0x125c00c84b1007e 0x6540f582ed0f4e 0xc5a104c2090d32))) (q (q (w 0x4bc2fd427b886e 0xd0c31784f285db 0x125e078886e886f 0xb860f5826105c1) (w 0x12c63b781c902d5 0x17aa259caa51019 0xbfc32684b997ea 0xe0225ec03f0dd6)) (q (w 0x12f439784c584a6 0x95c24a89ca897b 0xbd401a85eb0f22 0x165438786f90032) (w 0x19fc0c28593097a 0x125601f803b0a3a 0x13a45eb89c70cd1 0x33cc40d86c8897b))))))) (q (q (q (q (q (q (w 0x1ee2263c6eb1772 0x33cc40d892b0942 0x12f2264c6eb1a6e 0x12560c28495098e) (w 0x1264236805d0331 0x51431f836105ea 0x12665d682bf007e 0x1264397881b0d41)) (q (w 0x12560c28495175a 0x12f640d8bad0d41 0x5f400c812f02c5 0x321404385f301c6) (w 0x1e343c186d3055a 0x16c44d944c78efe 0x131c08283f1015e 0x93417b831103ca))) (q (q (w 0xc0437a883f0ba2 0x1e6440d8305097a 0x614274872f17ae 0xc1c24a803f0076) (w 0x111c37a4495892a 0x48225ec74d0c02 0x33cc1b8892b088e 0x1bac18384bd1036)) (q (w 0x12540c4803f0076 0x93e071824e897b 0x19fc17b877f196e 0xb04210851d0f36) (w 0x125425e8bd70f32 0x125601f803b030a 0x1e4433f81bb0549 0x169400c85a10a3a)))) (q (q (q (w 0x1e6455b82c101c6 0xfc01d81850e5e 0x1c8c02544bd892a 0x38c01884470582) (w 0x206c55b83710f4e 0xdc662386eb19d6 0xdc400a8883142d 0xec0c486eb188e)) (q (w 0xdc624a84bd007e 0xa9a095c44d0255 0x4561308941022a 0x20fa226c4d10031) (w 0x363c3bf82f305e2 0xc0c17a848c892b 0x363c0c2849505fe 0xbfc2a6449586e2))) (q (q (w 0x6cc10781b4897b 0xfec15282250372 0x19bc33f813d05be 0x147424082410e2e) (w 0x12643dc84c90a1a 0x12f418882b70e46 0x1dc00c83071256 0x5ec0be8cef01c6)) (q (w 0x206c3758cf30d1a 0xf4432b82ca836b 0x83e01f803b0a72 0x83c26483131aed) (w 0x6d409781450f72 0xc0c67983851942 0xfc01d82ff0dd6 0x12546c7881b0312))))) (q (q (q (q (w 0x9c53d420f86e2 0xc4403586d3020a 0x206c06a8aa3048e 0x83c0c283711b1e) (w 0x5fc5398882804f 0xc0c5d0899e80d7 0x1cbc17f874901ab 0x9e0c48371004e)) (q (w 0x83e33f81bb0229 0x1d7a1b8c3d10a71 0x5c439741e783ce 0x25c084417189d2) (w 0x1cb40358c01188e 0x9c0b886eb0476 0x1ae0e78764804f 0x122204bc6eb0e75))) (q (q (w 0x42617a802713d6 0x2ec45e3898f0f79 0x189a0b8c81b05ba 0x22043c584a50cae) (w 0x22820e7c81f01d6 0x91c2c081cf0602 0x15432680ad049a 0xec005808702fa)) (q (w 0x1d040b88267007e 0x1ac084878b0306 0xa3c2d8400b804e 0x33407e859b11da) (w 0x1d0c1438898815b 0x2340668019015a 0x1ef40bf817b156e 0x207c075800b03c2)))) (q (q (q (w 0x1d0440d826702e2 0xec084878b0306 0x2e013806b007e 0x16e406e85190ca5) (w 0x63413081ed03e6 0x20b4090882e815b 0x7cc4a180ac81d7 0x6e40d980eb03da)) (q (w 0x19bc37f8225044e 0x10541408033086a 0x4427c84fb0a3a 0xe0411b824d048e) (w 0x2cc0668aa10852 0x1dc04781750026 0x1472056c0b502b6 0x1b5c2cd8699041e))) (q (q (w 0xd040cc846d0e86 0x3ae097803b175a 0x174421a86f50ef5 0x195c021837309fa) (w 0xab4190831f13c2 0x8b43e4892d0332 0x4bc07580ad0dd6 0x9c035803f0076)) (q (w 0x13e2021c81b0016 0x3ae04780ad8066 0xc4411683031b91 0x4e415b86d305fe) (w 0x3ac13086570902 0x206c3d380e31792 0x114c2dd40eb820a 0x120415b82c10daa)))))) (q (q (q (q (q (w 0x1e9c075846d04c2 0x5f407181050332 0xfc01d804302f6 0x206c005802700d6) (w 0x3ae51d8b5e8087 0x3f60aa868302f6 0x40427d84530c15 0x2ec45af82f7007e)) (q (w 0x2ec410482ef02f6 0x166c0ee41099036 0x14e436a86d707a2 0x26dc25287b70e22) (w 0x24ac0158c17015a 0x82407e87b905ee 0x14cc0a1812f1762 0x2c021881b0212))) (q (q (w 0x10a402a87008087 0x3c6798dcd131e 0x1dfa021c00b0086 0x13ea084c7370306) (w 0x195c27c803300c2 0x1640a9817f0212 0xfc01d812f0282 0x2c021802700d6)) (q (w 0x2c23484f880c3 0x1840be805d0126 0x1194212873e8127 0x98432b84810272) (w 0x5740c181090126 0x9c035803f0076 0x5ec071800f0086 0x2d1a090c00b00c2)))) (q (q (q (w 0x114c35d87911a82 0xb0408a87990376 0x1474240867f056e 0xec10e810904c2) (w 0xf540604109807e 0x6ec45d40c18896 0x13ea0aec271022b 0x48404981090182)) (q (w 0x3c021802700d6 0x14c005817b01c6 0x1e52029c06102fa 0x165c030c7490306) (w 0x24e021802700d6 0x2d4019827f0135 0x24c27c84fb034e 0x14c021821d0016))) (q (q (w 0x1ce40c1878280a7 0x9c03580530127 0x108442a40538086 0x1dec160861b060e) (w 0xc84194831d086a 0x1ac01f803b0646 0x30600586eb004e 0x14e0058053045a)) (q (w 0x4263a781830f35 0x10c02982f500c1 0x3f2090c02700d6 0x3f60aa88390412) (w 0x16c02e82b908d1 0x5f427c80fd0d5a 0x42207ecbb102aa 0xcc24d82f50f6e))))) (q (q (q (q (w 0x3c4b6842909f2 0x20e407041cf81fa 0x77621a842081c3 0x26c0ba802d085a) (w 0x60c299402d843a 0xb40bf810b002a 0x3840a183f90212 0xec1608bb1043a)) (q (w 0x10a427c8033007e 0x165c07081430126 0x9c0358121039e 0x14c07e8043043a) (w 0x60c3a640158016 0x9c0358a8b0f32 0x8b400a800b0086 0x1dec558402d8016))) (q (q (w 0x5401683290087 0x10a00ac00b0832 0x24a016c3290832 0x2340e640438182) (w 0x82401f84d10486 0x10c00780130012 0x64387802700d6 0x16640304043802a)) (q (w 0x10c013806b045a 0x9e00580150032 0x10a44e982130399 0x1344121808d045a) (w 0x1c3c02180271036 0xfc00580150032 0xe040d181c08017 0x13441488243061a)))) (q (q (q (w 0x2b5c28e4015845a 0x10400340279432 0x1472020c0ff07ea 0x10e44c881f1996) (w 0x181424783070705 0x10418380de80a7 0x19d43644061800a 0x165c2ce85a10df2)) (q (w 0xc0402980610136 0x3ec22782ab060a 0x2c489891100b2 0xbdc32b87a680a7) (w 0x2e3c1698c0280c3 0x182049c0c30022 0x4bc488805911ee 0xc1c20940619226))) (q (q (w 0x18404d83f5000e 0x244402c80fb0126 0xfc01d83051226 0x14e029800b0602) (w 0x56c2c589070fc5 0xc1451a8093060e 0x16407d80530e1e 0x2c18089131222)) (q (w 0x195c12f86ce80a7 0x24c0cc87a704f2 0x14c40d82f7060a 0x3ec01f803b0602) (w 0x244c097891100b2 0xf4416540538016 0x1284030c1990a72 0x29d43de825f1aea)))))))) (q (q (q (q (q (q (q (w 0x24c0cc892b032e 0x206c489812f00b2 0x3ec488898b0556 0x67c09186848183) (w 0x16406082470432 0x244440d898b1226 0x65c2f540c181f6 0xbcc0ad40c38332)) (q (w 0x16401c80050606 0x102070c9111226 0x244c00280e112de 0x14f2002c0fb089e) (w 0xdc41b9404182ce 0x128402082d71206 0x1ef412f8d750706 0x664495819714ea))) (q (q (w 0x4bc48880590126 0x304155844f1226 0x14c00280fb1316 0x64c1b740c18016) (w 0xfc4065868508b6 0x16400280c1033e 0x262c02989131222 0x2dc2060c00b01f6)) (q (w 0x4a4092845904da 0x3ec4888a95052a 0x32e00582cf034a 0x33b418640c18182) (w 0x1640d18a751762 0x292070c9131222 0x1edc34c86210b2a 0x261c00c84a50c82)))) (q (q (q (w 0x244c369830d0e1e 0x59c4f940a59256 0x262c07080a50082 0x8dc488805900ee) (w 0x3ec18882150126 0xef41d740419226 0x168c091809a8127 0x86c10c80931366)) (q (w 0x444888059061e 0x304065804105a6 0x10cc217803f0076 0x24e44c583e90662) (w 0x3341da84d501f6 0x14c0058ced1226 0x1c2c1d24093975a 0x10bc3de84351696))) (q (q (w 0x1ef2052c0fb076a 0x1af41fc84f709ba 0x174c02c87b9014a 0x5540a289d2814b) (w 0x24ac36a819f014a 0xadc16b898b0126 0x244402c80fb0082 0x304029800b1226)) (q (w 0x106065803f0076 0x24e15b81dd15c9 0x4bc04986571059 0x115409340939262) (w 0x206c0298b0c814b 0x10401080a5142e 0x244c07d80cb1222 0x9fc48840a58016))))) (q (q (q (q (w 0x24c416b809281c3 0x24444898155028a 0x32c02080a501c2 0xec00580530182) (w 0x1af4219400b807e 0x8dc34f40418862 0x24e02286c880a7 0x182052c0eb0d05)) (q (w 0x5143dc812f055a 0x18640d8cf30dd6 0x182060c1a10185 0x51432b83070992) (w 0x256404e81b5025e 0x206c37587a708d6 0xbd404b806199e6 0x5ec0798bca812f))) (q (q (w 0x50409f86d6813b 0x2eba04ecc5b013a 0x2e1c46140cb8052 0x3ae2ca88c281c3) (w 0x218c07ec6b11172 0x13a4504813f0caa 0x202c005802501da 0x3fe04e876d007e)) (q (w 0x32e0bd80cb02f9 0x224054802302fd 0x3fc06581410dae 0x95c1ee87708153) (w 0xadc6268481118e 0x38401f880b01da 0x1ca41e880a900da 0x1db450484f3023e)))) (q (q (q (w 0x202c01284e9013a 0x230a036c00b007e 0xbfc1818cc105d2 0x1b43a381890eda) (w 0x47454f8cc080db 0x230a054c301060a 0x5f40bf8055014e 0x1db40c38747010e)) (q (w 0x1560368793030a 0x5ec431812f0925 0x15436b80f3156e 0x9445387c718b6) (w 0x2224005803f1016 0x1d1c0c2876d133a 0x13c40368793030e 0x25e452486d680ab))) (q (q (w 0x6741fd406d98b6 0x128c05488c9041a 0x222403688270272 0x3c443b40a7933a) (w 0x6418b82410dca 0x5fc63f886300ee 0x1b5c05980f3156e 0x127c1e883ff014e)) (q (w 0x1b0c49385a913fa 0x143427984870e2e 0x202c45387c706ca 0x4e421a8c5b007e) (w 0x2674444806d104e 0x128c20f809d0f26 0x2674444809d0f26 0xc14660406d80aa)))))) (q (q (q (q (q (w 0x1b5a04ec2e90602 0x2744738a8d0d5a 0xf3443188c311ee 0x1b43a38055083e) (w 0x1aec14b8cc080db 0x33436b40a78c26 0x854053405980b2 0x162053c2d71486)) (q (w 0x2444372891315ca 0x29c463843b10ee 0x6202cc06d086a 0x4bc35b406d8292) (w 0x2a62cc88c2814f 0x10ac15b833b0469 0x32e0718031054a 0x3f2070c5971185))) (q (q (w 0x13a443b8a0901da 0x1643b6803f1016 0xd3a07ec0e110c6 0x3fe1a4812d065e) (w 0xf343a3817712bd 0x2a407088630c86 0x8e46af410981fa 0x3a407281170002)) (q (w 0x14bc1308941054e 0x1be445c846d0376 0x202c02a88a70f8e 0x17e402c876d007e) (w 0x42441380fd10c6 0x147433f850d0d96 0x3ac054801901c2 0x10d430e88c281d7)))) (q (q (q (w 0x100a084c055083e 0x107c21a8d5f169e 0xb4417f87930946 0x222428687170bf2) (w 0x29a208bc05501d6 0x33043a381218492 0x128c08483cd1186 0x218c02c80eb1112)) (q (w 0x2fba075c11701c2 0x3f40758793012e 0x38627480e110c6 0x15418387131191) (w 0x1db407088c7088e 0x442075c79300b2 0x126c2e983c7028e 0x1b2c38480bf13d2))) (q (q (w 0x5ec18388c90a1a 0x3ac444814506c2 0x111c01f880b00aa 0x1643b680e1118e) (w 0x7cc17240eb8f26 0x417b8827026a 0xd9c0fc88c9124e 0x199c20f895b090e)) (q (w 0x6402a88a70f8e 0x231c22382c10152 0x39407480eb01c2 0x1643b6803f1016) (w 0x177c14284808153 0x199c1b3807f0e0a 0x231c05484470582 0x202c02c876d01c2))))) (q (q (q (q (w 0x12b425488a7007e 0x111c37a80eb095e 0x1643b680e1118e 0x111c20f803f1016) (w 0x1643b680e1118e 0x1274463407f80aa 0x15402c876d01c2 0x4640af8a2a81cb)) (q (w 0x19f433b865d124e 0xbdc41340e9996e 0x39425788c901d2 0x111c07580a900fe) (w 0x1db407088c70582 0x15401f880b00b2 0x1fe1a1844880b3 0x19cc15382570565))) (q (q (w 0xcfc40440a98376 0x12a070c7fd1002 0x1b8a072c4f305ce 0x1a9406d40e987c2) (w 0x129c1e480db8e06 0x105420f89550746 0x3f607686b081d7 0x1f72084c9c7083d)) (q (w 0x3b44aa81178846 0x1e42070c0e1082a 0x56403141238d62 0xb22031c6d503fa) (w 0x4a624389ed0966 0x4b60c6818b0451 0x1b6a09ac54710d1 0x22ca000c5070002)))) (q (q (q (w 0x14ec098413f8c76 0x41c4664141903e 0x52616f82a6828f 0x12d425b81a7069d) (w 0x57e376888082b3 0x59e0f885790ac9 0x5d63c883b90ed5 0x225a0bbc39f0afd)) (q (w 0x19c45d418382ea 0x218c2af87848313 0xafc59980fe831b 0x68e098888a81ff) (w 0x231a0d2c48f0031 0x249c0c641a795b6 0x10a0c6c9651332 0x1d6a021c8fb00aa))) (q (q (w 0x15444c41b587ba 0x7061e8804a80ab 0x20e7c0591131 0x102c53c40018322) (w 0xcbc2f8842f0bda 0x6ec0a4856a8323 0x32e06581908293 0x209440e87bf1031)) (q (w 0x20b20eec4110323 0x7860dd875b0276 0x7b625b8217079d 0x21aa0f8c2450701) (w 0xb6a0c6c859031a 0xc4426581df0522 0xee401f825309f2 0x94c41441df8732))))))) (q (q (q (q (q (q (w 0x15840bd41f38622 0x165c41441f9829e 0x83e13087b283fb 0x73c28e864f03fa) (w 0x7f62ce85a50032 0x85e130824f054d 0x50640e8141105d 0x5fc33a80310c35)) (q (w 0x1dc0ae421982fa 0x169400c85970432 0x1474337803f0df2 0xab20aec1fd0b3a) (w 0x33e2f486ab019e 0x287a0aec5a102b9 0x10d43c88ba10d5e 0x221c098855f1176))) (q (q (w 0x8620fec8251182 0x1be401f827100ee 0xf9c24642298032 0x4c421a8a290d5e) (w 0x4c65d0881d105e 0x8d628e866f08fd 0x8e60bd80e30d6d 0x8ee0ae85970871)) (q (w 0x85c2cf86310031 0xfc28e867f1052 0x93e0dd8216848b 0x2b92133c6990f4e) (w 0x206c0bf805f086a 0x303a136c3610216 0x164c12242819b9a 0x9fe13f88f8848b)))) (q (q (q (w 0x4140bd80cd1779 0x147433f827f04ce 0x273410b42858032 0x147433f803f103a) (w 0xa3e0dd83e2850f 0xa560bd89570681 0x137c1298c5b0701 0x68c467429786c2)) (q (w 0xace0a383250876 0x1b22122c59b0489 0x83c00c86b50ffe 0x73c28e864f1052) (w 0x80434842c9848a 0x20a42d386b5059f 0x8ec1228b610592 0x24e3ff80928593))) (q (q (w 0x6404982010cc9 0x14743278829041e 0xfc1648129039e 0x2d841674093848a) (w 0xbe2100c0190d6a 0x193c0e782c9841e 0x24c12288290a3a 0x248c3ff83408127)) (q (w 0x94c22042cf975a 0xf341d987370ac6 0x643958a130a82 0x105436e803f059e) (w 0x163c41284870dde 0xedc02985ac859f 0x643958a130a82 0xdec2b185750b32))))) (q (q (q (q (w 0x73c01f82cf103a 0x105436e851d0cde 0x206423784870dde 0x2072029c58f104a) (w 0xcfc00c80e3052a 0x75c29d84e700ce 0x2064412882d00a6 0x11bc279811f039e)) (q (w 0x14c10780f880a7 0x14e28e864f039e 0x2eb43d38dcd151d 0x13a033c81904da) (w 0x19c40e84a1076e 0x20bc2738a1303ae 0x1e9440c88250b1e 0x6418986dd1042))) (q (q (w 0x6410784150b32 0x193c029846f0b32 0x8ec2ca81cf0a3a 0x2192029c093048a) (w 0x2c5c60740678476 0x24e279811f0312 0x1334364803911f1 0xc1c64240398502)) (q (w 0xa62122c04501f6 0xe4122c245060e 0xa5627986d10476 0x3c4200852f0811) (w 0x2dc41483c501de 0x62420e88bb027e 0x1c2408f843b028e 0xf2420a86dd0a1a)))) (q (q (q (w 0x1e5205bc4f30da2 0x233c3438c0f00c2 0xa540c4c8291116 0x6405b81d70072) (w 0x19c029823b0b3e 0x15da033c89b119a 0xafc5d6856d0df6 0x306214ac03f08da)) (q (w 0xb3e0678d650b86 0x11b45d6826d0331 0xd8462d839284db 0xb4e16b8a8d136e) (w 0x3b46c381450d6d 0xb4c620875f083e 0xfc140826d03ae 0x1aec49d42818b3e))) (q (q (w 0x1a1c21a87850d5e 0x21ac14088590346 0xa0627986d11032 0x1dc359863f1261) (w 0xb5c29486410a82 0xb7e45d8a43046e 0x47c1a189190edd 0x75c16f88bb09e6)) (q (w 0x6420a86dd0072 0x19c16782810b3e 0xcb201cc23b00a6 0x14d400080f10152) (w 0x6ec1a186730a5e 0x1b7428e867f0aba 0x75c45d80a9882a 0xa0401c88290312)))))) (q (q (q (q (q (w 0xb3c2cf80190476 0x166c44d805300ce 0x21a40e181068073 0xe62c9803880cf) (w 0x3ec4a7849b0c95 0xafc37c83ed0dee 0x2dc00c418988da 0x8dc10840938126)) (q (w 0x219404988cc816f 0x3734364409383ae 0xa066078c5b0387 0x20a40e380a70585) (w 0x168c00c8281186e 0x1b440c481d70126 0x2d840e7803f09e6 0x24c182816c8127))) (q (q (w 0xc0411d8b61055a 0x912049c0530072 0x23ca053c4f30da2 0x29c0eb8147060e) (w 0x32d2053c4f30da2 0xe84167852d060a 0x24c05340cf819e 0x2fea049c053019e)) (q (w 0x24c44d403d807a 0x373407d82828127 0x9b437c83ed0716 0x13cc368846d057e) (w 0x362c1b086c8814f 0x75c0a38c0f1b9a 0x13cc3688b61014e 0xe4049823b007e)))) (q (q (q (w 0x1bdc18d40a780a6 0x126423682bf0df2 0x62095c03f0256 0x8dc117882911f6) (w 0x1dc0bd81111486 0xfc31f8361028a 0x1e520b6c51d0cde 0xa0408788cf12b6)) (q (w 0x4ac5b081cf02da 0x24c029823b014e 0x18460740a78072 0x4ae2438819031a) (w 0xdec46e88711569 0x4ac467888b0e26 0x1b0c36882b303ae 0x1e52095c1cf09e6))) (q (q (w 0x20a444588cf0abe 0x147432784f30d86 0x36a20b6c50d0e2e 0x5b417f8c0f1b1e) (w 0x8ec053812b039e 0x24e44d80930072 0x16643af80990031 0x21841808cc705d2)) (q (w 0x147433f81d710d2 0xc1437c803f08da 0x8d2053c3130b2a 0x5b600c812b8376) (w 0xc042cc848d1342 0x186a0c4c30505d2 0x62461b81f707a2 0x2d84279811f014e))))) (q (q (q (q (w 0x73c01f846d03ae 0x29e2ca86f90626 0xfc40c8cc90469 0x9166be873c845f) (w 0x91411a828f0585 0xc4c2cc83070032 0x73c05385950312 0xba417f82a8814f)) (q (w 0x5ec07181110d6e 0x91601f8303028a 0xa44136c19f0619 0x137c1298dcd0622) (w 0x75c11d8297048a 0x268403b82c6848b 0x32fa140c3030c7e 0xd2c16b83090242))) (q (q (w 0xb54394822f0502 0x166419a83d10032 0x75c1228ba10596 0x13cc12f811f0da2) (w 0x2d842ca82ad0df2 0x24c23780a7039e 0x48611d80530072 0x142cc800d0135)) (q (w 0xe6c174891105fe 0x2062002c30300c2 0x31e4488418d831a 0x13141cd425f9226) (w 0x107c21a868504be 0x13cc36880051776 0xaa437387d4800b 0xa0e18182e905fe)))) (q (q (q (w 0xb0c0fb847d1399 0x166400c8595046a 0x19c1418c37083e 0x13cc08f86d10282) (w 0x75c23781cf007e 0x1c9c2af879880cf 0x193c38b828d0876 0x143406b841f0d86)) (q (w 0x2eec0eb84f30a3a 0x29c0e7800500ce 0x340406a400588de 0x2e84181806105fe) (w 0x86c304833480c3 0xab437c830d0492 0x1abc34285951262 0x1845dd841f086a))) (q (q (w 0x5cc518879080c3 0x8d40dd81fc80cf 0x64098864f0e2e 0x147428686c30da2) (w 0x1654279859900c2 0x11bc0538121000a 0x8ec01c81cf0126 0xfc406803980a6)) (q (w 0x24e38980ea80c3 0x2b4206ac59300c1 0x94c6e680b1060e 0xc1401f83cd0e6a) (w 0x1ff44018b610cda 0x15a206bc03f0626 0x3ae400837b0b52 0x10e427986c301ae))))))))) (q (q (q (q (q (q (q (q (w 0x73c3fe88030fee 0xfc11d803901aa 0x99466986f281af 0xdfc11a825d0206) (w 0x20242d5801902ce 0xfc40285950b32 0x121c37784150dfe 0x1fdc06b881300c2)) (q (w 0xe406a81cf0ffa 0x36a030c03f0476 0xd0c08384a9095a 0xc1c0eb89630efa) (w 0x2024402847700ae 0x13cc36883c9023e 0x10e418988110b2a 0x3ac01f88030ffa))) (q (q (w 0x200c3fb84f30d86 0x35e01f81cf0ffa 0x10f41518a430eb1 0xd0c19a809305aa) (w 0xab412288090df2 0x15c5b081d70b2a 0x10e43fe8803100a 0x1b4403080d71026)) (q (w 0x8ec01c80d509e6 0x363c57f4093807e 0x4bc39a82bd02f6 0x157c55a83cd0efa) (w 0x24c400837b0e26 0x1434361864f0e2e 0x200c3fb84f30a3a 0x35c40981cf0ffa)))) (q (q (q (w 0xe411d80d500c2 0x2a0411a4039807e 0x1862d280190b42 0xc6a049c84d0071) (w 0x375206ac397028a 0x157c5d087830606 0x1c5c06a883b000a 0x147428686c30c9e)) (q (w 0x73c053885509e6 0x24c0ae80530b26 0x3c1948817107a 0x1601c83210656) (w 0x14e02f89ef0c89 0x24e3ba830b1121 0x17e02f830905f9 0x14a053c1f501f1))) (q (q (w 0x5aa029c4f30da2 0x205c19940d58686 0x6ec1f1865681af 0x167c00c80d7042e) (w 0x241c687851d0cfe 0x3ae426842881b7 0x219410b8c2d03ed 0xa1c1ec803f0376)) (q (w 0x147433f84f3023e 0x41e21f83dc8207 0x241c081876b117e 0x75c2cf859d0032) (w 0x13e206dc0db01d6 0x36c14a80eb82ca 0xfc34083328207 0x902090c00501b6))))) (q (q (q (q (w 0x14d40768001010a 0x20b43b9811b0a5e 0x14a433985150962 0x21942cf80190376) (w 0x105408f867f0dba 0x75c2ae84f30a3a 0x343c09088bb0263 0x36c081859d120e)) (q (w 0x338410b4103800a 0x1474327867f041e 0x640a0c8290243 0x18442441658b4a) (w 0x18b42da4061902e 0x130c03084f90852 0x59637c890702ca 0x9d20b3c4e51171))) (q (q (w 0x13e41bd849b0752 0x205c41d88331092 0x10a40944173864e 0x13cc361890702e6) (w 0x2b20b9c165007e 0x7f60b28173120e 0x8ee18286051aed 0x19bc11a85e504e1)) (q (w 0x35c08a82458a3a 0xcca06bc23b0032 0x35e06b8305055e 0x8ee463816b0ed9) (w 0x1d8c396807b0e3d 0x1d32124c7670ea2 0x101c459888f00f6 0x8ec12480ed02d6)))) (q (q (q (w 0xf8c0b3407b8686 0x3f465f4167910e 0x1ec27d82b1086a 0xd7c27c849b02ce) (w 0x354423407b8662 0x20a403d875d10a6 0x26144328305083a 0x7f40eb807b81ae)) (q (w 0x130c1808d0f120e 0x1b0c36e816502e6 0x13cc20a86a3023e 0x88a06ac0050206) (w 0x4c34080d784ce 0x19fc1ae8009001e 0x64207ec03f0a3a 0x75a081c75b01da))) (q (q (w 0xb442482610b7a 0xd7440b88471076 0x105437f80cf120e 0x1406a85f901fa) (w 0x3f633183c281ab 0x27ec1e88af107d5 0x640dd8b1f1182 0x20a413082170b3e)) (q (w 0x1bfc28e867f007e 0xe443b54191882a 0x85c0dd8b1f0906 0x167c00c882904c2) (w 0xfc0c881d706a2 0x35a0c8c51d0cfe 0x644004800f0026 0x233206bc51d0cfe)))))) (q (q (q (q (q (w 0x3c400f41918962 0x19cc32080010142 0x72411587490a5e 0x19fc0dd853510ca) (w 0x7e20a86dd0a3a 0x19cc35880f10001 0x219421a80a18a5e 0x640dd853509f6)) (q (w 0x19fc0eb855d0b3e 0x20a420a86dd0a3a 0x22ec2ce80d701fa 0x7f606a800501fb) (w 0x4c4a382ad0669 0x35c0fe83230656 0x1dba06bc00501aa 0x154c44741fd8132))) (q (q (w 0x20b2115c82d11aa 0x8ee10b82a50582 0x2c7c412801b1181 0x3ec035823b0376) (w 0xa14143871b01c6 0x13a401f859f0032 0x230200dc51d0cfe 0x209445f89af06ea)) (q (w 0x64127882881f7 0x6c0eb80fb0b3e 0x105437f851d0cfe 0x233a11dc0ad0037) (w 0xee444587950d0e 0x1e42124c8290036 0x35c124424f8d0e 0x9762ce800501aa)))) (q (q (q (w 0x92c27f85911b5d 0x7c09886730606 0x1b74414855d007e 0x75c4328985082a) (w 0x20c09e82408497 0x299406c865901ba 0x4640dc833d0336 0xf6c1e985db037e)) (q (w 0x120c160813b02d6 0x1dac0fb86f501da 0x22fc44388c101ce 0x219420e824b1146) (w 0x64101882904ba 0x6c11d81d70b3e 0x197408f867f0dba 0x1674279851d082a))) (q (q (w 0x35406b8005007e 0x15cc10d85908107 0x4c18f83290412 0x35e1918009001e) (w 0x230a041c0d50106 0x22ec06cc1bb046a 0x3762d280191052 0x19208cc1bb0489)) (q (w 0x1be4236882904c2 0x19601f84150dfe 0x75a09dc2430031 0x13cc08f80650322) (w 0x4a2032c40d01ba 0x2e43ca413d807e 0x222c46786c90abe 0x230c05cc0451052))))) (q (q (q (q (w 0x193c27986c3146a 0x66e28687170a3a 0x66c00c80d91051 0x14fa06cc8bb00ca) (w 0x1e5411582c115da 0x1b0c274806b045a 0x1c5c28e864f09e6 0x364032813d0a1a)) (q (w 0x19406e80ac80d7 0x3740c8406580d6 0x47c03281d701b2 0x20c426806589e6) (w 0x902035c0d5000a 0x64076812f0102 0x3660eb83450107 0x2d61cc808d0169))) (q (q (w 0x13e41d583a70ae5 0x75c08182e1088a 0x13cc08f890f1516 0x10942ce851d0c9e) (w 0xd2c30b40dd88ba 0x23fa081c46705ae 0x1acc1d683df048e 0xcc0f4855709b2)) (q (w 0xe6427c8d8f182e 0x2a4432413d921e 0x64414831503ae 0x10942ce80dd0b3e) (w 0x154c1cc879081bb 0x147432784f30d86 0x221c412850d0e2e 0x64606e88c1084a)))) (q (q (q (w 0x75c1a280830e89 0xc5409e859f0ed6 0x228c4308191121e 0x167421280dd104a) (w 0x85c414408381ae 0x19fc337822901af 0x1e4206ec5a50a3a 0x209445c88c10abe)) (q (w 0x6406e81bb139a 0x1b0c01f83990b4a 0x1c5c28e864f09e6 0x37621280830a1a) (w 0x2d463f80151405 0x3b40b14015807e 0x22240eb8139048e 0x229c3b687931982))) (q (q (w 0x48411a83150d66 0x20a400a80190376 0x363c60b85570206 0x37421280830732) (w 0x1e4c3988888802b 0xfc5458128816b 0xcda081c083084a 0x2e2094c17d164a)) (q (w 0xe644618129012a 0x40c18a81190032 0x1b0c00a890f1052 0x1c5c28e864f09e6) (w 0x37421280830a1a 0x1ac42680159176 0x1d6a035c00501aa 0x209c358818901da))))))) (q (q (q (q (q (q (w 0x2643b640b99032 0x4ac04e80d5918e 0x6428e867f0172 0x2bbc0b3409d8b32) (w 0x27441288611a1e 0x10d40eb84f30d86 0x13ec21489070b2e 0x37603580050b26)) (q (w 0x164c2cc816d1091 0x374081c817108e 0x164c03540dd80d6 0xb04053875a8233) (w 0x5fc07182a5034e 0x1a7c50380770442 0xe0426282370422 0x103425d8c550032))) (q (q (w 0x165c28e867f0cde 0x33437240a7807e 0x33612f891308aa 0x209c2728843058d) (w 0xf4c0ce4163903a 0x1c7c1fd820d06ee 0x1e4c44481390bb2 0x150c0b182351192)) (q (w 0x6ec06681d70a52 0x16640c680191ada 0x121c27c83b90936 0x147432784f30d86) (w 0x105436e850d0e2e 0x1a7a066c0a70b2e 0x6411b8121035e 0x6340f88381098a)))) (q (q (q (w 0x121c27c8033045a 0xfc2cb851d0cde 0x8d406a4033814e 0x147433f81bb03c2) (w 0xcc0eb80f901ab 0x166406c4033819a 0x44c0ef822d0e8a 0x221c2af81750f22)) (q (w 0x228c43088b91182 0x1c5c0538033104a 0x147428686c30c9e 0x1408c859709e6) (w 0x1ac08180dd00d6 0x3660b18824819b 0x1a4c20183d30bb9 0x2d4283871f04b2))) (q (q (w 0x19cc46487931112 0x3640b3812b0242 0x193c38b86dd031a 0x121c361801903ae) (w 0x2a2c28e850d082a 0x109424d84f30b32 0x164c1cc84f90b2e 0x40c05ac3130bf2)) (q (w 0x1ae002806b019a 0x20b2025c26b0095 0x3360eb88ef036a 0x26a04ac0950031) (w 0x874102409b843a 0x246048801881b3 0x62046c08d0031 0x8742d340dd8462))))) (q (q (q (q (w 0x44e11e80188207 0x2a5a08cc21d04a9 0x8742bd4121843a 0x5b610e8b4682cf) (w 0x620bac5cf0031 0x81c00c4191946a 0x6760e680188337 0x620d3c1d90031)) (q (w 0x31fc00c41af9572 0x6fe10e8b18836b 0x2b1a0e6c6650031 0x87417141d7843a) (w 0x77e677801883b3 0x190a0f0c9170031 0x285400c41e9843a 0x80e10e834483e3))) (q (q (w 0x62102c5370031 0x2ec00c42078e1e 0x83614e80188177 0x62045c08b0031) (w 0x18c00c421192ae 0x86e10e82d280c7 0x9200cc6b50031 0x27c11340258016)) (q (w 0x311c3d3421d8146 0x2e3c228422199da 0x61c3c842278602 0x3ea114c745060e) (w 0xda207dc2170376 0x85c00f422b860e 0x6ec28e88290cfe 0x2a3462d8698803f)))) (q (q (q (w 0xc1c3c8422d9b9a 0x8ee3b581850463 0xc141808b9b1aed 0x19fc0fe88cc847b) (w 0x8f400f41fd8a3a 0x22ec002802503fa 0x7e2ce855d0446 0x2a340fecc5b0d91)) (q (w 0x85c050423d9b9a 0x19fc36e88650a6a 0x6ec28e84151052 0x2c111823d186e) (w 0x16742ae8005004a 0x28645d859d181e 0x3c404281490481 0x14bc33985130002))) (q (q (w 0x6ec29a84150dba 0x3ec000c51d0cfe 0x105437f851d0cfe 0x20a44328223010b) (w 0x9400f80a10aba 0x164c45d859d000a 0x53c0a2826c803f 0x37340bf817b0112)) (q (w 0x216a050c253152a 0x14012881f0002 0x19fc06b82ce81f7 0x7c0dd83130a3a) (w 0x1e440c2876a81af 0x52644b8a31045a 0x7c002822301ae 0x2ae00f859d0156)))))) (q (q (q (q (q (w 0x2a5416882c50c69 0x209451889a107c6 0x121c1828d8f01ae 0x7c05582230626) (w 0x7c189859d181e 0x8cc49d8d9a8157 0x85c07d80010436 0x9428e867f1052)) (q (w 0x6ec0028d8f1b9a 0x5242ce855d0b26 0x1400f82230156 0x195a000c59306b6) (w 0x6e428186d903fe 0x35e10b8d510376 0x20bc07184a10b19 0xf640c780d703ba))) (q (q (w 0x1bfc28e867f050e 0xbfc49d40d7882a 0x216443586870f0a 0x221c518824e8293) (w 0x20a40a480a91182 0x363c2ae80d70b26 0x286410b80fa8153 0x157401f881f112e)) (q (w 0x88c2ce851d0cfe 0x3ee2c98c0e81af 0x88c2ce80d70152 0x9400f80ab0002) (w 0x3dc16d4001800a 0x11340ce817f034e 0x7e01f813b011a 0x2a540cd823d05b5)))) (q (q (q (w 0xfc09d808d089a 0x101407c8c0f01f2 0x80406740a98002 0x22a055c40501f2) (w 0x274c3198213005e 0x11340a7814502fe 0x6403681df011a 0x3e441480ab181e)) (q (w 0x10140d2800b0152 0x7a017c001000a 0x113454a819b0956 0x1014607813b011a) (w 0xe1a00fc00101f2 0x280c088815b0606 0x234226817f018a 0x2c01f806d03be))) (q (q (w 0xbc07c801f181e 0x86200fc005080a 0x1b6047802f807e 0x1b4045c5970281) (w 0x8b411d406d8df2 0xfc11a812b1432 0x14000801f039e 0x14ec05c8824811b)) (q (w 0x2c036808d1052 0x400f8005004a 0x286421d848480db 0xd2c15b82a5163e) (w 0x147433f803f0ba2 0x2360028025003e 0xab4046808b06e5 0x18fc0a780e30062))))) (q (q (q (q (w 0x1be40478655156e 0x22e000801f00da 0xfc41486310469 0x23600081cf003e) (w 0x193c273820f1049 0xab414540a98a3a 0x94c18880a916c2 0x1b4045822f011a)) (q (w 0x7c37c8005004a 0x8ea036c001039e 0x20a2045c18901aa 0x40e7801f0256) (w 0x2a3447b87a68157 0x2e635680d50256 0x105c54688f70d31 0x2e601286ad0172))) (q (q (w 0x3161e6812b0e6d 0xba43c882ff0501 0x3143a28417030e 0x122404680b9045e) (w 0x7c002802500da 0xba036c001039e 0x332017c08f0df2 0x193c10781410312)) (q (w 0xc1c1f240b98a3a 0xbc24482290256 0x40e7801f0172 0x8c2017c0050016) (w 0x273450c837b0b52 0xfc41482350256 0xbc11784871332 0x403681cf003e)))) (q (q (q (w 0xbc045846e805f 0x73c00f8005004a 0xb0c412402f8002 0x40e7801f0156) (w 0x22e32a812f0b2e 0x207441784a102c5 0x2ae24389990256 0x6cc64885791249)) (q (w 0x8d40fa8a2109ba 0x209445f88c1110e 0x8bc046846f0156 0x1b424386ef0116) (w 0x9400081cf003e 0x1cda017c02f000a 0x19bc0dd812b043a 0x27c671406d8a3a))) (q (q (w 0x1b441287450146 0xfc28e866f005e 0x40e7801f000a 0x33c1078828805f) (w 0x1b628e864f0626 0x1dfc47b81850eb5 0xb2a045c81f0682 0xc4156808b041e)) (q (w 0x195455b863f029e 0x147432786f9011e 0x1400081cf003e 0x1ca43ce832c8063) (w 0x2841e88a4301c6 0x2d8430d846f04a6 0x8bc05486810206 0x255437c803f0062)))))))) (q (q (q (q (q (w 0x7c017806d082a 0x140128001039e 0xa9415b81f28063 0x147433f81bb0256) (w 0x22e00081cf003e 0x19e4128067110d 0x38c0558ab71031 0x19c095808b103e)) (q (w 0x1b428e864f0062 0x40e7801f005e 0x290a018c005004a 0x209420b81f5016e) (w 0x19e01f822f018a 0x5e41f288f70441 0x33b4623869880db 0x105c0c388f70f22))) (q (q (w 0x1b411a812b021a 0xbc018848900ce 0x73c00f8005007e 0x7e2cd80018002) (w 0x1e9a017c2f90001 0x10f40de403198b6 0xd8402e87a680cf 0xc202ec4c10c7e)) (q (w 0x2a3402e83e51b9a 0x1b62ca88288063 0x428e864f041e 0x22e017801f039e) (w 0x207c02e803117a5 0xcd414d87568063 0x322c1548ca105b2 0xf453a405d8016)))) (q (q (q (w 0x3734182805d049a 0x4640a9891e807b 0x1dc10a817d02fe 0x226a02ec23711f6) (w 0xf4115805d044e 0x19bc0188235060e 0x73c5b082790a3a 0x1a042d08005005e)) (q (w 0x42ca8301007e 0x12a01ec08b003e 0xb0c16c811b053e 0x93461b8311056e) (w 0x255418283df1736 0xc1c6078235082a 0x1654180803d1052 0x73c012800b0b42))) (q (q (w 0x22c002802f003e 0x1b4000403d8002 0x30c5c781ac8097 0x44402182ff046e) (w 0x5141b0807702f6 0x1474337800b0c7e 0x16845b0802f007a 0x4340801f000a)) (q (w 0x1b6025808b007e 0x37340608c5b1b3d 0xf4036803f0d02 0x42d08b610b2a) (w 0x23600f80050116 0xdfc105851700d1 0x2e3c27f8ca1184e 0x1cbc090805d0bd6))))) (q (q (q (w 0x193c3378865011a 0x165424386ef0a3a 0x2d84156803f0d02 0x7d404580010b42) (w 0x12c11a81b30372 0x1400f81cf007a 0x165444d806d005e 0x33b40fe40698002)) (q (w 0x2c4d4406d99e6 0xfc046c4790117 0x73c025806d008a 0x1b60178005003e) (w 0x1654036815d181d 0x1ddc445406d8002 0x266400085a1031a 0x7c0e7804b090e))) (q (w 0x1a401e806d138e 0x22a01ec0010b2a 0x10c11b8b611486 0x51403b815d0096) (w 0x1474337803f0c7e 0x14017801f007a 0x87 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126458871103543),(2,123157785010208),(3,98967590600839),(5,1761313),(6,98967590600843),(8,98967590600851),(10,623997044287575776218242826295),(12,14697979950),(13,343045836792535509779543297358961736310839),(14,14362787926),(15,129207650172983),(18,704545),(19,569520124632220564321810636822),(21,9298172442926432616593),(22,123709488128120),(23,123157785010222),(24,76472823218360899953180705),(25,41875712501564385193251500112911065143),(26,132503701987442),(27,123707273224246),(28,123158322954272),(29,12214255649),(30,136354475753527),(31,183),(32,8043748798918967836787),(33,1008926725537767479),(34,1966227),(37,123157785034807),(38,17377065107396725235215872413134773559489896203139951542550534),(39,2332742054721878788405404268511246),(41,623996740801408969040743637024),(42,128657893703713),(43,986406528108871734),(44,15704342625),(46,411100980522695288775515069619107019579439),(47,41875225656876670220566574954529349664),(48,1053956125345923127),(49,614087780800692615215955509294),(50,5111781310923889784506926216200247),(51,623996741243946148984655372313),(53,126456319893536),(54,123157785845815),(55,119309226369078),(56,123707272880182),(57,4746653354684074017435684610555951),(58,264949393471234821048244518918),(61,9884466927004855226648844471749362021456307179629215566873696278265126967),(63,569520125813064405312535650375),(65,623997044287598296967239122999),(66,2810231493342570991444918528903525069681516591),(69,819739804778512417),(70,55011733260248408580808737),(72,9597706286),(73,6937208072120736654353789046415415),(74,9597673518),(75,123159732002961),(76,93696215596118192817561625),(77,7600707155339020124207),(78,344406966280499197356268775005465797648439),(82,66196621566119241565003914),(83,41875712501564385193251513857343963191),(86,1013429777355882610),(88,819735406262214710),(90,75264524637605816503320631),(93,12550496302),(94,282280555386464868729455443995),(95,1585320401323098144),(96,76171477094560799264915570),(97,623996740358795194363834056818),(101,32704556089745844000011707178544847631378790408230),(103,1139547611030044786),(104,16107380883),(105,1099002568590942322),(108,1053936882281431087),(109,5132063720527578348419020349136951),(110,11476787246),(112,569518312129322200471960215577),(114,36574212297355938035589142),(115,8486466127797655748697),(116,1121520566727778418),(117,1058469622121685106),(122,1558296054712582170),(124,1974318),(125,129207650336912),(126,41875712499088807346135656964839391287),(127,75264155680203047049904242),(128,6899902032168378056819),(129,1080992568866095151),(131,544998782669348889),(132,76170591758937147069628448),(135,1080987070233772121),(137,11879686190),(138,1080990358097485863),(139,846820508149536170096974290966),(142,101716369547403),(143,3514711),(144,131953543217199),(145,69518990408356776191950870),(147,68010047157495888950247560),(148,8043744288722673401998),(149,481941788937347119),(150,166029410197518),(152,22655951787956463539590265379634116818985311592503),(154,74961001415156162498355282),(155,16617195862012035563948715911860674566),(158,41875732781496899656032589544309268594),(159,206724829847640),(163,106394622792065170369339424),(165,1017931725836279922),(171,9003069574291767058546),(172,69823768112993932739625074),(174,123159195369527),(175,70730425570698803507068954),(176,1058466323049701515),(178,626470204061691474968755781687),(179,1053958323831988271),(180,129205167079563),(181,12618117929805699014681),(182,1080965076914143279),(183,106394327545113238833995864),(184,1008924526581522528),(185,626470204061691474967345913911),(186,6899902023371278147630),(187,7342539318598824096888852540882978),(192,106394327572168925619912856),(193,8486376028315639316504),(196,76473450457199002449174583),(199,203417369329699),(200,10268762158),(201,1135043461982658740),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(207,873793445264703622),(208,873797843311214726),(209,106394327545096192712704032),(210,15033172014),(213,517972784979566639),(215,873797843311255598),(216,1139547609688113266),(218,10067517486),(219,13208413748962376736809),(222,623996741243946144036853047321),(223,1053936882281472047),(224,36574212297353739012333590),(225,1080984316891242630),(226,62265066808017147323080719),(227,1080963976328306711),(228,1080990368231252039),(229,9187577556224219463794),(230,10335903790),(231,15705309290),(232,136128068501605072126751663333406916403206),(234,311),(235,8633918497493259206703),(236,579414578187585191953046585391),(237,1117016417008943256),(239,10335952942),(240,13892796462),(243,623996741244356023284352688152),(244,8634062628076712517679),(246,4564089396515685368082673561616522),(248,84672664100910),(251,846820506821127387566534443087),(252,129207314800787),(253,12987070831177165439005),(257,7896134289743523479599),(258,7158178967747667476526),(259,14429937710),(260,94018043199622),(262,842273195205484590),(263,11585073251074577981487),(264,10067435566),(271,69518621698681120282239015),(273,1925166),(282,58827831894054),(284,8080367511959618904096),(287,118211392782471),(288,30225322453890246868385806),(292,2810231495004450896114018691964618946670436407),(296,5111781306087595994025131221123159),(308,1058448728984215667),(311,131955825270898),(313,1558296054712647706),(315,102816350888050),(317,136129065503743931046655107892832507150342),(318,819754100241612915),(319,119861196939379),(324,100954161410918086504693774),(329,623997044287575771271648575603),(332,871584749913169902092168659041),(341,15101255833),(344,7822338328240804036753),(345,7140032177227444083076540836536352),(346,1558296054712647754),(348,842266599142604915),(351,120410953375858),(353,58827831894042),(355,32342566095827116572925966),(356,11585595673032620728375),(357,124258908258418),(358,16711491630),(372,16174620825),(374,10402357290),(380,1892398),(381,1540279456911376406),(394,9187491978484712587378),(396,282280555275775397087943393298),(406,47834259308566),(408,116561924391106),(409,139103321997465),(410,134155586650226),(411,117657945882758),(412,1013429226861772953),(415,4243215057748501389391),(422,104576695600647841765367834),(425,113809789468807),(426,8043748803866770071667),(428,13893025846),(430,139104932864194),(436,1008892088639684641),(437,8080637777418975797363),(438,517967839459205205),(439,134154512908402),(444,7158178972145177116786),(446,9298276008123864154264),(448,9298276008123595718808),(449,54408008319310177917214753),(451,136901614207111),(453,1053963273782313099),(454,67707889489577873350295645),(455,986406526230118514),(458,995415378242396298),(459,8634062630277010899082),(460,136904298741917),(477,1504245711217672206),(479,98967590625448),(480,579425458335449234233570484240),(483,990912328974418034),(491,1666451723256750181),(494,4464630028179209642009),(495,8043744285425212391538),(497,8486484144393913065499),(503,66196621656182437750923407),(505,120410684416114),(506,101716369547399),(507,134704335839346),(514,1695790),(518,123709756555417),(519,8338914727844826472562),(522,420),(525,1540279456911474710),(527,53332488683552),(529,517963990832963606),(530,136904298946754),(531,986406529451376754),(532,139103322169538),(539,463918595677175822),(540,1966134),(555,9187460451637516640371),(558,15436898419),(560,12766160267753147719706),(561,1017933926604423282),(568,76171477234211975232454808),(569,819754099772031030),(570,9150666008039900545056),(572,85219332284463),(573,58827831894031),(579,416),(581,9298276030116244635762),(584,13624361099),(587,3813563557017258452111071658619229807319375882),(590,544988887400054809),(604,9298276038360434098290),(607,1017911380173275219),(609,9335133493865563725938),(610,76171477306251973191991441),(617,6936868843000473018281953585455155),(622,68727262158939),(623,7140032177226189398194071995605024),(625,465523393786755840861655188370248951742470),(626,12765628834750780792858),(627,34760565381070958293868591),(629,13318999609771288756258),(633,428),(646,413),(654,432),(655,424),(659,67707889381477186628796509),(660,108202698242195238399959087),(665,102814740168732),(668,50583642456090),(675,481935743771099215),(676,1621361843598065704),(677,124259646742642),(679,563013732344275036),(687,940939013525403961419945697309),(693,463901001343385614),(709,47153494062834282639663137),(727,950359589014364275),(734,111829881547431942942285874),(736,986399381619105906),(741,1017933926738862194),(742,1121520564580032626),(746,15772074038),(747,13651153627726985224245),(753,517972787932479526),(763,1135043461982617780),(767,8486470663288825004182),(771,76171477238713925323776114),(775,563003285641076761),(778,1135044010798555251),(780,12214681654),(781,8338874179505261527154),(782,136905372663977),(784,1116995522328051832),(787,6567603902872359231514),(789,1135041810835865715),(792,1080990366620311591),(793,47153715432770366409023521),(795,8338910223695174844530),(800,463901001410535438),(804,3449143),(805,106394622792095407274688544),(807,3547451),(810,13892796561),(820,8855139800491848597592),(823,3547439),(828,76170591763440750052737057),(831,3547447),(832,107214867447922),(833,120409074057386),(835,563012631691485213),(836,9187537010630480781426),(839,517964540790104090),(840,579422134970316159343226077299),(844,1035908187906162790),(849,3514703),(853,1139547610090717298),(854,14698537099),(859,66194370657973198062354454),(861,16711876777),(864,8634112177563386011744),(865,3514715),(868,131951194357894),(872,3514721),(875,1053922586415644778),(878,3449191),(887,3416427),(890,544999332492271641),(892,15705358563),(895,3449203),(899,16645005533),(902,3449209),(904,4612167953620597448730),(905,563003285842886688),(908,70730241089747271422132338),(910,118203473354823),(912,968354193495605302),(915,9150593986729276547159),(919,702645114417979425),(944,995394484165582994),(960,15503638582),(987,68727597850716),(990,1008886590141939808),(991,103367400792108542871592982),(1002,1135006073687965820),(1013,563003285909995552),(1017,927841585306451985),(1037,14429593735),(1140,3481959),(1147,13892788359),(1149,11142315338119512449038),(1155,16980386011),(1157,102816753590396),(1159,16711950489),(1160,14429659278),(1161,14429667481),(1165,1013428123927216264),(1170,37783396502000237560561704),(1173,1134987379708313724),(1182,3481903),(1183,8264798949191549976654),(1189,118761685926023),(1194,3449175),(1196,819735405792378934),(1197,563003285641101341),(1206,13893066891),(1208,6899902018972895789110),(1212,12550611091),(1216,120409073827982),(1218,1117016417008984216),(1219,102814740168794),(1223,10335953035),(1228,3416411),(1234,61661710828964941218791560),(1243,927821796849270862),(1251,1135030266030686301),(1256,120960977617083),(1257,1135009373095297180),(1263,120410684416142),(1274,76169484810177539709419654),(1276,94909310753744476157894682),(1279,1135039063399309484),(1281,963870386017198219),(1291,13892763783),(1292,8486511180284925698087),(1296,109411771653779054783848495),(1297,11476877451),(1307,1414162722278776874),(1313,16711549081),(1319,14430101639),(1320,9150418326558371807384),(1325,120410952851598),(1338,873791246241448070),(1341,11611021448),(1345,1695939),(1349,16711950551),(1352,12765664862997775466522),(1358,856730678146176996341057290266),(1365,8670992152169519997106),(1371,13892763793),(1376,107212048482320),(1380,12765664863547799822362),(1399,1843293),(1406,103367622207080622914215958),(1424,1558330689396105290),(1435,995415378779332754),(1452,131953945960582),(1456,128657558978707),(1472,12618090910408166268998),(1475,16174743697),(1477,120410617757883),(1482,981904030141407378),(1485,11342651537),(1488,16712081577),(1496,14429937811),(1498,873796744135131270),(1507,1008891537675518010),(1519,282281160255261575416230772770),(1528,981897974974726161),(1540,7896026203352466604166),(1543,131956429406352),(1544,13208386729564038815782),(1545,1135028616763613340),(1547,1135030815786868892),(1548,16711549097),(1563,1117015867252736089),(1568,7896134288640320413774),(1575,9298167934925336166493),(1578,15101288605),(1581,10268844167),(1583,1135020365459718241),(1584,927827294809759772),(1588,9298194954321929101383),(1608,13355924648408021327914),(1635,927840490828922958),(1671,16980385949),(1709,108203104088588605979025455),(1722,981883686357368922),(1723,131953476337832),(1733,1135039057962475613),(1735,16711491729),(1741,7600761203479598972961),(1766,14698029195)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577435 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x33c1078b610061 0x193c0008595039e 0xbc00f803d0a3a 0x27d2018c15d000a) (w 0xfc6e6808d18b6 0x1cbc02e8a4280d3 0x226c28e866f00d2 0x20a4107868116c2)) (q (w 0xfc021815d0062 0x193c0008595039e 0xbc00f803d0a3a 0x11ec47d4031800a) (w 0x14743378a43046e 0xc4036804b0302 0xf42ca850d0d96 0x2c017801f039e))) (q (q (w 0x19a2000c001000a 0xec01c4005986e 0x601f80010ff6 0x16840b2401f920e) (w 0xbe000859d0b2e 0x42cb801500c9 0x1842ce802f0b42 0xccc000402f8b3a)) (q (w 0x1dc07682408063 0x228c1f1876b0073 0x20a401881310252 0x241c6878025005e) (w 0x4035800b01b6 0x3f4000403d8446 0x9240004043807a 0x12e017803d0086)))) (q (q (q (w 0x7dc16080ed0381 0x21445f80e70ed6 0x20a402588650446 0x13cc08f80430036) (w 0x42ae802f007e 0xf403580250016 0x20a00dc59b0b26 0x166c00080b506ba)) (q (w 0x6e2c9884d0036 0x130c4838d0f00f5 0x1a8c01781730602 0x1b7427986c3023e) (w 0x2c000801b082a 0xe201ec06b004a 0xc1c3b5812907c6 0x3e441288b90312))) (q (q (w 0x13ec21a813f013a 0x1c24017803d120e 0x2c000801b0a1a 0x1bd201cc06b004a) (w 0x60c2bc843f124a 0x157c5108c910366 0x221c46081f5046a 0x209445f88b910c2)) (q (w 0x194053803301f2 0x143438b802f09d2 0x147432784f30d86 0x400d84870dde) (w 0xce01c806b004a 0x211c09580f91099 0x6c01988171092 0x261415883de8067))))) (q (q (q (q (w 0xca01cc429060a 0xf7400e403d85f2 0xccc21484350eda 0xf410788c709f6) (w 0x6c01f851d0c9e 0x230a021c8290002 0xe4214820308f2 0xc042618d0f0062)) (q (w 0x20a400f804305f2 0xcc000801b005e 0xf200fc0330b2a 0x205c424861b041e) (w 0x7c19183210026 0xfc00d851d0c9e 0xbe410788c2803f 0x6c019851d0c9e))) (q (q (w 0x6c46140319052 0x10e20680008073 0x13e46e6807703d9 0x8dc090822509f6) (w 0x7d4021838106fa 0x19bc62a82f90072 0x4019801f0a3a 0x15e45ef40439052)) (q (w 0x28dc4458a211922 0x10d409f8865119e 0x193c286870909f6 0x7d424386ef0a3a) (w 0xe411a81b30316 0x20a40188043007a 0xcc2918001005e 0x1654019401f803e)))) (q (q (q (w 0x1654426401f803e 0xd7400fc033003e 0x109400f40318002 0x193c16440338002) (w 0x29ec4e9403d8a3a 0x19bc47d82370622 0x1dc044851d0092 0x6ac48783150252)) (q (w 0xe6417c8d8f1826 0xc400a802f09f2 0xcc4148001003e 0xbb410140438072) (w 0xf418a82f903ea 0xcc01c8043121e 0xbc01880151052 0x2d200ac01f0002))) (q (q (w 0x7c00080150b2a 0x3e200fc84d002b 0x7c2ca88470256 0x6c00a88171092) (w 0x6e01f8070802b 0x200200fc0150871 0x1c4000402f8d0e 0x7a018c03f002a)) (q (w 0x4e416140338b26 0x1fdc48380f91002 0x202c00080370efa 0x80a01cc015007e) (w 0x4bc2068057098a 0x3e42af89f91002 0x7c2cb80391026 0x1c5c361864f0036)))))) (q (q (q (q (q (w 0x202c28684f30a3a 0x1df43fd87f70066 0xfc00a8001006e 0x43fd835c8037) (w 0x7e00a803f0036 0xbc01f87fb0849 0x1fdc00f88130062 0xfc00a80370efa)) (q (w 0xa9a000c01b0002 0x152200ac0f10372 0x2cdc0d8401b89d6 0x2440bf401f972a) (w 0xc607f8314805f 0x1d7c3b187bf0ed5 0x13cc08f81168067 0x7e00f86aa806f))) (q (q (w 0x201cc2dd0001 0x16bc1cb403d85ea 0x417882ef02ea 0x12617880008087) (w 0x2025c3790001 0x544000405d82aa 0x196175800080c3 0x2034c1430001)) (q (w 0xbbc000406b829a 0x1c617b800080db 0x203dc2f30001 0x25e4000408384ee) (w 0x2364b88000810b 0x204ec9870001 0x59c000409f9556 0x28e2e080008143)))) (q (q (q (w 0x2053c9810001 0xae400040a98b9a 0xe601c8bc68157 0x205acbb10001) (w 0xdac00040b782c2 0x31631080008173 0x2066c5330001 0x75c00040cf96b2)) (q (w 0x35e0ec800081ab 0x206dc1690001 0x242c00040e793a2 0x3fe0f4800081fb) (w 0x201ac0350001 0x2e2c000410d84d2 0x4060808000822f 0x208cc14b0001))) (q (q (w 0x1a0c000411b82ae 0x4a610280008243 0x2095c2070001 0x83400040bb8176) (w 0x4e64b680008263 0x209dc26f0001 0x294000406380c6 0x60b88000814b)) (q (w 0x103c2e586070185 0x152c1c540c3857e 0x34c15f80c30bee 0x145c2a740c38b96) (w 0x3744ef40d38a32 0xe5c021869101bb 0x88c098805d080a 0x128c34741418256))))) (q (q (q (q (w 0x1c407c82b28287 0x51628686cb003a 0xf6426941498256 0x52e42d83430b7a) (w 0x200c44b88811132 0x10544aa86ff0292 0x504111801d080a 0x1a42c541498256)) (q (w 0x644042802f02f6 0xdc0f380e3036a 0x101400e803b00ce 0xf6409a40378256) (w 0xdc393843b09da 0x101402a801d00e2 0x50409582230292 0x225c0a58880806f))) (q (q (w 0x10544aa86ff006e 0x52402a803b080a 0x4ac00e81410446 0x30dc0f88062806f) (w 0x18e02e812b0876 0x29c01780950181 0xfcc03186b701c6 0x7423180710916)) (q (w 0x17411186f90256 0xe0a017c1a5006e 0x1ef453a819f007a 0xde5b08095035e) (w 0x640f081df02fa 0xbe02e8223005e 0x512031c4a309c9 0x19e0d2812b005e)))) (q (q (q (w 0x7840ef80f9181d 0x27438889b6826b 0x1ac030812f019a 0x64407c8004828b) (w 0x13cc3618a9d028a 0x1a44e3812f0256 0x4d4202822300aa 0xbe0338071005e)) (q (w 0x64401c81cd0f79 0x47c0b58765010a 0x101442d84f30686 0xec0178897113e) (w 0xfc095801d00ce 0x215c0318786805f 0x1e1202ac87710da 0xe5a031c8590286))) (q (q (w 0x10c098812901ba 0x10e202822300ba 0x482033c05d02f9 0xe5c02583f30252) (w 0x17402180670122 0x3102021c4050446 0x7419686b700fe 0xe5c05383d101c6)) (q (w 0x10c001809503e2 0x17409584050446 0x10f40704043834a 0x2b22019c03300cf) (w 0x1a4097809d0a4e 0xca03fc06b00c2 0x24610880e301ee 0x13cc361807f023e))))))) (q (q (q (q (q (q (w 0x740218135080a 0x316c39f40a78256 0x43a06ec3cd0ec6 0x12c20f8c0f18b6) (w 0x3e400f8637138e 0xbc11186f9014e 0x18403480430256 0x7e202813500d6)) (q (w 0x3bc1b2836d0099 0x1a8c36180f101da 0x13cc360832d0a8e 0x88c1ec833f1132) (w 0x22043dd88931006 0x10e44b885b0686 0xda00fc01f0349 0x7840ef817d0446))) (q (q (w 0xde00f805d0032 0xb3401e81130705 0x38c0198a430092 0x74021817b03be) (w 0x4ac279811f0bf2 0x24403f404d880a 0x13cc08f86c3009a 0x4ac00e85f90086)) (q (w 0xb341ef4043880a 0x88c37c807b0152 0x7c01b80430256 0x1b5a00fc03f005e) (w 0x5ec108814500d6 0x106c5c080e318d2 0x222c1ec84fb086a 0x7403880bb080a)))) (q (q (q (w 0x4ac11184f3023e 0xbe07c8141003e 0x5f45b080950d91 0x1014111805d0032) (w 0x4a4036401981f2 0x2540ed804b010a 0x2ec0be803d182e 0xbc00f812b00e2)) (q (w 0x11844db402f8032 0x7c0c8809d0dae 0xde0358061025e 0x4ac021c07108e1) (w 0x7c27986c3006e 0x1a420282230032 0x1ec0084019805e 0xbe03d8d76803f))) (q (q (w 0xba01bc0650c6d 0x6402482cd01f2 0xbe347809c8033 0x51a00cc03f0031) (w 0xbe400c404d9b16 0x1fe31586108033 0x24612d82bb0541 0x15ac0e981ef0035)) (q (w 0x24f4112401b8c82 0x1ec66340958a3e 0x16e41318074814f 0x15ac00d85d3036e) (w 0xd8c20a86ff0bae 0x23a46ad81bb0bc6 0x2bf43ba401b8a3e 0x40203ac89111aa))))) (q (q (q (q (w 0xa404d40bb832a 0x102077c17d02f6 0x6a406c411386ae 0x36606a810104fa) (w 0x68a044c08902f9 0x47c4068093021e 0x2262049c01d0da2 0x42c1aa412989ce)) (q (w 0x4c61f78a5a8257 0xad209aca230175 0xcfc1ec84a104f6 0x1d8c3ba80f10792) (w 0x1d4c3ac875f0ed6 0x1b0c08f80670066 0x4a444b403389e6 0x2ea078c85b1006))) (q (q (w 0x30dc12840bb821a 0x2ed406a4129803a 0x44a0a0c0190d5a 0x44e085806b00ba) (w 0x1a3c031843d01b9 0x1b0c0af80bf00aa 0x1a4202ac4f30da2 0x402031c0ff0172)) (q (w 0x11d444d405b80b6 0x12462780111b1e 0x303c01e817b0192 0x1ec042859300e2) (w 0x3205cc03f0176 0xc4205fc04900f6 0x37601f825314a2 0x2c4043821f0549)))) (q (q (q (w 0x5ec0be82b701c6 0x21e01f82530622 0x2d401f81350155 0x2c64c786c88157) (w 0x16540434101981e 0x4d600c851d0cfe 0x25640e282c70d31 0x2e8405f4143936e)) (q (w 0x50c078803d09be 0x1c408081350b2a 0x2ac00e850d0d96 0x2e40e78019007e) (w 0xf40508c4e817f 0x216c44083d90a8e 0xfc038801d039e 0xca050c01901fe))) (q (q (w 0xf5c05080930b2a 0x2fc059808501fe 0x7427984150dfe 0x6405c80ab00e2) (w 0x2240774033807e 0xe00c80330006 0x33c0a2859300b1 0x6840cf80710faa)) (q (w 0x1ac030803914ea 0x206c07d40338006 0x14e45f840598066 0x10bc19d83d10782) (w 0x57c3f584350082 0x16403889c7153a 0x42c27986c31036 0x4bc01f80190226)))))) (q (q (q (q (q (w 0xc02e806b00d2 0x12400340418066 0x316c60782e900f6 0x2204033876280b3) (w 0x166c02a40678d1e 0x744e3805900ce 0x1a4019804100e2 0xfc001812f00ba)) (q (w 0x65a019c59d0007 0x1ab40a080d50262 0xa4a020c23f0032 0x5bc21a88bb0196) (w 0x147433f84f30da2 0x226c22b84150dba 0x15601f880d0c62 0x1b4402a82991135))) (q (q (w 0x1684038804109e6 0xf401989130032 0x165c00140558006 0x1c7420f405580aa) (w 0xe429380730a72 0x1a4030812f013a 0x4ac2d0805d00d6 0x6402a805d0066)) (q (w 0x6202ac003007e 0x4e401f803301b2 0x165c02240338006 0x72019c0330006) (w 0x271c097803f005e 0x1c4019805d00d2 0x10f40fd402f80aa 0x220444887890ec6)))) (q (q (q (w 0x23dc286868f0d96 0x17403489c7005e 0x1c400e8033025e 0xe01f800300aa) (w 0x227c3cc860f0ee5 0x4a461b86790f6e 0x12462780111b1e 0xf407780850192)) (q (w 0x64086807b0176 0xa40058071007e 0xbe001817b02fa 0x3bc0248d8f003d) (w 0xfc0458a030252 0x7e0bd800b00e2 0x3cc019c05b01b1 0x640178063003e))) (q (q (w 0x5ec0be800b007e 0xf41b4401f8006 0xf42c5893e805f 0x4e432a802f01e6) (w 0x5f4014801f0762 0x1cfa00fc00302f6 0x943478789030e 0x1843198038805f)) (q (w 0x1d8a01cc06b00d2 0x1e24017818518b6 0x271c347809d1102 0x7c097805d00d2) (w 0xe001802500e2 0x41c447401f921e 0x2692017c8010ec6 0x363c188898503ca))))) (q (q (q (q (w 0x4401e810d049a 0x2ec05a807b0092 0xc0bd817d0052 0x8dc04a4045807e) (w 0x305c0ed80191832 0x7ac022820303f2 0x124038806d0022 0x2ec01e80b5018e)) (q (w 0x1dc01f801900f6 0xc0bd817d0052 0x5ec08280328023 0x4400c803f02fa) (w 0x280c06380d4808b 0x6400880450222 0x5ec0be8029007e 0x2ec01f80328023))) (q (q (w 0x5f40148011010a 0x4600c803f02f6 0x18436b81451255 0x164c4ff403380d6) (w 0x13e41df83950ae6 0x174030807b1b1e 0x117400180490022 0x2a2c19b40458b36)) (q (w 0x4403080190136 0x11603880450006 0x1e543b1834d0ee9 0x13ec00e843501c2) (w 0x13cc361803f1516 0x16603d800680ab 0x11402a805b9742 0x1a402e812f0b36)))) (q (q (q (w 0xc02480710022 0x1ec6c78006808b 0x185402c40638092 0x124034812f00aa) (w 0x17403880450066 0xcc02d80030022 0x1c40088049008a 0x68406e8d76808b)) (q (w 0x44035806114ea 0x1d202ac07b008a 0x206c0ed4059869a 0xc0388c1700aa) (w 0x114008806900ba 0xb6c2c9816c80ab 0x18400c8a750342 0x11401f801100d6))) (q (q (w 0x9fc0ed405580aa 0x7443af405b80ba 0x1bc0de84231702 0x63c24d84fd086a) (w 0xbc1ec8a910d1e 0x47c36186ff07ae 0xfc00e84f3082a 0x19e4c2833107fa)) (q (w 0x1c460b805b00a9 0x44034805d0006 0x4bc0334055808a 0x1140348003182e) (w 0x1c402a8033002e 0xcc13f801100ba 0x4402e807100aa 0x1eda00fc01f002f)))))))) (q (q (q (q (q (q (q (w 0x33449580c5094a 0x440358061013a 0xfd200fc01f00e2 0x117c06f812500f6) (w 0x3dc0bf8021024e 0x440358069003e 0x5e00180170092 0x1aea00fc0cf0021)) (q (w 0xc440f1804900fe 0x7c03d8387000e 0x1c400b85970092 0x1162cb80168043) (w 0x42c00e8059005d 0x285c08f86c301c6 0x1143ca801f09e6 0x4bc0388021007e))) (q (q (w 0x5c008805d00d2 0x246c347801c803f 0x13e460b80470ec2 0x24ac252803f0056) (w 0x2740668a750342 0x5c00f833311ee 0x18402e806900d6 0xe0018011025e)) (q (w 0x2dc08582090149 0x17415f80b5071e 0x109c24887188023 0x224604401780ba) (w 0xc0ac83c6803f 0x84c0df817c8043 0x262015c05d0242 0x1c4c445402f83aa)))) (q (q (q (w 0x116087889b119e 0x17401580830115 0x109409e402b8032 0x4841fb80e6808f) (w 0x15bc07481cb09b6 0x303a02ac56d0712 0x36c09081950112 0x15408b80a30d12)) (q (w 0x164c2ce803d00ba 0x15601f80710006 0x1662ce80110629 0x16e001801101d5) (w 0x80c383811b003d 0x6402e84f90b3a 0x11c400fc003007e 0xc2c9813a80cf))) (q (q (w 0x1246c783de80df 0x154607807380f6 0xc2ce859300de 0x192c0008c0e80ab) (w 0x167428686cb138e 0xf400880710b26 0x227a000c0550006 0x463b28897005e)) (q (w 0x17401f82390039 0x166c017c0110212 0x4038801d186e 0xf401f801900aa) (w 0xc2ca813a8003 0x17c03181c280df 0x226c01f801d00e2 0x16842ca803d01fe))))) (q (q (q (q (w 0x11400c800100de 0x1d62ca806f00e2 0xc02e8041002d 0x10640d8086802f) (w 0x1c4422181330631 0xf1439f872d0a8e 0x29c03fc365079a 0x10462f8c6101a6)) (q (w 0x107c32484350c3a 0x106405481cf082a 0x1c400b89c70232 0xc081803d0df2) (w 0x21e000801900ea 0x34c03f827310b1 0x252c54e8c6107a2 0xcc4cc84351036))) (q (q (w 0x4bc20c8487083e 0x271c0e7808700ff 0xf40008071002e 0x95c01340878006) (w 0xf442ff82cb01c6 0x22040af8547025e 0x73c01f808710b6 0x1c400b89c70032)) (q (w 0xf400080750df2 0x165c09d40178006 0x5e0018017004f 0x225c42d8081058d) (w 0x35a02fc05f0e82 0x1ec6c78033001a 0xf400c805f00c6 0x437c80a9039e)))) (q (q (q (w 0x5c00e80710006 0xa9a019c075007e 0xd4c12b80e3022a 0x17435680d701aa) (w 0x403a84150c92 0xc01985970032 0x1c40198597008a 0xc09d4017802e)) (q (w 0xc03880c28067 0xb041504045807e 0x17e3b28a19113e 0x17c029807f0081) (w 0x1c425c89c704ae 0xfc0198035008a 0x73c20a8649007a 0x1bc37c81190032))) (q (q (w 0x9c0018001002e 0xb0407240018006 0x2334026876501da 0xf42ca850d0d96) (w 0xfc00e80710006 0xbc00b8001186e 0x4038801d186e 0xf401f8019002e)) (q (w 0x129403286268003 0x13ec21a82fb18d2 0x4bc02e87951116 0x105410181c712aa) (w 0x164038801d008e 0x642cd859d0b26 0x5e001803d007e 0x9e00185a10061)))))) (q (q (q (q (q (w 0x5f4501802901ad 0xfc001801902f6 0x2a74313888a8053 0xa4097806515de) (w 0x1c42438999084a 0xc2ca85a1004e 0x1ac01b4027802e 0x1be4545802900ba)) (q (w 0x5e0018017004e 0x1684056805d0041 0x11405640218006 0x302013c6f90006) (w 0x9c09c8429149e 0xc05a802100b6 0x9340574021802e 0xa402e8470804f))) (q (q (w 0x1c401e8066805f 0xbc018c0170042 0x5c0108071007a 0x1e02000c001002f) (w 0x42ea4021807e 0x363c239402f807e 0x1fca019c03f00f6 0xcc39a813b0b2e)) (q (w 0xfc00188030152 0xdc24e8810806f 0x128c010802f0df2 0x1df43ac80571002) (w 0xfc4018003007a 0x10f44ad40218002 0x84038801d1026 0x43be87591006)))) (q (q (q (w 0x2b2010c03f007a 0x842d0802f80ae 0xde000803f0006 0x4bc02e87111001) (w 0xdc03880291026 0x166c2d0880b0ffa 0xfc01e80010efa 0xc000802e806f)) (q (w 0x232017c03f0042 0x2d401783b1149e 0x1862017c001007e 0x17421b880106f6) (w 0xcc39a82030102 0xdc40480190092 0xfc3fe802f003a 0x7c01440338002))) (q (q (w 0xf4019804300ba 0xd6200fc02f0042 0x600f803f0002 0x20c064809f0595) (w 0x7e02e808b02f6 0x226c00589c70009 0x400f803d00e2 0x164c02a8003007e)) (q (w 0xc01540058062 0x160028001007e 0x2c01e85950301 0x4002850d0d96) (w 0x1c0118026803f 0x23c32a80390092 0x401e8369156e 0x3b40c281228043))))) (q (q (q (q (w 0x440108d9b03ce 0x6403d8073186e 0xec012800b00e2 0xda400f8005007e) (w 0x5c0008003007a 0x12c0cc86368003 0x316c06780b0800b 0x174002400b81a2)) (q (w 0x2002c00300c2 0x32005cc0f0016 0x12c09040118092 0x3dc0428003032a) (w 0x5e000805d02f6 0x51406b40118022 0x164c08e80fd039e 0xc00c8c5b170e))) (q (q (w 0x7e000800b00f6 0x18401a80070135 0xc00c89131222 0x86000807b05d2) (w 0x84001804907bd 0xba403d8011003e 0x1372005c0010016 0xe340978539097e)) (q (w 0x1ef400b806d1aea 0x29d40cc81a11256 0x4e4025819f032a 0x2c01e88f7010a) (w 0x2e000800300e2 0x46005840d0001 0x2e6c03d82ab07bd 0xc000800b0092)))) (q (q (q (w 0x7e3a480178022 0x129427281370a8d 0x1e5446188650796 0x543e5888b119e) (w 0xdbc12b801f0872 0x13cc361801d0b36 0x1240c9851d0cfe 0x10d409f8085172a)) (q (w 0xfc00c84150e1a 0x13ec19c839d121e 0xf400882ab00e2 0x5600580010006) (w 0xbec0288543092d 0x219414485290ad6 0x1a8c09688bb0392 0x4fc36e84f3023e))) (q (q (w 0xe7420a870d086a 0x4444584fb0672 0x74466851d0cde 0x243c00a803f0556) (w 0x8600c80010016 0x21843d780e309c5 0x20403e807902fe 0x13cc08f801d00ee)) (q (w 0x10543868435027e 0x222c27d8339073a 0xfc1558011002a 0x64000800b121e) (w 0x844064011803e 0x3ba008c03f0022 0x1ec0068007000a 0x12400c801105d2))))))) (q (q (q (q (w 0x2c00b82ab010a 0x1c1c19a40058002 0x23dc09c804b0332 0x214487800509f2) (w 0x600180010016 0xc8400040038012 0x1e0078000800b 0x2004c0130001)) (q (w 0x1ea4000400b863e 0x3e4208000801b 0x1c00480030d91 0x3d405e841e8023) (w 0x211c293804f0a8e 0x9441b8595012e 0x2b041e283c90d86 0x20ec1bd84f3079a))) (q (q (w 0x442c98849022e 0x34007883d1066 0x40048003000e 0x211a009c00b000a) (w 0x4c00ac4370b2a 0x20cc08b883b06f6 0x1400885931092 0x1392009c00b0002)) (q (w 0x5f409780690a4e 0x45c41d801300ee 0x164c42484f30d86 0xc00388330022) (w 0x2c00280010012 0x6c0bb85628027 0x304428080910a8a 0x105436e851d0cfe)))) (q (q (q (w 0x4c01684870dde 0x20ec1bd83bb068e 0x20cc27986a3022e 0x211c2b581ef0376) (w 0x164c42487210b2a 0x4007800d0022 0x140018009000e 0x45c00980ad0016)) (q (w 0x20da001c00b000a 0x20ec1bd8003002a 0x20cc2c98849022e 0x2c00280010022) (w 0x5f424d8b208007 0x4c001807709f2 0x20ec1bd84f30d86 0x164c4248833022e))) (w 0x2c00280010022 0x4541801101f2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h31 h40 h55 h56 h59 h61 h79 h80 h94 h95 h96 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577435 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4040,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1069,(R u34 Z2122 34),(R Z3092 u59 59)⟩,⟨⟨Z310,Z4124,Z310,Z310⟩,Z1288,(R Z2297 u61 61),Z3589⟩,⟨Z548,(R u96 (R u94 Z1539 94) 96),Z2499,Z3840⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1872,Z2781,Z3947⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4057,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1141,(R Z2196 u59 59),(R Z3198 u61 61)⟩,⟨⟨(R u40 Z372 40),Z4140,(R u40 Z372 40),(R u40 Z372 40)⟩,(R (R Z1363 u31 31) u59 59),Z2332,Z3684⟩,⟨Z601,(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨(R u82 Z903 82),(R u34 Z1911 34),(R u127 (R u119 Z2849 119) 127),Z3983⟩⟩,⟨⟨⟨Z175,Z4089,Z175,Z175⟩,(R u96 Z1213 96),Z2235,Z3325⟩,⟨⟨(R u65 Z434 65),Z4157,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1404,Z2365,Z3738⟩,⟨(R u79 Z646 79),Z1754,Z2647,Z3909⟩,⟨Z948,(R u119 Z2003 119),Z2948,Z4004⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4108,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1248,Z2265,Z3488⟩,⟨(R Z511 u66 66),(R (R (R Z1469 u30 30) u31 31) u61 61),(R u63 Z2390 63),Z3791⟩,⟨(R Z694 u30 30),(R u40 (R u34 Z1800 34) 40),Z2719,Z3929⟩,⟨(R u82 Z1008 82),Z2088,Z2991,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4044,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1075,(R u98 Z2148 98),Z3112⟩,⟨⟨(R u79 Z331 79),Z4128,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u82 Z1316 82),Z2307,Z3595⟩,⟨(R u79 Z555 79),(R u94 Z1545 94),Z2525,Z3858⟩,⟨Z795,Z1886,Z2793,Z3951⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4061 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1155 u31 31) u55 55),Z2211,Z3220⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4144,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,Z1370,Z2342,Z3704⟩,⟨(R Z614 u80 80),(R u98 Z1731 98),(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),(R u119 Z2886 119),Z3990⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4094,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u96 Z1223 96),Z2249,Z3333⟩,⟨⟨(R u65 Z447 65),Z4161,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1426 96),Z2370,Z3756⟩,⟨Z653,Z1766,(R Z2673 u56 56),(R Z3914 u56 56)⟩,⟨Z963,(R u40 Z2016 40),(R (R Z2961 u123 123) u125 125),Z4008⟩⟩,⟨⟨⟨Z275,Z4112,Z275,Z275⟩,Z1260,Z2269,Z3539⟩,⟨Z520,(R u94 Z1478 94),Z2435,Z3799⟩,⟨Z704,(R u34 Z1813 34),(R (R Z2726 u55 55) u61 61),Z3933⟩,⟨(R u82 Z1012 82),Z2094,Z2997,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),(R u98 Z2157 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u79 Z340 79),Z4132,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u94 (R u82 Z1325 82) 94),(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨Z562,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2541,Z3863⟩,⟨(R u18 (R u1 Z840 1) 18),Z1894,Z2805,Z3955⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4079,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u119 Z1171 119),(R (R Z2221 u111 111) u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4148,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R (R Z1390 u95 95) u123 123),Z2349,Z3719⟩,⟨Z624,(R u98 Z1737 98),Z2624,Z3899⟩,⟨Z917,Z1958,Z2920,Z3994⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4098,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1227,Z2254,Z3341⟩,⟨⟨Z455,Z4165,Z455,Z455⟩,(R u96 Z1433 96),Z2376,Z3762⟩,⟨(R u79 Z658 79),Z1781,Z2690,Z3918⟩,⟨(R u18 Z974 18),Z2064,Z2965,Z4012⟩⟩,⟨⟨⟨Z289,Z4116,Z289,Z289⟩,Z1268,Z2273,Z3553⟩,⟨Z532,(R u96 (R u94 Z1527 94) 96),(R u40 Z2453 40),Z3806⟩,⟨(R u94 Z717 94),(R u98 Z1840 98),Z2745,Z3937⟩,⟨Z1032,Z2106,Z3007,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4053,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u94 (R u82 Z1119 82) 94),Z2170,Z3177⟩,⟨⟨(R u79 Z346 79),Z4136,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1341,(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨Z588,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3874⟩,⟨(R u82 (R u65 Z866 65) 82),Z1903,(R u127 (R u119 Z2841 119) 127),Z3959⟩⟩,⟨⟨⟨Z159,Z4083,Z159,Z159⟩,Z1185,Z2228,(R u63 Z3267 63)⟩,⟨⟨(R u1 Z421 1),Z4153,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1397,Z2358,Z3725⟩,⟨Z628,(R u98 (R Z1745 u66 66) 98),(R u119 Z2633 119),Z3905⟩,⟨Z934,Z1971,(R (R Z2934 u59 59) u61 61),Z3998⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4104,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1236,Z2258,Z3412⟩,⟨(R Z484 u2 2),Z1440,Z2380,Z3773⟩,⟨Z664,Z1794,Z2697,Z3923⟩,⟨(R u82 Z998 82),Z2076,Z2977,Z4018⟩⟩,⟨⟨⟨Z303,(R Z4120 u56 56),Z303,Z303⟩,Z1282,Z2277,Z3575⟩,⟨(R u79 Z544 79),(R u94 Z1533 94),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3823⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1855,Z2762,Z3942⟩,⟨Z1043,Z2115,Z3071,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4041,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1070,(R u34 Z2125 34),(R Z3094 u59 59)⟩,⟨⟨Z316,Z4125,Z316,Z316⟩,(R u18 Z1290 18),(R Z2299 u61 61),Z3591⟩,⟨(R u79 Z550 79),(R u96 (R u94 Z1540 94) 96),Z2511,Z3847⟩,⟨Z788,Z1874,Z2782,Z3948⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4058,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1151 u31 31) u55 55),Z2198,(R (R Z3199 u30 30) u61 61)⟩,⟨⟨(R u40 Z373 40),Z4141,(R u40 Z373 40),(R u40 Z373 40)⟩,(R (R Z1364 u31 31) u59 59),Z2333,Z3686⟩,⟨Z611,(R u98 (R u65 Z1695 65) 98),Z2594,Z3882⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1916 34) 40),(R u127 (R u119 Z2850 119) 127),Z3984⟩⟩,⟨⟨⟨Z185,Z4090,Z185,Z185⟩,(R u96 Z1216 96),Z2236,Z3327⟩,⟨⟨(R u65 Z437 65),(R Z4158 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1421 96),Z2367,Z3739⟩,⟨(R u79 Z647 79),Z1763,Z2655,Z3911⟩,⟨Z952,(R (R Z2006 u104 104) u111 111),Z2958,Z4005⟩⟩,⟨⟨⟨Z249,Z4109,Z249,Z249⟩,Z1251,Z2266,Z3495⟩,⟨Z512,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u63 Z2394 63),Z3792⟩,⟨(R Z695 u30 30),(R u34 Z1802 34),(R (R Z2721 u55 55) u61 61),Z3930⟩,⟨(R u82 Z1009 82),Z2089,Z2992,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4045,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,(R u98 Z2151 98),Z3113⟩,⟨⟨Z332,(R Z4129 u56 56),Z332,Z332⟩,(R u94 (R u82 Z1319 82) 94),Z2309,Z3596⟩,⟨(R u79 Z556 79),(R u94 Z1546 94),Z2537,Z3859⟩,⟨(R u18 (R u1 Z833 1) 18),Z1887,Z2794,Z3952⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4062,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1158,(R (R Z2217 u111 111) u123 123),(R u94 Z3221 94)⟩,⟨⟨(R Z402 u104 104),(R Z4145 u56 56),(R Z402 u104 104),(R Z402 u104 104)⟩,Z1381,Z2343,Z3706⟩,⟨(R Z616 u80 80),(R u98 Z1732 98),(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),(R u119 Z2892 119),Z3991⟩⟩,⟨⟨⟨Z194,(R Z4095 u56 56),Z194,Z194⟩,Z1224,Z2250,Z3335⟩,⟨⟨(R u65 Z449 65),(R Z4162 u56 56),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1427 96),Z2371,Z3758⟩,⟨Z654,Z1777,Z2678,Z3915⟩,⟨Z966,(R u40 Z2018 40),(R Z2962 u123 123),(R Z4009 u56 56)⟩⟩,⟨⟨⟨Z276,Z4113,Z276,Z276⟩,Z1262,Z2270,Z3540⟩,⟨Z521,(R u94 Z1479 94),(R u40 Z2446 40),Z3800⟩,⟨(R u94 Z705 94),(R u98 Z1827 98),(R u119 Z2729 119),Z3934⟩,⟨Z1023,Z2096,Z2998,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4049,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u94 (R u82 Z1107 82) 94),(R u98 Z2158 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u79 Z341 79),Z4133,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u82 Z1329 82),(R Z2324 u111 111),Z3633⟩,⟨Z565,Z1659,(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,(R u127 (R u119 Z2834 119) 127),Z3956⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u119 Z1174 119),(R (R Z2222 u111 111) u123 123),(R u63 Z3235 63)⟩,⟨⟨Z406,Z4149,Z406,Z406⟩,(R (R Z1392 u95 95) u123 123),Z2354,Z3721⟩,⟨Z625,(R u98 Z1739 98),(R u119 Z2626 119),Z3900⟩,⟨Z922,(R u40 Z1959 40),Z2922,Z3995⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4100,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1228 96),Z2255,Z3343⟩,⟨⟨Z460,Z4166,Z460,Z460⟩,(R u96 Z1437 96),Z2377,Z3763⟩,⟨(R u79 Z659 79),Z1789,Z2691,Z3920⟩,⟨(R u18 Z983 18),Z2065,Z2966,Z4014⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4117,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1274,Z2274,Z3560⟩,⟨(R u79 Z539 79),(R u96 (R u94 Z1528 94) 96),Z2458,Z3813⟩,⟨(R Z719 u80 80),(R u98 Z1841 98),(R Z2751 u125 125),Z3938⟩,⟨Z1037,Z2109,Z3015,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4054,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u94 (R u82 Z1120 82) 94),(R Z2191 u59 59),Z3188⟩,⟨⟨Z349,(R Z4137 u56 56),Z349,Z349⟩,Z1343,Z2329,Z3641⟩,⟨Z590,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨(R u18 (R Z900 u2 2) 18),Z1904,(R u127 (R u119 Z2843 119) 127),Z3960⟩⟩,⟨⟨⟨Z172,Z4084,Z172,Z172⟩,Z1188,Z2229,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z423 1),(R Z4154 u56 56),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1398,Z2359,Z3733⟩,⟨Z637,Z1746,Z2636,Z3906⟩,⟨Z935,(R Z1984 u55 55),(R (R Z2935 u59 59) u61 61),Z3999⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4105,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1239,Z2259,Z3432⟩,⟨Z486,Z1444,Z2381,Z3774⟩,⟨Z669,Z1795,Z2699,Z3924⟩,⟨(R u82 Z999 82),Z2077,Z2978,Z4020⟩⟩,⟨⟨⟨Z304,Z4121,Z304,Z304⟩,Z1283,Z2281,Z3577⟩,⟨(R u79 Z545 79),(R u94 Z1535 94),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3830⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1866,Z2763,Z3943⟩,⟨Z1058,Z2116,Z3082,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1072,(R u34 Z2134 34),(R Z3096 u59 59)⟩,⟨⟨Z319,Z4126,Z319,Z319⟩,(R u18 Z1297 18),(R Z2300 u61 61),Z3593⟩,⟨(R u79 Z551 79),(R u96 (R u94 Z1541 94) 96),Z2512,Z3848⟩,⟨Z790,Z1880,Z2787,Z3949⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4059,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1153 u31 31) u55 55),Z2200,(R (R Z3200 u30 30) u61 61)⟩,⟨⟨Z385,Z4142,Z385,Z385⟩,(R (R Z1366 u31 31) u59 59),Z2339,Z3697⟩,⟨(R Z612 u80 80),(R u34 (R Z1729 u2 2) 34),(R (R Z2615 u55 55) u59 59),Z3883⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1917 34) 40),(R u127 (R u119 Z2852 119) 127),Z3985⟩⟩,⟨⟨⟨Z186,Z4091,Z186,Z186⟩,(R u96 Z1217 96),Z2240,Z3328⟩,⟨⟨(R u65 Z443 65),Z4159,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1424,Z2368,Z3741⟩,⟨(R u79 Z648 79),Z1764,Z2656,Z3912⟩,⟨Z960,(R u40 Z2013 40),(R (R Z2959 u123 123) u125 125),Z4006⟩⟩,⟨⟨⟨Z261,(R Z4110 u56 56),Z261,Z261⟩,Z1254,Z2267,Z3496⟩,⟨Z515,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u63 Z2396 63),Z3794⟩,⟨Z702,(R u40 (R u34 Z1810 34) 40),(R (R Z2722 u55 55) u61 61),Z3931⟩,⟨(R u82 Z1010 82),Z2091,Z2994,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4046 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1083 18),(R u98 Z2152 98),Z3117⟩,⟨⟨(R u79 Z334 79),Z4130,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1322 82),Z2311,Z3613⟩,⟨(R u79 Z557 79),(R u94 Z1551 94),Z2538,Z3860⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,Z2802,Z3953⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4063,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u119 Z1162 119),(R Z2218 u111 111),(R u94 Z3222 94)⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z4146 u56 56),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R Z1388 u95 95),Z2344,Z3716⟩,⟨(R Z617 u80 80),(R u98 Z1735 98),(R u119 Z2621 119),Z3895⟩,⟨(R u82 Z914 82),(R u98 Z1949 98),(R (R Z2911 u104 104) u128 128),Z3992⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4096 u56 56),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1225 96),Z2252,Z3337⟩,⟨⟨(R u65 Z450 65),(R Z4163 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1429,Z2374,Z3759⟩,⟨(R u79 Z656 79),Z1779,Z2681,Z3916⟩,⟨Z967,(R u40 Z2020 40),(R Z2963 u125 125),(R Z4010 u56 56)⟩⟩,⟨⟨⟨Z287,Z4114,Z287,Z287⟩,Z1264,Z2271,Z3542⟩,⟨Z522,(R u94 Z1481 94),Z2448,Z3801⟩,⟨(R u94 Z707 94),(R u98 Z1829 98),(R u119 Z2738 119),Z3935⟩,⟨Z1025,Z2102,Z3003,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4051,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u94 (R u82 Z1113 82) 94),(R u98 Z2160 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u79 Z343 79),Z4134,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u94 (R u82 Z1331 82) 94),(R (R Z2325 u111 111) u125 125),Z3635⟩,⟨Z571,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨(R u82 (R u65 Z862 65) 82),Z1900,(R u127 (R u119 Z2837 119) 127),(R Z3957 u56 56)⟩⟩,⟨⟨⟨Z139,Z4081,Z139,Z139⟩,(R Z1176 u95 95),Z2223,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z417 1),Z4150,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1393 u95 95) u123 123),Z2356,Z3722⟩,⟨Z626,(R u98 Z1740 98),(R u119 Z2627 119),Z3901⟩,⟨Z924,(R u40 Z1962 40),Z2932,Z3996⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4102,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1231,Z2256,Z3349⟩,⟨⟨Z471,Z4167,Z471,Z471⟩,(R u96 Z1438 96),Z2378,Z3765⟩,⟨(R u79 Z660 79),Z1790,Z2692,Z3921⟩,⟨(R u18 Z985 18),Z2067,Z2969,Z4016⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4118,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1277,Z2275,Z3572⟩,⟨Z542,(R u96 (R u94 Z1529 94) 96),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3816⟩,⟨(R u79 Z761 79),Z1852,Z2753,Z3939⟩,⟨Z1038,Z2112,Z3016,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4055,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1129,(R Z2193 u59 59),Z3191⟩,⟨⟨Z353,Z4138,Z353,Z353⟩,Z1344,Z2330,Z3661⟩,⟨Z594,(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2583 82) 98),Z3879⟩,⟨(R u82 Z901 82),Z1905,(R u127 (R u119 Z2846 119) 127),Z3981⟩⟩,⟨⟨⟨Z173,Z4086,Z173,Z173⟩,(R u96 Z1210 96),Z2230,Z3317⟩,⟨⟨(R u1 Z424 1),Z4155,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1402,Z2361,Z3735⟩,⟨Z638,Z1751,(R u119 Z2639 119),Z3907⟩,⟨Z936,Z1997,(R (R Z2938 u59 59) u61 61),Z4000⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4106,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1242,Z2261,Z3437⟩,⟨(R Z509 u66 66),Z1447,(R u63 Z2385 63),Z3787⟩,⟨Z671,Z1796,Z2700,Z3927⟩,⟨(R u82 Z1000 82),Z2083,Z2989,Z4021⟩⟩,⟨⟨⟨Z306,Z4122,Z306,Z306⟩,Z1285,Z2283,Z3578⟩,⟨Z546,(R u94 Z1536 94),(R (R (R Z2487 u80 80) u104 104) u128 128),Z3835⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1867,(R Z2776 u56 56),Z3944⟩,⟨Z1063,Z2117,Z3085,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1074,(R u98 Z2145 98),Z3111⟩,⟨⟨(R u79 Z328 79),Z4127,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1303 18),(R Z2302 u61 61),Z3594⟩,⟨Z554,(R u96 (R u94 Z1542 94) 96),Z2513,Z3854⟩,⟨Z792,Z1881,Z2789,Z3950⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4060,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1154 u31 31) u55 55),Z2205,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨(R Z400 u80 80),Z4143,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1367 u31 31) u59 59),Z2341,Z3703⟩,⟨(R Z613 u80 80),(R u98 Z1730 98),(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨(R u82 Z909 82),(R u98 Z1936 98),(R u119 Z2855 119),Z3986⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4092,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u96 Z1222 96),Z2242,Z3331⟩,⟨⟨(R u65 Z446 65),Z4160,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1425 96),Z2369,Z3745⟩,⟨Z651,Z1765,(R Z2670 u56 56),Z3913⟩,⟨Z961,(R u40 Z2015 40),(R (R Z2960 u123 123) u125 125),Z4007⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4111,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1259,Z2268,Z3538⟩,⟨Z516,(R (R Z1473 u31 31) u61 61),(R u63 Z2399 63),Z3795⟩,⟨(R u94 Z703 94),(R u40 (R u34 Z1811 34) 40),(R (R Z2724 u55 55) u61 61),Z3932⟩,⟨(R u82 Z1011 82),Z2093,Z2995,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4047,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1089 18),(R u98 Z2154 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u79 Z335 79),Z4131,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u82 Z1323 82),Z2320,Z3620⟩,⟨Z558,(R u96 (R u94 Z1643 94) 96),Z2539,Z3861⟩,⟨(R u18 (R u1 Z838 1) 18),Z1893,Z2804,Z3954⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u119 Z1165 119),(R (R Z2219 u111 111) u123 123),(R u94 Z3223 94)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4147,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R (R Z1389 u95 95) u123 123),Z2345,Z3718⟩,⟨Z618,(R u98 Z1736 98),Z2623,Z3896⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1955 u104 104),Z2912,Z3993⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4097,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u96 Z1226 96),Z2253,Z3339⟩,⟨⟨(R u65 Z452 65),(R Z4164 u56 56),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u96 Z1432 96),Z2375,Z3760⟩,⟨(R u79 Z657 79),Z1780,Z2682,Z3917⟩,⟨Z970,(R u40 Z2029 40),(R (R Z2964 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨Z288,Z4115,Z288,Z288⟩,Z1265,Z2272,Z3543⟩,⟨Z528,(R (R Z1499 u95 95) u125 125),(R u40 Z2450 40),Z3803⟩,⟨(R u94 Z716 94),(R u98 Z1839 98),(R u119 Z2742 119),(R Z3936 u56 56)⟩,⟨Z1027,Z2103,Z3004,(R Z4030 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4052,Z88,Z88⟩,(R u82 Z1114 82),(R u98 Z2161 98),(R Z3123 u128 128)⟩,⟨⟨(R u79 Z344 79),Z4135,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u94 (R u82 Z1332 82) 94),(R (R Z2326 u111 111) u125 125),Z3637⟩,⟨Z575,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3873⟩,⟨(R u82 (R u65 Z864 65) 82),Z1901,(R u127 (R u119 Z2840 119) 127),Z3958⟩⟩,⟨⟨⟨Z146,Z4082,Z146,Z146⟩,Z1182,Z2224,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z420 1),Z4152,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1394,Z2357,Z3724⟩,⟨Z627,(R u98 Z1742 98),(R u119 Z2632 119),Z3902⟩,⟨Z926,(R u40 Z1965 40),(R (R Z2933 u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4103,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1235,Z2257,Z3372⟩,⟨Z472,(R u96 Z1439 96),Z2379,Z3771⟩,⟨Z663,Z1792,Z2696,Z3922⟩,⟨(R u82 Z997 82),Z2070,Z2972,Z4017⟩⟩,⟨⟨⟨Z300,Z4119,Z300,Z300⟩,Z1280,Z2276,Z3574⟩,⟨(R u79 Z543 79),(R u96 (R u94 Z1530 94) 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3817⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1854,Z2761,Z3941⟩,⟨Z1039,Z2114,Z3017,Z4034⟩⟩⟩,⟨⟨⟨⟨Z113,Z4056,Z113,Z113⟩,Z1132,(R Z2195 u59 59),Z3194⟩,⟨⟨(R u40 Z362 40),Z4139,(R u40 Z362 40),(R u40 Z362 40)⟩,Z1355,Z2331,Z3683⟩,⟨Z599,(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2586 82) 98),Z3880⟩,⟨(R u82 Z902 82),(R u40 (R u34 Z1906 34) 40),(R u127 (R u119 Z2847 119) 127),Z3982⟩⟩,⟨⟨⟨Z174,Z4088,Z174,Z174⟩,Z1211,Z2233,Z3318⟩,⟨⟨(R u1 Z426 1),Z4156,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1403,Z2363,Z3737⟩,⟨(R u79 Z645 79),Z1752,(R Z2644 u123 123),Z3908⟩,⟨Z937,(R u119 Z2000 119),Z2947,Z4003⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4107,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1247,Z2262,Z3456⟩,⟨(R Z510 u66 66),Z1464,(R u63 Z2388 63),Z3789⟩,⟨Z678,Z1799,Z2710,Z3928⟩,⟨(R u82 Z1007 82),Z2086,Z2990,Z4022⟩⟩,⟨⟨⟨Z307,Z4123,Z307,Z307⟩,Z1286,Z2289,Z3579⟩,⟨Z547,(R u96 (R u94 Z1538 94) 96),Z2488,Z3837⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1868,(R Z2779 u56 56),Z3945⟩,⟨Z1064,(R u34 Z2119 34),Z3091,Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
