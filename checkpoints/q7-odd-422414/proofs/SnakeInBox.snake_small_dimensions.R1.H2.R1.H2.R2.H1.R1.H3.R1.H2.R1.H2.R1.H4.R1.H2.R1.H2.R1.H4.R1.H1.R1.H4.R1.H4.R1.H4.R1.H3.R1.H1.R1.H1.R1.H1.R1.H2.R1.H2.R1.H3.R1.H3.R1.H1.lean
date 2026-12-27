import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 102266796671155) (lf 123709622509769) (lf 3359055)) (node (lf 118208171548823) (lf 103366643826842) (lf 1843409) (lf 95667175669776)) (node (lf 319523) (lf 8560262142083443769480) (lf 1135037413930598572) (lf 102266795671606)) (node (lf 128655344107691) (lf 123709085573321) (lf 3244303) (lf 2031717))) (node (node (lf 2885902347) (lf 1499191) (lf 12765570287405265141786) (lf 3375457)) (node (lf 32437673631771) (lf 175925887434800) (lf 1941733) (lf 100065759117336)) (node (lf 56628540153895) (lf 128657491853515) (lf 134706483585203) (lf 12483076154)) (node (lf 15906218125) (lf 133055269994707) (lf 3326245) (lf 15906218125))) (node (node (lf 13892722831) (lf 100617260679318) (lf 139103053766869) (lf 3457387)) (node (lf 119857371906203) (lf 1630279) (lf 7047274569) (lf 126454307012636)) (node (lf 2751782921) (lf 14832738445) (lf 16712114361) (lf 15369617486)) (node (lf 1450033) (lf 16443482325) (lf 3408183) (lf 1450033))) (node (node (lf 5570224147) (lf 1116994424494424216) (lf 6510338079) (lf 3252619)) (node (lf 10671579279) (lf 15503909063) (lf 130307900137643) (lf 16912728094)) (node (lf 32438747504683) (lf 114363102478478) (lf 16913465568) (lf 15369715802)) (node (lf 97318457409680) (lf 118761685926086) (lf 3506497) (lf 97318457409680)))) (node (node (node (lf 1237135) (lf 3825639475) (lf 136903762043033) (lf 3342675)) (node (lf 12282224791) (lf 1548349) (lf 106994141352965631956762658) (lf 113259361976336)) (node (lf 368681) (lf 58829979639883) (lf 202317388120144) (lf 119858981978166)) (node (lf 7315234859) (lf 1008921229187940496) (lf 3490077) (lf 128658296356966))) (node (node (lf 112161730035853) (lf 30239992635415) (lf 120960977617050) (lf 3539297)) (node (lf 50029859659795) (lf 581699) (lf 57731273482279) (lf 119856968712216)) (node (lf 100617059377319) (lf 7315497035) (lf 134156727763122) (lf 16912957498)) (node (lf 1360113478899417126) (lf 5973385299) (lf 3162411) (lf 1360113478899417126))) (node (node (lf 13892837519) (lf 3825655833) (lf 139103053766813) (lf 3285391)) (node (lf 51131384569883) (lf 56630687948871) (lf 136904835915945) (lf 100066161770526)) (node (lf 7046897705) (lf 52232104534087) (lf 16711884985) (lf 16644685902)) (node (lf 3288719401) (lf 48934106587159) (lf 3522871) (lf 3288719401))) (node (node (lf 116560313385109) (lf 33539064422427) (lf 6376054863) (lf 3416479)) (node (lf 15100797085) (lf 7047028807) (lf 129758144315562) (lf 14630469667)) (node (lf 58827831894059) (lf 53331750412365) (lf 3227907) (lf 16913219674)) (node (lf 32439284441139) (lf 118211594469526) (lf 3195205) (lf 32439284441139)))) (node (node (node (lf 1630359) (lf 7852236853) (lf 9150593986187708924056) (lf 3539287)) (node (lf 963870386419859607) (lf 4094074909) (lf 133056343867619) (lf 9664503824)) (node (lf 1876137) (lf 99740291179273090748661770) (lf 1990771) (lf 126456051843126)) (node (lf 11879686315) (lf 63228026216531) (lf 3473695) (lf 16913350762))) (node (node (lf 43432789811215) (lf 1396146124410372118) (lf 53332555817045) (lf 3408231)) (node (lf 50031738707987) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 16644243480)) (node (lf 127005875314855) (lf 7315628109) (lf 139104933028083) (lf 15704342595)) (node (lf 97318524510375) (lf 5973385237) (lf 3408175) (lf 97318524510375))) (node (node (lf 10035389090457605750792) (lf 101717107974297) (lf 9298167940976811344076) (lf 3506545)) (node (lf 14832607389) (lf 127007486189767) (lf 1117020815994978472) (lf 117658348077086)) (node (lf 12416589993) (lf 12322848423588720623686) (lf 16980549821) (lf 14362124374)) (node (lf 3288702993) (lf 52232641372183) (lf 3391803) (lf 3288702993))) (node (node (lf 47830836387863) (lf 1414163272303001626) (lf 53332555800657) (lf 3441023)) (node (lf 10537345169) (lf 5973286921) (lf 7315742797) (lf 16241279011)) (node (lf 90068884478223274941366282) (lf 6510223439) (lf 3350935) (lf 128657893703776)) (node (lf 63225610002451) (lf 53332287348761) (lf 3162439) (lf 63225610002451)))) (node (node (node (lf 10268844169) (lf 16443154611) (lf 12765570287955625001034) (lf 3490139)) (node (lf 12416393367) (lf 103916399599773) (lf 893029) (lf 16644177936)) (node (lf 125356406571176) (lf 129207314784459) (lf 1666395641519685682) (lf 113262180548666)) (node (lf 12685025453) (lf 133605092925651) (lf 3195173) (lf 12685025453))) (node (node (lf 43433863667727) (lf 828762948696850582) (lf 53332555702301) (lf 3309929)) (node (lf 120407194837147) (lf 1745101) (lf 127558852821158) (lf 113260167282716)) (node (lf 15503581351) (lf 13758980237) (lf 139104664576181) (lf 117661569302606)) (node (lf 96768768688294) (lf 16443416787) (lf 3522863) (lf 96768768688294))) (node (node (lf 14027202705) (lf 136901614297241) (lf 53332690034767) (lf 3178869)) (node (lf 1288081172555055126) (lf 15503794375) (lf 1630362445917470794) (lf 126454441230366)) (node (lf 15637881001) (lf 114912858300615) (lf 3129438) (lf 16644751446)) (node (lf 401425) (lf 12617996332616565440534) (lf 3522875) (lf 401425))) (node (node (lf 47832446984211) (lf 103916399648923) (lf 1585320401457315920) (lf 83572547584016)) (node (lf 123155906789528) (lf 15638077641) (lf 139104127639757) (lf 113261375242286)) (node (lf 129205167038635) (lf 6510223433) (lf 3514795) (lf 15435874405)) (node (lf 102816619602099) (lf 12691792317210304249880) (lf 3162443) (lf 102816619602099))))) (node (node (node (node (lf 1237129) (lf 133053122248883) (lf 123709622509721) (lf 3457359)) (node (lf 12282175639) (lf 103366643761306) (lf 1859683) (lf 100065222246416)) (node (lf 352291) (lf 1663051) (lf 1067481769849749676) (lf 12214362166)) (node (lf 1417261) (lf 114912858284177) (lf 3490065) (lf 2031845))) (node (node (lf 5033385995) (lf 31339772796967) (lf 121510733373595) (lf 3440993)) (node (lf 50029859676187) (lf 21475328056) (lf 2007269) (lf 102264782405656)) (node (lf 56628540203047) (lf 128657491869899) (lf 133605898215603) (lf 126456320278586)) (node (lf 1433647) (lf 133055538430163) (lf 3162407) (lf 1433647))) (node (node (lf 96217938927759) (lf 1515577) (lf 121510733455517) (lf 3539307)) (node (lf 119859250954395) (lf 47834058006599) (lf 7047274537) (lf 16644276252)) (node (lf 3825606697) (lf 15906480269) (lf 136905641107641) (lf 126457662455886)) (node (lf 3288719405) (lf 16443416725) (lf 3424567) (lf 3288719405))) (node (node (lf 3422773267) (lf 1531963) (lf 6376087639) (lf 3449251)) (node (lf 87421510402190) (lf 1646665) (lf 129207851638955) (lf 12214255651)) (node (lf 58827026571307) (lf 114363102445710) (lf 3162371) (lf 126458467762266)) (node (lf 97318457376912) (lf 118761685926038) (lf 3522881) (lf 97318457376912)))) (node (node (node (lf 1368207) (lf 7852171315) (lf 136903762026649) (lf 3359063)) (node (lf 14429708439) (lf 4094124085) (lf 106994141370980030466244642) (lf 117657408552976)) (node (lf 10773348927599370633250) (lf 58829174300683) (lf 202317388120112) (lf 123157516910646)) (node (lf 4094042157) (lf 1728595) (lf 3359007) (lf 16644882534))) (node (node (lf 1171471) (lf 1396146674501828646) (lf 120960977551514) (lf 3162467)) (node (lf 32437673615371) (lf 614467) (lf 57731273252903) (lf 123155503644696)) (node (lf 11745435815) (lf 5167996941) (lf 133605831098546) (lf 13825065027)) (node (lf 1360113478899417102) (lf 6241820755) (lf 3244331) (lf 1360113478899417102))) (node (node (lf 13892968591) (lf 3825639449) (lf 123709890928797) (lf 3375473)) (node (lf 10478164998020038606868) (lf 12027664488512367419458) (lf 1117020816129425608) (lf 102265185058846)) (node (lf 11879653543) (lf 43435743043599) (lf 1121530463204868280) (lf 16913121358)) (node (lf 3288719377) (lf 48934106488855) (lf 3211577) (lf 3288719377))) (node (node (lf 116560313417877) (lf 32439015923739) (lf 6376054815) (lf 3359103)) (node (lf 10671562897) (lf 5973352521) (lf 1062978719843958954) (lf 15033172003)) (node (lf 58827026554891) (lf 44535523155985) (lf 3260675) (lf 15033213024)) (node (lf 63225610018867) (lf 1777753) (lf 3227973) (lf 63225610018867)))) (node (node (node (lf 1630375) (lf 12416622771) (lf 1794139) (lf 3211609)) (node (lf 1253401) (lf 4094009373) (lf 133056612303075) (lf 126453501706256)) (node (lf 1482925) (lf 99740291233316286277107722) (lf 63228563054643) (lf 128655075131446)) (node (lf 12684992683) (lf 63227757748243) (lf 3490079) (lf 16644980850))) (node (node (lf 43433863553039) (lf 101717107957927) (lf 53332555817037) (lf 3424615)) (node (lf 50031738707979) (lf 1679561) (lf 1612345848116068390) (lf 16912678936)) (node (lf 15503532199) (lf 14027432139) (lf 136905641320661) (lf 16241279043)) (node (lf 97318524510351) (lf 7852499029) (lf 3440943) (lf 97318524510351))) (node (node (lf 10035389090457605734408) (lf 136901614297269) (lf 9298167940976811344028) (lf 3539313)) (node (lf 8117414155484147122316) (lf 13893181639) (lf 1925227) (lf 119857371365406)) (node (lf 11879653513) (lf 12322848423588720623630) (lf 16980484285) (lf 126458199326806)) (node (lf 401453) (lf 12617996333166656897094) (lf 3440955) (lf 401453))) (node (node (lf 47832447000599) (lf 1414163272302936090) (lf 12986944728738600517712) (lf 3473791)) (node (lf 15100780697) (lf 14027399367) (lf 7315742765) (lf 2031651)) (node (lf 90068884532266470469812234) (lf 53331750412305) (lf 3416479) (lf 133055940280416)) (node (lf 92484965266054652776169490) (lf 53332287332377) (lf 3211591) (lf 92484965266054652776169490)))) (node (node (node (lf 1812062219) (lf 12685090997) (lf 104575551798932480008470554) (lf 3244381)) (node (lf 14564139161) (lf 139100906021037) (lf 958565) (lf 16912613392)) (node (lf 1368103) (lf 129207314800843) (lf 1666395090623021106) (lf 117660227125306)) (node (lf 15906250925) (lf 133605361361107) (lf 3227941) (lf 15906250925))) (node (node (lf 9961593105863934074890) (lf 101167352135846) (lf 12839352759550854397980) (lf 3342697)) (node (lf 120409073885339) (lf 1876173) (lf 127558852591782) (lf 117658213859356)) (node (lf 15503646887) (lf 14832771277) (lf 9150688575524852891828) (lf 119860592590926)) (node (lf 96768768688270) (lf 14295916693) (lf 3277107) (lf 96768768688270))) (node (node (lf 7674638247921714299016) (lf 136901614280857) (lf 6510338139) (lf 3277173)) (node (lf 1288081172555055118) (lf 127008023109831) (lf 1630362445917470762) (lf 128653464518686)) (node (lf 15637749897) (lf 114912858300559) (lf 2072825) (lf 16913186902)) (node (lf 97318524526737) (lf 119311441748119) (lf 3350935) (lf 97318524526737))) (node (node (lf 47832447049751) (lf 103916399583387) (lf 15101305049) (lf 85771570872336)) (node (lf 123155906789520) (lf 14027399305) (lf 139104127639725) (lf 123156980039726)) (node (lf 129205167055019) (lf 6510223377) (lf 3547567) (lf 15436914790)) (node (lf 133602945179827) (lf 123709622509781) (lf 3244363) (lf 133602945179827))))) (node (node (node (node (lf 1368201) (lf 133053390684339) (lf 136903762043081) (lf 3490127)) (node (lf 14429659287) (lf 846779546229620890) (lf 63229100089443) (lf 102264245534736)) (node (lf 417827) (lf 50033081294923) (lf 1135037413527748780) (lf 113261912113206)) (node (lf 3288703019) (lf 123709085573265) (lf 3522833) (lf 2064485))) (node (node (lf 112710479126669) (lf 31339772796951) (lf 120410684874907) (lf 3490145)) (node (lf 50031738724379) (lf 21475328048) (lf 1892455) (lf 113259898847256)) (node (lf 10847144907794660253730) (lf 5436448843) (lf 134156727894226) (lf 128655343566906)) (node (lf 26941189349391) (lf 133055538446547) (lf 3211559) (lf 26941189349391))) (node (node (lf 113811198713999) (lf 3825655861) (lf 139103053766861) (lf 3178861)) (node (lf 119859250970779) (lf 56630151028807) (lf 13282128667113555558440) (lf 16912711708)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 16712016089) (lf 128656685744206)) (node (lf 3288719405) (lf 9003002018649834406036) (lf 3473719) (lf 3288719405))) (node (node (lf 5570256915) (lf 33539064487979) (lf 6376087631) (lf 3187075)) (node (lf 10671595673) (lf 5436416071) (lf 129758144512202) (lf 12482723875)) (node (lf 58827831877675) (lf 113813011087502) (lf 3187075) (lf 128657491050586)) (node (lf 97318323159184) (lf 972895731106496662) (lf 3547567) (lf 97318323159184)))) (node (node (node (lf 1630351) (lf 4094107701) (lf 136903761928345) (lf 3424599)) (node (lf 118209782210711) (lf 4094124077) (lf 133606435250403) (lf 119856431841296)) (node (lf 1417385) (lf 58829979607051) (lf 202317387923504) (lf 12214640694)) (node (lf 3288702989) (lf 63227757764691) (lf 3408159) (lf 16913317990))) (node (node (lf 17043571204107) (lf 1396146674501828630) (lf 120410617757850) (lf 3309923)) (node (lf 50029859659787) (lf 680003) (lf 56631493189671) (lf 126454038577176)) (node (lf 127005338443943) (lf 6241787981) (lf 2007157) (lf 14362001475)) (node (lf 1360113478899384334) (lf 7852433491) (lf 3309867) (lf 1360113478899384334))) (node (node (lf 113811198828687) (lf 3825541145) (lf 123709890863261) (lf 3457393)) (node (lf 10478164998020038606860) (lf 12027736546106405347394) (lf 1117020816129425576) (lf 10603749406)) (node (lf 12416524455) (lf 52232104534031) (lf 16980549869) (lf 119861129461846)) (node (lf 401455) (lf 52232641470487) (lf 3326265) (lf 401455))) (node (node (lf 1237015) (lf 11584825526706189451290) (lf 6375989279) (lf 3383707)) (node (lf 15100797081) (lf 7047094345) (lf 129207784521898) (lf 15435874339)) (node (lf 58827831861259) (lf 53331750412361) (lf 3293443) (lf 15369764960)) (node (lf 32439284424723) (lf 53332287348821) (lf 3293509) (lf 32439284424723)))) (node (node (node (lf 891803995751956616) (lf 12685058227) (lf 51133398278171) (lf 3359067)) (node (lf 48929945346057) (lf 103916399665309) (lf 827491) (lf 128652524994576)) (node (lf 1876141) (lf 120410416455883) (lf 1666395641519816786) (lf 16644489270)) (node (lf 11611234445) (lf 102158438020455122562727954) (lf 3522847) (lf 16913416306))) (node (node (lf 25840603750411) (lf 101717107957911) (lf 53332555816989) (lf 3457383)) (node (lf 85232590957988797898440714) (lf 1745097) (lf 1612345298024710182) (lf 86871887822876)) (node (lf 12282355879) (lf 14832738507) (lf 136905641320629) (lf 2031683)) (node (lf 97318524477583) (lf 14564368595) (lf 3457327) (lf 97318524477583))) (node (node (lf 11879456905) (lf 101717107875993) (lf 9298167940976811278492) (lf 3391859)) (node (lf 1302559) (lf 127008023060679) (lf 59930564976683) (lf 123155906297886)) (node (lf 15637815465) (lf 12322848423588720590862) (lf 16980353213) (lf 128657222615126)) (node (lf 3288670225) (lf 12617996333166656897046) (lf 3473723) (lf 3288670225))) (node (node (lf 30238650327059) (lf 1414162721943142426) (lf 1585320401457348696) (lf 3506559)) (node (lf 15100780689) (lf 14564270279) (lf 7315497005) (lf 2064419)) (node (lf 102816082665643) (lf 5436465169) (lf 3449251) (lf 16644833376)) (node (lf 92487031301390908245950482) (lf 53332287234073) (lf 3293511) (lf 92487031301390908245950482)))) (node (node (node (lf 2885804043) (lf 16443187381) (lf 12765570287955625000986) (lf 3342685)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 1876195) (lf 86871619387416)) (node (lf 30239724216359) (lf 119860593524939) (lf 134706483716307) (lf 119859250413626)) (node (lf 12684992653) (lf 133605361377491) (lf 3260709) (lf 12684992653))) (node (node (lf 10671497359) (lf 101167352135830) (lf 123709890978005) (lf 3359083)) (node (lf 120409073901723) (lf 1876181) (lf 127008761233574) (lf 119857237147676)) (node (lf 3288670247) (lf 15906513101) (lf 9298262528114529304756) (lf 123159127523406)) (node (lf 96768768655502) (lf 14832836821) (lf 3309875) (lf 96768768655502))) (node (node (lf 1812127763) (lf 1116994424628740248) (lf 6510338135) (lf 3309941)) (node (lf 1288081172555022350) (lf 14430101703) (lf 1630362445917274154) (lf 133051511095326)) (node (lf 8560118009301034123400) (lf 114363102478534) (lf 2072801) (lf 123159932829786)) (node (lf 97318524493969) (lf 119311441649815) (lf 3375425) (lf 97318524493969))) (node (node (lf 10671562903) (lf 102816351084699) (lf 1843421) (lf 86871082516496)) (node (lf 123155906756752) (lf 15638143177) (lf 130307900154029) (lf 16644423726)) (node (lf 102266259734699) (lf 123709085573325) (lf 3383707) (lf 15704342629)) (node (lf 133603213615283) (lf 136903762043093) (lf 3293515) (lf 133603213615283))))) (node (node (node (node (lf 1630345) (lf 1482805) (lf 119311441666201) (lf 3539279)) (node (lf 118209782161559) (lf 102816283967642) (lf 106993846205060452603936802) (lf 9664225296)) (node (lf 811043) (lf 58829174317131) (lf 7315726385) (lf 117659958689846)) (node (lf 4094009387) (lf 1008921229322191048) (lf 3244315) (lf 2064613))) (node (node (lf 112161729937549) (lf 31339772698647) (lf 120960977617098) (lf 3514795)) (node (lf 32437673615379) (lf 21475295280) (lf 57731273482311) (lf 117657945423896)) (node (lf 10847144912192706764834) (lf 6241755211) (lf 134156727894194) (lf 16644522042)) (node (lf 26941189316623) (lf 1744981) (lf 3309863) (lf 26941189316623))) (node (node (lf 11745353871) (lf 3825655849) (lf 121510733389981) (lf 3244397)) (node (lf 1286173) (lf 56630687899719) (lf 136904835915977) (lf 10603487262)) (node (lf 3825541129) (lf 1695823) (lf 16712016057) (lf 133054732320846)) (node (lf 3288719401) (lf 1761367) (lf 3506487) (lf 3288719401))) (node (node (lf 117108525703317) (lf 33539064487963) (lf 6376087583) (lf 3219847)) (node (lf 10671595665) (lf 5973286983) (lf 129758144512170) (lf 13825064995)) (node (lf 32438747488267) (lf 1712209) (lf 3195139) (lf 16644784218)) (node (lf 1466419) (lf 118761685827734) (lf 3178821) (lf 1466419)))) (node (node (node (lf 1368215) (lf 3825639445) (lf 9150593986187843240136) (lf 3490135)) (node (lf 14429905047) (lf 4094124061) (lf 128658297356515) (lf 123154966773776)) (node (lf 1482921) (lf 99739700883462732043010058) (lf 202317119488048) (lf 15369420854)) (node (lf 7315365933) (lf 63228026200147) (lf 3440927) (lf 16644915306))) (node (node (lf 25840603766799) (lf 1396146674501730326) (lf 1810525) (lf 3359079)) (node (lf 50031738740763) (lf 811075) (lf 1612345848116297798) (lf 128653061865496)) (node (lf 12282306727) (lf 5436448781) (lf 1675403389523623988) (lf 15033172035)) (node (lf 1360112928808026126) (lf 6241853525) (lf 3359023) (lf 1360112928808026126))) (node (node (lf 1187857) (lf 11511025036863824265240) (lf 139103053717661) (lf 3482023)) (node (lf 12684861595) (lf 118211393167559) (lf 1049465172316979368) (lf 113260301500446)) (node (lf 15637749927) (lf 52232104501263) (lf 16980549853) (lf 123159664394326)) (node (lf 3288719377) (lf 47834326425623) (lf 3359035) (lf 3288719377))) (node (node (lf 30238650343447) (lf 1414163272303001642) (lf 1843297) (lf 3408255)) (node (lf 15100797073) (lf 7047159881) (lf 1941613) (lf 15704342563)) (node (lf 90067113590792198824411146) (lf 44535523123217) (lf 3326211) (lf 126458870415456)) (node (lf 63225878470707) (lf 53332287348809) (lf 3342661) (lf 63225878470707)))) (node (node (node (lf 1188989886728962057) (lf 12148170901) (lf 51133398212635) (lf 3391835)) (node (lf 48932092846103) (lf 139100906021045) (lf 860261) (lf 133050571571216)) (node (lf 1876149) (lf 129206509478091) (lf 1666395641519816754) (lf 16912924726)) (node (lf 15906218155) (lf 120410953392339) (lf 3178789) (lf 2064632))) (node (node (lf 43432789794827) (lf 100617327796375) (lf 53332555767837) (lf 3539303)) (node (lf 102815008792731) (lf 1876169) (lf 127558852821190) (lf 102265050841116)) (node (lf 127005875364007) (lf 15906480331) (lf 139104664576213) (lf 2064451)) (node (lf 792729753094504590) (lf 14832804051) (lf 3506479) (lf 792729753094504590))) (node (node (lf 114910844559497) (lf 136901614297257) (lf 9298167940976408625308) (lf 3424627)) (node (lf 17044242358287) (lf 14430052551) (lf 58830516477995) (lf 10604027934)) (node (lf 12416524425) (lf 12322848423038629232654) (lf 1139544861982818492) (lf 133055269191766)) (node (lf 401449) (lf 12617996333166656798742) (lf 3506491) (lf 401449))) (node (node (lf 47830836371475) (lf 103916399648939) (lf 1585320401457348688) (lf 3539327)) (node (lf 15100747921) (lf 14564335817) (lf 13429720636300764741676) (lf 100067235512366)) (node (lf 129204361732267) (lf 6510223437) (lf 3482023) (lf 16913268832)) (node (lf 92487031319405306755432466) (lf 12691760790363645214744) (lf 3342663) (lf 92487031319405306755432466)))) (node (node (node (lf 5033287691) (lf 9002857885867424759956) (lf 12765570287955624935450) (lf 3318163)) (node (lf 1269787) (lf 4094107697) (lf 1908965) (lf 10200834072)) (node (lf 56628003282983) (lf 128656686547147) (lf 134706483716275) (lf 123157785346106)) (node (lf 15906349229) (lf 119861130461395) (lf 3309861) (lf 15906349229))) (node (node (lf 11745239183) (lf 101167352037526) (lf 123709890977997) (lf 3391851)) (node (lf 102265185861787) (lf 125358554317000) (lf 1908841) (lf 123155772080156)) (node (lf 3825541159) (lf 15906611405) (lf 9298276040562678857908) (lf 13825253454)) (node (lf 96218677297294) (lf 16443449557) (lf 3359031) (lf 96218677297294))) (node (node (lf 3422740499) (lf 1116994424628641944) (lf 6510338127) (lf 3342709)) (node (lf 10671579287) (lf 15503843527) (lf 1630361895557480490) (lf 16644292638)) (node (lf 1400875) (lf 936862535504150670) (lf 2040033) (lf 14630559834)) (node (lf 97318457409704) (lf 118211661586583) (lf 3473729) (lf 97318457409704))) (node (node (lf 100615985504407) (lf 103366643826858) (lf 1843417) (lf 9663963152)) (node (lf 123155772539024) (lf 15638012041) (lf 1135037413930598604) (lf 16912859182)) (node (lf 128654538801323) (lf 114912858316945) (lf 3178761) (lf 16241279077)) (node (lf 133603213631667) (lf 119311441764505) (lf 3342667) (lf 133603213631667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a023ccc49909ed 0xd42340c1d9039a 0x1d9c3a4845906e2 0x117c1a844598eea) (w 0xbdc15f479b86e2 0xd941b183170f3b 0xd9417983608f3f 0x1e8e04283e68f43)) (q (w 0x1e9618b82bf059e 0x162a317c66d0c5d 0x1ea62ee87a78cda 0x6a431986630b65) (w 0x1c5437e8123096a 0x19b42ee47ab8f16 0x1ebe05780d88f5b 0x1d9c36f872708b6))) (q (q (w 0x1ece1bf83608f63 0x17823dac57b0bc5 0x1ede2c982a70af2 0x1ec43dcc09f0501) (w 0x17742be858b01b2 0x116c12481d9054e 0x1c5436f86b10d32 0x764153458b8ece)) (q (w 0x1ef6057871e8f77 0x14741f082f70821 0x15742ad84e506ba 0x12da208c5370a9a) (w 0x156c3ba47bf891a 0xf9a3e1c55d0f83 0x1f1e1b187c58012 0x1dd23e4c2f905fa)))) (q (q (q (w 0x2141f447cb8aba 0x101e20382be8f9b 0x147427283170f4a 0x14dc2a684a30f9a) (w 0x1f3633685ae8f4b 0x1b7c358806f0b15 0x12400582410e2a 0x128c3cf83db0082)) (q (w 0x1f4623084788f9f 0x22c18083830b15 0xf9c0368003011e 0x15442ad85210f9e) (w 0xafc3e4831b0f86 0x10442518537062e 0x243cf43018f4a 0x128c18083e107d2))) (q (q (w 0x1e9c31043018a6e 0x162e33a85588823 0x3743cfc5930af2 0x15f433585588f4b) (w 0x1f2620887d08f87 0x1564310866d0cd5 0x116c3e9c4790f9f 0x19b42e747d58ece)) (q (w 0x1f661bd867c8faf 0x42c2f6861f0b3d 0x18d23eec2b10fb7 0x1f8625a87df8aee) (w 0x1f8e37e81cd0f55 0xc023e4c7c901b1 0x2c1b1430185ba 0x12f425b82f90fcb))))) (q (q (q (q (w 0x1eb42d747e785a2 0x1eb600483648b5f 0xc6c21347e989c6 0x156c18087588fd7) (w 0x1fb60a784d08603 0xd8a3f7c39d084d 0xccc3ce47f18012 0x1e3a3fac3630fe7)) (q (w 0xc0618087f78ab6 0xdfc3fcc383057d 0x12d411387b08ff7 0x18cc2c980e5054e) (w 0x15d42bc806b0bba 0x19c433a809d0afa 0xfc42ac86b10cd6 0x76408c87d502a2))) (q (q (w 0x1a640bd81bd02ee 0x11743c587150fc6 0xdfc3f582410eea 0x120c28e851f06ce) (w 0x13a4272836102be 0x1c15f840f062e 0xb4c0098011001a 0x156c25182c105be)) (q (w 0x14e429b854f0aba 0x1eaa1bfc54d078e 0x13a41b2815f0096 0xd6c17d8014881f) (w 0xd6e2bd859485f7 0x156433b80af01b6 0x138c13f87270b2b 0x156c28e87eb0ece)))) (q (q (q (w 0x139a3d5c5510a9e 0x1b7c3f187ab02be 0xd8c01580490096 0x103c18b82bf05f6) (w 0x76429b854d0946 0x1fe217dc55b0482 0x1041b28363062e 0x191e3308646881f)) (q (w 0x1eae08584f70b36 0xac427b86470bd5 0xfb4219818f09ef 0xa9423c84770a1a) (w 0x11742ee86210c96 0x160e31385828c8f 0xdec39a87c30c8d 0x1f563c0845d03b2))) (q (q (w 0x4d43f1c17b037d 0x1ff609181a88ff3 0x1d9c15f82e30fa9 0x191a3eac31b062e) (w 0x1d9c16381ab0f9a 0x2c3f582fb0dfa 0x147428f802b0096 0xd940af87e90906)) (q (w 0xdec3ea84e909ca 0x1dd422e869903b2 0x156c39a87810f16 0xdfc207854f0aba) (w 0x14dc3fb854d0602 0x7fc11e42fb8946 0x147602587f8881f 0x9fa2a6c7cd0c95)))))) (q (q (q (q (q (w 0x1f9c268464783fe 0x123425b84bd029e 0x156c251837f05f6 0xa9a17dc3010fee) (w 0x193c2c84301839a 0xdec23c437f8b6a 0x116c22e874c8fab 0x1d3c231875c8fcf)) (q (w 0x2bc06d47e78fce 0x1fd63fa83648fd3 0x4c425d81590475 0x1fe60b481aa8fef) (w 0xd8a3ffc1390975 0x2340714801870a 0x87610e853e9007 0x1ee2402c37f01b5))) (q (q (w 0x1f5c2ee47b98512 0x15dc2da81ac900f 0x202e06e85911013 0x372406c1370971) (w 0x1892407c2a50f52 0x204e2f088118c4e 0x181240ac64f0c05 0x205e2db86058c4e)) (q (w 0x18522e1c5750b85 0x206631086158cda 0x17422ebc5790bad 0x175c30c481b8cd2) (w 0x1c7c14e87768baf 0x19c63388558903b 0x207e22283150855 0x16d2203c3ff080d)))) (q (q (q (w 0x20242ef48218aee 0x117c234874e9013 0x2096121822e9047 0x1d821bec37d057d) (w 0x16fa413c76d08b6 0x20a62ee85bf8cda 0xac430986670bd1 0x125424c84d89057)) (q (w 0x8bc2bc85c6905b 0x198c306482f8b26 0x182a2c7c58f0c1b 0x15ec329460b8cda) (w 0x17722f1c5e30a1e 0x20ce15288318f86 0x15642da864f0ce5 0x16e241ac1ad0b6b))) (q (q (w 0x4dc12045b98af6 0x20e622282be906f 0x164a41dc60b0c41 0x173c13845798af2) (w 0xa942bec5dd0afa 0x172c33385988b9f 0x1340dd45cb8216 0x20fe2f382b0907b)) (q (w 0x1682420c7870231 0x1f6a2b8c10b0ae2 0x149a107c2b1041e 0x1f3c23b45a18946) (w 0x210e3e686208fb7 0x38a422c8130549 0x117438d4847817a 0x5ec0dc48498e3e))))) (q (q (q (q (w 0x21360bd84e89097 0x1702427c04d01c5 0x123427345c19036 0x202640482a49037) (w 0x1884300c66d0c01 0x214e334861690a3 0x6fa42ac1370975 0xa3c3624857826e)) (q (w 0x1c8c14786c090b3 0x21763db80dc90b7 0x172e3c085cb049d 0x1dc242fc4850db5) (w 0x85c0354861890a 0x1274251852480d7 0x19d6313867490c7 0xccc1c445938b26))) (q (q (w 0x21961b1836505ee 0x143c433c5770c99 0xad415c838890d3 0x18f6336863c90d7) (w 0x972436c2df06c5 0xa9a12ec25f021e 0x1534285425f8396 0x195e331865690df)) (q (w 0x52438c2dd06c5 0x48c3b1487385ba 0xd9c1b148758e12 0x84c10d828090ef) (w 0x15f62be82a290f3 0x21ee39e84650eb9 0x165c43ec6650ac5 0x5ac43fc10b0002)))) (q (q (q (w 0x19a432a488182c6 0x195433486309107 0xf341e8851b096a 0x6ac2d782a4879b) (w 0x16be0f3823887a3 0x158e2b285630001 0x8c22b2c01106c5 0x20840d446558b82)) (q (w 0x221e0c88180910b 0x9ca444c2490d61 0x5a437e4807900e 0x117c3a3488b8e4e) (w 0x117c38247478ee6 0x117c3a4488d8e16 0x117c3bb488f8eea 0x117c39d48918e96))) (q (q (w 0x9d243dc87b08b6 0x15ec2ec489383de 0x176612486a68af7 0x124244ac1230969) (w 0x15dc2e24491893a 0x225e18d83648b8b 0x226639e845d0e71 0x226e41187e70636)) (q (w 0x6fa2bbc5770bbd 0xa3c2be489d82be 0x227e0bd81ba8afb 0x22860a5815310e5) (w 0x8aa2bbc5770c99 0x7bc2be45c18b82 0x1c2c23086c89147 0x11062208838914b))))))) (q (q (q (q (q (q (w 0x208c44c4839884e 0x21be43781aa9047 0xa8c44cc8290459 0x19063278640914f) (w 0x22a644984df0baa 0x22ae0c981990375 0x18d2456c14b0375 0x171625a822b0b8a)) (q (w 0x18fa31ac1ef04e1 0xee41d048af8cd2 0x22ce2bd826e9163 0xa1a2a6c54d0355) (w 0x117c3a148b5817a 0x19942fc48b78ede 0x22e603986aa8bf3 0xd8a45dc31b0859))) (q (q (w 0x3c07148bd8902 0xb3c1f348bf8092 0x137c1a484b49183 0x15cc2ba863f0c66) (w 0x5a40d785b10b66 0x198c3194349890a 0x15d616d83648ae7 0xafa2d8c43f0855)) (q (w 0x10fc2134633887e 0x18fe00983e8887f 0xef415f4663801e 0x231602683609187) (w 0xf8a463c01307cd 0xcd421448c985ea 0x233608981e49197 0xafa454c4851151)))) (q (q (q (w 0xfa21fdc3fb0802 0xedc15f48cf85ba 0x78c08681e091a3 0x78e1c0837c83c3) (w 0x6aa1bec54d0a19 0x1341b243819042 0x443e85e68a9b 0x7b443f45e78562)) (q (w 0x7fc120487d83d2 0x23560ff828691a7 0x1dc2247c49d091d 0x1bea3a2c74508be) (w 0x11d237cc6f908be 0xae422a4845908a 0x189c328445388a6 0x19461ce83e288ab))) (q (q (w 0x14923d1c4070f45 0xe6c21483c18782 0x173e14785ce91af 0xfa246cc31b06b9) (w 0x20a415348c99192 0xbc34148db845a 0xd0402d46f78dee 0x232c21643418676)) (q (w 0x11ac03880d89197 0x237e0ff852a91bb 0x11d22c6c6690b19 0x214c33748e18f9e) (w 0x23962ac841911c7 0x239e17c82f30975 0x14ea474c31f084d 0xa02475c2190a42))))) (q (q (q (q (w 0x9ac28d48ed817a 0x20ec23c48ef89be 0x163430b48f187ae 0xc24051841e8b1b) (w 0x23ce05080d88c2f 0xfa23e0c7c10eed 0x22b40df48f585b6 0x15642c980da915b)) (q (w 0x15bc2ed85fe8b27 0x1392188c0010622 0x23e618b88f789f2 0x149a22ac4550c49) (w 0x156c37e462583fe 0x11e442883508dfb 0x1e7e3cf80d891f7 0x1e9247ec2890505))) (q (q (w 0xdc428448ff8062 0x240e1b884789203 0x1564335866d0c42 0x19b621788e08cd7) (w 0x183a482c0af0f3d 0x19d61eb85590cea 0x8fa337c66f0ab1 0xac2483c12f04aa)) (q (w 0x4c25c45ef8bde 0x19cc2ac4909896e 0x372327c64f0ce7 0x193c326490b80f6) (w 0x183e313860e8c9b 0x19da33ac07b0ce9 0x24362ac82750af6 0x1722334c6690cdd)))) (q (q (q (w 0x8b433b85c98bca 0x441f1490f8ab2 0x341ae491187c2 0x1f3c239435d86c2) (w 0x233c16e87ac88e7 0x245600880e29227 0x11da48bc5c90461 0x4411f491986e2)) (q (w 0x3c11e491b8026 0xdec23b491d8476 0x248603d80d8923f 0x902491c151047d) (w 0x4c425c49258022 0x17ae2f582b0924f 0x12f2494c3710fb5 0x1fb425e492b85be))) (q (q (w 0x19a42e847ed896e 0x9d2334c2730ba3 0xb041f24275815e 0x78c18b835c87cb) (w 0xc6421f492d857e 0x17b62f682b0887f 0x14fa497c319084d 0x24c6292852b0432)) (q (w 0x180a30cc6270c31 0x1ec11646038c9e 0x19e03383c48c9f 0x13921e2c5d104e1) (w 0xc6c48945d1863a 0x24ce21787da9227 0x238e2ac88e30839 0x10f43f54935814a)))))) (q (q (q (q (q (w 0x24e6164879a926f 0x24ee13b819302f9 0x36a49ec2db07c1 0x924153493f8062) (w 0x14ee251853a9283 0x87229ec4a30a79 0x128c29f421d8946 0x140e25085028a7f)) (q (w 0x132a266c49f0999 0x127c26744cb893e 0x134624f84d0899f 0x13fa282c4a10a09) (w 0x128428044ff8942 0x23ae25188ea8a03 0xc4a0b8c10302e1 0xaac18743138556))) (q (q (w 0x5ce0818172861f 0x14ba262c4970989 0x4140fb452f8936 0x7d608281f483ef) (w 0xe520f9c10503e5 0x40c0b74395855a 0x49e080812682df 0xb32092c1010249)) (q (w 0xaa416542cd8552 0x122608384888597 0x122a243c107090d 0x119c3d7448b820e) (w 0x241e04189068f5f 0xc422e5c6f30b95 0x40c44043118556 0x23c622e88f09103)))) (q (q (q (w 0x1f2247dc45f11f5 0x15b400047c988c2 0x15be2b780008adb 0x22b3c5670001) (w 0x15ac00045698ad2 0x15ae2cb810a8003 0x42a2cbc5990215 0x167408545998b36)) (q (w 0x42e2cf810a8b37 0x1562158c5e90561 0x189c2c445598cee 0x16162f285848b13) (w 0x17c22cec6650c55 0x19942d1459f8cca 0x16a633285a88b47 0x165a2b3c6670acd))) (q (q (w 0x199c15845978cce 0x15a633085688563 0x17aa2ccc6610b31 0x192400045e58cc2) (w 0x166e324859a8003 0x17f22f4c61f0be9 0x187c2b645eb8c3e 0x17b630f85ec8adb)) (q (w 0x15ba2e6c5db0b99 0xabc244456f8bb6 0x121e15784868913 0x1222245c2af0915) (w 0x12542434489892a 0x122e24a848a890f 0x23aa249c49d0925 0x11ac49045db8772))))) (q (q (q (q (w 0x17d623586748be3 0xa8a2fec2e1073d 0xc24472461f851e 0x15de2bb850c8c4f) (w 0x8b2315c56d0b79 0xedc1e046498b92 0x149c1dc852a8783 0x199616185e68cc3)) (q (w 0x1342333c831054d 0x180c1a9467582b2 0x15de2bb82a48c07 0xfa233bc56f0c11) (w 0x20c415148e585c2 0x24860cb850491d7 0x2516272894389da 0x18e24a3c07307a9))) (q (q (w 0xc42c949498bda 0x15bc2fb82cc8b27 0xc0c04f842a9297 0x251618d8944929b) (w 0xfa22f1c5e3054d 0xdc4239494f801a 0x14dc1cc806688e7 0x254e1d183e092a3)) (q (w 0x24c24aac2d5096d 0x12342724957891a 0x14dc1cc852492b3 0x21e04383e68a6f) (w 0x256e196832706a1 0xd541a8801f0add 0x257e19b831e92bb 0x10ea4b0c22503e5)))) (q (q (q (w 0xc4a2f2c5e50c36 0xc4e1aa8351003e 0xf9a30dc08f11c9 0xc9c26c48e585c2) (w 0xe7448849638662 0x18ee2b8863a92cb 0x14ea4b3c81308e9 0xb6425e453b8432)) (q (w 0x25a605d828085b3 0x12344ac83350ba1 0x25b610a820292d7 0x149a4b7c2870506) (w 0xa9a29cc53903fa 0xc7c21549718bba 0x25d60ff823a92e7 0x111e2238443057d))) (q (q (w 0x1394276833f1241 0x16642d581709243 0x25de04588e48b57 0x17e618985f9107d) (w 0x13124bcc2d707cd 0x84c10249499292 0x4ec4bdc241047e 0x90c153497d8112)) (q (w 0x1fce1da87f292ff 0x26061c9807707b1 0x260e20283fd057d 0xafa4aac4c712a9) (w 0x1e72206c40d0816 0x109a3cec3bd0676 0x25406e49858742 0x90c2d7409580a2)))))))) (q (q (q (q (q (q (q (w 0x23de18c88f68b5f 0x17fa4c3c20304fd 0xd5418980370ade 0x5ba189c2c91302) (w 0x14524c4c56b0b52 0x1bfa4c5c6710cae 0x123448446fd8dfa 0x7fc0bc827e8dff)) (q (w 0x263e13484de931b 0x264619f8337084d 0xa0219dc33b057d 0x7f4294499383fe) (w 0x2f414149958a6a 0x26660ff891c932f 0xafa4cdc2db096d 0x65c0be499d862e))) (q (q (w 0x1f1e16e87c6933f 0x145428d820b0a5d 0x251e1f889469343 0x268e00880070139) (w 0x254a4d2c2cd07a5 0x155a4d3c2b5059e 0xc6c1ae49a98bb6 0x74c0eb85709357)) (q (w 0x26be19a88c2935b 0xe644d8c5330a49 0x1ece18b87b29367 0x23424dac07b0f5d) (w 0x16ec0f948d1866a 0x16ee0f3851a83e7 0x137a4dbc2df06c9 0xb7c25d49b982da)))) (q (q (q (w 0xe8a4dec13b1377 0x10443849bf876a 0x12dc17e87ec90e3 0x270e00783e69383) (w 0x143a4e2c36710d9 0xb4c1b1445588aa 0x27261c883d4938f 0x11e24e5c39107a5)) (q (w 0x55426849cd88aa 0xce401349cf85fa 0xce6052841c804f 0x123a3f6c48d0fd9) (w 0x27460bd81bd0272 0x1174071808b0e0d 0x38a452c70b114a 0x156c38a49d38116))) (q (q (w 0xf9a4ebc71713ab 0x16a40b949d985ba 0x16407f49db8ad6 0xec410749dd80fa) (w 0x32c0a1818d065e 0x100c1f340cb819a 0x6361478832819b 0x1c52107c55b0e2d)) (q (w 0x1234276432f8abe 0x277e0af81ba8763 0x233c16e842506c9 0xf9c1da87f493c3) (w 0x1c2a4f1c8cf05ba 0x2ac2b749e5865e 0x71c2b549e7814e 0x2b42b649e98386))))) (q (q (q (q (w 0x206420d49eb8152 0x112c15f49ed88ee 0x92c151444b889a 0x71c085424b8516) (w 0x85414349ef8386 0x2ec14142158506 0xefc1da852493e3 0x27d601f81bc93e7)) (q (w 0xe7a4fbc17b0505 0x7c18849f9876a 0x27ee00981be8623 0x6fa319c3bd0c65) (w 0x12e2443c1bd110e 0x1341b149fd825a 0x2806199832093ff 0x280e27383370639))) (q (q (w 0x12344a14a0589da 0x14d4293494392b2 0x4b40dc453583fa 0x28c23380da92b3) (w 0xb4616882be940f 0x9243ba84090d55 0x282e2ad86de9413 0xef44884a0d8dc2)) (q (w 0x283e2208428877b 0x17ea508c52d0a95 0x11843e045998b32 0x16e40d545fb941a) (w 0x285602583649427 0x198a50bc0470bf5 0x38c05e8887084a 0x21ec41183190116)))) (q (q (q (w 0x20e44484a198bf6 0xa9250dc87b0eda 0x57c1478807900e 0x28760de81bf0382) (w 0x1aaa2e7c1c10b9d 0x8ac44784090492 0x57c44985d30b86 0x22340f785cf0376)) (q (w 0x46c009813507ce 0x286c1ce8747143a 0x2e438f86bf0116 0x21ec411809f017a) (w 0x229a50dc5fb142e 0x286c4e94a1f8492 0x17ec50b88231432 0x208c50b89d29433))) (q (q (w 0x198c50e4a1b8bf6 0x2f405c871f0d7e 0xafc1cb8a1b013e 0x21ec411876d1432) (w 0x1dd250cc5fb142e 0x22c16b83e7080a 0xb5e50c85fb1046 0x7bc2e789df1125)) (q (w 0xd8c40e89dc93bf 0x8bc08d81bd0022 0x79c2ee82810b7e 0x1b41248a1f0546) (w 0x2f4071807d0d56 0x17ec50b82d70e3e 0x207404489d6903b 0x1c7c50b80bd01c6)))))) (q (q (q (q (q (w 0x22c2fd481d8bf6 0x20743f389e313bb 0x207616b8a170eda 0x285c045876d13c5) (w 0x236a50cc5fb05ae 0x6f44eb81c10492 0x79c35588bf0112 0x38c140806d00fa)) (q (w 0xa2450c87e7017a 0xb5c50b85fb103a 0x26fc1f3481d8e3e 0x10ac1db833a917f) (w 0x221a179c2f3085a 0x44007854d1136 0x285c19dc5fb0116 0x226e40e826305ae))) (q (q (w 0x12144ef83cd0ca9 0x86410043cd83de 0xf343b9852b0a4a 0x1dc424786630e9e) (w 0x1c2c2a6831b084a 0x4e409a80130ede 0x2e435f8a1d0236 0x17ec44d80e3013e)) (q (w 0x207413182d7142e 0x19565008362879b 0x1fcc1f3489b8a9a 0x233c2a687f386c6) (w 0x1db42fd88db85ba 0xf343f382d7142e 0xb5c40e82630676 0xe7429542d7942e)))) (q (q (q (w 0x79c0f78773079b 0x149410c852a8fcf 0x61c43f4219873a 0x864100852a903b) (w 0x9243524219873a 0x170c115888f0812 0x1d1c4ef81ef0ba6 0x4c33183e7073a)) (q (w 0x1c6404f8a1d0236 0x38c05c86b9017a 0x11c22e87390116 0xb5c22f85fb10f6) (w 0x1ae409a8a1c8ba7 0x2f405c80e10e32 0xb5c22f85fb013e 0x3862e9888d10f6))) (q (q (w 0x223407080471005 0x117c39c85fb0ba6 0x8fa070c2d708ba 0x22407145d3826e) (w 0x277e2fd80e1009a 0x8bc26f84a90a1d 0x1d4c2df863d10ce 0x1eec47385dd0bbe)) (q (w 0x1d5434583890bb2 0xd9c0e0805902be 0x6fc181831b062a 0x22942a68363037a) (w 0x22c008800f00fa 0x1174071806d13be 0x3842fd804d05ae 0x14ac45487568953))))) (q (q (q (q (w 0x57c0c081130402 0x1d5a0c0c7550e0e 0x173c0f381ef0a56 0x109424781810376) (w 0x15343a983030636 0x4d400981390e0e 0x117442486bb143a 0x2f405c809f05ae)) (q (w 0x17ec070804d0952 0x233c212854c8303 0x2f419d818105ba 0x17ec070804d0952) (w 0x13404588da8303 0x1d8422e874d0677 0x38416b845b0302 0x282438540e18bf6))) (q (q (w 0x233c1da83e68303 0x59c2b642d785ba 0x15ec150827313de 0x18dc0f681e90f6a) (w 0x59e09184b50b8a 0x120c3f385c104e1 0x60445b812302ce 0xfa41f182c105c2)) (q (w 0x1bec375876b0e5e 0x7a6446882301c2 0xed6276899f09c9 0x22da254c2db0979) (w 0x120c16082e102ce 0x1d1c1ce821907d2 0x59e147888d1146 0xbce1b282f306c1)))) (q (q (q (w 0x15f22a6c1cd0351 0x90411f81e70486 0x3840e686fa8afb 0x47e08f887e8b83) (w 0x17ec06f882713c5 0x173e0e786848b8b 0x17ec06f89e10b89 0x17662d4856a8b8b)) (q (w 0x6a228cc8830a31 0x7bc11546bb8b72 0x17ec4ee80e28df7 0x266c3bd45c58b8a) (w 0x25023aac49d093e 0x1fcc47a4757839a 0x1db22bac2db0aea 0x1ae23a0c74108be))) (q (q (w 0xa9414786a501ca 0x7a23b0c1cd0eae 0x9c40f78747073a 0xa3c15285dd0fae) (w 0x1afc05e871f013e 0x8842fd887b0172 0x5417088b683d3 0x171437c811b0246)) (q (w 0x17040f4477b81c2 0x7a62fd85c501c6 0x12d426f88af0c61 0xd24242834f069a) (w 0x46c331839d0e8e 0xd2607086f910f6 0xe7424880e10769 0x1c7c2be813b0cc6))))))) (q (q (q (q (q (q (w 0x5a41a4434d90f6 0x22dc212834d0e8a 0x22342be813b0cc6 0x1c7c39e86bf03d2) (w 0x2f404f80e10df2 0x21ec2fd80e30172 0x73440341e98b8a 0x1be43a28169051e)) (q (w 0x3841da834981c2 0x4ec331839d0922 0x21ec22f87190afa 0x27c2be8663084a) (w 0x117c35c80bd0e32 0x21ec07180b903d2 0x22121a6c5fb0b8a 0x224c34485d5039e))) (q (q (w 0x57c0be81910682 0x264418c84eb084e 0x1d1c248888f1306 0x1d0407086f910f6) (w 0x1d2a0bec5c50e32 0x1ed43b043418ab6 0x86424184b50c6e 0x22dc1a4877b02fa)) (q (w 0xf8c16082e1000e 0x1ae407086f907d2 0x2e41a68719111a 0x38c04f887b017a) (w 0x17140f4845f0bf6 0xe7424883b4800f 0x27c05c86b90692 0x117c38c8007084a)))) (q (q (q (w 0x17ec07180bd03d2 0x129407085c510f6 0x5f62e2888e800f 0x1be443d824902cd) (w 0x1024352888d01c2 0x1c45b88e502fa 0x1b9c38c86b9069a 0x7a422f873f0e56)) (q (w 0x38c04f80bd0172 0x22c2e2887b0bf6 0x248421540078bf6 0x59e0cf850481c3) (w 0x5f6447855b1121 0x7a6005800d0979 0xd260af828907a1 0x17ec003804902f9))) (q (q (w 0x5f62988524800f 0xd3605c84490855 0x1c1a7c55b0eb1 0x13ae00884bc87a3) (w 0x11741e880070eb5 0xd3e1a7875a800f 0x8fa003c0070f81 0xedc1d043d18112)) (q (w 0x15f602480e28a63 0x283a2e0c1230edd 0x1a2e2c2bf0736 0x157c00345d58aba) (w 0x18c613e82408bf7 0xcdc27646f9837e 0x734437433789ce 0xcc01c867c8e57))))) (q (q (q (q (w 0x1b3c01786888e83 0xb241aa47418e82 0x1d1e1b886888e8b 0x6ba3b0c3750a1d) (w 0xe43d245b58b6a 0x1eee09188348ef7 0xf522e0c5c10e15 0xc642d847e780f6)) (q (w 0x1fce037885c8b63 0xa0a403c37106a5 0x59e19b84e702ce 0x16b2411c8b30ab1) (w 0x6e20b7c16f0ada 0x902413c1bb0016 0x87241ac1350106 0x22aa10ec5270cc2))) (q (q (w 0xb7c00a4849808e 0x21ee24684bc90df 0x9fa442c48d0971 0x5340dc488d8436) (w 0xb0425e488f82a2 0x224e14d89869123 0x228e0df8177110d 0x5dc452c4fb09cd)) (q (w 0x22ce02380e29153 0x22de0ba88ab0505 0x1b12446c2131119 0x4d40df48db886a) (w 0x264610982409283 0x267e1f185430a49 0x22fa4eec30906a1 0xc7a4efc6630026)))) (q (q (q (w 0x22ca18fc42d1196 0x4d412049e18116 0x280646d876893df 0x9fa388c4850e21) (w 0x5ec5024a09852e 0x285e5008776940b 0x7a450cc1390379 0x287609589f49437)) (q (w 0x6f250fc03f036d 0x5a510c009001e 0xa744f8401785e2 0x82402f896085e3) (w 0x27c62cf856a92c3 0x180e23283090c05 0x1e237800711c1 0x1efa511c309083d))) (q (q (w 0x12e217ec2fd05ea 0x205c0d64a258992 0x289e2a3823e902f 0xd82514c31b06c1) (w 0x199a515c385008a 0x1f8433946678492 0xbe426847e1890a 0x1ac41f88774945b)) (q (w 0x1e42518c759145f 0xfc439c4a338612 0x81411d47398d4a 0x5540a781bc840b) (w 0x23c616488f0946b 0x125c15482c31291 0x252601c87048587 0x5a200c4010c65)))))) (q (q (q (q (q (w 0x11ac3f340178282 0x18ce23189c88283 0x185a3f3c08f13dd 0xffc4a8461788ca) (w 0x24fe236893e92a3 0x26023f4c4670fd1 0x11ac485498188d6 0x242e230858a88d7)) (q (w 0x5ba431c8631261 0xb24161416f8206 0x24c622d89ec8587 0x240a08fc101023d) (w 0x11b4189490388be 0x113e22789508627 0x272a4a3c45d128d 0x10144d3446388c6))) (q (q (w 0x201e22f8806880b 0x11ca48cc45f1231 0x1194313445f88be 0x189e026889a88e7) (w 0xd520cbc1970a05 0x117416483730066 0x15a42c0803a9137 0x108e21183208077)) (q (w 0x14fe330853f0a4d 0x25ea2c0c009129d 0x9342b54951826a 0x269e217842892f7) (w 0x1f724e4c4850961 0x46c0de47dd89e2 0xb243c649cb8056 0x2411f49ed8e96)))) (q (q (q (w 0x12e416c84d093df 0x18ee31d84c4946f 0x1cf21e8c13507a1 0x159251cc68f06ea) (w 0xcdc2824a3b8096 0x1e0c08c4a3d89ce 0x1d74319874e947f 0xc2426f47738ee6)) (q (w 0x23c61b988f09483 0x872119c23304fd 0xe4428a421d83fe 0x113622683fa8a2b) (w 0x462119c233036d 0x7e408c4a43893a 0xeec1dc821e948b 0x291e0608282843f))) (q (q (w 0x26da524c0710c65 0xe7429249b78096 0x292e05d842a8a4b 0x2472526c03f037d) (w 0x291411e4a4f948a 0x17ba528c00f025e 0x156c3704a53935a 0xfa417a88c294ab)) (q (w 0xb8425d48c387c6 0x27be00589ee94af 0x139a1afc2d306bd 0x10b252cca3d0336) (w 0x4dc11d4a5b8606 0x297e1c589a694bb 0x290a530c1ef0459 0x290a531c88d111e))))) (q (q (q (q (w 0xa02532c25304ae 0xc42ca4a67852e 0x1d0c09187048b2b 0x29ae05086bc94d3) (w 0x29b639e83090eb9 0x1a9a535c0af14d5 0x1ad2353c07b00de 0x1ada35ac0a5015e)) (q (w 0x1c43834a6f8146 0x6aa353c6a70d42 0x48c40547079086 0x1c8c365806f005e) (w 0x1562421c6a30d0a 0x48c3c546bb8d76 0x230c2144a718e2a 0x8ba461c39d1196))) (q (q (w 0x7440e4a7380f6 0x229253ac1ad0352 0x150431248a582f2 0x734152421d843a) (w 0x29e612482a294ef 0x8c253dca51047d 0xd0c28241ed83da 0x29f601c873c8687)) (q (w 0x37253fc0391015 0x183c3b94a818072 0x14a60ff85288ee7 0x226612488990ead) (w 0x1b42541c12b0379 0x73435d4a85805e 0x5ec52c8826950f 0x2a26041823e94b3)))) (q (q (q (w 0x5ca527c907149d 0x2a2e0d481ad003a 0x174a546c1391255 0x49c0d44a8f9442) (w 0x5540ac8a8e9523 0x20364068137146e 0x2a4e25c8a35146d 0x2a462b585a31521)) (q (w 0x13da284c32d0a11 0x10d43ed44f78662 0x2a5e32084da952b 0x6f254cc04b110d) (w 0x2a760258a9b826a 0x289254fc0ab0ac5 0x11844754a25825a 0x2a8618b84e888c3))) (q (q (w 0xe7a551c1d90ec1 0x6da330c52b0cc2 0x8c40dbc02b0236 0x2a7e0538a9e954b) (w 0xce2553c37714a5 0xeb42974339886a 0x168e2d1856a8a5f 0x8c2554c1ef0789)) (q (w 0x15aa555c1af01ae 0x1d42b14aad953e 0x208e0b48822955f 0x146a558c48b0969) (w 0x121c297c5170a5e 0x15ac2b8859d0cbe 0x197e01a856c890f 0x13120b0c1610351))))))))) (q (q (q (q (q (q (q (q (w 0x63c286850b05da 0x1a9c3684ab38316 0xdfe1bf81aa956b 0xac6158861307ed) (w 0xfde0c8819b09d1 0x146a309c16904dd 0x5644934ab7890a 0x20c64188300924f)) (q (w 0x121433788af09bd 0x7de31581f69573 0x2d62b485870169 0xf622b4c04b0379) (w 0x1bf2154c2a9055a 0x46c0d38587837a 0x7da315c1c10056 0x28620fbc10500c6))) (q (q (w 0x7541534abb8096 0x13f42744abd848e 0x2afe164889489fb 0x2932560c2450ad5) (w 0x5e427e4a4d82f6 0x2b0e02581be89fb 0x1d1a558c59d1561 0x20ac1fc474786f6)) (q (w 0x20ae26484ba87f3 0x97a562c0f10d1d 0x6ea12fc7c30bba 0x1b22563c17503b6) (w 0x222438a49499292 0x1a9c039869c9593 0x4a40de4acb878e 0x7344194acd83ba)))) (q (q (q (w 0x2a8627c8aa0959f 0x107630c83c90839 0xb624cec99d09c9 0x10743cf4ad18266) (w 0xf5220ec8e10b16 0x23843cf860f082a 0x13844af4ad38b16 0x2464409830092bf)) (q (w 0x10e421b85ee95ab 0x1076057841c95af 0x205e09188170e89 0x8fa098c1310409) (w 0x6b4153811b0486 0x1d3403d8708840b 0x2b664148a728e9b 0xa9a56dc2e70599))) (q (q (w 0xc9420f4ad995b2 0x10cc33787db10a6 0x10409d886e883f 0x139a437c0190106) (w 0x2bc3804add82f2 0x2b86445878e95bf 0x12d2571c13b091d 0x9142b84ae58592)) (q (w 0x2c4059856c95cf 0xafc27c899c8163 0xe361c685e68167 0x185a13ac16904e9) (w 0xc3421044f9886a 0x64408c430d815a 0x267609189c88c2f 0x2ba639487e90dc1))))) (q (q (q (q (w 0x2bae38c80390d95 0xdf60af84ef06f9 0x2b4e1f8807115a5 0x2561ad85850129) (w 0x1d6a1afc32106bd 0x1d22576c6b307e2 0x1f3e3e7847706e2 0xed2577c3f10d59)) (q (w 0x244694af18636 0x18fe31f823e95e7 0x1da257ac9f310c5 0x2bc3b44ae995d2) (w 0xbc34d4af78e52 0x2bee4e083e695f3 0x1a1257ec04113c5 0x364017868d015e))) (q (q (w 0x1d5457d4aff81ba 0x5a43c84afb85b6 0x28b41b14b018e52 0x2c160078a369607) (w 0x4c257dc4a515f5 0x127c25b4131821e 0x2c2616d83e6960f 0x1d82585c2db0fe9)) (q (w 0x1af2326c1cf0c9a 0x6aa35ec8f30f5e 0x24844c24761900a 0x1d1a402c2b90632) (w 0x1c6a4c2c36706c6 0x1d2238dc6a307e2 0x108a586c6990066 0x6841a14423866a)))) (q (q (q (w 0xd0e1108aca8343 0x2772234c4690e89 0x116c19c474588ca 0xc36233830c8673) (w 0x18ea22dc46d14fd 0x40c4c44467892e 0x13de24c84f68c77 0x21f2084c1091565)) (q (w 0x11b43bd487d820a 0x117622e891e8ef7 0x288a236c46d0b25 0x11942ca459388ca) (w 0x16561b9835288cb 0xe841db82b912e5 0x2f44ef491f863e 0x3445f4973811a))) (q (q (w 0x46c11c48bf8b02 0x27760c8817e9313 0x1b124efc81508d1 0xaa43964a23814a) (w 0x67e0cf8a3c8553 0x28da396c1291095 0x40f9484b826e 0x7ce2ff830e8003)) (q (w 0xd8253fc37b0d35 0xfec4884ab38366 0x2c121fdc39d087e 0x266c2548afb029e) (w 0x10fe0508270829f 0x4142cb85a5024d 0x165e21a8766824f 0xafa2d2c1750231)))))) (q (q (q (q (q (w 0x1b3a4cdc2cf103e 0x7fc3304acb86e2 0x2c16224842895f7 0xde41d4820914a5) (w 0xa8c470841f078a 0x6340528a950672 0x1f0c2ee828f086a 0x172a052c58b0c32)) (q (w 0x112436148e18986 0x2c3e078869894a7 0x146a0fac28b03e9 0x2ada588c105020e) (w 0xf042284ab78722 0x262612189889627 0xbca1c6c3930719 0xb7c2484b158636))) (q (q (w 0xed618d8897076a 0x1fda495c13b1255 0x15744a24b1783fe 0x2c6e09a8a989633) (w 0x17562ea85fb0f2d 0x6f40df81510b49 0xb5c1d188ce8bf7 0xe8e42c861285af)) (q (w 0x2702309c1cd0359 0x73428549c1960e 0x4c64938130960f 0xb54493c9c305b1) (w 0x2c7e0e081b8963b 0x24821a1c3431569 0xf061e0886311a2 0x1da219ec33d09c9)))) (q (q (q (w 0x343e248639446 0x2346018869a8f8b 0x1eea23bc5d508ed 0xe2c49a49218072) (w 0xe2c23949359222 0x16d2511c74b1222 0x2c4a2dac5d50246 0x25ae4b5848d067e)) (q (w 0x14fe08b849d0a7d 0xdc4499c5d51265 0x2c4e2ea87da956b 0x1da421789350d89) (w 0x2c8607489358baa 0x1b8407a84650d35 0x1da43a589351642 0x119455a877688cb))) (q (q (w 0x11ee23d84658e96 0x19b249ac3710e75 0x11ec232877707d6 0x11ee2ae84658baa) (w 0x2422336c5d50f85 0x1ae23e1c49d093e 0x362484c73b0672 0x1dd2417c5d5105e)) (q (w 0x10bc3e7447b88f6 0x25e223dc47b0baa 0x7341504979811e 0x175456587da8543) (w 0x11942ad847a8fb7 0x11ee2468b1c88cb 0xa9a55ac135047d 0x175423a4b1d9592))))) (q (q (q (q (w 0x20ce2ea883288eb 0x114a475c5d511d5 0x1754567445388fa 0x288e5118790959f) (w 0x2c8634981230d05 0x23922d2c1fd0b49 0x16941404b239442 0x4e44fa45a58506)) (q (w 0xf961c583e493eb 0x1dbc38589210da9 0x11f42b049218baa 0x2c9e17087fe964b) (w 0x12f2415c12d1055 0x1d5a594c2e10272 0x1cf438286a512ce 0xe43f949678baa))) (q (q (w 0x60436a86ab039a 0x274a3f9c5d50e16 0x2dc4f049d3816e 0x2c962af8b249657) (w 0x288c1f5845f0eed 0x117e2178b250e96 0x1da2511c5d51251 0x1194393445f88be)) (q (w 0x2cb6494871e964b 0x209a1dec3b70779 0xcd44264b2f8382 0xef4228484d867e) (w 0x2c9422f847d109a 0xf04226847a88fb 0x184a1e0c48d0f86 0x1d2436f8a710072)))) (q (q (q (w 0x3a42ea86731042 0x117c23e83c10dfa 0x25e422543c188a6 0xf040ff853f089a) (w 0x20c21e0cb2508a6 0xf042b0444b8baa 0x1c62226c55f0783 0x1134232842f165a)) (q (w 0x29a454344658baa 0x344141447b8baa 0x7340d5447d816e 0x11f40af89d30056) (w 0x17542ac85b90dfa 0x14fe01c870688fb 0x11ec0e68a231241 0x57c37e87c513a6))) (q (q (w 0x1f6c29f891888f7 0x259c23e87f3039a 0x10bc23d83eb0812 0x2134274815f0dfa) (w 0xcfc1e0845308ca 0x25ac1de8451066a 0x103a229c44d08be 0x119427e8a65011e)) (q (w 0x114419f833509ca 0x117c22683c1077a 0xef62ae833f88a6 0x19c21e0c55b0e4d) (w 0x76442e440f8baa 0x1dd2226c5d50062 0x1d2421785d51252 0xa9a1dec3bd08a3))))))) (q (q (q (q (q (q (w 0x17543e74453965e 0x11962ea88e288bf 0xef223dc29b1319 0x6da19fc33f0ab6) (w 0xa9c06e822f0382 0x17543da835b0b92 0x3662ea80d8836f 0xf4a06ec5d501b9)) (q (w 0x175423c43bd8baa 0x36e2ea80da87a7 0x106a23cc5d50fa9 0x175420c441b8baa) (w 0xf5e2ea83d68833 0xf521ecc5d507b1 0x175421043d58baa 0xd4e2ea83528843))) (q (q (w 0xd421aac5d506a9 0x17541ab43518baa 0x11f62ea880e86af 0x202a274c5d50f49) (w 0x175442244fd8baa 0x19c62ea88f28a7f 0x1562383c5d5121d 0x175433745598baa)) (q (w 0x162e2ea858a8cdf 0x2572339c5d50ce5 0x175448647a58baa 0x1e7e2ea879e8f87) (w 0x17e23e7c5d512b5 0x17544d245f98baa 0x1f4e2ea87d28fab 0x262a3edc5d50fc1)))) (q (q (q (w 0x175433347e18baa 0x1fce2ea88428ccf 0x208a1e2c5d50789 0x175454a480b8baa) (w 0x208e2ea8ab8901f 0x107235dc5d50d75 0x17543dd441d8baa 0x205e2ea88168f77)) (q (w 0x19a220fc5d5083d 0x175447f46698baa 0x6362ea818c9063 0x2b4a04ac5d50129) (w 0x175455448438baa 0x1d862ea8760908b 0x1652326c5d50c99 0x175435e45958baa))) (q (q (w 0x21362ea8afe8d7b 0x2732154c5d50551 0x175412f485d8baa 0x19ae2ea866a84bf) (w 0x2a02471c5d51209 0x175405248f38baa 0x8dc00481be814b 0x17560048940846f)) (q (w 0x1bf247fc12309f9 0x183c1eb49058376 0x1a9c1a186c8921b 0x1a9e3f987008687) (w 0x29ba2c7c58f07b1 0x1a2a3f9c0d90f5e 0xc406e468b950a 0x14340c78466921f))))) (q (q (q (q (w 0xbc06e49218a1e 0x22fe00488be9253 0x17ba208c41108ed 0xd521f9c3f307ea) (w 0x2a3c37e43f58582 0x29dc15182430382 0xcc42864941854a 0xddc310864b08ee)) (q (w 0x256e04789d886ef 0x25761b4843308ed 0x792028c37b00a1 0x28406d496780b2) (w 0xdfe1bf80dc92d7 0x25e63d3862107a5 0x179e1d580650bcd 0x20720d4c13f0351))) (q (q (w 0x6ac02e8021027e 0x16e406e80db035a 0x11da40ec20d06b6 0x5a43cc485190a2) (w 0x119e0a484668f33 0xa924c5c1a91521 0x20763da82a7103a 0x8124d2c57901b1)) (q (w 0x1562102c7b50b72 0x156c29d49cd86b6 0x704419453b8aae 0x27660b487c293a7) (w 0x2362511c2891065 0x25ca17bc2f705ea 0x182c1ea49739332 0x2a0609a8ac294df)))) (q (q (q (w 0x12f232ac65506c9 0x25cc11f4a85826e 0xe4423249738116 0x2a46128823c950f) (w 0x1a6254ac3910841 0x1e3a554c6b101ee 0x16342104ab9890a 0xcd619a831c8b1b)) (q (w 0x2b4e303835b01b5 0x6441908ab302fd 0x2bfe14d82829567 0x2c960c7818904e5) (w 0x25c2569cad306a5 0xbc06d49718cda 0x2cbe03d84e8965b 0x25c2598c09f0f3d))) (q (q (w 0xd9c5894b338486 0x1af43f9871c966b 0x1fce21784768d7b 0xa9259bc17b08a5) (w 0x219c3394b3983b2 0x2cf6307858a9677 0x171a59fc1d90a19 0x2cf41ec45c7934a)) (q (w 0x2d062e48558934b 0x36a5a1c07b0f3d 0xe45a2c58b0af2 0x146628c866e968f) (w 0x2d26081810709bd 0x36a5a5c8150ce5 0x19ca368c6d10d16 0x1f7c3394b4d8c82)))))) (q (q (q (q (q (w 0x97e124825e969f 0xd841b1831505a1 0xdec23b42d18ff6 0xd0e07b834296a3) (w 0x23aa5a9c1391585 0xc941874b558512 0xfb41f785ee864b 0x2d160158b4496af)) (q (w 0xfc41e9883b0c65 0x2d6e0ec883296b3 0xb24486c90d0b15 0xd8c17a89ae96bb) (w 0x12143f042f586c2 0x26be5a684de86c3 0x118c1eb874d0da5 0x2d7e56786fc969b))) (q (q (w 0x1f0a48bc9170ab1 0xea41ca4b6183de 0x1fa21ebc3d707b2 0x2ab406d4b63939a) (w 0xd6c1228247051a 0x2d962ac89711066 0x2abc138828b0ad5 0x2a7c5604b6781ae)) (q (w 0x21f45b3879f0e0e 0xdc560c5590af6 0xa9c5b2828d048e 0x2d9633685dd054a) (w 0x238a1fac3f507cd 0x11245254b6780de 0x2da618d87a09497 0x5ec0dd814b0fc5)))) (q (q (q (w 0x2db6039889896d7 0x13f25b7c4770eb9 0x9241174b71805e 0x9440fc823c96e7) (w 0x7040e6858696eb 0x128c250855696ef 0x1ec2c7846a8943 0x1ddc403874a8b1f)) (q (w 0x2186430876e96f3 0x19e25bdc289159d 0x21dc3674b7d87e2 0x1a741f8866b0fa6) (w 0x1c52f83d48d9f 0x2bb45bfc40f0c1a 0xd3c367879f013e 0x8d44f7806d0ab6))) (q (q (w 0x224008808f0106 0x1f4a11ac55b0eee 0x15bc5ab46cf95da 0x1da457686329703) (w 0x1f04207860d0f2a 0x20c036855b069e 0x8d60ff8235011e 0x2e0e02d819502fd)) (q (w 0x8d25c2cb3b0a1d 0x2dec14142358abe 0x1d1e3a38a3896f7 0x139a51cc1c112e1) (w 0x7ec5484b8782f6 0x2e261b887389523 0xd525c5c1cd0a1d 0xbb42334b8d86ea))))) (q (q (q (q (w 0x53443c811885db 0x4dc0f488a290f3 0x78c4e3892c971f 0xd941998362925b) (w 0x1f9600987e48667 0x8fa4e3c02f0d31 0x444694b91846a 0x151c2684b938026)) (q (w 0x1fde3fb84bb11ce 0x87421285511325 0xc8424788df0a4e 0x15825cac99903fe) (w 0x30414e829914ca 0x19842718647050e 0xd943fb8b95112e 0x22400483630666))) (q (q (w 0x26640ff800f011e 0x106c5b747f79726 0x17742f086151022 0x150429483010716) (w 0x11ec14c8561142e 0xa1c446809f1486 0x266412184e30c8e 0xc0c09a86fd025e)) (q (w 0x7fc120800b112e 0xbec10e42999726 0xd9c26982990a4e 0x1f941998365172a) (w 0x1fdc120800b0276 0x8765c9899903fe 0x87610e8b931179 0x1d2214cc00b15e5)))) (q (q (q (w 0x87614c821d0682 0x168220dc44b0df9 0x64c43c85299486 0x86c0a681ff11aa) (w 0x7fc11e82411326 0x64e13d8826829b 0x65c28181131125 0xb7418a83648437)) (q (w 0x2e4411d427b8096 0xad41cb8a0e8a07 0x4bc12b85028a83 0x16c00c80f88b43) (w 0x14a6294811881f3 0x1bf23fbca6f0bb9 0xa744b448798602 0xaf615e8540911b))) (q (q (w 0x16aa2a0c8f71009 0x9f411b45ab8206 0x86e10d84fe846f 0x2d3227fc2ad0bcd) (w 0xab41c645e7878e 0xe360c48798855b 0x2592201c40312c9 0x12c54147998812)) (q (w 0x224e001815c900b 0x1bf2459c07d1165 0xa5c521483d907a 0x12c58142978536) (w 0xb7c3ff8abb02aa 0x15562aa828092d3 0x193c148801b03ed 0x1724151846b0be2)))))))) (q (q (q (q (q (q (q (w 0x29ca4c9c7b506b6 0x1fec4384a0f8c56 0xb6c58589c294cb 0x1b82537c4a903d2) (w 0x2bb41e948d191a2 0x9244754a73878e 0x1aa403787089507 0x27f40aa89589577)) (q (w 0x1aac5b3871e92b3 0x27f636a875d0e16 0x1da2491c14b1245 0x1bc3cf4a339466) (w 0x1d2c5198b7895e7 0x2d3612188ea9607 0x36a5b7c1d90cf9 0x5444ba497992f2))) (q (q (w 0x1b52396c1290e5a 0x199c3524a7d94fa 0x216642c872896f3 0xef25c8c0f10d35) (w 0xdc43a54b958592 0x10b25ccc50f172f 0x1f8a298c42b0a62 0x1cc3564b9b8026)) (q (w 0xc9c15585f8973b 0x1a044194b9f86a2 0x840c285aa9743 0x32a2d5c27104de) (w 0x175c31a40cb85d6 0x118c04b83d885d7 0x73c40b40978722 0x1f743c745d78066)))) (q (q (q (w 0x130c26086f30e6a 0x18d6287850d092e 0x1c7405186b50d6d 0xa3c35c46b594d6) (w 0x1c1449f86828d6f 0x1e7c2c5807b0af2 0x19a60b486688e3b 0x1c22354c2490d51)) (q (w 0x1ec38a47dd95be 0x2b7e1ba8b3e94d7 0x191a5d1c1cd0a19 0x1dd25d2c19d032a) (w 0x2b5a5d3c7490cd6 0x2ea623b87d107de 0x2eae36180e70d31 0x91c4f481610ad5))) (q (q (w 0x1e40f64161848a 0x52409f84b080f3 0x5c54f857e83db 0x2540d680db00a2) (w 0x73c2dc835b0b0a 0xffc1f14017805e 0xbf449340518732 0x1c8a04ac48d05aa)) (q (w 0x1c4a16ac725090a 0x277c2c842fd8e22 0x15fe48783730062 0x6fc2c2c0130ca9) (w 0x5a43fe4711809a 0x277e2d68172924f 0x163a2c0c39d0b01 0x2914120458f8056))))) (q (q (q (q (w 0x13941be84ec93d3 0x2a2612c8a8886fb 0x12de25b85451381 0xe6c05f84470fd5) (w 0x108205fc2b5162a 0x15f24e0c391015e 0xd1c10e4bad8112 0x2ec60e08b32975f)) (q (w 0x4411c4bb3837a 0x874298836504fa 0x4d4561804b068e 0x1e3c411878a976b) (w 0x124c4958ac302be 0x140c1a3821d0a3a 0x2ed41818793026a 0x12c09a8bb30a06))) (q (q (w 0xc3a5d9c347043a 0x1264194818f0b32 0x262c14986c08653 0xca426d8495090a) (w 0x1aec00f8101027e 0x19042ac85b90356 0x14a2ccc20d0ce6 0xc9418786930656)) (q (w 0x22042ff81ed028e 0x146c24d83930ade 0x5ac13f81e70a2e 0x1664081815f09ae) (w 0x19bc44186730fbe 0x20cc1448971041a 0xbc40e40538556 0xc3e36e8697028f)))) (q (q (q (w 0xaac029877f0de2 0x1ccc18740538ab2 0x9fc1c985ba8557 0x208c0f6815f1102) (w 0x220c33987df090a 0x51c36c430f8cde 0x25c41068559061e 0x19045a488330512)) (q (w 0x2cb4366432b8ce6 0xc3c349432b8656 0x1564155832b0d0e 0xa244b8820d0da2) (w 0x19cc3208b491066 0x2f43688053105a 0x1904209809f0176 0xc3c15540538ce6))) (q (q (w 0x1a2c24c82af1316 0x6ac26e89af0306 0xa24141815f02fe 0x8844b88833041a) (w 0x2d242ac85b90dfa 0x2eb418186730c82 0x160c11080530a62 0x124c495858b0af2)) (q (w 0xd1c10e8bb30dfa 0x14e5d986fd039a 0x2eb20a3c1cb028d 0x51c36d417f817a) (w 0x1cc43be86ef0d2a 0x1bf40bf855900a6 0x47c54540539766 0xa4c2d686930522)))))) (q (q (q (q (q (w 0x15b416f8ba1039a 0x1a44343867f0cf6 0xac0178035112e 0x16e436880db00ee) (w 0x162c2ac879f0af2 0x27c26986fd04c6 0x60e18d85310176 0x244f78a270ce9)) (q (w 0xb7c4de88e7112e 0xaae18d835d0276 0xac5b48b190711 0x60c33e81cb06fa) (w 0xd9c15584910a82 0x1bf4029831b06ba 0x5fc1a3821d1766 0x4431884ec80a7))) (q (q (w 0x225c29884910026 0xd1c10e831b0556 0x17ec43c417f8082 0x90411f81f90486) (w 0x1ed41b280130022 0x7e413041838ab2 0x90411f801902ae 0x1f4c3e04157802a)) (q (w 0x13bc5d14261945e 0xa6c37e85570557 0x2dd40ab8119026a 0xd3c1308083120e) (w 0x192c1c283670082 0x1dd2130c55b0cda 0x4d443c42af8fa6 0x6404e80150486)))) (q (q (q (w 0xf0c1578a310106 0xd9c0208261077e 0x1fec2ac87b5070a 0x9861c184410ab6) (w 0x10413083590305 0x4542ad8a3e8307 0x60c130c1170222 0x27412c87968307)) (q (w 0xeec36780830032 0x20441e983eb084e 0xf0c2a542af8b16 0x20c00c8259013a) (w 0x16842678aed061f 0x62431a432b87d6 0x7345678ba3041a 0x4d437e83010a9a))) (q (q (w 0x20c00c80150236 0x16e43da832b1462 0xe9c336864b0ab2 0x1e342c5881107a6) (w 0xe0c02082af06b2 0xd9c1c287870ff6 0xd1c10e84931256 0x1ddc49983850eee)) (q (w 0x5fc1b383850306 0x2dec4ee8b8282ff 0x90c48d41838dfa 0x14c020817f06c6) (w 0xc0454d86fc82ff 0x15644b887b50382 0x14e029817f0082 0x2e120bfc5470a05))))) (q (q (q (q (w 0x12fc1b382af839a 0x27bc121844a8657 0x147437e832b10da 0x8744de892b0926) (w 0x151c266432b868e 0xd7a1acc32b02b2 0x133a1aec2b305f2 0x1d421afc4cb0b42)) (q (w 0x12543af877f0a2a 0x2a543b443838936 0xd8c17c835e877f 0xcac1ac89ef1236) (w 0x7e429e854a86b3 0x157c48e886510d6 0xd8c1a3821d0ab6 0x15821afc9ef1236))) (q (q (w 0x246c1ac835f117a 0xadc522435f93de 0xd7c2ae88a50712 0x8741958491123a) (w 0xccc1908363068e 0x27bc48d836500a6 0x4bc4498a7a856f 0x78415b810d0222)) (q (w 0xccc190851d06b2 0x27bc48d836500a6 0x19540fc8924856f 0x12c09a851d0bf6) (w 0x5d408881e483f3 0x4d456181f9037a 0xadc121841b0096 0x1f4c3b941f980a6)))) (q (q (q (w 0x56452242b78b16 0x56624f823f0482 0x1b0a195c68112e1 0x210c21a86df01ce) (w 0x1c0fc87590ece 0x28c43ba86b100a6 0x1ac452486de86b3 0xd7e3ac87930ece)) (q (w 0x29d400084ad0a35 0x93404b801b0152 0xc0446e881d041a 0x1b7c1c881cd159e) (w 0x1e4c3b386f30d62 0x8843c587590e6a 0x162c307857904c6 0xe0c2ac85b90f6a))) (q (q (w 0x3bc029866f1106 0x2ebc37e81f906b2 0xa9c1218a4e812f 0x25c2ac87b50382) (w 0x6460c88a4686b3 0x6440ef811106b1 0x14c0e088330512 0x25c0fc80f101d6)) (q (w 0xa43d981828223 0xa0a0c1c0410032 0x16c0c1819d032a 0x14c07880c10222) (w 0x7e4020801901d6 0x8344704019812e 0x7345678301170a 0x15643da82210f16))))))) (q (q (q (q (q (q (w 0x2b3c0c78ba28223 0x192c00c83670222 0x1bf404b80930cda 0x28c458b82b68033) (w 0x14c1b38385145a 0x55c036886f137a 0x6416f80410276 0x10400c886d03f2)) (q (w 0xd74268401983f2 0x90c1e8835e812f 0x6f40e08a3112e2 0x6409a858b0c1e) (w 0x44602981f90082 0x2acc51d82bb13d1 0x2b345268ac3070a 0x1045638135037a))) (q (q (w 0x55c57d811082af 0x2b3404b89bd091e 0x7e452680530082 0x8e204bc019026a) (w 0x44630b8a4504a2 0x20c0888117147d 0x2b340de8ac7012e 0x10400c81351586)) (q (w 0x156c420401983f2 0xc3a088c115012f 0x1f9419987fb081a 0xad426741158082) (w 0x55e04e80f100d6 0x19b456e864b0555 0xccc1b283670642 0x246c2488a510fca)))) (q (q (q (w 0x10402989990a06 0x14e37e801903f2 0x14c0c1c2430835 0x4ec0bf89bc80a7) (w 0x442029c01900a6 0x14c08b80190b42 0x6f45d8850280a7 0x10400c8053026a)) (q (w 0x228c04b401983f2 0x14e02581350032 0x9e01381a109c9 0x54456683d101f9) (w 0x12c09a81bd00a6 0x79402c8a3a80a7 0x8fc087804b037a 0x4d4451813504a6))) (q (q (w 0x2a2400c80530096 0x51c2ac4053826a 0x4462ad8786812f 0x96404181570229) (w 0x14009812f0276 0x1cdc37a8016822b 0x1a6c39485590fa6 0x1ac07287770dc2)) (q (w 0xd9c48e811510d6 0x444206809d0fca 0x2c19980190dfa 0x2a2400280530026) (w 0x5e2ad82590106 0x104035c91b06c5 0x1f4c23c83670d0a 0x204400b871f0e36))))) (q (q (q (q (w 0x1dda04ec0190b16 0x156c57641118ab6 0x246c1b183670fa6 0x25ea08ac0170092) (w 0x1acc39b88dd153e 0x156c3c286f50dc2 0x454567828d041a 0xd3c04e841b0222)) (q (w 0x1bf42c58579002e 0x5e029818300a6 0x1ae3e9836700d5 0x159204ec2430655) (w 0x12443241158012 0x45e4ad82dd0abe 0x46c2ad8af90359 0x1f642ac823f0b72))) (q (q (w 0x5c0478681022e 0xfac3e981a30abe 0x2742af801712b6 0x157c00b409d8346) (w 0x45c2a4895a822f 0x4be0478afc822f 0xfac0354147802e 0x104251849f0a96)) (q (w 0x2740a3809d022e 0x15c1b140418abe 0x23c16e8865002a 0x4d40de805312b6) (w 0x4ba029c55f0096 0x14c37e80410eda 0xb74432406b8abe 0x276035855f12b6)))) (q (q (q (w 0x27402480970da9 0x1dac397806b0d1e 0x1bf42af80410dd6 0x5e2af801700a6) (w 0x233a020c1cd10b9 0x4d437e4053811e 0x2762ad86c480d7 0x1ae208bca210df9)) (q (w 0x734482412f8cd6 0x7644b841478382 0x60e08788cc82af 0x24420c8c2c10b1d) (w 0x3c275419595ea 0x7a409c8a92833b 0xbfc0ad84d083bf 0xa9c507846a82b7))) (q (q (w 0x7e63da835b0b92 0x1b0a11ccb7712e1 0x1be4071409d813a 0x224155c047026a) (w 0xc0440989028577 0x67e0cf84e685ff 0x2c187c00f13c5 0xccc15f432b8952)) (q (w 0xff41cc891086b3 0x12740248b0a86bb 0xf0e0ec869a86bf 0xd6616d875506b1) (w 0x1dba20dc8190831 0xaac4be444195de 0x185a24eca850022 0xf4412089230426)))))) (q (q (q (q (q (w 0x128e0fd8660893f 0x127a256c55f0e4d 0x115423b449f8362 0x70409a81b888ab) (w 0x21fa265cae102be 0x1e0439a86f3048a 0x8c40a1805d0e2a 0x7040dc811b0456)) (q (w 0x132c2ac85c90e2a 0x2b840b6815f1066 0x9a4135878f02ca 0x92c556405d8e4e) (w 0x1336124844a8997 0x17ba26bc1c10ccd 0x1c3e9843106da 0x162c408895d07e6))) (q (q (w 0x1e542ad879289d7 0x1e7c03084208a2b 0x14762c586190152 0xc0c217885106a5) (w 0x109a216c42d0852 0x1e9c18186210fe6 0x10b404f80db15a6 0x1e7c133822c885b)) (q (w 0x14f62ac85c900de 0x150600780090fc5 0xdc42a4c3cb06a9 0x84c41b45658cd6) (w 0x160e03f85d28427 0x163e18d82dd1429 0x52e0aa814b0975 0x1c1a2ccc19914c5)))) (q (q (q (w 0x16ee3cf88eb04ce 0x6e452e859904fd 0x141c35d4599826e 0x141e33987df1392) (w 0x1ac22ffcb4b0e89 0x1f9c37e46318abe 0x19f643d85148ceb 0x19fe2188433107d)) (q (w 0x1c12340c3cd0a29 0x1d22343c6830062 0x1b52345c6990062 0x181c1aa46918fa6) (w 0x1a6422e87748d2f 0x1ae645c870a88bb 0x23fa318c06f0c61 0x1b06017878d039e))) (q (q (w 0x1452368c94f01c5 0x121428a452b8a56 0x120c289852a8dbb 0x195c24345138716) (w 0x173e2e786a68a57 0x175a293c5270a29 0x1b744d746a786ea 0x1e3c2478655079a)) (q (w 0x1e2c0af817b04fa 0xb7402583650606 0xf341878ac2879b 0x312187c04b0f06) (w 0x12c3c188970676 0x155c3cb40c585ba 0x136428b84ef0a5a 0x103c33986570c82))))) (q (q (q (q (w 0x7bc24288450512 0x2c6c10c87150a2a 0x1e3c24786550846 0xd94181809f0f16) (w 0x31439382dd0096 0x2d0c38a40c5861e 0x1d6404f83c70032 0x1b7a187cb53018a)) (q (w 0xf36015804d09d2 0xa241e689d30375 0x9fc0f389168377 0x46c54087150376) (w 0x12c45641bb9586 0x28fc02588aa879b 0xf361e682150506 0x2ac42b5430f861e))) (q (q (w 0x18bc1488293157a 0x18a4310853f0f6a 0x11dc1c883cf0792 0x3b43ba84351262) (w 0x1a640dd80730d62 0x134c181836700b2 0x46c3c587590e2a 0x19541b283630ece)) (q (w 0x31400981350d86 0x2dc05e81bf16a6 0x70418786df0096 0x1e041e6809f104e) (w 0x274c0dc41bb8de6 0x1d9a187c2890523 0x1b0a1e4c78f0c06 0x2b2445340f581ea)))) (q (q (q (w 0x1b7c14486b100de 0x2a9427443cd8e2a 0x2e9a1e7c5590b92 0xf9c066842387d6) (w 0x1ec3ac8b1f0026 0x20cc0e083cf00da 0x1c5436f82890376 0xa0c14381e7079a)) (q (w 0x4ac14840cd91aa 0xa240668849147e 0xc3a066c2150506 0xa0c066896d026a) (w 0xa460bd80cd850e 0x11c36f809f1689 0x39436142918522 0x16544a6893e861f))) (q (q (w 0x162c21788150af2 0xf361b98b130ce6 0x1dd41e7c55d0f2d 0x1d2436f802b079a) (w 0xf36023803f0d32 0xd82296c0f30c61 0x2a14239878b0766 0x53428a8493071e)) (q (w 0x158c41f852d0e2a 0xb04361809f015a 0x1dd41ab8a07127e 0xdac40a857900da) (w 0x20c428e836f06e6 0x1cd41e486730b16 0x1d9c18486f30f02 0x11c36f802b0f1e)))))))))) (q (q (q (q (q (q (w 0xa461e682910e92 0x12c148803f0d31 0xd5e5b789708523 0x16aa1b0c0710899) (w 0xdae0a181ef048a 0x29a21b7c06d0e0d 0x14521c7cb210066 0xe7428a43b39036)) (q (w 0x7ee0fd8514873b 0x14520fec1fd0a29 0x144424943c9891a 0x113628f8514879b) (w 0x80a239c5230a29 0xbec28a42038a22 0xe661cc851485f7 0xe821cdc39b0a29))) (q (q (w 0x14441d243a18a22 0x12362908514874b 0x14520ffc1ff0a29 0x144445844938a66) (w 0x124628884908a3f 0x1452290c8df0a29 0x234c28a452391ae 0x14ce4ab85148a5b)) (q (w 0x14522cac51112a5 0x1efc28a45378a6e 0x113e22785148b57 0x1452301c9b30a29) (w 0x1fb428a462f9332 0x1bbe4f985148dbb 0x1452202c5110809 0x250c28a42198432)))) (q (q (q (w 0x14d629a85148de3 0x14522e2c5c50a29 0x1bfc28a46f9933e 0x1c6e4b285148dff) (w 0x1452292c5250a29 0x191c28a46258c4a 0x1cce4ba85148c8f 0x14523a2c9950a29)) (q (w 0x194428a4751931a 0x1d5646185148ca3 0x145229cc5390a29 0xec428a46618cc2) (w 0x1db628889868763 0x22fa1fdc3fb0a29 0x144416b47738a22 0xed628883b485af))) (q (q (w 0x1452098c5110261 0x1fbc28a433f867e 0x16962d285148eff 0x145223dc47b0a29) (w 0x144448f478391aa 0x5f60be85148f27 0x145229dc5110a75 0x144410d4795910a)) (q (w 0x87610e85148437 0x1452294c5290a29 0x14444b7414d829a 0x1f6628889be8f7f) (w 0x14523ccc7990a29 0x2e4c28a42998532 0x1fb64d885148fcb 0x1452298c5110a61))))) (q (q (q (q (w 0x1cb428a47ef974a 0x25604a85148e5b 0xe0a251c4a30a29 0x14444a843838a22) (w 0x1276288849c8fe7 0x1452201c4030a29 0x65428a405180a2 0xd761ae8514832b)) (q (w 0x1452409cafb0a29 0x144415b40bf817e 0x14462c08514856f 0x1ff228aca910a29) (w 0x18e408584c50312 0x143c19882ef0bda 0x1bcc43388211746 0x13160e687810e6a))) (q (q (w 0xa3413681850549 0x91c12282250ad6 0x1192136c57b0f6a 0xfac49a83e30716) (w 0x16063bb80071626 0x1602155c08b0555 0x1560f2805510e6 0x5d402a88a10b01)) (q (w 0x22c04f81bf037a 0x156c2af8b2b142e 0x1564f080bd008e 0xe2c00384650eb9) (w 0x270c33183eb0b03 0x157c50b80550026 0x2f404f8b2b0ab6 0x14e4294405593c2)))) (q (q (q (w 0x209c247817504fa 0x15442934529913e 0x206613f8551852e 0x11fc1f5809f0b01) (w 0x270c4f080bd0cc6 0x66c2ab45818026 0x7f42ed84a10232 0x14a40d8881904f2)) (q (w 0x1f642c0842f142e 0x4ac4e1866308fe 0x2f459581390026 0x6c602a804713c2) (w 0x27413cc5970ee9 0x1e3c2c9874888ff 0x162c30c8767018a 0x273c59340c5813e))) (q (q (w 0x11fc06244a192ee 0x14a60768b1c818b 0x19b42ee84a1018a 0x6c40de87e30382) (w 0x278405e8b2b00aa 0x198a02ac2ab008e 0x2c4c3bb40c58fb2 0xaae1ce831e8363)) (q (w 0x25c2250cb41045d 0x121454b45819592 0xbb428545978ce6 0xac43b42ed8a1a) (w 0x1c8c4ce87008bb7 0xde455346638e4a 0x196e32d852e86f3 0x276240cc37111f5)))))) (q (q (q (q (q (w 0x2cf4319481b83de 0x20b600f8a948c67 0x296241bc3190efd 0x17413748438792) (w 0x9be01787ba80bb 0x8aa23fc47f1625 0x5f438a4849824a 0x1c2a0bec717073a)) (q (w 0x1c1424783fb1032 0xfa446782c105c2 0xc0c0be839d0e1e 0x5f638d83eb0efe) (w 0x1b4045879f0d91 0xe74214809f02fa 0x1004335870a82fb 0x1c3c0be83eb0e0a))) (q (q (w 0x1e7428882f487f7 0x1c6c1fd817d0e1e 0xbd62b783f282fb 0x17e21f9c0f70d05) (w 0x162c58986050f9e 0x1c343e983ed07de 0x5f41a784130e06 0xfee4f284d306e2)) (q (w 0xd3c1e5866b13c9 0x1f521fdc3fb02fa 0x28d408c44018722 0x2c4c5c480068e1f) (w 0x1f560bd83cc8f3b 0x121a40cc7e30799 0x20ec1e94851851a 0x11c09c81be9077)))) (q (q (q (w 0xbae175833890bb 0x1a3a19cc7390e79 0xcc102486f96fa 0x1c2c12f868e90e7) (w 0x1b4102425f8d56 0x21e64bf85d290ef 0x1e7650b879d0eed 0x217243dc391128d)) (q (w 0xf340ef487f82f6 0x221637e855b10fe 0x1f565a987d51519 0x224e14489d31431) (w 0x1f451888911219 0x224643f83cd069e 0x1c1c0f380df0501 0x22440768ac90e2a))) (q (q (w 0x1d2c184876681bf 0x27c05e878f077e 0xefe337885301c6 0xd3c1df806d01bd) (w 0x1f54449813910fe 0x1e7206fc885008e 0x39c07780e3017a 0x12f40f2801101d6)) (q (w 0xf3451287d5037a 0x1c24354822e877f 0x21fc09c83be8d53 0xefe023888501be) (w 0xefc09b88190939 0x1bf21dfc6fd008e 0x23c3f9449d970e 0x1e7604782d68e0f))))) (q (q (q (w 0x1e1a3eac37b167d 0x73c137426184c2 0x9be00b86de839f 0x256a20dc41b08ed) (w 0xbc274478787b6 0x1636057858c9033 0x1eba429c1cb16e1 0x12fc5c5458d8b1a)) (q (w 0x271c1c28a308f5f 0x13a4207860d07aa 0xd3c44b8b1b0dfa 0x5c00c8009022a) (w 0x1e1c137838b00da 0x2004518487f8106 0x18342bc83d5109a 0x1bf41a7840f0b16))) (q (q (w 0x213645e80fc9003 0x28ac1538a310fed 0x128c11d84e30486 0x2134566811903f6) (w 0x2c6c2ea88a30382 0x241a78801037a 0xe2c03680170032 0x21fc1d2800f04de)) (w 0x9be04182610f0e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425616602537183590800834570),(3,6510313560),(11,16711803063),(12,117661637238967),(19,9298217483318403924109),(29,193138595101796551330933891082),(32,468427693466714159),(40,968391028141899890),(41,118211594543287),(42,118210050777247),(46,777501306705948848661551530011),(51,73752592536779443454320793),(53,12282290222),(60,11437373171306787553299),(67,972895730301067417),(74,1058472920455127154),(75,3689646078158121984017),(78,1277980),(82,30226724568579882954801181),(88,14942272563558670942235),(89,76473229087284912872612040),(90,222849156487367541195838472202),(95,4766930823712604552256693688451186),(98,981904030208155763),(101,3166841946426044148030950735741819418986127386),(102,1116995523670524058),(108,157232243359766),(109,157232243359758),(110,157232243326990),(111,5030609574688195362243500053520430),(112,9298217483321558515866),(122,136354542526492),(124,554660008236435892330417995916),(132,1657522581810946093),(133,14905419600110310195234),(136,16711942240),(138,13960339607),(139,11812397102),(143,2089335797133173826439968242941962),(146,1324114368627277863),(147,252569993152190516990543462439),(151,927827291655569436),(152,8523413677836462268531),(160,12617969311018801094687),(163,11409670193),(165,127006882013353),(166,842273745968218226),(167,1117019716349255887),(171,458769),(172,8597025012095827361942),(173,16644907145),(176,7870322672225898957079418149060642),(179,9298217483319410770074),(183,19949416053143706691321866),(184,10994736874783114616842),(185,10994736881380184383498),(190,986406528108871734),(191,1121524412870746278),(192,8265118744350733107257),(193,12148154512),(198,3959816221),(200,7342448203917374709791),(201,851283145722814619),(202,9298276030116445962354),(203,130307833036971),(206,15503999127),(207,1135036313881780394),(208,16913375373),(212,11142090152090762821673),(216,138553498239056),(219,130872677099352133174812694),(221,1117006519592149162),(231,463901001343295505),(239,136354945843375),(240,11879694480),(241,1026944424327389391),(244,15503999119),(246,1612345298024603689),(249,15052948530999511834634),(250,92487031332919954129707026),(251,34456821090472030252523530),(252,1950106471165779999),(253,100617462112370),(254,102816485367922),(255,102816619585650),(257,100067639189619),(258,15975704609030874193934),(263,16711598134),(265,8523229028602338467990),(266,102816485294234),(268,8338914727845095194738),(269,8744810645413869043827),(270,102816619053134),(271,7859263338288086687922),(281,465521978879489530049099808910),(282,1121499123834839191),(283,6899906540717217112215),(284,11141234744),(293,175925820301337),(302,136351858475160),(303,8264961083726608728111),(304,229),(310,8783244030076981211564326233784343),(311,7785458353092229841047),(314,94904624852840169098043423),(316,1117015867520688157),(317,986406529787338927),(328,136351992635535),(331,1139535512979595432),(332,102816619290738),(336,175925887434799),(340,188030850195478),(341,8634062633025789968498),(342,284756435391235138336973930506),(343,6979977263),(344,247614909629780805311978291224),(347,67707889642668919230169110),(349,102816619552927),(350,1139531116678127770),(353,31737512876698645807292456),(357,1468220762757857351),(358,1468229558850879559),(360,69823878784447326914224270),(362,8634112156672665083962),(363,981902930159517811),(364,127008761258150),(373,2332717292293651395036583345496090),(374,911156513674562002119505051682),(376,1139531114798727325),(377,8412701699742960402574),(378,2028481147634192094949027329753098),(379,1058466323519627465),(381,1139545409791606890),(382,8634112154473641828406),(383,436897547668619311),(384,21475295279),(390,12765628834200420605963),(391,136350113407004),(392,32039412254177977467813903),(393,31243321878943707634555287773012210295862385197087),(399,1053962723422486682),(402,12175256457150223441930),(404,2211005499581924213504224828604426),(405,1040456873416515791),(407,15100985398),(409,113813212414094),(410,121510666289355),(411,129207784546474),(412,8265105228602035347534),(413,1026938926433427615),(414,1058470171273437386),(415,995415378846400626),(416,16711794766),(417,8301998703555718029335),(420,851274341038809102),(422,1139531115805270173),(423,1753174),(424,1504246261309063238),(425,1504246261309063182),(426,1504246261309030414),(427,86871082729502),(428,69823399137573463825432678),(429,3547423),(430,136903627808882),(431,69823841881953629843873951),(432,3210089283984430407697),(437,52174531574135881641439197620817240110),(439,83016886444082),(443,226505905512496),(444,247617327407619541977706930210),(446,71032730740451889146880014),(447,1771099123350428106766),(448,1914056233065988110),(449,1666451723256750181),(454,13429720619805338624043),(455,69520835506133846053937167),(458,12470512453668838203410),(460,118211795902578),(461,120410819158130),(462,120410953375858),(464,117661972979827),(465,94909974701381909530165295),(466,119861130453107),(472,1058472919582457970),(473,1062978720179241074),(474,71032472508611137922777203),(478,1540279456911474758),(479,69823362131476081516896302),(480,16980066362),(481,16912613425),(482,32989308665882),(484,129208120270962),(486,15705333875),(487,2031841),(488,101167352111263),(489,193520556769360),(490,1540279456911474710),(491,846853145309220564801958363154),(492,1540278906820018198),(498,972895727079022663),(505,1013409981984587792),(506,100953275899617767240359950),(507,129206173704365),(508,247617025360645595355291336728),(509,71032472395981558443851799),(512,6937391256114866212516770131591240),(513,1013430327111262322),(514,9187460451637516640371),(515,1026940026482163865),(518,1121521666105114777),(519,420),(520,157786428899408),(524,1558296054712647754),(525,3579082731498653745226),(526,3579082731498989117471),(527,53332421484570),(528,1558295504352788506),(529,136354476007630),(534,66196436693305054948745230),(543,11584825526706189361181),(544,8486511163792654278743),(547,1026942225773822109),(549,458799),(550,134705409581170),(551,9335020892325443477618),(552,136354476040398),(553,175933605888056),(554,468427693735149616),(556,100954456531808273149018182),(557,2914801762269296582678),(558,12987624843754078961751),(559,136353267064924),(560,53330340937759),(561,12618090910408166268998),(562,50583642456090),(563,31738066224965565326655522),(564,12322888959833724805134),(565,1288077325875011598),(566,43432789884945),(569,124808731189362),(570,193520556802136),(571,193520556802128),(572,193520556769297),(573,9335110950026084720754),(574,270242368001851406),(575,9150593986733705797712),(579,61479127544630898690383651207710572578),(580,194621209362531),(581,194621209395299),(582,134704335839346),(583,15705358563),(584,15436898419),(585,136905641074802),(590,1062978719843835950),(591,68915524023598193443070102),(592,30790016876566),(596,1040455773166624934),(598,15101018170),(603,127008761389254),(610,70620267543939110368260368219540676648),(613,53171148235782918548197830368667328537),(614,3691372569),(615,128108541313192),(616,136355079848104),(619,11878719513),(628,2080555022),(629,123314123386406114666496025),(635,32947139713123221101887532),(636,104576031436796394391986205),(638,1771099121151404851214),(639,247616118444883924500303011850),(640,138554371817644),(641,1121499123901980838),(642,138554371571884),(643,34760639186070445586989094),(644,1657384043480326221),(648,120410952818802),(649,97863179329587),(650,824258247879999602),(652,63779392602162),(654,50032745373715),(655,134704537428083),(656,1017928977057505394),(657,1017933926604423282),(658,1099002568590942322),(659,134155586650226),(660,11807033223588974157872),(661,69952956017759737380145421216997769250),(662,842273746773524594),(663,13726043985930529177650),(664,986405979695562867),(665,623996741871657937073956601970),(666,1121520564580032626),(667,1139534964968824946),(668,1139534963089514610),(669,76473265944736565080514675),(670,2250768520160596975641),(671,436899747295887408),(672,129205167054999),(676,100948589850123809736286222),(678,166029410254886),(680,9334903784442890092658),(682,1139532214310420634),(684,432),(689,1751936541212688394),(690,12322861938235893014542),(691,1769950939722170378),(692,113811266068646),(693,14315123789751604543522),(694,1823994135250616330),(695,1842008533760098314),(696,15089887040847405711394),(697,3449191),(698,8523422700980246069390),(699,59378997100592),(700,3514655),(701,3547451),(702,113810125045910),(703,31133418915283601272782865),(704,136351656902704),(705,8523224525002308313241),(706,1053962173465026702),(707,96768164479022),(708,3514653),(709,428),(710,3357676757270472679446),(711,1058466323385409711),(713,12765628834750780792858),(714,8043753311868605218931),(715,517973337956999210),(716,69823841746828046554751146),(717,14794739135668052885538),(718,3187043),(719,3187015),(720,136901748514985),(721,10884029392041627942946),(722,68915708536074926610923634),(724,3186987),(725,1058473471284658290),(727,824250001340702771),(728,1058469622188712090),(730,463901001343385614),(732,3547439),(733,265743168031678486),(735,3383607),(736,8486511180284925698087),(737,3449143),(738,76472970792323388858908786),(739,170976138706966),(740,3547447),(741,74955503988154381854113816),(742,3350841),(743,569508639837213501854170169391),(744,8707921672962785788108),(745,1040432681274695830),(747,31133049948876931300974609),(748,11031603344631304355874),(749,113812741693455),(753,57179973812272),(754,247616118703174372530829410332),(755,846816880043695580120248672326),(756,3318087),(757,3318091),(758,14942313105852063088706),(759,15052993570294320398402),(760,1288077325875011610),(762,396364600662482975),(764,454634856505781752285016908601761049657410),(765,68915671633582329186009230),(766,1040451374918820039),(767,481935193277063238),(768,3383631),(769,1121520566459342962),(770,3514703),(773,3383639),(774,3449175),(775,3514711),(777,166029410222094),(778,3383643),(779,1026919682966642856),(780,3514715),(781,127008023134391),(783,175925820325917),(786,1099002566443196530),(787,8634058125027579388063),(789,3288653839),(791,102816686727282),(792,1013393482733314071),(793,517963990832963606),(794,7464540823129261119710281981100076),(797,247605539200129040543652315146),(798,3383659),(799,968389380955103382),(800,3481963),(803,846779546565165170),(804,1950089428668399638),(806,57179906629649),(807,11437373169657520209951),(808,986407080079573106),(810,1053962173465280654),(811,3449203),(813,14759061654058264068146),(815,122406174417886809864421391),(816,1017933376915914866),(817,7261682063565781206096727329161263),(818,16617114724944771795730637837180223498),(819,3691380761),(820,481918149437284378),(821,6510280783),(822,413),(823,416),(824,1288061931101593622),(825,424),(826,118209782366254),(827,1526756559844163594),(830,1058472919313989746),(831,117269494288334069109948482),(832,1017933926738837618),(835,7600878292668978028559),(837,1117005966949474319),(840,1008893183855820830),(843,1945599024791339022),(851,3800421135786149535761),(852,93699794620288599509483542),(858,8043618172539943247899),(859,927827290380279867),(860,8264961083723387428887),(861,26391433527334),(862,10552519497145680912406),(864,76170812385719364509417489),(871,1135024764042879056),(872,968389379277144214),(878,74962071826278523992588402),(887,124259378307186),(888,9298217486069330952306),(891,6715398548333900587023),(892,75263971167721363864731762),(893,11437499272096421175334),(894,1425454),(895,129208187412594),(899,968376186748395635),(903,8597209658031483486350),(904,8634058125026035843231),(909,120411020517490),(910,7600878292671192621082),(917,486445937515118606),(918,8670811988390866919538),(921,842274297670320242),(924,7896134288640320413774),(928,927828394320977935),(930,1121511768487010418),(931,123159127916625),(934,8043744286519219970071),(936,8670816494190054449266),(938,8412701704137785655410),(939,175925551816729),(944,1771099123350428139534),(950,6936818044912748806259),(953,119861197004915),(957,43433863667734),(959,990912328974811250),(961,842273747041992818),(969,8634062632476034154611),(970,1058473471284396146),(972,1121516718168154226),(973,1504255607157899334),(974,981902930159788147),(975,2080587798),(976,113813011112078),(977,1026938926232289433),(978,1012735900393213761054998544402),(979,3383583),(980,2629919),(981,269902968788123804504984715298),(982,113813011087511),(983,202325776531503),(984,86447346669393529881239574),(985,1058459725644046478),(986,3547457),(987,19260702768),(988,102816283074587),(989,463901001410535438),(990,8264979067335235330075),(991,842273197286178931),(992,1835104),(993,32438948806682),(994,14497276047),(995,118761685909711),(996,3579064711049407315990),(997,16980574304),(998,3383599),(999,1504253408134668358),(1000,1585320401054597151),(1001,6510280784),(1002,202317388062737),(1003,3383611),(1004,119861331779699),(1005,517972787932479526),(1006,8043618185727237677083),(1007,3481959),(1008,63779392733266),(1009,1058448728514674830),(1010,109413957820530),(1011,118209782366383),(1012,1288079525166702606),(1013,1058466873409683663),(1014,1121520566325100658),(1015,842273747243212914),(1016,114363102445719),(1017,837770147750133875),(1018,8412692695292820635790),(1020,11142315338119512449038),(1021,1026937277300465809),(1022,11142297321521979711530),(1023,127558852591791),(1025,968374535870169230),(1026,113811266068649),(1027,1504255607157899278),(1028,270242369075724302),(1029,481918149437308975),(1030,1117019716348993711),(1031,53332421509149),(1032,3514721),(1033,8338910223695779127410),(1034,3481935),(1035,255041945181199821217651351566),(1036,25840603807761),(1037,4243233054552609906714),(1038,1072086299601816100144589037582),(1039,1139531116141191322),(1040,3481903),(1041,517972787932512298),(1042,1396217593001721878),(1043,11812593834),(1044,2629943),(1045,1121523314097250473),(1046,104576326557677773400432651),(1047,2066283055127776673814),(1048,43432789852177),(1049,491568),(1050,100617260753049),(1051,8670960626972464095346),(1052,9335079442422691348680),(1053,188572754444368),(1054,932341891298746414),(1055,14315123807345938333762),(1056,138550546104488),(1057,9298217486068189880434),(1058,517946946456313882),(1059,986391133402873998),(1060,767611684168065468537604784168),(1061,9150625516330956480680),(1063,932341340804694166),(1064,503637012845616322071954952623687146471458),(1065,211690075287896081),(1066,1044962120432017583),(1067,1040432130981970062),(1068,138550948626493),(1069,1035930179346415677),(1070,127005338452127),(1071,8633787858466026315806),(1072,8634112177563386011744),(1073,1135026963334258715),(1074,8265118739953760731278),(1075,3481969),(1076,233653200879664),(1077,123159598211216),(1078,127007553347726),(1079,8264825971336050040848),(1080,118211460325521),(1081,130872972157197963894317073),(1082,8486484158686758821927),(1083,15975704552955713871886),(1084,11806956639305094840368),(1085,103367400765086945107173401),(1086,247607957310063223078939590666),(1088,264949393987766175309473579026),(1089,3416435),(1091,1053944579131490446),(1092,136349642858551),(1093,1116994973847085099),(1094,1139531114798792861),(1095,101716571013289),(1098,13208332681418425950255),(1099,1058466322848465038),(1100,247725470450393110),(1101,100949106403997718168330257),(1102,96218408665131),(1103,1058448728581857422),(1105,837765749569536142),(1106,1139539913509134509),(1108,1139539913509036205),(1110,96218677321870),(1111,3416427),(1113,96217939001497),(1114,986391134678106271),(1115,842269349196808334),(1117,1058466323049865370),(1118,123708951281806),(1120,972895730905194646),(1122,936862535503962271),(1123,118761685573782),(1124,118211594494102),(1125,120410617782426),(1128,1134993977180282895),(1132,1058466322915647686),(1133,1134992874514653275),(1137,50031738740758),(1138,127008090284182),(1139,127007620407462),(1140,8634067138824709456076),(1141,491576),(1142,986391685037965471),(1143,7505387856700126030729720984199195),(1144,31133418919791602167889937),(1145,1288072927291629590),(1146,1040449725517127830),(1147,1139539913509396685),(1148,1139539913509298381),(1150,102815746965565),(1152,1657384043480358991),(1153,193520556769359),(1155,12282306713),(1156,856720401243413320762238025787),(1157,28723388447),(1158,48384350666774),(1159,1288072926217814033),(1160,14497276114),(1161,1058466323385434319),(1162,109412078534798),(1164,193520556802127),(1168,7464179298093001931776033357627426),(1169,100617193595030),(1171,91277847448039477437923375),(1172,1288055334031769617),(1173,127008761307319),(1174,8670996659067816632462),(1175,1058466873409683661),(1178,981897974974726225),(1179,8670983144970466771151),(1180,12322888965331752706122),(1181,103915862737067),(1182,1040450275608510671),(1184,175937364090940),(1186,9298217483321558556876),(1187,12618009843415447429145),(1188,7600878300365559554063),(1189,252563344724350999822212415498),(1194,1121523315976626377),(1196,1040455770481967273),(1197,118761685901495),(1198,1585320401255915597),(1199,130305953980587),(1200,1378133375638200343),(1201,1630361895557636173),(1203,114910844780712),(1204,136354945687727),(1205,1288061931101593614),(1208,458800),(1209,7932942225992777457819),(1211,127008090284191),(1212,3579064711049407315982),(1216,12618090908207934595091),(1217,1121521666105204940),(1218,891791900586811473),(1220,824256598410469415),(1221,411078048925822023393198867443441444667426),(1223,109411734719749163661615131),(1224,833266548525547670),(1225,8782565635006702168347319422148637),(1227,986391685037899935),(1229,626466576730762747728709083290),(1230,108203104088588605979025455),(1232,13726043985930529439826),(1233,972886933268275348),(1234,47834259308566),(1235,120410617364573),(1236,76473708738656327737770163),(1237,129207314809039),(1238,1842027226665984034),(1239,58830449360938),(1242,10551947485560669921311),(1243,127007486197935),(1244,13355924648406880313355),(1245,127558852665510),(1246,127558852665527),(1248,104576326557677776622018591),(1249,118761685827751),(1250,127007485706321),(1252,13208386729564038815782),(1253,96768767614991),(1254,287),(1256,8375664079363223412878),(1257,1450044),(1258,16980033590),(1259,1490998),(1260,481917599077490714),(1261,2150183023526277184971203076702218),(1263,14905446625006609326090),(1265,1026938926433222798),(1267,15089733922307694649371),(1269,14942272563556993196059),(1270,1135033563759697991),(1271,12349530255),(1272,12064621012759039246370),(1274,127005405601937),(1275,1058449279075868826),(1276,119861331804371),(1277,109413152407694),(1278,67707889516604968001536096),(1279,936862535235526815),(1280,1135026963334570077),(1281,8670987648019868508330),(1282,8670987648019868377263),(1284,1139513522210095274),(1285,16979836958),(1286,1294366),(1288,1121523865061097589),(1289,1950085030084952078),(1291,1135030266030686301),(1293,127008761053359),(1294,96768768680081),(1295,792729753094504593),(1297,1548336),(1299,1121524412602171542),(1300,1058466322915647630),(1303,1117015863091470423),(1304,1117015867252736089),(1305,1135035763588194379),(1306,128104850071694),(1307,1117019716348870822),(1308,1450040),(1309,114363102257303),(1310,1135036313881641130),(1311,136351522848936),(1312,13355924648408021327914),(1313,124806650757288),(1314,8412557571359201657000),(1317,1139531115805499549),(1320,8412557571909225906343),(1321,1139547059999432732),(1322,16711401502),(1323,127558852731046),(1324,1135036313881764015),(1325,120410617364555),(1326,1040432681274720431),(1327,120406858768467),(1328,11437499272096421175318),(1330,1026938926769234065),(1331,1139513522210095258),(1332,8486430115490425069607),(1333,1116992768984735767),(1334,8265123242997524987979),(1335,8523422707028097401039),(1336,1117019163639275559),(1337,12987642818567015686224),(1338,411077715929231053555777641852316439298066),(1339,21475328047),(1340,175925887426585),(1342,8265069173412978876431),(1343,138548129570897),(1345,4026982425),(1347,517964540790104090),(1349,747805852612901954708832616486),(1350,127008761307311),(1351,1040432681274704047),(1354,12765664862997775466522),(1356,1053956124741853350),(1358,113811735838895),(1359,14351864159359312584731),(1360,1139539912234213546),(1361,202317119479825),(1364,136354541535248),(1365,6288294709540321106910483858055195),(1367,117570471175457090184601610),(1370,101167352111254),(1371,111829881547431942942285874),(1372,1117021358166696035),(1373,8043600154838469697559),(1374,175925551767569),(1375,108202661326189092844003375),(1376,16616688732438838410733783526651584522),(1377,113811198918822),(1378,1008892638462214160),(1380,136351656902713),(1381,927828391167139870),(1383,491567),(1384,127008761258153),(1386,436899746691874863),(1387,123314123386407213708361757),(1388,3209985700644386029599),(1389,1468229559589126215),(1391,202317387915281),(1392,1117021362932006955),(1393,128658095661223),(1394,13208332681419566997542),(1395,123616354661145993307029538),(1396,10552672637127211859982),(1397,7600896314764337471503),(1398,1135024764042879065),(1400,8670987648569691291822),(1401,30238650351641),(1403,1135026965347295259),(1407,1139513521673158810),(1408,1135035761440448555),(1409,100954604150800158440407054),(1410,1139531116342124698),(1411,202317388120111),(1412,1040450275608486038),(1414,1117005966949605391),(1415,136349979189264),(1416,203417369329699),(1417,6510313552),(1418,8670996655768945770638),(1421,1053956124741918895),(1422,1441288232415461424),(1424,8486322008206566809616),(1425,1040450275608232111),(1426,1414190210337841178),(1427,127558852731055),(1428,127008761372847),(1431,47832447049742),(1432,10402127894),(1433,1515568),(1434,14026547292),(1435,1441281085925613624),(1436,21475328017),(1437,369),(1441,47832447049754),(1443,43433863667738),(1444,199018785882147),(1445,335),(1446,1515580),(1447,359),(1448,193520556802065),(1449,127007485976746),(1450,1548344),(1451,123314123386405015691821122),(1452,34760196392146288641253398),(1453,491537),(1454,463919145969901590),(1455,1425468),(1456,517946396431958042),(1457,50031738740750),(1458,247611886577249404253492232223),(1459,409860005374976025),(1460,1058466322848489614),(1461,1058448728514699406),(1462,391843407506825241),(1463,86871082672158),(1464,1771099121151404851217),(1465,1396146123604959254),(1467,11141234737),(1468,927825091356975152),(1471,8080367511959618904086),(1472,2028481147634597968372238003617802),(1474,6979977264),(1476,7896134288640320413777),(1478,1504245710948802574),(1479,8523413677836462317741),(1480,138549002444816),(1482,12618036865563303231567),(1483,138552290320465),(1484,13577938658613005131824),(1485,1058455326389821582),(1486,8486186877130685997079),(1487,55497419007054343473973257905663180870),(1488,11678122044),(1491,136354475917400),(1492,8276094658304262991257189004599325),(1493,136350112382992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf34473839b057d 0x12f444b81150666 0x1c7a251c2610012 0x269225ec75d0b1a) (w 0x1b41a782c10716 0x1af2137c26f07be 0x120408a458d81e6 0x1a4c4ce86948903)) (q (w 0x28d426745d58d06 0x2a6412d85fa899f 0x96e13084cf0a96 0x1bf43d780990a95) (w 0xad4336864b04b6 0x225c00783a10a3e 0x244206811506ce 0x9bc00880090666))) (q (q (w 0x1b0434d409984c2 0x32606485e484b7 0x20cc5bf8377075e 0x104c33681b10f3e) (w 0x7643bb87850e6e 0x1fec17186e10d36 0x2641cd855b057e 0xccc240834f00da)) (q (w 0xd94212811506ce 0x26613080090022 0xfb41bb80c91065 0x1e043ba845d03b2) (w 0x1e7c1ea82a90d32 0x19b436f860f1022 0xafc171834f0b16 0x104c1c5806d0736)))) (q (q (q (w 0x26400480110666 0xe82064c2610902 0x120408a80c910d6 0x7bc3df87268193) (w 0x208c242815f0a36 0x195c38a878f0f16 0x3243fd839b081e 0x45444b838b0132)) (q (w 0x441b284250606 0x128c130826f0012 0x1c5a04cc011001e 0x13041fc40c984b6) (w 0x143c1ea84190662 0x192c30786190a1a 0x2dbc12dc66d0b16 0x1b5c36686d90da6))) (q (q (w 0x16321d0c46f0716 0x1a621fcc06d0a82 0x157c1fc86fd1252 0xd9c1d0858b0af2) (w 0xc84007867d022a 0x241b283030572 0xe941cf83a70022 0xd3c04880930132)) (q (w 0x4521d0c06d04de 0xae415a83a10712 0x106a1c4c099073e 0x4541b283670606) (w 0x2e021d0c0090022 0x2b405486f30f02 0xaa420c84210866 0x162c307861907aa))))) (q (q (q (q (w 0xd941818a0d00da 0xe2c1a780090022 0x156c3b387750ab6 0x264048838901ee) (w 0x285c22a42a984de 0x90c2a584bf01e2 0x150437e812315b2 0x1c5c5bb88e30e52)) (q (w 0x24007806d0f1a 0x3c608a83670ed2 0x1cbc3b58b7704b5 0x1e5c078875d0ede) (w 0xc8433e8a0d0552 0x4541b283670606 0x3c1a7838b00da 0xe9404980090022))) (q (q (w 0xe7c1dc83a70572 0x2641c489f901ee 0x2992048c26f0122 0x26613080910732) (w 0x1b4c346887510a5 0x96e17d852681e3 0x3c2154c0850121 0x3c636f85cf11c6)) (q (w 0x9740ae88a50231 0x156c078853903c2 0x32437042fb84c2 0x9fa064c6fd00da) (w 0x78412e815d052e 0xbec07884e308e6 0x1b437e80c90ab6 0x3c33e80030132)))) (q (q (q (w 0xccc15f82f906ca 0x1f1c1cc83df0012 0x2441ed826f0552 0x138c561400384c2) (w 0x60c100825a8193 0x326064856909a6 0x1b84078caf70f3d 0x3c04c806d0192)) (q (w 0x2441ef800906ca 0xe13780030a82 0x266048808501f9 0x27c14280d30d69) (w 0x68408982030f3e 0x12442738a3d033e 0x3c603680f08193 0x15642e488750d51))) (q (q (w 0x1bd43c282f481fb 0x1f4c21986b30e6e 0x7140f5810a82bb 0x1ff44f58aab0392) (w 0x1bac397876b0b82 0x147420c815d0e16 0x16e42e4801b01fa 0x1564274879f0c32)) (q (w 0x3c42a086fd0b16 0x3240af878d00da 0x16541db83bb00da 0x264438836707b6) (w 0xf7c00483650606 0xc13782a90dc2 0x572064c38b0122 0x13a43cf851d0036)))))) (q (q (q (q (q (w 0x1bf2078c06d0742 0x3c425e8541055e 0x12fc3b4836700da 0xe2c37080c90976) (w 0xc0c04c8871001e 0xf7c154800906ca 0x298436440998122 0x15043938ac911c6)) (q (w 0x2b2422540c980da 0x172406486fd01e3 0x2642ad87670ab2 0xe001826f0552) (w 0xf7c0018009112d 0xf7c3d640038122 0x284434c40998122 0x175424284bf0fc2))) (q (q (w 0x103c2b981cf0d2a 0x15642e48123104a 0x3f640c86928193 0x3f406486f709d1) (w 0xf6c1c5806d0dfa 0x82c03180008193 0x1f8428d88ef0036 0x1c4c17e84e90f3e)) (q (w 0x103c32b86e30e06 0x137a000c66f115e 0x2b5c5a840fd913a 0x1a543b880b50ade) (w 0x7c40f780fd0e62 0x1f8428d849b020a 0x103c32b866d0c42 0x15a205ac66f115e)))) (q (q (q (w 0x41635780fd89ae 0x41424280fd0d59 0x13a43cf801b016a 0xf34254806d010a) (w 0x1b400480c90002 0xb8c18184130716 0x12a41cb8315057e 0xc1e68099001e)) (q (w 0x984048839d04de 0x43fd87f08003 0x984048839707be 0x57c3df86ca8003) (w 0x22bc28d84df03de 0x103c337885f0cae 0x436486db0db2 0xc0c212800f0952))) (q (q (w 0xe2c1ce83cd0132 0x6001809104de 0x41ef80090ca9 0x22f2000c0030122) (w 0x404883df0012 0x1a6a001c0890003 0x12411c408581ce 0x1c2c1248001001e)) (q (w 0xe24086ab0006 0x4541ea83671075 0xe2c036834f1462 0x22c00040918902) (w 0x182c57683d48133 0x2442ad8a730c42 0x124008836306ce 0x1b40018099069e))))) (q (q (q (q (w 0x403e80010716 0xf741ff87f48003 0xe3c509400384c2 0xafa048c6bb0ab2) (w 0x984203409984c2 0x32613081e2816b 0x1fd207ec2610f45 0x984299410584c2)) (q (w 0x4661308118822b 0x111a0aec2611305 0x98436e419f84c2 0x73e13089e28343) (w 0x15d20f0c2610675 0x98417941e384c2 0x82e13085c48403 0x291212dc2611071))) (q (q (w 0x984528425d84c2 0xa16130875484df 0x1692154c2611335 0x98430b42af84c2) (w 0x2ce13080b2857f 0x29ba171c26114c9 0x98449642f384c2 0xb4613082d085eb)) (q (w 0xcaa17cc2611629 0x98424f42fb84c2 0x2fe13080be8643 0xe52130c2610e1d) (w 0x26941d480650cee 0x1e7c00d82c916ba 0x9bc281406589d2 0x25c2137c11304a6)))) (q (q (q (w 0x4584432b844e 0xd8e0ae833b927a 0xe2639b855b0e69 0x19f21c7c18713b5) (w 0x1bbc17943958266 0x412179c3c90676 0x73a082c04b05ba 0x1b44d243a18096)) (q (w 0xe9e2ad8a58874b 0x14e445289590231 0xea61e4884302f6 0x186a1dbc3c90432) (w 0xe7448943b9873a 0xf6e05e814c8777 0x4621eec28f087d 0x452137c26f0b42))) (q (q (w 0x6844e182b5073e 0x19f41e4855f096e 0x4c51b42b58aba 0xecc1e48505021a) (w 0x157c1e482b5066e 0x17f408a410d8aba 0x4562ae82b50abe 0x45415c82df0ba1)) (q (w 0x1bc215ac2b50792 0xad4270855d0572 0x23a2086c115021a 0x2b406d411588ae) (w 0x1b5215cc037056b 0x191a19bc6ab15e6 0x1ea415140cf819e 0x76c50f43df81b2))))))) (q (q (q (q (q (q (w 0x12bc1f2851a87f3 0xffe3db80da87cb 0x8fc152823711f9 0x1e9c12185dd0476) (w 0xac0e080db07fe 0x4dc0bd87e30372 0x1ed45bb88788477 0x1f24314802b00da)) (q (w 0xdc409b890312f2 0xc6c19e89aa87ff 0xf4071433d928a 0x22dc10a8118807b) (w 0x73a203c17b16d6 0x13fc1ea440d8092 0x188453f83d28833 0xdec437441b8cda))) (q (q (w 0x19b4310841b14e6 0xb6c2fa834e8837 0x15140d044218582 0x239417080950b56) (w 0x1f4c21a8934812b 0x11cc1f441a1800e 0x109647282e1096e 0x404195870d1039)) (q (w 0x15643bd8039035a 0x10fe1c486731042 0x19cc4108a710359 0x3dc5644447839a) (w 0x24641d784c488ab 0x11543ba8ba706e2 0xcc34c8715048e 0x19cc225820d088e)))) (q (q (q (w 0x1d24567858b1022 0x115603681e2888f 0x115e1c489eb01b1 0xfbc00d80a91295) (w 0x18cc274879f134a 0x1d1a22ec3890722 0x2b94376448181d6 0x1d4a083c101020e)) (q (w 0xfc41e944418882 0xae4557867e87a7 0x1f4c003857906da 0x17fa1b6c3890b16) (w 0xe24238867f05ce 0x127e1c4866488e3 0x17c4015809f080d 0x171c11644a388d6))) (q (q (w 0x46412e8a088953 0x3c170867c896f 0x10240a744bd812a 0x8a41ec44c58676) (w 0x64446c44cf8fb6 0x1b43bd419185f2 0x138e07b863089c3 0x15b2273c3891101)) (q (w 0xe242b744ff8712 0x147e1c485e48a0b 0x20fa293c3890bd9 0xe242f745338712) (w 0x152e1c485628a83 0x1e922b1c3890acd 0xe2418945678712 0x15b61c485f88627))))) (q (q (q (q (w 0x279a2b7c38913d5 0xe240b745758712 0x47e1c4811e82df 0x197a2c6c38914e9) (w 0xe2455745958712 0x16961c4887c8b43 0x13da2d5c389153d 0xe2456b44f78712)) (q (w 0x7de1c481f68b8b 0x292058c3890161 0xe2440e40a58712 0x173e1c48ac08b8f) (w 0xac22e8c38916c9 0xe245ab42b18712 0xee1c4803a8bab 0xde22f2c3891325))) (q (q (w 0xe2406543798712 0x17b61c48ba88197 0x13aa04bc389012d 0xe2426544eb8712) (w 0x17be1c4867e8997 0x1e0a032c38900c9 0x7040de40cf819e 0x41437e43898dfa)) (q (w 0x17d63dc88ea820b 0x6aa06fc05501bd 0x36c2fcc2a504d2 0x15642bc87b50b72) (w 0x17744a045fb8b16 0x20cc0ec86988bfb 0x1c2c5a886828c2f 0x11ac1b384108c37)))) (q (q (q (w 0xfb428f41918322 0x2c4c3e887cf07de 0x19b43108673102a 0x197e1ce84288823) (w 0x290426c818902dd 0xcc0d541898612 0x2d3c4e446658396 0x53404f8b468cef)) (q (w 0x1386394821d09c2 0x1bf233fc5c70ab1 0xe410e44e189c2 0x36c015889f0dfa) (w 0x1ddc50b84768d1b 0x16e02d836701de 0x1a6c0e580331011 0x1bf4002811b00b6))) (q (q (w 0x2243a5889f0a5a 0x7fc45a80170532 0x1a343704005819e 0x17843d38811000a) (w 0x66404f82a30bba 0x5e43a887830512 0x98c27040058fde 0x1b409a852c80b7)) (q (w 0x1e0c144809f07be 0x95c420817504fe 0x18bc121879704a6 0xf9a02dc05b03fe) (w 0x1f9431288130a86 0x2104002852d15c6 0x90c3cb825704a6 0x16c370808907b6)))))) (q (q (q (q (q (w 0x2bb447840058c5e 0x1d6c35980730eb6 0x1b14407876880b7 0x22ca067c37301ca) (w 0x2b9c2ea43db817a 0x23ac3e981d103aa 0x1e143c8818d060e 0x74639483730dea)) (q (w 0xfb42b683270361 0xd44237878507de 0x134c3e9875b0592 0x104c1ed885903a2) (w 0x1b141648351019e 0x16c2eb86fd01ca 0x16e5a5875b06e6 0x15fa067cb4b08d1))) (q (q (w 0x1d6c02d86e100f6 0x13c46880ce80b7 0xf42027c75b06e6 0x1f4c3cb8aed04b2) (w 0x13c5a5889b0dfa 0xdcc3ad805b0e2e 0x16e3e785d4809f 0x2ba2067cb510d35)) (q (w 0x17f20d8c58b0af2 0xacc18e41d18cda 0x5642af83f709a2 0x6e424884bb1246) (w 0x4d4502817b0532 0x5660258009001a 0xac0ac855d0361 0xd843594159808e)))) (q (q (q (w 0x90c1a7874b0d36 0x5dc51c81b88363 0x241c0d8835682ef 0x90c09a81770232) (w 0x27bc120855d03f6 0xfc00481350a22 0x5660ac804b008e 0x5de15185af04e1)) (q (w 0x260ac80090fe5 0x124404f823b06ad 0x15740cc8a590506 0x11c121888f0232) (w 0x6e401f81830532 0x27bc09a800902f6 0x8fc0a881188013 0x4d44518991037a))) (q (q (w 0x4d400487e3047e 0x36412684ca82b3 0x1b8435987850dea 0x20cc4b884ad051a) (w 0x19b42ac85dd06b6 0x22403681bd0382 0x243f181590106 0x73a004c55d026a)) (q (w 0x245af4159811e 0x75618589b88363 0x8961e282250f3d 0x11d211dc1e3069d) (w 0x182c40883d514be 0x15aa126c5dd0bc2 0x141c2cb42a38a96 0xc7601583648567))))) (q (q (q (q (w 0x162c18486051271 0x834177846686c3 0x188415282a71206 0x84c2e943738bba) (w 0x20cc2c480ca8427 0x242c0038b1308c2 0x17d406d40a38146 0x15e4195862b044e)) (q (w 0xc9c58940cb8b16 0x162c302836906a6 0x14340c7837286d3 0x215437e418f8a1e) (w 0xf6e2a585ee87ab 0x2a420b835105ce 0x2d1c37e43518572 0x105e4b486fc87bf))) (q (q (w 0x8c2233c5630be5 0xc19d44698236 0x67c41b400383c6 0xf9c3ec83e8833f) (w 0x11d644386fc87d3 0x6f40df8151057d 0x6f642c884482a3 0xf82256c8c90131)) (q (w 0x41f044cb8732 0x138602286fc89a3 0x1aec2fc801b023d 0x15642dc866d0bba) (w 0x150e0e6867e8a0f 0x8c22b1c09f16fd 0x50c0d4456d83de 0x1dc1e585668287)))) (q (q (q (w 0x5d60ba86fc8353 0x1bf22bfc2c90881 0x2dac37e4589916e 0x16be41586fc8b2f) (w 0x2afc11881e70a25 0xa3415245138246 0x77e0ef86fc854b 0x1bf22ebc4a30df9)) (q (w 0x101c37e445388a6 0xea61d486fc880f 0xb9400d832d0831 0x1e7c27480070c1e) (w 0xadc3ae858b121a 0xade31986e90ebe 0x1bf2196c39b0fd9 0x167c2f74419966e))) (q (q (w 0x183c23182e50802 0x10062c580070fa6 0x169a186c30d0a95 0x1d72092c12509fe) (w 0xc4406d459f8f7a 0x18642bc841f152a 0xa7c1b545a78b16 0x4c6098884a86d7)) (q (w 0xc4a2b6c07b0ad9 0x24641b882c90f9e 0x175403b85048627 0x1006200845d083e) (w 0xb244d287cf0559 0x1d2437987811232 0x162c302866d0c42 0x13a43cf801b07de)))))))) (q (q (q (q (q (q (q (w 0x17d633587428be7 0xf2c0d4805b1231 0x1d24379878106e2 0x181433686210be6) (w 0x1dc186405b8b16 0x1bcc1c8841d0bde 0x1d9c3d886df0f1e 0xc361a783ef0e4e)) (q (w 0x12bc2a584970a65 0x1f3c4c0830b090a 0x246416489390626 0xddc156430b820e) (w 0x1c5c4da8728855b 0x1c5c25184af8ed2 0x40c08081ae8947 0x10044168b628a67))) (q (q (w 0x186438587010fba 0x19bc4418b110b16 0x11742cf45ef8722 0x2c442f7807b0be2) (w 0x19bc2bc88830706 0x11761a783910b16 0x1e3a2e9c1510ba5 0x1d243b3878b06c2)) (q (w 0x96612c858286c3 0x1b7c3a4890f0d31 0xd522c1c58b0af2 0xf2c36f87490d16) (w 0x162c2c187d30c0a 0x1ec1fd870486ab 0x1e2c03287488797 0x168c42443fb8de6)))) (q (q (q (w 0x18140d485d48b07 0x4dc10985d28353 0x36c036802b0427 0x168e2c585790f3e) (w 0xdb42e9c5a108e1 0xae43c087150f1e 0x1a2a1b6c58b0af2 0xd3a271c71509c6)) (q (w 0x17be036807b012a 0x238c5b1802b08a9 0xf7c05785a288ab 0x2d1a1efc749015e) (w 0x168c37e45f3815e 0xf7c3b345f9968e 0x16842b543df8e4e 0xa2c00e81d70bfb))) (q (q (w 0x17445b188e3051a 0x1c540f783c50f86 0x1d2405787810de6 0x182e1ef8727078b) (w 0x189601b81d70b9d 0x1da2305c60b0ecd 0x10041a7462b8aba 0x1b4015803503c6)) (q (w 0xac4bc44018dfa 0x1dd434c886506f6 0x168c200463387d6 0xd1c2528b6311c6) (w 0x1e043798775015e 0x10063b387270c16 0xbc14780f50d31 0x168c3da86fd1282))))) (q (q (q (q (w 0x1004057855916c6 0x3d6200862b0e4e 0x129422e84550e4d 0x1d9c07a860b068e) (w 0x1b0c07985808803 0x115639381d9031a 0x3dc56486310951 0x2bc0f784550d32)) (q (w 0x3d420087270e2a 0xdcc28740f58ece 0xf24406437386e2 0x1c542f7836c8803) (w 0x188447189190de6 0xf7c39387750cda 0xdb63b3874901ea 0x1c9c5b184e311c5))) (q (q (w 0xdb61b683df0ece 0xac036821315c1 0x19141c6421384e6 0xbb44c5854b083e) (w 0x7343c086f30eea 0x2b3c146844b041a 0x19b432585590b72 0x1b404a834f00ee)) (q (w 0x1bf45b188e3006a 0x129439380af0802 0xa2c09342738442 0x73435d8143051a) (w 0x2b844a0830104ea 0x1ed42dc857b0dfa 0x1e043c785590b46 0x1c9c0578221094a)))) (q (q (q (w 0x142a07ac0f504e6 0x3d2093c4970932 0x8ea07ac767079e 0x238c015806d00f6) (w 0x3d41b6871516c6 0x16b207ac7670e4e 0x8ee0b8814389fe 0x19b4139c64b06e5)) (q (w 0x9d637984a5051a 0x13dc28f80a11649 0x240c17783af0662 0x219c408850f1232) (w 0x17742ef85e10fae 0x104c13a89410aee 0x9d61b8878109a6 0x76437e89f50d31))) (q (q (w 0x3d413a81c1039a 0xa2c47542758e4e 0x15ec441836b090e 0x19bc0e681d303ae) (w 0x1c540f785d10ab2 0x129413a87810de6 0x1dd43a4872709a6 0xc0c303880684eb)) (q (w 0xdc40e6837d0b8e 0x1bf401c87810de6 0xdb613a83c90802 0x13a41b9c1d30c49) (w 0xa94139437d8ba2 0xdf438a42a58bba 0xd3c1e587810de6 0xf2407a836d0432)))))) (q (q (q (q (q (w 0x150a1b6c72704ea 0x100437e838d8072 0xdf21e5c76b0dd6 0x1dac1e5870b0bde) (w 0x9d4393836d0dd6 0xac1da42758e92 0x1bcc3c086fd0a86 0xdb613a80f512d2)) (q (w 0x2bc21dac9b70df9 0x9d41b683c9151a 0x17ea13ac3cf01ea 0x7bc1ee436d839a) (w 0xf2e39387150d86 0x1f5c4b582130ce1 0xa3c4a085dd0f4e 0x6aa109c7270142))) (q (q (w 0xe40e682a50f9a 0x1d24393877515c2 0xdb21eec6fd0de6 0x29f42a1436d8072) (w 0x129409883dc87bf 0xd3a098c275079a 0xf741be807b1652 0x1bcc3a487270e2a)) (q (w 0x10061e684a50f02 0x115624b84991201 0x4c613a81310801 0x100613a83cd1256) (w 0xe2c1f782cd07b1 0x15d45828b7f0bee 0x1e5c03d85f1013e 0x1bcc3ba87150796)))) (q (q (q (w 0x15ec2c5860f0af2 0xd3c20087270ab2 0xf3407a84a5029e 0x4c6098834704ea) (w 0x10ac4a08303131d 0x188404f87b50c7a 0x53e48183ff0c52 0x2c4c45789630a3d)) (q (w 0x53c1f783ed0cde 0x112424183b9069e 0xdc43618561101a 0x12943a483dd0426) (w 0x1e0409880f50826 0x9d43c787750e4e 0xe7404788f4829f 0x15d40f984de8427))) (q (q (w 0x171c3b086430156 0x20c518804083e7 0xb7c436801506ce 0x7ca020c9bd097e) (w 0x104015872b09e2 0x2b8c4de84bf02b6 0x2c6c37e8ae1039a 0xd1c109892b0906)) (q (w 0x4c407a8413029e 0x1dd439386f30f02 0x187a020c2750f1e 0x1774050828f044a) (w 0x19441a7414f8cda 0xdf41f5806d00f6 0x4c407a8749174e 0x1c5439386f30f02))))) (q (q (q (q (w 0x27c32f41f38082 0x1b4003879f085e 0xcec1ce83eb11ea 0x8960a787148427) (w 0x27c3e485111389 0x1b419d83eb160a 0xf5a1eec39d11ea 0x17dc30483ef059a)) (q (w 0x27c053857516fe 0x183c1a7807b0be2 0x1e5c2c583dd0af2 0x7cc1a382250d86) (w 0x1c9c3ba80410e2a 0x4c420984a50de6 0x3541ef404181ea 0xd3a07ac76b0dd6))) (q (q (w 0x158c3cf4131850a 0x896080854c83e7 0x1412166c5750f3d 0x1d22166c2cd00ea) (w 0x1e0437983dd871a 0x1b94575854287bf 0x1021ffc0d50e42 0xe43a540418aba)) (q (w 0x74642c81d08803 0xb42020c0410f2d 0x1fcc37e4045808a 0xb9458883da85a3) (w 0x2d8c2318391006a 0x103c32b858b0c1e 0x10aa172c7d3000e 0xf6e04f80a114a6)))) (q (q (q (w 0x1c5437e806d0fe5 0x15e406a83df0f62 0xf143b3445d8b16 0x1dd422e8221078b) (w 0x138e03b85a68953 0x16b4136830102e1 0x7414684ff0a96 0x1c545b0884500ea)) (q (w 0xac271834f02b2 0x1d9c3d880af16c6 0x156406a87810de6 0x162c2bc866d0bba) (w 0x1d7c2b54171868e 0xc42271c0af0b56 0x2a1c4e08077064e 0x12a40b887748623))) (q (q (w 0x36a0b8c72709a6 0x15ac2d085ab006e 0x74c0eb88eb0516 0x1c542e8837d06d6) (w 0xc4c37e834f0e0e 0x1bcc3c0874907be 0x19b431087270f16 0x162c30786050af2)) (q (w 0x2a72189c5590af6 0x1a6438a8a2900b2 0x36c3ea8b610056 0x13b41ed84ef02be) (w 0xc4c578831b09ca 0x19b42c5864b0af2 0x134c24887270eea 0x1660b880410826))))))) (q (q (q (q (q (q (w 0x1c9a0b8c22108b9 0x1d9a0b8c171078a 0xadc03b872705ca 0x1bf41a78383061a) (w 0x18642bc8b1b0f3a 0x35420786570b16 0x173a172c17100b2 0x5940b6803b157a)) (q (w 0x2d8c03a881b16c2 0x1e3c3d88715015e 0x3543c086f30ece 0x162c2bc866d0bba) (w 0x5c41a382e50e4e 0x1bf20b2c77500b2 0x16c1a741718e0e 0x2e9c1ef86fd0e0e))) (q (q (w 0x187202dc0410f16 0x7544b1843b059a 0x121448c83af029e 0x1e3c3a48ba70e2a) (w 0x19b431086f30f16 0x19bc457805b0e4e 0x594209804100b2 0xa2c0f6832880b7)) (q (w 0x112c4d784db006a 0x2b842a18485159e 0x1e04379878b0f1e 0x1c9c37e840f0ae6) (w 0x10433788af1636 0xb2a166c3470826 0x73c1a742e593e2 0x36c2f8806d0056)))) (q (q (q (w 0xe2c214809f0f3e 0x12140f784490a36 0x1e2c3c787150796 0x103c32b858b0af2) (w 0xb3439385590af6 0x594020805900b6 0x13c34d40598eea 0x16602c879680b7)) (q (w 0x1620b2cb1b0df9 0xd4448c4059879e 0x2bc3b342cd86e2 0xa34283430d8e4e) (w 0x2b8456781cd0516 0xdda189c7810dfa 0x11ac2ea803b03b2 0x68c58d87150282))) (q (q (w 0x1d2418d85750626 0x1e0405380ab1272 0x15e433683030de6 0x1f2c2c5860f0c0a) (w 0x2c1432f838b069e 0x1e5c1ed86c30892 0xc4e050809f0f16 0x1c9a193c07b0b75)) (q (w 0x164020830d0626 0x1b403d8130861b 0x1f141f589788263 0x7ec0a843138056) (w 0x23c09a87e7047e 0xc4c1ef86fd0653 0xc4e3e5874906e2 0xe6416e82e30c65))))) (q (q (q (q (w 0x1f2c237805312b6 0xc142ea42e38626 0x11642828775174e 0x1a2c164803701ee) (w 0x1d9c37987810e92 0x228c0fd8a3e860b 0x4d609a8835120e 0x47c2c6848b03d9)) (q (w 0x1654145828d0c5a 0x734567844b006a 0x1e0426981350dfa 0x16e420785730de6) (w 0x1f0a08fc02b0ab2 0x2c6c330888b03ce 0x1e2c08f848f0f1e 0x1ac403b876716c6))) (q (q (w 0xc141a7879f00e2 0x181403880770d62 0xd3c2c5879f16c6 0xb8e3b3878b05c6) (w 0x9b2182c3730ba1 0x15640ab802d0b42 0x1ac4587802d8f3e 0x2d8c0a78b670d86)) (q (w 0x1e5c3b382e30e2a 0x16402087810de6 0xca20abc727061a 0xe8437e426d8056) (w 0x19a42de81f485c7 0x1bcc3c7859513b2 0xe74029831283eb 0x1ac409a86fc8627)))) (q (q (q (w 0x15e406d802b07be 0xd3c3cf80710b16 0x47c51740718626 0xe2c17a83bd0f16) (w 0x225c12d82c1017e 0x183c06a831b16d2 0x2fe1a7802b0b16 0x2fc11081f502c9)) (q (w 0xc4c1a7807700e2 0x162c3cf857901b6 0x16402087270f2e 0x123a038c157061a) (w 0x8643bf84ad0632 0x1ac4224844f073a 0x1ec03786c3069e 0x1c9c0368715029e))) (q (q (w 0x1c43cf805902ae 0x2d205fc30d0082 0x1944464848f033e 0xd3c359839d0432) (w 0x53c03d806f0d8a 0x1b405f87290e2e 0x16402080710f3e 0x1c6a02cc157061a)) (q (w 0x2fe481807187d6 0x1bf2004c0090df9 0x2a7437e403f807e 0x4d642c81b0823f) (w 0x5620abcab50df9 0x230404c41598096 0xac17c4165816a 0x67e2f8846b013e)))))) (q (q (q (q (q (w 0x1620d8c4f10a11 0x14cc2e341f58ab6 0xc145b1425b8b72 0x1cf43ae870b05eb) (w 0xc3638f86eb0ed6 0xc4e30e83690875 0xa9a194cb3b08a9 0x2bdc2fc435183ae)) (q (w 0xbd438b43698e96 0x1ca419487690dea 0x7d41b4830d0e96 0xc361b8871885eb) (w 0x1ca21a8c24706a1 0x17cc0b843698ab6 0x152a1b9c34106d2 0x15e4238851d0572))) (q (q (w 0x162c3e98b130612 0x1b9438c830d0e4a 0xdcc02c43a18e42 0x14142ea846286e7) (w 0x7c03b8311093e 0x238c5b1841f0862 0xda4057841d1382 0x162c30c860f09a6)) (q (w 0xe4420786571622 0x17d416384628623 0x1dc28285410baa 0x2d8c20f8431003e) (w 0x2bc20e89c111c6 0xe0c58883110742 0x103c30786190cae 0xdcc1a783910b16)))) (q (q (q (w 0x1da2163c2f500b2 0xc2a188c0590ab6 0xc42185c34f07de 0xda402c42c7858e) (w 0x9b61368b6286e7 0x9b437e85f30681 0x238c0d4866a84db 0x1e1437a83710b16)) (q (w 0xd042ad841d0866 0x1641b9826d069e 0x1620d4c311058e 0x6a60d4826d8222) (w 0x1c5c3c286f50609 0xda42ad874b16c6 0x1d3418283f4858f 0xdf41f5860500da))) (q (q (w 0x1cec38487d30b16 0xb1c374875f126a 0xb1e0d4805906d2 0x53c0188ac50d7d) (w 0x1d7438589fd16c6 0x6a4163871f0e7a 0x4ec52b403181aa 0x1e1412d86528353)) (q (w 0xb1e01c81cd0a1e 0xc4625f837102e2 0x6a21bec02b0859 0x121a188c1f50622) (w 0x99c37a827303ae 0x250422a828b051a 0xdcc25284d303ea 0x195c336864b0bba))))) (q (q (q (q (w 0x13720ebc5f9081e 0x147c3c883070662 0x11541f683ef04d2 0x156c33589411232) (w 0x192c31085dd0826 0xd3c2fc80a10cda 0xc4433788af03ae 0xd041b9803100b2)) (q (w 0x4451341d780b2 0x99e09d87950cfa 0x215c239874706f9 0x46415f8b8f03b6) (w 0x151c5478a5d03f6 0x3444342698992 0x99c09b826910aa 0x125c12d855884cf))) (q (q (w 0xe41b881cd058e 0x1640fa82670dfa 0x1641a0803103ae 0x15cc383830a83af) (w 0xebc31086050c1e 0x19b42c5840f0dfa 0xc341ff8b130fa6 0x1bf2133c4130e46)) (q (w 0x75c133870706da 0x159427442678062 0x1e32134c58b0c0a 0x17b420842738ab6) (w 0x192c310837108aa 0xdc28282c90cda 0x183c164898104d2 0x15cc08382730b16)))) (q (q (q (w 0x164133834f081e 0x99e0eb80310826 0x99c134c1f50e95 0x1c6038866a84cf) (w 0x1752139c03104ce 0x1943e780770ace 0x11542ad878d0592 0x41c1b8866b1232)) (q (w 0x18142b98273069e 0x162c20786210c96 0x99c0eb84130cda 0x9b413480590062) (w 0x192c0c78832820f 0x15d406d418f8cda 0x75e2c58579060a 0x2b3c055828d0b9d))) (q (q (w 0x17741a8881b0a86 0xebc18942678cda 0x19ac48c830503ae 0x53c33686210652) (w 0x1bf40e089f483af 0x1ca437a81d684d3 0x75e3a587170826 0x7d6083803103ea)) (q (w 0x49609f81010249 0x8c209fc4090d65 0x7bc53080a7024a 0x13a42ed87d2824b) (w 0x1fa4351426d8842 0x78c204802b1576 0x1ec037834f0676 0xddc2ea427380da))))))))) (q (q (q (q (q (q (q (q (w 0xcec1fe8358857f 0x15e413942c7894a 0x1692139c58b09d2 0xd920e2c1c9038a) (w 0x130c15141c993f6 0x145c1f280610422 0x195c2b982710a36 0x1b42ac857b081e)) (q (w 0x84409f87968423 0x61c0b685170936 0x21140f78b61090a 0x1e7c037840f0cae) (w 0x258c25381b0827f 0x18745a883d70876 0x18842ba803b0c12 0x162c307866d0c96))) (q (q (w 0x2ac050866f115e 0x1960578065014e 0x8ea050c3031045 0x1d4081801d030e) (w 0x8c2057c84516c2 0x1ff20b6c77b14d2 0x1d0c39f826b038a 0x1dec01582f902da)) (q (w 0x27c055813109d2 0x15642dc840f0b86 0x24bc05a86a48263 0xfac003842f0fd6) (w 0x1bc1a78651073a 0x2d1c3cf85f100da 0x1be2c585790262 0x170c27489cb0461)))) (q (q (q (w 0x2bc06d4131881e 0xe2c217819082db 0x6c61b487268323 0x1ec03a84670595) (w 0x7c40f584e6838b 0x84620785c30462 0x8c4117820903ed 0x277a0fbc01b0246)) (q (w 0x1eec010818509fe 0x82603a80d70b6a 0xdc06d8023100d 0x2d426881648047) (w 0x14dc01bc099059e 0x7dc06e416591f2 0x3761ad85c901b2 0x24641648455173d))) (q (q (w 0x8ee1f783ed06e2 0x2462135c0bf069e 0x9c62c588111402 0x1bf2165c405058d) (w 0x2b2c34842cf918a 0x1acc43d8768860f 0xe2c52d89ae8617 0xc4620786570a36)) (q (w 0x1bf2094c1290df9 0x12c37e417b82f6 0x4e609c86fc8097 0x1bf2095c12b0df9) (w 0x11c37e43138ffe 0x6e60dc86fc808f 0x1bf20dfc1bf0df9 0x10c37e4137826e))))) (q (q (q (q (w 0x6d60da86fc8087 0x1bf2026c04d0df9 0x4b437e41b38366 0x7760ee86fc825b) (w 0x1bf20edc1db0df9 0x68c49d4329915a 0xd664e886fc8663 0x1bf20f0c1e10df9)) (q (w 0x209c37e43658c4e 0xdce50286fc86db 0x1bf21bec8350df9 0x213c37e43a18fc6) (w 0xf161e886fc877b 0x1bf21e5c9ff0df9 0x203437e43d19476 0xf6e56186fc87af))) (q (q (w 0x2bc2119c2330df9 0x6dc37e43df8346 0xabe15786fc836f 0x1bf21f2c9f50df9) (w 0x2c9c37e43f59646 0xffe4fb86fc87fb 0x1bf2202c8a90df9 0x2d4c37e4237846e)) (q (w 0x64e0c986fc8823 0x1bf213dc27b0df9 0x201437e441d9166 0x68e0d18ba08843) (w 0x1bf2216ca1d0df9 0x1cb437e44339736 0x113e50d86fc8877 0x1bf222cc7110df9)))) (q (q (q (w 0x296437e43218642 0xaee15d86fc88bb 0x1bf2231c5690df9 0x33437e44678b32) (w 0xa4614886fc819b 0x1bf20ddc1bb0df9 0x98437e446f8b1e 0x127e54686fc84c3)) (q (w 0x1bf2253c85d0df9 0x37c37e405580aa 0xe9e1d386fc81bf 0x1bf21dbc3b70df9) (w 0x96437e43f987f2 0x5460a886fc84b3 0x1bf2251c4a30df9 0x72437e41318262))) (q (q (w 0x5660ac86fc8393 0x1b7a022c0450df9 0x46c1c444a980b2 0x15642e486fb12e2) (w 0xe2407288888713 0x10c34c44d1809a 0x136e4b8838903b2 0x143414684c109ed)) (q (w 0x13961b58833170a 0x25c430f81d91755 0x185a27bc66d0bba 0x394361828f01d6) (w 0x1c9c25484f71112 0x13fe147809c89ef 0xc5c283c051006d 0x13405c82f8862f)))))) (q (q (q (q (q (w 0x175427a87d48a13 0x167c1c182b709c6 0x40417c85750076 0x27c00d80a70056) (w 0x17c4235807b0ada 0x13da053c34f068e 0xdac15244e38ab6 0x1e4081858c89eb)) (q (w 0xe3a03cc1230ffa 0x1c8c3dd87fd003a 0x1bb4243438f8dca 0xe3c0f7828d00f2) (w 0x2b3c1a8844b041a 0x16e433685dd039a 0x103c32b85590b92 0x126c24a85168a17))) (q (q (w 0x5cc02f81428937 0x8bc00e8103030e 0x1eec3fe86fb0456 0x47424345118246) (w 0x7bc14686fb0516 0xa8428887230dda 0x9141c7411d839a 0x112c0e68acf06a2)) (q (w 0x16e433685dd0e42 0x12fc50842a18ab2 0xb041c584b30a32 0x8c403683e707c6) (w 0x103c2b985590b92 0x121e2718728871f 0xa2c2b585ab02d9 0x11844b885bb0316)))) (q (q (q (w 0x195c24d855906b6 0x1e7a0b6c1ef081e 0xe3c2b582270b56 0x29c4198409051a) (w 0x924122836b0d66 0x7d41a8816d0486 0x1b8437a87770f1a 0x17242bd86570936)) (q (w 0x103c2ee864b06b6 0x13dc269866d0ab2 0x29e24381ef09c6 0x1acc41980e510b1) (w 0x1341c4836b0492 0x15ec05384e309a6 0x103c32b849b0ab2 0x1a6a0b6c48703de))) (q (q (w 0x25c41c481d90086 0x19ac48c83af09ca 0x1ddc3c6874b06e2 0x15ec32b849b02da) (w 0x156420786210c96 0x7bc27184d30cda 0x173a021c0a7090e 0x1b8437a8ae9006a)) (q (w 0x177453b8351051a 0x29e2ac835b0cda 0x5b61a78409071d 0x1e3428586b30246) (w 0x177422587570486 0x103c32b849b0cda 0x134c15084e303de 0x13dc2af804309ee))))) (q (q (q (q (w 0x2bdc057879e8087 0x15641ad86e115d2 0x11bc0cf834e815f 0x62e2ac835b0dc2) (w 0x1a6c35987b30a0d 0xb45b3834f00da 0x1da4257802b0f3e 0x1bd43c28ae915ee)) (q (w 0x10c11084e30dc2 0x62c0cfc55906b6 0x19aa0c5c48709c6 0x1ddc3c6874b04d6) (w 0x19b4325862109a6 0x9ae209858b0c0a 0x62c13580310dc1 0x6420c5c04309c6))) (q (q (w 0xbe445d842b0056 0x67c01841918636 0x1ddc0d886e100de 0x10c27182210316) (w 0x161a018c4f70abe 0x216441981c10026 0x9ac0268509112e 0x1be018804309c6)) (q (w 0x27407280e70835 0x1da40f080a5069e 0x121c37a87850eee 0x62e037803109c6) (w 0x1acc07383c30ccd 0x246450b819f81ca 0x19b431087770e96 0x138c037818b05f3)))) (q (q (q (w 0xb0418e406f8062 0x1e340e688950f76 0x120c0c5c40f0ae6 0x1bc27183df0636) (w 0xc7602184e304d6 0xd3c03683170315 0x167403c82310916 0x58412286b304ca)) (q (w 0x112c3ab8acf06a2 0x1e340e681230a9a 0x177426986f50f0a 0x15642e485b90cda) (w 0x1b14019808480f3 0x1d2c3b480a50f76 0x1bd43c2878d039a 0x1ddc150831d00f2))) (q (q (w 0x10c27184d300de 0xc627b855f0062 0x10e2f8809f0321 0x1922037c2dd01f9) (w 0x1acc308824900e6 0x218c17540798616 0x1e407288590d8a 0x7bc3bb87690722)) (q (w 0x4842b840798e52 0x2a0c12586fb051a 0x19b42ee84eb0492 0x195c24d85590b92) (w 0x1aca042c1ef081e 0x14f453c40a58cce 0x177437086b30492 0x216454140fd8cda))))))) (q (q (q (q (q (q (w 0x3b407486b30243 0x62e18d83b482c3 0x1b0a132c1e10dbd 0x13441c4836b031a) (w 0x103c2bd86570706 0x1b7c02684d30ab2 0xc413a87270316 0x636018827504ca)) (q (w 0x1d2437984f509b5 0x19b436f84a509a6 0x195c24d85590af6 0x63439381ef081e) (w 0xf3c3ba803104ea 0x4f40808582831b 0x25c437d828d0516 0x126c2ac85c911d6))) (q (q (w 0x4f60f7840f0cae 0x91c122828d0a55 0x1e042258acf081e 0xc425284d30de6) (w 0x63639381ef031a 0xc40c683c903bd 0xbb2132c44b031b 0xddc13ac28d0f56)) (q (w 0x1bcc3368acf0c96 0x91c12281cd0f02 0x134c393877504ca 0x1574018818d094a) (w 0x99650183b0831b 0xb2a0c6c18d0f2d 0x88417a82730056 0x97a139c18d0062)))) (q (q (q (w 0x156c0c642a18fa6 0xbd62408b8885d7 0xc2e38f81f50d95 0xc3418bc1cd031d) (w 0xc2186c6e50e32 0xbac394418b8316 0xbac26980ae863b 0x1bd41528776815f)) (q (w 0x15ec32b849b06d6 0x1564207874b027a 0x21421b5c1ef0cda 0x112c5678351048a) (w 0x195c0f7849b0dea 0x134c336840f0bba 0xbac018831d094a 0x13413986e08713))) (q (q (w 0xbac0c680310596 0x62c05742738316 0x9cc1a78079063a 0x2be1c482eb0316) (w 0x1d2c1b8831706d5 0x129439484d30dea 0x1ddc01882eb015e 0x13bc17640af85d6)) (q (w 0x6342af80ae8317 0x9ce1e4849e815f 0xc741398785014d 0x6341e4855b067a) (w 0x1c7a053c031015e 0xc1439e42cb83ea 0x7d427486eb0ed6 0x283405382cb0bde))))) (q (q (q (q (w 0x9d2053c031015e 0x112c1a883770516 0x1bd43c281cd159e 0x9d6336864b0bba) (w 0x134c1398777063a 0xc40c6855b094a 0x3ac34d4273815e 0x240c0ec8aed0597)) (q (w 0x1bd43bb874b054a 0x156c25283b70c42 0x156c17c866d0442 0x2bc018818d063a) (w 0xc32053c273014e 0x9cc053877704ea 0x6342ad84a509a6 0xc60c6855f0062))) (q (q (w 0x9ec000815d07c1 0x12a4053c2e305ba 0x6dc122863a815f 0x26bc26c815f09e6) (w 0x27c00d82010606 0x1ec23585f10056 0xb5439286cb06a2 0xd6c33685dd0e42)) (q (w 0xc433788af0ab2 0x12a20aec0af069e 0x1214297418d8ab6 0x2ac09282450cb2) (w 0x1ec2f8864f0b56 0x7bc2ac85c906b6 0x1bd4370840f0cae 0x5740c681b78f22)))) (q (q (q (w 0x2be01880af069e 0x1b8411081d70eed 0x12a2057c0af031a 0x2bdc09f415d86d2) (w 0xd3a09fc78d0dea 0xc43c8813f036e 0x1b840c6815d015e 0x13fc42240af831a)) (q (w 0xef409fc09f0172 0x11d408d823100da 0x7bc01885590b92 0x441de415d809a) (w 0x57c32a8b61013e 0x1340ae81b788b2 0x4fc214415d8062 0x103c32b851b0716))) (q (q (w 0x1e2c242845103de 0x2bc0d8815d0f1e 0xa8a09fc55b0062 0x40403081d30516) (w 0x1bec530897111d6 0x7bc24d85590b92 0x17741a8840f0cae 0xb142ff41d38cda)) (q (w 0x74c12487670562 0x1d24481837103aa 0xeb424d866d0c42 0x103c32b85170a36) (w 0x19bc457896303de 0x117c1b0878b090a 0x4fc2ad878f0eea 0x6c4057803102ba)))))) (q (q (q (q (q (w 0x27c05c81bc827f 0x11d4036846882bb 0x6f6018804d077a 0x19b431089a71231) (w 0x195c242851b0716 0x1e343a581ef081e 0x15642e481bd0f22 0x4fc0f780af02ba)) (q (w 0x4fc3bb81b10062 0xc402681b683a7 0x6de0e981b1015e 0x9c404280e50d65) (w 0x1bd43c6874b0ed2 0x4fc0e981b7015e 0x21609f87770362 0x157c02c40af8aba))) (q (q (w 0x4fe2af84a880b3 0x5740de41b7810a 0x2bc0b081b682bb 0x1744224085810a) (w 0x7bc01885590af6 0x166c0f8865a80bb 0x15340c380af89ce 0x48c2618a77048a)) (q (w 0xb5433187250896 0x88437287210e46 0x15642dc866d0bba 0xc420786570ae6) (w 0x90c0b641b7810a 0x474357850b0246 0x172433685dd0f12 0x6dc32b81ef0936)))) (q (q (q (w 0x15642dc840f010a 0x17743ab878f0062 0x47601880850cda 0x48c493829f0df5) (w 0x1e2a0b6c1ef1016 0x4740b681bd8ab6 0x15642e485b9036e 0x5b43c641d3810a)) (q (w 0x2140e981b7023a 0x2162ac85b90b92 0x1ec2f880ab0249 0x1b7c147830e8157) (w 0x4f4020805d1112 0x11e433c405d894a 0xb1c1f5818109c2 0x4764aa833b098a))) (q (q (w 0x2141e0855b00b9 0xf3424f830a824b 0x1b2c02c80850062 0x1b840fa877680b3) (w 0xd3c05586e082db 0xf34110816d023a 0x17241ad866d0c42 0x92409280310ab2)) (q (w 0x16402e84a5027a 0x16402e855f010a 0x4943944059810a 0xa9407583c28157) (w 0x5b63bb874b0d66 0x4f4124866d0dea 0x19b43108221023a 0xf34252813d0492))))) (q (q (q (q (w 0x15642e4815c823b 0x1b1203cc07903de 0x3941f789ad0b8a 0x1acc4818919054a) (w 0x1e431087770e96 0x7bc24d866d0dea 0x924122840f0cae 0x17408e834f027a)) (q (w 0xc40928085094a 0x17202cc0ab00b2 0x21405580590abe 0x156c02086de80b3) (w 0x1763948041810a 0x126c37a82670f21 0x1b84207865703de 0xc402c804100ba))) (q (q (w 0x17608182248083 0x17740e6830f1639 0x884567828f0cda 0x6c402080590ab6) (w 0x10407280a480f3 0x7bc0e6857b0746 0x15640d880790f22 0xd8a020c0590062)) (q (w 0x13402cc2db0666 0x2161af833a80f3 0xd4a055c0750b19 0x2b7c019837509aa) (w 0x102419d411d8cca 0x102c1cd8066824b 0x11602284930886 0x2bdc574802d1721)))) (q (q (q (w 0x123c02082210432 0x1e1437a855906b6 0x35407e814f0d8a 0xb601884e30362) (w 0x12bc0f983ed00c9 0xd3c235807b0be2 0xd6c0208221005a 0x1bd43c687910ab2)) (q (w 0xb601884e30362 0x138c01681e10dc1 0x216459c869a80cb 0xde2033c0e501d6) (w 0x92c4a383d30756 0x2943598aed000e 0x19409ec34f00ce 0x19b431085dd0362))) (q (q (w 0x1e1437a858b0c1e 0x196271802d0dc2 0x88410c819f04e1 0x1b84018848f0082) (w 0x138c032874b005a 0x5740338aec82bb 0x1b84032874b0cd6 0xb4271866d0bba)) (q (w 0xdec4908832805b 0x1141f7869b03b2 0xc9c257826d048a 0x494362834f00f6) (w 0x3540fa814f01fa 0x13dc0d880410442 0x192c37a802d094a 0x17741a8855906b6)))))))) (q (q (q (q (q (q (w 0x4f2022c4e30cda 0xb427b81b100f2 0x18842ee87850dea 0x1b842c5860f0cda) (w 0x482032c4e3008a 0x19b437a816d01ce 0x1d2c15281d90d36 0x19b402286e100ca)) (q (w 0x129427181b10dea 0xb62718777005a 0x7343c889270f19 0x138c0d885590b72) (w 0x1f4a022c031005a 0x137c00d80b1064a 0xd3c24487c30baa 0x4942f5859d0446))) (q (q (w 0x42c2b585710a9a 0x1e1458087f90e96 0xa2c14682470f22 0xddc2dc88af054a) (w 0x1bd4567844b014a 0x10433685590cde 0xc427b84e30362 0xb40e68045094a)) (q (w 0x1b12016c4e30eee 0xb40d8814f01e6 0x138c37080fd09c6 0x58401640318362) (w 0x1a6a016c03109c6 0x1063c88031823a 0x1160b181c30ff9 0xb42032c1391375)))) (q (q (q (w 0xb438a40678112 0x47c19083da80f3 0x12a44eb808900d6 0xb44eb40a5805a) (w 0x3562ad80a48163 0x1a6c0ec82bf08f1 0x1c5a079c6210f0a 0x29400b802d01aa)) (q (w 0x356016820e814b 0x1c9c009828f02ed 0xc6c1a688970d86 0x19b42ee857d013e) (w 0x2242b085590af6 0x2eaa07ec0790952 0x39451887d306f6 0x1dd407e80c3018e))) (q (q (w 0x12a4044840d0afa 0x3a409a40c380f2 0x1e425480c30aba 0x1532024c4a90092) (w 0x27640f3844b1312 0x15642dc872702d2 0x15f404f80890f1e 0x12405284a90112)) (q (w 0xb4107804980f2 0x1c2a024c049002e 0x12401686c903ea 0x12408386e0814b) (w 0x1e2052c0a5031a 0x2c2033c0a500ce 0x13c165407982e2 0xf4c3a5878d0d66))))) (q (q (q (q (w 0x2e5a027c66d0c42 0x96457640c38092 0x12406187d3009e 0x156c03c834f014a) (w 0xd02027c0b100ce 0x90c1e240798092 0x13c08880668187 0x4c21183e6809f)) (q (w 0x2342258243047e 0x29405880678092 0x2e442c40c7809e 0x234009855b07d2) (w 0x90c015823f1006 0x7342258acf040a 0x2c4046804f0ab2 0x1a5a063c0c7014a))) (q (q (w 0x242438c40fd840a 0x20441f189190716 0x17742f083eb0c2a 0x285c42c8a770a7e) (w 0x1d22083c1cd0092 0xa342e5411f8092 0x524106872707e2 0x112c567866b170a)) (q (w 0xd3c016811f06e2 0x48602781cd018e 0xdc40e686f3031d 0x93a08fc11f026b) (w 0x63c2ea84c30b9a 0xdc43358b8507a6 0x112c567820d06ee 0x734336864b024e)))) (q (q (q (w 0x16e402e8079027b 0x4842c585591022 0x13c01680c7069e 0xac0e68204809f) (w 0x13e02787c0818f 0xf1412081fb02a1 0x2940358089008e 0x111a090c04f0162)) (q (w 0x53e024802d041e 0x53c09080670149 0x10bc29f40678242 0x2e4247892f10b2) (w 0x18fc37c84ad07d6 0x156c1ce8651050a 0x1d2a05cc35d011a 0x39c34d855910e6))) (q (q (w 0x1242ad808d020e 0x13c0a780670172 0x19e09081cd014a 0x1f4c51880eb1619) (w 0x73404482c901fa 0x4843a4813506e2 0x2c4033834f0092 0x17409e40b9814a)) (q (w 0x162c2ac88110b72 0x2e403c802d805a 0x19e0908067069e 0x19c252811f0241) (w 0x2c0a06ac0d50173 0x1a6c01982050c0e 0x1e42ad810701ce 0x35404683b9012a)))))) (q (q (q (q (w 0x48405280b9039a 0x13e02780670092 0xd3c01680790171 0x1dd4016c121009e) (w 0x13c0168110809f 0x1a2435b8b5a805b 0x157c016404f8092 0x1e609f802c80cf)) (q (w 0x3a442c80c311d5 0x1e4058802d0aba 0xb40778078811b 0x296255864c812b) (w 0xcc5c684ab0359 0x1c6439186851546 0x29442d40498092 0x13c0198b8d035a))) (q (q (w 0x12414780e90cf6 0x7344338079005a 0x19cc41088150346 0x742024c08d012a) (w 0x2c402480e90aba 0xb6033802d0952 0xb2024c05b0f19 0xb0c158404f84c6)) (q (w 0x10dc28682e9028a 0x246404984550872 0xdc4480879b0cd6 0x1d2456487750d86) (w 0x188432588150832 0xb433686730bba 0x13bc17883030636 0x124424e845d09da)))) (q (q (q (w 0x6ea02dc02d02f6 0x1d62033c02d02f6 0x1d2433580bf0476 0x134c209877500ce) (w 0x2054336864b0c42 0x274c0c940798ce6 0x5ec13f82870512 0x1e43c5408d805a)) (q (w 0x12c0e4405b80b6 0x1e6016817b0636 0x97428681dd0e8d 0x704336808d0c96) (w 0x13bc0dc831b005a 0x1ac22e84ed080a 0x16c0bd8491093a 0x15442b0408d805a))) (q (q (w 0x234323843b03fe 0x16e016817b00b6 0xb402d8491074d 0xa244e981b8811b) (w 0x16c2ad826a812b 0xf9a02dc08d00f2 0x1c1f583e10002 0xa24140853b085e)) (w 0xaa401b8ac911d6 0x1e6016881f057a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14161666199),(1,1040449725315358862),(2,138551015956594),(3,6510313560),(4,129207717257262),(11,16711803063),(12,117661637238967),(17,12323713124063024242699),(19,9298217483318403924109),(22,186),(24,911224825362946110660528431151),(27,968390482010407065),(29,23575750736072334194630666),(30,87421510402193),(31,9731956782),(32,911224825362946160141034709039),(33,708172734943746079446115213343),(34,11142315362309238022189),(35,10671480878),(36,9298194958721317871695),(37,13892706350),(38,113810124955694),(39,59),(40,968391028141899890),(41,118211594543287),(42,118210050646062),(44,1121523315238363278),(45,1058472371303440430),(46,20267261987),(50,127558852665390),(51,136355214123054),(53,12282290222),(55,118211393192089),(56,986406523545329743),(60,42041865988653565259203724783253348449),(66,8523418197380954710175),(67,972895730301067417),(72,69520835506133846121111594),(74,103915258691630),(75,450385803542257681),(76,14228750536),(78,1277980),(80,914293953456300074),(81,247617327702812479853590470685),(83,1121516718168596526),(85,3367548648061371598905736111466753174546931735),(87,4125794409397401840113788348517491720164016162),(89,9335110971468507898056),(90,119311441690777),(98,981904030208155763),(99,1950159254032867375),(100,123709286916303),(101,6899883954540231516183),(102,1116995523334848558),(103,1585405616963985500),(108,157232243359766),(109,157232243359758),(110,1072090532207288853196399960086),(111,74961924054142259192291374),(112,9298217483321558515866),(120,136351656902703),(121,15201954723932767264855),(122,1008919572671488031),(124,554660008236435892330417995916),(130,977399330868158510),(132,1657522581810946093),(133,14905419600110310195234),(134,1058472921126355058),(136,16711942240),(138,5111746643766533032005462230925468),(139,11812397102),(140,12081004712),(142,111233499189733038693408785),(146,1121523315238363289),(147,24696889392),(148,100616656707630),(149,11342766126),(150,127004935774254),(151,927827291655569436),(152,6493501639416145502230),(154,1116948789191106607),(155,127005875298350),(156,15503515694),(160,12617969311018801094687),(161,164379270201354),(163,11409670193),(165,127006882013353),(166,842273745968218226),(168,833264898251276334),(171,101167351906350),(172,118211393019950),(173,16644907145),(178,76473229078271665967931506),(179,9298217483319410770074),(183,2140029502325308669962),(185,10994736881380184383498),(186,102815948431406),(189,129205167022126),(190,986406528108871734),(191,1121524412870746278),(193,12148154512),(196,7342497225312352008643822783447050),(197,911195501532244573910389325858),(199,3763572684186370572322),(200,581898014790398284340425842719),(202,9298276030116445962354),(203,130307833036971),(206,15503999127),(208,981897974974709789),(212,127558852731063),(217,97318255845422),(218,97317987409966),(220,96768433111086),(221,1117006519592108078),(222,16980426854),(223,93469629595694),(226,193140409412957761349448032266),(231,118211392749710),(237,97318390079534),(238,97318121644078),(239,136354945843246),(241,1040449725315334286),(244,15503999119),(246,1612345298024603689),(249,8080110801832988893206),(251,6287829258592954823239396296409103),(252,1950106471165779999),(254,102816485367922),(255,102816619585650),(256,986402131404865678),(257,100067639189619),(260,2150190451166623591223145204506647),(261,9335038901779036323954),(263,16711598134),(264,2332742053813524014039424399884310),(265,69823546725036846612226079),(266,102816485294234),(269,8744810645413869043827),(270,102816619053134),(271,7859263338288086687922),(281,465521978879489530048764035118),(282,1121499123834839191),(283,6899906540715874902062),(284,11141234744),(294,97024377391585950889074710),(301,15975330754186642186254),(302,842273747646120104),(303,8264961083726608728111),(304,1049437680767713326),(306,71032915316054894205812850),(308,127003324194862),(310,69823103471688896651452438),(311,136901748514988),(316,1117015867520688157),(317,986406529787338798),(322,986406526230118514),(328,136351992373294),(331,1139535512979595432),(332,102816619290738),(336,67706561197888378164084783),(341,8634062633025789968498),(342,68457574507644914914953834455820943370),(343,6936818037214422122542),(344,30226429398166602210934808),(345,4243233078741328805926),(346,1288079523287515147),(347,554663031952743786334015184918),(348,1288079526508879883),(349,102816619421742),(358,479173073694522140766168832452562491007003),(359,936862535503831086),(363,981902930159517811),(364,127008761258150),(369,118211392749614),(370,2028453909628634261218054658916386),(376,1139531114798727325),(377,1058472920455176306),(378,67707742032711722394656849),(379,1058466323519627465),(381,127008761372879),(382,8634112154473641828406),(383,436897547668619311),(384,21475295279),(387,8265069173413046321182),(392,66194370739048437453832234),(393,127558852591662),(399,1053962723422486682),(404,93469830922286),(405,30239791308823),(406,1121520566727778418),(407,15100985398),(408,103915862712367),(409,113813212414094),(410,121510666289355),(411,8264852997332330274842),(412,8265105228602035347534),(414,1135036313882026191),(415,995415378846400626),(417,8301998703555718029335),(420,851274341038809102),(423,1753174),(424,21475287081),(426,74961001586313289639059536),(427,86871082729502),(428,8375664079362954739758),(429,3547423),(430,136903627808882),(432,74962034928281279789801559),(434,8634058125027579256878),(438,11812552750),(439,83016886444082),(441,8670987648019868377134),(443,226505905512496),(446,100617260572718),(447,1771099123350428106766),(448,1914056233065988110),(449,1666451723256750181),(454,450403396600741919),(458,1058472919314014322),(460,118211795902578),(461,120410819158130),(462,120410953375858),(464,1058448727910498350),(466,83018967040070),(467,1121525514999652398),(468,1058472918575366190),(473,1062978720179241074),(477,1058466323385409650),(478,932332544376094766),(479,69823362131476081516896302),(481,16912613425),(482,101167351980078),(484,129208120270962),(485,936862535235395630),(486,15705333875),(487,2031841),(488,114363102060590),(490,1044962120432017454),(491,1117019716348993582),(492,1540278906820018198),(493,113810863341614),(494,9150512857061911707679),(498,127005405356078),(505,1013409981984587792),(506,1040450275608231982),(507,129206173704365),(508,779216205164716078),(509,614087780320748475737228697622),(510,127558852730926),(511,1058449279075696686),(512,1135020358949396495),(513,1013430327111262322),(515,1058448727105191982),(519,420),(520,127007485935662),(523,136354945687598),(524,1441281085924638766),(525,9298167903038693187671),(526,87421510426670),(527,53332421484570),(528,113811266019374),(530,1040449723436286066),(534,96768365830190),(537,1058455326389551150),(541,8670811988390463815726),(543,819698566112337951),(544,8486511197880870289497),(547,1117019165250994223),(549,458799),(550,134705409581170),(551,127008761053230),(553,175933269409838),(554,202316918300751),(555,14943150779228225789974),(556,8634058125025700208686),(557,2914801762269296582678),(558,1135036313881763886),(561,113811265994798),(562,50583642456090),(563,69823841746828046554710062),(565,1288077325875011598),(566,43432789884945),(568,960673812940915499691307376719),(569,124808731189362),(571,193520556802128),(572,193520556769297),(573,9335110950026084720754),(574,270242368001851406),(575,9150593986733705797712),(582,134704335839346),(583,15705358563),(584,15436898419),(589,203417369485362),(590,1062978719843835950),(591,127008761307182),(592,30790016876566),(593,708177873468824838303958548511),(595,127005002817582),(603,9334894775044209459368),(606,129208120172658),(613,972895731307823218),(614,3691372569),(615,6936868843000473018281953585455155),(619,11878719513),(624,113809185431598),(627,32342455257719094366240786),(628,2080555022),(636,104576031436796394391986205),(638,1771099121151404851214),(640,138554371817644),(641,1121499123901980838),(642,224852409729034),(643,7933032308978427805810),(649,7261870192064704909931283600498710),(650,824258247879999602),(654,50032745373715),(656,1017928977057505394),(657,1017933926604423282),(658,1099002568590942322),(659,1824012830304206920),(660,11807033223588974157872),(662,842273746773524594),(663,13726043985930529177650),(664,986405979695562867),(666,1121520564580032626),(668,1139534963089514610),(673,450385803542257678),(676,100948589850123809736286222),(677,213857293451274),(678,166029410254886),(682,1139532214310420634),(684,432),(693,14315123789751604543522),(695,1824007879146070043),(697,3449191),(700,3514655),(702,113810125045910),(703,569520125813064405312535650375),(704,136351656902704),(706,1053962173465026702),(707,96768164479022),(708,842268248410013742),(709,428),(710,50180385232885341968731617219062284306),(713,12765628834750780792858),(714,14942074387581001416719),(715,1058448728111824942),(720,14351814606019314769930),(724,3186987),(727,1121523314097201198),(728,1058469622188712090),(732,3547439),(735,3383607),(736,8486511180284925698087),(737,3449143),(740,3547447),(745,1193225997186932651774779505996663598293901322),(746,15052993577442018517068),(747,86446866914381592246206495),(748,11031603344631304355874),(753,57179973812272),(754,1072090531616993043387986993181),(755,846816880043695580120248672326),(756,3318087),(760,1288077325875011610),(766,2028377149487147582856308617043978),(768,3383631),(769,1121520566459342962),(770,3514703),(774,3449175),(775,3514711),(777,166029410222094),(779,16644177980),(780,3514715),(781,12987516734273277886518),(791,102816686727282),(794,7464540823129261119710281981100076),(800,3481963),(803,846779546565165170),(810,1053962173465280654),(811,3449203),(815,990912328974418034),(816,1017933376915914866),(821,6510280783),(822,413),(825,424),(826,118209782366254),(827,517972787999858726),(832,1017933926738837618),(835,7600878292668978028559),(851,3800421135786149535761),(860,8264961083723387428887),(871,1135024764042879056),(872,968389379277144214),(895,129208187412594),(909,120411020517490),(910,7600878292671192621082),(921,842274297670320242),(924,7896134288640320413774),(928,927828394320977935),(930,1121511768487010418),(931,123159127916625),(934,8043744286519219970071),(936,8670816494190054449266),(939,175925551816729),(950,6936818044912748806259),(953,119861197004915),(957,43433863667734),(969,8634062632476034154611),(970,1058473471284396146),(972,1121516718168154226),(974,981902930159788147),(975,2080587798),(976,113813011112078),(979,3383583),(985,1058459725644046478),(986,3547457),(989,463901001410535438),(991,842273197286178931),(992,1835104),(994,14497276047),(998,3383599),(1001,6510280784),(1005,517972787932479526),(1007,3481959),(1010,109413957820530),(1022,11142297321521979711530),(1032,3514721),(1033,8338910223695779127410),(1034,3481935),(1035,255041945181199821217651351566),(1039,1139531116141191322),(1040,3481903),(1041,517972787932512298),(1044,2629943),(1047,2066283055127776673814),(1048,43432789852177),(1049,491568),(1054,932341891298746414),(1059,986391133402873998),(1071,8633787858466026315806),(1072,8634112177563386011744),(1075,3481969),(1076,233653200879664),(1078,127007553347726),(1080,118211460325521),(1082,8486484158686758821927),(1083,15975704552955713871886),(1092,136349642858551),(1094,1139531114798792861),(1100,247725470450393110),(1106,1139539913509134509),(1114,986391134678106271),(1123,118761685573782),(1125,120410617782426),(1133,1134992874514653275),(1138,127008090284182),(1141,491576),(1142,986391685037965471),(1145,1288072927291629590),(1146,1040449725517127830),(1147,1139539913509396685),(1148,1139539913509298381),(1153,193520556769359),(1155,12282306713),(1159,1288072926217814033),(1160,14497276114),(1162,109412078534798),(1164,193520556802127),(1168,7464179298093001931776033357627426),(1172,1288055334031769617),(1175,1058466873409683661),(1178,981897974974726225),(1179,8670983144970466771151),(1188,7600878300365559554063),(1197,118761685901495),(1198,1585320401255915597),(1199,130305953980587),(1200,1378133375638200343),(1203,114910844780712),(1208,458800),(1209,7932942225992777457819),(1211,127008090284191),(1216,12618090908207934595091),(1218,891791900586811473),(1227,986391685037899935),(1230,108203104088588605979025455),(1232,13726043985930529439826),(1233,972886933268275348),(1234,47834259308566),(1235,120410617364573),(1236,76473708738656327737770163),(1237,129207314809039),(1239,58830449360938),(1249,118761685827751),(1254,287),(1258,16980033590),(1259,1490998),(1270,1135033563759697991),(1271,12349530255),(1280,1135026963334570077),(1285,16979836958),(1286,1294366),(1291,1135030266030686301),(1297,1548336),(1303,1117015863091470423),(1304,1117015867252736089),(1305,1135035763588194379),(1313,124806650757288),(1317,1139531115805499549),(1322,16711401502),(1331,1139513522210095258),(1332,8486430115490425069607),(1333,1116992768984735767),(1334,8265123242997524987979),(1336,1117019163639275559),(1337,12987642818567015686224),(1339,21475328047),(1347,517964540790104090),(1349,747805852612901954708832616486),(1354,12765664862997775466522),(1360,1139539912234213546),(1364,136354541535248),(1371,111829881547431942942285874),(1372,1117021358166696035),(1380,136351656902713),(1383,491567),(1384,127008761258153),(1386,436899746691874863),(1388,3209985700644386029599),(1389,1468229559589126215),(1395,123616354661145993307029538),(1398,1135024764042879065),(1407,1139513521673158810),(1410,1139531116342124698),(1411,202317388120111),(1417,6510313552),(1422,1441288232415461424),(1424,8486322008206566809616),(1431,47832447049742),(1432,10402127894),(1433,1515568),(1434,14026547292),(1441,47832447049754),(1443,43433863667738),(1444,199018785882147),(1446,1515580),(1448,193520556802065),(1450,1548344),(1452,34760196392146288641253398),(1453,491537),(1462,391843407506825241),(1463,86871082672158),(1464,1771099121151404851217),(1465,1396146123604959254),(1468,927825091356975152),(1471,8080367511959618904086),(1474,6979977264),(1476,7896134288640320413777),(1482,12618036865563303231567),(1484,13577938658613005131824),(1486,8486186877130685997079),(1491,136354475917400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c418188230f1d 0x207c10d80790f16 0x160203cc02d02be 0x1bc08b808d8382) (w 0x29602581cf04f6 0x1b7c058c5f10e29 0x1e404f80a5069e 0x1dd402d855906b6)) (q (w 0x2c144af89a8814b 0xa74525888d0892 0x10aa05cc02d0176 0xc4418181e70aaa) (w 0x1e2a05fc02d135e 0x2fe05f80c3890a 0x1e7c1a580cb0fb5 0x1d2436f871501b6))) (q (q (w 0x26bc016855906b6 0x27c13e878b090a 0x1e3c016815f017e 0xb2052c05b014a) (w 0x18d43c540bf8376 0x51c12288330526 0xdc41d782910e2a 0x1dd43a4866b1232)) (q (w 0xbc405f809d08a6 0x192c31085dd014a 0x1584016805b0cda 0x27c0158200814b) (w 0xc0c38b85f108d6 0x1962065c34f1046 0xe2c3cf89a10b42 0xc0c2158427013e)))) (q (q (q (w 0x121421783af135e 0x1e3433589190046 0x188438b86f50e96 0x20542ac835b0cda) (w 0x35620786570ce6 0x186a074c7bf0059 0x10bc01584e108d6 0x29207ec42b0f42)) (q (w 0x32c3c641078ab6 0x57c053855906b6 0x29402d87910dc2 0x7f401640cb820e) (w 0x48614a802c823f 0xb209ec1790059 0x2ec016413f82f6 0x2f605e802c8177))) (q (q (w 0xb20a2c27d0059 0x9fc01640b7816e 0x53e141802c828f 0xb20aec2810059) (w 0xa1c0164161853a 0x5b6027817282d3 0xb20b8c1ff0059 0x9dc016417382ea)) (q (w 0x5de14d802c82eb 0xb20bcc5210059 0x18bc016417b8a5a 0x6361ac802c8303) (w 0xb20b3c1670059 0x13c0b741938a6a 0x67e4cb802c82df 0x25820d1c3730059))))) (q (q (q (q (w 0xe8401641b1809e 0x6ee2c4802c836f 0xb20e1c2f10059 0x191c01641c984ba) (w 0x74e399802c83a3 0xb20eac04f1515 0x299c01641d78e8a 0x7863a8802c83b3)) (q (w 0xb20f7c5390059 0xabc01641f58466 0x7f63b6802c83f7 0xb20ffc3ff0059) (w 0x1274016420592e6 0x86e2cb802c8433 0xb2110c4190059 0x8740164223846e))) (q (q (w 0x896446802c843b 0xb2119c2970059 0x13c2f24237914a 0x92e281802c8477) (w 0xb211ac2350059 0x23b4016414d829a 0x96614c802c849f 0xb212ec7e50059)) (q (w 0x10ec01642638866 0x9ae22e802c84cf 0xb20bfc17f0059 0x204c01642718576) (w 0x6600c802c84e7 0xb213ac4670059 0x85401640cd819a 0x9de148802c842b)))) (q (q (q (w 0xb213dc47b0059 0x154016427d916a 0x37e06f802c80ab 0xb213fc3bf0059) (w 0xea40164281874e 0x9be137802c8507 0xb2143c8470059 0x2bfc016428b880e)) (q (w 0xa3e2eb802c851b 0xb2148c4b70059 0x13c0c44005800a 0x62602781f6805b) (w 0x3720fbc04f0411 0x156c3c8404f809e 0x1b8206ec0a500b6 0x374083877701aa))) (q (q (w 0x462065c0cb02be 0x2d6c34140dd8652 0x6140c38832820f 0x18417e851a8413) (w 0x5ba02fc07500be 0x37200ec01d0412 0xac06ec2150376 0x1c5c2f8846b013e)) (q (w 0xd6c053834f02df 0x294065855b0ab2 0x6ee052855b0dc2 0x1ddc3c8801d01a9) (w 0x15641ad80db0ab6 0x3a404f879f00be 0x6ec370840f0cae 0x16c05280cb0ab6)))))) (q (q (q (q (q (w 0x65c2468556803b 0x894224881f160a 0x197a052c0bb02c2 0x8ea065c5250a9e) (w 0x1b0c2ea835115ce 0x17742ac807b03e6 0x13c427987150cda 0x2d244d784dd092a)) (q (w 0x32c1a780fd0606 0x19b4310881f0416 0x19cc320855906b6 0x1a04058834e8197) (w 0x1e3c065809f028a 0xd6c052815f091e 0x7436f87750ab2 0x2c4a052c56100b6))) (q (q (w 0x544c28001134e 0x80418a809905a6 0x32e05d80fa8163 0xcb406580b10eed) (w 0x4ac0a981dd0ab6 0x64c08c804b0842 0x7402d848f014a 0x51415540a582e6)) (q (w 0x1ec1fd40b18d02 0xd3c20987150dbe 0x3560ee842c8197 0x7405280b10195) (w 0x269207ec05b091e 0x27c18f838b13da 0x15641ad807b0be2 0x2c41a787170dc2)))) (q (q (q (w 0x29407e848f0ab6 0x2fa052c01d00b6 0x65207ec0a50ab6 0x12c06e4153873a) (w 0x65e05280be832b 0x15641ad816f0dc1 0x65c053816f869e 0x1dd2053c0fd014a)) (q (w 0x1c62ad874900e2 0x74038855b0195 0x34408a4071814e 0xe740a7865f1196) (w 0xcdc335874a8197 0x27c38d879907d6 0x5f40a9832d0196 0x29400e805b091e))) (q (q (w 0x1b8200ec071014e 0x5ba053c7170be2 0x760528071003a 0x146a038c1590031) (w 0x19d41c581e70186 0x103c32b8793063e 0x1e7c5188306814b 0x19d4120806d0106)) (q (w 0x1e3c052809f028a 0x28c43e9408380d6 0x2c4052c37106fa 0x123c041821d02e2) (w 0x7402d80710eea 0x2c60bb82908107 0xa240478b4d047d 0xd5a061c14f0f26))))) (q (q (q (q (w 0xd6c015803f01b6 0x6fa065c1bf0ab2 0x27c065824313de 0x28ba061c06b0186) (w 0x1dbc3a78b9506fa 0xe2c2c5860f014a 0x8740b881790d02 0x123c04180710186)) (q (w 0x92a041c05b003a 0x9ba052c2570252 0x7404180c382e6 0xfe43a386ce81a3) (w 0x1ac33a837d0162 0x5c0a380a504de 0x2c600e808301a2 0xa24475824302ad))) (q (q (w 0x32a07ec235029e 0x27c0ab806b0486 0x2c411a80d101fa 0xfe2058c01d0106) (w 0x1a3c137806b80d6 0x32e0b4809f08da 0x1a3a07ec28d0eed 0x3f404f846d00d6)) (q (w 0x1b5439e80cb0392 0x34400b80a50162 0x4c200ec01d0106 0x2ae43c5406b80f6) (w 0x1ddc024874a8107 0x15641ad80a68093 0x7fc2a98218814b 0x161423140a78922)))) (q (q (q (w 0x7405380b18096 0x179c1f589a28197 0xb74101834f042e 0x20cc121828902ba) (w 0x183c3da8581054e 0xb040e085590b16 0x29c06581b30caa 0x1d9a053c0bf003a)) (q (w 0x1b7c361874909f2 0x162c30c81610eea 0x1ac36f40bf8f1e 0x270a035c34f0e2a) (w 0x1dcc2c38013018a 0x2fc0ae81e700d6 0x7405384910346 0xbbc1b082b08027))) (q (q (w 0x19ac48c8b85075e 0x1dd43a4837706e2 0x4c0e085810126 0x2fc0ae81e70936) (w 0x103c32b866d0c42 0x7424880a70346 0x10d405140138ac2 0x1e0414481610d86)) (q (w 0x10541ec406b8de6 0xd3c5a8807b0be2 0x7ec06a82dd0d32 0x188430782c100d6) (w 0x19b42c5865506b6 0x9dc38a87670ab2 0x743ba813f0dbe 0x4ac08c40138026))))))) (q (q (q (q (q (q (w 0x8540a783db02ee 0x174c3cf40138026 0x1d9c01182cd1232 0x1b7c38a8ba70e92) (w 0x188430287810de6 0x19b42c5878f06b6 0x4fc009801d0ab2 0x4e2b080cd0eea)) (q (w 0xd3a035c4550e7d 0x1e7c03682e314d6 0x28e009809f0dbe 0xdb41ed81b50b09) (w 0x1b4463834e814f 0x1e7c14781b707d6 0x1b7c13b8715174e 0x4c04f855906b6))) (q (q (w 0x8c2e940bf8146 0x1d243b3879f1232 0x1bcc36f8715174e 0x1884325860500d6) (w 0x19b42c5878f06b6 0x27c05f80a30ab2 0x4e3ba801d0026 0x28e274807b020d)) (q (w 0x1e7c30c8a950e99 0xab205fc34f0b16 0x7044d283910dd2 0xfbc32a80b10582) (w 0x11ac15b802b0036 0x15641ad866d00f6 0x6e20786570706 0x141420f85d508f1)))) (q (q (q (w 0x1d3403b86e30076 0x3642f880db003e 0x15641ad834f017e 0x195c1c1866d0c42) (w 0x684097401f881e 0x1de2ad80128077 0x2c6274806d05c5 0x2c401582dd0ca9)) (q (w 0x1c5a058c49104d6 0x2c41a7801f0036 0x1b84248826b068e 0xd3a00dc077003a) (w 0xd6c03682e30946 0x27c37085590f3e 0x1dc00e813f032a 0x40828910803f))) (q (q (w 0x3ca058c60305c6 0x2a405680d50a0a 0xd3c38b86f50be2 0x1da42ac835b0cda) (w 0x64c0b981190162 0x7c05386e1091e 0x1dc009801d0036 0x7e28e802c8037)) (q (w 0xb9c25a40238046 0x10c43cf82b1044e 0x19ac48c895d059a 0x1bd43b4878d0e96) (w 0x1814310855906b6 0x1ac33987df0b16 0x884124866d0c96 0x9ac24185590f6a))))) (q (q (q (q (w 0x1dc00d8717078e 0x273414740a7803a 0x1dc38b80a7069e 0x14742a58470814f) (w 0x28cc33582b91232 0xd6c37a87910e96 0x192c03586210ab2 0x1b8405387690cda)) (q (w 0x6e00e80770036 0x4e00d81110025 0x7a00dc4910345 0x1e343c88a33090a) (w 0xd6c15c86730c82 0x1c4009401f8ab2 0x7424881a300e3 0x68c119856080ef))) (q (q (w 0x87413381d1068e 0x4c00e813f00ee 0x20c184802280ef 0x18142ac835b0e92) (w 0x1d9c33986410b16 0x1dc00e878f0dbe 0xae4016402380e2 0x2184536873d0a3a)) (q (w 0x8c36a875d0ee2 0x1564339835b0c82 0x8e00e807700e2 0x8c0b8867504e5) (w 0x4c00e8077091e 0x1da400f874a8047 0x1c400e855b0dc2 0x7601184910502)))) (q (q (q (w 0x74002c55b0009 0x3a2009c0130046 0x33200ec0bd027e 0x4c00e80bd00f2) (w 0x15400e80bd0f26 0x763ba85610026 0x98c10d89670795 0x6c41e804d0336)) (q (w 0x6e248813f0432 0xd3c3b38435150d 0xef405b809d013e 0x7400d83650022) (w 0x7e3ba801300aa 0x15400d8361069d 0x2adc1c884ce8047 0x1d743b8873d0592))) (q (q (w 0x195c011870b0ede 0xd3c00f840f0c1a 0x4c02a801d0036 0x45c20e808c8037) (w 0x7600980bd077a 0x2f402a841d1461 0x76009801d174e 0x13ec1fb83350aad)) (q (w 0x51c08f844d1486 0x11c10d87970466 0x4fc1b680670346 0x7e00e801b0026) (w 0xef424781450cc1 0x11641b280550022 0x4c00d801d003e 0x79c5aa815c8037)))))) (q (q (q (q (q (w 0x10740718ac906de 0x4c011c715008e 0x1b0c21a8592805b 0x2dc3b3878f0e92) (w 0x162c30c802d013e 0x4c00f801b003a 0x9c4009401b8eea 0x2cd41e8401b8036)) (q (w 0xef40008429085e 0x6a00ec013017a 0x15fc39c401f8ab6 0xb61a789a516fe) (w 0xc7c143838b00da 0x7402d8047083a 0x7600980bd00aa 0x107408b84d70d55))) (q (q (w 0x19e00980bd077a 0xc7c143838b0749 0x16c39e82c9008e 0x74385876f00ce) (w 0x4c02a834f017a 0xa2c0088364803b 0x2c4a008c04d077a 0x39c46d405b8e8e)) (q (w 0x2e243a38935000e 0x188420e855b14e6 0xd3c00d80110cda 0x4600e801300aa) (w 0xd9c2ad8a171625 0x13602682630796 0x1d8c3b280a1059d 0xd3c5898a8706ce)))) (q (q (q (w 0x198422c815f00aa 0x11640a2801f142e 0x6c02a804d091e 0x4405b809f003a) (w 0xbd4003401f8026 0x6c2ad8a171626 0x4405b801d00aa 0x6a003c01f0026)) (q (w 0x7d2003c0070222 0x25c414481c1008e 0xdb2008c24311d6 0x30c008401d8332) (w 0x4c00d8007078a 0x10a2008c3cf000f 0xcba009c43d0736 0xd3c2c5857908d6))) (q (q (w 0x1c741a1879e8037 0x17c4343401f869e 0x35408c404d81b6 0x157c008406782e6) (w 0x76c0e44007800e 0x9a430b401183ba 0x1c0ae82891066 0xf340ef800680e3)) (q (w 0x52c08b4077827e 0x1dd203cc42505c2 0x20e3a3834f06aa 0x35c3a588310d31) (w 0x1574370801f0036 0x105c03380790106 0x5d403b811f03f6 0x3a400dc071000e))))) (q (q (q (q (w 0x6c00e814e803f 0x1de04a814e803b 0x47c00e8119025a 0x6c003801f00e2) (w 0x36c01580148037 0x162c3cf857900da 0xff4170815b0dbe 0x1c00d809f0272)) (q (w 0x1c545a186de803b 0x6c04f801d069e 0xf3409f80768037 0x1c00d813707ae) (w 0x12ec25f85e2803b 0x2400682430e8e 0xf6c00e8223047e 0x6e413a81c10022))) (q (q (w 0x4dc1e6813f036e 0x26003801b07ae 0x74c12182590471 0x1c00d81370012) (w 0x1ddc3258b988013 0xd3a008c1c10cda 0x12fc008401b814a 0x4e424f844f0972)) (q (w 0x157c09f83cd0ab6 0x7f2008c009000e 0x16bc0f281830332 0x6fc0dc803f001a) (w 0x1c00480110272 0x1d2c487869a8023 0x162c38b857900f6 0x354170834f0dc2)))) (q (q (q (w 0x5cc08c85af05be 0x7600380090ab6 0x6e42d781991485 0x37409c800d03d2) (w 0x1c004801d029e 0x742088006803f 0x1de434859080e3 0xd3c03b804d0dc1)) (q (w 0x1d1c25f85450f8a 0x704006803f0626 0x1c409c836d037e 0x156c00f809f003a) (w 0x7600380090abe 0x4e401f8067037d 0x15c0c1401f800e 0x118c4368001002a))) (q (q (w 0x609c82df0096 0xd3a00aca2303f5 0xc4c2a287c50146 0xf94015800d16de) (w 0xa2400a81c1031a 0x1c087821503f6 0x44004801d0326 0xd6c06c86e0802b)) (q (w 0x1b41b3850f0ca6 0x2644728025068a 0xcfc25f84c70a8a 0x242ad83fd0732) (w 0x1c1f281c10646 0x1c5c12181f8804b 0xe7c10f86e10ab2 0x60c1fa403f869e)))))))) (q (q (q (q (q (q (q (w 0xfc1fe80250a8a 0x140408f81210176 0x404f855b0226 0x740eb8283002a) (w 0x9600880070012 0x94060839d0035 0x740eb8015013e 0x4600880090ab6)) (q (w 0x544006817f07a9 0x4dc004824b04a6 0x8c004c0070022 0x1c0b984a6801b) (w 0x11fc53640118012 0x1e3c4d785290e8e 0x57c05b80bd003e 0x11c0c681c10906))) (q (q (w 0x105c33685dd03be 0x3406f8283094e 0x232006c009000e 0x11c0c6818301d6) (w 0x1c00684a703be 0x4413f400d8012 0x56003800900aa 0x4642d780471229)) (q (w 0x5cc0048007001a 0xf0c1f280068037 0x7ec14488330382 0x342ad801b021e) (w 0x2400384a7002a 0x19402d87768037 0x285c008806704c2 0x156c05b855f017a)))) (q (q (q (w 0x6c0238007001a 0x24d436740118012 0x4075877708ca 0x440eb81830716) (w 0x5143308047031a 0x2f450b809f00aa 0x6c05b80150abe 0x1c006855b0012)) (q (w 0x9c40048007094e 0xe1443840018012 0xa245678000800f 0x3622380008013) (w 0x46004820302b9 0x5627481f701b5 0x6e0c385d903a9 0x20840e687fd0f19))) (q (q (w 0x16a40b6401d8ce6 0x7ac122822a803f 0x19dc24b84e68047 0x1eec00a805f038e) (w 0x195c2c5857909d2 0x40c20785c30046 0x23e40378ac8802b 0x7640f384470456)) (q (w 0x103c2e180110922 0x1632012c0010246 0x73401fc05d0f02 0xd441188063159e) (w 0x941a7807b0be2 0x15e400882070246 0x208433685dd0b16 0x420785c30ce6))))) (q (q (q (q (w 0x72012c55b0f16 0x44012821502be 0x7c2b5401d8002 0x91c00d854c803f) (w 0x6e0e68acf0602 0x1b1c36b86d90246 0x17740088207003a 0x433988210cda)) (q (w 0x84200ec9d709a6 0x40c261838d038a 0x2674174849702d6 0x48c3ed86730fbe) (w 0x9401a801e804b 0x153400a8127030e 0x2b3c180805d048e 0x19b432585dd039a))) (q (q (w 0x81c09186731042 0x540de878c802b 0x8c4030851a802b 0x130c2a684e703e2) (w 0x1b6c42f8123133a 0x81c00a86d70db2 0x170c33987df1042 0x744eb840f0cae)) (q (w 0x19ca008c0110002 0x50c0b640158702 0x144c1ec401d8042 0x1b419e82d6803f) (w 0x15e42f8834f0f3e 0x1632010c09f0b16 0x8c53b81cd06a2 0x48c010873f0dce)))) (q (q (q (w 0x2d1c3cf80750f1a 0x1774008809f0922 0x170c33988210cda 0x1c5c3708001081e) (w 0x5601580148043 0xd4412282270b19 0x961808a77039a 0xfa023c6ed0ef2)) (q (w 0x2b3c01181cd06a2 0x177402381230ab6 0x170c33988210cda 0x843cf8075081e) (w 0xfe008809f0002 0x170c025c0230035 0x19cc20785dd1042 0x1b5c36384d30cda))) (q (q (w 0x401f86d90246 0xfc4ea8020807f 0x1f6c26081c48043 0x11c000403f933a) (w 0xfe091803e808f 0x17401f877d0095 0x17c01a80470246 0x27c3cf8b4701b6)) (q (w 0xd6c2dc866d0bba 0x195c2b985590b92 0x2ba01fc001081e 0x195c0d289710292) (w 0x58c2078573133a 0x172409180230566 0x15642dc86130ab2 0x1b5c36d885f0246)))))) (q (q (q (q (q (w 0x4401f86d90d8e 0x14ba011c0210002 0xc0456781b1041a 0x103c32b866d0bba) (w 0x165432e85bd05fa 0x103c32b879f00be 0xd6c008809f01b6 0x1b8c01080010ab2)) (q (w 0x92008c0230d92 0x1d41a781e30e7e 0xac3cf85f100da 0xd6c33685dd0072) (w 0x862ac85b900ba 0x8e31c81090215 0xe43a440258ade 0x11e0d3822e807f))) (q (q (w 0x42ac85b90c25 0x12c11383008097 0x12e274866d0bba 0xcac0d6404d8002) (w 0x1c34371854280ab 0x13450540578002 0x17e597834e80b7 0x4505803f00b5)) (q (w 0x2b6c0a0403f8ab6 0x17a42ca83931302 0x192c02e81270046 0x91c122860f0b72) (w 0x2b3c2c585590cda 0x112a02dc1cd0896 0x12c01580031112 0xfc50580110002)))) (q (q (q (w 0x282c02f804b8ab6 0x44252800100b6 0xd3c01f83471416 0x1724023403f8096) (w 0x11e44485590b02 0x15a025c77b0001 0xfc4ea40579292 0x1860e6843e807f)) (q (w 0x13601f804d0dc1 0x6b40d781850039 0x13401f8400803b 0xfc370404d8002) (w 0x8a400e404d809a 0x23d4241838b0a36 0x36c02e834f05f6 0x195c036807500f6))) (q (q (w 0x103c27485790b72 0x134c000858b0ab2 0xf3417d805e803b 0xc023401d803a) (w 0x44026800100b2 0xd1c02d40038056 0x35c001834f0002 0x7425280010042)) (q (w 0xfc3708011009a 0x70a001c03f0e2e 0x5fc0d440118172 0x21dc3bd401d8276) (w 0x1d2401fc0390ab2 0xfa023c001039a 0x157c36f403f839a 0x11e0238002809b))))) (q (q (q (q (w 0x192c035805d07b9 0x156433680f50b72 0x1d2a02cc0010ab6 0x1640008003007e) (w 0xfe50680470abe 0xfa00ec01d0005 0x2c1a023c003002e 0xcf202cc4970932)) (q (w 0x1e741cb82f70166 0x124400c805312b6 0x150c01581ce80a7 0x17400c8781011e) (w 0xfc00085590b72 0x1b7a023c0470006 0xfc00c8047003a 0xfc029801d8006))) (q (q (w 0x58c17240538006 0x12c425a854d0982 0x46c12586de80b7 0x1b5c36383c700b6) (w 0x83400c81ed0486 0x217c1a3844b159e 0x103c2b985590b72 0x14c36d801d0db2)) (q (w 0xc01f8001008e 0x76045803c8007 0xfe13e834902b9 0x24200ac15f0029) (w 0xa023c0e902be 0x1da200ec34f003a 0x1cc3ab824d16b2 0x1ddc3598aed06e2)))) (q (q (q (w 0x407583c70e96 0x742ad800313ae 0xfac20482a0803b 0x14e001800112ee) (w 0x38c03e841b04bd 0x14c1a780e9002a 0x40e6855b0006 0x11a00ac01d0e8e)) (q (w 0x400a801d039a 0x1d2c48c8776802b 0x2dc50b858b1022 0x54023c0bd003b) (w 0x38a00ac55b0006 0x42ac8089018e 0x11c00a80538006 0x1aca00ac0030ab6))) (q (q (w 0x275c18080478492 0x1f42ad85590f6a 0x5400180010afa 0x17e04582d680b7) (w 0x156c50b8a870ed1 0x27c00a805f069e 0xc02d80bd016e 0x1dd200ac015002e)) (q (w 0x111c2528749026a 0x16e0008015002f 0x3c202fc0170001 0x402d857d00fa) (w 0x11da02dc0150006 0x20443ba86c304f2 0xdec34c40638b16 0x16043ba80eb00cb))))))) (q (q (q (q (q (q (w 0x2f405b8063039a 0x54001800100b6 0xa240af819e80b7 0x1ed42dc8a770356) (w 0x14e029805a80cf 0x11fa035cb330409 0xec51880eb0e8e 0x40e6806b0eea)) (q (w 0x14c05e80b700b6 0x6200ac0150006 0x14c05e80150f3a 0x1a92001c00300b6) (w 0x1a8200aca6916e6 0xce422083f10a26 0x17241a7802d16fe 0x6620785730ab2))) (q (q (w 0xa00fc2c9003d 0x157c001402d8aba 0xee020874a8007 0xe001802d0f2d) (w 0x1e3c3a4811d0d31 0x15642dc858b0c0a 0x602016c66d0c96 0x27c0a640418486)) (q (w 0x447980db00da 0x401c8003043a 0x14e4e68003043a 0x834433818b0765) (w 0x1644080815f030e 0x23cc22d837f08fa 0x73425280030072 0x92438240398002)))) (q (q (q (w 0x12c3a4405b8d4a 0x112c000404b941a 0x16c030800080d7 0x1a7412486c880b7) (w 0x156202dc06b00b6 0x7c3564061809e 0x18342e180010492 0x104035401f8ae6)) (q (w 0x16c038c00300df 0x1d62ad805e80b7 0x1aa03bc2490941 0xc25e40798492) (w 0x2f404582848107 0x5a401583488113 0x23600080e302ba 0xcc407f802701a5))) (q (q (w 0x1a40b3803d027a 0x1b440468473023e 0x40e6855b06ba 0xc02d8089067e) (w 0x2242ad808b003a 0x462013c00300b6 0xc6409e809915a2 0x3840b381930a46)) (q (w 0x93a01ec0030792 0x2004c05b0012 0x1c2a00cc0bd0032 0x79c00c86ab1132) (w 0x1b402d80010012 0x642a489028013 0x18a4303834f06e2 0x6600081cd00ce))))) (q (q (q (q (w 0x643558b6d0e15 0x40e6808d03ce 0x2f4143802b069e 0x1d5a004c05b0012) (w 0x1c1419c8073049a 0xf4004873d0d4a 0x156c1a78001017a 0x1bfa00cc05b004e)) (q (w 0x64c09e81190992 0x19e1e482650792 0x188c3da801f0601 0x438b8a730ab2) (w 0x170403b401f86e2 0x400f86ab0e16 0x1c5c40b8b9c803f 0x38c01586b906e2))) (q (q (w 0x40e6801f00da 0x1d2c00ec01d00b6 0xd3c2ad801900ce 0x6602d8003004e) (w 0x640008083088d 0x19840a28264803f 0x7a40ce828701c6 0x16c00680030792)) (q (w 0xc2006c01f0032 0x1f34300886701ce 0x17742ef87911402 0xaaa00cc30115aa) (w 0x11c00c401f817a 0x9e26686aa8033 0x7c013801916f1 0x16c0e6855b13ae)))) (q (q (q (w 0x36001800d0002 0xfc417f82490e2d 0x6434f818e8033 0x1ddc3a581cd06e2) (w 0x1294004801c8033 0x402d855b0032 0x156c3a5800d069e 0x36564806a8013)) (q (w 0xcc01f40098012 0x5411781e71642 0x5605e8001045a 0x1a9435686a70cf1) (w 0x157c004401980e6 0x3c0058286803b 0x16c404c83c905b2 0x2e00180bd0026))) (q (q (w 0x6458e88290029 0x402d8ac9039a 0xc044834f01de 0x16c004801d0016) (w 0x408684468017 0x740048003001f 0xb2005c9d70016 0x4005800901de)) (q (w 0x112a004c01d00b6 0x1bc004400b8082 0xb7c1ca40098006 0xf240f782370232) (w 0x16412d40138006 0x5633685590c96 0x1aca00cc3c90679 0x8744eb855b00f2)))))) (q (q (q (q (q (w 0x340018009068e 0xc0048347043a 0x36122801a8013 0x15643bd804f0e85) (w 0xeea00ec0010006 0x184000401f8006 0x1e6400440278006 0xc38d402d8006)) (q (w 0x1d24538845a8063 0x403d8033839a 0x1774006403f869e 0x20bc020c821001b) (w 0x1bcc04f85910f4e 0x40c880430f02 0x29c43ba807b09a6 0x10e00f834f0002))) (q (q (w 0x761a7807b0039 0x418080390e95 0x1ec2f887a70bba 0x283401e809f00ae) (w 0xb41a7855b0002 0x11e0c485f08073 0xc00087a70b7e 0x7402b405b80f6)) (q (w 0x1b8401c802d0002 0x3e407d401d8ab6 0x1e5416c8155070e 0xa408c81e90266) (w 0xf2411b88f703de 0x462b080110006 0xc405a8445125d 0xa60048003073a)))) (q (q (q (w 0xa438a803f0dbd 0x4600e85610022 0x7603d8b310321 0x1ec00e80270edd) (w 0x7c00c834f0e2e 0x7637080110006 0x4c36f80430e29 0x46008801d0ab6)) (q (w 0x462002c0030009 0x9ec0c0890704a2 0x2400180050ac2 0x765aa81e08027) (w 0x1d2a008c0130021 0x4e3c286f5071a 0x19cc22581230081 0x1b5c36486d90cda))) (q (q (w 0x149c011401f8d8e 0xfbc1f6805900ba 0x91432583771042 0x19b4339826d048e) (w 0x12940e6844b159e 0x2834000802980f6 0xc0418067069e 0x443e0855b0e2e)) (q (w 0x21d422b80228063 0x17400d82270246 0x2084123824500b2 0x2b3c2bc85dd0c96) (w 0x162c33686730896 0x4438b800109a6 0x11a00dc0310ab6 0x16cc2db85c30af2))))) (q (q (q (q (w 0x8e03d80030002 0x4018801b003d 0x1ec025401b89a6 0x41798016803f) (w 0x6c02f40318006 0xe401487748073 0x2834018834f0002 0xc600d87150036)) (q (w 0xb0405a84cb006d 0x1a6401584b50f66 0x13c5b884fd0c6e 0x24000878b14e2) (w 0xcc0b284830006 0xc00081cd0012 0x71401582b48067 0x12c416084c10666))) (q (q (w 0x16dc2b98579096a 0x29c43b387fd0b66 0x57c1a3878b0de6 0x59428384831542) (w 0xc019806d00be 0xc400d80110012 0x32008c001039a 0x13f456c805b0046)) (q (w 0x1e043c586f314e2 0xd3c03d8001039a 0x6c01884d30022 0x6c36f801b0e2a) (w 0x1b7a006c01b0f2e 0x46006855b00a6 0x3400880050ac1 0x32008c55f001b)))) (q (q (q (w 0x4400f401b8aba 0x20c1a78019065e 0x6600d800d0006 0x100a00fc39b126d) (w 0x2aa2011c0090006 0x1e3409184fd0396 0x24c03d80f70e82 0xae19780010012)) (q (w 0xac00f80c91355 0x6c00c8023069e 0x66008800d0006 0x440068003001e) (w 0x72c53884fc801f 0x5200dc699005e 0x7340038699005e 0x34008800f0002))) (q (q (w 0x1ec07b801a800f 0x240008007069e 0xc00c810d0022 0x134006832f001a) (w 0xc000800b001a 0x1dec014874a800f 0x4a005c34f00f6 0x2c0008009024a)) (q (w 0x156c3bb855b0002 0x48c05580268017 0x208402c805d0f1a 0x19cc12382450c96) (w 0x7342258acf0cda 0x83c005855b0002 0x84c00b400b94aa 0x1d22006c0030002))))))))) (q (q (q (q (q (w 0xd3c03d877b0052 0x363ba8001001a 0x1d9c12280250041 0x1294225854306a2) (w 0x192c02c85dd159e 0x19cc410805d0cda 0x1c54005800d0002 0x1142fe400d8016)) (q (w 0x1e2c1228035004e 0x174225854306a2 0x192c2ee878f00b2 0x433988210cda) (w 0x1c54005800d000e 0x1e00586df0016 0x1436f400b80a6 0x1574002c0070016))) (q (q (w 0x72c02a8928800f 0x19cc4108699005e 0x2e000858b0af2 0x2a006c55f0009) (w 0x14006800901ee 0x1c3404b83f28017 0x4004800b0dc6 0x1c400386e1000a)) (q (w 0x156c05e803c800b 0x2e03e857c800f 0x19b431080cf0eed 0x3ac072800d942e) (w 0x242ad8007001f 0x205401d4007800a 0x19b4339864b1042 0x2c000800901d6)))) (q (q (q (w 0x1c2ad8009017a 0x3c0044007800a 0x1e002855b000e 0x14400b808505f5) (w 0x2400180010102 0x22007c007000a 0x2482008c00501d6 0x1a641bd847907de)) (q (w 0x7342258351048a 0x19b432586210bba 0x1744eb87750022 0xd3c3398acf1042) (w 0x400384a5001e 0x2405e800a800f 0x3e07280088017 0x2c03180650ee9))) (q (q (w 0x156c007801100ea 0xb40064013800a 0x14024800901ca 0x560088013000e) (w 0x4c002800f0019 0x54223400d8022 0x14000800d0016 0x1400480ed000e)) (q (w 0x9cc00e848e8003 0x97409d809b010e 0x2f412182550232 0x5ec0a6823d0a2a) (w 0x14000817100fe 0x90006 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h60 h61 h62 h67 h80 h95 h96 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z1282 u73 73) u81 81),Z2254,Z3680⟩,⟨Z545,(R (R Z1496 u95 95) u125 125),(R u128 (R u80 Z2481 80) 128),Z3900⟩,⟨(R u18 (R u1 Z833 1) 18),Z1850,(R Z2801 u120 120),Z4034⟩,⟨(R (R Z1074 u69 69) u81 81),Z2042,Z3385,(R Z4149 u60 60)⟩⟩,⟨⟨(R u1 Z211 1),Z1341,(R Z2302 u61 61),Z3758⟩,⟨Z621,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3923⟩,⟨Z926,(R (R Z1903 u69 69) u97 97),Z2948,Z4057⟩,⟨(R u82 Z1121 82),(R (R Z2114 u73 73) u97 97),Z3496,(R u82 Z1121 82)⟩⟩,⟨⟨(R u67 Z333 67),(R (R Z1393 u95 95) u123 123),Z2361,Z3806⟩,⟨(R (R Z666 u69 69) u73 73),Z1746,(R u56 Z2653 56),Z3955⟩,⟨(R u18 Z973 18),(R u98 Z1949 98),(R u128 Z3110 128),Z4107⟩,⟨Z1182,(R u98 Z2160 98),Z3574,Z1182⟩⟩,⟨⟨(R u1 Z421 1),(R Z1446 u96 96),(R u63 Z2392 63),Z3854⟩,⟨(R u80 Z752 80),(R u67 Z1792 67),Z2736,(R Z3980 u62 62)⟩,⟨Z1025,(R (R Z2008 u111 111) u119 119),(R u128 (R (R Z3316 u96 96) u120 120) 128),Z4126⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z2217 u111 111) u123 123),Z3618,(R (R Z1232 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u18 Z1290 18),Z2259,Z3706⟩,⟨(R u67 Z555 67),Z1500,Z2512,Z3906⟩,⟨(R u18 Z890 18),Z1866,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4040⟩,⟨(R u18 Z1083 18),(R Z2063 u120 120),Z3456,Z4153⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1355,(R (R Z2325 u111 111) u125 125),Z3764⟩,⟨Z631,(R u34 (R u1 Z1663 1) 34),Z2598,Z3930⟩,⟨Z948,(R u34 Z1911 34),(R (R Z2961 u123 123) u125 125),(R Z4064 u62 62)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3517,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u67 Z344 67),(R u32 Z1400 32),Z2365,Z3823⟩,⟨Z681,Z1763,Z2682,Z3964⟩,⟨(R u18 Z985 18),Z1969,(R u128 Z3116 128),(R Z4112 u60 60)⟩,⟨(R u56 Z1189 56),Z2174,Z3579,(R u56 Z1189 56)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1455,(R u63 Z2399 63),Z3875⟩,⟨(R u80 Z807 80),(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),Z3997⟩,⟨Z1038,Z2013,Z3321,(R Z4132 u62 62)⟩,⟨Z1236,(R (R Z2222 u111 111) u123 123),Z3633,Z1236⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u18 Z1306 18),Z2275,Z3724⟩,⟨(R Z561 u73 73),(R u32 Z1512 32),(R (R Z2538 u81 81) u97 97),Z3910⟩,⟨(R u82 Z909 82),Z1875,Z2912,Z4044⟩,⟨(R u82 Z1103 82),Z2076,Z3464,(R Z4161 u62 62)⟩⟩,⟨⟨Z309,(R (R Z1367 u31 31) u59 59),Z2330,Z3786⟩,⟨Z637,(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),(R Z3938 u60 60)⟩,⟨Z952,(R u34 Z1922 34),Z2992,Z4093⟩,⟨Z1156,(R u34 Z2132 34),Z3538,Z1156⟩⟩,⟨⟨(R Z378 u16 16),Z1423,Z2376,Z3831⟩,⟨(R u80 Z713 80),Z1778,(R Z2699 u120 120),Z3970⟩,⟨(R u82 Z1007 82),(R Z1979 u55 55),(R u128 Z3216 128),Z4116⟩,⟨(R u32 Z1196 32),Z2188,Z3591,(R u32 Z1196 32)⟩⟩,⟨⟨Z519,(R (R Z1470 u31 31) u61 61),Z2446,Z3883⟩,⟨(R u80 Z814 80),(R u34 Z1814 34),(R u56 Z2756 56),Z4011⟩,⟨Z1046,(R u56 Z2019 56),Z3328,Z4136⟩,⟨Z1251,Z2230,Z3642,Z1251⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u82 Z1323 82),(R Z2297 u61 61),Z3739⟩,⟨(R u80 Z597 80),Z1534,(R u34 (R u18 Z2560 18) 34),(R Z3916 u60 60)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1886,(R (R Z2935 u59 59) u61 61),Z4053⟩,⟨(R u82 Z1113 82),Z2093,Z3489,(R u82 Z1113 82)⟩⟩,⟨⟨Z320,(R Z1388 u95 95),Z2344,Z3799⟩,⟨Z648,(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3949⟩,⟨(R u67 Z962 67),(R u98 Z1938 98),Z2998,Z4103⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3543,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u80 Z399 80),Z1430,Z2384,Z3842⟩,⟨(R (R Z747 u16 16) u31 31),(R u67 Z1782 67),(R (R Z2721 u55 55) u61 61),Z3975⟩,⟨(R u82 Z1011 82),Z1985,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4122 u60 60)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z2196 u59 59),Z3596,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z528,Z1479,(R (R Z2460 u16 16) u64 64),Z3895⟩,⟨(R (R u80 Z826 80) u96 96),(R u98 Z1837 98),Z2787,Z4022⟩,⟨Z1058,(R u56 Z2028 56),Z3337,Z4141⟩,⟨Z1262,(R Z2249 u60 60),Z3661,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z1285 u73 73) u81 81),Z2256,Z3684⟩,⟨(R u67 Z546 67),(R (R Z1497 u95 95) u125 125),Z2488,Z3901⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,(R Z2802 u120 120),Z4036⟩,⟨Z1076,Z2044,Z3397,(R Z4150 u60 60)⟩⟩,⟨⟨(R u1 Z212 1),Z1343,Z2311,Z3760⟩,⟨Z622,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3924⟩,⟨Z935,(R (R Z1904 u69 69) u97 97),Z2958,Z4059⟩,⟨Z1129,(R (R Z2115 u73 73) u97 97),Z3498,Z1129⟩⟩,⟨⟨Z334,Z1394,Z2362,Z3809⟩,⟨(R (R Z669 u69 69) u73 73),Z1751,(R u56 Z2654 56),(R Z3959 u60 60)⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),Z3113,Z4108⟩,⟨(R u32 Z1184 32),(R u98 Z2163 98),Z3575,(R u32 Z1184 32)⟩⟩,⟨⟨(R u1 Z423 1),Z1447,(R u63 Z2394 63),Z3861⟩,⟨(R (R Z776 u95 95) u111 111),Z1799,Z2745,Z3983⟩,⟨Z1027,(R (R Z2009 u111 111) u119 119),Z3317,Z4127⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z2219 u111 111) u123 123),Z3619,(R (R Z1233 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u18 Z1297 18),Z2265,Z3716⟩,⟨(R u67 Z556 67),(R u32 Z1501 32),Z2513,Z3907⟩,⟨(R u18 (R Z900 u2 2) 18),Z1868,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4041⟩,⟨(R u18 Z1087 18),Z2064,Z3460,(R Z4156 u60 60)⟩⟩,⟨⟨Z300,(R (R Z1363 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3765⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),Z2604,Z3931⟩,⟨(R u67 Z949 67),(R u34 Z1912 34),(R (R Z2964 u123 123) u125 125),Z4079⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3521,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u67 Z345 67),(R u32 Z1406 32),Z2368,Z3826⟩,⟨(R Z694 u16 16),(R Z1768 u3 3),(R Z2694 u120 120),Z3965⟩,⟨(R u82 Z997 82),Z1971,(R Z3121 u123 123),(R Z4113 u62 62)⟩,⟨(R u32 Z1190 32),Z2179,Z3582,(R u32 Z1190 32)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1464,(R u63 Z2401 63),Z3880⟩,⟨(R u80 Z808 80),(R u34 Z1810 34),(R Z2751 u125 125),Z3999⟩,⟨Z1039,Z2015,Z3323,Z4133⟩,⟨Z1239,Z2223,Z3635,Z1239⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u82 Z1316 82),Z2276,Z3726⟩,⟨Z565,(R u32 Z1514 32),(R (R Z2539 u81 81) u97 97),Z3912⟩,⟨(R u82 Z910 82),Z1877,Z2932,Z4045⟩,⟨(R u82 Z1107 82),Z2080,Z3465,(R Z4165 u60 60)⟩⟩,⟨⟨Z310,Z1369,Z2331,Z3787⟩,⟨Z638,(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),(R Z3939 u62 62)⟩,⟨(R u67 Z953 67),(R u98 Z1932 98),Z2994,Z4097⟩,⟨Z1158,(R u34 Z2134 34),Z3539,Z1158⟩⟩,⟨⟨(R Z379 u16 16),Z1424,Z2378,Z3832⟩,⟨Z722,(R u67 Z1779 67),Z2700,Z3971⟩,⟨(R u82 Z1008 82),(R Z1982 u55 55),(R u128 Z3218 128),Z4118⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z2191 u59 59),Z3593,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z522,(R (R Z1471 u31 31) u61 61),(R Z2456 u64 64),Z3884⟩,⟨(R u80 Z816 80),(R u98 Z1826 98),(R u56 Z2757 56),(R Z4013 u60 60)⟩,⟨Z1048,Z2020,Z3331,Z4138⟩,⟨Z1256,Z2236,Z3644,Z1256⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u82 Z1325 82),Z2298,Z3745⟩,⟨(R u80 Z610 80),Z1535,(R u34 (R u18 Z2561 18) 34),(R Z3917 u62 62)⟩,⟨Z917,Z1892,(R (R Z2938 u59 59) u61 61),Z4054⟩,⟨(R u82 Z1115 82),Z2096,Z3491,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z323 u3 3),(R (R Z1389 u95 95) u123 123),(R Z2354 u62 62),Z3800⟩,⟨Z654,(R u98 Z1740 98),(R (R Z2645 u119 119) u123 123),Z3950⟩,⟨(R u67 Z963 67),(R u98 Z1942 98),Z3015,Z4104⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2152 98),Z3559,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z402,Z1436,(R u63 Z2385 63),Z3847⟩,⟨(R (R Z748 u16 16) u31 31),Z1789,(R (R Z2722 u55 55) u61 61),Z3976⟩,⟨(R u82 Z1012 82),Z1988,(R u128 (R u127 Z3291 127) 128),(R Z4123 u62 62)⟩,⟨Z1211,Z2200,Z3613,Z1211⟩⟩,⟨⟨Z531,Z1481,(R u80 Z2474 80),Z3896⟩,⟨(R (R u80 Z827 80) u96 96),(R u98 Z1838 98),Z2788,Z4025⟩,⟨Z1064,(R u56 Z2031 56),Z3339,Z4142⟩,⟨Z1265,Z2250,Z3665,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z1286 u73 73) u81 81),Z2257,Z3686⟩,⟨(R u67 Z547 67),(R Z1498 u125 125),Z2499,Z3902⟩,⟨(R u18 (R u1 Z838 1) 18),Z1854,(R Z2805 u120 120),Z4038⟩,⟨(R u18 Z1077 18),Z2046,Z3399,(R Z4151 u62 62)⟩⟩,⟨⟨Z288,Z1344,Z2320,Z3762⟩,⟨Z628,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2594,Z3928⟩,⟨(R Z940 u3 3),(R u34 Z1906 34),(R (R Z2959 u123 123) u125 125),Z4060⟩,⟨Z1132,(R (R Z2116 u73 73) u97 97),Z3500,Z1132⟩⟩,⟨⟨Z336,(R u32 Z1395 32),Z2363,Z3810⟩,⟨(R (R Z670 u69 69) u73 73),Z1752,(R Z2671 u60 60),(R Z3960 u62 62)⟩,⟨(R u18 Z983 18),Z1955,(R u128 Z3114 128),Z4109⟩,⟨(R u56 Z1186 56),Z2166,Z3577,(R u56 Z1186 56)⟩⟩,⟨⟨(R u1 Z424 1),Z1452,(R u63 Z2396 63),Z3866⟩,⟨(R u80 Z804 80),(R u34 Z1800 34),(R (R Z2747 u119 119) u125 125),Z3985⟩,⟨Z1032,(R (R Z2010 u111 111) u119 119),Z3318,Z4128⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z2220 u123 123),Z3620,(R (R Z1234 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u18 Z1299 18),Z2269,Z3719⟩,⟨Z557,(R u32 Z1502 32),Z2525,Z3908⟩,⟨(R u82 Z906 82),Z1872,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4042⟩,⟨(R u18 Z1088 18),Z2067,Z3462,(R Z4157 u62 62)⟩⟩,⟨⟨Z302,(R (R Z1364 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨Z633,(R u34 (R u1 Z1668 1) 34),Z2610,Z3934⟩,⟨Z950,(R u34 Z1916 34),Z2965,Z4081⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3524,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z346,(R u32 Z1411 32),Z2370,Z3829⟩,⟨(R Z695 u16 16),(R Z1769 u3 3),(R Z2695 u120 120),Z3967⟩,⟨(R u82 Z998 82),Z1973,(R u128 Z3214 128),Z4114⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2183,Z3587,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z512,(R Z1468 u31 31),(R u63 Z2402 63),Z3881⟩,⟨(R u80 Z810 80),(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z4005⟩,⟨Z1043,Z2016,Z3325,Z4134⟩,⟨Z1247,Z2224,Z3639,Z1247⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u82 Z1319 82),Z2283,Z3733⟩,⟨Z574,Z1532,(R u34 (R u18 Z2551 18) 34),Z3913⟩,⟨(R u82 Z912 82),Z1880,(R (R Z2933 u59 59) u61 61),(R Z4048 u60 60)⟩,⟨(R u82 Z1108 82),Z2089,Z3467,(R Z4166 u62 62)⟩⟩,⟨⟨Z314,Z1370,Z2333,Z3789⟩,⟨Z643,(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3940⟩,⟨(R u67 Z960 67),(R u98 Z1936 98),Z2995,(R Z4099 u60 60)⟩,⟨Z1161,(R u98 Z2145 98),Z3540,Z1161⟩⟩,⟨⟨(R u80 Z396 80),Z1428,Z2379,Z3835⟩,⟨Z724,Z1780,Z2710,Z3972⟩,⟨(R u82 Z1009 82),(R Z1983 u55 55),(R u128 Z3219 128),Z4119⟩,⟨(R u32 Z1199 32),(R Z2193 u59 59),Z3594,(R u32 Z1199 32)⟩⟩,⟨⟨Z524,(R (R Z1473 u31 31) u61 61),(R (R Z2458 u16 16) u64 64),Z3885⟩,⟨(R u80 Z818 80),(R u98 Z1827 98),(R u56 Z2769 56),(R Z4015 u62 62)⟩,⟨Z1051,(R u56 Z2021 56),Z3333,(R Z4139 u60 60)⟩,⟨Z1259,Z2241,Z3649,Z1259⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u82 Z1329 82),(R Z2299 u61 61),Z3749⟩,⟨Z615,Z1536,(R u98 (R u82 Z2577 82) 98),Z3919⟩,⟨Z922,(R (R Z1900 u69 69) u97 97),Z2946,Z4055⟩,⟨(R u82 Z1119 82),Z2102,Z3493,(R u82 Z1119 82)⟩⟩,⟨⟨(R u67 Z331 67),(R (R Z1390 u95 95) u123 123),Z2356,Z3801⟩,⟨Z660,(R u98 Z1742 98),(R (R Z2646 u119 119) u123 123),Z3951⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),Z3016,Z4105⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3560,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1443 u96 96),(R u63 Z2388 63),Z3848⟩,⟨(R (R Z749 u16 16) u31 31),(R u67 Z1790 67),(R (R Z2724 u55 55) u61 61),Z3978⟩,⟨Z1021,(R (R Z2005 u111 111) u119 119),(R u128 (R u127 Z3293 127) 128),Z4124⟩,⟨Z1214,Z2205,Z3614,Z1214⟩⟩,⟨⟨(R u67 Z543 67),Z1490,(R u128 (R u80 Z2477 80) 128),Z3897⟩,⟨(R (R u80 Z828 80) u96 96),(R u98 Z1839 98),Z2789,(R Z4032 u60 60)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2039,Z3341,Z4143⟩,⟨Z1268,Z2252,Z3668,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1288,Z2258,Z3688⟩,⟨Z548,(R (R Z1499 u95 95) u125 125),Z2511,Z3904⟩,⟨(R u18 (R u1 Z840 1) 18),Z1855,(R u56 Z2872 56),Z4039⟩,⟨(R u18 Z1081 18),(R Z2058 u120 120),Z3445,(R Z4152 u62 62)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1349,(R (R Z2323 u111 111) u125 125),Z3763⟩,⟨Z630,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2597,Z3929⟩,⟨(R Z941 u3 3),(R u34 Z1910 34),(R (R Z2960 u123 123) u125 125),(R Z4063 u60 60)⟩,⟨Z1135,Z2117,Z3505,Z1135⟩⟩,⟨⟨(R u67 Z343 67),(R u32 Z1399 32),Z2364,Z3813⟩,⟨Z671,Z1754,Z2681,Z3961⟩,⟨(R u18 Z984 18),Z1958,(R u128 Z3115 128),Z4111⟩,⟨(R u32 Z1187 32),Z2170,Z3578,(R u32 Z1187 32)⟩⟩,⟨⟨Z498,Z1453,(R u63 Z2398 63),Z3868⟩,⟨(R u80 Z805 80),(R u34 Z1801 34),(R (R Z2748 u119 119) u125 125),Z3993⟩,⟨Z1037,Z2011,Z3319,(R Z4131 u60 60)⟩,⟨Z1235,(R (R Z2221 u111 111) u123 123),Z3632,Z1235⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u18 Z1302 18),Z2270,Z3722⟩,⟨(R u67 Z558 67),(R u32 Z1503 32),(R (R Z2537 u81 81) u97 97),Z3909⟩,⟨(R u82 Z907 82),Z1874,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4043⟩,⟨(R u18 Z1094 18),Z2070,Z3463,(R Z4160 u60 60)⟩⟩,⟨⟨Z308,(R (R Z1366 u31 31) u59 59),Z2329,Z3784⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3935⟩,⟨(R u67 Z951 67),(R u34 Z1918 34),(R (R Z2991 u60 60) u62 62),Z4085⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2128 34),Z3536,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z353,(R Z1418 u60 60),Z2374,Z3830⟩,⟨(R u80 Z700 80),Z1777,(R Z2696 u120 120),Z3969⟩,⟨(R u82 Z1000 82),Z1976,(R u128 Z3215 128),Z4115⟩,⟨(R u56 Z1192 56),Z2185,Z3589,(R u56 Z1192 56)⟩⟩,⟨⟨Z518,(R (R Z1469 u31 31) u61 61),Z2435,Z3882⟩,⟨(R u80 Z812 80),(R u34 Z1813 34),Z2753,Z4007⟩,⟨Z1044,Z2018,Z3327,Z4135⟩,⟨Z1248,Z2228,Z3641,Z1248⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u82 Z1322 82),Z2285,Z3735⟩,⟨Z575,Z1533,(R u34 (R u18 Z2557 18) 34),Z3915⟩,⟨(R u82 Z914 82),Z1881,(R (R Z2934 u59 59) u61 61),(R Z4049 u62 62)⟩,⟨(R u82 Z1109 82),Z2091,Z3488,(R (R Z4167 u60 60) u62 62)⟩⟩,⟨⟨Z315,Z1381,Z2342,Z3792⟩,⟨Z647,(R u98 Z1737 98),(R (R Z2641 u119 119) u123 123),Z3945⟩,⟨Z961,(R u98 Z1937 98),Z2997,(R Z4101 u62 62)⟩,⟨(R Z1176 u95 95),(R u98 Z2148 98),Z3542,(R Z1176 u95 95)⟩⟩,⟨⟨Z398,Z1429,Z2381,Z3837⟩,⟨Z735,(R u67 Z1781 67),Z2719,Z3973⟩,⟨(R u82 Z1010 82),(R Z1984 u55 55),(R Z3228 u125 125),Z4121⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z2195 u59 59),Z3595,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z525,Z1478,(R (R Z2459 u16 16) u64 64),Z3886⟩,⟨(R u80 Z821 80),(R u98 Z1836 98),(R Z2778 u62 62),Z4017⟩,⟨Z1053,(R u56 Z2025 56),Z3335,(R Z4140 u62 62)⟩,⟨Z1260,(R Z2247 u60 60),Z3651,Z1260⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1337,(R Z2300 u61 61),Z3756⟩,⟨Z618,(R u32 Z1617 32),(R u98 (R u82 Z2583 82) 98),Z3920⟩,⟨Z924,(R (R Z1901 u69 69) u97 97),Z2947,Z4056⟩,⟨(R u82 Z1120 82),(R (R Z2112 u73 73) u97 97),Z3495,(R u82 Z1120 82)⟩⟩,⟨⟨(R u67 Z332 67),(R (R Z1392 u95 95) u123 123),Z2357,Z3803⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3952⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),Z3017,Z4106⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3572,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1445 u96 96),(R u63 Z2390 63),Z3849⟩,⟨(R u80 Z751 80),(R u67 Z1791 67),(R (R Z2726 u55 55) u61 61),(R Z3979 u60 60)⟩,⟨Z1023,(R Z2006 u111 111),(R u128 (R u127 Z3296 127) 128),Z4125⟩,⟨(R (R Z1230 u96 96) u120 120),Z2211,Z3617,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z544,(R (R Z1495 u95 95) u125 125),(R u128 (R u80 Z2480 80) 128),Z3898⟩,⟨(R (R u80 Z829 80) u96 96),(R u98 Z1841 98),(R Z2800 u120 120),(R Z4033 u62 62)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2041,Z3351,Z4147⟩,⟨Z1274,Z2253,Z3670,Z1274⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
