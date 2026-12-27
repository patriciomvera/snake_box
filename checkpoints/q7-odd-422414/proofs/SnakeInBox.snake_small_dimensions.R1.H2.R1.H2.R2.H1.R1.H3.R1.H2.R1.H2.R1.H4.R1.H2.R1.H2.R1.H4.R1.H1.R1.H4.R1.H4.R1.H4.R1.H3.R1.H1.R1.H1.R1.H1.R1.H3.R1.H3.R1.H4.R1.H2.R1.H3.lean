import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 6912811079) (lf 62129722712109) (lf 113260301500446)) (node (lf 10404369013426366930962) (lf 1712209) (lf 1711436585663037532) (lf 123159127523406)) (node (lf 10994736874783114616866) (lf 6510288969) (lf 3506497) (lf 10994736874783114616866)) (node (lf 133603213631667) (lf 6376087631) (lf 3391869) (lf 133603213631667))) (node (node (lf 1171471) (lf 15638012103) (lf 9298226494919463764140) (lf 1876003)) (node (lf 8117414155484147122316) (lf 114912858316945) (lf 3293443) (lf 15033213024)) (node (lf 4094042157) (lf 12765570287955625000986) (lf 3539279) (lf 4094042157)) (node (lf 1414163272303001642) (lf 106993846205060452603936802) (lf 12214992912) (lf 1414163272303001642))) (node (node (lf 13892837519) (lf 129207314784459) (lf 1990771) (lf 133052584837166)) (node (lf 15100780689) (lf 7718215763) (lf 3359007) (lf 16913309820)) (node (lf 1360113478899417102) (lf 68725987057749) (lf 3408225) (lf 1360113478899417102)) (node (lf 68723570860061) (lf 1612345298024710182) (lf 1491096) (lf 68723570860061))) (node (node (lf 1237015) (lf 15906513101) (lf 139104664576181) (lf 123157785346106)) (node (lf 56628003266567) (lf 14564368595) (lf 3359023) (lf 56628003266567)) (node (lf 7583703057) (lf 139103053766813) (lf 3342701) (lf 7583703057)) (node (lf 614467) (lf 1925227) (lf 102265050841116) (lf 614467)))) (node (node (node (lf 2617434119) (lf 6912794631) (lf 68727060930605) (lf 15369224222)) (node (lf 12550643867) (lf 62128917192783) (lf 139104127525053) (lf 128656685744206)) (node (lf 129204361732267) (lf 6510288969) (lf 3227973) (lf 129204361732267)) (node (lf 16443154611) (lf 6375989279) (lf 3359103) (lf 16443154611))) (node (node (lf 43433863553039) (lf 15638143177) (lf 62129722695729) (lf 16241279011)) (node (lf 1288081172555055118) (lf 123709085573265) (lf 3514795) (lf 131956428636256)) (node (lf 7315234829) (lf 120960977617050) (lf 3162451) (lf 7315234829)) (node (lf 103916399648923) (lf 860261) (lf 123154966773776) (lf 103916399648923))) (node (node (lf 44533509398543) (lf 15772377291) (lf 1666395641519685682) (lf 13825917006)) (node (lf 352291) (lf 7718199315) (lf 3522847) (lf 138553901154406)) (node (lf 96768768688294) (lf 68725987057693) (lf 3539297) (lf 96768768688294)) (node (lf 11658900734477227884572) (lf 15504007367) (lf 15033630816) (lf 11658900734477227884572))) (node (node (lf 100615985504407) (lf 44535523106831) (lf 1990887) (lf 128655343566906)) (node (lf 127005338443943) (lf 16443449557) (lf 3162419) (lf 127005338443943)) (node (lf 97318524493969) (lf 123709890863261) (lf 3482023) (lf 97318524493969)) (node (lf 696393) (lf 1630362445917470762) (lf 123155772080156) (lf 696393)))) (node (node (node (lf 109962438246537) (lf 1646665) (lf 139104396091627) (lf 133051511095326)) (node (lf 14698143899) (lf 53331750395921) (lf 139104060407996) (lf 123159932829786)) (node (lf 15772016811) (lf 123159866671256) (lf 3342663) (lf 15772016811)) (node (lf 12282388647) (lf 1585320401457348696) (lf 3473791) (lf 12282388647))) (node (node (lf 9961593105863934074886) (lf 58829174317131) (lf 1657386792527724592) (lf 113261375242286)) (node (lf 10671595673) (lf 132506252353737) (lf 3162383) (lf 15436914790)) (node (lf 15906250925) (lf 53332555817045) (lf 3424599) (lf 15906250925)) (node (lf 103366643826842) (lf 1908965) (lf 128652524994576) (lf 103366643826842))) (node (node (lf 14027202705) (lf 6241787981) (lf 16309313715) (lf 1876150)) (node (lf 1417385) (lf 16242082003) (lf 3260709) (lf 133057014022256)) (node (lf 96218677297294) (lf 123709890978005) (lf 3178857) (lf 96218677297294)) (node (lf 139100906021021) (lf 7584161895) (lf 15704719466) (lf 139100906021021))) (node (node (lf 1269787) (lf 12322848423588720590862) (lf 7852597337) (lf 13825065027)) (node (lf 11879653543) (lf 5570617367) (lf 3391803) (lf 11879653543)) (node (lf 797232803100295312) (lf 8265136760400524181660) (lf 3309941) (lf 797232803100295312)) (node (lf 1876169) (lf 129758144512202) (lf 128653330300956) (lf 1876169)))) (node (node (node (lf 1663119) (lf 7047094345) (lf 139104396091597) (lf 12482723875)) (node (lf 1286173) (lf 101553310987325458780586000) (lf 3162371) (lf 128657491050586)) (node (lf 3288703019) (lf 51133398278219) (lf 3342667) (lf 3288703019)) (node (lf 1531963) (lf 15101272273) (lf 85771570872336) (lf 1531963))) (node (node (lf 96217938927759) (lf 12175328513094859710530) (lf 132506990739632) (lf 15369355310)) (node (lf 15100797081) (lf 8265082710607389065360) (lf 3244315) (lf 16108003440)) (node (lf 26941189349391) (lf 68725718605909) (lf 3490139) (lf 26941189349391)) (node (lf 4094124077) (lf 56631493189671) (lf 10470227996) (lf 4094124077))) (node (node (lf 5570224147) (lf 7315496973) (lf 8389566579) (lf 16241836146)) (node (lf 1876141) (lf 6241853525) (lf 3211559) (lf 1876141)) (node (lf 7583703087) (lf 139103053766869) (lf 3457387) (lf 7583703087)) (node (lf 1135011022027194524) (lf 132506789404873) (lf 86871887822876) (lf 1135011022027194524))) (node (node (lf 32437673615379) (lf 936862535504150670) (lf 206715971502168) (lf 15704342595)) (node (lf 58827026571307) (lf 1540282755110715414) (lf 3375425) (lf 58827026571307)) (node (lf 1378133375235407890) (lf 794719) (lf 3449251) (lf 1378133375235407890)) (node (lf 125358554317000) (lf 129207784521898) (lf 10603487262) (lf 125358554317000))))) (node (node (node (node (lf 2617319431) (lf 6912860231) (lf 68726792478797) (lf 119857371365406)) (node (lf 10671595675) (lf 53331750412365) (lf 1711436585663037500) (lf 13825253454)) (node (lf 10994736881380184383522) (lf 794713) (lf 3522881) (lf 10994736881380184383522)) (node (lf 133053122248883) (lf 6376087583) (lf 3416479) (lf 133053122248883))) (node (node (lf 17043571204103) (lf 14564335817) (lf 9298240007367613317292) (lf 15435874339)) (node (lf 1302559) (lf 123709085573321) (lf 3326211) (lf 15369764960)) (node (lf 3288702989) (lf 12765570287955624935450) (lf 3178833) (lf 3288702989)) (node (lf 1414163272303001626) (lf 133056343867619) (lf 102264245534736) (lf 1414163272303001626))) (node (node (lf 13892968591) (lf 129207314800843) (lf 64329148424243) (lf 138550143057966)) (node (lf 15100747921) (lf 63228026200147) (lf 3408159) (lf 128658296356966)) (node (lf 1360113478899384334) (lf 53332555767837) (lf 3440993) (lf 1360113478899384334)) (node (lf 4094009373) (lf 15638257891) (lf 12483493946) (lf 4094009373))) (node (node (lf 2080563219) (lf 15906611405) (lf 139104664330421) (lf 12483076154)) (node (lf 1324083581831888902) (lf 14832804051) (lf 3457327) (lf 1324083581831888902)) (node (lf 11216124826914795126800) (lf 139103322218709) (lf 3285391) (lf 11216124826914795126800)) (node (lf 680003) (lf 59930564976683) (lf 10469531676) (lf 680003)))) (node (node (node (lf 4764917767) (lf 98531217785703672605851654) (lf 110016382146554406048989228) (lf 126454441230366)) (node (lf 14698127515) (lf 53331750412305) (lf 139104597410012) (lf 131955220676686)) (node (lf 12550774955) (lf 123709622493337) (lf 3293509) (lf 12550774955)) (node (lf 12685058197) (lf 1843297) (lf 3383707) (lf 12685058197))) (node (node (lf 25840603750407) (lf 15638012041) (lf 62129722499121) (lf 16912449571)) (node (lf 1288081172555022350) (lf 132505178595473) (lf 3547567) (lf 133055940280416)) (node (lf 12684992683) (lf 120960977551514) (lf 3277139) (lf 12684992683)) (node (lf 103916399583387) (lf 893029) (lf 9664503824) (lf 103916399583387))) (node (node (lf 44533509398541) (lf 5436448843) (lf 1666395090623021106) (lf 14631223386)) (node (lf 417827) (lf 63228026183699) (lf 3178789) (lf 131957099724906)) (node (lf 792729753094504590) (lf 68725718556701) (lf 3342691) (lf 792729753094504590)) (node (lf 139100906021045) (lf 15504007335) (lf 1245285) (lf 139100906021045))) (node (node (lf 12215058583) (lf 43435743043599) (lf 1990839) (lf 131953878499386)) (node (lf 127005875364007) (lf 16443482325) (lf 3277107) (lf 127005875364007)) (node (lf 132503030849705) (lf 139103322218653) (lf 3506545) (lf 132503030849705)) (node (lf 11953940565911115726914) (lf 1630362445917274154) (lf 10469810204) (lf 11953940565911115726914)))) (node (node (node (lf 1400973) (lf 5436416071) (lf 132507057873101) (lf 138549069316126)) (node (lf 120409073901723) (lf 62128917192777) (lf 1139544861982818492) (lf 14630559834)) (node (lf 15772115115) (lf 119311240331416) (lf 3162443) (lf 15772115115)) (node (lf 12282388631) (lf 1585320401457348688) (lf 3506559) (lf 12282388631))) (node (node (lf 10671497359) (lf 58829979623499) (lf 1657386792259289136) (lf 119858445107246)) (node (lf 10671595665) (lf 123709085524113) (lf 3244303) (lf 15704342629)) (node (lf 15906349229) (lf 53332555817037) (lf 3490135) (lf 15906349229)) (node (lf 103366643761306) (lf 1941733) (lf 131951059927056) (lf 103366643761306))) (node (node (lf 3422724115) (lf 7315529805) (lf 16309182643) (lf 15436529766)) (node (lf 1482921) (lf 1744981) (lf 3309861) (lf 138554572243056)) (node (lf 1450033) (lf 123709890977997) (lf 3211625) (lf 1450033)) (node (lf 139100905971869) (lf 7047274569) (lf 16107372656) (lf 139100905971869))) (node (node (lf 32437673631771) (lf 12322848423038629232654) (lf 958569) (lf 14630469699)) (node (lf 15637749927) (lf 1540282755513466950) (lf 3522875) (lf 15637749927)) (node (lf 1080961228892078224) (lf 9298154428528259072156) (lf 3252619) (lf 1080961228892078224)) (node (lf 1745101) (lf 129758144512170) (lf 131951865233436) (lf 1745101)))) (node (node (node (lf 1400987) (lf 5973286921) (lf 139104396091565) (lf 13825064995)) (node (lf 10478164998020038606868) (lf 101553901283135817486237712) (lf 3187075) (lf 131956025983066)) (node (lf 4094009387) (lf 51133398278171) (lf 3359055) (lf 4094009387)) (node (lf 33539064487963) (lf 123709823844560) (lf 86871082516496) (lf 33539064487963))) (node (node (lf 113810124972175) (lf 12175328519691929477186) (lf 132506990543024) (lf 126455514972206)) (node (lf 15100797073) (lf 8855378520966094717072) (lf 3375389) (lf 16241279077)) (node (lf 26941189316623) (lf 51133398294557) (lf 3244381) (lf 26941189316623)) (node (lf 4094124061) (lf 1612345848116297798) (lf 10604445726) (lf 4094124061))) (node (node (lf 3422773267) (lf 14027432139) (lf 7852679253) (lf 16912924796)) (node (lf 1876149) (lf 5973385237) (lf 3162411) (lf 1876149)) (node (lf 62125695688721) (lf 121510733455517) (lf 3178861) (lf 62125695688721)) (node (lf 499761) (lf 132506789404841) (lf 10469269532) (lf 499761))) (node (node (lf 50029859659795) (lf 114363102478478) (lf 2072701) (lf 16107044931)) (node (lf 58827831877675) (lf 1777753) (lf 3408193) (lf 58827831877675)) (node (lf 1378164161560985618) (lf 6510338127) (lf 3187075) (lf 1378164161560985618)) (node (lf 1630279) (lf 1941613) (lf 95668115193886) (lf 1630279))))) (node (node (node (node (lf 1543626759) (lf 5302181895) (lf 68726792478765) (lf 123155906297886)) (node (lf 102815008792731) (lf 62127843434573) (lf 1711436585662906428) (lf 15369617486)) (node (lf 102816082665643) (lf 729161) (lf 3547567) (lf 102816082665643)) (node (lf 133053390684339) (lf 778319) (lf 3441021) (lf 133053390684339))) (node (node (lf 25840603766799) (lf 15638077641) (lf 1974385) (lf 15704342563)) (node (lf 17044242358287) (lf 132505178595529) (lf 3350935) (lf 126458870415456)) (node (lf 7315267629) (lf 12765570287405265141786) (lf 3260753) (lf 7315267629)) (node (lf 1414163272302936090) (lf 1876069) (lf 113259361976336) (lf 1414163272302936090))) (node (node (lf 113811198828687) (lf 14698537163) (lf 1666395641519816786) (lf 12483739706)) (node (lf 123155772539024) (lf 7718264915) (lf 3473695) (lf 131956831289446)) (node (lf 1360112928808026126) (lf 68725987057741) (lf 3490145) (lf 1360112928808026126)) (node (lf 8389107757) (lf 15638257863) (lf 13825671246) (lf 8389107757))) (node (node (lf 2080563207) (lf 1695823) (lf 1135041812513980596) (lf 15369453626)) (node (lf 1324114368157466630) (lf 16443416787) (lf 3522863) (lf 1324114368157466630)) (node (lf 97318524526737) (lf 123709890928797) (lf 3375473) (lf 97318524526737)) (node (lf 811075) (lf 58830516477995) (lf 113260167282716) (lf 811075)))) (node (node (node (lf 4765048839) (lf 127007486189767) (lf 110016824868412175078228012) (lf 128653464518686)) (node (lf 120409073885339) (lf 62127843434513) (lf 139104597409980) (lf 133054732320846)) (node (lf 12550791339) (lf 123709622395033) (lf 3342661) (lf 12550791339)) (node (lf 16443220149) (lf 53332555800657) (lf 3408255) (lf 16443220149))) (node (node (lf 43432789794823) (lf 1663051) (lf 1657386792527921232) (lf 12215238702)) (node (lf 10551960965571011592206) (lf 132506252353741) (lf 3383707) (lf 138553498501216)) (node (lf 15906218155) (lf 120410617757850) (lf 3293523) (lf 15906218155)) (node (lf 846779546229620890) (lf 958565) (lf 15369109520) (lf 846779546229620890))) (node (node (lf 10035389090457605750796) (lf 6241755211) (lf 16443662563) (lf 15033876576)) (node (lf 811043) (lf 102158438020455122562727954) (lf 3195173) (lf 133056611369066)) (node (lf 96768768688270) (lf 68725718491165) (lf 3424615) (lf 96768768688270)) (node (lf 103916399599773) (lf 15503777959) (lf 1876120) (lf 103916399599773))) (node (node (lf 12215107735) (lf 12322848423588720623686) (lf 1892535) (lf 133053390143546)) (node (lf 126455515512999) (lf 16443416725) (lf 3309875) (lf 126455515512999)) (node (lf 132503030849681) (lf 139103053717661) (lf 3391859) (lf 132503030849681)) (node (lf 1679561) (lf 1630361895557480490) (lf 15369207836) (lf 1679561)))) (node (node (node (lf 1269903) (lf 5973286983) (lf 132507057873069) (lf 11677319203)) (node (lf 14698373275) (lf 53331750363153) (lf 1139544861982818492) (lf 15369715802)) (node (lf 1053944579064430763) (lf 123159866572952) (lf 3244363) (lf 1053944579064430763)) (node (lf 12282290327) (lf 1585320401457315920) (lf 3539327) (lf 12282290327))) (node (node (lf 11745239183) (lf 58829979639883) (lf 132507057660081) (lf 123156980039726)) (node (lf 15100797085) (lf 132505178546321) (lf 3375377) (lf 15705350250)) (node (lf 1433647) (lf 68725987057755) (lf 3359067) (lf 1433647)) (node (lf 102816283967642) (lf 2007269) (lf 133050571571216) (lf 102816283967642))) (node (node (lf 1812127763) (lf 5436448781) (lf 133605898215603) (lf 15704965226)) (node (lf 1876137) (lf 5973385299) (lf 3326245) (lf 138554706460786)) (node (lf 3288719405) (lf 139103322218715) (lf 3309929) (lf 3288719405)) (node (lf 139100905906333) (lf 7584161865) (lf 16241590386) (lf 139100905906333))) (node (node (lf 50029859676187) (lf 114912858300615) (lf 958553) (lf 1876035)) (node (lf 15637815465) (lf 1540282755513466902) (lf 3277117) (lf 15637815465)) (node (lf 1466419) (lf 9298167940976408625308) (lf 3375481) (lf 1466419)) (node (lf 1876173) (lf 129758144315562) (lf 133051376877596) (lf 1876173)))) (node (node (node (lf 1663131) (lf 14027399367) (lf 139104127393965) (lf 14630469667)) (node (lf 10478164998020038606860) (lf 123709085573325) (lf 3227907) (lf 133055537627226)) (node (lf 3020251149) (lf 51133398212635) (lf 3457359) (lf 3020251149)) (node (lf 33539064422427) (lf 1859683) (lf 9663963152) (lf 33539064422427))) (node (node (lf 113811198713999) (lf 120410416455883) (lf 132506722107568) (lf 128654538260526)) (node (lf 10537345169) (lf 1728595) (lf 3490077) (lf 16242221170)) (node (lf 25841409253391) (lf 68725718605901) (lf 3318163) (lf 25841409253391)) (node (lf 8389107771) (lf 1612345848116297766) (lf 1245219) (lf 8389107771))) (node (node (lf 5570256915) (lf 15906480331) (lf 13724936101522781798484) (lf 113262180548666)) (node (lf 125356406571176) (lf 7852499029) (lf 3244331) (lf 125356406571176)) (node (lf 3288702993) (lf 139103053766861) (lf 3244397) (lf 3288702993)) (node (lf 21475328048) (lf 132506789159081) (lf 95667980976156) (lf 21475328048))) (node (node (lf 50031738740763) (lf 114363102445710) (lf 68727329366109) (lf 16241279043)) (node (lf 58827831894059) (lf 6510288981) (lf 3440961) (lf 58827831894059)) (node (lf 102816619602099) (lf 6510338079) (lf 3219847) (lf 102816619602099)) (node (lf 5302198343) (lf 68727060930667) (lf 12215107614) (lf 5302198343))))) (node (node (node (node (lf 4764852231) (lf 56630151012359) (lf 68727060930637) (lf 10604027934)) (node (lf 120407194837147) (lf 53331750412361) (lf 1711436585126035516) (lf 126457662455886)) (node (lf 11745468587) (lf 6510288981) (lf 3178821) (lf 11745468587)) (node (lf 12685058227) (lf 778271) (lf 3539325) (lf 12685058227))) (node (node (lf 43432789811215) (lf 14027399305) (lf 62129722695761) (lf 16107044899)) (node (lf 1288081172555055126) (lf 132506252353743) (lf 3482023) (lf 128657893703776)) (node (lf 7315365933) (lf 120960977617098) (lf 3342673) (lf 7315365933)) (node (lf 1414162721943142426) (lf 827491) (lf 119856431841296) (lf 1414162721943142426))) (node (node (lf 1187857) (lf 15772278987) (lf 1666395641519816754) (lf 1491011)) (node (lf 319523) (lf 6107586579) (lf 3490079) (lf 133056342933606)) (node (lf 792729753094504590) (lf 53332555702301) (lf 3514795) (lf 792729753094504590)) (node (lf 8389107741) (lf 128108608413863) (lf 14630977626) (lf 8389107741))) (node (node (lf 1252017190627065862) (lf 44535523139599) (lf 1103514964915290292) (lf 126456320278586)) (node (lf 100617059377319) (lf 14832836821) (lf 3211569) (lf 100617059377319)) (node (lf 132503030849709) (lf 139103322218701) (lf 3457393) (lf 132503030849709)) (node (lf 630857) (lf 1630362445917470794) (lf 119857237147676) (lf 630857)))) (node (node (node (lf 145140366778374) (lf 15436677319) (lf 110016824881924623227781164) (lf 131951999451166)) (node (lf 12550660251) (lf 62128917192781) (lf 139104597278908) (lf 138552290541646)) (node (lf 129205167055019) (lf 123159866671304) (lf 3162439) (lf 129205167055019)) (node (lf 100617327796375) (lf 12986944728738600517712) (lf 3441023) (lf 100617327796375))) (node (node (lf 43433863667727) (lf 50033081294923) (lf 1657386792527921200) (lf 11677491246)) (node (lf 87421510402190) (lf 132505178579089) (lf 3293449) (lf 15435874405)) (node (lf 12685025453) (lf 1810525) (lf 3359063) (lf 12685025453)) (node (lf 103366643826858) (lf 1876195) (lf 126453501706256) (lf 103366643826858))) (node (node (lf 10035389090457605750792) (lf 7315497035) (lf 134706483585203) (lf 1491045)) (node (lf 160535408902178) (lf 133605361361107) (lf 3227941) (lf 138554169589866)) (node (lf 96768768655502) (lf 105181121517887267174711324) (lf 3457383) (lf 96768768655502)) (node (lf 139100906021037) (lf 1908841) (lf 15436284006) (lf 139100906021037))) (node (node (lf 972861642219094152) (lf 12322848423588720623630) (lf 16242229430) (lf 138550948364346)) (node (lf 126456052383911) (lf 5973368855) (lf 3326259) (lf 126456052383911)) (node (lf 132503030800529) (lf 139103053652125) (lf 3424627) (lf 132503030800529)) (node (lf 1745097) (lf 130307900137643) (lf 126454307012636) (lf 1745097)))) (node (node (node (lf 1400975) (lf 5973352521) (lf 139104127639725) (lf 1490979)) (node (lf 981886983952629915) (lf 62128917192721) (lf 3129438) (lf 126458467762266)) (node (lf 1417261) (lf 1794139) (lf 3293515) (lf 1417261)) (node (lf 100617260679318) (lf 15101305041) (lf 10201726992) (lf 100617260679318))) (node (node (lf 13892722831) (lf 12175256455500821782594) (lf 132506990739664) (lf 11677769774)) (node (lf 10671562897) (lf 132506252353681) (lf 3162391) (lf 16107044965)) (node (lf 26941189349415) (lf 53332555816989) (lf 3391835) (lf 26941189349415)) (node (lf 1548349) (lf 1892455) (lf 138548129792016) (lf 1548349))) (node (node (lf 3422740499) (lf 7315628109) (lf 2007157) (lf 16107618416)) (node (lf 1482925) (lf 6241820755) (lf 3162407) (lf 1482925)) (node (lf 3288719377) (lf 123709890977949) (lf 3391851) (lf 3288719377)) (node (lf 851282596235411612) (lf 13282160193960349040712) (lf 16912679036) (lf 851282596235411612))) (node (node (lf 50031738724379) (lf 114363102478534) (lf 860249) (lf 15435874371)) (node (lf 1400875) (lf 1540282755513368598) (lf 3350935) (lf 1400875)) (node (lf 63225878437907) (lf 6510338139) (lf 3424633) (lf 63225878437907)) (node (lf 1876181) (lf 1062978719843958954) (lf 138548935098396) (lf 1876181)))) (node (node (node (lf 1663147) (lf 14564270279) (lf 8855504637150434525356) (lf 15033172003)) (node (lf 14832607389) (lf 132505178595533) (lf 3260675) (lf 138553095848026)) (node (lf 7315234859) (lf 12765570287955625001034) (lf 3490127) (lf 7315234859)) (node (lf 32439015923739) (lf 63229100089443) (lf 95667175669776) (lf 32439015923739))) (node (node (lf 11745353871) (lf 129206509478091) (lf 1085497268139327664) (lf 131953073193006)) (node (lf 15100780697) (lf 6107603027) (lf 3522845) (lf 16912449637)) (node (lf 1360113478899417126) (lf 68725718605853) (lf 3375457) (lf 1360113478899417126)) (node (lf 68723570860077) (lf 1612345848116068390) (lf 11678187566) (lf 68723570860077))) (node (node (lf 5570453523) (lf 14832771277) (lf 139104664576213) (lf 119859250413626)) (node (lf 1368103) (lf 7852433429) (lf 3309867) (lf 1368103)) (node (lf 7583703085) (lf 121510733389981) (lf 3309933) (lf 7583703085)) (node (lf 581699) (lf 1049465172316979368) (lf 12215091228) (lf 581699))) (node (node (lf 50031738707987) (lf 113813011087502) (lf 68726792364093) (lf 119860592590926)) (node (lf 10994520702001000833058) (lf 729173) (lf 3473729) (lf 10994520702001000833058)) (node (lf 133603213615283) (lf 778331) (lf 3375485) (lf 133603213615283)) (node (lf 56630151028807) (lf 62129722712141) (lf 102265185058846) (lf 56630151028807))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x167a36bc3ab0819 0x9b236cc16102b2 0xeea36dc28906f6 0xef236ec1df03ca) (w 0x9ea36fc0c7019a 0x87413d46e18502 0x1b6421946e384fe 0x1b9e01281408dcb)) (q (w 0x13e4260c58b0981 0x1bae1e886a48dd3 0x772376c58b09f1 0xa8413d46ef8dd2) (w 0x140e25585028543 0x13f4378c5790aed 0x1bd603e86608de7 0x150e2bb85790a85))) (q (q (w 0x10ca2bbc37d0729 0xf4423c46f782c2 0x1306260853e8df3 0x12a437dc593092d) (w 0x1bfe05586fd898e 0x12b62568589092d 0x162c2c447018aea 0xe54381c4970a7e)) (q (w 0x1b1414b85ae8e0b 0x183c14b859a8e0f 0x142c29e84d28e13 0x153a385c1eb019e) (w 0x1c361e0854f894e 0x1382387c7010df1 0x90c19344e18dda 0x1c462c585648ddb)))) (q (q (q (w 0xf4424b84330b12 0x132625584c88e27 0x133c38ac5730ab9 0x142238bc0cf081a) (w 0x10360f5840d0e2a 0x6ba38ac10f02a1 0xcdc2f947198302 0x15a4262471b8d36)) (q (w 0x7ec13f44c589c6 0x1c7e0dd85f28e3b 0x11e2390c1fb04f9 0xa5c1ca47018e02) (w 0xde41bf86908e47 0x1c9e03e80a88e4b 0x502372c3d10dc9 0x11dc219472981fa))) (q (q (w 0x14fc2b283950e57 0x13a62bd84e88e5b 0x5ee067817b0996 0x10da397c4c50151) (w 0x1ba405547318822 0x160c2a0473383ba 0x151c2a245418b02 0x147239bc5010e6b)) (q (w 0x151c28f451d8ad2 0x16042c184fa8a3f 0xdfc301473983ba 0x1cf62c585348e77) (w 0x160c278473f8a7e 0x163e2c784968e83 0x1d0e1b3836303f1 0x1d161ae823d0655))))) (q (q (q (q (w 0x138a39bc73703b9 0x10434044e3894e 0x1d2614e81f88e8f 0x1d2e1c283870c01) (w 0x1d361d983b50915 0x14ba298c5790a61 0x984245452f8b16 0x13e23a7c1f908ce)) (q (w 0x13923a8c1dd095a 0xd740fc44e58956 0x1d56181864c8ea7 0xe4c17b852f0a7d) (w 0x1d662c185808eaf 0x2ba254c4a9098d 0x1140a6475b808a 0x1d7e28381ea8ebb))) (q (q (w 0x1d861d983b50919 0x13523b1c6c101b9 0x1812252c0cf094a 0x6ba26ac38706f2) (w 0x1c0c1c947658036 0x1da601f80ae8ecf 0x43c1fa476b811e 0x1dbe0ba81b08edb)) (q (w 0x14da3b8c3550651 0x10c13e47738b06 0x1dde1c385fa8eeb 0x54239dc3870e75) (w 0x6ec2fb477981d6 0x71c3a8477b837a 0x199c0dd85ee8efb 0x17d40dd866c8eff)))) (q (q (q (w 0x17740e386428f03 0x1e161e883be8f07 0x18443c3c39f0c19 0x1e2e1cf86a68f13) (w 0x10c3c6c10d0299 0x10e411283de8f1f 0x1cc2f747918876 0x164a3c9c6670c16)) (q (w 0x131e26385938a8e 0x10f23cac17d035d 0x159a3cbc2230452 0xcfc34844a7894e) (w 0x15ba3ccc5e90d5a 0xecc210456f8af2 0x1e762bd84988f37 0x1e7e06780010996))) (q (q (w 0xec2d147a181f2 0x15b23d1c65d0bfe 0x3f40a2456d8b06 0x13541c287468f4b) (w 0x1e9e236864c8e8f 0x7723d4c4590c25 0x65a270c14109c2 0xde43a347ab82ea)) (q (w 0x126c24c80008e8f 0x126e10e820e8933 0x1ac13f827b08da 0x1eb604880af048a) (w 0x9ea3d7c4590891 0xdd224dc27f0936 0x1a43d6409f813e 0xdd404880ae86eb)))))) (q (q (q (q (q (w 0xe143a386810c9a 0xdd61bc84d50e4a 0x13ca26ac2a503f1 0x116424244ab8956) (w 0x1c961d783a289e7 0xfe23a3c1bd0905 0xfe23d6c01b003a 0xfca3d8c0170032)) (q (w 0x1c4428d47b38822 0x1c4622b848a8a37 0x123a3dac10f0299 0x104424547b7836e) (w 0x11ac23683a28f73 0x1eee23884448747 0xc9c3a9c3590ea5 0x1efe17484668f7b))) (q (q (w 0x1c423e0c189091d 0x123a388c44507f6 0x15a42ac47c388ae 0x12440c6848a8ab3) (w 0x4b4098814c8f8b 0x4ac097814c8f8f 0x1f2e078814c8f93 0x5340a880f101dd)) (q (w 0x1f3e00d81508f9b 0xcaa2abc5830aad 0xb9416847d18122 0x1f561fd84908fa7) (w 0x12ac0d047d7836e 0x1f6e1ec84368fb3 0x3160d981d10189 0x14a23eec2eb0921)))) (q (q (q (w 0x15ec28945298af6 0x1f7e22c868e8a27 0xd543f0c2a70735 0x18fc0ab85b28fc7) (w 0x1f9e09a81590fcb 0x121a3f2c6d90fc9 0xff421847e987fa 0x15362bc854c8fd7)) (q (w 0x7e22bcc01504f5 0xd4c19347ed86a6 0x1fc6022827a8fdf 0x10dc21d80f507bd) (w 0x1fd609781d68fe7 0xf9a3f6c3510fd9 0x15641f547118e22 0xa8e15187488fef))) (q (q (w 0x7ac000879d0a0d 0x1d2615881f88a0f 0x122a3cec1810369 0xdfc31942e985d2) (w 0x1fee1bf85c68ff3 0x15aa39bc7370721 0x90c13b456b8a8e 0x1ffe1aa848e8ffb)) (q (w 0x1c2a400c0250b41 0x121c16f82590252 0x15fc04d809d090a 0x160c26141298976) (w 0xb7e381839084b3 0xc7c401c7730b19 0xddc19a8805892e 0x8be1178506900f))))) (q (q (q (q (w 0x4a60e380750251 0x2026194801d064d 0x113e0c4844f08cd 0x112a210c2630841) (w 0x11e2405c3ed033e 0xf9a406c3cf08ae 0x96429b480f87fa 0xb1c15f850684b3)) (q (w 0xc3418581f88a6f 0x54c1e7843c9023 0x1d2615687489027 0x205611a80750645) (w 0x10f421b81310841 0x6240c681ae902f 0x2a426083949033 0x29a260c0270516))) (q (q (w 0xcd4191481b80e6 0x1f2e3e58150903b 0xe422bcc01d0af1 0x2a239fc3210e7e) (w 0x1462263c497098e 0x411c84a309ee 0x15162b58544903f 0x10b22b5c6fd014d)) (q (w 0xa1c1ca48218512 0x209603e856a9047 0x164e24b85930a65 0xb7a413c58d092d) (w 0xcd416f48298692 0x16042c1858c9057 0x12042c6c4970b03 0x143628681ea905b)))) (q (q (q (w 0x125a417c041015d 0x15a62b485918b22 0x14ca418c46b0c59 0x12ac2ca45338a8e) (w 0x17ea419c497034e 0x160424148358172 0x7040d14581892e 0x159e2b48566906f)) (q (w 0xe4a2b4c583104d 0x83c13b45838512 0x98c130839a9073 0x20f606185be9077) (w 0xeea41fc8350b7d 0x14240f5484187a2 0x13c62b484f08a13 0xddc4154569834a))) (q (q (w 0x210e03e81a69057 0xc8a120c2410fdd 0x142c0f547ef80fa 0x142e05c831283d7) (w 0x11e2422c1250819 0x151c29c45438a86 0x211e04a832c8a73 0x16242c585650dc9)) (q (w 0x162631f863b092e 0x122a278c4f10345 0x7c1f846e586b2 0xd8c245484987e6) (w 0x200c190484b88be 0x80c1364803892e 0x1b6e10186da909b 0x15fc427c7830909))))))) (q (q (q (q (q (q (w 0x1d419085350b16 0x14d632185dd0702 0x167a2c5c0270151 0xed42334851804e) (w 0x11961da846488cf 0x108a20fc3b3083d 0xec41ef44238766 0x1efe1da87be87bf)) (q (w 0x402227c3b5089d 0xea41eb41018192 0x11761d6845c87af 0x8e211dc1e10475) (w 0x78411b423983c2 0x40e0648102846f 0x38a0bcc0cb02f1 0xeac20740e3818e))) (q (q (w 0x102e1d5840a881f 0x3fa166c1e30599 0x31c07240ff8192 0x82e0ef820a81cb) (w 0x20721d0c0cd0741 0xdf4393481d86ee 0x5ee065817a90a7 0x1e8240fc1e1103d)) (q (w 0x78411747a18192 0x13061c484c0845f 0x1d5a29bc1e30a6d 0xddc39f475786f2) (w 0x1d3e3a6874e8e7f 0x2250c4a10001 0x127400044a38946 0x624f8000893b)))) (q (q (q (w 0x33a24fc4cb019d 0x133c06744cb899a 0x133e26880ce899b 0x125a067c4d3019d) (w 0x151c25e44978b2a 0x12fe28284be897b 0x12c2268c57b0a1d 0x15ec25b44b18af6)) (q (w 0x134e2bd84d6896f 0x132a26bc57b09b5 0x15cc24e44cb8afa 0x13362b984cc893b) (w 0x149226dc5730a11 0x158c00045058ac6 0x133e2b184ce8003 0x145a257c53d095d))) (q (q (w 0x14f429645098a7a 0x128629e84a08a1f 0x13ba0f5c53d03d5 0x13dc25144ef89ee) (w 0xe9c0f283a08947 0x113e172844e8743 0x13de18282ff03d5 0x9ca28bc1fb04ed)) (q (w 0x147419282f9014a 0x163c2c887730a62 0x8d44264525904e 0x3441ef843c8a5b) (w 0x20da29ec79b0262 0x76c241454780ee 0x209c2538759085e 0x2fc2df45638b22))))) (q (q (q (q (w 0x20122bdc5dd0ae7 0x85c385457d846a 0x20161e9870a8b2b 0x159e36c85670861) (w 0x1fca41bc23d1071 0x2a42fd484d8832 0x9f400c827690ab 0x10f4098879a90af)) (q (w 0x4cc20f4859886e 0x2140d8485b891e 0xaa436c843090bb 0x18c251485f8502) (w 0x1292430c0ab00ca 0x21441374863838a 0x1e7a428c281056e 0x77400280630386))) (q (q (w 0x12a427c80a9014e 0x21963f286fb095a 0xca2433c7e50ea1 0x16342424869857a) (w 0x1164436c78310d7 0xd9419787f90c86 0xd8c418864106a2 0x20fa3fcc63903f2)) (q (w 0x18b2437c32100ea 0x964190487188da 0x21d61fd843a90e7 0x21de00c820f04f9) (w 0x12142a384430641 0x151e41e82ba8887 0x9ac117830505e5 0x15ac054806300ca)))) (q (q (q (w 0xc9437d85330952 0x123a43cc8270ee6 0x1ce4242487b85ca 0x1ce622c833f038e) (w 0x108a43ec1b70ea1 0xfc41fc887f825a 0x1ce441e86d89103 0x7743eb885e907b)) (q (w 0x1b6425684f90aca 0x151c41e86430552 0x18fc3fc85730bba 0x1fe41cd88310c82) (w 0xc2e18585be8a8f 0x151e31c81f90a8e 0x17ec2ee807510f1 0x185431b80b9017e))) (q (q (w 0x9c03a84c68faf 0x2e405f85fb0bba 0x102c0f5855e898f 0x131c2df455f824e) (w 0x18c41cd82b70b3e 0xf5a263c7f90fc2 0x131a441c4cb0aa6 0x18e40fc85470616)) (q (w 0x151e121832a898f 0x221617b80210e41 0x18dc194807110c9 0x219a432c6150c5e) (w 0x129c42f4867838e 0x6dc1fd81dd09fe 0x219c32187ff0916 0x17ec2ee886505ca)))))) (q (q (q (q (q (w 0x2e405f86d90576 0x18e40fc85bf0186 0x1fe41cd863f0ff2 0x20fa15dc4c70c66) (w 0x13fe03886fd0b16 0x17ec37d851f10a1 0x8b42df86310172 0x1f8431884ff0656)) (q (w 0x1fe41cd82b70b3e 0xc2c26386330576 0x1dda15dc63903f2 0xaee15d85bf0172) (w 0xc2e20484070e15 0x131e25185110415 0xcaa27fc85b0915 0x90c44046fd80e2))) (q (q (w 0x1fe60de87508eef 0x110e19f80770885 0x214603a833f0641 0x1d3a42dc18d0921) (w 0x177441e86430f8a 0x984156863f0ae6 0x20c432082bb03e6 0x116419f85348e9f)) (q (w 0xc8229ac5dd08f6 0x209c43c87730676 0x634233485f80ea 0x15ee41e857a831b) (w 0x177439cc1530e71 0xe6c13183690876 0xaec2bd863f055a 0xe6a432c8310c82)))) (q (q (q (w 0x219432183670e9e 0x1dba3a7c6330576 0xf3c380476f80e2 0x1c0622c8413086e) (w 0x636245818d0921 0x11e2432c15303b9 0xdbc0fc43d787ae 0x219e248836f86da)) (q (w 0xba243cc4a50ac1 0x221e0c682e985ce 0x16fa205c55d0815 0xa2c2aec59f017a) (w 0x177437d8735072a 0x87421b4889866e 0x89421c488b8442 0xc0c16f488d8876))) (q (q (w 0xbdc0028272911f 0x117423c4891840a 0xc0c444888e88bb 0xcbc40486329113) (w 0x163c29882f3057a 0x93413648938406 0x2224449489584a2 0x21c431d48898606)) (q (w 0xbdc02c82cc9127 0x2224449489785e6 0x136c29d834e9113 0x136e1448704869f) (w 0x10b421982571089 0x9341f3453b87a2 0x222416f484584ae 0x92419548898606))))) (q (q (q (q (w 0x6cc0c381829127 0x1cc244dc1b51133 0x6ca44ec2230452 0x2286089889f8112) (w 0x9060f982d10481 0xe6c451c30d0b7d 0x18d431c8749114b 0x1c02453c1ef1112)) (q (w 0xaec156874f05f6 0xdca380c8890c6a 0x90438048a98ae6 0x222431a82bb0c82) (w 0x22ae1fd843e8e03 0x1df40ed81530906 0x11e405f83cf0bba 0x11641cd82fb0626))) (q (q (w 0x1bc415d82ad03e6 0x22b641387590b1e 0xd4c31982c50af9 0x1c0431e88ad065e) (w 0x190444486350576 0xcbc1ab886c8e03 0x11644448635114e 0x21b632187010c82)) (q (w 0x7b443688a9114d 0x1c040f788890c6a 0xd5c42747018c86 0x15cc29a484f865e) (w 0x14d616288890c6a 0x1212436c20305e5 0x20c438048a788ea 0x4a619f81288e03)))) (q (q (q (w 0xe6c18980bf0f05 0x22b616883269153 0xff424188a904b6 0x11641a982410c7a) (w 0xaec0f986430c82 0x14d441a831284b7 0x7cc12d86330e9e 0x190c44486350576)) (q (w 0x1c0431f88270eb2 0x213c452425b8c82 0x190c22c88270eb2 0xacc43885888a6b) (w 0x162632085350502 0x18cc444857b0c69 0x222431a825b0b12 0x190c32087010c7e))) (q (q (w 0x177436c877c84b7 0x96a2bdc0bf0186 0xab415d425b9062 0x22aa158c39b0562) (w 0xf6442c4589879e 0x8b419546d983da 0x20d612e88ac8e03 0x213e0f9825b031a)) (q (w 0x167c03a88730b15 0x30c2ee833b0bf6 0xb1405f87d70172 0x18d415d81f30626) (w 0x10640c6433b9112 0x18cc19d874e8b3f 0x222431a82bb109e 0xacc2b3433b8c82)))))))) (q (q (q (q (q (q (q (w 0xac41cd863f0502 0x18d412d818d07f6 0xac619d81ef1112 0xac2159c2d11011) (w 0xcec44486351146 0xcee42f883e8563 0x1cc442483d90e49 0xb1419d45678822)) (q (w 0x222431a86150c6e 0x1bde14686f68677 0xd542ee833b0c65 0x18d412d82b106d6) (w 0x96e41886411112 0xac61af835b03f1 0xfc41fc826310fd 0x133426e81008677))) (q (q (w 0xaf4116871086b7 0xbe21afc3290656 0x10da26ec2c900c6 0x6f40ee44138826) (w 0x105c0e784908e23 0x1f5e0c181ae8e9f 0x20fe24f84d701fd 0x213e2c7856f0889)) (q (w 0xaea42fc1d50921 0x1cc2439c1ef03e6 0xb14436487f8e92 0x104e3a4841290db) (w 0x123a2c9c59310d9 0x97c0fc48898266 0x1bf619786fc9147 0x6ca0c0c1810361)))) (q (q (q (w 0x106c24648a98126 0x145e11685169157 0xc7a221c1c10885 0x14bc39e82f30a2e) (w 0xcec0f988ac8a2f 0xb84376433b8eee 0x840208854915f 0x8f611e88ac9163)) (q (w 0x207c28881e70415 0xc8400580550946 0x79e17a82f3063e 0xcb4038809110a9) (w 0x7ec01082f3057a 0x139a288c27704f6 0x8e20b1c1630996 0xcea273c75f0a26))) (q (q (w 0x2c105433b8486 0x79a105c2f505e6 0xb9c45741e7858a 0x144e2bc832a85cf) (w 0x22c438e48558486 0xcac15e807105e6 0xdc238ec2430dda 0x57c25248af83de)) (q (w 0x22ce44786349163 0xa8245ac24704f5 0x97421b423f847e 0xa7e14f84d48543) (w 0x104444e82e903f1 0x7b40f9830e85d3 0x135612e853c861f 0x1fca150c2a110b1))))) (q (q (q (q (w 0x1cf40f344d589aa 0x79e1c8853f0a5e 0xfb229ec4eb02f1 0x7ac2b8473d81ee) (w 0x22e61818394916f 0x14fc264852f0e39 0xa0431a83950a92 0x18c4459832f10aa)) (q (w 0x18cc181852f84b6 0x1c7631a88b3066a 0xeec24c82190ebd 0x1c42b5806505e2) (w 0x111402f82bd0652 0x8b41f3847d088e 0x15341ca82810a22 0x12a429985570ada))) (q (q (w 0x1bec413858f0a7e 0x21c431d839f095a 0xcbc30a862f0c6e 0xcd431983450682) (w 0x96c31886351166 0x1904321871d0c7a 0x16fa288c6350606 0x177428885fb0162)) (q (w 0x18d432188b30692 0x91c1f845119062 0x15d423c471d8822 0x150e2a1839490ab) (w 0x157245dc1b703b9 0x18fc256853f0e46 0x18c443887250e3a 0xcdc2ee851104b6)))) (q (q (q (w 0x157631986351166 0x141a2cfc1f30b3d 0x112c005820100ae 0x14cc2b682f505e6) (w 0x18ec1cf86fb104e 0x18dc2ae863d10e2 0xcc419986150c5e 0x190416286351166)) (q (w 0x157631a83030c66 0xd7c30ac2810af1 0x14fc2ab856d072a 0x18f41cf84ad104e) (w 0x18bc297855c8c5f 0x1444459832f0c6a 0x18ec12d86310aba 0x18d2288c64110e2))) (q (q (w 0x144641885110606 0x107a297c84d03f1 0x15e43a2455d83e6 0x15162a284328c5f) (w 0xc9231ac2c505e9 0x18de13d822d058a 0x144231dc2c505e5 0x1e0c279463d8ae6)) (q (w 0xbec16285170afe 0x18c428888730546 0x18cc19f863904b6 0x145e31e85dd0c86) (w 0x190c319883d0c7d 0x1c7631e85110bba 0x20ec38e87390875 0x18cc28b839b06e6)))))) (q (q (q (q (q (w 0x18c428888730546 0x18f42ee863904b6 0x14d415d45178c86 0x21cc151853586a6) (w 0x18e412d86310a22 0x15ec189463d8a2e 0x18fc288887303da 0xc4c45282ba8627)) (q (w 0x144443982a30c7a 0x190c31c825b0c62 0x87c3fe88588627 0x21cc15182bb0452) (w 0xd4c11e42298c72 0x144443983130452 0x145c220825b0c62 0x8a429a839a8453))) (q (q (w 0x18c431c88730546 0x8a6288851704b6 0x8a611488310c81 0x144443982a30c6d) (w 0x8f631c825b0c62 0xc4e28888730a15 0x1d405480210479 0x15cc2ee83130bf6)) (q (w 0x14e424b84c90a22 0x87c42b423d8df6 0x144443982a3047a 0x18cc31c825b0c62) (w 0x13bc286423d8c82 0x14e4437431382f2 0x18cc16285110df6 0xdac2ee8641065e)))) (q (q (q (w 0x21cc151823d0736 0x144412d86310c72 0x16fa11ec8310452 0xd541cd862f1022) (w 0x21cc1518229047a 0x96c31885110c72 0x8f6098848c8453 0xc8212dc5450729)) (q (w 0x7442ef450b80ee 0x144619a83370cb6 0x6ca28bc0b30b41 0xb6c3854535821a) (w 0x27404d812304aa 0x9560dd87508247 0x77216dc10f0369 0x71c32d45458376))) (q (q (w 0x15ee07b814c8ae7 0x6d22fdc3d50615 0x55424f462f8226 0x18de03d84a08c63) (w 0xd961b4836503f1 0xe521b4c155019d 0x6d231cc38b06ea 0x18fe0d9863d830e)) (q (w 0x6ca321c65101b9 0xcdc39f471d811a 0x1cfe07983de8e73 0x123a3a2c04304fd) (w 0x11413e478383a6 0xc440f783149063 0xc5645b845c8623 0x522079c0f301dd))))) (q (q (q (q (w 0x4bc21d40e981d2 0x1d41c180a89077 0x21363a98328907b 0x60a437c2a504ed) (w 0x133428a41838312 0x3440b3879090e3 0x2296272814090e7 0x228a459c18703b1)) (q (w 0x228e196832b05c6 0x101424148b7843a 0x46e08d879e917b 0x9ea45fc10d1135) (w 0x1e7a45bc27f116e 0x15b422448c181c2 0x2316272813e9187 0x231e2d480b70b91))) (q (q (w 0x1c42464c1330845 0xd8419548cb82ae 0xb8c1954087810e 0xb42466c84705a2) (w 0x88413e42e385c6 0x2132152c2a510b2 0xd660f7835910f6 0x1242426c021015d)) (q (w 0x8343a1441d883a 0x21ee110820e90b3 0x1cec1ba80b90ff5 0x233e10f820e8ff7) (w 0x23461f9825d07f1 0x234e014802f0b35 0x234c30080250b49 0x2356101827091a7)))) (q (q (q (w 0x1bfa46bc28d0865 0x20a42f948d9805e 0x71c2f448db8da6 0x180403985e491bb) (w 0x1cc2f948df8cba 0xfca470c66b0c1e 0x23240d94415882a 0x125a464c8d107e6)) (q (w 0x128426f47d98fb2 0x1af406e40ff81fe 0x239600a814c91c7 0x6ca473c08f0365) (w 0x23ae08288e991ca 0x23b624682eb08cd 0x9843cd48ef8922 0x1d3a478c439087a))) (q (q (w 0x23b60e7841711da 0x119a3ebc1cf0fad 0x222424547dd8fba 0x21ce20d88729113) (w 0x426084841707e5 0x105e08287c90365 0x1a2a232c7dd08c9 0x17da3e4c28b052e)) (q (w 0x19823eec335066e 0x1d2421e48f3811e 0x198419b85e091eb 0x23e6208843891ef) (w 0x1a7a47dc23504dd 0x1f763ee85e70692 0x16d247ec7df0d19 0x1a7247fc5b708b2))))))) (q (q (q (q (q (q (w 0x80c324490188b2 0x24161cf86529207 0xdca483c263083d 0x1e621b9c1ed03de) (w 0x241c24747998fba 0x1d4c1b84907891a 0xbac1b7825f0e86 0x484128859485d7)) (q (w 0x10bc2418481085a 0x86c001800e86e3 0xc25780ce8007 0xe026804f023a) (w 0x564007c3d1085d 0x13e0e8871c809b 0x86e0f787490db1 0x10b6208885b0f71))) (q (q (w 0xbae24682eb0921 0x12be1c5837505bd 0x1d241cd459585f6 0x1c76208848c8db3) (w 0xc8a3a4c2350c05 0xad40fc485b846a 0x242e04683289213 0x9ea486c0fd07d1)) (q (w 0xf413d490f8486 0x1c342c849118552 0x4cc3c8470d873e 0xc0c2e4491381b2) (w 0x53c00b8148922b 0xa9c15b88d2922f 0xa960f682a49233 0x192248dc03f0f19)))) (q (q (q (w 0x192248ec6570512 0x118c0fc491f805e 0xe8e1d783a29243 0x1d52210c3b30841) (w 0x117c372492388da 0x1fbe1c187ee8dcb 0x21ca31ac37f0c69 0xe0440a487381b2)) (q (w 0x14b61c0852c902b 0x162a428c38310a1 0xe0c393458b8712 0x1c9e1c0886c8707) (w 0x1bea26ec38709b9 0x35c476486d86fa 0x7860f084e691db 0x3fa273c3810b25))) (q (q (w 0x7dc1ac40ff8192 0x164e1c2889086b3 0xc2a41bc1ed106d 0xea42fd430b8756) (w 0x224606388c08bf7 0x2182402c3a91009 0xe2429248c1870e 0x79e1bb81e68a4b)) (q (w 0x160a31dc37f0c75 0xe042be458386f6 0x107e096841e8afb 0x1c2a492c32f0651) (w 0xe7c1de4927824e 0x24ae12188b69253 0x16da1e3c3c701e5 0x1792496c68f0516))))) (q (q (q (q (w 0x1e6a497c5990516 0x654057479b83da 0xec41d984389263 0x1a3c10186c89267) (w 0x34c23680ec926b 0x3ac073879081db 0xf7e3cd83de926f 0x23923cdc01f0935)) (q (w 0xf4436449398036 0x24f601e827c9277 0x14da49fc4d901c5 0xa3434049418402) (w 0x234421149438b52 0xf44363442387e6 0x2516123849a91a3 0xfb24a3c6350d21))) (q (q (w 0x6c0d84949846a 0x253620d84909297 0x22aa4a7c2c50889 0x1b02455c41b08ca) (w 0x1b0606e86bd08b2 0x3724a8c10f07e5 0x5f406e4953875e 0x1b4c22c86d092ab)) (q (w 0x13d626784f492af 0xfaa4acc01d0365 0x92442347018e02 0x25540e681b292b7) (w 0x25760b6814c839b 0x14320e6c1cd0369 0x1574233495f9162 0x7622aec90711de)))) (q (q (q (w 0x132c49f41d982fa 0xf7e1ef88f092c3 0x9ea478c2bd1249 0x258e00b8925803e) (w 0x13ca4b2c17d0ab9 0x1504279458d8b1a 0x80c30045418722 0x17ec182847892cf)) (q (w 0x72c0d849698616 0x1bec28f827292d7 0x25be0e381dc92db 0x25c607b81b71151) (w 0xfd42e983fd0ba1 0x1d6424383fb086e 0x13840ee80f709f6 0xec2cb81c702ae))) (q (q (w 0x9ec2df82210042 0xcbc12287f104ee 0xd440fc83570b72 0xd542eb83530b9a) (w 0x1fec1c385bb06ea 0x17121a9c375072e 0xd4e1a984e1870a 0xe0c2dfc0730bcd)) (q (w 0xe7c34b45cd8152 0x1a0411a86908fe3 0x16fe03e85be92e7 0x19524bac0290d19) (w 0x17624bbc64501fa 0x19224bcc07700fa 0xe0a47dc65511f6 0x372262c141098a)))))) (q (q (q (q (q (w 0x1ac406e497b8d46 0x131601284c492fb 0xe0a462c8c5092d 0x3f4262497f804a) (w 0x2606155843c898b 0x9ca4c1c46b0c89 0x7724c2c203005e 0xeb4067498782b2)) (q (w 0x262e01786809313 0x9bc10182350d85 0x494241498d84e2 0x26461a081ea931f) (w 0x264e1a283410a19 0x208a4cac24907f1 0xd144c848238612 0x265e10c84789323))) (q (q (w 0x7744ccc1b90949 0x23604685469337 0x1e32206c2570819 0x15641f44547806a) (w 0x2676021814c8f1b 0x267e18383090615 0x12b42bf88a705bd 0x208c2528993114f)) (q (w 0x9ea4d0c4ad0a7e 0x133420549a3848a 0x133615b843a8817 0x20da2bdc0210af5) (w 0x3dc0a5429d853a 0x20de1ed88f88297 0x89e11582270879 0x1d4a115c28f12bd)))) (q (q (q (w 0xa8c1cd495f911a 0x1f060c387c0934b 0x1fe24d3c3370ecd 0x1e424c49a982b2) (w 0x1f6607e87d89357 0x123a4d6c02b0941 0x104421d49af88be 0x26ce17d839a9363)) (q (w 0xfe43d8801b116d 0x26de4c88368936b 0x24224dcc16d0875 0x16c0bd42af855e) (w 0x9b20d0c1a50342 0x143411d81ff050e 0xe7c22549098a32 0x26f607389169377))) (q (q (w 0x123a3edc2b50fb5 0x21e420749bf865e 0xf6415a843c90f3 0x9e61168278856b) (w 0x12941278561081d 0x219a2b0c90d07da 0x155c1f648678fb6 0x11e24e0c39f104e)) (q (w 0xe0a10ac3bb042a 0xf740fc49c3805e 0x271e0ed800e938b 0x27262fa84590bed) (w 0x1eba4e5c0290281 0x20ac32549cd858a 0x227e086889e939f 0x26024e8c3030721))))) (q (q (q (q (w 0x12e404049d387b6 0x12841b44081893a 0x77c0f182f88973 0x4ec0a7822893ab) (w 0x275e0a9802101be 0x1f2a0e4c4f50391 0x9439944f58086 0x24bc45c49d982ae)) (q (w 0xd2449688b893b7 0x16ca45cc9d113b6 0x1f263e485a50512 0x1d42428c2c510a1) (w 0xa2c33f49d182a6 0x21ae19a886a93b7 0x277608281650299 0x196a48fc91f0bf9))) (q (q (w 0x5643a849cf939e 0x14e4177832093bf 0x92c015850685df 0xc8c41e82cb05aa) (w 0x1dcc10b84c90642 0x209c3b3849705be 0x1122165c075066e 0xb2a3e1c32f0f86)) (q (w 0x17c435986790c4a 0x70c25246798d9a 0x1bec177856a93c3 0x252c0d742ef85be) (w 0x7740ab85a09297 0x279612f82b893c7 0xda24f3c4990ab5 0xd0c28649e983d6)))) (q (q (q (w 0x1f41774347868e 0xe44143834685df 0x12a439a88610aee 0x27ae109889690c3) (w 0x27b634589b10d11 0x27be1d683a908f1 0x1d440f581b9019d 0x12941a349f1852a)) (q (w 0x27d603d850693e7 0x157a4fbc4a91079 0x1206240848504a6 0x1d9c3b9824b0645) (w 0x25aa2afc333104e 0x264a4b5c0dd12aa 0x1f432249f990c6 0x13160ab84c493f7))) (q (q (w 0x56435b867b0971 0x274e0b789d293fb 0x26b431b80630ad5 0xf744c046378056) (w 0xb1440343dd82de 0x260610183c0900f 0x25224ffc0b70fc9 0xa1c3824a0181fa)) (q (w 0x19ec3854a038602 0x1a62385c6270d6e 0x141a502c6cf066a 0xa1c0708a078582) (w 0x137438682f30462 0x80c181898511aa 0x163c29885910a3a 0xbd44a082f69413))))))))) (q (q (q (q (q (q (q (q (w 0x14341e9845c9283 0x18dc25183310ae2 0x2504031882b05be 0x12b42ba83030056) (w 0xb7a31bc58f0a62 0x18de18186370666 0x1b0a421c0fd1085 0x24ba4a0c6890e4e)) (q (w 0x282e382892d1052 0x283633580fd0d95 0x283e33783830c25 0x284632e802f0bfd) (w 0x372509c57f0fd1 0x80c3624a158d72 0x19ac4e1869a942f 0x17941a4868e9433))) (q (q (w 0xe4419a892c9437 0x14c4442492d872a 0x1c14140858f0dfe 0x1bc416e8314910b) (w 0xf44387829304a2 0xc5638282df0b1e 0x251250ec4111091 0x283c34f4a1f8f62)) (q (w 0x1a3414585b4941f 0xe541448a1a9443 0x3f436743958722 0x1be43584a1b8cde) (w 0x5f450a89550d82 0x16cc47f86f89447 0x44c1fc48ff8e0e 0x284403e867e944b)))) (q (q (q (w 0x284605580a7005e 0x289e33f83370bc9 0x197a11ec23d120d 0x1d432f48f791ee) (w 0x22444624a298bc2 0xd7e1cf835e9457 0x12b429f839511b5 0x17cc165869a872b)) (q (w 0x19ec31386b70da2 0x28b61fe882c91b7 0x1c3a397c72f0281 0x25d42da4a2f88b2) (w 0x2626063898892eb 0x235210dc1f10435 0xdf440d48d5870a 0x104e0fa841286fb))) (q (q (w 0x208a1c2c3851309 0x24cc3c8482386f6 0x22ae06b88aa8f23 0x102a41fc0c9107d) (w 0xeac206440b8756 0x21e61d58878881b 0x23621bfc37f1319 0xe044b643898712)) (q (w 0xde61bc88b891b3 0xb2a001c0c90005 0xe0442d42cb86ee 0xdde1bb886a8703) (w 0x23321bdc37b1211 0x23f437c485b8032 0x23fa435c68b0d0e 0x18ec33e48b9852e))))) (q (q (q (q (w 0x3c34d48ff83be 0x25b609680dc9213 0x248239cc0770e71 0x36c3a9848f0b3e) (w 0x10cc28d88d4930b 0x259e4b3860a931b 0x28c632f833f0bc1 0x3b60c380ed032d)) (q (w 0x1aac35687990b19 0x242e15e890a9467 0x18d451ac2030d2d 0xff40074a3785ee) (w 0x28ee18186609473 0x1c3229ec0010a79 0x28f636786c9126a 0x421efc3df0f21))) (q (q (w 0x28f436a4011844e 0x120c19f89c8844f 0x24062418901090e 0x17824e4c0431289) (w 0x28f633786611052 0xdc21efc91307bd 0x1cc0d1430b8616 0x2426484869686e3)) (q (w 0x1aa2489c30312f5 0x22e4382497b8606 0x19b245cc58f0de2 0x19bc3358667145e) (w 0x28fe0db89de945f 0xe5604485790729 0x1f4209fc159027d 0x64c0da47d1848a)))) (q (q (q (w 0x6cc01b89249483 0xa040db886b072a 0x277c45c84db0aea 0xe5611484ad0e0a) (w 0x264443183690ea1 0xf4c492c2df1326 0x12b42ba8a4388f2 0x1adc36986c512ae)) (q (w 0x8a41ca86270cf6 0x1d440db81ac872b 0x13d44ee81531446 0xd4435878f0af2) (w 0x22e426d85750502 0x13d608684ad0e0a 0xe52435c7ad1191 0x242c42744f589ea))) (q (q (w 0xe7c19785f30d36 0x1b2c16f88291056 0x43443548b98d8a 0x255c36888b910d7) (w 0x1c941ca84f50da6 0x120a1cac46b0606 0x6f43fc84590856 0x1d4227ac6c90d8e)) (q (w 0x143406788b10372 0x1b7c38782dd03d6 0x27bc27a83d10dba 0x15fc2a6828f0526) (w 0x163c38282df0aea 0x13d61ca8a2f095a 0x120c40281250ea1 0x15fc1a2834108f2)))))) (q (q (q (q (q (w 0x189c256858d0aea 0x1b444ab86c50cf6 0x28bc27a86d3037a 0xe562358303072a) (w 0x13d60d981cf12d5 0x13d627a810b12d5 0x124a45cc2450d0d 0x6dc464c04d07f6)) (q (w 0x1d442b28457065e 0x564256870f05be 0x1a5c16586c69217 0x19dc357860b0bde) (w 0x5c06242cb8c46 0x2592062c0af0066 0x6cc0d881130216 0x28fc1ca846b0217))) (q (q (w 0xcbc46449658452 0x1c3c16f856508ae 0xb2c51f8229095a 0x23c044809508d6) (w 0xc0c4b283950452 0x42a4b2c5d31193 0x11ac1ca89ff10fa 0x236c0e8810a90fb)) (q (w 0x25ae0178a088217 0x92412286cb0d16 0x1adc33d8627119a 0x21f4307810b0da2) (w 0xe54114896508d6 0x236a085c8c90d8a 0x22404a860f08d6 0x23240858229011e)))) (q (q (q (w 0x182c41286968217 0xdc45a487d8cce 0x1b7c1d58926916b 0x1534026828f0dba) (w 0x163c4ef85650e5a 0xc241e88159095a 0x2326114890b060e 0x1dfc38380bd0b9d)) (q (w 0x232418189df0e0a 0x1c1e114810b072a 0x2cc2d987e713e1 0xb7c128871b0662) (w 0x1adc33d86270e0a 0x9542f948c98d36 0x19ac2e989ff0162 0x6e44fe8a2a91b7))) (q (q (w 0x283442181a500ae 0x1adc33d86270d96 0x19ac03e84970956 0x174c05e871a9217) (w 0x242c45a82810ece 0x25fc345802b0b66 0x1a6c50c882510a6 0x1bec254866b0452)) (q (w 0x5141dc8272924f 0x283434583ed005e 0x8b412482450d96 0x95409c85688773) (w 0x25962f980a90376 0xee4195836111c2 0x155c46d860f124e 0x209c254851f09ca))))) (q (q (q (q (w 0x19ac11486fb092e 0x1c1c362810b072a 0xc244f482548773 0x20c46485f3060e) (w 0x157c35b867b0c4e 0x15da464c0710d36 0x242c45a82810606 0x25fc015868b0b66)) (q (w 0x183c2b580a91432 0x19ac114869b1192 0x12a4256853f00e2 0x183a2bbc6c50df6) (w 0x15dc048808b12ca 0x19ac11486fb0952 0x42c38383b900e2 0xee638d888e8217))) (q (q (w 0x1a1a2bbc0b70ba5 0x18d40fd83151062 0xa044f789d505ee 0x1c1426d85750a66) (w 0xbd2383c4ad0df6 0x14cc19785c710d2 0x11ec37d82df0e0e 0x2bc0308069122a)) (q (w 0x42c1ca838b007e 0x136c51382de8e0f 0xa4c458834690d3 0x27bc30d86710bca) (w 0x15d426d870505be 0x54c3c78303095a 0x6cc0db81d10ea2 0x12c43af4671821a)))) (q (q (q (w 0x1c8c01882930662 0x14fc26d870505be 0x9542f744b1895a 0x53406f81530f0a) (w 0x9f400f81fb02a2 0x21a447b804304f6 0xb7c2c7854d0716 0x3a391c7050502)) (q (w 0x22c42528751024e 0x1b7c38782dd0a1a 0x15342b283d10dba 0x12b42ba89ef0b1e) (w 0x12c4002887c90d3 0x199c30586970706 0xa3c14988690cee 0x15d438282df13de))) (q (q (w 0xc0c37d84a9095a 0x21a445c832a8963 0xb7c1478293065e 0x12c418184db0e0a) (w 0x2652338c671026a 0x1c1c338487d8222 0x1c8a338c10b072a 0x23c04180910606)) (q (w 0xa3c14988688e0f 0x1c8e181870505be 0xa0414485790d0d 0x1a5c19b876710d3) (w 0x22404a87230bde 0x57c4f985ee9163 0x12c43b3872d0116 0x1abc33b8623095a))))))) (q (q (q (q (q (q (w 0x21a438283090e46 0x4d438388b10e46 0xca2258c6710216 0x20c4345467186c2) (w 0x1c140fd82030502 0x14cc030897b05ee 0xe2c01f86fb015e 0x1c1e258810b0d8a)) (q (w 0x269c25d804b0139 0x16cc0dd84ad04aa 0x1a6c38d85d3016e 0x20c048866b0be6) (w 0x12c43838071011e 0x1d440a989168097 0x6cc27a81b701ce 0xa5401844bb821a))) (q (q (w 0x127428684b31406 0xc600280630946 0x16ca024c04913e1 0xcc42e98049017a) (w 0x19ec31382df0e0a 0xee4024c3030d6e 0x1a6c03e88530abe 0x12ec33586fb0952)) (q (w 0x15c24c44b38d72 0x2a4278875f000a 0x23840dd837d0686 0x1adc33d86270be6) (w 0x19ac37d84a90c1e 0xdf405e85d286fb 0x91434587c91046 0x1c1419782510656)))) (q (q (q (w 0x25ec256853f05be 0x1ae41c584bb0966 0x12c08583950c1e 0x2541dc410b8962) (w 0xdf608584b10112 0x157c254804910a5 0x1a6c04b866b0df6 0x1e7a024c0710c1e)) (q (w 0x13c42b480570232 0x22c2f981bb04aa 0x12a405480050092 0xdf433586fb0ad6) (w 0x183c35b867b0c4e 0x42c03884b10096 0x33c00284a08093 0x18ec02087208097))) (q (q (w 0x139c29982810bca 0x17d418186fb0e0a 0x171a04bc3370bde 0x42e02080af00d2) (w 0x1842d380b70189 0x42c33f8a370516 0xc0c37d87050a66 0x223c3ee80970d3a)) (q (w 0x1752062c38b08d6 0xa0413e81fb0c76 0x24542c787050a62 0x42e1c580410162) (w 0x119c00982ed0141 0x123c0d981b10312 0xb7c496832f03a2 0x312009c4ad0a7e))))) (q (q (q (q (w 0x2cc009846b0216 0x11ac06280b1122a 0x31405885c70716 0x3160fd88568143) (w 0x1c1429982810c76 0xc0c27386010df6 0x28430586030c22 0x3142f240a188d6)) (q (w 0x176c2fa896b0c76 0xcdc47f89ef0502 0xb7c29986f10e0a 0x163c16586790606) (w 0x762062c0a30df6 0x1ecc0da81b3082a 0x314114410b8226 0x1f742f684ba818b))) (q (q (w 0x42c062888f066e 0x112a062c46b0e4a 0x128c0ecc0cb019a 0x19403182010a1a) (w 0xb2e16286350c76 0x3dc176c3fb07d5 0x2a40d98491063a 0x18a4366863703a2)) (q (w 0x14cc25482cb0daa 0x20ac41385570ade 0xcbc2c786f113de 0x1cd41c883330662) (w 0x84c283437d8df6 0x18d431d806500c6 0x14cc1be86230d8e 0x163c37889ef0e0a)))) (q (q (q (w 0x1cd41c883330662 0x1bec29988ff0df6 0x12ea1bec2290606 0x12ea1cac6d50d7a) (w 0xe5416586c90d62 0x23fc4f783310666 0x1bec29982df1056 0xc0c2c7856f0de2)) (q (w 0x175a1bec46b06fa 0xc0c4158013017a 0xdf408987b3143e 0x1c940508049018a) (w 0x8441a3401388d6 0x194031820f0946 0x25ac33f888510ae 0x1a7c14084bb0452))) (q (q (w 0x1a6441482df0e0a 0x1c94024810b0bce 0x1a5430e86930ce6 0x284235869d0d2e) (w 0x21da062c0130606 0x9413d829b0422 0x20429380a90042 0x221403280630946)) (q (w 0x19cc212896b0cfe 0x1bec254861d0d26 0x1a5c1cf82df108a 0xa0441385570d32) (w 0xc4a040c3030e0a 0x111c22283d300be 0x1a7c1a0845908f2 0x211404086330976)))))) (q (q (q (q (q (w 0xb7c2ba856f0aae 0x12b41cf858f104e 0x1a4c33981990d32 0x20618186970d2a) (w 0x6dc34f84590b01 0xfcc45087b307f6 0x31404c80810226 0x11ac39280130d3a)) (q (w 0x2572009c0a10092 0x1e644474081806a 0xb144dd40a18716 0x84c4f48750818b) (w 0x1164521410b836e 0x1712189c58f0de2 0xb2c2f286010162 0x2c4305437d8e4e))) (q (q (w 0x17bc34385cf1386 0x7ec42b837d0cce 0x18dc1c1437d8c76 0x17d42ea80b10c22) (w 0xdf4363866d0c52 0x14cc47f856f0952 0xa0419983370662 0x1bc44f786fb0e0a)) (q (w 0x8a418182df0b1e 0xb2c300437d8026 0x270c30543958e4e 0xc742b443b98d0e) (w 0x24341f68879024e 0x281431586c9073e 0x155c3378a1b0daa 0xb7c199882b104e)))) (q (q (q (w 0x8241098536882b 0x18d417b82f50c52 0x1dd2104c6350d8e 0x1844386839503f6) (w 0xc41c144b18c1a 0xb2c33686290967 0x15bc37d85330952 0xb7c19983310b1e)) (q (w 0x10c4b181508977 0x1844258839501be 0x1bec29981350976 0xccc198858f0ade) (w 0x199a258c28105be 0x12c430586230966 0x27bc10480610ed2 0x1bc4198833311fe))) (q (q (w 0xb7c38284a90a66 0xc0c09a86fb0b1e 0x24b2258c37d0026 0x20418189c90e06) (w 0xdf425881110f66 0x18621bec0490e4a 0x12c606480cb1066 0xdf2259c1570e51)) (q (w 0x2034398437d88d6 0x1bc419782810f72 0x16062c782df0e0a 0xe5430889c30d19) (w 0x174425985968b67 0xee62d983b88967 0x6140c481870929 0x9dc101867e830b))))) (q (q (q (q (w 0x10dc1e7887b0776 0xfa411683fb0d2e 0xa0407e839f1382 0x1c1434c854d0aae) (w 0x1a7c2c0858f104e 0x187434986730626 0xc0c34e865f0d2e 0x120c0928804830f)) (q (w 0x11640de87f908f2 0x12b42bf85750682 0x62638282df04a2 0xef414a81eb1311) (w 0x3ec04088050b4e 0xfec16083e901ee 0x5d40c2844b088e 0x153430e86930ce6))) (q (q (w 0x209c2ab858f0ade 0x61634e839f0cbe 0x28dc30188850cfd 0x1bec299806100d2) (w 0x80c42b867e877b 0x65c06f870d03f6 0x1a642e38185077a 0xa040c4869f0b02)) (q (w 0xb7c382832f04a2 0x197c34b861d0ce6 0x61c11483030d3a 0x39c0a441858092) (w 0xdf40c2418782d6 0x143c4f540138026 0x1fe41a08369124a 0x14cc181870505be)))) (q (q (q (w 0x84c1df41898df6 0x4e2358012832f 0xdf6454801f1199 0x23f433e86291341) (w 0x18a449243bd88b2 0x11e422482190cfa 0x163c2b78705077a 0x1d440aa857513de)) (q (w 0x24d417943bd895a 0x6dc0ba83bd077f 0x91400f81b3036a 0xcac15e86fb0a66) (w 0x8a416f832f0652 0x7c4e8814c877b 0x120a224c8cd0032 0x112224ac4790b12))) (q (q (w 0xef4224c535036e 0x90c1df43bd8026 0x14cc194832b057a 0xefe16f86fb065e) (w 0xbd21dec3030779 0x1626057850f80c2 0xe7c252837b13d9 0xdee22580cd03ca)) (q (w 0xdec30883850d19 0x17bc017886086f7 0x188c33b86870c16 0x6d40ba858906f6) (w 0xc5c00c8245003e 0xb4c11685330a3e 0x7c02782bd05a2 0x6dc3a8815302aa)))))))) (q (q (q (q (q (q (q (w 0xcac4f7801f0366 0xa042ba856f0652 0x1bec2c7832f04a2 0x109416f8705095a) (w 0x12400983bd0452 0x12244af404f8606 0x1124027437b9266 0x32c189404f8026)) (q (w 0x270436740cb8f5e 0x1c421c2c0cb1436 0x188c33386c9136e 0x1b543148188877b) (w 0x84c1de83850cda 0x1c1416f82f303be 0x15bc37d853309f2 0x12b42ba89ef0b1e))) (q (q (w 0xca419582bd045a 0x8a418b82df065e 0x1a320c4c013009e 0x84c1de82030196) (w 0x90c179893503be 0x27bc194832b057a 0x15d4299856f065e 0x163c16f870509f2)) (q (w 0x62411484ad0df6 0x32e1818013009e 0x218c252898f0ea1 0x213c06681e51326) (w 0x27bc1948219057a 0x15d42bf832f08f2 0x116425682df0e0a 0x37c0cb89908313)))) (q (q (q (w 0x3dc07d8149019e 0x11f4239822d07d6 0xcbc14084950656 0x15d42bf854d0aae) (w 0x209c16f870502a6 0x6f43fc84ad0b1e 0x1aec33e86290d9a 0x65e0c4866d0d8e)) (q (w 0xfb41f380fb10f1 0xcbc128832b045a 0xb7c382839f0aae 0x1b5433786cf104e) (w 0x10940cb86c90c56 0x90c05e8a20832f 0xcbc2fa832b0baa 0x62416f87051052))) (q (q (w 0x32c0cb83bf032e 0xc0c0248013009e 0xd3c04c81d68197 0x123c169841b01da) (w 0x11ec3e982d10916 0xbcc0ef8213065e 0x143c15e8251062e 0x27bc1978329057a)) (q (w 0x15d400982df0e0a 0x32c37d8533095a 0x13e181804f0092 0x80c1af82450d11) (w 0xb4c3af40ed8656 0x182c03182d10932 0xbcc00581df0c46 0x1a320c4c2bd05ea))))) (q (q (q (q (w 0x62410180ed048a 0xbcc03082130ed2 0xca419582bd05ea 0x155c197825113de) (w 0x1c142ba85330ade 0x163c413858105be 0x32c18184ad0df6 0x11ac0098049009e)) (q (w 0x4c04480a08027 0x1a74189869e809f 0x10544f786730d2e 0x12c418184ad0aea) (w 0x124212804f0452 0x282a027c01300e2 0x6c04480810936 0x13c009801d002a))) (q (q (w 0x89a050c3030092 0x2840c2849b1056 0x540a880df003a 0xc0c009801b009e) (w 0x286c41485f0809f 0x28f43bd856901fa 0x185450540a18716 0x28411480810e0a)) (q (w 0x254038801b0116 0x4c024804f0606 0x1c943d68012809f 0x4640bd404f809e) (w 0x17bc16585d88103 0xcc419b88ff0bea 0x145411b83ec8143 0xc424e87a1005e)))) (q (q (q (w 0x2a41a1806500c6 0x180c2f3839f0ad6 0x187434b869d0d32 0x14cc25480a10ce6) (w 0x155c2c7856f0df6 0xb7c3828251104e 0x224256857513de 0x1eb40098071011e)) (q (w 0x25418187250026 0x25c0c240318026 0x4c04182df0062 0xc9411a86868107) (w 0x25e1628941072a 0x184433683b90975 0x23fc24d80970d8e 0x1c40c282090662))) (q (q (w 0x12a40098015003a 0x15bc37d85390a66 0xb7c38282510b1e 0x20c256857513de) (w 0x169a041c3030062 0x2874041409793b6 0x20e024804f0e4a 0xbcc24781df0215)) (q (w 0x22b415e87d305a6 0x1c4258801d064e 0x94437d8533065e 0x15d44f782df0e0a) (w 0x1cfc48b40a1895a 0x6dc3a88153087a 0x20240f782e5091e 0xa0405082290566)))))) (q (q (q (q (q (w 0x4c16f8705065e 0xc402780830092 0x7400a849a8027 0x11ac18180128063) (w 0x13e1cf89488027 0x281a041c2ab04f9 0x2e427040a18592 0x2fc2dd40cb86ea)) (q (w 0x42e08681b481db 0xb420c2c0951199 0xdd4196832b06a2 0x11ac39d82450062) (w 0x7cc41a41898e96 0x8263e88188832f 0x8240c480b906a5 0x32c0c4420986ea))) (q (q (w 0xa82065c7fb0412 0x10da0c4c4d50762 0x144a104c3b10766 0x11b40654227848a) (w 0x32c1c385fc8197 0xcbc0e384868543 0xb4605c85c08597 0x32e15080cb06ea)) (q (w 0x2ba150c8110b81 0x24444942df80d6 0x168437b86568627 0x4343e643278c92) (w 0x18042be860c8687 0x32c3fc43538c06 0xdd606588a686bf 0x1a6a1c2c0cb0ecd)))) (q (q (q (w 0x12b21c3c67f0512 0x104444643958196 0xef605885c88773 0x183a1dfc1ed115d) (w 0xe421f5c6010512 0x32c3a843918196 0x112606589de882b 0x200a24ac0cb0b1d)) (q (w 0x1d2430644ad8196 0x104417587f28963 0x6c38c44bb8ec2 0x32c05341818302) (w 0x2ae06580aa814f 0x2a2179c0cb05e5 0x32c05640a98196 0xc8e0658322815b))) (q (q (w 0xc7a190c0cb0641 0x32c1c9431f8196 0xe3e065838e8727 0xbe217bc0cb05ed) (w 0x32c17a42f98196 0xc96065832485eb 0x9ba26ac0cb0e59 0x32c138426f8196)) (q (w 0x9b6065826c84e3 0x1cca139c0cb04e5 0x32c37f44e18196 0x144e065877c8a1f) (w 0x206a2c0c0cb0e6d 0x32c2b145898196 0x125e06584968ac7 0x1bea2c7c0cb104d))))) (q (q (q (q (w 0x32c2c845b38196 0x185606588968b23 0x110a2b5c0cb0ad5 0x32c44a44438196) (w 0x8a606582288c67 0x1c12105c0cb0415 0x32c28546378196 0x19ce065870c8a17)) (q (w 0x150a33cc0cb109d 0x32c12a45438196 0x19ee065870e84ab 0x20b2358c0cb11f5) (w 0x32c2e646fb8196 0x1636065858c8b9b 0x1f62278c0cb09e1 0x32c4d446ff8196))) (q (q (w 0x1c1606589a68e07 0x2312383c0cb1381 0x32c177470d8196 0x1c3e06589d685df) (w 0x15a22afc0cb0abd 0x32c4ec45698196 0xc5606583148e43 0x28b2391c0cb0e5d)) (q (w 0x32c51947278196 0x1cbe0658a108e5b 0x150212dc0cb04b5 0x32c00945418196) (w 0x12606580488027 0x1c4a26dc0cb09b5 0x32c41247138196 0x1cce4fb85b28197)))) (q (q (q (w 0x175239bc5390b65 0x21dc41c473b8186 0x1d260a682288e7f 0xbda3a5c0210052) (w 0x3cc0a447518a66 0x1d8601380aa81e7 0x1cc2a286e90151 0x1da605e85f48ecf)) (q (w 0x15941c982570861 0xe4a3bac28f0a7e 0x5ca3bec2830666 0x5842da405180a2) (w 0x1e6603980a882e7 0x50402a80090235 0x139405580a90286 0x106c41d411b8992))) (q (q (w 0x140c08d81dc8fb3 0x1f7626484968237 0x163a317c08f0c5d 0x54c20a47f98eb2) (w 0x200e0db84148ff7 0x1ff2406c1c7130d 0x1b9a10fc223043e 0x484252415b82b6)) (q (w 0x1dac0c9862e8243 0x1f2c20b80dc8447 0xb1425646e7821a 0x104c1ed852e895b) (w 0x104e0f681f3055a 0x18ea3fec9c510fd 0xb14192481b8a66 0x209e0b58228904b))))))) (q (q (q (q (q (q (w 0x1e6a414c9e7081d 0x1e6a416c1150086 0x216442b4833802e 0x20ee05c85d2906b) (w 0x2092077c0ef0291 0x2394114484f845a 0x21660a8822890a7 0x103a430c22110ad)) (q (w 0x3ec414440f8ab6 0x61600f81849053 0x167a434c3550565 0x11b432b487786ce) (w 0x221638a822890ff 0x159e3a183970acd 0x217a08ac1850229 0xa0413741858836))) (q (q (w 0x23c27a485f8736 0x223601280a889eb 0xbe2447c2c50641 0x1044d14893858a) (w 0xbae20882ea912b 0xeea44bc4a70b21 0x30c2e248a18402 0x22be0b08430914f)) (q (w 0x1cae2c884a70e55 0x120a458c53305f1 0x1f0c1a948b58ff2 0x18442c782c50ada) (w 0x16cc25480a886a7 0x230c2c747c3805e 0xce44fa83249173 0x8140fe8773067a)))) (q (q (q (w 0x8d4292858f0afa 0xeb41d3867883fb 0x32406683ec840b 0x8140ef81fc8673) (w 0x155c19c82c50a4a 0xbe20fec2350b1e 0x2b619280ad04d6 0x10ea102c51d0b21)) (q (w 0x1fdc2c843398556 0x1fde19a83908a4b 0x10f2374c6e9014d 0x15642c843db87b6) (w 0x23161fe88b49187 0x1702464c2970725 0x206424648cd8186 0xf3413f48198396))) (q (q (w 0x23de0ab841491b7 0x15d2046c2b10119 0x8d429242b1872a 0x23ee11a83248a4b) (w 0x192c3248655058a 0x23fe28985de91fb 0x141a485c1b70ff5 0x157c285805905aa)) (q (w 0x12a405480050a72 0x85c039856b0b66 0x1e7a285c385095e 0x2a40d2800501f6) (w 0x1d042d984a90ad6 0xc0428641a58b1e 0x814296479f85fa 0x22fc23487cc8a5b))))) (q (q (q (q (w 0x2496022808f021a 0xe12493c0b10b81 0xf340a8492d8692 0x7c499c0450f9a) (w 0x2506022827d04f6 0x193449183370ead 0x192c05880b90bbe 0x228c030806b105a)) (q (w 0x9d400d882f020e 0x19440fd821d1266 0x41e49289410502 0x41c10ec01f04fd) (w 0x248c39c4275808a 0x2e416285df0c9a 0x914035864b0162 0x11a432c801d105e))) (q (q (w 0x41c13f82750f9a 0x41e4928645008a 0x10d43e387cb00a1 0x5443e683cb07e6) (w 0x114499875d1062 0x1460838111020e 0x41e03b81bb0ad1 0x105213ac0f70ad1)) (q (w 0x16ca1f9c1bb02c2 0x1d4610187398ea2 0x1d52237c44108dd 0x1934145863705a2) (w 0x146028864905a2 0x16843abc0b70b81 0x1cdc1c0405180a2 0x1d7622c86fa8e6f)))) (q (q (q (w 0x127a3b6c4110ed9 0xbca3e6c1dd02ba 0x8f447445378a6e 0xe7c2b7844708ae) (w 0x741fc86cb092a 0x1c640ba86d10e4a 0x14d407586c5035e 0x73c50a423d821a)) (q (w 0x8f6073823d0396 0x19cc2b582f10cf1 0x6ac21186cb073e 0x1dac307810b00e2) (w 0x11ac1d186d112ae 0x39c06f86b912aa 0x3ae07586c5047a 0x3ac095812f11c9))) (q (q (w 0x8f60c881b4825f 0x3ae075812b025e 0x6440d7412b8a6a 0x1d92082c0eb020a) (w 0x39c35c810512aa 0x14d2075c12b01d6 0x52400a81531006 0x3ae08680eb02a2)) (q (w 0x772082c08f0215 0x6dc47281530dd2 0x4140da80710c1e 0x183a082c0eb00c2) (w 0x840a9803f09c2 0x4140c781510292 0x4160758061036e 0x3ac0828193035d)))))) (q (q (q (q (q (w 0x230c1f640eb821a 0x42e31d864a820b 0x2262095c2570815 0x1082097c62f0226) (w 0x163a0c9c1330912 0x8a2178c4470ada 0x11643a3442182ce 0x34420d87908847)) (q (w 0x3a60b580e889c3 0xfe2374c7dd0705 0x4aa38cc2470222 0x30c2da4747824a) (w 0x20b612189b48ecb 0x3d64d880f50e61 0x43c0a680f10e29 0x1c56468843281e3))) (q (q (w 0x239a398c1d110b9 0xbc139485d8226 0x1bf611686fc9133 0x125a0b3c16701b9) (w 0x31434348a3914a 0x230e33f868d0d12 0xbd23c5c78b0d49 0x125429884af11e2)) (q (w 0x1fae0ac87ea85eb 0x1072449c2031125 0x10ca20ec367039e 0x1f9420a4897912e) (w 0x1f244a186a891a3 0x182c3c482f08f93 0x1e6430942f18c22 0x1e623c4c66f0bee)))) (q (q (q (w 0x9c23eec0210fba 0x4443bc48e7851a 0xc2478c0451392 0x37200dc01b0ef2) (w 0xa9c1044779937a 0x6ae0d588e49247 0x1b623ebc0d70fad 0x167a3cbc1f90f2e)) (q (w 0xc0c1c8435d86ba 0x23961d9896c8b3f 0x65a112c22510c1 0x82440b419784c6) (w 0x1fce10487f2902f 0x1ff2397c0a30e5d 0x7d420947fd81aa 0xd6e064835a8827))) (q (q (w 0x6a430c3a91105 0x23c1be401b802a 0x1b9e04786e686fb 0x20a2050c1e30141) (w 0x25442d48298192 0x1b9e01f86e690b7 0x940ab86ef0151 0x21860aa88608ddf)) (q (w 0x1e120dfc1bf1179 0x28d413848838e1e 0x165a102c20506fe 0xdfe20a827182ae) (w 0x3c245ec1570b51 0x96405449258f62 0x74444f42598642 0x227e03e88fa8643))))) (q (q (q (q (w 0x17362e68a290151 0x15a2285c3370a15 0x5842cd48fb92f2 0x262c30249338c1e) (w 0x250e19a868e9283 0x255e307802f0d15 0x1dec2f081c70cdd 0x1e0e23087828ef7)) (q (w 0x59a4a1c9430cfd 0x80c179416782d6 0xcac171832c92bb 0x82c268855085c7) (w 0xfc447283f88aa3 0x257e153896291cb 0x194a4b2ca170d15 0x264a481c2f31206))) (q (q (w 0x25ae1c88639050e 0x48a4b6c11906b5 0x10642484123842e 0x10524bdc36f03f2) (w 0x1634308497f9266 0x1d0c3098469065e 0x1d0c30981c70c12 0x262630483650bb2)) (q (w 0xd942ec82cb0c25 0x1d0c4c487f307f6 0xb2e3fc83970c12 0x9ba1b2c3d11319) (w 0xe7c4204397846a 0x540d947f98406 0x1d44bc85e09313 0xdac2f687429317)))) (q (q (q (w 0x16fc4c5865e931b 0x262e0dd85e48b7f 0x12a4324858b0b41 0x55c12a498f8b66) (w 0x268607e8568932b 0x1ff6208884b0ff9 0x16d2425c9fb0c95 0x20da4d3c6d10dee)) (q (w 0x30c2e949a982d6 0x17cc0178732936b 0x13fa399c60f0d36 0x119e0f681ef08ce) (w 0x22ba27fc9870cad 0x113c40448af851a 0x73c248812d035e 0x314362444f9112))) (q (q (w 0x261e368869b0d96 0x261c4dbc1590861 0x12542c8856f094e 0x1074475846d0576) (w 0x6bc0ba813107f6 0x106c3a78467025a 0xe6c14081cf0922 0x113c06b88890f7e)) (q (w 0x4b401881b28263 0x35c477846d039e 0x35c47742bb839e 0x20f42f840d7839e) (w 0x1dcc1a98381005e 0x24242d984a90b1e 0x8a4253873302b2 0x5d419787c70b22)))))))))) (q (q (q (q (q (w 0x6cc00a8071035e 0x35c1fd812d09ea 0xdac1aa88ed0576 0x34406c81cf0262) (w 0x1a643fc869681a3 0x19fc256868c86a7 0x4b40d9807101a2 0xd5419781cf01ae)) (q (w 0x22e2068c2bb0262 0x35e16284ad0ede 0x73c455846d01a1 0x14c0bd40d188d6) (w 0x12fc04e809b023a 0x24bc19b809680a7 0x26ba04bc4af0c6e 0xe7c333409b86da))) (q (q (w 0x241432a409d8cd2 0x4c61818636823b 0x5ee173821f03f1 0x9ca10fc579105d) (w 0x3d40b842bb8a3e 0x2fc2cb42e79362 0x107649b814e86db 0x113e162807d0649)) (q (w 0x93c0938871046d 0x9408d42378756 0x19f430885b508cf 0x119e0ab8466897f) (w 0x17ba27ac2810261 0x1aea34bc6c9038e 0xeb41d38693129e 0x169c4e685b68d33)))) (q (q (q (w 0x1dbe05f85ee8e67 0x28e436647c78b9e 0x16c2438c6c70daa 0x18322d8c5af018a) (w 0x22263058603018a 0x125a2d8c5b10b4d 0x10c1a148eb88ce 0x97c131843e8687)) (q (w 0x564395863684bf 0x12bc23a837684c7 0x24260618598920b 0x1d72185c4770615) (w 0xe5429f838f084e 0x109c4318482871f 0x10c2213c5db0bd6 0x109c2fd84830242))) (q (q (w 0x17ac23c83d51326 0xd0422c85e30bb6 0xe542bf85750aca 0x484184830a8243) (w 0x17ac1ca85650afe 0xd0422c85e30bb6 0x15fc18541218bd2 0x176c2f583950aca)) (q (w 0xc24213c4590bc6 0x2152218c5e9060e 0x4842188395071e 0x19e2090c4590bd2) (w 0x12942a583a10582 0x17ac3ae84090bf6 0x116439385e30bb6 0xac422c867b08f2))))) (q (q (w 0x85c0ed84328563 0x25442ee438f87aa 0x17642cc84670ef6 0x19e41ce80b90186) (w 0xe3c21382d50b72 0x16343ae856507f6 0x17c41588395092e 0x178c2ed85eb0e4e)) (w 0xac6090845908f6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(1,5517063027102662613042349071278094),(7,1657386792527913008),(8,1085464278495002761),(9,15436537953),(13,113811735830683),(24,15436734619),(36,131956831871073),(37,30225580658760535874093071),(38,1657386792527913007),(39,109412029908202684592807978),(40,12215247007),(41,8782565638936670321791146806976538),(64,4206308036809350012946),(65,1085481322938507406),(67,1139531115805270173),(70,71032804604059206840443037),(75,8043708243432174264408),(77,1139544310683238557),(78,8634112156672665083962),(79,9298167940976408625341),(80,34760307036575886028849158),(83,157232243359766),(84,157232243359758),(85,157232243326990),(86,7018560560291902945999783310082070),(98,13651108587333000847410),(101,50031738740758),(103,222108060057634),(104,1139534413333717165),(107,6936818008624502374491),(113,161631296610310),(114,161635054706694),(116,1085494515534741673),(117,1080966727188471920),(118,123705662611486),(119,8486322025807343861928),(120,1058448728514699406),(121,8597218666330316988586),(122,1139543212648169641),(127,19949416053143706691321862),(128,1342130966160048171),(129,1342130966965354539),(130,58830449360938),(131,50031738830877),(132,1139539913509036205),(133,12618554831199376441414),(138,8929278094396429271211),(141,1072086299601816100144589037582),(142,1053968768856645731),(144,8264843975290944102428),(145,386577386038335467288934415979709762609178),(148,8356662271940812681817596153290781),(149,4132561623150680703010),(151,8929282580404407361690),(152,794704),(159,1360149213027319846),(165,792729752825872427),(173,11142342353119804121105),(177,33853612518726032263757840),(179,1085492866602901679),(185,1089950282312196145),(188,168229171781650),(189,8670996655769617293516),(192,133603280773303),(193,134706416238771),(194,1139543211641249949),(195,1085468127255675049),(196,76171219020333936612565192),(198,1139543762471190740),(201,130307833176253),(203,133056813555917),(208,94904883147790148037869610),(210,2170465435548075710078634034413586),(213,851283145722814619),(223,14020088509751536082989),(228,37480390031619712386088988),(230,68915671624569631903293594),(236,203417369329699),(240,32040223946947669793529928),(243,19109802627395240610011181249469104162),(245,14942313105852063088706),(254,4612203991214515150879),(258,8634112174262502154254),(260,16175112400),(261,103375185313602399072010312),(266,113652235435006656753975369),(269,9298244509318174744777),(270,113812742430862),(271,114363102126230),(273,1058448729051619487),(274,15638061257),(275,120960977600719),(276,1425454),(277,2292159902540046377451316576657442),(279,2028466290842674116885172300431366),(283,4021795574921132744738),(284,1486246156383649867),(285,1486246157188956235),(286,842273747042099354),(287,1058459725644046478),(288,1090000317541212365),(298,3959816221),(300,3394610782210705539086),(301,4169432588351825379376),(303,1085495068377850032),(305,62128917184559),(310,1504246261309063238),(311,1504246261309063182),(312,83572547788847),(313,1504245711217672206),(314,94012271190042),(316,936862535235256395),(334,1035951624051876045),(335,1085492868750647503),(336,1026944424662892726),(337,1026944424327389391),(338,9298244509316563935374),(343,1085492868750647441),(344,5755947164180304068636),(345,133055672705236),(346,1085494517279621265),(349,1932087675817869326),(357,8892344074953620176926),(358,12470512453668838203410),(360,15100985503),(365,1058448728716075162),(367,819742553691848846),(369,133055605457050),(371,76473450479729096623751312),(372,9335137998015148269772),(373,76473450479740094089068732),(374,1630433364417265706),(375,436899747497205791),(376,73148646198826344638726174),(377,188022394601542),(378,986372987299758102),(379,188022394503190),(380,188021991850006),(389,517290344743221007295900143432810837327906),(391,15034163405),(392,15034163352),(393,129207382007967),(394,307043588298061411508531429442),(399,1558296054712647754),(400,139100771704989),(401,1558296054712582170),(402,1558295504352788506),(403,13577884615422711562344),(412,1085497266461343889),(413,76171255940846431783051471),(417,1035941726299537583),(419,123314123386407213708361757),(423,2515266406971510306941989988876316),(425,886435798775263854489156403279),(428,1139531116543705242),(429,477436539170029611),(430,1139543762806726861),(431,8389091376),(434,4169428075405744930830),(436,1819509228327788578),(438,123705595396112),(439,1139536064882999453),(440,11584825526706189361181),(441,1135028616763613340),(442,68725987049532),(443,563013731606028348),(444,12987642848257789526113),(445,9335137990317962666160),(446,1089991518964899999),(447,83572547878959),(448,12765628834750780792858),(449,1288079525166702606),(450,6510313552),(451,8855419053355559501905),(452,43433863667734),(456,193520556802136),(457,193520556802128),(458,413),(459,12322906976431257542670),(465,1859767),(476,1139543212648112304),(478,123155973906528),(479,1008927827197239452),(483,128106460790951),(491,113652309221987349571502152),(493,1085494517749383337),(494,1085481323140030609),(495,76171219020333935337275560),(501,8855364983771751915550),(505,62126366629905),(517,4132561623149539852322),(518,307042076882487431396084695084),(519,14315231909132372639788),(521,9335137998014946844841),(522,491568),(523,842269349196808334),(526,72846488521905530851418254),(527,1080994218401956011),(528,132503030833198),(529,1711436585595928635),(534,1139543212648267957),(545,940939013525403965817992208413),(548,7583793199),(551,12765664862996902928415),(558,113652751979875015265550420),(562,1103514965451964596),(563,130869909619361766283927569),(567,15436529779),(576,517249969260297448407461202620828797698114),(586,420),(587,432),(588,1751936541212688390),(589,126457730384014),(590,1787965338231652358),(591,213311967035426),(592,1823994135250616326),(593,1842008533760098310),(594,224856839127074),(595,3481969),(596,3514655),(597,3547451),(598,63228093358106),(599,6510313560),(600,8634058098081557733406),(601,91282533141757310917795854),(603,3186967),(604,30225580681285681574723590),(605,9335137998015282348220),(606,3514653),(607,8782882569118070468158628057964578),(608,3579064710499651502097),(610,3948013091778682150929),(611,252563344724350999822212415494),(612,3547423),(613,216060746104866),(614,1085497267669303441),(615,220458792615970),(616,3187015),(617,3186983),(618,1855545175393828912),(619,3186987),(621,62128917250127),(622,1540294299177181203),(624,1139543212312363181),(625,3481903),(626,3547439),(627,517970588104065103),(628,3186995),(631,3350835),(632,32989308665882),(633,1711436585595797564),(634,1712225),(635,1824012830639751234),(639,1441283834368196655),(641,3547457),(642,3285329),(643,247613398103517356855681761286),(644,3318091),(645,247617327665806401165731291165),(646,15052993570294320398402),(647,2080555022),(648,6973711533054597242971),(649,8389001245),(651,100066229723152),(653,3023183),(654,3481935),(655,3514703),(658,486447589735653418),(660,3187027),(662,481941791085035599),(663,76473450457222096153608392),(664,3449175),(665,3514711),(666,103366643802266),(667,6936831699963037726547885166968838),(668,3514715),(669,500916249433730844048614312445708524388418),(670,2435231454547876659206),(672,4612203985717024194620),(673,522474737889902672),(674,175925820260381),(675,102816149790865),(678,3449191),(679,3481959),(680,109118173252582246357516360),(683,3416427),(684,3481963),(686,76473487395749536770457772),(687,53332421484570),(688,492749472607348386295151917373951203164194),(689,563013732679909480),(691,76473487400253688838365405),(692,32989308600346),(693,2080587798),(694,3416435),(695,3449203),(697,138550679412765),(699,131952066830448),(700,13960339611),(701,96768767647759),(702,481935743771099215),(704,436899747295887408),(705,1585329197751697487),(708,1288061931101593622),(709,1288072926217846801),(710,68727195009084),(711,416),(712,424),(713,12619077197076688879623),(714,14563418204),(719,23623114844),(728,916146359718112997029787877392),(729,428),(735,8043618172539943247899),(742,10552519497145680912398),(778,103375628089504463544025158),(791,129205167079583),(792,1747451634289860642),(793,1504253408134668358),(794,1540294300586934294),(795,6510280784),(796,193520556769360),(797,1540294300586934342),(798,851283146058317978),(799,102816485294234),(801,100067639132328),(824,1139531116342124698),(825,517972787932479526),(828,63779392733266),(829,63779258556504),(843,1135033560404377661),(844,203425893269605),(856,100953939941889617062133774),(864,9298248983227028275317),(875,13429788191944845393964),(876,8892357587952868196564),(877,12322934004627232383050),(878,196819561537603),(879,196819561537571),(880,113813010628689),(881,113813011112078),(882,1139544312226996437),(883,1026923531458699423),(884,50031738740750),(885,1035951067181686880),(886,1058466873409683663),(887,270241818246070289),(888,3449209),(889,3088705),(890,8264979067335235330075),(891,1657386792259280913),(892,1693417239149863000),(893,68727262249052),(894,120402764980251),(895,481918149437308975),(896,109415904228889360551731242),(897,68727060521007),(898,53332421509149),(899,517972787932512298),(900,8855148803293056737310),(901,8854941604723439501356),(902,26391433527334),(903,3288653839),(904,175930249535536),(905,62129319837744),(906,111230104664568153537904688),(907,37480722275698114281439266),(908,129207784562863),(909,8855419025868775497821),(910,1139544862318485692),(911,1080949679992578107),(912,270241818246037521),(913,1771099123350428139534),(914,16242229475),(916,11142315338119512449038),(917,62128380313648),(918,76171255868779487197659196),(919,86446239810705904330072086),(920,1139513522008613021),(921,111834936455230239596232720),(922,3514721),(923,481935743771074586),(924,5906153494),(925,133056007643250),(926,1630397080533745738),(927,126457797533896),(928,3416379),(929,1139536065151606984),(930,113813011087535),(931,4132561623150680743970),(932,96768432914478),(933,792726998207307791),(934,16980418780),(935,1139539913106481325),(936,56630755057686),(937,1139536064883155144),(938,15033876569),(939,12215115921),(940,3416445),(941,932341340804694166),(942,68727195140188),(943,14315123807345938333762),(944,1288072926217814033),(945,1135006073687965820),(946,1089994815150374928),(947,265738768374538254),(948,1089955232194904092),(949,102816082550934),(950,9335137998013403193519),(951,1035951619621830684),(952,1139534415481421978),(953,3416411),(954,1855545175393804336),(955,76171182131347190535807180),(956,8412539555311223431340),(957,138550948626493),(958,1585320401255915597),(959,1035930179346415677),(960,1089973374874959933),(961,1139544311152943261),(962,1612350795918393382),(963,8633787858466026315806),(964,86447494099215538185011214),(965,8634112177563386011744),(966,1914089222441812010),(967,113812004274351),(968,1085497268004847784),(969,8486340030308973068315),(970,846779546565255338),(971,72846193360509895997751472),(972,1288061931101593614),(973,126457730130062),(974,1094477526070542490),(975,15052993577442018426946),(976,32342455320769489149247494),(977,6862832853051513225232),(978,11142315338119445266446),(979,15503982688),(980,1134993975368638494),(981,100616455241779),(982,15772434587),(983,1666400589322010674),(984,15772434575),(985,1139543212648317098),(986,1058448728581857422),(987,139104597278781),(988,1139544862318485724),(989,13651108586233153658962),(990,9335079442422691348680),(991,134706416525492),(992,139102986346675),(993,43433863667738),(994,139104060407989),(995,126458937524252),(996,1080987069696835665),(997,96218677321870),(998,14316114608058978811921),(999,96218408771726),(1000,120960977592479),(1001,16443654355),(1002,139102986403949),(1003,9335142475223409205418),(1004,1139543210836074669),(1005,1085497268072161425),(1006,78619041062941),(1007,1135020363647705166),(1008,1085491220020134095),(1009,9335137992516986142927),(1010,131953073455153),(1011,131951059410991),(1012,14020088508102268911676),(1013,13577366650333239574575),(1014,1026944424931451080),(1015,12765561280205473407007),(1016,8486484121854260568154),(1017,1085497268005109960),(1018,851282596235452572),(1019,1585335794821455960),(1020,13208386732862775025743),(1021,1450044),(1022,76473524293741836055969961),(1023,1139544861244612796),(1024,819734300173000719),(1025,1548336),(1026,31738103172507354574192674),(1027,563013181850214474),(1028,14765744338),(1029,7505387856700126030729720984199195),(1030,1441220607818981405),(1031,13356005721448725102666),(1032,1026944424662892697),(1033,132505110650929),(1034,104576031414278396255133725),(1035,9298244509318241820880),(1036,1139540460647653546),(1037,1932107468168167494),(1038,12765709902292852490266),(1039,32039412254177977467813894),(1040,13577312604388730871887),(1041,193520556695625),(1042,1558308699096301594),(1043,132503030800430),(1044,20605305834445075151186452002658992134),(1045,68725987041368),(1046,1058471271926030543),(1047,113810125045910),(1048,936862535235526815),(1049,15436734635),(1050,76473081513331774044373199),(1051,9335137998015349260457),(1052,1035942277397692616),(1053,131956496130160),(1054,1288079523287638030),(1055,450391851661623339),(1056,1612350795918622790),(1057,94904624852840169098043423),(1058,1630361895557636173),(1059,120410617757883),(1060,15839617250),(1061,981886985562218523),(1062,87421510402063),(1063,1558357079218675738),(1064,12765709912188456787997),(1065,96768433020974),(1067,13960339654),(1068,93469629595694),(1069,133055605334159),(1070,129205234262175),(1071,100953607963565375965708302),(1072,33853797224871843596722210),(1073,1842040973782655010),(1074,21476286524),(1075,626470506366937860168507170961),(1076,1139543761732985044),(1077,9298240006267967332527),(1078,28723388447),(1079,1085481323207401670),(1080,911200040169953704403478126640),(1081,1139543212312354989),(1082,132505111232621),(1083,1139543762806776013),(1084,4575296993366718644258),(1085,15638249671),(1086,129207784661167),(1087,16108019824),(1088,9298240006267967471818),(1089,13208377720163478675471),(1090,1058448727910498350),(1091,1139543762471190745),(1092,916146359718113004726369271838),(1093,132506990485703),(1094,1288055334031802385),(1095,1558308699163549722),(1096,31133529501154860041822226),(1097,12618090917005437296662),(1098,120410483581087),(1099,62129386946608),(1100,12322780866295170981919),(1101,1089973926376063130),(1102,1139543212648243401),(1103,104576031409769848825667615),(1104,1612345848116297801),(1105,26391433527310),(1106,1950085030084952078),(1107,123708883738702),(1108,986391685037899935),(1109,1139543762806472877),(1110,1089992070801293514),(1111,1657386792527716369),(1112,235850747658262),(1113,1135011021960085660),(1114,68727262249020),(1115,8412701699742960402574),(1116,63779392602162),(1117,21476384816),(1118,1008885487811043375),(1119,1089973926376104090),(1120,15090724718074006855694),(1121,916148777717380262761379512370),(1122,563013732679901244),(1123,123155973406736),(1124,1585329197751697425),(1125,1441220604195102737),(1126,15100985489),(1127,15436816583),(1128,131953073455164),(1129,927828394320977935),(1130,1504258905759932430),(1131,13577312602188029493265),(1132,409871001766641678),(1133,1040445326933418126),(1134,1008892086827352125),(1135,7600896314770914394139),(1136,8855274911783164182555),(1137,1089970077414260850),(1138,1058470170803470504),(1139,12322933991431280402446),(1140,846779546095444138),(1141,3689646078158121984017),(1142,1139543762403811501),(1143,1139543762470928564),(1144,1058459724167897247),(1145,1008893738108059706),(1146,8892375604000980631728),(1147,4026916881),(1148,1139543212648366256),(1149,5829873738865894187050),(1150,104580717454789900361424922),(1151,100066028134448),(1152,940910601112730732725827108924),(1153,12618608887593540714578),(1154,563003285910020156),(1155,9335151511563211866284),(1156,1013395688333213712),(1157,1548465),(1158,13355929156955920621615),(1159,1058466322915647630),(1160,1013423729169260689),(1161,1008905284121591897),(1162,15033630809),(1163,11812593830),(1164,8892344068353730928655),(1165,102816149790879),(1166,1080977172481187921),(1167,927841589400035343),(1168,9335156008563756302517),(1169,132506520920271),(1170,1058470169796796585),(1171,12215115933),(1172,13208386729564038815782),(1173,8670996655768945770638),(1174,68725986951197),(1176,824250551701291150),(1177,1080950781651591198),(1178,1135033563760001095),(1179,72846488521905530851418279),(1180,11812593819),(1181,1135033558256984169),(1182,936862535235526801),(1183,215507366371334),(1184,8265069173412978876431),(1185,9298140911124588765262),(1186,129208052998286),(1187,103371422700243763445039126),(1188,13355924648408021327914),(1189,12617998514),(1190,1139543211641372845),(1192,1062978719843836079),(1193,124806650757288),(1194,8412557571359201657000),(1195,8855364983772758269967),(1196,111613048217770),(1197,129207314825403),(1198,1540287703315791951),(1199,132506252337323),(1200,3689556004516642701318),(1201,13960339627),(1202,1080990368231456839),(1203,1035941174596657182),(1204,930968692754622515673381224482),(1205,1010265462141132823407404638274),(1206,477436539371372587),(1207,175930249445405),(1208,986391133402144811),(1209,8265123242997524987979),(1210,8929151952371149299727),(1211,1053944579600277547),(1212,711654509138894875),(1213,76473450448206100000374941),(1214,1035926881885814886),(1215,1080950781651681310),(1216,1612345298024783910),(1217,16308977722),(1218,76473487400244890865991861),(1220,103366643761295),(1221,927827290380279867),(1222,1139534415615557660),(1223,927841588460380186),(1224,122408351372412926619615298),(1225,123315045737123898500644930),(1226,32438747373585),(1227,1693417237471961161),(1228,1842027227270045730),(1229,15090877859154712985634),(1230,113811266068650),(1231,37783101318063511738794018),(1232,481918149437284378),(1233,120410483581070),(1234,8412728728488490205391),(1235,111230104709620642553331791),(1236,9335137998015349252265),(1237,117570471193471488694116358),(1238,122406174417886809864421391),(1240,1139543212648169648),(1241,123709823778905),(1242,131956496015472),(1243,1657386792527724591),(1244,1085497266528444561),(1247,139104597016669),(1251,1657386792527913021),(1253,11142189231282564972561),(1255,1135026965079400536),(1257,1085494517682217105),(1264,1842027227269840925),(1265,1441251945980854319),(1266,8265136755452319170704),(1271,25233760344),(1276,309515236545922659105995464738),(1280,109411734719758510718410799),(1287,86447494243346119557873678),(1289,15200680128819680215100),(1293,9298212957725321977899),(1294,139104396075234),(1296,8929151952371149709393),(1298,129207784521915),(1304,8043618171438351753274),(1309,123157785288762),(1312,842273747041992855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177c4e3846d0bdd 0x16640b0841508fe 0xac41ca85650186 0x2092090c5b90242) (w 0x18f2158c23500ee 0xb5629a86e7021a 0x235a1c7c539063d 0x2524312439d8a36)) (q (w 0x1a021d0c0c9019a 0x26aa1eac6a70e6e 0x8e05580a70046 0x10a4215899f0a85) (w 0x109e4ba88a2814f 0x6820b9c0c102e5 0x73c4a641a183b6 0x19040ab8764839f))) (q (q (w 0x2e425f442b8baa 0x190435d86290186 0x10ae24b842b0baa 0x98a218c0bd0ba9) (w 0x8435589a30502 0x125c08d802f0d1a 0x18a421581590cfa 0xc9223fc6410d76)) (q (w 0x15aa192c56b00b2 0x1a7425fc07b00c6 0x17540e187688a37 0x26b406786410892) (w 0x125c08d847f0a36 0x190435d81590cfa 0x1ec192447f8c52 0x1aaa192c5b30a72)))) (q (q (q (w 0x18dc28dc42b0606 0x167a2a1c42b0d56 0x1cd421586ab071a 0xcd422e438d8b66) (w 0x125437885330c2a 0x16cc39a86ab0722 0xa6c0f482190856 0x14ac1c6839104a2)) (q (w 0x126400085710a46 0x1cd402386ab135a 0x9f40fd82650b66 0xac23f86d10556) (w 0x10ac24b867d0236 0x150c32086bb0c52 0x146c03182f683d3 0x7ec2d9853303d2))) (q (q (w 0x11fc36882ab04fa 0xb34000852a83d3 0x1b32000c67d0c52 0x26c421d813905da) (w 0xcd418d86d50152 0x18c03282d70002 0x12a432082f705e6 0x8b42c885590a66)) (q (w 0x54c13e81fb04f6 0x16cc39a86ab0722 0x11fc36882ab0856 0x601b851b03d2) (w 0x15444c800b0971 0x7a411682e283d3 0x10c42fa80750d3a 0xe2408d80a900e2))))) (q (q (q (q (w 0x147c000868d005e 0x18a42d984970952 0x632086bb0cfa 0x1aec33e862911d5) (w 0x632080010b6a 0x7a617387d91155 0x17d2166c22d1039 0xe1419b82e78162)) (q (w 0x18442ea842b0d56 0x1752176c2810002 0xbde0008611016e 0x19b420a8971084d) (w 0xbdc2da8157132a 0x17d432082ed0d3a 0x175400086110162 0xe1419787d08637))) (q (q (w 0x1a74140842b0d56 0xc6c000861105da 0x17540e382e685db 0x16d2173c0010c22) (w 0xc6e32082f711ee 0x1f5436a42e785ce 0xcbc18d81b705ce 0x150c44a8a20871b)) (q (w 0x184421586ab05ee 0x6ca213c2ed0002 0xc6c0db82ed12c6 0x1e02218c2ed0af2) (w 0x18442ea84310162 0xe5a000c31b0002 0x1aac3468a2112ea 0x147c17b869d0856)))) (q (q (q (w 0x421386410b66 0xe344db40018d9a 0xa5c1ca83850aca 0x16d400081e90da2) (w 0xbb417386d505ee 0x6320842b0d56 0x1962173c30309b5 0x94c38b42ed88da)) (q (w 0x435e82d484a7 0x1b6036808f05ab 0x1b40c788bb0359 0x1b60a8839509f2) (w 0x184403880610ad5 0x1d8430841ad811e 0x267448d85b50d1a 0xbde000810d0a8e))) (q (q (w 0x1844287802100d9 0x12a417b815305aa 0x408680610b66 0x9d40a6406d835a) (w 0x184403981c10002 0x6b633686d50bea 0x6b413ac15306bd 0x18443ee866d0daa)) (q (w 0x1aaa0d6c66d0bea 0xb5614082a7125a 0x402289630299 0x125c28182d510ca) (w 0x19b42fa81c10da2 0x1a7216ac1ad0daa 0x1af403880771256 0x9d613a86d485ef)))))) (q (q (q (q (q (w 0xc6e05d83f30b69 0xbdc36683951425 0xc6c35583490ad2 0xb5413a814d01ee) (w 0x17d40e08001008a 0x9d60d686d50cda 0x1aac05d88af0b69 0x1b541fe87e90692)) (q (w 0xbde05c85d485ab 0xa0451083fb1371 0x1aac1a4892d090e 0x15fc16a86d105ee) (w 0x436683950aca 0x24b216ac68d0daa 0x1aac2ea80b71442 0xbdc0d6431b8bea))) (q (q (w 0x1b540d682750636 0x9d61dc82ea835b 0x2b616380630159 0x1964163c46d0025) (w 0x7ac18384ae85d7 0xa5414880cf1322 0xf1c13e431b82ba 0x9d44d8438d829e)) (q (w 0xe361c6843c872f 0xd7a106c20d10dd 0x21d20b9c1ad02e6 0x6b636a848710ca) (w 0x1b5443581730cd9 0x1c9417586ab0002 0x1b620b9c6d105da 0x1fcc0f7889d0ace)))) (q (q (q (w 0x8943f943b98822 0xbac35582a7086e 0x20442ea422585da 0xf1e17586ab0d7a) (w 0x258c47187950f01 0x88447a816b10ca 0xd8c244836b10ae 0x106c1e3839b0e86)) (q (w 0xe5427c82250832 0xbac35586bd054e 0x107a0b5c6590002 0xf4488814d07de) (w 0x3c0a981610b6a 0x417586ab06ce 0x5ac36883950aca 0x5361fd82ed0d8e))) (q (q (w 0x24442da8161001d 0x5341cd83c704ba 0x417586ab07f6 0x5ac36883950aca) (w 0x7cc0c682ed0d8e 0xbac355839b078e 0x41c02981a2829b 0x1aec336878100ee)) (q (w 0x14e2fa84970956 0x1842083c79b02a1 0x40108045107a 0x41c00e823c83e7) (w 0x14c0f9827b0f36 0xdac1aa85f50d3a 0xbac355814d065e 0xbb424b84c90002))))) (q (q (q (q (w 0x58438a41078cb2 0x41c14082a90b6a 0x5ac36883950aca 0x41e17682eb0d56) (w 0x235401382f70c21 0x41c34685b30a3e 0x16d414082ed0d8e 0x53617586ab056e)) (q (w 0x153438a888311a9 0x16cc24a85650a3e 0x80c0a686d1072a 0x1b1c083868d0502) (w 0x1cec4d3414d85da 0x1b1c17586ab07a2 0x1094083868d05da 0x7ce1ca856502d7))) (q (q (w 0x8860f684190fe5 0x9cc038884d0c21 0x8d41c088150406 0x1a343928a1d0d9a) (w 0x147c17686c7020e 0xdac2fa832f0a72 0xbac35583550d3a 0x5ac368406d80da)) (q (w 0xd5434e805300da 0x1aac1cd832f06d6 0x15942d9814d05d6 0x8841e34053872a) (w 0x1b4402982ed029a 0x1cec2da405383e6 0xbac355887102c2 0x1b441ca856500a6)))) (q (q (q (w 0x1b6029817305da 0x17d40e381971201 0x17543f980bf07f6 0xbb42bf83c703da) (w 0x1aac03680530daa 0x1aac1cc839505d6 0x2fc2ea410785d6 0x5ae17586ab029b)) (q (w 0x9c3da82d50c21 0x71c43288d50042 0xbb4363816b0bea 0x13e400080530daa) (w 0xa042d9851f072a 0xadc2da82a70d1a 0x2352000c2eb0d56 0x5740d080f70e96))) (q (q (w 0x19b40de835f10ca 0xadc34685b50002 0x1aac35d8281054e 0x1b5417686c705d6) (w 0x12ac1ca84f900a6 0x62d9851f092e 0x15fc27c80530359 0x41cd832f072a)) (q (w 0x617586ab020e 0x40e3814d0be9 0xbac35580530daa 0xe74473400180da) (w 0xcac116880a80a7 0x1b63388361057a 0x1c34092842910f1 0x93c2c8854f1252))))))) (q (q (q (q (q (q (w 0x165a083c39f020a 0x16320a6c5b90182 0x1164462416b8382 0x68618e826e82e7) (w 0x1d7a0d6c4690001 0x19220f6c3310666 0x18120f9c5a1004e 0xb142e342258c6e)) (q (w 0x7ec13c42d585f2 0xbb6153827a85d7 0x217bc44111dd 0x11f433c42f9889a) (w 0x16442ac83e70afa 0x1c7c20a4363846a 0x49420543678cd6 0xb1422c86788733))) (q (q (w 0xcf420386fa873b 0x2b603d80ac867b 0xf1e33588410ccd 0xfce2d080290c91) (w 0x220fc46b0001 0x1184000417f82fe 0x10ae22a8000884f 0x2218c4510001)) (q (w 0xb3c000444d88be 0x11462298000859f 0x1c92229c4410fa5 0x11043df44558882) (w 0x636220818c88bb 0xaca22fc6e50001 0x110445642b38882 0x906220824088c3)))) (q (q (q (w 0xcea234c441110d 0x110445f433b8882 0x1196220846488d7 0x22aa23ec44111d9) (w 0x1104360447f8882 0x12e6220855c890f 0x1cb228dc9830001 0x11044c2452b8882)) (q (w 0x151e220885a8a87 0xd720cbc441032d 0x11041be435d8882 0x6060c0800086fb) (w 0x22a5c44110ed 0x110408a455d8f3a 0x159e2208868822b 0x4ba0c1c4410305))) (q (q (w 0x1104461412f8882 0x16d6220889a8ae3 0x1f5a178c44105e1 0x110417145d58882) (w 0x17763fe800085c7 0x22f1c7830001 0x11040f440018136 0x7a622086988137)) (q (w 0x19aa1dcc4410771 0x1bac37b44418e3e 0x123c20c89208beb 0x1e322fdc0db0922) (w 0x1a24308c591073e 0x1fc41f446298d0e 0x18f62c885590a4a 0x149632e85250cbd))))) (q (q (q (q (w 0x24a2320c46d0c95 0x138c2c8465987a2 0x8ae149822a8cdb 0xaca33ec4db0cad) (w 0x192c197880905c2 0x16562ca85df066e 0x97445782770c91 0x11a432b83fb04c2)) (q (w 0x30c3a185a10a96 0x1594328830d1022 0x14cc31d81fb072a 0x193432582fb0b66) (w 0xa8212ec5c10b2a 0xd543288469032e 0x65e12e85950c9a 0xfec32b82ad087d))) (q (q (w 0x144c24181530852 0x170440883cf038e 0x116423c85950c9a 0x196c1ca85750afe) (w 0xbec32885df032e 0x9762e080bf032f 0x1252130c0bf0b81 0x7b213bc6350a62)) (q (w 0x18dc25782130932 0xa8613b806300ca 0x266c28642ad8216 0x17f2115c2930456) (w 0xe12186c62d00a2 0xc0c2574469866a 0x7560ea847e8a97 0x191432586e90bf9)))) (q (q (q (w 0x18b606185a08b2b 0x19e231ac55507ad 0x2282346c2c105ba 0x6fc0bc46998432) (w 0x111c23c82c9100a 0x7ac22c84ed0cf2 0x4743468699069e 0x191c30b864f0ca6)) (q (w 0x12bc12881970132 0x97432682fb0c6e 0x12542b7854d0de2 0xb2632a858f0eb2) (w 0x15541eb89f902e5 0x116423c821903d6 0x191c30b864f0682 0x94412e864d05f6))) (q (q (w 0x82e162820a8433 0x116431a4555876e 0x18d6323864f1322 0xb7416b855107ad) (w 0x1d7c268855485bb 0x14c412882dd069e 0x12bc24a86370de2 0x193c1db82fb08f6)) (q (w 0x19340cb80990c8e 0x18d216ec42504ba 0x196c25784950de2 0xedc17d842505ba) (w 0x195216ec25d0c9a 0x20ac325817b0432 0x12bc3248651076e 0x97432682fb0c6e)))))) (q (q (q (q (q (w 0xc4210cc4950de2 0x18dc14b85a1017a 0x9743268657032e 0x150c325455185f6) (w 0x274c321863b03a6 0xa5410981d50b42 0x14c432d82dd0422 0x125431b82190aa2)) (q (w 0x19340cb82fb0c92 0x1f0422e41d584ba 0x65c2888731091e 0x866197825d0c9a) (w 0x3ec0bb807f034d 0x7ac25b80cf00ce 0x2c109865503da 0x195c13b863b05d2))) (q (q (w 0x191c30b864f0456 0xccc19886370ca2 0x163c3a084950a62 0x1914051839509f2) (w 0x12bc415865b0432 0x192c17d825d0c9a 0x19c15685fc80cf 0xbec32584950a62)) (q (w 0x193432386170c9e 0x5ec164406784ba 0x1684145864903aa 0x65c3288311017a) (w 0xbec31b8067062e 0xc3a033c25d0c9a 0x1932033c06704ba 0x14203fc6490cfa)))) (q (q (q (w 0x16ca0cbc22908da 0x14b435a41a79162 0xecc1d786851092 0xd543a641d58d2a) (w 0xd5c0e385ec8433 0x1992115c32f0b1a 0x12b406b87af0336 0x15bc1158695058a)) (q (w 0x121c2c68495036e 0x36c06c80d50ec6 0x107c32840d7865e 0xc2a06bc0d70337) (w 0x1d6425382ff060a 0x25f42c785910cf6 0x194420f846d090e 0x1d8c33a8621074a))) (q (q (w 0x8ae06d80d901aa 0x1474230822d04d9 0x25f42c881d50406 0x35406d841f08da) (w 0xa0406b81f701b2 0x1a141d983b1086e 0x194411586b91246 0xcbc162857c81af)) (q (w 0x35c10c86950e9a 0x5840ee41d58d6a 0x1d430480bb0b5a 0x1ae424b8503095a) (w 0x26340ea86851246 0xed424681b703e2 0x1a543a6832f0766 0xebc42480d70432))))) (q (q (q (q (w 0x12ba06bc19b0766 0x1a8c3a6832f1226 0x36406d80d501ae 0x7de1fe861083ab) (w 0x1a143bb88070d29 0xebc472822d0db6 0x1d8c06b86a303ea 0x36c0ea85910a3a)) (q (w 0x7d635c80d901aa 0x8b414488390d09 0x7d435a839f101e 0x35c35181f10d72) (w 0x163c2ab897d0ec6 0x36406a80db03aa 0x4c435141d58502 0x11b432140d781ae))) (q (q (w 0x36c140820903aa 0x35c0cd80d501b2 0x35e17d847881ab 0x54206cc0bf0bb1) (w 0x286c0ad40db843a 0x1dec20a41518da6 0x177c19b88c882b7 0x193432b85a10c96)) (q (w 0xa04098864c8337 0x125c1f988a483ab 0x7d64e7864c83e3 0x1d0a0fcc0d503f1) (w 0x3543a9420981aa 0x87606a82a28433 0xdba115c0d51021 0x35445b426d81aa)))) (q (q (q (w 0x37606a80dc852b 0x1b62151c0d50f79 0x35414f42ad81aa 0xb2606a88f4853f) (w 0x73216ec0d512a9 0x35449b41cd81aa 0xbee06a886685d3 0x1fb2187c0d50a5d)) (q (w 0x354157431181aa 0x23606a808c855f 0x1de2199c0d51059 0x3544bd436f81aa) (w 0x59e06a8166874b 0x9d21d7c0d51255 0x3544d2427581aa 0xece06a841c8763))) (q (q (w 0xee20bdc0d502f5 0x3543cb43b581aa 0xe5e06a83968773 0x77206ac0d51069) (w 0x222c3f943f39266 0x117620f8646883b 0x7bc1aa889d0559 0x35606a839a88c3)) (q (w 0xdc2243c46d0c8d 0xc443f043718376 0xbcc23886dc891b 0x19e424a85330a9a) (w 0x77c24386770b66 0x77e22e81e303ca 0x3720f1c2af0875 0x43c07884170c7e)))))))) (q (q (q (q (q (q (q (w 0x4940ac887881e3 0xe5427c84fe83cb 0x31c327811a855f 0x138c24b802f0286) (w 0x193222ec1df0b22 0xf4414483270186 0x164425386530e26 0x195c2e0864902b2)) (q (w 0x1ec00384c6864f 0x143c2b581a70602 0x1e0ef82c504ee 0xb8a10ac3d30429) (w 0x18cc2834301803e 0xc1417f822f063e 0x188a117c1df058a 0x33606380cd1302))) (q (q (w 0x1e6217fc1390f31 0xd9c25481190096 0x189c2d9856b0ad2 0x17cc335860f0d6e) (w 0x18da025c1df0882 0x12a182c73904d2 0x19b4394404b91c2 0x121e1cf86ca86cf)) (q (w 0x129e354846d0091 0x12de0ef88eb0451 0x4a2263c1df0f41 0x77c27b412983be) (w 0x12760ef849c89ef 0x128a250c1df0941 0x77c46044a383be 0x141e0ef853a89ff)))) (q (q (q (w 0x7aa1a7c1df069d 0x77c3af41eb83be 0x14360ef850c8a5b 0x79a24cc1df0931) (w 0x77c07f41e783be 0x14be0ef889081ff 0x264229dc1df12d1 0x77c4c9454383be)) (q (w 0x15560ef89ac8aa3 0x10322bec1df1355 0x77c1a3440d83be 0x12060ef8480868f) (w 0x46a18ac1df0629 0x77c414411b83be 0x6960ef81a48b5b 0x142a2f6c1df0f3d))) (q (q (w 0x77c091450b83be 0x18260ef896a8247 0xc2a310c1df11d5 0x77c233430b83be) (w 0x29e0ef80a688cf 0x8a29ec1df0a79 0x77c18d402383be 0x191e0ef89f88637)) (q (w 0xa820f6c1df03d9 0x28c2df41df83be 0x6061be81808543 0x6760ee819d0281) (w 0x12a428184e50152 0xb8a1bec5b3092e 0x11b420f82450062 0x194603985688b7f))))) (q (q (q (q (w 0x1682332c2450529 0xa52336c41502c2 0x126c3a283cd0f9e 0x168214ac2450086) (w 0x17f430b864f096e 0x10401b82950b7e 0x91424d40378cca 0x6b41e6c037002a)) (q (w 0x19143db8568896f 0xa8c10c845312ee 0x1b8c03882950452 0x12dc2df8015048a) (w 0x15a2151c037012a 0x177c322865b0382 0xa54151822912ee 0xdc04a808b00e2))) (q (q (w 0xf24199408b8b7e 0x541e6827f0116 0x1b3a01bc245006e 0x22e31586bf034a) (w 0x14b20e0c4db0da5 0x47c07f42458932 0x3fe11a894907ce 0x125a08fc1571395)) (q (w 0xa2c09842958236 0x10540e2849e8547 0x68e3d581a28793 0x10b20adc0bf02b5) (w 0x16c29743cd86aa 0x7b2229c6ff1342 0x41c30844b78932 0x80c15d85b2820f)))) (q (q (q (w 0x105425e81228577 0x1d443684af070a 0x74c13685fa8b7f 0x9bc126838484db) (w 0x19962d9851f0506 0xe120b7c16f07b5 0xcfc09041a18342 0x4842f9433f8b1a)) (q (w 0xd9c33041218bee 0x51c11443678d4e 0x19de01e82288ceb 0x8a233ec4a50a19) (w 0x56414a468582da 0x127428a823a852b 0x105e20b8228893b 0x12ba182c3050a1d))) (q (q (w 0x3c41144515866e 0x1a56430847881e3 0x77e43681df1035 0x84c10584d103d9) (w 0x12bc31b85330c76 0x14a429641ed8b66 0x18cc1a082870c2a 0x12bc31b85310a3a)) (q (w 0x2572105c4950b22 0x147431982870142 0x12bc31b80650a62 0x80c3a884950b22) (w 0x134605e85de8143 0x2092294c6f50d21 0x16cc29c855f103e 0x33c0dc87cc8a63)))))) (q (q (q (q (q (w 0x19430ac4a10932 0x152428184c90156 0xa2c260863900f2 0x185c32781f30b42) (w 0x186405040ab8c92 0x130632e8a3b0cc6 0xc0c36286b70141 0x12542a680cd05ce)) (q (w 0x1fdc31581de8143 0xc0c41540cd8606 0x130626085fe8a93 0x17b403180650945) (w 0x1e0f680070abe 0x128e31381df0d35 0x46a319c6310791 0x18ee24b82290fce))) (q (q (w 0x184c30682c506c5 0x192a1b1c7870c06 0x177a0fec65503fa 0x1a66130864b10a2) (w 0x1a7606480c70289 0x1a351c2610bbd 0x15b40ec864d1096 0x15b40f482c50b1e)) (q (w 0x1d5403f40078b1e 0x191428585de80ff 0x192c32786170c9a 0x142e181831483b3) (w 0xc56329864f0629 0x1aae21381d30e39 0x2ae32287550155 0x82e324864f0415)))) (q (q (q (w 0x99e1c282670645 0x5c20ecc46d03b1 0x1c7417d846501a6 0xbee208847f072e) (w 0xc8e0c287c512a5 0x26a4191832f0959 0x212c47e8411143a 0x11b42c7877304ca)) (q (w 0xcd432d41d983b2 0x16cc25480a904ce 0x1dcc0ec884b0c9a 0x11b4325846d0b1e) (w 0x131c00588d883b3 0xfec3348525046a 0x198c132843b1362 0x1196183850c8647))) (q (q (w 0xcd4415890510c6 0x54c1408323141e 0x1df4411811b0342 0xe0c294807b0cc6) (w 0x99405187c30e5e 0x16cc39a851f0952 0x764114802f0d3a 0x18c203dc49709ca)) (q (w 0xc8e00481a18932 0x128411d800b1131 0x1e9411dc0cf0a12 0x67403c81550646) (w 0x197c33287c30e5e 0x1a7403d86930d22 0x13940ec8229005e 0x125c254851f0a06))))) (q (q (q (q (w 0x126203dc2650b66 0x19542968235064a 0xcc441181d98c9e 0xe8439a877d04ce) (w 0x16cc25480a9005a 0x1ee03d81ac84cf 0x1912191c0c30b45 0x5b4266438388da)) (q (w 0x99447e841103e6 0x1dcc114846d00fa 0x1ec374858f0f86 0x25b21d0c38300fa) (w 0x1dec20a88fb0c9e 0xf840fe865a899b 0x1f43e18261099a 0xe0c1d0846d0146))) (q (q (w 0x7ca03dc1ad00f6 0x1ec32041fd919a 0x826104839a80f7 0x1a1d0ca3b03bd) (w 0x97406a44cd876e 0x192426682a70a13 0x196a292c07b08da 0x163c3b980070d32)) (q (w 0x1ec1db852508da 0x1bcc23c4007835a 0x10dc0a983cf0e22 0x11e203dc4590876) (w 0x140c37887111026 0xfec24185870b0a 0x1ee22c81bd00f6 0xc92003c0070c81)))) (q (q (q (w 0x1c32b42398472 0x1934236864905ce 0x1c43f443b88da 0x19140fe86e8800f) (w 0x10ee320843b08da 0x13560b0829709a9 0x11b421d82650999 0x1a8a266c46d0c96)) (q (w 0x9ea292c66d0376 0x1ba429c8021109e 0x1494154807d0b66 0x11b421d80070706) (w 0x6b4236864b099a 0xea41d5842e800f 0x14344cc81a48877 0x157c198829300c6))) (q (q (w 0x195417781310196 0x1f4326864f0c2e 0x147c03c823a80fb 0x139434e850f0b66) (w 0x19943e18155092e 0xa0c1a2839280f3 0x1a3c35f80788477 0x120c1a2840a80f3)) (q (w 0x1e40de84590b1a 0x140c34e819d02aa 0xe542bf849709ca 0x15f4318835e80f3) (w 0xac341861b0d1e 0x4ac24142ef805e 0x6f422c83318b1a 0x67403c81550d5a))))))) (q (q (q (q (q (q (w 0x139428182ef0d3a 0x1e61ca857f092e 0xbbe26187590661 0x196a198c15308b9) (w 0x128426f44c386be 0x11b405541018202 0x1e603c87c28157 0x2ae23680ab0c99)) (q (w 0x23e432183c30211 0x1f0c114816d1352 0xb9419480710c92 0x8640fc87b9085a) (w 0x4261ae84110fb6 0x13cc41183030c69 0x14043ac86f10e6a 0x22d20b6c4fb09fa))) (q (q (w 0x5b43888163024a 0x185c32d81bd08b2 0xc5c03c83b70c9e 0x11c1c1810907c2) (w 0x1c212846d0156 0x11b4326846d0c92 0x103423b8820808f 0xc1c395856502be)) (q (w 0x136c1c283950612 0xf8423686570512 0x192203cc47b008e 0x1e603c80ab88da) (w 0x193c30b830b0cb5 0xc1c2b2857f08ea 0x195c26d83950612 0x2ac03c804708da)))) (q (q (q (w 0x15f424f40478f4e 0x15d427289ef0d3a 0xe5424b806502aa 0xbc18287c306fa) (w 0x11c0d640798606 0x2ae0178294808f 0x1a084c0210dc1 0x11e023816d806e)) (q (w 0x196a0c6c4110319 0x77427d875909e6 0xf643bd82c902a6 0xc441a8835706aa) (w 0xb944044219865e 0xbba0c6c18d0f72 0x1684054876702ba 0xe6c22c82b703e6))) (q (q (w 0x1cc30b80670cb6 0x984212877b0bbe 0xf8410c8383031a 0x6362368007008e) (w 0x6ec10cc8cd0cd9 0x191413085df0cae 0x11c236818d056f 0x8342464047835a)) (q (w 0x1c01b8046831b 0x14fc2cf864c808f 0xb26236832f072a 0x1e62177c5ed0c11) (w 0x192432285df04d2 0xaf4098830305e6 0xb24003864d1012 0x11b42d985330952))))) (q (q (q (q (w 0x193c30b8162860b 0xd4632d8459037e 0x54c1ed80bd0571 0x6dc20a85c10c86) (w 0x7bc172826d091e 0xd740c288090566 0x4c414583508573 0x130c1ca857f00f2)) (q (w 0x192432a86450c9a 0x109423683050572 0x1e61648047000e 0x208215cc9410529) (w 0x1fa164c3a90756 0xbba03cc07908da 0x8441eb42ef8476 0x190c22b855304da))) (q (q (w 0x11fc24784cb0bbe 0x10940db81b90376 0x18d2182c61713de 0x5b403c4351932e) (w 0x7ec16082f280f3 0xa4c4f7827d069e 0x167c18187750502 0xe542ba853f0262)) (q (w 0x6b20b6c5b30a66 0x28c15c407980f2 0x189a15cc6a10c3e 0x190a063c0c7027e) (w 0x1244247841b084e 0x177c22683a48583 0xd5e0db81bb091e 0x8448c83b30451)))) (q (q (q (w 0x1a742be8630874b 0x1f920cec0a9033a 0xece1148159136a 0x177c3cc80c303e5) (w 0x16cc25486450b82 0x1e4130846d00f2 0x5cc32d41f388da 0x185c02b81a48787)) (q (w 0x1cc1b885890c9e 0x16cc254877b0bbe 0x17021ebc4970956 0x7cc1ae87e30456) (w 0x1e2368079000e 0x3540dd82a90cd9 0x98412e85df0cae 0x11b40f980070706))) (q (q (w 0x1952003c1ad00f2 0x1e4322826107ae 0x1e2368047000e 0x2682023c3d50d21) (w 0x209203cc7c31316 0x19120f9c69112e6 0xaa6330825d8026 0x4a1c1c63d0c51)) (q (w 0x7cc35343d5800e 0x16cc29c83d50a52 0x7ce0038455143a 0x1934324884b04cd) (w 0x14e42ab81f30c96 0x115450e85b30b1e 0x115450e41f3800e 0x19421ecc00704cf)))))) (q (q (q (q (q (w 0x130433343db8376 0x109e0518661081b 0x5543d281db08a5 0x1cc1be85f10bd6) (w 0x28c3e1802f0f26 0x10b624b84e5000e 0x28c34488df00f1 0x1c3c1e04079885a)) (q (w 0x17a410182550f32 0xf543c586a50d02 0x12542a685b30952 0x10b600383d9084e) (w 0x9b4247890b06dd 0x61415981ef05ca 0x6720c2c3611012 0x1a944a087a501c2))) (q (q (w 0x8a400986a70d42 0x13e4051842d030a 0x13942d984a9072a 0x7cc1ec8427092e) (w 0x162c0b14185800e 0x95403983db0232 0x16cc25485df00f2 0x1e630b864f0c92)) (q (w 0xfec308819f0349 0x115c247848b036e 0xaf4225844502ee 0x47403c83611012) (w 0x194c32786170caa 0x12542b78427030a 0x109400381f307b2 0x58e00382a880f3)))) (q (q (q (w 0x4141f383250b59 0x61606586e9000a 0x6761f387ef04ae 0xf4c07184d30a59) (w 0xb4c33983bb098a 0xaac14f81fb0b52 0x8b4119827b04fe 0x142a68557033a)) (q (w 0x12542c785390042 0x1a942d986e90196 0x1e2c34886a70d42 0xc643dd419d884a) (w 0x7ec1c286370776 0x8b413d827f0502 0x15342b78557030a 0x8424a858f0abe))) (q (q (w 0x212c32a811d0b2a 0x6741ea86530c96 0x109423d80070146 0xdc0b183d900f2) (w 0x1b42f4407980f2 0xe82036c07100e6 0x197c33086190cc6 0x136c30d81de82c7)) (q (w 0x4c418183870946 0x1e424a856f03d2 0x2574101822e830b 0x32c0168063058a) (w 0x1a8435286810dd2 0x147c0c286910c3e 0x1c2d985390a66 0x140318530830b))))) (q (q (q (q (w 0x192c42586e90196 0x99400380130c2e 0x18c126881e833b 0x32c00284ad089e) (w 0x1a44294861f0dd2 0x14e40c28265033a 0x32e0b183e10b66 0x28600380a10d15)) (q (w 0x160c41183070a0d 0x58e164828909b6 0x4c32981858c92 0x1e41f0847b0142) (w 0x1c1ca85650a7e 0x1c06584550666 0x69c05282ba8143 0x19c419582bd045a))) (q (q (w 0x1c403985e906c2 0xa1436b419d8406 0x225c00781b90ab6 0x19438781a30932) (w 0x6742b580a900c2 0x80c26e878501be 0xf4430f83e108f6 0x19841ca85650d4a)) (q (w 0x15342d985330952 0x1a0424b84ab092a 0x1e435480cb0c9a 0x32c01b80070142) (w 0x1c03c80488143 0x195c03e864a8197 0x1e405080cb0c8a 0x1264161852c80fb)))) (q (q (q (w 0x227c0ff8845064a 0x14e4340804712e6 0x187c35386910b66 0x5dc29740478d42) (w 0x67602688430802 0x67406dc0db0451 0x3401080df008e 0x2104374865903f6)) (q (w 0x198435086a50d52 0x1e2c34885290d4e 0x15341ca856500fa 0x155c24b84ab092a) (w 0x1c03c80a10b1e 0x1f60038048808f 0x21040af800d12c1 0x47432c8289112e))) (q (q (w 0x1b7c32a86490c9e 0x194c24a854d07a2 0x28406583270cae 0x412065c00700f2) (w 0x25dc157804d046e 0x7ec27a893d0452 0x19542d0811d1082 0xe5426a82650aca)) (q (w 0x153432983d10dbe 0x1f432b8007092a 0xc5c03c80a10196 0x54c0a5407d808e) (w 0x9ac114843307da 0x159434082b904d2 0x37c01b8021072a 0x210432c86eb0152))))))))) (q (q (q (q (q (q (q (q (w 0x198435286a900da 0x11c03e878b0d4e 0x12a42a6856f0aae 0x2842d984950b1e) (w 0x1032023c00700f2 0x16da036c0070146 0xd141cc40798546 0x185c1cc407d8906)) (q (w 0x116411d81bd0906 0x4c32484c30cb6 0x15fc29f842500da 0x1c1f08047072a) (w 0x12143a3848280db 0x1ab422c81bd06be 0x1b4050c6610c3e 0xf8402383950afe))) (q (q (w 0xc24240406d884a 0xcd4234882b060e 0x332065c3950afe 0xe5429f869f0d7e) (w 0x49430e840a819b 0xdd42418377068a 0x33422c81bd06be 0x196a0a5c3950afe)) (q (w 0x4c1f883fb0846 0x115412e814b0486 0x1c1ca857f07c2 0x11c1ca857f0142) (w 0x1b6036842507c2 0xc1c050c3090615 0xe5433d85650afe 0x19ac337866708b2)))) (q (q (q (w 0x3320a5c6630c32 0x15940b1868f0676 0x1b2436983950a7e 0x282066c3e108aa) (w 0x195c33d864f0c2e 0x194c2b2857f0682 0x11640de839506ea 0x1c0a580cd07aa)) (q (w 0x14ea050c06d008e 0x16342ba80cd85b2 0xf440de8563072a 0x1aa435684590cf6) (w 0x284330861f0d4a 0x1b6023800700da 0xe14201831b0535 0x150c17783c90eba))) (q (q (w 0x13b427784e90a0a 0x111c02f817909d6 0x15d42a6856f042a 0xe5424a84250e6a) (w 0x52c22c85b30cf2 0x19a43378667013a 0x196a050c6630c32 0x1c023814b8026)) (q (w 0xdd42bf807c833b 0x18940de839506be 0x185c10a867c80fb 0x6fc08e86530c9e) (w 0x15fc2a683450682 0x12541ba807d0aea 0x4c22c81bd072a 0x1b40508425033a))))) (q (q (q (q (w 0x29a03ec007008e 0x852053c6cb0c4a 0x1b14385819d873e 0xd0409280a702e6) (w 0x11641ba8483068a 0x15340a581bd06be 0xe5424a85750afe 0x11c00380a100fa)) (q (w 0xb5c33e407d80da 0x163410a81bf108a 0x15d42bf854d0aae 0x12542c781bd0cf2) (w 0x1a943568459072a 0x1a9c330861f0d42 0x11c036807d0f16 0x4941f44047800e))) (q (q (w 0x2fc2eb406d81f6 0x4e44b6407d8ef6 0x2fc2fb878907b6 0x12a403e84150bae) (w 0x1afc33780a30b66 0x1be115806e8143 0x11c1f083d90141 0xd6411582ac8143)) (q (w 0x1734038835d06aa 0x29e05f80270b16 0xcbc32f82a1111d 0x88411587e10fc6) (w 0x168c053865d054e 0x14e425480bf0186 0x20fc30840fb8b66 0x198c48b82e907f6)))) (q (q (q (w 0x170a0a5c1350cd2 0x8a207dc1b701f6 0x168c310815d0296 0x19142e181530186) (w 0x186433380fb082a 0x1c05080470cc6 0x11dc004875081f7 0x80c33983bb01c6)) (q (w 0x233c42b414b873e 0x52c2e282a70fc2 0x16e4265836b09b2 0x15342e885cb0b7a) (w 0x5ce09a87c7092a 0xcbc2f382a10959 0x88411587e10fc6 0x166405385e5054e))) (q (q (w 0x5cc05f80a78186 0x5ce00385b30952 0x940a680bf1211 0x76c0b9822906fa) (w 0x6e40dd81b7008e 0xee40f785fa829b 0x15820b9c41906d6 0x176c2f5839f01fa)) (q (w 0x5320cfc5f10bde 0x6920a6c0fb0142 0x16f4039837102ee 0x12ac2dc85d10b96) (w 0x106403741a3892e 0x8c174801100c2 0x245c069818b093e 0x30c1b7806d0b32)))))) (q (q (q (q (q (w 0x17ac2ef80a7073e 0x12a43e385f10bb6 0x4643981530b66 0x441ed857b0f31) (w 0x460a985b30952 0x5540cf82ff07b5 0x10940d180110452 0x4620a85b30952)) (q (w 0x245c0e9817305d1 0x54c003887306de 0xdb2011c04704c2 0x304011822902ae) (w 0x3ec0a684150022 0x11c003858f0aae 0x5dc04540118142 0x2fc2fb807306e2))) (q (q (w 0x125c255807d0bae 0x11c05080110cde 0x10cc09382528023 0x8e1e881db001e) (w 0x198c037c3950aca 0x199c008866b0c32 0xc8a03ec3e1000e 0x22e20a85c302c2)) (q (w 0x168c200862112c1 0x170c0ed80c3001e 0x186433183950aca 0x19641e3800d0116) (w 0x22c03e8669013a 0x4402386670cd6 0x1f600384950a9a 0x172c2de80230b9d)))) (q (q (q (w 0x17ac011408b8ba6 0x1dbc05f84410bb6 0x6ec045c3e10116 0xf6a050c3950aca) (w 0x3042dc40a786b6 0x5640af8597014e 0x34e2e985cb02c2 0x3ee2f981611211)) (q (w 0x46400281770201 0x1e641b880c90272 0x16cc25483db0b12 0x3ea080c4970956) (w 0x10540698101017e 0x1c00883e10142 0x19ea050c07d008e 0xffc24984f708ae))) (q (q (w 0x3c067836b07f6 0x172c2de85cf0b72 0x38a069c5d10ba6 0x342cc84d90c42) (w 0x196406184cb1082 0x17c42ed85eb073e 0x12542a684410efe 0x15940db81db01a6)) (q (w 0x76c06980bf072a 0x6ec0db83950aca 0x3449f40d38372 0x1b40ac84cb1082) (w 0x16f42e7839f0cb2 0x1b62e885d30b96 0x69406f86590d5d 0x5dc11481470096))))) (q (q (q (q (w 0x268406480f70042 0xf6c3cc83710202 0x12a405180fb00e6 0x12ac24a854d0b66) (w 0x2fc20a8153092e 0x284069841500da 0x1534008804700fa 0x1c2c78557092a)) (q (w 0x1f0c0a882988097 0x15f41ff821301c6 0x3c219852709b2 0x76c25284cb093e) (w 0x125c27283950aca 0x1b3c369862b0d7e 0x196433781b9001a 0x1b24367839f1082))) (q (q (w 0x3e36984950a9a 0x1054224815f12c1 0x1964420800d001e 0x24ec05086cf073e) (w 0x1b2435f862b0da6 0x1c24a854d0096 0x3600880470716 0x12ec3fa84e103ad)) (q (w 0xe62007c461079a 0x10542c68483069a 0x170c05f877b0bc2 0x15fc212847b0c32) (w 0xe5402383e108b2 0xf3c36f4011801a 0x95c3e384390816 0x54c08083fb024a)))) (q (q (q (w 0x6f41af858d0906 0x15fc2a684590022 0x340038395092a 0x461f08047084a) (w 0x133a025c9b300f5 0x1dec2758483080a 0x11ec2e180bf02f2 0x111c02f86190cc6)) (q (w 0x125433c857f0ade 0x1164334809d072a 0x854346850c80db 0x16f42e7839f094a) (w 0x15341ca85750ba2 0x1894205407b892a 0xe6c1e780d680fb 0x23542f2409d887e))) (q (q (w 0xf5c1d287990f8e 0x147c25480070146 0x2fc15382810b66 0x49403d807d013a) (w 0x120c1fd83ab04ae 0x15d42bf8153065e 0x11ec1ca835f0b1a 0x1b40de8459084a)) (q (w 0x3400380470022 0x102427b80ce8023 0xf442b18047880e 0x1864333866b0cf6) (w 0x11e2036c4590cc6 0x188c21480cf09ee 0x1ee09283ab0d8a 0x33203ec6270815))))))) (q (q (q (q (q (q (w 0x1f41e886f90dbe 0x12542a6857500f6 0x120c092858d04ae 0x11640de83950afe) (w 0xb5c385407b86be 0x1b141cf8679042a 0x95c092807b07fa 0x15d42bf854d0906)) (q (w 0xe5424a835f0b1a 0x4403681bd08b2 0x8a2006c00d000e 0x104c2ee4011829e) (w 0x3420f884a80db 0x1f6006851a80f7 0xa6a04ec29f04f9 0xbcc0dc82010f9a))) (q (q (w 0xaf4291849f12ba 0x19419486170afa 0xbd44f7832f04a2 0x194c18181310b3e) (w 0x14fc27c8071083e 0x16cc29983950aea 0x98432640a1884a 0x28420f80a38bbe)) (q (w 0x1f4039800d000e 0xc5432b407b80f6 0x34181841f0143 0x107a03dc07b000e) (w 0x1ec05180cd801a 0x14da03dc07d00e6 0x19343aa855f1046 0x185c32480c30406)))) (q (q (q (w 0x17044c786530c9e 0x14cc1ca853f0c96 0x16cc25480a9000a 0x1c006841f0ad6) (w 0x1cfc10884b68147 0xaac061864d0b3e 0x193c30b86150b42 0x28c32585c100c6)) (q (w 0x14fc25480a9000a 0xe542d9856b09f2 0x28e0068007083e 0x28c00683030141) (w 0x1c066807b00fa 0x185c30a862c8143 0x1704031864d0c9e 0x12a405480050142))) (q (q (w 0xe542d9856b09f2 0x28603e807b019a 0x240c41182d70489 0xb02051c59f0c92) (w 0x6940db835707ba 0x944051890f0caa 0x4c42cf8281065e 0x1684061864d0eaa)) (q (w 0x18c32786170c2a 0x84299853f0b82 0x16cc25480a9000a 0x15ac1ca84f90c8a) (w 0x3405080cd00f6 0x18b432640a1800e 0x195c30b850b0c2a 0x170432980630c9e))))) (q (q (q (q (w 0x13e400686450142 0x12a40548005072a 0x1c066856b0b66 0x16066865b00f6) (w 0x13c42b480630101 0x212c32780078ad6 0x33432281bd0986 0x1ee002847b001a)) (q (w 0xa9c152818905d9 0x12641b483c88103 0x92c24e40a18aaa 0x194051c8d504e6) (w 0xeb41d5848281a7 0x154410982f281af 0x29419484ff057a 0x167c09882f5065e))) (q (q (w 0x185c130864d0eaa 0x14fc03880730bbe 0x35c2d985330952 0x1f40de83950afe) (w 0x1c002807b019a 0xd7c1ca857f01ae 0x34002807d037a 0x224c032822e800b)) (q (w 0x12a42738203015a 0x16cc29c85330a3e 0x3611a82ba800f 0x1ce272869d0235) (w 0xe1a03dc51f0145 0xe3203ec6390fee 0x5ea01ec2ab007a 0x92417140a3853a)))) (q (q (q (w 0xfac09840918122 0xc0c03e81c0814b 0x171a03ec59f1286 0x8a2056c5b90886) (w 0x44411440cd81ce 0x38e087822881af 0x5c2073c1490451 0x43411440fb826a)) (q (w 0xfe01f82288203 0x8a201cc0390451 0xd41144045808a 0x4360b48228806b) (w 0x8a2087c1650451 0x1f2c11441118f1e 0x49e2358228824b 0x8a20a3c8e90451))) (q (q (w 0x1d6c11440438086 0x53641882288293 0x8a20a7c1870451 0x21f411441518a6a) (w 0x5863b5822882bf 0x8a2079c0f30451 0x4d408a41658446 0x5a649c8228822b)) (q (w 0x8a20b8c2db0451 0x3ac114405180a2 0x5ce4a8822881d7 0x8a20bbc7190451) (w 0x1db411440ef81de 0x3a60748228830f 0x8a200dc01b0451 0x23c411441898356)))))) (q (q (q (q (q (w 0x67e49282288317 0x8a20d1c13511a1 0x4d404d416782ce 0x6961a182288137) (w 0x8a20d3c86b0451 0x4d431d41ab8642 0xf601e82288373 0xeca0dfc13505f5)) (q (w 0x1044a24135826a 0x74e16783b08383 0x1bb2056c0ad0bad 0xe9c22341d383a6) (w 0x1a1401e41d7875a 0xb141c785b2807b 0xc0c0f641f38cbe 0x90c0bd818c83ff))) (q (q (w 0x2ec04d417b8482 0x564217418d854e 0x1a240b186c28403 0x159429f86a70d96) (w 0x121c3624163872a 0x84e00287a88423 0x31a110c6f70b2d 0xf8c13740c78192)) (q (w 0x47c4578029051a 0x5de22a81768193 0x17f4111c0130c09 0x13d40a64229800a) (w 0x4741e883bb03f6 0x153432b864d0ca6 0x5360bb8229092a 0xeec06f81fb01b5)))) (q (q (q (w 0x1e2c35386eb0cb2 0x53402486a90d4a 0x12542a68229008a 0x107c2fe414d82ee) (w 0x1420bbc14d000a 0x5360a68177083e 0x140bbc46d0bf9 0x5360a68197029a)) (q (w 0x16cc29c880b1049 0x163c2ab84950ade 0x464053422b858a 0xf840dd83db082a) (w 0x9842ef864f0c8a 0x25e2053c30d029a 0x90c301882501da 0x17fc0a6849b045a))) (q (q (w 0x46600285b30a72 0xfcc1af82550115 0x159408c86771266 0x17fc24b83950a06) (w 0x29c20f814d000a 0xc32045c0a70316 0x3642dd40a7800a 0x36c33b897f0376)) (q (w 0x24a41dd80df03f6 0x12541e8839f0a9a 0x17fc306860b0c1e 0x22e045814d000a) (w 0x52406cc19510b1 0x11424d8031003e 0x29c20f80a70116 0x36e23680a68117))))) (q (q (q (q (w 0x4c053408b8116 0x53615383b48233 0x16ec01b80bf06e5 0x534309804b0596) (w 0x17fc08c8605054e 0x1072025c08b000a 0x9f411683e707f6 0x155c02182a705da)) (q (w 0x1834305839f0b1e 0x14045804b0452 0x12e133808a8087 0x1e2c348822b0d4d) (w 0x126c11680130cc2 0x53601b80450233 0xa9c4af80d9043d 0x29c045804b029a))) (q (q (w 0x10a025c043008a 0x46206cc0a70316 0x12c06c8081006e 0x10c02280a70116) (w 0x29c23680a7083e 0x11603782ae8087 0x1c0c025c06f0891 0x17fc2fc86070c16)) (q (w 0xf840e080050c1e 0x135428b406f8086 0x17042ef80b90c9a 0x17f415783950376) (w 0x10c00286450cae 0x181405e87088117 0x9542dd85d9017e 0x17fc30581590e26)))) (q (q (q (w 0x36602180050c1e 0x3f4383828105d5 0x1a9c0ac87131082 0x198435486a50f16) (w 0x10c24a854d00de 0x1f9c12a85b880df 0x2d405c80bb0b86 0x10c045804900de)) (q (w 0x107c06c804101b2 0x14076406f8116 0x366061859a8117 0x6ec0ee85bb02ae) (w 0x17fc021808b0bb2 0x22e002839509f2 0x88a076c3a31439 0x22e00285fd0116))) (q (q (w 0x4661168707083d 0x1dc38281230721 0x12f40dd8255066e 0x278a03bc5b30e6a) (w 0x249c2ef81bb0eae 0x10c1ca84f90c8a 0x28c40f941238116 0x53617680b5045a)) (q (w 0x1e8c0ab815b0b85 0x11543378333029a 0x4c330841f031a 0x1bc002804304ca) (w 0x4aa0a6c08b0246 0x1c44211858d02aa 0x2874095c6ad037a 0x187c1f0842508aa)))))))) (q (q (q (q (q (q (w 0x13e4021841f02b7 0x1bc00983950afe 0xab20c5c123029a 0x83c46781ef06e6) (w 0x107c13e80b5031a 0x10c01b818b054e 0x62e045812300de 0x1ab20cac0130245)) (q (w 0x7062d488cb01da 0x14e405a80b90159 0x634255857f0b66 0x70420f84550666) (w 0x5340c5803b032a 0x1bc24b839509f2 0x536021808b0246 0x4c33080b90b85))) (q (q (w 0x126a0c5c1230116 0x1a9c35280fd0232 0xb54030821e8233 0x2e40fd88cf0fc6) (w 0xa9c040827d083e 0x16cc299806f0232 0x48c0a6818b0026 0xd9a037c0430116)) (q (w 0x2e42594081917a 0x1bc010803b0102 0x125c272818b0026 0x10c0a681230116) (w 0x10e00281770077 0x192a037c46d0075 0xedc13281ed006e 0x6b401d83030c9e)))) (q (q (q (w 0x1be037864d0076 0x11b403782d10085 0x294302403b8076 0xd3a021c03b000a) (w 0x2dc2e2406f85b2 0x10c01d81310f92 0x15dc3e4408185ce 0x10c01d80810262)) (q (w 0x196c234864a8103 0x11b42fa88c68117 0xe542b286810c9a 0x20401d80430d52) (w 0x20614482628087 0x16ea08cc2b70085 0x166c02181238186 0x159430083d10dee))) (q (q (w 0x183c01d860b072a 0xf44110414d800a 0x2e42e780b90b8a 0x5341ca85650086) (w 0x53402180bb0076 0x171410185ce82ef 0x5dc41d418b85aa 0x462021c043029a)) (q (w 0x166a021c04308da 0x14e30088d300a6 0x6f4279854306d1 0x2f42dd411986be) (w 0xc0c11240bd800a 0x181414580050c0a 0x166c01d8601017e 0x142dd8005017a))))) (q (q (q (q (w 0x4c0618604817b 0x28740a5860c829b 0x16442a7860b0c02 0x5342cd87cd09a6) (w 0x13e430380430bfa 0xec2dd85f9072a 0x14320bbc455000a 0xd341a5840b033a)) (q (w 0x184c109816b0906 0x1d64305842502ee 0x1bc42c8854f0b1e 0x166c0ae84a5092a) (w 0x10c2fe85bb029a 0x6ec30385f9082a 0x17f420f80050bfe 0x2f42ec846d000a))) (q (q (w 0x11920a6c0050bfa 0xd1c1c284af0506 0x129406186051046 0x1cd40ab81550b36) (w 0x181c2fc85b3082a 0x1430085ff0376 0x2f42ec85bb0076 0xd1a002c005029a)) (q (w 0x5a449840bd894a 0x2dc34285c10022 0x4602180050072 0x120a01cca1d0085) (w 0xd3422c815d0816 0x1ab42d481dd02d6 0xde4330861f0bd2 0xe5427c853f0afe)))) (q (q (q (w 0x1dec02184250076 0x4c2e4414d8162 0xf840a6805102d3 0x1400884550072) (w 0x1f34269814a8073 0x1a9435385a90376 0x1a8430f86810bd2 0xe5427c80130cc2)) (q (w 0x2c401d85910a9e 0xc0c04b414d80a2 0x1440a68168812f 0x4601c80050022) (w 0x177c01cc1e504a9 0x93c116864b010e 0x25dc48683ed009e 0x196c50e811d0caa))) (q (q (w 0x15fc2ac88230232 0x194c1ca85910a7e 0x185c327864d0c92 0xec22a80430c8a) (w 0x198430f812a829b 0x15fc27c8043084a 0x10c50e8013072a 0x440a683e108aa)) (q (w 0xe42f4412b800a 0x187c330847b010e 0xda416b81ea8073 0x6f42428445042a) (w 0xe4356845906be 0x3f41f6822d0462 0x1a943c586a7121a 0x1984350861f0d02)))))) (q (q (q (q (w 0x153c1ca857f0aea 0x12542b785910ab2 0xc31b40398076 0x55c145811f0286) (w 0x4c01c40038052 0x14008814d0256 0x21e009814c8073 0x56c3c58a010d4d)) (q (w 0x10c33086810d22 0x15641ca857f09f2 0xe4043803b0b22 0x36c008c0050022) (w 0x21e0f583688073 0xacc18282d303ba 0xa04128832f02de 0xedc3aa81310b3e))) (q (q (w 0x46432d85750022 0x13e42d987351046 0xec32483950afe 0x185c327864d0072) (w 0x4206dc0430c8a 0x1ba06dc0db08da 0x151431b83851046 0x13e429f866506be)) (q (w 0xe5401481570516 0x193c32686490b42 0x36c236803b0c8a 0x1be01c8011062e) (w 0xa2c0db81bf0d61 0x2cc2d089e30052 0x177c41181190cb6 0x13e429f857f0a3a)))) (q (q (w 0x192c1ca859100ee 0x185c327864d0c92 0x44002803b0c8a 0x11b403780390086) (w 0x2ec00240118022 0x2d400240298022 0x257423b83ba8073 0x17142e78203073e)) (q (w 0x3c40485d1057a 0x2d401d835508da 0x4402180b90b82 0x14cc2c8854f000a) (w 0xf8b66 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139527816330846322),(1,91283934860093895039377425),(2,1523870),(3,34760417793609768758427679),(6,481941791085027342),(7,139102919278707),(8,15033909363),(9,15436537953),(13,113811735666734),(17,911161349783889534680591474722),(20,12483436659),(24,15436734619),(26,9731956782),(27,1794255),(28,15101018269),(29,1695930),(30,1085481321864765486),(31,10671480878),(33,1966266),(34,4868228952531570629819758425792546),(35,4612194985115376099362),(36,131956831871073),(37,37480869849652354835931170),(38,1657386792527913007),(39,109412029908202684592807978),(40,12215115822),(41,4178567610930157226200157911375902),(51,14564114547),(54,9335137998014946549874),(57,15975330754186642186254),(60,1134986279256858703),(61,71282001464426952600162092114751111174),(62,12987642866953648455777),(63,131956429406390),(64,62128917176367),(65,1085481322938507406),(67,30226244885683269959802914),(69,1135026965079400528),(70,8670956116774760177821),(72,129207314407539),(75,981897978934591585),(77,76473450479729094610018351),(78,1085484072321990798),(79,9298167940976408625341),(80,309515234700982516813815472134),(81,8671005666267541217487),(82,1080977170870575134),(83,12483739694),(84,157232243359758),(85,4169414564054959407135),(86,7708172398804795224882216386322491),(94,30226724577590379737792541),(98,13651108587333000847410),(99,166042362306595),(100,911224825362320089969479507985),(101,37783212012043701418991707),(102,100616656707630),(103,222108060057634),(104,1139534413333717165),(105,454634856566628979584445507787116612042766),(106,9335092956520511045839),(107,15771983918),(108,1013396787844857872),(110,12081004712),(113,129205167022126),(114,161635054706694),(115,96768433111086),(116,1085494515199189038),(117,1080966727187955758),(118,139104396075191),(119,8486322025807008301102),(120,1058448727105191982),(121,8597218666330316947502),(122,1139543212648169641),(125,797231703320035375),(127,7342497225312352008643822783447046),(128,12550758446),(129,1342130966965354539),(130,58830449360938),(131,307043890308155357140560953378),(132,113813010128911),(133,12618554831199376441414),(134,97318121644078),(135,97318390079534),(136,113812004274222),(138,8634062609383940841519),(141,130869909538296972991258638),(142,1053968768856645731),(143,1360130521329647633),(144,1135039057962623004),(145,123705662513182),(146,93469830922286),(147,842273196212117550),(148,1020100374992774985571289522205),(151,8670811987840037240947),(152,794704),(154,131956495228975),(159,1360149213027319846),(163,846779546095403054),(164,932332544376094766),(165,108209708058997440285106222),(167,1085468126920122414),(168,103366643630126),(175,129207784661038),(176,102815008735278),(177,72544183289055319975493738),(178,1058448729051488302),(179,132503232192558),(181,563013181514407965),(182,4198810400407996493905700227252252),(184,1058448728715903022),(185,1062978719843835950),(188,168229171781650),(189,72846451641951274944553075),(191,102816485367922),(192,986391685038006431),(193,134702389682291),(194,7464798306197866507230833546158177),(195,9335137998013403193390),(196,851283145722650670),(197,103371644061222679497039894),(201,130307833176253),(203,15503450158),(205,106394327572168923472429200),(207,1058470169796747310),(208,3689569516964456579078),(209,131951059501103),(210,1035941726299537454),(211,9298240006267967332398),(213,139100771557422),(214,1892466),(220,72540862289556782375493646),(228,37480390031619712386088988),(230,6899906535768945041562),(231,1139543211641364653),(233,71032693928104962354176114),(234,15034097846),(235,203417369485362),(236,38883610500587131393532508959733440518),(239,34760307099634528222986271),(240,32040223946947669793529928),(241,1085497266796888209),(242,4575283464424082759714),(243,2332739578539458082276755523616802),(244,203424281813093),(246,34760380900124920679956558),(248,7600878292668575506474),(250,1135030266030899288),(251,4612203994514123972650),(252,14228750536),(254,1013423178070089743),(255,4243210559097280356430),(256,1657386792527921199),(258,8634112174262502154254),(260,1139534415280079048),(261,510086306922568621003150917702),(262,1085494517682487497),(264,8855491124144945102947),(268,123707272863804),(269,9298244509318174744777),(270,123709286916303),(275,120960977600719),(284,99740291237820985482928147),(286,842273747042099354),(287,1058459725644046478),(298,3959816221),(300,3394610782210705539086),(301,4169432588351825379376),(303,1085495068377850032),(304,15100985501),(305,62128917184559),(307,1139543212648349811),(312,83572547788847),(314,9335137998013872963760),(315,63228026224662),(316,936862535235256395),(330,4169414546461900922894),(335,132505379938511),(343,131953609637935),(344,104576326629737570018746397),(346,1085494517279621265),(348,8265069148673967251487),(349,56630151036942),(355,1499233),(356,1657386792058101839),(358,12766061198457352970266),(359,120410819158130),(360,15100985503),(366,842273747646120104),(367,819742553691848846),(369,120410080493683),(375,15054128499942016950351),(376,70730646661362233630933022),(379,1139540460714754163),(380,16443531378),(384,120408000118899),(391,9335137995265295384776),(392,123709890977992),(393,129207382007967),(399,1558296054712647754),(402,50032745373715),(403,1080990368232030255),(408,819752444262473759),(412,1085497266461343889),(414,563013732679770189),(415,5755947164180304060476),(419,15052993577442286829597),(424,511814922321583993191346826418778035388497),(425,886435798775263854489156403279),(433,623992510003771162463199420446),(434,4169428075405744930830),(436,1819509228327788578),(442,68725987049532),(445,9335137990317962666160),(447,83572547878959),(448,12765628834750780792858),(449,579425459663894030720105799722),(452,43433863667734),(457,193520556802128),(458,413),(459,1139543212648005808),(462,68727195058267),(465,1859767),(471,1058466322848104590),(478,123155973906528),(479,1008927827197239452),(481,9297978731511298220092),(494,1085481323140030609),(495,76171219020333935337275560),(501,8855364983771751915550),(517,4132561623149539852322),(519,14315231909132372639788),(522,491568),(523,842268248410013742),(527,1499250),(528,132503030833198),(533,124808731189362),(536,15235178610),(541,202317723639856),(548,7583793199),(552,14161436786),(554,15436898419),(558,819698566112337951),(559,1139540462795399282),(563,15975330753636013957137),(564,68725987041360),(567,15436529779),(574,1139539910891774067),(586,420),(587,432),(588,213857293451270),(589,126457730384014),(591,213311967035426),(592,222653386473478),(594,224856839127074),(595,131956429217904),(596,3514655),(597,3547451),(599,6510313560),(600,8634058098081557733406),(604,76473413581726354863652979),(605,9335137998015282348220),(607,6107160595),(611,3948053617577990176774),(612,3547423),(616,100065826971676),(617,3186983),(619,3186987),(621,62128917250127),(625,3481903),(626,3547439),(627,517970588104065103),(628,3186995),(641,3547457),(644,76473081499811628373688435),(645,4575306002766809038945),(646,1837523629186318408),(647,2080555022),(648,6973711533054597242971),(649,8389001245),(650,53332421574685),(655,3514703),(661,76170591758937148277653564),(663,3800479664988381044754),(665,3514711),(668,3514715),(670,261236818215845894),(672,4612203985717024194620),(675,120409073770611),(676,8389402715),(677,794716),(678,3449191),(679,3481959),(682,14942074387581001416719),(683,3416427),(684,3481963),(686,842273747041992818),(691,1139534415481438323),(693,2080587798),(694,3416435),(695,3449203),(696,916146359718113031114648567858),(697,138550679412765),(699,131952066830448),(700,13960339611),(704,436899747295887408),(711,416),(712,424),(713,12619077197076688879623),(719,23623114844),(728,916146359718112997029787877392),(729,428),(730,842273197286178931),(735,247617327702812479853590470685),(746,9334894774494520754291),(753,1139531664151781490),(776,517973337956999210),(784,450385803542257681),(791,129205167079583),(792,1747451634289860642),(793,1747465381607759906),(795,6510280784),(799,102816485294234),(801,100067639132328),(803,37782621648672199597858850),(812,13208386732862775025702),(818,53331616178190),(822,100065222729788),(825,517972787932479526),(826,792727004046802990),(827,113809185431598),(828,63779392733266),(834,132503030603822),(842,7626473246915828768984949636587554),(843,1135033560404377661),(844,104580385413383375624757279),(846,166029410197518),(853,9335137998011993661554),(887,270241818246070289),(892,1693417239149863000),(894,120402764980251),(896,109415904228889360551731242),(905,62129319837744),(909,8855419025868775497821),(910,1139544862318485692),(912,270241818246037521),(913,1771099123350428139534),(921,111834936455230239596232720),(922,3514721),(926,1630397080533745738),(932,96768432914478),(935,1139539913106481325),(938,15033876569),(952,1139534415481421978),(953,3416411),(957,138550948626493),(958,1585320401255915597),(963,8633787858466026315806),(965,8634112177563386011744),(968,1085497268004847784),(980,1134993975368638494),(982,15772434587),(983,1666400589322010674),(984,15772434575),(985,1139543212648317098),(988,1139544862318485724),(993,43433863667738),(998,14316114608058978811921),(1005,1085497268072161425),(1007,1135020363647705166),(1008,1085491220020134095),(1011,131951059410991),(1013,13577366650333239574575),(1017,1085497268005109960),(1020,13208386732862775025743),(1021,1450044),(1023,1139544861244612796),(1024,819734300173000719),(1025,1548336),(1028,14765744338),(1030,1441220607818981405),(1035,9298244509318241820880),(1036,1139540460647653546),(1040,13577312604388730871887),(1041,193520556695625),(1042,1558308699096301594),(1043,132503030800430),(1045,68725987041368),(1047,113810125045910),(1049,15436734635),(1051,9335137998015349260457),(1054,1288079523287638030),(1056,1612350795918622790),(1059,120410617757883),(1065,96768433020974),(1067,13960339654),(1068,93469629595694),(1070,129205234262175),(1071,100953607963565375965708302),(1073,1842040973782655010),(1085,15638249671),(1088,9298240006267967471818),(1090,1058448727910498350),(1092,916146359718113004726369271838),(1093,132506990485703),(1094,1288055334031802385),(1100,12322780866295170981919),(1105,26391433527310),(1107,123708883738702),(1108,986391685037899935),(1113,1135011021960085660),(1116,63779392602162),(1123,123155973406736),(1126,15100985489),(1127,15436816583),(1129,927828394320977935),(1132,409871001766641678),(1133,1040445326933418126),(1134,1008892086827352125),(1145,1008893738108059706),(1150,104580717454789900361424922),(1151,100066028134448),(1153,12618608887593540714578),(1155,9335151511563211866284),(1157,1548465),(1159,1058466322915647630),(1162,15033630809),(1166,1080977172481187921),(1167,927841589400035343),(1172,13208386729564038815782),(1178,1135033563760001095),(1187,103371422700243763445039126),(1189,12617998514),(1195,8855364983772758269967),(1196,111613048217770),(1197,129207314825403),(1201,13960339627),(1202,1080990368231456839),(1203,1035941174596657182),(1207,175930249445405),(1209,8265123242997524987979),(1220,103366643761295),(1223,927841588460380186),(1240,1139543212648169648),(1242,131956496015472),(1243,1657386792527724591),(1247,139104597016669),(1257,1085494517682217105),(1264,1842027227269840925),(1265,1441251945980854319),(1266,8265136755452319170704),(1294,139104396075234),(1298,129207784521915),(1312,842273747041992855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x120c1a6814b0815 0x57422c816b09a6 0x17142cb85d70f9a 0x16e42e585cf0b7a) (w 0x1dec20a846d0b86 0x13e42bf854f001e 0x109401d83950b22 0x2e42e080b50052)) (q (w 0x1be00280110086 0xa4007877b06fd 0x1405c806f0072 0xe4008400f8022) (w 0x2e405685c28053 0x115424b84ab143a 0x15fc2d985390052 0x10c008800f072a))) (q (q (w 0x2e40024039800a 0x1be01d85c48087 0x170c2dc82b10b8d 0x10c03780390ba2) (w 0x4401485b30a72 0x44168846d001e 0x24d4339400f800a 0x1682008c6c90d9e)) (q (w 0xe5425a864f0006 0x1924059849709ca 0x29c002864d0076 0x12bc0aa80bc8007) (w 0x1d5431b828704aa 0xec324864f0c2e 0xc2ef864d014e 0xb4400240038c8a)))) (q (q (q (w 0x3c20f40038006 0x160cc80038006 0x1934410847709b5 0xe542b286570c92) (w 0x5cc1fc83fb0486 0x3e00180e308aa 0x195c32680370309 0x159429f83e108f6)) (q (w 0x1fec0c44029872a 0x38c0d781b5036e 0xa432940398006 0xa421881a68053) (w 0x3e001800f0072 0x57a014c1a50005 0x3e007841f08aa 0x194a01cc183120d))) (q (q (w 0xa01dc65b03ee 0x5fc001404382fa 0x1de0e5800280df 0xa053c1130005) (w 0x24c0014095812a 0x23e04780028127 0xa056c1a90005 0x21400140898112)) (q (w 0x2ce0d78002810b 0xa05ec1b30005 0x74400140db8362 0x3f60da800281c7) (w 0x5e2081c0050205 0x4040014113800a 0x44608880028203 0xa08cc74f0005))))) (q (q (q (q (w 0x211c001412b8a22 0x49e09380028297 0x23ca0a6c8a90005 0x51c001415b800a) (w 0x57623e8002828f 0xa0afc8850005 0xb740014169882e 0x5be0e6800282d7)) (q (w 0xa0b9c95b0005 0x140e4417792b2 0x5f62a3800282f3 0xa0a8c1510005) (w 0x594001416182c2 0x5fe512800282cb 0xa0c1c55d0005 0x5c400141858c5e))) (q (q (w 0x636520800282e3 0xa0cac8190005 0x252c001408d811a 0x3ae07580028333) (w 0xa0c3c1870005 0x4bc001419d847a 0x69642e8002825f 0xa0c4c1890005)) (q (w 0x175400141a78b6a 0x34606880028353 0xa0cfc19f0005 0x1429e41af9312) (w 0x6ce0e780028363 0xa0dac63f0005 0x6ac00141818302 0xe07880028357)))) (q (q (q (w 0x372002c00501fd 0x19b432b40f1824a 0x16408e844a81ff 0x5a4078412580ae) (w 0xdc03f4169836a 0x1a043fc86a68377 0x16442a780490d4a 0x6ec01b841f01d6)) (q (w 0xc0c481400f801e 0x196c22c84448377 0x1fec0c441bd823a 0x62605980fd036e) (w 0x214a0dfc8270c85 0x97c04f41c19216 0x52c19582cf06f6 0x51c3a480f30032))) (q (q (w 0x624037816710a6 0x1be007810108de 0x1e635680790d1d 0x27e080819d01cd) (w 0x209c0b5880301b5 0x3c04f81530842 0x195a007c09500de 0xff432d406f8786)) (q (w 0x27e32a83830cae 0x16fa0a5c1b70179 0x193c32585df0256 0x6dc07185fd0c2e) (w 0x193400781510313 0x72618181f4833b 0x676326800f033a 0x22a0e5c2c90d05)))))) (q (q (q (q (q (w 0x13c324408b923a 0x11ec0b186530c96 0x156407b80d7013e 0x13e014800f0b22) (w 0x6a40c480390165 0x67422a87ad009e 0xa4007808b001e 0x11ec28586528073)) (q (w 0x195c1ca85650396 0x14fc03e80390052 0xe6014800f072a 0x13e33f83530d35) (w 0x192a01cc0390c99 0x1f62d98539104a 0x1154218801d02e1 0x7606b87b3030e))) (q (q (w 0x192c41584750195 0xf84212865b0c9e 0x19340078039003a 0x192c3aa8514803b) (w 0x3c0d5808b8bbe 0x218c286409f8c9a 0xc2418383750197 0x20ac19a84690522)) (q (w 0x193c325865b0b42 0x27c01c803d0c2e 0x76201cc64d001e 0x208c11a877d0b26) (w 0x185c32a86490eaa 0x14cc28f83950a7e 0x6ec32582bf0b66 0x3c2fe85b30a66)))) (q (q (q (w 0x76326801d0072 0x11543d687b10005 0x3f201cc01d083e 0x3140ba81010036) (w 0x1a4435284950ade 0x3c01c80130d4e 0xc0c0ef401b803a 0x27e009801c807b)) (q (w 0x14016820711b1 0x1e2c4b98681064a 0x181435286910d4e 0x6c2c88559013e) (w 0x7420f800f0072 0xe0200dc051000b 0x245413b401d866e 0x56c0a4806100d2))) (q (q (w 0xb620f80130d22 0x139c1dd84710cf1 0x107c1cf854f058a 0x80c34886a70b22) (w 0x1a040b280398d4a 0x14007802d0026 0x114407e40058036 0x5a2007c46f0202)) (q (w 0x3c196801b8032 0x1bc32a400f8202 0x1be33b80fe805b 0x9842ef896f0cb5) (w 0x177c0fe883c813f 0x16cc254864b04c2 0x52625882ba81ff 0x140db82190cad))))) (q (q (q (q (w 0x18020adc101017a 0x10f414080ff040a 0x10c40798021033e 0x56c0b3816901de) (w 0x4040da80fd0052 0x3e002800f08de 0xee32a803b0cad 0x142fe88cd131d)) (q (w 0x3e007802900e2 0xa630583630c01 0x2ca007c051001d 0x11543d840519006) (w 0x35c00780030306 0x3c1d187ac8007 0x54c08840038006 0x35e0a881b7082a))) (q (q (w 0xb8a077c16b01f9 0x3c08081830036 0x9c14682048037 0x10540a980e6804f) (w 0x3f40db816b019a 0x40400280d1017a 0xcfc00840e7801e 0x60c06f80cd02de)) (q (w 0x5aa008c0bd036e 0x19d2066c10d021e 0x1ccc0668011006a 0x3f40ba8571004e) (w 0x15bc0738029009e 0x60c2c884950a9e 0xc06b801b0202 0x3ba008c00f01d6)))) (q (q (q (w 0x54c1ef401b81a2 0x6c05e81b7082a 0x440018101029e 0x2ca008c00f000a) (w 0x6e00881010382 0x6c02180ad0971 0xc008800501a2 0x16007841f001e)) (q (w 0x12a4054802110b1 0x1ea417840278b66 0x1c40c880268053 0x5d401480110202) (w 0x3c00180050036 0x372001c00f083e 0x59c429400580ee 0x404001801b0086))) (q (q (w 0x3f2001c011001e 0x52c20a40118202 0xfc0c7867502a6 0x3c080801102c2) (w 0xe001808f0006 0x3e09085730059 0x4600181270359 0x1d5432683490a81)) (q (w 0x1ab200dc65b0bbe 0x7b201ac69f007a 0x193c325864d0eaa 0x118c10e8508807f) (w 0x9941db803f120e 0x13e4c785fc807f 0x2b642b83c5102d 0x57a04ac0950021))))))) (q (q (q (q (q (q (w 0xf2c01340b38796 0x4043d680710bfa 0x3c2013c0030022 0x6dc0d4807700de) (w 0x12e2016c1b7005a 0x25401681a9007e 0x3c0018101004e 0x3e01380110112)) (q (w 0x254008807111f9 0x9c00785b30a72 0x1eb400a80b2801f 0x51a00ac0030022) (w 0x10d42bc4005800a 0x6a400281bf032a 0xe6a002c00301d2 0x6c15380ad00ce))) (q (q (w 0x236c42c4027836e 0x22401381af02ee 0x4040078011000a 0x13a002c0150006) (w 0x4403888530d0a 0x6b40028101001e 0x16001846d0006 0x3e35688dd0a55)) (q (w 0xe00281970005 0xa002c1b7055e 0x4240394011864e 0xfbc0ac8327136e) (w 0x159424b82f707f6 0x36c0ba81d7072a 0xc2fe858f0ada 0x10ec0228652802b)))) (q (q (q (w 0xe542b28159018e 0x52013c59109c6 0x12e200ac657000a 0x5400282f7025a) (w 0x4601b8010800b 0x14642aa833d0471 0x192c25280cf08b2 0x5640e2843b0282)) (q (w 0x159415780c7004e 0x195c2c884e3072a 0x442fe832704ca 0xec07b800307c2) (w 0xaba002c00501ee 0x1600280030296 0x79420a401184ce 0xfec12782f7036e))) (q (q (w 0x5623d8611020a 0xb609e813700e5 0x49401dc00b098d 0x12542b781390a1e) (w 0x193c01683c10caa 0x16442a7811d092e 0x84041403f8ca6 0xfc22e811b0c92)) (q (w 0x5401683c103f6 0x47432a84670b42 0x125c30b864f0ca6 0x17f400185910a9e) (w 0x103a008c0050022 0x414070824f0932 0x164427181450c22 0x116327852e807f))))) (q (q (q (q (w 0x114027c1030289 0x1540aa863109ae 0xf8428780a900e6 0x12a424b864f0c2e) (w 0x1162c884e30b66 0x192c13d822d0649 0x247c05083af0556 0x168402280210056)) (q (w 0x17f4022c65b0c42 0xc30b864f0ca6 0x6c2002c011000a 0x2c339406f80be) (w 0x111c287806f01c2 0x6c2037c4950ade 0x111c02f806f0056 0x196c08e84590caa))) (q (q (w 0x185c32985fd037a 0xc00284950ade 0x11ec01140058022 0x14ba008c64f0c2e) (w 0x3dc116813f064a 0x196c0da8881038a 0xebc11f864b0022 0xa54010891f1002)) (q (w 0x194c2fe86570892 0x11541f086170c9e 0x138c1ca8565000a 0x412008c0030b22) (w 0x4f40fd828104f2 0x153c32c88410e26 0x247c041c0210b22 0x47432a829502b2)))) (q (q (q (w 0x193c32985fd0cae 0x4600180110c2e 0x17f43278617008a 0x272022c0030ca6) (w 0x12ec010891f1116 0x3dc0a984630282 0x1ecc20883970e3a 0x1644271804500ee)) (q (w 0x4400284550006 0x3e4092852e808b 0x138c45181430a1e 0x22624a856f0b22) (w 0x9ec116873d0369 0x8448f88010556 0x19542fe85910ab2 0x6f422c806e812b))) (q (q (w 0x12542b7865b012a 0x4742fe86530c2e 0xb433940958caa 0x9f411681fb07da) (w 0x247c40082ab04f6 0x156424b80890042 0x17f4329864f0b22 0xf02044c655023a)) (q (w 0x494250852f0016 0x15bc2c8854f0a1e 0x4e4083409d892a 0xda404e80ad8276) (w 0x25423d808902aa 0x194c2fe811d0caa 0x4402286170c9e 0x282002c0050006)))))) (q (q (q (q (q (w 0x46012859d0b56 0x243c13d822d00f9 0x12a415580a90042 0x18842d986490b42) (w 0x185c32785fd0f86 0x9600280710006 0x193432582cd1101 0x200404f8037047e)) (q (w 0xa540ac8021123e 0x193c2fe865b0cae 0xe5429c84f90c2e 0x115400180250b66) (w 0x12a012c00500e2 0x193c30b847b07c2 0x99c32b80030ca6 0x5640414025804a))) (q (q (w 0x195c1558578808b 0x1954329811d008a 0x1f0c324888d0b42 0x132400280710152) (w 0x17f40128003092e 0x131c0f28700800b 0x167c01e832f0c96 0x194061864d0cca)) (q (w 0x1684287847b0b82 0x193c03986170c42 0x26fa012c003092e 0x7e42cf807708c6) (w 0x106c20c864d0c86 0x17044e983390186 0x1c402a80250c92 0x16840a980a9056a)))) (q (q (q (w 0x1cc2ab84a90e6a 0x16cc24b850f0c42 0x185c2fe80050b1e 0x9600186550c9e) (w 0xc32786170529 0x17f4012804b8cae 0x42c1978226804b 0x19343aa81fb0b3e)) (q (w 0x8415580d504fa 0xe5429f85fd1002 0x9448f85b30a66 0x1ce0018067000a) (w 0xf40b689e1068d 0x1934131859f0526 0x185c23d85c10186 0xc22481590c9e))) (q (q (w 0x14fc0398657007b 0x8448f8801072a 0x9600185fd004a 0x1ce15380c30135) (w 0x26c413a80770c85 0x12c0ae8331106e 0x17f40018649123e 0xa03bc005004a)) (q (w 0x193c30b85fd052a 0xcbc095849080fb 0x185c326875503ce 0x192c2e080730113) (w 0x1f432b8411006e 0x941f083b70006 0x1ce002807704ca 0xf62d987350079))))) (q (q (q (q (w 0xaac3ed82090111 0x192c01e86570822 0x1cc0108801006e 0x19c2fe807704ca) (w 0xedc001802507c2 0x131c0a24021800a 0x1d544118694804b 0x117439a857508b2)) (q (w 0x185c1db85b3072a 0x109400186490cb6 0x18842d0403d8c9a 0x185c2e0803d0186) (w 0x247c02580030c9e 0x842fe80050006 0xbf40f0831e807b 0x20ac1628217051e))) (q (q (w 0xdc3258469066a 0x16cc29c82650c9e 0xf84010865b007a 0x98440685de8097) (w 0x140c025864d00e7 0x8432d8003092e 0xa4c323859e8097 0x16cc39a87eb0892)) (q (w 0x185c32683950aca 0x195432d86570c9e 0x125c281804b00e6 0x8432d80030cae) (w 0x177c0e3801a8097 0x196c121820d011a 0x6c2a4864a8037 0x200200dc65b0c9a)))) (q (q (q (w 0xb142e082590186 0x177c325832f00ea 0x6c130817b0fc2 0x167a00dc0670006) (w 0x19343aa813106a2 0xc4434c407388b2 0x14e4039821b0fc2 0xe542d9853f0aea)) (q (w 0xf402584250036 0x8403385fd0cb6 0x11b4002c005076e 0x2ac01186868037) (w 0x159422481590876 0x18c0694021872a 0x1b14287800712ca 0x8435b89570d16))) (q (q (w 0x125c28f84e5018e 0xf84001847b0b66 0x10ec05540218036 0x8e1ca856502b2) (w 0x1b14003896501a5 0x1f0c02a80230d6e 0x16cc28f802f0712 0x13402386f8807b)) (q (w 0x1a0c347868b0fbe 0x15d4063803d0d0e 0x125c1ca84e50aca 0x6c1f080030042) (w 0x14a01ec0a50043 0xf444b385bb0186 0x183c0ac801b0c16 0x8401e86050006)))))))) (q (q (q (q (q (q (q (w 0x11b402482b88043 0x142538003000a 0x188445385a4807b 0x31c0ac80230876) (w 0x125c1ca84e50aca 0x19e2011c03d0006 0x26d40dc404780de 0x8c35b862712ae)) (q (w 0x98a011c003007a 0x8c307860507d6 0x32406c403d8006 0x139428f85650b76) (w 0xf424b85b3072a 0x183c010860d0c02 0x92010c0030046 0x8e31884d301ca))) (q (q (w 0x111a012c69d0341 0x44c44c814507ca 0x8c274800b0012 0x24027400b8c62) (w 0x154318802509ae 0x147c005400982aa 0x1a7424a856f0b66 0x2e017849709ca)) (q (w 0x28402e805b0f5d 0x15bc2b5850f0056 0x16445c4023892a 0xac050402580ae) (w 0x12e22d8086807b 0x1c032806300f5 0x18ac10183890b66 0xbc50e86c90d7e)))) (q (q (q (w 0x1e1f0800308aa 0x840038a1d0d1d 0x19ca003c01b08aa 0xfc29784c7040e) (w 0x1e2c08d804d82aa 0x4c35086a70d4a 0x125c272802f0d3a 0x14e1c487c300aa)) (q (w 0xb8c170822d10bd 0x15e3b883550ace 0x46c1b480650941 0x125c272802f0d3a) (w 0xc1c487c300aa 0x147c029805703d2 0xbc24a856f0b66 0xc21287c300e2))) (q (q (w 0x46c1cf804c80a7 0x14c36486bf0d9e 0xe243e1869d00aa 0x125c2728425005e) (w 0xec339404d8006 0x1540aa803f026e 0x125c28780a90236 0xee1cf85b30952)) (q (w 0x54239802d1251 0x6640ba8043088e 0xec0568415036e 0x186c3478689073e) (w 0x15bc02686870d06 0x1c24b84950a9a 0xc0108425000a 0x2408d40078036))))) (q (q (q (q (w 0x26272869d0d5e 0xb602a820301a5 0x18c429784d7009d 0x139434e811b02aa) (w 0xeec10381b0807f 0xfc1d483a703ae 0x1f0c34e80550012 0x125c272802f0712)) (q (w 0xc24a856f0a9a 0xfc24b400987c2 0xf401fc023004a 0x186c3ef8023004a) (w 0xf8400486870d06 0x46a004c47b0006 0x1a7435786c30016 0x15424b84e5005e))) (q (q (w 0x11a005c3890f86 0x139434e803f073e 0x6c201fc459092e 0x1acc0eb892901c2) (w 0x1164005803f0752 0xe243e1869d00aa 0x153424b84e5005e 0xf2005c4950ade)) (q (w 0x1f7c01f8023004a 0x2c34386830c36 0x6c003847b0012 0x6c13340078006) (w 0x48c30240098042 0x166c25282ef0017 0x181c2fc815502ae 0x129417786048043)))) (q (q (q (w 0x17640e285bb017e 0x184c0108513082a 0x17e42d987350012 0x1c00186010c0e) (w 0xd542a586048013 0x19e415e8809065e 0x12a010c60b0f0e 0x166c00588230cca)) (q (w 0x1cd430385f902ae 0x2401086010b66 0x2e00180070036 0x1ffc19784af0c09) (w 0x10540db8475091e 0x6c01084570016 0x240a48009000e 0x1c00d860b0c02))) (q (q (w 0x11cc09e89288017 0x5d402182f1002a 0x2b420a81b70332 0x142fc86130016) (w 0x12542a687870c1a 0x6c30580030012 0x13a4319400b800e 0xa433c805f0226)) (q (w 0x1e1c005847b08b2 0x181c00d860b0012 0x1e00180070bf2 0xea41d582010d6d) (w 0x1154123817e8013 0x1e2c02282948017 0x2435286a90d4e 0x12e200ac3950aca)))))) (q (q (q (q (q (w 0x8606881990086 0x8e2d780c10d2d 0x96367839f0105 0x1b1436580ad0075) (w 0x840db81dd0892 0x1394063850308f6 0x12fc2d34021892e 0x484060802b0022)) (q (w 0x5640118025101a 0x188428182950892 0x31c02480150042 0xdc24a856f03d2) (w 0xc005849709ca 0x8441ce86d28023 0x5401080110d36 0x15bc024803703d2))) (q (q (w 0x125c27280c7092a 0x1c00d800b0006 0x18ac01a4011800a 0x1c00d800a802b) (w 0x2b40ba80508017 0x1a4401d80c51066 0x4c30f86a50d4e 0x15bc0f4842508f6)) (q (w 0xe743484021892a 0x8400a80130f16 0x5624a856f03d2 0x64c41980310179) (w 0x21ec46784370fc2 0xdc00a82a710ae 0xc008801b0016 0x3f2002c007000a)))) (q (q (q (w 0x22240ba88330062 0x6c24a856f006e 0x1600380050016 0x1e05b803305bd) (w 0x1c03580b10335 0xdc2d98735105e 0x1932005c07f000a 0x1c6c1c9401184c6)) (q (w 0x16cc39a80110d52 0x5614b85a08023 0x195c2e0864d016e 0x2c04980850022) (w 0x602005c0050006 0x140018449036e 0x15dc0d140118016 0xc0088181036e))) (q (q (w 0x19fa008c00b000a 0x1241db808103fe 0x261ca85650012 0x1a0435380c9118d) (w 0x15940db81a50012 0xe54224851f09ca 0x1400185b3092e 0x2c25380110016)) (q (w 0xa044b180bc8013 0x1a448a89470c6e 0x14cc0db882f00c2 0xdc00185b30892) (w 0x46002800b0012 0x1a6c02483b703fd 0xdc00886b70d52 0x23c005800904ca))))) (q (q (q (q (w 0xc040d34009800a 0x4609780048017 0x2bc03580b1012d 0x140d38017000e) (w 0x47c2d4400b8016 0x2c07b80070d02 0x13940028003034e 0x2440024007892e)) (q (w 0x6e16380068017 0x2c07683bd001d 0x1c00480050036 0x1a416385c88013) (w 0x1c002817d015e 0x4c01c86808017 0x1c004800b08da 0x69c0ea8962800f))) (q (q (w 0x55c2d84009800e 0x126c00f818c8017 0x14007c04108da 0x144178009000e) (w 0x7432a4007800e 0x193432485df0c96 0x1404780068013 0x4e00280bb000f)) (q (w 0x3b43f388030349 0x2ba00dc0050006 0xfd400c801d831a 0x6140d288b30266) (w 0x4c002801b014e 0x1c00280b50022 0x5f408a801c8023 0x2c20a401381a2)))) (q (q (q (w 0x2f407e81b702ea 0x62c03080af002e 0x14cc2b7846d0026 0x2ec00185b3092a) (w 0x144a005c005000e 0x2d42eb85b904e2 0x442e080bb0016 0x2e0018005000e)) (q (w 0x1704002800f105d 0x1c00280b90016 0x107c002c005011e 0x2e00281ac800f) (w 0x3e002841f0b81 0x247c0ac891d06c9 0x193432b86490ca6 0x4601b800b0006))) (q (q (w 0x54c0ab81e30b41 0x104422f845d0006 0x196a009c0050006 0x194c10180130416) (w 0x17f432687550c92 0x440058317000a 0x4e23385a08023 0x1420f80370021)) (q (w 0x5e0e4864c8023 0x2c00183e1004d 0xa3c065401988f6 0x11a418483070892) (w 0x1934325865b1056 0x6400186170c9e 0x1420f80110cae 0x1f0c18e82ba8033))))))) (q (q (q (q (q (w 0x192448f8755095e 0xc326864b0ca6 0x45c0bc401b8016 0xcbc07a85810c86) (w 0x38c0008491053e 0x11ec00285df0d56 0x7632786170822 0x6dc25d83bf0921)) (q (w 0x7404c83370b02 0x192c326800b0822 0xce42d0401d8eaa 0x6c00e815302ae) (w 0x6400884110006 0x4400b40198bfa 0x1e42008c0070032 0xc208806d01f6))) (q (q (w 0x2c00780c3000a 0x1405181d2802f 0xd9200cc00b06aa 0x168432b8649051a) (w 0x4d400c88d30ca6 0xd5408c800b002e 0x4400780030186 0x1bbc290802c802f)) (q (w 0x30c2d084670e42 0x247c32485df038e 0x193c32d82610ca6 0xc5c00780030c2e) (w 0xf8400b800b006e 0x135c08140178022 0x1bbc39181c3093e 0x30c2d0880102ae)))) (q (q (q (w 0x193c30b83e1001e 0x9842ef80750006 0x17f400880170c96 0x1922008c005083e) (w 0x1f0a006c91f001a 0x192425782bb0dfa 0x194c3268003123e 0x5e01b87550016)) (q (w 0x418783dd0c85 0xcbc14081b30bc6 0x4c400680e30cae 0x14fc045850b0b3e) (w 0x194c31083950b42 0x193c32686550c96 0xc002847b0c2e 0x600b800b0022))) (q (q (w 0x1684184812909a1 0x196c32586211056 0xe5430b864f0c9a 0x3c00180170002) (w 0x4a000c0070bfa 0x125c00186170c9e 0x17f4000800f0186 0x2dc0074001800e)) (q (w 0x12241fb40078002 0x92418980a70856 0x360c281a502e6 0x194a008c0b1001d) (w 0x54181825b07a2 0xc003864d0fce 0x32009c6570016 0x1fca006c001000a))))) (q (q (q (w 0xbe43dc83bf13ca 0x44208800d143a 0x23fa006c001000a 0x1e405885a102ae) (w 0x4c000800f001a 0x2e0058003000e 0x140c4f181db03e1 0x22006c003092e)) (q (w 0x3dc0a680bd00e2 0x140c4f181b7001a 0x442c784970ee6 0x2c00180070002) (w 0xdc045864c8007 0x2e400180010022 0x1420f8001001e 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h43 h55 h59 h60 h61 h69 h80 h95 h96 h107 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u43 Z1754 43),Z2757,Z3969⟩,⟨(R Z643 u5 5),Z2011,(R (R Z3198 u61 61) u64 64),Z4105⟩,⟨(R Z1046 u5 5),(R u43 Z2228 43),Z3618,(R Z1046 u5 5)⟩,⟨Z1274,(R u63 Z2396 63),Z3874,Z1274⟩⟩,⟨⟨Z300,(R u98 Z1828 98),Z2804,Z4002⟩,⟨Z722,Z2041,Z3325,Z4133⟩,⟨(R u18 Z1087 18),(R Z2299 u61 61),Z3688,(R u18 Z1087 18)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2511,(R Z3901 u27 27),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u69 Z341 69),Z1886,Z2912,Z4031⟩,⟨(R u80 Z818 80),(R u43 Z2067 43),Z3460,Z4152⟩,⟨(R (R Z1153 u31 31) u55 55),Z2341,Z3759,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1510,(R (R Z2620 u55 55) u59 59),(R (R Z3923 u12 12) u27 27),Z1510⟩⟩,⟨⟨Z512,(R u98 Z1943 98),Z2998,Z4056⟩,⟨Z936,(R u98 Z2145 98),Z3536,Z936⟩,⟨(R u32 Z1202 32),Z2365,Z3817,(R u32 Z1202 32)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2700,Z3945,(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u43 Z1766 43),Z2768,Z3974⟩,⟨(R u69 Z652 69),Z2019,Z3223,Z4109⟩,⟨Z1053,(R u60 Z2240 60),Z3635,Z1053⟩,⟨(R u82 Z1323 82),(R u63 Z2402 63),Z3880,(R u82 Z1323 82)⟩⟩,⟨⟨Z310,(R u98 Z1839 98),Z2872,Z4011⟩,⟨(R (R Z748 u16 16) u31 31),Z2046,Z3337,Z4137⟩,⟨(R u18 Z1095 18),(R (R Z2325 u111 111) u125 125),Z3697,(R u18 Z1095 18)⟩,⟨Z1479,(R u34 (R u18 Z2557 18) 34),Z3909,Z1479⟩⟩,⟨⟨Z363,(R u69 Z1898 69),(R (R Z2935 u59 59) u61 61),(R Z4038 u27 27)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u43 Z2080 43),Z3467,Z4157⟩,⟨(R (R Z1177 u95 95) u119 119),Z2345,Z3764,(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1525 u26 26),(R u123 Z2634 123),(R Z3931 u12 12),(R Z1525 u26 26)⟩⟩,⟨⟨Z544,Z1965,(R u127 (R u123 Z3055 123) 127),Z4060⟩,⟨Z950,(R u98 Z2157 98),Z3553,Z950⟩,⟨Z1214,Z2370,Z3830,Z1214⟩,⟨(R u34 Z1720 34),(R (R Z2722 u55 55) u61 61),Z3952,(R u34 Z1720 34)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1799,Z2781,Z3978⟩,⟨(R u69 Z659 69),Z2026,(R (R Z3227 u125 125) u128 128),Z4124⟩,⟨(R u69 Z1065 69),(R (R Z2272 u107 107) u124 124),Z3651,(R u69 Z1065 69)⟩,⟨(R u123 Z1382 123),(R (R Z2458 u16 16) u64 64),Z3884,(R u123 Z1382 123)⟩⟩,⟨⟨(R Z323 u5 5),Z1855,(R (R Z2883 u55 55) u64 64),Z4022⟩,⟨(R u80 Z804 80),Z2054,Z3382,Z4142⟩,⟨(R u82 Z1115 82),Z2330,Z3719,(R u82 Z1115 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3913,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u80 Z399 80),(R u34 Z1916 34),(R u123 Z2953 123),(R Z4043 u27 27)⟩,⟨(R u82 Z906 82),(R (R (R Z2114 u73 73) u97 97) u107 107),Z3493,Z4162⟩,⟨(R (R Z1181 u95 95) u119 119),Z2356,Z3793,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1536,(R u60 Z2652 60),(R Z3935 u12 12),Z1536⟩⟩,⟨⟨Z618,(R Z1983 u55 55),(R u60 Z3085 60),Z4079⟩,⟨(R u82 Z997 82),(R u43 Z2185 43),Z3591,(R u82 Z997 82)⟩,⟨(R Z1229 u96 96),Z2377,Z3848,(R Z1229 u96 96)⟩,⟨(R u98 Z1737 98),(R (R Z2747 u119 119) u125 125),Z3956,(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u34 Z1811 34),Z2793,Z3985⟩,⟨Z671,Z2033,Z3317,Z4128⟩,⟨(R u18 Z1077 18),Z2281,Z3670,(R u18 Z1077 18)⟩,⟨Z1447,(R u80 Z2479 80),Z3896,Z1447⟩⟩,⟨⟨Z334,(R Z1875 u5 5),(R (R Z2907 u119 119) u128 128),Z4027⟩,⟨(R u80 Z810 80),Z2059,Z3445,Z4146⟩,⟨Z1132,Z2335,Z3739,Z1132⟩,⟨(R u32 Z1502 32),Z2610,(R Z3918 u12 12),(R u32 Z1502 32)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1924 34),(R u60 Z2966 60),(R Z4047 u27 27)⟩,⟨(R u82 Z912 82),(R u34 Z2128 34),Z3500,(R u82 Z912 82)⟩,⟨(R u32 Z1191 32),Z2361,Z3806,(R u32 Z1191 32)⟩,⟨(R Z1552 u96 96),Z2679,Z3940,(R Z1552 u96 96)⟩⟩,⟨⟨Z630,(R Z2006 u111 111),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4093⟩,⟨Z1027,(R (R u43 Z2196 43) u59 59),Z3614,Z1027⟩,⟨(R (R Z1256 u26 26) u27 27),(R u63 (R u43 Z2388 43) 63),Z3861,(R (R Z1256 u26 26) u27 27)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2752 u119 119) u125 125),Z3961,(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u43 Z1763 43),Z2761,Z3971⟩,⟨(R u69 Z646 69),Z2013,(R (R Z3199 u61 61) u64 64),Z4106⟩,⟨(R Z1048 u5 5),(R u60 (R u43 Z2229 43) 60),Z3619,(R Z1048 u5 5)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u63 Z2398 63),Z3875,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z305,(R u98 Z1836 98),Z2805,Z4005⟩,⟨Z724,Z2042,Z3327,Z4134⟩,⟨(R u18 Z1088 18),(R Z2300 u61 61),Z3689,(R u18 Z1088 18)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2538 u81 81) u97 97),Z3902,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u69 Z342 69),Z1892,Z2922,Z4033⟩,⟨(R u80 Z821 80),Z2070,Z3462,Z4153⟩,⟨(R (R Z1154 u31 31) u55 55),Z2342,Z3760,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u32 Z1514 32),(R u123 Z2622 123),(R Z3924 u12 12),(R u32 Z1514 32)⟩⟩,⟨⟨(R u43 Z525 43),(R u98 Z1948 98),Z3010,Z4057⟩,⟨(R (R Z938 u20 20) u27 27),(R u98 Z2148 98),Z3540,(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1205 u20 20),Z2367,Z3823,(R Z1205 u20 20)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2710,Z3947,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1769,Z2776,Z3975⟩,⟨(R u69 Z653 69),Z2020,(R (R Z3224 u125 125) u128 128),Z4110⟩,⟨(R u69 Z1057 69),Z2262,Z3639,(R u69 Z1057 69)⟩,⟨(R u82 Z1331 82),Z2435,Z3881,(R u82 Z1331 82)⟩⟩,⟨⟨Z317,(R u98 Z1841 98),Z2875,Z4015⟩,⟨(R (R Z749 u16 16) u31 31),Z2047,Z3339,Z4138⟩,⟨(R u82 Z1107 82),(R (R Z2326 u111 111) u125 125),Z3703,(R u82 Z1107 82)⟩,⟨Z1481,(R u34 (R u18 Z2560 18) 34),Z3910,Z1481⟩⟩,⟨⟨Z369,(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61),(R Z4040 u27 27)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2083,Z3488,Z4158⟩,⟨(R Z1178 u119 119),Z2348,Z3774,(R Z1178 u119 119)⟩,⟨Z1533,(R u123 Z2635 123),(R Z3932 u12 12),Z1533⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u107 107),Z1971,(R u127 (R u123 Z3057 123) 127),Z4061⟩,⟨Z961,(R u98 Z2160 98),Z3559,Z961⟩,⟨Z1215,Z2371,Z3831,Z1215⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R Z2724 u55 55) u61 61),Z3953,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u34 Z1800 34),Z2782,Z3980⟩,⟨Z660,Z2028,(R Z3228 u125 125),Z4125⟩,⟨(R u69 Z1069 69),(R (R Z2273 u107 107) u124 124),Z3661,(R u69 Z1069 69)⟩,⟨(R u123 Z1383 123),(R (R Z2459 u16 16) u64 64),Z3885,(R u123 Z1383 123)⟩⟩,⟨⟨(R u69 Z328 69),Z1860,(R (R Z2884 u55 55) u64 64),Z4024⟩,⟨(R u80 Z805 80),Z2055,Z3385,Z4143⟩,⟨(R u82 Z1120 82),Z2331,Z3722,(R u82 Z1120 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3914,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z414 1),(R u34 Z1917 34),(R u123 Z2954 123),(R Z4044 u27 27)⟩,⟨(R u82 Z907 82),Z2117,Z3495,Z4164⟩,⟨Z1182,Z2357,Z3794,Z1182⟩,⟨Z1545,(R u60 Z2655 60),(R Z3936 u12 12),Z1545⟩⟩,⟨⟨Z621,(R Z1984 u55 55),(R u60 (R u28 Z3086 28) 60),Z4083⟩,⟨(R u82 Z1000 82),(R (R u43 Z2191 43) u59 59),Z3596,(R u82 Z1000 82)⟩,⟨(R Z1234 u96 96),Z2380,Z3854,(R Z1234 u96 96)⟩,⟨(R u98 Z1739 98),(R (R Z2748 u119 119) u125 125),Z3957,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u34 Z1814 34),Z2794,Z3993⟩,⟨(R Z694 u16 16),Z2034,Z3318,Z4129⟩,⟨(R u18 Z1081 18),Z2283,Z3680,(R u18 Z1081 18)⟩,⟨Z1453,(R (R Z2482 u111 111) u128 128),Z3897,Z1453⟩⟩,⟨⟨Z335,(R Z1877 u5 5),(R (R Z2909 u119 119) u128 128),Z4028⟩,⟨(R u80 Z812 80),Z2060,Z3451,Z4147⟩,⟨Z1135,Z2336,Z3745,Z1135⟩,⟨(R u32 Z1503 32),(R (R Z2615 u55 55) u59 59),(R Z3919 u12 12),(R u32 Z1503 32)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1932 98),(R u60 Z2968 60),(R Z4049 u27 27)⟩,⟨(R u82 Z914 82),(R u34 Z2132 34),Z3517,(R u82 Z914 82)⟩,⟨Z1192,Z2362,Z3810,Z1192⟩,⟨(R u32 (R u28 Z1617 28) 32),Z2680,Z3941,(R u32 (R u28 Z1617 28) 32)⟩⟩,⟨⟨Z631,(R (R Z2008 u111 111) u119 119),Z3177,Z4095⟩,⟨Z1032,Z2223,Z3615,Z1032⟩,⟨(R (R Z1259 u26 26) u27 27),(R u63 Z2390 63),Z3866,(R (R Z1259 u26 26) u27 27)⟩,⟨Z1746,Z2753,Z3963,Z1746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u43 Z1764 43),Z2762,Z3972⟩,⟨Z647,Z2014,(R (R Z3200 u61 61) u64 64),Z4107⟩,⟨Z1051,(R u60 (R u43 Z2231 43) 60),Z3620,Z1051⟩,⟨(R (R Z1286 u73 73) u81 81),(R u63 (R u43 Z2399 43) 63),Z3876,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z308,(R u98 Z1837 98),Z2859,Z4007⟩,⟨Z735,Z2043,Z3328,Z4135⟩,⟨(R u18 Z1089 18),(R Z2302 u61 61),Z3692,(R u18 Z1089 18)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2541,Z3906,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z346,(R u69 Z1893 69),(R (R Z2933 u59 59) u61 61),(R Z4034 u27 27)⟩,⟨(R (R u80 Z829 80) u96 96),(R u43 Z2076 43),Z3464,Z4154⟩,⟨(R (R Z1155 u31 31) u55 55),Z2343,Z3762,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u32 Z1515 32),(R u123 Z2628 123),(R Z3928 u12 12),(R u32 Z1515 32)⟩⟩,⟨⟨(R u43 Z530 43),Z1958,(R Z3013 u124 124),Z4058⟩,⟨(R (R Z941 u20 20) u27 27),(R u98 Z2151 98),Z3543,(R (R Z941 u20 20) u27 27)⟩,⟨Z1211,Z2368,Z3826,Z1211⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2719,Z3949,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1778,Z2778,Z3976⟩,⟨Z654,Z2021,(R (R Z3225 u125 125) u128 128),Z4111⟩,⟨(R u69 Z1063 69),Z2267,Z3641,(R u69 Z1063 69)⟩,⟨(R u82 Z1332 82),Z2446,Z3882,(R u82 Z1332 82)⟩⟩,⟨⟨Z318,Z1852,(R (R Z2880 u55 55) u64 64),(R Z4017 u27 27)⟩,⟨(R Z750 u31 31),Z2051,Z3341,Z4140⟩,⟨(R u82 Z1109 82),(R (R Z2328 u111 111) u125 125),Z3704,(R u82 Z1109 82)⟩,⟨(R Z1494 u95 95),(R u34 (R u18 Z2561 18) 34),Z3911,(R Z1494 u95 95)⟩⟩,⟨⟨(R Z377 u16 16),(R u34 Z1910 34),(R u123 Z2940 123),(R Z4041 u27 27)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2089,Z3489,Z4159⟩,⟨(R (R Z1179 u95 95) u119 119),Z2349,Z3787,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1534,(R u123 Z2640 123),(R Z3933 u12 12),Z1534⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u107 107),(R Z1979 u55 55),(R u127 (R u123 Z3062 123) 127),Z4062⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z2163 98),Z3560,(R (R Z966 u67 67) u81 81)⟩,⟨Z1218,Z2374,Z3835,Z1218⟩,⟨(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61),Z3954,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u34 Z1801 34),Z2783,Z3981⟩,⟨(R u69 Z664 69),Z2029,(R Z3229 u128 128),Z4126⟩,⟨(R Z1071 u81 81),(R (R Z2274 u107 107) u124 124),Z3665,(R Z1071 u81 81)⟩,⟨(R u123 Z1387 123),(R (R Z2460 u16 16) u64 64),Z3886,(R u123 Z1387 123)⟩⟩,⟨⟨(R u69 Z329 69),Z1866,Z2901,Z4025⟩,⟨(R u80 Z807 80),Z2056,Z3392,Z4144⟩,⟨Z1129,Z2332,Z3733,Z1129⟩,⟨(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3915,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1918 34),Z2958,(R Z4045 u27 27)⟩,⟨(R u82 Z909 82),(R u34 Z2119 34),Z3496,Z4166⟩,⟨(R u32 Z1184 32),Z2358,Z3799,(R u32 Z1184 32)⟩,⟨Z1546,(R u60 Z2664 60),(R Z3937 u12 12),Z1546⟩⟩,⟨⟨Z622,Z1985,(R u60 (R u28 Z3087 28) 60),Z4088⟩,⟨(R u82 Z1009 82),(R (R u43 Z2193 43) u59 59),Z3602,(R u82 Z1009 82)⟩,⟨Z1235,Z2381,Z3858,Z1235⟩,⟨(R u98 Z1740 98),(R (R Z2750 u119 119) u125 125),Z3958,(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u98 Z1826 98),Z2799,Z3997⟩,⟨(R Z695 u16 16),Z2039,Z3321,Z4130⟩,⟨(R u18 Z1082 18),Z2285,Z3684,(R u18 Z1082 18)⟩,⟨Z1455,Z2488,Z3898,Z1455⟩⟩,⟨⟨Z336,Z1880,(R (R Z2910 u119 119) u128 128),Z4029⟩,⟨(R u80 Z814 80),Z2064,Z3456,Z4148⟩,⟨Z1141,Z2337,Z3756,Z1141⟩,⟨(R u32 Z1504 32),(R (R Z2616 u55 55) u59 59),(R Z3920 u12 12),(R u32 Z1504 32)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1937 98),(R Z2990 u26 26),Z4053⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z2134 34),Z3521,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u32 Z1196 32),Z2363,Z3813,(R u32 Z1196 32)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2692,Z3943,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩⟩,⟨⟨Z634,(R (R Z2009 u111 111) u119 119),Z3194,Z4097⟩,⟨Z1038,(R u43 Z2224 43),Z3616,Z1038⟩,⟨Z1262,(R u63 Z2392 63),Z3868,Z1262⟩,⟨(R u43 Z1751 43),Z2755,(R Z3964 u27 27),(R u43 Z1751 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1765,Z2767,Z3973⟩,⟨Z648,Z2016,(R (R Z3201 u61 61) u64 64),Z4108⟩,⟨(R u69 Z1052 69),(R u60 Z2235 60),Z3632,(R u69 Z1052 69)⟩,⟨(R u82 Z1319 82),(R u63 (R u43 Z2401 43) 63),Z3879,(R u82 Z1319 82)⟩⟩,⟨⟨Z309,(R u98 Z1838 98),Z2871,Z4009⟩,⟨(R (R Z747 u16 16) u31 31),Z2045,Z3335,Z4136⟩,⟨(R u18 Z1094 18),(R (R Z2323 u111 111) u125 125),Z3696,(R u18 Z1094 18)⟩,⟨(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3908,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z353,(R u69 Z1894 69),(R (R Z2934 u59 59) u61 61),(R Z4036 u27 27)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u43 Z2077 43),Z3465,Z4155⟩,⟨(R Z1176 u95 95),Z2344,Z3763,(R Z1176 u95 95)⟩,⟨(R u32 Z1516 32),Z2630,(R Z3930 u12 12),(R u32 Z1516 32)⟩⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z1962,(R Z3015 u124 124),Z4059⟩,⟨Z948,(R u98 Z2154 98),Z3546,Z948⟩,⟨Z1212,Z2369,Z3829,Z1212⟩,⟨(R u34 Z1719 34),(R (R Z2721 u55 55) u61 61),Z3951,(R u34 Z1719 34)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u12 12) u20 20),(R (R (R Z1796 u67 67) u97 97) u107 107),Z2779,Z3977⟩,⟨(R u69 Z658 69),Z2025,(R (R Z3226 u125 125) u128 128),Z4113⟩,⟨Z1064,(R (R Z2270 u107 107) u124 124),Z3642,Z1064⟩,⟨Z1381,(R Z2456 u64 64),Z3883,Z1381⟩⟩,⟨⟨Z320,Z1854,(R (R Z2881 u55 55) u64 64),Z4020⟩,⟨(R (R Z776 u95 95) u111 111),Z2053,Z3357,Z4141⟩,⟨(R u82 Z1113 82),Z2329,Z3716,(R u82 Z1113 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3912,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z378 u16 16),(R u34 Z1911 34),Z2948,(R Z4042 u27 27)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),Z2096,Z3491,Z4161⟩,⟨(R (R Z1180 u95 95) u119 119),Z2354,Z3789,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1535,Z2647,(R Z3934 u12 12),Z1535⟩⟩,⟨⟨(R Z615 u92 92),(R Z1982 u55 55),(R (R u123 (R Z3068 u107 107) 123) u124 124),Z4064⟩,⟨(R (R Z967 u67 67) u81 81),(R u43 Z2174 43),Z3561,(R (R Z967 u67 67) u81 81)⟩,⟨Z1227,Z2375,Z3837,Z1227⟩,⟨(R u98 Z1736 98),Z2736,Z3955,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u34 Z1810 34),Z2788,(R Z3983 u27 27)⟩,⟨(R Z667 u73 73),Z2031,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4127⟩,⟨Z1076,Z2276,Z3668,Z1076⟩,⟨(R (R Z1388 u92 92) u95 95),(R u80 Z2476 80),(R Z3895 u12 12),(R (R Z1388 u92 92) u95 95)⟩⟩,⟨⟨(R u69 Z330 69),(R Z1874 u5 5),(R (R Z2906 u119 119) u128 128),Z4026⟩,⟨(R u80 Z808 80),Z2057,Z3422,Z4145⟩,⟨Z1130,Z2333,Z3735,Z1130⟩,⟨Z1500,Z2594,Z3917,Z1500⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1922 34),Z2965,(R Z4046 u27 27)⟩,⟨(R u82 Z910 82),(R u34 Z2122 34),Z3498,(R u82 Z910 82)⟩,⟨(R u32 Z1190 32),Z2359,Z3803,(R u32 Z1190 32)⟩,⟨(R Z1547 u96 96),(R Z2670 u20 20),(R Z3939 u12 12),(R Z1547 u96 96)⟩⟩,⟨⟨Z628,(R (R Z2005 u111 111) u119 119),(R u60 (R u28 Z3091 28) 60),Z4091⟩,⟨Z1023,(R (R u43 Z2195 43) u59 59),Z3613,Z1023⟩,⟨Z1254,(R u63 Z2385 63),Z3860,Z1254⟩,⟨(R u98 Z1742 98),(R Z2751 u125 125),Z3960,(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R u98 Z1827 98),Z2802,Z3999⟩,⟨(R u80 Z713 80),Z2040,Z3323,Z4132⟩,⟨(R u18 Z1083 18),(R Z2297 u61 61),Z3686,(R u18 Z1083 18)⟩,⟨Z1464,Z2499,Z3900,Z1464⟩⟩,⟨⟨(R u69 Z340 69),Z1881,(R Z2911 u128 128),Z4030⟩,⟨(R u80 Z816 80),(R u43 Z2065 43),Z3458,Z4151⟩,⟨(R (R Z1151 u31 31) u55 55),Z2339,Z3758,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1509,(R (R Z2619 u55 55) u59 59),(R Z3922 u12 12),Z1509⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1942 98),Z2997,Z4055⟩,⟨Z917,(R u34 Z2137 34),Z3524,Z917⟩,⟨(R u32 Z1197 32),Z2364,Z3816,(R u32 Z1197 32)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z2697 u124 124),(R Z3944 u27 27),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z637,(R (R Z2010 u111 111) u119 119),Z3197,Z4104⟩,⟨(R Z1044 u5 5),(R u60 (R u43 Z2226 43) 60),Z3617,(R Z1044 u5 5)⟩,⟨Z1268,(R u63 (R u43 Z2394 43) 63),Z3873,Z1268⟩,⟨Z1752,Z2756,Z3965,Z1752⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
