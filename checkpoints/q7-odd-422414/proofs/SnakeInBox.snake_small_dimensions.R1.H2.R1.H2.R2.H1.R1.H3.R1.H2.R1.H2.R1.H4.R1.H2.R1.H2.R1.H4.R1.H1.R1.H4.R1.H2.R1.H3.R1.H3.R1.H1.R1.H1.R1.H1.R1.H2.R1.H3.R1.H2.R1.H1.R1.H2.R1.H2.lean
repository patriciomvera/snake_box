import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 1161964990027087878) (lf 15369683030) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 958517) (lf 136903761928345) (lf 3309861)) (node (lf 12282175639) (lf 139100905906333) (lf 1876195) (lf 3490135)) (node (lf 319523) (lf 99739700883462732043010058) (lf 68727060930637) (lf 3383707)) (node (lf 3288702989) (lf 12470404365078758056002) (lf 134706483601589) (lf 16241279011))) (node (node (node (lf 2885804043) (lf 15436914790) (lf 2885804043) (lf 2885804043)) (lf 100617260679318) (lf 1810525) (lf 3244337)) (node (lf 1269787) (lf 1876169) (lf 127558852821190) (lf 3162467)) (node (lf 56628540203047) (lf 5436448781) (lf 9298240007367613317292) (lf 128652524994576)) (node (lf 1360113478899384334) (lf 7852433491) (lf 68727329366109) (lf 138550143057966))) (node (node (node (lf 11745239183) (lf 131957099724906) (lf 11745239183) (lf 11745239183)) (lf 32439015923739) (lf 139103053766813) (lf 3408193)) (node (lf 1286173) (lf 118211393167559) (lf 132506789404873) (lf 3244397)) (node (lf 7046832169) (lf 114912858300559) (lf 64329148555347) (lf 126454038577176)) (node (lf 7583703081) (lf 9003002018649834406036) (lf 1139544861982818492) (lf 117660227125306))) (node (node (lf 1466523) (lf 8389107771) (lf 1585318751787155488) (lf 3162443)) (node (lf 10738647182) (lf 99135754527527676485877768) (lf 1630361895557480490) (lf 3309941)) (node (lf 90067113590792198824411146) (lf 5436448785) (lf 2007157) (lf 126454307012636)) (node (lf 11289920813158069854242) (lf 5973401685) (lf 3383707) (lf 16107044931)))) (node (node (node (node (lf 2617368583) (lf 133055269191766) (lf 2617368583) (lf 2617368583)) (lf 16443154611) (lf 1794139) (lf 3309863)) (node (lf 1761431) (lf 4094042145) (lf 1892455) (lf 3440987)) (node (lf 10773348927599370633250) (lf 129206509478091) (lf 110016824868412175078228012) (lf 3506559)) (node (lf 11879686315) (lf 133605092925651) (lf 2039929) (lf 102266258800686))) (node (node (node (lf 5033517067) (lf 16108003440) (lf 5033517067) (lf 5033517067)) (lf 991287) (lf 6241869853) (lf 3408183)) (node (lf 1270046982634954762) (lf 125358554317000) (lf 1908841) (lf 3408231)) (node (lf 88859811120682653817520134) (lf 15906480331) (lf 62129722499121) (lf 138548129792016)) (node (lf 96768768688270) (lf 5973385237) (lf 1711436585663037532) (lf 117659958689846))) (node (node (node (lf 113261375783055) (lf 133057014022256) (lf 113261375783055) (lf 113261375783055)) (lf 1414162721943142426) (lf 778327) (lf 3547567)) (node (lf 103914654638229) (lf 117661570236615) (lf 132506789159081) (lf 3375473)) (node (lf 11342766217) (lf 114363102478478) (lf 1666395641519816786) (lf 136349643374616)) (node (lf 132503030849709) (lf 48934106488855) (lf 2040049) (lf 126456320278586))) (node (node (lf 1243039680132481045) (lf 68723570860077) (lf 106993846205060452603936802) (lf 3359055)) (node (lf 2214830097) (lf 13490512009) (lf 129758144512202) (lf 3408249)) (node (lf 129204361732267) (lf 132505178595533) (lf 68727329415253) (lf 136349911810076)) (node (lf 133603213615283) (lf 8120901717) (lf 3522833) (lf 117661569302606)))) (node (node (node (node (lf 4765048839) (lf 15369715802) (lf 4765048839) (lf 4765048839)) (lf 3691405351) (lf 12765570287955624935450) (lf 3309867)) (node (lf 5972893717) (lf 614467) (lf 1612345848116297798) (lf 3318163)) (node (lf 1482925) (lf 128656686547147) (lf 132507057873069) (lf 95667175669776)) (node (lf 12685025453) (lf 16309199059) (lf 8121032793) (lf 119858445107246))) (node (node (node (lf 1171471) (lf 16644874360) (lf 1171471) (lf 1171471)) (lf 335897) (lf 8389369933) (lf 3326265)) (node (lf 14698127515) (lf 56629748359175) (lf 66527500755017) (lf 3539303)) (node (lf 127005875364007) (lf 15906611405) (lf 1657386792527724592) (lf 100065759117336)) (node (lf 3288719405) (lf 14832804051) (lf 16980549869) (lf 126456051843126))) (node (node (node (lf 114910844690577) (lf 138554706460786) (lf 114910844690577) (lf 114910844690577)) (lf 103366643826858) (lf 6376054863) (lf 3260741)) (node (lf 8117414155484147122316) (lf 5436416071) (lf 1925227) (lf 3539313)) (node (lf 1400875) (lf 5436465229) (lf 134706483716307) (lf 100066027552796)) (node (lf 132503030800529) (lf 12617996333166656798742) (lf 3293443) (lf 136351925076026))) (node (node (lf 117108525703317) (lf 8389107757) (lf 128658297356515) (lf 3162451)) (node (lf 2214797329) (lf 14564270217) (lf 1062978719843958954) (lf 3187075)) (node (lf 128654538801323) (lf 132505178595473) (lf 112434528969722038816768052) (lf 12482723875)) (node (lf 16308953267) (lf 8120901657) (lf 3326235) (lf 126457662455886)))) (node (node (node (node (lf 110511187435657) (lf 133055537627226) (lf 110511187435657) (lf 110511187435657)) (lf 100617260679318) (lf 990912328639266970) (lf 3457327)) (node (lf 7969714099905612644488) (lf 696393) (lf 128108608643271) (lf 3473761)) (node (lf 1368103) (lf 6241755211) (lf 139104396091597) (lf 117657408552976)) (node (lf 26941189349415) (lf 16309248211) (lf 136905641238745) (lf 128654538260526))) (node (node (node (lf 43433863553039) (lf 131956831289446) (lf 43433863553039) (lf 43433863553039)) (lf 1531963) (lf 139103053766869) (lf 3506491)) (node (lf 1532059) (lf 56630687883271) (lf 108807456308923179341512744) (lf 3359083)) (node (lf 3288670247) (lf 12322848423588720623686) (lf 16175145169) (lf 117657945423896)) (node (lf 62125695688721) (lf 16443449557) (lf 16980484285) (lf 136351656640566))) (node (node (lf 1728661) (lf 1548349) (lf 5973352481) (lf 3211591)) (node (lf 10403111055) (lf 7047094345) (lf 58830516477995) (lf 3473779)) (node (lf 32438747488267) (lf 7583965263) (lf 134156727894226) (lf 117658213859356)) (node (lf 63225610018867) (lf 118761685926038) (lf 3449251) (lf 14630469699))) (node (node (lf 47832446984199) (lf 103916399599773) (lf 827491) (lf 3359063)) (node (lf 10805813393) (lf 50033081294923) (lf 62129722712141) (lf 3416479)) (node (lf 4094009387) (lf 1728595) (lf 136905641320661) (lf 1876003)) (node (lf 434227) (lf 136903762043081) (lf 3178789) (lf 136353267253326))))) (node (node (node (node (node (lf 1006706695) (lf 126458199326806) (lf 1006706695) (lf 1006706695)) (lf 7852236853) (lf 1117012018962530504) (lf 3326245)) (node (lf 14429659287) (lf 1135011022027194524) (lf 1908965) (lf 3211609)) (node (lf 352291) (lf 99740291179273090748661770) (lf 68727060930605) (lf 3408255)) (node (lf 7315267629) (lf 12470512451469814947906) (lf 9150688575524852891828) (lf 16643981347))) (node (node (node (lf 5033287691) (lf 15704342629) (lf 5033287691) (lf 5033287691)) (lf 450613) (lf 6241869909) (lf 3162419)) (node (lf 32437539397643) (lf 1745101) (lf 127558852821158) (lf 3309923)) (node (lf 56628003266567) (lf 7315628109) (lf 1974385) (lf 131951059927056)) (node (lf 1360112928808026126) (lf 5704933397) (lf 68727329366077) (lf 102266795671606))) (node (node (node (lf 13892722831) (lf 133056611369066) (lf 13892722831) (lf 13892722831)) (lf 1414163272303001642) (lf 995415378645057692) (lf 3473729)) (node (lf 33537319477275) (lf 127007486189767) (lf 132506789404841) (lf 3309933)) (node (lf 860201) (lf 114912858267791) (lf 64329148555315) (lf 128653061865496)) (node (lf 7583703057) (lf 1761367) (lf 3129438) (lf 119859250413626))) (node (node (lf 1728667) (lf 33539064504349) (lf 1585317652275527712) (lf 3244363)) (node (lf 10335993998) (lf 14027399367) (lf 130307900334283) (lf 3342709)) (node (lf 90068884478223274941366282) (lf 7583965257) (lf 68727597867123) (lf 128653330300956)) (node (lf 102816619602099) (lf 5973401673) (lf 3293449) (lf 16241279043)))) (node (node (node (node (lf 4764852231) (lf 136353804124246) (lf 4764852231) (lf 4764852231)) (lf 12685058197) (lf 51133398278219) (lf 3162411)) (node (lf 14429905047) (lf 401441) (lf 57731273482311) (lf 3490139)) (node (lf 1417385) (lf 129207314784459) (lf 110016824881924623227781164) (lf 3539327)) (node (lf 12684992683) (lf 14430150867) (lf 66528306077785) (lf 11677491246))) (node (node (node (lf 1155085) (lf 16241279077) (lf 1155085) (lf 1155085)) (lf 8120623129) (lf 68725718605853) (lf 3424567)) (node (lf 1270064574820999178) (lf 1630279) (lf 66528037642343) (lf 3424615)) (node (lf 100617059377319) (lf 13758980237) (lf 62129454063665) (lf 85772107743256)) (node (lf 96768768655502) (lf 7852499029) (lf 1711436585663037500) (lf 119858981978166))) (node (node (node (lf 1187857) (lf 136355548954736) (lf 1187857) (lf 1187857)) (lf 103916399648939) (lf 778319) (lf 3178821)) (node (lf 121508719763613) (lf 126457663258823) (lf 8855486620552901755048) (lf 3457393)) (node (lf 15637749927) (lf 114363102445710) (lf 1666395641519816754) (lf 138548666662936)) (node (lf 97318524493969) (lf 47834326425623) (lf 16913465584) (lf 128655343566906))) (node (node (lf 10537345173) (lf 68723570860061) (lf 106994141352965631956762658) (lf 3457359)) (node (lf 2214830097) (lf 14564335817) (lf 129758144512170) (lf 3424633)) (node (lf 129205167038635) (lf 114912858316945) (lf 68727329415221) (lf 138548935098396)) (node (lf 16308936883) (lf 5973385241) (lf 3277077) (lf 119860592590926)))) (node (node (node (node (lf 1122313) (lf 126458467762266) (lf 1122313) (lf 1122313)) (lf 3691405335) (lf 12765570287405265141786) (lf 3326251)) (node (lf 119307817394327) (lf 680003) (lf 1612345848116297766) (lf 3375457)) (node (lf 1876141) (lf 128657491853515) (lf 139104127639757) (lf 100065222246416)) (node (lf 15906250925) (lf 133605361377491) (lf 1693419988130267224) (lf 11677769774))) (node (node (node (lf 25839664226315) (lf 16912449637) (lf 25839664226315) (lf 25839664226315)) (lf 991273) (lf 6241755165) (lf 3359035)) (node (lf 12550643867) (lf 56630687948871) (lf 66527500754985) (lf 3211625)) (node (lf 100067236446375) (lf 8707854109071898132620) (lf 1657386792259289136) (lf 102264782405656)) (node (lf 3288719401) (lf 16443416787) (lf 16980549853) (lf 128655075131446))) (node (node (node (lf 7674638247921714299016) (lf 138555109113976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103366643826842) (lf 6241853521) (lf 3293509)) (node (lf 10805797015) (lf 5973286983) (lf 59930565173323) (lf 3359091)) (node (lf 32438747504683) (lf 62127843434573) (lf 134706483716275) (lf 102265050841116)) (node (lf 1080961228892078224) (lf 12617996332616565440534) (lf 3326211) (lf 138550948364346))) (node (node (lf 954862087519273109) (lf 8389107741) (lf 133056343867619) (lf 3277139)) (node (lf 270361) (lf 15638012041) (lf 129207784521898) (lf 3219847)) (node (lf 128655344107691) (lf 132505178546321) (lf 112434676543674628493180980) (lf 13825064995)) (node (lf 16308986035) (lf 103972048106303450790821912) (lf 3375389) (lf 128656685744206)))) (node (node (node (node (lf 109962438246537) (lf 136354072559706) (lf 109962438246537) (lf 109962438246537)) (lf 12282380454) (lf 120960977617050) (lf 3506479)) (node (lf 972865490711134356) (lf 11953940565911115726914) (lf 128108608643239) (lf 3490145)) (node (lf 30239724216359) (lf 7315497035) (lf 9298240007368016167116) (lf 119856431841296)) (node (lf 26941189349391) (lf 1744981) (lf 16712016089) (lf 131953073193006))) (node (node (node (lf 43433863536651) (lf 133056342933606) (lf 43433863536651) (lf 43433863536651)) (lf 33539064487979) (lf 121510733455517) (lf 3522875)) (node (lf 1794203) (lf 98530627489893313900199942) (lf 108807751456828358694338600) (lf 3391851)) (node (lf 335911) (lf 12322848423588720623630) (lf 16175145137) (lf 119856968712216)) (node (lf 3288702993) (lf 16443482325) (lf 16980353213) (lf 138550679928886))) (node (node (lf 1269911) (lf 4094124085) (lf 1585318752055656528) (lf 3293511)) (node (lf 87971266216078) (lf 7047159881) (lf 1630362445917470794) (lf 3539315)) (node (lf 58827831894059) (lf 5436465169) (lf 134156727894194) (lf 119857237147676)) (node (lf 63225878454323) (lf 118761685827734) (lf 3482023) (lf 1876035))) (node (node (lf 1253527) (lf 139100906021037) (lf 860261) (lf 3408215)) (node (lf 10805780625) (lf 58829979639883) (lf 62129722712109) (lf 3506557)) (node (lf 3020251149) (lf 50033618231379) (lf 136905641320629) (lf 15435874339)) (node (lf 7852171315) (lf 119311441666201) (lf 3195173) (lf 138552290541646))))) (node (node (node (node (node (lf 2617319431) (lf 128657222615126) (lf 2617319431) (lf 2617319431)) (lf 7852171285) (lf 977398781112287384) (lf 3162407)) (node (lf 118209782161559) (lf 499761) (lf 1941733) (lf 3359067)) (node (lf 417827) (lf 99740291233316286277107722) (lf 68726792233005) (lf 3441023)) (node (lf 7315365933) (lf 12470512453668838203458) (lf 9298262528114529304756) (lf 16912449571))) (node (node (node (lf 2885902347) (lf 15705350250) (lf 2885902347) (lf 2885902347)) (lf 450601) (lf 6241869901) (lf 3277107)) (node (lf 50031738724379) (lf 1876173) (lf 127558852591782) (lf 3342691)) (node (lf 56628540137479) (lf 14027432139) (lf 62129722695761) (lf 133050571571216)) (node (lf 96218744414351) (lf 6241853525) (lf 68727329235005) (lf 12214362166))) (node (node (node (lf 113811198713999) (lf 136355146301546) (lf 113811198713999) (lf 113811198713999)) (lf 1414163272303001626) (lf 1135028616360984732) (lf 3506497)) (node (lf 85837127663781805736280084) (lf 127008023060679) (lf 136904835915977) (lf 3342701)) (node (lf 7046766601) (lf 113813078204559) (lf 64329148424243) (lf 131951596797976)) (node (lf 91882494582086001678942224) (lf 48934106587207) (lf 2072825) (lf 12483076154))) (node (node (lf 1728691) (lf 68723570860085) (lf 1859683) (lf 3293515)) (node (lf 1318945) (lf 14564270279) (lf 130307900137643) (lf 3252619)) (node (lf 90068884532266470469812234) (lf 5436416017) (lf 66528306159701) (lf 131951865233436)) (node (lf 133602945179827) (lf 8120901719) (lf 3162383) (lf 16643981379)))) (node (node (node (node (lf 2617434119) (lf 138552827412566) (lf 2617434119) (lf 2617434119)) (lf 16443220149) (lf 12765570287955625001034) (lf 3195179)) (node (lf 14429905047) (lf 175925887369248) (lf 57731273482279) (lf 3244381)) (node (lf 1482921) (lf 129207314800843) (lf 139104396091627) (lf 83572547584016)) (node (lf 11611234445) (lf 133605361361107) (lf 8121131113) (lf 113261375242286))) (node (node (node (lf 112161729937549) (lf 16242221170) (lf 112161729937549) (lf 112161729937549)) (lf 434201) (lf 8389369941) (lf 3522871)) (node (lf 1286299) (lf 47834058006599) (lf 62129454243913) (lf 3457383)) (node (lf 127005338443943) (lf 14832771277) (lf 1657386792527921232) (lf 10200834072)) (node (lf 96218677297294) (lf 7852433429) (lf 1711436585662906428) (lf 12214640694))) (node (node (node (lf 82209907429036952849072140) (lf 138554572243056) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 102816351084699) (lf 6376087639) (lf 3195205)) (node (lf 121508719730837) (lf 126458200129735) (lf 9150634525732254580904) (lf 3482023)) (node (lf 15637815465) (lf 113813011087502) (lf 1666395641519685682) (lf 10469269532)) (node (lf 132503030849705) (lf 12617996333166656897094) (lf 3162371) (lf 131953878499386))) (node (node (lf 14295441557) (lf 8389107765) (lf 106994141370980030466244642) (lf 3490127)) (node (lf 270365) (lf 15638077641) (lf 1062978719843958954) (lf 3449251)) (node (lf 129205167055019) (lf 132505178595529) (lf 68727597867093) (lf 11677319203)) (node (lf 12550856883) (lf 8120901705) (lf 3162395) (lf 13825253454)))) (node (node (node (node (lf 9740205152083657170950) (lf 128657491050586) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3691307031) (lf 121510733439179) (lf 3359023)) (node (lf 119307817394325) (lf 811075) (lf 1612345848116068390) (lf 3408225)) (node (lf 1876149) (lf 1679437) (lf 139104127639725) (lf 102264245534736)) (node (lf 15906349229) (lf 14698602707) (lf 16712114409) (lf 15369355310))) (node (node (node (lf 25839664226311) (lf 16913309820) (lf 25839664226311) (lf 25839664226311)) (lf 991257) (lf 8389369885) (lf 3391803)) (node (lf 14698127515) (lf 47834057990151) (lf 66528037642313) (lf 3309929)) (node (lf 126456052383911) (lf 1695823) (lf 16175177937) (lf 10201096216)) (node (lf 3288719377) (lf 14295916693) (lf 16980549821) (lf 131953610063926))) (node (node (lf 1269909) (lf 103366643761306) (lf 6241853473) (lf 3342661)) (node (lf 10805797007) (lf 7047028807) (lf 59930565173291) (lf 3391859)) (node (lf 58827026571307) (lf 5436465225) (lf 134706483585203) (lf 10469531676)) (node (lf 1466419) (lf 119311441748167) (lf 3350935) (lf 13825065027))) (node (node (lf 1237015) (lf 103916399665309) (lf 133056612303075) (lf 3293523)) (node (lf 270353) (lf 8560262142083443769480) (lf 1941613) (lf 3375485)) (node (lf 1417261) (lf 941365585509941392) (lf 112434676557187076642734132) (lf 14362001443)) (node (lf 1089973376620331187) (lf 136903762043093) (lf 3490077) (lf 131955220676686)))) (node (node (node (node (lf 2885787659) (lf 138553095848026) (lf 2885787659) (lf 2885787659)) (lf 12282380438) (lf 120960977551514) (lf 3522863)) (node (lf 972861642219094152) (lf 1679561) (lf 128108608413863) (lf 3514795)) (node (lf 56628540153895) (lf 6241787981) (lf 8855504637150434525356) (lf 15369109520)) (node (lf 1360113478899417126) (lf 5973385299) (lf 136905574121688) (lf 133052584837166))) (node (node (node (lf 43433863536647) (lf 136354877866086) (lf 43433863536647) (lf 43433863536647)) (lf 33539064487963) (lf 139103053766861) (lf 3350935)) (node (lf 14698373275) (lf 98531217785703672605851654) (lf 108807751488355205353373736) (lf 3457387)) (node (lf 2751782921) (lf 12322848423588720590862) (lf 1085497268139327664) (lf 10201374744)) (node (lf 7583703085) (lf 14832803989) (lf 139104664395965) (lf 12482797626))) (node (node (lf 1466519) (lf 4094124077) (lf 1585318752055656480) (lf 3342663)) (node (lf 10738679958) (lf 5973286921) (lf 1630362445917470762) (lf 3178869)) (node (lf 58827026554891) (lf 62127843434513) (lf 134156727763122) (lf 10469810204)) (node (lf 63225878470707) (lf 118211594469526) (lf 3514795) (lf 15435874371))) (node (node (lf 12282175639) (lf 139100906021021) (lf 893029) (lf 3424599)) (node (lf 88521223381137) (lf 50033081278475) (lf 68726792478797) (lf 3539325)) (node (lf 7315234859) (lf 63228026200147) (lf 139104664576213) (lf 15704342563)) (node (lf 499765) (lf 136903762043033) (lf 3227941) (lf 119861129461846))))) (node (node (node (node (node (lf 1543626759) (lf 131955757547606) (lf 1543626759) (lf 1543626759)) (lf 12685058227) (lf 1117012018828214424) (lf 3260711)) (node (lf 1499287) (lf 499745) (lf 2007269) (lf 3391835)) (node (lf 811043) (lf 120410416455883) (lf 110016382146554406048989228) (lf 3473791)) (node (lf 7315234829) (lf 120410953392339) (lf 9298276040562678857908) (lf 100067235512366))) (node (node (node (lf 5033385995) (lf 16107044965) (lf 5033385995) (lf 5033385995)) (lf 450585) (lf 8389369947) (lf 3359031)) (node (lf 50031738707979) (lf 1876181) (lf 127008761233574) (lf 3359079)) (node (lf 88858040197222780681601030) (lf 14832738507) (lf 62129722695729) (lf 136349106503696)) (node (lf 96768768688294) (lf 7852466261) (lf 68726792364093) (lf 113261912113206))) (node (node (node (lf 13892968591) (lf 138554169589866) (lf 13892968591) (lf 13892968591)) (lf 1414163272302936090) (lf 778331) (lf 3522881)) (node (lf 85837127663781805736280076) (lf 127008023109831) (lf 136904835915945) (lf 3285391)) (node (lf 11879653543) (lf 114363102478534) (lf 63228563054643) (lf 133051108442136)) (node (lf 97318524526737) (lf 48934106587159) (lf 2072817) (lf 15369453626))) (node (node (lf 945853788618670228) (lf 33539064438813) (lf 63229100089443) (lf 3342667)) (node (lf 2214830105) (lf 15638012103) (lf 129207851638955) (lf 3375481)) (node (lf 102816082665643) (lf 7583965201) (lf 66528306159669) (lf 133051376877596)) (node (lf 12550840499) (lf 5973401625) (lf 3490065) (lf 16912449603)))) (node (node (node (node (lf 4764917767) (lf 14630559834) (lf 4764917767) (lf 4764917767)) (lf 1499191) (lf 12765570287955625000986) (lf 3244331)) (node (lf 2214797335) (lf 581699) (lf 57731273252903) (lf 3342685)) (node (lf 1876137) (lf 119860593524939) (lf 132507057873101) (lf 85771570872336)) (node (lf 15906218155) (lf 14698586323) (lf 8121131097) (lf 117659421818926))) (node (node (node (lf 112161730035853) (lf 16643981413) (lf 112161730035853) (lf 112161730035853)) (lf 991285) (lf 6241820701) (lf 3211577)) (node (lf 12550643867) (lf 56630151028807) (lf 62129454243881) (lf 3506535)) (node (lf 127005875314855) (lf 15906513101) (lf 1657386792527921200) (lf 95667712540696)) (node (lf 1450033) (lf 14564368595) (lf 1711436585126035516) (lf 15369420854))) (node (node (node (lf 82209907429036952849072136) (lf 136355683172466) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 846779546229620890) (lf 6376087631) (lf 3227973)) (node (lf 8117414157133615939732) (lf 1646665) (lf 9150666052578913616040) (lf 3506545)) (node (lf 15637749897) (lf 1712209) (lf 1666395090623021106) (lf 95667980976156)) (node (lf 132503030849681) (lf 12617996333166656897046) (lf 3187075) (lf 133053390143546))) (node (node (lf 14295474325) (lf 4094009373) (lf 133606435250403) (lf 3539279)) (node (lf 2214797329) (lf 15638143177) (lf 129758144315562) (lf 3506553)) (node (lf 102266259734699) (lf 114912858284177) (lf 68727597867061) (lf 12214255651)) (node (lf 133603213631667) (lf 5973286937) (lf 3293467) (lf 15369617486)))) (node (node (node (node (lf 92919001391241) (lf 131956025983066) (lf 92919001391241) (lf 92919001391241)) (lf 1396146124410372118) (lf 120960977617098) (lf 3408175)) (node (lf 720660063086346376) (lf 630857) (lf 1612345298024710182) (lf 3440993)) (node (lf 125356406571176) (lf 5436448843) (lf 130307900154029) (lf 113259361976336)) (node (lf 1433647) (lf 16309215443) (lf 16712114393) (lf 126455514972206))) (node (node (node (lf 43431850270727) (lf 128658296356966) (lf 43431850270727) (lf 43431850270727)) (lf 11511308763640348606488) (lf 105181121517887267174711324) (lf 3473723)) (node (lf 120409073885339) (lf 56630151012359) (lf 66528037642281) (lf 3342697)) (node (lf 126456052433063) (lf 44535523139655) (lf 16175177905) (lf 113259898847256)) (node (lf 7583703087) (lf 14832836821) (lf 16980484317) (lf 133053121708086))) (node (node (lf 1466517) (lf 102816283967642) (lf 6241787937) (lf 3162439)) (node (lf 10805764239) (lf 5973352521) (lf 59930564976683) (lf 3424627)) (node (lf 58827831877675) (lf 62127843434569) (lf 133605898215603) (lf 113260167282716)) (node (lf 32439284441139) (lf 118761685926086) (lf 3416479) (lf 14362001475))) (node (node (lf 47832447000599) (lf 139100906021045) (lf 1876069) (lf 3342675)) (node (lf 10805813401) (lf 1663051) (lf 68727060930667) (lf 3391869)) (node (lf 3288703019) (lf 1080978823225868432) (lf 139104933028083) (lf 14630469667)) (node (lf 1482805) (lf 119311441764505) (lf 3522845) (lf 133054732320846)))) (node (node (node (node (lf 1812062219) (lf 15435874405) (lf 1812062219) (lf 1812062219)) (lf 12282282134) (lf 120410617757850) (lf 3211569)) (node (lf 972865490711134344) (lf 1745097) (lf 127008828350631) (lf 3539297)) (node (lf 30239724199943) (lf 7315529805) (lf 9298226494919463764140) (lf 126453501706256)) (node (lf 1360113478899417102) (lf 6241820755) (lf 2072701) (lf 136351119769646))) (node (node (node (lf 9961593089371192508422) (lf 138553901154406) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 33539064422427) (lf 121510733389981) (lf 3375425)) (node (lf 14698373275) (lf 98531217821732469624815622) (lf 136905372803303) (lf 3178861)) (node (lf 401449) (lf 12322848423038629232654) (lf 1990771) (lf 15369175064)) (node (lf 3288670225) (lf 16443416725) (lf 139104127525053) (lf 113262180548666))) (node (node (lf 1728663) (lf 4094124061) (lf 1585318752055590944) (lf 3424585)) (node (lf 10738679950) (lf 7047028745) (lf 1630362445917274154) (lf 3277173)) (node (lf 58827831861259) (lf 7583965261) (lf 133605831098546) (lf 15369207836)) (node (lf 11289668611578937106466) (lf 1777753) (lf 3547567) (lf 15704342595))) (node (node (lf 14429659287) (lf 139100905971869) (lf 958565) (lf 3473751)) (node (lf 88521156264080) (lf 58829174300683) (lf 68726792478765) (lf 3359103)) (node (lf 4094042157) (lf 63228026216531) (lf 139104664576181) (lf 16107044899)) (node (lf 434197) (lf 136903762026649) (lf 3260709) (lf 14362124374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4242ac47d0a11 0xce242bc1c3036e 0x216e1ac88598896 0x217614782950921) (w 0x217e08081070925 0xd22430c2eb0551 0x14ca431c34d05c6 0x1c04353486590ae)) (q (w 0x21a604183d890cf 0x18fa435c3f10e81 0xfc43a2486d8e02 0x16c129486f9096) (w 0x1141b5834890e3 0x191e2ef864690e7 0xf62435c86b1079 0x13a42a888758112))) (q (q (w 0x121c16082a90612 0x21de1ef857d0b62 0x1baa43cc0a104a5 0xe5c1eb487b8dda) (w 0x128243bc3df10ee 0x215c0cf487d88de 0xfee1fd82a890ff 0x1a5a440c7010c29)) (q (w 0x1bae37588838dda 0x157a442c4ab0b25 0x221e1cb83dd00ba 0x1774444c7090b85) (w 0x178437f85c29117 0xf72446c6e70bc3 0x221c2a8888f8112 0x22462038874910f)))) (q (q (q (w 0x1bfa449c7010d25 0x22562e186930e02 0x206c223889788c2 0x124443386e69133) (w 0x18ca433c4ab110a 0x91c34986338e02 0x226e223825f08c2 0x227640b87cd0eca)) (q (w 0x1d82433c8671131 0x219c40987c91136 0x39407b80a1113a 0xd3c04180e101c6) (w 0x219e2e385c50692 0x226641c83670e3d 0xccc0c6804702dd 0xb1c15588670686))) (q (q (w 0x1a44300418d82a2 0xa6c199c1090ca6 0x15840c688908687 0x13a423284ef0b8a) (w 0xc242d984170b62 0x63624382c10552 0x125c433c5db0d59 0x226e05c82529123)) (q (w 0x15442a985b5031a 0xb04154830909d2 0x16c42438877110e 0x2234442418d8afa) (w 0x221e0f8813290ef 0x12840a5811702d2 0x4ca44ec2c3094e 0x227e08b8169043a))))) (q (q (q (q (w 0x874450c2290f51 0x185643686149147 0x202c2aa805f1145 0x2282451c18d0b8a) (w 0x202c451855f03e2 0x872450c18d0b8a 0xc3420b48a38102 0x229e043821c914b)) (q (w 0x22842a982290f52 0x6362e2818d1016 0x101a450c14b099d 0xd1c17588a98106) (w 0x1d0c04287b29157 0xf7c1f8822907b2 0x18420d48ad910a 0x21861928860915f))) (q (q (w 0x1741ee48b18696 0x20dc44688ac9167 0x205422388b3058e 0x16cc2b0855f115e) (w 0x171442285c71082 0x1b22456c18d100a 0x22d637f88b38e02 0x22de25585c30a66)) (q (w 0x63440283971159 0x106c14e8312915b 0xf5c03f805b080e 0xf5c1ee88ab07ba) (w 0x22b42388551058e 0x1714243818d100a 0xaa20c6c57d0b66 0x872455c36b06de)))) (q (q (q (w 0x22e603e88ad83e2 0x8d411487430f66 0x22f605d841a9177 0x22ee2e288bb1089) (w 0x22fe1a688630599 0x17f4460c6e50d81 0x193a461c1090a12 0x142614d85091182)) (q (w 0x14c41f08425030a 0x1b24146846108be 0x2306224863f0d26 0x23022f3c69d0bcd) (w 0x70c1b387e50bc2 0x2306417844901ea 0x672462c16d0359 0x7bc10e48c78242))) (q (q (w 0x105c2a884e89193 0x232e2d985b1061a 0x233640b84290ec9 0x157c0a5805f113d) (w 0xb0c44e84a1094e 0x11bc27483090552 0x16c42bf857d090e 0x227e0f888a6913b)) (q (w 0x227c467c2290f61 0x227644e85c5107a 0x1d12468c56110ed 0x8a446887b51172) (w 0x22742e383e5046a 0x21fc3cf489d8892 0x21fe01880470086 0x2b4123825f0ed1)))))) (q (q (q (q (q (w 0x186443f80e30142 0x1c1c2eb85db0c6a 0x212c22485c30e06 0x1f422ebc5c50b8e) (w 0x54403d85d71136 0x175c3e8487f8b8a 0x1d2443f805d03e6 0x227444f87b9044e)) (q (w 0x175e0a885b50b8a 0x170a43fc25f0ec9 0x16c06f489b8892 0x228c3d8489d81c2) (w 0x21dc11a82290e82 0x1c9a468c44907ca 0xaac1a588c106de 0x4840d084970062))) (q (q (w 0x4d2460c2cf036e 0x234e0d481ad028e 0x23043cf88d5808e 0x1864453883d0f72) (w 0x1c1c2ec85db0d56 0x234440d85c30e0a 0x1ed2460c4490ac2 0x230442588a70452)) (q (w 0x11942e385c50b3e 0xc2415485b109d6 0x13ac277846f0aa6 0x6342be84870bae) (w 0x63645d88cb0b62 0x154e22384490ff9 0x86a2ebc8b10699 0x12ac43248a7825e)))) (q (q (q (w 0x22c60ad819e90cb 0x118445dc5910a65 0x204a460c6930d92 0x188a465c7fd058e) (w 0x7842fc86238de2 0x23407148d18212 0xb9c24e84cc91af 0x14b445986a691b3)) (q (w 0x21e612c88788d4f 0x218246dc6330c7d 0x4c42514861875e 0x237e2bb855c91bb) (w 0x238637b86f90d29 0x1e3c471c08301b9 0x20404187a891cb 0x11c06f48e781ba))) (q (q (w 0x1e1c02387a691d3 0x23b634e869a91d7 0x1b3433546458c8a 0x19b634e866c91df) (w 0x176431548f18c36 0x18ae38086848bb3 0x18d22eec5dd0c71 0x177434548f38df2)) (q (w 0x23d647185528bbb 0x4242f586c70bfd 0x175432a406980d2 0xd1a2f5c6030536) (w 0x1c142e148f7858e 0x10f4183841c91f3 0xfee1fb83fa91f7 0x1e3a47ec5db0c31))))) (q (q (q (q (w 0x111c40848ff8892 0x240e223881c9203 0x19f2313c7010c4d 0x1c0433c49058dda) (w 0x14cc2ef86d0920f 0x242e36687069213 0x68430cc5c30c32 0x243e2ef861c921b)) (q (w 0x1ea4488c2291015 0x245609882209227 0x1ee248bc43d0551 0x246e3d4891987ca) (w 0x1bda48ec9070d25 0x11c0d4491f8df2 0x248e40081169243 0x45a492c64b0535))) (q (q (w 0x17543014927906a 0x7fc19945d58212 0x18412843338536 0x1ec06e460384aa) (w 0x156a495c0b91253 0x24be240892d890e 0x38a498c6450519 0x11243e04933817a)) (q (w 0x24de1ca83d8926b 0x156a49cc04701c5 0x11bc275493b8aee 0x24fe05d80dc927b) (w 0x19a24a0c44908bd 0x251634989438e02 0x252622f8947867a 0x19ec4a5c6f90d0d)))) (q (q (q (w 0x253e237855e929b 0x254609684c30949 0x204a4a9c1310359 0x1daa4aac83b06fe) (w 0x1bfa4abc26104be 0x25662e1828d10da 0x97c3b0495b84e6 0x97c3e7495d8f92)) (q (w 0x9cc3d0495f8ece 0x9cc42349618e9e 0x12ac24a49638ec6 0x1204243855892cb) (w 0x5a428b84ec92cf 0xe2c1ec44ed8612 0x1a74384496987ee 0x25ae0f6821c8e13))) (q (q (w 0x176c365496d80fa 0x1e3c1f2879e92df 0x62c0ca84ee92e3 0xa7c151837692e7) (w 0x1ae638086b892eb 0x25de135815b048d 0x25e617b8379083d 0xc4a36bc6ed0dad)) (q (w 0x1c04369497b864a 0x25f607b80dc8da7 0xc9c188497f8106 0x11c4c0c41b083e) (w 0x26160f682529307 0x261e3d581211025 0x147a4c4c0ad01b9 0x1bc42e6451f890a))))))) (q (q (q (q (q (q (w 0x42400085f91317 0x5560aa815d131b 0x5763df80430e29 0x68a36ac6f90da9) (w 0xbc400d498f82b6 0x2646114884485e3 0x18560cf86150519 0x24c9c1b504c2)) (q (w 0x15322e6c5cf0b9a 0x6240b945cf8ac6 0x265e1d88444932b 0x266611382290e91) (w 0x1e7a46dc8db048d 0x1e1a4cdc7d102b6 0x112c3d3499d8452 0x268622587f8933f))) (q (q (w 0x1faa4d1c0bd0835 0x9224d2c4470896 0x4840d149a783ba 0x177e2ef863a9353) (w 0x1ce24d5c5630b59 0x48424b49ad844e 0x11ce2408472935f 0x1fa24d8c30d0699)) (q (w 0x154c18689b38892 0x6e429949b58896 0x22cc33449b786ce 0x176e2ed86429167) (w 0x1b2a4dcc16d0351 0xc40cf45db8bb6 0x26f60ee854e9377 0x105c48bc439122d)))) (q (q (q (w 0x270605d841e937f 0x107a4d9c44b1365 0x3724e1c0bf072a 0x1bc42fc49c580be) (w 0x1af24e3c1090ce2 0x6440d446bd8d9a 0x51c0d449c98316 0x27360ee82449397)) (q (w 0x138235dc6f90d75 0x177c12149cf88ce 0x274e22387c293a3 0x204a4eac0bb0172) (w 0x111c40a49d7888e 0x19c6378867093b3 0x1bc433049db8c96 0xa6c180864b0cc3))) (q (q (w 0x277e2b187fa93bb 0x1c8a4f0c0bb1035 0x6dc4f1c79b036a 0x215c4f149e5832e) (w 0x279e27b85ae93c7 0xb2a4f4c9070d91 0x27ae1ee83d905ca 0x14c24f6c2c107b5)) (q (w 0x1bb435549ef89ee 0x27ce163834c93e3 0xd224fac3b70551 0xc9c20d49f7808e) (w 0x27ee05d80e293f3 0xf6a4fec11103a5 0x1be433d486190c2 0x280635e84de93ff))))) (q (q (q (q (w 0x1872501c0470699 0x18410e461d9212 0x21c502c0dd1213 0x44c5864a940f) (w 0x75c4c6498b8536 0x282e0f782569413 0x28363c684510f1d 0x283e3c7844d0f21)) (q (w 0x1e32238c48108e1 0xb941644a118896 0x24c6498845c9427 0x1b3a50ac36708c1) (w 0xe4c1ec4a178d3a 0x106c1dd85589433 0xc341a34a1b871a 0xf641dc8586943b))) (q (q (w 0x61c1a14a1f8aba 0x27e64fc841e9443 0x11ca511c1ef0abd 0x225422e4a25893e) (w 0x28a64a58702944f 0x109c515c5c3081a 0xbf44c54a2d888e 0xb8c2524a2f85f2)) (q (w 0x11bc2ac4a3185da 0x28d618884169467 0x155610485550b05 0x164a2c1c0bd04a5) (w 0x12842ac84a90ac2 0x28e62738256946f 0x118251dc4f709b5 0x262a48ec3d1123a)))) (q (q (q (w 0x12bc0934a3d86f6 0x117251fc4970922 0x3e444e4a41850e 0x291616383dc9487) (w 0x1572523c4270821 0x272c0d64a49831a 0x292e38185c29397 0x29062b18a410b59)) (q (w 0x199a445c88b0d15 0x418185d30c7a 0x293e28984e8949b 0x10c1a54a518612) (w 0x38252ac2ab14a7 0x29660218a5781f6 0x219450bca170d35 0x1c441b380f5142a))) (q (q (w 0x296e03d8a5890cb 0x12bc52ec1c10a5d 0x194c34886010212 0xe9c10182710536) (w 0x1b2437a85a90b5e 0x298604380e294bf 0x2ec531c08901c5 0x11243c7804314cb)) (q (w 0x117c14485ae94cf 0x9b410085aa94d3 0x12b41b1852c94d7 0x29be05780de94db) (w 0x14ba538c04301f2 0x29ce36481c10286 0x299e2238a670f21 0xa6c2168a5f08ba)))))) (q (q (q (q (q (w 0x1a4435986530976 0x4242fd86010de6 0x1c4414681fd04e2 0xd7c1b383630f1a) (w 0x1e2c297853106b2 0x172c2c487930eda 0x1b24349863f0a46 0x17aa53ac59f14e6)) (q (w 0x29cc22e8109074e 0x1a4c3c9876d0f16 0x29ba2f5c36306be 0x16a2537c0e50086) (w 0x299c37a87a10bd6 0xd643c683670e22 0x42425b8a5c8bd7 0xa6c32986910c02))) (q (q (w 0x17ac2e2879f07d2 0x1b243c9876d0f16 0x1a4c22e836306be 0x1e341b3871114ce) (w 0x2c406f45eb86b2 0x2584533c0f914bb 0x28442d787910086 0x16ba539c7a1088e)) (q (w 0x29cc22f85eb04da 0x1a4c3d08a7510ae 0x144426745eb8dea 0x29ce2c08579022e) (w 0x170a53ac0f50e21 0x19ac3668a778e0e 0x29ee214874e94f3 0x29f63cd850d0f41)))) (q (q (q (w 0x220e33e888308b9 0x1d3a53fc3590a59 0x130c2514a8181da 0xd542304a83825e) (w 0x11841ac879a950b 0x1c043d086930a1a 0x170c51386ff084e 0x2a262108a26950f)) (q (w 0x1c262e187090d01 0x292a545c435144d 0x2a3e37b8a8d8df2 0x109c5134a918b52) (w 0x1bdc37c87029527 0x195632a829a952b 0x23c072809b0e5d 0x19ec22e83d1011f))) (q (q (w 0x16a437b86f90d2a 0x15f41df87a1084e 0x29f21dfc5610772 0x1174230842706b2) (w 0x1bdc4ff83d08cf7 0x109c1df85a900ea 0x27fe2b0857d0f42 0xee453ec08d07b1)) (q (w 0x170c48586ac952f 0x1ab63cd84ab0922 0x1572485c0850e5d 0xf6254bca9703e2) (w 0xfd42ae8a9980ba 0x20c3974a9b8af2 0xf643c3822b153b 0x8ac3974a9f8772))))) (q (q (q (q (w 0x157454c878707ee 0x2a5c54d879f153e 0x1a9e3538490952f 0xa8c02185c906ed) (w 0x2a7e02183769537 0xb341a38a9b0699 0x116c47085a89537 0x15842be87a1084e)) (q (w 0x2a8e13087889543 0x1a7437d85af03e6 0x1e84213845b0d36 0xd3c27a8a9f0a1a) (w 0x2a84151855d12e2 0x1bee27a834f12e2 0x94612c82511545 0xb341a386fb0699))) (q (q (w 0x1e4454b8a0f1536 0x113c0798a868df7 0xf5c1ef83f70e5e 0x2a6e07280dc952f) (w 0x1b2437a8a690a61 0x170c37f87010d26 0xd642e287a1084e 0x172422784f50f36)) (q (w 0x1bfc449845a94d3 0x1a9a449c5c3084e 0x1a02353c4ab06b2 0x2845234a9f8d3a) (w 0x1e41aa80dd145e 0x1a6c1e8845b00ea 0x1a7407286810d16 0x1e2c3c38889150e)))) (q (q (q (w 0x109c22787930eda 0x1a9c3cd850d0f42 0x16ba340c4f50566 0x984543c5c3152a) (w 0x109c34081ef0f12 0x1a9c3cd850d0f42 0xe6c2ac855d08ca 0x13d422782b313fe)) (q (w 0x29a43cf878f12e2 0x1bec3c682cb152e 0x1c2a1cdc7970f22 0x9262e182490bbe) (w 0x85a1cdc9c10735 0x1e1c1df848f0796 0x7c402e8593081a 0x1c0437486290d0a))) (q (q (w 0x16a437b86f50df2 0x158417b84f5084e 0x15e43cf855f03aa 0x138c2ac857d0f42) (w 0x283c4b887910f2e 0x1e3c27185590af2 0xee41dd8a99115e 0xe6c27185590abe)) (q (w 0xefe324862c8737 0x25c2247c0f3144d 0x9ac122462d8b8a 0x14b450b845a8d03) (w 0x1ba644183d08d4f 0x15642af83b91531 0x1bee1cd846f0def 0x42c53988870945)))))))) (q (q (q (q (q (q (q (w 0x25c44ff488388de 0x45c26184a10556 0x1e3c50788830a42 0xa8c27a87910df6) (w 0x15e42af85810f2a 0xe6c23785590afa 0x1bec0308a1a8df7 0xe6e1cd846f0abe)) (q (w 0x1c42165c2cb07ad 0x220e1b386fb8086 0x1bfc380869308b6 0x29b452f48878b86) (w 0x1bfc38086c9115f 0x1db43c585c3110e 0xd243cb879b0f26 0x1b24457845a910f))) (q (q (w 0x170c37f87010d26 0x1e6c3c9876d0f16 0x22be3c683590f2e 0xd1a443c79b110e) (w 0x111c44349ff859a 0x15845484887884e 0xc5427a888694d3 0x1e84287832f0652)) (q (w 0x1e541cd82a90a26 0x29ce1ac8530910f 0x1e4254ac1f302dd 0xcc41948887082e) (w 0x221e3ca839b0552 0x11bc2af8a9509e5 0xaa41948517110e 0x27fa1cdc7950736)))) (q (q (q (w 0xe6c27a88af072e 0x17c10e45178f36 0x1e842138516910f 0x111c18a8513065e) (w 0x155c1288a868a2f 0x1484213818f09e6 0x1e5428b85c50f42 0x946223839b09ea)) (q (w 0xf32457c5130b95 0xd64159852d13d2 0x118403a808e93d3 0x1b3433f8699079e) (w 0x27fc1a7852d0d96 0x1e3c4b889e90f1a 0xaa41c483b5075e 0x9443cf84ab0a2e))) (q (q (w 0xde427a87950f36 0x23e22387970736 0x28406180cf0e9d 0x16bc20780e504b2) (w 0x1a4c37a86890cf6 0x19e433e87010dda 0x27fc3c682b3079a 0x1e3c2e489710a6a)) (q (w 0x109c1c483b50762 0x143428787a10552 0xde427a8795011e 0x23e22387970736) (w 0xca4061c3910551 0x23e047839b0f2a 0x23c067c3990f21 0x2c43a7408f8736))))) (q (q (q (q (w 0xed645a85c284a3 0xa6c35086f10c95 0x192e25584908a2f 0xa6a33dc0650ab5) (w 0x13d4534464f8c9e 0x17143d08427088e 0x156c032839a8d13 0x33c047846f0d12)) (q (w 0x22bc154408f8736 0x1282047c08f0f2a 0xe4404740cf8592 0x2284253408f8736) (w 0x2a3431a46898942 0x30a365c2470c6b 0xe6c3ca808f0a1e 0xe6e1308242811f))) (q (q (w 0xd3c1b386fb0691 0x1bfc380869308b6 0x111c3cd84270b86 0x22be2e287a09143) (w 0x21d2450c3091142 0x116a43ac8a107be 0x111c44948a1912a 0xf7c3cd878d06b2)) (q (w 0xaa443a88af0596 0x2ec4fc48758f2a 0xaa443a88938f22 0x1a4c4a048758f2a) (w 0x1bfc388870101ea 0x27fc2e1834f06d6 0x22d63c784490612 0x11b424b8125145d)))) (q (q (q (w 0xa6c32986910d46 0x116c42d83e307c2 0x1b3434986ab0cd6 0x1c1438387010dda) (w 0xd6415984490dfe 0x22d43c689e98b86 0x13443c9876d0f16 0x1e6c3ca82a9062a)) (q (w 0x1e3c22487870f2e 0x1e541548893084e 0x37405084109127 0x14fc4494a69945e) (w 0x2502449c8af10ea 0x2424b4941912a 0x1a8c304846d147e 0xf8414d86530d22))) (q (q (w 0x19ac22d833d07c6 0x1bb436686930d56 0x1bfc38287070e02 0x11243c9876d0f16) (w 0x132a51fc3590566 0x28fc2e14a8d8296 0x134429f88b50f1a 0x83c3cb879b062a)) (q (w 0x22d6213878f0892 0x1e3451f889b0f1d 0x105c210832d13fe 0x14fc45a87910616) (w 0x1e54154831509a2 0x1e5c3cd88750f1e 0x21d64578893041e 0x1db43c589e90f0d)))))) (q (q (q (q (q (w 0x22a41ee48938f26 0x1aac24882ab07ae 0x11942e187050dda 0x1e54154830909d2) (w 0x214203489b811e 0x226a454c3d707ba 0x1e7c255889b888e 0x15740888586915f)) (q (w 0x27e405f806102de 0xc2427788af0f22 0x167c3ca82a9011e 0x194e329829a915f) (w 0x18042488691055e 0x4fc2ac810908ca 0x14cc2b0856d0ade 0x1bbc35786cf110a))) (q (q (w 0x116c281869b0d3a 0x1b3e1ac84ab0d4e 0x109c3c8830b082d 0xb2c1ef86cf0842) (w 0x1e2c457878d1422 0xc543cb87930eda 0x1e7c3cd87950552 0x8d439748af90ea)) (q (w 0x15842328558916b 0x1b9c35588850922 0x1bfc38287010dda 0x8242c349e98956) (w 0x228251fc5590abe 0xc244ff8a95869e 0x25c421386cf0f1a 0xc543c9876d0f16)))) (q (q (q (w 0x1e3c22687970f3e 0x1e5443a879b0552 0x25c43674a97915e 0xcb44ff878d141a) (w 0x1e4418584170842 0x1db43c588af152e 0xaa418a87970f26 0x21d43cf879b0f2a)) (q (w 0x1e5c4f485c28d9f 0xf72457c79b088e 0x101c45782ab0106 0x12ac44d82cb07be) (w 0x1e5c3cd88750f3e 0x27a618589be9137 0xc244ff836b10c9 0xacc45748658f2e))) (q (q (w 0x1e5c4b888650f1a 0x1e3c3c8879f0f36 0x1e543d089e9141e 0x1e844f487911136) (w 0x21d43ca82a90d9e 0x21960c185088d9f 0x1cba375c6eb0b25 0x21d61ef83fd091e)) (q (w 0x1bea44dc5c90d9d 0x2a741ec46fb81ea 0x2672457c3df07e2 0x133429e4a979192) (w 0x2a5c0b7810b0312 0xda427789ff0112 0x1e54154808f0612 0xda644d879f0d9e))))) (q (q (q (q (w 0x3b447280ad0e9d 0x289c266c3c301ca 0xb2e16583df080e 0xdec03a800d14d1) (w 0xf341e8849706aa 0x1a1c33e86ab08b6 0x1c0437c86ed0d26 0x1bfc381870501ca)) (q (w 0x1db43c585c3144e 0x25c415984470f26 0xda43c682cb0f1e 0x11943cb8447084e) (w 0x1e542cf889b147e 0xda62e387a08597 0x287a165c6cf0596 0x18402d816f0222))) (q (q (w 0x27e44f485c9017e 0xc2c367808f09de 0xb2c3c887950552 0x226e4ed829a8cfb) (w 0xf3425883a3070a 0x17dc33c8491018a 0x1a7432487010d5e 0xacc34d869f0d26)) (q (w 0x28344b8878d08ba 0x3b433e878f13fe 0xcb43d0874f04e6 0x27a40508421087e) (w 0x1e4c3c589f9082e 0x13a423283150a7e 0x1e442e4879f0616 0x1e5415486cf0596)))) (q (q (q (w 0x1182165c797011e 0xfd454c43a3928e 0x19f634e868a8cf3 0x3b43c48a6f0e9d) (w 0x1a4c31d845f0736 0x1bfc38587010c92 0x17143d084270b86 0x283c4ff834f06ee)) (q (w 0x224a345c5c90812 0x1e34159885b05f2 0xe6c3c481ef0d16 0x134429f84ef02a2) (w 0x109c3cd81d5011e 0x19ac38586490c76 0x1e3c2e187070d9a 0x17242e287a10f2e))) (q (q (w 0x297a1cdc409141e 0xf141af84910a4a 0x1a4c513845f07c6 0x1bb435586ff0e02) (w 0xc3a31dc5c30e0a 0x3cc388872f14b6 0xbdc206863b01ea 0x1c0c37c86870736)) (q (w 0x1e843cd84270b86 0x1db43c585c50b92 0x102450782a30f26 0x119433c87970f1e) (w 0xb2c2bc855d0ab2 0x93412487888737 0x13bc20f81510142 0x29e442d424d83aa))))))) (q (q (q (q (q (q (w 0xbdc186878d0566 0x11242bc855d049a 0x17243cd86790f1e 0x1e5c047839b0f22) (w 0x93616585790aba 0x1e6a165c86d0d09 0x1ab43cb439b90ee 0xe6e1cd87968c77)) (q (w 0x912038c0710781 0x7c44ce466b8c6a 0x1a1618784e88cf3 0x8d410e80810e5d) (w 0x9343cf8679133a 0x267411a890a849b 0x1a2e37d83488d0f 0x22d234dc68707b1))) (q (q (w 0x225422f46ab87f6 0x170c514840e8d5b 0x1b3615983388d5f 0x5ba367c2b310b5) (w 0x164a37cc24b0316 0x33c4b886ff8952 0xd3c23047038f3e 0x1e7c33c855e8e0b)) (q (w 0x1c1e16383d68cf3 0x11bc2ac85790cf1 0x34453d4679849a 0x22bc030805708b6) (w 0x1c0434986e70e06 0x1a24155885b0cd2 0x1e6c1ac87950f3e 0x2a6406746698f1a)))) (q (q (q (w 0x158433485970b2a 0x16562af86f90ab2 0x16542e385c9147d 0xc2419587911422) (w 0x19e4154830b064e 0x11bc27482f70f2a 0x936047824d127a 0xcf22cac04901c5)) (q (w 0x121c2c246698556 0x19e624188d88b0b 0x14722c3c4870b0d 0x120c265451d890a) (w 0x133e24184ce8997 0x146a290c4850a41 0x121c2aa451b890a 0x58e08181628aab))) (q (q (w 0x15ca25cc47b0971 0xa3c15f457388fe 0xc161488304857f 0xc02181c2910605) (w 0x40c0b243018522 0x12ee23d84ba82cb 0x15d225ec47b0979 0x11fc2b8457588fe)) (q (w 0x78608281e08ae3 0x49a0efc10503bd 0x11f428541278202 0x141e23e85068a17) (w 0xe021c2c2930709 0xa4c1c143818526 0x58608181608707 0xaf2094c1010251))))) (q (q (q (q (w 0xa3c15d42bd851e 0x11ae083846a8577 0x11b2234c10708d1 0x1fc4b4446d820e) (w 0x1c062238a468df3 0x2932436c10511a1 0x40c0aa48938522 0x2346224891c82ab)) (q (w 0x2a4a46cc291145d 0xa4c51e490b888e 0x17462e88000923b 0x422000c5d30001) (w 0x17ec08445d38bf2 0x17ee2fe81088bf3 0x4222fec5ff0211 0x193414d41098c02))) (q (q (w 0xa6e328829a8bff 0x170a170c65f05c1 0x1bb417045c38e16 0x17d634e85f485c3) (w 0x17da2f4c6490bd1 0x1bc435045f78c92 0x192637886568c03 0x17b22f2c6f10bc9)) (q (w 0x1bc430245ed8de2 0x182e378860a8c0b 0x17e2306c6f30c19 0x1bcc2ff45f98de6) (w 0x17ee37285fa8bff 0x181a326c6e50c9d 0x1b1c2fe46078d8e 0xa6e363829a8bfb)))) (q (q (q (w 0x17ba2f1c6910bc5 0x1a4432d45ef8d22 0x194634886648c9f 0x174232bc6910ce9) (w 0x1a4432945d18d22 0x17c631e85f08ca7 0x18c2309c63d0c25 0x18f400046318c7a)) (q (w 0x11ae14a846a8003 0x11b2234c29508d1 0x11e4235446d852a 0x11a623c846888d7) (w 0x11d2236c47908d9 0x52c33c44758902 0x15561d985548c7b 0x1b3232dc2ab068d))) (q (q (w 0x294340465f85f6 0x19d616b83428ccb 0xd0a33cc1af0519 0xa0a340c4b10966) (w 0x62c0b846918316 0x1a8612b82530d3b 0x21e420746c780c6 0x292c37a894b0b5a)) (q (w 0xed429846cd8bc2 0x1bb618389fe8dcb 0x157a378c01f1239 0x14c2379c55b0766) (w 0x1af453b470b8386 0x21e63cc879b1476 0xad415683231315 0x136c270840d0042)))))) (q (q (q (q (q (w 0x1af433e833b0672 0x1e4c53b888911de 0x251e17d876d0f16 0x17524b4c0af04a5) (w 0xed4296498b84e2 0x276e53c833a876b 0xbdc17d88f70f19 0x283603a80da93d3)) (q (w 0x2a1a507c1570685 0x28463cc879b09ee 0x872445c88b0821 0x13dc3724a1f83aa) (w 0x28a61bc841a8dcb 0xadc19e4a2f8142 0x247c3544037806e 0x1aa654785ac856f))) (q (q (w 0x15322a2c5450b59 0x292c36686d503aa 0x28f60c785208d9b 0xf3a523c4e909e6) (w 0x194c35a4a4d80ee 0x141c32986c294b7 0x1acc25c46c3830a 0xc3420e4a698bf2)) (q (w 0x29e602d83d894df 0x228c4ce4a7b8836 0x2a4e00d809c950f 0x2a5e28185010685) (w 0x2a66050807501b9 0x105a550c4f70a59 0xce41bc8aa385ee 0x2224482866d07a6)))) (q (q (q (w 0xc345234aa591f2 0x2a9e1bc83d8948f 0x221a554c26112b1 0xbec5154aab80ca) (w 0xad4010891c9457 0x251c270885b0676 0xd643b6879305f6 0x22243368a4b0d76)) (q (w 0x2ab61bc83d6928f 0x24c2557c795022d 0xcdc22d4ab181da 0x252c47683cd081a) (w 0x23e45258889120a 0x2ad600582be9567 0x2ade1ac833b10b6 0x12e255cc3591141))) (q (q (w 0x2aee2c984b98286 0x21a255ec37f1565 0x2b065158abf86f2 0x2b0e1ac84cd08bd) (w 0x1032562c3790819 0x11bc1bc84e905ee 0x122c2964ac7849a 0x1b2426d8ab710b6)) (q (w 0x22242f086bb0cda 0x23c3cc82fb1496 0x2ade1f283ed09ea 0x2ad2564c5d50d89) (w 0x17fc19d83390cb2 0x2a42565c3ed08a6 0x4fc2994acd8ac6 0x13343974acf896e))))) (q (q (q (q (w 0x117c4b883f115a3 0x2b4e1ac879f1572 0xdfc1e780751311 0x3cc39784cd0f1e) (w 0x8bc0844ad588c2 0x23040de81c115af 0x2b541f684550ca6 0x109421184290e9e)) (q (w 0x2a7c2f0835915a6 0x1db43cf888911da 0x230256ac7930f16 0x1d3c39780fd10ae) (w 0x117c230842907e2 0x178456a8ad981ca 0x1e7c1ac888911da 0x4e609c810895ab))) (q (q (w 0xf6c56dc05f07ad 0xd6c07d871095bb 0x141a56fc0e508be 0xd4436145078d82) (w 0x158c22f85a90b5a 0x1e4c2e387a1099a 0x292c48f879b0f16 0x1cbc1f483ed12e2)) (q (w 0x1282266c79f07e2 0x1332570c2c50982 0x25c41f8872f1582 0x22244768ad507be) (w 0x29043d044cd8f3e 0x247c2668a418b8e 0x1e7c4448a4b11da 0x2b42266cad50f36)))) (q (q (q (w 0x109c1b44ad181e6 0x133656a879b099a 0xf6a56ac2c50941 0x2b0a571c2ab0106) (w 0xfc4397888911da 0x2b0e3cf89710f36 0x422570c46f15c1 0x2b840474ae584e2)) (q (w 0xe0e1c1840c95cf 0x2ad619d8ab50671 0xe0c23683370921 0xa6c32986730d46) (w 0x16a422f858b06a2 0x27c44a5891f11da 0x1e5c47c8a4b1112 0x1e2c3c984f515ce))) (q (q (w 0x1cbc56087990f3a 0xfb41f283e907e2 0x16442484ae787be 0x117c3cb8ae9866e) (w 0x27c44a588ed158e 0x23e45258889145a 0x1a8c236824d06f2 0xe2415483150ca6)) (q (w 0x1e2c3c98795049a 0x1cbc56087990f3a 0xf7c1f683e907e2 0x2ba41c14ac795ce) (w 0x117c1a8829b0ce6 0x22244f8894b11da 0x1e5c23288f91496 0x2b1c14e8ae10d0a))))))))) (q (q (q (q (q (q (q (q (w 0x1e4c560879915ce 0x1e7420483350f16 0xfa41f283ed07be 0x1e8456883f10e5e) (w 0x1e7c4b88ac30b8e 0x2b0655c8383899a 0xe0c561cad1144d 0x2b862378a3e958f)) (q (w 0x1734208801f067d 0xf4424b800d11b2 0x194c49286a308da 0x19b4476845b06a2) (w 0x222448289f11296 0x2acc1bd88f91496 0x2b9e3cb800d8566 0x23c14f82cf15c2))) (q (q (w 0x1e4c3ca84d10a1a 0x13343ce876d0f16 0x2acc1bc8ac10f36 0x2b061c18ac70f1e) (w 0xad41e88007067d 0xd541a8891d15d3 0x104426f845b004a 0x252c35d866d11da)) (q (w 0x23e45258889120a 0x13d4560879905f6 0x1e3c559876d0f26 0x1e5a560c383158e) (w 0xb3c342800d08de 0x1e4c268824d053a 0x102419a876d0f16 0x3655983790f3a)))) (q (q (q (w 0xcfc27082b308d5 0x173400f802515d7 0x194c49286a315d2 0x104422d835506a2) (w 0x252c35d866d11da 0x23e45258889120a 0x2b04006879905f6 0x2b1c3c78ab306f6)) (q (w 0x13343b6878b0f26 0x21f43cc400d8706 0x2b2c16282fb0707 0x14b425484ab0f2e) (w 0x222453b866d12de 0x196422983e5156e 0x1e2c3c983ed0bfe 0x2ade27a8423084a))) (q (q (w 0x3dc560c08301b5 0xc455f84130142 0x22244a5866d0676 0x14343cc82fb1496) (w 0x109c3d08ab70f36 0x114c1ef84290e9e 0x13a255bc3f10e5e 0xbec3cc8ac788de)) (q (w 0x1e4c3cb8acb05ee 0xf9421184250f16 0x104c0508ac095db 0xbec19d8031157e) (w 0x14b4299818310aa 0x25bc56c8aed0956 0x17844a5866d11da 0x109c525888914ee))))) (q (q (q (q (w 0xfc4397845307be 0x1e4c1f6864d0d82 0x2adc21184250f16 0x171c3cd4ab78f3a) (w 0x109c3d08ab71583 0x343cf84cd12e2 0x15ce1008572956f 0x23b456ccad108c1)) (q (w 0x2adc3cd83591112 0x15f41c4855895db 0x15ce2b9859295df 0x109c3d085c715d9) (w 0x102c42d4aed801a 0x251c1c14af1879a 0x1a8c3ce879708d6 0xacc3c587930ca6))) (q (q (w 0xa6c36f85730952 0x19b457882ab055a 0x23e4444890510f6 0x109c212878b0f26) (w 0x2bb43c78ac10846 0x3421387a10f3e 0xf6a006cab7099a 0x15fc2ad4383810a)) (q (w 0x1a1c097821e899b 0x1a1e140827f155e 0x28d24a3c5511151 0x143619a850d0a32) (w 0x4f40018215024d 0x12c4170833d092a 0x1e4c303829b06aa 0x2b92001c9f10f16)))) (q (q (q (w 0x50c25881fd0ca6 0xe142b185930b56 0x1e8421880030ce6 0x1e2c3c984f50a1a) (w 0x21ec21087910eda 0x22243368a4b123e 0xf341e8839f06f2 0x4f615988f9120a)) (q (w 0xb8618e83190671 0xce401180070001 0x2b94146450d867a 0x115c29e81af045e) (w 0x194c32a850d069e 0x164c0a184a90962 0xe142e387a10ac6 0x4f417080030ce6))) (q (q (w 0x19b41e683d1073e 0x2224323890510f6 0x1e4c15985c311f2 0x343cf876d0f16) (w 0x15ca001c9710f1e 0x194c35986e10972 0x4f647c887b0bfe 0xf3225cc2330211)) (q (w 0x14341e84519870a 0x1a34347864d055a 0x12a42b94607886e 0x11ac30084a10dba) (w 0x36a347c4650f2e 0x143433b46dd8162 0xe161e683d1070a 0x11bc3cc8aa309b5)))))) (q (q (q (q (q (w 0x23e443d8379146e 0x1e743c88a4b0d76 0x130443e4a378556 0x136c3cc4aa3811e) (w 0x146415583371546 0x2494351867108d6 0x1e2c3c983550ca6 0x2ade3ce84f50f2e)) (q (w 0x2a8c20e83290621 0x2adc1c282ab0162 0xcd43b6878b0f3a 0x194a55bc7970f22) (w 0x9c4230810906aa 0x16ac119822f050e 0x10b43a78ab70ac6 0x171c3d084350862))) (q (q (w 0x1db43c5879309ea 0x1e3c210800d0f3e 0x23e4482800312e2 0x19b4525891f0d76) (w 0xe1255bc88911da 0x106a572c355055a 0x2bc61bc8aed8162 0x2bce47c887b1575)) (q (w 0x130c0ba81e5155d 0x267429e8109043a 0x169414681af027e 0xf3c03a8af30ade) (w 0x1e4c1a7845715e2 0x191c29184210eda 0x1e5c47c89050b86 0x1b720f2c4350e9e)))) (q (q (q (w 0x169603a80e50062 0xcec17b80b10839 0x28dc36ec3cf0b4a 0x7942308af30b42) (w 0x10d423585190e9e 0x4f435986a30ce2 0x1e4c2ff8653124a 0x23b43cb85230842)) (q (w 0x19b457287910f3a 0x1db447c89051112 0x28dc1e7413d8f16 0xcec15585a50d1e) (w 0xc64170874f08c2 0x10c42198323063a 0x1e5c2108791027a 0x19b447c887b120a))) (q (q (w 0x2bca09ec88911da 0xcf20f2c5ff0d66 0xab423083d10b4a 0x158c3a781e506aa) (w 0x171c3d084350862 0x1e7c3c58793027a 0x25c43c7800d0f22 0x23e448280030a46)) (q (w 0x2adc44488ed0cda 0xc21683688007 0x4f644d85188007 0x19cc12682cf0535) (w 0x1e4c1e6851906f2 0x932339c79d0f16 0x1a3e3ca82a9071a 0x226e2ff86b31575))))) (q (q (q (q (w 0x16aa51bc9c50835 0x424281853102fe 0x1a8c234854b03f2 0x2b3c2c984b50ca6) (w 0x23e443d86d70ac6 0x29dc4b78a4b123e 0x14b42d08592896b 0x19cc155887c956f)) (q (w 0x1e4c26884b50f3a 0x23e4482876d0f16 0xa2c2984abb8f2e 0x2aec3cc8acf89ee) (w 0x12ac3cd8a7712de 0x10c42168ab70952 0x29dc4b788f910f6 0xd6444488ed08c2))) (q (q (w 0x3b43034ab78f36 0x181e3b6878b0f26 0xcec2d28af1079d 0x108421983190e9e) (w 0x23e448287910c0e 0x222447684610cda 0xc55b879b06b2 0x343cf878f12e2)) (q (w 0x193434684368b4b 0x181e05d841c886f 0x10bc1cf86dd0e9d 0x19b447684610b4a) (w 0xd6447c8889120a 0x1e3c4b880030f36 0xe210800d0f22 0x29e22d2c3810a91)))) (q (q (q (w 0x105c20d830b07f6 0xc2c274468d8f2a 0xe5420b46dd8a1e 0x7941aa8ad894f3) (w 0x23b43c587930ac6 0x2ade24485231112 0x1e7455dc39315d9 0xc210879f156e)) (q (w 0x10b4218800d0f22 0xa3255bc4350e9e 0x42413885ab0306 0x1db43c98457045e) (w 0xce4011830495e3 0x122c2338305867a 0x198c3388af10b4a 0x12c43268653124a))) (q (q (w 0x1e4c2b185930966 0x1b5c2e186470f16 0x292c48f88f910f6 0x10b421888890cda) (w 0x1d3c2108aba95e3 0x2bc40f24abb886a 0x1e2c3c9835506b2 0x7962b1842d0862)) (q (w 0x1e7c55b8af10f2d 0xc55d879d0786 0x12d255bc00d0f22 0x2adc3cd8885159e) (w 0x1e742b181e508c2 0x1e4c218842d1576 0x1e443cf876d0f16 0x21ec00183c3001a))))))) (q (q (q (q (q (q (w 0x25bc44488ed11f2 0x2b620f2c36914ee 0xc0f2879b06b2 0x1e6a0f2c88911da) (w 0xbdc53c44b586d2 0xf0c3c587931596 0x1a3253cc42107d2 0x119c3cc868d872a)) (q (w 0x10841f8872f14f2 0x19b42d284310f22 0x19c447c88890dae 0x1e4c2188563124a) (w 0xfa41f683c30f16 0xfc4346872e956f 0x29e2346c4210f22 0x58253cc8890cda))) (q (q (w 0x1534306810903b6 0x1964327802102ee 0x137c1bc858b096e 0x14b4298833b156a) (w 0xc541918319146a 0x1e6c346879914f2 0xcd43b687930b8e 0x1b5c22983ed0786)) (q (w 0x19b452586bb11f2 0x1e8453b896f1112 0xc3cf81e5156e 0x183600687910842) (w 0x14b4299832310c9 0x1344560868d8956 0x1e843cf878b0f26 0xc8c18c84da90cb)))) (q (q (q (w 0x14cc27d8138946b 0x124c2e3879b0a5a 0x19c42d285670b16 0x119c51a8653124a) (w 0x25bc30688650f32 0x29dc4f886d70d76 0x2adc3d088f91496 0xf0c3b6878b0f26)) (q (w 0xfa41f6800d0006 0x4e63cf81e508a6 0x1e72306c39314f5 0x7941ef860d0272) (w 0x343c884210006 0x247c4768a408007 0x1e6c3cf8a4b1112 0x1ada09cc0031572))) (q (q (w 0xb3c53441e58baa 0x1c0c0c281fd0286 0x1e4c2d485ad0b26 0x1c0e3cb879f0eda) (w 0x2b1c432c30b0d1d 0x29a643e8aa30982 0x1c0c155856d0ce5 0x1e443cf846f14d2)) (q (w 0x1e6c3cb879d0f1e 0x13fc0fe85d48e07 0x16b42c981430d6e 0x23e443d8af30b52) (w 0x12e2534ca4b123e 0x146419b84db09fe 0x2494351867108d6 0x29a42b7856d0ca6))))) (q (q (q (q (w 0x1e2c3c987030f32 0x343cf83350eda 0x241409c8ab90f1e 0x247c35d88f910f6) (w 0x116c1a883551496 0xcde001888911da 0x292c48f82870b59 0x1c0c2b6813c8e07)) (q (w 0x1e2c3c983370566 0x4e43c7800d0f3e 0xd5447c8905144e 0x2224476845b06a2) (w 0x2ae425a41398006 0x2b0a09cc0030272 0x117209cc1390006 0xf5a09ec5ad11c2))) (q (q (w 0x934162887d05de 0x15340ea8a86866f 0xfc439788af06f2 0x1e7447c86d70ac6) (w 0x12d41c988ae896b 0x4e4006879112e2 0x2b4a006c3690f3e 0x1e6c001888911da)) (q (w 0xa742904003801a 0x2b1c279808f031e 0xb9c251400d88de 0x9ec0b84139894e) (w 0x16f4129417184ae 0x2dc12943698aba 0x22be12f8ab0896b 0x1072534c20d0b0d)))) (q (q (q (w 0x16c4844a7980c6 0x29ee15983cc9213 0x16b2543c3790799 0x1943634aa38b1e) (w 0x2ac612c85ac8d8f 0x1e5a55ac2b307a1 0x241c5434ab790fa 0x2b0e1628adc9583)) (q (w 0x86a55ac0751569 0x94406d4acb83de 0xcf422f8031086a 0x2a9447788ed00ea) (w 0x9461598a771112 0x1952552c5c90005 0x50425d4acf8862 0x15242d0852d0a62))) (q (q (w 0x94420d846906f2 0x3dc05886010d6a 0x1cbc3a789250ca6 0xf841f184350862) (w 0x23b4230845f07ce 0x29dc44486d712de 0x2a943cd835911f2 0xc2c4878b0f26)) (q (w 0x9463ce87a109a2 0xcec018805f01b5 0x2c420d841d05ee 0x23bc07280ed0e9e) (w 0x2b4e3cd835914ee 0x2502128c251154a 0x2506552879b06b2 0x10fe21f843b0551)))))) (q (q (q (q (q (w 0x3b43a780b11251 0xcc451e4ad981ca 0x1cba51ec4e909e6 0x1e6c55c83e715b2) (w 0x9442108941154a 0x17ec307816284a3 0x25061ca841a8c1f 0x10d43a78ad98162)) (q (w 0xd6444488ed08be 0x2bc63d08aa50f36 0xc57885c915a5 0x1e6c1ac86ac95a7) (w 0x2b4c2108af1954a 0x372569c2510f1e 0x3943c78af38112 0x94456980bb15eb))) (q (q (w 0x2b4e2e2800284a3 0x2bde18286611249 0x1b3c1f182b30632 0x94257cc3a506b2) (w 0x12ea128c79115a6 0x10b42188a5b94b6 0x117c230814105b6 0x25bc476852d0a62)) (q (w 0x14c257dca771112 0x215c19d88b39166 0x38c17b80f90062 0x2bf6058841d01ba) (w 0xd6457fc4f715f5 0x1e4c24485c90f36 0x1e6400185890f16 0x168426d4b018f42)))) (q (q (q (w 0x2c407c8a369607 0xbdc5818548946f 0x2c420d841d06f2 0x1e6a581c4350e9e) (w 0x2c0c22f8359154a 0x222436b86bb11da 0x1e5c23388f91496 0x1e843cc87911602)) (q (w 0x1e3c1f3872e954b 0x2c0606e808900f6 0x2a961288aa50f39 0x1c440768a370e9d) (w 0x17c20d4a3786b6 0x13dc54080b115fa 0xc2e487990f36 0xcf251bca370f42))) (q (q (w 0xaac06f8a818062 0x12fc3a784a10162 0x37a57ec0e501da 0xcf405d8b058062) (w 0x14b425484a10556 0x25bc57e879b09ee 0x2a9257ec0e511de 0x28de1288791146e)) (q (w 0x28da552c1330945 0x1e6a51bc0030b8a 0x2c261ac8b078b92 0x22244768afd08bd) (w 0x2c24001879914ee 0x2bf63d084210006 0x2c457a8ab501b9 0x39422c80ed0e9e))))) (q (q (q (q (w 0x37c1598a80956b 0x2ad405d80e515ea 0x29dc48288ef15e2 0x108457e879711f2) (w 0x94423a8a3715a6 0xc433442518f22 0x13a2334c0e307b6 0xfd41544a378a1e)) (q (w 0x13142504a8187f2 0x2b562628ad4956b 0x2bc621683e108b5 0x2bd625082e5019d) (w 0x2bf620083ff0551 0x195425781bd0ba9 0x29b4535852d0a62 0x29ae3b6878b0f26))) (q (q (w 0xb6c52dc14114b5 0xa32584c52d0a62 0xc2c5274b0b84c2 0x2c3629485ae949f) (w 0x5862e9860b02c1 0x2c3e47c86d70a91 0x2b7c20780a11601 0x178444486930cfa)) (q (w 0xdfc55e83e70e5e 0x9443d084270f3a 0x2b7e0f68220957b 0x1e6c1ac8ad10d59) (w 0xc55e878f0b92 0x94612887a1084e 0x94255ec20d0b09 0xbdc278425195a6)))) (q (q (q (w 0x9fc1408aae89e3 0xa06079890a84ff 0x29ea557c3fd0e5e 0x932384c70906fe) (w 0x11bc1728af507aa 0x219400643d590fa 0xe642af4865898a 0x15c414c84ba94f7)) (q (w 0x2bd619682a88533 0xff439783df0501 0xf7c55780028503 0xd541a886f0955f) (w 0x116c5748701067e 0x2a7c33e82b305f6 0x1e5c3cc86930cda 0x12fc12685e11112))) (q (q (w 0xc3b6879305de 0xde455c879b04a2 0x109c557878f1566 0xb3c57346f187be) (w 0x1e4c268824d07aa 0x14fc19a876d0f16 0xf7c559837904a2 0x7c3518aea95cf)) (q (w 0xd4448e8653004a 0x116c574870106aa 0x19b454f867d0d76 0x17844448a4b0d26) (w 0x1bc4573879905f6 0x2abc3c78ab306f6 0x1db43c58793084e 0x1bc61ef82510a7e)))))))) (q (q (q (q (q (q (q (w 0xff43978abb091d 0x1bc43c883df0006 0x11942744aaf84a2 0xf3433f88670922) (w 0xc2c56387970566 0x934047868f06f2 0xd64550408f8f22 0xacc54385588cff)) (q (w 0x1e6c25f879708e2 0x22243648a9f0cfe 0x166404787990bc2 0xf7c00184a905de) (w 0x2abc3c782510de2 0x2a7c2168384811f 0xacc4448ab90cda 0x1db43c5838586b2))) (q (q (w 0x1e5c37883df0a7e 0xcd4128808f07aa 0x1572047caaf0f1e 0x2c1a1eac57b03d2) (w 0x296a047c003011e 0x2bc4298843115ca 0x13dc33f83851572 0x1784364869306b2)) (q (w 0x16664448a9f0cda 0x1e3c0478799160e 0x1e4c3d086f1155e 0x14fc2c4876d0f16) (w 0x2b4c1ef800304a2 0x1d3c0568b00811f 0x2ae422f80e501da 0xc2e4879b06b2)))) (q (q (q (w 0x1e8421385e10d26 0x1d3c0588b008d1f 0x2ada378c0e501da 0x117a52dc2ab0566) (w 0x1e441ac8ab90de2 0x2c1c2f086930d1e 0x2be41c246f18006 0x19fc3cc88650f2e)) (q (w 0x1db43c587930a46 0x178436487a10a7e 0x18343c788890cda 0x1e4400186f10842) (w 0x12a404782510d1e 0x19321c2c003160e 0xc14339866307c6 0x1e2c3c984d114b6))) (q (q (w 0x29ac58446738a7e 0x19cc3cc84f70b32 0x1db43c5879306b2 0x1bd4364853f0b12) (w 0x222454f866d0bc2 0x1e3c3d08431085a 0xc37884210c1a 0x23c128868f0f22)) (q (w 0x23e0018b07070a 0x3b43a780b701bd 0x1714047425181ca 0x19ec2ac40038006) (w 0x11b430085d2811f 0x166617b865a870b 0x19ce1bf8a2d079a 0x19ee02180f901bd))))) (q (q (q (q (w 0x18ac1e685990819 0x28f43034599920e 0xf3c54c840e8d1f 0x1bc60728a9f0cfa) (w 0x1e3c1bf890b1112 0xaa4183868a90cb 0xd3c3394a5b87fe 0x22243498a9f08b6)) (q (w 0xb1c25046738bc2 0xf7c140886494d7 0x2c402180de8503 0x39c078874f0e22) (w 0x100452d486581ca 0x1e343ca88650e5e 0x116c1a78a270006 0xa043c885e10d26))) (q (q (w 0xa061ef879d0f42 0x123a432c02913b9 0x289a52dc72f07be 0x1bc61bf88890de2) (w 0xf7c3ce88750f1e 0xaa4183860690eb 0x296c20083ff122e 0x1e343ca88750f22)) (q (w 0xaf2140c2810006 0x4449865d052e 0x1034207800f004e 0x5ba200c3cf079a) (w 0x1be4154465d831e 0x7142fc861e8df3 0x21d61638adc8c3f 0xc0e49286610605)))) (q (q (q (w 0x15242a781fb0ae9 0x39437d80de8cc3 0x29361f38a4c9127 0x1e3c24882ab15b9) (w 0x2a1e02e825294b7 0x10441bc80a107b2 0x9642d182f70d9a 0x2c2c14684e90f12)) (q (w 0x13d427b85290f32 0x117c1b1835f14be 0x17844a586470d26 0x11cc52585c31216) (w 0x1e4c56888750f2e 0xc3c6876d0f16 0x1e842e4879b0502 0xa063c8879d0b8a))) (q (q (w 0x9c22f835f0605 0x1a4c17b840f0d16 0x28b44a583e307c2 0x1e4c52586730bc2) (w 0xdfc001878d0f16 0x1d3c52187108607 0x19ce37d80ed01ea 0xc0a366c5610b39)) (q (w 0x1e842e4879b09a2 0x1a2c2f543038b8a 0x1784516827105ee 0xc0c3cc8a1109ee) (w 0x17243cd80030f1a 0xc0e1bf85c50f42 0x103c22f80a11125 0x292c2f0894b0d26)))))) (q (q (q (q (q (w 0xc0c1a780030f1a 0x1e44140878f06fe 0xd3c35642818f3a 0x1a4c441845e8607) (w 0xc3c683490bc2 0x220e186868e8d17 0x1e3418686730d15 0x1a2e2e4879b0006)) (q (w 0x1e242f586fb04a1 0x13dc2f0826104e2 0xc3c687991422 0x1a2a128c7a10f36) (w 0xa0412886730606 0xc3c685c90b8a 0xa0650b853084a3 0x223a2f5c43f0839))) (q (q (w 0x1a4c315840d06f2 0xfec39780f308ba 0xb1c47b82f70612 0xf7c001878d0f2a) (w 0xf3400782bc8d17 0xdfc20042bd879e 0x1e261608adc8803 0xc3c6868b10e9)) (q (w 0xfc454e83da8d17 0x224e450888f87be 0x1e34163868b069e 0x1e44128879f0006) (w 0x2a5c09d84949143 0xfa444781fd0556 0xe6c2d685a907da 0x1db43c587930ac6)))) (q (q (q (w 0x1bd43cd87970956 0x297e47c89f10bc2 0xfc43c486f90e5d 0x2944568845d07be) (w 0x1e343ca8a5f0f42 0x222447684730006 0x9443cf88a10f3a 0x2b44181868a9143)) (q (w 0x1a2e1848a368607 0xfc43c4872f0df2 0xc0c2398a2707be 0x1e543c888a115a2) (w 0x9443cf80030f1a 0x944449879e8607 0xc3447b834f058e 0x1be6001878d0606))) (q (q (w 0x5ba449c3951149 0x13a4279818f1386 0xc0c37c8473061a 0x1172181c0030f1a) (w 0xdfc2cc86930ce6 0x22922ccc0030f1a 0x4f237cc30d14f2 0x1e842b186fb12c2)) (q (w 0xb0c37c8917087e 0x1e4418683470692 0x1e343ce87950b32 0x166654a878f0006) (w 0x228634986f51481 0x2fc441841f1582 0xd1c0b785b70556 0x63c3c7879d0df2))))) (q (q (q (q (w 0x258618684e909e6 0x14d43cd84ab0d4d 0x13a427a8961069e 0x11cc3788791061a) (w 0x1e3c4b885990f2e 0x1e74001878d0606 0x2912181c2510f3e 0x4cc1c385998116)) (q (w 0x23dc17783070552 0x1a9e0a5879510ea 0xa8c454862b1589 0x1a2418981331142) (w 0x21d447b89e905de 0x52c44787990f2a 0x1e7c16384a714d6 0xbb434446f18f22))) (q (q (w 0x1a9c37849618a72 0xb1c53584a712c2 0x19cc51346a78f2a 0x1bc64b880030f1a) (w 0x944001878d0d4e 0x1a9e3ce830308ea 0x17fc00886590575 0xd8c1af85650926)) (q (w 0x1e6c31d839b0956 0x1e5c001878b0f26 0x13724b0c8f913e2 0x42427d852f02ee) (w 0x159c24986530276 0x12ac1b1835f0aca 0x1e2c3c9879b0736 0x178436484670eda)))) (q (q (q (w 0x292c35d88f913e2 0x22844b049c38f2e 0x25862f0869308b6 0x296a32cc5ff0cb1) (w 0x27c43cb879b0956 0x15224f4c3df11f2 0x171c3d08563157e 0xf7c1f8872f13d2)) (q (w 0x23e436b83c312c2 0x116c45089c292c3 0x1784349896112e2 0x1e64353879708ce) (w 0x1e74128879f0606 0x6f40e085d484a3 0x12cc08e84928607 0x12ce160824c823b))) (q (q (w 0x1e5416180c30499 0x1bec521874e8187 0x1a9e001878d01da 0x116c1b3871108ba) (w 0xa6237dc8950f36 0x5fc2ea86b70dc6 0x80c29685310282 0x194c37085708533)) (q (w 0x2586186800c9143 0x228219bc397066d 0x16a414c820306be 0x9341bc8a2c8533) (w 0x1e44061887d098a 0x344b082f70612 0x1bd414c400d8f42 0x13dc50885e10d92))))))) (q (q (q (w 0x1e2c3c9800d0f32 0x12243cd853f0eda 0x21d43c783e107c6 0x1e341ef879f0f42) (w 0xe9c450400d8006 0xe5c53e40c38406 0x25862bc85588533 0x30e2d780c30b51)) (q (w 0x1e3c1cb84b307ad 0xf7c12880030f1a 0x28b43c844b38df6 0xf141a382f7061a) (w 0x1a8c23684910556 0xd7c06186530a4a 0x13443c58793069e 0x2624f4c3e107c6))) (q (q (w 0x3b43a7806b00f6 0x3d438880e50032 0xbdc1b589fe8133 0xde41c88a2d0552) (w 0x1c443ca8099049a 0xdae001878d01ea 0x1e441cc80990499 0x27c44f4845f06d6)) (w 0x14fc2f088f90dea 0x1e343cb83df0f36 0xf9c39783c30006 0x133))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760032774),(1,95663820496942),(6,41875611087039578095455639656741937198),(27,100949106390483070995275783),(52,247613397217947526234405797909),(56,73752592536779443454320793),(71,16376553698),(76,32155745888531608653054919495049540442579884761134),(97,517249969341432039186687935647780430217282),(103,8560329705974331457736),(132,14905419600110310195234),(142,13208413748962376736809),(147,10846928735012546469894),(148,10847144912192706764806),(156,127008761258150),(158,37783211930971210739318816),(170,264949393987766175309473579014),(174,837748151007264784),(176,2028384577127457100133599765872650),(177,10994736874783114616842),(178,10994736881380184383498),(184,76473192018134937227346074),(198,1139545412208287850),(239,1378133375436881971),(240,1378164161762459699),(242,13318999609771288756258),(292,423370803921633306),(296,1089966773644263470),(319,9334903777295393333294),(320,1589832798117167152),(332,133605160050871),(333,14794739153262386675778),(347,3121511),(349,12027664488512367419398),(350,6937391252185562137352696987500616),(351,12027736550504451858438),(357,2842945),(368,12322848430735546228806),(376,119308287082633),(384,12175256455500821782538),(385,15089945614031377539106),(386,6775141880085588885621298107613254),(409,2028448957264014187367244023218197),(411,8966176092743296991278),(417,2028448957264014187371642338213922),(436,76473524203656097062863002),(448,1522266157846528083),(449,972895730301067417),(450,282282369181081190045405478946),(461,594280738511622310112944390190),(465,28413003748232164083499022),(474,508966138500857936),(479,3547447),(490,1121529911972421813),(509,1026940026482163865),(512,31608786491257227466326270552290127688827178336290),(539,2515266406971510306941989988876316),(543,1026942225773822109),(564,194620672491619),(565,194621209362531),(566,194621209395299),(568,15705358563),(569,16242229475),(570,16242262243),(583,51683221241881),(601,72544219930270412355321902),(602,986391685037965469),(604,14905514202091300945954),(605,13282196222757367775272),(606,13282196226605859799080),(613,1080992019110232232),(614,1139544311555596466),(615,1117024664621220008),(630,8670987641972487217325),(632,1062978719843696715),(643,14610325769466728251436),(644,2515288693821595292415957181939756),(645,13429788193594314162220),(646,8296332500252484433236495423520791),(651,13097638698481107927106),(652,6937420966373282454330931436748870),(653,1135039063399416012),(654,1080994218401956012),(655,1135037413930401964),(656,1135039063399170220),(674,114852565067372739238002739),(681,14631485535),(682,136355885244595),(696,13724918087124272185396),(697,931043344219167655751412547668),(698,13724936103172250435636),(705,120409141239986),(706,1135041812513849524),(707,1135043461982617780),(714,927837191085932688),(716,1040449725517127863),(722,916177787583101432530488442964),(737,3539038),(742,1751936541212622854),(743,13651153631026661179442),(744,1823994135250550790),(745,14315123789751604543522),(746,15089887040847405711394),(747,8412692695292820635790),(748,3449143),(749,3023169),(750,2842939),(751,3547451),(752,3383390),(753,3318025),(754,3186959),(755,3514641),(756,3547409),(757,8412701696994047139994),(758,3186971),(759,3318043),(760,3350811),(762,3514653),(763,3547421),(764,14499591230488700059682),(765,14647165183078376472610),(766,14794739135668052885538),(767,14499591248083033849922),(768,3187043),(769,12617998506),(770,3186983),(771,14765744330),(773,3186987),(774,1094495670428696791),(775,2150183021712667094620374800023562),(777,3350827),(778,2213825487468602064910),(780,2482270),(782,1364652816480206896),(783,2271877479334687806636249575604240),(785,3186995),(787,3383607),(789,3383643),(790,1139528365146578990),(792,3350841),(793,3383611),(794,2580574),(797,594280738511622300217339592750),(798,136355079839911),(802,2892097),(803,3547457),(804,3187015),(805,13208413754460270772294),(806,14647165200672710262850),(807,3318087),(808,3318091),(809,14942313105852063088706),(810,15052993570294320398402),(811,3318099),(812,12064621030353373036610),(813,114363102478407),(814,130304611565739),(815,826976288808761382545797021775),(816,921139219441970303187357958226),(818,11585118278274758623261),(820,827009236169686802115452338255),(821,423371354281492506),(822,3514703),(824,3187027),(825,113811130794017),(826,16617155289764583561958767352223170594),(828,175933739204640),(829,113809990828177),(830,3514715),(831,13577366650333239771215),(832,20106703344301110340738612848971055138),(834,8707921672962785788108),(835,5132021623008758960746238179221550),(836,74962256293719262832951494),(837,1085496717980852429),(838,4103505916690493054526937070523963172245274690),(839,9298240006267967594698),(840,1135011022027186332),(845,7969961829222809804846),(846,128655545450667),(848,1053945129088696474),(851,783706056064090145),(852,563013731404709948),(853,68916778573347934652276782),(854,51683221176352),(855,423388948615282714),(860,3383659),(861,3416427),(862,3481963),(865,2271899778577775247328590166507581),(867,128657021952174),(869,423371354281426970),(870,136904768684149),(871,12322934004626561294410),(873,3383667),(874,3416435),(875,3449203),(878,1085496717980950733),(882,4612194984015461744688),(884,28413151358217948825387030),(885,1589837196700745816),(886,69521315265630145689002184),(888,9150548926544015491118),(889,133605831123122),(891,1094498968695120082),(892,129207382008015),(893,8855220833398968483886),(895,1693481561117065304),(896,1558314196654440474),(897,563013731404709921),(898,1585381974108471328),(899,1040450275608510671),(900,34760417766588171598618703),(901,1657386792527724561),(964,118761685901513),(1066,13429788191944845393964),(1067,95667176218673),(1068,1504246261309063238),(1069,1504264403250921542),(1070,196819561537603),(1071,196819561537571),(1072,68916704768359992030445718),(1073,113813011112078),(1074,2028463814962558657141726528421931),(1075,3481959),(1076,118761685926041),(1077,1117019161626460249),(1078,34458075451054643992690728),(1079,1117024659184681049),(1080,103366643826839),(1081,932357836364963985),(1082,127008090284239),(1083,4464634545523806421080),(1084,594281947437459929245023813678),(1085,3449209),(1086,1094503917638443206),(1087,1080949679992578107),(1088,3383599),(1089,9298240006267967594703),(1090,13872496542763753201752),(1091,14161469618),(1092,3506270),(1093,423388948615217178),(1094,3088478),(1095,7932991760086959071278),(1096,1914086473058533414),(1097,1058466873409724623),(1098,2891870),(1099,51682952740896),(1100,1080990364070625361),(1101,511804786775564539325184919369362346410050),(1102,1310862),(1103,1990839),(1104,2434178864865468816033824912195636),(1105,12282380441),(1106,1058466873409683663),(1107,127005875388585),(1108,74961333870937287085834423),(1109,1026937277300465809),(1110,16308953238),(1111,3468402265405585227805),(1112,11142315338119512449038),(1113,1508768004824498224),(1114,95667713155118),(1115,4464621029226762076208),(1116,16308953241),(1117,13577348635933522133040),(1118,14765744338),(1119,1035945575932575886),(1120,124523824041331083014701088),(1121,2515288693821595256373964144181282),(1122,1058448728514674830),(1123,11142297321521979711530),(1124,133603213631638),(1125,8043712770668483002454),(1126,1080983767806247005),(1127,126456051998822),(1128,3247018814125625311254),(1129,1035927981598785678),(1130,1035941725963935914),(1131,118209782169742),(1132,247615514018881117783834509318),(1133,1445688469694529562),(1134,1044962122311065775),(1135,1139547611231568050),(1136,3121505),(1137,118208238665881),(1138,6420187598263966941230),(1139,720660613042978870),(1140,113811198836890),(1141,819733752497750062),(1142,3514721),(1143,3481935),(1144,2744623),(1145,3416379),(1146,981872690033008735),(1147,1040449725382910154),(1148,3440734),(1149,1139531116141191322),(1150,3481903),(1151,117659421892654),(1152,15369715807),(1153,138553095848031),(1154,3449175),(1155,3383639),(1156,1499291),(1157,68725584363552),(1158,423364756406321166),(1159,3547439),(1160,136353803845687),(1161,136353804632150),(1162,1040432131183337622),(1163,1139536064883155144),(1164,1116992769119412278),(1165,1117010367546597430),(1166,2028466291749516060052333485178886),(1167,3416445),(1168,113811266068650),(1169,963869287847886934),(1170,14315123807345938333762),(1171,1135006073687965820),(1172,10738679961),(1173,12550668441),(1174,133606032556210),(1175,16309330098),(1176,3468402265405652336672),(1177,120409073827982),(1178,117660227199034),(1179,120411020517526),(1180,113811198787734),(1181,1139547611231699122),(1182,1094504467595583658),(1183,14698152086),(1184,120960977658010),(1185,3383631),(1186,2892111),(1187,5030644245775483433262286930231479),(1188,28413151322184753759911950),(1189,3416411),(1190,2842967),(1191,1094503917571162290),(1192,1085494517078286505),(1193,1040432130981970062),(1194,8929260079443331440723),(1195,138548934582331),(1196,51681073430560),(1197,563001633689305117),(1198,1035930179346415677),(1199,1089973374874959933),(1200,1121529913046376658),(1201,1135035759427665981),(1202,13208413754460270542886),(1203,16309330130),(1204,103366643826845),(1205,12550856854),(1206,12550856857),(1207,3481969),(1208,1117010367009726510),(1209,129206173802669),(1210,131955691233424),(1211,94905289007684416478355482),(1212,120406858686539),(1213,128657491894475),(1214,86321998798998),(1215,118208037339289),(1216,1053962723422486682),(1217,8634062630274930524303),(1218,103366643867802),(1219,8486484158686758821927),(1220,10738704534),(1221,123617277192007761833295906),(1222,247607957051759260403119505414),(1223,11142315338119445266446),(1224,136355146186807),(1225,37781108790450133814878222),(1226,128655344148651),(1227,1135028616293875868),(1228,16644243511),(1229,9150422825756194070571),(1230,100067236061230),(1231,113261912252470),(1232,136353267253343),(1233,120960977617083),(1234,14631419999),(1235,11585073224686030372890),(1236,11142297321521912561678),(1237,14020088512500852293692),(1238,117657945423927),(1239,13208332681418425950255),(1240,1058466322848465038),(1241,14362984543),(1242,129206979223647),(1243,1657386792259018769),(1244,1058448728581857422),(1245,1360165705768886314),(1246,13651108582383788974135),(1247,9335079442422691348680),(1248,14698561738),(1249,39881505258596023991900471669914476590),(1250,14161281178),(1251,12507342870528068485154),(1252,103915594293390),(1253,96218677321870),(1254,11585073225236054728730),(1255,13355960682153647882282),(1256,1950091627960090666),(1257,119859250454586),(1258,10402652218),(1259,126458467762271),(1260,128657491050591),(1261,423382350740144142),(1262,2028463814962558657141726528421898),(1263,9298086821201158496334),(1264,136349844701274),(1265,131953073455153),(1266,131951059410991),(1267,14020088508102268911676),(1269,1035946125889749142),(1270,972895730905194646),(1271,13577366650333239574576),(1272,3449191),(1273,1040449725315760270),(1274,1026942225639637192),(1275,114363102478511),(1276,120410617782426),(1277,14698070158),(1278,1080963428250878096),(1280,1914089222441615402),(1281,113813011087535),(1282,12282232982),(1283,1499296),(1284,16616688732438838669006218255830958086),(1285,1094477526070542490),(1286,87971266150423),(1287,145657470096019569166547312004427082432546),(1288,594281947437459927045866225710),(1289,119311374598343),(1290,12987016786332369551377),(1291,3023201),(1292,1094495120471548054),(1293,1094498968963555482),(1294,1058466322915647686),(1295,12282150963),(1296,18112759891526742782501742838389424141),(1297,1094498968359362743),(1298,133056142303399),(1299,51683221241888),(1300,120960977158227),(1301,3948026620722459328591),(1302,68725584314442),(1303,120960976576539),(1304,127007620407462),(1305,1099011915513651410),(1306,1630361895557636173),(1308,8670992143371883397274),(1309,13356005721448725102666),(1310,9298240006267967611082),(1311,76171477315282266889027794),(1314,1040449725517127830),(1315,76171182131347190535807180),(1316,9335146991469098057834),(1317,3407966),(1318,12617996332616565317657),(1319,1139539913509396685),(1320,1139539913509298381),(1321,114363102445713),(1322,114363102011463),(1323,84122707042446),(1324,113809722359953),(1326,120407261945998),(1328,12282183822),(1329,14429667470),(1330,14698602638),(1331,120407060521102),(1332,1135043461982617789),(1333,1044962122311327951),(1334,1657386792527913033),(1335,1058466873409659034),(1336,113812004118673),(1337,1657386792527716400),(1338,95667175669793),(1339,3473502),(1341,133605831172274),(1342,118761685926071),(1343,1657386792527921231),(1344,1121521666105204940),(1345,1085494518957400233),(1346,12986931214640310984736),(1347,103366643630231),(1348,121502343823392),(1349,563001636373659677),(1350,8855486620552901755047),(1351,3121246),(1352,563013732344250460),(1353,65289373713508319360090256),(1355,20771479616325677961960456857401491490),(1357,10335993889),(1359,3514711),(1361,14020088512499308765244),(1362,8560329705972183711912),(1363,118761685434451),(1364,563001634427633696),(1365,1728695),(1366,118761685827667),(1368,1711471770639171676),(1370,1121523315976511686),(1372,508958441114107983),(1374,1135041812513849533),(1377,127008090284233),(1379,1094504467595583690),(1380,13466573562360965169186),(1381,133603213631654),(1382,4612231017211466858588),(1383,123315045737121698873409602),(1386,1121523315976626377),(1387,14905514202090764042274),(1388,120960977658013),(1389,118761685827735),(1391,102816619479190),(1392,623996742166823858302160109778),(1393,118761685459015),(1396,846851935645522180025751257095),(1398,120960977617053),(1399,1139544311555875029),(1400,12987070829527831322704),(1401,14429716634),(1402,1026942225304133832),(1403,3724368744495445259213762556098501381221564482),(1405,20771621603098842353784598783855181856),(1406,1121521666105114777),(1407,20771621603098540122329695126561505312),(1409,503678055072470576502503163324879822626862),(1410,10738679823),(1413,1441220604195110944),(1414,114852565058365539849044017),(1415,522480785271013458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9361cc80bf083d 0x3444a80990965 0x26612886fb0f42 0x1b7c257817f0bf9) (w 0xd7c2b8852d0a62 0x16a406183a70406 0x284436486f514da 0x2643cc84f70bc2)) (q (w 0x1e4c3d0800d0f2e 0x94429f876d0f16 0x1e7c2e286fb0f36 0x1cbc1cb8868801b) (w 0xf7c2c4897107e2 0x3612886fb001a 0xd1a04cc5611561 0x1544535436b8612))) (q (q (w 0xe5c1ec44b38e0e 0x1e7c2e4800c8aa3 0x1bee18988f6801b 0x2914046822b0f0d) (w 0xa74151840293d3 0x27fe27a853c8807 0x1e3433983df144d 0xe5c34d46738006)) (q (w 0x284613085ac8d37 0x95a378c5890de1 0x1a6c3784a3783e6 0x3600682510ce6) (w 0x1a4c483862b0801 0x2642ae425188ba 0x194c370409984a6 0x19ce50b84608803)))) (q (q (q (w 0x25bc26e8a6d10c9 0x292c53b88790d76 0xc3c5879308ce 0x1a6e3cc879b09ee) (w 0x29aa378c3e508c1 0xd1420c44bf897e 0xb1c447441987ba 0x1d3c2108ad890cb)) (q (w 0x1e842138791086a 0x108437c4879801a 0xc3c6800d1483 0x12fc432879e9487) (w 0x164c16c889a897f 0x219634986e708c2 0xd9c50a83e515f5 0x1a6c27b85e10d26))) (q (q (w 0x1e643c587930f36 0x226e0af84e08d37 0x10c07c8a0d079d 0x1a6c4448711153e) (w 0x1e4405880030f1a 0x37407b88b48d37 0x219448383cf00ea 0x12242e4879f0ac6)) (q (w 0x1a6c291878b0f26 0x106c1bc88790f1e 0x1084058841d061a 0x1e74001878d0f22) (w 0x10b421884350e9e 0x1a6e3d0800d084e 0x292c35d86d51605 0x1074186879908ce))))) (q (q (q (q (w 0x108421a874f0162 0x1e3400684270f22 0x2bfc3cd48658006 0x114c1f289710b92) (w 0x1e3c43287970d36 0x1074186879910f2 0x1e2c3c9879d0162 0x1e4421a874f0842)) (q (w 0x1e3400687a1084e 0xe64576469b8006 0x21e61b7885690cb 0x1e443a788650d35) (w 0x10843d08427086a 0xebc4f4469b801a 0xb1c3cf87950bae 0x215c12c828c8baf))) (q (q (w 0x138c2a485610b82 0xaa41778a6b08ca 0x2245228379075e 0x21d41a583090086) (w 0x34210879511ee 0x1e34163879d0d36 0xfec39744e38006 0xd3418487950bae)) (q (w 0x17c38345d7858e 0x101c07b88e48e0f 0xbac2eb804312ea 0x1b4c27185c510ea) (w 0x1e6c34f86930c8e 0x1e3c00684290e9e 0x1a6c3c880030f1a 0xd3c529871089c7)))) (q (q (q (w 0x1e6c2718461142a 0xc3c6878f058e 0x175e2e2868889c7 0x11d4250887505de) (w 0xb1c34d879509c6 0x171c3c780030f1a 0x16c52244e38d36 0x1e3c27187a180c6)) (q (w 0xf02271c0030f1a 0x1e7c1cd85610d56 0xaa41c5806f0b8a 0xd241a583090582) (w 0x1a6c21087950086 0x1e3400684290e9e 0x1c44230834f0006 0x1e6c2f08693142a))) (q (q (w 0xe6e2e2879e80df 0x1bc3cc43c19386 0x178434984610782 0x138c2e3878f0d36) (w 0x1be34d87910f3a 0xb1c2e2888f0f3d 0x114c1f6868c8783 0x1e6c2f086c90736)) (q (w 0x13441e087970b8e 0x108c2cf878b0f26 0xc3c6800d0f22 0x2b0c25f85d68783) (w 0x12fe1ef8795058e 0x119c34d863b0735 0x2ab4330439b8f2e 0xaec00884930956)))))) (q (q (q (q (q (w 0x249432986490dc2 0x1e6c1cd82ab05a6 0x1a6c2cf878b0f26 0x1e3c0068423084a) (w 0x1b5423383df0006 0x1e5c47c89f11496 0x1e6423a84bf0b8e 0x1e343c7806f0782)) (q (w 0x1e443ce869b0006 0x1284177868880df 0xf0637584608737 0xaf225fc5c50d35) (w 0x1c42271c9250c92 0x28541e6834f14aa 0x22243498a9f08c2 0x1e342e3879b0bc2))) (q (q (w 0x1bc1bf869b0006 0x138a2ebc7910f3a 0x1a4c54f846106c6 0x1e4c3cd85e11112) (w 0x25c2271c0030f16 0x1bc1e185d7097e 0x34210889280df 0x4ca25fc0030f1a)) (q (w 0x52c1ca8a45011a 0x12fc23a8a6b094e 0xc3c6806f058e 0x175e521806e897f) (w 0x22f2330c2c31569 0x1bc006842106f2 0x12842b286fe8d57 0xf3418e82ab09c6)))) (q (q (q (w 0x1a4c3738a9f08c2 0x171c3cf85e11112 0x1a6c00686ab0b8a 0x11d425f878f0912) (w 0x12fc316879d0bae 0x270c44b44bf8d36 0x171c3cf86f90f32 0x1084001878d0b8a)) (q (w 0x12fc34d806f001a 0xcbc15445d78f3a 0xc520878c8c5b 0x18ec155888e8d57) (w 0x25c4355879908ce 0x1e742e285c70f3e 0x12fc3cb869b00de 0x1752037c00d0bae))) (q (q (w 0xca447b44bf845e 0x229c13f85c1065e 0xa8c34488a90aae 0x171c2e28795053a) (w 0x21e4298427f858e 0x17041c484f50552 0x1a644b786870b32 0x9fc37d834f08c2)) (q (w 0x10a43a784210f2a 0x17143cf800d0f22 0x1e3403783370f36 0x9fe34d85c70006) (w 0x12ca2abc9470d11 0xa7437d82eb05da 0x1e5413f857d0aae 0x171c19b82c70b8a))))) (q (q (q (q (w 0xc3c6869b00de 0x1a6c2e2879f133a 0xc3c682c7111e 0x9fe34d85c50f3e) (w 0x1344237818d011d 0x15cc29284da85d7 0x194c30086e108d6 0x1aec2308363124a)) (q (w 0x292c20588ed10f6 0x1e64271888911f2 0x9fc3c7897105d6 0x1e343c587930912) (w 0x1bc29f859f0006 0x343c88423084a 0x171c3cd85c50f3e 0x22342b940038d36))) (q (q (w 0x11841b186530dc2 0x70425f427f912a 0x19542f088c1037a 0x108c212845307da) (w 0xc3cb84ab04fe 0x17142e3879f0f36 0x1e4c3c884250846 0x167c006876d0f16)) (q (w 0xe34d806f0a7e 0x108413fc3991179 0xe001806f001a 0xf3a006ca170a65) (w 0xdfc1e6406f86fe 0x29d4353800285d7 0x7cc12940038006 0x12ce04380dc866f)))) (q (q (q (w 0x138e206894d07a5 0x28522abc5dd048d 0x1b3a140c3670502 0x204070457d85ee) (w 0x175e052840e8b33 0x59231dc4350b5d 0x1cc2343c5d30c16 0xf3a344c0f300f6)) (q (w 0x1eac17c82fd123a 0xab415a82f7083e 0x250c483833d0676 0x1eb43b784610d26) (w 0x1eac544841a8d37 0x1ed42e387bb1216 0x1cc41f3869b06b2 0x17c044807b0f52))) (q (q (w 0x36402187a7133e 0x1a6e34480750062 0x964353c2550f45 0xea40ff80688d57) (w 0x31409f81810122 0x191c2fb828d018e 0x782034c25f0d3e 0x1ea4312837f03f2)) (q (w 0xde41ce88690536 0x914208840f062e 0x1eb43d286330c56 0xcca048c2d707be) (w 0x4fc0c083210752 0xa340c0c0c7018a 0x294048863f0be6 0xb5c3d6876f0f4a))))))) (q (q (q (q (q (q (w 0x7862e387ba8123 0x3b43a886891311 0x2c2c35541ff81ca 0x2b4494429b851a) (w 0x67a1d4c0f70667 0x191c487829b02a2 0x17de22885c28537 0xc4312c29b0b85)) (q (w 0x1a260ff8449036a 0xd9c355c5e11181 0x17142e387b90f6a 0x11240da86890f76) (w 0x97c4ac468983fe 0x2e43a887a30dc3 0x11240ff8689015a 0x3b41464689836a))) (q (q (w 0x97c22885c30c8e 0x1eec0ff890a8dd7 0x1ed42e385c91236 0x1eac3d186eb036e) (w 0x2b405d80b90ea2 0x8d439846eb8786 0x1a6c06e80fb0df7 0x1a9a37fc5c90f72)) (q (w 0x67c12c825f02a2 0x1a7c323890f051a 0x1cc43a883e708c2 0xd6406e80fb01f2) (w 0x6dc22881ff0d36 0x1e9c37586ff0f6a 0x1a2438980310086 0x9cc21a89308d13)))) (q (q (q (w 0xd6c0ff88968d37 0x171448d46a788a2 0xa3413987508dd7 0x17dc39886470752) (w 0x1ed40e181ff07ce 0x1bac3dd89190b92 0x1c4c47583c30d4e 0x17de34487870082)) (q (w 0x96413082530f45 0x1eac05d86248d13 0x18960da80311216 0x3ac06e80ad0ea1) (w 0xd1420f46a781ca 0x2ec375c39507ba 0x1a9c31284470f56 0x2240cb804b0092))) (q (q (w 0x1ee2312c5f70f52 0x1ed42e486ff846a 0x9cc21a8931036e 0x3ec07c87310ea2) (w 0x2b454587508e23 0x267c0ff871101ba 0x22431287130086 0x422312c5f70f52)) (q (w 0x17440c2823303fa 0xa4008828d0a62 0xcf419d864712de 0x1a7c34c819f0342) (w 0x230423088811286 0x1e943d3899f06b2 0x1c460db87ad0ede 0x7f400e80051319))))) (q (q (q (q (w 0xa34026804f0466 0x68432385e902fa 0x2854440869f033e 0xd9c0db88c10502) (w 0xf741728916803b 0x2ec1ca841907b2 0x1c4c00e84470f56 0x1ed40ff87110086)) (q (w 0x1eec2e285c70f72 0x1dbc3d287af0c4a 0x1ea404480310f5a 0x5543d9401d8bee) (w 0x7f409d812314a2 0xa340cf81a10f76 0x170c31f890f0536 0x1ec423982a90bc2))) (q (q (w 0x1240da88750582 0x1eb43d287af0e26 0xe2c1ed81970062 0xe543d5844701ca) (w 0xf6403180dd072e 0x17dc3d4808907be 0x1a7c22f4281803a 0x1eec0db83590536)) (q (w 0x1ee42e485c50f6a 0x1cc43a883f10852 0x10c07d80f90f4e 0x1eac07284470502) (w 0xf64031839501ba 0x224018801d07be 0x252200ec5f70f52 0x1eac1ee84290556)))) (q (q (q (w 0x2b405d80630ea2 0x23ac1ad844b0062 0x17dc3d480890d4e 0x743c380410e26) (w 0xf7c15583a28503 0xa6e22583d907ba 0x1e8c1d1c16d04ad 0x103c17d80a50f66)) (q (w 0x1a4c4a1862b0676 0x1066225842908be 0x74475844b1129 0x18962e287ba8bd3) (w 0xfc421387118f72 0x1cc42f4846108be 0x1eac20c87510752 0xa6c1bc8065072a))) (q (q (w 0x112c1ad86a70502 0x10438988eb0062 0x1ea400e87870112 0x11bc279401d8bee) (w 0xa6e13585ae8503 0x106612381510351 0x1ed40db85e98f0e 0x177c11a87b90b92)) (q (w 0x6bc07d87310142 0x3e43a887a304be 0x1c4c00e805b01c2 0xfc421a87108bef) (w 0x18ea353c46108be 0x17143da87bb0a52 0x1d443d1825f0b92 0x7402d80e101f2)))))) (q (q (q (q (q (w 0x18ee2fb86fd0e26 0x117431d83f10f71 0x2e42fb869f0d4e 0x2ec3d584470852) (w 0x1d4407d873101ca 0x7402d80e101f2 0xf643d445f78e26 0x10a445783df07ce)) (q (w 0x18c3d587a3088e 0x3ec39880bb0172 0x16c07080f90ea2 0x17de2fb8713003a) (w 0x1eaa31dc5c90f71 0x17a2353c4470176 0x1a7c0d781b50bbe 0x17a612f845d115e))) (q (q (w 0x17a4048806908bd 0x1eac3d1842904be 0x2ec05c875101fe 0x743d6876f015a) (w 0x1a9c2fb804b0142 0x1d42048c01d113a 0x17dc04880ad01d2 0x112404487a88123)) (q (w 0x17de45e87aa8bd3 0x38c02f8421084e 0x1ba4353c01d0122 0x112406f80e500ea) (w 0x1cc404487a907ce 0x7404880e300f6 0x108421485f68dd3 0x1a4c07c845d0ea2)))) (q (q (q (w 0xf441b389070e26 0x1eec2e387b511a2 0x1ea422483e70dd2 0x1ec02f80890e62) (w 0x37c07280e300ea 0x741a582ab0122 0x158450887a28bef 0x266048855d0132)) (q (w 0x1ed2344c0910d11 0x16b427b85630c76 0xc343d986890b5e 0xaac1bf834d0f56) (w 0x2643db88d1079e 0x1a543d48907123e 0x17404486a70d26 0x38c03a846100be))) (q (q (w 0x7404880df01ca 0x1ea204cc5f7069e 0x1ec044873107ce 0x24407180990bef) (w 0x17a40714099803a 0x1bea2f4c01d0122 0x1eec2e287b900f6 0x7404880e30132)) (q (w 0xd6444b40998bd2 0x3942e387b50c77 0x2643d385e901be 0x7404880e30bee) (w 0x1eec3538a268133 0x39407185f70132 0x17a400e809101be 0x2662ed89ee8123))))) (q (q (q (q (w 0x174a2edc3f1144d 0x4222f4c1b10366 0x21ca2fbc1b10366 0x81c12b46898612) (w 0x1ebc08b469584aa 0x1ba611985d48d4f 0x1bee1dc83af0ab1 0x1bea37ec16d04a9)) (q (w 0x7240d446fb88de 0x2ec03d80e28e23 0x6ac4ca81ac8edb 0x1e3609684a28f0f) (w 0xf323c9c0470695 0xc3a3cac413129a 0x13cc3cbc4eb0652 0x100620085728f33))) (q (q (w 0x4d22b9c0450355 0x15ec2ad479b8296 0x4b40d3485783d2 0x21e6052897690e7) (w 0xc441a2834105e9 0x106c48b843d083e 0x10f616182a885eb 0x245c20d488d91f6)) (q (w 0xaa41db841a911f 0xdb61b683469127 0x682331c5fb0cc5 0x236c146461d8c3a) (w 0x6b40d7815104be 0xa0a44ac0e50356 0x22a60c888a7840e 0x107c20e83b115e9)))) (q (q (q (w 0x5ca171c2e30763 0x1e1c46981350216 0x280c4bd834a915f 0x2186430834a916b) (w 0x269246dc4ff0b55 0x23ae4d988e594ca 0x26cc4d28089127d 0x24661ca89ea920f)) (q (w 0x26324a1c3930abd 0xff44d0494782f2 0x112c3f480ff0452 0x10fc20d49498892) (w 0x112c3f789a51292 0xe541ee83d905ca 0x23ac02080d501ae 0x2694224844b0fd2))) (q (q (w 0xb9444948eb920e 0x241e1ee83d913f2 0x2ec4d24949872a 0x224e4fc8892929b) (w 0x2660e180991615 0x26943f7894d1291 0x1fa4475899f011a 0x87a475c4490896)) (q (w 0x11c53049498262 0x1f024b8c8eb129b 0x25d612c826104a6 0x1ec4b889ad0f51) (w 0x1124475804701c6 0x2ec475804714ca 0x18410e88d292e3 0x25c422487fd0f42)))))))) (q (q (q (q (q (q (q (w 0x23ac02380e3088e 0x1cec11589e092ef 0x22bc18483fb1502 0x18405c821d0f56) (w 0x204403183d90f42 0x1ff4475804701c6 0x25ee224844712e2 0x205c29684ab13c1)) (q (w 0xcbc29a896f1502 0x269c274863709ea 0x284408881908e6 0x14d61a780b90f86) (w 0x29241dc85970b0d 0x134408685350aba 0x11c3d588af026a 0x280c16389f70172))) (q (q (w 0x54410e806300c2 0x1d6c1ec889512ee 0x384056806100c6 0x38c05c87c30142) (w 0x280c46587fd008e 0x111c4b8844912f6 0x25c43fe808911d6 0x4ca1dcc449088e)) (q (w 0x4ce25084a70296 0x23d41fe806307b1 0x8a439d881b0106 0x281229ac553044e) (w 0x1eaa44ac553011a 0x14d622388950a6a 0x225612f80e90519 0x13a2457c46509c1)))) (q (q (q (w 0x1ce232ec4f30cba 0x36425948cb8112 0x23ac113809091d7 0x23ac03d88ca91d7) (w 0x11043ac48cb8892 0x264c30a880d04be 0x106c186880502b6 0x14d2475c1b5083e)) (q (w 0xd22465c8cb127e 0x37a171c34d05c6 0x14d446588f58176 0x232e16381328a6b) (w 0x16b249fc1b70339 0x11942b08497056e 0x206a15bc55f0aba 0x25de2e289718452))) (q (q (w 0x61c16c81430685 0x16bc10283ad0642 0x31406384630b5a 0x17d447686f5092a) (w 0x18dc31c863310ce 0xadc40c81dd048a 0x25dc481843504d6 0x203c29a80a101ca)) (q (w 0x1e4409087d90eee 0x1d6c3d583b9088e 0xf6415583df088e 0x18c4eb821d07ba) (w 0x1e844ea80ad00c2 0x31629a80d30176 0x13ba063c1b90e29 0x182c2e940d389ea))))) (q (q (q (q (w 0xa3c32c82ba830f 0xade1968376840b 0x672190c6d50a99 0x111c38d432d921e) (w 0x1536223873a875b 0x298a31bc4470f21 0x29ac41040c5818a 0x1eaa32cc4810906)) (q (w 0xee431b4791888e 0x27cc4308a448c6f 0x111c40c47a1858e 0x8a4223881a90c3) (w 0xa5423c898c92ef 0x263617b84e092f7 0xf6a4cac44b0fdd 0x1d924cec2ef05ce))) (q (q (w 0x314472499f84d6 0x16f62de8abc818b 0x1b5427089790a9d 0x119c4d486170d76) (w 0x14d406b891891cb 0x14824bcc9a5018a 0x56c47249a1832a 0xf64162889291cb)) (q (w 0x269e1ca889387ba 0x25e24d4c2c507b5 0x3544d28995134e 0x25e629a80c501ae) (w 0x26560a882590c29 0x724d2c39708e9 0x17143758977043e 0x25e429a80d701aa)))) (q (q (q (w 0x77447249c3818a 0x35c06a86ea91cb 0x275606289790a6a 0xf624f4c1b50c6d) (w 0x153412983fd00ca 0xa3411389d304b2 0x220431f89771616 0xc407281210342)) (q (w 0x18dc29a80d701aa 0x25e402183ad13d2 0x19722a6c9d5018a 0x19423983dd068a) (w 0x7410e81ed03e2 0x35c1dc89d70a9a 0x3144ea89790a6a 0xdac29c85ca92ef))) (q (q (w 0xebc4ce859b0552 0xb1c5228875094a 0x25e429a80d712ee 0x275448180c51202) (w 0x2694253436b9386 0x264a29cc2c7148a 0x8740f689d302b6 0x14e44eb854d003a)) (q (w 0xeb4481836b13b2 0xc407289d50c6e 0x25e4021853501ae 0x2c2a00ec9c3018a) (w 0x27a41d6436b836a 0x14e64bc80c50086 0x153612b899504a5 0x11942a781dd13a6)))))) (q (q (q (q (q (w 0x3941dc820f0266 0x1941bc82c701aa 0x25e4522839710c2 0x185c36a853501ae) (w 0x7408c85390342 0x14e606280310c6e 0x19429c821d0f21 0x25e429a80d7148a)) (q (w 0x19744ec4539818a 0x275c08c849708ce 0x7c4430847303da 0x1941ee83450556) (w 0xee429c8137043a 0x25e429a80d7003a 0x27a40d04137818a 0xeb409b86b1121e))) (q (q (w 0x46402180310c6e 0x1bac0628979003a 0x31406a80d712f2 0xee447f401d8a6a) (w 0x34c29840c5803a 0x20144b789b5026f 0x264c04c864302a2 0x7429a80e506d6)) (q (w 0xd9c22480c50372 0x2ec02f80e28133 0x14e602c80d0875b 0x2c4220802b11d6) (w 0x97c2f38759009a 0x67c30a861b04b2 0x394186880502b6 0x2c4220841c8057)))) (q (q (q (w 0x25bc09b88048c2f 0x1854321815102b6 0x185c3ac825f112a 0x24d404c880d0056) (w 0x154c4d9853501ca 0x3140dc8449003a 0x1714489409986ce 0x154c05e80e3010e)) (q (w 0x17412b4137803a 0x243c0cf81510c6f 0xc3440289ef0da2 0x1ac41d6841e8d63) (w 0x2f407180c51366 0x4dc00e880d0aa6 0x3140dc84490132 0x19410e409986ce))) (q (q (w 0x7b43e04137883e 0x67c08c815b0442 0x9644c246b18342 0x2034015828d0f82) (w 0x220431f86c913de 0x4dc18688050d62 0x35c06a81b901ca 0x35e0b882528057)) (q (w 0xbd421083df08c5 0x203406b80650836 0x26dc4f780130952 0x179c47686c9009e) (w 0x6e4400861b1102 0x4e224880506ce 0x11d420f8345094d 0x200c12b8a3700ca))))) (q (q (q (q (w 0x67c08c812102a2 0x6e422480130342 0x107c032854c8027 0x3540728013136a) (w 0x2640dc802b0f52 0x26cc2a980c506ce 0x7422483b90a6a 0x14c40a880d28027)) (q (w 0x1b64487896f033e 0x20240ee854f0db6 0x107c23283790732 0x154c1dc89b50cba) (w 0x4de00e8935018a 0x2394401888d0265 0xe3c1cc880908ea 0x23ac40287a91002))) (q (q (w 0x220436489ef101a 0x4dc402815b033e 0xac3d48013126a 0x6e41b3809901aa) (w 0x26cc29a80e50772 0x1124062801d0aa6 0x13d41a785308027 0x20144da84ef0692)) (q (w 0x190c0a8815b12de 0x39412f828d0c2a 0x6dc00e89b30a6a 0x26d4171402b818a) (w 0x2f440080999366 0x185206ac01d0aa6 0x21c3d4413782a2 0x1f0405e80e3044e)))) (q (q (q (w 0x3e439c87590056 0x4c38c804301f6 0x742a989b30a6a 0x1a7454340138892) (w 0x38c31b80bd01c6 0x112406a83b9017a 0x742a980130062 0x7405d85528057)) (q (w 0x7404c855281ab 0x1d6407b89ac8133 0x5c653087a904be 0x7c0eb84fb12f5) (w 0x137c27080090236 0x1ae40ce82470486 0xa3431f88810c66 0xbdc53087a902e2))) (q (q (w 0x154c4d980e505c6 0x264402815b0eea 0x2004009803101aa 0x11240db802b126a) (w 0x4e00e8535018a 0x86a015c1511375 0x5c610f809980ba 0x201a09bc13704ad)) (q (w 0x4e009801d0892 0x1ce217ac05f0ab9 0x202c07d83b9846a 0x75c2e944638b92) (w 0x13fc3d485cd0236 0x67412184df14c2 0x220431986b905ee 0xcc01a863f05c6))))))) (q (q (q (q (q (q (w 0x6d44c9836b0062 0x9840ad84630e32 0x1f5c3ba880101ca 0x18562e3880d0ffe) (w 0x4da31bca611225 0xc448981ed12ea 0x4de0da80e50c6e 0xee63ac80f70771)) (q (w 0x202c2e3880d04e6 0x4c22485350b92 0x4dc0624637803a 0x1c642e3880d0b92) (w 0x14d400980d508c6 0x107a09bc01d0892 0x185440289b50732 0x26cc29a8137126a))) (q (q (w 0x112400980c50aa6 0xee206ac0d5003a 0x35440489ab086a 0x18dc1468641123e) (w 0x202c2318719036a 0x171c2e48449101a 0x4c062853501ca 0x4640ce4013803a)) (q (w 0x75c1328242803b 0x13ac19484f2818b 0x4de159833c81ab 0x68a0ebc35d0a65) (w 0x4c00143b98c32 0x14d607a872288c7 0xcea2a9c51109d5 0x6dc297461586b2)))) (q (q (q (w 0x18de05e82548c33 0x35427589a104a9 0x1ac64e885c28d3b 0x22cc42d46d184c2) (w 0x13cc27582f709ea 0x2f412b46d986b2 0x1e4605d89288dd7 0x1ec430c0b901c5)) (q (w 0x239603082209167 0xb22475c065083d 0x11bc25148ff8272 0x240e13d86029203) (w 0x5a428ac51509d5 0x59c4e48254926b 0xd6c1b387f492eb 0x109c214876a92ef))) (q (q (w 0x27ac098804892f3 0x1da41f8872a9327 0x206c1f8873a9343 0x26b62148752934b) (w 0x2bca19cc2fb0671 0xe5c4f549b3815a 0x26de05c8af2936b 0x2f41ca898314c9)) (q (w 0x1742ca498382da 0x1d6c21a881c9377 0x277c3fb497992f2 0x274623387b09387) (w 0x274e17e82f91239 0x216a3ccc16d0f31 0x5b427949d591de 0xa8424180ce93af))))) (q (q (q (q (w 0xa864e28980819f 0x524e2c1690aa5 0x422002c2dd000a 0x13c0bd80050bc6) (w 0xa8c1ba4005809a 0x5ee1ac845e802b 0x6dc16ec4ab0a5d 0x113c17d89da86eb)) (q (w 0xed627b83b48bc7 0xbbe17782e510f9 0x2a924ecc4c70945 0x276e0858169099e) (w 0x1a724efc8f10341 0x188c2e949e98b92 0x27ce18683488c47 0x2246233889114ed))) (q (q (w 0x222a271c37f09c5 0xf9c3a4488b814a 0xfc439c4a0587ca 0x21c47284b2941b) (w 0x2814506880a91cb 0x283617d8846940b 0x285e39b83e70fd1 0x1d1a520c3e70e85)) (q (w 0x52c0d54a4387ce 0xc4c431414b829a 0x21c4b54313853a 0x29560f3825294a3) (w 0x25e252dc2b311a1 0x242a52fc4210836 0x1e9a381c4270e06 0x1012531c7b506b2)))) (q (q (q (w 0x16f2202c29d0546 0x120c54645bd8776 0x1be226806e94eb 0x2bc232fc44f0cbd) (w 0x41c4bd4a798892 0x28fe4b38a3e92f7 0x1c22450c47f1141 0x3b434d4709889e)) (q (w 0xa8605d82a08d37 0x1bb2546c45115d1 0x11f454b46ed853a 0x1e562268794952b) (w 0x942340c47b0d01 0x11245264251888e 0xbae22682ea949b 0x18521fcc3f90f11))) (q (q (w 0x112c0bd46158896 0x1e262258ab882f7 0x22d2515c44f1455 0x11342714a97808e) (w 0x1a6052806889c7 0x156a54cc18f0a39 0x106a2c3c6f30b0e 0xb2443e4a9d8842)) (q (w 0x2ab60c283429543 0x49a557c4670925 0xd6c39441278022 0xd6c3ab4ab18ff6) (w 0x81c10e4ab38e1e 0x1fec159883e840f 0x2ae605684b2956f 0x88255dc0630abd)))))) (q (q (q (q (q (w 0xb3255fc08703e2 0xc4e54b82cd8626 0x2a5e2518139099d 0x13aa560c08101b9) (w 0x79425d4ac382de 0x13ac06a852083cb 0x20ec255884e958b 0x2b4e418811695a3)) (q (w 0x24e247fc8ff094d 0x203256cc0871212 0x138256ec8090ac6 0xd6c52d4ae585f6) (w 0x19c1d7809c94b7 0x5b4301406d80da 0x14e0228052875f 0x18f60d5863d0695))) (q (q (w 0x1522573c0850439 0x158c41a4ae986fe 0x2bae08b8831105a 0x45a578c481022d) (w 0xecc2c241e383c6 0x1da4215881a8767 0xa40bc816095e7 0x2be62b187b895eb)) (q (w 0x23ae05f88eb04a5 0x195257dc0b70839 0x17545674aff8606 0xf7417289f4959f) (w 0x16c10e49f587b2 0x13aa580c1ed049e 0x872581cac50326 0x4c410d4b078116)))) (q (q (q (w 0x2c461bc8a9c9613 0x26aa589ca8f1355 0x2522470c45d11c2 0x9dc1294b15811a) (w 0x4c2ed8732962f 0x3ac073870c8bb7 0x3ae410811681cf 0x2c660cf88f10675)) (q (w 0x170a58dc2f709bd 0x2c76090832d865a 0x2c7e3dc81211079 0x251a483c393120d) (w 0x251e0d0819d0042 0x1452590c1e90999 0x5440ce451582d6 0xa32592c2551647))) (q (q (w 0xdc429e4b27836e 0x13ac29b8b029653 0x91401281628a6f 0x17417a41638486) (w 0xacc17d883685eb 0x1042581c33d0676 0x4c2f045578aae 0x7bc36887c09657)) (q (w 0x13a44024b2d83aa 0xbdc23284f509a6 0x2cb4443855e965f 0x1714406801308ca) (w 0x13642798804910f 0x2cb617b846502a2 0x2cb44438b1d0f51 0x172440381b70026))))) (q (q (q (q (w 0x1fa43768a46910f 0x1bb6403834f06b2 0x4c40381b70659 0x2c763d481210b92) (w 0x194c236831f1599 0x117c2e981090c02 0xfa444488ed045e 0x3945034acd87da)) (q (w 0x8bc5678acc9663 0x1f5c1f483ed1662 0x203440587750ffe 0x289a599c0130b8e) (w 0x11b259ac0131662 0x1a0430085930ac6 0x10b41178b378ba6 0x21ec5998b350862))) (q (q (w 0x6cc0d8891311f2 0x202c3ba87ff0fae 0x2cce2e3880d0026 0xd2431e84e51651) (w 0x18f61b880450352 0x382594c2331015 0xe1259ac081008e 0x1f021c2c5630ade)) (q (w 0x2ce612c8261075e 0xe1259dc5c7101a 0x2cf62d685af0306 0x163c59fc1830b55) (w 0x10c4329822f0212 0xfa4525891f167a 0x1ffc3eb8b2907da 0x2034009880b0eea)))) (q (q (q (w 0x171c599878f1676 0x194a5a0c807100a 0xd5428b4b43885a 0x18f42b187e908da) (w 0x6ec0c187190b56 0x8bc1458b37112e 0x21ec59e8431085a 0x2ca452588f9123e)) (q (w 0x202c3ba87ff0fae 0x1e3c59d880d0026 0x20142e381af1666 0x16ba28bc8071682) (w 0x1a8c32984310a0a 0xfa42b1838508da 0xc343fe450587da 0x141422a85ac8c7b))) (q (q (w 0x2cc44894505851a 0x170c32386a3851a 0x201c40280131676 0xa1c5664b338a2e) (w 0x9c408486530862 0x191c48f850504da 0x1ffc3eb85c31496 0x171c40680130eea)) (q (w 0xfb41f48b290a2e 0x262a282c80b100e 0x2dc592498b84da 0x1c0c2c987fd091a) (w 0x98413887c1070a 0x1a6c3ac86a304b2 0x23f4323887b0a0a 0x2ca453b85c311f2))))))))) (q (q (q (q (q (q (q (q (w 0x1dd43ff8b330f1e 0x171c40680131016 0x172a1c2c517100e 0xe1429185058b3e) (w 0x1ce459a87e88a2f 0x8d41ac891301ca 0x25bc3238533051a 0x1c0e4058a770b86)) (q (w 0x108c206837d08d9 0x1b043fe86010c9a 0x13a442a830d0d7e 0x13d459781850fd2) (w 0x14bc1b1835f06b2 0x22244b7867d0a66 0x11943ff87d714ee 0x2272326c013100a))) (q (q (w 0x39407a87190082 0x14bc1af8aac959b 0x2cac31f4b258a66 0x372599c6a31653) (w 0x2cde0578b35950e 0x148c59985050c99 0x141640583850956 0x19541af868d08bd)) (q (w 0x195259dc3e907da 0x225c2b2836306be 0x23b443d8b3b110a 0x29dc44488f912de) (w 0x1a9423685170026 0x1f5c117828b0606 0x141440587750ffe 0xfb43294385870a)))) (q (q (q (w 0x654301450587d2 0x145e0b684eb158a 0x137a59dc0410351 0x148c2e54b3d82a2) (w 0xd240a88b1a9683 0x289a58dc0450352 0x2c941f488850756 0x2b3438181fd0466)) (q (w 0x21ec3ba87ff0fae 0x12ac299836311f2 0x1c0e53b896f1016 0x87c5a2c0810e71) (w 0x46409087a9046a 0x1354381878f033a 0x25bc40584ab0a5e 0xe140098a7711fa))) (q (q (w 0x2d2618186e2968f 0x14b444b84f90a09 0x1fa2282ca7712de 0xd3c29483591636) (w 0x2b3411781090a0a 0x6f40e0878f0e32 0x2d1c0d781b70386 0x1ffc3eb8a770d7a)) (q (w 0x202c25583850eea 0x17c5114b478026 0x2d364898b4b9192 0x1a8a53dc1f314f5) (w 0x1a8e2e3880d04c2 0x1ce4351896d0f81 0x1a8e4058913046a 0x13540c1886d0da1))))) (q (q (q (q (w 0x56c1b281c490db 0x17ec08486210ca6 0x11840ea86d102ee 0x15b42c784310ab6) (w 0x21b42d585af0ac2 0x247c44488ed08ca 0xa1411982291496 0x1f020e2c28b045e)) (q (w 0x1a8c48981c51696 0x4c40685c30c8e 0x1f5c5a388070b8e 0x202c23287750ffe) (w 0x7161c284671012 0x6740b2c02102c9 0x14c424681a10a06 0xc444e43858a66))) (q (q (w 0x243c310c1a10adb 0x2cc43d481210b86 0x2c2c0728acd0f1e 0xdf454a46a3901a) (w 0x1ce45168231045a 0x1bb41b1896d0ffa 0x1f5c2978533165e 0x202423284890eea)) (q (w 0x172440385e10d92 0x71400985c5101a 0x18f6380863c86fb 0x27a436c80a10fd2) (w 0x6740a88b2d09e6 0x201c406848b091a 0x17242e285170f1e 0x2c72246c465038a)))) (q (q (q (w 0xdf427a84eb02a2 0x243c33e848d0a5e 0x178436485c31112 0x145c3c788070026) (w 0x11940e285c90b8a 0x5445118b1c86fb 0x13d451684eb06f2 0x1234376852f0ffa)) (q (w 0x1b24487867d070a 0x12242f085c31112 0x145c3c78887100e 0x14fc23686a50c26) (w 0x4c35187c106fa 0x203459484650b92 0xdf640281c50b8a 0x178437a8b0d0d59))) (q (q (w 0x1b440ed8a94870b 0x13ac42d815105a6 0x1dd43eb84f5165e 0x4c53b88ef08ca) (w 0x171440685c9100e 0x122c57b448d838a 0x1fa4246852d14da 0x1ffc3eb88091106)) (q (w 0x4c53b88ef12de 0x20143fe86ed100e 0x12240e285c90b8a 0x7e40b1448b88ca) (w 0x11b435286130606 0x1bb444b848b0a7e 0x109c218842d0ffa 0x1ffc2e185df070a)))))) (q (q (q (q (q (w 0x6f400984890eea 0x2b3428b87c10382 0xdf40db878f1672 0x171440685c9100e) (w 0xdf62328805038a 0x984585845713cd 0x1b244f786f50c7e 0x30c143890a8917)) (q (w 0x123627b842713ce 0x1f042468a7b0ff9 0x27bc536835f0916 0x1f5c2f086c90dea) (w 0x4c2c484650ffe 0x201c2e2880d09ee 0x119c40481c50b92 0x804450448d86fa))) (q (q (w 0x16ac218842d0ddb 0x1952436c4f713ce 0x2282443c431085a 0x2a44513835f074e) (w 0x9b418188870d5a 0x1b2437a8a6d10da 0x2c6a436c4f70bc2 0x15c2511c7e9069e)) (q (w 0x21b2586c2011692 0x12340db878f159a 0x1ffc3eb837d08ce 0x203400985890eea) (w 0x7142e488070b8a 0xdf60a88ac4838b 0x5940d0448d82ea 0xfb45424165833a)))) (q (q (q (w 0x2a162188b4290db 0x2842ea822511cd 0x150c368866b02a6 0x1ff258dc2610ad6) (w 0x2c762d684270f22 0x158458d808f1011 0x1ffc2f086f5163a 0x11a435284650eea)) (q (w 0x1e3c1308013038a 0x3940798acd0e72 0x1ea258dcb291616 0x2c6c3e04b2d9572) (w 0x3cc49587389637 0x25b439c4b2f81ca 0x175411282310f52 0x1ffc146826d04e2))) (q (q (w 0x2ca45a1cb2f0eea 0x71423486a51636 0x145c0db878e9637 0x18d40b14b47900e) (w 0x6dc0de830303f2 0x1ffc2e48013100e 0x18d613086130eea 0x26609880991291)) (q (w 0x200c3c78b499226 0x11a43528b1b0c6a 0x8bc2f44b4b838a 0x1ffc31a880b1696) (w 0x11a430086a50eea 0x244a5a5cb1b038a 0x1e3c0b681a70262 0x1724405822f0bd2))))) (q (q (q (q (w 0x1ffc5a587c1168e 0x167c40184650eea 0x7142348601100a 0x2afa58dcb1b035e) (w 0x2afe0e288030262 0x122a596cb2d0eb1 0x2d2e58d8b479656 0xd8c1da82db112d)) (q (w 0x16ac1008303110e 0x4c37a8acd13ce 0x1dd43ff87d71656 0x2d3e0db878f09ee) (w 0x98458d88071696 0x3b45964b4b8f82 0x2d461148b2d81ca 0x2afc4894b539616))) (q (q (w 0x11ac30085e90f1e 0x1ffc56e85630ade 0x202c2cf81c50eea 0x2afe58489128adf) (w 0x1c6407e81dd11cd 0x239e21a8759036a 0x161c35281f70ba9 0x6cc473880908d6)) (q (w 0x91c0508abf0f1e 0x170c36885df03aa 0x16ac2d684d50306 0x200c23287750ffe) (w 0x4c58d859f038a 0x8d439c8b530ade 0x9845a585c91016 0x4c5478b290f82)))) (q (q (q (w 0x2cbc5a7828c89ab 0x244a2b7c5c9100e 0x161e11a873912da 0x2c6c2b788e79016) (w 0x792547c4d51652 0x27bc29783630286 0x2afe27b87750ffe 0x288e0bd8a2308bd)) (q (w 0x10842138afb0ff9 0x54426f82f71446 0x70c3c787190c06 0x1af455f81af036e) (w 0x1b2459784f714ee 0x2cac00988070d26 0x4a2511c5890b92 0x4a60ce819f0012))) (q (q (w 0x9cc3ac8a2311cd 0x2a3c12c826d04e2 0x13560e28b1b09aa 0x2952511c4c30f19) (w 0x2644014a558166 0x20342e28913038a 0x17145994a8f89aa 0x201c547878f036e)) (q (w 0x2afe26a880d0b8e 0x96c2ea84b70c99 0x11a43528abf04ba 0x202c0e287750ffe) (w 0x1e3c0db87c10b8a 0x20342e38807151e 0x5c448941c589aa 0x170c487819d0232))))))) (q (q (q (q (q (q (w 0x1e3c0db81c502b6 0x201c00987c1151e 0x135440685c50b8e 0x7142e288e6838b) (w 0x164a0e2c4d5101a 0x12de59283e90aca 0xa3412e825b0dd1 0x52c54b44d5836e)) (q (w 0x12340b2464d8946 0x2ce44ac448d833a 0x2b342e2880d0026 0x10b41ac89dc8dd3) (w 0x29b401484270862 0x28ec26e89e713de 0x190c35c891f12de 0x984585848b0c82))) (q (q (w 0xa40b0448b89ee 0x13741368271095e 0x1af4146852f1476 0x178453b863f0d92) (w 0x264401848b09ee 0x203456686e9100a 0x1ffc3eb85c50026 0xa60cb81c50eea)) (q (w 0x1c0a0b0c4170ff9 0xa404c88030026 0x145c55487c08053 0x171440680130a46) (w 0x2d1c406448b959a 0x88c57a46418b8a 0xa3451d84dd044a 0x178453b863f0d7a)))) (q (q (q (w 0x13dc0e287750ffe 0x2b3424588050c82 0x65c2e28013101a 0x2bc12a448b8f52) (w 0x1ea424589108c83 0x152c40440298052 0x86c56581d50917 0x67414681190b46)) (q (w 0x178447e86d50c7e 0x1f040e28a771496 0x83c59680131552 0x1e3c27a84eb02a2) (w 0x8dc1f58a268c87 0x4243178a850ca6 0x50c13682710bf2 0x14c414682d906be))) (q (q (w 0x17844b7863f0a5e 0x1dd43ff87d714ee 0x18be59680130b12 0x1ff2321c20f0c86) (w 0xbdc05080b70e02 0x1ae62cf84f313d2 0xa429186430b95 0x19ec3f446438b3e)) (q (w 0x9140a880a10db2 0x23c40481dd0da2 0x4cc58e82ab0ac2 0x1c643ac86a31006) (w 0x2cbc07a80ed0f82 0x1bd42ef828d01ca 0x17842e187390c7e 0x4c3d4859f044e))))) (q (q (q (q (w 0x4645918ac48d47 0x1b6655284a30216 0x248c2d188570915 0x1b6425484c70a5e) (w 0x484108816b1006 0x252c36a848d0d72 0x7142e18a4b121e 0x1b2400987a90b3e)) (q (w 0x1e3c40287c11656 0x8942e9860b0a46 0x9b43d487750ffe 0x9cc3ac826104e2) (w 0x29ba245c8050d46 0x122c2e5448d816e 0xa429188050c86 0x18bc2e5448b8b3e))) (q (q (w 0x122c27b859f0a46 0xe9c5134643841e 0x42454286531522 0x88c138835f06c6) (w 0x2cbc2b789ef044a 0x4c3e0863f0d92 0x1ffc3eb8b471656 0x172c2b7c4f70eea)) (q (w 0x1ea4245859f0a46 0x108c513448b8c86 0xc3432a87fd07d2 0x1f5c3e0865d09aa) (w 0x25b43c787750ffe 0xd6411a87e90e72 0x2cb4460835f06c6 0x17144058013041e)))) (q (q (q (w 0xa459589130c7e 0x2014245880d0b8a 0x174c30281288c87 0x1ae61c682a88d47) (w 0x289c09483ab1109 0x174c48783e90c0a 0x135412e85c30caa 0x8cc117828d02b6)) (q (w 0x102c17b81608253 0x152426d842106f2 0x149435e86d5144e 0x29dc52585910b1a) (w 0x1f045a68809096e 0x1dd43ff87d70252 0x8bc1468013038a 0x17144058b2d0466))) (q (q (w 0x2cb4460836306be 0x18fc2e2880b0026 0x22c20b0c6e70d92 0x8a40b044d58ada) (w 0x171440586431656 0xa43c7848b101a 0x1ff424687588053 0x5862108427086a)) (q (w 0x1fa438c804513e5 0x122e1a7835906ce 0xc120efc62303bd 0x58444387e905a6) (w 0x118422f84270862 0x199c40287ff0fae 0x954050863c891b 0x2522302c2f709ce)))))) (q (q (q (q (q (w 0x4c456546238102 0x18f6014847108ea 0x1fa409880450f0d 0x190e1b3871906b2) (w 0x35a36cc1511319 0x47c0d040d780b6 0x42406f85d10062 0x19ac0ac81530142)) (q (w 0x243c13081dd0da2 0x48431046e98b86 0x1ba4404846f1006 0x88c11285c3121e) (w 0x4c5668b2d0f1e 0x1ffc3eb8b0b01ca 0x2cac31f80290eea 0xe745874621901a))) (q (q (w 0x19544438569144e 0x23bc246835f06c6 0x4c53b8b2f1686 0x20240e287ff0fae) (w 0x1a4c31f802908de 0x18843e0880d1656 0x169c22f448d900a 0x196c24846e98a62)) (q (w 0x219c4a585250c0a 0x1f5c53b8a4b0186 0xd7c1a781c50ffe 0xd643f4816106c6) (w 0xd643f4816108ba 0x2cbc14682590dd2 0x23220b0c5890026 0x202c4898235168a)))) (q (q (q (w 0x1bd4239853f02c2 0x200c014863f0d26 0x1f042468b2b0d92 0x586402880d0c42) (w 0x194c587839f144d 0x12dc084858d0b22 0xd8c0fe825d0466 0x2d44460828d06be)) (q (w 0x7143ba87ff0fae 0x123637386c90c7e 0x2cc4146825d1185 0xd7c489822f0466) (w 0x200c25585330a5e 0x1ffc246880908de 0x1b2431f80290eea 0x202c009859f1656))) (q (q (w 0x123640281610b8a 0x202c24685870f81 0x18ba0b0c1610b8a 0x171440684f70ade) (w 0x12de0b08b41091b 0x39456684d50f1d 0x4a4321878e89ab 0x8a41af83631226)) (q (w 0x170c48784d51182 0x1dd43ff87d70f82 0x11c459586e70c7e 0x1234405802909a2) (w 0x35a094c01302c2 0x244c464863d03de 0x11d424684b70252 0xa6014816109a2))))) (q (q (q (q (w 0x1a2445286b91011 0xc142d087e90b4a 0x225c16d82d30a5a 0x199c33b848b059e) (w 0x10b431a87fd0caa 0x1b5421084270862 0x292c1c2896f11de 0x1ffc3eb826114ee)) (q (w 0x70c38c81c51002 0x2b342e2880d0026 0x201401481b70f1e 0x1f040b68b3a81af) (w 0x6dc3c781af01ae 0x201401481c30e32 0x4a602080de81af 0x49c24941618142))) (q (q (w 0x2d02093c4ab0c96 0x1040d542cf81ae 0x4642b987e8870b 0x7143258493055e) (w 0x35c5a4448b8956 0x123601481b70f1e 0xfa425bc3230a11 0xd6453f817b112e)) (q (w 0x4640d580450fd2 0x1b2443384930916 0x1f5c2f08a770d26 0x6f40d781c50ffe) (w 0x4c2cf81c30e32 0x6dc3c782cf159a 0x35c40584ab0052 0xaea06bc48d1006)))) (q (q (q (w 0x98457a42bb86b2 0x2d3c51d84dd04da 0x203427b8a770d7a 0x1dd43ff85c50026) (w 0xa40e081b7038a 0xaec28242cf81ae 0x124c00886090c9e 0x219c325848b024e)) (q (w 0x1f5c0098a77159a 0x7040d781c50ffe 0x83c06b81c30e32 0x1e3c04c88030956) (w 0xb3c4058029036e 0x1ab2014c2cf1226 0x2cc3ac40d78852 0x49e12c827304a6))) (q (q (w 0x117a15dc6bd09b9 0x2d4455442cf884e 0x202c2e3880d0026 0x122e01488070b92) (w 0x152c119827103bd 0x18fc36a828d045e 0x1ffc2f08a4b0452 0x77e00981c50eea)) (q (w 0x49a245c48b0f81 0x18fc3d4828d03de 0x202c00985e10452 0x2cbc2e3880d0b92) (w 0x49e01488070916 0x2cbc11c81df1019 0x49c56e88090916 0x201c2e385c91016)))))))) (q (q (q (q (q (q (w 0x22e439c41278052 0x172440582351226 0x271a0efc029100e 0x16ac2d2813f0306) (w 0x1b54213842d045e 0x17845258b130dea 0x1ffc0ef880915ba 0x202c00981c50eea)) (q (w 0x289a0e2c1270b92 0x221c2f086f51546 0x1a4c117886d0baa 0x71440641df8bc2) (w 0xa1401488070b8e 0x1b6420e4029824e 0x2e41d1412784ae 0x7be0438ade838b))) (q (q (w 0x7b412b448b8262 0x276226ac151091b 0x14262378505825a 0x29da283c5fb0a0d) (w 0x13ba292c4f70576 0xaa2287c50f0616 0x28449c40198032 0x15ce59586f48adf)) (q (w 0x10422c3c4f70b56 0xb3a26bc5af09ae 0xd7c57f42cf86ce 0x169621485d68b23) (w 0x170a2bac3a10ae9 0x4c33546058026 0x19aa310c0a10c13 0x18cc4e6462f83ba)))) (q (q (q (w 0x99c2e946338c7e 0x218c15b834884cf 0x18d60db8aa8856f 0x12f231ec3550979) (w 0x12f6249849705aa 0x1ac2321c46d0925 0x15d42a7464b82b6 0x1b8c23485758a96)) (q (w 0x193e2e985d50c02 0x2a6a32dc1530339 0x2a142fb46b180ea 0x17fc34183f28d73) (w 0x6240c984ee87e7 0x64e0ad82428313 0x153a2ffc0131551 0xe419d468388ce))) (q (q (w 0x1ba6564850a8db3 0x119c52586bb09c1 0x1c6609581708e07 0x1eaa3c7c2290ea1) (w 0x109c40d47a99216 0xd6c3fc488590a6 0x229622e845f07ca 0x1a46129869104ad)) (q (w 0x17dc329831f0b5d 0xa4c1e948e78446 0xd8432a4911851e 0x1aba489c3e307c2) (w 0x9cc3ab498d86fe 0x276615989ae938f 0x5b412a88a704ad 0xf8c1aa88d0914f))))) (q (q (q (q (w 0xf9439348d1855a 0x1bc2452c8a508ba 0x1bc24eec7691566 0x277421a88531562) (w 0xd6439146f1914a 0x1292452c9770e2e 0xd6c3f54977898e 0x1174230842713bb)) (q (w 0x1aa621386a893d3 0x27ce0b381c70351 0x1bfe4cc86ff0e61 0x154a3d4c7a90f75) (w 0x6dc4ac455382d6 0x2436090890c94df 0xd0a4b3c9671059 0x2a3e1f183e10866))) (q (q (w 0x2a8e39382290e25 0x29ca55fc28d036a 0x109c38d4a73836e 0x9cc4264ac98e52) (w 0x10bc32a4acb8eca 0xec2e64acd8866 0x277c09b4af5807a 0x4bc0b849df8242)) (q (w 0x2c26168851882e3 0x2c6e23f847b0b25 0x87a25fc4bf1599 0x244a58ec1a10232) (w 0xc7c36149138baa 0x10422d4c5a90b5a 0x292c356894b062e 0x262c44346c3884a)))) (q (q (q (w 0x2c9648587ba9647 0x2112594c4250685 0xb64450499b9336 0x2cbe0a9819e965b) (w 0x2cce07680f50e1d 0x1da442784291319 0x464196498d9016 0x2d0615984969673)) (q (w 0x2d0e3f984f70fe9 0x1fe23c7c78f0ed1 0x2b4a5a2c7a70452 0x1b82353c6a70452) (w 0xd5444b46e181da 0x3b43ab4b4787c6 0x7741bf854e9693 0x1ddc3ec83429697))) (q (q (w 0x1f841a14b4d901e 0x20525a7c77f104e 0x17425a8c847084e 0x4845574b53814e) (w 0x1f440ad884496ab 0x1da443c881a96af 0x21e63e8884510a6 0x2d663e6815b1081)) (q (w 0x1d12063c0c70f99 0x20a408b4b5b81e6 0x1cdc1f887f896bb 0x2d861f887d096bf) (w 0xd6c39383f10e19 0x2d8e22e845f16be 0x1c3a5b2c71d022d 0x39e073872b01e2)))))) (q (q (q (q (q (w 0x2d9e3a583f110a5 0x1da25b0cb610e65 0x10d43fd4b69886a 0x109c5584b6b8eae) (w 0x1d925b6c46108ba 0x2d9a5b7c84d086a 0x20325b8cb63084e 0x214a5b9c74b07ce)) (q (w 0x2dc45b64b6996d2 0x2d7c1ac886e96db 0x1d02437c45d08be 0xe438d4b5f87ce) (w 0xeac2004b718fd6 0x20744d289e88803 0x27a65b18b6d1592 0x101a5b6c39b07b5))) (q (q (w 0xd6c39244078546 0x19645b64b758fee 0x56c4234b6d858e 0xe6c3834b778fa6) (w 0xe6e24482c70cb2 0xf6a383c48916d9 0x26b43e14b6d858e 0xd7c1b18400935b)) (q (w 0x225c51388770dce 0x1cda200c4ab0bc2 0x2ce410d4b7986b2 0x2ce61b389ee8437) (w 0x2aca5bdc4f71521 0x201a5becab1086a 0x1d925bfc74507ce 0x20125c0c70f06ce)))) (q (q (q (w 0xf9c3e04a419482 0xf9c3ac4b838e66 0x176c3e847598e56 0x2e1605d84b28bb7) (w 0x4da52ac27514a9 0x113c19c413788a2 0x113e22385a48673 0x21b2228c05d10e1)) (q (w 0x111c167444b8896 0x79623d81e4859f 0x12da283c47d0a0d 0x11f437444b788fa) (w 0x11362268b028b4b 0x1bc2374c1051411 0x40c00244498892 0x111e22386a8800b))) (q (q (w 0x4da354c35b0675 0xa7c00a46f186b6 0x63e0c78116802b 0x1c82436c5df0489) (w 0x21c60ad8b590372 0x204a504c0a50ed5 0xf440378b038566 0x244648887d6970f)) (q (w 0x20323e0c3e50f81 0x441024b8987ca 0xd9c56440118926 0xe6e1cd8706840b) (w 0x90a383c3df154d 0xf945694aa782a2 0xf944034b8b9246 0x1f043e84b8d9096))))) (q (q (q (w 0x2e46214881a971f 0x2596155811912c9 0x45a5c9c1ed160d 0x22c49b4b9582ce) (w 0x2e661ac8136972f 0x1cca5cdc979144d 0x3e42594b9d81e6 0x114166834a973f)) (q (w 0x2e8e07d892a9743 0x2a144c585f712b1 0x2a525d2ca27110e 0x295a5d3c77d0fbe) (w 0x1941104a578082 0x2ea602185988443 0x3fa464c0871191 0x13d42e04bab8082))) (q (q (w 0x1584210825906ea 0x21dc51389590d92 0x1d025d6c1b70bc2 0x172c0018bad046a) (w 0x2ebc5c98a04975f 0x2ec613e8b36975f 0x39407680f30e56 0x15325d7c5cb175e)) (w 0x204071803103da 0x2e45d78003036e 0x3945608bae8a9b 0x2a6c0b90a9a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760032774),(1,11677712430),(2,24846642993039092099235815724867576661325478240270),(6,1589832797848731696),(8,487301631484064890391735115939970007236679),(9,95),(10,117112015798416),(12,8412670172893012959369),(14,1360178899908419626),(20,1753174),(21,1360181105307025455),(27,100949106390483070995275783),(41,62871780364736984255660168),(52,7159938205905548295119050396401693),(54,7859114700806605160584),(55,12618090910408166268950),(56,73752592536779443454320793),(71,16376553698),(72,1490998),(76,15503646895),(97,517249969341432039186687935647780430217282),(98,11585118260682304167978),(99,8855274904080005603375),(103,1040457423172321486),(105,129206173646957),(106,129207784546474),(107,423388398120861725),(115,85772108693537),(117,1035926881885814886),(132,14905419600110310195234),(142,13208413748962376736809),(147,896335087443210298913547182178),(148,96218006110353),(153,1040455772025569454),(155,12322888959833724805134),(156,127008761258150),(158,37783211930971210739318816),(165,128104850071694),(170,264949393987766175309473579014),(174,837748151007264784),(176,96218006036507),(177,777516413555760094553181634604),(178,747805852612901954708832616486),(184,15503646889),(189,1585329197416046624),(192,25942769225122153660684405521167819130019365756954),(195,11031603344631304355874),(196,129206173704365),(198,1139545412208287850),(199,1067478468093370536),(201,11585037196439035723823),(226,129205167079599),(235,13577312602188029493265),(239,170161290062379195555537845530902453829664),(240,132503365976118),(241,8412557571359201657000),(242,297137347494716228791800496162),(247,12550856870),(255,12214255649),(258,9298140877040802046033),(259,103916131229846),(269,6752310023391635955754),(272,116010759012502),(292,423370803921633306),(294,133605361270971),(296,156547503123609431374476603121202731696160),(307,960671695881713977011655163933),(319,16309256411),(320,1094503917571096746),(332,133605160050871),(333,14020088505352482938909),(336,128657558978720),(347,8855432564711244300430),(349,1914089222441812010),(350,6937391252185562137352696987500616),(351,12027736550504451858438),(357,2842945),(358,70730646931632093518160014),(359,12987070839973459787793),(366,13577348635934797389872),(368,12322848430735546228806),(369,8412701699742960402574),(373,12618090910408166268998),(375,1094503917571219657),(376,119308287082633),(378,16376553623),(384,12175256455500821782538),(385,15089945614031377539106),(386,6775141880085588885621298107613254),(393,70730646931632093517963406),(400,1878064824006098994),(406,423364756406353958),(409,10738704537),(411,133603280773274),(412,12322906976431257542726),(417,2028448957264014187371642338213922),(436,76473524203656097062863002),(437,11806479189566281744401),(438,1085481323207401670),(442,13577348635934797389871),(446,9298240006267967209515),(448,1522266157846528083),(449,972895730301067417),(450,96768768655505),(461,9150666051479267893455),(465,1058448728716075162),(468,1286297),(470,14698569870),(471,129205234262191),(472,8412701700842472407194),(473,1135041812513841332),(474,4612194984016132948048),(476,423364206314962958),(479,3547447),(480,36574286156393677350109216),(490,1121529911972421813),(505,2434136767347830231678982132613144),(508,136903627759817),(509,1026940026482163865),(512,20605488388512722794080813832794030112),(513,136354006221005),(514,119311374590104),(515,1117012018358452376),(524,94907170881870340119027738),(539,2515266406971510306941989988876316),(542,8523422699330979070151),(543,1026942225773822109),(547,68727262109756),(548,871585959134056323021737222176),(549,1585333594590093344),(550,827014676888993628745944915982),(551,1558295504352665629),(552,12617998487),(561,1425454),(564,194620672491619),(565,194621209362531),(566,194621209395299),(568,15705358563),(569,16242229475),(570,16242262243),(581,127006143865007),(582,102816619511962),(583,51683221241881),(601,12282232986),(602,986391685037965469),(603,307042076882487431396084695084),(604,14905514202091300945954),(605,13282196222757367775272),(606,891425031574052344718489354278),(607,2454419178159891131801107064700957),(613,1080992019110232232),(614,1139544311555596466),(615,1117024664621220008),(618,102816619380779),(619,63145347823023719496319548222385512474),(625,34760011924705551143452694),(630,8670987641972487217325),(632,1062978719843696715),(642,1121523315976298665),(643,277331515939561726010775109666),(644,9187573052624927580329),(645,13429788193594314162220),(646,8296332500252484433236495423520791),(647,1085496717511073962),(650,1139539913509134509),(651,9298240006267967332527),(652,6937420966373282454330931436748870),(653,1135039063399416012),(654,1080994218401956012),(655,1135037413930401964),(656,1135039063399170220),(658,4612194984015730294826),(666,131951059927073),(667,1135036313881682090),(668,8117517755318208249996),(674,114852565067372739238002739),(678,5030631862444605782050012257984606),(680,133605160050838),(681,1085496717980688557),(682,136355885244595),(683,232760536037143348928926007322),(694,1310735),(695,113811198754843),(696,13724918087124272185396),(697,381),(698,921139219441970303187357696050),(702,12323339334091656585295),(705,120409141239986),(706,1135041812513849524),(707,563013732679901244),(712,2292159898610926742703633380810786),(714,927837191085932688),(716,100616052613262),(722,307042983687456028022492430370),(724,517249969260297448407461202620828797698114),(734,134706416558269),(737,3539038),(742,1751936541212622854),(743,13651153631026661179442),(744,1823994135250550790),(745,14315123789751604543522),(746,15089887040847405711394),(747,104575551798932480008347677),(748,3449143),(749,9150422813659686715424),(750,2842939),(751,3547451),(752,3383390),(753,481935193277063182),(754,3186959),(755,3514641),(756,14315123789751940145186),(757,8412701696994047139994),(758,3186971),(759,3318043),(760,3350811),(762,3514653),(763,14905419600110645796898),(764,14499591230488700059682),(765,14647165183078376472610),(766,14794739135668052885538),(767,68723436552224),(768,3187043),(769,12617998506),(770,432),(771,14765744330),(772,32989308665882),(773,3186987),(774,1094495670428696791),(775,2150183021712667094620374800023562),(777,3350827),(778,1504264403250921486),(779,139102919409821),(780,1657386792527921199),(782,34155991687194967395319822),(783,2271877479334687806636249575604240),(784,85216178167858),(785,127005875363993),(786,136901412487222),(787,3383607),(789,3383643),(790,1067478470241165512),(791,4243174508307478405146),(792,3350841),(793,11843327642267988451354),(794,4612194976866287083552),(795,120409141239978),(797,508958440845598752),(798,108807751488355204078362664),(800,103366643761309),(801,108211921663782136115421222),(802,2892097),(803,3547457),(804,3187015),(805,3948026603128125538351),(806,74962256293718159898493070),(807,4125806661722910743014263376384913609589063714),(808,3318091),(809,14942313105852063088706),(810,15052993570294320398402),(811,3318099),(812,125908511481958),(813,11142099159290017587238),(814,1058470170803519662),(815,100949254004974105169363023),(816,1121523315976560841),(817,12212194965348715659298),(818,11585118278274758623261),(820,827009236169686802115452338255),(821,423371354281492506),(822,3514703),(824,3187027),(825,1661879945452453920),(826,16617155289764583561958767352223170594),(828,175933739204640),(829,113809990828177),(830,3514715),(831,13577366650333239771215),(832,2454431560583041301546289728946210),(833,13651108587333000773682),(834,8707921672962785788108),(835,2150183023526277184971203076702218),(836,1058459725644292241),(837,1085496717980852429),(838,4103505916690493054526937070523963172245274690),(839,9298240006267967594698),(840,9298001285247925452954),(842,102816485294234),(845,563001636373790749),(846,76171182131347188388020378),(848,1053945129088696474),(849,411078048925814595148352666896638757109794),(851,1116992775227015336),(852,12322848423038628798478),(853,4464621024278019964960),(854,51683221176352),(855,423388948615282714),(856,10335035415),(860,2535548816574497813501294720442402),(861,3416427),(862,3481963),(865,423388397919535130),(867,128657021952174),(869,423371354281426970),(870,136904768684149),(871,12322934004626561294410),(872,563001634427650090),(873,3383667),(874,3416435),(875,3449203),(876,100948774286038799349047313),(878,1085496717980950733),(880,51681006321693),(882,4612194984015461744688),(884,2028404386284037923462673126735878),(885,120409074057386),(886,36272091640008665385730114),(888,12322888959833657188366),(889,133605831123122),(891,1094498968695120082),(892,129207382008015),(893,1094503917571219669),(894,1058449279075868826),(895,16644489368),(896,1558314196654440474),(897,4243233078744483184682),(898,1585381974108471328),(899,118207567044691),(900,4243215057748501389391),(901,1657386792527724561),(904,1085463729074946190),(908,12282355881),(940,963856092365529116),(950,14698094734),(963,1053944579131490446),(964,62128581705807),(966,1044962122311000233),(967,136351656935452),(968,14698152089),(969,114363102445743),(970,27506309415048039130251290),(971,8670987648019868508330),(972,8670987648019868377263),(973,128108541165735),(976,8523422700980246069390),(980,9298140897929844932640),(992,963872582959571002),(1066,13429788191944845393964),(1067,1121529913046163637),(1068,1504246261309063238),(1069,1504264403250921542),(1070,196819561537603),(1071,196819561537571),(1072,12550586510),(1073,113813011112078),(1074,133605428519069),(1075,3481959),(1076,118761685926041),(1077,1117019161626460249),(1078,1950091627960090650),(1079,871584749913088801010831032352),(1080,594281947880267333963476230187),(1081,1040428282691272873),(1082,127008090284239),(1083,4464634545523806421080),(1084,6369300612288459218998474782474287),(1085,3449209),(1086,1094503917638443206),(1087,1080949679992578107),(1088,3383599),(1089,9298240006267967594703),(1090,1135043460169924701),(1091,15053106169082238533698),(1092,3506270),(1093,3468402267055859392541),(1094,626467483757186866425871523994),(1095,9335079442422691332250),(1096,4243233078744483151910),(1097,69823878784448976383066262),(1098,1441184319573041169),(1099,51682952740896),(1100,1080990364070625361),(1101,13355924648406880313355),(1102,1310862),(1103,1990839),(1104,297140974714950986839901093940),(1105,12282380441),(1106,131955220938833),(1107,76170997447705630625464474),(1108,1135011021960126620),(1109,1026937277300465809),(1110,16308953238),(1111,1630427866859126826),(1112,11142315338119512449038),(1113,12550611086),(1114,8634058125027579388046),(1115,4464621029226762076208),(1116,16308953241),(1117,13577348635933522133040),(1118,14765744338),(1119,1035945575932575886),(1120,124523824041331083014701088),(1121,2515288693821595256373964144181282),(1122,1058448728514674830),(1123,11142297321521979711530),(1124,16308986039),(1125,8523413693780991590574),(1126,1080983767806247005),(1127,126456051998822),(1128,391856603189739542),(1129,1035927981598785678),(1130,1035941725963935914),(1131,118209782169742),(1132,247615514018881117783834509318),(1133,14020088509751536091181),(1134,1044962122311065775),(1135,1139547611231568050),(1136,309521584070562937158926565408),(1137,118208238665881),(1138,12282282144),(1139,34712057819312087065533747433496539736698102603810),(1140,113811198836890),(1141,120410080772283),(1142,3514721),(1143,3481935),(1144,2744623),(1145,3416379),(1146,14698152078),(1147,1040449725382910154),(1148,3440734),(1149,1139531116141191322),(1150,3481903),(1151,1040455773099507878),(1152,1094503917638443174),(1153,139100771688618),(1154,3449175),(1155,8966144560948835467414),(1156,1499291),(1157,68725584363552),(1158,3800452647788931833870),(1159,3547439),(1160,1540348726613663766),(1161,16617155297192223428673112734328700945),(1162,1040432131183337622),(1163,1139536064883155144),(1164,1035948325248549014),(1165,1117010367546597430),(1166,2028466291749516060052333485178886),(1167,3416445),(1168,113811266068650),(1169,963869287847886934),(1170,14315123807345938333762),(1171,1135006073687965820),(1172,10738679961),(1173,12550668441),(1174,133606032556210),(1175,16309330098),(1176,3468402265405652336672),(1177,120409073827982),(1178,1139539913509036205),(1179,120411020517526),(1180,113811198787734),(1181,1139547611231699122),(1182,1094504467595583658),(1183,1360149213027319846),(1184,120960977658010),(1185,1094498968963571890),(1186,2892111),(1187,411077715929231053555777641852316439298054),(1188,127005875363990),(1189,3416411),(1190,113811735830682),(1191,1094503917571162290),(1192,1085494517078286505),(1193,1040432130981970062),(1194,8929260079443331440723),(1195,138548934582331),(1196,51681073430560),(1197,563001633689305117),(1198,1035930179346415677),(1199,1089973374874959933),(1200,1121529913046376658),(1201,1135035759427665981),(1202,13208765064919227703399),(1203,15369650290),(1204,103366643826845),(1205,12550856854),(1206,12550856857),(1207,3481969),(1208,136354072313911),(1209,129206173802669),(1210,842269349196808334),(1211,1121523314097201318),(1212,138553096110173),(1213,3652689537967054733318),(1214,86321998798998),(1215,118208037339289),(1216,1053962723422486682),(1217,986406528444915883),(1218,103366643867802),(1219,8486484158686758821927),(1220,10738704534),(1221,15089999657227509891106),(1222,614091407393544392481599873050),(1223,11142315338119445266446),(1224,136355146186807),(1225,532377693099126095157727985807),(1226,6973639401789924311054),(1227,1135028616293875868),(1228,16644243511),(1229,9150639005139001606187),(1230,128107534688406),(1231,8855139785649448001595),(1232,1116978479696125980),(1233,120960977617083),(1234,1117012564556595289),(1235,8523422703179806228630),(1236,1040450275608436886),(1237,14020088512500852293692),(1238,981886983817895994),(1239,13208332681418425950255),(1240,1058466322848465038),(1241,14429716637),(1242,1094501167718318230),(1243,14429937824),(1244,1058448728581857422),(1245,927839941207212176),(1246,13651108582383788974135),(1247,9335079442422691348680),(1248,14698561738),(1249,9298248997517256466510),(1250,1085496717980590253),(1251,927827293534535741),(1252,103915594293390),(1253,96218677321870),(1254,11585073225236054728730),(1255,13355960682153647882282),(1256,8486321992267675230262),(1257,2028466291749516073564784185065478),(1258,1914091969341636678),(1259,1058470170803527855),(1260,108202661326189092844003375),(1261,5030631863957386563715866889134251),(1262,981897974504890385),(1263,2089320948200596116642836349575182),(1264,136349844701274),(1265,131953073455153),(1266,131951059410991),(1267,14020088508102268911676),(1268,7140032177226632345236223594053664),(1269,1035946125889749142),(1270,972895730905194646),(1271,13577366650333239574576),(1272,3449191),(1273,842269349196734606),(1274,8412710711340798935190),(1275,114363102478511),(1276,120410617782426),(1277,14698070158),(1278,1080963428250878096),(1279,1085495067505197165),(1280,1914089222441615402),(1281,113813011087535),(1282,136353804386393),(1283,1499296),(1284,9297861642867312123931),(1285,1094477526070542490),(1286,9298212923638247186507),(1287,145657470096019569166547312004427082432546),(1288,1711436585662906427),(1289,119311374598343),(1290,12987016786332369551377),(1291,963883580156223566),(1292,1094495120471548054),(1293,1094498968963555482),(1294,1058466322915647686),(1295,12282150963),(1296,18112759891526742782501742838389424141),(1297,1085494518957334697),(1298,133056142303399),(1299,51683221241888),(1300,120960977158227),(1301,481935743771099215),(1302,68725584314442),(1303,120960976576539),(1304,127007620407462),(1305,1099011915513651410),(1306,1630361895557636173),(1307,133603213525146),(1308,8670992143371883397274),(1309,13356005721448725102666),(1310,9298240006267967611082),(1311,9298276039463033012434),(1312,1053959970750283865),(1313,1089954680358510679),(1314,1040449725517127830),(1315,76171182131347190535807180),(1316,9335146991469098057834),(1317,3407966),(1318,1540278906819895321),(1319,1139539913509396685),(1320,1532087),(1321,114363102445713),(1322,12550840477),(1323,96217536315537),(1324,113809722359953),(1325,31133086873890274567962641),(1326,120407261945998),(1327,1135022565288525917),(1328,12282183822),(1329,1080977172481056822),(1330,14698602638),(1331,120407060521102),(1332,1135043461982617789),(1333,1044962122311327951),(1334,1657386792527913033),(1335,508958438966288416),(1336,113812004118673),(1337,1657386792527716399),(1338,1080992019110232231),(1339,3473502),(1340,1585335794150318160),(1341,133605831172283),(1342,118761685926071),(1343,1657386792527921231),(1344,1121521666105204940),(1345,1085494518957400233),(1346,14942425704639981224002),(1347,103366643630231),(1348,121502343823392),(1349,563001636373659677),(1350,103375480398456633684475911),(1351,16617236431784211581225751566692401181),(1352,563013732344250460),(1353,65289373713508319360090256),(1354,2535581007851665260734022372622370),(1355,9150666051479267508390),(1356,1080994218401956011),(1357,10335993889),(1358,120410617364573),(1359,3514711),(1360,73450914556265487358607560),(1361,136351656837136),(1362,8560329705972183711912),(1363,1414224295265525810),(1364,563001634427633696),(1365,1728695),(1366,18112759891526742782501747786997104674),(1367,13208386729564038815782),(1368,1135020365459718225),(1369,927827294809628700),(1370,1121523315976511686),(1371,9298194954321929101383),(1372,12282232989),(1373,133605830836379),(1374,1135041812513849533),(1375,96723215973965194959642656),(1376,100616052621465),(1377,8707921672960638042284),(1378,9298240006267967209642),(1379,1094504467595583690),(1380,1135026962529230864),(1381,1135039057962598461),(1382,15052993575241854238749),(1383,20771215905381913087085431165752246306),(1384,9150675058121249792105),(1385,1116991675178483832),(1386,1121523315976626377),(1387,14905514202090764042274),(1388,13893034159),(1389,118761685827735),(1390,9298249001915302977622),(1391,102816619479190),(1392,623996742166823858302160109778),(1393,118761685459015),(1394,13355924648408021327914),(1395,118209782366361),(1396,13651113095330339184727),(1397,76171477310752275358351477),(1398,120960977617053),(1399,1139544311555875029),(1400,124806650757288),(1401,9150566931049000927325),(1402,14351922710003631538191),(1403,3724368744495445259213762556098501381221564482),(1404,9150404784419448447030),(1405,990912328102273181),(1406,1121521666105114777),(1407,2292159898610742275262896285294626),(1408,103366643867818),(1409,8486484108109022879815),(1410,10738679823),(1411,14429905074),(1412,56831352556529929865878990329846833225),(1413,1441220604195110944),(1414,297140974715081604424039538722),(1415,522480785271013458),(1416,120406858768467),(1417,4612231017210527318076),(1418,127008022913199),(1419,1139513522210095258),(1420,232756908816962640674497576974),(1421,206716307021912),(1422,11142657661718971670542),(1423,9150620988537844391975),(1424,1139544311555645621),(1425,309515236398254127625273671714),(1426,9297978718315480530976),(1427,1441214007192444960),(1428,16617236436735065265426545372020670498),(1429,413),(1430,2434178864865653283477311055216692),(1431,11142099159290017587214),(1432,1499169),(1433,10470162465),(1434,103366643679386),(1435,103366643679389),(1436,13577366650333239312401),(1437,96768768688273),(1438,1630397080600928330),(1439,14020088509748381884461),(1440,13208332681419566997542),(1441,8855491110951476633678),(1442,136353267761230),(1443,423386199030833184),(1444,113260167282721),(1445,111829881506892948957519927),(1446,539769061058762446553242501160),(1447,594245071879327059109264850984),(1448,1135035763588415581),(1449,122407096840672632358789126),(1450,108203104088588605979025455),(1451,9150639005135377129515),(1452,8855491099955487432747),(1453,131951596797985),(1454,1080962878159519856),(1455,1035911484024758359),(1456,1116994972370542650),(1457,871584748658467005220657004576),(1458,810742502202146832),(1459,1135043455740772441),(1460,1135043456009175133),(1461,1135020366264770638),(1462,1040450275608486038),(1463,1135039057962598493),(1464,8043708236831480209423),(1465,1135024764043100249),(1466,1089984369185931345),(1467,9298212957725321977899),(1468,927825093705998360),(1469,4612208498113751269468),(1470,9298086840444423741521),(1471,1080981568514555993),(1472,1080949682140225564),(1473,963872585039945786),(1474,14698340512),(1475,6937153602757642903437406078885910),(1476,1135024762164027481),(1477,9150548929847785488473),(1478,1117024663345430617),(1479,1117010367815032890),(1480,1117012562409136157),(1481,14429937847),(1482,8412557569709665771688),(1483,120411020517559),(1484,12322934004626561294350),(1485,9298140883636596703264),(1486,102264782405665),(1487,100615851294865),(1488,579425459663930110651059789969),(1489,12550611089),(1490,170157800717180945133369805577638113460256),(1491,4746393366420488496021469271588904),(1492,932345738918305937),(1493,788218455946100879),(1494,626434234053873844734422016032),(1496,139100771582109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d125d7caab0835 0x15362a6823512da 0x14ca5d9c95d14dd 0x11f455646738ce6) (w 0x217442f8233045e 0x23044f8837506be 0x178447c8a6f0d92 0xfb4556c4ab036e)) (q (w 0x2eb60018bad07d2 0x21da5dac0e50965 0x11f41f484010aca 0xd8c1ba885d155a) (w 0x23e445b86c913e2 0xdd625581b70bc2 0x1ae03580fd012d 0x1aaa07ec30d0cb9))) (q (q (w 0x2ecc0db8b9f1132 0xc2a685cb175a 0xf640144401976a 0x12e22b2c3df07ca) (w 0x96c21183630ca6 0x289c44b86c304ba 0x207c3ee877b14de 0x167c00183750f92)) (q (w 0x204c05a8bb28973 0x16c03185650972 0x1004050859f06ea 0x2cc400185cb0a9a) (w 0x3dc11a874486eb 0x3ec3a244018966 0x1b8411a89e50973 0x1f3425984010eca)))) (q (q (q (w 0x2ec05688cc8803 0x18c2b28a270d57 0xc2008aad80b6 0x1d92200c3750a9a) (w 0x153607280ed1572 0xb721bac3750802 0xc0c2ea8959030a 0x8cc11783ab0caa)) (q (w 0x12ac42e885f10ee 0x2c6c47c89f10d92 0xd7c1b185e10dce 0x12fa16ec897144e) (w 0x225c51381bd06c6 0x2594110440192b2 0xa4045856507b6 0x27c416e83df07ca))) (q (q (w 0x1d449c42dd91f2 0x1141a582ab07a2 0x2a7c1a788990fe2 0xa444488970c76) (w 0x18ec49c87f0897f 0x2c1a25fc4bf0116 0x21442ec56500ca 0x12fc1f2886b0052)) (q (w 0x123225fc37505ba 0x1a4c382448d82da 0x104c155862b0696 0x18ae45f82f70f2a) (w 0x2922382c0b9097d 0x18ac5d0895509a2 0xd3c44c87f1008a 0x28440988970c76))))) (q (q (q (q (w 0x18c02d856500c2 0xdd416e8803097e 0x704200462b8b96 0x2d43b0895d0dc2) (w 0x18c02d85650c56 0x207c3ee877b097e 0x2c1c38282dd0f92 0x106a05ac4bf00c2)) (q (w 0x2ed405a42dd8882 0x3b4079872a8803 0x26c1788096897f 0x4ac02080e70137) (w 0x15455c821901c2 0x1004072806100b6 0x2e3202ac375016a 0x225c33683df0cd2))) (q (q (w 0x1043fa88a51112 0xdd404380e31272 0x177c20c42f180aa 0x15455682f086eb) (w 0x86a02ac0550a9a 0x29bc12c824f02a2 0x212c3cf81b703da 0x12bc2568b288437)) (q (w 0x285429986ad074a 0x1784364869306ce 0x93c5cf8726849f 0x97441787e50f06) (w 0x1b843b48a6f04b6 0x93e3cf81b70fa2 0xc34422899b0e05 0x213c40586cf0ff2)))) (q (q (q (w 0x106c43282f7072a 0x93c40d84410c0e 0x18d4336876910a6 0x1e7c0db88890dc2) (w 0x20f4425821b0fa2 0x7e457f421b80aa 0x1b0c3358363073a 0x29406b844f144e)) (q (w 0x19f412f84290dc2 0x253410d424f9112 0x236400383d285e3 0x1b3c0bd83e10816) (w 0x18ec5a382b3026e 0x206c17887f906b2 0x1a4c405882f0f06 0x222454f866d0bc2))) (q (q (w 0xe7602a884b107a 0x4dc50280310ed9 0xbc43fc83590c76 0x202c444866d073a) (w 0xbc602a884b107a 0x19f45138707081d 0xf7c334439d9112 0x25343fc83590c76)) (q (w 0xbc404588890cda 0x86e02a884b0436 0x86a178c08d0739 0x2b43b4439d8172) (w 0x20bc3f28783049e 0x86c425881b0fa2 0x86c05d8055073a 0x3b455c87688437)))))) (q (q (q (q (q (w 0x15410d839d81ca 0x86e07b8ac080ab 0x2e92200c37f0d05 0x8bc2c982330962) (w 0x106647c887b0ac6 0x22c2258c5c71039 0x86c3a5454d836a 0x19ae4bc862b846a)) (q (w 0xf94513890b0b8e 0x171c02a46838052 0x1d0c2a6870c8d87 0x23455585648a9b) (w 0xc459747058052 0x195432985f70baa 0x2adc11782330696 0x1f9c17582ab05a2))) (q (q (w 0x214441987d30f0a 0x243c2118425069e 0x289c44b890b153e 0x170e1f288890b86) (w 0x19ae485866b144d 0xc2e385c30e09 0x15452885c70cd6 0x2c1c34180548b87)) (q (w 0x170e2e1868383e2 0xbac03a8939156d 0x242c54f885100de 0x171c01483e51112) (w 0x19aa2e1c5c300aa 0x170c045885d0d86 0x19ae48587d28b87 0x1a022e1c6830b85)))) (q (q (q (w 0x8bc2c985ab0306 0x10b42b182611552 0xc742f086f50dce 0x2d32340c897144e) (w 0xfa41f684310466 0x8bc58985ab0306 0x158c1308aa90d02 0x178437a87770fb2)) (q (w 0x206440980550962 0x12c652885c30f86 0x17dc5d286571611 0x2aa4216822f0366) (w 0x2a7c1f28897144e 0xb4424a46579112 0x8d445c873a8d03 0x77a258c5c30962))) (q (q (w 0x158c4e187e30f02 0x170e55b83cc83bf 0x12a44ff4683901a 0x137a361c5930b56) (w 0x158c2d0884309aa 0x1bd435d81af0d86 0x292c4ac834f0dce 0xbdc51388970bc2)) (q (w 0x261412c8055083a 0x49a26aca890962 0x7b423384210d76 0x21444238a271496) (w 0x49e25884d5107e 0x158c09e8421175d 0x1b0c18681de827b 0x6bc0d881b3083a))))) (q (q (q (q (w 0x10841a786e70dea 0x289c44b85e112b2 0x4f6001813d1056 0x10741bc830d0b85) (w 0x22242108a9f0836 0x96409e880d144e 0x154093848d130a 0x10844a041278962)) (q (w 0x12c40efca27027b 0x1ae44ac4127824e 0x2b7411782590b5a 0x26143ba87d70ffe) (w 0x1bd41f683e51712 0x49c0018b930bc2 0x10845148b0e89ab 0x2b744028b1308ce))) (q (q (w 0x2e5c5c488031012 0xf7c258898504b2 0x1352093c12707ca 0x1542e38127091a) (w 0x173c0828418824f 0x2ddc38188468833 0x8bc35c448d8832 0x1dec3e4883f1616)) (q (w 0x21443c0865689ab 0xb4426a848d0f9e 0x289c01483cd051e 0x222454f863f112e) (w 0x1b9c58d88f90dae 0xde417b83950bc2 0x289c210841b083a 0x12c409380030812)))) (q (q (q (w 0xacc20c87f6891b 0x2adc14782d109aa 0x10741bc830d079a 0x1b5c2108b1b0836) (w 0x225c31f86e7153e 0x178444488f9144e 0x12340ef80030052 0xa2001c4b1024e)) (q (w 0xf7c1f281df972e 0xe25880030833 0x262c2ea8b3f12b1 0x2c3c0838295110e) (w 0x2c6c20d82d906f2 0x108411782330b26 0x289c44b86e70dea 0x2a12246c5630bc2))) (q (q (w 0x69c08481190d02 0xbdc26f815102ae 0x107411985a10b1a 0x10841a7822f0d86) (w 0x1b9c37a89f10d76 0x292c5138897035e 0x98455485e111f2 0x20ac3f187811086)) (q (w 0x135624687cf1076 0x159c0ab82330b49 0xbdc58784e109b6 0xc7420d841d06f2) (w 0x225c23386bb0842 0x1f4c4238a4b144e 0x135441f878510a2 0x6403544d58a46))))))) (q (q (q (q (q (q (w 0xc345ba805f071e 0x8d420d841d0e8e 0x225c54584210ece 0x1b74246882d144e) (w 0x1a0a00cc4d508e6 0x10741bc830d072a 0x289c54f84210836 0xc26a80191112)) (q (w 0x106402a84b1024e 0xe02a85c70962 0x6617282e90139 0x12c400183990835) (w 0xa41c98a7c80d7 0xc51383df07ca 0xe03584210962 0x1ae00180ad1735))) (q (q (w 0x1ac02d80630ac9 0xe00180bb0006 0xa035c9dd0e35 0x2aea001c0550b8e) (w 0x3cc386412780c2 0x2cc400142e581ea 0xba60728b848007 0x1e7c1b585c710a5)) (q (w 0xbc44c644198fa2 0x3e43b48429014a 0x25ac3e884190e4e 0x2ed402a85e10c7e) (w 0xc04384b31036 0x2362178c087115a 0x1aa401b833d05a6 0x1ab444b866d0846)))) (q (q (q (w 0x20f441787831112 0x1fe4393835b0006 0xc4178894d0082 0xc40d808701c6) (w 0x2b3451342f1976a 0x1f944058a05168e 0x6cc2ea8919105e 0x1fe4370822d0362)) (q (w 0x3ec02187690e92 0x18fc20c872701f2 0x15452887d10bc2 0x2e145da882f0f06) (w 0x1e7c04380e305e2 0x4dc0ef44198006 0x222444b866d07be 0x20f401882f1176a))) (q (q (w 0x38c020872706b6 0x10644a687f9010e 0x22c48341df8006 0x18e450f824485e3) (w 0xc341d88a1c8833 0x123618682e28763 0x157a258c9570325 0x181a26ac1f1072e)) (q (w 0x23448c43298652 0x16861ca89a289b7 0x2e9a1a1c4fb0685 0x20c52b44fb89ee) (w 0x154604485508b4b 0x20722e1c05d01b9 0x3d438b45e19412 0x195e07a871a8c73))))) (q (q (q (q (w 0x1ca2340c0f30e85 0x4c3fd8ab10db2 0x4c09083b88d07 0x1ae60e187208773) (w 0x1b0e3f58359102d 0x1b6644488ed10dd 0x6aa382c0ed0eb5 0x3b43b241cf839e)) (q (w 0x289c5a487890e0f 0xd645ad47758026 0x1e5600989588eef 0x1cea3cfc9c70ff5) (w 0x484389481f844e 0x7a45ca482d8e3e 0x1a820f4c25504a6 0x2bc4bf485d83e6))) (q (q (w 0x21be1ac884090bf 0x1fec3f98b4309b9 0x21ee096897690ef 0x1cda059c0b3066d) (w 0x22b63d38899844e 0xcfc19e82fb10dd 0x4c001486f8026 0x20e409087b48007)) (q (w 0x23e600988f89173 0x1b62471c8e30e7d 0x9f405946d98026 0x1abe00986ae8167) (w 0x246606e8bab01c5 0x11821e6c0130799 0x4c22e44618026 0x1046009841088bb)))) (q (q (q (w 0x1032207c013081d 0x4c22f440d8026 0x116e009845a88bf 0xf4a1e8c01307a1) (w 0x4c1e743d38026 0x104e0098412879f 0xcea460c0131181 0x4c19e433b8026)) (q (w 0xcfe009833e867b 0x289a4a0c01312b5 0x4c49849558026 0x25660098a149263) (w 0x22224adc0131495 0x4c53b48898026 0xc16009830492bb 0x922286c0130a19))) (q (q (w 0x4c28c42498026 0xde00980368a33 0x19a2170c01305c1 0x4c57b46698026) (w 0xaf600982bc92cb 0x1b4244bc013112d 0x4c34d46d18026 0x222e009888a8d37)) (q (w 0xed22ebc0130bad 0x4c44843b58026 0x25de0098b0e9123 0x123a1e0c0130781) (w 0x4c356448f8026 0x26360098b188d5b 0x2c4a4e1c0131521 0x4c2ab49c78026)))))) (q (q (q (q (q (w 0x149600985248aaf 0x192a26bc01309ad 0x4c372464b8026 0x18d600986348dcb) (w 0x1c0a06bc01301ad 0x4c19647038026 0x2436009890c865b 0x1b2a4eec01313bd)) (q (w 0x4c5b146cb8026 0x1b8600986e093bf 0x18ba4ffc01314dd 0x4c5bd462f8026) (w 0x28560098b869413 0x27a2354c0130d51 0x4c54549e98026 0x24460098910944f))) (q (q (w 0x2382339c0130ce5 0x4c02a48e18026 0x2d600980b480ab 0x22da31dc0130c75) (w 0x4c12748b78026 0x4e00981de849f 0xe40efc1a908c5 0x2a7c1e84a298062)) (q (w 0x23c2bd81169493 0x155e05285569497 0x69a2ebc5dd0bad 0x1134402479b8f36) (w 0x6140f2444d85f6 0x1952402c5330a62 0xcf21f5c3eb07de 0x26423143ef8556)))) (q (q (q (w 0x14c253bcb2714df 0x1a4c364845f0646 0x109422f4a7d86be 0xd9c0274a8986a2) (w 0xf6410483b2809f 0x279a104c5c5043a 0x267426543b38842 0x4ee09d819c8997)) (q (w 0x117a0cec3951489 0x2aac4f54945928a 0x2bc07c80dc933b 0x56c58588549517) (w 0x2a460a181e490ab 0x1a8a554c5c510a1 0x243c58e413b8276 0x826104859c955b))) (q (q (w 0x8241738a75043d 0x422173c3fd07b6 0x54c0ac85d10446 0x6840cf811b023e) (w 0x2cac3494a75921e 0x1d9a55dc45b156f 0x1ec07280ed1312 0x2aea56ec0f30e8e)) (q (w 0xcbc2774abb87ca 0x2bde11487b6865f 0x2c9a57fc15b0491 0x3e43b34b0984e6) (w 0x93e076824e961f 0x153a589c4270819 0x17c4c046d38da6 0x9641d94b19817e))))) (q (q (q (q (w 0x1b4e36986928767 0x1a7258ec131094d 0x1aba288c4eb0a22 0x24844f14b2986fe) (w 0x7743e64b2f835e 0x2cfe0da87269663 0x103a5a3c2ab0f25 0xdfc1e9440f86fe)) (q (w 0x1916322845e9693 0x1b225a6c6d711f1 0x22225b1c5331656 0x25bc45d4b75953e) (w 0x2d342a748bb92ba 0x2e1e54f83d296f7 0x256a226c44d0675 0x23bc4ae43218642))) (q (q (w 0x2e560da87949713 0x25725cbc30d083d 0x109c22e4a019402 0x2e8635e895c9737) (w 0x53401883ef0949 0xfbe0968873035a 0x25725d2c135034d 0xe945104ba790ce)) (q (w 0x117c026814505be 0x13c4ac861d0a62 0x23b42f3836714fa 0x68444086c90c36) (w 0xc1c21e404d8372 0x13e45583490696 0x11820a2c36708bd 0x70c59c41b986b2)))) (q (q (q (w 0xc1e10884bc85bf 0x45a21ec2fb1401 0x16ba30dc27904ea 0x3943ca461d8ae6) (w 0x68c43880c69103 0xc5c18040c78342 0x13fc27e8674862f 0x16bc35689550ad2)) (q (w 0x13f659586f50b5a 0x19d61f083e30ca9 0x195232fcb890cbd 0x1ab21a9c35706a6) (w 0x70c3ca4357886a 0x3a412f879490e3 0x2806524888881d3 0x98430e4a218566))) (q (q (w 0x292648e83cc8c3b 0x48e2368123092d 0x261259cc4671071 0x9ec5ae4bab8172) (w 0x2eae0958bab04ee 0x4ac41481e30439 0x15ac52f84fc8257 0x7542a7854b06f2)) (q (w 0x1b5c2498141043a 0x119c47c894113e2 0x209c3bf87e11082 0x96442688390232) (w 0x13ac38388490eca 0x9e405c8a0b08e6 0x4c409581950316 0x2b7c05c89851756)))))))) (q (q (q (q (q (q (q (w 0x2e84270412b810e 0x13f611487d083c7 0x9224a0c15b03c5 0x7344394a0b83ba) (w 0x16ac1d585709743 0x2cac37a82610c3a 0x2fc36389809757 0x2ebe1868862975b)) (q (w 0x5b40d481471189 0x190613e86409767 0x11443984730f31 0x2ede5d9816d0396) (w 0x1fea4b4c27d12d1 0x265c20f4bb98c2a 0x72408b4997883a 0x2ef61ac86e49777))) (q (q (w 0x1fcc3f884010fd1 0x1c323f4c7eb0fee 0x2c441e74bbf87ce 0x2c4647c890512aa) (w 0x2d225e0c1b713dd 0xc941974b498566 0x285650a87ea865f 0x21325bcc0f316f1)) (q (w 0x5b42754bc3836e 0x2dfc1ac8a16978b 0x2f2616c8a90978f 0x3825e5c13111fd) (w 0x2f3602388e900b6 0xd2a097c12f15bd 0xd2a192c34d064a 0x2bc44964bcf808a)))) (q (q (q (w 0x2a64481851c925b 0x2a661f2845c8a3b 0x2f4614f8387111d 0x38a5e9c0fb01b9) (w 0x12140c7445188a2 0x24b64968116831f 0x12d25eac1b716b1 0x15dc2ac44b584fa)) (q (w 0x2e7e0568b9e97af 0x2f42194c3310651 0x40c3074bd1854e 0x146e28e851a8c1f) (w 0x2152189c0470625 0xa14473451d82fa 0xe2c4800290ab 0x2d2473c08b1339))) (q (q (w 0x21417340b58b12 0x14460b6851085cf 0x25f24cec1950a3d 0x9dc578497d8162) (w 0x18b41a44bd984f6 0x9a446d462d90c6 0xcf458187fc84d3 0xe4391444d889a)) (q (w 0x2dcc1ab87588ffb 0x2df44aa4759912e 0x109c39d4863912e 0x118422f83e716e6) (w 0x148434248db8786 0x1ccc11a87d08d0b 0x1e340a688729607 0xe5c0f9855e8f1b))))) (q (q (q (q (w 0x2836506881c96fb 0x2ee63fd884d1772 0x1e8a5edc1c31175 0x8a44254bdd89fa) (w 0x212a5f0c7b517bf 0x1fea5f1c7f90c76 0x9cc3e94be5884e 0x1faa5f3c9570ea6)) (q (w 0x7345dd4be597ca 0x2fa615983cc9777 0x63e274818f09e5 0x23a2078c0f1112d) (w 0x116a049c9390126 0x1d02279c45d0eee 0xf3c3d8877780ee 0xd643e64beb97d2))) (q (q (w 0xc64148896497db 0x18446f4bef90b2 0x277441c4bf180c6 0x3dc52e4bf38fea) (w 0x2fde4f1879497eb 0x11742308355110d 0x940bb860e97f3 0x6020bbc2450486)) (q (w 0x2dd4037418185ae 0x2fee2ee89cc80df 0x1c4c38f89dd0e2d 0x2ffe4c887b297fb) (w 0x3a2600c2fb0675 0x56c36540e9836a 0x30165938be09807 0x20e2603c35d0e15)))) (q (q (q (w 0x212440b88410802 0x6dc2984c09900e 0x4600884909817 0x2242606c0f50e4d) (w 0x202c08c884f0566 0x21c5838219113e 0x2acc214806a8433 0x1c9a035c955112e)) (q (w 0x1caa559c76901f2 0x196c2e94c0f846a 0x196e11182250bd2 0x30460ac803b0771) (w 0x1d543ae874d0099 0x11bc093404d8eca 0xe241fb83d89827 0xe261c486f687ef))) (q (q (w 0x56c32582110659 0x3b439546f784c2 0x1f2c23387c8982b 0x27464e887b2982f) (w 0x295a60cc15b118d 0x7cc1d14c1b80f6 0x39452e8b32983b 0x30860768930983f)) (q (w 0xbbe37d82ef0551 0x1bee1c7843f15d9 0xc02078c35b01e1 0x11f418d81850cc6) (w 0x20fc13987608cc7 0x20ac57487fe95db 0x1ffe23f8479101e 0x1972407c3e50799)))))) (q (q (q (q (q (w 0x1b444264ae98612 0x4be09784729847 0x16e02f805b172d 0x17fc35685290c39) (w 0x1dac2e48765184b 0x2ed42e28a510ea6 0x242455585c514be 0x17142ff876a976b)) (q (w 0x24de1fe8936984f 0x3ec614c2270e55 0x118c3878041113a 0x17243b281b70386) (w 0x309e6138bb50ea2 0x118c0db8a750c09 0x2ccc44e80310082 0x1d343ae8c2701ca))) (q (q (w 0x1d442e487650eaa 0x24ac60a474d976a 0x1d423aac0e501e6 0x21c23aecbb51852) (w 0x1ab244ec25304b2 0x22740328bb594be 0x1d745d1870f1702 0x17243b280b90eaa)) (q (w 0x1d363a687530b8a 0x1d560d781b703bd 0x225a3aec10d13f9 0x28fa44ec1b71176) (w 0x286c2ac841b0b66 0x1e3a2acc1270732 0x133a2d9c74d1556 0x1e3a179c2f3029e)))) (q (q (q (w 0x159210fc74d043e 0x2684014807f0b66 0x133e3a6876907ca 0x1da445dc9490005) (w 0x24c24a4c0870e9a 0x6d42e38a5f17ce 0x464387804d0b66 0x303c117821f01f6)) (q (w 0x38c06e803101ca 0x21c267874d0ed2 0x29444a4874f1212 0x28ca026c74d0f1e) (w 0xc94154421f8b2e 0x165e1fe8868899f 0x16ce1cb80891489 0x133a3a6c1c30e51))) (q (q (w 0x1f42267c2c70cb2 0xc419e474f8006 0x36006845e9293 0x150c4fec6e31755) (w 0x31426e86d10606 0x177c4ae86bd09ee 0x28fe13085870c0a 0x14ba4fec30313f9)) (q (w 0x1b4451f8543165a 0x1af44b780c509ba 0xeac30285df12ba 0x187418e82610b0e) (w 0xb645074a5f89ee 0x14bc112831d14be 0xeac4ae896f0dca 0x13dc30e82610b0e))))) (q (q (q (q (w 0x1fe41cd802885b3 0x13642a08859079a 0xf4226cca9f0cda 0xe042e8833d000e) (w 0x153c51d840b0602 0xb6c256883d09b2 0x1f943c1865505aa 0x222454f866d105e)) (q (w 0x256c36a895d0d7a 0x9842c383ab0a46 0x1f440af84f70c3a 0x79216ac6770cce) (w 0xb5414b8a3508ce 0x18744ae86bd0a56 0x1f4427b89fd0606 0x7043c181bd0212))) (q (q (w 0x24843fc41e5905e 0x11d40f283b506a6 0x118c0a8853f03ba 0x6dc51f830313fa) (w 0x1f943c182d9035e 0x9842c383ab105e 0x1f4442284f70c3a 0xacc01441e58446)) (q (w 0x19442789931122 0x20f40438219113e 0x69c0d481190262 0x24843fc88451676) (w 0x8664cd8151035e 0x1744007835b0679 0x1f943c182230212 0x85c09f87b9105e)))) (q (q (q (w 0x1fe40d38a290232 0xefc3dc81af1242 0xa5e4ae88ef0c0a 0x4a216ac1511675) (w 0x1c9c16a81af1102 0x266c3e8823f0142 0xc0607a879485ab 0x2a6c077807b0e91)) (q (w 0x86414b40ef8f2a 0x57c0a882d50602 0x90442281571336 0x1d1a0afc7d1047e) (w 0x3e459a4219846a 0x171c428423f816e 0x8642e4884e8483 0x3cc5858aa8852f))) (q (q (w 0x2c0216ac6050c8e 0x7bc08c832d02a2 0x7be3ce8259036e 0x1edc0f782d50f9d) (w 0x21240db89ff044e 0x1d1c079879d052e 0x21220f7c219109e 0x172442442198b8e)) (q (w 0x10844a2833a852f 0xb5620f841b05ee 0xd0a180c5c5109d 0x2d8c60582db0286) (w 0xcca1a1c95d12de 0x1e421a9c1ef01f6 0x13660f7838181f6 0x1f3c3b380f7166d))))))) (q (q (q (q (q (q (w 0x7bc12c826104e6 0x19de5ca87248a83 0x220656e879d06a6 0x251656e85410f29) (w 0x19da440c5411101 0x150456e879d09b2 0xd5c2fa818089b3 0x19de21a8889144e)) (q (w 0x3ec49587cf014a 0x20644a281b50e4a 0x1504440876709b2 0x1e7441587e30f02) (w 0x90426cc1ef15ba 0x2b744ff82419092 0xfb442745418f3a 0x61425b88818b8a))) (q (q (w 0x150426c88510fc6 0xe941a14945874a 0xd9c53e814512b2 0xd0e5958693036a) (w 0x3ec1a9892b12bd 0x9020f7c54103de 0x1e0442181fd0686 0x2b743ce882b0fc6)) (q (w 0x9060f787250a82 0x225c36489451815 0x21241b38b2b0d5a 0x1c9412084d10b8e) (w 0x2b7426c885103de 0x2f6c18041ef8f3a 0x1c9456e8367112e 0x7bc60d88490483)))) (q (q (q (w 0x21c11387b68687 0x7ba1a9c95f1312 0x1d1c12c8353075e 0x3e412043438686) (w 0xebc1a1884912be 0x712120c25903de 0x2d1a0e2c1ef00ba 0x7bc44b8a01069e)) (q (w 0x2024521807515ba 0x4a21a1c07b0112 0x20643928429161e 0x1fdc58c895501e2) (w 0x2244048a430686 0x1ec0e287470172 0x1e520e2cadd03de 0x2643db43438b4e))) (q (q (w 0x13660f783538452 0x1d1a2a0c35906ad 0x213c11a879d8752 0x26265688532928b) (w 0xcf24c9c40b10b1 0x18ec1ac899b8792 0x28a607680d6941f 0xea43a383f10601)) (q (w 0x1d9c2138851112e 0xc0656e86ad0852 0x134e2698ae30921 0x29fc2698ae310b5) (w 0x23e44f8883b15a2 0x25744778b2b0d92 0x1d1c1f2880907be 0x2b7444b884f07e2))))) (q (q (q (q (w 0x213c42181ef06a6 0x194c56b43538b8a 0x14b40de81c109f2 0x1fdc1cd898915a2) (w 0xf941f6880906a6 0x1f8c3c085c5109e 0xe9459586c91056 0x148c56e88970d5a)) (q (w 0x161a1a9c84308ea 0x134e181898b0402 0x1ab444b82db110e 0x27bc1da81410fc6) (w 0xd4c4288b2b0d92 0x1e044158add1086 0x42413287ce86a7 0x16ac12c817f075e))) (q (q (w 0x20ac3c081410a4e 0xd0c298414183de 0x214459586c915ba 0x5042c586ec84cb) (w 0xe9459586f504ca 0x2a142188353112e 0x20ac56e86ad0fc6 0x2fc34e414190a2)) (q (w 0x2643e7847302da 0x88c0fc87b702c6 0x13444ad88f3032e 0x60c05fc30303de) (w 0x50429685330b4e 0x1e0454288870c22 0x2cac364882b0fc6 0x20642918add0d5a)))) (q (q (q (w 0x50642883530602 0x12443fb88751075 0x1a94333846d060a 0x58c30980be82c7) (w 0x14b429985a70306 0xf8c16982db1012 0x1e0442884310282 0x1b2447c89f11056)) (q (w 0xf7c4ae88ef1656 0x148c56e86ad112e 0xc0440c835309a2 0x90453b8af6817f) (w 0x1714427868d1076 0x18fc56e882b0fc6 0x13442918b2b0d92 0x1ab41d288810b3e))) (q (q (w 0xd4c05f8add112e 0xa5a0a0c219017f 0xfc43ce40bf817e 0xd5c3b380bf109e) (w 0x2b7444b814110a2 0x13dc1d78842817f 0x1f8c4248a7d0186 0x96437a81ef1056)) (q (w 0x214458587cf0f2a 0xb5c56e8b2b0c7e 0x16242e480bf08a6 0x8a445d87b68283) (w 0x7140f78141109e 0x18fc4288b0b0f9e 0x210a0a0cadd1656 0xbdc37e8255167a)))))) (q (q (q (q (q (w 0x10842d38afb016e 0x50448589551032 0x9cc58587670f9e 0x2cac31f81ef10a2) (w 0x1e5412c895d0d7a 0x25ac3db414195ba 0x5042e2884f0452 0x17140a04163838a)) (q (w 0x1e540b1895f128a 0x264001414195ba 0x213c57b884f03de 0x1fdc5e7872482c7) (w 0xd3c0f7835906ce 0x58e2e28162838b 0x25520fcc04103dd 0x424542865307d2))) (q (q (w 0x8cc0dd836506c2 0x4c40014219845e 0x6bc0fc81ab15ee 0x213c10c872503de) (w 0x5040b188510b92 0x1f8c4158add017e 0x13644fe41f98f02 0x145c3db82230f9e)) (q (w 0x137c41d88430262 0x4645128151092a 0xd240d581a905ee 0x1fdc39282ab008a) (w 0xd9c294852b038a 0x21440fc884906b2 0x1e040a081af02c6 0x23e44f881ef1056)))) (q (q (q (w 0x2fc1a7895d0d7a 0x2c2c1658700817f 0x58e161836c8283 0x51e0a681470949) (w 0x69a0e2cb890671 0x7be28b816d144a 0x9520fcc04711fd 0xbdc0a8841d0766)) (q (w 0x86627b8a3b09ba 0x149c28585cd0d7d 0xcb4011800b0306 0x18144878aaf0346) (w 0x78c18d895d10ce 0x9ac4e3424188ce 0xa5e2b1858684cb 0xf8c22c89d310b1))) (q (q (w 0x19b41598a2107a6 0x2a2165c889153e 0xbf433a80a98be2 0x3b422a840d05f2) (w 0xad419e430186fe 0x115420688d9007a 0xc6e1f1845907c2 0xd0e21184251249)) (q (w 0xb2a1a9c31b17d1 0x11641e38137007a 0x19b454f867d06a6 0x264c22d42cb9112) (w 0xbec09189d286a7 0x24943008af5067e 0x219c1a9835506a2 0xdfc444895d11da))))) (q (q (q (q (w 0x4a2091c2b306f6 0xb9460a836d815a 0x19b4091437b81ca 0x1cb41bd872f1112) (w 0x1ce2091c73d0e6a 0x305409183af9366 0xb2c1d7412381ca 0x1cb4091837b0e5e)) (q (w 0x48e0728c150e7a 0xb2e07289b31829 0x29c53a82890d95 0x116a053c03b02b2) (w 0x253a144c42506a2 0x2e74057885d03e6 0x1cd43968197014e 0xdb439740a78e7a))) (q (q (w 0xf14144891d014e 0x1cf439682ad056a 0xdfc05f837901ca 0x115c00f8410814f) (w 0xa2617e8859067e 0xd4422c8a8d1491 0x1d2a156c85906aa 0x13d42b085b11386)) (q (w 0x102c3a18ac71466 0xa2415682f705f6 0x19b454f867d014e 0x181459588890d26) (w 0x305439e872d0e62 0x48c3a0837905ca 0xb2c39c837f017e 0x19f418d83ce814f)))) (q (q (q (w 0x1d4444866d153e 0x1cb44d980dd0e72 0x394094872f0e7a 0x305455c80a7015a) (w 0x19ea053c0e505ca 0x30540538737015a 0x2c433d40a785ca 0xb9460a80a70e76)) (q (w 0x29d412b8b9c8247 0x18544c6866f02a2 0x17243a28b79036e 0x17c20f82f71332) (w 0x297406e803100ba 0x1cc439e87350e5a 0x1cec05881290e5e 0x30540728ab9014e))) (q (q (w 0x48e091873705ca 0xc82144c943017d 0xab60ee8a0b145e 0x26ea15ac66f0679) (w 0x1dc3da42cb972e 0xe45f9431b8e8a 0xdb619a87b50e46 0x14f21bdc55f017d)) (q (w 0x1ba412143af8992 0x11942a3837a8767 0x1b5c32743c786f2 0x102e46f80be879f) (w 0x24e21b6c36d0fe9 0x2e412b841180ba 0x21142f1881a88a7 0x202c22989ea8923))))))))) (q (q (q (q (q (q (q (q (w 0x20f4032805d0802 0x23e436b8a37017e 0x260440d44a583aa 0x114c0328845094a) (w 0x16fc2d78852894b 0xacc40585a10842 0x2b4c5d98031067e 0x2f1417b84f5032a)) (q (w 0x1bd425289d70f32 0x1fe44448b2b0cda 0x28dc2398453107a 0x95c301825903ce) (w 0x95413d8ad2894b 0x2bcc2d6427b8d2a 0x954569825904f2 0x132613d88530d2a))) (q (q (w 0xcec18a82d10ca5 0xbdc1878569067e 0x65449e8973017e 0xb4400782be862b) (w 0xbec515833f0796 0x192418a88450922 0x80411285d30212 0xefc37a82170992)) (q (w 0x22243028b2b0cda 0x1fe43c1882f0fca 0x206c0ba848908a6 0x25d4018825703aa) (w 0x1ee408c827915e6 0x9540c881a70262 0xfba15fc4a515a6 0x212c1ae88890cda)))) (q (q (q (w 0x2edc5d08727062b 0x1a5422987f9057e 0xafe429816d094a 0x114c3fc8ba10629) (w 0x14f218ac16d094a 0x268c2e58445002a 0xc2c0d3849b00ca 0x25cc0c8819504f2)) (q (w 0x95c12a845315a6 0x129423782bf0d2a 0x56393831502da 0x2b4a0c8c04101c5) (w 0x5b434a8bb312ea 0x14440208014832b 0x5b434a827b15a6 0x2a6c3ca4015832a))) (q (q (w 0x95412c825700ba 0x542528873035e 0x2b7a00ac0b902da 0x21c48a84a5034a) (w 0x20f20cac0b903da 0xd74233884b1446 0x260440d849115ca 0x94c03281e7022e)) (q (w 0x2fc23a895d0d7a 0x1fe44228831066e 0x1da213dc16702a2 0x12441ab807b12fa) (w 0x214c1ad80f51332 0x3bc0e1884b0b8e 0x2e4018827b04b2 0x1c9c00a80470ff2))))) (q (q (q (q (w 0x3be0ca87b90082 0x6564c080650dd5 0x3bc0ca835b0921 0x11c3fc80b90062) (w 0x3be0208727002a 0x2fa13dca37017d 0x16d453442bf936a 0x49c2ad86f3066e)) (q (w 0x159422e431583e6 0x1abc37a8544867f 0x48a1aecb2b0c12 0x2ef43e643ef81e6) (w 0x114e3e987cb0f7e 0x28ca248c27515e1 0x5da264cae10b02 0x4fe09f81dd0446))) (q (q (w 0x2fa26cc7fd0fe9 0xe4c05f44f9927a 0x7ae0f580be8727 0x2fa285c57b017d) (w 0x156c05f452b8afe 0x15162ae80be8a5b 0x1612237c46f017d 0x7cc05f45478a7e)) (q (w 0x11d629f847483e7 0x2fa2adc577017d 0xe3405f418d831a 0xe461c880be871b) (w 0x2fa1ccc399017d 0x14fc0fa4397872e 0x15762bc80be83eb 0x11ca0f8c1f1017d)))) (q (q (q (w 0x286c05f44738a7e 0x15a657080be8abf 0x2fa2bbcaef017d 0x227c05f457990fa) (w 0x15fe37980be8af7 0x2fa2c0cac7017d 0xa6405f408f811e 0x93612680be8533)) (q (w 0x2fa1b4c369017d 0x215c05f458590ca 0x168629f8abc8b17 0x2fa2d8c53f0b79) (w 0x24ec05f4337866e 0x178e55080be8b7b 0x2fa2f8c53f15d5 0xf5405f44cd899a))) (q (q (w 0x184648380be87ab 0x2fa34ecb21017d 0xbd405f46af94f6 0xa0614080be85eb) (w 0x2fa284c509017d 0x135405f46bf9466 0xbc617880be89ab 0x2fa093c127017d)) (q (w 0x154405f41e983d2 0x1ba642e80be8aa3 0x82213fc27f017d 0x14fc17342098a7e) (w 0x1bb652580be85cf 0x2fa379cbd7017d 0x240405f4701929e 0x1cbe46480be8e4b)))))) (q (q (q (q (q (w 0x2fa39cc53f0fd1 0x24bc05f4747925a 0x1e064b080be8ecf 0x2fa3cec53f1811) (w 0x2cc05f47b797e2 0x183630680be8167 0x2fa3e7cb7d017d 0xbbc05f47e39826)) (q (w 0x16ce2d980be85df 0x4ba3f4c53f0ffd 0x307405f412f8a7e 0xe261c480be8fef) (w 0x2fa3feca19017d 0x156405f43f787ee 0x87e10f80be8ab3 0x2fa0f7c53f03dd))) (q (q (w 0x132405f4315862a 0x12ec0be88c6817f 0xb6c32986b50212 0x23f460585330646) (w 0x20bc3f2878312de 0x21fc3e6417d836e 0x20540ad893e8647 0x2cca264c7c3102e)) (q (w 0xe4c4c0453f815a 0xf742e281ee8727 0x8a40d780150b92 0x394595863f051a) (w 0x180c12c8089136e 0x5605c825700ca 0x89c42285970e85 0x95c03280150452)))) (q (q (q (w 0xaac43740158172 0xc44f583dd1446 0x24e4444866d0fe6 0x11d405c808901c6) (w 0x79c08b8983102a 0x540b6882502ce 0xf6404a80fe83df 0x94c04ac0670192)) (q (w 0x38c02089b703de 0x2102064c0b90112 0x8a435c88450b92 0x19412982590f2a) (w 0x39400a816d0192 0x2240718041136e 0xe5c04a40158172 0x26dc00a81f3066e))) (q (q (w 0x2e404480e30082 0x1fd46008816802b 0x13444528bb9076a 0x28343548728812b) (w 0xf7c2ce40c98ff6 0x22942d0889703df 0x8a407785c90b8a 0xe5c1c5806504a6)) (q (w 0x172445288968717 0x3ba1eec3df01ca 0xf641ee85978452 0x26dc07289390716) (w 0x2e404480e30082 0x222433680948717 0x8a407785c90b8a 0x1040188939072a))))) (q (q (q (q (w 0x12a405c808901c6 0xf642cd8596812b 0xe2c04a80b901c6 0x24200ac089002a) (w 0x91a00ac0151726 0x294215826b09ae 0xe2e05d89a6812b 0x117a1eec5d70cc9)) (q (w 0xdd434f442b869e 0xdd6498845d035e 0xaee4ae84670575 0x1f2226bc3e51035) (w 0xc822cbc7cb1122 0x177c0ed81930406 0x113c3b442038c0a 0x4c426484628b37))) (q (q (w 0x2f2429744c98232 0x2d543d145a18a62 0x16422ebc7cb0f92 0x3cc053459186c6) (w 0x19964d68954814f 0x1aa63e6863b0f7d 0x1d143ffc2270f69 0x202e0ee8afe9013)) (q (w 0x1ed2203c29d080d 0x10d413248158c76 0x4b40e5838484cb 0xe160a887548397) (w 0x1d5613085ff0d96 0x14ba40cc46f0a2d 0x1ecc27b8b2b0d92 0x109c356482b8f76)))) (q (q (q (w 0x50e0a18b229077 0x152a0afc15f0485 0x3b43b448438422 0x213e07687529093) (w 0x21463e88c191079 0x1f063e887c10cc9 0x1b7c35b83070ae9 0x88c11285fd0baa)) (q (w 0x42c0b38ba4860f 0x1da4052881a8aeb 0x215e08f81548d6f 0xa24093805d0c21) (w 0xaf61bf82bc8513 0x27320a5c14b022d 0x21764ad88f3050e 0x25e44528b330d59))) (q (q (w 0x1ab45e3895490cb 0x7fc40a87a690df 0x1bc115881a902b 0x84c190422b80ee) (w 0x1d241bf806f0ac6 0x21ce398873b0e96 0x256c594894b0601 0x109c1ac87891076)) (q (w 0x21f646284748603 0x33a43fc25d0c9d 0x2fec22740cf8902 0x1d943da8323089f) (w 0x2e0c35448818f9a 0x22ee23a88fe913f 0x21ba44fcb9d113d 0xdfc526486f92f2))))))) (q (q (q (q (q (q (w 0x7e60fc864c9193 0x51c48c80190591 0x11c02e805717b2 0xe8c37e81a70c82) (w 0x7e423a816d118a 0x118c2e285c70172 0x171434a86a68033 0x22cc37f46418172)) (q (w 0x171432081a50c9b 0x118c04c8019025a 0x180c0d284508033 0x207c41540998172) (w 0x2b2c2c1897909c6 0x27dc17b879504b2 0x6bc0e9867b00a2 0x38c03a853b01ca))) (q (q (w 0x2e44598bcd03ce 0x120c0a5814d0556 0x6ac25184a70952 0x1932028c475008e) (w 0xf7c500414b808e 0x74e348820d0b3a 0x186c38e81c316b9 0x1e540e980f904ea)) (q (w 0x172404c80e504b2 0x22220e9c0b9025a 0x1740e944e3970e 0x2e45e680e300ea) (w 0x52c24e82ab008e 0x3943ac405180a2 0x22d44598bcd0df6 0x120c176834f0552)))) (q (q (q (w 0x1442508793064a 0x1a52028c04708ea 0x14dc578814b8172 0x1440b689b91766) (w 0x1462458029008e 0x16720e9c16d1175 0xb242e5829f0a8e 0x2eec0a681471426)) (q (w 0x23fc05c869515e2 0x640d38051019e 0x51e00c805103a6 0x33c0a5c14b022d) (w 0x1440a3812d034a 0x53632681478032 0x74e23a805111fd 0x9d443280fb10dd))) (q (q (w 0x26042e480e50132 0x218405c805f01be 0x11d4282811703a6 0x52a04cc051019e) (w 0x33c04c816d1766 0x51c00c8051029a 0x4c443e8bca8133 0x6402881470132)) (q (w 0x15cc4f3401988c6 0x33e27b82ba8133 0x20940a5cbc508c5 0x2141e8892283a7) (w 0x8d410e873f00ea 0x24140898115021e 0xc418408591f2 0x1cfc42f875e853f))))) (q (q (q (q (w 0x8d44b6873e85db 0x43c2e488310d4e 0x259a192c113022a 0x1eba245c76700ca) (w 0x1224156849d8006 0x111c40889c70842 0x77424e42ad84c2 0x13ac41284670a96)) (q (w 0x23e436b82ad02a2 0x1214240848b0be2 0x43c49383250f8e 0x20c424481150226) (w 0xfb456742ad8b92 0x2144e381db07d2 0x7540d981b10a5a 0x121c240864b065a))) (q (q (w 0x9843ed877908ee 0x2b0c552882502b6 0xc943e3848508c6 0x454089810f124e) (w 0x128c08c85c91062 0xab441084a10556 0x1a9a042c4810906 0xab4410808511ba)) (q (w 0x43c24184810b92 0x1cfa042c1150226 0x28407987af0436 0x300c3ca875f03ba) (w 0x76e23186e10c96 0xa7a042c5c70109 0xa7e240848311ba 0x1d7c5b280b10251)))) (q (q (q (w 0x43c07280ed01ea 0x1a9a156c113022a 0x45408785c5053e 0x10840bd429f8226) (w 0x100411e8b28864b 0x108422080eb1022 0x1b5c08c85c10946 0x23e4196875f04b2)) (q (w 0x121c24086e103b6 0x43c0db84850906 0x2144148113022a 0x15211ec46302b6) (w 0xcb409087af0b8a 0x21441481b70912 0xce2200c46302b6 0xaac1ac893f11e2))) (q (q (w 0x128c25087ef0232 0x204420088210cb2 0x21441484830902 0x8f4400846302b6) (w 0x96422085c0847b 0x8f437081db0ebe 0x118c56181b7104a 0x12142438481053e)) (q (w 0x1f1c04288290226 0x25fc053423d8916 0x93c61280a10ebe 0x1de423b842706ba) (w 0x8f449382610fb6 0x45408781130f8e 0x238a14fc0851052 0x309219cc0e501e6)))))) (q (q (q (q (q (w 0x43c4938339027a 0x20a43e381150226 0x87209ec085047a 0x1cfc079875501b2) (w 0x18243d781d515ce 0x98409e80a10c5e 0x454087823d124e 0x21441487c70226)) (q (w 0x221a06cc29f1022 0x11dc27b84d314da 0x20a40e087db0ef2 0x15f43f7413d810a) (w 0x4f44128a47031e 0x309458584271022 0x19b43e382a50902 0x249c04288291112))) (q (q (w 0x454089810f047a 0x109c0b0835c827b 0x9840208bf51022 0x1cfc072823d124e) (w 0x2d94076875f01e6 0x364491813d01ea 0x1f1c595863f0d92 0x454089810f01d6)) (q (w 0x44c2408ac281b3 0x76c41280eb890a 0x20a406c8463036e 0x8f44938261010a) (w 0x1f1c0898115021e 0x2141be86d081b3 0x43c11e89270f8e 0x77424081150226)))) (q (q (q (w 0x120407588dd0f5e 0x3ae06c87c70906 0xab42c881ef08c1 0x120446e87af05b2) (w 0x1de42418477090e 0x222447680d90fb6 0x15ac21682971062 0x26421388110b0e)) (q (w 0x1f1c13080eb104a 0x8f449380851052 0x36608a8113021e 0x36423181b703b5) (w 0x21441480eb104a 0x43c11e892704c2 0x122c3e38113022a 0x3cc07682ec81b3))) (q (q (w 0x5406c40eb81b2 0x20c405a86a6827b 0xf7c3f7859d14d6 0x121c240895502f6) (w 0x44c08a810f0906 0x20a4595869301d6 0xd8c0a14161810a 0x11dc2d38c0b0a5e)) (q (w 0x27fc0db87db0ef2 0x118c59586c901d6 0x5840428829027a 0x50c2e088348287) (w 0x27fc12c81610842 0x121c075813d08c6 0x3ae0428829090a 0x1ebc23188dd0169))))) (q (q (q (q (w 0x20c4076822913fe 0x96413e85c50ebe 0x120c24384810b82 0x3640428829090a) (w 0xc0c33a8896816b 0x11dc3ca82010b22 0x248c41487db0ef2 0x249c218842d01d6)) (q (w 0x21408a8113021e 0x161c1568421016a 0x12142408bc5104a 0x204406c80851052) (w 0x108405a8927084e 0x4f608a8113021e 0x39407987910e7d 0x4f423189ff0287))) (q (q (w 0x109c40880851052 0x43c21080b5124e 0x14e209ec1150226 0x44c11f89a3005a) (w 0x1c2a016c0b7054a 0x964016416186ce 0x10d4408875f027a 0x108405a8927084e)) (q (w 0x43c08a811301b2 0xf7c2ce8b8a805b 0x3ac241848712aa 0xb408781150226) (w 0x4542e28b8a827b 0x63e0758113021e 0x23a09ec1430279 0x1e240c789270602)))) (q (q (q (w 0x11dc24384810fde 0x8e404288290fb6 0x44c075892301b2 0x2044016810f022a) (w 0x27fc0e940eb827a 0x2d449382730132 0x12043af844301da 0x43c24282a7054a)) (q (w 0x2144148113022a 0x2d609e802d01b2 0x1c7407a83670d59 0xb407580b514e2) (w 0xb6042882901b2 0x512042c9e30519 0x1c4c3d587510852 0x7fc3d440b58f6a))) (q (q (w 0x181a06cc8730456 0xb415440eb8616 0x44e01683fa821f 0x15a208ac02d122d) (w 0xb408b413d805a 0x50e0168a80822f 0x2bf20c7c02d087d 0xb43d041d3805a)) (q (w 0x7be01682e283b7 0x223a100c02d137d 0xb4449423d805a 0xa5e016888c847f) (w 0x184214fc02d13e9 0xb42f542a5805a 0xaa601682f0854f 0x7a2156c02d0761)))))))) (q (q (q (q (q (q (q (w 0xb437641e9805a 0xb8e016861a85b3 0x18b2176c02d1155 0xb45dd42f1805a) (w 0x13e016804e8603 0xbba19cc02d0919 0xb405f42ef805a 0xd76016838a817f)) (q (w 0x99a016c02d0511 0x28c32585cd04c6 0x46c08f880b03ba 0x1e541d58b0c8147) (w 0x118a131c5870132 0x1ef414a82911282 0x8a42e487e484cf 0xe2e11487e48513))) (q (q (w 0x1f621d5c14310e9 0x1f621d8c7e7145a 0xfee05084130176 0x1006130813f1615) (w 0x2d3414982951379 0xa4c1488b12887f 0x11de5ba83cc8887 0xa4c148856f0825)) (q (w 0x4845d384968827 0x12063ee8295051e 0x120e14a828f135d 0x28ec3f385c50715) (w 0xa54148895d0d7a 0xce2242c2890fc2 0x1f5405e86eb0056 0x1f9c221885b0fb2)))) (q (q (q (w 0x19f42a781d50b8a 0x222436b890f11de 0xa3c47c860512ba 0x1f8414982950522) (w 0x1f840db838b0512 0x1e2c24287df0512 0xe2e0bc86868057 0x13d427c816b022d)) (q (w 0x162c25484c70a5e 0xdf4196444388de 0x1c9455281190216 0x8a43f285c50886) (w 0x6dc1078b2b0d92 0x11bc14487e10f16 0x121401584810fbe 0x27544ae402b8f16))) (q (q (w 0x1f841bec291051e 0x10fc3de44438512 0xa3c407443f8056 0x11bc07e44858526) (w 0x171407e83b0890f 0x27c424187dd08de 0x1e2c149829111f2 0x1f7c21f84430faa)) (q (w 0x232a1d8c02b04ce 0x2ebc100448388de 0x1f5c24184808403 0x1f7c1d887e5090a) (w 0x83c133843f16ea 0x110c3ea802b0f16 0x19f404484128057 0x11c53287d91112))))) (q (q (q (q (w 0x85424b42678056 0xa3c47c84e313e2 0x1f5c3ee8293052a 0xdf43ea421584ce) (w 0x85614487e1042a 0x1a7428a878d022d 0x99e237881902da 0x24e402f805d0e01)) (q (w 0x1d41fd893886fb 0xac14982911222 0xec6444867d153e 0x8541d8808903b5) (w 0x1f52015c02b008e 0xa44147802b10b6 0x222433682890fc2 0x76e237802c8057))) (q (q (w 0x856149828f08ed 0x1d4144c1f10439 0x1e94149828f09c6 0x25f2147c7d70056) (w 0x7340d542918102 0x1e9404682888763 0x2dea147c28f0056 0x7541478293052a)) (q (w 0x1cd4040828f843a 0xac3d2821507ce 0x1f5c046828e842b 0xae01587a5042a) (w 0x7a210ac12d0761 0x3e4070428f8922 0xa5609587cc8527 0xec64628bb30269)))) (q (q (q (w 0x2ecc4ba8695022d 0x81442643fb82da 0x1a4c230890b12aa 0xd9c5df42059656) (w 0x1a4c10288db16fe 0x22c0ce42059656 0x2e7c2ca419d9196 0xbba209c087015a)) (q (w 0x10fe23787fd149e 0x110e08782ef1351 0x45a23bc39707b1 0x171c4ed8ac3025a) (w 0xa742e389da8903 0x23b4214833e8907 0x164c1e086ef0d86 0x16d4068804d17c6))) (q (q (w 0x130c0a7809701ca 0x1c942548483022e 0x7ac02b85610902 0x1f3c26a837b0d7e) (w 0x101c1ef8127072e 0xcac19385c508ee 0x35428985810612 0x15dc21f8443053a)) (q (w 0xe2409e409788de 0x87a068c46f072e 0x25c0688477072e 0x2cac31f8c04812f) (w 0x1ec41ac88b681a3 0x5f2093c1b70f72 0x2f8c1ac817b074a 0x7f40938229044a)))))) (q (q (q (q (q (w 0x34444488ed12ba 0xac57a4127968a 0x49e0938be0829f 0x2fe05f852b0d7d) (w 0x4040838b410ef5 0x87e5af880282fb 0x1d64431835b177d 0xcae1f38460864f)) (q (w 0xcfe21a826b11c1 0x73429e85c70a3d 0x229409b43898216 0xff41cd43978fea) (w 0x5ac30143c190ea 0x278c0cf440784f2 0x1a8221fc46309b2 0x22415244438256))) (q (q (w 0x284442642a58176 0xc6c5bf8b108903 0xc6e15288070176 0xdec37981d51845) (w 0x118c5ac81e308ca 0x1f345cb89391082 0x120c5e988a48907 0x107c17b807b0d5a)) (q (w 0x2ec18d841b0842 0x15cc2d6431b8732 0x156c24044838ac2 0x2ec20d84210ac2) (w 0x170c2a244818732 0xe644ad891f0902 0xc6c07287cd0176 0x120616e83228637)))) (q (q (q (w 0x7c42a282610905 0x2f7a241c84d0732 0x1f3218dc7b50636 0x2e344aa44838906) (w 0x1084241840b090b 0x7c405d82a90836 0xc6c17483990636 0x7cc51c837a8553)) (q (w 0x2ec1cc841f0552 0x62c43d874685d3 0x1bac1b485cb041a 0x43c16185830d42) (w 0x27e420d85450776 0xdec17484711302 0x2ec15481f30732 0xc445282d48553))) (q (q (w 0x2e1407180e501f6 0x1fd4032805d0176 0xc416a87f485d3 0x26c07280e3114a) (w 0x17402b8a570176 0xaa40fa810d00ca 0x17405d8bd285ab 0x279444a87648637)) (q (w 0xc6c391809b01ee 0xb542318b2b0c7e 0x15c17481f5021a 0x15e15487cd00ba) (w 0x108404dcb7f09e5 0x2ec59586930836 0x7d602b87f500ca 0x27aa16ac23f09b5))))) (q (q (q (q (w 0x7d405d823f847e 0x106a0fac06500ba 0x2ec02e89f9053e 0x24e423142e980ca) (w 0x1204130884c8637 0x21043e6864b06d3 0x2e5c02e81d50636 0x7d603280bb03ea)) (q (w 0x215a205c0bb0821 0x8940cf81a10446 0x24cc018804313ca 0xac4ae88fd104e) (w 0x2e5c420840b08c6 0x7d40f687b500ba 0x1672205c0bb00ca 0x212c24d8445076e))) (q (q (w 0x1ed44548229034e 0x101c0a343b788e6 0x1bf428b8473076e 0xede4fc819707f6) (w 0x21411384b901b9 0x1ed405d860304b2 0xaa41db8b2b0c7e 0x2a6c4c081ed1346)) (q (w 0x1940fa840b05d2 0x26a1dbc0bb00ba 0x23f421f80dd01f6 0x5b4444895d11da) (w 0x108402e83b702a2 0x102c4c087f51346 0xba40fa80bb00ca 0x37407d8b7e876f)))) (q (q (q (w 0x108402e87750596 0x2ec03289811346 0xb2c2dd86fc8597 0x26044d183b705ba) (w 0x7d405d80650816 0x11c0f741f585d2 0x2104350870305ee 0xaa441c84731106)) (q (w 0xba605d825702a2 0x65c12b81670031 0xede0fa82a90176 0xf7c5c684990b39) (w 0xaac14b83cd147a 0x1a84072842b068e 0x10842d8804701ba 0xde402f838f00ca))) (q (q (w 0x107c20e88eb03de 0x2a7c40382a90176 0x24e4363429791da 0x16c4543441180be) (w 0x268c15483b71272 0x2ec14b830d0822 0xedc20586a0876f 0xa5e05d8297061a)) (q (w 0x28741b785350855 0x177c553436f8586 0x213436d84ef04d6 0x4542a787650652) (w 0xdbc23282a7021e 0x108415487cd01fa 0x2ec20a838f06f2 0x137c2d1884c822b))))))) (q (q (q (w 0x25ec3b280270882 0x5fc08d811f0146 0x1b54458898f0a9e 0xc8410188fd0d7a) (w 0x202c325895d12b6 0xc408a884116b2 0x1dfc1bc841503de 0x1f340ee80bb104e)) (q (w 0x28e01584630552 0xaa45cb84750265 0x5fe05d841f068a 0x1f34101c1ed0885) (w 0x5fc2538119131e 0x107c2318031068a 0x257447e84751082 0x5fe15480bb172e))) (q (q (w 0x2f9c25885430b59 0x108421c843b109a 0x278c00e42a78f9a 0xa9c087804f0272) (w 0x78c37a88fd11e6 0x2d64595895d12b6 0x106c4fc846302fe 0x11d4420841f05ee)) (w 0x2ec5cb82030552 0x2d644a68462803b 0x210441c846703c6 0x4e615480bb172e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1842008533760032774),(1,15436537977),(2,24846642993039092099235815724867576661325478240270),(6,4169432585602509176864),(8,59485062437019639940397353020015870024),(9,136354878382234),(10,14429937839),(12,8523359635189950996526),(14,594281042403685050804686143600),(20,1753174),(21,67),(22,124259512541298),(27,12322888955985366491143),(38,1277980),(39,8523382166934332252302),(40,623991603162053214870634332275),(41,62871780364736984255660168),(42,136355549855927),(43,72543629778625825099423856),(45,129207314800791),(52,7159938205905548295119050396401693),(53,8043708243432174190624),(54,7859114700806605160584),(55,517963990832963606),(56,73752592536779443454320793),(66,11806997166751857737760),(71,16376414322),(72,1490998),(73,977394930338185369),(74,940939013525403961419945697309),(75,1058472920454709362),(76,563012083009683516),(77,106394327527096638616862799),(81,479157454150338758169992649736500382924855),(83,10201292833),(84,1842004135311007754),(89,139100771557490),(90,871582331249684748320582844448),(95,9150643533480057020530),(97,517249969341432039186687935647780430217282),(98,11585118260682304167978),(99,747788327911460538984306098190),(100,827020117203327869744820748302),(103,4612203994514123972650),(104,9150666024530091565088),(105,129206173646957),(106,129207784546474),(107,50033148035101),(108,623996741244247920398138277975),(115,85772108693537),(116,32438747373585),(117,129207382008013),(119,1116995523670302840),(120,48383813427217),(126,8670987648569691291822),(132,14905419600110310195234),(135,14228750536),(137,119311441690777),(138,3925257865064391933871252396246839280601530418),(139,12081004712),(142,13208413748962376736809),(145,10200817688),(147,74962256289203565623631904),(148,96218006110353),(149,1080966727188471920),(151,8375664083211111284851),(153,1040455772025569454),(155,12322888959833724805134),(156,4868347823490909365433088961544266),(157,50180425894264476946820393908281098274),(158,76171477279255118197964914),(159,6368961373795883989433495669055534),(160,37782289503677388087885850),(161,136903762043084),(162,1585329197415661585),(163,571992982581065577734001811502),(165,1062978719843835950),(166,5030609574688195362243500925935662),(167,1751943688910815247),(170,264949393987766175309473579014),(174,837748151007264784),(175,6369290704535133238451958136061979),(176,202317723697169),(177,1085494517682487497),(178,747805852612901954708832616486),(184,15503646889),(187,52174349017582079009859655311515041832),(189,1585329197416046624),(190,1612415116274950179),(191,594281042403685050804081909872),(192,3166841946426044148030950735705782375495737370),(195,11031603344631304355874),(196,129206173704365),(198,1139545409791606890),(199,121510733349021),(200,96217603424401),(201,11585037196439035723823),(202,8634062628076712706202),(206,8523413695980551921838),(220,1585329197147611168),(226,481935193277063238),(229,127005338443921),(231,1085463728604979342),(233,136903761952921),(235,13577312602188029493265),(237,1058472920723677298),(239,96768432914478),(240,132503365976118),(241,58830449360938),(242,74962034730071763123576887),(244,6936818041063652671602),(245,12148170866),(247,986402131404865678),(248,12282388594),(249,12550824050),(250,1099010265172041840),(252,74962256293718162515812518),(255,12214255649),(256,76473229046743719797670030),(257,8855491100510008852592),(258,5111761497233430989453810918416416),(259,103916131229846),(260,75264192533156596651573363),(266,1085494515534733454),(268,7708211984171665776226566818062434),(269,100615851294873),(271,1035945572240769113),(272,116010759012502),(277,74961444114485487694438425),(286,1139531116342476954),(287,8080642293667214868630),(288,168799163856272483142405535100312119197730),(292,32438948806682),(294,120410080764018),(295,34155844162791870029905949),(296,156547503123609431374476603121202731696160),(305,2535598340524442599377111775199264),(306,563016481592795165),(307,8855495628299160641650),(308,14020088509751536082989),(317,102815746965618),(319,14765744242),(320,1058472919582457970),(324,12282151026),(327,562081301574764766021884788850),(328,120408805449881),(329,86321730297998),(330,1080964527627829306),(331,1062225097779415321647775178864),(332,118761685704818),(333,14020088505352482938909),(335,995413729243398294),(336,128657558978720),(338,14698602610),(340,131956093108336),(342,8670956116774760267930),(346,1945599024791339022),(347,8855432564711244300430),(349,517973337956999210),(350,6937391256114866212516770131591240),(351,1035946125620854898),(357,4868320587298740148520323594289264),(358,70730646931632093518160014),(359,12987070839973459787793),(362,66196621669721826150006934),(364,1121520563573293170),(366,1139531116342124698),(367,1657393389933256721),(368,1504253408134668358),(369,103916399558813),(370,10201727009),(371,75264487744112170787610739),(372,623994323835497212336433152112),(373,12618090910408166268998),(374,116562259992721),(375,1058472920589369458),(376,1067469673812541582),(377,136355549880457),(378,16375799922),(384,132503232192687),(385,15089945614031377539106),(386,827043686533867342118183862342),(387,4126125166683064173642484422404038145540980770),(393,8634112174271495790767),(394,136354609979506),(395,12175256457150223441930),(397,113809789468718),(400,63779392602162),(401,1080966175620202557),(402,1585388572453232672),(403,5111697120722470868523078063349792),(405,1585314902959194137),(406,26391433527334),(407,129206643695786),(409,10738704537),(411,103366643630194),(412,1058466322848104590),(413,1504246261309063182),(414,1504246261309030414),(415,37783396492985339039973405),(417,14315123812294747291714),(425,871610736320549318882520326214),(427,68724845707293),(430,127008291610774),(436,594277415294076698057509412923),(437,11806479189566281744401),(438,39881505337842623694847602782835703855),(442,433321934011076674869470167066),(445,124258908258418),(446,8671010159968610631794),(448,14698094737),(449,972895730301067417),(450,78072909275179),(452,72846414752957380297089193),(453,2150183024433192946639856491315210),(454,120410819158130),(456,14295916658),(457,8634062633025789968498),(459,827016489392518039677338050574),(460,14698569842),(461,9150666051479267893455),(462,136351723749409),(465,1058448728716075162),(468,1286297),(469,1121523315238363340),(470,14698569870),(471,8892393607402762928297),(472,8671005645374336917646),(473,427411269541433626037819477481425268195334),(474,563012083009781840),(476,463901001343385614),(479,3547447),(480,8855477611153751400601),(483,97863179329587),(486,1540279456911474758),(487,4694475664285441633123424192337446827991564322),(488,1540279456911376406),(489,1540278906820018198),(490,1121511768487010418),(494,37782326473739374294351901),(501,15052993573043099418649),(503,1245217),(505,2434136767347830231678982132613144),(507,968391028141899890),(508,136903627759817),(509,1058448728514576526),(512,53175488817531951890484527190117826592),(513,136354006221005),(514,119311374590104),(515,129205167038621),(517,1080984320985161840),(518,1558296054712647754),(519,12765664863547799822362),(521,113261980008605),(524,15791237168294584082458),(539,2515266406971510306941989988876316),(542,486447589735653418),(547,68727262109756),(548,871585959134056323021737222176),(549,1585333594590093344),(550,827014676889565655717609332750),(551,284753715123569972545816076314),(552,103366643630222),(553,76171182126832593576345648),(557,193520221225040),(558,193520221224992),(559,193520221159456),(560,193519952724000),(561,1425454),(564,194620672491619),(565,194621209362531),(566,194621209395299),(567,129208120270962),(568,15705358563),(569,15436898419),(570,15705333875),(571,118761685434482),(578,9150666042125767639072),(579,71032915284523648158122098),(583,6174736409),(594,74961887160650264221007992),(600,94909974701381909530165295),(601,12282232986),(602,1139531114798792861),(603,307042076882487431396084695084),(605,13282196222757367775272),(606,891425031574052344718489354278),(607,10470228001),(612,6125881982252345275668867631603802),(613,8855486620552029077654),(614,1139534962686836850),(615,69823399137573463825432678),(617,1012672735236750122826550542370),(619,1117012560395837527),(621,1035948325248549047),(625,47834259308566),(630,8670987641972487217325),(632,1062978719843696715),(636,1062978720179241074),(637,579393721486876025016562384936),(638,136351924568119),(642,1121523315976298665),(643,277331515939561726010775109666),(644,9187537021625127215218),(645,136905640812658),(646,1012735900393213761054998544407),(647,1085496717511073962),(648,76170997623352613364146330),(652,846853145309220565352855535686),(653,1080994218401956027),(654,7383589410300383433029353218596896),(656,1135039063399170220),(658,563012083009732650),(662,134155586650226),(671,10403053601),(672,563012081130143773),(674,134154512908402),(675,1135041810500321395),(678,747786511497275891038583717902),(680,14497276018),(681,1085496717980688557),(682,136355885244595),(683,27808651491857247890653213),(684,136354610241650),(686,136905641074802),(687,1017933926604423282),(690,115458788237401),(694,1310735),(696,13724918087124272185396),(698,8486344547104082747565),(700,1058473471284658290),(701,1499250),(703,124259109585010),(705,120409141239986),(706,120960977182834),(707,563013732679901244),(709,1121520564580032626),(712,279804675123404140096965189666),(715,70730646787462470421659686),(716,100616052613262),(717,104581233684353502224728123),(720,7464223873909382567507512227364898),(722,118209245290641),(724,517249969260297448407461202620828797698114),(728,134705007009907),(729,127008023109746),(734,1139547610090455154),(742,1751936541212622854),(743,13651153631026661179442),(744,1823994135250550790),(745,14315123789751604543522),(746,15089887040847405711394),(747,7261682063565781206096727329161263),(748,3449143),(749,9150422813659686715424),(750,2842939),(751,3547451),(752,9298140883638609731611),(753,71032952232058840738758770),(754,3186959),(755,3514641),(756,14315123789751940145186),(758,3186971),(759,3318043),(762,3514653),(763,14905419600110645796898),(764,14499591230488700059682),(765,14647165183078376472610),(766,14794739135668052885538),(767,68723436552224),(768,3187043),(770,432),(771,14765744330),(772,32989308665882),(773,3186987),(774,990912329042026610),(775,262473513392659557448776220682),(777,3350827),(778,1504264403250921486),(779,139102919409821),(780,1657386792527921199),(782,68726725247035),(783,2271877479334687806636249575604240),(784,85216178167858),(785,127005875363993),(786,136901412487222),(787,3383607),(789,9297983258203421376633),(791,517946946456313882),(792,3350841),(793,11843327642267988451354),(794,563012079788089376),(795,120409141239978),(796,113259361976353),(797,62128313196576),(798,108807751488355204078362664),(801,108211921663782136115421222),(802,176477790928928),(803,3547457),(804,3187015),(805,481918149437308975),(807,4125806661722910743014263376384913609589063714),(808,3318091),(809,14942313105852063088706),(810,15052993570294320398402),(811,119856431841313),(813,960732748074450555184060088354),(814,1058470170803519662),(815,3948067152569081397327),(816,1121523315976560841),(817,2211005499581924213504224828604426),(818,8043618171435868438560),(820,100953275899619970961244239),(821,9297996732713990045728),(822,3514703),(824,3187027),(825,4169432583403485921312),(826,15052993573043837698114),(827,2535548808413805732673688350990362),(828,175933739204640),(829,113809990828177),(830,3514715),(831,13577366650333239771215),(832,128653061865505),(833,100954604024655382099607599),(834,623994324019996184319509495980),(836,1058459725644292241),(837,1085496717980852429),(838,4103505916690493054526937070523963172245274690),(839,9298240006267967594698),(840,9298001285247925452954),(842,102816485294234),(845,68725382709277),(848,1053945129088696474),(849,411078048925814595148352666896638757109794),(852,8855364999164310536224),(853,131951798124637),(854,6174670880),(855,124259512311922),(856,10335035415),(859,9150566931048664883227),(860,1053921485226065969),(861,3416427),(862,3481963),(865,1080983771161509969),(869,32989308600346),(870,136904768684149),(871,12322934004626561294410),(872,68723436568618),(873,1589833896957722674),(874,3416435),(875,3449203),(876,9150666037730405482528),(878,1085496717980950733),(880,3959816221),(882,563012083009585200),(884,1053945128820097138),(885,120409074057386),(888,12322888959833657188366),(891,4612167936026800947247),(892,129207382008015),(894,1058449279075868826),(895,16644489368),(897,517972787932512298),(898,119857237147681),(899,131951865233441),(900,4243215057748501389391),(904,1085463729074946190),(908,12282355881),(914,1058473471284396146),(919,12550856818),(924,7505070978810781986970028349177906),(934,1134986279256989745),(935,1117019163908825146),(942,131953543487632),(950,14698094734),(954,1080977170736316504),(955,8486186877130685997079),(960,1121520566325100658),(963,1053944579131490446),(967,136351656935452),(968,14698152089),(970,4026925088),(971,8670987648019868508330),(972,8670987648019868377263),(973,8597218666330316988586),(974,7505085835300621971024521898885170),(975,1135020366264647741),(987,139104932290674),(992,74961444560395731504414752),(1009,129208119681138),(1012,1666451723256750181),(1019,1058448728514576498),(1022,986407080079573106),(1023,131953610063897),(1026,500915584819723041118006952914951292125218),(1028,131953610391664),(1029,4243233054552609906714),(1034,1080977172481114166),(1039,119856968712247),(1046,8486322008206566809616),(1053,68725584298016),(1057,13651113095330338889767),(1060,136349911810081),(1063,102265050841121),(1064,6125901788082387373775800200724527),(1066,4237311745521495003116912528502992824145666082),(1068,1504246261309063238),(1069,1504264403250921542),(1070,517946396431884314),(1071,118210050629785),(1073,9298086840444423700512),(1075,3481959),(1076,118761685926041),(1077,1117019161626460249),(1078,1950091627960090650),(1080,62126433763345),(1082,127008090284239),(1083,896344759624742151614636867626),(1084,6369300612288459218998474782474287),(1085,1121523314097250473),(1087,33798608172834084806772845579677294219875745857570),(1088,4868238873582895757801763518431258),(1089,9298240006267967594703),(1090,1135043460169924701),(1091,15053106169082238533698),(1092,428),(1093,414381198463688733),(1096,517972787932479526),(1098,1441184319573041169),(1099,5906235424),(1100,113259898847287),(1101,13355924648406880313355),(1102,544997682687893536),(1103,8855401038963023216698),(1104,297140974714950986839901093940),(1105,12282380441),(1106,131955220938833),(1107,76170997447705630625464474),(1110,113261912719438),(1111,1630427866859126826),(1112,11142315338119512449038),(1113,12550611086),(1114,8634058125027579388046),(1116,8855473083357954695207),(1117,8634116675671562698867),(1118,14765744338),(1119,1035945575932575886),(1120,15200662114419358433312),(1121,2515288693821595256373964144181282),(1123,11142297321521979711530),(1124,12618090910408098897945),(1125,8523413693780991590574),(1126,1080983767806247005),(1127,126456051998822),(1128,391856603189739542),(1129,1035927981598785678),(1130,1035941725963935914),(1131,118209782169742),(1133,106394770266968804477763616),(1136,37783396492987540009615392),(1138,12282282144),(1139,126458267287735),(1140,113811198836890),(1141,120410080772283),(1142,3514721),(1143,3481935),(1145,3416379),(1146,14698152078),(1147,1040449725382910154),(1148,420),(1149,1139531116141191322),(1150,3481903),(1151,1040455773099507878),(1153,139100771688618),(1154,3449175),(1156,1499291),(1157,68725584363552),(1158,463901001410535438),(1159,3547439),(1161,16617155297192223428673112734328700945),(1165,1117010367546597430),(1168,113811266068650),(1170,14315123807345938333762),(1172,10738679961),(1173,12550668441),(1177,120409073827982),(1178,1139539913509036205),(1179,1121516718168154262),(1180,113811198787734),(1183,1360149213027319846),(1187,411077715929231053555777641852316439298054),(1188,1504280895992488006),(1192,1085494517078286505),(1193,1040432130981970062),(1194,6174736416),(1195,138548934582331),(1196,1585329197147226129),(1197,416),(1198,424),(1201,1135035759427665981),(1202,454634856505781752285016908601761049657410),(1204,139100771729565),(1207,3481969),(1208,136354072313911),(1209,129206173802669),(1211,63779392733266),(1212,138553096110173),(1213,3652689537967054733318),(1214,120407060586646),(1215,118208037339289),(1216,1053962723422486682),(1218,103366643867802),(1219,8486484158686758821927),(1221,15089999657227509891106),(1223,11142315338119445266446),(1224,136355146186807),(1226,6973639401789924311054),(1227,9298145413631751454874),(1228,16644243511),(1229,100948589850123809736286222),(1230,1135037413930401981),(1231,8855139785649448001595),(1232,1116978479696125980),(1233,120960977617083),(1234,1117012564556595289),(1237,14020088512500852293692),(1239,13208332681418425950255),(1240,1058466322848465038),(1241,14429716637),(1248,14698561738),(1250,1085496717980590253),(1251,563016481593065532),(1252,103915594293390),(1253,96218677321870),(1254,11585073225236054728730),(1255,13355960682153647882282),(1256,8634112154473641828406),(1257,2028466291749516073564784185065478),(1259,1058470170803527855),(1260,108202661326189092844003375),(1262,255041945181199821217651351566),(1263,106394622638973023098208288),(1264,136349844701274),(1265,131953073455153),(1266,131951059410991),(1268,871585959134110393705593700384),(1269,1035946125889749142),(1270,972895730905194646),(1271,13577366650333239574576),(1272,3449191),(1273,842269349196734606),(1275,114363102478511),(1276,120410617782426),(1277,14698070158),(1278,20771621605576233810990787261303758882),(1279,62126433886240),(1281,113813011087535),(1282,136353804386393),(1283,1499296),(1284,563013732679901276),(1285,517946396431958042),(1286,9298212975317508284491),(1287,100949475293838794884833294),(1290,6937153602761000305435512970862614),(1291,963883580156223566),(1295,12282150963),(1297,1085494518957334697),(1299,68725382578205),(1300,6107562013),(1301,481935743771099215),(1302,68725584314442),(1304,127007620407462),(1306,1630361895557636173),(1312,1053959970750283865),(1314,1040449725517127830),(1318,1540278906819895321),(1320,1532087),(1321,114363102445713),(1322,12550840477),(1323,96217536315537),(1324,113809722359953),(1325,31133086873890274567962641),(1326,120407261945998),(1328,12282183822),(1329,1080977172481056822),(1331,120407060521102),(1334,1657386792527913033),(1335,15503646766),(1337,1657386792527716399),(1339,11806956639300933353504),(1340,1585335794150318160),(1342,1855545174051389472),(1343,1657386792527921231),(1345,1085494518957400233),(1346,14942425704639981224002),(1347,103366643630231),(1348,1585317101915709472),(1349,102814874517649),(1351,16617236431784211581225751566692401181),(1352,36271648864101102147436578),(1353,65289373713508319360090256),(1354,2535581007851665260734022372622370),(1355,9150666051479267508390),(1356,1585333595462623264),(1357,10335993889),(1358,120410617364573),(1359,3514711),(1361,136351656837136),(1362,8560329705972183711912),(1365,1728695),(1366,15975704609030874193934),(1368,1135020365459718225),(1369,1116981226327212048),(1370,1121523315976511686),(1371,353),(1372,12282232989),(1373,66526628208720),(1375,96723215973965194959642656),(1376,100616052621465),(1377,8707921672960638042284),(1378,9298240006267967209642),(1380,1135026962529230864),(1381,1135039057962598461),(1382,15052993575241854238749),(1386,1121523315976626377),(1388,13893034159),(1389,118761685827735),(1394,13355924648408021327914),(1396,8670987641972487307438),(1398,1135033560404377661),(1404,9150404784419448447030),(1407,481917599077490714),(1409,136351925338170),(1410,10738679823),(1411,14429905074),(1412,11806479219253095694365),(1413,1441220604195110944),(1416,8080367507011749019670),(1418,127008022913199),(1419,1139513522210095258),(1420,1053962723153895575),(1421,206716307021912),(1422,1040455772025577647),(1423,9150620988537844391975),(1425,309515236398254127625273671714),(1426,9297978718315480530976),(1427,1441214007192444960),(1428,517964540790104090),(1429,413),(1431,1080977721432080433),(1432,8855274888140710928435),(1433,10470162465),(1434,103366643679386),(1435,103366643679389),(1436,8855473046524315656291),(1439,1116971880478548015),(1441,8855491110951476633678),(1442,136353267761230),(1444,103367400792108542871592982),(1445,111829881506892948957519927),(1447,594245071879327059109264850984),(1448,1135035763588415581),(1449,122407096840672632358789126),(1451,9150639005135377129515),(1452,8855491099955487432747),(1453,131951596797985),(1455,1035911484024758359),(1456,1116994972370542650),(1457,62129386946608),(1459,1135043455740772441),(1460,1135043456009175133),(1461,1135020366264770638),(1462,1040450275608486038),(1463,1135039057962598493),(1464,8043708236831480209423),(1465,1135024764043100249),(1467,9298212957725321977899),(1471,1080981568514555993),(1473,963872585039945786),(1474,14698340512),(1476,335),(1478,1117024663345430617),(1479,1117010367815032890),(1480,1117012562409136157),(1481,14429937847),(1483,1058466323049865370),(1484,12322934004626561294350),(1485,1585335794418778144),(1486,102264782405665),(1487,12282208401),(1489,12550611089),(1492,932345738918305937),(1494,1053962723153895598),(1496,139100771582109),(1498,9298104854843604205600),(1502,563012083009577008),(1504,13577366650333239574575),(1505,1135039055814598703),(1509,8523413693231168676015),(1510,13892968608),(1512,1139531116678127770),(1514,8855491099951259574315),(1518,136351925583930),(1519,136355548889143),(1520,136355549462640),(1521,9150666037728257966112),(1522,1135026966689980494),(1523,138550948626493),(1524,12618036865563303231567),(1525,846820506821127387566534443087),(1526,1080966170586767418),(1527,55497419007054343473973257905663180870),(1530,120407060586638),(1531,1080959577744703520),(1532,1010265462141132818458998226976),(1534,38219483505848382429570116017480400910),(1535,136355146809450),(1537,481918149437284378),(1539,1657386792527716369),(1542,136349106503713),(1544,3800385095994014294027),(1547,8634112156672665083962),(1548,91277847448039477437923375),(1549,11745304721),(1551,120406188081185),(1552,414379548256632861),(1553,9298239938636793921578),(1554,563012082002780192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c7409883450f0d 0xbdc1018139003a 0x2ec5cb8475083e 0x267c426401d8552) (w 0x2aea09cc23d031e 0x19841a5884b069e 0x10840bf81390586 0x201c3e680bb0836)) (q (w 0x17044264139833a 0xbdc26f84f50b46 0x28c190841d0ac2 0x1a4c35e813906f2) (w 0x192c595895d04b2 0x2ec420847516b2 0x118c15487cd03ba 0x45423286d28147))) (q (q (w 0x1be45cb80fd06f2 0x1f340ee80bb0146 0x2ec49c40a38552 0x9645fb811580be) (w 0x24ca09cc0650b06 0x4e20bfc05f0086 0x17c05d817f1536 0x28c48688388273)) (q (w 0x5fe09c811508c6 0x1ed20cec0310759 0x17c4f2817f043a 0x67408a846300ca) (w 0x676018898e82ff 0x7740518b390a9d 0x256c36a8aab0f6a 0x1f3408a83791082)))) (q (q (q (w 0xce2051c2a90272 0x2ec0bf80a30086 0x308a08ac01d0147 0xc8c05d80a305ba) (w 0x4543da81dd0c96 0x2104154846316b2 0x1f3405d80a3172e 0x54433c81a8822b)) (q (w 0x18fc1b480e50486 0x85c314862711e6 0x11c03a87870232 0x28c5cb88e91272) (w 0x1f340ee81150176 0x743da41158552 0xa7a00ec0a3022a 0x144174407f80fe))) (q (q (w 0x89c3a285bb00fe 0xaa412982570316 0x80c3da89a313f2 0x7405d80a3172e) (w 0x7d435040518816 0x54431b807f8b62 0x210414b88390e06 0x7420f82f71346)) (q (w 0x28c5cb80511112 0x268a08ac2a90176 0x2e5c154805100fe 0x95405180bb003a) (w 0x20e423381e302a2 0xbdc02881151196 0x11d400e8203083e 0x2ec0518b971082))))) (q (q (q (q (w 0x1104165401d8552 0xaa44d183bb0a8e 0x79c0fa8065003a 0x19402e823e80a3) (w 0x14437e898080ff 0x2ec00e806500fe 0x1ca028c0bb04a6 0xef406680491746)) (q (w 0x268c03389330416 0x1ce113874480cf 0x1fe043807b1011 0x2ec00e805100ce) (w 0xe8c4c04067832e 0x2ec00e806708c6 0x1d145bf80f080cf 0x2a2c4be80a38e46))) (q (q (w 0x51c1cb8838819b 0x201c1548049032e 0x74444866d072a 0x62c03383ad0062) (w 0x2d3a08ac0510dd6 0x6c411682d10462 0xcac1a883cd085e 0x1d145bf809b033e)) (q (w 0x4540c88ba308c6 0x54407280cd0eca 0xeb437580dd0062 0x25743498a9f11fa) (w 0xe544038b2b1112 0x2ec033837900be 0x268a033c01d0fea 0x19c03281f50b62)))) (q (q (q (w 0x43a028c2a900a2 0x63c20d80eb071e 0x2ec04582d480cf 0x117a045c395003a) (w 0x1b840dd8897151e 0x1c8c413877f114a 0x3dc07d87650056 0x336111822501ba)) (q (w 0x2f840668937100d 0x1a4c00e820f1536 0x1ec02887cd1656 0x15c10e40cd8176) (w 0x7403d80cd0f6a 0xd545a7405780a2 0xcac21784330362 0x8c43b2809b0dc2))) (q (q (w 0x743fa84630826 0x2e14072822d0d26 0x1d1402887cd1656 0x146045880700ae) (w 0x1440c888a50655 0x2e14072808b100e 0x1a4c00e80bb010e 0x7602b87451656)) (q (w 0x2022028c3df0cd1 0x60200ec057003a 0x10c06d40578be6 0x9bc489408b81f6) (w 0x89422e845f0446 0x1dfc31f8693010a 0x2cac0158723104e 0x39407b8765119a)))))) (q (q (q (q (q (w 0x1ec00e808b1252 0xc8a04dc8070f6a 0x3dc04280491166 0x18fc06e80e501f6) (w 0x1ec04d80859656 0x229446686ac8137 0x295c06e80e501ee 0x1ec00e809b1272)) (q (w 0x1d9445280d68137 0x295c06e897f01ca 0x1ec00e88171272 0x1ec04240cd8136) (w 0x196c3e64085819a 0xcc01a88b30b9a 0x257448688fd0062 0x1dfc5b688391172))) (q (q (w 0x1ed4231807b104e 0xff45f040338056 0x22c39189e30066 0x1ec04d80cd010a) (w 0x30845c983228067 0x74466876507be 0x2db41738054806b 0x213201ac0350532)) (q (w 0xdfc3e685c507ba 0x8740ea81f103da 0x1212042c01d102e 0x201c042801d119a) (w 0x1ec49c89e3006a 0x1d9425980fb01ca 0x74019821b119a 0x2940ea886c806b)))) (q (q (q (w 0xa5410e869f0646 0x2294024845f0256 0x38c3b288cd006a 0x12cc10d80e501f6) (w 0x1ec00e88170066 0xcc03088a28067 0x1863558032806b 0x1bd417b80d30535)) (q (w 0x2cac445815116b2 0x7405088170d96 0x21623187cd04d6 0x25541ef862f0aa1) (w 0x2e43e680a10646 0xcc056870700c2 0x26e01a87b5100e 0x2cba066c37f1101))) (q (q (w 0xbdc2ab814102a2 0x1a422f834f13ee 0x2140238a5706ea 0x212c06687b7109a) (w 0x209c3bf83230452 0x2e43e680a1102e 0x26c3da8765003a 0x18403d80ad0e0e)) (q (w 0x28a201ac033006a 0x1dd459586e100ae 0x18401a83230e0e 0x2e405687cd0eca) (w 0x209c3bf80330142 0xce015801d102e 0x4a201ac089012d 0x3944d9405781f2))))) (q (q (q (q (w 0x29450f860880c3 0x8e43b2832300d3 0x118c0188aac810b 0x2e7c49c80e313c6) (w 0x205c3028085015a 0xcc0394097803a 0x25c066c7b50137 0x39455c407f80fe)) (q (w 0xcc5cf80a2812f 0x26c3da807f0fea 0x229402888968147 0x19b404b80a3173e) (w 0x26c3da80871112 0x14603f87f5015a 0x205c02880870109 0x1ed2028c0cd003a))) (q (q (w 0x1443e6809b1726 0x21344b488cc80ff 0x7b45ad890b12aa 0x1443e6801d102e) (w 0x1ffc019807f16fe 0xa22028c0330e8a 0xac0aa407d80fa 0x21601585d080ff)) (q (w 0x1a32000c02b0001 0xac21b40978056 0x28e01586528137 0x1952066c02b1249) (w 0xac2e640d38056 0x456015850c81d7 0x2282061c02b0185 0xac4b2412b8056)))) (q (q (q (w 0x5060158a948273 0x2a120a3c02b04a1 0xac4a341558056 0x62e015888682ff) (w 0x2b320c7c02b096d 0xac42a41a98056 0x7d601585a883cf 0x93a101c02b16a5)) (q (w 0xac1f5420b8056 0x8f601583f2843b 0x164211fc02b0ce9 0xac0c0424f8056) (w 0x9460158bf88303 0x902135c02b0ced 0xac59142418056 0xa2601583b284df))) (q (q (w 0x2132015c02b0685 0x2d6a14ac90b0b8a 0x118a14bc70710be 0x1cbc5f04299802a) (w 0x205c23b83df052a 0x1cc0418297003a 0xcda039c72f0f6a 0x24d428842958172)) (q (w 0x5600a814c852f 0x4d20a6c1b50bfd 0x70c55141358216 0x18ec426429f8f2a) (w 0x6d401c819e854f 0xb2e18c86ac8553 0x283444b876d16e5 0xb9e08a823e85ab))))))) (q (q (q (q (q (q (w 0x27ec40e82f9112e 0x2e2409b88590062 0xd6c3c2883300ea 0xb52174c80d0566) (w 0x274c018813909a2 0x4dc01b885905c2 0xf845c486ad09c6 0xacc17488d114b6)) (q (w 0xd6c40687851066 0x454170823e8273 0x51439441158792 0xb5617f889a828b) (w 0x91612180250489 0xc1a174c6330519 0x119c12e88670dae 0x17fc3ca895d11f2))) (q (q (w 0x1dfc41388410452 0xc1e07585d285ff 0xc6602080470e2d 0x90a149c07b0525) (w 0x77430285df050e 0x91c2ee840e8647 0xca603a8216848f 0xaea1a1c4f70879)) (q (w 0x4d43c342418482 0x9ac3ca413582e6 0x2241ae417384e6 0xaee59887b484d7) (w 0x7f41a2c2db1521 0x18fc349828d0372 0xd44165833a86bb 0xd72165c8890cda)))) (q (q (q (w 0xcee2998531030a 0x152c075847f0ba5 0x40c0ee815302b2 0xdbe2378aa486d3) (w 0x43a1cbc119042d 0x55408442c5858a 0xede07a87288767 0x118a1ddc0f50e3d)) (q (w 0x8a442443bd8f0e 0x281c0ff43c987fa 0x18c43480e50792 0x2f9c31743c9897e) (w 0x3941e480dc879b 0x21d21e4c4bf0106 0x1841e443dd87be 0x7960f2885280c3))) (q (q (w 0x34a1e4c04508c5 0x3e44d943eb8baa 0x3b4199876287e7 0x118a205c0e50d02) (w 0x17c0704411979a 0xb4423040e1808e 0x10c40c5823f07a2 0x240058890882b)) (q (w 0x9401381e28013 0x1d6c34d881c8017 0x9e0b38462804b 0x118a0b3c2b3043d) (w 0x7541e3442b90f6 0xf1e09089d9042e 0x1e9c3d587090f61 0x4ee12e813a885f))))) (q (q (q (q (w 0x118a219c25d0519 0x9e40f443fb87f6 0x99c231428f851e 0x10de1308a7684cf) (w 0xb4415e86490055 0x255444b8a9f05d6 0x2f2c231402b9112 0x146433880cc857b)) (q (w 0x23bc170842d06aa 0x25744aa8897120a 0x1bc50a40cd91f2 0x23e403b890500df) (w 0x1c442314077885e 0xb864eb846285a3 0x15240ee837f0f85 0xa1409f42eb8a96))) (q (q (w 0xd5643f828c827f 0x10be3e18b8f0cd5 0x242a21ccab70891 0x7242ba443d87ca) (w 0x1fc431d88388393 0x211417d86ce887f 0xf945c684d70ff2 0x1b5415d879c8887)) (q (w 0xd8c44b42bb92b6 0x2cac31f840088ef 0x18d4200c95b11e6 0x120e48d88148903) (w 0xb22242c26104c5 0xd6432f448b853a 0x206c425883d108a 0xacc1a9448d8ff2)))) (q (q (q (w 0x212c41e835917d2 0x1fe21a9c7f91036 0x78c5ff44919456 0x5ec54c87f8892f) (w 0x11b400086a48937 0x68c5ea81a08003 0x128658d882e893b 0x1ee442982611399)) (q (w 0x206c11a873a8947 0xf761ee8028896f 0x43c16184c10af1 0x11bc34581f10afe) (w 0xb0e5c78b9a83e3 0x129c1a581190339 0x70c1b388c0833b 0xf7c43a8b8e8697))) (q (q (w 0xf9443a8028894f 0xd7429944b987be 0x108c051435d86b2 0x11f429744d58212) (w 0x10c422f44d988f6 0x874128435186a2 0x8761a8822d0baa 0x1d4c5f38435138d)) (q (w 0x8a43dd44df8fa6 0xd72286c5ff09e7 0x10ce31f84330d92 0x144623787e30abd) (w 0x126e54c849b1095 0x29fa289c23f04a1 0x4aa28ac47b08fa 0x1ab430e85ad063e)))))) (q (q (q (q (q (w 0x145e59586f504c2 0x4ae09582690ba9 0x406080893f0efd 0x13a134c6350ff5) (w 0x8a40f24045808a 0x18c009404f97c2 0xfa404b41e593d6 0xd6431d817b0896)) (q (w 0x4e439440978a2a 0xfa41f681f48a33 0x1bd4213883b1216 0x13fc26e41f59656) (w 0x60c26e43e982ae 0x1084306415782ae 0x60e0dc817b07be 0x137623f847d0b55))) (q (q (w 0x13fe08989ed021d 0x147e41e8b491035 0x14ae3e1883b0fa5 0x1b32297cbed0f7d) (w 0x17143e944a98952 0x14ce3e1852f1076 0x14d64118401108d 0x1e5229bc6d1107d)) (q (w 0xcee59586c90676 0x41c3be85250f09 0x2e6c36145258206 0xe1c162453988c2) (w 0x1ff2162c3d907b6 0xfd4267438787fa 0xb121fac48910ea 0x100c17744cf8226)))) (q (q (q (w 0x17c02e837a85df 0x150e458840a8a77 0x11da000c1070001 0x33c120410787da) (w 0x90415c807e8483 0x85c2cb84af03b2 0x1dc43e281210bae 0x17643e587a30f92)) (q (w 0x13fa0ecc8f913e2 0x43c160811315b6 0x90602189b08227 0xae63e184a70cd5) (w 0x23b44aa8a9907b9 0x11c10042c19112 0x7d2070c30d01c2 0xdfc51641f58ac6))) (q (q (w 0x22e4167883e8403 0x1f4a1eec121105a 0x1f32161c7c30586 0x1f0c38a87d3059e) (w 0x11de3c88a04859f 0x229213fc42104fd 0x13fe36c86ad0b4a 0x5ec159851517dd)) (q (w 0x155e1f183e106b2 0xa9a295c52f0a55 0x2f9444283e50a72 0x41c00842a78936) (w 0x119c25584250846 0x1fb43f587f50ff2 0x4647c89f10fe2 0x60e0c185570051))))) (q (q (q (q (w 0x19b426880d71722 0x5ec1ac8b2b0d92 0x138a06bc88911da 0x30440008079078e) (w 0xefc26882b313b2 0x109647c89f10c0a 0x14e63fc8be51531 0x1b0c42680950ec9)) (q (w 0x25e4356817b0a5e 0x177c44488ed0cfa 0x25659586f50c0a 0x3322adcb610cc9) (w 0xadc30340cd9216 0x21aa15bc30d008e 0xfd22afc3df10ea 0x10d414d43f987f2))) (q (q (w 0x158e4fb84628537 0x1c543a9836706ad 0x20722b4c7cd0fa6 0x285a2b7c74b1192) (w 0x3c2193c863064e 0x1ccc38a87bf16c2 0x268407887568ae7 0x1cda078c72b0e1e)) (q (w 0x277a2baca4d17d6 0x218c0788b67086a 0x157e2af8a0481e3 0x118a278c4f509e1) (w 0x5b4231416982d2 0x1260cb804882db 0x118a0d3c1a708c5 0x73423141ab8356)))) (q (q (q (w 0x5be0cb816e839b 0x118a0d6c1ad08c5 0x10423141318262 0x6960d284628083) (w 0x118a023c04708c5 0x71c231412d825a 0x13b62768462838f 0x118a2bbca0308c5)) (q (w 0x272c23145799392 0x15fe0cb8aa48afb 0x118a2c0c95108c5 0x234c23145918d12) (w 0x16560cb865c8b27 0x118a099c1970265 0x271423145978f32 0x16a656c84628b4f))) (q (q (w 0x118a029c05308c5 0xc4c23145ab92a6 0x16c658a84628627 0x2b0a2daca2308c5) (w 0x142423145c3832e 0x17364f984628a13 0x118a07ec19701f9 0x141423141e983d2)) (q (w 0x17460cb86a08a0b 0x118a2eec1970dd1 0x4a423145eb8f36 0x17c637e84628253) (w 0x118a1d1c3a308c5 0xa5c2314603916a 0x18364908462852f 0x118a308c8e908c5)))))))) (q (q (q (q (q (q (q (w 0x65c5d6461b926a 0x16962d284628c53 0x118a316ca5708c5 0x65c5fb40938126) (w 0xc0618084628c67 0x118a320c8d508c5 0x73c23146499836 0x19363fb8462839f)) (q (w 0x118a329c19715d1 0x12942314655914e 0x3be0778462894b 0x118a0c8c19108c5) (w 0xdd423141f983f2 0x72e0e5846286eb 0x118a0e4c1c908c5 0xdf42314015802a))) (q (q (w 0x85610a846286fb 0x118a147c28f08c5 0x65c20943b18762 0xe261c484628827) (w 0x118a02bc05708c5 0x4d423146238c46 0xdbe0cb836e826b 0x118a18cc31908c5)) (q (w 0xadc23140e181c2 0x65e0cb8486856f 0x118a243c4ff08c5 0x11423144ff8e32) (w 0x118e0308028808b 0x118c072856d026d 0x8ae1f3822a826f 0x15b62328b4b08dd)))) (q (q (q (w 0x1654099848b061d 0x122e1b48242861f 0xc3427485b70c0d 0x3dc20845b788e6) (w 0x58232ec9990cb3 0x1794275803f09ea 0x196c003802102a2 0x48448688c7042e)) (q (w 0x77419a865d036e 0xefc4878b2b0d92 0x20f410587690c0a 0x1e0c417881b1096) (w 0x11cc2db82290fa2 0x974256818e89d7 0x4fc3ca8b630a62 0x2f8c3568531874a))) (q (q (w 0x20bc268820f024e 0x212c3fc8359107a 0x18142ef8b2b0d92 0x147c17c82e68b6f) (w 0xbdc30b881b06a6 0x118c42486cf0566 0x1a4c3368a9f0b6e 0x20f459583591112)) (q (w 0x1e0c41787f91096 0x167c27582290fa2 0x39420842e78b8e 0x13ae2a8802886a7) (w 0xa7c40d80fb01c1 0x19643b4825f0416 0x20bc3c1820f1332 0x8a442584fd06a6))))) (q (q (q (q (w 0x14740b0803e81c3 0x85c2f286c1000e 0x8ec0ac865b0bf6 0x29f448783bf04ba) (w 0x894111863f0d92 0x1814068890d065a 0xcd40db820f1656 0x566425882f0f06)) (q (w 0x3cc02182930245 0x2c7c0ac8c0d1092 0x13f4114883d01c2 0x19b409b40e1841e) (w 0x2b409441379112 0x5663b487271566 0xa7c2568185031d 0x12c0e181d7180e))) (q (q (w 0x1b2406b83a502b2 0x13445958be30d5a 0x167c42587f906b2 0x38441e820f05ce) (w 0x20f41ac81370452 0x38411487f91096 0x35e10781268097 0x23e44f8800113b1)) (q (w 0x118c4ee803d0076 0x20f41ac81b701ae 0x12c11487f91096 0x617384d101c2) (w 0x192401dc3331665 0xf607280f30246 0x1e52000c5c70001 0xe04442404b84b2)))) (q (q (q (w 0x212c1078c25053e 0xa4a06bc85304c2 0xc414940e18086 0x3843fc8b99026f) (w 0x118c60680ed0ed2 0x2224336899901ae 0x8a43e8884b107a 0xfdc08940d78002)) (q (w 0xf7c1ba41598612 0x2ec2a8895712f2 0x22418d80a1015a 0x83c2794161808e) (w 0xf7c20084ea830b 0xf4429882f09a2 0x63e11480010fa2 0x25540dd83650765))) (q (q (w 0x63c0ebc5ff112e 0x89411185a50e4e 0x20bc3c180291332 0xf400088530fa2) (w 0x16145b4418f8452 0x100428b8421110a 0xf8c429882f09a2 0x1045fa42e787c2)) (q (w 0x75c3b4881b0e4e 0x20bc3c18a271216 0x89411182e703af 0x1f4401e818f1332) (w 0x63e114800110a6 0x1fe424a863d0679 0x1d44bd808b001e 0x85c12280a10336)))))) (q (q (q (q (q (w 0x11b40ee862f0da2 0x18042fc86b3097a 0x894111865b0362 0x1e0c10785ff157e) (w 0x2cac31f8261105e 0x18142ef83bf121e 0x23e44f888890cda 0x4de09b890c801f)) (q (w 0x303407687690516 0x63c58f8999001e 0x8a43e88853107a 0x83c00080d70a46) (w 0x3e2e2800189a2 0x85c081807902fd 0xe2a06bc121118e 0x1f2448688c70042))) (q (q (w 0x1dec32740218ee2 0x840ee825d01ae 0x6dc4ff822503fa 0x1b5c30283bf121e) (w 0x11e42a5417f91f2 0x88c010418f88fe 0x1f340db89ff044a 0x86302890f0f8a)) (q (w 0x243410b800701d5 0x54c32785d30242 0x88c12282430206 0x63c0db8287044a) (w 0x12a4190400783ba 0xf641558379092a 0xefc10b807507b6 0x66e47c89f10c0a)))) (q (q (q (w 0x15a4173c0fb0821 0x3dc3a943218cb2 0x1efc29585410f22 0x1f3411387330642) (w 0xcce00783218fa6 0x1e5419ec65917cd 0x100409f82270e96 0x177c00784d106a7)) (q (w 0x23e436b818f0c0a 0x5ea1b2c33303ba 0x1fec1ac863b0a62 0xd94200883f109a) (w 0x1b242ef86d7031e 0x2cac30288f90d26 0xccc0ee800f09a2 0xa41fe819a8667))) (q (q (w 0x5fc3a5819b8242 0x162431a8227107e 0x77447c86d7031e 0x1d4050808a86cb) (w 0x85c319862f0e8a 0x213445c8261044e 0x774007820f06ca 0x18141df84d10042)) (q (w 0x109c05543758002 0x17b4283861d0536 0x18bc0d881b30446 0x17fc32d83511822) (w 0x20e445c87f504c2 0xdd41b2884d0efe 0x1bd448786d7031e 0x181447c81dd0d26))))) (q (q (q (q (w 0x83c19980211656 0xa6e007800109a2 0x15a199c379082d 0x3d438a8375815a) (w 0x28442e438b909e 0x105e072861107ef 0xedc3b580410525 0x18bc0508928876f)) (q (w 0x3cc09183b704c2 0xb9223cc0e501da 0x11fe09480dd00f6 0xa6c00784790715) (w 0x6dc09b871488f3 0x2e7442787cd01ea 0x4de23c829b0f92 0x177c1df80071099))) (q (q (w 0x12a647c86d70c0a 0x894111811f060d 0x54c05086b1042e 0x1b4431782450206) (w 0x7740c784a904c2 0xefc2ef86d7026e 0xa6c23c860511f2 0x3c000858909a2)) (q (w 0x1e412280ea826f 0x18ea14dc65b042e 0x21343fd81838306 0x1b2434984d1107e) (w 0x1024444866d1656 0x1056181841488f3 0x11c254c0bb0671 0x1f340c187be897b)))) (q (q (q (w 0x1b2434984d10f92 0x1024444866d1656 0x1c7c1c087408307 0x149c352846d0926) (w 0x13440e189fd0606 0x98426e88f913e2 0x5ca275cb2b0dea 0x13ac00e44f38142)) (q (w 0x88c0bb81050422 0x89c2ff84dd044a 0x12f423c818304c2 0x4dc007858909a2) (w 0x18142ef8b2b0dea 0xb9c39941838002 0x1a4c00782cf044e 0x812173c1831656))) (q (q (w 0x134208865901f2 0x20740b0820b0052 0x3e63c28833109a 0x22429d84e7117d) (w 0x54436580a10636 0x9842ff81af0c1a 0x3c02382e701f2 0x1d2a07cc183026e)) (q (w 0xb9e1d48205844e 0x21343fd817b12f2 0x204a25ecb2b0d26 0x1a9423684931076) (w 0x27f418185290a4e 0x13742ff88f913e2 0x14459586f504c2 0x88c0bb81050422))))))) (q (q (q (q (q (q (w 0x9842ff84dd044a 0x60c07c8533097a 0x2cac30286f50bbe 0x4007858909a2) (w 0xc41a640f9826e 0x2f0c4d7890d0556 0x60e47c89f1107e 0x1c8c4d782ab0481)) (q (w 0x60c31a836b1072 0x3c07e830d08ca 0x23e44f88b2b0c7e 0x90626880f90042) (w 0x10940148083070d 0x89c41c87f50e8a 0x3c12084790c6a 0x407c8021026e))) (q (q (w 0x5640c1424189a2 0x85c236802900ea 0x1d2c11d860101ae 0x27fc112865b0446) (w 0x2f0c090893f044e 0x1e14419883f109a 0x18141df890f09a2 0xe9c16b81e681af)) (q (w 0x111c41d890b084e 0x17fc3bf8827102e 0x1bd406b863504c2 0xfcc56440d79656) (w 0x5ec3b580390052 0x2074105890d084a 0x20fc4268bc30ff6 0x2cac34987851066)))) (q (q (q (w 0x60e283861c82b3 0x6cc1118351084e 0x1dfc3fa88170362 0x35c0ac86350bfe) (w 0x2cac34980210482 0x4dc00784d101f2 0x12fc0208a5c801f 0x86072879105ca)) (q (w 0x207410583b7014d 0x29e3c28833109a 0x3cc02683a90245 0x3e00780d781da) (w 0x3e638a815d0525 0x63c30285df06a5 0x4de47c86d703ba 0x2f9c3b585e1089d))) (q (q (w 0x20741bf82050cb2 0x8043e141598fa6 0x10043fd42018fa6 0x77447c86d7031e) (w 0x3c2e480008483 0x3e2ff82048003 0x26ca102c0790051 0xd4e37f829381ee)) (q (w 0x88c09f878306a9 0x63c2008229044a 0x23e431f85df0dae 0xd560ee8b2b0c0a) (w 0x1d4358862d0a7d 0xd5427e43878246 0xd56000848909a2 0xede5998649097d))))) (q (q (q (q (w 0xf3a1aac03d06a9 0x23e4112822304ba 0x20bc425863513fe 0x122426882290f06) (w 0x13f40ee83550002 0x85c08f8084879f 0x2840a986b10212 0x177c3048243048a)) (q (w 0xa1c1128223077e 0x1e0c41781dd0c0a 0xd541e782290fa2 0x1adc28784ce810b) (w 0xda21e7c3f30106 0x1a941e78469040a 0x5440cc85d5042e 0x26640d881b30446))) (q (q (w 0xdac58586d10e4e 0x1e0c2e388530946 0x177c36b818f0452 0x181447c863f077e) (w 0x83c27e81dd1656 0xd54000848909a2 0x47c10b4199810a 0x171c042420580f2)) (q (w 0xf3e0a98306810b 0x1b441128223048a 0x8a43c1885304c2 0x177c36b8205031e) (w 0x118c30288f9077e 0x83c5ee808503ba 0x1332042c19906aa 0x4b408b80bf00ca)))) (q (q (q (w 0x11bc2e3861b03f2 0x6660428001006a 0x1d41e882ab0265 0x97446185a08267) (w 0x3443648a7d03f3 0x6dc41787831656 0x1f4411282231096 0x167c24484d10452)) (q (w 0x83c00081990b8e 0xa063cb828086ab 0x23fc02f80e3034a 0x156408b837d017e) (w 0x169c2da80350fc6 0x4f205fc5cb08de 0x79a09ec5110732 0x17fc37a83e307c2))) (q (q (w 0x696595890b1076 0x1f443c1882f10a6 0x4f4114881b110a 0xd5405f80350052) (w 0x15fa0f3c001010a 0x11bc17987250292 0x39403d809e8293 0x6642e3814903ce)) (q (w 0x48c1078001010a 0x79c03082ef01e6 0x23a04fc001010a 0x206c13084470ac2) (w 0x4f411487d110a6 0x27c000808508de 0x23e436b82ea810b 0x4f62e28084813f)))))) (q (q (q (q (q (w 0x5260a180890589 0xcec1a88303047d 0x1f4c35487bf0a5e 0x1a4c3b887c50f9a) (w 0x2ad403341999656 0x15c45288590556 0x90412180a117ce 0x13440cc81dd1416)) (q (w 0x54444185890912 0x2b14282811703ee 0xa409e80010b92 0x222433686050bbe) (w 0x13a417b8021010a 0x172429085c30292 0x5260008085027a 0x52436e830b0d1d))) (q (q (w 0x12641eb4149827a 0x153c2b083790b3a 0x1b5c23281dd0a96 0x9ac00041e791f2) (w 0xb160db833a83ef 0x1dc43e687bf0a5e 0x2ec0c882b685d7 0x88c0cc42b780b6)) (q (w 0x2142c480010912 0xc9400e4199827a 0x9042a78379117a 0xadc010819903ba) (w 0x1a4c232813d09a2 0x66647c86d71656 0xade186816f09dd 0xe0419d8031183d)))) (q (q (q (w 0x1efc29781b70c2a 0x19b43b887cd113e 0xf140dc42ef9112 0x9a43fa42f390b6) (w 0x1b440d9836884d3 0xbcc426856b1616 0x2cac349863f04d2 0xefc10288890cda)) (q (w 0x7742a7854b0c0a 0x122a179c8f90dae 0x177c1438223044a 0x77447c86d70c0a) (w 0xbbc0ee820505e6 0xadc0b784ef05ee 0x122430283bf0332 0x524232813d0b12))) (q (q (w 0x7dc0148001010a 0x172409e85210293 0xcc4303416f810a 0x17240b7830b0292) (w 0x134409b4149810a 0xdda09bc417027a 0x12641a3834d0792 0x27c2b0859d098a)) (q (w 0x13a4399846503a6 0x8041bf82f7149a 0x222454f81370f86 0xa409e85210292) (w 0x27e04280010756 0x207209bc14303cd 0x4dc014837f0802 0x426884650a9e))))) (q (q (q (q (w 0x23e436b818f027a 0x4f4342808503ba 0x27c09e81490a56 0xcf4146409f81ae) (w 0x1a7c11386470e66 0x1f3438a82cf0386 0x25e41238024826f 0x24c32c80a117ce)) (q (w 0x151c2ce83df080a 0x127c0d581af0eba 0xcbc27481510932 0xfe42b185770b22) (w 0xc24151804705e2 0x4dc02383f90052 0x16440a4813d010a 0x2cca012c001013e))) (q (q (w 0x164401282e50cb2 0x10cc4264025813e 0x63c200813f0f0a 0x23e412085df0dae) (w 0x24e0ee8b2b0c0a 0x424484d10a56 0x50e09e80850b12 0x98432b862100ad)) (q (w 0x3520b7c81d0e0a 0x15b405386d102a2 0x118c47c86d702de 0x940a1838b03ba) (w 0x52409e8001013e 0xd9c07c8732804b 0x27fc41d822717ce 0x4f43e687d30f86)))) (q (q (q (w 0x120440e409f866a 0x23e436b818f102e 0x88c43f40d583ba 0x1e1442689ff044a) (w 0x14207cc1dd031e 0x23e436b80f90c6a 0x27c2c4848909a2 0x27e09e80850002)) (q (w 0xd3403a82ab09c5 0x80405082f701b6 0x109c1bf815d1652 0xcd43e987c301ea) (w 0xf3a0aec46301ca 0x89412182450206 0x8140c782870446 0x23e41df85df0dae))) (q (q (w 0x6660ee84630c0a 0x27e09e809f02ba 0x54c0d982230305 0x1b442ff84270efe) (w 0x35407c86351512 0x134429581dd04d2 0x4f42c480010912 0x23e436b8b2b0d26)) (q (w 0x12ea06ac085013e 0x184c35a81650236 0x140c1f1823f0146 0x29e422d8b6305f2) (w 0x8040db842714e6 0x1f4c3e187bf0a5e 0x118c3f481990f9a 0x243c36b80d500c2))))))))) (q (q (q (q (q (q (q (q (w 0x181447c86930d92 0x1344012809f1656 0x2142c480010912 0x2142e48149027a) (w 0xc340c4860c804b 0x1832051c02502d2 0x5a409e8137038e 0xfe209bc0a3004a)) (q (w 0x5260428001008e 0x28431383290635 0x46458582e90c7e 0x18340d68261035e) (w 0x524014804702b2 0x5a4051813703ba 0x210a051c025027a 0x182c2d081650b46))) (q (q (w 0x174c364890f0dae 0x894595860511f2 0x1f4c0db89ff0446 0x13443b887c50f9a) (w 0x2142c480010912 0x18d407c4137827a 0x4dc47c801d0dae 0x28c04f80fd08ca)) (q (w 0x2142c4848909a2 0x940ba813d0002 0x1c5200ec0850b92 0x6dc0e180b100ae) (w 0x14bc2a0833b0ea6 0x1dc43e687d30f7e 0x34c16983048147 0xb1404940d38cce)))) (q (q (q (w 0x1e1442687fb06b2 0x1224268809281f3 0xe043a240938b12 0x24c31a82270c66) (w 0x28c26880f904c2 0x4f400e84890b12 0x50a049c001010a 0x172400e809301aa)) (q (w 0xe0438a401d810a 0xc1a049cb9d01ea 0x9140c782430206 0xa1c1118225040a) (w 0x23e41df85df0dae 0x77423180210c0a 0x7401281750126 0x7420b838a8043))) (q (q (w 0x24c2e4809e8127 0x13c2049c021010a 0xdfc2d7840d0ada 0x19f436b8261084e) (w 0x23e4053816f0dea 0x7742318b2b1112 0x4f400081690716 0x96010801d004a)) (q (w 0xbf420780a9047d 0x3b4213845b05f2 0x1f0c3df852f0402 0x1b5c0cc87e90fa6) (w 0x222447c86930cfa 0x18409e80251656 0x24c010801d08c6 0x1e0200ec0850b92))))) (q (q (q (q (w 0x13b408740218722 0x1984284802105b2 0x5042d0402588de 0x8941b186c907c2) (w 0x2cac485826d04e2 0x1f0c0db89ff1076 0x12243b887cd0fa6 0x404285c50b12)) (q (w 0x29f412d81f88127 0x21345e189ff044a 0x2cac36487851066 0x205c21381a4813f) (w 0x98431a84dd0efe 0x24c59586f5013e 0x220c01280350052 0x17142c4848909a2))) (q (q (w 0x74000808508de 0x2a7c08a84148127 0x1ab411186930cda 0x2cac444863b0676) (w 0x1f143b885890912 0x404285c50fa6 0x28c01a80288147 0x24c3e687bf0a5e)) (q (w 0x1ca2051c001003a 0x6e40e18b730702 0x1e1442687fb0866 0xe641bd40a78d26) (w 0x88c112817703aa 0x29c13085ff09ba 0x162424484d103b6 0x2cac37a85c508de)))) (q (q (q (w 0x13e2053c6050bbe 0x27f416c84f502d2 0x8940bb810500a2 0x9842ff84dd0446) (w 0x1bd42ef80a7097a 0x16242688b2b0c0a 0x28c2e2846f0a12 0x24c00e8001010a)) (q (w 0x88c2ea85128147 0x13743bf81b10366 0xd4413086350bfe 0x1bd41758269013e) (w 0xd40148b2b0d26 0x122426880930146 0x21400e85c50b12 0x194c08740938002))) (q (q (w 0x14842e140218042 0x19840108024813f 0x1f8c23f402188de 0x24c072801d0002) (w 0xdbc085809e804b 0x1654185810f098a 0x27e23785c50a22 0x9404f846f061d)) (q (w 0x21404980610042 0x172400e820f0002 0x29b41d94001810a 0x862e284fc803b) (w 0x1c540a880410b25 0x843e982df019e 0x83c3e487cb0f9a 0x960008b2b0d92)))))) (q (q (q (q (q (w 0x2c4317825f0099 0x1d418d80858142 0xefc1de8119042e 0x11c0ee80010c0a) (w 0x20c2e286fe8127 0x282c050831b059a 0x24c32081510c06 0x24e000820f008e)) (q (w 0x21143f98097106d 0x2cac36486931082 0x216042841a812f 0x27e243849b0051) (w 0x1b5c2a783790109 0x20f2042c1dd11f2 0x108404f40a3919e 0x25c0518467010a))) (q (q (w 0x167c5958693041e 0x171400080250126 0x8f415781c4810b 0xd642c782271036) (w 0x2cac34980110372 0x152c2a783a1031e 0x28d40ee88f90dae 0x28c233895b0d76)) (q (w 0x8a42464011841e 0x55c5a740118022 0x1fd408e85670896 0x28d4008884b05fe) (w 0x27c45958693013e 0x153c1d0895b0d76 0x83c05184670a96 0x25c0ee88f90dae)))) (q (q (q (w 0x25e1f988a48023 0x24c04285c50021 0x4601280010b3e 0x21605080b10799) (w 0xc6c1de8075072d 0x13a049c001008e 0x5ea027c001041e 0xde45958693153a)) (q (w 0x23e436b84670a9e 0x15ac00e40a783ba 0x1fec1f484f7184a 0x1b24233854b014e) (w 0x7740c7895b0d76 0x2cac11288f90dae 0x19fc0de8344803b 0x1fc441f84330446))) (q (q (w 0x1b24292801d087e 0x762c485351656 0x3ac12882d7006d 0x17541d08b4f0c3e) (w 0xb5411182250ba6 0x55c1a8854f0a96 0x213417f87f508ce 0x13c00e877f1072)) (q (w 0x22243368b2b0d26 0x1b5c0c7895b0d76 0xefc049853511f2 0x440ee80850c0a) (w 0x190200ec0250002 0x41078047026a 0x1fec1738094806f 0x15a027c0010a6a))))) (q (q (q (q (w 0x2b2431789790142 0x13c16f8261184a 0xdc29a8b2b0d92 0x940008011003a) (w 0x25404b883a809f 0xaec42687f5102e 0xdc29a820f009e 0x940008011003a)) (q (w 0x7607282a08023 0x9607283f701bd 0xc402088a50899 0x22243368739004a) (w 0x77403088f90dae 0x3941c58411003a 0x24a008c0010022 0x77430283bf010a))) (q (q (w 0x8a40af862e803b 0x77400086050bbe 0x24fc004807e809f 0x4842578223093a) (w 0x1f242eb87cb0f9a 0x1814487820f0f8a 0x4400088f913e2 0x1d0c0bf819a8013)) (q (w 0x7740c78841106e 0x23e400880090dae 0x89c42285890002 0x306202bc0010452) (w 0x2160ee864b050a 0x15c04285c50145 0x1814487820f0012 0x25da02bc59f0022)))) (q (q (q (w 0xf2c03f854f03f6 0x26bc2578079127e 0x1f2c3e681d90242 0x1f143e48c170bae) (w 0x27c4302890f041e 0x4400088f90dae 0x2104114800680f3 0x1b5c30285df077e)) (q (w 0x167c008800111f2 0x1e02b846300f2 0x1e4003815b0645 0x1e008805708c6) (w 0x83c420836517fd 0x2400380110002 0x56c042853680af 0xa6c231407983ba))) (q (q (w 0x20dc02b82610242 0x63c03c877d108e 0x44003800903ba 0x243c1df85df0dae) (w 0x1e000860511f2 0x1da2004c2ab0389 0x13c4cc825f0752 0x256438640118452)) (q (w 0xfd41ef87450792 0x15e56a88750782 0xf7c09f800907b5 0x1a4c1ac81b90866) (w 0x171400840098452 0xec17240798042 0x94020803b81ca 0x1e419040258716))))))) (q (q (q (q (q (q (w 0x10cc2d2874c80ff 0x2aa042c7fb0e96 0x17bc18c85410012 0x70c0a8810903be) (w 0x18bc12281af037a 0x21413085ff0da2 0x18142ef8b2b0a4a 0x23e436b81dd031e)) (q (w 0x89411382230452 0x1a4c02b808900a2 0x11d424482271656 0x17fc1c286d08013) (w 0x774023801d02b2 0xc0c0d4876a803b 0x5ec21983a907c6 0x1a4c3fd874b0372))) (q (q (w 0xc64507821680af 0x69c0ef81190062 0x1b440d781c302a2 0x149400e80570bfe) (w 0x19b430283bf1656 0x1b5c0ee818f1112 0x88c114800111f2 0x240148051044e)) (q (w 0x1e400384890022 0x26012807f0002 0x2f7200ec1030201 0x9c42d040258b8a) (w 0x943e9807989ee 0x6dc4ff82290446 0x83c3b887cb0f9a 0x2cac36480070912)))) (q (q (q (w 0x4ca012c0010012 0x3dc06f407f847e 0x22c437f878f0062 0x97c302890f036e) (w 0x2845ef820f01a2 0x24e1078bff1016 0x9400080090b8a 0x21042408846812f)) (q (w 0x23e436b81dd031e 0x36c03f8028814f 0x3c3fd80f70782 0x24c2c4835d14fa) (w 0x1c2448475041e 0x12c44448a9f0d92 0x175440580a10bbe 0x63c595884d044a))) (q (q (w 0x97412d88f90dae 0x22c4018801d0c96 0x7740ad86d11786 0x243c0128097014e) (w 0x1e00480010c0a 0x96c12e811b060d 0x202c325801f127e 0x243c205854302b6)) (q (w 0x81447c86d7031e 0x430283bf03ba 0xc8a012c1b708c6 0x74010802516b2) (w 0x40048605121e 0x38438a407f800e 0x2e7442780f508a6 0x2403f81b7000e))))) (q (q (q (q (w 0x308a049c7cd0002 0x1c205802502b6 0x1814487801d00fe 0x24c0ee80090002) (w 0x261d38570800f 0xed2012ca0912aa 0x9bc1b1889705b6 0x9b44c586e3004a)) (q (w 0x1dc45ee858904c6 0x1c10782250f8a 0x1f2c3e680210fa6 0x1b242d040218002) (w 0x27fc595822304e2 0x2552012c229036e 0x89437a826f0186 0x27fc595836306be))) (q (q (w 0x13dc11481b70dca 0x24e1c5802080ff 0x2b41e880750115 0xd3c22c8a530556) (w 0x17143e984530dca 0x1c544448a9f09fa 0x1f2c5ce884f01ea 0x6dc01084630002)) (q (w 0x8f2010c7cd0126 0x108c0e282af044e 0x1fe424383591512 0x20bc41e8be31036) (w 0xa401680370452 0x11c44c88b2b0d26 0x1bfa01bc001000e 0x3ec4cc408b8cb2)))) (q (q (q (w 0x22c3b4825f053e 0x8410784110452 0xbdc19984e28127 0xacc3678421022a) (w 0x1fe4221809f06b2 0x20bc41e878317c6 0xdc1e180930452 0x22243368b2b0d26)) (q (w 0xde1078be10002 0x8a44c881b710a1 0xdc0008605121e 0x24e01e803797be) (w 0x243c0db822910a1 0xdc20580930c0a 0x266201bcbdf0002 0x1da412f829f0b4a))) (q (q (w 0x2812049c20f06a6 0x22e0458be30752 0x25c402080fb11e9 0x97c105829f1332) (w 0x1e0c049808b0ed2 0x841078229105e 0x2c10186628117 0x8442358aff092e)) (q (w 0x168408486a5023e 0x9742ea8433127e 0x8944178b570446 0x6dc11489ff17fe) (w 0x1814364890f003a 0x4107808b1656 0xdc2448021000e 0xf601e800b80a2)))))) (q (q (q (q (q (w 0x185c01f8ae51035 0x11ac27082f70046 0x17542e986a50bca 0x1e0c417825b04ba) (w 0x8c10881928047 0x3d4458811b023e 0x8a442481b7127e 0x177c35d803d02b6)) (q (w 0x84302895b121e 0x102c00380370912 0x171402880010016 0x8e1fe88748017) (w 0x1c201bc00b0b95 0x157421d83ff071a 0xac424a403d808a 0x13ec2938837024a))) (q (q (w 0x1214216860f0512 0x149461281bd13fa 0x23e44f886050bbe 0x1bd413084dd0bfe) (w 0xfe59582250446 0x2c010800702c1 0x1ca40e1828c808b 0x1c607b80fb17ce)) (q (w 0x2934195839f049d 0x1d2c5b9848f045a 0x1140148071001e 0x1a4c31f80210822) (w 0x1e144448a9f1656 0x116005884d1066 0xea41f9874d001d 0x84003802d012a)))) (q (q (q (w 0x2134000884708e2 0x22e00580450ff6 0x1b3c03882a11419 0x18ec045802916e6) (w 0x20fc42680450ff6 0x22243368b2b0c7e 0x190a038c0010016 0x149c35288370422)) (q (w 0x27f41818485048a 0x18142ef8525007e 0x13742ff88f913e2 0x2cac11186f504c2) (w 0xd841d38b4e807f 0xd5c2d681bb05ae 0x1d945b78723144e 0x1bd4208865901f6))) (q (q (w 0x89411185ff04c2 0xfc11387451656 0x2c01b858900e2 0x22e00080070042) (w 0x169440b88a51075 0xf840954093805a 0x33404ac23f07c6 0xd4404980290566)) (q (w 0x21043a2808b0fea 0x89401f877f1072 0x98411384dd0446 0x2cac34986f500e2) (w 0x2c010800708e2 0xfe01b85890002 0x2cac3c282270109 0xf9c111805680e3))))) (q (q (q (q (w 0x1fec31d80710052 0x20cc4268b2b008a 0x162400580210f0a 0x11601f8489006e) (w 0x225c01e80d31685 0x2d443b187430e42 0x10b421384310a52 0x27f41818485086a)) (q (w 0x16242928c2510e2 0x1374444866d0bfe 0x1441308b2b0dea 0x1c01b803f0446) (w 0x2c0108045044e 0x306441f403d8002 0xfe0db8635108e 0x284022c0fb01bd))) (q (q (w 0x1b2c31987450062 0x2d6413082270772 0x243c01f8839109a 0xf400580210c0a) (w 0xc5c44b403f8002 0x8fc270801f0406 0x844014846b0492 0x8c3288601023e)) (q (w 0x4242e985d5127e 0x20cc5bb88b10ff6 0x96c12e8225108e 0x29f448786bb0866) (w 0x14944ff8635001e 0x1c595860512b6 0xdc2c4800b0042 0x6dc01f84890002)))) (q (q (q (w 0xc40224007807a 0x1d1410880a10346 0x89c3688c03121e 0x1bdc4f282610c0a) (w 0x1c426884116b2 0x401e800b0042 0x3e1d4876a800f 0x26422b828b0dc9)) (q (w 0x48c007805104c2 0x2c20580f301da 0x1e00380010042 0x53c4c7400b8b8e) (w 0x1e5432585e90422 0x3e1118605121e 0x98400fc18510a5 0x8600584fd009e))) (q (q (w 0x13f2011c0070b92 0x7a01bc0070b92 0x254014403d8016 0x16b440d8431005a) (w 0x17f436f8009088e 0x19240eb87270376 0x1e0c4cc8223044a 0x98426e82290bfe)) (q (w 0x11c41078bff007a 0x459586f50046 0xfe00385c9006e 0x28407d84771621) (w 0x2afc60187490426 0x98411482270da2 0x11c40168029007a 0x18fc5ff815b0046)))))))) (q (q (q (q (q (w 0xdc10780011656 0x6940144023807e 0x21e4442881b07e6 0x13741148abf0f06) (w 0x83c011803d04c2 0x177c59586f50c7e 0xdc000800b0c0a 0x8e00385c9007e)) (q (w 0x8a44cc86491819 0x1bda01bc023005b 0xdc01e803f8516 0x8c000840b09fa) (w 0x206a011c0070b92 0x1bd422385ad04fe 0x6ec2fe40379656 0x192400487270dbe))) (q (q (w 0x88c11281d7006e 0x8a42ff87831332 0x1bd401e826109ba 0x2627e80111656) (w 0x11ac1a482f703c5 0x2d1430083710086 0x31455f800f0bd2 0x214c3c182610bfe)) (q (w 0x56c0108229105e 0x177c011848909fa 0x2cac31f8bff0c0a 0x83c000800b000e) (w 0x3e01680098012 0x8a43e8803f10a5 0x24000800b0816 0x600385c9001e)))) (q (q (q (w 0x1e00080550121 0x15ec004c0010121 0x3e16686028017 0x1172008c5a90011) (w 0x10a40528a290302 0x23b42fa825f0dc2 0x1d3c00440219112 0xb601087688047)) (q (w 0x20bc3c1881b015a 0x12a401bc0030026 0x2ab201ec0090046 0xdc393805b036a) (w 0x2430280110006 0xf402180310046 0x10c59f88b0807b 0x10244f08a610062))) (q (q (w 0x243c0018037108a 0x6d40cf403f8c0a 0x8a022cb570e4e 0x4401e8009007e) (w 0x7fc001839c8047 0x1472011c0010046 0x163430c8b63063e 0x1a9436284690a96)) (q (w 0x1b5c35185d50476 0x8cc31f86c9121e 0x181447c825b04ba 0xf60db89ff1656) (w 0x4ea01fc26111c1 0x18144ff890f04b6 0xbdc457404f836e 0x56c16388f7033a))))) (q (q (q (q (w 0x1dbc01e87a280af 0x1352038c0010f5a 0x54c12d8233063a 0x27fc083889d0582) (w 0x1c40cb87ab009e 0x1dbc3d184d10912 0x1ee400880010f5a 0x1c601180010f6a)) (q (w 0xd9c0408a590e29 0x1f3425388971606 0xf402840858046 0x1b9c48784a1003a) (w 0x12e42688b2b0c0a 0x8c24480110002 0x23a045c071010a 0x134423785cb031a))) (q (q (w 0x8c43a4408f8046 0x8ec056864f0436 0x96c12e87690dae 0x27fc37088f9009e) (w 0x212c3c181b70c6a 0x4042808b105e 0x23c26884890022 0x882038c0710046)) (q (w 0x2ec1568b97093e 0x3f4186808702c6 0x2912042c0230022 0x22e011808d1556) (w 0x51c4bc80ad0c55 0x122419a8785103a 0xa404285c709a2 0x2401184b90116)))) (q (q (q (w 0x3dc503408f80e2 0x10f425b875b0127 0x10bc014808f067e 0x12e404285c70116) (w 0x23e03880090046 0x166c35b867d0831 0x51c2af80810126 0x214c442837f04c2)) (q (w 0x10bc047881b0f06 0xcd4042808b0052 0x1c42e384d10912 0x8a042c0230012) (w 0x1c4004808503e2 0xc402180c680e3 0x46405d8a61121e 0x5c40088a970c0a))) (q (w 0x1532042c02308ea 0xcfc11a870f0752 0x2ab40da87150e52 0x2ec53080310086) (w 0x171c302890f010e 0x1c400884b9010a 0x42c0090046 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,15436537977),(2,24846642993039092099235815724867576661325478240270),(3,136355549855930),(4,1523894),(5,1523826),(6,4169432585602509176864),(7,70730646931632093517692974),(8,13893058606),(9,136354878382234),(10,74961924054142260064706606),(12,8523359635189950996526),(14,166042362306595),(15,138555109113911),(16,3689758674745876021277),(17,136354878578874),(18,309519165960705299321945604128),(19,102815948431406),(20,1753174),(21,284757040333796326963105349664),(22,614065412020182574572547358752),(25,16107380848),(26,129208120172658),(27,9150621008333281648672),(29,1179681),(30,164715775534348383814211575477639202488352),(31,37783396492987540009607200),(32,9731956782),(34,747790745763099768247554531342),(35,13892706350),(36,113259362508847),(37,12683968544),(38,1277980),(39,2292164855205975424868767131516960),(40,1966192),(41,62871780364720491245666350),(42,136355549855927),(43,7342980062129032182714003110715439),(45,129207314800791),(48,1761313),(51,1058466322378367130),(52,6752183920953607544861),(53,8043708243432174190624),(54,7859114700806605160584),(55,846820508149536170096974290966),(56,1117021914097205280),(57,1080982120619196528),(59,569518312129322200471960215577),(60,61147023404446352143336129903712403490),(62,12282175602),(63,2535583484941518327431333901778976),(66,74961481422358679183581216),(72,1490998),(73,12282208409),(77,307039356319764441765379637276),(81,136354878373990),(89,139100771557490),(90,871582331249684748320582844448),(95,9298276035065321242670),(97,63140865398124028221031242144504447048),(100,827020117203327869744820748302),(104,9150666024530091565088),(107,33),(108,623996741244247920398138277975),(115,85772108693537),(116,32438747373585),(119,1116995521522630702),(120,871585959134056323022274560032),(137,968390482010407065),(139,12081004712),(145,10200817688),(147,74962256289203565623631904),(148,87971266175022),(150,127004935774254),(151,8375664083211111284851),(152,127005875298350),(156,76170222400688169639215121),(162,106394769933687040634486816),(165,1062978719843835950),(166,562982392168710161),(170,1824026575273435208),(178,747805852612901954708832616486),(179,69521130518900802700566599),(182,129205167022126),(184,15503646889),(185,4612136397083970347034),(189,1585329197416046624),(190,1612415116274950179),(192,386577386038335467288713005502982875488282),(195,11031603344631304355874),(197,1837537374155546696),(200,84672462856238),(202,8634062628076712706202),(213,96768164479022),(220,1585329197147611168),(228,8892366574258851520558),(229,127004935594030),(230,132503030800430),(231,1085458779393343534),(240,132503365976118),(242,9150621006685558726806),(244,6936818037214422122542),(245,12148170866),(247,986402131404865678),(249,12550824050),(250,309521584070644009649606189088),(255,12214255649),(259,103916131229846),(260,75264192533156596651573363),(266,1085494515131858990),(268,7708211984171665776226566818062434),(270,7139717695721269608407908829364249),(271,1035945572240769113),(277,9150566908506461888537),(287,1837523629521952844),(294,120410080764018),(305,2535598340524442599377111775199264),(306,563016481592795165),(307,8855495628299160141870),(308,76171182000661426742878240),(309,15503941847),(317,102815746965618),(320,71032915316054894205812850),(327,68613440102104832433602606),(328,120408805449881),(329,14429692057),(330,12617998450),(331,8670987630975223283758),(332,14429937710),(335,9150404794864540024864),(336,128657558978720),(338,14698602610),(339,871585959134209479498089029664),(340,1360130521329647633),(346,1945599024791339022),(348,623996741724025426142506205216),(350,8523413693231168675886),(351,1035946125620854898),(352,1040445321496985632),(353,871585959134110398105921208352),(357,43435876941838),(360,1085462629361762350),(366,1139531116342124698),(368,1058470170803527726),(369,103916399558813),(370,10201727009),(374,116562259992721),(378,16375799922),(384,132503232192558),(393,8634112174271495790638),(394,136354609979506),(397,113809789468718),(403,623986464931942244692758552608),(405,1585314902959194137),(406,26391433527334),(411,103366643630194),(412,1058466322848104590),(413,297139765346391501690844233760),(417,4612194984015260409898),(421,1855549574513688593),(427,68724845707293),(437,11806479189566281744401),(438,39881505337842623694847602782835703855),(442,10537279534),(445,124258908258418),(448,14698094737),(449,972895730301067417),(451,25290982227991),(452,72846414752957380297039918),(457,8634062633025789968498),(461,9150666051479267893455),(465,1058448728715903022),(468,1286297),(470,14698569870),(471,8892393607402762928297),(472,8671005645374336647214),(475,10469359649),(476,463901001343385614),(477,126453501706273),(479,3547447),(483,7261870192064704909931283600498710),(489,1540278906820018198),(490,1121511768487010418),(494,479159448174896393712337958476783993282592),(501,247613398103517349159771635746),(503,1245217),(509,1058448727105191982),(513,136354006221005),(515,129205167038621),(517,15704342561),(521,113261979869231),(533,1121523314097201198),(539,96722588789159846658662432),(540,76171477148609492753768480),(548,871585959134056323021737222176),(549,1585333594590093344),(552,103366643630222),(559,193520221159456),(560,193519952724000),(561,704545),(567,129208120270962),(568,15705358563),(569,15436898419),(570,15705333875),(575,87971265364001),(577,9150666042132076609590),(582,614090803668837668371406192727),(584,74961001415156162498355282),(592,206724829847640),(594,74961887160647514367918126),(601,12282232986),(602,1139531114798792861),(603,136354072821850),(604,127007485534297),(607,10470228001),(612,6125881982252345275668867631603802),(613,8855486620552029077654),(617,1012672735236750122826550542370),(619,1117012560395837527),(620,202317723639856),(621,1035948325248549047),(623,9297996768450333007930),(625,47834259308566),(633,5719053667781245665309),(639,12282306606),(642,1121523315976249390),(645,136905640812658),(646,9297978734806208741408),(650,202317723639887),(652,76170222490771708669714464),(653,1080994218401956027),(662,134155586650226),(663,1080977172749492282),(668,871585959134110393701231083552),(669,15167840370),(674,134154512908402),(681,1085496717980688557),(682,136355885244595),(683,500954136914040568625366261630482141274144),(685,74961444434278448995188768),(690,115458788237401),(695,846827157241300861127171432503),(697,9150512904347959033914),(698,6937153599133337569508174022197303),(700,103915459821614),(701,1499250),(702,93469830922286),(704,1085494517078237230),(705,120409141239986),(707,563013732679901244),(709,1121520564580032626),(713,1035927981263011886),(715,8670987648019868377134),(716,100616052613262),(722,118207768829998),(725,1040432130646196270),(728,127008022913070),(729,127008023109746),(734,1139547610090455154),(742,842268247806033966),(743,13651153631026661179442),(744,1053945129088532527),(748,3449143),(749,9150422813659686715424),(750,1053945127477592111),(752,9298140883638609731611),(753,71032952232058840738758770),(755,3514641),(757,8597218666330316947502),(760,1058449279075696686),(763,14905419600110645796898),(767,68723436552224),(770,432),(771,14765744330),(776,113810192154670),(778,1504264403250921486),(780,1657386792527921199),(785,127005875183662),(786,136901412487222),(788,1053962723153895471),(790,84122707042350),(792,3350841),(793,1080943079433035808),(794,563012079788089376),(795,120409141239978),(796,113259361976353),(797,62128313196576),(802,176477790928928),(803,3547457),(804,10268844078),(806,1058448727104962606),(810,76170997447703980284264494),(818,8043618171435868438560),(820,100953275899619970961244239),(822,3514703),(825,4169432583403485921312),(829,113809990828177),(833,100954604024655382099607599),(834,623994324019996184319509495980),(840,9298001285247925452954),(842,102816485294234),(854,6174670880),(855,124259512311922),(860,1053921485226065969),(861,3416427),(862,3481963),(875,3449203),(880,3959816221),(885,120409074057386),(888,12322888959833657188366),(892,129207382008015),(895,16644489368),(897,517972787932512298),(898,119857237147681),(950,14698094734),(955,8486186877130685997079),(967,136351656935452),(970,4026925088),(975,1135020366264647741),(992,74961444560395731504414752),(1012,1666451723256750181),(1026,500915584819723041118006952914951292125218),(1028,131953610391664),(1034,1080977172481114166),(1039,119856968712247),(1053,68725584298016),(1073,9298086840444423700512),(1080,62126433763345),(1083,896344759624742151614636867626),(1089,9298240006267967594703),(1092,428),(1098,1441184319573041169),(1099,5906235424),(1100,113259898847287),(1102,544997682687893536),(1106,131955220938833),(1110,113261912719438),(1113,12550611086),(1117,8634116675671562698867),(1118,14765744338),(1126,1080983767806247005),(1127,126456051998822),(1131,118209782169742),(1133,106394770266968804477763616),(1136,37783396492987540009615392),(1138,12282282144),(1139,126458267287735),(1141,120410080772283),(1142,3514721),(1143,3481935),(1148,420),(1149,1139531116141191322),(1150,3481903),(1153,139100771688618),(1154,3449175),(1156,1499291),(1157,68725584363552),(1159,3547439),(1165,1117010367546597430),(1173,12550668441),(1183,1360149213027319846),(1188,1504280895992488006),(1194,6174736416),(1196,1585329197147226129),(1197,416),(1198,424),(1201,1135035759427665981),(1207,3481969),(1208,136354072313911),(1209,129206173802669),(1212,138553096110173),(1214,120407060586646),(1216,1053962723422486682),(1218,103366643867802),(1219,8486484158686758821927),(1221,15089999657227509891106),(1226,6973639401789924311054),(1227,9298145413631751454874),(1229,100948589850123809736286222),(1230,1135037413930401981),(1232,1116978479696125980),(1233,120960977617083),(1234,1117012564556595289),(1237,14020088512500852293692),(1248,14698561738),(1255,13355960682153647882282),(1256,8634112154473641828406),(1262,255041945181199821217651351566),(1263,106394622638973023098208288),(1264,136349844701274),(1266,131951059410991),(1268,871585959134110393705593700384),(1269,1035946125889749142),(1271,13577366650333239574576),(1272,3449191),(1276,120410617782426),(1277,14698070158),(1279,62126433886240),(1282,136353804386393),(1283,1499296),(1291,963883580156223566),(1299,68725382578205),(1301,481935743771099215),(1302,68725584314442),(1304,127007620407462),(1312,1053959970750283865),(1318,1540278906819895321),(1320,1532087),(1322,12550840477),(1328,12282183822),(1329,1080977172481056822),(1331,120407060521102),(1335,15503646766),(1342,1855545174051389472),(1345,1085494518957400233),(1347,103366643630231),(1353,65289373713508319360090256),(1355,9150666051479267508390),(1356,1585333595462623264),(1359,3514711),(1361,136351656837136),(1365,1728695),(1366,15975704609030874193934),(1368,1135020365459718225),(1369,1116981226327212048),(1372,12282232989),(1375,96723215973965194959642656),(1376,100616052621465),(1378,9298240006267967209642),(1381,1135039057962598461),(1398,1135033560404377661),(1404,9150404784419448447030),(1410,10738679823),(1411,14429905074),(1412,11806479219253095694365),(1416,8080367507011749019670),(1419,1139513522210095258),(1420,1053962723153895575),(1423,9150620988537844391975),(1426,9297978718315480530976),(1427,1441214007192444960),(1428,517964540790104090),(1429,413),(1433,10470162465),(1434,103366643679386),(1435,103366643679389),(1442,136353267761230),(1444,103367400792108542871592982),(1448,1135035763588415581),(1455,1035911484024758359),(1457,62129386946608),(1461,1135020366264770638),(1464,8043708236831480209423),(1465,1135024764043100249),(1471,1080981568514555993),(1473,963872585039945786),(1474,14698340512),(1478,1117024663345430617),(1480,1117012562409136157),(1483,1058466323049865370),(1487,12282208401),(1489,12550611089),(1492,932345738918305937),(1496,139100771582109),(1498,9298104854843604205600),(1502,563012083009577008),(1504,13577366650333239574575),(1512,1139531116678127770),(1520,136355549462640),(1522,1135026966689980494),(1523,138550948626493),(1530,120407060586638),(1534,38219483505848382429570116017480400910),(1554,563012082002780192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc4021890f0089 0x2144f08a610c0a 0x2403880110812 0x1324250802a810b) (w 0x2cac014890f0dce 0xcd41cd8a970c0a 0x1c423a81710912 0x8c25c80850012)) (q (w 0x2d4401f88468117 0x22c25c87cb0b8e 0xfe0118071010a 0x12da045c5c70115) (w 0x15c014802b0752 0x128404589790572 0x243c37386bb069e 0xb04595895b112e))) (q (q (w 0xcd425c803f0c0a 0x21401184890022 0x1140188a608047 0x1da448780ad0cf6) (w 0x1e0c40d80210c0a 0x21401187d1105e 0x2c00480710022 0x2ccc5d484be8047)) (q (w 0x7fc0728ab901ca 0x8e00080230057 0x7f403c403f8b92 0x21345bf890a808b) (w 0x18d43124057902e 0x4400087a30f6a 0x242453040238046 0x18140db8aad0062)))) (q (q (q (w 0x8c008808700a2 0x40154011807e 0xe9404d40118022 0x1c4c2d287308047) (w 0x2cac40a834b07e2 0x43da87b90906 0x29bc02a402b8022 0x20ec3d5402b8056)) (q (w 0xf7c104403f8f76 0x132c02ac08d112e 0x24046802b09fe 0x1d5a038c00914de) (w 0x1045cf88d709e6 0x22943b987ed0ff6 0x1714008807106b2 0x2daa038c0090056))) (q (q (w 0x1e650b8be50522 0x4e4040862d0e51 0x2d7a042c83f0e96 0xd5c2ab87610752) (w 0xcac03c80851076 0x1b2434988970d5a 0x22e444866d1656 0x1045f28a6716d5)) (q (w 0x14bc45287fb184a 0x2e0a047c01106b2 0x22c3118b73086e 0x2cac31f808f112e) (w 0x171403880290022 0x1c6004802b09a2 0x235c02088a500a9 0x13fc4f584cb00c6))))) (q (q (q (q (w 0x2404680110056 0x1e202ac0090b62 0x4444b86ad0b8a 0x256040862c80f3) (w 0x2403c85c5011d 0x134a03cc02b00aa 0x2145de818b0382 0xcac1f185c50116)) (q (w 0x5f431d817b0a2a 0x1b244f8807906b2 0xaf459588f90d26 0x1c423a80550052) (w 0x144004802b0022 0xc448488d68057 0x240468605155a 0xad202ac02b036e))) (q (q (w 0x56c01e4071955a 0x1fe43b987ed009e 0xf600880010f7e 0x6dc44e87830675) (w 0x122401e804f86b2 0x9a2003c02b000e 0xac00887bf0b8a 0x12bc3188236807b)) (q (w 0x2d8c195833b047e 0x7f453e83590c76 0x2cac36484d913fe 0x243c00e803d036e) (w 0x1624444860511da 0x402a8029000e 0x1e00580510056 0x1a2015c01109b5)))) (q (q (q (w 0xf638d870f04be 0x12fa02ac01111cd 0x2540948069815a 0x6dc0d0407981ca) (w 0x166401888e50232 0x23f400081ff01ca 0x1e425f800712ba 0x400381ff173e)) (q (w 0x39455c8b3280f3 0x1e4000800703fe 0x5542fb400780a2 0x17fc11782611356) (w 0x2162e4800680f3 0x22e2ff81b10439 0x642047c5c7000d 0x176a04ac0bb010e))) (q (q (w 0xdd404a8979006e 0x2563248009011e 0xa204bc0110871 0x24c008809703ca) (w 0x2aca049c0090102 0x37400187f906b6 0x3042308b1100ea 0xc9c59586930162)) (q (w 0x440158029140a 0x27a2015c0930012 0xac59580110d26 0xae04a808f0126) (w 0x1bd4225807903c1 0x1e9c3dc8b2b0d26 0x43d1876f0f5a 0x22a03cc011000e)))))) (q (q (q (q (q (w 0x1fe43a488530462 0xc3e8882f0f06 0x171c44488ed0702 0xf62045c011000e) (w 0x218c01483df1556 0x22c040897d012e 0x1e400880070b8e 0xdac393408f8056)) (q (w 0x107417b86830006 0x3c44ef80b10842 0x18fc045808f0ae6 0x2224595866d11da) (w 0x1e400880070b8e 0x8bc00240038056 0x8cc15481a1112e 0x1c5401c81b506b6))) (q (q (w 0x179c00887c50f7e 0x16302890f1112 0x22e38b80e90ead 0x4426f82910ae5) (w 0x171c01b82c2811f 0x22244768055000e 0xe015800300f2 0x19240e781310dfd)) (q (w 0xfaa015c0070082 0x10c4117842d07da 0x225c35681bf0376 0x171c1ad850d0f76) (w 0x1eb43d387b90e26 0x4400087a30ede 0xc0158a6f000e 0xde26f87d08057)))) (q (q (q (w 0x8d43a580fb140d 0x171c5cf803704ca 0x2e1201bc0070012 0x289c429405581f6) (w 0x1341358a05006e 0x15400385c7173e 0x8a001c0090006 0x225444b86ad0896)) (q (w 0x18fc34982cb0bfe 0x2cac01c81b506b6 0x1eb43d387b90e26 0x8e00880010f46) (w 0xde40ea85cf1561 0x159405d8b070cd2 0x218c045802907be 0x44040897d0892))) (q (q (w 0x23bc0478b2b0d26 0xde47c86d712ba 0x1a4c01b841301e1 0x102401180111656) (w 0x214c0a687268047 0x1c2e380230fa2 0x372001c02b0006 0x3ec1ef83d900c6)) (q (w 0x1f042ad8665011a 0x1cb439e80208047 0x861f889a51342 0x20cc3c285e10301) (w 0x1b8413289550d5a 0x171c026897917ce 0x8c59585f3000e 0xde0018009173e))))) (q (q (q (q (w 0x20bc3c1802d1035 0x2e7c0118037005b 0x104a011c0030012 0x2401580378022) (w 0x1f441f8800480c7 0x6d41ad8070800b 0xe0c01e82ab0072 0xf9401080290102)) (q (w 0x1ac002808b07be 0x1ac002802d0022 0xc015801100c6 0x7fa001c0230012) (w 0xedc07280011572 0xc0ff80370006 0x2ca438240058002 0x1c02a85c712f2))) (q (q (w 0x2b040508b3308c6 0x40ff80e5097e 0x604280050006 0x1cdc38686f10e81) (w 0x1cec5a487408007 0x2a7c03740058e6e 0x400540079112 0x2628c883e8003)) (q (w 0x932005c2390001 0x11cc008c001061a 0x86000830d05c2 0x23ec2aa851b0b81) (w 0x9f425a844105ba 0x1bfa011c001016e 0xae47d8bd10226 0x17c03682ed00a5)))) (q (q (q (w 0x106c0d786ff002e 0x16ec3ca829f022e 0x9c12c82770496 0x2a6442240178002) (w 0x268c17b84210e06 0xa400088eb00ca 0x5c051800104a6 0x1a4c47d802f0056)) (q (w 0x8c01381511656 0x65400040178002 0xae13a80008047 0x2016c16b0001) (w 0x7cc000402f82da 0xf605e8000806f 0x2029c0af0001 0x95400040558172))) (q (q (w 0x1ae129800080c7 0x2036c2570001 0x9e40004027804e 0x1c6495800080df) (w 0x203cc27b0001 0x18dc00040818b16 0x22e59a8000810b 0x2046c8b30001)) (q (w 0x2a1c000408f8b2e 0x25647580008127 0x2005c00b02c9 0x2c5c000409787aa) (w 0x26e52a80008133 0x204fc6af0001 0x261400040a38b9a 0x29e5d18000814b))))))) (q (q (q (q (q (q (w 0x2054ca510001 0x1a4400040ab83d2 0x2be59b8000815b 0x2058c5d10001) (w 0x17c400040b78bba 0x2ee1d180008173 0x205ec2970001 0xb8c00040c19632)) (q (w 0x31e0a58000818b 0x2066c6290001 0x154c00040cf88a2 0x3562c1800081a7) (w 0x206dc9030001 0x193400040e1825e 0x3ae32a800081d3 0x2076c2190001))) (q (q (w 0x129400040f1862a 0x3d634a800081e7 0x2077c0ef0001 0x1bac00040f99762) (w 0x2ce059800081fb 0x2080c1c90001 0xa640004103866e 0x5600a8000820b)) (q (w 0x200cc0190001 0x7b4000410784ce 0x43e14780008213 0x2089c3b10001) (w 0x101c000411587f6 0x1ce03980008233 0x45a000c2950001 0x5cc3b2411b8afa)))) (q (q (q (w 0x4763bf8827109a 0x27443dd8af90a91 0x4963818844823f 0x27e42f583410711) (w 0xc0408b811b083e 0x8c07a806d00ca 0x243fd40f58202 0x406025806a8013)) (q (w 0x30a01fca63007d 0x1ed43d9835f09ee 0x11cc04740c38f5a 0x46e4b887aa811f) (w 0x4ae3f98b5102f5 0x22f406e80cb01d5 0x2e4032805d0b72 0xf405e80bb018e))) (q (q (w 0xf9400b80f281d7 0xc6c03a8b11171a 0x3ac2e3803d0052 0x3ba00bc473020a) (w 0x260424183ad0452 0x3ac01e85c7002e 0x20f200bc473020a 0x3d40a88229024a)) (q (w 0x7bc04882f70b96 0x11cc075803d008e 0xea42ba40f3802e 0x3bc08f844907ca) (w 0x241436b86930322 0x2cac1bc805f075a 0x5c079898111f2 0x414075803d0052))))) (q (q (q (q (w 0x1844150401788e6 0xf4075801701ca 0x11c089401788e6 0x5c18980eb811e) (w 0x8a424140f3820a 0x3ac01485c7091a 0x7d442340f5820a 0xea42b74113908a)) (q (w 0xbec5158a2d12f2 0x46c1bf811f0226 0x3d429c82a70a46 0x2cac34989050052) (w 0x3ac47c86d70fd2 0x3ce00b80f3020a 0x1a07ac1050625 0xa40ff822b070e))) (q (q (w 0x1e08280eb01ea 0xf9422a837f0921 0x102c014800709ae 0x41407580f301ea) (w 0x1540744007802e 0x1c0784017800e 0x11fa003c01708e2 0x154009401781ca)) (q (w 0x3ce08480ba81d7 0x87a003c0eb000d 0x2c4435e8a41139e 0x1db41bd802912ba) (w 0x4142c9805d02a2 0xbdc03a802108e2 0xc6c02f804703de 0x17245624021807a)))) (q (q (q (w 0x2f4063841b0b7e 0x2ec05c847300ca 0xf4003802f01d2 0x2e62e28006805f) (w 0x6c14e8311132d 0x218c08683df013a 0xc4be80b9015a 0x6440188091149a)) (q (w 0xde40328059075a 0xf401489810182 0x4144448a9f0cda 0x285a00dc021005e) (w 0xa42718b1102ce 0x11c08a800e8043 0x23c074400f820a 0x1724452402f801e))) (q (q (w 0x2761f38076811f 0x3dc4bc808f0d59 0x38c01880410006 0x2224336800701ba) (w 0xa400d800f013a 0x12001c0b9020a 0x274001807500f6 0x4144448a9f0052)) (q (w 0x4aa001c01b001e 0x32402885610b0e 0xc402085bd0a5a 0x9642e480e3006e) (w 0x19b4001853b0206 0x1c59588890d26 0x6c007802f08e2 0x164bc86ac8007)))))) (q (q (q (q (q (w 0x15400b80550005 0x7ac04c40038152 0x9640a88062800f 0x1c5c1a1871a801f) (w 0x1c8407687290d72 0x10d4470401b8e52 0x1ee43dd87511236 0x23e4ce853c805f)) (q (w 0x9c00a80b30b95 0x2ccc14f40998006 0x40c02882590132 0x9c00a81170396) (w 0x31403140998006 0x11c2bc8062813b 0x6406d85ca8167 0x2e60018099020a))) (q (q (w 0x2f607281291665 0x26604c80b900f1 0x172a05cc05f0635 0x2640888015000e) (w 0x2ed2003c0550006 0x4540328041114a 0x2cc2e280bb0232 0x560828019004e)) (q (w 0x12032c0410145 0x54011809d114a 0x2cc08580070b8a 0x64032802700aa) (w 0x15400b8003020a 0x24c0d7804a800b 0x4b4023831b0356 0x25240d540158006)))) (q (q (q (w 0x19b435e81af10ee 0x964444895d0f2a 0xb9400a88a502a2 0xaac08182830752) (w 0x10ac0e5812d08ca 0x1c2e281170a0a 0x9c0018005020e 0x10417a80e2802b)) (q (w 0x1bd40e1801a802f 0x1444ae86bd1656 0x2f43ca4017802e 0x43c05c8259002e) (w 0x25c28580ab08ca 0x54400a810d0102 0x1408380070b8a 0x15400280790006))) (q (q (w 0x1bc114802e800b 0x3bc06d806304b2 0x41400c802705a2 0x18c03780e6800f) (w 0x172400380e500e2 0x64013805500ca 0x1e00281050006 0xa74518808f0001)) (q (w 0x7342c080470592 0x45c09682150986 0x172405f8105004e 0x1400180070b8e) (w 0x5402a8078802b 0x19242244015800e 0x2e444488ed0dfe 0xac0f5820d0a8a))))) (q (q (q (q (w 0x414014810d0156 0x1c2e385c9002a 0x2ac01580bd000a 0x15400a810d000e) (w 0x3cc02388ba800b 0x6401380550b56 0xc0028131020a 0x261a001c0050af6)) (q (w 0x61c005400587ba 0x3c196400782f2 0x894003893e8017 0x484003c1b713fe) (w 0x257447e819e801f 0x5e1e383d2802b 0x11200ac0310029 0x6659589ff0d92))) (q (q (w 0x1864413401b8fe6 0x2c2011c47b08fa 0x14f2013c0030212 0x12406f402b83a2) (w 0x33c0a88014805f 0x10612c801580c6 0xc02881b713fe 0x27fc0bd879e808b)) (q (w 0x25e4444811d11da 0x1e52025c053008f 0x2c2439540418082 0x18e113874b0e8a) (w 0x12fa022c0550089 0x39407c8b33014e 0x11606b804480cb 0x49c244804f1689)))) (q (q (q (w 0x29c024808c809f 0x117c44e8b908093 0x1be44488ed0f1e 0x23b403788cd08bd) (w 0x544042406f9112 0x243c593819f04b2 0x172402240798c8e 0xc02486ff010b)) (q (w 0xf9c1e38730811b 0x845888a17043e 0x27c430283bf0052 0x171c022402191f2) (w 0xa450280d8811f 0x81c2e380ac8127 0x42405280870826 0x23604680450006))) (q (q (w 0x1724201810d1525 0x171c2228283053a 0x3744b980cb01fe 0x10c1ca838f00b2) (w 0x16c18686f9012a 0x1bfa02cc339172e 0xa1400a405b80f6 0x18143238abf04b2)) (q (w 0x38c02180158b92 0x11404680030112 0x1ca40fa871a812b 0x38c0da80430e4e) (w 0x1fa4042805b0082 0x23c04a88f90dae 0x114291800300b2 0x2c2020c4d1011a)))))))) (q (q (q (q (q (q (w 0x106020800300ba 0x10c02280150005 0x56046804101c6 0x45c0708a830025) (w 0x424103806d005a 0x1142e48087014a 0x5a009c015004e 0x15400940158566)) (q (w 0x130401581168027 0x1394033809b06e6 0x3f425f89c1005a 0xbc02e804900be) (w 0x39406e80450006 0x12404940178026 0x4c030800300ca 0x12cc00b80450b92))) (q (q (w 0xeba00bc01301ca 0x270403384e506e6 0xee45af402783a2 0x26c08b802700ee) (w 0x12402f84bf0246 0x1b40a8808703fe 0x11cc069802f00ba 0x118c0228003002e)) (q (w 0x39406e80df0062 0x1ec04940178026 0x37402280650b92 0x1840728017019a) (w 0x39425980030026 0xea00bc0550026 0x9e07280df0086 0x4c00b802b80aa)))) (q (q (q (w 0x5e23780f08027 0xc11380150e81 0x564f889050bb2 0x2da01ac0130069) (w 0x4c00184bf00a6 0x10621086068077 0x1ac03680311329 0x12a021c00301c6)) (q (w 0xd415f40458142 0x27a01ac0890026 0xa024c01308de 0x35412c83ef13fe) (w 0xf401080028097 0x14402e804a8043 0x844cd81b88097 0x1a7c337802906b2))) (q (q (w 0xc07281b700f2 0xf406e89fb0062 0x22b4010c04b1012 0x178a025c0350092) (w 0x1a1408b829d098e 0xa042378081005a 0x5434b402d88de 0xfbc1ac803f11b6)) (q (w 0xfc4ee8776802b 0x38c072803106b2 0x6dc00a807501ba 0x11a00ac8090006) (w 0x540508053097e 0x1714025802d115a 0xc00980350052 0x5e0098016805b))))) (q (q (q (q (w 0xfbc01ac1270005 0xe4a00bc02d002e 0x20ec3a5402d807a 0x1841ac8227103e) (w 0x1714048802d1132 0xb6009801700e6 0x25bc3d989ef0f75 0x6dc1958699044e)) (q (w 0x1cb419d404786b2 0x11e0db8359008e 0x11c3b9801b0ff5 0x11400a401b836e) (w 0x202400d84890042 0x5c2c4803b0b8a 0x5601680290006 0x1dcc3fd807f0fe5))) (q (q (w 0x202404880150fda 0xc009803b0b8a 0x1bfc2e486ff002e 0x11bc44140158152) (w 0x8944c5823e802f 0x944ff890b0a02 0x1cf4396874b0e76 0xc00b8057044e)) (q (w 0xa42e485c50912 0x6dc00c40178026 0x1cb43a587450e86 0x16242448017044e) (w 0xc2d985c90b8a 0x4c00a857b0122 0x612c8000802f 0x5c009857b0dfd)))) (q (q (q (w 0x460098010802f 0x89c11180070e89 0x74029867b000a 0x1b2448780630046) (w 0x2cac302863f0d26 0x4c2bd809109a2 0x5400880170006 0x2da00cc5c50b92)) (q (w 0x6e0098003007a 0x2c31940218032 0x14c33d800513ca 0x4c2e4857b00c6) (w 0x8459586930c7e 0x5c00180150b8a 0x12b40c580c2800b 0x2f0430c898b164a))) (q (q (w 0x1ed411884f704c6 0x1ec43d587bb0f66 0x8c00e80050e62 0x181436486f5121e) (w 0xc2c4857b1656 0x171401080130b92 0x15ec37f8019002e 0x1a401340058026)) (q (w 0x2c22002c015000a 0x12005c4350c8a 0xbdc020401580e2 0x19bc34f861508be) (w 0xd9c01c81b700f2 0x9cc3498144802f 0xcc00cc9ff1656 0x3ec07b8979009a)))))) (q (q (q (q (q (w 0xc2e28049002a 0x132010c01b000a 0x3dc012c9790032 0x14001801501f6) (w 0x2ba00ac5c50042 0x54028402181ee 0x1cc2d9804e802b 0x9e00a80130006)) (q (w 0x1407d80550115 0x25641f18804805b 0x8941118aa306ce 0x1b2434981b70452) (w 0x2440168be11656 0x34447e8259003a 0x1224013802912ba 0x1200ac003002a))) (q (q (w 0x455f4027814e 0x4c0018b2b0c7e 0x35c00a85c9004e 0x56029802e8003) (w 0xb600280f701f1 0xbe2e280010069 0x20c01b80550085 0x402019c0050026)) (q (w 0x1a01ac013006e 0x117c34f8223121e 0x1e0c58f87691722 0x233a003c7b9105e) (w 0x1c1f286730956 0x1c1b38aa2800f 0x4401484d113ca 0x9c4f2802d0066)))) (q (q (q (w 0xbc00080030b8a 0x2f82003c5c517c2 0x6c0378aa306ce 0x17140168007004e) (w 0x3c04840078006 0xa3400e8aed03fa 0x1a7c23d8647121e 0xa4c001845f001a)) (q (w 0xa4c1528979000a 0x279400984d1000a 0xc0008007004e 0x1d5c00b870e801b) (w 0xc44388bfc801f 0x3dc0578bf504b2 0xc0058005001e 0x2dc44ee87ea8017))) (q (q (w 0x20ec005803f1026 0x279400680290012 0x1c01388a50006 0xdb401440098002) (w 0x4c452800900e6 0xc000802713ca 0x2e02980348013 0xc01389e5004a)) (q (w 0x2600480070022 0x24319800b1595 0x1c001802713ca 0x6403f876a8013) (w 0x4c4bc8963016a 0x8c59586930c66 0x2e001895d12de 0x2b2a006c0210009))))) (q (q (q (w 0x96400e800d0016 0x1c4ae863311fa 0x6c00180270012 0x14c58240078012) (w 0x2ccc31c88a513ba 0xac01383bb13ca 0x1c072846303fe 0x171c000c0010006)) (q (w 0x9cc00f87ba800f 0x2afc12c800d0f1e 0x1c2e486050c8e 0x601380010006) (w 0x2ccc072802b0029 0x1f400180270002 0x50026 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  intro h28 h31 h32 h48 h55 h59 h61 h67 h69 h73 h79 h95 h96 h97 h111 h112 h119 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4117,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u28 (R u18 Z1303 18) 28),Z2269,Z3495⟩,⟨(R u79 Z544 79),Z1546,(R u98 (R u82 Z2577 82) 98),Z3722⟩,⟨(R u18 (R u1 Z833 1) 18),Z1874,Z2767,Z3881⟩,⟨(R u18 Z1088 18),(R Z2086 u9 9),Z3001,Z4011⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4142,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1393 u95 95) u123 123),Z2329,Z3547⟩,⟨Z618,(R u98 Z1737 98),(R (R Z2641 u119 119) u123 123),Z3765⟩,⟨Z935,(R u34 Z1918 34),Z2805,Z3913⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3194,Z4033⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4158,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1464,Z2365,Z3615⟩,⟨Z671,Z1777,Z2679,Z3813⟩,⟨(R u18 Z983 18),Z1988,Z2920,Z3934⟩,⟨(R u32 Z1200 32),Z2166,(R Z3228 u125 125),Z4054⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u32 Z1504 32),(R (R u48 Z2460 48) u64 64),Z3661⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1824,(R (R Z2726 u55 55) u61 61),Z3848⟩,⟨Z1044,(R u48 Z2026 48),Z2965,Z3955⟩,⟨(R Z1259 u9 9),(R u48 Z2224 48),Z3341,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4121,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1323 82),Z2276,Z3505⟩,⟨(R u79 (R u73 Z551 73) 79),(R u32 Z1620 32),Z2594,Z3737⟩,⟨(R u18 (R Z900 u2 2) 18),Z1881,Z2778,Z3885⟩,⟨(R u82 Z1103 82),Z2093,Z3071,Z4018⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4146,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 (R u28 Z1401 28) 32),(R u48 Z2333 48),Z3574⟩,⟨(R (R Z639 u9 9) u15 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3786⟩,⟨Z941,(R u98 Z1937 98),Z2875,Z3917⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2132 34),(R (R Z3198 u61 61) u64 64),Z4039⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4162,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R (R Z1473 u31 31) u61 61),(R u63 (R u48 Z2388 48) 63),Z3620⟩,⟨Z709,(R (R Z1794 u67 67) u97 97),Z2692,Z3826⟩,⟨(R u82 Z999 82),(R (R Z2008 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z3938⟩,⟨Z1212,Z2179,(R u128 (R u127 Z3295 127) 128),Z4059⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z1509,Z2511,Z3680⟩,⟨(R u32 Z791 32),(R u98 Z1829 98),(R (R Z2747 u119 119) u125 125),Z3859⟩,⟨Z1053,Z2040,Z2971,Z3959⟩,⟨Z1268,(R u48 Z2235 48),Z3399,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4126,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u28 Z1343 28),(R Z2300 u61 61),Z3524⟩,⟨(R u28 Z581 28),(R u34 (R u1 Z1666 1) 34),(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨(R u82 Z910 82),(R (R Z1901 u69 69) u97 97),Z2783,Z3900⟩,⟨(R u82 Z1113 82),(R u73 Z2100 73),(R u28 Z3091 28),Z4024⟩⟩,⟨⟨⟨Z300,Z4150,Z300,Z300⟩,(R u32 (R u28 Z1411 28) 32),(R u48 Z2343 48),Z3587⟩,⟨(R u79 Z648 79),Z1756,Z2655,Z3792⟩,⟨Z961,(R u98 Z1948 98),(R (R Z2883 u55 55) u64 64),Z3923⟩,⟨(R u32 Z1184 32),(R u98 Z2148 98),(R u128 Z3214 128),Z4044⟩⟩,⟨⟨⟨Z399,Z4166,Z399,Z399⟩,(R (R Z1495 u95 95) u125 125),(R u63 Z2399 63),Z3637⟩,⟨Z722,(R u34 Z1800 34),Z2700,Z3832⟩,⟨Z1023,(R u48 Z2013 48),Z2946,Z3944⟩,⟨Z1227,(R Z2195 u59 59),Z3325,Z4063⟩⟩,⟨⟨Z498,(R u32 Z1515 32),(R (R Z2537 u81 81) u97 97),Z3697⟩,⟨(R u48 Z795 48),(R u98 Z1840 98),(R Z2751 u125 125),Z3866⟩,⟨(R (R Z1072 u69 69) u81 81),Z2047,Z2989,Z3985⟩,⟨(R u73 Z1277 73),(R u48 Z2242 48),Z3449,Z4108⟩⟩⟩,⟨⟨⟨⟨Z185,Z4130,Z185,Z185⟩,(R (R Z1388 u92 92) u95 95),(R Z2324 u111 111),Z3540⟩,⟨Z613,(R u34 Z1720 34),Z2623,Z3761⟩,⟨Z917,(R u34 Z1910 34),Z2793,Z3907⟩,⟨Z1130,(R u73 Z2109 73),Z3111,Z4029⟩⟩,⟨⟨⟨Z310,Z4154,Z310,Z310⟩,Z1447,Z2361,Z3595⟩,⟨(R u79 (R u73 Z656 73) 79),Z1766,Z2670,Z3801⟩,⟨(R u18 Z971 18),(R Z1979 u55 55),(R u128 Z2902 128),Z3929⟩,⟨Z1192,(R u98 Z2157 98),(R u128 Z3218 128),Z4048⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1500,(R u48 Z2453 48),Z3644⟩,⟨(R u79 Z761 79),(R u34 Z1811 34),Z2719,Z3839⟩,⟨Z1037,(R u48 Z2019 48),(R (R Z2959 u123 123) u125 125),Z3950⟩,⟨Z1239,(R (R Z2219 u111 111) u123 123),Z3333,Z4083⟩⟩,⟨⟨Z532,Z1534,(R u34 (R u18 Z2551 18) 34),Z3716⟩,⟨(R u79 Z805 79),Z1854,Z2756,Z3875⟩,⟨(R u18 Z1081 18),Z2064,Z2994,Z4002⟩,⟨(R u28 (R u18 Z1290 18) 28),Z2257,Z3488,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4118,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1306 18),(R Z2270 u112 112),Z3496⟩,⟨(R u79 Z545 79),(R Z1552 u96 96),(R u98 (R u82 Z2583 82) 98),Z3726⟩,⟨(R u18 (R u1 Z836 1) 18),Z1875,Z2768,Z3882⟩,⟨(R u18 Z1089 18),(R Z2088 u9 9),Z3015,Z4013⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4143,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 (R u28 Z1395 28) 32),(R u48 Z2330 48),Z3553⟩,⟨Z626,(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3773⟩,⟨Z936,(R u34 Z1922 34),Z2859,Z3914⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2126 34),Z3195,Z4034⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4159,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1469 u31 31) u61 61),(R Z2377 u112 112),Z3617⟩,⟨Z674,Z1778,Z2680,Z3816⟩,⟨(R u28 (R u18 Z985 18) 28),Z1991,Z2921,Z3935⟩,⟨(R u32 Z1202 32),Z2170,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4055⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1506,(R (R u48 Z2461 48) u64 64),Z3665⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1826 98),Z2732,Z3849⟩,⟨Z1046,(R u48 Z2028 48),Z2966,Z3956⟩,⟨Z1262,(R u48 Z2228 48),Z3357,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4122,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1331 82),Z2281,Z3517⟩,⟨(R u73 Z554 73),(R u32 (R u28 Z1623 28) 32),Z2597,Z3739⟩,⟨(R u82 Z906 82),Z1886,Z2779,Z3886⟩,⟨(R u82 Z1107 82),(R u73 Z2094 73),Z3085,Z4020⟩⟩,⟨⟨⟨Z247,Z4147,Z247,Z247⟩,(R u28 Z1404 28),Z2339,Z3575⟩,⟨(R (R Z640 u9 9) u15 15),Z1746,Z2652,Z3787⟩,⟨Z948,(R u98 Z1938 98),Z2878,Z3918⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),(R (R Z3199 u61 61) u64 64),Z4040⟩⟩,⟨⟨⟨Z353,Z4163,Z353,Z353⟩,Z1478,(R u63 (R u48 Z2390 48) 63),Z3632⟩,⟨Z713,(R (R Z1795 u67 67) u97 97),Z2696,Z3829⟩,⟨(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z3939⟩,⟨Z1214,Z2185,(R u128 (R (R Z3316 u96 96) u112 112) 128),Z4060⟩⟩,⟨⟨(R u73 Z486 73),Z1510,Z2512,Z3684⟩,⟨(R u48 Z792 48),(R u98 Z1836 98),(R (R Z2748 u119 119) u125 125),Z3860⟩,⟨Z1058,Z2041,Z2972,Z3960⟩,⟨(R u73 Z1271 73),(R u48 Z2236 48),Z3417,Z4104⟩⟩⟩,⟨⟨⟨⟨Z141,Z4127,Z141,Z141⟩,(R u28 Z1344 28),(R Z2302 u61 61),Z3525⟩,⟨Z598,(R u34 (R u1 Z1668 1) 34),(R (R Z2616 u55 55) u59 59),Z3758⟩,⟨(R u82 Z912 82),(R (R Z1903 u69 69) u97 97),Z2787,Z3901⟩,⟨(R u82 Z1115 82),Z2102,(R (R Z3092 u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨Z303,Z4151,Z303,Z303⟩,(R u32 (R u28 Z1412 28) 32),(R u48 Z2344 48),Z3589⟩,⟨(R u73 Z650 73),Z1763,Z2656,Z3794⟩,⟨(R (R Z964 u67 67) u81 81),Z1955,(R (R Z2884 u55 55) u64 64),Z3924⟩,⟨(R u32 Z1187 32),(R u98 Z2151 98),(R u128 Z3215 128),Z4045⟩⟩,⟨⟨⟨Z402,Z4167,Z402,Z402⟩,(R (R Z1496 u95 95) u125 125),(R u48 Z2446 48),Z3639⟩,⟨(R u79 Z751 79),(R u34 Z1801 34),Z2706,Z3833⟩,⟨Z1025,Z2014,Z2947,Z3945⟩,⟨(R Z1234 u96 96),(R Z2196 u59 59),Z3327,Z4064⟩⟩,⟨⟨(R Z511 u66 66),(R u32 Z1516 32),(R (R Z2538 u81 81) u97 97),Z3703⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),Z3868⟩,⟨(R (R Z1074 u69 69) u81 81),Z2056,Z2990,Z3993⟩,⟨(R u73 Z1280 73),Z2247,Z3451,Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4131,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3542⟩,⟨(R Z614 u92 92),(R u34 (R Z1729 u2 2) 34),Z2624,Z3762⟩,⟨Z922,(R u34 Z1911 34),Z2800,Z3908⟩,⟨Z1132,Z2117,(R u128 Z3114 128),Z4030⟩⟩,⟨⟨⟨Z316,Z4155,Z316,Z316⟩,Z1452,Z2362,Z3596⟩,⟨(R u79 (R u73 Z657 73) 79),Z1768,Z2671,Z3803⟩,⟨(R u28 (R u18 Z972 18) 28),(R Z1982 u55 55),(R u128 Z2903 128),Z3930⟩,⟨(R u32 Z1196 32),(R u98 Z2160 98),(R u128 Z3219 128),Z4049⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u32 Z1501 32),(R (R u48 Z2456 48) u64 64),Z3649⟩,⟨(R (R u79 Z772 79) u111 111),(R u34 Z1813 34),(R (R Z2721 u55 55) u61 61),Z3841⟩,⟨Z1038,(R u48 Z2020 48),(R (R Z2960 u123 123) u125 125),Z3951⟩,⟨Z1242,(R (R Z2221 u111 111) u123 123),Z3335,Z4088⟩⟩,⟨⟨(R u79 (R u73 Z539 73) 79),Z1535,(R u34 (R u18 Z2557 18) 34),Z3718⟩,⟨(R u79 Z808 79),Z1866,Z2757,Z3878⟩,⟨(R u18 Z1082 18),Z2065,Z2995,Z4005⟩,⟨(R u18 Z1297 18),Z2258,Z3489,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4119,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1308 18),(R Z2271 u112 112),Z3498⟩,⟨Z548,(R u32 (R u28 Z1617 28) 32),(R u98 (R u82 Z2586 82) 98),Z3733⟩,⟨(R u18 (R u1 Z838 1) 18),Z1877,Z2773,Z3883⟩,⟨(R u18 Z1094 18),(R Z2089 u9 9),Z3016,Z4015⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4144,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 (R u28 Z1399 28) 32),(R u48 Z2331 48),Z3559⟩,⟨Z628,(R u98 Z1740 98),(R (R Z2645 u119 119) u123 123),Z3774⟩,⟨Z937,(R u98 Z1932 98),Z2871,Z3915⟩,⟨Z1167,(R u34 Z2128 34),Z3196,Z4036⟩⟩,⟨⟨⟨Z336,Z4160,Z336,Z336⟩,(R (R Z1470 u31 31) u61 61),(R Z2381 u112 112),Z3618⟩,⟨Z694,Z1780,Z2681,Z3817⟩,⟨(R u18 Z986 18),Z1997,Z2922,Z3936⟩,⟨Z1205,Z2172,(R u128 (R u127 Z3291 127) 128),Z4057⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1507,Z2488,Z3668⟩,⟨Z777,(R u98 Z1827 98),Z2736,Z3854⟩,⟨Z1048,(R u48 Z2029 48),Z2968,Z3957⟩,⟨Z1265,(R u48 Z2229 48),Z3382,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4123,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1332 82),(R Z2297 u61 61),Z3519⟩,⟨(R u79 Z557 79),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2598,Z3745⟩,⟨(R u82 Z907 82),Z1892,Z2781,Z3895⟩,⟨(R u82 Z1108 82),Z2096,(R u28 Z3086 28),Z4022⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4148,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 (R u28 Z1406 28) 32),(R u48 Z2341 48),Z3579⟩,⟨(R u79 (R u73 Z645 73) 79),Z1751,Z2653,Z3789⟩,⟨Z950,(R u98 Z1942 98),(R (R Z2880 u55 55) u64 64),Z3920⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2137 34),(R (R Z3200 u61 61) u64 64),Z4042⟩⟩,⟨⟨⟨Z377,Z4164,Z377,Z377⟩,Z1490,(R u63 Z2394 63),Z3633⟩,⟨Z716,(R (R Z1796 u67 67) u97 97),Z2697,Z3830⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z3941⟩,⟨Z1215,(R Z2191 u59 59),Z3317,Z4061⟩⟩,⟨⟨(R u73 Z489 73),(R u32 Z1513 32),Z2513,Z3686⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1837 98),(R Z2749 u119 119),Z3861⟩,⟨Z1064,Z2043,Z2977,Z3981⟩,⟨(R u73 Z1273 73),(R u48 Z2240 48),Z3441,Z4106⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4128,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u28 Z1349 28),Z2307,Z3536⟩,⟨Z604,(R u34 (R u1 Z1669 1) 34),(R (R Z2619 u55 55) u59 59),Z3759⟩,⟨(R u82 Z914 82),Z1905,Z2788,Z3902⟩,⟨(R u82 Z1120 82),(R u73 Z2103 73),(R u128 Z3108 128),Z4027⟩⟩,⟨⟨⟨Z306,Z4152,Z306,Z306⟩,(R u32 (R u28 Z1413 28) 32),(R u48 Z2345 48),Z3591⟩,⟨(R u73 Z651 73),Z1764,Z2664,Z3799⟩,⟨(R (R Z967 u67 67) u81 81),Z1958,(R u128 Z2899 128),Z3926⟩,⟨(R u32 Z1190 32),(R u98 Z2152 98),(R u128 Z3216 128),Z4046⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1497 u95 95) u125 125),(R u48 Z2448 48),Z3641⟩,⟨(R u79 Z752 79),(R u34 Z1802 34),Z2707,Z3835⟩,⟨Z1027,(R u48 Z2016 48),Z2948,Z3947⟩,⟨Z1235,Z2198,Z3328,Z4079⟩⟩,⟨⟨Z512,Z1532,(R (R Z2539 u81 81) u97 97),Z3704⟩,⟨(R u48 (R u32 Z797 32) 48),Z1850,Z2753,Z3873⟩,⟨Z1076,(R Z2059 u112 112),Z2991,Z3995⟩,⟨(R Z1283 u81 81),Z2252,Z3456,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),Z4132,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3543⟩,⟨(R Z615 u92 92),(R u98 Z1735 98),Z2630,Z3763⟩,⟨Z926,(R u34 Z1916 34),Z2802,Z3911⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),(R (R Z3121 u92 92) u123 123),Z4031⟩⟩,⟨⟨⟨Z319,Z4156,Z319,Z319⟩,Z1453,Z2363,Z3613⟩,⟨(R u79 Z660 79),Z1769,Z2673,Z3806⟩,⟨(R u18 Z973 18),(R Z1983 u55 55),(R Z2908 u119 119),Z3932⟩,⟨(R u32 Z1197 32),(R u98 Z2161 98),Z3222,Z4051⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u32 Z1502 32),(R (R u48 Z2458 48) u64 64),Z3651⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u34 Z1814 34),(R (R Z2722 u55 55) u61 61),Z3842⟩,⟨Z1039,Z2021,(R (R Z2961 u123 123) u125 125),Z3953⟩,⟨Z1248,(R (R Z2222 u111 111) u123 123),Z3337,Z4091⟩⟩,⟨⟨(R u73 Z541 73),Z1536,(R u34 (R u18 Z2560 18) 34),Z3719⟩,⟨Z814,Z1867,Z2761,Z3879⟩,⟨(R u18 Z1083 18),Z2070,Z2997,Z4007⟩,⟨(R u28 (R u18 Z1299 18) 28),Z2259,Z3491,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4120,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1319 82),(R Z2275 u112 112),Z3503⟩,⟨(R u79 (R u73 Z550 73) 79),(R u32 (R u28 Z1618 28) 32),(R u98 (R u82 Z2587 82) 98),Z3735⟩,⟨(R u18 (R u1 Z840 1) 18),Z1880,Z2776,Z3884⟩,⟨(R u18 Z1095 18),Z2091,Z3017,Z4017⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4145,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 (R u28 Z1400 28) 32),(R u48 Z2332 48),Z3572⟩,⟨Z638,(R u98 Z1742 98),(R (R Z2646 u119 119) u123 123),Z3784⟩,⟨Z938,(R u98 Z1936 98),Z2872,Z3916⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),Z3197,Z4038⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4161,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1471 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3619⟩,⟨Z695,Z1789,Z2682,Z3823⟩,⟨(R u82 Z997 82),(R (R Z2005 u111 111) u119 119),Z2932,Z3937⟩,⟨Z1211,Z2174,(R u128 (R u127 Z3292 127) 128),Z4058⟩⟩,⟨⟨(R u73 Z455 73),Z1508,Z2499,Z3670⟩,⟨(R u48 Z790 48),(R u98 Z1828 98),Z2745,Z3858⟩,⟨Z1051,(R u48 Z2031 48),Z2969,Z3958⟩,⟨(R u73 Z1267 73),(R u48 Z2230 48),Z3397,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4125,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1341,(R Z2299 u61 61),Z3521⟩,⟨(R u28 Z571 28),(R u34 (R u1 Z1663 1) 34),Z2604,Z3749⟩,⟨(R u82 Z909 82),(R (R Z1900 u69 69) u97 97),Z2782,Z3896⟩,⟨(R u82 Z1109 82),(R u73 Z2097 73),(R u28 Z3087 28),Z4023⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4149,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 (R u28 Z1407 28) 32),(R u48 Z2342 48),Z3582⟩,⟨(R u79 Z647 79),Z1752,Z2654,Z3791⟩,⟨Z952,(R u98 Z1943 98),(R (R Z2881 u55 55) u64 64),Z3922⟩,⟨Z1182,(R u98 Z2145 98),(R (R Z3201 u61 61) u64 64),Z4043⟩⟩,⟨⟨⟨Z378,Z4165,Z378,Z378⟩,(R Z1494 u95 95),(R u63 Z2396 63),Z3635⟩,⟨Z720,Z1799,Z2699,Z3831⟩,⟨(R u82 Z1012 82),Z2011,(R (R Z2938 u59 59) u61 61),Z3943⟩,⟨Z1218,(R Z2193 u59 59),Z3318,Z4062⟩⟩,⟨⟨(R u73 Z492 73),(R u32 Z1514 32),Z2525,Z3688⟩,⟨(R u32 Z794 32),(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),Z3863⟩,⟨(R (R Z1070 u69 69) u81 81),Z2044,Z2978,Z3983⟩,⟨Z1274,(R u48 Z2241 48),Z3447,Z4107⟩⟩⟩,⟨⟨⟨⟨Z184,Z4129,Z184,Z184⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3538⟩,⟨(R Z612 u92 92),(R u34 Z1719 34),(R (R Z2620 u55 55) u59 59),Z3760⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1906 34),Z2789,Z3906⟩,⟨Z1129,(R u73 Z2106 73),(R u128 Z3109 128),Z4028⟩⟩,⟨⟨⟨Z307,Z4153,Z307,Z307⟩,(R u28 Z1418 28),Z2354,Z3594⟩,⟨Z654,Z1765,Z2665,Z3800⟩,⟨(R (R Z969 u67 67) u81 81),Z1959,(R u128 Z2900 128),Z3928⟩,⟨(R u32 Z1191 32),(R u98 Z2154 98),(R u128 Z3217 128),Z4047⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1499 u95 95) u125 125),(R u48 Z2450 48),Z3642⟩,⟨(R u79 Z755 79),(R u34 Z1810 34),Z2710,Z3837⟩,⟨Z1032,Z2017,Z2958,Z3949⟩,⟨Z1236,(R (R Z2217 u111 111) u123 123),Z3331,Z4081⟩⟩,⟨⟨Z522,Z1533,Z2541,Z3706⟩,⟨(R u79 Z804 79),Z1852,Z2755,Z3874⟩,⟨(R u18 Z1077 18),(R Z2063 u112 112),Z2992,Z3997⟩,⟨Z1288,Z2253,Z3458,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4141,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3546⟩,⟨(R Z616 u92 92),(R u98 Z1736 98),Z2636,Z3764⟩,⟨Z934,(R u34 Z1917 34),Z2804,Z3912⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3177,Z4032⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4157,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1455,Z2364,Z3614⟩,⟨(R u73 Z663 73),Z1770,Z2678,Z3810⟩,⟨(R u28 (R u18 Z981 18) 28),(R Z1984 u55 55),Z2912,Z3933⟩,⟨(R u32 Z1199 32),(R u98 Z2163 98),Z3223,Z4053⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u32 Z1503 32),(R (R u48 Z2459 48) u64 64),Z3654⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u34 Z1815 34),(R (R Z2724 u55 55) u61 61),Z3847⟩,⟨Z1043,(R u48 Z2025 48),(R (R Z2964 u123 123) u125 125),Z3954⟩,⟨(R Z1256 u9 9),Z2223,Z3339,Z4093⟩⟩,⟨⟨(R u73 Z542 73),Z1545,(R u34 (R u18 Z2561 18) 34),Z3721⟩,⟨(R (R Z829 u96 96) u112 112),Z1868,Z2762,Z3880⟩,⟨(R u18 Z1087 18),Z2076,Z2998,Z4009⟩,⟨(R u28 (R u18 Z1302 18) 28),Z2265,Z3493,Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
