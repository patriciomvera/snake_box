import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10201374744) (lf 90119) (lf 90119)) (lf 102816082649227) (lf 62127843434573) (lf 1080994217999302828)) (node (node (lf 11745222795) (lf 16241770610) (lf 11745222795) (lf 11745222795)) (lf 102816485367955) (lf 52232775721043) (lf 136904768684216)) (node (node (lf 7896026202252887867526) (lf 15033213024) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614297241) (lf 990912328639266970) (lf 3506487)) (node (lf 53328528744465) (lf 43435608825863) (lf 57731273482279) (lf 3285391))) (node (node (node (lf 2617434119) (lf 123155772080156) (lf 2617434119) (lf 2617434119)) (lf 11879686315) (lf 132505178579089) (lf 1085497268139327664)) (node (node (lf 936845489248239752) (lf 12482887738) (lf 936845489248239752) (lf 936845489248239752)) (lf 93091568025198314593337364) (lf 118211594469526) (lf 208914457788476)) (node (node (lf 32437539397643) (lf 16644874360) (lf 32437539397643) (lf 32437539397643)) (lf 12685107379) (lf 123709890977997) (lf 3195205)) (node (lf 1482915) (lf 7047028807) (lf 62129454243913) (lf 3424633))) (node (node (node (lf 900812294115631238) (lf 1335374) (lf 900812294115631238) (lf 900812294115631238)) (lf 96768768688270) (lf 102158438002440724053245970) (lf 2007157)) (node (node (lf 14161240211) (lf 15435874371) (lf 14161240211) (lf 14161240211)) (lf 30239992635415) (lf 66526963769369) (lf 3383707)) (node (lf 12550627475) (lf 499757) (lf 53332555800609) (lf 3342675)) (node (lf 100616656707719) (lf 58829979639883) (lf 132506789159081) (lf 3473791))) (node (node (node (lf 13624500363) (lf 16241279011) (lf 13624500363) (lf 13624500363)) (lf 797232803100295312) (lf 7852433491) (lf 2039929)) (node (node (lf 10256632912558071889926) (lf 123159664394326) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 3825655861) (lf 8265118743802991411352) (lf 3326245)) (node (lf 8117414155484147122316) (lf 581699) (lf 106994141352965631956762658) (lf 3539297)) (node (lf 11342766217) (lf 14027432139) (lf 130307900137643) (lf 126453501706256)))) (node (node (node (node (lf 1138823) (lf 131951596797976) (lf 1138823) (lf 1138823)) (lf 8633913991695816810658) (lf 44535523123217) (lf 62129722499121)) (node (node (lf 26940249612303) (lf 12214452278) (lf 26940249612303) (lf 26940249612303)) (lf 6863008549520194945170) (lf 52232641470487) (lf 1990843)) (node (node (lf 101715094462601) (lf 131956428636256) (lf 101715094462601) (lf 101715094462601)) (lf 1116994424628740264) (lf 6510321755) (lf 3440955)) (node (lf 319523) (lf 56630151012359) (lf 1612345298024710182) (lf 3482023))) (node (node (node (lf 10134560903) (lf 128653330300956) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 132506252353681) (lf 64329148424243)) (node (node (lf 3422740499) (lf 12483076154) (lf 3422740499) (lf 3422740499)) (lf 16443154611) (lf 48934106603545) (lf 3195139)) (node (node (lf 50031738707979) (lf 136354877866086) (lf 50031738707979) (lf 50031738707979)) (lf 12550824107) (lf 1008927827197329612) (lf 3342661)) (node (lf 1482925) (lf 99135754527527676485877768) (lf 66528037642313) (lf 3187075))) (node (node (node (lf 1812062219) (lf 14631067738) (lf 1812062219) (lf 1812062219)) (lf 3288702993) (lf 118211795902611) (lf 7852679221)) (node (node (lf 86321931657363) (lf 16643981379) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501730326) (lf 123709622509769) (lf 3244315)) (node (lf 14698373275) (lf 103916332548268) (lf 12986944728738600517664) (lf 3490135)) (node (lf 127005338427527) (lf 99739700883462732043010058) (lf 1925227) (lf 85771570872336))) (node (node (node (lf 112710479093899) (lf 12215238710) (lf 112710479093899) (lf 112710479093899)) (lf 63225610018867) (lf 7852499029) (lf 66527500640313)) (node (node (lf 10268893319) (lf 128657222615126) (lf 10268893319) (lf 10268893319)) (lf 8120639543) (lf 9150593986187708924056) (lf 3309863)) (node (lf 10335993998) (lf 630857) (lf 1089999767986790562) (lf 3359079)) (node (lf 15637815465) (lf 15906513101) (lf 7584194667) (lf 136349106503696)))) (node (node (node (node (lf 1335435) (lf 10940022812) (lf 1335435) (lf 1335435)) (lf 3288703019) (lf 62128917192781) (lf 1657386792527724592)) (node (node (lf 114908697059465) (lf 12214640694) (lf 114908697059465) (lf 114908697059465)) (lf 3825639475) (lf 12617996332616565440534) (lf 133056612221114)) (node (node (lf 119309428007049) (lf 15436914790) (lf 119309428007049) (lf 119309428007049)) (lf 1531963) (lf 6241869901) (lf 3375425)) (node (lf 1368227) (lf 118210990497927) (lf 127558852821190) (lf 3506547))) (node (node (node (lf 11208351879) (lf 1425443) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 50033618231379) (lf 1666395641519685682)) (node (node (lf 5570453523) (lf 131953878499386) (lf 5570453523) (lf 5570453523)) (lf 12685058197) (lf 66526426882121) (lf 3293443)) (node (node (lf 10537361547) (lf 133057014022256) (lf 10537361547) (lf 10537361547)) (lf 4094124085) (lf 6510338139) (lf 3244363)) (node (lf 1368103) (lf 14564335817) (lf 108807751488355205353373736) (lf 3416479))) (node (node (node (lf 5033517067) (lf 1335397) (lf 5033517067) (lf 5033517067)) (lf 7583703057) (lf 133605092909203) (lf 112434528969722038816768052)) (node (node (lf 954862087519248530) (lf 827470) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107859607) (lf 136903762043033) (lf 3490077)) (node (lf 51129505521691) (lf 4094107697) (lf 123709823844560) (lf 3490139)) (node (lf 3288670247) (lf 128656552321162) (lf 58830516477995) (lf 102264245534736))) (node (node (node (lf 1171471) (lf 14362722390) (lf 1171471) (lf 1171471)) (lf 63225610002451) (lf 14295916693) (lf 1693419987324829752)) (node (node (lf 118209782161559) (lf 123159932829786) (lf 118209782161559) (lf 118209782161559)) (lf 8120639541) (lf 12765570287955625001034) (lf 3211569)) (node (lf 10335993998) (lf 1876169) (lf 893029) (lf 3211625)) (node (lf 1400875) (lf 44535523139655) (lf 7584194637) (lf 11678187544)))) (node (node (node (node (lf 1006706695) (lf 10469531676) (lf 1006706695) (lf 1006706695)) (lf 4094042157) (lf 62127843385361) (lf 132506990739664)) (node (node (lf 792713258540826760) (lf 131953610063926) (lf 792713258540826760) (lf 792713258540826760)) (lf 4094107701) (lf 118211661586583) (lf 7315628093)) (node (node (lf 972878684850667656) (lf 16108003440) (lf 972878684850667656) (lf 972878684850667656)) (lf 1414163272303001642) (lf 6510321693) (lf 3506497)) (node (lf 368681) (lf 126457260597382) (lf 127558852591782) (lf 3342709))) (node (node (node (lf 13356032135) (lf 12482723875) (lf 13356032135) (lf 13356032135)) (lf 97318524477583) (lf 50033618214931) (lf 16309313715)) (node (node (lf 10403111059) (lf 14362001475) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 53332287332377) (lf 3449251)) (node (lf 120407060603027) (lf 4094124085) (lf 6376087631) (lf 3457359)) (node (lf 10846928731713944436742) (lf 14564270217) (lf 136904835915977) (lf 3359103))) (node (node (node (lf 11476787339) (lf 15704342563) (lf 11476787339) (lf 11476787339)) (lf 97318524493969) (lf 1089990970819895442) (lf 136905641074869)) (node (node (lf 47830433718279) (lf 16107044942) (lf 47830433718279) (lf 47830433718279)) (lf 828762948696850582) (lf 136904298930377) (lf 3195173)) (node (lf 846763051944411276) (lf 175925887434800) (lf 123709823844560) (lf 3408225)) (node (lf 7046832169) (lf 6241787981) (lf 1630361895557480490) (lf 119856431841296))) (node (node (node (lf 96216999387275) (lf 1876142) (lf 96216999387275) (lf 96216999387275)) (lf 92487031319405306755432466) (lf 16443482325) (lf 136905574121688)) (node (node (lf 12282159239) (lf 128657491050586) (lf 12282159239) (lf 12282159239)) (lf 101717107974297) (lf 14832853203) (lf 3391797)) (node (lf 2214830097) (lf 125358554317000) (lf 1941733) (lf 3391851)) (node (lf 10994736873683535806474) (lf 12322848423588720590862) (lf 132507057873069) (lf 10201186328))))) (node (node (node (node (node (lf 548871) (lf 15369175064) (lf 548871) (lf 548871)) (lf 129205167055019) (lf 44535523155985) (lf 1974385)) (node (node (lf 11745222791) (lf 16644423800) (lf 11745222791) (lf 11745222791)) (lf 102816619585683) (lf 48934106587207) (lf 1121530463204868280)) (node (node (lf 1253401) (lf 15369764960) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 1810525) (lf 3522871)) (node (lf 6509830169) (lf 56630687899719) (lf 1612345848116297798) (lf 3375473))) (node (node (node (lf 4764917767) (lf 10469810204) (lf 4764917767) (lf 4764917767)) (lf 12684992683) (lf 132506252353737) (lf 1990771)) (node (node (lf 1204243) (lf 117660227125306) (lf 1204243) (lf 1204243)) (lf 12416622771) (lf 1777753) (lf 3129438)) (node (node (lf 50029725442059) (lf 128658296356966) (lf 50029725442059) (lf 50029725442059)) (lf 12685107371) (lf 123709890977949) (lf 3227973)) (node (lf 1417385) (lf 5973352521) (lf 62129454243881) (lf 3449251))) (node (node (node (lf 900812294652502150) (lf 14362001443) (lf 900812294652502150) (lf 900812294652502150)) (lf 96768768655502) (lf 102158438020455122562727954) (lf 8121131123)) (node (node (lf 14161436819) (lf 15704342595) (lf 14161436819) (lf 14161436819)) (lf 11437233557518980268054) (lf 103972048137830297449857048) (lf 3162391)) (node (lf 14698111123) (lf 499741) (lf 53332555735073) (lf 3359063)) (node (lf 127005875314855) (lf 50033081278475) (lf 8855486620552901755048) (lf 3506559))) (node (node (node (lf 7453250302387237781643) (lf 16241680498) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1080961228892078224) (lf 6241853525) (lf 66528306077785)) (node (node (lf 10268893331) (lf 14362124374) (lf 10268893331) (lf 10268893331)) (lf 66524279136309) (lf 9150593986187843240088) (lf 3162407)) (node (lf 990895282651824268) (lf 614467) (lf 133606435250403) (lf 3162467)) (node (lf 15637749927) (lf 14832738507) (lf 15772442795) (lf 128652524994576)))) (node (node (node (node (lf 1204359) (lf 133051108442136) (lf 1204359) (lf 1204359)) (lf 8633859947400709554314) (lf 62128917192783) (lf 62129454063665)) (node (node (lf 44532435656719) (lf 117659958689846) (lf 44532435656719) (lf 44532435656719)) (lf 8929043885775664726162) (lf 12617996333166656897094) (lf 1925339)) (node (node (lf 119307280507017) (lf 133055940280416) (lf 119307280507017) (lf 119307280507017)) (lf 1116994424628740248) (lf 53332555816989) (lf 3506491)) (node (lf 352291) (lf 56630687883271) (lf 128108608643271) (lf 3359091))) (node (node (node (lf 11208302727) (lf 131951865233436) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 1008921229187940496) (lf 63228563054643)) (node (node (lf 5570224147) (lf 15369453626) (lf 5570224147) (lf 5570224147)) (lf 12685090997) (lf 53332287348809) (lf 3227907)) (node (node (lf 10404224881745549475850) (lf 131957099724906) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 12550758555) (lf 1008927827197329564) (lf 3211591)) (node (lf 1876141) (lf 14027399367) (lf 66528037642281) (lf 3219847))) (node (node (node (lf 2885804043) (lf 15033172003) (lf 2885804043) (lf 2885804043)) (lf 7583703085) (lf 120410819158163) (lf 8121131093)) (node (node (lf 99516339626131) (lf 14362001486) (lf 99516339626131) (lf 99516339626131)) (lf 1396146124410372118) (lf 136904298930391) (lf 3277083)) (node (lf 8043618171440365453450) (lf 103916332548252) (lf 12986944728738600452128) (lf 3178841)) (node (lf 127005875298439) (lf 99740291233316286277107722) (lf 59930565173323) (lf 10939924496))) (node (node (node (lf 95118293082253) (lf 12483674170) (lf 95118293082253) (lf 95118293082253)) (lf 32439150206995) (lf 14564368595) (lf 1693419988130267224)) (node (node (lf 12282175639) (lf 131955757547606) (lf 12282175639) (lf 12282175639)) (lf 66524279136297) (lf 1794139) (lf 3162411)) (node (lf 1261718) (lf 11953940565911115726914) (lf 1876069) (lf 3424615)) (node (lf 12416524425) (lf 14027432077) (lf 62129722712141) (lf 85772107743256)))) (node (node (node (node (lf 1335443) (lf 11678220316) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 53331750395921) (lf 1657386792259289136)) (node (node (lf 114910844559503) (lf 15369420854) (lf 114910844559503) (lf 114910844559503)) (lf 4094074931) (lf 119311441748167) (lf 7852630109)) (node (node (lf 828746454143238280) (lf 15704342629) (lf 828746454143238280) (lf 828746454143238280)) (lf 33539064487963) (lf 6241869853) (lf 3408193)) (node (lf 1400995) (lf 127008023044231) (lf 127558852821158) (lf 3539315))) (node (node (node (lf 13355835527) (lf 1425571) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 63227757764691) (lf 1666395090623021106)) (node (node (lf 10134659219) (lf 133053390143546) (lf 10134659219) (lf 10134659219)) (lf 16443220149) (lf 48934106505241) (lf 3326211)) (node (node (lf 12550643867) (lf 136355548954736) (lf 12550643867) (lf 12550643867)) (lf 4094124077) (lf 6510338135) (lf 3342667)) (node (lf 30239321546759) (lf 15638077641) (lf 136905372803303) (lf 3441021))) (node (node (node (lf 9597722763) (lf 1876131) (lf 9597722763) (lf 9597722763)) (lf 11216124826914660876304) (lf 1089990970954121427) (lf 136905641320661)) (node (node (lf 954862087519273109) (lf 1876046) (lf 954862087519273109) (lf 954862087519273109)) (lf 100617327796375) (lf 136904298930389) (lf 3522845)) (node (lf 85837127663781805736280084) (lf 4094107681) (lf 15101296856) (lf 3539291)) (node (lf 2751782921) (lf 1679437) (lf 1630362445917470794) (lf 9664225296))) (node (node (node (lf 43431850270731) (lf 14631157850) (lf 43431850270731) (lf 43431850270731)) (lf 63225878437907) (lf 14832836821) (lf 136905641238745)) (node (node (lf 12282159251) (lf 14630559834) (lf 12282159251) (lf 12282159251)) (lf 3825541145) (lf 12765570287955625000986) (lf 3162419)) (node (lf 18143888220177) (lf 1745101) (lf 958565) (lf 3309929)) (node (lf 58827831877675) (lf 52232238784587) (lf 7584194605) (lf 100065759117336)))) (node (node (node (node (lf 1543626759) (lf 10469621788) (lf 1543626759) (lf 1543626759)) (lf 3288702989) (lf 62128917192721) (lf 132506990739632)) (node (node (lf 936828446616682632) (lf 133053121708086) (lf 936828446616682632) (lf 936828446616682632)) (lf 3825639445) (lf 118761685926086) (lf 208914994790492)) (node (node (lf 972878684850651272) (lf 16241279077) (lf 972878684850651272) (lf 972878684850651272)) (lf 1414163272303001626) (lf 6241820701) (lf 3522881)) (node (lf 10773348927599370633250) (lf 1646665) (lf 127008761233574) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 12483584058) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218744414351) (lf 63227757748243) (lf 16309182643)) (node (node (lf 12013723795) (lf 14630469699) (lf 12013723795) (lf 12013723795)) (lf 31339772796967) (lf 66526426865689) (lf 3482023)) (node (lf 102814874558603) (lf 4094124077) (lf 6376054863) (lf 3490127)) (node (lf 10847144904496058220550) (lf 15638012041) (lf 136904835915945) (lf 3383707))) (node (node (node (lf 13624270987) (lf 15704809578) (lf 13624270987) (lf 13624270987)) (lf 132503030849705) (lf 1744981) (lf 1117027414004498644)) (node (node (lf 47832447000599) (lf 16241279054) (lf 47832447000599) (lf 47832447000599)) (lf 101167352037526) (lf 123709622395033) (lf 3227941)) (node (lf 990878240020267148) (lf 175925887434784) (lf 1859683) (lf 3440993)) (node (lf 7046897705) (lf 7315529805) (lf 15906726115) (lf 123154966773776))) (node (node (node (lf 9731956871) (lf 15436464230) (lf 9731956871) (lf 9731956871)) (lf 102816619602099) (lf 14832803989) (lf 136905574121656)) (node (node (lf 14429642887) (lf 131956025983066) (lf 14429642887) (lf 14429642887)) (lf 136901614297269) (lf 121510733439131) (lf 3359031)) (node (lf 53328528777233) (lf 1630279) (lf 2007269) (lf 3457387)) (node (lf 102816082665643) (lf 12322848423038629232654) (lf 132507057627309) (lf 117657945423896))))) (node (node (node (node (node (lf 548883) (lf 126454038577176) (lf 548883) (lf 548883)) (lf 129204361715851) (lf 53331750412361) (lf 62129722695761)) (node (node (lf 783705509597364358) (lf 102266795671606) (lf 783705509597364358) (lf 783705509597364358)) (lf 133603213631667) (lf 52232775720983) (lf 1990891)) (node (node (lf 84628054252200188107210760) (lf 126458870415456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614182553) (lf 53332555817045) (lf 3359035)) (node (lf 6509830161) (lf 56630687948871) (lf 1612345848116297766) (lf 3408241))) (node (node (node (lf 4765048839) (lf 15369207836) (lf 4765048839) (lf 4765048839)) (lf 11611234445) (lf 123709085524113) (lf 64329148555347)) (node (node (lf 3422724115) (lf 119859250413626) (lf 3422724115) (lf 3422724115)) (lf 12685058227) (lf 53332287348821) (lf 3162371)) (node (node (lf 50031738724379) (lf 131956831289446) (lf 50031738724379) (lf 50031738724379)) (lf 12685107355) (lf 123709890928797) (lf 3260741)) (node (lf 1482921) (lf 7047094345) (lf 66527500755017) (lf 3473785))) (node (node (node (lf 900812294652559497) (lf 14362632278) (lf 900812294652559497) (lf 900812294652559497)) (lf 96218677297294) (lf 120410953392339) (lf 66528306159669)) (node (node (lf 7748434236364146507923) (lf 16107044931) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501828646) (lf 123709622509781) (lf 3277079)) (node (lf 12550627467) (lf 103916399665309) (lf 53332287299617) (lf 3424599)) (node (lf 100617059360903) (lf 58829174300683) (lf 9150634525732254580904) (lf 3539327))) (node (node (node (lf 86321394720907) (lf 16643981347) (lf 86321394720907) (lf 86321394720907)) (lf 1466419) (lf 7852466261) (lf 66528306077753)) (node (node (lf 100615582834835) (lf 15369683030) (lf 100615582834835) (lf 100615582834835)) (lf 3825655849) (lf 9150562459341049888920) (lf 3211559)) (node (lf 10403111055) (lf 680003) (lf 1053968771944571042) (lf 3309923)) (node (lf 12416589993) (lf 15906480331) (lf 1062978719843958954) (lf 131951059927056)))) (node (node (node (node (lf 1335431) (lf 136349643374616) (lf 1335431) (lf 1335431)) (lf 8633913990596238000266) (lf 53331750412305) (lf 1657386792527921232)) (node (node (lf 44533509398537) (lf 119858981978166) (lf 44533509398537) (lf 44533509398537)) (lf 8929061900174174208146) (lf 12617996333166656897046) (lf 1925307)) (node (node (lf 119309428007063) (lf 136354475212896) (lf 119309428007063) (lf 119309428007063)) (lf 1116994424628641944) (lf 6241869909) (lf 3522875)) (node (lf 417827) (lf 98531217821732469624815622) (lf 128108608413863) (lf 3391859))) (node (node (node (lf 13355786375) (lf 133051376877596) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 1080978823225868432) (lf 1666395641519816786)) (node (node (lf 3422773267) (lf 126456320278586) (lf 3422773267) (lf 3422773267)) (lf 12416622741) (lf 66526963769431) (lf 3260675)) (node (node (lf 10404368996933625331722) (lf 133056611369066) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 846779546229620890) (lf 1008927827197264028) (lf 3424585)) (node (lf 1876149) (lf 14564270279) (lf 108807456308923179341512744) (lf 3375485))) (node (node (node (lf 5033287691) (lf 15033720928) (lf 5033287691) (lf 5033287691)) (lf 3288670225) (lf 133605361377491) (lf 8121131061)) (node (node (lf 99516339658901) (lf 14630469710) (lf 99516339658901) (lf 99516339658901)) (lf 101717107957927) (lf 123709622509721) (lf 3293467)) (node (lf 1286173) (lf 103916332482716) (lf 12986944728738332016672) (lf 3359067)) (node (lf 8486285992611741450374) (lf 120410282221707) (lf 59930565173291) (lf 11678122000))) (node (node (node (lf 918828891648401546) (lf 1425475) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878454323) (lf 14832804051) (lf 1693419988130267192)) (node (node (lf 14429659287) (lf 133055269191766) (lf 14429659287) (lf 14429659287)) (lf 66524279136281) (lf 52233044189267) (lf 3244331)) (node (lf 1261710) (lf 1679561) (lf 827491) (lf 3457383)) (node (lf 15637881001) (lf 15906611405) (lf 7315742797) (lf 10200834072)))) (node (node (node (node (lf 89070240874630) (lf 100066027552796) (lf 89070240874630) (lf 89070240874630)) (lf 3020251149) (lf 62128917192777) (lf 132507057856689)) (node (node (lf 114910844559501) (lf 126456051843126) (lf 114910844559501) (lf 114910844559501)) (lf 3557187605) (lf 119311441748119) (lf 7852630077)) (node (node (lf 972861642219094152) (lf 15705350250) (lf 972861642219094152) (lf 972861642219094152)) (lf 33539064422427) (lf 6510321749) (lf 3440961)) (node (lf 1466531) (lf 126458200129735) (lf 1044962122311188646) (lf 3277173))) (node (node (node (lf 11208417415) (lf 12214255651) (lf 11208417415) (lf 11208417415)) (lf 97318524510375) (lf 63228026200147) (lf 16443662547)) (node (node (lf 10403094675) (lf 136351925076026) (lf 10403094675) (lf 10403094675)) (lf 16443154581) (lf 66526426882073) (lf 3350935)) (node (node (lf 14698127515) (lf 136355683172466) (lf 14698127515) (lf 14698127515)) (lf 4094124061) (lf 6510338127) (lf 3359055)) (node (lf 56628540153895) (lf 14027399305) (lf 132506789404873) (lf 3506557))) (node (node (node (lf 10403029131) (lf 15435874339) (lf 10403029131) (lf 10403029131)) (lf 97318524526737) (lf 981902380739747986) (lf 136905641320629)) (node (node (lf 1237015) (lf 15435874382) (lf 1237015) (lf 1237015)) (lf 101167352135846) (lf 123709622493337) (lf 3293473)) (node (lf 85837127663781805736280076) (lf 4094042145) (lf 15101296848) (lf 3318163)) (node (lf 7046766631) (lf 5436448843) (lf 1630362445917470762) (lf 9664315408))) (node (node (node (lf 43431850270727) (lf 15033811040) (lf 43431850270727) (lf 43431850270727)) (lf 92484965266054652776169490) (lf 16443449557) (lf 136905641107641)) (node (node (lf 14429642899) (lf 15369715802) (lf 14429642899) (lf 14429642899)) (lf 8120639529) (lf 12765570287955624935450) (lf 3277107)) (node (lf 2214830105) (lf 1876173) (lf 1876195) (lf 3342697)) (node (lf 58827831861259) (lf 12322848423588720623686) (lf 110016382146554406048989228) (lf 102264782405656)))) (node (node (node (node (lf 2617368583) (lf 117658213859356) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 132506252353741) (lf 132506990543024)) (node (node (lf 936845489248256140) (lf 136351656640566) (lf 936845489248256140) (lf 936845489248256140)) (lf 7852204085) (lf 118761685926038) (lf 208914994790460)) (node (node (lf 1269787) (lf 16242221170) (lf 1269787) (lf 1269787)) (lf 1414163272302936090) (lf 6241755165) (lf 3547567)) (node (lf 1384611) (lf 5436416071) (lf 1908841) (lf 3375481))) (node (node (node (lf 84122371432583) (lf 1335363) (lf 84122371432583) (lf 84122371432583)) (lf 792729753094504590) (lf 63228026183699) (lf 133605898215603)) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (lf 31339772796951) (lf 66526963769417) (lf 3514795)) (node (lf 120407060603019) (lf 4094124061) (lf 1843297) (lf 3162451)) (node (lf 100617059377319) (lf 1663051) (lf 136905372803273) (lf 3408255))) (node (node (node (lf 11476885643) (lf 16107044899) (lf 11476885643) (lf 11476885643)) (lf 132503030849681) (lf 5973385299) (lf 1103514964915290292)) (node (node (lf 47832446984211) (lf 16643981390) (lf 47832446984211) (lf 47832446984211)) (lf 100617260679318) (lf 136904298930329) (lf 3260709)) (node (lf 990895282651873428) (lf 175925887369248) (lf 63229100089443) (lf 3490145)) (node (lf 11879653543) (lf 5436448781) (lf 130307900334251) (lf 9664503824))) (node (node (node (lf 96216999387271) (lf 15704899690) (lf 96216999387271) (lf 96216999387271)) (lf 100617462112403) (lf 16443416725) (lf 136905573990584)) (node (node (lf 14429905047) (lf 133055537627226) (lf 14429905047) (lf 14429905047)) (lf 101717107875993) (lf 14832853147) (lf 3408183)) (node (lf 6509830173) (lf 47834058006599) (lf 1892455) (lf 3244397)) (node (lf 96218878664843) (lf 1712209) (lf 1080994218402152620) (lf 119856968712216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128653061865496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6862972516324592599178) (lf 62127843434569) (lf 62129722695729)) (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (lf 133602945163411) (lf 48934106488855) (lf 1990875)) (node (node (lf 119307280507029) (lf 128657893703776) (lf 119307280507029) (lf 119307280507029)) (lf 833265998702641304) (lf 53332555817037) (lf 3391803)) (node (lf 10625756950164750401552) (lf 47834057990151) (lf 1612345848116068390) (lf 3457393))) (node (node (node (lf 9597689991) (lf 126454307012636) (lf 9597689991) (lf 9597689991)) (lf 15906218155) (lf 132505178546321) (lf 64329148555315)) (node (node (lf 1812127763) (lf 123157785346106) (lf 1812127763) (lf 1812127763)) (lf 12148170901) (lf 66526426882133) (lf 3187075)) (node (node (lf 50031738707987) (lf 133056342933606) (lf 50031738707987) (lf 50031738707987)) (lf 102816351084699) (lf 123709890863261) (lf 3293509)) (node (lf 1876137) (lf 7047159881) (lf 66527500754985) (lf 3539321))) (node (node (node (lf 1138699) (lf 14630469667) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 133605092925651) (lf 7852679253)) (node (node (lf 46732801122323) (lf 16241279043) (lf 46732801122323) (lf 46732801122323)) (lf 1396146674501828630) (lf 136903762043093) (lf 3375385)) (node (lf 14698111115) (lf 103916399599773) (lf 12986944728738600517712) (lf 3473751)) (node (lf 127005875364007) (lf 58829979607051) (lf 9150666052578913616040) (lf 83572547584016))) (node (node (node (lf 95118293049483) (lf 16644333688) (lf 95118293049483) (lf 95118293049483)) (lf 32439284441139) (lf 5973385237) (lf 66528305946681)) (node (node (lf 118207768879251) (lf 126458199326806) (lf 118207768879251) (lf 118207768879251)) (lf 3825655833) (lf 9150593986187843141784) (lf 3260711)) (node (lf 10335993998) (lf 811075) (lf 1089997568963535010) (lf 3342691)) (node (lf 11879653513) (lf 14832771277) (lf 1941613) (lf 133050571571216)))) (node (node (node (node (lf 1204363) (lf 10469269532) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 62127843434513) (lf 1657386792527921200)) (node (node (lf 114908697059469) (lf 123157516910646) (lf 114908697059469) (lf 114908697059469)) (lf 1482805) (lf 12617996333166656798742) (lf 1794235)) (node (node (lf 119309428007061) (lf 15435874405) (lf 119309428007061) (lf 119309428007061)) (lf 1116994424494424216) (lf 51133398294557) (lf 3350935)) (node (lf 811043) (lf 127008023060679) (lf 127008828350631) (lf 3424627))) (node (node (node (lf 10134610055) (lf 136349911810076) (lf 10134610055) (lf 10134610055)) (lf 12684992653) (lf 1728595) (lf 1666395641519816754)) (node (node (lf 5570256915) (lf 128655343566906) (lf 5570256915) (lf 5570256915)) (lf 16443187381) (lf 53332287348761) (lf 3285391)) (node (node (lf 10537361555) (lf 136355146301546) (lf 10537361555) (lf 10537361555)) (lf 1548349) (lf 995415378645057692) (lf 3162443)) (node (lf 1026919682631073954) (lf 15638012103) (lf 108807751456828358694338600) (lf 3391869))) (node (node (node (lf 2885902347) (lf 1876003) (lf 2885902347) (lf 2885902347)) (lf 7583703081) (lf 120410953375891) (lf 66528305913909)) (node (node (lf 954862087250813074) (lf 15033172046) (lf 954862087250813074) (lf 954862087250813074)) (lf 101717107957911) (lf 136903762043081) (lf 3375389)) (node (lf 33537319477275) (lf 103915929829532) (lf 123709890961617) (lf 3391835)) (node (lf 8486322021408760414342) (lf 119860459298954) (lf 59930564976683) (lf 100065222246416))) (node (node (node (lf 918828892453707914) (lf 1425486) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225878470707) (lf 16443416787) (lf 1693419988130136120)) (node (node (lf 100615582834823) (lf 136353804124246) (lf 100615582834823) (lf 100615582834823)) (lf 3825639449) (lf 51133398278219) (lf 3309867)) (node (lf 1228942) (lf 1745097) (lf 860261) (lf 3506535)) (node (lf 15637749897) (lf 14832738445) (lf 7315742765) (lf 10939990040)))) (node (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (lf 7315234859) (lf 53331750363153) (lf 132506789224625)) (node (node (lf 114910844559497) (lf 128655075131446) (lf 114910844559497) (lf 114910844559497)) (lf 7852171315) (lf 119311441649815) (lf 7852499005)) (node (node (lf 972878684850667668) (lf 16107044965) (lf 972878684850667668) (lf 972878684850667668)) (lf 32439015923739) (lf 6510321741) (lf 3473729)) (node (lf 1859747) (lf 117661167575174) (lf 1044962122311188646) (lf 3309941))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (lf 97318524510351) (lf 63228026216531) (lf 134706483716307)) (node (node (lf 14161191059) (lf 639043) (lf 14161191059) (lf 14161191059)) (lf 9002857885867424759956) (lf 66526963769429) (lf 3416479)) (node (lf 102814874558611) (lf 499771) (lf 6376087639) (lf 3408207)) (node (lf 56628540137479) (lf 15638143177) (lf 132506789404841) (lf 3539325))) (node (node (node (lf 10403045515) (lf 15436374118) (lf 10403045515) (lf 10403045515)) (lf 132503030849709) (lf 1089988771796639890) (lf 134706483601589)) (node (node (lf 47830433718291) (lf 15704342606) (lf 47830433718291) (lf 47830433718291)) (lf 101167352135830) (lf 136903762026649) (lf 3178789)) (node (lf 121506572230805) (lf 3825606689) (lf 15101264080) (lf 3375457)) (node (lf 3825606697) (lf 6241755211) (lf 1630362445917274154) (lf 117657408552976))) (node (node (node (lf 9731956875) (lf 1425509) (lf 9731956875) (lf 9731956875)) (lf 92487031301390908245950482) (lf 14564368533) (lf 136904835801273)) (node (node (lf 118209782145171) (lf 126458467762266) (lf 118209782145171) (lf 118209782145171)) (lf 8120639513) (lf 12765570287405265141786) (lf 3326259)) (node (lf 53328528777241) (lf 1876181) (lf 1908965) (lf 3359083)) (node (lf 10994520700901422022666) (lf 12322848423588720623630) (lf 132507057873101) (lf 10201096216)))) (node (node (node (node (lf 4764852231) (lf 119857237147676) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 123709085556881) (lf 132506722107568)) (node (node (lf 936845489248256136) (lf 12482797626) (lf 936845489248256136) (lf 936845489248256136)) (lf 7852236853) (lf 118761685827734) (lf 208914994659388)) (node (node (lf 50029725442067) (lf 16643981413) (lf 50029725442067) (lf 50029725442067)) (lf 1414162721943142426) (lf 123709890978005) (lf 3178821)) (node (lf 1417379) (lf 5973286983) (lf 66528037642343) (lf 3408249))) (node (node (node (lf 92919001391241) (lf 639011) (lf 92919001391241) (lf 92919001391241)) (lf 96768768688294) (lf 102157552558725185994768402) (lf 1099011914909499570)) (node (node (lf 12013756563) (lf 1876035) (lf 12013756563) (lf 12013756563)) (lf 31339772698647) (lf 53332287234073) (lf 3547567)) (node (lf 120409073885339) (lf 499765) (lf 53332555800657) (lf 3277139)) (node (lf 127005338443943) (lf 50033081294923) (lf 136905372803241) (lf 3441023))) (node (node (node (lf 13624369291) (lf 16107462768) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 6241820755) (lf 1117027413064843444)) (node (node (lf 47832446984199) (lf 119861129461846) (lf 47832446984199) (lf 47832446984199)) (lf 1515577) (lf 9150593986187843240136) (lf 3309861)) (node (lf 990895282651873420) (lf 175925618933792) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 12416524455) (lf 7315628109) (lf 15906726059) (lf 15369109520))) (node (node (node (lf 11745239183) (lf 16107552880) (lf 11745239183) (lf 11745239183)) (lf 133602945179827) (lf 1761367) (lf 1121530463204868280)) (node (node (lf 118209782145159) (lf 136354072559706) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297257) (lf 14698569883) (lf 3424567)) (node (lf 2214797329) (lf 56630151028807) (lf 57731273482311) (lf 3309933)) (node (lf 129204361732267) (lf 53331750412365) (lf 1067481769849749676) (lf 123155503644696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfd249bc2510f99 0x160a49cc40b0a6a 0x161249dc36106ce 0xde249ec189031e) (w 0x24dc309493f8762 0x1da63dd87689283 0x250e482859f1219 0x167c4a2c4c11009)) (q (w 0x25263dd8710928f 0x24cc48484c11011 0x1c6e35f871a9297 0x251649489451209) (w 0x1c544a6c7a30f41 0x2546128835e929f 0x1d6a4a9c5630b21 0x1e863d0875b8f46))) (q (q (w 0x19aa4aac66f0a9a 0x1ee435149578b3e 0x1eec3ce49598d82 0x25763dd875692b7) (w 0x1d5c4afc7bb0f71 0x258e2a689618d46 0x1b7a382c7bb0e09 0x25960cd87270eaa)) (q (w 0x1aec3b6496786d6 0x1e724b4c5890edb 0x25ae351895f92be 0x1e74336496d92ae) (w 0x256e4ad86fa92df 0x171a4b8c2df05ad 0xf8449f497383c6 0x25de3dd878292eb)))) (q (q (q (w 0xa1c16b49798f72 0x80c122497b81ca 0x23ec285882a92fb 0x26063e186a292ff) (w 0x260e35186bf0f89 0x5b24c2c3351055 0x167c4a049878172 0x153433486129283)) (q (w 0x1c443ab878306be 0x1b5c3d486f29313 0x5c213bc19b04ee 0xba416246f381fa) (w 0xebc2c685c49317 0x263e19b8358931b 0x1a724c8c2af0cbd 0x186a4c9c64d0672))) (q (q (w 0x10a4cac61f07d2 0xec424f402b8056 0xeac1cc49978756 0xa2615182889333) (w 0x186a4cdc7050e21 0x71c2c9499d8b66 0x26862688680933f 0x1d624d1c4db0aad)) (q (w 0x5ba4d2c7af0f62 0x3b40b549a781da 0x222a4d5c8711353 0x26b60b580eb01da) (w 0x2044d7c8450029 0x20dc04080149363 0x1d7c3ae49b390d2 0x152c4dbc719136b))))) (q (q (q (q (w 0x26ee3c487389373 0x155a341c4dd0d05 0x1d7c39d49bd8846 0x1ae635c86fe8e77) (w 0x1bfe3d787b10e25 0x4f400a49bf86ba 0x1eec3a649c18272 0x1c2a4e1c7570e9b)) (q (w 0x1ec438346bd8d7a 0x1af635e87508e0f 0x270641d89c11149 0x4ec424c8490029) (w 0x4fe4e0813f026e 0x524e0c74d0f59 0x20ec00a484d909a 0x271609781311077))) (q (q (w 0x1c0a3dfc7bf0d45 0x113424d49839306 0x14e429d88de938f 0x233c29988ca9393) (w 0x14d429d88e09397 0x214c00a49cb9396 0x524e6c37910a7 0x237c4e7c143028e)) (q (w 0x274629c853b108a 0x19ba37dc7bb0df5 0x1bec38849d3929e 0x275e3d1874493ab) (w 0x1e743a1c7bb0e85 0x20de41b801493b3 0x23ba4edc1fd0481 0xb724eec88b05d2)))) (q (q (q (w 0x12b444e49df838e 0x1d5a4f0c88f1116 0x1ec43d749e38e86 0x279e0f181ae93cb) (w 0x27a644782e91219 0x1b7413c86af0de9 0x239442281ae84f3 0x211638f836a8d5f)) (q (w 0x1ad60cd86b50dc1 0xa6e1b5829b12c9 0x5aa370c08102d9 0x27ae0a0896581c6) (w 0x1a042bd865513cd 0xd724f3c1910cfa 0x113c24e49ed936e 0x6440ca82dc93df))) (q (q (w 0x5140a0884893e3 0x2040b849f38292 0x1bf24fbc14513eb 0x27e6165831b0e0e) (w 0x1cd24fdc14302d5 0x27fe3ab89fd8f76 0x239a3a7c7b10e9d 0x1662500c8eb0b66)) (q (w 0x19f2501c1bf0b6e 0x71c2cc4a0585be 0x28260e38244940f 0x249c505c43711ed) (w 0xd744a487b8941b 0x28461a18a0f8d46 0x284e4568335104d 0x285641683351165)))))) (q (q (q (q (q (w 0x20a250bc3431025 0x167c2c34a198686 0x287641980149437 0x3424f8c9f10029) (w 0x55e05a847b02ae 0x241a420c8410029 0x8041204a1f8aba 0x26664cc861e9443)) (q (w 0x732511c4490939 0xecc2e241cd8322 0x1f0a512c61d0c36 0x15ec33d47c38ebe) (w 0xa0c16b4a278aee 0xec41db861e9453 0x28b635d87869457 0x28be43884ad1105))) (q (q (w 0x28c6410851311e1 0x28ce2bc83e90c01 0xc2a51ac7bb0eed 0x1e3a185c30d034a) (w 0x1eec3c5430d8f46 0x1dde4a487768f1f 0x9823ddc05902d9 0x14c4466494983ca)) (q (w 0x3d40b54a378a6a 0x28ee37f835a9473 0x4bc0b54a3d8d3e 0x3ec07a8014947f) (w 0x290e30e89309483 0x1e7a522c5790bfd 0x3d44fd4a4793ca 0x2926388835a93f7)))) (q (q (q (w 0xc6a525c0d502dd 0x14e44784a4d9336 0x1ea43524a4f919e 0x66c00386d714a3) (w 0x29563d8878c94a7 0x1bf43378485058d 0x1e3436086b70f3a 0x256c33744858f16)) (q (w 0x18c42448481058e 0xbc0b54481890a 0x122632188dc890b 0x1a9635386a5000d) (w 0x1e12353c13502d9 0x190434e46b793ca 0x1e1632186308d83 0x19c23c5c1431099))) (q (q (w 0x8323c6c2c912b6 0x256e12282430442 0x295e0c881930489 0xba4406495b92b6) (w 0x266c18e4a5985ce 0x2976173888494b7 0xc7a51bca37149d 0x1afc3864a4f84de)) (q (w 0x1c36321869e8d7f 0x5aa52fc0fb02dd 0x3540b84a6181aa 0x65c2ba856694c7) (w 0x299638287ac8acf 0x120613786430901 0x1cd2533c59f0ce1 0x1aec38b473592ee))))) (q (q (q (q (w 0x25de10182408d77 0x18ca35dc6bb0f0d 0x1743dd478784de 0xd6c4ea82c68f77) (w 0x1dee3c4877a94d3 0x29ae11182290481 0x912536c1dd0481 0x20ca537c95b00ba)) (q (w 0xc6a52bc01514ae 0x9044344a7184de 0x1de63d8877894e7 0x29d642685351081) (w 0x186253bc6bf0631 0x91c30f4a798bce 0x1cf63d4873c94f7 0xdac21f8a7d8e3e))) (q (q (w 0x1cbe3d4872e94ff 0x21fa540c3b90141 0x17a43504a83926e 0x112e2258500950b) (w 0xe62543c7430f05 0x128424e8a89875a 0x2a362f486109517 0xde23b5c7a30ed5)) (q (w 0x147c2a84a8f8a42 0x2a4e26285529523 0x128254ac05d02d9 0xde254bc0350072) (w 0x265c24e8a9988e6 0x50c0b84a9b87ce 0x2a7e2368552953b 0x186430e81e90b89)))) (q (q (q (w 0x131426483789543 0x2a9626c83789547 0x1552553c26505b9 0x11b41bc4aa987c2) (w 0x1a04157865c9557 0x147c5474aad8cf2 0x2ac625a866e955f 0x1a02559c14702d9)) (q (w 0x2ade16f8ab58b3a 0x19e433e81ed0b85 0x2a5654a82449573 0x175a55dc2050489) (w 0x77c0e64abd8ef6 0x2b0616e8abf85ae 0x23d23f7c7ef0029 0x21ca561c8d30a72))) (q (q (w 0x294438f4ac58a72 0x21ba528c36b000e 0x14e447f4ac5958a 0x2a7c24e4ac791ba) (w 0x6760ce8014953f 0x2b2642485391081 0x2b22565c53910dd 0x108c1bc4acd8182)) (q (w 0x19e42bd8aac959f 0x2b4e03b816c95a3 0x2b5644685391111 0x2b5e3fc85390ff9) (w 0x2b662ab83e70aa5 0x2b6e1b6837309ca 0x272446685371195 0x239429d88d295bb))))))) (q (q (q (q (q (q (w 0x21bc29d887095bf 0x210429d89ae95c3 0x15541d8855295c7 0x235c29d88e895cb) (w 0x1f5c29d87d495cf 0x23ac29d88d895d3 0x2bb61d9855695d7 0x2bbe438853710e5)) (q (w 0x2bc62f485130d41 0xe5a2b2c5750ac9 0x27b42a44af3875a 0x14ac1b9852c93db) (w 0x14b614282dc8a57 0x66a57ac44d0939 0x163c2b3427984f2 0x2be613e82d695ef))) (q (q (w 0x19ba57dc41f0aa9 0x190c4afc6a312be 0x2bfe4b0854895fb 0x13c4580c74f0f79) (w 0x14c42848b038d46 0xefc1e18a50960b 0xecc1d58598960f 0x2c2e1a1835a9613)) (q (w 0x17fa4e9c9d306b5 0xc5c31945ff87da 0x17a42e94b0d8bb2 0x2c462d9861e961f) (w 0x2c4e21c843114a1 0x2c5626d84d506f1 0x91c58bc59d0c3d 0xbdc1af86711633)))) (q (q (q (w 0x2a962698aa49637 0x17fa567c41d159d 0x2c7630f8619045a 0x2c7e2a483530cdd) (w 0x28ac30d85fb06f1 0xde41f485e49643 0x10a4bac3b112ea 0x2c8e050809d004e)) (q (w 0x912592c50909e9 0x2c7c34f4a6d94da 0x1e4258fc4ad0c86 0x2c9e3a8862d0ebe) (w 0x18320f5c1eb0081 0xb1a594c5a1082a 0x1dc0b349839306 0x15344ff83f49657))) (q (q (w 0x1f063e086a2965b 0x1ce61fd87390f12 0x15223c4c50b1025 0x18323a2c7450eb6) (w 0x16dc2c9475b8816 0x10142a64b2f8386 0x1a8c3e187489663 0x1a8a599c48f0f87)) (q (w 0x146457f4b358f7a 0x70417e82da966f 0x2cee2848afe9673 0x1ebe3d787b10f79) (w 0x2cf634d87bd8d46 0x1542394c72906d5 0x1bfc3504b3f87fa 0xcdc0c1835b1683))))) (q (q (q (q (w 0x2d161fe854a9687 0x1ee63dc895d0a8d 0x1a823a4c75f0e91 0x155a3d7c6a30f5e) (w 0x11e42a9495d87fa 0xff41fa4b4788ea 0x2d2e35f87c49693 0x1c0a18fc6a3063e)) (q (w 0xcf440947038e3a 0x273e41989ce969b 0x2d3e24d80370939 0x19f25a8c18315fd) (w 0xcf418d4b538602 0x2d5e074816a96ab 0x1d743af87b50d41 0x2d6625185528ebb))) (q (q (w 0x2d6e5a783990935 0xb6a5aec4a30935 0x1a025afc039006e 0x132c55c4b6185fe) (w 0x2d96265855096c7 0x15425b3c4a30aa1 0x1a8a5b4c3ed07d2 0x1ea438f497992f2)) (q (w 0x160a38fc36b0ec6 0x2f416b4b6b8b3e 0x164c0ef868096db 0x70c2c94b6f8b76) (w 0x1c8e391836a96e3 0x2dce30686b70d35 0x2dd62c98039072d 0x2de62ce8b778b22)))) (q (q (q (w 0x25ce2c889730b35 0x152a5bdc5b30cf1 0x20cc5204b7d8eae 0x2e060f185c296ff) (w 0x190434f4b838d02 0x2e1e1fe8554970b 0xdfc393c72706d5 0x16c25c4c5830eaa)) (q (w 0x2e2e2c1858903aa 0x1a8a5c6c4cb16b5 0x1ec00a47b98f72 0x4c4520816f025e) (w 0x6144d588130f9a 0x20ce23f883302fa 0x19f2520ca7d06d5 0x1d7c3a84a7d89ae))) (q (q (w 0x2d2e5a586a28ea3 0x2e3e43d896d10fd 0xc6a5c8c4c516b5 0x25842a54b4b9696) (w 0x1a8c58084f292c3 0x155423985569603 0x2e561c283f49727 0x186249cc3851271)) (q (w 0x6c42c24b978b66 0x5ac02b816e9733 0x2e761bd83f89737 0x1592015c1e10055) (w 0x65414641e1832e 0x15962bd865a851b 0x15a232dc57b0cb9 0x6541454569832e)))))) (q (q (q (q (q (w 0x81e0c982068517 0x832104c1930411 0x64c105420d8326 0x73e0c881ce8417) (w 0x264232ec5771319 0x15ec32f498d8af6 0x170e2bb85c28cbf 0x18022e3c5770b8d)) (q (w 0x15e42fe46018af2 0x17162bb85c48bfb 0x7e2144c1950511 0x15bc2d641f98316) (w 0xe361b0838c8b5b 0xf221e5c3630795 0x15bc2d743c986c6 0x16c62b785b08b5f))) (q (q (w 0x9d2328c5730ca1 0x6240dc4275831a 0x17d62b885f48373 0x10fa221c3650885) (w 0xd94220443f86ca 0x7de0c581f68883 0x15820ddc1890375 0x63c2af4561831e)) (q (w 0x26460408aba8abf 0x2c9255dc0ef1671 0x63413b4b258a62 0x2ce6292855284ef) (w 0x2cb2583c363160d 0x14c459d4b2d8a6a 0x2c4e1b28b12973f 0x1a358c6b1000d)))) (q (q (q (w 0x1aa400346b38d66 0x1aae35580068d53 0x66a003c6ad000d 0x1b640cd46ad8dae) (w 0x1b6636d819a8daf 0x66a36dc6dd0335 0x1be4150419b8dbe 0x1b76390836a8543)) (q (w 0xea21b5c72506d5 0x1f1435143a98e5a 0xa863d882a08d47 0x1b421d4c7a30751) (w 0x1c7436946d18ebe 0x1b7e3d487628da7 0x1b8a361c7a90d85 0x1ea437546e38f52))) (q (q (w 0x1aa63d586a88dd7 0x1b7236bc7ab0dad 0x1e6c35546dd8f56 0x1b663cd86d88d57) (w 0x1b9a37cc79b0e45 0x1e0400346e78f02 0x1b6e3c086da800f 0x1b321b5c78106d5)) (q (w 0x1d5436a46cd8eaa 0x1ac63aa86b08dab 0x1bda38ec7550e4d 0x1c3c35946f78e1e) (w 0x6460c880148d67 0x520d0c1a10029 0x64c00a4197832e 0x6560ca80148327))))) (q (q (q (q (w 0x520cfc19f0029 0x214400a470f907a 0x1c8e42b80148e43 0x52392c8630029) (w 0x204400a472790be 0x1d5643380148e5b 0x523afc85b0029 0x340d740158f96)) (q (w 0x4600881ae801b 0x1582009c013035d 0xd9c2af41af86ce 0x6be2b681ae8abf) (w 0x15a22afc56d0abd 0x78c32e45618aea 0x11b423585528ad3 0x12c4253871c8cbb))) (q (q (w 0x1e061e08b948ec7 0x167c3cdc5e90c19 0x1cda3d1c68510fa 0xf043c084f50e9e) (w 0x1a1443e83fd10de 0x149440981250aae 0x21ba39bc50308e6 0x2e1c3d147a98f02)) (q (w 0x1ea61fe87a88f57 0x8b40d185c50c3d 0x1f1655087b1948a 0x28b43d5887f0f52) (w 0x220c39b87c11376 0x21f4439887906f2 0x21c4577886b0d0a 0x4945aa473790f6)))) (q (q (q (w 0x154429288130f57 0x2cd44dd87070f52 0x2bbc39b84d30f82 0x21e41bc887b10e2) (w 0x994342887d10e6 0x3f4434473790d6 0xde45c887368f97 0x784344863f10f2)) (q (w 0x21e41bc8b470d0a 0x1a741a8866c8e6f 0x28b44f2879d0c1e 0x20463e08b3512b2) (w 0x21e41bc865d0e6d 0xcc1cc465d8d0e 0x20f6060816a8e6f 0x2146008800d0329))) (q (q (w 0xff420e87a310fd 0x204c29385550f47 0x2cd451687070f56 0x21ac1328acb0f82) (w 0x19740f0863f0d12 0x215e43d868510e6 0x204a42dc33506b5 0x140c29384f3024a)) (q (w 0x1d443d1855510bf 0x220c3e08981145a 0x1a244358acb085e 0x197443d888310ae) (w 0x1ea42aa47a390e6 0x1eac40985270f53 0x1f0459a89bb0e0e 0x2b64265887115de)))))))) (q (q (q (q (q (q (q (w 0x18fc344826510d6 0x21cc32e81e110f6 0x215e3d1868510fa 0x2c0a431c74f1669) (w 0x2b6432e48678782 0x36c56088689607 0x30c4c08749091a 0x11543f8800b017a)) (q (w 0x132c26e887115de 0x215c2178b030946 0x1e8e32e83730f46 0x259a42bc3ed0c39) (w 0x2b2c5c74b478746 0x291c4ab4b8f883a 0x204c43f833d15e2 0x21ec43c8527163a))) (q (q (w 0x259a523c87d171e 0x1552578c5a50b4e 0x6942e28b8f148e 0x128c344865f10d6) (w 0x19741b988831606 0x1e8c320868510e6 0x291e01781008cbf 0x149c5a6cb4d0d3d)) (q (w 0x1eb44dd87a90a06 0x21c457789590f82 0x1a244358b030996 0x21cc32e887b0cbe) (w 0x1e8c320868510fa 0x197e4ac87108cbb 0x175a3d1c9790c21 0x6c416d47a9862a)))) (q (q (q (w 0x1976343865c95df 0x276633789d90919 0x1c4581c11d02d9 0xfdc5cac4f51723) (w 0x1f044c089bb0ea2 0x8b45224ba18782 0x1f025d1c6190c3e 0x21f443f8b0f0ef6)) (q (w 0x2e9e1a086b4974b 0x4945d4c86309e9 0x21ac28185251026 0x270427a4bab8782) (w 0xcf428981250d42 0xfd41bd8972975b 0x26045d2873b0ab6 0x2ce45528baf90f2))) (q (q (w 0x17a45d68813170e 0x2eac1e0886b10fe 0x1a24343887310de 0x21f432e887906f2) (w 0x194c5bd4b398d0a 0xe1c1be8a509763 0x5b4029815a9767 0x14445894bb58262)) (q (w 0x5b408e84f509ee 0xe1c1be807100e6 0x10a41fa83f70f9a 0x20c443b855507fa) (w 0x2cd44c0874f0e76 0x2ce42a984c510e2 0x21f443783c11756 0x1a2443c83790d0a))))) (q (q (q (q (w 0x21cc565868710e6 0x25e43064acb8d0e 0xdec2ad89729673 0x2ede5a0835c9757) (w 0x11525bcc55b16f1 0xac40674bb9817a 0x5ac0ad815f0166 0x2ef62938afa9777)) (q (w 0xd725dfc65f06bd 0xf044374bc18e22 0x2f160eb82769787 0x16741af894f0ce1) (w 0x2f1e30e8619048e 0x44009800d1439 0x16740d885989793 0x4745314bcb86f6))) (q (q (w 0xdf458984f7091a 0xfd4038801f00e6 0x1d3c39d874907ee 0x21bc59a89810782) (w 0x21dc1fe841f0f9a 0x128c43e83d31062 0x2f36038816e94c7 0x21f25e7c1f312cd)) (q (w 0x1eba5e8c6851786 0x21f443f87af8bd2 0x140c5e88ba897a7 0x21ac2938813024a) (w 0x2eba5d4cacb0d12 0xff420e886f0782 0x1a1443e8acb0cba 0xb5a5d4cba90aaa)))) (q (q (q (w 0x21c25d7c28701e6 0x2ea456c84cb14c6 0x2c72531c6851596 0xcf45e98bd18b66) (w 0x155428185271026 0x9944b84bd590f2 0x179c1238bb692e3 0x2ede2d986190c3e)) (q (w 0x21ac5d48a6317a9 0x2b2c32e86850d12 0x298e34388728cbb 0x17a43d1465d8cba) (w 0x2b2e1c984a08f47 0x197632e86871589 0xfe25d4c4d31761 0x2c1a5eac0750712))) (q (q (w 0x27042794bd7887a 0x2f663de869e9383 0x1dba4ecc0db13b1 0xe142c184f10ea2) (w 0x197c1ad476f8782 0x2f762f3861c97b7 0x27945efc2470d42 0x1a7a508cb351422)) (q (w 0x270619e81251382 0x1a7a5f0c68d10d5 0x13c43a687ad0686 0x21c421b886f0782) (w 0x197444085030c86 0x18b42e5869a97c7 0x1e3c5f2c9e509e2 0x190c3ce879f0e9a)))))) (q (q (q (q (q (w 0x2fa63a684f297cf 0x21ac3468be310f9 0x140c43884371382 0x147c43985251026) (w 0x197444088830c86 0x1f2a5f1c87906f2 0x1edc35f87ab04de 0x190c435833d0d3e)) (q (w 0x140c1fe8ba08f97 0x1f2c346887d0aae 0x140c5f1849d10de 0x1494409846d08e6) (w 0x2204441851f10e6 0x2b1443c83790cba 0x1f2e43c83790a3e 0x2e8643581251601))) (q (q (w 0x2f0c2784be3886e 0xff430687830e9a 0x21f42ab85e90a06 0x140c43f8be30d1a) (w 0x21ba5e1c4371026 0x1a3443e855d0ede 0x2f0c5bd887b1742 0x204c2818871086e)) (q (w 0x220428f88730a4a 0x1f2c33c859d0cba 0x21e41bc847308f2 0x1eac31484f28edf) (w 0x1c1c3a78ba18d3e 0xcf44ac8b350f5a 0x2f8e4358bc3824a 0x2574306873507e9)))) (q (q (q (w 0x1a3443e85e90782 0x220443f886f17c6 0x19e42ce88130cba 0x1a7a39ac49b06f6) (w 0x2dec5c64be38c52 0x11b4281876f0e6a 0x1f2c28f88730a4a 0x21e41bc847308f2)) (q (w 0x21e41bc851f158a 0xd0c4df869e8e6b 0x154a3b7c6430a26 0x2ddc43d47cb8e6a) (w 0xc40c849bf8b3a 0x2fb617b8afc97d7 0x2c1a4ecc2ed13b1 0x2fc61c38bef86fa))) (q (q (w 0x1dca5f9c6410c59 0x2de43354bf58e3a 0x1c743bf4b798c5a 0x5ba3bfc21f0bea) (w 0x2e450e4bf780f6 0x5ba5fcc49d169e 0x13145704bfb81f2 0x144c4e04bfd8aa6)) (q (w 0x292e0388a4a9383 0x2ffe2f985f112cd 0x1234600c11d14c1 0xfe4525848e9807) (w 0x19745f688809497 0x13543f884a31106 0x301643c83790f96 0x301e17b833713a5))))) (q (q (q (q (w 0x1cd443c8bfd06f1 0x134c3e54735980a 0x1f2e43c83790e6a 0x12725fec5b316ed) (w 0x17e430d4c05885e 0xb7c320867c9813 0xcdc5074c0b8d3e 0x144c0928ba0981b)) (q (w 0x303e56c87ca9743 0x56a593cb2709e1 0x33a083c16b020e 0x30460b1815f016a) (w 0x2c9c335855d137d 0x21f42b083c117ce 0x10dc4e0886b0d1a 0x2204321886f10e2))) (q (q (w 0x2c9e01984a0937f 0x19ac5f3c59d0c31 0x21c421b8b789827 0x253418684a3171e) (w 0x197444087cb0f7e 0x16744b5866a96f3 0x2e3e32185f70c32 0x140c29389bf1025)) (q (w 0x128c3e58b790aaa 0x26fe32e88810c86 0x2de62668bed0fe1 0x19744408883137e) (w 0x26fe60788730946 0x2fb636e872b0719 0x30561bd842f0935 0x21e45e44c1789e2)))) (q (q (q (w 0x290652084409793 0x122c27883f10a8d 0x26044eb874f136a 0xe3260cc7bf166a) (w 0x26d42a3438d803e 0x307620587b89837 0x257c33581db0b59 0x127407687f08b5b)) (q (w 0x308621b8c18983f 0x10bc611c0ed0939 0x4740388168984b 0x30966128866984f) (w 0x3b424f873702dd 0x30a612f8bc88e6f 0xfdc1fa872b0719 0xe3625e853f0dba))) (q (q (w 0xd6a395cc0309ed 0xff45504c038306 0x184c0eb866c9857 0x167c2af4c2d8b56) (w 0xa4c14c862f0cda 0x1c743b28c2d0336 0x1a6c34f85f30be2 0x279451684bd096e)) (q (w 0x1f0460e830d129a 0x102c32187bf166a 0x30c62f4869a985f 0x27942848643185e) (w 0x20cc3f84c2f966a 0x20c461788829867 0x1162617c87710da 0x30d624f849b017a))))))) (q (q (q (q (q (q (w 0x20cc5174c37871e 0x20ce44184c10fe2 0x1a6c34f821f0be9 0xffc37c877d0c86) (w 0x21b443b88330a96 0x12dc25e8b3513ca 0x1df42fa48339106 0x1df608e89aa8beb)) (q (w 0x30e61c785b50b21 0x20cc1e0877d09e9 0x30bc25684c10fe2 0x220c4c089b50ea2) (w 0x20ce2ce8a788efb 0x2534321866b0d36 0xff459a89e50f7e 0x1df44c089b50a8e))) (q (q (w 0x1df6617887f1106 0x1df2617c1831865 0xe3c2c8477d8a12 0x30ee342887c9867) (w 0x128c26087f1184a 0x220c3be8a2f1102 0x18741d9861a984b 0x30fe6128c1c987b)) (q (w 0x2202620c3410335 0x118434d4c438d0a 0x10141ff8a410bce 0x26d427a8547015e) (w 0x2cd44c0874f13ca 0x310c43e83c110ce 0x311623f886d10ee 0x304a623c77d1885)))) (q (q (q (w 0x10141ff8a4108c2 0x13d42a380af07fa 0x26044a6874f136a 0xf0443387bf166a) (w 0x11fc6228c4710fa 0x1df4441886d10ee 0x304e61f887f184a 0xe1c247801b07f5)) (q (w 0x17641c281ae987f 0x1a94024804f07f6 0x1c744228765187e 0x13d42a3840507fe) (w 0x1d3c3bc873b136a 0x1efc59a898113ae 0x10c4621887d0782 0x30664388c190872))) (q (q (w 0x20c443688771826 0x283a3becc250efa 0x14243be4c13848e 0x3096078849e8efb) (w 0x74c00c82bf0371 0xea41fc85870ce2 0x1b9c1b584050b4a 0x25343b5886d10ee)) (q (w 0xa6438e8c408033 0x19ac34e81db0b4a 0x1cfc221864315fa 0x21dc2f385170032) (w 0x27944a6883110da 0x117c4c0873b166a 0x275c245848f0156 0xfd20e9c3850f7e))))) (q (q (q (q (w 0x1aca15fc3d907ae 0xfd43e6804d00ea 0x18641fe842707f2 0x30aa1d4c83110da) (w 0x1aca615c57d10f2 0xfe41fa804d0036 0x31041d48c2a9883 0x28bc247848b0156)) (q (w 0x21b44188871070a 0x19ac2ce85a50e52 0x6439f84430c86 0x117c05581d3057e) (w 0x253439d848b091e 0xe143df898113ae 0x1df4441886d10ee 0x110a00cca2f10e2))) (q (q (w 0x74e245848f0156 0x1d021d4c13502d1 0x123c05584431882 0x298c44044438916) (w 0x311634388809857 0x16b2623c3e507a1 0xea22d6c7bf129a 0x16b21d4c0d500e2)) (q (w 0xfe22d6c6dd0ee2 0x10141be848f0752 0x145c32188130b5a 0x21b443b8c2b0a32) (w 0x21c43be88731106 0x275c00c8603145e 0x14544c0873b0f7e 0x184410c869c8033)))) (q (q (q (w 0x18bc148819b0be6 0x16a438e87650abe 0x190c57e8c2d0cd6 0x27943df894d061a) (w 0xea63e08a2d166a 0x1dc630686930cd5 0x21dc2e483a91885 0x2bf2621c83110da)) (q (w 0x264c0fb4c4986ae 0x17541e282110336 0x184462481af174a 0x21dc621887d0bd2) (w 0x2cd44f287791062 0x1d9443f87c1145a 0x1be438e86ed0b3e 0x14543b885ab0b52))) (q (q (w 0x253443688770a2e 0x15343e08a2d0f7e 0x21fc2058981136a 0x664418a2f0032) (w 0x18bc31680b1087d 0x1014617854c8ee3 0x21b443b86430b5a 0x15f43018981136a)) (q (w 0x21cc00c8883188a 0x264e28a85170efa 0xd0434e821d06b9 0x21dc2a182f10336) (w 0x1341e54c439062 0x1574026c3f907ea 0x1cf462187710afe 0x1be438e88450e62)))))) (q (q (q (q (q (w 0x190c33585a70b4a 0x1c6c436887715fa 0x1efc4a6830d0d46 0x260439d8b3513ca) (w 0x16b41e5c5150a2e 0x21b443b84050816 0x15fe32185150a2e 0x220c4c983cb10f5)) (q (w 0x64343888108fe 0x18421e5c77d10e6 0x255c1d485e91892 0x15fc2a683cb10fe) (w 0x145434388810c86 0x20c443688770a2e 0x11fc3be88731106 0x26d43df894d0032))) (q (q (w 0xea63e08a2d1302 0x1a721e5c0ff1595 0xe342e5857f866e 0x1a3c43e886b0aba) (w 0x11fc43688770d16 0x21cc3218517096e 0xc344f2873b0ee2 0x1cf43df8b351302)) (q (w 0x21dc28b8643108a 0x12dc25e847f10da 0x1df400c88830752 0xe361bd849e8033) (w 0xea61ef83d70ba5 0x21cc34380191101 0x26d458f40198efa 0x2cd44c0894d13ca)))) (q (q (q (w 0x6443888830f7e 0x1cc60be88128b5b 0x30aa4c9c6b50ee9 0x2bfa2d6c5ad0efa) (w 0x16b62d68019185e 0x1522565c9a50a91 0x21aa4dbc35b136e 0x279434f868f066e)) (q (w 0x22043218873166a 0x128c2608c1e963f 0x28bc00c8b1f089a 0x220c2d6877d10e6) (w 0x16b63218c308033 0x1df62cd83af0b25 0x127a58fcbe70b05 0xe441bc4be78726))) (q (q (w 0x307e388835e8723 0x2e3a615c0bf05ad 0x220c20e8c0f0946 0x2e3e00c88750f96) (w 0x1a7a617cacf0aa9 0x279431884f30626 0x1efc59a830d0e9e 0xdcc61743138a06)) (q (w 0x6443a8c4390f2 0x140c2918b4c988b 0x31261db8ba2969b 0x311439a84230aa2) (w 0x1cd6345801910ea 0x1cd443f85e90afd 0x279444188810c86 0x2d34345887d166a))))) (q (q (q (q (w 0x6443a8b3513ca 0x15fe44188810c86 0x10dc4df831315c9 0x2204321857f10e6) (w 0x21c400c88751106 0xbd44c7431390d6 0x1a1c189457f849e 0x2d3634283128e6b)) (q (w 0x2b3c1b68c490aad 0xc4c32e836f10f2 0x31165a6801910ea 0xf042f487a909e9) (w 0x21ac5a6887d17a6 0x1de43a7873510e6 0x1cd6622887f166a 0x197439a850315c9))) (q (q (w 0xc4e00c88750626 0x188239acb8f1101 0x310c3e547a98bce 0x21cc21b8866969b) (w 0x21f45a685030a42 0x6443a87cb0e6a 0x1a7a39ac88110e2 0x148c59a89e5142e)) (q (w 0x1a341894a178a06 0x2e3e3478312969b 0x10dc4338503185d 0x2d3443e8b8f10e6) (w 0x21d443c873506de 0x1cd644088710032 0x1a7a5a6c3850915 0xe145994b8f8cce)))) (q (q (q (w 0x2f4e34483129667 0x1a3c4df47358e6a 0x310e189801910ea 0x140c2d6868d10f9) (w 0x6443a8c4315ca 0x21fc59a89e50626 0xc4e44188810e6a 0xc4a39ac385091d)) (q (w 0x17a443e431397a6 0x2f4a621c68517a7 0x24dc43d861112a6 0x10941d983ab1282) (w 0xd6249bc65d07fa 0x192c5ff82f5049e 0x2506350869f0c9a 0x10045e9c5f10c19))) (q (q (w 0x31265498c2e988b 0x1f2a5bcc4a316f1 0x312e2a88423083a 0x21d41898b790aa5) (w 0x2de644188810032 0x190c00c8875142e 0x30d250bc8831102 0x26f2626c36f0756)) (q (w 0x30da4dfc9bf0992 0x16743d44c3786de 0x21d44df8312989f 0xcdc5f049bf8032) (w 0x27942d6869f10fa 0x140c4df887f166a 0x22043218a1716f2 0x25e449b49bf9106))))))))) (q (q (q (q (q (q (q (q (w 0x220c4de887f0aae 0xc4c4df865d0992 0x2e8a00cc01910ea 0x18b2189c36d0b6a) (w 0x35439a49378abe 0x25e635a87988e6b 0x1a7c16f86410cf5 0x1d6438d89e506b6)) (q (w 0x2edc1fe854b0ec2 0x1b6437681f88eb3 0x1d662d98758937f 0x1fc403b81810f99) (w 0x5ac4d5816d16fe 0x91c1ae4a1790e2 0x134397884496f3 0x2dfe34588728e5f))) (q (q (w 0x145428b8bf50b5d 0x152c2a681d9074e 0x28b44da860d0c22 0x102c2f487c11302) (w 0x124c2804bb790fe 0x2ddc1b983e5155a 0x164418986191746 0x1402249c5610b66)) (q (w 0xef45bd8aad08de 0x26d42a683f50946 0x16cc3e089811376 0xdec4e7849307fa) (w 0x16cc2c985910072 0x158443a801910f2 0xcf43ae854a97c3 0x2f845db475d8a32)))) (q (q (q (w 0x198443688770afa 0x2ede43e88750032 0xe1450e80f510e1 0x5b45c5802f00ee) (w 0x145438e877302d6 0x102c202886d10ee 0x2f8620687cd07fe 0x38c43884af0fe1)) (q (w 0xbc03b8a1d01ea 0x2bfc628c16b02da 0x1dac00c866117c2 0x2f8620687cd0f7e) (w 0x204c28c833d1421 0x102c43f8be1026a 0x11c45dd4a1187fa 0x14c5da89ab0a02))) (q (q (w 0xfdc0428385077a 0x3144038802f07f2 0x26ae09a816b02da 0x152c2a685191026) (w 0x26044dd89b51422 0x2edc43d855d0f82 0x21cc440868f10d6 0x28465bf887d10ea)) (q (w 0x5ac43d80d51665 0x204c09a8a170926 0x1514205887f02fa 0x124e00c887907fa) (w 0x5b4599c07107f1 0x204c2c8813506f6 0x5b25dac17d0b66 0xfe44e78bb780e2))))) (q (q (q (q (w 0x164c2c8837b0072 0x21fc2f4860d0b3a 0x2ed64dd8a2d176a 0x292a629c0190f82) (w 0x4d44d58a17070a 0x1f044eb89bb0e62 0x124c629887b0f7e 0x158443a88731422)) (q (w 0xa32249cb7f10fa 0x1cc616e82db0546 0x21c24d5c0f90396 0xe42c4849f070a) (w 0x21a407c82dd0362 0x21fa508c26504de 0x21e41fe840b17a2 0x26d45da854a98a7))) (q (q (w 0x6443e87c11302 0x2ed6281801918a6 0x21ac4098a1116a9 0x4740a489cf026a) (w 0x2bfc5f084a3139f 0x1c1c3df876b0a96 0x28464c089b5166a 0x4d450b873502d5)) (q (w 0x1cd62a2817d1026 0x285c0b683851665 0x1cd42a384a3139e 0x1c1c4dd89b51422) (w 0x1f044c089d70ed6 0x21ec2ae87bf166a 0x1cd6281887d176a 0xb7c4e7c4a30cf9)))) (q (q (q (w 0x2cce1ad8aff1423 0x124a5aac2df06bd 0x22045bf85610e6a 0x2e72249c87310ea) (w 0x1cd60b8849f00e2 0x18640f28c290855 0x16f41bc4b7f8c36 0x133c2638378973b)) (q (w 0x2ed62dc8c32898f 0x2f862c883ad16ed 0x2dec619c4791559 0xf9c49f4c538b66) (w 0x16f4556493f88e6 0x17dc30c4c5586de 0x16e62dc8aac98af 0xd6a62cc1e51791))) (q (q (w 0xcdc1ae4c5b866e 0xb6613282d898bb 0x317e0dc86b10dd1 0x31861b783b31559) (w 0x155a631c5530925 0x1bac0fb4c6598c2 0x31943e54c678d5a 0x124c4398c630a42)) (q (w 0x18b2631c8790032 0x1574632c7bf061a 0x18342ce859098d3 0xdec1c285e910f6) (w 0xff45678a4b10fe 0x134c43c84a30aaa 0x1d2439d89590f06 0x132c438887d1302)))))) (q (q (q (q (q (w 0x1a2c2b085210032 0x318c4398879154a 0x1242249c4930032 0x292e43d838514c2) (w 0x1242631c28305b9 0x21fc1c3840b1882 0x19040568b7b160e 0x15f42af862d0c66)) (q (w 0x1d9439484371062 0x21b443b83bf0e3a 0x31b617d867c98d7 0x13ca637c2b30cb5) (w 0x1d243a8830d18d6 0x26043df8b050e76 0x10dc61084ab094a 0x14242e488810032))) (q (q (w 0x2f22635c8750926 0x2dfc2ed85f916de 0x2ab4340865906e6 0x2dbe43c85b316f6) (w 0x4c4279842f17f1 0x204c2a58a17023a 0x26045e187570ea2 0x204e438850912b2)) (q (w 0x21fc20584931102 0x31ac4388c3716de 0x21d424984eb0032 0x12425b7c68d10d6) (w 0x10dc1c284f31802 0x124c4c087510e92 0x31445cf4bc39102 0x10bc279811d142e)))) (q (q (q (w 0x21fc3e68c5516b6 0x21e4409840b081a 0x22044c087510032 0x142443d8bc310e2) (w 0x1a344358b6f0926 0x16ec5b0481390ea 0x21ac42f8c4a96c3 0x1f2c4c087510d1a)) (q (w 0x64409887918aa 0x217e2498881086e 0x1f2e1b783730f95 0xdf424880a91881) (w 0x21ae3b287670e3a 0x8416083c318bd 0x161c1fa80a903a2 0x21ac2af83850922))) (q (q (w 0x1834349862d0c62 0x140c2868b3f0c26 0x10dc418886d10ee 0x16e4607486b988a) (w 0x16e600c87cb10f2 0x13cc08e8a4b1026 0x1d443b5830d10d6 0x1efc3c1873b0e92)) (q (w 0x21fc2ce89591302 0x172443c885f155a 0x10dc40987cb0032 0x303a42fc4931102) (w 0x30d443c8aad075e 0x217c43887cb09d6 0x204e24988130032 0x217e2e181a50cb5))))) (q (q (q (q (w 0x102c2f4862516e5 0x219c1e0887f174a 0x21f444084930a12 0x13c2f68a5090d7) (w 0x17642e9838906fe 0x16cc43d855d0b06 0x1dac3bc8b2510d6 0x2cd421a843d0ea2)) (q (w 0x21dc43389810f7e 0x220400c883110da 0x124c284887d0782 0x2dfc43f486b8b3a) (w 0x196434d85e70bd2 0x1a041b783730c82 0x25643d68aad0cf2 0x142443e801910f2))) (q (q (w 0x204c43a886b0926 0x21c22dcc5b90cb3 0x2c7c1bd8385186a 0x1de456785d30bce) (w 0x1efc59a8ba50ed6 0x21e42dc887b0aba 0x21f41e0888109d6 0x19643e584931026)) (q (w 0x196621a8bd68b73 0x18cc32380ad160d 0x2e7a32cc6590c5a 0x21c426887f10306) (w 0x128c44080191842 0x204e24985090b72 0x21d2435c33713d9 0x10dc5a648139026)))) (q (q (q (w 0x157c323871e9497 0xb5c13286330c62 0x35406d837d10d2 0xc34525848d0916) (w 0x19dc4c087bf0e92 0xf4c251886d10ee 0x13743f88879154a 0x204c2658871086e)) (q (w 0x124c44085b90032 0x3641be86588e3f 0x123424584f109e6 0x1efc3a48751061a) (w 0x315a32cc4371302 0x4740b54b1f959e 0xdf458384f7169b 0x122c06a80d701b2))) (q (q (w 0x1d243a8850d091a 0x2f842ad89810cb2 0x1fc4251883110ee 0x132c438843709ba) (w 0x22042dc80191026 0x19662e4871f0926 0x21ea38fc7c31495 0x132c438871f0cb2)) (q (w 0x124c2dc84a31026 0x1caa32cc0191102 0xf044c087490ea2 0x21c421b865910fa) (w 0x16e425188130996 0x124e00c88810926 0x1d622dcc65518d9 0xec41894659866e))))))) (q (q (q (q (q (q (w 0x2c9408e8a168e57 0xf044c08b9f0ea2 0x124c23f868510fa 0x124a3e1c4a310ea) (w 0x1f0c60c48138d0a 0x20c443688770a12 0x128c43a84930c46 0x285e205879a8f87)) (q (w 0x1f0e24987c314c5 0x151c34d83fd14f1 0x29e628487570f5a 0x16cc5bd864112b2) (w 0x1f0c00c8c1d10fe 0x30ea5b7c8750a12 0x21fc3c18b73942e 0x642ce85b312b2))) (q (q (w 0xfd25bfc8750926 0x2bc5208405073e 0x219c2f68b2508ba 0x1a6c342887d0782) (w 0x1cec3a886790c82 0x21dc4ac89810f5a 0x64249862310da 0x2dbc43a85090f86)) (q (w 0x10bc5ad4b6f96fe 0x21fa5d2c87d10ce 0x25643c1887516e6 0x2e925b9c4930b3a) (w 0x124c5b985bd0d0a 0x21d428487c30032 0x1a6a5b7cb6f10e2 0x2dbc33c86411886)))) (q (q (q (w 0x142400c84930f86 0x2dce4ac87ad10ea 0xfd422e839f1481 0x7946144ba58a8e) (w 0xff420686210f9a 0x17b459280af174a 0x204c43e83c110ce 0x1a6c2f38b7310fe)) (q (w 0x19e434086410caa 0x1eb439d875116de 0x21dc4ac89810eae 0x64249862310da) (w 0x2dbe43a85090f86 0xffc024801d14a1 0xfec2188439080a 0xf044338781164a))) (q (q (w 0x26043a8873b0a12 0xe142c38c3b070a 0x2dfc3df887b0ed6 0x20c443688770b3a) (w 0x62418c8750926 0x2d223e1c7c30cf2 0x179c53c86190906 0x21fc28487ad0d36)) (q (w 0x21f41e088670bd2 0x1f0c320869b1026 0x25644c087ad0e76 0x2dbc41888750a12) (w 0x3162241c49314c6 0x1f0e30c861f0bf2 0x120c32e84d915d9 0x2ed2418c0190926))))) (q (q (q (q (w 0x204c43e48778ac6 0x25643d6869b0bd2 0x136441886790c82 0x6424184930cba) (w 0x19543e18ba29027 0x2b3c2de86790d02 0x1f2c43c881310fe 0x124c32e84d906da)) (q (w 0x154a3e1c0190906 0x13643e188138a06 0x6424184930cba 0x120e19e8ba08033) (w 0x28fa249c5f706f1 0x1b5c37847c381ea 0xb7c33f425384a6 0x1e842a4467f8c82))) (q (q (w 0x92c12786b48de3 0x169c0da85848f43 0x21e614882769063 0x1e5e38e87970ca1) (w 0x16621f1c3e31531 0x25e43284a638b3a 0xa7c232879692f3 0x114407b849c853f)) (q (w 0x1a8414f869a94f3 0x2bb61f28618853f 0x187a5a4c4510939 0x17c0b64b6f83ca) (w 0xf961f287b080bf 0x2a823d8caed1745 0x25ac33843e587ca 0x2bb6256854c92d7)))) (q (q (q (w 0x29a25b9c3a50b05 0x3cc0b54a6984de 0x2e860fa85d896ff 0x19aa5d2c46b08b1) (w 0x1d243c84bb58f3a 0x16ec18286809787 0x19c4305835e9793 0x26d44a687110a9a)) (q (w 0x2f5e4c087bf12b2 0x5a25fcc4370919 0x10dc2454c0f825e 0x308632189d29833) (w 0x1bde13a86f70e51 0xde200cc01910dd 0x1afc18e4c2988f2 0xde41f686189877))) (q (q (w 0x312e23a865a9887 0x3cc1464c518cf6 0x5ba62bc2d505b6 0x192c5ff4c5981d6) (w 0x4942794c5f8c9a 0x31b6257887098d7 0x642638c9e90cd9 0x21a2639c035017a)) (q (w 0x14244354c7580fe 0x31de63a816c90d7 0x86c1ee84670535 0x86e0aa815303ae) (w 0x127a14dc12f106d 0xbdc44e43dd899a 0x31e607687f288cf 0x317263dc05d0325)))))) (q (q (q (q (q (w 0x31e24dcc5091372 0x14f444e89e10982 0x31f619e86a098f3 0x31fe2d485ab17fd) (w 0x2a3214dc1310535 0xbdc4db46bb8d76 0xcfc1ad49b78982 0xa7434f4c8185e2)) (q (w 0xde2641c33f06b6 0xd6a642c5270a4a 0x2f02643c33105de 0x20da5e0c959066a) (w 0x322644980130022 0x3222645c40d0f9d 0x1f41214c89801a 0x323603f824280fb))) (q (q (w 0x10aa647c07f0481 0x9741204c9184ba 0x325612b82409927 0x325e0a180e302e1) (w 0x326653681cf0489 0x2c413b4c9b840a 0x2a3e2398a8e993b 0x2a9264fc20d047d)) (q (w 0x90a650c4d3163e 0x6fc2c94ca384ba 0x329e2ef861c994b 0x2ee2654c13302d9) (w 0x10345964bb988d6 0x15244e184f0965b 0x138c1b784e69387 0x139e4498c8889c7)))) (q (q (q (w 0x3226065813702b9 0x127a655c1e3039d 0x8fa656c16f0066 0xfb45504caf837e) (w 0x222403f8c8a9963 0x102c4444c8b90d2 0x574117806c9967 0x13443ff4cb582b6)) (q (w 0x91265bc2e713d2 0x30cc33c4cb98362 0x2ab442f8ab89867 0x126c639849e90bf) (w 0x16740d8878c955b 0x28923c6c5910b36 0x10aa65dc1a304ae 0x27ec51b4cbd87c2))) (q (q (w 0x20404189cb14ea 0x2a7607a8a9c997f 0x52454b868b12b5 0x28dc54e814714ea) (w 0x28dc27f8cbf1396 0x28de0f88a4e9397 0x272e65f89cb02d9 0x652527cba5093d)) (q (w 0x17bc34e4a758176 0x113e2278a8a953b 0x2e9612886bb18b9 0x91265fc1c705b5) (w 0x2122660c1930322 0x1ff2661c0fb01ea 0x32dc4474cc58306 0x25460bf8950996f))))) (q (q (q (q (w 0x21d23c5c1470f15 0x3d43f74cc79396 0x272c4374cc98ff6 0xb5a4e5ccc70a6a) (w 0x7340d281df051a 0x293c25041cd8e62 0x332e2ae862c998f 0x2482666c26f0c61)) (q (w 0x29543184ccf944e 0x334e13782c499a3 0x294e1b3856d14a5 0x33561db83af093d) (w 0x128424e80331511 0x73401887309513 0xe36251838c839b 0x335e01880330b35))) (q (q (w 0x233a66cc6430cd9 0x11cc24e4cdb881e 0x29543194cdd8892 0x3e407989ae99bf) (w 0x338e1fe861099c3 0x406004800f0201 0xb6c16a80f914e9 0x339e2d9859299cb)) (q (w 0xc6258bc3fd162d 0x212219cc2670672 0x5aa674c0e301d2 0x190c47e4ceb816a) (w 0x124e515849299db 0x18ba553c1b1154d 0xe141fc4cef8aba 0x33ce207861299e3)))) (q (q (q (w 0x5aa67ac65d1395 0x29dc3514cf78266 0x1ac43774a77866e 0x343924cf983ee) (w 0x8fa67dc91d0022 0x644008800d0326 0x20ea67ec011001a 0x33fe4558011001a)) (q (w 0x3a4680c08302dd 0x34160a189649a07 0x341e10080810481 0x90411f805717d5) (w 0x33fe0098cfe97d7 0xa2e19686890515 0x33f2684c2010325 0x11b422c4cfd8026))) (q (q (w 0x95c5f544fb89f6 0x34361f48a449a17 0x5c2687c61b0c3e 0x682688c0e30282) (w 0x5aa689c0810106 0x20c0c94d1581d6 0x95c11f824303fa 0x1bc6378866e9a2f)) (q (w 0x2dfa68cc77d072d 0x166a68dc2dd017e 0x77c11f4d1d8ac6 0x106c46c41df83ca) (w 0x7141224d1f881a 0x5140a0884c9a43 0x11340a54d23914e 0x349e07e816e9a4b)))))))) (q (q (q (q (q (q (q (w 0x34a654481c70109 0x34ae47f84c10ff9 0x205a696ccd50b89 0xfd2697c8a70a16) (w 0xf041fb4d318782 0x15541f581629a67 0x11445454d358a4e 0x28e60a08a389a6f)) (q (w 0x20c03f80810029 0x34ee04181709a73 0x3f44f84d3d81f6 0x35060e282dc9a7f) (w 0x3f403b807b13e1 0x142428c881e9a87 0x237420687e89a8b 0x352632188da9a8f))) (q (q (w 0x331a6a5c6431259 0x2b642974cc78d12 0x2ec1454d4d8aa6 0x1d145fc4d4f865a) (w 0x35462ae88948e8b 0x2c4a6a9c3851129 0x9126aac3c3077e 0x5140b64d578656)) (q (w 0x356e1f7806c9ab3 0x2dda6aec0830489 0x357e2ba83710aee 0x35861b6836f0a5d) (w 0x2b92518cd451461 0x140c5ac4d639ac2 0x335c0e482429acb 0x1a242b085929acf)))) (q (q (q (w 0x10941bc4d698d1a 0xd41214d6b883e 0x35be53a8d6d805e 0x159a6b8c2db05aa) (w 0x2e022b3c5e50d0a 0x2e0633d867d076e 0x196c23a836f1705 0xf645a34b839702)) (q (w 0x183410c81d70532 0x2d1e307869d0d36 0x152a6b9c3730855 0x167c3074d758816) (w 0xdbc56783129aef 0x260439d83f69af3 0x9026bdc5390782 0x16fc5b74d7d80e2))) (q (q (w 0x35fe567855096df 0xde26c0c3c109e9 0x11e46a64d83884e 0x2c1cc4d858aa6) (w 0x2ce26c3c459186a 0x272c4354b398bd2 0xedc2e3486b8a7a 0x362e33b81ed1b13)) (q (w 0x27626c6c5bb0b25 0x6a41a649d9896a 0xb9c5df434b8696 0x25a43e0434d8306) (w 0x28bc43a49698aba 0x22d425a87f4945f 0x227425a87f29b1f 0x364e03f842c9b23))))) (q (q (q (q (w 0x2ab600480391559 0x1d526cac3b30b8d 0x28926cbc7ef096a 0xea6ccc1ab0462) (w 0xee04180f9038a 0x1ffa6cdc19119c9 0x24326cec4ad096a 0x367e6ce880d095e)) (q (w 0x368647084c10ff5 0x30a26d1c0f31a35 0x155c56c85530766 0xdbc1b9842c9853) (w 0x6426d3c5511b4b 0x23ba6d4c143028e 0x232a6d5cd9f1b42 0xb526d6c7f9095e))) (q (q (w 0xf342804daf8552 0xebc5ad43cd8a42 0x12bc40343af8936 0x16411f4db1920e) (w 0x36ce1da804080b3 0x26f202cc0590485 0x124a6dac36d162a 0x1a04687867b08ea)) (q (w 0x2fe45e186328927 0x78c1214bc3886e 0x3d46604db783d2 0x36ee2df8d0e9b73) (w 0x2262514c0f31451 0x2a8c2ab4cb39966 0x36fe2648a8e9b7b 0x224c29d8ad51116)))) (q (q (q (w 0x3a441b4dc19396 0x12545dc4dc381c6 0x371623c8c6e9773 0x17fa27dc0c109f5) (w 0x3f467045ff8af2 0x36766ce8da099c3 0x32226d0c0eb1b85 0x4c4284c89868a)) (q (w 0x2fe629b8bf890a3 0x35026e1c0e917ed 0x14e43c04d4181fe 0x31361d88c4c8f03) (w 0x3152525c5391495 0x63c5294c5586e2 0x29061b28a4094a7 0x1e5a4d5c00b1355))) (q (q (w 0x14e438f47978ae6 0x33e60c58cf88e3f 0x2e02614c5771851 0x68c6dd4b81944e) (w 0x2c860d58b209b77 0x2ffa61fc53b187d 0x14c44dc4bff8ae2 0x31fe2b78c7e9373)) (q (w 0x2bc262fc57118bd 0xc46944af18ade 0x306629b8c189a53 0x35d2663c68f198d) (w 0x6ac65d4d758a6a 0x307629a8c1c9977 0x26da433c53910cd 0x22ac67f49b78306)))))) (q (q (q (q (q (w 0x2c9e0178b2699ff 0x28f26e3c1c50e61 0x158c5ba4dc98686 0x15742c24b7592a6) (w 0x1f24206881a9b97 0x373e113820c9b9b 0x373a6e8c42f0a01 0x29126e7c23f00b2)) (q (w 0xe142c34dd386da 0x2be60798af89bab 0xf3a604c59d1811 0x50c5bf43cf87c2) (w 0xa3605f828c9baf 0x37662bb85790c35 0x28926edc399093d 0x17126eec1c7037a))) (q (q (w 0x4bc5bf45c59ba6 0x377e0e38b809ba7 0x3786079828705b9 0x5c416b82a90519) (w 0x378e02e8bea851b 0x171a6f2c5e30ac1 0x64a2e3c5930efa 0x1646b8477d81e6)) (q (w 0x379e2818b869ae3 0x2dfa6f4caf90025 0x5b2615c0f31856 0x37b60408deb8262) (w 0x5ac0b780570321 0x37c603f816e9bdf 0x6422d7c9930b5d 0x33024c9cce5038a)))) (q (q (q (w 0x19ea672c0f301f2 0x336c3ed4df38566 0x336066816299b7 0xb526fac33d0e19) (w 0x37de13f86551bbe 0x37e6493859f1269 0x1d526fdc0131981 0x248400680110026)) (q (w 0x346668c859a9bfb 0x2aca6ffc6390ac1 0x2fe44704e018102 0x5ba701c90b11e2) (w 0x190c4764e058102 0x38261c288d29c0f 0x18fa705c3c10bb1 0x11401d46578cae))) (q (q (w 0x3cc0b74045872a 0x38360ff823e872b 0xb5a1ddc3bb0085 0x10dc3164e0f81e2) (w 0x384e2938aa29c23 0x385649086431239 0x4c3aa864319f5 0x385e70a800d0022)) (q (w 0x340088013032d 0x71c2e34e198aea 0x387613d88509c37 0x196a70fc0130321) (w 0x103c46d4e2188de 0x190c4984e238fce 0x20bc28988fe9c4b 0x20b428988fc9c4f))))) (q (q (q (q (w 0x84e1098c669c53 0xada715c18b00a2 0x2272716c47108de 0x36444454e2f8c86) (w 0x217e23c885e9b23 0x2a32718c59f0cd9 0xcb235bca850d6e 0xb5a719c34504f6)) (q (w 0x38d601a81c11c3a 0x158271bc7a10e51 0xbc16d4e398d1a 0xec43404e3b8062) (w 0x9ec32d4e3d8766 0x17ec30e4e3f850a 0x390655284d3159e 0xb5a719c13b1c65))) (q (q (w 0x390e141832d0172 0xb5a2e2c5c51a1d 0x71c16a4e4581ee 0x1ef63de870c9c8f) (w 0x39262a489a50e19 0x1a02221c3850885 0x12c43354c4b9896 0x32fa725cbff18fe)) (q (w 0x71c68c4e4d81fa 0xb1a727c5611356 0xbfc70c4e5184de 0x155c4e54e5385f6) (w 0x395e26585569cab 0x1fec4018aa30935 0x147c1bc83ab09f2 0x2b5c4e588030a42)))) (q (q (q (w 0x1fc272cc7f90a76 0x396472a4e5b8102 0x200c56b85211546 0x1fe429d87fb1396) (w 0x11fc07d8cc89cb3 0x44006875e9993 0x64a72ec9150026 0x210272fc013001a)) (q (w 0x234c0098011001a 0x398e13e82d49cc3 0x23da5facbf50b61 0xf044784e658aba) (w 0x7c411f4e67919e 0x2aac5a74e698362 0x1fd42608afe9557 0x2122735c9cb114e))) (q (q (w 0x39b6396884d0a16 0x44009800d1099 0x1cb40bd80149cdf 0x5ec0bb87c69ce3) (w 0x57402a806c9ce7 0x34cc4444e7582c6 0x4400a4d33912e 0x39be4818e6e9cef)) (q (w 0x44009800d0e45 0x4c67d4e799222 0xeac1d889c699f7 0x263623a898c9cf7) (w 0xc6418d804f03f1 0x333621b8ccc9cfb 0x39fe33e8c290d01 0x19044e74e8189ba))))))) (q (q (q (q (q (q (w 0xed40488040939f 0x5ac05a81150123 0x19e2741c0e302de 0x248a742c57b0aee) (w 0xfe41fb83850782 0x2d065a0898e9d0f 0x13925dfc2e9177d 0x1fc6494e8988ea)) (q (w 0x3a36670816a9d17 0x300a747c5150e39 0x150434f4e9185ee 0x2e9e19f8ba69d27) (w 0x340c74ac131135d 0x3a5674a816c9d2f 0x2d9a5e9c41117a5 0x1e843cc4b678a06))) (q (q (w 0x31742a18a849d33 0x2a343d68711066e 0x14543944e9b8f06 0x3a643284e9d8a2e) (w 0x2e9c34e4e99853a 0x2cc625e8b309d3f 0x315a747c5171d1d 0x1fc6544ea18c46)) (q (w 0x6ee01081ba9d47 0x2902752c137135d 0x199434e4ea7815e 0x4bc4b246658c1e) (w 0x13b422f8a7e9d53 0x29fe03f816c89db 0x2882755c2050481 0x1dec2ea4a2180f2)))) (q (q (q (w 0x3abe284854a9d5b 0x207266bccd71a31 0x2e3c57f4eb18a32 0x3a745c7c9590f5a) (w 0x32041ad8b310d6a 0x2b4a759c9590eae 0x2e3c5244eb58262 0x1c447594b8f92b2)) (q (w 0x2044c94eb392b2 0x3ae62d9867a9d6f 0x363275dc4dd0cf9 0x1b642fa4d8d837e) (w 0x26741138d0e8beb 0x17a475687c08db3 0x30ee61d86a29d7b 0x35aa75fc247131d))) (q (q (w 0x3b0e2a98ec18a4a 0x2ef458a8ec58aae 0x3b261288cf29d8f 0x5e43fd8ea91039) (w 0x2043eb89af02fe 0x35b2765c07f0106 0x1744d74ecd848e 0x3b4668187fa9d9f)) (q (w 0x26ba607c0e3181d 0x3b4e04180811a0a 0x30340f882470481 0x2b744ac4ed594ee) (w 0x273e4e7869e9daf 0x3a044708509173e 0xb7c4ee82e70ff6 0x3b3a76cc88b06b6))))) (q (q (q (q (w 0x3b3e05c82411ada 0x26bc0be81311039 0x1fec7408d0311c2 0x263c16f89dd05ce) (w 0x5b405c8ecf048e 0x1eb476c8ecb02de 0xcdc4458ed70e22 0x13d276dc68711be)) (q (w 0x20722e7c6a10b9e 0x5fc0bc87fb1d2e 0x3b2c0b7816d0172 0x23845c38a8c9d2f) (w 0x1c5c2818509145a 0x17a419b898f1682 0x3b6e76d88a2970f 0x1c147288c010635))) (q (q (w 0xcdc1ad87110df6 0x237a76ec8ed04de 0x279476987111db2 0x272c59a8ed512b2) (w 0x277417387fb1d02 0x9bc19b8edd05be 0x26ba76ac88b11da 0x394402e82e71da2)) (q (w 0x1c240d886b9048a 0x47405c831b13f2 0x3b2c0b7816d01aa 0x3b6c476826f1daa) (w 0x1c26451888b066e 0x5b2768cba9159d 0xd44ad4ed39da6 0x3abe20d8eae9dab)))) (q (q (q (w 0x340c4e489d11da5 0x35ac2ab49c99196 0x3b4e2818b8493a3 0x5bc3eb825d1d9d) (w 0x3b667658e9702da 0x31aa655c0311955 0x1b8c3564edb8a16 0x5b407189b09dbb)) (q (w 0x134c2a949b182d6 0x340c74a4edf985e 0x3b3c0b64e95981e 0x1f5c03f8df11d9f) (w 0x4bc4d74ee19d2e 0x340c74a89b10102 0x3a56767816e9363 0x272a767c47702c5))) (q (q (w 0x13546b54ee38aaa 0x323a772c5530aaa 0x3b9e3eb8c8f83e2 0x2d2a774c06112b5) (w 0x2d1430e4eeb84de 0x3bb62858960968b 0x124c34084751641 0x23ac500899d1d72)) (q (w 0x1b02500c8e711ca 0x1c6c59946c18bce 0xe842d84b218d46 0xde22d8c5850b12) (w 0x2cce30e8a2b07da 0x2a92777caa51379 0x3bc62aa85570a4e 0x18ba384c70910e1)))))) (q (q (q (q (q (w 0x1d940cd855f0c8a 0x3bce21485548c8b 0x2e3a599c4731665 0x1fec4d8881d02fa) (w 0x272c46f8509136e 0x1a1c451833711c2 0x1fec7658c58971f 0x2e3e5c788ee9deb)) (q (w 0x59c595807b135d 0x2e3e5c788709def 0x272c4db8ef51479 0x1c24451833711c2) (w 0x36ac0c18c209deb 0x3be647788e10ff6 0x238477a89b11d61 0x23b47038ef910e2))) (q (q (w 0x23bc4518337171e 0x3bd62b18d189d63 0x237c40e81351359 0x1ef477cc5090a32) (w 0xcdc38482b911c2 0x2e3c47689cb1146 0x23bc75882f70ff6 0x27942e7831c971f)) (q (w 0x1c4438987050e9a 0x1f5c12e861c9d63 0x23ac1fe840d0bce 0x27946ba854b0d42) (w 0x3bee38c89b50e26 0x3bf617d82ff0d5d 0x187430f85fb1739 0x17ec2108d828bf7)))) (q (q (q (w 0x19ec36086208843 0x26d42f38b448d83 0x1fec12b87191686 0xb7c1808efd06b6) (w 0xcdc47089cb0e12 0x16e25a1cb8f1146 0x96c43586af0946 0x1c24451824704ae)) (q (w 0xb4c5dc863e968b 0x2e7413f82d6973b 0x7f435789e70caa 0x35c46dd89e78482) (w 0x2ebc4c98081168a 0x196434281e11686 0x1c2434388df0a12 0x228c5c789cb11c2))) (q (q (w 0x2b443c4b4390e2 0x108243cc31d0632 0x464089825f08ee 0x26bc55d803d0d5e) (w 0xb5c77b827f0262 0x1f5c18080eb175e 0x60c0c2881d0ff6 0x23844728b4302fa)) (q (w 0x23a201ec709171e 0x1c4c4f28a850d0a 0x9040fe86ae9577 0x35c44c98d39037a) (w 0x91c1288df7175e 0x2aec1ad8c5d05be 0xf447588a3066e 0x2e3c34388df0a12))))) (q (q (q (q (w 0x2aee43888e10e12 0x2e025a1c1311325 0x1c140e587ad170a 0x474098831b135e) (w 0xb5c16d8ef704ca 0xc040758ef9175e 0x61440e87fb0fae 0xf455d817d0306)) (q (w 0x228c19b88e10572 0x2c8201ec709171e 0x3a3c3b94abb970a 0x25a42c285b10742) (w 0x272c6094b218aba 0x159a5a2c8a3066e 0x267430e8c3d197a 0x2e160ff85f91d16))) (q (q (w 0x37a46898eab1325 0x3bf46b881bd0d5e 0x2e3c4728b45170a 0xb7c5ed4b858e12) (w 0x2e7645183371396 0xd6c55d81d71641 0x1efc38887ad0ed6 0x28040d88c0d12b2)) (q (w 0x23a45a28b9d1ae2 0x238c45c8603170a 0x228c19b88e11396 0x23b43848b8f0cc2) (w 0x272500c871007a 0xff403f825500d6 0x120c2a587d7103a 0x1d344f289b51d5e)))) (q (q (q (w 0x1c4438987190e0a 0x1c2416f8efd06b6 0x2e3c45183371396 0x2384284803d11da) (w 0xd7477d88ca80d7 0x142445183371396 0x2aee470868b11be 0x35c46ef864117b1)) (q (w 0x14240358abb048e 0x23844e5868b11be 0x1c245c788a3066e 0x1ae50088eb10e2) (w 0x23844e589591d35 0x23ac03588e91146 0x1646b74abb9402 0x2c860e38cbf05aa))) (q (q (w 0x7c4473855d1d79 0x1fc1218241038e 0x2aec12382510fae 0x2804475806b11d2) (w 0x23b44e5870910e2 0x2d0c0b3403d807a 0x1ae075807f181e 0x59e5c082a91705)) (q (w 0x1f5c180806b10e1 0x60c0c2881d0ff6 0x1c245c7803d02fa 0x1574319403d91c2) (w 0xaa602c8c9e80d7 0x3944d74a01837a 0x2aee01b839681cb 0x187a5a1c1ed16e1)))))))))) (q (q (q (q (w 0x1762213c5b5084e 0x16d62ae8b350ef2 0x17d24d8c9b110e1 0x1ef434e83df043a) (w 0xbd434288ed1c0e 0x1c443d68c8106b6 0x238c3018c0d12b2 0x172445183371086)) (q (w 0x1ef46b2896c968b 0x23ac34288ed1c0e 0x228c19b803d168a 0x3adc74a4b4591ce) (w 0x2e063848baf16e3 0x232c0cd8af11711 0xea431685ef08be 0x381c3de855d0d3a))) (q (q (w 0xb7c17a8b8111da 0x29543b58c8106b6 0x91c38887ad0ef2 0x30344ac8b350f7e) (w 0x22e44738b4511d2 0x228c19b884311c6 0xb7c5904b4591de 0xcdc62e835b048e)) (q (w 0x228c5a2865f1703 0x1a2c56e4b458e12 0x2e260758df0970b 0x2b725c7cb851689) (w 0xe7c3354b9d8d0e 0x17bc57884ed0b06 0x117c058826d0752 0x332c677870d0d3a)))) (q (w 0x28d43c789e5129a 0x1c4438987150ed2 0x27243fd44ed8aba 0x381c276835b05ee) (w 0x238c45c8b9d11da 0x23bc45183371086 0x2e3c47488e7168a 0x4ed90e2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,1425502),(21,109962371203209),(29,891813343278465159),(30,123159665131606),(34,4665484107629741617550265020448903),(38,6775141880085588885621298107613254),(44,96768768655499),(47,13624262795),(53,13651108587333000773682),(62,792729752825897095),(72,941344690694856838),(102,8117414168678488023180),(114,64684283546847403920375894),(128,963870386017198219),(131,8117544759873340907660),(159,707150362641645626),(171,121508115734677),(179,616567288431679170616388640935),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(215,194621209362531),(220,1324087979945549830),(221,1324114368224616471),(230,599232499111764944048062873743),(231,1035927981128999046),(233,6937420966373282454330931436748870),(239,101716571013289),(240,15705358563),(245,900821639964467334),(251,1342104577746755594),(252,1342130966025822218),(259,837765199746654346),(260,1053944579064430763),(261,1053937981860438154),(262,1053944578930204810),(265,247606446115881701447854997514),(269,212523165492200682788326650029407069528578917757329434),(297,277328793864097631546246447120),(314,11289668611578937106450),(315,282280554095039643588122443794),(316,2312442300355490579888528234397714),(324,837771247731761298),(325,56826413423925238221193362),(326,74055635513298410416554126),(333,819741454247182390),(335,63140763971218915807341201539184787522),(336,126034796609696959604080660),(340,8633913992795529773222),(351,12322848430735546228806),(364,828762947891413043),(389,136351858475160),(390,3449203),(393,1085496168560591049),(399,423370803921633306),(412,1414162722278776874),(421,12685099164),(422,436900844592824345),(437,14794739153262386675778),(454,118207567044679),(456,8412683688093364576391),(458,12282126478),(468,1630361895557636173),(471,1049465171511795922),(477,1049431082355728518),(484,12175256455500821782538),(485,1040449725516931207),(486,8302021236950171861131),(487,119860794843274),(494,1013428126947156118),(497,1026942225639629000),(498,614091105900292577526392905928),(528,75264524628591469214933137),(531,1085494517279621265),(543,12470404365078758055954),(544,12470512451469814947858),(545,31243321877582079523831428445331070963849705832482),(549,8117553797862142460051),(551,8486488680432355401862),(563,1116992766971658265),(576,36574249222369283047620663),(577,940939013525358918276846411805),(578,10335936647),(580,136347294523470),(585,616566986089552809716092371116),(611,1121521666105204940),(625,1117015867454570648),(627,819754099772031030),(630,9150621006134459940896),(637,133055739748507),(661,123160135155868),(662,1094477526070509718),(687,194620672491619),(688,16242262243),(690,136355885498580),(691,1062978720112394410),(692,136355079839911),(703,1441218408795824169),(726,14020070494803673833564),(727,2434149150677748454006948261855266),(728,891425031574052344718489354278),(730,4243233078744483184682),(732,1121529912375042229),(737,1080992019110232232),(738,614091106010991057464523587752),(739,9150666051479267508390),(743,7708172336237054321208571025776666),(762,2271899778577775211286597128749090),(765,75264524628591471362441389),(766,131957302050988),(767,130307833176236),(768,131957301805228),(802,549957784193497929607120731413282958934050),(808,13724918087124272185396),(811,8966135550450710519986),(812,616566985867583821208428699680),(813,134706416484532),(814,133605763907758),(815,2629726),(818,940945655496914586780666634288),(831,1121523865060548665),(833,9187577554574884929689),(849,3539038),(850,14351864145614343323654),(851,14698127502),(852,14499438098204019736582),(853,14647012050793696149510),(854,14315123789751604543522),(855,963869287847886934),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,4169446096401391386672),(860,3449143),(861,1445717609974202416),(862,2842939),(863,3547451),(864,940909694381535612592572465212),(865,3186967),(870,3318043),(872,3514653),(873,3547421),(874,3318049),(875,14499591230488700059682),(876,75264524655624065786445995),(877,14794739135668052885538),(878,14499591248083033849922),(879,3187043),(880,11745312907),(881,3186983),(883,3285287),(885,3186987),(888,299616551934922590019721297952),(889,118209782169742),(891,16617053857906804222975521130776256530),(892,14647165200672710262850),(893,3383607),(895,3121473),(897,3547447),(898,3383611),(899,3416379),(900,117660227911766),(902,1711434386572542012),(903,80273610948675),(909,3547457),(910,14942313105852063088706),(911,4243215057748501389391),(912,80273610948709),(913,1035908187906162790),(914,1089951383434608754),(915,1080944184179867760),(916,15052993570294320398402),(917,1085496168560664777),(918,702641815480746012),(919,3724368744495445259213762556098501381221564482),(920,8929061901822569136274),(922,827009236169686802115452338255),(923,1035946675981058201),(924,423381800648753166),(925,3514703),(926,3187027),(929,3383639),(930,2332717293200714834256562932154390),(932,3514711),(934,3383643),(935,3416411),(936,3514715),(938,1116972981198831736),(940,616566985867583821208428707872),(941,13577312604388730871887),(942,32644576221327636767703069),(943,1053922586415644778),(945,122408203798455938494070850),(948,3383655),(949,3449191),(950,3481959),(951,4464630029825859649565),(952,916177787583101432530488442964),(955,2974017),(956,3416427),(957,3481963),(958,824252750187544710),(959,2271899778577775247328590166507581),(960,100949254004974105169363023),(962,1666398390298755122),(963,13651108582383788974135),(964,783712103579754587),(965,1008926723457204320),(966,571996609764109550677930729494),(967,3383667),(971,297140974714950986839901093940),(973,1657386792460812368),(976,15089945614031377539106),(977,508965588073840688),(980,1085495067505197165),(981,1414180314733232157),(983,508965588073939004),(984,1085496168627699915),(988,436900847076180048),(989,1400971),(990,544998783139414076),(991,3440734),(992,3473502),(993,14429692051),(994,614091105900292577526392914120),(997,15101239470),(1015,684627416971264024),(1032,4464634545524142047326),(1033,15101263965),(1048,13208413748962376736809),(1049,132505110683753),(1051,819735405792378934),(1053,837749804301860922),(1054,14161199251),(1056,80273610948686),(1058,14315123807345938333762),(1060,981864992377716826),(1062,1008886590141939808),(1064,1026919683100868776),(1065,125903880405126),(1067,1085489020191482032),(1069,1441184320109936669),(1071,5050926655077383331691285249196232),(1073,2842718),(1075,481935743771099215),(1077,3579078226248215167008),(1083,9187573052624927908041),(1084,52174511276858908223245567086349860904),(1179,111838699131638170830815314),(1180,100949475365906288218857546),(1181,196819561537603),(1182,196819561537571),(1183,125359158403281),(1184,63144820470472317848695823777978089506),(1185,9150621011627119288416),(1186,9150621011629736509529),(1187,69518842983037269615321177),(1188,833263249520951440),(1189,9150666047626010296409),(1190,3449209),(1191,3088705),(1192,1441214006923829265),(1193,1094503917638443206),(1194,299616551934922587820161171488),(1195,13872496542763753201752),(1196,3383390),(1197,8633913992245169733770),(1198,15101263953),(1199,544999332895195192),(1200,436900847076114464),(1201,436900846807679008),(1202,10336018579),(1203,2028448957264014187371642338213922),(1204,4243233078744483151910),(1205,544992735825428536),(1206,4464634545523806421080),(1207,1855549574715605048),(1208,100615380738099),(1209,74962256293719262832951494),(1210,71032804635589902595661994),(1211,1058448728581857422),(1212,2434178864865468816020628893401122),(1213,1094475876802961555),(1214,1058448728514674830),(1215,8855419025868775497821),(1216,3506270),(1217,423369154989801494),(1218,1080949679992578107),(1219,10134642830),(1220,1020099166546597750554042433568),(1221,1396182408629731366),(1222,136355885293753),(1223,175925820325936),(1224,129204361674891),(1225,828762948495360138),(1226,132506722082992),(1227,118211527385238),(1228,8892375605098747134086),(1229,2629947),(1230,1121528814205984944),(1231,1044962122311065775),(1232,1121523864993988761),(1233,123709018415257),(1234,3121505),(1235,14429659278),(1236,14429667481),(1237,1089998115900416135),(1238,84672663699510),(1239,963850593868234838),(1240,117658281517142),(1241,819735406127923254),(1242,3514721),(1243,4464548966684787441689),(1244,3579078221850168655904),(1245,3481935),(1246,132506252411081),(1247,262473513392650549699564290058),(1248,4280068013498871275549),(1249,240188780772735502628699062304),(1250,837755852756664378),(1251,1094495120471548102),(1253,1835103),(1254,7822338331537795268742),(1255,14020646993487718981692),(1256,1026944424595849361),(1257,4464634531777025081376),(1258,2629943),(1259,3449175),(1260,36574286111353832382849049),(1261,792729753295634571),(1262,1117010367546572857),(1263,1040432131183337622),(1264,9150593984536427307062),(1265,2892119),(1266,3416445),(1267,186346119816440083542518367503231674789393712565805142),(1268,1117015865104793657),(1269,12550611091),(1270,29319919527920163138961440),(1271,986407080079573139),(1272,824241204979908742),(1273,102814740168794),(1274,96217603424395),(1275,102816082477195),(1276,18136064257745605194104854),(1277,14698602643),(1278,3383631),(1279,2892111),(1280,70729023460506727251017897),(1281,1085494517078286505),(1282,136905573990457),(1283,1044962120432017583),(1284,1040432130981970062),(1285,8486484121853924925523),(1286,8929260079443331440723),(1287,51681073430560),(1288,136905572950073),(1289,1035930179346415677),(1290,1089973374874959933),(1291,13577312603838975057999),(1292,128653330300989),(1293,13208413754460270542886),(1294,95667310641286),(1295,8634085096041432768608),(1296,842269899086766219),(1297,972895731307430035),(1298,74962293209726508034556072),(1299,16711983288),(1300,102816686727315),(1301,132505715417264),(1302,3481969),(1303,1117015867252916313),(1304,123159933321309),(1305,131957301846188),(1306,3383659),(1307,11585325457051757240346),(1308,14429937811),(1309,209460992081952),(1310,522468138336845856),(1311,10537320595),(1312,282280555275775397087943393298),(1313,8929287095548503801968),(1314,130307833036972),(1315,7896026202252887867535),(1316,226503422312480),(1317,103367400792108542938767439),(1318,1445688469694595098),(1319,73148055835491134084399250),(1320,2028448957264014187361744988487686),(1321,29922832695026112912244742),(1322,3416435),(1323,80273879416966),(1324,136349642858551),(1325,1445688469694529562),(1326,837769590141820953),(1327,14429569159),(1328,1261591),(1329,127006881923177),(1330,3121467),(1331,13872496541113814548536),(1332,34758831188952601950683158),(1333,103915594293390),(1334,96218677321870),(1335,8633913992245169840270),(1336,11585073225236054728730),(1337,819751900614344758),(1338,98416425255046),(1339,51681006338090),(1340,1094493471136735379),(1341,132506722107441),(1342,1121530461929537689),(1343,11745312913),(1344,8006823787225169404044),(1345,131953073455153),(1346,1711429987989159996),(1347,3023191),(1348,1035946125889290383),(1349,1035946125889290374),(1350,1657386792460615728),(1351,8412728729038447386824),(1352,1013430327178862800),(1353,123709823836373),(1354,96218408665227),(1355,118211594215559),(1356,1026942225639637192),(1357,8412710711340798976150),(1358,1711431637256339501),(1359,1013428677844312214),(1360,74962293209726508034818248),(1361,1026944424662982860),(1362,1121521666642092236),(1363,100615380688935),(1364,123709823754443),(1365,68916926151810173283926151),(1366,118761685573767),(1367,1026944424931451080),(1368,13872496542762007986201),(1369,14698004619),(1370,136903694680169),(1371,136903694032953),(1372,75264635363109006095352008),(1373,117661167575191),(1374,1914089222441615402),(1375,69519986937908557633470598),(1376,8486326530506415587462),(1377,15369715807),(1378,14631157855),(1379,136354072559711),(1380,981864992377716831),(1381,14056855885013754511392),(1382,8043730760880152952927),(1383,1085492869623087313),(1384,1121529363693240532),(1385,10335953035),(1386,119858982019126),(1387,119856968753176),(1388,15101264077),(1389,1117016417008984216),(1390,14631485535),(1391,15369683039),(1392,14362722399),(1393,963850593868234847),(1394,15101296841),(1395,128657222615135),(1396,117657408626704),(1397,131955757547615),(1398,106389936675054051826204704),(1399,101167351906343),(1400,2454431560583041301546289728946210),(1401,119311374540934),(1402,1094495120471548054),(1403,133056142303399),(1404,101167352160403),(1405,123709823754385),(1406,544998783139381304),(1407,436900847076180000),(1408,423388948615282714),(1409,1163291),(1410,53332421525578),(1411,2028466290842674116885172300431366),(1412,127007620407462),(1413,175925618802717),(1414,7505387856700126030729720984199195),(1415,1630365194696540234),(1416,1121528813870252208),(1417,2028466291749516060052333485178886),(1418,1026944424662892697),(1419,132502963167313),(1420,132505110650929),(1421,931027632500442595834974175257),(1422,8892384613399460028624),(1423,72846451646456524242059469),(1424,1040432681274704047),(1425,62871522110316104501043340),(1426,1558298803491651610),(1427,118211594018951),(1428,13577312604388663763017),(1429,84672462856331),(1430,29319698108436787558088721),(1431,1085494518957400233),(1432,106389936675054051289276448),(1433,8892357585753643548848),(1434,3407966),(1435,436900846807285789),(1436,508965588745044048),(1437,436900847009071136),(1438,63778922938460),(1439,123709823844433),(1440,3984911084076289949744),(1441,1040455771153162409),(1442,74961296860336300787154976),(1443,4237642502641024136902981601790237691821367330),(1444,1094493471136465043),(1445,423371354281492506),(1446,1228827),(1447,118761685926023),(1448,436900847076179993),(1449,1121530462130856089),(1450,175934275977248),(1451,10336018567),(1452,15101296729),(1453,1035946675981140168),(1454,118211594469465),(1455,109413756493959),(1456,1121523315305275561),(1457,616567892894588977933727752392),(1458,1121520017039089872),(1459,123709017530457),(1460,130307229155533),(1461,13208413754460270772294),(1462,950360688727310483),(1463,1121528812326559913),(1464,64684320575457286539067478),(1465,13208332681419164295238),(1466,8966176093294126874824),(1467,1044962122311319752),(1468,175933739204640),(1469,1121530463808970968),(1470,15200554017583746646048),(1471,12282183827),(1472,11806956639305094094880),(1473,616567288431679170616388649127),(1474,15772336223),(1475,529872492916559977553905254448),(1476,100617059246225),(1477,7302553858654636807934968194465862),(1478,9187514500331140169928),(1480,221199),(1481,15101239504),(1482,12765570287955624935439),(1483,1121528814205984976),(1484,1612380482799722594),(1485,1228939),(1487,53332421574688),(1488,13355924648406880313355),(1489,1085496168627699916),(1490,4169446089802912104465),(1491,1842027227269890082),(1492,9187573055923462873301),(1493,74962256293719261087293511),(1494,3984920108318981578781),(1495,133603012305043),(1496,9187573055923462799573),(1497,16617114724944771795730637837180223498),(1498,1855549574715605080),(1499,1261583),(1500,119861331779735),(1501,8117522241875204046988),(1502,123708816728209),(1503,544987235649716256),(1504,423370803787333661),(1505,284755831186615783449415794710),(1506,2312442300053332916468614301057042),(1507,72846488431799447536992288),(1508,1121523315305160857),(1509,127000640020519),(1510,1228815),(1511,145657470096019569166547312004427082432546),(1512,75264524655623515829674192),(1513,1657386792259428429),(1514,100949106390483070995275783),(1515,36574175444404037701009440),(1516,63777983397948),(1518,132505111232621),(1519,14020610977884839313457),(1520,1044962122311344342),(1521,14020043460559512240179),(1522,69293514628531661270652851772896010322),(1523,1040450275608019079),(1524,15237433993832704917530),(1525,792729753094414482),(1526,2069053393575331976329668780900358),(1527,16617195862012337906097615151594356742),(1528,2028466291749552967052931537059858),(1529,1666466560019808338),(1530,2434166482744992868098160277864488),(1531,10067517575),(1532,12618090910408166268950),(1533,12282085511),(1534,9187564043226314358984),(1535,279807395206457740615961870370),(1536,221207),(1537,1441205211099496473),(1538,118761685434451),(1539,4464634531776957775897),(1540,1085496714625130601),(1541,14020647011079904788537),(1542,51681006321696),(1543,86321931640974),(1544,66498742345067553988214924),(1546,118761684885575),(1547,856719797112265680849350508615),(1548,12618090910408166268998),(1549,15827743316089871466576),(1550,508960090381549647),(1551,226503153811488),(1552,4464630028177397710880),(1553,118761685926041),(1554,972895730301067417),(1555,10066550799),(1556,134705812611288),(1557,12349530259),(1558,113652604392412726822567977),(1559,1085492869623152852),(1560,1711431637659377756),(1561,9187568547375831818456),(1562,8929206035155875692742),(1563,8929264583050610270409),(1564,1085494518957662409),(1565,423371354281426970),(1567,103375480398456633684475911),(1568,67963555842068352477073370509482319890),(1569,72846340947973834312122568),(1570,1657386792259280973),(1571,130307833028746),(1572,1085492869623152855),(1573,9187582063672540201140),(1574,1089990971021205705),(1575,1085481871217631337),(1576,9187568547375093317812),(1577,75264561580636860640370904),(1578,1121529364297220297),(1579,8929061902373466046630),(1580,12282175630),(1581,175925820325920),(1582,175925820260384),(1583,299616854756740847033538379810),(1584,9187568545176003158217),(1585,842273746773524627),(1586,522480785271013458),(1587,247605539200120032794440384522),(1588,4280162597888548651090),(1589,104575551798932480008347677),(1590,963865984279191577),(1591,134706416484541),(1592,931005871208383140415272714336),(1593,116009685147786),(1594,100065290084406),(1595,100065894080566),(1596,9150404798711757217846),(1597,94018647244934),(1598,1711427238203187229),(1599,299615645683329272013247643682),(1600,175929981050912),(1601,1711543786435682336),(1602,1026944424931295389),(1603,1441184319908610073),(1604,990894734506696851),(1605,819733753773039670),(1606,96768768655505),(1607,96768768483371),(1608,72846045714490915384860847),(1609,1085463728873414798),(1610,1085463729074946190),(1611,120406792102030),(1612,8486322025257252274310),(1613,71032878224384719387189382),(1614,282280555164959807612756787240),(1616,75264524660127665212891353),(1617,1085463728604979342),(1618,1044962122311000233),(1619,1085496716772638891),(1620,12550643854),(1621,1049465169229701263),(1622,118761685434503),(1623,1040428282691272873),(1624,614091105752709613889171071176),(1625,1080963972637270070),(1626,66498447057536491931697290),(1627,8265118744350733107257),(1628,96218677100583),(1629,9150670557827942441133),(1631,1040432681274695830),(1632,788210208669253766),(1633,981902926401323098),(1634,981868288160776225),(1635,968382784086392978),(1636,968357492902936600),(1637,13651113095330943262802),(1638,111829918476942290041921591),(1639,15369437304),(1640,1878064824006098994),(1641,11437499272096421175334),(1642,128107534688406),(1643,1040455773099180175),(1644,1693419988063158328),(1645,1008885488952279121),(1646,995413729444282515),(1647,1878064273109434418),(1648,100615448510550),(1649,1657439569421631536),(1650,824254949210833034),(1651,1121528813870399654),(1652,981868841540862042),(1653,10067550355),(1654,1089990964712218714),(1655,13651113095330943262770),(1656,100949106390486919353589774),(1657,13577312602188029493265),(1658,133604085973087),(1659,12550643862),(1660,19949416044135956002979846),(1661,8929251051358054056050),(1662,8412526042313250930856),(1663,837768498281513018),(1664,11745280135),(1665,11745304711),(1666,14698094739),(1667,102816149790859),(1668,842269349062525062),(1669,8892118868581959295122),(1670,130307833077932),(1671,1085496168627437740),(1672,102814606057614),(1673,99517547561103),(1674,12282183833),(1675,1085463729074913426),(1676,1040455773099180166),(1677,100616455241875),(1678,1094503917571063974),(1679,131947905556497),(1680,824254950485901447),(1681,1008891537675518010),(1682,601703846640862854327546560650),(1683,14429905038),(1684,532377692250503800826799186058),(1685,9150566928848098377817),(1686,9150634525731381903510),(1687,8264979100320718872634),(1688,100949253964441708053258310),(1689,827014675118119710667733123086),(1690,1013422628717961364),(1691,8966153565944704819334),(1692,96217066496016),(1693,96217603424391),(1694,118209245298823),(1695,968374534997622918),(1696,968374537145409671),(1697,968374534997680271),(1698,119857237205085),(1699,1116971880478941265),(1700,133049028091982),(1701,1089999760805240938),(1702,1013429777423040668),(1703,56826413423925238221193367),(1704,8486321992267675230262),(1705,8486321976872633163830),(1706,2028466291749516073564784185065478),(1707,842269348727054478),(1708,12550520971),(1709,995390085313699978),(1710,96218677297287),(1711,15504023766),(1712,121510666248348),(1713,123709689503900),(1714,15100256345),(1715,1040455770549117063),(1716,127558852501670),(1717,1026944424327389329),(1718,96768768532615),(1720,828762948562706598),(1721,1008923428546740368),(1722,12987016787981905813536),(1723,13577348635934797389872),(1724,8892384612849704247497),(1725,481935193277063182),(1726,96768768688143),(1727,8892357587952868196564),(1728,104576031423286146071388186),(1730,1103505618395398300),(1731,599232500292505206097327055048),(1732,1117024664621359272),(1733,131957033476281),(1734,1121523315976298665),(1735,9150422813659485626426),(1736,9150548930945954291766),(1737,8855378519866314449039),(1738,1117024664621293736),(1739,74959009283906837427200087),(1740,74962293182682366792278184),(1741,828762946549137542),(1742,1008923974476701785),(1743,1117015863091470423),(1744,84122774093878),(1745,12282282131),(1746,131955691233424),(1747,8855450586257519452304),(1748,120407731691654),(1749,1117015867252736089),(1750,963853889651286094),(1751,1103483076057931942),(1752,8634085116382599127127),(1753,941344690761965702),(1754,1085492869622997145),(1755,128104850071694),(1756,7932888164652555518086),(1757,1121528814071316649),(1758,1026944424528707788),(1759,8412728729038447386839),(1760,8154438261760695328822),(1761,10268844167),(1762,134706416558269),(1763,73146875099735434166681735),(1764,522468138068213789),(1765,13208386729564038815782),(1766,702640713217220636),(1767,8744810635517526139046),(1768,990912328102002771),(1769,12282208403),(1770,13208337187767973437478),(1771,14698340499),(1772,16175112368),(1773,8486475169636828758150),(1774,614091105974070521880817033383),(1776,133602945056915),(1777,792729752087707787),(1778,16242204843),(1779,15100256337),(1780,8412544060559849750675),(1781,10537255051),(1782,11745337483),(1783,91819288445062),(1784,11745280145),(1785,1121523863249158325),(1786,14020070494802264154141),(1788,9150675058121249792105),(1789,564555066033151200969620537478),(1790,1116991675178483832),(1791,15705333939),(1792,14698274955),(1793,846824135148410040490903928854),(1794,11745280139),(1795,1089988765688963158),(1796,125900994306119),(1797,13355924648408021327914),(1798,1058442681200779430),(1799,968375087236792473),(1800,13651113095330339184727),(1801,8412728729038313152669),(1802,136355684065397),(1803,9150675030637351862389),(1804,124806650757288),(1805,74962256293718160435437736),(1806,8412557571359201657000),(1807,68915413320611904489603206),(1808,134706416476340),(1809,1089950282312196177),(1810,1090003059340124272),(1811,1117012564825276509),(1812,1089990967061004381),(1813,30225912776728252397215784),(1814,7859263338288086687922),(1815,1116992770998689846),(1816,13872496542763753201720),(1817,6899906541816393212043),(1818,68915671629080378624761991),(1819,2292159898610742275262896285294626),(1820,16242204859),(1821,101167351849095),(1822,136903225057464),(1823,1103498469489172659),(1824,75264524628598618792001709),(1825,6936818046012461760659),(1826,968375087236792467),(1827,1040432681274720431),(1828,299616249703467686362427654176),(1829,511804786775567017320404041085301027045410),(1830,1040449723772100783),(1831,73148646203360735290384559),(1832,11437499272096421175318),(1833,1121521114201645228),(1834,14497218655),(1835,136904298914000),(1836,121506236194840),(1837,83572481417240),(1838,1053941280395296874),(1839,8412526040113959207050),(1840,98967590600782),(1841,828762948898177171),(1842,8486484121854260568154),(1843,1008926170479853643),(1844,96768767647783),(1845,67706708771828323725033504),(1846,67707889381477186628796509),(1847,1008905284121591904),(1848,47153494062834282639663137),(1849,684626314707345437),(1850,66498447197157976588845200),(1851,564555065922452710034360025104),(1852,1035926881885814886),(1853,1094495120404390089),(1854,94911671576630870917136428),(1855,136904298922168),(1856,136904298659993),(1857,7969934784533892325510),(1858,16711983320),(1859,6774904233074746505169469876854798),(1860,9150688561780017922200),(1861,132502896590993),(1862,100615649837142),(1863,14942313113000029519938),(1864,1441218407722090521),(1865,14020047966908321333281),(1867,963866533296349201),(1868,2434178864865948503441732438204450),(1870,15052993577442286829634),(1871,123626685103568789487026210),(1872,6863017558368784269427),(1873,102816082534545),(1874,64684431138816591129526358),(1875,282280555275775397087943393307),(1876,10537345171),(1877,1058442681200525451),(1878,1914089222441812010),(1879,106389641527148872741421073),(1880,794789847455291094870581010458),(1881,164713282907308015925002468046619172683808),(1882,10537279627),(1884,1121530463808970936),(1885,1121530462734844057),(1886,508965588342390826),(1887,175933739196472),(1888,8412728729037775806609),(1889,8412728726288996737169),(1890,1026944424595398801),(1891,1026944420635943057),(1892,1657386792259280913),(1893,963866537121988641),(1894,96217401974833),(1895,8117544790661948219532),(1896,75264598474125008059506897),(1897,208923652759612),(1898,70729023424464184121835655),(1899,27717746902),(1900,1085485169685217313),(1901,104575662488404121520398365),(1902,10884029392041627942946),(1903,1121528813669064924),(1904,963867089025286177),(1905,14765654111),(1906,1026944424863801489),(1907,7895999193295144443920),(1908,70729650663315482233585806),(1909,4243174508307478405146),(1910,3579091738697773875229),(1911,9187564041576979726537),(1912,1121521666642018461),(1913,132506252443793),(1914,8966176092743229816966),(1918,9187442420744721891414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b744e4c6871c9d 0x21c45a284ed170a 0x374c5b844ed8e12 0xd6c24182df103a) (w 0x1c443d686bf0ea2 0x237c76b86a31302 0x91c47683370d16 0x228c3848685181a)) (q (w 0x23aa5a2c871170a 0x2047464b718bd2 0x2e16384811d1606 0x23ac3eb82511519) (w 0xff4552841d083e 0x144c40e8ef10aa6 0x1c5c7588a2d0a06 0x279a5c7c33711ca))) (q (q (w 0x35c44c981bd0102 0x91c16f81e1175e 0x2e3c62e835b1702 0xcdc01e8691170a) (w 0x23a438484ed1146 0x279e43888df168a 0x1b046e7859d1731 0x2dc434e46c18c3a)) (q (w 0x19ec5528641132a 0x1dac2c2859d0d02 0x25640d887bf0f5a 0xb7c4738d710aba) (w 0x31741ad8b81048e 0x21c434388ed0cbe 0x228c19b803d11ca 0x2d14474870909da)))) (q (q (q (w 0x2dc656e89e793ce 0x2e0633e8ed30aa1 0x2a9426984570799 0x185c5c04b8591ca) (w 0x37a44c98b850d02 0x239412b825b1dfa 0x2c3c1f98a8c9703 0x1c5c5168711146a)) (q (w 0x390454885fa87e7 0x26bc1e8844a9523 0xf4404089da87a3 0x10a420e851f008a) (w 0x390462a8a91159e 0x1a1c47283011dfa 0x134c55a40459b76 0x1b040d88acf0b0a))) (q (q (w 0x2e04022c0451ae2 0x239446583f311d6 0x1c4c4f287110ed2 0x23b447488e70aba) (w 0x26ba1e8c7090d0e 0x50c0a38ce11b8e 0x239402243f38e12 0x2794388876907e6)) (q (w 0x23a4473855d0e26 0x116384868711da 0x17a41288ee70ba9 0x1574123804511d6) (w 0xcdc01e88e707a2 0xfcc47688e91146 0x1163888a350d0e 0xf21e8c9c90e11))))) (q (q (q (q (w 0x2e144c9444b9cfe 0x37a47208b828d83 0x6f422586c115f2 0xd6c12382df1ae2) (w 0xfcc1e8804518ba 0xf44728b710d0e 0x1c2427688a3066e 0x11643889e7168a)) (q (w 0x154a1e8c1bd18ad 0x112e20f83f3954a 0x1552276c41f1549 0x3b64438444b8896) (w 0x5d440e46c1808a 0x3b9467087fb0262 0x3b2c3eb816f02da 0x1c2443888e51d2e))) (q (q (w 0x21c24e4c045007a 0x279e02289db9d2e 0x1c240758df110e1 0x2a4638688ec946b) (w 0x1c4c47489e50d0a 0x1fec17b898f170e 0x23ac4f387d7146a 0x140c45183370d82)) (q (w 0xc0474046c191be 0x14946b58ef093cf 0x5fc0ba87d7103a 0x28d647289e70ff6) (w 0x1fec3eb8d6b1345 0x20741bc817502f2 0x2394291851f0a42 0x91c770887095f3)))) (q (q (q (w 0x28d44778af90d82 0x11401e87091392 0x11621289a2807b 0x20b2249c4930c35) (w 0x142447f46c18c86 0x12b420688dc9393 0x24ca51ac5490a96 0x90c00c4af997ba)) (q (w 0x2d1612380710362 0xd7a5b8c5bf0c3d 0x2e0e1728b81849a 0x1a7a5c2c2450031) (w 0xd0c40d4b878a12 0x8c4114899c971f 0x152425687e89733 0x37345764a35946a))) (q (q (w 0x28d651a8519105e 0x347c3ea840b0fc9 0x16662dd859895db 0x23322ddc4791c7d) (w 0x15342848b9d881a 0x14245ec4bdb8a92 0x2f7612a824097b3 0x119c3f94c1383f6)) (q (w 0x4472f446794b2 0x327e48e8cfa987b 0x32f63f482e90f9d 0x18603085e1188d) (w 0x21bc4408a4b10f5 0x17863ab874310e6 0x1d0e05a847d01a1 0x10aa525c5090fb1)))))) (q (q (q (q (q (w 0xd0c4154c4787ce 0x22ec43388c299f7 0xd0c3de4d1f86ca 0x2334092881a9adf) (w 0x373e0e18c569b07 0x377e2b9856f0cd5 0x37de16f82651c1d 0x45a720c5b30d01)) (q (w 0xf6c3bf40d181a2 0x13d23bfc69b0d3e 0x2cd44b0874f07aa 0x4ec7524e4f8a0e) (w 0x397e5d38e9c8277 0x39de00680131ced 0x39fe17c827f1c1d 0x1a72746c3a50f2d))) (q (q (w 0x38fc33e4e95853a 0x1aac364812a9d2f 0x5f40c287c88257 0xc0c32a867c8d57) (w 0x11cc23d81148d93 0x3a961c285889d37 0x3ac646b85e911b1 0x237275bc93f02b5)) (q (w 0x37f2765c88905d2 0x1cb2273c4e705d2 0x3b4e008800d0026 0x258a595c1311655) (w 0x1c9a76bc4ab080a 0x3b66008800d0026 0x18ca770c17d1035 0x2f02773c26f086e)))) (q (q (q (w 0x22ec4b34bc182fa 0x259a77bc8f3108e 0x3be642e8917118a 0x8c630d82311a1d) (w 0x1ac230dc50911f1 0x294277dc1270252 0x88461e4efd8866 0x24ac718892e9dff)) (q (w 0x38c445a4f019246 0x2a12781c8ad1162 0x60c4044f058f5a 0x4400688489e0f) (w 0x246476c4f098026 0x3c2e1c289249db3 0x3c363fc84c111b9 0x22d2784c8f51e11))) (q (q (w 0x13043e34f0f8982 0x152c786840d0fd2 0x1f7c73b4f118a92 0x1fac0c087c89cef) (w 0x3c3c3fa4e739ce6 0x3c4e28c881a9e1f 0x201278ac5091e21 0x5dc40d4f17895e)) (q (w 0x14243fe4f198ff2 0x2bb43dc8a4b0302 0x20aa3dcc53d1b56 0x1a8278dc80902ee) (w 0x2a444774f1d9d62 0x57c23d80ce9523 0x102c4b14f1f82b2 0x292c6958bda9e43))))) (q (q (q (q (w 0x1f9a5edcf111e2a 0x24c2788c8db081a 0x255c4134f1595fa 0x12e43944f238d82) (w 0x373a792c411082a 0x3c544994dcf834a 0x440068e1e9e4f 0x12841d684e89c3f)) (q (w 0x167c4b543ad893a 0x34be69788a49e53 0x2bce01b849715e5 0x33ba795c59f1671) (w 0x3cb6498892b1c4a 0x2a326a5c5e91a95 0x17a459e4f2f8836 0x3cce0f485929e63))) (q (q (w 0x3732769c8251da5 0x12bc4754f358a32 0x2a1447d4f379012 0x36c66d888e89e73) (w 0x1ee657687b912c5 0x3cee3fa84af1145 0x3cf63f584af1039 0x2aca103c7bb040d)) (q (w 0x1dc02f4f3f80ee 0x3d0607c8bf680bf 0x349a7a1c64312d9 0x307478c4d439a86) (w 0x165a78ccaff1e36 0x15c04245978c7a 0x2741da8042810b 0x3ca4393463d8132)))) (q (q (q (w 0x5ba78dc7230eaa 0x21607e816b010a 0x2420f7c1ef0775 0xad43a14027804e) (w 0xad60768cc88123 0x33c21ddc3711af1 0x14e469847438a76 0x33c62988eda9993)) (q (w 0x2cc258fc375163d 0x14c475745358a6a 0x28966ec8a249663 0x16ba630c37118c1) (w 0x62c63345af8ade 0x84e0c5821298cf 0x17d2698c00b1d05 0x14dc74345f58ae2))) (q (q (w 0x17ee0d585fa9af3 0x1d12210c1ab0841 0x14e439c47458a62 0x59e51381668e73) (w 0x124a299c5331469 0xdc46da44939bb2 0x360629c8d80946b 0x2d02630c3b118c1)) (q (w 0x14dc5e14b41866e 0x2cce6ec8b328a6f 0x2f62210c25f0841 0x14ec22145318a62) (w 0x2f0e20683f68887 0x1df25ecc36f1ae5 0x35244ab477d81f2 0x24924abc8d911aa))))))) (q (q (q (q (q (q (w 0x22e26b9c9331e5a 0x36d61b088c71832 0x293e5938033149d 0x27c2741c2271879) (w 0x5bc02b8c2b1c76 0x241a71dc0fd02d6 0x29545f24e878bd2 0x4745f44be58e9e)) (q (w 0x14de2ae853697d3 0x13962ab8b9309c9 0x228a757cadb085a 0x144c40b4edb9b1e) (w 0x365c78d4f2d914a 0x3d1e02d85009e8b 0x3b3e2928ecf0aa5 0x24344858a310f79))) (q (q (w 0x154c26a8c2e9e93 0x3d361c288f69e97 0x35da7a7c48f17f2 0x103c3a14f518bd2) (w 0x155c5408b229ea7 0x4c0c88d189503 0x201a591c00d0022 0x23da7aac8e9096a)) (q (w 0x6527abc827024a 0x12b44534f598506 0x12d440448a39146 0x25ac57e8df89eb7) (w 0x239c25a88049ebb 0x3d866ba88dc9ebf 0x1b022e2c5c51449 0x33b4350869d0a26)))) (q (q (q (w 0x36cc08d46c18d3a 0x3d747934db38aae 0x2e7c34388fa9e4f 0x36666cc85c49ebb) (w 0x343c2e281e30551 0x11a4324896683c7 0xcf463e869d0752 0x292e20d8a4a92cf)) (q (w 0xc727b1c2650c7d 0x155a7b2c24103e2 0x3d9e2648d631cf6 0x2d1a1e8c1a507a1) (w 0x50c3484f6997fe 0x3f40b580851a86 0x2a8c54f4f6b9356 0x2c9a54fc41f1ad6))) (q (q (w 0x349602b800b1a4a 0x163c4c6c98d0c7d 0x368c53c82870942 0x15c69289f108a2) (w 0x349607e816b02de 0xe4c6c5859705b9 0x27c45938be70396 0x374c0b5813102de)) (q (w 0x38ec69280fd1c76 0x2c9e2518c048b2f 0xde2602c5131be9 0x1a2c28f85210776) (w 0x37f42568e6e9b17 0x12b44844f6d8d5e 0x22d27b7c93311d6 0x2a9c2c448a39146))))) (q (q (q (q (w 0x127c217837b0c66 0x6c46e54aa7893a 0x3dce1418e449ee3 0x37aa7bac1fb1879) (w 0x3d0c4594f779a26 0x1627bcc8b1115a 0xa1c7224f7b837a 0x3aae03c8eaa9efb)) (q (w 0x1e74405859f19b1 0x256426089451296 0x3dc4f74cd99e4e 0x3dfe205874293df) (w 0x202a7c0c2f70fdd 0xbdc40488051e86 0x14f46d58f271e87 0xb4c1a3832c9f07))) (q (q (w 0x341c536824504c6 0x3e160a280810402 0x34e26acc0811ab1 0x60c3f74f87830a) (w 0x3d0e7a18cd89f13 0x14b27c5c1830fe9 0x3e0a296c285157e 0x1a1c4524f8d8d12)) (q (w 0x3e4619b8e909f1f 0x14f457f8eb51461 0x3d167c08f449f27 0x1a1c5258f9316fe) (w 0x3e344b18aff007a 0x3e0629e8dab1f06 0x3e464588f911011 0x292c7c9812f1e89)))) (q (q (q (w 0x3e447c086871462 0x25644b18aff0e22 0x14f46d58f8d007a 0x1dc3dc4a4b9f06) (w 0x3c623dcc53d1b56 0x36ac3dc8deb1a8a 0x1ee60408ab30a7a 0x374c0b7807f1ce5)) (q (w 0x643dc8f4501e6 0x3e0c5258689007a 0x292e29e8f428f73 0x200440385e9168d) (w 0x25144a5893b127a 0x19a433384c1096e 0x292c3c187ad0ed6 0x14f44ac87bf19b2))) (q (q (w 0x2d1e344868d128b 0x202c19b86430a61 0x292c2608f0f1a56 0x3ca24a2c9450d16) (w 0x142447b87fd05ee 0x2bfc3888f910d0e 0x3045444a4b92b2 0x3f40b7816b1f0e)) (q (w 0x1ee44a280191496 0x32043d047b9968e 0x25043948541181a 0x28b438887ad17a6) (w 0x1fdc3e0833712b2 0x252c4a388010fda 0x130425b84bd1e1e 0x1ee629e8b470f72)))))) (q (q (q (q (q (w 0x251651489f70e4d 0x251e0758f8702dd 0x1e744ab494b9452 0x251a4abc9591e42) (w 0x1ee44ab8a4b93d6 0x1a3c47d49578032 0xb7c4a54b47973e 0x644ab8b471e2a)) (q (w 0x3c44f8494b8f72 0x249c71b8d7692af 0x352c5e98861118e 0x12dc2b986630c86) (w 0x17a44084b47897a 0x239c474859f19b3 0x37e466c892c9a97 0x1e8474e85ac99b3))) (q (q (w 0x383c16f835f1e02 0x63c1b3856d04ca 0x10bc66c862d0c62 0x2d1c6a580f1093a) (w 0x12f425684a31902 0x1eb43ce87830e22 0x2d1e59a8a5512b2 0x31a2525ca4b0d1a)) (q (w 0x3c424e892b085e 0x38944988f6f0d1a 0x128c00c8a4b124a 0x1a243dc853d1296) (w 0x190c304869c9297 0x292e4938337181a 0x66c3d08333141d 0x25b4234871d0e52)))) (q (q (q (w 0x292c2cf893b127a 0xbc420884151bbe 0x1e743d6876b05ea 0x1efc793896315fe) (w 0x374c4a34a4b92b2 0x292c3ce817d1e46 0x252c00c8f7912b2 0x47468a4a4b8f72)) (q (w 0x1a745788217063a 0xbc428b85150cd6 0x1ef43ce87ad0d7e 0x21744ac86a31e4e) (w 0x24c47128925118a 0x2b2c5c34c69866e 0x292c6344acb8a12 0x292e3dc894b1ef2))) (q (q (w 0x31a61ad83371165 0x18c266cc6670c86 0x18c64598f031bee 0x14c434f85171ded) (w 0x30342bf83370496 0x32043458cd90c62 0x10bc25e84b7168e 0xf407884a3093a)) (q (w 0x1eb43ce8711095a 0x18c659a8a5512b2 0x2d1e16e80c30e61 0x18c419b86431d25) (w 0x1dac50d88ad124e 0xdec4ac87bf0f5a 0x12745a381b1093e 0x12b401e80f10946))))) (q (q (q (q (w 0x18c64a58a4b0f72 0x24ac345853111f5 0x3894498833712d2 0x6c431889251162) (w 0x127424f837b168e 0x128c256803d01e2 0x18c64a587b91496 0x35dc309841518bd)) (q (w 0x167c49d893d12da 0x1efc3b589590f06 0x3e3a525cf2905ea 0x1a1c77b4cd9973e) (w 0x1054127824b1902 0x303438885170a2a 0x256457f8963173e 0xd5c5254cd999b2))) (q (q (w 0x2e243f04a4b9e52 0x6466c81851496 0x292e3dc894b0c62 0x27266cceb50e4d) (w 0x1f926a5c07900ca 0x647ae81851712 0x292e31887b91496 0x1ca416d87a116a9)) (q (w 0x286c5e9856d0362 0x167c49d893d0b06 0x14245424b559902 0x22b447b8923066e) (w 0x2e244a38b549713 0x1c443c187ad0ed6 0x12f425b89590f7e 0x3c4251849f06f6)))) (q (q (q (w 0x6434284ad007a 0x3c424e844d14f2 0x292c25184ad007a 0x2d563dc894b0c62) (w 0x198c35085cb0b05 0x1efc29887ad0ed6 0x1a144958b0512b2 0x22c447d83370a12)) (q (w 0x11341bd8b55124a 0x3c424e849f085e 0x292c25184ad007a 0x172e3dc894b0c62) (w 0x18c61418abf18c5 0x1cb2072c0f101c9 0x1fba3dcc1410266 0x127401e494b9a2a))) (q (q (w 0x27c2525c4a3095a 0x1fba55fc14319c2 0x1faa5aac0b901ca 0x1fba5c4c13101d6) (w 0x40c187495792ae 0x255c6cd819d0342 0x2f4e0c1894a92af 0x3d924a3c9471f11)) (q (w 0x172c4414df78d7e 0x258420588dc9d27 0x3c062e589330a16 0x20bc4fb8eb51f09) (w 0x3c0674985cb1e02 0x3c0478ac68f11fd 0x14247b04f018b96 0x3c544ac87571266)))))))) (q (q (q (q (q (q (q (w 0xa4471b4f158b96 0x393c5a5841508ba 0x3bb4678835b15fe 0xcd42858bc1024a) (w 0x26043a889590e22 0x393e3708e929c6f 0x1bca749ce9506b5 0x6c2484e958102)) (q (w 0x35d425284ef160e 0x3b5c1c287431272 0x23fc46e840b1e42 0x1d54051891f10ca) (w 0x25643ab88ef1c9e 0x24a44c087490e76 0x325a76bc5cb1266 0x3c843a18dab00e2))) (q (q (w 0x1cec76b88dd0816 0x24a429e88ef1302 0x172c72787551266 0x2bfc59384f2992f) (w 0xc3a593c9810ea2 0x3140de82ad021e 0x11447be8a7905ba 0x1cd2156c0f7050e)) (q (w 0x23742058f210946 0x325c07b89810e76 0x172c4998e4f0eaa 0x38dc098882e992f) (w 0x247c464886511fe 0x325c7808147116a 0x20ba727c5cb1266 0x23244328e37025e)))) (q (q (q (w 0x24cc47f88b5123e 0x3c5464b8e4f0eaa 0x393c3aa81430b96 0x1d5264bcc970b96) (w 0x1d5271bc141028a 0x20bc3f48dd31d6a 0x172c64b817d030a 0x21c42f085488b97)) (q (w 0x21ca2f0c53d145e 0x1b8434485e10f12 0xe141e08b2c8bc3 0x21f4438886f0f9a) (w 0x1e2629e887b145e 0x18623e6c47d02c1 0xdd42bb85790856 0x29b412b801106e2))) (q (q (w 0x8040408d071c66 0x172c2f08eb50f12 0xe1446d47898a7a 0x1e263468788945f) (w 0x29b471982571e11 0x21cc10080811a0e 0x17862e585e10f12 0x11641b7846b1bb5)) (q (w 0x3f42968a8908b3 0x178400786f31d2a 0x6340c786328a5b 0x10f41ed86f68bc3) (w 0xcfc5f28b3d0c5e 0xc3459a8a911c0e 0x22e44ac87ad0f7e 0x324a3c4c8ed11c6))))) (q (q (q (q (w 0x28c46b74a9180f2 0x3cc3184b2d903e 0x1e244b04631943a 0x1aa3c4c5090aba) (w 0x14b4318406b886e 0x23b43c488e88c63 0x12b425b84bd11ce 0xc443468789973e)) (q (w 0x91c4cc4a1d8572 0x127c4ccc65f06be 0xb7c07b8b9f0946 0x318c0de8d2d1ee6) (w 0x18c450e895701ee 0x18c6344852d0b96 0x19ac31785a50ded 0xea43218c810a2a))) (q (q (w 0x22ec18882b915fe 0x25342ae80a311e6 0x256438887bf061a 0x169647b8b350ef2) (w 0x34ac46f80e5154d 0xc342d284a3095a 0x23e42ae87bf0ed6 0x212447b88fd0d1a)) (q (w 0x39634486310a5a 0x2fe42478a2f124d 0x116622c8a8a8a5b 0x2e022d2c0d513e9) (w 0x12b45cf463185ea 0x1bdc74a803c8def 0x3dea50ec0e50032 0xcdc5654a2f84b6)))) (q (q (q (w 0x2c6c4a54aa78c86 0xff44ac879d0e22 0x3824a5c4ad12c6 0xe7442286c31636) (w 0xae45fc8c190046 0x1b0e0518ddf07fa 0x1b0c58d8d151015 0x141c1fe8db51296)) (q (w 0x1c443ce87490a0a 0x25644c08aff12c6 0x287401e84ad0b96 0x2a9c392450781ca) (w 0x29ec1af46c39076 0x39140de82df1a5a 0x3dc54580c3168e 0x25644b1871107fa))) (q (q (w 0x6428385cb12ae 0x26624a5c0e5143a 0x2d1c722856905be 0x128c525849f0186) (w 0x141c4ab80f71296 0x141e2e58a1d01ca 0x255a4a5c2f71561 0x1bdc01e42ad855a)) (q (w 0x6428382ad0def 0x2bc2283c0e5143a 0x3204335869d043a 0x14543218337181a) (w 0x25643d6879d0e22 0x26664b18aff07b2 0x229447b88471176 0x287601e84ad11fa)))))) (q (q (q (q (q (w 0x29ee12d81bd047d 0x3bda553c5f91975 0x12dc25e851705ea 0x1ef41ad869d043a) (w 0xcdc60689991902 0x1c4442388bb0c86 0x229447b89590f5a 0x2666072850711fa)) (q (w 0x2bc477b839d0b0d 0x1f62565c8471176 0x6c456582491a96 0x2b2e12383fd00b2) (w 0x1ff4565897b1091 0xd6c74882df05ea 0x28c428b85151902 0x258c60687110ed6))) (q (q (w 0x14f44ac87bf15fe 0xf42568019066e 0xab24bdc8a511ee 0x26644bd80191d2a) (w 0x3aca072c0e50a0e 0x190c6a488c710c2 0x19ac627869c855b 0x27bc74a89568a0f)) (q (w 0x2b2e34780e49333 0x3a7a5c0c40d0fa1 0xd9c30c8e9d0bce 0xbd40c6859d074a) (w 0x2bf43c2866b18ca 0x1efc18687ad0c86 0x25643ce8ddf07fa 0x141c10782ac831b)))) (q (q (q (w 0xd6c12382f503c6 0x6344598337181a 0x1eb43888501085e 0x258c1fe8aff0a06) (w 0x6364ac879d1bbe 0x3a742eb81f30d69 0x22cc4638861125a 0xbd434986430736)) (q (w 0x15dc4b5866b07ca 0x6341de87b10b3a 0x1de41fe8c811bbe 0x2bfc4b187110f3a) (w 0x2db20c6c959166a 0x1a2c0c640c38186 0x172c0728acb0032 0x12b44cc803c831b))) (q (q (w 0x640c684a31596 0x396072868701ca 0x4fc596418d828a 0xc4429e878911fa) (w 0x4fc0a08956827f 0x4fe07282b9031a 0x1a420c6c0fd08b1 0x1b0c424413f827e)) (q (w 0x4bc6a28afe83c7 0x2cdc39641e383c6 0xab60a38143026a 0x12b41f2c147157d) (w 0x4fe072813f055a 0x2cec50e42ad8d1a 0x141e007818d055a 0x141c256818d0079))))) (q (q (q (q (w 0x78c0c6c2ad001e 0x255a0f1c0e5055a 0xf45aa8a4b0182 0x6340f184ad0982) (w 0x4fc34582ad01ca 0x6365ce87d8827f 0x4fa0f1c47f07c9 0x1bdc4bd42ad8d12)) (q (w 0x2c9a1f2c2ad027e 0x303445245078a12 0x90412380fd0a0e 0x4744ab805700ba) (w 0xab400c83e501ca 0x29e44c68e44855b 0xf9415680bf0182 0x2fe0f0813f01ca))) (q (q (w 0x1a1405f8687027d 0x60c3e340bf827e 0x3ac56980e5830a 0x4fe5bf816b17a6) (w 0xab60a2817d0f71 0x5bc0be81831711 0x5f439643e580ae 0x1b0e09f80be8a0f)) (q (w 0x4bc0b7807f0d55 0x1b0c1f289470172 0x220c05fc019017e 0x3ac6d58b9e87cb) (w 0x1d541f28e9513ea 0x2fc47f813f0a7a 0xfe41cf8b068d87 0x1cec2828bc317aa)))) (q (q (q (w 0x21944c0896112c6 0x2fc49480a3123e 0x1fc46e87e9081a 0x3cc0b8807107ca) (w 0x4fc05f88ff0d86 0x10ee21d8efc8a0b 0x123c246838b0706 0x258c57f874907b2)) (q (w 0x232443289351302 0x23bc0238929123e 0x27d40758dab01aa 0xf943438e950a7a) (w 0x141409f80bf0eaa 0x1d0c4f7803c8707 0x26044b1873b0946 0x1c4282813f0d1e))) (q (q (w 0x1fc3f4840d1252 0xf9446e80f302e2 0xc6a09fc0bf0706 0x1c64385835b12e2) (w 0xf96251849c8707 0x1a2c398802f12b5 0x2c00486870d1e 0x20c5704505838a)) (q (w 0x3dd2361c0f902de 0x1bde121824503ca 0x20c39881490de5 0x1c2e07f800b038a) (w 0x73454b84ff0de5 0x1c2c07f800b0e62 0x736343868f0d86 0xe4c22685610b35))))))) (q (q (q (q (q (q (w 0x1b0c0e681cb0796 0x111c1c841cb8d16 0x272c5518b4f093e 0x1b0c07f816e839b) (w 0xdb46808cf48723 0xf2e36180ff039a 0xe44385c00b149d 0x1b0c07f81cb0796)) (q (w 0x23620e5c1cb1586 0x1f621c8c8fb0a72 0x14e467643cb8a72 0x5e439646c39a92) (w 0x195e13f86568f13 0x2b723d8c65316c5 0x2b024a3c68701fa 0x11444f8863b1c0a))) (q (q (w 0x1a1c56e89471516 0x10bc5ae49478396 0x2dac665866b06f6 0x1ecc3b4878f129a) (w 0x16b42cf855d0f5a 0x247448a8e151242 0x3a123b4c9111232 0x14ec46e49578996)) (q (w 0x3ac187497b91de 0x6440ca8d9b05ba 0x5aa187c1a1033a 0x2b8a4c6c0fd03c6) (w 0x26660e58dd71566 0x2b8c4cc808115c1 0x26340e589999bae 0x3184216498d8396)))) (q (q (q (w 0x11640608b7e93df 0x263456e80fd1516 0x1f124a3c1cb128e 0x18623e2cba30aee) (w 0x274a50ec5770af2 0x3dc2274a4f8686 0x228429c88a4889f 0x72c4cc8adc94f3)) (q (w 0xf2e1e587d49333 0x2a042f28221040d 0x71c57b8d291ed6 0x27c46d18a390386) (w 0xf8c1f683ef0942 0x132455184fb00ae 0x155c0b5816f099a 0x3f456181cb1396))) (q (q (w 0x3b8c4a38999131a 0x27c451c85968387 0x5ac0b784cb00ae 0x72c4e581c30aae) (w 0x81e4a3899901fa 0xf8e06080571591 0x207a27dc16b02de 0x31222cbc81b0a72)) (q (w 0x81c4e58999143a 0x18ec2c682dc9503 0x34922c6c49d093e 0x16345518e3b0a4e) (w 0x1a143448b1d17a2 0x266407e8a810386 0x81c4a389cb143a 0x71c6d18ac88387))))) (q (q (q (q (w 0x5ac0b7808500ae 0x72c4e584c51ad6 0x2b0c4a380fd0386 0x72e0e584fa810b) (w 0x373a103c5531395 0x2142a944fb9686 0x2164c689cb15ba 0x2b7407e81cb1535)) (q (w 0x70c042898d1586 0x70e51d869c810b 0xde20e5c2e90901 0x120626584c91242) (w 0x2c5433782ed1cb1 0x2ae24a3c9cb0946 0xbdc5e3485f90be 0x22142078ba4931b))) (q (q (w 0x226444488970f9e 0x28ee3618a4e9333 0x2fda527c1790f8d 0x1a1451d4a8181f6) (w 0x133456b82ed0946 0x2b1c0428ad51396 0x272c2668ad702ea 0x2146e088889477)) (q (w 0x1f143b48a8e952f 0x5ac06a84970f1a 0x128c34384fd0ac2 0x133472c82ed0a06) (w 0x272c26285210902 0x14e447c44978d16 0xe4475885e909fb 0x1e3668f88b68ed3)))) (q (q (q (w 0x1f1663f8a8510b1 0x1e343e28bc70721 0x274c326864b07da 0x140c38989e50d42) (w 0x1c544a686710686 0x149c2cb81751616 0xbb42518ac31546 0x133472c8497158e)) (q (w 0x28ec7718a971396 0x2b0c55185270b2e 0x3b8c54b84971396 0x13f627e88d6892f) (w 0x214a24bc4971ca9 0x3b46f8471593f6 0x2b5c1e5865d0f1b 0x1c6c585817502f2))) (q (q (w 0x272c1a18a850f6e 0x1f1655785548cbb 0x272c24b8adf15ba 0x1f1656f87c4892f) (w 0x1f224e9c4b50ff1 0x2d2251dc17502fe 0x293c3f54a8f81ea 0x1f940bf8808949f)) (q (w 0x6440ce85c6957f 0x236c29c88fc9583 0x2b2e04082448a73 0x2b74570c4c90aad) (w 0x732571c9cb092e 0x7361b8836d01f6 0x2b8624b8ae11395 0x28f2593c2510d6d)))))) (q (q (q (q (q (w 0x206a596c3430c86 0x1ba59dc81d0a76 0x1be04d809f0456 0x236a04fc68715c5) (w 0x2a5a5a1c8ed0a76 0x155c1b8836d128e 0xd0c38687b3129a 0x272c28185231676)) (q (w 0x25ec3218ae3092e 0x27c5a1855515c2 0x2a1204fcae11396 0x5fc00a44978686) (w 0xb7c3208a3c928f 0x222254bc6810cf2 0x2b86042888b0a76 0x2b8e3fc853b0ff5))) (q (q (w 0x111c33e82890c7d 0xc1c51342898ca6 0x1f8a5a4c1ad034e 0x3b2444c4b4f9d92) (w 0x2f825aac8890f9e 0x125c4584b5d8b66 0x23aa5b1c817115e 0x2db640e88e9092e)) (q (w 0x2b720eec1dd1b75 0x27c4e585570996 0x136426587c49713 0x2e244e5809f0aae) (w 0x163c7b189f8813f 0x29e4122833d0362 0x4740a2805d0d22 0x21456a86e10102)))) (q (q (q (w 0x2d6c23c8c850b2e 0x3d456480d50936 0x2aac1bc846d1536 0x2b0c4e5854f15ba) (w 0x1f16562809f07ce 0x2b140408deb1ecd 0x31340e68a8f1592 0x272c2a78add0f8a)) (q (w 0x18d424d41cd813e 0x1f161d983ab0cf2 0x2b0c56e8c491395 0x94435d895093f3) (w 0x92c2d48ef68d77 0x28b4546860d049e 0x144c28e851b0c9a 0x2c2c32e81c30e2e))) (q (q (w 0x27c1fe81750686 0x21456a82ed15ba 0x27c1fe86ba8cbb 0x2a0475a8ac88d77) (w 0x2b74547865d0b2e 0x2b5417686bb0796 0xf2c6b584c5010a 0x2b7404f89cb0d76)) (q (w 0x21456a82ed1586 0x27e41c88769158e 0x154a32ec4fd039a 0x197456b8717899a) (w 0x19760e68add1396 0x13146b586bb0795 0x27c4e582ed040e 0x21456a8ac315ba))))) (q (q (q (q (w 0x5ac38583e28ed3 0x13340768c23134e 0x272c32e876915ae 0x27e41c88ac715ba) (w 0x272a1c8c4fd039a 0x3ec56443e38e2e 0x2e3227ecadd01ea 0x19762658bb1088e)) (q (w 0xe4438bc4cb0aa5 0xe460e68add1396 0xe440e68ae51395 0x11b423c863e839b) (w 0x5040a287268723 0x254664285528ed3 0x31224fcc6870399 0x272c555c423155e))) (q (q (w 0x5e46e44ac5813e 0x35ac41587e51593 0x272c281851f0a46 0x3ec6564b89813e) (w 0x33ec09a815e973b 0xfac55f8c21065e 0x13342628aa31ad6 0x38945c482070946)) (q (w 0x2264499893105d2 0x27c04289cb158a 0x2092562c1cd13f2 0x272c28185231592) (w 0x301c34788aa9593 0xf8c251880302fe 0x38543ef8ac90aa6 0x246427386870852)))) (q (q (q (w 0x6b40d381ab1242 0x27c04289cb158a 0xeac24d4ac5839a 0x153c55784f91593) (w 0x202a27cc09f1396 0x2e263f3892d0d76 0x2a3419b82510fa1 0x1e944f28a2d0d3a)) (q (w 0xff4321866f0f3e 0x20323cfc5e9013e 0x119c3cf87e90d76 0x5fc60346bb810a) (w 0x201c3f188af0c86 0x35ac5c486bb125e 0x154c23384a3098a 0x272c34784f907c6))) (q (q (w 0x27e40e6809f010a 0x1b8444043e3958a 0x3cfc540871489f3 0xf8c1b88375085a) (w 0x73404f8ac50c06 0x2abc73d8c6087c7 0x272c2658e85013e 0xf8c26581cd0aa6)) (q (w 0xd0c59343e39396 0x2b3c6b58aeb15d2 0xff459d8ae715be 0x147c04f850307c6) (w 0x24641bc46bb8a46 0x14ec0e588a08e2b 0x1a1c3478b430e12 0xf8c57081cd010a))))))))) (q (q (q (q (q (q (q (q (w 0x2ba20e5c3e312f6 0x29a40bf855309da 0x2abc06d82e7066e 0x2b8457188a11686) (w 0x2d241f187090a76 0x7343438c61010a 0xf8e04f89cb0396 0xf8e1f1868f0399)) (q (w 0x72c26e86bb0aa5 0x72e0e689cb07c6 0x3b041e541cd8d0a 0x28f40ba817f0b2e) (w 0x272c19b81cd0d86 0x29e45618503013e 0x2b1c0428ad505da 0xf8e34581ca8797))) (q (q (w 0xc6a1e5ce590796 0x1bf40b68707023a 0x13f421682c700ee 0x2e3454d8b7b01aa) (w 0x28142cb846d067a 0x9bc6148c8506f2 0x73429c8c33189a 0x2b745618ad514f2)) (q (w 0xf9c4e5854f010a 0x72c1e5868b013e 0x25d408e8a368797 0x18bc06a855b02d6) (w 0x1c0c35f878f1ca2 0x131433787a70f3a 0x1b0c13782070946 0x2b1c17681cd0a72)))) (q (q (q (w 0xf2c0e5809f1396 0x2b545618add15ae 0x2b7438b8a79010a 0x2161f183cb1396) (w 0x21204fc14515a5 0x2b32042c1cb0d1a 0x7342668c230e16 0x3b40b5816f00ae)) (q (w 0x1a2c04289cb15ba 0x3d466e40858396 0x3b620e5cd4d0296 0x109419b8a830d6e) (w 0x6840cf875f0846 0x273441d819d1982 0x7361fe80fb02ca 0x127c0b780331399))) (q (q (w 0x149409781cd132e 0x7361f385030396 0x223444287ab1029 0x1c4437d87050586) (w 0x6c415b826506be 0x342c53682450022 0xd2c02b805d001e 0x81e04280190262)) (q (w 0x21412382410031 0xf2e51d8a4e8587 0x4c421482c3040e 0x119c185805700ba) (w 0xe442c78b84840f 0xcdc18d83e384ca 0x1c4c38289e516c6 0x1a14281835f0e22))))) (q (q (q (q (w 0xd6227ec0850d12 0x205a29cc337149a 0x14e229dc7f502ea 0xb0c27e853b07c6) (w 0x2d6c24d8467040e 0x11b423d80d501fa 0x36140b789a706ee 0x17402b8d611a9a)) (q (w 0x1a2434281cd0262 0x7360428557023a 0x126c2c580fd0511 0x1ec433c800f1536) (w 0x36140e5846d0cba 0x3a143e28c8506f2 0x1a242ab83e7039a 0x29d40cb83908397))) (q (q (w 0x353407a80fb039b 0x1d52103c1cb02d6 0x3b643e287231e56 0x1d7c4e68acf1612) (w 0x6740c881a1033e 0xff407a80fb10a6 0x1494293855702d6 0x2140e58685040e)) (q (w 0x8ac1108062840f 0xc743828a4880c7 0xe4679c88f88513 0x81c1f1c6e10031) (w 0x127a0e5c0850396 0xb72103c033005e 0x127424f863b0ad2 0x266452c835a89fb)))) (q (q (q (w 0xbdc5a04569866e 0x1f5446e87f904a2 0x39822c5ceb111b2 0x12e412b8797051e) (w 0x91c4358019097e 0xfb416f861d147a 0x14a433e83d307ce 0x16fc1d7846d0c6a)) (q (w 0x26dc46e8a970cb2 0x22dc46687f9066e 0x72c3118503119e 0x3f427e458f810a) (w 0x1f8c20689b889fb 0x81c1cc4597920e 0x197607e86f3093e 0x1c440b5842f17d1))) (q (q (w 0x163c1ad80ed1846 0x1f540c283371d96 0x72c28188cf119a 0x219c424458f810a) (w 0x114410381310ebe 0x308c0b7816b085e 0xfea35bc68501da 0x2144fe874d172a)) (q (w 0x1eb45ef898e8d77 0x1b0e4ac83370e22 0x163c35bc6b708ce 0x2c74295850309fa) (w 0x2140e58685143a 0x5bc639895a8b1f 0x6a41308d131eee 0x4c455681908e17)))))) (q (q (q (q (q (w 0x197607e865d05ba 0x1c2c32e8737060d 0x14a433e83ed0c3a 0x1144236863b0c6a) (w 0x2f442df85bd075e 0x72c29586890b1e 0x11463428a1d163a 0x26dc15a8df10031)) (q (w 0x21446788dd066e 0x21475a86b70b1f 0x3a2c00c44fd89fa 0xebc2368421041a) (w 0x114475a84fd17a2 0x1a142818a1d163a 0x2140e5852b0d12 0x127407a81cc88a3))) (q (q (w 0x14a45ec846d1d6a 0x14ac5ce845107ce 0x305c66441cd8396 0x2141e089fd0e9a) (w 0x2144f486c288a3 0x1f543c687f889fb 0x26d41ad8b3105ce 0x1edc3da80190e36)) (q (w 0x233444483371e3a 0x1ade04288cf11b2 0x24243ed8cdb1749 0x1c5e2288b7c8e17) (w 0x1c2e042870b15da 0x24ac3f182510b2d 0x2bb45d245978e16 0x23c447c87d911f6)))) (q (q (q (w 0x11443ab45978b2e 0x21343af840b1aea 0x3ad45ce88490e4e 0x1f5235bc6b70b2e) (w 0x2c9a385c8cf030a 0x241c3ed833719b6 0x2a143f247379212 0x1e363d68337030a)) (q (w 0x1e323c7c1850fb1 0x6143f1478d88a2 0x2bb43c7878d0f3f 0x3c123c6c70b0e6e) (w 0x1d7c205833708a2 0x21044248727109a 0x11465ce878d1d6a 0x34542cb86790b15))) (q (q (w 0x19740988eb50b1a 0xb741b68aad0322 0x11b431d86350a52 0x114435b80fd093a) (w 0x14ac3428503151e 0x1c5a0e6c1cb039a 0x4c41f14451810a 0x2bb21f1c0851082)) (q (w 0x20ea2c5c40b19b2 0x11422c6ceb5173a 0x1632228c40d030a 0x11443e88689151e) (w 0x2284452852b0a06 0x72c4538685115e 0x173a0e5c689039a 0x1c44389874d13ca))))) (q (q (q (q (w 0xbdc6c1828918b6 0xcdc46e87f9190a 0x233426584cd0992 0x140c46788d711a6) (w 0x2e446c041cd810a 0xf044fe874d07ee 0x349471d4289810a 0x16360428c0c88a3)) (q (w 0x153c5998597848e 0xe0435d46358396 0x1104520873f000e 0x1a7c094812708c2) (w 0x1d344f28d8109e2 0x91c62e87110e26 0xf4c1f383371666 0x14a448088bd1096))) (q (q (w 0x140c23f83c10c6a 0x72c0e684730c46 0x2232093c0850d0a 0x91c5df8aa108a2) (w 0x2ccc47f8c8507da 0x153c26584c91546 0x1a2409388f111ea 0x2632093c0850396)) (q (w 0x2a8c497880707da 0x24542a784cb099a 0x49c2518685120e 0x1c6c62e41278396) (w 0x3ec3964441848e 0x4940b586e101ea 0x3f41c14635823a 0x1d4c3a8871b0ad2)))) (q (q (q (w 0xcdc54186351b02 0x1fc00c45698b1a 0x16341238569013a 0x214281852f07de) (w 0x18ee37f8c5a8ad3 0x17a417b83370d42 0x321438a84811006 0x11cc28185690a4e)) (q (w 0x132426684cb0a9e 0x207c31d8c7c8903 0x1ff464285e905ee 0x120447a88fb11fe) (w 0x132426684cb0a06 0xbdc32f8c5a8903 0x1334240892f100e 0x1a140e586890996))) (q (q (w 0x38ec65b4481810a 0x1edc38d8c5b05be 0x241c4848337150a 0x72c0e685030902) (w 0x206a093c1270d0a 0x132464287f902ea 0x73646788d3099a 0x20a2240c0850d85)) (q (w 0x119c240456982ea 0x321430a8aa108a2 0x132450e8b1d1666 0x140c2a784cb099a) (w 0x12060e586890d0a 0x39fc73782570031 0x13f604284e909fa 0x19dc71d8cb70d85))))))) (q (q (q (q (q (q (w 0x2c7459981e909fa 0x14a4481836d07ce 0x11cc34285030902 0x218a240c0850396) (w 0x18d400c44fd810a 0x13f46c04635810a 0x207a31ac6350c77 0x18d432ec7fd02ea)) (q (w 0x149c3d787148c6b 0x11cc28183370c6a 0x18d604284c9099a 0x24544038c850ad1) (w 0x15a626684c90c6a 0x360408e8a7f0031 0xcdc54287ad0e9a 0x23c448389090e6e))) (q (q (w 0x1a1428184810ad2 0x2140e58127039a 0x360418a8a84824f 0x1dec3a887ad0bae) (w 0x17a43e0898112b2 0x163a0e6c3c1010a 0x60c75a87f909a2 0x128c466886b0e16)) (q (w 0x2bfa240c2470a7a 0x15a604284a30a06 0x4bc2c7cf870031 0x214076816f02d6) (w 0x5b407a858e8c6b 0x201a2c7c08502d6 0x33146c0865f8306 0x26043a8858f023a)))) (q (q (q (w 0x14ac28185690c6a 0x2ccc24080850a7a 0xf9c29586850a06 0x72c239853d0a52) (w 0x4bc1f14481824e 0x1fe415a8dc302d6 0x152438581831d6a 0xcdc78e87b5136a)) (q (w 0xe421f1c0850a7a 0x128c57f4391866e 0xa243ab4569810a 0x18d4783840b0a8e) (w 0x306c3da458f810a 0x21447d83910816 0x3b451f875e8723 0x1f8c4038eb51b86))) (q (q (w 0xe442c781850306 0x12041f184a30ad2 0x14ac25186850a06 0x49e09381cb0a7a) (w 0x5b403d80f50b15 0xa2408e8aed02d6 0x22121c8c74d1b02 0x2a841238451177e)) (q (w 0x132c45a893f1666 0x132464284cd0a76 0x1a244558aa307da 0x1c6c58543e3810a) (w 0xbdc1f18b630f6e 0x22d43fa853b102e 0x132c26684c9190a 0x1a2445586850a06))))) (q (q (q (q (w 0x13a45df89ac87c7 0x4aa228c085116a 0x10345e18bd500e6 0x3ec53a412b810a) (w 0x4ac3e88eb502d6 0x19cc0f088ad0c7e 0x474057845117a2 0x10bc4fe874d09ea)) (q (w 0x11fc2a489c30eae 0x20e423984a30a06 0xf8c45383c1113e 0x1a1458e814d115e) (w 0x22ac49f8b33048e 0x20ea095c0850d12 0x5ac5958dc3025e 0x3e2c0c280ed0fa2))) (q (q (w 0x4ac1c8875688a3 0x229c1b684510a92 0x140c1f1852b0a52 0x22940e584730946) (w 0x49c4508685115e 0x3212093c0850d12 0x1e7c483412b937a 0xe4632a8b7a8397)) (q (w 0x3943ff817f0fb5 0xf8e1f3885681cb 0x2732228c3e71961 0x10942ab448180ee) (w 0xbac0da82c889d3 0x14ae75a875e8a53 0x2ae22b4c3011c1d 0x2144ac458b9d0a)))) (q (q (q (w 0x18d604289608b1f 0x350a35bce871211 0x102c47d46bb9ba6 0xf0458746c3919a) (w 0x1c562cf8ec88dff 0x241a38bc2471bb1 0x1dc04d465f8cbe 0x109e12e84268e6f)) (q (w 0x1f6239fc2f10d59 0x5f4415478d82f2 0x21457f8ee1183a 0x1e96233835e8f3f) (w 0x1bfa00cc0850031 0x35b45f347af8ab6 0x1ed650e8bd08f63 0x26a203ec1c900f9))) (q (q (w 0x3ad43f747c58266 0x16660df859890af 0xe4e1c981c90b35 0x218e236847316b5) (w 0x2566415817d1211 0xb5a4b0c0851601 0x218c6c349759772 0x1eaa431c12716b6)) (q (w 0x30da4bdcc0514ca 0x1bc24c6cc851c26 0x3dc0c946f1810a 0x122a4cbc2dd1a82) (w 0x2142a6448b810a 0x152604285488a9b 0x13ca27ac08509e9 0x21427844f3810a)))))) (q (q (q (q (q (w 0x152e042854a89e3 0x123a2a3c0850a8d 0x214248448f810a 0x1236042848c8923) (w 0x262227bc08509ed 0x2141fb4989810a 0xfe604283f887ef 0xfea1fac08507e9)) (q (w 0x21457f43fb810a 0x26b604289ec9333 0x260a4dbc08515f9 0x2144e04983810a) (w 0x257e042895e9383 0x1a8a408c0851021 0x2143df46a3810a 0x270e0428b348f7f))) (q (q (w 0x1f024c0c0851301 0x21402647c1810a 0x272e04289d8809b 0xc7a4ecc0851881) (w 0x2140e9431f810a 0x120e042848283a7 0x2f524f4c0851759 0x21415f49ed810a)) (q (w 0x19660428658857f 0x1d7239ac0850e69 0x2143ac475d810a 0x1cbe042872e8eb3) (w 0x29da4b1c08512c5 0x21463549f9810a 0x28de0428b38940b 0x31924b4c08512d1)))) (q (q (q (w 0x2144aa4a3f810a 0x29260428b5092ab 0x25b21a6c0850699 0x214699496d810a) (w 0x293e0428b3c949b 0x2d2a3dec0850f79 0x2145df4a65810a 0x29de0428ebc94d3)) (q (w 0x1e8a2e7c0850b9d 0x21450747a3810a 0x29e60428eec941f 0x2d122dac0850b69) (w 0x21461d4a83810a 0x2a6e0428bc0952f 0x3ca2556c0851dd5 0x2147984ab9810a))) (q (q (w 0x2b160428f489587 0x2f0a563c0851e9d 0x21478d4acd810a 0x2b5e0428bda95ab) (w 0x2cda4b5c08512d5 0x2145f24add810a 0x2b860428e4895bf 0x14b205fc085017d)) (q (w 0x2142e5452d810a 0x2b8e0428f208b97 0x4fa573c08517ad 0x16cc6254085810a) (w 0xbc690413f9d72 0x1cc03a8b1295d3 0xf043c083fb0806 0x2abc4314073870a))))) (q (q (q (q (w 0x2bae120801890c7 0x1d242474afd80e2 0x25d64ba863e95ff 0x62580c575159d) (w 0xe142484b1d84ae 0x2cc61c28e78964f 0x73a30bc6170aad 0x281259ac2410062)) (q (w 0x32ac12046bd8d7a 0x35e44744a05847e 0xb7c75d4b378782 0x2cee6f880189673) (w 0x1c924c6c5231319 0x3d40b74b3d81ea 0x1a340ee8d689683 0x2c8400c41dd8b66))) (q (q (w 0xd6c5a1c2df048e 0x2aec65f4b4586ba 0x2d8417f859909b2 0x2ba471c8d188b33) (w 0x32fc5908c570442 0x2ccc2ab4221838e 0x9f613e8e449577 0x184207bc0f71445)) (q (w 0x1d5c3c1854b07be 0x2ad430743df8822 0x2ad61a1882c9447 0x5825a5ccd50b85) (w 0x36bc75c42338466 0x2bc5284b5185f6 0x2e9c7494b6188be 0x2c425b1ce9d0d6a)))) (q (q (q (w 0x2672116cb97045a 0x76c2d745f98bf2 0x1c925c2c60f16fb 0x370c5c4c16b025e) (w 0x6143f38b8d9656 0x60c405817d105a 0x3a475a87249723 0x1f9c5c88b9581c6)) (q (w 0x5f40c2880b105a 0x38c3924b918306 0x1fc4404b9d81d2 0x45449f80a0975b) (w 0x2efe6f888808143 0x325204ac09502c5 0x340c4404bc18102 0x55c08a4bc38e4a))) (q (q (w 0x31fc35041578aa6 0x257c13387ad0c96 0x2f1e4c1858f12d6 0x1a845e8c58f0f59) (w 0x1c6c3d6894097a7 0x2f5619b86a30b1e 0x1e8c5ebc68d1259 0x231c48d8bd51166)) (q (w 0x9441cd850310c2 0x20b46428a351262 0x2e44485891d02f2 0x2f6c4f7893497b7) (w 0x28d429389a307fa 0x24740bc882d190a 0x2f6e3f38b911216 0x2f1a5c6cb951719)))))))) (q (q (q (q (q (q (q (w 0x2e565ea82e90962 0x1e6416f87a106b1 0x2e5449a86511d76 0x1eb4218869f0c82) (w 0x1a8c2c789610e36 0x22cc44d8a6504ce 0x23f447680d501d6 0x269c0b7811d028a)) (q (w 0x246c03b8ad31e7e 0x2e444858861118e 0x2e3441683430a06 0x2e745df4b8d97b6) (w 0x22025c6cbdb171a 0x2c541f6861d04ba 0x2e3449884290aae 0x2e44485891d17b6))) (q (q (w 0x2e360078de287db 0x2e44485891d1dc9 0x1c6c3514b9587da 0x20b41f58106977f) (w 0x2c545ca87e702f2 0x242c1f68553123a 0x2e4448585551722 0x4bc5e1410787da)) (q (w 0x5e441681070262 0x1c92083cb950fce 0x37c453f80b91ada 0x41c405817f0fce) (w 0x263a1f6c881048e 0x9140f8833714b6 0x1c9444d803505ce 0x2e467288b3023a)))) (q (q (q (w 0x1fc6f88ea314fe 0x5d441683ed0032 0x41c405817f0fce 0xfb4032873687db) (w 0x3b14642854f0772 0x5fc3f38175105a 0x2e4448581071016 0x4c40ad4737923a)) (q (w 0x11dc1f6806580ca 0x3b1439b85551ad6 0x5fc0ba87e7105a 0x2e4448581071016) (w 0x80c5364107923a 0x1cde05c872487db 0x102c2a689ff07f1 0x296e10c86b493ff))) (q (q (w 0xd7c1ad81d1174d 0x71414181909723 0x166a5cac2db05ae 0x355c0b84bc3838e) (w 0x114c06980c4978f 0x2ac63218ab081a7 0x13da5edc43712c1 0x2abc2a94bdf886e)) (q (w 0x440068dfa97cb 0x2fa608e84f297cf 0xc1618283031879 0x22c259acb35047d) (w 0x2dbc3404bf784de 0x301e12e801896df 0x15541fe8bb707ed 0x30366b58554976f))))) (q (q (q (q (w 0x19e260bc99f0031 0x361c22943af875e 0x30ee02486a49837 0x2bf2620cacf0c31) (w 0x163c60f4c4b83e2 0x13ce21b84f2983f 0x2082627c4370921 0xd6a62bc8a710b6)) (q (w 0x3e43984c63977e 0xbdc3fc4c658016 0x2ddc1d5859098d7 0x31f6128861098e7) (w 0x12425eec1ff17b9 0x2f4434e4c978e92 0x2cde59b83f69957 0x2072656ccd11385))) (q (q (w 0x27c4d74cb19d46 0x5d43fd89eb1b86 0x3a8c438409f807a 0x27e04f881d007a) (w 0x3d2a55ecabd0f81 0x1f5a65bca35190a 0x152204fc09f13b6 0x23c75b49db8a12)) (q (w 0x33161558df29977 0x32aa665c77b0f81 0x3ccc6574cab8bd2 0x3c942a54cd1837e) (w 0xcfc054827899ab 0x1c0c1ad82c50592 0x1a8c127824b0e36 0x102c2a64279983e)))) (q (q (q (w 0x128c26e88e119b3 0x1a343844cdd813e 0x3a3c77888e099db 0x20740cd83fd074a) (w 0xd0c1a086110c1e 0x1904561869d06a2 0x33b447485e90cfa 0x239445c884311c6)) (q (w 0xb8417289dd05be 0x163c3d687831116 0x33d466e88ca99eb 0x222c17387fb13ba) (w 0x13d266ec58f0eae 0x3546f84cf58a16 0x1f5c3df86b90592 0x27c388835f04a2))) (q (q (w 0x163c445887119ba 0x340606a8cf699bb 0x2db2685c5031dc9 0x292268fc81d0a32) (w 0x12fc2a64a4999aa 0x9447974415882a 0x292420a8b6299ab 0xd345c8824f0496)) (q (w 0x17a44d887fb05ce 0x22e442188e31a3e 0x3374301888b013e 0x1eb43ab87110b92) (w 0xb9c5858cb0882b 0x1c24445809f0ff6 0x23946854a4990e2 0x292430189b116da)))))) (q (q (q (q (q (w 0x23843d687110b92 0x3bc440e49b1882a 0x2a344ee834307fa 0x1f5c128835f06ba) (w 0x1c44472809f1362 0x163c20a88e10f06 0x105467688e8882b 0x16cc5f08b7a882b)) (q (w 0x31545fe48e591de 0x39024d8c8ef0cea 0x16cc47289b117c2 0x239620a88eb11de) (w 0x27c4d8c24714d1 0xcb25b1c88b1493 0x207419782650276 0x1c0c585835b058a))) (q (q (w 0x277433687a70e36 0x1984445809f0e12 0x8fc0d882410062 0x1674639861e8277) (w 0x26c420a88eb0276 0x25ba09dc88b013e 0x167433089dd0b1e 0x7ec5b187a79a1e)) (q (w 0x23947038ced0276 0x4ee20a88eb0e12 0x1c2410181fb0f4d 0x343a3d3c41511d6) (w 0x2cd450281a30d1a 0x105447587090f4e 0x1e9e09d888b1492 0x18bc3ba82bb0b61)))) (q (q (q (w 0x1db418682e5174e 0x1f043df8c1f141e 0x210c47188e90aba 0x91c34688e7013e) (w 0x16c639d89808577 0x1c2459a868d1b75 0x232a40ec41511d6 0x9c40cd86b1078a)) (q (w 0x18bc01281b50bde 0x160c14785850baa 0x1abc3b6877b061a 0x16d43e087bf0b3a) (w 0x23a46878dbb0aba 0x20740f8820303f6 0x22e442188e30576 0x23ac38488ed1116))) (q (q (w 0x23bc09d88e7082a 0xdfc46542718f4e 0x17bc2f686b50e52 0x160c2c285d5036a) (w 0x1f042ce876d0ef6 0x7ec4748d0f0aba 0x1c2440e81f10406 0x222c45c884311c6)) (q (w 0x1924473841511d6 0xaee32188ef0c8e 0x1a542e98e2b0ba9 0x307c507877b05ca) (w 0x1a34474855d0f82 0x9c432482bb048e 0x27c471813b11ce 0x23b438483111116))))) (q (q (q (q (w 0x4ee43887091c72 0x4ea138c3c11579 0x18d209dc7090d12 0xd1467e42bb8a12) (w 0xf0427b4415868e 0x222444b84370b6b 0x12ac3944695911a 0x299c44a4709894a)) (q (w 0x16c43c047a7913a 0x1c443ce8b1a903b 0x101c20087289087 0x15344f18bf89117) (w 0x146431a48e5895e 0x25be02e86e091cf 0x283a4d8c12519e9 0xcd450749dd84a2))) (q (q (w 0x190c4e049e382f2 0x292657f89809383 0x1d244c04abd870a 0x2c6e128858c95ff) (w 0x5aa5b1c29b02d5 0x20c52f4b6d9b42 0x2e4619b8bd294bf 0x2aba5e9c643149d)) (q (w 0x93439f4be18846 0x1cfe1ae835b0492 0x218a658cb130915 0x25125b2cb650996) (w 0x7140de8ed90556 0x9940b38d7299bb 0x1c6c1ad82df05ae 0xcbc3df86a3061a)))) (q (q (q (w 0x5e46f887e482cf 0x1a2434681671056 0x59e0e38cdd068e 0x7ec19682cd1289) (w 0x5c2166c167038a 0xb3470e832d0476 0x1da40b381bd1232 0x8a476c4167838a)) (q (w 0x77e155823f03be 0xb741418d5d0e4d 0x1c9a166c9f702ce 0x27dc14183271a76) (w 0x59e0b382cd05ba 0x3cc07c8d070e4d 0x3b640f282cd82ce 0x91403c8262864f))) (q (q (w 0x2516100807980b2 0x1c9a4fbcce502cd 0x25144fb802f01e6 0xc9c0d2816705a2) (w 0x77c0b2832c805f 0xb3c16889190dee 0xbc0fd81a902ce 0xb4c3b4832c805f)) (q (w 0x2040b38ae9048a 0x2ba40178e430e4e 0x2b4c672416582ce 0xb3411c822904c6) (w 0xc8419282d5037a 0xbe017816702ca 0xbc0b382010ef9 0x5966288680805f))))))) (q (q (q (q (w 0x17620b3c5131051 0xba445a41df9996 0x6c453082ca859b 0x121c50d4325847e) (w 0xc7e137831e864f 0x316a4a2c25b195d 0x230a4eace5113aa 0x27de1b183670ba6)) (q (w 0x2e4434e84690ca1 0x2ba62c787ad066e 0x2a62628c25119c5 0xee608981170772) (w 0x2cca02dc05b079d 0xedc74b43cf927e 0xa140b285c306de 0x95c42845c384f6))) (q (q (w 0x9ec53d823f1533 0x16ec6d38e3e9667 0x170c11084cb0cfa 0x2ccc13d828510a2) (w 0xb4c10082cf144e 0x170e20587a28443 0x235c46a806b1195 0x2412657c8cd11b6)) (q (w 0x11ac33e4a1f943e 0x1f1a66ece2108ae 0x2ef41f94ce3895e 0xe1462743f3990a) (w 0xbe017887e989f 0x2cca676c0f91eb1 0x1f3471f4b338402 0x19c78f45bb8b76)))) (q (w 0x5140758283068e 0x5942df885119da 0x9ec1678a27050a 0x380c73989988f9b) (w 0x28c456987bf13ae 0x51407580d50d1e 0x134c67ac28501fa 0x1f363e684a319da))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,174),(19,114910240563337),(21,109962371203209),(23,131953946189936),(29,891813343278465159),(30,14362820694),(34,123708548259985),(38,827043686533867342118183862342),(44,96768768655499),(45,119860794843279),(47,13624287371),(48,15906463915),(49,7453281838030795161739),(50,990878239617589387),(53,111829881547431942942285874),(55,62871669594184056575180936),(57,454635022720153215127120197213664087130129),(60,72542006312016154497171595),(62,1040428282691068039),(66,9150620989089882620001),(72,134700644655253),(74,66498631664601462463430801),(79,14362001441),(80,4624936612328326437093035213947016),(95,9150620989088540336225),(97,116010826260627),(102,8117414168678488023180),(104,534854176828936406932898627730),(105,329429556983314167756427346892381201023123),(114,123155504037921),(123,972895731307700371),(128,963870386017198219),(131,16241279009),(147,133605495619799),(149,8892357587952935305373),(157,14362787926),(159,9187568552323835166900),(171,68010047157495888950247560),(178,1121529363692978356),(179,1053928081825964123),(198,981863890114265169),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(215,194621209362531),(220,1324087979945549830),(221,1324114368224616471),(225,522476934429868064),(229,1053965467771551777),(230,4169446096402129739835),(231,1035927981128999046),(233,846853145309220565352855535686),(238,1121528813870080169),(239,58830449360938),(240,15705358563),(241,986406528176316550),(245,900821639964467334),(247,128103306305670),(251,1342104577746755594),(252,1342130966025822218),(259,118761685377159),(260,1053944579064430763),(261,1053937981860438154),(262,1053944578930204810),(265,30225396254380090508771338),(269,212523165492200682788326650029407069528578917757329434),(272,41376785374011217823678575671701012619),(278,1121528813870252205),(280,1085496168627544240),(281,71636972226331059042861204),(297,277328793864097631546246447120),(312,486447589735653418),(314,11289668611578937106450),(315,282280554095039643588122443794),(316,2312474499490454489182211777249312),(318,968375087236817043),(324,15237492540627860717647),(325,56826413423925238221193362),(326,74055635513298410416554126),(333,819741454247182390),(335,63140763971218915807341201539184787522),(336,126034796609696959604080660),(340,8633913992795529773222),(342,842258351462817825),(346,118207634554904),(349,53332421509152),(351,1504253408134668358),(353,11409670193),(358,1116994966062047287),(364,828762947891413043),(386,9187505471138766872729),(389,136351858475160),(390,3449203),(391,1116993322700849286),(393,1085496168560591049),(399,517946396431958042),(402,93698245062271110415310898),(403,886401642303803699714391851031),(412,1414162722278776874),(421,12685099164),(422,53330005327897),(437,14794739153262386675778),(449,129361814882669232803545114),(454,118207567044679),(456,9187573055923462799541),(457,1040455773166362759),(458,12282126478),(468,1630361895557636173),(470,74961665925842512922214550),(471,9187577553474769576146),(476,68916926097749931902288020),(477,1085496168560730313),(484,12175256455500821782538),(485,85772108693537),(486,8302021236950171861131),(487,1085492869354692784),(488,8929061902373466005673),(494,1013428126947156118),(495,15200626076826045120544),(497,132505983885488),(498,118211594076249),(502,1058448728514699406),(505,9187505493130878361745),(506,1504246261309063238),(507,1504246261309063182),(508,1504246261309030414),(509,1504245711217672206),(522,68915745429563624255717533),(528,1121528812594897041),(531,1085494517279613073),(541,19109680895795185690677187267669344262),(543,12470404365078758055954),(544,238056146165792),(545,3813882065134531181969828853543102339344777250),(549,1121521666642116753),(551,8486488680434569994374),(552,74962293182703810289180872),(556,73148498570861897797746822),(563,136351656902713),(576,64080595611957619311370374),(577,114860719424482289627127837),(578,10335936647),(580,136347294523470),(581,1540279456911474758),(582,1540279456911474710),(583,1540279456911376406),(584,1540278906820018198),(585,9187564043773251289260),(587,1711429987989159965),(611,1121521666105204940),(625,1117015867454570648),(626,9150598488137800417432),(627,9150404814659709632569),(628,123709555286161),(630,9187505493132019638417),(632,1558296054712647754),(633,12765664863547799822362),(634,1558296054712582170),(635,1558295504352788506),(636,133051242864754),(637,8929264587446643253417),(638,347),(642,120408805597319),(643,5756041752418271895585),(660,11437526317883373985814),(661,8633783371911648034922),(662,103372086837060417840930838),(664,63778184716348),(665,106394622413788640529014816),(666,12987052816778052313120),(667,284758551601751309691830812694),(668,265743167696273434),(669,837755302798901281),(675,1585320401323098192),(676,1585320401323098144),(677,1585320401323032608),(678,1585320401054597152),(687,194620672491619),(688,16242262243),(690,136355885498580),(691,1062978720112394410),(692,1121514516997619865),(703,1441218408795824169),(709,9187577558973267247304),(710,3959816224),(711,413),(715,11878752288),(716,75264155680200296123195561),(722,96217603334167),(726,14020070494803673833564),(727,297137347494716228791800496162),(728,335),(730,12765628834200420999194),(732,1121529912375042229),(733,606647445663264762987791204492),(737,508965588275159088),(738,74962293200719305290121384),(739,9150666051479267508390),(741,9150666050926625734753),(743,940939005888303287318314573850),(752,203417369329699),(762,277331515939561726010775109666),(764,9187564045425672847533),(765,9187564032779745624237),(766,131957302050988),(767,130307833176236),(768,131957301805228),(779,1085495618402189489),(781,1053962166686457949),(792,1441218403963764753),(794,53332488618016),(797,481935743771074586),(798,53198934853679317580349574),(802,549957784193497929607120731413282958934050),(808,13724918087124272185396),(811,8966135550450710536373),(812,75264524642039040540368928),(813,134706416484532),(814,981870490875019297),(815,1053965468308422689),(818,940945655496914586780666634288),(831,1121523865060548665),(833,9187577554574884929689),(842,856725237389530740534217719834),(849,432),(850,14351864145614343323654),(851,14698127502),(852,14499438098204019736582),(853,85771571437601),(854,14315123789751604543522),(855,963869287847886934),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,1080992568462647392),(860,3449143),(861,118209782194321),(862,11621863147636018077725),(863,3547451),(864,114856882069391935814860860),(865,1080983763846643793),(868,1121529912375025817),(870,3318043),(872,3514653),(873,3547421),(874,3318049),(875,14499591230488700059682),(876,75264524655624065786445995),(877,14794739135668052885538),(878,14499591248083033849922),(879,3187043),(880,11745312907),(881,3186983),(883,3285287),(885,3186987),(888,36574286124867380446691360),(889,118209782169742),(891,68915671633582329186009230),(892,14647165200672710262850),(893,3383607),(895,13355951674954057736271),(897,3547447),(898,3383611),(899,3416379),(900,123314123386405015691821122),(901,123154966626337),(902,1711434386572542012),(903,80273610948675),(906,13577348635934461648913),(907,16175112241),(909,3547457),(910,14942313105852063088706),(911,4243215057748501389391),(912,80273610948709),(913,1035908187906162790),(914,1089951383434608754),(915,1080944184179867760),(916,15052993570294320398402),(917,1085496168560664777),(918,702641815480746012),(919,454634856505781752285016908601761049657410),(920,8929061901822569136274),(922,100953275899619970961244239),(923,8928922272640055427186),(924,409871001766641678),(925,3514703),(926,3187027),(927,960738189015586722443776229393),(929,12322888959833724805134),(930,284755528881373903497283764246),(932,3514711),(934,3383643),(935,3416411),(936,3514715),(938,1116972981198831736),(940,75264524642039040540377120),(941,13577312604388730871887),(942,3984933613069542883357),(943,1053922586415644778),(945,122408203798455938494070850),(948,1080966725309087856),(949,3449191),(950,3481959),(951,4464630029825859649565),(952,916177787583101432530488442964),(955,2974017),(956,3416427),(957,3481963),(958,100616790794378),(959,63140682836628136580608174587552268354),(960,100949254004974105169363023),(962,1666398390298755122),(963,13651108582383788974135),(964,5756041752418271371281),(965,1008926723457204320),(966,981863889644036125),(967,981863890114265121),(971,297140974714950986839901093940),(973,1657386792460812368),(975,1080949678986199128),(976,15089945614031377539106),(977,62129588273200),(978,11807033199947459985440),(979,931005871429744064899861381174),(980,1085495067505197165),(981,1414180314733232157),(983,13356465088610716835919),(984,8523368657782637453447),(986,9187564044875917402320),(988,842258351731556380),(989,1400971),(990,66528171753532),(991,420),(992,424),(993,14429692051),(994,118210050629785),(997,15101239470),(998,616566985351597455834734813335),(1015,684627416971264024),(1032,544999334170427496),(1033,15101263965),(1038,3948067152569081397327),(1048,13208413748962376736809),(1049,132505110683753),(1051,819735405792378934),(1053,837749804301860922),(1054,14161199251),(1056,80273610948686),(1057,124528251687765581851000857),(1058,14315123807345938333762),(1060,981864992377716826),(1062,1008886590141939808),(1064,1026919683100868776),(1065,125903880405126),(1067,5792962266562240233496),(1069,1441184320109936669),(1071,616567288431679170618871972040),(1073,69521647356570215791648968),(1075,481935743771099215),(1077,3579078226248215167008),(1083,9187573052624927908041),(1084,52174511276858908223245567086349860904),(1093,123314603015258981840576578),(1105,9150593984536695742522),(1138,284755528844462396549617623062),(1139,53331682918429),(1179,111838699131638170830815314),(1180,100949475365906288218857546),(1181,196819561537603),(1182,196819561537571),(1183,125359158403281),(1184,63144820470472317848695823777978089506),(1185,9150621011627119288416),(1186,1085494515534741673),(1187,5387097863744825597977),(1188,833263249520951440),(1189,1693419988130127897),(1190,3449209),(1191,3088705),(1192,1026944424595751069),(1193,1094503917638443206),(1194,36574286124865180886564896),(1195,136904567431383),(1196,1080987066341130273),(1197,8633913992245169733770),(1198,15101263953),(1199,66528238829624),(1200,50583642456090),(1201,53332220182560),(1202,10336018579),(1203,284382826316084952122706882718765975769634922863804445),(1204,517972787932479526),(1205,66527433523256),(1206,544999334170386520),(1207,11745452171),(1208,100615380738099),(1209,74962256293719262832951494),(1210,604188189753717388217981264050),(1211,1058448728581857422),(1212,2434178864865468816020628893401122),(1213,4464630029826597994525),(1214,1058448728514674830),(1215,8855419025868775497821),(1216,428),(1217,30790016974870),(1218,1080949679992578107),(1219,10134642830),(1220,124523824041332732282142752),(1221,1396182408629731366),(1222,73148535509391543813988509),(1223,175925820325936),(1224,129204361674891),(1225,828762948495360138),(1226,132506722082992),(1227,64986515114354248252702858),(1228,53332488683552),(1229,2629947),(1230,1121528814205984944),(1231,1044962122311065775),(1232,1121523864993988761),(1233,123709018415257),(1234,3121505),(1235,14429659278),(1236,14429667481),(1237,1089998115900416135),(1238,3579082729847909646368),(1239,963850593868234838),(1240,12765583798203610259485),(1241,819735406127923254),(1242,3514721),(1243,66528171720760),(1244,3579078221850168655904),(1245,3481935),(1246,132506252411081),(1247,262473513392650549699564290058),(1248,4464630029828141572125),(1249,416),(1250,837755852756664378),(1251,1094495120471548102),(1252,1117012562409168989),(1253,4464634531228745654297),(1254,7822338331537795268742),(1255,14020646993487718981692),(1256,1026944424595849361),(1257,684613669787197518),(1258,4243016880121228558358),(1259,3449175),(1260,8296332496021207130562548075782162),(1261,1585320401255989280),(1262,62126433763345),(1263,1040432131183337622),(1264,9150593984536427307062),(1265,32438814482449),(1266,3416445),(1267,136904298651801),(1268,486438792501616669),(1269,12550611091),(1270,12322888955985366491143),(1271,9187568551772603121808),(1272,824241204979908742),(1273,102814740168794),(1274,96217603424395),(1275,199027308986435),(1276,3959832618),(1277,14698602643),(1278,3383631),(1279,34155733468823776454246414),(1280,70729023460506727251017897),(1281,1085494517078286505),(1282,8597218666330316988586),(1283,1044962120432017583),(1284,1040432130981970062),(1285,8486484121853924925523),(1286,8929260079443331440723),(1287,4026925088),(1288,136905572950073),(1289,1035930179346415677),(1290,1089973374874959933),(1291,13577312603838975057999),(1292,128653330300989),(1293,13208413754460270542886),(1294,16175112400),(1295,8634112177563386011744),(1296,842269899086766219),(1297,111230362855973273595641904),(1298,9150670557827942449320),(1299,16711983288),(1300,102816686727315),(1301,132505715417264),(1302,3481969),(1303,1085468127255666827),(1304,123159933321309),(1305,131957301846188),(1306,132506252288153),(1307,62129588469840),(1308,14429937811),(1309,85771570913305),(1310,522468138336845856),(1311,63779392733266),(1312,282280555275775397087943393298),(1313,8929287095548503801968),(1314,130307833036972),(1315,7896026202252887867535),(1316,48384350666774),(1317,7748470262960195641433),(1318,100953939833753197487767566),(1319,7785513052),(1320,2028448957264014187361744988487686),(1321,29922832695026112912244742),(1322,3416435),(1323,80273879416966),(1324,136349642858551),(1325,123616354679158742884614178),(1326,837769590141820953),(1327,14429839495),(1328,1261591),(1329,127006881923177),(1330,32989308665882),(1331,13872496541113814548536),(1332,66524144861216),(1333,103915594293390),(1334,96218677321870),(1335,8633913992245169840270),(1336,11585073225236054728730),(1337,819751900614344758),(1338,98416425255046),(1339,62129588420650),(1340,436899197002973213),(1341,1085468127255675049),(1342,1121530461929537689),(1343,11745312913),(1344,14429593735),(1345,3288653839),(1346,1711429987989159996),(1347,3023191),(1348,1035946125889290383),(1349,1035946125889290374),(1350,1657386792460615728),(1351,133605160050835),(1352,1085463728873414795),(1353,123709823836373),(1354,96218408665227),(1355,32989308600346),(1356,72846193157825370428661928),(1357,53330273763357),(1358,1711431637256339501),(1359,8412728725739240865937),(1360,74962293209726508034818248),(1361,1026944424662982860),(1362,1121521666642092236),(1363,9150670557278186627245),(1364,123709823754443),(1365,8892357587952801079505),(1366,517946946456313882),(1367,1026944424931451080),(1368,13872496542212252172313),(1369,14698004619),(1370,133051376877629),(1371,136903694032953),(1372,544997684231733304),(1373,1085491220087177392),(1374,463919145969901590),(1375,1080947483117223969),(1376,74962256293718157952106630),(1377,63779258589276),(1378,74962330049164858022953020),(1379,846820508149126327687409426454),(1380,972895731106586825),(1381,96218677297291),(1382,12322861933837510909966),(1383,1085492869623087313),(1384,1121529363693240532),(1385,10335953035),(1386,614090803520885369427733446712),(1387,106394622693016218626695200),(1388,15101264077),(1389,1117016417008984216),(1390,53332219789341),(1391,126034796857422979273547858),(1392,36574249231379233027620896),(1393,508960090113040416),(1394,15101296841),(1395,4464621025927824343072),(1396,13724918085474601885748),(1397,11812552846),(1398,131951059804241),(1399,101167351906343),(1400,2454431560583041301546289728946210),(1401,14564253847),(1402,1094495120471548054),(1403,133056142303399),(1404,9150521906047507890285),(1405,123709823754385),(1406,11812552719),(1407,343),(1408,1085492319867273425),(1409,1163291),(1410,53332421525578),(1411,2028466290842674116885172300431366),(1412,127007620407462),(1413,175925618802717),(1414,7505387856700126030729720984199195),(1415,1630365194696540234),(1416,1121528813870252208),(1417,2028466291749516060052333485178886),(1418,1026944424662892697),(1419,132502963167313),(1420,132505110650929),(1421,62126366654481),(1422,16174686381),(1423,8892389116998885998797),(1424,1040432681274704047),(1425,69823878815973622005727400),(1426,1558298803491651610),(1427,12618036865013211848726),(1428,13577312604388663763017),(1429,86321730297995),(1430,4464630030376152334365),(1431,1085494518957400233),(1432,69519876230419213707763783),(1433,596756014607177867081553330315),(1434,8486322025807343861928),(1435,827014676889547573699134742542),(1436,1121530462734590009),(1437,1228945),(1438,8929192488617697656946),(1439,123709823844433),(1440,14429610126),(1441,127005874397233),(1442,1441278886632980512),(1443,8929174493463661822102),(1444,136904567079064),(1445,8855486620552029077654),(1446,1228827),(1447,111229809129352856005836879),(1448,9187564043223428407462),(1449,1121530462130856089),(1450,13577884602226021564470),(1451,10336018567),(1452,15101296729),(1453,1035946675981140168),(1454,9187564043226314383574),(1455,109413756493959),(1456,16617236416925606785221221818539524102),(1457,819741453911638070),(1458,75264118800228997047910600),(1459,123709017530457),(1460,130307229155533),(1461,13208413754460270772294),(1462,84672664125494),(1463,9187564043775399035049),(1464,1121528812326486185),(1465,13208332681419164295238),(1466,8966176093294126874824),(1467,1044962122311319752),(1468,175933739204640),(1469,1121530463808970968),(1470,297137347494716231541116469282),(1471,12282183827),(1472,6862837367098044964922),(1473,1441182120080048145),(1474,500915584819737903047570367344312033050658),(1475,1711431636585504828),(1476,8928931279289554354290),(1477,7302553858654636807934968194465862),(1478,96768768565387),(1479,10469621821),(1480,7248511035),(1481,15101239504),(1482,6899911046515867697290),(1483,1121528814205984976),(1484,1121528813870096557),(1485,1228939),(1486,1089955232597753970),(1487,53332421574688),(1488,13355924648406880313355),(1489,1085496168627699916),(1490,4169446089802912104465),(1491,1842027227269890082),(1492,9187573055923462873301),(1493,74962256293719261087293511),(1494,133050638917746),(1495,133603012305043),(1496,9187573055923462799573),(1497,16617114724944771795730637837180223498),(1498,1855549574715605080),(1499,12323438472110753308746),(1500,119861331779735),(1501,8117522241875204046988),(1502,123708816728209),(1503,321),(1504,1085463729074946187),(1505,1040455772025577647),(1506,2312442300053332916468614301057042),(1507,842269348727013518),(1508,1121523315305160857),(1509,127000640020519),(1510,1228815),(1511,145657470096019569166547312004427082432546),(1512,381),(1513,66528171884636),(1514,299615645351229325294250188834),(1515,133053457252458),(1516,123159598211216),(1517,517964540790104090),(1518,1058442131310518414),(1519,12765664862997775466522),(1520,8892357587952935330001),(1521,14020043460559512240179),(1522,1026944424797208776),(1523,8412526041763293757582),(1524,1558330689396105298),(1525,792729753094414482),(1526,2069053393575331976329668780900358),(1527,16617195862012337906097615151594356742),(1528,2028466291749552967052931537059858),(1529,1666466560019808338),(1530,2434166482744992868098160277864488),(1531,8855274888140710928435),(1532,12618090910408166268950),(1533,12282085511),(1534,9187564043226314358984),(1535,279807395206457740615961870370),(1536,221207),(1537,1441205211099496473),(1538,14020070494802197045277),(1539,16174686353),(1540,1085496714625130601),(1541,14020647011079904788537),(1542,1026944424864284817),(1543,86321931640974),(1544,66498742345067553988214924),(1545,842269349196734606),(1546,118761684885575),(1547,127558852821175),(1548,12618090910408166268998),(1549,73148498570862451714842824),(1550,508960090381549647),(1551,3758489632),(1552,4464630028177397710880),(1553,118761685926041),(1554,972895730301067417),(1555,10066550799),(1556,134705812611288),(1557,12349530259),(1558,113652604392412726822567977),(1559,1085492869623152852),(1560,1711431637659377756),(1561,9187568547375831818456),(1562,8929206035155875692742),(1563,8929264583050610270409),(1564,1085494518957662409),(1565,117570471080877648846643206),(1566,1026919682631098536),(1567,103375480398456633684475911),(1568,8892393620598714802388),(1569,72846340947973834312122568),(1570,1657386792259280973),(1571,1008927826593251472),(1572,1085492869623152855),(1573,11811512335),(1574,1089990971021205705),(1575,103367400792108542871592982),(1576,1657439569421631505),(1577,75264561580636860640370904),(1578,1121529364297220297),(1579,96722330548270654896406560),(1580,12282175630),(1581,175925820325920),(1582,175925820260384),(1583,299616854756740847033538379810),(1584,136905439715529),(1585,4026990624),(1586,1089973376687325319),(1587,30225285546889652440727562),(1588,11807006180546168946720),(1589,83571004522553),(1590,963865984279191577),(1591,134706416484541),(1592,931005871208383140415272714336),(1593,1044962122311319761),(1594,100065290084406),(1595,100065894080566),(1596,9150404798711757217846),(1597,94018647244934),(1598,1657386792527724561),(1599,299615645683329272013247643682),(1600,175929981050912),(1601,1711543786435682336),(1602,1026944424931295389),(1603,1441184319908610073),(1604,990894734506696851),(1605,819733753773039670),(1606,96768768655505),(1607,96768768483371),(1608,72846045714490915384860847),(1609,1085463728873414798),(1610,1085463729074946190),(1611,1932092074401251350),(1612,8486322025257252274310),(1613,71032878224384719387189382),(1614,282280555164959807612756787240),(1615,1089970077414260850),(1616,75264524660127665212891353),(1617,1085463728604979342),(1618,1044962122311000233),(1619,1085496716772638891),(1620,12550643854),(1621,63779258589244),(1622,63779392602162),(1623,916148777717380262761916383282),(1624,465522895143708307142464802077541291606022),(1625,1080963972637270070),(1626,66498447057536491931697290),(1627,1085492869622636697),(1628,96218677100583),(1629,564566249851293671611146838159),(1630,1116992772810154000),(1631,1040432681274695830),(1632,788210208669253766),(1633,981902926401323098),(1634,136904768463029),(1635,968382784086392978),(1636,12322906976431257542726),(1637,363),(1638,111829918476942290041921591),(1639,15369437304),(1640,1040455770481967273),(1641,11437499272096421175334),(1642,1657386792460754961),(1643,1040455773099180175),(1644,12987016787981637378080),(1645,1008885488952279121),(1646,75264561459028672631963794),(1647,1878064273109434418),(1648,100615448510550),(1649,5608458770086332391440),(1650,824254949210833034),(1651,1121528813870399654),(1652,981868841540862042),(1653,10067550355),(1654,842273747645948042),(1655,13651113095330943262770),(1656,12765583798204147130397),(1657,13577312602188029493265),(1658,554653661634231908151761920088),(1659,12550643862),(1660,19949416044135956002979846),(1661,131951865233469),(1662,8412526042313250930856),(1663,837768498281513018),(1664,12550643735),(1665,11745304711),(1666,14698094739),(1667,102816149790859),(1668,842269349062525062),(1670,130307833077932),(1671,1085496168627437740),(1672,102814606057614),(1673,99517547561103),(1674,12282183833),(1675,1085463729074913426),(1676,1040455773099180166),(1677,100616455241875),(1678,1094503917571063974),(1681,1008891537675518010),(1683,14429905038),(1684,532377692250503800826799186058),(1687,8265123232005697019962),(1688,972892429752672403),(1690,1013422628717961364),(1691,8966153565944704819334),(1692,96217066496016),(1694,118209245298823),(1695,968374534997622918),(1696,968374537145409671),(1697,118209782104209),(1699,1116971880478941265),(1702,1013429777423040668),(1703,56826413423925238221193367),(1704,8486321992267675230262),(1705,8486321976872633163830),(1706,2028466291749516073564784185065478),(1708,12550791307),(1709,995390085313699978),(1710,96218677297287),(1711,15504023766),(1712,121510666248348),(1713,123709689503900),(1714,15100256345),(1715,1040455770549117063),(1717,1026944424327389329),(1718,96768768532615),(1720,828762948562706598),(1721,916150591401302634678472015922),(1722,12987016787981905813536),(1723,13577348635934797389872),(1725,481935193277063182),(1726,96768768688143),(1727,8892357587952868196564),(1728,12765628834750780792858),(1729,981870485908709403),(1732,1117024664621359272),(1733,8892371100401353335003),(1734,1121523315976298665),(1735,9150422813659485626426),(1736,9150548930945954291766),(1737,8855378519866314449039),(1738,1117024664621293736),(1739,74959009283906837427200087),(1740,74962293200719306162569384),(1741,828762946549137542),(1742,1008923974476701785),(1743,1117015863091470423),(1744,84122774093878),(1745,12282282131),(1746,131955691233424),(1748,120407731691654),(1749,1117015867252736089),(1750,963853889651286094),(1752,8634085150470546735193),(1753,557138306461838821665126088838),(1754,12618662935181008764995),(1755,128104850071694),(1756,7932888164652555518086),(1757,1121528814071316649),(1758,1026944424528707788),(1759,8412728729038447386839),(1761,10268844167),(1762,134706416558269),(1763,73146875099735434166681735),(1765,13208386729564038815782),(1766,702640713217220636),(1768,990912328102002771),(1769,12282208403),(1770,13208337187767973437478),(1771,14698340499),(1772,16175112368),(1774,614091105974070521880817033383),(1776,133602945056915),(1778,16242204843),(1779,15100256337),(1780,8412544060559849750675),(1781,10537255051),(1782,11745337483),(1783,91819288445062),(1784,11745280145),(1786,14020070494802264154141),(1787,130872714015405558066536474),(1788,9150675058121249792105),(1790,1116991675178483832),(1791,15705333939),(1792,14698274955),(1796,125900994306119),(1797,13355924648408021327914),(1798,1058442681200779430),(1800,13651113095330339184727),(1801,8412728729038313152669),(1803,9150675030637351862389),(1804,124806650757288),(1805,74962256293718160435437736),(1807,1026919682631073959),(1808,134706416476340),(1809,1089950282312196177),(1811,1117012564825276509),(1812,1089990967061004381),(1814,7859263338288086687922),(1815,1116992770998689846),(1816,13872496542763753201720),(1818,68915671629080378624761991),(1819,1116995522328051832),(1821,14429913271),(1822,136903225057464),(1823,1103498469489172659),(1824,1121528813870317752),(1827,1040432681274720431),(1829,511804786775567017320404041085301027045410),(1830,1040449723772100783),(1832,11437499272096421175318),(1833,1121521114201645228),(1835,136904298914000),(1837,83572481417240),(1838,1053941280395296874),(1839,247617327739620402908436430882),(1841,828762948898177171),(1842,8486484121854260568154),(1843,1008926170479853643),(1844,96768767647783),(1845,67706708771828323725033504),(1846,67707889381477186628796509),(1848,47153494062834282639663137),(1850,66498447197157976588845200),(1851,810742502202146832),(1852,1035926881885814886),(1853,1094495120404390089),(1854,94911671576630870917136428),(1856,136904298659993),(1857,1067478468093370536),(1858,16711983320),(1860,9150688561780017922200),(1861,132502896590993),(1862,2434178864865653283477311055216692),(1863,14942313113000029519938),(1866,968374536943911051),(1868,2434178864865948503441732438204450),(1869,995412625906122888),(1870,15052993577442286829634),(1871,123626685103568789487026210),(1872,6863017558368784269427),(1873,102816082534545),(1874,13208332681419566997542),(1875,282280555275775397087943393307),(1876,10537345171),(1877,1058442681200550027),(1878,1914089222441812010),(1879,74962256266689966742110352),(1880,131957099700302),(1882,10537279627),(1884,1121530463808970936),(1885,1121530462734844057),(1887,175933739196472),(1889,8412728726288996737169),(1890,1026944424595398801),(1891,1026944420635943057),(1892,1657386792259280913),(1894,96217401974833),(1895,1013427026764472460),(1896,75264598474125008059506897),(1897,810742502202245148),(1898,70729023424464184121835655),(1900,1080962878159519856),(1901,9150548933144977547322),(1902,10884029392041627942946),(1903,1121528813669064924),(1906,1026944424863801489),(1907,111829881506892948957519927),(1908,70729650663315482233585806),(1911,9187564041576979726537),(1912,1121521666642018461),(1913,132506252443793),(1914,8966176092743229816966),(1915,539769061058762446553242501160),(1916,594245071879327059109264850984),(1917,122407096840672632358789126),(1919,1026919682966642856),(1921,931005871798895159290219675704),(1923,1080947480969617441),(1925,8855473044873370263623),(1926,1116976276981882958),(1927,9150422813660022513722),(1928,1089950282312065105),(1929,85768417288270),(1931,8486186877131357364311),(1934,14020606488578863251516),(1942,981886983817895994),(1946,702640713217318993),(1947,8855401009271242760281),(1949,7896044216647773003834),(1950,7895909108658951888924),(1951,14698029195),(1952,12282110087),(1955,8117553796209653702795),(1957,1085492869623152793),(1958,8486484108109022879815),(1960,13577348635934730281008),(1961,100949475365900790123339790),(1962,8634040080387332194393),(1963,8486484144393913065499),(1964,842273747645841542),(1965,8855121769051915493463),(1967,8486466127797655748697),(1972,284383374390356128959444418741978210379772631227629602),(1974,74961665921321318558793817),(1976,13208620921142909927527),(1977,968376736571383955),(1983,100949475365906288218857486),(1987,788210208736026657),(1989,837753100084658209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f443d853710e5 0x123243dc88110e2 0x21ea43ecabd141a 0x128c1bc84e1079a) (w 0x3ac06a82650f9a 0x16f41418cdd028a 0x1a3407e82d31666 0x4fc513816519da)) (q (w 0xa0e14282cf04f6 0x33d43f88c6d10e9 0x3f41698b3301d6 0xf361678a2719da) (w 0x19e1a380670b75 0x38fc03387cb0799 0x16fc42882830cfa 0x2ccc13d828502ca))) (q (q (w 0x51416982cf144e 0x3cdc484406799da 0xf361fe8a368507 0x21d4205818311c9) (w 0x2204438887f10e6 0x3f406a886f0fe2 0x16ee142806701d6 0xb4c2dd82011595)) (q (w 0x2a1c76445bb99da 0x23543f08bf90f97 0x1f8a3e6c92711ee 0x1db476485830aba) (w 0x2b1c1c28747145a 0x233429b88d68e8f 0x1f2c29645378e8e 0x14dc46d88fd0fce)))) (q (q (q (w 0x7a411045378f9a 0x2b4c1698201047a 0x30a20f4cced028a 0xb3c2dd81650ce6) (w 0x14da110c28504f6 0x1674110867d0946 0x514569827b02ca 0xa1406a82cf19da)) (q (w 0x3464033802f04ca 0x33b407e85610012 0x21c2110c28505a6 0x27f41fb807103d2) (w 0xf04764840f0f06 0x23ac46588df0fae 0x5942ce822111d2 0x9ec14285bb15a6))) (q (q (w 0x51407e8067059e 0x19e347868d19da 0x5965768cdb1211 0xc1a0f4ce8513a1) (w 0x194c5d88eb909ae 0x8860d181a90842 0xa160d58ed10459 0x3ae2210c3a516f9)) (q (w 0x16e226bc2fb0caa 0xbec13f865512ea 0xc0426e86808a6f 0x16ee06d848e8b73) (w 0x33f2339caa50d01 0x19c16d47479402 0xde45158d7e8f97 0x1f5e25685488f9b))))) (q (q (q (q (w 0xbfc3e5c7cb05a9 0x15e474141c18382 0x21c61b98b1e90df 0x113a3dcc1450f71) (w 0x7f45e0444f8016 0xf3e6ec83ce90e7 0x30ca43aca1d1541 0xdb4228487b9d0a)) (q (w 0x21fe0c589be88a3 0x10ea465c36516c1 0x3a1442f443b86ca 0x2fe33080be90bf) (w 0x4fa228c37508a1 0x884686413f8352 0x5aa110c99d1622 0x35424648e5826a))) (q (q (w 0x1bc625686f092eb 0x2a7231bc6370935 0x89c512433b8676 0xfe47a688de937f) (w 0x3d4c47b49d1966e 0x280646f87d911f6 0x1d72506c1c70031 0x3cf23aec40b0bd2)) (q (w 0x3d4a512c96311ce 0x3cd44cc4a2b8b62 0x1a2c02d4a8792c6 0x3e2c4534a9d8ace) (w 0x2b2e1738c629543 0x2bb63fa82f71169 0x31c258fc2ed12bd 0x2cce484890d1286)))) (q (q (q (w 0x24ca166c2cd1109 0x24ca59bc89905d2 0x2d8646e890d15c6 0x205a5e0c2e918b5) (w 0x2332614c3370686 0x96c54c4c338a12 0x31b61c2848a9533 0x31c643a84c90aa1)) (q (w 0x236266dca1d196d 0x24fc6214cdd9e16 0x36c402447388e6 0x310e636848d112a) (w 0x1aac41081790fb5 0x33d653f801899db 0x2dc2685c40b1161 0xd8c3974b7184b6))) (q (q (w 0x1e2397c3f507ae 0x101474e4079840a 0x21fa686c5490a9a 0xc6c18c804f0422) (w 0x86e1d1821a9a3f 0xfca08dc47b0235 0x3b0a1f9cef1084a 0x10965de8dbd1546)) (q (w 0x314a577caef0b0d 0x25ea239c5b308e6 0x10dc4e5497b84de 0x2ef61808eba9397) (w 0x2daa690c3c107ed 0x206a692c3850aba 0xb9c3fe4d2b866a 0x34ce69287229a5b)))))) (q (q (q (q (q (w 0x237c47f894b0ff9 0x34ee3bd85d29297 0x249263ec40f18f9 0x24c447d892b00d6) (w 0x349447b4d4591d6 0x237e47f88f911be 0x35266c48d950aad 0x2f126a5cde50b35)) (q (w 0xd7410a80a5052a 0x1c6c0aa815306b6 0xcd454b40a58da6 0x6143f44153824a) (w 0x2c69b4155921a 0x3734285818c842b 0x1faa0c6c99912c6 0x188c62a429585ee))) (q (q (w 0xf541ed85d28da7 0x26741f48b1087ab 0x203452c8c02978b 0x1fac0be87fe9807) (w 0x60c0ba88209a6f 0x15744564d579a6e 0x354444b4d69915e 0x35be25689629aa3)) (q (w 0x31ea6bccc850aa9 0x29fc7458d0301c6 0x20c00c4c7b9be2 0x361e0228aae9b0b) (w 0x90a666c6431999 0x6044b14d899bba 0x12143534181881a 0xbdc55c4485826a)))) (q (q (q (w 0x369e23581149b2b 0x24244838a1f161d 0x37061a188269b5f 0x23cc48d8e1111c5) (w 0x24b2471c5730ada 0x372649389351ea2 0x37363f0806b0fc5 0x12326e7c2df1325)) (q (w 0x2c6e34ddb8e92 0x377612889e29b8f 0x155a6d3c4711b4d 0x2c526efce85153e) (w 0xfbe2ab8ee507de 0x2f926f1c57f1c95 0x18245c84be5808a 0x13d26f9c58d0c6a))) (q (q (w 0x3c465f4dfb8ea2 0x266433385309c07 0x7b42e3466798c6 0x181c34e41ed8b26) (w 0x19a47b44e0586b2 0x371a703c2f105ea 0x18145e940ef81de 0x383e2c787570a8e)) (q (w 0x203c41186051d3d 0xa6452d460583b6 0x191252dc69d0c22 0x17cc63f82918522) (w 0x3a3c3028a5b0bd2 0x19ac0ed85a91d3a 0x2064407882312da 0x1e743c185150c86))))) (q (q (q (q (w 0x1efc186858f0f5a 0x181425e8e068c0b 0x208c2c787830f5a 0x14543218819101e) (w 0x296e4db882e8c0b 0x1dc42af8ba71955 0x38c42d587bf061a 0x1cf42c7879d0cda)) (q (w 0x3a7474788450eca 0x181452d84ad097a 0x208c28485150a2e 0x20bc3218819101e) (w 0xa4c32246059042 0x19b471885ab18fe 0x1c7470385f30c86 0x1e0c3d6830d0be2))) (q (q (w 0x163c3df87bd17a6 0x2b0c40c880f1046 0x163c3ce86458c86 0x208441784b7097a) (w 0x383c5da4a5b8c0a 0x20843028a5b0b1e 0x207a302c82f0c86 0x157c51f84350d16)) (q (w 0x17cc63f86b50ece 0x208c3de8bd30532 0x2b0c4148819101e 0x19bc33581db0c86) (w 0x1e723b3c64312da 0x20bc3b38a5b8b1e 0x19b41a886128ecf 0x157a5dac5a90746)))) (q (q (q (w 0x206c35686df0e2a 0x2f941fe87c9185a 0x208c41285571a9a 0x32b451f8293101e) (w 0x116c25d845d0fd6 0x1e742f98bb50c8a 0x163c3de8bd30f06 0x190c56187670946)) (q (w 0x1f22149c605105e 0x2094772855518a2 0x163c3c185030d32 0x207c2868c7e88bb) (w 0x26dc335868b05e2 0x1a7441485530946 0x2064407845d1956 0x163c3d6879d0a06))) (q (q (w 0x20bc32186050526 0xa545ac89b688bb 0x140c302882f08ba 0x2ac43f542938526) (w 0xc9c4b5445d852a 0x167c1758529036a 0x1d52175c6a30e06 0x1d52193c0fb01ea)) (q (w 0x27a225dc131025e 0x9443f145298bd2 0x19165d48b008c0b 0xde41d586371871) (w 0x2dec1bc88771746 0x37645e284c71762 0x386467346378b66 0x16fc5b747679c3e))))))) (q (q (q (q (q (q (w 0x203e5648b5a8b7f 0x1fc75a8db902dd 0x1cc419482dc9047 0x352c68c800b006e) (w 0x157c51f48779bca 0x1ac458387650c8e 0x2412323c3c30782 0x2f1c4d54ab19e2e)) (q (w 0x2f0c68c8033006e 0x1a344594033838e 0x65c041895a9593 0x2d660418bfa9603) (w 0x2162419c3fd1065 0x2dbe0c5818f1c16 0x2ba24dfc9bf1409 0x1e8431387998f32))) (q (q (w 0x17a419c85d513f2 0x1a8c35f87c10ef6 0x1e62574c3371956 0x3a3430747998f42) (w 0x17544fc8ae90c4e 0x1f043bd8a2d0672 0x32ac23486a30d7e 0x17a45c883d9066e)) (q (w 0xce41d28bce8673 0x1e8c30782e507b2 0x1c6c3e08a2d131e 0xcdc65584690d46) (w 0x237219cc5e91722 0xe9639d85d107ea 0x1ac41fc801b091d 0x13bc05783c9087e)))) (q (q (q (w 0xe9c1d28633161e 0x232443287290742 0x26043a4873b123e 0x270c52a87c10ef6) (w 0x2e4419b8cab08d2 0x1ccc45a81f50bd2 0x15742d7401b8e82 0x182c00d83690752)) (q (w 0x1e845c887c10ef6 0x66c45a85e90f32 0x247c12788650496 0x28dc44588dc8037) (w 0x1e641378a710036 0x219419c8ae90f42 0x1a8c35f891f1192 0x2e4419b8cab08d2))) (q (q (w 0x6e45a892f0bd2 0x99c1638c0114c9 0x1a8c381801b05c2 0xc9200dc8b5066e) (w 0x1c0c44e8247023a 0x29fc3f443258d46 0x20321b4c883023a 0x283c0b5817f01c6)) (q (w 0x5b404180810eaa 0x1d521d2c2470743 0xc94018808116fe 0xe941d0823f0482) (w 0x47444181f106d2 0xc645a8315062e 0xc566248be11b79 0xc5e47e8e290c75))))) (q (q (q (q (w 0x6c41748c5b04f1 0x22044cf85931136 0x218451b859d1bf2 0x24d42e485611236) (w 0x1e8a13cc6a30e36 0x3bc43f383fd04a2 0x1c92192c91d07e6 0xda65408eb50f86)) (q (w 0x2b0c08f84611481 0x20b4714831710ce 0x13ac48d847f06d2 0x14342188866862f) (w 0x21f45b38d8086d3 0x5bc0b680d5023a 0x15f41c283fb00e2 0xda438e8765035e))) (q (q (w 0x101c711831711da 0x231c1e086ff0802 0x1cec27583fd1236 0x1dec4c087510e92) (w 0x7246ae43178f82 0x20c040872486d3 0xe9634788fc8743 0xf2651a8aaf1e95)) (q (w 0x3b7c2908eef155d 0x10fe1a888788803 0x1552275c91b18b6 0x2e745c445af9576) (w 0x318c368821a8ba3 0x14644c08add11ce 0xe9c3348bf48da3 0x37b42e8474183b6)))) (q (q (q (w 0x13e22e8c8811a06 0x8d468744f9828a 0x202c565889a90f3 0xcb41978b9d01e6) (w 0x1c9405c8a75020e 0x388c521487d89f2 0x1cec2f38d2107fa 0x236c496898104e2)) (q (w 0x23f40f880b914fe 0x13e4392868d0d1e 0x21f4440823700e2 0x13e627c8725130e) (w 0x22041738ecd183d 0x2e7401d880b1136 0xa401b80091102 0xb2227cc4f9020e))) (q (q (w 0x41c2c6487d85da 0x222e17b8c5a9107 0xb7c1748b211135 0x22042c68c63048e) (w 0x239a4c3c8b3066e 0x12d42dd4a418816 0x4e409e87248b77 0x4f619b8a968273)) (q (w 0x24d426085d11015 0x1e063c088ec8e4b 0xfd2521c30105ad 0x121c1fc44ef89de) (w 0x22ca53acae30816 0x7c41018abb827a 0xa8c4ef42039102 0x2b0e0758cbe8547)))))) (q (q (q (q (q (w 0xaea53cc17d14f1 0xa746314ae9820e 0xa763d08ba71956 0x18d44b183a71d3a) (w 0x2a3451b81d9118e 0x41c496858f0f06 0x23f434588611236 0x1a3463441d995d2)) (q (w 0x2d9e1748ae9820e 0x18d4284868b11f9 0x16cc36c4b89820e 0x75c10e843e8db3) (w 0x316c2c686410d3a 0xae417d867d066e 0x8340048059039e 0x41c440891b193e))) (q (q (w 0x1c1c2c787ad0e22 0x2e760f888b31386 0x2e74111822502bd 0x128c0f8813d023a) (w 0x36ec34788b30a06 0x258c473882d1712 0x142447e81d91262 0x13aa0afc1070c6a)) (q (w 0x190419d869d0b9a 0x1d040eb867d0b0a 0xcdc62d858d05be 0x8fc59a81b10572) (w 0x246c463892702be 0x163c3d687110ed6 0x24b425189c30e0e 0x2e246dd868f1166)))) (q (q (q (w 0x1efc4b184630a2e 0x23f40ec89311102 0x57e08386350a12 0x8c4687847d0465) (w 0x26745bd83790272 0x57c5e28d670b66 0x140c251891d18aa 0x22040ec893112c6)) (q (w 0x239c4168b890ac2 0x41c31a850911fa 0x57e1748c628273 0x4e439241d9974e) (w 0x41c4b188e7105a 0xb6c01c80be8273 0x22ca01cc49f197e 0x142462e88fd0d1e))) (q (q (w 0x41c31a8139048e 0x3c4209cc58f0e22 0x88e09c888104ba 0xf7c14f85e917ad) (w 0x1eb448d88c71262 0x163c3888c5d1166 0x4e429f83a3020e 0x19042f38a4e844b)) (q (w 0xff4111867d0c3a 0x128c0838c1f05be 0x198411281390a7e 0x23b401c889a8447) (w 0x88c49a84ad14d2 0x307c16f88810946 0x1c4462e88b309f2 0xe9201cc1070b1e))))) (q (q (q (q (w 0x31744598039173e 0xe6083858f0e22 0x88e498840b11b5 0x24b2112c3f111b5) (w 0x9040f88ca70bae 0x1f043bd8225175a 0x91c440861d0bce 0x4e478883fd0072)) (q (w 0x161c0d88c8c844b 0x249c2ce8f11044a 0x1efc3b58b110c3e 0xe4123813907fa) (w 0x12dc4cc42259102 0x104c0cd8e8f0e3a 0x32043188249082e 0x2fa118c58f0e22))) (q (q (w 0x22ca119c1c5038e 0x316c164882d1a02 0x8cc44d82e91616 0x1ae45d682430362) (w 0x1c4444082470f7e 0x24d411887e70b1e 0x41c09c8039044a 0x88c43088c71236)) (q (w 0x7c455d40398272 0x4e6440824112ee 0x126c61a846d1891 0x88e01c890b123a) (w 0xbdc44d8e031015 0x89616f888105d2 0x89449a84cb1c81 0x307c01c890b05be)))) (q (q (q (w 0x8c612388ed020e 0xe9645982471105 0xd0411284071709 0x1e8c2f48783067e) (w 0x24b42c78a0f183e 0x1a342be810710c2 0xe94498824711b6 0x242a112c8ed0462)) (q (w 0x3122118c0390aa6 0x23b401c890b123a 0x1edc38d8b66874b 0x179444d85e70d82) (w 0x8fc02d81c715ee 0xcf42ab82030272 0x13e44598691024a 0x11b4416849b093a))) (q (q (w 0x30dc1bc8935190a 0xf8c1e78c5311fa 0x242c48e83a51b16 0x89447688810072) (w 0x3aac59e8a9e80b7 0x1ec43458c37085a 0x220448e893f07ce 0x89447680391216)) (q (w 0x261c49a413980b6 0x242c08385570996 0x1a3409c88ed0072 0x2a144c68ab48273) (w 0x4e449689c313ca 0xe4485891d0a06 0x8c402d893111da 0x9e418b88da8273)))))))) (q (q (q (q (q (q (q (w 0x16c4988107125a 0x242c47681390996 0x1a3c47e868d0072 0x4e42658935130e) (w 0xe4485810711da 0x24d4083898680b7 0xfdc1fe8d788273 0x4f427a804b1c52)) (q (w 0x10e45838b130252 0x12341c3837d0862 0x246c43080db1492 0x23f401c890b123a) (w 0x1f044dd87bf13ae 0x2d12094c9c30e9e 0x4a444d813d866e 0x16c083858f0e22))) (q (q (w 0x4e426e880b11b6 0xf4c1b688b30946 0x4a601c890b0d16 0x4a401c8ad91215) (w 0x80e16f8c628253 0x31841bc84790cfa 0x41c19b85530aae 0x242c48e8aa51166)) (q (w 0x1a3409c81290072 0x4e60368ece8253 0x1cda112c3cf0255 0x5bc0b68881171a) (w 0x8c644081c90476 0xb9c49a8e811015 0xe448582df05d2 0x27ac2e88a1484f3)))) (q (q (q (w 0xb2463180db1016 0x9041d086a30e06 0x220408381b10462 0x3462118c27900b6) (w 0x220411882430106 0x4a42b0805b08fe 0xc5e019889a8463 0x16c23f88810462)) (q (w 0xc5a118c1290ac2 0x16c23f888104f2 0x41c60f81290ac2 0x2ad202dc231048e) (w 0xe4485891d190a 0xba417289788253 0x1a84631845b0bde 0x4a41bc8c830d3e))) (q (q (w 0x21842a98ad90a06 0x242c083891d1236 0x1eb4388892d0072 0x13b43f342318b1e) (w 0x1e8c3cd82511bf2 0x16c01c890b123a 0x36c296431787fa 0x135447684431016)) (q (w 0x2b3c62488db08b6 0x128c49f83171262 0x247446388610462 0x16c49380391216) (w 0x163c3c183fd125a 0x8c64c087490e76 0x15541e7812916f1 0xe448581070aae))))) (q (q (q (q (w 0xe86118858f0e22 0x20b42c787ad092d 0x242c48e8503190a 0xe84498892d0072) (w 0x8c401c890b0aaa 0x20b475188b28463 0x202c1738b0b18b6 0x242c0838881008a)) (q (w 0x163c38882310072 0xd0c192882c808b 0x29a449a80391216 0x1143f38251141e) (w 0x1712022c92d020e 0x24d45348247137e 0x2b3c5d185bd0b82 0x220448e80451262))) (q (q (w 0x16c01c890b020e 0x8c41b7836d0572 0x1c4413c8ae8808b 0x202a022c0450b1e) (w 0x24742518b151086 0x8c601c890b020e 0x2c5449a8d951015 0xe4485891d154a)) (q (w 0x9e6251805b124e 0x4940a980a50635 0x41c48d88b3142a 0x20b402286a30d7e) (w 0xe42aa890a814b 0x8c41b68128864b 0x41c49a858f141e 0x8c619283cf048e)))) (q (q (q (w 0x8c426c8129141d 0xc9408383cf048e 0x292118c0391216 0x4a447e8a8517ae) (w 0xdb429385210f5a 0x8c449882790b1e 0xe448583250a06 0x24b42c68ac8814b)) (q (w 0x1e0c3f3831704a2 0x24c413c858f083e 0x29401c890b020e 0x22cc67b882c8463) (w 0x3543888c5b1616 0x202c55e858f05ee 0x236c58a88ed126a 0x8c420e8c491dbe))) (q (q (w 0x247425180a5127e 0x249c01c890b020e 0x2d7c22c40a580b6 0x8c67b9849f0d1e) (w 0x1a3411887811259 0x4a447e8c6305be 0x247427c855317c2 0x29402d8927020e)) (q (w 0x11444d89810e76 0x242c46d842307fa 0x111411141298072 0xfe4476837b16b6) (w 0x10fc0f88afd0e86 0x316c5bc81d70492 0x4a445983370b1a 0x2b3c21488db0fce)))))) (q (q (q (q (q (w 0x247448d83fd0846 0x249c01c890b020e 0x163c38880a500b6 0x260439d86a30d7e) (w 0x242c0528557008a 0x17a451141298072 0xb7c346892d1b92 0x41c2c68c1f1166)) (q (w 0x24c42c78783014a 0x20b2111c05b0252 0x2e5416f8b0b07e6 0x242c0838881123a) (w 0x1f9c2c787110072 0x226c094893104a2 0x28da118c4f9008a 0x24b41188df912ba))) (q (q (w 0x242c440868d1442 0x91c02d80a50072 0x24c411182510fce 0x323c21f40398252) (w 0x1f9c01c88b318b6 0x91c128824b049e 0x41c440891b0446 0x1a8c35f858f0e22)) (q (w 0xe602281291262 0x391c590827f1531 0x5440a7870c808b 0x29634587fc80b7) (w 0xe4083c64312d9 0x20142518685101a 0x17dc63841298996 0x4a44048acf08a2)))) (q (q (q (w 0x13144018aa30996 0x53e4018c488253 0xe43218a5b0cd5 0x16740a78aaf024e) (w 0x2a8c26484a310e2 0x546265880d1006 0x1ab421a86df126d 0x88e321821f18fe)) (q (w 0x2f4c2868ba70e51 0x1fdc3f682990446 0x76c3df830d1002 0x1c7414842238b52) (w 0x1a7428685f318fe 0x1fdc3f682230d3e 0x163c3d686431002 0x16a40ed87bf061a))) (q (q (w 0x163c3ce866b014a 0x128c01c8643136e 0x17244018aa307a6 0x132c40681290afa) (w 0x29634281511012 0x1ce2094c68d0fe9 0x16441bd8af3179a 0x163c3ce866b0b3a)) (q (w 0x15843fe86430782 0x128c344868f0072 0x29440384cb101a 0x179c62041518ff2) (w 0x32ac34e859d1012 0xe2111c8030cd6 0x88c32182318d0e 0x132c40684c50946))))) (q (q (q (q (w 0x201c2c787ad0f3a 0x5443fa8337014a 0xdec4dd8cc88447 0x103c4b982798f82) (w 0xcf43de42918c06 0x49c3f58039062f 0x200c0a78503190a 0x1fd4265880d0992)) (q (w 0x1eba0a7c22302a2 0x1f1c3e082910ef6 0x17a44f487eb084a 0x1ff41e0814f1012) (w 0x200c0a887f50446 0x29440384cb0992 0x190c655414f8ff2 0x1a1c0938afa82a3))) (q (q (w 0x2a8c51b840f0f8e 0x2943fc88071006 0x2014265880d0b3e 0x41a111c809029e) (w 0x132c40688090946 0x53c40282230072 0xcdc22f869e820f 0xcec317826d15e2)) (q (w 0x1e743d6830d0cd6 0x190c2c787bf147e 0x1fdc3f680390aba 0x88e406880507a6) (w 0x88c34381271891 0x201c0a781070fea 0x132c4018aa3014a 0xf0469d42238946)))) (q (q (q (w 0x1ff43e085e70aba 0x1a2434788750072 0x1fe42648807100a 0x13140838acf029e) (w 0x132c05282231006 0x41e3448038814b 0x1faa111c80d0c86 0x1a7c1a1812b8256)) (q (w 0x154c05288030a06 0x88c052858f0f5a 0xa4634280388447 0x140c34f833d0255) (w 0x1eb42a980a51006 0x88c3fa80a50b1e 0x35fc223880e8257 0x1a1c09342238aa2))) (q (q (w 0x190c01c8223064b 0x203405288030256 0x88e05285528257 0x88c431832518a9) (w 0x4ae09580a51006 0x30d2111c9c7024d 0x126c23682231b16 0x2942ab42238aa2)) (q (w 0x25ec07e87f2864b 0xe962d88cc88743 0xe9440383a10251 0x1fac24e849b06f6) (w 0x2034624852508da 0x2b3c1fe80a50ff2 0x4a601c83251006 0x200c0948c530aa5))))))) (q (q (q (q (q (q (w 0x1ff2094c0a50256 0x200c19281291556 0x1a1c1d287fc8253 0xdec34287f9100e) (w 0x2b3c09484470936 0x294401832507fa 0x4ae4ae87a28253 0x1f1c192c2b51be1)) (q (w 0x4ac12382511a0e 0x2024052868d100e 0xad40b5412b8252 0x4ae09587f08743) (w 0x14a21e7ce7b155d 0x1a143fc88070782 0x1ff43fa81291012 0xcd455680390fd6))) (q (q (w 0x4740a381310fd6 0x4ac3fa87f302da 0xe84094ce5b1a4e 0x4a415a816e8257) (w 0x127406087ee8743 0xad409583a1040e 0x1f1a094c0a50252 0x119c631412b84a2)) (q (w 0xcdc6058c5a840f 0xf7e2ae86fe8743 0x27ba1f1c3cf024d 0x39a418c43e787ce) (w 0x1c0c35f83f199a6 0x4bc0c9441384de 0x4bc3f7443f8262 0x15146aa83f48887)))) (q (q (q (w 0xe1455e84910956 0x111e4c087490e76 0x111a228c4ef0a8d 0x5bc3f780d5002e) (w 0x37b453f807f025e 0x1ffc69b88010fda 0xc92223c7f101ca 0x1fec192c7f11bda)) (q (w 0x111e69b80e5088e 0x117e07283251a6d 0x256a236c1011655 0x5bc3f780351a3a) (w 0x29fc03f8133025e 0x10dc01c837b0fe2 0x150c02484f488f3 0xf0e1e183f507f6))) (q (q (w 0xffc2a28c3f1961 0x201a24dc3f5080a 0xf0c24d83c10d0a 0x1d243a8846d08f2) (w 0x20043f689810e76 0x201407287ff1a6e 0x1fec21b8039088e 0x374c42b43c388be)) (q (w 0x29fc3f844479e82 0x5bc4ba87fa88bf 0x25843a48541064a 0x4bc3f7807b1302) (w 0xf0c22f811d0262 0x3943ff8d37088e 0x4d422f43258ff2 0x39469b83250ffa))))) (q (q (q (q (w 0x202406d88988787 0x1ff425a88fe888f 0x117e2478491086e 0x11b62928acf1de1) (w 0x4ea016c02d0081 0x11e625184cb17f2 0x126e4978d7b11fd 0x174c4338693147d)) (q (w 0x13261e087c10ef6 0xe2437c8b730749 0x77c0fb8cf90dda 0xe263df876b0782) (w 0x140c48683fd18e1 0x12c6c08b250936 0x10d44778389009e 0x17bc264843d086e))) (q (q (w 0x174c49985e70bda 0x77c3a8877b07be 0x23fc1e089810f82 0x1a34497868f0aba) (w 0x232449486890072 0xe2646e8311123e 0x126c1fd839d17d9 0x247c46480010096)) (q (w 0x647f83c10b92 0x10240388c930fd1 0x1be41c083a507f6 0x40fb8cf90dda) (w 0x232437f85ed1266 0x85c4c0873b123e 0x1dec70583c10ba6 0x37f2025c8ff0f82)))) (q (q (q (w 0x1a7c7138347068a 0xff424d439d865e 0x2a6430e8afd09d7 0x32ac34e89330bce) (w 0x17242c787ad1242 0x1be41c083fa89db 0x7dc67c86ed00ea 0x13b434c82710002)) (q (w 0x144448684250fd2 0x247c4648e270a12 0x23bc4c0873b1242 0x37f410788ff0782) (w 0x13aa000c57d19a2 0x2a6464a861d00e2 0x30c452789330bce 0x1eb44908dfd0002))) (q (q (w 0x666885c90b1e 0x13340a7817f0f49 0x243430e8223048e 0xfec56683fd06f6) (w 0xb120a7c9210936 0x91452981b105ca 0x1fa40a7807100ea 0x17a42f789331522)) (q (w 0x23fc1e085c90bce 0x1d6023889d051e 0x389c0b080531951 0x1d5403a8a4f0a06) (w 0x413d8281054e 0x1894315839d065a 0x158466883930096 0x188c46e83110b92)))))) (q (q (q (q (q (w 0x1c0c38d89810e76 0x10f42c787ad0d46 0x23fc21b88ef086a 0x38da000c3890afa) (w 0x103c57c404b8106 0x23fc24d827107fa 0x7c411b868f125e 0x1fa434688dd00e2)) (q (w 0x35e4713407580fe 0x1034499890d0626 0x126c43383fd081e 0xe434788ff0002) (w 0x1c403a83890d12 0x2374025892f1242 0x603f87e90d1a 0x3222025c2150071))) (q (q (w 0xd1406581591ab6 0x2f9203ac1a9026e 0x1eb45f1413789ba 0x53e2c78a6512c2) (w 0x56611683910ecd 0x101c309835712d5 0x7de2c787830b52 0xbc417a8bff0cc9)) (q (w 0x83e39487a106b2 0x33a10ac0db0785 0xfac73a806d001e 0x190c51f42239822) (w 0x293a189c437054f 0xfda1a2c5110be2 0xb8468f438197e2 0x38321c8c1d704de)))) (q (q (q (w 0x113401c439d84ae 0x9fe13f8038880f 0xe221ac6550071 0x158c01c443d8c7e) (w 0x126e3118564889b 0x1582275c6230cb5 0x18e401c44ed8c46 0x114e311845289df)) (q (w 0x1a4222bc62308ad 0x194c01c44f98c46 0xa1e14380388a53 0xe229fc62315a1) (w 0x254c01c45459752 0x15865d780388a8f 0x26aa2b1c62318a5 0x188c63045658c46))) (q (q (w 0x16f63118c4c8b23 0x31ba2e0c6230e61 0x188c43d45cd8c46 0x175e3118dc48ba3) (w 0x385a2f2cb750071 0x188c146461f8c46 0x18ae3118ac4851b 0x36d231cc6231ae5)) (q (w 0x188c1e8463f8c46 0x14b6311852c87a3 0x1162329c623168d 0x188c27d44598c46) (w 0x195632b803889f7 0xe2093c1270071 0x188c42f4657951e 0x19963118c648cb7))))) (q (q (q (q (w 0x306a09fc623027d 0x188c06946858c46 0x1a1e3118e2081a7 0xe226bc4d70071) (w 0x188c65742218442 0xa1614280388d13 0x351229bc5370071 0x188c23946918c46)) (q (w 0x1a4e31188e288e7 0xca360c6231b8d 0x188c07740338c46 0x1916322803881df) (w 0xe2376caf50071 0x188c43b46378c6e 0x1c966f080388df3 0xe2398c6231319))) (q (q (w 0x3bd401c4045808a 0xf3e1e780388e6f 0xf9a1f1c3e30071 0x56401c43e78c46) (w 0xe6364803882b3 0x22c2311cd871dc9 0x250c76446c9930a 0x161c60489068f03)) (q (w 0xe143b6890912d2 0x34a401e87c11456 0x24140d882391bd2 0x158416d83d10186) (w 0x1f6c4818cbf1452 0x213407988cf00e2 0x318a2c3c0830102 0x348c0b5479b866a)))) (q (q (q (w 0x318a3d2c0f30016 0x1e9416f87af866e 0x1fc2c3830101ca 0x1ae43df4395872a) (w 0x1e962ae8e0a8b0f 0x18ea3d8ce671b5d 0x1ee408e863b8a26 0x1a343af884113e6)) (q (w 0x1ee60a0814514be 0x2c942818bb71099 0x4123f3c3c11b02 0x2342ab80d50946) (w 0x21341bd835f198e 0x2b341fd817f07fa 0x21040388d3907ee 0x330452f87c50fde))) (q (q (w 0x297c3e287ef05ce 0xb940d982c4811b 0x18a40ef8c6719f2 0x1a7c2f786490c4a) (w 0x48c08f86a110ce 0x23439683430a26 0x1c3c3dc83110fce 0x1eb436387110e42)) (q (w 0x26043a8873b0b1e 0x21041e087bf0d72 0x1a3c424408d94be 0x2360838a5f011a) (w 0x297c046868d0ebd 0x4161748b2c811b 0x20da046ca390119 0x23451c811f9a7e))))))))) (q (q (q (q (q (q (q (q (w 0x2363dc86e114be 0x144c19e85cf0639 0x9540084123824a 0x1af43d541b384b2) (w 0x240408c9a84ab 0x173e1fe854a84b3 0x34da312c13113e9 0xf8c54946bd8252)) (q (w 0x14e404d826f1ad6 0x47453682470086 0x15402e8b8d1ac6 0x208403f8f3f14fe) (w 0xb9c0c188250e5a 0x14ec35e81751476 0x3ec07680f5011a 0x5fc411801487c7))) (q (q (w 0x3ec1f18ded056a 0x32dc3f743e381ea 0x2fac0bf884d04c6 0x3e1c429819f033a) (w 0x1fc3e1843f1a72 0x34e229cc0830102 0x133424e80c10f12 0x14e46768a3b0252)) (q (w 0x5bc03f80810106 0x1d821f1c3e302d6 0x26b42a482471bee 0x15262c38cd28a73) (w 0x1af669e89f50321 0x27d406a85870591 0x6c460f8247171a 0x3b42a4853a8d8f)))) (q (q (q (w 0x234363816f1bda 0x20454a81b10102 0x1b1e2338c1e8a93 0x161c16581b11529) (w 0x1fbc3fa808104de 0x3d406a839305ce 0x260a2c3c08d01da 0x152441d870f84de)) (q (w 0x3d406a83930b0e 0x120c40a4549811a 0x51c0988587911a 0x1e2613888888e43) (w 0x3ab237cc1c70df1 0x235c3d5c7c10aba 0x39942ea47b991aa 0x1f163e0877b04e2))) (q (q (w 0x1f9e106896f0411 0x1fc647884ad11fd 0x1fee0f885e70f89 0x27e419b86270d39) (w 0x1eb43bd85d51ad2 0x1fec347858f0f82 0x1ee42ef81f10bce 0x1fee2f381f10bbe)) (q (w 0x128c342c68516b5 0x2d94483865f173e 0x19b22b4c8f90ad2 0x336c578812905ee) (w 0x14341a0833f120e 0x2f4c34e850902ce 0x15e42b4892f0c86 0x248c42c88c30bce))))) (q (q (q (q (w 0x1eb43df894d11f2 0x2c7a2b4c68f0b1e 0x336c09485510946 0x2f4c2848167120e) (w 0x202e34788f90c86 0x128c5cf84d10cbd 0x24bc5b289070d0a 0x15e42b488971016)) (q (w 0x17f42ff83290bce 0xdb43fd868f11f2 0x29141f483d306e6 0x19f21f4c5df044e) (w 0x293c4978641060a 0x36c4483861b095a 0x23a438f84a316d2 0x1a3c52288f907d2))) (q (q (w 0x7c43dc82270af2 0x177c3fd89230bce 0x23e42d28c4e860b 0x14041b9845687d3) (w 0x89c2ef85ff148a 0xf41f4805d001e 0x89c106805d0412 0xfa62ef89810e92)) (q (w 0x27e41378e95112d 0x89c106805d0412 0x248c18283e9115e 0x1842f381f10f72) (w 0x1be2030c5df0ff6 0x582104c1c7132e 0x8d436c40cb8196 0x21e42c9416199ce)))) (q (q (q (w 0x228413888a4846b 0x34641f2867084e3 0x2cc0b8823b0002 0xc2c23382b7016e) (w 0xcac1918d670652 0x344411d8d188167 0x1efc4a680b3011a 0x8240b083730936)) (q (w 0x359c0c9859d0652 0x8d42db886f0c2a 0x17f403084ed0416 0x177c3dd820d148a) (w 0x89c3f34061844e 0x1862ef8061020e 0x14da059c789112d 0x209a0c9c4d703c2))) (q (q (w 0x22b2104c82912d2 0x20ba105c8af12d2 0x372a106c90d19e2 0x108430742278b3e) (w 0x60c19242358c22 0xc16540884c856f 0xc2e4538d2f1331 0x22c44538ae31141)) (q (w 0xc9641180188647 0x202444c82e70e1d 0xf9603f80188653 0x3ad46e18da116c5) (w 0x227423389b687d3 0x126e0928bda8843 0x223a0bbc17715b9 0x26dc56e8467099a)))))) (q (q (q (q (q (w 0x135e44e88150946 0x2b722b4c08d0031 0x169640a84a302fa 0x1334094817509ad) (w 0x20542d2888f0996 0x1696571889889af 0x20da2efc519062d 0x1f3c6e18d051e7e)) (q (w 0x22220bdc17b0fe6 0x2fbc44445fd86fa 0x2a942908aa88bff 0x17f421d460f9126) (w 0xc7441b81f5002e 0x140408e87210286 0x225c21788351122 0x183c40a8885067a))) (q (q (w 0xf4c290868b0d1e 0x163c3d68893154a 0x123435186bf0ea2 0x26043a48bf9111a) (w 0x135c09d84a31492 0x5dc0bd8adc802f 0x2fe44468017111e 0x26043a488150946)) (q (w 0x20da00bc4d70276 0x5ac02b81431b0a 0x2d345ed417782de 0x5dc446851302f7) (w 0x4ec40a801701aa 0x392c44c401789ae 0x1a74281851b185e 0x13541a182f10e1a)))) (q (q (q (w 0x224c443883508ce 0x19ac0ed87ad102a 0x4ec717858f0f3a 0x5c44e89b709ae) (w 0x1a3c44641778946 0x177c02d8bdb110a 0x20542518add0a32 0x135c09d858f0f5a)) (q (w 0x223a00bc017113a 0xdaa00bc01702ee 0x191c36284f10a1a 0x1e1401180a901c2) (w 0x224421b8bf91832 0x4ec0818887106a 0x1d2458a83d3099a 0x1efc18689810ea2))) (q (q (w 0x19ac2d4896d1112 0x128c2c7879d1c5e 0x224c00b8cb71132 0x115a02dc4dd113a) (w 0x4d4280815b016e 0xf841f5805b111a 0x2c5426a8c851af2 0x5c44984cd09b6)) (q (w 0xde41f58bba80b7 0x40465d8cb4816f 0x2dc1b984c508ee 0x2b942aa816d02d6) (w 0x1b2070c1350a46 0x5a41178053011e 0x2f7a029c15b02ba 0x35c029811d0bfe))))) (q (q (q (q (w 0x122c246802301aa 0x260421b87490ea2 0x116c26284770276 0x128c41a889106e6) (w 0x16c070888d0fe6 0x8e00b85551126 0x4ec029caff17f1 0x5ba036c0d501f6)) (q (w 0xa6c036808f9b0a 0x224c02d80e1111a 0x8c05b84a3002e 0x5c4498ae50aaa) (w 0x3bc4210402380b6 0x224c02d8023127e 0x127a011c0170946 0x3b4449893f0756))) (q (q (w 0x1b66e1829a80b7 0x4240adcdf110d1 0x5de12383588213 0xfbc2c780a10e22) (w 0x24fc086810f0222 0x28616f88931dca 0x91c086cbbf06b1 0x44640a834305be)) (q (w 0x1dc04c805518ed 0x35347728e9b1b42 0x1fcc44986230142 0x5e43e7834302ea) (w 0x44440a817d111e 0x1f3c0ba87f30212 0xee2050c81502f2 0x29ca084c37308f6)))) (q (q (q (w 0x9c6d0816d00ba 0x3b945c98109012e 0x284449817d111e 0x1fcc0bc87cf007e) (w 0x56a04bc81502ea 0x188c04b8d4d0216 0x5e43e7817d111e 0x20540ba87f31126)) (q (w 0x20dc6758112812f 0x1fcc03b807b1b42 0x20540bc87cf02ea 0x35aa084c0970142) (w 0x26a085c93f0236 0x25c084810b07de 0x1fcc3e78ee50142 0x5f40ba8179111e))) (q (q (w 0x5b204bc893102a 0x1b663a809700da 0x1e8c050c291112d 0x226401183fd04a2) (w 0x223c65b85530aaa 0x1f3c04b8893030a 0x37b4434410980da 0xed408a8da10217)) (q (w 0x223c64284db1346 0x1f3c04b8893030a 0x21a2036c10900da 0x1b406488371a06) (w 0x1b604b810b012e 0x2932064c8931af1 0x317c14880b31896 0x25ac4af873b0b56))))))) (q (q (q (q (q (q (w 0x38444681f71302 0x1b4443883508ce 0x22241fe80230946 0xfcc44e84291132) (w 0x322059c0971126 0x2ce04b80b315ca 0x24c1148ca90691 0x30342aa8477012a)) (q (w 0x24e04b88930166 0x263c04ac1071109 0x1a843d488988167 0x2cc12383551282) (w 0x221c41a889108ce 0x1c443d6889d00da 0xe6c1db84d90b1e 0x24c2818c85127e))) (q (q (w 0x24e01180971126 0x24c084c17f0f9d 0x2542049c06d0fe6 0x3b14084410b8b22) (w 0x1fcc04b88930213 0x223a049c09300da 0x1b43f980930306 0x1b40c187f28127)) (q (w 0x223c01181088223 0x1fcc04b88930222 0x444447410980da 0x163c38880b28223) (w 0x5fc3e783f308ce 0x1fcc04b8893048e 0x456088810900da 0x250208dc2251de5)))) (q (q (q (w 0x22642d4820f0a22 0x192c05983550236 0x257c38887830f5a 0x2274233896b0b1e) (w 0x1f3c21283f31b22 0x221c41a889102fe 0x1b43f980971126 0x4440848093051e)) (q (w 0x4241188115111a 0x1e7423387a680db 0x2eac37f40938b1e 0x8c44464097874a) (w 0x24c1488897012e 0x8c44987c10ef6 0xec421488891132 0xfcc7638d9107fa))) (q (q (w 0x25e4498ec5084a 0x2c1c1fd8c2709e9 0x10c421c80d501b2 0x22446218385157a) (w 0x1d2439d87f3106a 0x2ce44a89810ea2 0x2cc0e6872b1131 0x225c09d8d911112)) (q (w 0xe6c291888d0522 0x25c2aa850309ca 0x10941f98ec50046 0x8c04a88931d8e) (w 0xa4204ac8931d8a 0x354c09d40978046 0x35e444c8e130776 0xfec1fe840f0aaa))))) (q (q (q (q (w 0xf044c0873b149a 0x224c4468097112e 0x38444480950f9e 0x3b5414d40b39126) (w 0x5b46f58ca9012e 0x2cc038886902de 0x32a45ea8884812f 0x221c41a889100e2)) (q (w 0x22641cd8503113a 0x154c6428525159e 0x191a059c5571126 0x35542a3848d01ae) (w 0x36441c38a2b0126 0x221c41a88910276 0xfe41fb87490fe6 0x49a049c9810e76))) (q (q (w 0x1cec52680930b7a 0xff404a87cf1302 0x22341d9839b0756 0x149456788990a46) (w 0x224c2a98c851112 0x2252049c0b30aae 0x22245268a2b0a8e 0x35e60788368167)) (q (w 0x1c44348d031bda 0x1e14056864681b3 0x2cc1c3843717b6 0x3641fb83f91456) (w 0x1cec186805b0276 0x22244c087bf0126 0xe6c1d9888d1132 0x14941fe83ab159e)))) (q (q (q (w 0x155c2818c850a46 0x221c41a88910aa6 0x227404a87cf1126 0x1cec1488a4c80b7) (w 0x364118888d1302 0x25c26d80c907fa 0x16e02d80230127 0x225c61882890f59)) (q (w 0x223428183fd0522 0x11b444c88890462 0x32141d986790c82 0x24c4498ef10aa6) (w 0x8c085409380b6 0x224c02d8ef10126 0x16742d98b5480b7 0x25629181268127))) (q (q (w 0x6204bc0310631 0x4c40b540ad9d16 0x32663d80188167 0x229a06cc8730031) (w 0x355a084c81702fa 0x62085cced0192 0x10dc65641119a06 0x46e10688fe822b)) (q (w 0x56e40d879b1141 0x2cd20e6c247183d 0x152a0edc1a303f6 0x3a6a106c719136a) (w 0x7ae23d811703d6 0x6ee16381bb0589 0x62114c4ad1571 0x1f0c182422f9bda)))))) (q (q (q (q (q (w 0x5d44124289845e 0x5e4769428f9006 0x1b8400c43059cee 0x1fa40bc882e86b3) (w 0x45c23d852e86d7 0xdac26e855315b2 0x24408b43b199da 0xab46918ebb09ba)) (q (w 0xba41d88dc31c6e 0x5ac0a4813305be 0x1b41fe89628123 0xab6011888f0946) (w 0xe145c5868b1aa1 0x1dac44883b1912a 0x1014205813b0f7e 0x223c251806d12c6))) (q (q (w 0xb7c60f43b78046 0xedc5888eb9048e 0x1984156837908ea 0x2e7c4468893098e) (w 0x1c743b9840b1132 0x221c4488889080a 0x258c4cc83d90a2a 0x8c44784a300da)) (q (w 0xec42138868855b 0x1f3c38e8773055a 0x102c20684051132 0x2e7c28a888d1112) (w 0x26641ec88871122 0x223c251806d12c6 0x19843df876b0046 0xab644984c70276)))) (q (q (q (w 0xec62198469147d 0x128c0118b9f111d 0x1f3a1dbc88d00da 0x258c444840d07d2) (w 0x1b42518023111e 0x3d1c08f43b9802e 0x1a9c0b58485092a 0x4d41dc84e30f86)) (q (w 0x128c4cc82ad0a06 0x8c447801700da 0x297c43442ad876e 0x37b43e1811e876f) (w 0x47e4348017076e 0x37b46818c8b01ad 0x128c08f84e112c6 0x8c447801700da))) (q (q (w 0x21a4156837306da 0x7c465c82c4802f 0x1ae4538831f06a6 0x9bc4e187070f7e) (w 0x35e23584528047 0x2040418f871099 0x22242d2888e823f 0xbb44db42ad80da)) (q (w 0xede06d805311fe 0x223c45380db1ca1 0xf4e18687be8773 0x345a1ecc26f07e1) (w 0xf86005800d0392 0x6821f4c97d09d9 0x61442643ef81d2 0x2f141bc43f1802a))))) (q (q (q (q (w 0x338c3ed43f789be 0x2dec15787668843 0xabe12d82571c82 0x2c8a212c9c91219) (w 0x357c17f82fb1ca6 0x1d7c1e088408867 0x5044f9843997be 0xd6a229c4fd023a)) (q (w 0x1a34276445785d2 0x64222dc0831a32 0x1a34229832d0502 0x4ec11d80810106) (w 0x14c6964475838e 0x31406a80e30592 0x24c25180d70322 0x1ae45168cc50cfa))) (q (q (w 0x6c422987bf0f82 0xa9434782b10276 0x1172049c2ab0566 0x25343de851313d6) (w 0x5e422b40c58f7e 0x3144f5894a81af 0x4ec3df894d0c86 0x20dc06b872c818b)) (q (w 0x1a8c062871b1a72 0x1a3c34680930002 0x387c23a832f082a 0x6fc0e382391abe) (w 0x20c040807f08b6 0x5b40a281a08107 0x1b40488d1101d2 0xc440868a0f08ce)))) (q (q (q (w 0x36dc27685928123 0x3b62049c3ed037e 0x39740a8810d0e2e 0x37f45f384e70d1a) (w 0x114c0b640938126 0x90c68381c9018b 0x4ec0498091048e 0x31409d40918d1a)) (q (w 0x24e6ac81c90d1a 0x166a06bcd1107dd 0x36ac0dfca4906f6 0x1a34276813b01ae) (w 0x352206bc2450402 0x117c1bd85950c2e 0x275c0df84a30d1e 0x3120dfc13b0f7e))) (q (q (w 0x4ec06b81bf01d2 0x90c0d2868d09da 0x5bc06a82450402 0x32a441240938126) (w 0x329206bcbe70686 0x24404980d71b6e 0x246041868d09da 0x166c13180371be1)) (q (w 0x36341218ce71a32 0x2d74369403789da 0x3564062409397fa 0x1a3409d80370392) (w 0xca01bc0830122 0x20c01b81c707d2 0x51c41d40378032 0x1a5c65640838286)))))))) (q (q (q (q (q (q (w 0x9bc21b8aad17b6 0x35e5e88a84818b 0x23d2013c02702ad 0xb8c7b4415780a6) (w 0x25b471884a70962 0x167c45f884f0ad6 0x28b44e189e5129a 0x1efc3b582eb0f82)) (q (w 0x6fe2f487aa834b 0x234a0e4ceb51399 0x39e42ae84370992 0x2344cf89150d5e) (w 0x6ac0d381ad0d1a 0x15d408388f50aee 0x8e616f8e3a8403 0x1202100c2010031))) (q (q (w 0x5bc6e98e7700f6 0x318c06a828f02fe 0xddc1ba837102ae 0x200c0d581ad034e) (w 0x374c0e48e7680f7 0xdc40d6828f02fe 0xddc1ba81ab034e 0x1ec35741579006)) (q (w 0x2ef40d381ad0356 0xb7c74284a30af6 0x3d040ca407b944e 0x33c111843d00ca) (w 0x6b46e9855508aa 0xddc0d5857b0aea 0x1d344f2812280cb 0x2c2c38887130e0a)))) (q (q (q (w 0x24620e4c825051e 0x140c2a78a1d01ae 0xa4448a81c900ca 0x289c16f807b0692) (w 0x23d42bd8bbd1d0a 0x6ac10088ab066e 0x2cc41d24065835a 0x18641fe88d31abe)) (q (w 0x6ac35785790aee 0xf3203dc1a7035a 0x1c4410785550b52 0x270c2c78a2d13ca) (w 0x140c23485110c9a 0x246406b8cab0f82 0x15ac148891500f6 0xcdc47a88bf109e))) (q (q (w 0x9b46f1869c80f7 0x25344f287110a1a 0x270c2c787bd195a 0x10dc45f884f0f7e) (w 0x4346f68dce8393 0x3764214824704c2 0x374c0e489190c32 0x15dc30f89c1104a)) (q (w 0x1ec21b83370af2 0x80445580651242 0x69c0d681ab0d5e 0x18944c9406591ea) (w 0x43441282df1ba6 0x37c43ef825113c6 0x72607e83370032 0x376412382390219))))) (q (q (q (q (w 0x22ac19b81c91232 0x19610080650393 0x6b416f8a2709cd 0x3a12100c1ab034e) (w 0x22aa111cb4909ba 0x88c490807b020e 0x3004728407b80ca 0x1c0c1008337155a)) (q (w 0x8e603288930d46 0x24544db8d6515bd 0x8e4455868d0c3e 0x88c49089c30402) (w 0x1abc03d843700ca 0x23d40d381ad0356 0x8e611c88aa80f7 0x8e2130c4cd1845))) (q (q (w 0x90211cc07b0ad2 0x1fc53f8a81087e 0xcdc08682470032 0x19410081071156) (w 0x462120c23900f6 0x133407683dd005a 0x2462016c1a706e2 0x5fc60f871704a2)) (q (w 0x9043ef802d1006 0x6b40d383090402 0xb603d80650446 0x1a8c38d82011615) (w 0x466016882500ca 0x1334076865701a1 0x8e40168119051e 0x69c184837700f6)))) (q (q (q (w 0xb60328223035a 0xba4032c7af1155 0x1ee2b489571242 0x724068c68f0059) (w 0x19203dc07b1126 0xb434782b90402 0x333c7048a1a80cb 0x1c5c75089190362)) (q (w 0x1efc50782df0ed6 0x15d44cf8e7918c6 0xcdc03288930aee 0x6ac03d86af1156) (w 0x6406881a7035a 0x1ee08e8a7e80cb 0x19601680650461 0x154c57884a30cd5))) (q (q (w 0x140c1d483b104da 0x187c386833b0c5e 0xcdc0ab85b91242 0x141448a88ab0aba) (w 0x15dc345868f0462 0x19401688bf109e 0x1de43df830d129a 0x6ac35789c313ca)) (q (w 0xc12068c1a7035a 0x154c2ab85230852 0x26dc0d284a31232 0x6ac0d381ad0c86) (w 0x24841188065005a 0x34444982010446 0x6b40d586af005a 0x24445540d1834e)))))) (q (q (q (w 0x164c11881b119a6 0x267c44982010446 0x15dc2ba80d11222 0x1efc35c802d0356) (w 0x224c1f18064805b 0x2340e44065805a 0xb600c802d00ca 0xdc430c8c911bb1)) (q (w 0xb42bc857706ea 0x3fc36040658032 0x3a7208cc5cb01a3 0x15ac2f4829d1652) (w 0xb448188bf109e 0x55e0328919049e 0x23d40ab868b1229 0x240c6f98c5d0a12))) (q (w 0x19448c88ab005a 0x142403d814e82af 0xcdc03f86a711ea 0x61473b817d104a) (w 0x163c388878302ae 0xb44818e791156 0x640d681ab034e 0xf7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1116995523670302840),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,119309226369078),(12,174),(13,9150639005135377670199),(17,52895744001403356337938458),(19,4564077014091612789087757596278927),(21,109962371203209),(22,1876193),(23,131953946189936),(24,1116994970222682139),(25,8523413693229625106547),(27,1040449174217523315),(28,1121515066619011186),(29,891813343278465159),(30,14362820694),(34,72846304054465343981478002),(37,1035946121862733938),(38,827043686533867342118183862342),(41,517963990832963606),(44,96768768655499),(45,123707273224246),(47,13624287371),(48,1941675),(49,7453281838030795161739),(50,1974501),(51,1121499123834839191),(53,111829881547431942942285874),(54,12214255649),(55,62871669594184056575180936),(57,454635022720153215127120197213664087130129),(58,6899897521421455327370),(60,72544219934816898037104779),(61,126459206647923),(62,1040428282691068039),(65,986390583378493498),(66,9150620989089882620001),(70,14429937839),(71,1228935),(72,614088082847680097930114859123),(73,9187564043226314358899),(74,1013431426622922866),(75,777501304934764180010028122139),(79,14362001441),(80,100063209406518),(82,1013429227599626264),(86,16174629009),(89,10537320587),(91,564567156656573059495279935640),(95,1035928528602734689),(97,116010826260627),(98,4243161012352003268634),(100,16174489745),(101,66497856869814173953056908),(102,8117414168678488023180),(104,7932937721842857205875),(105,296761785104262134830914751935056557793395),(107,62129588371516),(108,16174653579),(112,68917073739274659877331096),(114,123155504037921),(119,6863013050369298194547),(123,972895731307700371),(128,963870386017198219),(130,4464630030376085225501),(131,1532018),(132,1008908581581832225),(133,132506184810529),(134,4026990640),(136,1253511),(138,522480784801194034),(140,5030631862445638813233890301206625),(141,856729468851422472749632340027),(143,1008902533597487137),(145,114860719424477891580616733),(147,121510666362994),(148,123709487775768),(149,684626315781218328),(155,9187505493132153397393),(156,557137400505433956080138977418),(157,14362787926),(158,1441278886632972320),(159,9187564043223495450739),(168,544998784414605372),(169,50031738830877),(170,1117015862554853409),(172,616566985868173859837609050226),(173,837755297832828960),(175,66524480462880),(176,75264524655623515695079595),(178,131956428898385),(179,1053928081825964123),(187,175933739204664),(189,675603172198932567),(192,436897547668365329),(198,8043483056850581782560),(200,91819019944070),(201,75264524655616365983866994),(202,98416089710726),(203,124804368777350),(205,14905419600110310195234),(206,92918531571846),(207,95117554827398),(208,99515601338502),(215,194621209362531),(217,8412526042863006523531),(220,1324087979945549830),(221,93702598165047054264844328),(223,517976086736068650),(224,1121499123834757255),(225,522476934429868064),(229,1053965467771551777),(230,11878727712),(231,1035927981128999046),(233,846853145309220565352855535686),(236,123617129618051872816644128),(237,8486344547104082747565),(238,1121528813870080169),(239,58830449360938),(240,15705358563),(241,986406528176316550),(244,1121520016770629777),(245,547234787217611050929297162374),(246,9150666051479267647654),(247,128103306305670),(251,4464621020979418177569),(252,1342130966025822218),(257,12415631392),(259,1116992773347049504),(260,70730646652354481600380956),(261,70730646787462470421659686),(262,1445708812874547232),(263,34714767659307010466392936045613331872692371357730),(265,30225396254380090508771338),(266,8264825939997686505495),(269,25942769225122153660669548427196984680334556897306),(272,616566985978867816384903127154),(274,8892357587952934977693),(275,108203325485551235583762470),(276,4464621029226963460152),(278,1121528813870252205),(279,1286283),(280,1794162),(281,824254950284402785),(282,61146921975065661993044060364001869858),(297,277328793864097631546246447120),(298,3394610782212584783901),(300,1058472368484507787),(304,123709488251033),(312,8043618145048864440362),(314,11289668611578937106450),(315,282280554095039643588122443794),(316,896275155826376783),(318,968375087236817043),(319,100617462112370),(321,8855446079355061403737),(322,9187564043226246914162),(323,100617327632498),(324,1008924524568256608),(325,56826413423925238221193362),(326,74053569468954403721560179),(328,1925234),(329,1116978477213294620),(330,702645112874147868),(333,819741454247182390),(334,1012669108237898796818969673760),(335,63140763971218915807341201539184787522),(336,126034796609696959604080660),(337,8523229028602338467990),(339,66528171802706),(340,8633913992795529773222),(342,1080987068085764150),(343,75264524642111066874454191),(346,118207634554904),(347,1008889885925007393),(349,53332421509152),(351,1504253408134668358),(353,11409670193),(358,1116994974383554617),(364,828762947891413043),(386,6641602578040793202721),(389,67707889516590669651984416),(390,3449203),(391,1116993322700849286),(393,544998783407841367),(394,8892357587952801079500),(395,544998783004925981),(399,517946396431958042),(401,8855446063957603205152),(402,118208037265542),(403,1117010915222438008),(404,72542264476330953554747414),(412,19940712114008344720112716849116217378),(413,1711431637256331309),(418,63779258458189),(421,12685099164),(422,53330005327897),(428,1261707),(436,127005338452103),(437,1116978479159509025),(448,454633859402235799525011484646539853447182),(449,129361814882669232803545114),(452,136354878414968),(454,118207567044679),(456,6368961373795883989433495803322417),(457,1040455773166362759),(458,9187487455640946892896),(462,1085496714558021798),(464,114859759901112006355673120),(466,481935193277063238),(468,1630361895557636173),(470,74961665925842512922214550),(471,9187577553474769576146),(472,517967839459205205),(475,74961444114485487694438425),(476,6288101630491383426676629151612953),(477,1085496168560730313),(481,123155503128600),(484,1085492869623144601),(485,85772108693537),(487,68917073748282960858718322),(488,6863017558368448749683),(489,371),(490,1630361895557537869),(492,6369444191570174390306302847287351),(495,109412029935226482185691215),(496,72846304054463144421294215),(497,118209244487713),(498,1187983),(499,9187559534127987425395),(504,8264798949741574537249),(505,1121521666641600657),(506,1504246261309063238),(507,4888632711695239254635956904984752),(508,1504246261309030414),(509,1504245711217672206),(512,1121528813669064923),(515,120410953375858),(521,1072109273214080734491128037431),(522,68915745429563624255717533),(528,8264825971336050040848),(530,1117015867520909405),(531,1085494517279613073),(537,9187518997881440100524),(538,136905640812658),(540,7018293122932747845498288541982746),(541,2332724718724998253256490438705158),(542,1099002567986659442),(543,94018781536390),(544,238056146165792),(545,5792975780659187466264),(547,8855256894083166822423),(549,1121521666642116753),(550,129208120270962),(551,1035948325248360595),(552,7140235153751439452691640003190854),(555,1441218405239021600),(556,69521278376613707965841523),(559,846825948315481241548315213846),(563,136351656902713),(566,9187564041576979865757),(569,75264524642111067210186867),(572,846826250805483333048840445974),(577,114860719424482289627127837),(578,14698127495),(580,136347294523470),(581,1540279456911474758),(582,1540279456911474710),(583,1540279456911376406),(584,1540278906820018198),(585,9187564043773251289260),(587,1711429987989159965),(589,4243165518152532975645),(605,1116979029653635192),(611,1121521666105204940),(627,9150404814659709632569),(628,123709555286161),(629,134704402956403),(630,15705333875),(631,15235178610),(632,1558296054712647754),(633,12765664863547799822362),(634,1558296054712582170),(635,1558295504352788506),(636,128657491705971),(637,8523413677836462268531),(638,347),(643,5756041752418271895585),(660,136905641074802),(661,8633783371911648034922),(662,103371643597288691664085014),(664,63778184716348),(665,106394622413788640529014816),(666,12987052816778052313120),(667,9187496482082192269426),(668,3549773284930045095102916887576602),(669,837755302798901281),(671,1121523865061326963),(674,9187564043226247241842),(676,69823804979436288843079735),(677,1585320401323032608),(678,1585320401054597152),(687,194620672491619),(688,101167351881842),(689,75264524642111067210317939),(690,1040433780785995891),(691,1062978720112394410),(692,1761467),(703,1441218408795824169),(707,7708172398803540684155615067988022),(709,9187577558973267247304),(710,3959816224),(711,413),(712,136903225057395),(715,11878752288),(716,75264155680200296123195561),(726,14020070494803673833564),(727,132506252345520),(728,335),(730,12765628834200420999194),(732,1121523865665069209),(733,12618117929805699014681),(735,1121528812863619241),(736,6863013045421294633075),(737,508965588275159088),(738,74962293200719305290121384),(739,9150666051479267508390),(741,9150666050926625734753),(742,134704403030131),(743,1585381974309830688),(744,1121523865396904051),(747,134705007009907),(752,203417369329699),(754,8671014676764995158130),(762,277331515939561726010775109666),(764,9187564045425672847533),(765,9187564032779745624237),(768,131957301805228),(770,1053921485226065969),(781,1053962166686457949),(785,1026944424796692625),(789,74961665939322519102947388),(792,1441218403963764753),(794,53332488618016),(795,9187564043225575850098),(796,916150591327488634579128811570),(797,481935193209544730),(798,53198934853679317580349574),(799,12618536779965616816195),(802,75264524642110517722882162),(808,13724918087124272185396),(809,7785363769252576936051),(810,8338887703498350567538),(811,118761685409906),(812,75264524642039040540368928),(813,75264487744115471537471603),(814,981870490875019297),(815,1053965468308422689),(818,837770147146031219),(819,4464548965585208705056),(825,9187523509180333392056),(831,1121523865060548665),(833,9187577554574884929689),(835,134704335847539),(836,916146359718113035512695078962),(840,7505085835300621971024521898885170),(841,1666451723256750181),(842,856725237389530740534217719834),(849,432),(850,14351864145614343323654),(851,14698127502),(852,14499438098204019736582),(853,85771571437601),(854,14315123789751604543522),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,1080992568462647392),(860,3449143),(861,118209782194321),(862,7932888173449453944978),(863,3547451),(864,6863013050369096867955),(865,1080983763846643793),(867,1116992773346951200),(868,1080966175620202557),(870,3318043),(872,2028481140682278259793357674094618),(873,1121528812863561843),(874,3318049),(875,14499591230488700059682),(877,14794739135668052885538),(878,14499591248083033849922),(879,3187043),(881,3186983),(883,3285287),(885,3186987),(886,986407080079573106),(888,36574286124867380379582496),(889,118209782169742),(891,68915671633582329186009230),(893,3383607),(897,3547447),(898,3383611),(899,3416379),(900,123314123386405015691821122),(901,123154966626337),(902,1711434386572542012),(903,517946396499173398),(906,13577348635934461648913),(909,3547457),(911,4243215057748501389391),(913,1035908187906162790),(914,100616455217266),(915,1080944184179867760),(916,15052993570294320398402),(917,1085496168560664777),(918,702641815480746012),(919,55497419007054343473973257905663180870),(920,69823878811473873017741427),(922,100953275899619970961244239),(923,8671010163816297185394),(924,409871001766641678),(925,3514703),(926,3187027),(927,960738189015586722443776229393),(928,277330306792439746886575341625),(929,12322888959833724805134),(930,284755528881373903497283764246),(931,579424854020289055635369484460),(932,3514711),(934,3383643),(935,3416411),(936,3514715),(938,1116972981198831736),(940,75264524642039040540377120),(941,13577312604388730871887),(942,34156102444237646553415709),(943,1053922586415644778),(945,122408203798455938494070850),(947,75264524642111064458494120),(948,1080966725309087856),(949,3449191),(950,3481959),(951,4464630029825859649565),(952,916177787583101432530488442964),(955,2974017),(956,3416427),(957,3481963),(958,100616790794378),(959,63140682836628136580608174587552268354),(960,911198830801367131686362013713),(962,1666398390298755122),(963,13651108582383788974135),(965,1008926723457204320),(966,981863889644036125),(967,981863890114265121),(971,297140974714950986839901093940),(972,2434171436923296868801944423374882),(973,32439351377949),(975,1080949678986199128),(976,15089945614031377539106),(977,62129588273200),(978,109412029908202684592807978),(981,517973337956999210),(983,3959881760),(984,7342826558471408634656740676034656),(986,9187564044875917402320),(988,8634112117639532363818),(989,1400971),(990,66528171753532),(991,420),(992,424),(993,14429692051),(994,69521277926230652866912298),(997,1121499123901980838),(998,72846193360509895997751472),(1003,12987052816778924843040),(1015,684627416971264024),(1016,9150593986729276547159),(1032,544999334170427496),(1033,15101263965),(1038,3948067152569081397327),(1048,13208413748962376736809),(1049,132498466873425),(1051,819735405792378934),(1053,837749804301860922),(1054,14161199251),(1056,80273610948686),(1058,14315123807345938333762),(1060,981864992377716826),(1062,1008886590141939808),(1064,1026919683100868776),(1069,1441184320109936669),(1073,69521647356570215791648968),(1075,481935743771099215),(1077,3579078226248215167008),(1086,11437526291493953937430),(1087,32040223802813787805122570),(1093,1441218405171724313),(1105,9150593984536695742522),(1125,2028471242300489109506482273075206),(1135,59487983428382150590640564383324520527),(1138,14698127510),(1139,53331682918429),(1180,100949475365906288218857546),(1181,196819561537603),(1182,196819561537571),(1185,9150621011627119288416),(1186,1085494515534741673),(1187,5387097863744825597977),(1188,833263249520951440),(1189,113648177610738079072419930),(1190,3449209),(1191,3088705),(1194,36574286124865180886564896),(1196,1080987066341130273),(1197,8633913992245169733770),(1198,15101263953),(1199,66528238829624),(1201,53332220182560),(1202,10336018579),(1203,284382826316084952122706882718765975769634922863804445),(1204,517972787932479526),(1205,66527433523256),(1206,544999334170386520),(1208,100615380738099),(1215,8855419025868775497821),(1216,428),(1217,30790016974870),(1220,124523824041332732282142752),(1221,1396182408629731366),(1223,175925820325936),(1224,129204361674891),(1225,828762948495360138),(1226,132506722082992),(1228,53332488683552),(1229,2629947),(1230,1121528814205984944),(1231,1044962122311065775),(1232,1121523864993988761),(1234,3121505),(1235,14429659278),(1236,14429667481),(1239,963850593868234838),(1240,12765583798203610259485),(1241,819735406127923254),(1242,3514721),(1243,66528171720760),(1244,3579078221850168655904),(1245,3481935),(1246,132506252411081),(1249,416),(1250,837755852756664378),(1253,36574286205931623916429337),(1255,14020646993487718981692),(1256,827014676889565655717609332750),(1257,684613669787197518),(1258,4243016880121228558358),(1259,3449175),(1260,8296332496021207130562548075782162),(1261,1585320401255989280),(1262,62126433763345),(1263,1040432131183337622),(1264,9150593984536427307062),(1265,32438814482449),(1266,3416445),(1267,136904298651801),(1269,12550611091),(1270,12322888955985366491143),(1272,824241204979908742),(1273,102814740168794),(1274,96217603424395),(1275,199027308986435),(1276,3959832618),(1277,14698602643),(1278,3383631),(1279,34155733468823776454246414),(1280,6774919088359793276237139554197518),(1281,1085494517078286505),(1282,8597218666330316988586),(1283,1044962120432017583),(1284,1040432130981970062),(1285,8486484121853924925523),(1286,15503646887),(1287,4026925088),(1288,136905572950073),(1289,1035930179346415677),(1291,13577312603838975057999),(1292,128653330300989),(1293,13208413754460270542886),(1295,8634112177563386011744),(1298,7895909108658951815200),(1301,4169428079254035374094),(1302,3481969),(1303,1085468127255666827),(1304,123159933321309),(1305,131957301846188),(1306,132506252288153),(1307,62129588469840),(1310,522468138336845856),(1311,63779392733266),(1312,508960089508675613),(1313,1121496924475826326),(1315,7896026202252887867535),(1317,7748470262960195641433),(1320,2028448957264014187361744988487686),(1322,3416435),(1323,80273879416966),(1324,136349642858551),(1326,837769590141820953),(1328,1261591),(1329,127006881923177),(1330,32989308665882),(1331,13872496541113814548536),(1332,66524144861216),(1333,103915594293390),(1335,8633913992245169840270),(1336,11585073225236054728730),(1338,826978101976098343806891646990),(1339,62129588420650),(1340,53332421509149),(1341,1085468127255675049),(1342,1121530461929537689),(1344,14429593735),(1345,3288653839),(1347,702640713217277984),(1348,1035946125889290383),(1349,1035946125889290374),(1350,1657386792460615728),(1355,32989308600346),(1356,8892357563211104788655),(1357,53330273763357),(1358,8707921675161204768911),(1360,1008908581313396769),(1361,1026944424662982860),(1362,1121521666642092236),(1363,9150670557278186627245),(1366,517946946456313882),(1367,1026944424931451080),(1368,8486511163792654278743),(1369,14698004619),(1371,136903694032953),(1372,544997684231733304),(1374,463919145969901590),(1375,1080947483117223969),(1376,74962256293718157952106630),(1377,1040432681274695833),(1379,846820508149126327687409426454),(1381,32989040082969),(1383,1085492869623087313),(1385,10335953035),(1386,614090803520885369427733446712),(1387,106394622693016218626695200),(1388,15101264077),(1389,1117016417008984216),(1390,53332219789341),(1392,36574249231379233027620896),(1393,508960090113040416),(1394,15101296841),(1395,4464621025927824343072),(1397,11812552846),(1398,1116994972370288697),(1399,108205650081569638412247110),(1400,2454431560583041301546289728946210),(1401,14564253847),(1407,343),(1408,70730536107031019956355210),(1409,1163291),(1410,53332421525578),(1411,2028466290842674116885172300431366),(1412,127007620407462),(1413,175925618802717),(1414,7505387856700126030729720984199195),(1415,1630365194696540234),(1416,1121528813870252208),(1419,132502963167313),(1420,132505110650929),(1421,62126366654481),(1422,16174686381),(1423,544999332492271641),(1427,12618036865013211848726),(1428,13577312604388663763017),(1431,1085494518957400233),(1433,931005871798895180185370263648),(1434,8486322025807343861928),(1435,1117024661197946937),(1436,1121530462734590009),(1437,1228945),(1439,123709823844433),(1440,14429610126),(1441,127005874397233),(1442,1441278886632980512),(1445,8855486620552029077654),(1447,111229809129352856005836879),(1448,9187564043223428407462),(1449,1121530462130856089),(1451,10336018567),(1452,12282355847),(1453,1035946675981140168),(1456,9150666047623862616096),(1461,13208413754460270772294),(1462,84672664125494),(1463,1630431714076123171),(1464,1121528812326477993),(1467,1044962122311319752),(1469,1121530463808970968),(1470,297137347494716231541116469282),(1471,12282183827),(1472,6862837367098044964922),(1473,1441182120080048145),(1475,1711431636585504828),(1477,7302553858654636807934968194465862),(1478,96768768565387),(1479,10469621821),(1480,7248511035),(1483,1121528814205984976),(1484,1121528813870096557),(1485,1228939),(1487,53332421574688),(1488,13355924648406880313355),(1490,4169446089802912104465),(1491,1842027227269890082),(1497,16617114724944771795730637837180223498),(1500,119861331779735),(1501,8117522241875204046988),(1503,321),(1504,1441218405171912736),(1506,1121528813870227632),(1508,1121523315305160857),(1509,127000640020519),(1510,1228815),(1514,299615645351229325294250188834),(1516,123159598211216),(1517,517964540790104090),(1518,1058442131310518414),(1519,12765664862997775466522),(1524,1558330689396105298),(1525,792729753094414482),(1529,1666466560019808338),(1531,8855274888140710928435),(1532,12618090910408166268950),(1534,9187564043226314358984),(1536,221207),(1537,96723215838844014482128951),(1538,14020070494802197045277),(1539,16174686353),(1542,1026944424864284817),(1543,86321931640974),(1545,842269349196734606),(1546,118761684885575),(1547,127558852821175),(1548,12618090910408166268998),(1550,508960090381549647),(1551,3758489632),(1552,4464630028177397710880),(1553,118761685926041),(1554,972895730301067417),(1556,12483526717),(1557,12349530259),(1559,1085492869623152852),(1560,1711431637659377756),(1561,119853277749326),(1565,117570471080877648846643206),(1566,1026919682631098536),(1569,846820506821127387566534443087),(1570,1657386792259280973),(1571,1008927826593251472),(1572,1085492869623152855),(1575,103367400792108542871592982),(1579,96722330548270654896406560),(1580,12282175630),(1581,175925820325920),(1582,175925820260384),(1585,4026990624),(1587,30225285546889652440727562),(1589,83571004522553),(1590,12618036865563303231567),(1593,1044962122311319761),(1596,9150404798711757217846),(1598,1657386792527716369),(1600,175929981050912),(1602,1026944424931295389),(1603,1441184319908610073),(1610,1085463729074946190),(1611,1932092074401251350),(1612,8486322025257252274310),(1614,282280555164959807612756787240),(1616,75264524660127665212891353),(1617,1085463728604979342),(1619,1085496716772638891),(1620,12550643854),(1621,63779258589244),(1622,63779392602162),(1625,1080963972637270070),(1626,66498447057536491931697290),(1627,1085492869622636697),(1630,1116992772810154000),(1631,1040432681274695830),(1633,981902926401323098),(1634,136904768463029),(1636,12322906976431257542726),(1637,363),(1638,111830102944383027137437751),(1641,11437499272096421175334),(1642,1657386792460754961),(1643,1040455773099180175),(1644,12987016787981637378080),(1646,1080990361923018823),(1647,1878064273109434418),(1648,100615448510550),(1650,824254949210833034),(1651,1121528813870399654),(1652,981868841540862042),(1654,123155772473377),(1655,13651113095330943262770),(1657,13577312602188029493265),(1658,1261713),(1659,12550643862),(1661,131951865233469),(1662,8412526042313250930856),(1663,837768498281513018),(1665,11745304711),(1666,14698094739),(1667,102816149790859),(1668,842269349062525062),(1669,8855274878243026100282),(1670,1010265461218782103974638534688),(1671,1085496168627437740),(1673,99517547561103),(1674,12282183833),(1675,1085463729074913426),(1676,1040455773099180166),(1677,100616455241875),(1679,6368939089060312379133258705018920),(1680,12322906976431257542670),(1682,886401642377635721902182555727),(1685,85767141957691),(1686,981868287690743863),(1688,972892429752672403),(1689,487322567697236210098364656279447784841295),(1690,1013422628717961364),(1692,96217066496016),(1695,968374534997622918),(1696,968374537145409671),(1697,118209782104209),(1699,1116971880478941265),(1703,56826413423925238221193367),(1704,8634112154473641828406),(1707,123155772538913),(1712,121510666248348),(1713,123709689503900),(1714,15100256345),(1715,1040455770549117063),(1716,8634112156672665083962),(1717,1026944424327389329),(1718,96768768532615),(1719,544988887064903712),(1720,828762948562706598),(1722,12987016787981905813536),(1723,13577348635934797389872),(1726,96768768688143),(1728,12765628834750780792858),(1729,981870485908709403),(1730,1171591),(1732,614091105974070521880817033358),(1735,9150422813659485626426),(1736,9150548930945954291766),(1737,8855378519866314449039),(1739,74959009283906837427200087),(1740,74962293200719306162569384),(1741,828762946549137542),(1742,1008923974476701785),(1743,1117015863091470423),(1744,84122774093878),(1745,12282282131),(1746,131955691233424),(1747,959382729375531144),(1748,120407731691654),(1749,1117015867252736089),(1750,963853889651286094),(1751,896341132625904374340834295882),(1753,557138306461838821665126088838),(1757,1121528814071316649),(1758,1026944424528707788),(1759,8412728729038447386839),(1760,126454307012669),(1761,10268844167),(1765,13208386729564038815782),(1766,7505070978808051422927532427984912),(1768,990912328102002771),(1769,12282208403),(1770,13208337187767973437478),(1771,14698340499),(1773,1932092624492707862),(1774,62126366629905),(1775,9187491977385200500881),(1779,15100256337),(1783,91819288445062),(1785,508960090381312032),(1786,14020070494802264154141),(1789,1932094823784333338),(1791,15705333939),(1792,14698274955),(1794,114859759302076631938990136),(1797,13355924648408021327914),(1801,8412728729038313152669),(1804,124806650757288),(1805,74962256293718160435437736),(1814,7859263338288086687922),(1815,1116992770998689846),(1818,68915671629080378624761991),(1822,136903225057464),(1824,1121528813870317752),(1827,1040432681274720431),(1830,1040449723772100783),(1832,11437499272096421175318),(1833,1121521114201645228),(1835,136904298914000),(1839,247617327739620402908436430882),(1841,828762948898177171),(1845,67706708771828323725033504),(1846,67707889381477186628796509),(1848,47153494062834282639663137),(1854,94911671576630870917136428),(1856,136904298659993),(1858,16711983320),(1860,9150688561780017922200),(1863,14942313113000029519938),(1866,968374536943911051),(1868,2434178864865948503441732438204450),(1870,15052993577442286829634),(1872,6863017558368784269427),(1874,13208332681419566997542),(1875,282280555275775397087943393307),(1876,10537345171),(1877,1058442681200550027),(1879,74962256266689966742110352),(1880,131957099700302),(1882,10537279627),(1884,1121530463808970936),(1885,1121530462734844057),(1887,175933739196472),(1890,1026944424595398801),(1892,1657386792259280913),(1897,810742502202245148),(1901,9150548933144977547322),(1902,10884029392041627942946),(1903,1121528813669064924),(1906,1026944424863801489),(1907,111829881506892948957519927),(1908,70729650663315482233585806),(1912,1121521666642018461),(1913,132506252443793),(1915,539769061058762446553242501160),(1916,594245071879327059109264850984),(1917,122407096840672632358789126),(1919,1026919682966642856),(1921,931005871798895159290219675704),(1923,1080947480969617441),(1926,1116976276981882958),(1927,9150422813660022513722),(1929,85768417288270),(1934,14020606488578863251516),(1942,981886983817895994),(1949,7896044216647773003834),(1951,14698029195),(1952,12282110087),(1962,8634040080387332194393),(1963,8486484144393913065499),(1964,842273747645841542),(1965,8855121769051915493463),(1967,8486466127797655748697),(1974,74961665921321318558793817),(1976,13208620921142909927527),(1983,100949475365906288218857486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457762 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1416f867b09cd 0x69c2bd86a30e06 0x164c0d881ad0356 0x9bc44985750aee) (w 0x15d400c899f1126 0x1ee03d88ab0aee 0x35c284823111e9 0x19448c802d1206)) (q (w 0x53e03d88ab066e 0x1ec0a782911229 0x53e00c808d00f7 0x240c284868f11e9) (w 0x3db203dc07b005a 0x234c60e84a31d0a 0x19448c802d1206 0x69c0d681ab029e))) (q (q (w 0x325c4c0402d80f6 0xdbc237858a80cb 0x1ee05e8bb908aa 0x22d205ec2df05a9) (w 0x9bc3c2411b8236 0xa440f0843c829f 0x696016837882af 0x2b3a0d3c02d1545)) (q (w 0xb455241ab805a 0x4e0168012835b 0x32008c02d0021 0xb42b1400d805a) (w 0x80601684c68393 0x30ba111c02d1891 0xb46504239805a 0xa3e01688508483)))) (q (q (q (w 0x33f2152c02d1ad5 0xb471a42ab805a 0xace0168ee48563 0x30f2171c02d1de1) (w 0xb437b42eb805a 0xdc60168aae8693 0x32121bac02d1c25 0xb47624377805a)) (q (w 0xf360168c0c86f3 0x10521eec02d10c5 0xb465b43e9805a 0xfbe0168dbc87db) (w 0x1d1a20ac02d1dfd 0xb43394453805a 0xfce01683f288ab 0x11ca22dc02d1531))) (q (q (w 0xb43b3445d805a 0x11ce0168d8888df 0x10021e4c02d0791 0xb418a4401805a) (w 0x112e016844a862b 0x188a23ac02d1dbd 0xb43e64481805a 0x131e0168730892b)) (q (w 0x4da112c02d0449 0xb41e74137805a 0x1160168044879f 0x11b20acc02d02b1) (w 0xb40d9446d805a 0x2de01680b68367 0x36fa070c02d01c1 0xb41f044c9805a))))) (q (q (q (q (w 0xfde01683f687c3 0x8e2016c02d055d 0x8e61b9836d06ee 0x3a62157c0db10f9) (w 0x35c6318a0f08d2 0xe041fc44d79956 0xbec15887ca8703 0x35f41fd42b18352)) (q (w 0x26040ef873b03e2 0xfe61b3836306c2 0x179c5348b971191 0xfd44fb83fd0116) (w 0x270c39d877907f6 0x17241b183611302 0xfe4123825d0fa6 0x1e1a045c8b70032))) (q (q (w 0x230a1fcc36506ce 0x18fa26dc08b0522 0x22f411185530946 0x22ec27885030a12) (w 0x1e443a487510d16 0x230c1b2836307f2 0x227a26dc4db0116 0x230c26d84df8d1a)) (q (w 0x16c41fd408b8116 0xf4e1e983f889b7 0x174a1fcc4df0522 0x1dec2c183f51066) (w 0x1efc3e0876b1376 0x23041b3836306c2 0x22dc1fc88c30116 0xfd63b587be8117)))) (q (q (q (w 0xa9e1b28367054d 0x1dec1b38b0f1185 0xd8c04588c50f82 0x22e1e9889f0d1a) (w 0xd941b18b0309ed 0xf4c11888ba87a7 0x22c1fcc9810ea2 0xd8445b83fb00e2)) (q (w 0x22e4c0873b06c6 0xe8226fc0eb11c9 0x1c426d44e18946 0xd8c1b088b707f2) (w 0xd8457f848a87f3 0x337c4e1448b86ca 0x138e1fc836506ce 0x3ac52184e584ca))) (q (q (w 0x12b425788c90fee 0x122e04588870916 0x1622280c9df10d9 0xfd61b3836107ea) (w 0x6c41fa85011181 0x22e407e84e505ba 0x22f404588870916 0x3f46ef87d287eb)) (q (w 0x154c263881902f2 0x22c44383f90996 0xa9c1fc43f587ea 0x332c58742a79192) (w 0x230c2768ce7118a 0x71c1fc836706c6 0x122e045888710da 0xfe40458033110d)))))) (q (q (q (q (q (w 0x1c41e944c790da 0x27f43a683d387f6 0xfd445b8b450e22 0x221c1b18361098e) (w 0x136c45b43f58116 0xfd42f18a0900e2 0x22c443836306c2 0x122c34588bb10da)) (q (w 0xfd644f82a7066e 0x26043a7873b07a5 0x22dc1b183611386 0x8fc16f8ebe87a7) (w 0x6c40f8826505aa 0x25a40ef871109c6 0xd8434588c30b1e 0x221c436836706c6))) (q (q (w 0xfd4460889f0116 0x77e1e988bb07f2 0x162449d81d50371 0x22c001836706c2) (w 0x391c17d83488007 0x1b9c00188c1038e 0xfec13a80710dea 0x1cec13282970ed6)) (q (w 0x26042718a3f0f7e 0x141b3836306c2 0xfe4045888706ca 0x77c18882a710da) (w 0x7041754003916e 0x190450840058562 0xd7c52e87f48117 0x276c3b0871b10d6)))) (q (q (q (w 0x7560ba885a8383 0x22644998bc11161 0x816102801883bf 0x13dc02482bf14a1) (w 0x129c583873909e2 0x12600184370962 0xfec27b8c3b0e95 0x9d60018b070986)) (q (w 0x6240c78ea510a9 0x2a1c2068420852f 0x35bc46e42a7944a 0x2c445ec853e8563) (w 0xd26257854c85ab 0x3a821b0c0031765 0x1b2463143639cc6 0x25a4160849086cb))) (q (q (w 0x2424141818086cf 0x35419443d39012 0x375c682814302d6 0x50e118868f1162) (w 0xe0210dc6cf0435 0x2f34194c9810e76 0x155426683fd11d6 0x143c48488d90aa6)) (q (w 0x2174051850312fe 0x50c07188fb122e 0xfd64b2812f1056 0x1d446c082911255) (w 0x984475849b1302 0x30408e88fb11b2 0x50c00587691162 0xfd44b2812f1056))))) (q (q (q (q (w 0x2a6c10d8a7887f3 0x25643cf858f06ca 0xfd41fc89090d92 0x1da409788b11056) (w 0x21740058965023a 0xc0a188fb122e 0xfd60e387248437 0x836284820d18b5)) (q (w 0x7541fcc97114c9 0xc4441586c9024a 0x752188c58f0e22 0x4bc67a43fb85ce) (w 0x1b7c0d78e0a8843 0x100c1b0884503ea 0x10c414883291256 0x123c2468abd06fa))) (q (q (w 0x236448b885d17f2 0x1f043bd89810e92 0xb8a0d7c00311f6 0x12a4499832907fa) (w 0x5b403881af096a 0x111c21087e507a6 0x217405187c311d6 0x23ec10d8809122e)) (q (w 0xae409788d90286 0x6bc6e98898835f 0x20240798310835f 0x50c47d81af0436) (w 0x163c38883fa83eb 0x6bc415821b1012 0x22c20d7c1f51132 0x2e7a0fac1af0ad2)))) (q (q (q (w 0x24240a188fb1e0e 0x7d610d81f50506 0x33ec5658b7f1131 0x22c40a0821b1012) (w 0x86c4048175035e 0xe0446c43119056 0x128c254855707fa 0x245c42e80a300a6)) (q (w 0x35410d880911f6 0x3d44758ca900e2 0xc444c0873b19ee 0x50c0d788b103ea) (w 0x50e0d788b1020e 0x1a0d7c0030ec5 0xc35840078006 0x86e00186b283eb))) (q (q (w 0x1ca2188c0031089 0xc36e43298006 0xdf600186a486c3 0x27621c0c0030d51) (w 0xc14f43d38006 0x100e0018796853f 0x3a3a210c00315e1 0xc74e44318006)) (q (w 0x122e001877e888f 0x259a247c0031df5 0xc5ea44918006 0x129e00187088937) (w 0xce225ac0031a19 0xc3a043398006 0x131e00186d08987 0x83a271c0031cbd))))))) (q (q (q (q (q (q (w 0x342400c40038006 0x13960bc882a841f 0x130a15bc53d056d 0x3c03a44c38ade) (w 0x11b6236847480eb 0x62046c08d0121 0x94465e40919412 0x1c6c278ca0f06b6)) (q (w 0x2e943e745018d46 0x141644c8897110a 0x24ba286c5191479 0x143e44b88af1782) (w 0x1a041b1859d1ee1 0x146e53580188a23 0x286a290ccbf0031 0x621c6cab9071a))) (q (q (w 0x71c5a8452592b6 0x153e0e280188a8f 0x129a2b1c32f18c5 0x37424383d3057e) (w 0x26043148dda87a7 0xbb406d8b1f1306 0x19bc31482c6890f 0xb416a42c785d2)) (q (w 0x3cc02542d58b66 0x15d612280188ad7 0x2e822bbcb590031 0x9ac1504579878a) (w 0xcc4178864f018e 0x1b941c083610dae 0x13c18d40c78372 0xbb43fc404f8632)))) (q (q (q (w 0xdf4356426b91ba 0xd8629e83c28543 0x6203fc07f0fa9 0xd4c18c43818826) (w 0x1a8c35c86bf1ca2 0x1d12209c26f0f7e 0x131c507457b8a12 0xe1426d44c78686)) (q (w 0x164e5fb889889b7 0x2df22cac4a312c5 0x336414c83a7874e 0x1c443ab835d06be) (w 0x16062c0862e8b4b 0x2dea2d4c9a50a95 0x124a2d5cbc50402 0x32fa09fc5b3027e))) (q (q (w 0x266c22b42a38546 0x1e84194449394e2 0x16f65ee80188b63 0x622e9c02d0031) (w 0x35459d45df940e 0x17fe69c80188bfb 0x183e26283751775 0x19843de85130525)) (q (w 0x20bc0b987e88c2b 0xa4e149882a82e7 0x6211ec23d0031 0xf6400c42ab8556) (w 0xe3e1c781a487b3 0x2cea218c4310335 0x8fc00c461781da 0x1f840c28904847f))))) (q (q (q (q (w 0x3ee07d808e8c3f 0x90c12281e50829 0x62122c01903cb 0x3842a941b38366) (w 0x1ef40b940e18a46 0xc541e782a507ce 0x2b642ab85030a3e 0xf2a0b9c1290aa6)) (q (w 0x5cc26284c9079a 0x5ac07680fd01c2 0x3b407e80e11852 0xad459d40e182d6) (w 0x5e40ba8173802a 0x3840a381350e5a 0x5ca070c9fb01f6 0x3ec42681850306))) (q (q (w 0x5ce11780e113f6 0x5a403b85071099 0x5cc6ab8ced01da 0x5a607089fb01f6) (w 0x51c09a85070f15 0x3ec4fd80e102d2 0x5a66148aac81c3 0x5ce6ab861719d9)) (q (w 0x47c00c42898512 0x5cc0b787c3023f 0x3b415b8cc2862b 0x8bc14480e1062a) (w 0x79c021428982e6 0xfc2021c09b013a 0xa2411780fb0f86 0x5fc3e8409d82e6)))) (q (q (q (w 0x4c4034860e82e7 0x13340528947099a 0x3ec29387c30ab2 0x155c26683ca80d3) (w 0x29403483ee814b 0x26a401389a680d3 0x5fc09482b5099a 0x3ec00a81a1033a)) (q (w 0x9e034822f0f86 0x15c0a580c104c1 0xf2c07689a702d6 0x9e04e80e1004e) (w 0xfc6a181a10611 0x11c46d38449022e 0x377c07d82a51846 0x13342ab80ed099a))) (q (q (w 0x26dc04a8554807f 0xc9c23381750e5a 0x4a407d80f501fa 0x155c59d84cb0946) (w 0xde47694069807e 0x6840cf819d02ea 0x4a41f28b4101f6 0xfc034841f034e)) (q (w 0x1b201fc027013a 0x640078d4307c6 0x1c9a007c027007e 0xd4c38740278286) (w 0x91c11e403f955a 0x25635a832880d3 0x19b2025c0e70095 0x15a4007409d9c0a)))))) (q (q (q (q (q (w 0x2965408324801f 0x3860b580e30a55 0x384098812f0ebd 0x72c0be88291b86) (w 0x25aa070c53d0cbe 0x62073c963162e 0x7c4b440ed84b6 0x2c742fd401d803a)) (q (w 0x45e0fd8018803f 0x23fa0bac3371595 0x1c7c44a41a797f2 0xd720e5c889111a) (w 0x6f400c41e78666 0x275c163848c837b 0x620fdc94d0d72 0x2dc400c425b9c8e))) (q (q (w 0xad62bd88a48513 0x11ba15bc1b10591 0xa8c00c42c7928a 0xc564c980188613) (w 0xc961fe82471621 0x10140e9873d0621 0x275c4dd82bf0a2a 0x1efc3e0899912c6)) (q (w 0xc9e06d8abc83a7 0xde60298ac71199 0x72c3df80db13ae 0xad615a88a6879b) (w 0x621e7cc950031 0xd441c843e3966a 0x275c0fd81a68723 0x7ee27d8e1a834f)))) (q (q (q (w 0x24920edc25703b5 0x1a4212bc8d515c6 0xf9e4e18a550b26 0x1c442c6839118b5) (w 0xfbe4e187070b1e 0xab20c3c6d5030d 0x3468c43f193c2 0x101621d8064801b)) (q (w 0x135a20fc1e5197d 0x2424483843b866e 0x1142224c84b1202 0x1c2c3c78c6d070a) (w 0x1d5c0b289630c3e 0x26043a4873b0b1e 0x11c643388dc88a3 0x2262262c3011585))) (q (q (w 0x221440a88970eba 0x10ec44c44c99112 0x224441a8885112e 0x135e3cc8338899b) (w 0x13ee6ba87d711b9 0x107a283cedd0375 0x752151c1c70546 0x30a4631441f85ee)) (q (w 0x6402282df0a4f 0x227419b8a70808b 0x3c43298a4a8a57 0x15ee19b84928ab3) (w 0x164e45a82cd136d 0x156646e85591e19 0x19aa151c2a30031 0x91c2ce8c5d129e))))) (q (q (q (q (w 0x17ee321861d0c32 0x253462e8b190cd5 0x1a743db87b30e36 0x190c19b85fb0bce) (w 0x94420d89888bf7 0x102c2d286128c1f 0x186660a8cc88b4b 0x152a30fc79b1029)) (q (w 0x1ef2311c3ff0a2e 0x189640b8c290a32 0x1fe22d2c7830b49 0xbdc1b18d9b01de) (w 0x156401e40ef85be 0x1e22acc8dd095a 0x3bc75083d10352 0x71c2ac8ae705be))) (q (q (w 0x6203cc8dd11b2 0x93c28340ef83f6 0x16920fdc3330662 0x620f3c71103ce) (w 0xacc23345598d82 0x226419a850118c6 0x169602d82b3902a 0x18fe5078b4318c5)) (q (w 0x13ee3eb84fb1265 0x282224cc4990ca5 0x13b407746479dd2 0x15bc2b8875a81df) (w 0x7ee0fd84568adf 0x14d419484b70969 0xd8c6cd45358c46 0x100a0e3c019038e)))) (q (q (q (w 0x18d45c8869f07b6 0xd8e2c787ad066e 0xcee201833b0d69 0x22c21edc4730031) (w 0x100e45a88af02a2 0x11ce59b82e90035 0x2a2c04280c108b1 0x197e3e287b88c9f)) (q (w 0xe32327c5590c9d 0x194c06181b105be 0xe360688a8b08b2 0x9bc53482e903f5) (w 0x24944878855112a 0x1efc35c858f0e22 0x12dc25e848a83f7 0x1eb428482bb173e))) (q (q (w 0x46400c448b8b1e 0x7cc2f785d48233 0x7cc10e85d4896f 0x209c1f68804843b) (w 0x19a40108abc8bdf 0xe144b485830372 0x17ac30646698aba 0x179c0e143d587aa)) (q (w 0x1e140d882d88387 0x12741bd842f1436 0x6bc01e80f1184a 0xbd42f885f30336) (w 0x320416f82cd15da 0x1dac186866d1022 0x167c25187110f3a 0x22c44b6858f0f7e)))))))) (q (q (q (q (q (q (q (w 0x190c4548839115a 0x90e121801881e3 0x350416d827f03c9 0x222207fc0ff038a) (w 0x71644688970b6a 0x1f4207fc0ff0031 0x15c434e41e58902 0x313c47f42d98ae6)) (q (w 0xf0426d44819252 0x12c40fb44db80e2 0x2720fbc00f013e 0x390204ec2f10c9a) (w 0x17dc10082d51292 0x12c61168b11172e 0xd7a0acc5bf02b1 0xaec4524571849e))) (q (q (w 0x16fe68588a08b6b 0x9f22b8c2e50ae1 0x167433f427d85f6 0xcdc51b8cab18b6) (w 0x17c6030861c8bd7 0x72622e84cf0391 0x16ac10086870939 0xb7c09f45ab978a)) (q (w 0x166a2f9cc5b048e 0x133c36944998932 0x1c442708998899f 0xf422cdc58f0f5a) (w 0x17cc2c643d185fe 0x19040e1899c8be7 0x2dec016833705be 0x160a016c0171c82)))) (q (q (q (w 0x244c1f741c3956e 0x162c2178bf28bef 0x29dc42c458b96b6 0x8820c5c18b031e) (w 0x16cc12e84270bca 0x154c274837084bb 0x235c091881a89d3 0x15344ed86c28bcb)) (q (w 0x127c222838e8c1b 0x14a453e438f893a 0x6c4531896a888b 0x19be4e988dc8cd7) (w 0x19ce317864311fd 0x27943a787070bc9 0x95628982548bcb 0x1fd21ebc3d71195))) (q (q (w 0x13641b84487890e 0x10b21b8c4e90896 0x241a225c55515ca 0x104414f40e181c2) (w 0x9ac3378a66853f 0x9ae46c88d511ba 0x2282176c2ed0ce1 0x104645688a5189e)) (q (w 0x179446644d995fe 0x122e321848a89d3 0x35d41c2856f0e5d 0x179625584a50816) (w 0x6233fc5bf0b69 0x340c3aa468584b2 0x1094256860c8d0f 0x3b9c33944fb89f6))))) (q (q (q (q (w 0x190c677467384de 0x62348c8d511ba 0x167451b46a19c02 0x18643b846a58cf2) (w 0x1cf43528641147e 0xea42c5839b0622 0x16fc6ba84a308c6 0x22a44588d690646)) (q (w 0xc344c089b50e76 0x11fc4e187790f7e 0xf1400e84048623 0x35d425583d3057e) (w 0x16fc1c289391efe 0x22a445688b10646 0xa5c4c089b50e76 0x1a1a00ec7bf0ed6))) (q (q (w 0x1f5a12cc01904b2 0x1c9a191c8dd1866 0x5942058dc31e7e 0xf4e091882a878b) (w 0x2232202c4e91141 0x2e7c0e9447f8576 0xdbe1b7853e83a7 0x146419e89cf15b9)) (q (w 0x22d219ec58f0f5a 0x1ff2176c7f505da 0x1f62274c7eb0906 0x60230cc7c90246) (w 0x1fd43e888a11e1e 0x228420688e68303 0x19b2343c7d1102e 0x9bc3218cd30b02)))) (q (q (q (w 0x24bc2dd88068b03 0x1ce03987e88cdb 0x1042352c11d17b5 0x23fa354c7f501b6) (w 0x122357c8b50906 0x1c7c1c280dd01be 0x1cec45288a10822 0x1ac64c087510e92)) (q (w 0x22b44948a0b029d 0xdd44de8376829f 0x121c45a43758446 0x2b02243c03d1db6) (w 0xaf45fc4197832e 0x157c3b281af136e 0x190c1898345022a 0x1d2445888b5114a))) (q (q (w 0x7fc00c41af9302 0x206040801883ff 0x6211dc23b0031 0x7f400c4237846e) (w 0xaf6537801883fb 0x62189c9910031 0x2fac00c43459406 0x1b0668b80188d67)) (q (w 0x6201dc03b0031 0x339400c405980b2 0x1b166b680188d87 0x62367cd130031) (w 0x393400c46d19a0e 0x1b566b880188da7 0x6236bcd930031 0x29ec00c46d99826)))))) (q (q (q (q (q (w 0x1b7e74a80188dbb 0x62370c9f50031 0x2a9c00c46e5945e 0x1bd675580188dcf) (w 0x621c9c3930031 0x109c00c407d80fa 0x16662cc8018884f 0x6237bca050031)) (q (w 0xfa400c46f9971a 0x1bfe4ef801887d3 0x62229c4530031 0x359c00c445b88b6) (w 0xce01980188e13 0x62385cca30031 0x2c0400c470f9932 0x600080188e2f))) (q (q (w 0x621cec39d0031 0x1af400c42338466 0x8e01180188d7b 0x6229cc5390031) (w 0x76c00c45498a92 0x5860b0801883b7 0x621f0c3e10031 0xe5400c436986d2)) (q (w 0x2360468018872b 0x62154c2a90031 0xb5400c43f587ea 0x151e2a3801885ab) (w 0x62262c4c50031 0x1fc00c42c7858e 0xf461e8801880ff 0x621c6c38d0031)))) (q (q (q (w 0x97400c46478c8e 0x1e603c801884bb 0x62068c0d10031 0x3c04f4019805a) (w 0x27e1f28aea805b 0x444754822f1075 0xede25783b68e33 0x3c0b58a4702d9)) (q (w 0x3670c800c8e3b 0x11362ad8ee70899 0xbb42dd8bcb055d 0xbb645a87f51b1e) (w 0x16ec157837b0cd5 0x26043a4813b1eaa 0xabe40386a30e06 0x2b62093c1270445))) (q (q (w 0x117423a422389ba 0x91c362816e8b77 0x22c2335c71106be 0x8a645388ad0452) (w 0x183c78786170fa1 0x163c55c802d0276 0x22c445688a70452 0x8a615c82cd116a)) (q (w 0x19ae6c2858f0cd5 0x38c6828b3b08a1 0x295a228c11115aa 0x1aac7548721823e) (w 0x60c1e180c90222 0x1c961978a0e8d57 0x1ca617487af0451 0x12b41e1868508a1))))) (q (q (q (q (w 0xba401682b90306 0x193400144518e52 0x7dc62283370c96 0x242446789431666) (w 0x1eb4228884b1202 0x163c38887830f3a 0x114639482b90452 0x247c2e483ef0521)) (q (w 0x1c460782588c97 0x5f441788dd1efe 0x1cec601864b005a 0x163c4c083370e22) (w 0x22d448689331252 0x228a228c2b908a2 0x169c3e8896b014a 0x30a429a81d9049a))) (q (q (w 0x29a42c78c630eae 0x20e445488ad1142 0xba43d741d985d2 0x1ebc45341d983b2) (w 0x1aaa0ecc2e903b2 0x114415c85a78d0a 0x3aa4676464d83b2 0x444064884d0e53)) (q (w 0x367455e88ce8e5f 0xae4342872f042a 0x1934482802d001e 0x9620ecc45103b2) (w 0x128c1f7813b0cae 0x1ebc52c891f0b92 0x22d448684510b4e 0x10c210ac1d90572)))) (q (q (q (w 0x258c4cc8249082e 0x1fa410a864d8b1a 0x296417282e10c2e 0x247c432813b0f5e) (w 0x76448685a7116a 0x109210ac2b908a2 0x17241f783630462 0x1294255891f121a)) (q (w 0xf943534363921a 0x193441788ff0fd2 0x247c4328add173e 0xb941708363084b) (w 0xae42d382150f5e 0x76445a890d08a2 0x33d436289c483b3 0x316c10ac7d11676))) (q (q (w 0x318c12382511852 0xae40ef82e914d2 0x21fa1b1c58f0e22 0x21c09c4217842e) (w 0x8e410a8225092a 0x91c1978c2918b6 0x1b9c1748a6918c6 0x76415c868506c6)) (q (w 0x1c9a043c58f0e22 0x20e435841398222 0x1c0c2c7879d0b02 0x53c3df830d0d46) (w 0x1a2c3df830d0d26 0xba4043802d001e 0xc9c45040878522 0xb400787f51db6))))))) (q (q (q (q (q (q (w 0x17bc0bc87e0829f 0x3c0a11cc1030192 0x2f3451543638c86 0x2cec071825888a3) (w 0x24cc15c84f1040e 0x125619b858f0e22 0x33d405c86c50ea9 0x91c12887e91676)) (q (w 0x5ac097836a89e3 0x296412c80e31676 0x1a1424a84f1131e 0x163c38889330572) (w 0x1fa212cc087116a 0xff421487430112 0x125601682470b5e 0x324278c3ed06d5))) (q (q (w 0x1cec24a898f14b2 0x23742c789810e22 0x24a445a81d90c96 0xb22043c259010e) (w 0x90c3e881b10bfa 0x1c0c60f824704a2 0x15b431741d98d46 0xf943e842598ae6)) (q (w 0x76660f81d904a2 0x7c430885e71539 0x474556831f06aa 0x394406a816b02de) (w 0x184218fc70307fa 0xe440278319042e 0xc7c1a982e505c2 0x9bc35f83fd0b92)))) (q (q (q (w 0x8e5818022842f 0xc7e453868b0cfd 0xc341f7c25907dd 0x9bc2e484958f7e) (w 0x33d218fc31f0ae7 0x61408887d1138a 0x4264538aa10212 0x5b407280e3023d)) (q (w 0x4740c2ccf502d6 0x169e0848337155a 0x164432d45ef863e 0x17f62658e570aa6) (w 0xb7c1738e810fe9 0x22c4325c1d90c23 0x1252326c5ef010e 0x1724326849584de))) (q (q (w 0x5ac28186a48c9b 0x1aa406a84dd0aa6 0x195e34588a509b2 0x21c2f789810e92) (w 0x2afa32dc64d005a 0xb8c10b80270222 0x85e15c868507e6 0x5ac1e58c4f19d1)) (q (w 0x360c7ab8cf514c2 0xb46148aad023a 0x85c352c9810e92 0x1e0c18682590d16) (w 0x9bc2c786a30f7e 0xae432686850cb6 0x85e14885ef010e 0x2e7a263c11d098d))))) (q (q (q (q (w 0x1eb4388850909c2 0x36c15a44e18b1e 0xae409d87f51e76 0x2cec34342b5914e) (w 0x36c4ea464d91ca 0x329c056465b85ce 0xff420687d1180e 0x1a2c45388a10b6a)) (q (w 0x3aa439146b1842e 0x125435846e78222 0xb9c1dc46b18b92 0x1c0c355872f0786) (w 0x1ac401682b90d46 0xa4410b82b90d0a 0x4b400386ca8773 0x299402780dd01be))) (q (q (w 0x1e35186bf1306 0x132c26783dd08e9 0xfb4796817a87bb 0x229420886a901aa) (w 0xae41ee813b0802 0x26043a483b9042e 0x9bc1f7417b810e 0x17243df830d02f6)) (q (w 0x195c043417b8522 0xf760bd802d0772 0xf7415c86850d49 0x5ec20089810e92) (w 0x11b404382170772 0xa4410b80870772 0x5ee08080b2810f 0x1f6c10bc251183d)))) (q (q (q (w 0x94410a8c288773 0x22c45348c63048e 0x85615c88b5059a 0xcc40e881890a0d) (w 0x318c60f8cd30666 0xc3412c86a30e06 0x8520e8c26f0f7e 0x6ba199c5c9092a)) (q (w 0xb42be85c90d16 0x6be04383331152 0x2984047812f032d 0x9bc174898301aa) (w 0x23c25d4197845e 0x123a1eec0d514c2 0xfc1658065004a 0x3b9c2af876507ba))) (q (q (w 0x65c43288ff086e 0xb42be85c90d16 0x1efc18686a30e06 0x30a4532419784de) (w 0xba44c18a61023a 0x47467a43dd84de 0xf741b5852b07df 0xae435186bf032e)) (q (w 0x65e0d78333010e 0x33d408080b90295 0x6be00783cb1676 0x1bbc0dd81991cf9) (w 0x27120ccc1f50dd2 0x22820ddc9a90222 0x6ec7878955081a 0x22d445380a50fa2)))))) (q (q (q (q (q (w 0x2e020fac2b9059a 0x229409a88a119ea 0x228c37889550a12 0x22d445381f50276) (w 0x205a0fac2b9059a 0x190c0fa8c290a1a 0xae445388b5059a 0x84053819883eb)) (q (w 0x334c728804f0312 0x124c38886fb0e0a 0x15cc0fa40a788ae 0x12ec4b287548333) (w 0x10fa0fac22f0222 0x301c0568cf500fa 0x8bc355872f01ca 0x65c04381990216))) (q (q (w 0x190c4e588a48333 0xdd43fa868b0276 0x6640cb82b907da 0x35946104333916a) (w 0xccc40b8c29020a 0x66415c88b5059a 0x15ec60089d4820b 0xf7432d880c87bb)) (q (w 0xfb41ba84670276 0xba405343dd8572 0x21c2be85c91852 0x66408283dd04de) (w 0x1a2c35740a7832e 0x1c4c382874d13ca 0x20bc19a835b0e22 0x66408280a707ba)))) (q (q (q (w 0x98409d4411832e 0x23fc12a842f086e 0x20bc2088a590792 0x41413783dd014e) (w 0x29e0cc81970572 0x205c06481790fa1 0x29c0cb83330a76 0x5ac0478442820b)) (q (w 0x95611780d501b6 0x9863218ccd1295 0x23fc3b28387091d 0x14ac0c7855f11ba) (w 0x1e7422f867304c2 0x1bec3a4870714aa 0x95472887010dfa 0xae41f684670d16))) (q (q (w 0x1e3440f418f8b92 0x1c6c0bb838084c3 0x109c28f81a482ef 0xf2c0d78adb1de6) (w 0x5dc3c94333801e 0xdac13082e9199a 0x30a419983c90192 0x3c0168105031e)) (q (w 0x15f415c8199014e 0x29e1488197010e 0x26742c88c070855 0x19fc4534105972e) (w 0x65e08e8a64831f 0x6945bd847d02b9 0x57626781c90402 0x91c25184d10381))))) (q (q (q (q (w 0x5741b98bc50a7e 0x1d64614832f0b66 0x174c588415d8a12 0x16d45cf83fd0946) (w 0x178c1b44199914a 0x30a40ae89c50726 0x57645385090eb2 0x2e7c06484a305a9)) (q (w 0x229c452815d056a 0x29c2f7868b0572 0x142432c415d810e 0x34b40bb87608383) (w 0xff425184d10a9a 0xad605284b105aa 0xfac066ccc50199 0x1ff45cb8105058e))) (q (q (w 0x24c32d85db0bc6 0x140c51882b50276 0x16cc15c86590382 0x134416a41c1866e) (w 0xfac06542b58c2e 0x12c410086cf198a 0x301c2e98575058e 0x6c4410811d03e2)) (q (w 0x120c538831907b2 0x1c4437d8705058a 0x5dc1ad87530f6e 0x72415a87ff05ce) (w 0x32e19b826f0b66 0x11344ce84410f25 0x32c09d80930bb6 0xae40ae81c111e2)))) (q (q (q (w 0x29c2f7868b010e 0x3940668cec8197 0xb1c2c88c4707d6 0x178c5cb8105015a) (w 0x32c00780930bb6 0x29c04385ef0b66 0x163c38885f28127 0xca41cf804c8197)) (q (w 0x2c742fc404d8e66 0x24c04380a7063e 0x14fc0878eb8819b 0x33b45ec816309d6) (w 0x97c115845d01ca 0x8b42fc8b990b22 0x6a406685ef0b66 0x24e04380a70126))) (q (q (w 0x1afc18682590721 0x1a8c3df81d1141e 0x192c04940cd84de 0x332082c8b1014e) (w 0x15f408285c9066e 0x17442a940cd810e 0x334082c5b30482 0x3360538093010e)) (q (w 0x5cc21682230fe9 0x43e17183f30b22 0x33fc69885ff0b79 0x13742ab8e810606) (w 0x13745e481790fa2 0x576087853b102e 0x95405b811d007d 0x36941bb8ad909ba))))))))) (q (q (q (q (q (q (q (q (w 0xb8c1f98591085a 0x1b5c0b64163805a 0x137408e8ad90aae 0x30a40d78d6314ca) (w 0x57413782b902c6 0x29c049868b019a 0x29c0498105010e 0x10c2043c291010e)) (q (w 0xc4409d40939652 0x22bc15c88a1003a 0x7611488a7010e 0xa82053c1fb1251) (w 0x6dc055824b0662 0x394460f8c630312 0x964351870319a6 0x15c43df830d04de))) (q (q (w 0x15e4055c58f0e22 0x47409a8168819b 0xef42818dd0820b 0x160400d415d8c66) (w 0xae431c8473014e 0x1a8c381858f0f3a 0x9bc04387bf061a 0x37cc324809282c7)) (q (w 0x157431784b70bd2 0x9644e187790f06 0x15c43df830d04de 0xe9a049c58f0e22) (w 0x79c1708a170496 0x24c0e8825711aa 0x17dc2c787830316 0xe8c4f640938cc2)))) (q (q (q (w 0x3be4129837d096a 0x1ab435a8461015e 0x15e455682e105ca 0x87431186330c5e) (w 0x23642ae833718b6 0x24c42e89250b1a 0x163c3ab871102c6 0x270c3bc89810e76)) (q (w 0x17dc3df830d04b2 0x24e00e808704de 0x287c6d7815d1721 0xc3408280930d6e) (w 0x21c4e187790f7e 0x1ec2057c01d04de 0x7405785f70126 0x7604389c30ef2))) (q (q (w 0x1c41f2816513a1 0x260439d86890046 0x9bc00787bf061a 0x24c08281848127) (w 0x76043801d0212 0x319a049c33f0425 0x318c50782e10496 0x6fc58780510126)) (q (w 0x35a445788b10ae2 0x163c38888a9115a 0x14604389c30ef2 0x24e40383fb1051) (w 0x332057cb1b0fc1 0x1de415c869108e6 0xc342ae86331386 0x33613780870f7e))))) (q (q (q (q (w 0x154c0aec5030741 0x58e3d6871109ba 0x58c0ba812b0b19 0x17dc2c780af019a) (w 0x21c00e810519ea 0x58c404416980a2 0x1440b481df02ea 0x742c787110572)) (q (w 0x61626583ae82d3 0x1c4422b80971559 0x9bc35186bf0b1e 0x34b42ce8682812f) (w 0xe14055858305be 0x4ec344806b0af2 0x18bc2178641030a 0x1dac15c855d0c66))) (q (q (w 0x270c3bc87bf061a 0x33405340ab84de 0xfbc06240a78572 0x2ac09d88f7015e) (w 0x7415c80a70bfa 0x14404381690bee 0xf9c2fe81de80a3 0x1c4415c816900a2)) (q (w 0x14600e80870b1e 0xe1403582c10415 0x22bc45284d91142 0x3732053c087115a) (w 0xf944e88a01081e 0x2ae344802300e2 0x31645a82cd06c5 0x1f4409b83f30a75)))) (q (q (q (w 0x31405388a118fa 0xae445788b10bd2 0xc342c7879d0f06 0xb400e80870f7e) (w 0x414530401d80a2 0xae42398e51018b 0x21c00e86a30e06 0x248c51587e2819b)) (q (w 0xb8419c813791ae 0x9c728818b06ae 0x5ac0388d8501aa 0x1a84082802319ea) (w 0x1a8c38180cd0cc2 0x1efc186826f04b2 0x21c028802d003a 0x33405583e6819b))) (q (q (w 0x3c016801d04de 0x260439d82b900a2 0x7604387bf061a 0x296419a81f5105d) (w 0x15f40e882e9012e 0xe4413c849e80a3 0x102c66c81e70946 0x1f6a055c2e90eae)) (q (w 0x3a0409440cd9676 0x47c39480e482d3 0x20c0c7411f87ca 0x1f443fa8dc319ea) (w 0x229c0ec8cd505ce 0x21c457858f0f06 0x192c10a41859162 0x4b20c2c8b1030a)))))) (q (q (q (q (q (w 0x28c3ed8a410156 0x1af436683e500fe 0x47411f819b15d6 0x91c125825103e2) (w 0x16344fc8aad009e 0x1afc2c7818b066e 0xc3413782590d46 0x74417282e10f7e)) (q (w 0x91c0f88aea809f 0x1c9c2c689f90102 0xe4c2a4804f0286 0x13e276857d04de) (w 0x1fc1658a750fb5 0x2bac0d8807107ca 0x91c12881f1047e 0x1a8c381858d13f2))) (q (q (w 0x1fe13789810e76 0x1c2457580810e4d 0x16344fc824703e2 0x13c09d807f0286) (w 0x21c00e84ed0572 0x1f1a027c18504de 0x32ac12886411d76 0x1fc040802680ff)) (q (w 0x91c0f8870915d6 0x33d419b858d13f2 0xb7c17384f9020a 0x13c0e885f700a2) (w 0x21c276818504de 0x1e8a013c01d0afa 0xd542518503167e 0x22d420185930b5a)))) (q (q (q (w 0x169c2c787ad0572 0x22c404388af004e 0x14ec0f284f8809f 0x13c450810f18fa) (w 0x1e0c45788b10bd2 0x9c2d380870b1e 0x13e406282ca809f 0x9bc0118cd70362)) (q (w 0x13b43518703009e 0x9c007801d010e 0x17a41a08234803b 0x14ec26e8556804f) (w 0x1194328404f85c6 0x35415b82bc8157 0x2cec67a83e5018b 0x228463e87d1021f))) (q (q (w 0x22bc2f482b9059a 0x7c404f412d810e 0x1e8c13887d1048e 0x22841fe823118fa) (w 0x1e0c381812d009e 0x4242c786a30bd2 0x22c404388af003a 0x8bc09c404f830a)) (q (w 0x11cc62d409f8286 0x21c15c858f0e22 0x3140b6412d809e 0x11cc062c11f02de) (w 0x4b435187030572 0x21c0624139810e 0x23ec0b282ba818b 0xcea0c2c2310c2e))))) (q (q (q (q (w 0x62625384ab094a 0x18244b1804d1d61 0x10ec28a85090a2e 0x62c6f987990f42) (w 0x260439d858d0cc2 0xcdc2c787ad05b2 0x258c1e2860c809b 0x50c0c2813b0312)) (q (w 0x24ac40488d90c46 0xb9416c804d10ba 0x318c3ab87ad05c2 0x7415c858f02ea) (w 0xcdc09c8661010e 0x13c00e8449009e 0x13609c8661010e 0xd5c3cc8267000d))) (q (q (w 0x35c2a185090f46 0xb640be818b0bd2 0xb42c787ad066e 0x1c04f8958800f) (w 0x1e07081830786 0x260c12880d50199 0x135c1708267131e 0x212c48089090d6e)) (q (w 0x3842c78711000e 0x21c09c8661009a 0x10ea003c04f003a 0xb6440388090fda) (w 0x58a026c33702ea 0x1eb402640cd8b1e 0x1c02780cd0b1e 0x740968661010e)))) (q (q (q (w 0x4b622281e8809b 0x4e63f181791051 0x58e3f0881d0fa9 0x5e440d881d104d) (w 0x7e20b1c02d02c6 0x4743af8a97008e 0x2cec67a86eb01c6 0x92c302809d0d5a)) (q (w 0x244c4c783370afe 0x1eb43ce87110316 0x1c0c087417d8b1e 0x66a087c0870d46) (w 0x2741258251030e 0xcdc16c898f0afe 0x1eb43ce8711029a 0x147400141038206))) (q (q (w 0x9443ea87c903ee 0x27408682d908d2 0x40c61480d71956 0x14f4088817d021e) (w 0x62c15c8473000e 0x1e0c388801b009e 0x1342c787ad0f3a 0x140c24d4003810e)) (q (w 0x2b6c757844b0736 0xc087833705b2 0xae4239800f000e 0x1eb400d804f0316) (w 0xe043804d0b1e 0x2afc3f2809f09c9 0x11cc001810f0037 0xe02680870572))))))) (q (q (q (q (q (q (w 0x4b2044c0891a41 0x200419c409d89ba 0xb84173809d0126 0xfcc08782df06ae) (w 0xc3308007003a 0x21c0c5858f0e22 0x263a049c04d009e 0x190459c409f8c0a)) (q (w 0xcdc06b869f013e 0x1c4426e85530a06 0x99c3cc40d78f5a 0x27c4c789830bd2) (w 0xcdc16c818b0e22 0x201a04fc58f0f5a 0x27c1ab82e7151a 0xf2c12a82e307fa))) (q (q (w 0x1c027809301ae 0x1e0c00e80030cc2 0x21c026802d0b1e 0xb9c04e8808809f) (w 0x13c00d810f05be 0xc0268007003a 0x258c1928c1e8007 0x7611786e6800f)) (q (w 0x228c78781bb0c49 0xae445a8593114e 0x13e19b8096809b 0x173c30e404d809a) (w 0x7c43d585e70d32 0x307c1238dbb07c6 0x163c3ab871106b6 0x32438c86868127)))) (q (q (q (w 0x22b404982e70fea 0x21c15c88af114e 0xf8a049c003009a 0x27e412381f11b76) (w 0x24c13780978b1a 0x13404380030572 0x8942a9404d8b4e 0x29a42518c29048e)) (q (w 0xae445a859308ae 0x11ec6d940938006 0x3240888ad90a5e 0x36ec26e85530792) (w 0x2b2c16f82470fea 0x11b46148c63141e 0x163c388804d0126 0x13a049c003010e))) (q (q (w 0xae4049826f012e 0x121a027c003010e 0xc05384010792 0xc34027802d001e) (w 0xc2049c04d0f7e 0xfc728841305d2 0x13e4082816b01aa 0x13c04386a30e06)) (q (w 0x11b435240318126 0x20402680030802 0xc4049804f0046 0x39ac34b895e8047) (w 0x115c61487191e1e 0x1c4415c88b5059a 0xf8a018c8a70b1e 0x1fd201fc2890be2))))) (q (q (q (q (w 0x2c741a68cff0072 0x128c144803f048e 0x229415d8b9f07fa 0xae445380310462) (w 0x207201cc0030046 0x2284452813b07fa 0x91c11883750b5e 0xae422b8a691852)) (q (w 0x1360018087115e 0x11b4614861106b5 0xc01c804d116a 0x22b42c787110046) (w 0x14c411888fe8073 0x92436d87950156 0xb9406484250fd2 0x21944868c0305c2))) (q (q (w 0xb645e0858d18b6 0x8c001804d866e 0xe42c787ad0e22 0x233c619859a809f) (w 0x1b04038804b13a2 0x2d5c0e782a90486 0xff411889810e76 0x2a5c08e8023007e)) (q (w 0x13c6dd83e303e2 0xae42c682470006 0x12e01c8337010e 0x12c3ff84e10ff9) (w 0x8c027823102ea 0x48c47f404b8072 0x20341f683c9105e 0xc04382b90a1e)))) (q (q (q (w 0xff440e87f8809f 0x4ec40288070ffa 0x5a40668231007e 0x316c12382df009e) (w 0x12c5e081750b1a 0x1c4401180030572 0x1a8c35f858f0f5a 0xe404389810ea2)) (q (w 0x2f040ba804e8073 0x13e08480388097 0xba452c80c902a9 0x7c43874093818a) (w 0x47415e8035063a 0x3140b6816f06a6 0x1afc38182b9023e 0x13c01c80870d46))) (q (q (w 0x1f440bc8816806b 0x22b40a780c907da 0x13e00180350072 0x19b41f680c90271) (w 0xb449188d7070a 0x10a460385ae812f 0x11ac1328156813b 0x9542a989831d12)) (q (w 0x6ac21183ed044a 0x58c130409f8b5e 0xfb4233809e814f 0x16bc1fe8231014e) (w 0x25c016800f0572 0x25e04e89810e92 0x263c17484f114b1 0x1c4404e8097048e)))))) (q (q (q (q (q (w 0x21c011804f0b1e 0x13e0018039006a 0x137411c895d1039 0x6bc13084050272) (w 0x270c15c846d013a 0x8c401c802d010e 0xc01a8023009e 0xdd4176813a8047)) (q (w 0xc422b8c290e32 0x1c4401182b9116a 0x1a8c381858f0f3a 0xc600189810e92) (w 0x163c3d687110099 0x8c01880510006 0x1eb4388804a806b 0x1d4435186bf0b1e))) (q (q (w 0xc601a80311302 0x205a01ac0930005 0x1f443fa817907da 0xaba01cc09d02e6) (w 0x3c15c813907da 0x224130404b85d2 0x13604384050c32 0x32d421e812f0e2d)) (q (w 0x11dc23582650362 0x154c4c182c91d12 0xfb41bb817b04aa 0x10740d5804b009a) (w 0xae404e85af07fa 0x1cec35f87ad1386 0xb400789810ea2 0x1c444c782470776)))) (q (q (q (w 0xba40bb82310b1e 0x1c0c01a8039066e 0x21c00186a30062 0xfb440640398046) (w 0x2743f4836b02fe 0x1a8c38180350072 0x31ca018c0310006 0x3545888bc5071e)) (q (w 0x307c16484a3048e 0x1a8c38185b3000e 0x21c2768ce70362 0xd601880230006) (w 0x283c3e8841709c5 0x91c60389631332 0xb94720813f0946 0x229c0cc803505be))) (q (q (w 0xc400188391152 0x8c00180cb0046 0x138a01ac5a70062 0x179c34d84ab1706) (w 0x2674320813b0fa2 0x91c5bd86370442 0x1c6318c1f0946 0xc401180030572)) (q (w 0x21c2c787ad0e22 0x33fa003c8a91072 0x26841fb8b1d01da 0x1fd43958529086a) (w 0xb7c1738e411d72 0x16cc04388a7000e 0xd400180230062 0x2f1201cc7af000f))))) (q (q (q (q (w 0x1cac29481a50b2e 0xe416f8e411d72 0xc0188087000e 0x1cba003c0350046) (w 0x394676822f0d56 0xd4003800f04ba 0xc400180230572 0xb9c2c687f4800f)) (q (w 0xc201acc1f09ba 0x8c00383bb0b76 0x56201cc003010e 0x343c0d58247006a) (w 0x21c01c82850a8a 0xc01180310b66 0x19146394035800e 0x3c23a87b508ba))) (q (q (w 0x16cc00383bb006a 0xc01180870062 0x1f8c0bf88068007 0x1d445868bde800f) (w 0x1de43df830d1302 0x37ca011c4371386 0x1632018c92b0c36 0x2ca414f40358c0a)) (q (w 0x17a428482bb173e 0x22c445688a7114a 0x1eb43c188a9115e 0xbec0e340398b1e) (w 0x2441218205082a 0x1412025ca0d07a2 0xc44c87cf0836 0x1f445768216809b)))) (q (q (q (w 0x271429d404f9162 0x213475a882080a3 0x1d441c1408781ca 0x9e14c80268113) (w 0x13043e786170fe5 0xfc42c782ad0c1e 0x24e0018899113a 0x128c1bd89ff00f1)) (q (w 0x1c424e84a10286 0xa8c07786530b82 0x25e08c80fd141a 0x59455c8dc318d5) (w 0xac425688d50b96 0x25c01e88dd00f2 0x2c6c3f440798126 0x228c0758b3b013f))) (q (q (w 0x102c5718d6f1b56 0x24c04b803d00f2 0x153c6c2852480f3 0x13b401985cb0012) (w 0xbdc6e18808814f 0x1c9c6b7866b02ca 0x24cc0a182330626 0x25c01e80a700f2)) (q (w 0x1a2c23f40798126 0x1c442f540938006 0x5c44280790b1e 0x22646598093112e) (w 0x29426440938006 0xe62026c003009a 0x258c251849f06de 0x1e41e88b4b01fa)))))))) (q (q (q (q (q (q (w 0x25e04980fd01a2 0x91c45089b91199 0x128c1bd823f13fe 0x1a2c24e84a103fe) (w 0xc243298071051e 0x25c506804b0dfe 0x3f4068807907a2 0x131c40d404b8126)) (q (w 0x23441f286bb0de6 0x12c2058165107e 0x137c789404b8126 0x2ac204bcdad1866) (w 0x239c2f28827003a 0x258c31a80970576 0x1cec2c787830eae 0x1a9c78940a59302))) (q (q (w 0x5946f983e51866 0x3cea053c40b0b7e 0x258c05284c5027a 0xf42c78711014e) (w 0x24c03c85c90096 0x1aec15f87d48097 0x9443d082090652 0xe6c2b6826d066a)) (q (w 0x32b46318c1f0416 0xb7c1bd8399147e 0x19e4340849f0c82 0xc3425184630bc2) (w 0x1efc4b186350e76 0x3f4545842f1302 0x113c0f186bc8157 0x59405540c581fa)))) (q (q (q (w 0x116406086f307ca 0x2d2c32981b1018a 0x12c03c83d11516 0x2ae04980fd01a2) (w 0x305c24c86770939 0x3f40558a0d0da6 0x12c27680790126 0x258c04b863480f3)) (q (w 0x2ae0758b3a812f 0x1e404980a7012d 0x111c127829c812f 0x15bc25580a50b86) (w 0x102c14b8ae31aea 0x1d5c3c1876b012e 0xf4019858f0f7e 0x24c02584ed00f2))) (q (q (w 0x283406284588097 0x1e606880fd0b82 0xc54040820515d5 0x316c04bc24705be) (w 0x2af2062c1430b1a 0x32e06a80eb0506 0x24ac4b481b10b82 0x33742c78711018a)) (q (w 0xf446c88b1124a 0x24c025814300f2 0x1c9c18984ec819b 0x33450685650066) (w 0x24c025814300f2 0x2414227838c8097 0xee2049c003111e 0x1b4c15182df07ca))))) (q (q (q (q (w 0x24343df876b0126 0x223c07e8079072a 0xbdc33840938006 0x1f6c0558d9f0ffe) (w 0x33648687811286 0x229c001888f027a 0x1e743c18711119e 0x2424049803d0b1e)) (q (w 0x1bd418a40d78096 0x91c12882df0fb6 0x3be1ca858d18b6 0x128c2c6860b0bd5) (w 0x6c42e080d5157a 0xe1450f89690b06 0x1c4446788a7120a 0x223c3df876b0b1e))) (q (q (w 0xca081c9070006 0xe54077810309da 0xf42c7871101ae 0x223c45389090126) (w 0x132025c0030096 0x3fa026c04b0522 0x35e2e580939b0a 0xa8c0f680810e2d)) (q (w 0xa4450683f50da6 0x165206bc0fd01ae 0x13407e86ed014e 0x24c69f41038096) (w 0x29c31a8a310166 0x1342b580fd0206 0x2a2407f40938096 0x1b7a07fc4071516)))) (q (q (q (w 0x2a2c4f8842f17d2 0x2044f8410381fa 0xfd4082c2a31b0a 0x12c02680fd0126) (w 0x224441a843a809b 0x32cc14888971ade 0xf40258003110a 0x9fc1224093809a)) (q (w 0x3e46c2831505ba 0x172c004800b0a9e 0x31aa084c04b0126 0x43e60f8b6115c6) (w 0xa8c37f84ef19ad 0x91c0874119941a 0x3ac1878d9f00b2 0x28341fa811901f2))) (q (q (w 0x24c026803d0212 0xbec12241098096 0x1c8c18a854f1b0a 0x4660258290821f) (w 0x29425185eb0c99 0x163c053871112c6 0x1340498109007a 0x258c25185ea8247)) (q (w 0x29c01c80310e22 0x12c08486610b1e 0x3cea018c1230232 0x258c05284a30bd6) (w 0xf42c780a70e22 0xc4075804d0212 0x13bc12d40318126 0x20404881fd1ca6)))))) (q (q (q (q (q (w 0x41407c8d190e2e 0xc450683f50522 0x12c02680930212 0xbdc75a83648063) (w 0x2ac7a088090e4e 0x35c01e8d6f02ca 0x22640a1804b1266 0x40a01cc0030062)) (q (w 0x1d5c18a874d0012 0x1424106854b05be 0x47404489b08013 0xf9435d86f31056) (w 0xf0419b800902ca 0x50c07e80ff11f6 0x130c577400991b2 0x129462d86230602))) (q (q (w 0x1db438d87570506 0x1f04351858f03a6 0x2401e8cdd0196 0x23644588917124a) (w 0xe402580031132 0x2601881191256 0x7f42198dff04b5 0x1c9c68c80810122)) (q (w 0x283408280f901fa 0x50c01c81190012 0x2600180311132 0x185c410841f0ffd) (w 0x3343ed803d0d76 0x28b438d879d0f02 0x24343e086a30b1e 0x233c4538003111e)))) (q (q (q (w 0x1c6c07789068063 0x240445386a30876 0x12c01886611096 0x244848003111e) (w 0x31743bb85d48073 0x24412381f10d6e 0x20402c89070ab6 0x3f442687371a32)) (q (w 0xfd4506810501f2 0xc004888f114e 0x37d2004c0390096 0x169440a87ad0a06) (w 0x221402d889d0b1e 0x1e201cc0090006 0x3c445a404b889e 0x12247588810809b))) (q (q (w 0x1f043b6859f1a4a 0x1a2c0578035013e 0xe4025803d009a 0x21046cb8abc809b) (w 0x3e407981470e46 0x2cec67a80ab01aa 0xe4025803d009a 0x75412887c8809b)) (q (w 0x3454094804f183e 0x30c0608dd305be 0x3f45458b3b08b2 0x1c6c01c800901a2) (w 0x1f42027c04d0d46 0x22d445088ad0e2a 0xc4c05180148113 0x286c01081b10092))))) (q (q (w 0x1f641c28c4f0e3e 0x15dc2c682510faa 0x26043a887491376 0x1f043b6859f127a) (w 0xf1c1c580c68043 0x2dac1ea821f0832 0x35dc50786130046 0x944318855d044e)) (w 0xc3ea88d7119a 0x1c6c3bd8a2d1386 0x1db42cf893d0d46 0x238f82))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136351992373368),(1,1523767),(2,9187320822454533054599),(3,1053925885352951841),(4,131956429242400),(6,8523359631341660733606),(7,1761313),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(11,119309226369078),(12,616566985867966638719412650016),(13,131951059927073),(14,126454374539366),(15,1121528812595183789),(16,2620634317460314647649713686713531402690191392),(17,21376892480385104564209985781072976851292045926432),(19,7464223873909345674024313214599202),(21,109962371203209),(22,704545),(23,131953946189936),(24,9150621011632018301024),(25,1040455773099319411),(26,8633724806971932500000),(27,1040449174217523315),(28,9150666026737302659104),(29,108863933186183),(30,14362820694),(31,9187564042675350323376),(33,62871522002217068389302406),(34,72846303865313608063664160),(37,8486488680434771615859),(38,614090803521214158587535695904),(39,614090803521196144189026213920),(40,6862886936934072401953),(41,517963990832963606),(44,11812520075),(45,123707273224246),(47,13624287371),(48,1941675),(49,7453281838030795161739),(50,47834259308566),(51,1121499123834839191),(52,93469629595697),(53,111829881547431942942285874),(54,12214255649),(55,62871669594184056575180936),(57,30511612167709800151641673470340260763679257591842),(58,842272646657892496),(60,968376186748158067),(61,75264487744113822135902359),(62,127005405356167),(63,5050877119942845230218326355353624),(64,1171595),(65,986390583378493498),(66,9150620989089882620001),(67,67705454366216860805111836),(68,111230326025536622551769146),(69,136897050124345),(70,9150625494890412605555),(71,1228935),(72,127005875323022),(74,247613398103517349159771635746),(75,1058446527544369201),(78,16175079569),(80,100063209406518),(85,12282175633),(86,16174629009),(87,8486150854381987651616),(89,10537320587),(91,66498742439654141279289496),(94,100617260679225),(95,1035928528602734689),(98,96722921064772239823953952),(100,16174489745),(105,296761785104262134830914751935056557793395),(108,16174653579),(112,128657893703713),(114,123155504037921),(115,72844274430684240670031904),(118,16174686377),(123,972895731307700371),(125,1761415),(128,963870386017198219),(130,127005875159186),(131,1532018),(133,132506184810529),(134,4026990640),(135,9187514477236764885094),(136,1253511),(138,522480784801194034),(139,12550774955),(141,856729468851422489244722987090),(143,15033557025),(147,1085491219885908082),(149,684626315781218328),(155,70730646598310188976627726),(156,1053928084376207393),(157,14362787926),(161,16107331696),(168,544998784414605372),(169,50031738830877),(171,1099004767009914994),(173,837755297832828960),(174,114859759901114763456241696),(175,66524480462880),(176,9187564044875917443243),(178,131956428898385),(179,1053928081825964123),(192,9150422813663176695866),(198,8043483056850581782560),(200,91819019944070),(201,75264524655616365983866994),(202,98416089710726),(203,85216178167858),(206,92918531571846),(207,95117554827398),(208,99515601338502),(210,14228750536),(211,1042420474522404676952757035030),(213,132506252378321),(214,136904298930380),(217,98967925956747),(220,1324087979945549830),(222,12282306727),(223,517976086736068650),(225,108208048306892169431007289),(226,104580717454776699510505498),(227,69822329100303200804716659),(229,69521278227975674916429878),(230,11878727712),(237,1085493966584332461),(238,1121528813870080169),(240,15705358563),(244,1121520016770629777),(245,547234787217611050929297162374),(247,128103306305670),(257,12415631392),(258,15771984011),(259,1116992773347049504),(261,70730646787462470421659686),(263,102815814008966),(269,1841990940500246534),(278,1121528813870252205),(279,1286283),(280,1794162),(283,11879669903),(284,8892366595147625709601),(285,11476983951),(286,96768433111182),(287,11812552870),(289,11812520078),(304,981870490338148385),(309,931005871798895140596576010295),(314,17377065107396725235215872413134773559489896203139951542550534),(315,282280554095039643588122443794),(318,1121514516997644435),(323,100617327632498),(324,136905372598441),(325,56826413423925238221193362),(326,74053569468954403721560179),(328,1925234),(329,1117024659453141020),(330,702645112874147868),(331,1612415116274950179),(333,819741454247182390),(338,123709286916241),(339,4543789636708503741462465124884512),(341,98967859069096),(345,5030631860934665988127091226755104),(349,53332421509152),(350,1053944578527420558),(353,11409670193),(369,136904298856605),(373,98967590625448),(386,6641602578040793202721),(388,127005875413142),(389,67707889516590669651984416),(390,3449203),(391,1116993322700849286),(393,15771943051),(394,101167351873674),(395,544998783004925981),(401,106394622692985978231570464),(403,3800425643785434095641),(404,1837523629186318408),(414,9187307264369066508317),(418,132506654916777),(420,12986944724889504055321),(421,12685099164),(428,1261707),(432,83569393541144),(434,8855274910680699306016),(435,6936868843000473018281953585455155),(436,15503540359),(437,1116978479159509025),(440,136904298946705),(442,132506252402845),(443,123709890822301),(444,103371644061172647422779414),(452,136354878414968),(458,1121519464799690848),(462,132506923147430),(464,114859759901112006355673120),(466,481935193277063238),(468,1630361895557636173),(470,74961665925842512922214550),(472,517967839459205205),(475,74961444114490435496763417),(477,1085496168560730313),(481,123155503128600),(484,132506252435609),(485,85772108693537),(486,69521278227975674916429849),(487,132502762373262),(488,1121498574078943347),(489,7708172398804352223777078184206395),(491,2028471242300452216018334853971974),(493,9150670557824788332686),(495,109412029935226482185691215),(496,1085494515870269575),(498,1187983),(500,851283145722757277),(502,132506251927705),(505,136904298438801),(506,127005875134578),(508,6752183903911110189082),(512,136905372737755),(514,15385638519645821698126),(527,1441218405171699737),(528,299613227610234533879222730786),(537,9187518997881440100524),(540,7018293122932747845498288541982746),(543,94018781536390),(549,1080987620392665232),(552,5534532185501446299665),(553,8633913996644156047532),(554,1121523865665241272),(555,1441218405239021600),(557,132503232209073),(559,846825948315481241548315213846),(563,136351656902713),(566,136905372737693),(567,9187564043223227007144),(568,9150125551345268908114),(572,846826250805483333048840445974),(576,6937198172229634782358807857717270),(577,114860719424482289627127837),(578,14698127495),(581,299616250256924056167893393440),(582,1540279456911474710),(584,34714700478037713882166367519380580743122765758493),(587,1711429987989159965),(603,1630361895557357613),(605,1116979029653635192),(610,136904701304985),(614,594281947880438504288783089696),(620,69521278245990073358565398),(621,5276250746872016855119),(624,1121449639636590624),(627,9150404814659709632569),(628,7708172398803540567059825733099544),(630,15705333875),(633,12765664863547799822362),(634,1558296054712582170),(635,1558295504352788506),(636,128657491705971),(637,871584749913169902088208703520),(638,347),(640,9150404794864540024864),(648,59488003666212613389503346504907972711),(653,12684992654),(656,127005942538390),(659,102265050824736),(660,136905641074802),(662,103371643597288691664085014),(664,63778184716348),(665,106394622413788640529014816),(666,123323420653510604347793440),(667,9187496482082192269426),(668,351604291002770912147912523802),(671,1121523865061326963),(675,1121528813870047413),(679,12282290311),(684,837770146072289395),(688,101167351881842),(689,12684034080),(690,1040433780785995891),(691,1062978720112394410),(692,1761467),(698,11409866894),(699,1499271),(707,7708172398803540684155615067988022),(709,7505108120034717828284770050531426),(710,3959816224),(711,413),(712,136903225057395),(715,11878752288),(716,9187519003930700210345),(724,1715924790516776992),(725,616566985868115293249096302707),(727,132506252345520),(728,279804675123381625397363220514),(732,1121523865665069209),(734,129204227285134),(738,74962293200719305290121384),(739,9150666051479267508390),(741,9150666050926625734753),(742,134704403030131),(747,134705007009907),(751,127558852591799),(760,132505111232683),(762,277331515939561726010775109666),(765,72845455022314853686009888),(767,9799065616),(768,131957301805228),(778,5755929149781794578492),(780,7708172398803540567055427149717520),(783,6715317436811498143776),(789,74961665939322519102947388),(794,53332488618016),(797,481935193209544730),(798,53198934853679317580349574),(799,127005874421792),(803,70730683757550851753033870),(806,8080511656285356638240),(807,5030607100018075646784503116882017),(809,7785363769252576936051),(810,8338887703498350567538),(814,981870490875019297),(815,70730646931577661048053802),(818,837770147146031219),(819,4464548965585208705056),(820,487333201014085295931335507339718292848680),(823,1116976276444995662),(834,129208052793483),(841,1666451723256750181),(842,856725237389530740534217719834),(848,1794187),(849,432),(855,7708172398804647650946117236842525),(857,96768433021074),(858,15089887040847405711394),(860,3449143),(863,3547451),(864,132502762340498),(865,100615448543370),(866,11812397191),(867,1116992773346951200),(868,1080966175620202557),(871,12147900559),(872,12550799499),(874,101167352119462),(876,102815948218510),(878,132503433461929),(880,10335993995),(881,3186983),(882,132503433453707),(891,1049465169229775018),(892,11812429963),(895,127005875388566),(897,3547447),(899,3416379),(901,132502292406414),(902,1711434386572542012),(903,1035927981263011974),(908,102265118728250),(909,3547457),(910,819739804778512417),(911,4243215057748501389391),(912,1008886590141939745),(913,1035908187906162790),(914,12683968544),(915,1080944184179867760),(918,702641815480746012),(922,100953275899619970961244239),(925,3514703),(927,960738189015586722443776229393),(929,12322888959833724805134),(932,3514711),(936,3514715),(938,1116972981198831736),(943,1053922586415644778),(950,3481959),(951,4464630029825859649565),(957,3481963),(958,100616790794378),(973,32439351377949),(978,109412029908202684592807978),(988,8634112117639532363818),(989,1400971),(991,420),(992,424),(997,1121499123901980838),(1015,684627416971264024),(1016,9150593986729276547159),(1033,15101263965),(1038,3948067152569081397327),(1048,13208413748962376736809),(1051,819735405792378934),(1054,14161199251),(1056,80273610948686),(1060,981864992377716826),(1062,1008886590141939808),(1069,1441184320109936669),(1075,481935743771099215),(1093,1441218405171724313),(1135,59487983428382150590640564383324520527),(1138,14698127510),(1190,3449209),(1201,53332220182560),(1204,517972787932479526),(1205,66527433523256),(1216,428),(1217,30790016974870),(1221,1396182408629731366),(1226,132506722082992),(1239,963850593868234838),(1241,819735406127923254),(1245,3481935),(1249,416),(1256,827014676889565655717609332750),(1259,3449175),(1262,62126433763345),(1264,9150593984536427307062),(1265,32438814482449),(1266,3416445),(1267,136904298651801),(1269,12550611091),(1270,12322888955985366491143),(1273,102814740168794),(1276,3959832618),(1280,6774919088359793276237139554197518),(1285,8486484121853924925523),(1286,15503646887),(1287,4026925088),(1289,1035930179346415677),(1292,128653330300989),(1295,8634112177563386011744),(1298,7895909108658951815200),(1301,4169428079254035374094),(1302,3481969),(1304,123159933321309),(1305,131957301846188),(1306,132506252288153),(1311,63779392733266),(1313,1121496924475826326),(1323,80273879416966),(1328,1261591),(1330,32989308665882),(1345,3288653839),(1347,702640713217277984),(1349,1035946125889290374),(1355,32989308600346),(1369,14698004619),(1371,136903694032953),(1374,463919145969901590),(1375,1080947483117223969),(1379,846820508149126327687409426454),(1381,32989040082969),(1385,10335953035),(1387,106394622693016218626695200),(1388,15101264077),(1389,1117016417008984216),(1392,36574249231379233027620896),(1394,15101296841),(1397,11812552846),(1398,1116994972370288697),(1401,14564253847),(1410,53332421525578),(1412,127007620407462),(1413,175925618802717),(1421,62126366654481),(1422,16174686381),(1427,12618036865013211848726),(1431,1085494518957400233),(1437,1228945),(1442,1441278886632980512),(1445,8855486620552029077654),(1447,111229809129352856005836879),(1449,1121530462130856089),(1451,10336018567),(1462,84672664125494),(1463,1630431714076123171),(1467,1044962122311319752),(1471,12282183827),(1475,1711431636585504828),(1477,7302553858654636807934968194465862),(1479,10469621821),(1484,1121528813870096557),(1485,1228939),(1487,53332421574688),(1491,1842027227269890082),(1501,8117522241875204046988),(1503,321),(1516,123159598211216),(1517,517964540790104090),(1519,12765664862997775466522),(1534,9187564043226314358984),(1538,14020070494802197045277),(1539,16174686353),(1547,127558852821175),(1548,12618090910408166268998),(1551,3758489632),(1556,12483526717),(1557,12349530259),(1560,1711431637659377756),(1569,846820506821127387566534443087),(1575,103367400792108542871592982),(1579,96722330548270654896406560),(1580,12282175630),(1581,175925820325920),(1585,4026990624),(1596,9150404798711757217846),(1598,1657386792527716369),(1600,175929981050912),(1603,1441184319908610073),(1614,282280555164959807612756787240),(1620,12550643854),(1621,63779258589244),(1643,1040455773099180175),(1646,1080990361923018823),(1648,100615448510550),(1654,123155772473377),(1657,13577312602188029493265),(1658,1261713),(1659,12550643862),(1671,1085496168627437740),(1674,12282183833),(1676,1040455773099180166),(1677,100616455241875),(1679,6368939089060312379133258705018920),(1682,886401642377635721902182555727),(1685,85767141957691),(1686,981868287690743863),(1689,487322567697236210098364656279447784841295),(1690,1013422628717961364),(1695,968374534997622918),(1699,1116971880478941265),(1703,56826413423925238221193367),(1704,8634112154473641828406),(1707,123155772538913),(1712,121510666248348),(1713,123709689503900),(1714,15100256345),(1716,8634112156672665083962),(1719,544988887064903712),(1728,12765628834750780792858),(1730,1171591),(1736,9150548930945954291766),(1739,74959009283906837427200087),(1740,74962293200719306162569384),(1741,828762946549137542),(1744,84122774093878),(1745,12282282131),(1746,131955691233424),(1748,120407731691654),(1749,1117015867252736089),(1760,126454307012669),(1765,13208386729564038815782),(1769,12282208403),(1770,13208337187767973437478),(1771,14698340499),(1774,62126366629905),(1779,15100256337),(1783,91819288445062),(1789,1932094823784333338),(1804,124806650757288),(1814,7859263338288086687922),(1815,1116992770998689846),(1822,136903225057464),(1846,67707889381477186628796509),(1848,47153494062834282639663137),(1856,136904298659993),(1875,282280555275775397087943393307),(1880,131957099700302),(1882,10537279627),(1892,1657386792259280913),(1901,9150548933144977547322),(1902,10884029392041627942946),(1915,539769061058762446553242501160),(1934,14020606488578863251516),(1952,12282110087),(1963,8486484144393913065499),(1964,842273747645841542),(1965,8855121769051915493463),(1967,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457762 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x840118d25169d 0x1f043b68a2d0b3e 0x237422887e88043 0x2012010cb3b0042) (w 0x283c17b8a13003a 0x24a43f08251183e 0x28b459d80890042 0x19bc296401d8f82)) (q (w 0x3d7c5634021919a 0x117c01083850902 0x1a4c00e80d501d6 0x1d24186804f007a) (w 0xe402689810f7e 0x90c6c28726803b 0xb6a011c14300b2 0x8c1238c1f05be))) (q (q (w 0x3ac7ad8abc8093 0x25a40d8804901aa 0xf466e868b1256 0x249446c80390096) (w 0x37ba026c01d1266 0x313c06a80490a9e 0x13447d8079007a 0x236449289810e92)) (q (w 0x7601c801d0286 0x132c2c585910aa1 0x57201cc7bf061a 0x163c01c87110f5a) (w 0x12c34588851aa2 0x2400e80030996 0x87c1778edc8073 0x31f460f8a0f0372)))) (q (q (q (w 0x1f44128840f13da 0x20c2dc8cf50fea 0x160c332859d0b46 0x1a2c1058d690362) (w 0x22a444288a1070a 0x26ec51680031072 0x70a026c7c10eda 0xe14345885b1aa2)) (q (w 0x16c00b8889102a 0x1c6c3e0876d0006 0x18a4032404f8d46 0x30a41c28a651956) (w 0x4d40a388410ebe 0x35407c80f3023a 0x1f5202ccb3b19ea 0xdcc05b40839636))) (q (q (w 0x112c57285551a2a 0x1242049c523026a 0x1f743e485a10c0e 0x93c12582510b06) (w 0x30a401a8a0f0aba 0x20c14b83850126 0x134027868b00b2 0x1dec3b6803d0012)) (q (w 0xe42c787ad0f82 0x51c3914039803a 0x2cec67a80f901e6 0x9445098a0e809b) (w 0x1343f08093009f 0x240018039112a 0x221402d85868073 0x1afc2c787ad0006))))) (q (q (q (q (w 0x1364c087510d46 0x1664248c4f1081 0x16402a85970c79 0x3cc07e803d09b2) (w 0xf9405580d501f2 0x26043a48b3b19ea 0x14fa041c01d07a2 0x1e407e80f71696)) (q (w 0x307a04fc3d10996 0x94476484a3156e 0x228445287d10e3e 0x1142051c58f0f06) (w 0x3e42ac40a581aa 0x21040528014814f 0x566e9822f00b2 0x2963ea8d2b13b9))) (q (q (w 0xcd409283f910b5 0x19ea05bc7d90f92 0x1c42ce82df051a 0x9445158ec9183e) (w 0x163c3c18711016e 0x1f62061c0a3014a 0x354627881f1bba 0x29c00a80a50186)) (q (w 0x20c04f803d0146 0x744c08749009a 0x2da026c0390012 0x3f46e98b3b009e) (w 0x22b4001889500f2 0x16c2027c6a30e36 0x12a42598a0f077e 0x284c24684f7190e)))) (q (q (q (w 0xfcc06a811d100a 0x225459d8cf50156 0x243c42a88ad0006 0x1d24351871b11aa) (w 0x282c05789810ea2 0x23dc456804f007a 0x740048039009a 0x313c55988fa803b)) (q (w 0x25a40d8804901aa 0x31466e80811256 0x1c4401e87490e4e 0x163c03c8981014e) (w 0x22c40a188d9124a 0x76001801d1132 0x33d407c8147061d 0x7411840399676))) (q (q (w 0x4942818dfa8093 0x205415989810782 0x2224148888d112e 0x24001888500b6) (w 0xc3a026c049003a 0x374c117804f8aee 0x3b6c57686708107 0x167c59d80ab01fa)) (q (w 0x27e45a88ad0112 0x17461482c306b9 0x33d41f280f30296 0x20c351871b1676) (w 0xd7412886188147 0x1afc38d8c29006a 0x1d442c787ad0d46 0x20c05180359302)))))) (q (q (q (q (q (w 0x28b42c7879d013e 0x12400e82910f82 0x7cc64e40a3809a 0x54c17884f714ca) (w 0xd740eb83c1024a 0x236447d89331256 0x20ac1b289171162 0xc04180a30d92)) (q (w 0x26043a886a30e36 0x74024804d0522 0xc33084cc809b 0x28e026801d0522) (w 0x19043af8c310e4d 0xed428186790076 0x69422583ab0766 0x33c1978d35035a))) (q (q (w 0x369416f830118c6 0xfcc11782e3062a 0x1eb400482911ba6 0xac11e403b8b1e) (w 0x15402e8d630132 0xae0408cf50156 0xd612880350fa1 0x22c447d83d31255)) (q (w 0x158418a802b006a 0x283c631824705be 0x78429b803b1852 0x12400e80090522) (w 0x1eb435186bf0146 0x1344c087510b1e 0x1c8c40e803c803b 0x1d7c69f88491082)))) (q (q (q (w 0x8bc17183fd0aee 0x6cc01540359ba6 0xe66eb80388057 0x2cec67a86f91b41) (w 0x318c280824708ce 0x16c40a8335141e 0x2400188851132 0x20c614863e8077)) (q (w 0xee01d801d0093 0x13600483f31851 0x1f405c86f914ad 0x1f3c59d8cf507ca) (w 0xcd4507824704a2 0x221444c805b102a 0x17600e80090006 0x177c3408af30a41))) (q (q (w 0x33cc60f859d05be 0x28b445087d104a2 0x2d1402683370f82 0x17401d858f0e22) (w 0x33d4131404d803a 0xc4c15e864700c6 0x3f439385990102 0x50c011810501f2)) (q (w 0xec02e8a0d009a 0x2022004c01d0012 0x1dc4158c59083e 0x172c018401d9d6a) (w 0x47c62c40239e82 0xc004806d01ca 0x24001806d0046 0x28cc1b680428047))))) (q (q (q (q (w 0x81402a85670c02 0x3d042de86c300be 0xf940558cf51676 0xa4c241865c8063) (w 0x253438389e5013e 0x1efc4e18a2d0ea2 0x20c05587c11302 0xc004806d0072)) (q (w 0xb4471686548077 0xac6b182bd034a 0xd2c18d826515b6 0x270c02887071852) (w 0x20c18780390076 0x3cc08e803103c2 0x2cec67a80ab07ca 0x1b47a08023001e))) (q (q (w 0xdaa011c0030012 0x1a2c04182610c2a 0x1f045168089066e 0xc004806d0046) (w 0x12ec1b5402b8522 0x3164038813702a2 0x1d52018c02d1a2a 0xf2c0a88dd3045e)) (q (w 0x22419b8031000e 0x1b42bb87c1145a 0x55a003c0030012 0x32ac14380c10c82) (w 0x31640408c29061e 0x20c1e581391a2a 0x1b42bb802b000e 0x1e01180090006)))) (q (q (q (w 0x8e6e98eb5061d 0xf9436183130579 0xae59d8cf5141a 0xc004806d000e) (w 0xf2c07581048063 0xe650680831b46 0x2403680070062 0x2efc00e40078006)) (q (w 0x24cc4588f410e4e 0xc004806d0286 0x1e00380090036 0x316461580571b35) (w 0x21a00dc3011a2a 0x355c0a68dd30306 0x767a0801b0786 0x345409883010629))) (q (q (w 0x7467680e51ba6 0xc6001806d003b 0x19740298d6517b5 0x2b4c0b7811d01aa) (w 0xb46158d9b00ee 0x6c01883f306e2 0xc03680071e82 0x6cc31e403b8012)) (q (w 0xf94079814b00aa 0xbfc17d8b3b19ea 0xc41f983710076 0x1b40038f410036) (w 0x26a01dc0090006 0x19f40f784d3054a 0x358c021404d8cf6 0x1540268529054a))))))) (q (q (q (q (q (q (w 0x30ac6cd807715a6 0x3d0400d83f306e2 0x14a433a81e88037 0x1ec16781568087) (w 0xec00d80431676 0xc0368371001e 0xac00480070062 0x6e004800300da)) (q (w 0xfac5dd81310629 0x279c71e842d06ee 0xae1718da51ba6 0xb41178015021d) (w 0x15dc001806d1ba6 0xc036801b0126 0x244c087490062 0xa4401a4015800e))) (q (q (w 0x24c4f38abf002a 0x2403680070062 0x10ca00ac01b0006 0x542bb822f033e) (w 0xc40078dd30056 0x6c001806d000e 0x6c4f383cb0012 0x2403680070062)) (q (w 0x375445640078006 0x265422a40099142 0x13b41ce8e18802b 0x305c2a38a0d07a2) (w 0xc00c88848037 0x1c2d9801b000e 0x1fcc26080e68033 0xc447889d08ce)))) (q (q (q (w 0x1841ed401b800e 0x10fc67a402b800e 0xee06c85c4806b 0x324603802b0035) (w 0x6e00380ad07ca 0x71444685c90915 0x127408e842f09fe 0x258c01e8c790e6a)) (q (w 0x10344dd87511ade 0x5c3e787c11302 0x22444478889113a 0xae00386030006) (w 0xbd412485f50d39 0xc5c28e86431902 0x208462b87db06ba 0x14cc453884b121a))) (q (q (w 0x163c38887570f5a 0x10e61480070c06 0x3ac02588e5007a 0x2fc426404d8056) (w 0x4446e984bb00a3 0x14e07580b31a2a 0x10c315864f0079 0x3ac02680531852)) (q (w 0x222c3ff40438056 0x1d5c56b88a7121a 0x1562c7804d8e22 0x6c2e480430d16) (w 0x1f8c2068d6e8087 0x46a02bc92f11ae 0x219446e892900e6 0x15c25684ab0fe2))))) (q (q (q (q (w 0x634327803d0d26 0x26043a887c11376 0x351a02bc7bf061a 0x6044b183fd0bf6) (w 0x1c29980531b56 0x12c01e858f0eae 0x10842c1405d8056 0x1c3425b83a90762)) (q (w 0x241c19b8c81070a 0x233c4868905143e 0xf402e88a71096 0x1eb4388802b0096) (w 0x1f043bd876d0b1e 0x30a402b862a80bb 0x17402680eb00a6 0x6c01580430b1e))) (q (q (w 0x2214233879a8037 0x1c2c01a8a0d102a 0xf940648c0700fa 0xae0038003015a) (w 0x320428a84bd0129 0x1c6c12682490a2e 0x1a8c2c689630c6a 0x222444e87cf081a)) (q (w 0x221441a8891111e 0x368c03c40438006 0x1a2c019c4ed0066 0x6c0158043141a) (w 0x142c09285388057 0x1fcc40a84c1066a 0x2214447889d111a 0x1f401a870b141a)))) (q (q (q (w 0x2b41f280c9180e 0x2e1a01ac0070006 0x38bc19b85090b52 0x22243e7888d081a) (w 0x10e0018885111e 0x2f6458483ad072d 0xbf459785dd0c42 0x116c36e83450b6e)) (q (w 0xc2437f86530026 0xc4c0e3830f01e6 0x28342b28007073a 0xd40218a0d0066) (w 0x27400dc01b0056 0x119c30f402b800e 0xce001888500b6 0x1a7428e86690be9))) (q (q (w 0x92432183170dc6 0x1fe43e3803d0e7e 0x12c40088050fda 0xbd417b8aed052a) (w 0x318c507863f05e2 0x1c443d6876d1852 0x180c001858f0f82 0xf2401980830056)) (q (w 0x1d0a01ac01b000e 0x25a45c58a830812 0x1dd4345892f0aba 0x24a435a803d070a) (w 0x93412482ef0096 0x318c31f89bb0eda 0x247c30187c113c6 0xac3f488dd10ca)))))) (q (q (q (q (q (w 0x20c4178335101a 0x6c00383c90066 0x3012019c035116a 0x22342c788150f5a) (w 0xc442805b113a 0x1c8c6cb871e806b 0x8bc01e88491082 0xfb41ba8dd30aee)) (q (w 0x10e019801b000e 0x6ac26a81eb0aa5 0x12e0758a350b5e 0xbdc02584e915d9) (w 0x30a45078c63048e 0x1a8c35f802b0aee 0x1eb44c087510086 0x6c01980350b1e))) (q (q (w 0xcc01a8049000e 0x1d44357402b8036 0x260441787ad0d7e 0xd4021858f0d46) (w 0x10e01580330036 0x20c41783350c7d 0xd401588b50086 0x1fba00dc01b0066)) (q (w 0x1c842ff83ed02fe 0x1c6e9822f14ae 0xae001806d0aee 0x1cb452b81790bfd) (w 0xce2bb86a11bae 0xd6015810b000d 0x10405a82f90225 0x2c74076814b060a)))) (q (q (q (w 0x28d462c804b0102 0x2741e580eb1a2a 0x15dc0158033006a 0xc00d806d000e) (w 0x2b1c1c28f5e8037 0x2db2010c02108be 0x9cc4fc402b845e 0x7c41d483290436)) (q (w 0x1a143878d51112e 0x3d441b89b3008e 0xd2425f803d0e6a 0x27b4231802b0fe6) (w 0x1f3c20689630c6a 0x224441a829b19ea 0x1d5c44a80171112 0x26ec00188850b1e))) (q (q (w 0x72a015c7c10ef6 0x3ec242803d095e 0xac00181110fe6 0xae00c8003111e) (w 0x68415580bd0399 0x8bc0cf8191032a 0xac05383d11ba6 0x6c003846d0062)) (q (w 0x1ff462788048057 0x1d241bc40338ff2 0xdfc1eb40419302 0x160c2ec83a1004a) (w 0x354444b85850c5a 0x2a5c44681210d16 0x167437b81f102a6 0xc3433e86810c82))))) (q (q (q (q (w 0x1c443d6876d0ef6 0x1f043df824705be 0x22545078c630b1e 0x5c40a8019066a) (w 0x20d4448806d1112 0x2282012c003110a 0x14444144043867a 0xcf42518195104e)) (q (w 0x36a43268a870dc2 0xb6c06480a70d16 0x3a0401880eb1486 0x1c3e0876d0602) (w 0x6c0158025098a 0x28c4614869e808f 0x6342518b530c82 0x3242c787ad008e))) (q (q (w 0xc040038e810062 0x11e00d802b004a 0x213419a81970dc1 0x11c1ca88a71042) (w 0xc047408a4304ca 0xac01280a701d6 0x20f454540478036 0x12605380fd00f2)) (q (w 0x206c0ad82df0085 0x2b460385f08087 0x1c51282a707fa 0x124021803d0a7a) (w 0xac012853d0062 0x1622021c0470036 0x2bac0d88205143e 0x1db412382df0daa)))) (q (q (q (w 0x1f040408a0f18c6 0xf44268335070a 0x229c4678821120a 0x29c0188049072a) (w 0x10c00d802b004a 0x4c0d5801e8087 0x1e4265827d01ee 0xac01283d1000e)) (q (w 0x144c34f401f8036 0x347c3458627119a 0x16746e5858511ae 0x91c36a80150362) (w 0x321c50782df05e6 0x206c69587f902b6 0x9445088d111aa 0x1c4402380070056))) (q (q (w 0x1a8c35f858f0f5a 0x10c00d87c10eda 0x6c20080068093 0x37547ab404b8086) (w 0x1674132800914ca 0x1b5400a82d70362 0x283c631824705be 0x1c01580251852)) (q (w 0x6c3e0876d007a 0x12c0248043003e 0x283c04b8c628013 0x9400480f31852) (w 0x12c27c801b0056 0x5604e83ca8013 0xac00380430012 0x368c3604009808e)))))))) (q (q (q (q (q (q (q (w 0x28342a3800f001a 0x941e880090032 0x26015801b000e 0x223428483370ccd) (w 0xc44280090462 0x36001889d111e 0xcd400383c9040d 0x2214006805b102a)) (q (w 0x2c9c01e400f8006 0x9dc09380a90162 0x1d2410881d705e2 0x26045078c6314ca) (w 0x3c4468153024a 0x3402d8815066a 0x2244444889d112a 0x240038003110a))) (q (q (w 0x667a08022801f 0xea00dc083001d 0x1b542b08315037a 0x283c631824705be) (w 0x6c00382911852 0x8c2007c009001e 0x3ac02a401b8012 0x2400783f5020a)) (q (w 0x66006801b0032 0x1c00780090089 0x18ea006c019001a 0x6602d8815024a) (w 0x222400d888d0142 0x340048003110a 0x240228083001b 0x360068007001e)))) (q (q (q (w 0x20c036400f806a 0x5ba00fc003001a 0x1014075823909b6 0x270c1e582610272) (w 0x6c016809d0072 0x34036800f0522 0x7c00380090006 0x1b444284e1001b)) (q (w 0xc00d888d111e 0x7e0048290801f 0x6c44680191111 0x7c44b800f110a) (w 0xffc75340038006 0x13d425f84b9095e 0x2e7c15d8b050ea2 0x26041e087f50a12))) (q (q (w 0x22844528719115e 0xc414888a9114e 0x3e004801b001a 0x114c2b080d90629) (w 0x163462d824705be 0xa4400d81930062 0x1c4400380030012 0x3c00cc00d0b1e)) (q (w 0x318c0458530801f 0xc445388a50616 0x3c614801b001a 0x1b94008400f8032) (w 0x158418a401181b2 0xb7c23685268033 0xa440c980110032 0x240018231001e))))) (q (q (q (q (w 0x11b400a8007001a 0x4400c8301001e 0x1c14882310326 0xe00680030012) (w 0x9ec00140078d1e 0x3614080028013 0xa007c68d0005 0x51400140198292)) (q (w 0x7e09980028037 0xa011c32b0005 0xcb400140258282 0xb608380028057) (w 0xa018c1170005 0xd1c00140358642 0xee4f580028073 0xa01ec9f30005))) (q (q (w 0x353c00140439952 0x11e3688002808b 0xa024c6d90005 0xfa4001404b83ba) (w 0xbe0178002809b 0xa029c7cb0005 0x1d4001405580ce 0x1761c4800280af)) (q (w 0xa000c0010005 0x76c001405f841e 0x18e2b4800280c3 0xa033c08d0005) (w 0x33dc0014037806e 0x1d67ac800280e7 0xa002c0050005 0x27743e740038516)))) (q (q (q (w 0x6f402940779132 0x1443aa407985fe 0x22343d2888880a3 0x237c47d407b912a) (w 0x3ac43dc407d919a 0x18437b8d0e810f 0x14d44188ba68113 0x23dc47c84570aba)) (q (w 0x233447f884711e6 0x1d5c351871b111a 0x22e3e0876d0b1e 0x8ec17582fb00a5) (w 0x17a029c0790062 0x24ba002c031000a 0xf04582408d8916 0x180c0458437011a))) (q (q (w 0x1d5c09d832309f6 0x1efc18686930b1e 0xd9a045c063001e 0x233c1c2806b086e) (w 0x2414478890700d7 0x275c186808b111e 0x1c007813b0f7e 0x7c738408b80c6)) (q (w 0x44401d8b9b02d6 0x1041b080d51676 0x18c09d806d076e 0x150421b8470811b) (w 0x4ec04687f1095a 0x18c007808b01c2 0x1ac478408d800e 0x275c186808d120a)))))) (q (q (q (q (q (w 0x22c070806d0f7e 0x18c09d8007001e 0x36140b8406b805a 0x216042808b81f2) (w 0x6c012857700a1 0x198c51f4051810a 0x1db421b871f0b06 0x241c3e0802d0aba)) (q (w 0x2384482838511e2 0x14448688cf001e 0x1460358063000e 0x1c8a035c4af0799) (w 0x1c3c040805980b2 0x35401980e300be 0x1d2409d806b02d6 0xb400380631302))) (q (q (w 0x1ae0358032810b 0x2d5c0b880d5005a 0x260404287491b0a 0x21600380630276) (w 0x47401e8e6d09e5 0x236012801b003e 0x23c06a80e900d5 0x26043a8808d0e92)) (q (w 0x18c09d8007010a 0xec413a406b805a 0x37c06d80dd0746 0xe94433873b0ea2) (w 0x241c4c08a1f00ca 0x223c00784370e3e 0xe14478884b1202 0x1ac0168905119e)))) (q (q (q (w 0x1984031813b000e 0x2e6c03a406580a2 0x1df40b8406b80aa 0xc52029c7bb00a6) (w 0xcbc10180859856 0x24e02980750056 0x91c04ac7250055 0x11e5cd804700aa)) (q (w 0x14c023808b0125 0x26ba02ac05100ca 0x91c5758d85011a 0x18c4c08c1f0ea2) (w 0xb416f80250036 0x6c0128085000a 0x144032800700aa 0x760288065003a))) (q (q (w 0x23ec47b81bf11f1 0x20541a1835c80a3 0x1ec44b405580b6 0x1965df805480b7) (w 0x210203dc2e706bd 0x36144e880210076 0xff406a80710002 0xd642ab816b02da)) (q (w 0x1d2439d813b00c6 0x236031800f1302 0x2f6a049c01d000e 0x74049811d1026) (w 0x1f043b6807d0276 0x24e0318007001e 0x210204bcc4304d5 0x444000875f1a66))))) (q (q (q (q (w 0x2e6c04b816f0076 0x69c60c80d519ba 0x10dc04984a3002e 0x1d243ce876d00fa) (w 0x26042c787c10f7e 0x18c003800f0276 0x139c08881a0802f 0x91c07686c7183e)) (q (w 0x6c01280230112 0x102011c061001e 0x8c04684a314c2 0x1c09d801d002e) (w 0x28ac393401780c6 0x36142ff88410e46 0x5c016402380e2 0x1c9c0388a2a802f))) (q (q (w 0x5b42ff88410e46 0x1f601d811106b2 0x1c8c6c08de71039 0x44401e875f1082) (w 0x474031813b003a 0x1c8a044c0250036 0x2363f78d97064e 0x2102044c4fd0111)) (q (w 0xfb4182408d811a 0x1f4367819f033a 0x33d4031813b0076 0xd640b68d85003a) (w 0x1c010802c8127 0x44c087490126 0x4ec0b5816d01aa 0x222010c01700c6)))) (q (q (q (w 0x3702044c021001e 0xff40868a19103a 0x2b6c362806f048e 0x9ac233865d0796) (w 0x163c3ce801f003a 0x23404780291b0a 0x6c012800f00da 0x2240108019002e)) (q (w 0x7400a80630276 0x22400b8021003e 0x5e565812a802b 0x8603181011735) (w 0x192014cacb00ed 0x1b14019824700f6 0x4ec0b88a5701aa 0x1a8c38d89810e92))) (q (q (w 0x740108063000e 0x1f4010802300cb 0x3702010c0630276 0x1440438acb189e) (w 0x3540f8803300b6 0x1d2402181710e1e 0x1f43e0877b1302 0xa2011c0630276)) (q (w 0x2ec019802b065e 0xa64c0874901aa 0xd6c1ae82df00fd 0x10e351871b1596) (w 0x37045c783df1401 0x144021807680a3 0x197c0f8802900e6 0x8c03881370bd2))))))) (q (q (q (q (q (q (w 0x33d4010800b0286 0x1f043bd89810e76 0x54007800700fa 0xb400e80630276) (w 0x17c1a780028043 0x2d5c1ac81a10047 0xb2014c46d0076 0x84030802900ca)) (q (w 0x8a021c01d002a 0x11b40218d850d9e 0x840308015003a 0x8642f68ef68047) (w 0x1e9432f8269036a 0x2e3c4c182c9183e 0x2b2c1738a191b82 0xcc02d84b30952))) (q (q (w 0x1c3c06a81f10082 0x26043a4813b02e2 0x1f043bd86a30e06 0x2b2c3fc403380c6) (w 0x3404a4043971e 0xfc0098247046e 0x2222006c0610512 0x341fe89d10086)) (q (w 0x8c005803300e2 0x184016846d0052 0x1c4c0873b0042 0x3c00a8063003a) (w 0x140c5ed803c8017 0x47426e85530222 0x2f7c1e08166801b 0x34b4585401397b6)))) (q (q (q (w 0x10c0098021903e 0x1a8c38d89810ea2 0x7409d8695001a 0x26043a8801f023a) (w 0x54007800b0032 0x112005c02d00c6 0x21c02b832f03e2 0x140c4e88d611e3a)) (q (w 0x2b642a983fd085a 0x4ec02084a30aae 0x163c3d689810e76 0x1c74038802d01aa) (w 0x33d4049816b02da 0x1c005801d00c6 0x11e42a94013801e 0x2f6c59d850301aa))) (q (q (w 0x4ec006865d0796 0x3600f811d00c6 0x2c00e8013005a 0x5400389810e92) (w 0x3404983ca8027 0x4c016846d013a 0x2c00389810e92 0x98a005c01d002a)) (q (w 0x642006c04d0072 0x91c6cc40138a9e 0x346a00ac32f141e 0x1df402f81710476) (w 0x66005808b0f76 0x318c1ae82f70255 0xac19780830796 0x1c6c67a8d15005e))))) (q (q (q (q (w 0x6402e800b0d46 0x20416985748047 0x6401180751736 0x13a011c00b0116) (w 0x2c011801b004a 0x20c1e580148047 0x3c67a8d150056 0x2c01180190dba)) (q (w 0x240088074802b 0x8c005808b002a 0xf421c89ae8013 0x3c4c087510aee) (w 0x2408e801b004a 0x26031800b005a 0x318c02382df0109 0xac197800d0796))) (q (q (w 0x1e40298cf51a2a 0x2a008c00b0012 0x67a00ac00900d6 0x21417d834f16fe) (w 0x54008846d0056 0x24005808b00a6 0x3382008c359003a 0x5606a80f900b2)) (q (w 0x1d460f8d8500d1 0x5459d82dd0796 0xb7c18089810e92 0x9404280050026) (w 0xb4008801f0036 0x160058009000e 0x2644c84571265 0x22343e782510edd)))) (q (q (q (w 0x223c28c8ae08017 0x4644e881513c2 0x16ac02280b90d65 0x2e6458e859117fa) (w 0x584025846f045a 0x14007802d09da 0x56033802c8027 0x5aa00cc0050062)) (q (w 0x33d4006c00d008a 0x2200fc1a3003b 0x262c787110a02 0x119c00082c50015) (w 0x9940a1803b02e2 0xcbc0158003008a 0x1ae42e381b10012 0x3c27680070f7e))) (q (q (w 0x7c14981a319ea 0x1400c8063006e 0x2e01d83ca8013 0x2467a8359033e) (w 0xda40318037003e 0x2601680050032 0x1400481a90029 0xc41b4819e8013)) (q (w 0x66012801b000a 0x260028009002a 0x208200ac3e50091 0x18d44838909092e) (w 0x1c00e81651462 0x154200dc58f0f5a 0x3694269867d0bae 0xb2423c8d2c803b)))))) (q (q (q (q (w 0x1734069867d01aa 0x67c01d8307003a 0xd428d80770102 0x34640d88007065e) (w 0x1ae44c0874909da 0x3c00d800d0f7e 0x6400a800906d2 0xdc0d481a30062)) (q (w 0x283a00ec00500c6 0x1f3a00bc077002e 0x7e1a88251058a 0x307c0108b6f004d) (w 0x28645c7801f00aa 0x9940a1803b002e 0x3400e802b0006 0x1e0c3bd86b90036))) (q (q (w 0x1f043df81b10e22 0x13b40038d190b1e 0x24330857d001e 0xc400c83690346) (w 0x18c01b80150352 0xe40054003800a 0x5ac1ac8045033e 0x641b480150006)) (q (w 0x1401b81a90062 0x42001c02d00c6 0x26197803902be 0x99408a898b1119) (w 0x1c0c32180090056 0x25aa004c13b0d46 0x2ddc162859d1b22 0x119c2b1802b04ca)))) (q (q (w 0x1c0c00483bb0076 0x3c00384ed0d46 0x8fc0d883cf0002 0x18c01b8031163a) (w 0x11401c83ca8003 0x67c000816b0076 0x6400a801307c2 0x6a40d1803101b2)) (q (w 0xc0318005006e 0x13b466b4001805a 0xdc0188091001e 0x140008a0d00c6) (w 0x5a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h23 h31 h32 h55 h59 h61 h62 h79 h80 h95 h96 h97 h103 h111 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3932,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1063,Z2014,(R Z2805 u126 126)⟩,⟨⟨(R u79 Z340 79),(R Z4031 u23 23),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1267,Z2171,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z562,Z4133,Z562,Z562⟩,Z1430,(R Z2324 u111 111),Z3578⟩,⟨Z795,Z1753,Z2598,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3952,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1103 82),Z2053,(R Z2911 u128 128)⟩,⟨⟨(R Z405 u80 80),(R Z4053 u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1311,(R (R Z2222 u111 111) u123 123),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z626,Z4150,Z626,Z626⟩,(R u125 Z1480 125),Z2357,Z3633⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),Z2653,Z3860⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3994 u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1179 u95 95) u119 119),Z2088,Z2965⟩,⟨⟨(R u65 Z450 65),Z4091,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1355,Z2242,Z3341⟩,⟨(R u79 Z656 79),(R u62 (R u32 Z1515 32) 62),Z2448,Z3706⟩,⟨Z951,Z1866,Z2692,Z3884⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4011,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1229 u96 96),(R u34 Z2125 34),Z3071⟩,⟨⟨(R Z533 u15 15),Z4115,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u32 Z1395 32),Z2271,Z3496⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),Z2512,Z3764⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),Z2736,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3936,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1071,Z2018,Z2875⟩,⟨⟨Z361,(R Z4038 u103 103),Z361,Z361⟩,Z1282,Z2183,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z599,Z4137,Z599,Z599⟩,(R Z1442 u96 96),(R u62 Z2332 62),Z3593⟩,⟨(R u18 (R u1 Z833 1) 18),Z1765,(R (R Z2620 u55 55) u59 59),Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3956,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1113 82),Z2057,Z2922⟩,⟨⟨(R u1 Z420 1),Z4057,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1323 82),Z2227,Z3319⟩,⟨⟨Z638,Z4156,Z638,Z638⟩,(R u125 Z1491 125),(R Z2376 u126 126),Z3641⟩,⟨(R u82 Z910 82),Z1824,Z2664,Z3866⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3998,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1196 32),Z2094,(R u62 Z2972 62)⟩,⟨⟨Z486,Z4099,Z486,Z486⟩,(R (R Z1366 u31 31) u59 59),Z2254,Z3445⟩,⟨(R u79 Z660 79),(R (R Z1548 u96 96) u126 126),(R Z2458 u64 64),Z3722⟩,⟨Z962,Z1874,Z2700,Z3896⟩⟩,⟨⟨⟨Z282,(R Z4017 u23 23),Z282,Z282⟩,Z1239,(R u34 Z2134 34),Z3091⟩,⟨⟨(R u79 Z543 79),Z4119,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u32 Z1401 32),Z2275,Z3505⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u34 Z1719 34),(R Z2539 u97 97),Z3784⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),(R u62 Z2755 62),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3942,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1077 18),Z2025,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z386,Z4042,Z386,Z386⟩,(R u18 Z1290 18),(R Z2196 u59 59),(R (R u125 Z3175 125) u126 126)⟩,⟨⟨Z611,Z4142,Z611,Z611⟩,Z1447,(R u62 Z2337 62),Z3614⟩,⟨(R u82 (R u65 Z859 65) 82),Z1781,(R (R Z2641 u119 119) u123 123),Z3840⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3981 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1120 82),Z2065,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4061,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1331 82),Z2231,Z3325⟩,⟨⟨(R u79 Z646 79),Z4162,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u32 Z1501 32),(R u63 Z2385 63),Z3665⟩,⟨Z917,(R u98 Z1836 98),Z2673,Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4003,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1202 32),Z2106,Z2989⟩,⟨⟨(R Z510 u66 66),(R Z4106 u103 103),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1375,Z2259,Z3456⟩,⟨Z675,(R u32 Z1617 32),(R (R Z2482 u111 111) u128 128),Z3739⟩,⟨(R u18 Z971 18),(R (R Z1901 u97 97) u103 103),Z2719,Z3902⟩⟩,⟨⟨⟨Z300,(R Z4023 u23 23),Z300,Z300⟩,Z1251,(R u98 Z2152 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z548,Z4124,Z548,Z548⟩,(R u32 Z1407 32),(R Z2297 u61 61),Z3546⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1737 98),(R u34 (R u18 Z2560 18) 34),Z3794⟩,⟨Z1023,Z1959,(R u62 Z2767 62),(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3947,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1087 18),Z2030,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z400 u80 80),Z4046,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u18 Z1299 18),Z2211,(R u62 Z3197 62)⟩,⟨⟨(R Z616 u80 80),Z4146,(R Z616 u80 80),(R Z616 u80 80)⟩,(R (R Z1469 u31 31) u61 61),(R u62 Z2345 62),Z3618⟩,⟨(R u18 Z890 18),(R (R Z1795 u97 97) u103 103),(R (R Z2645 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3985,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1161,Z2077,(R u125 Z2956 125)⟩,⟨⟨(R u65 Z443 65),Z4081,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,Z2236,Z3333⟩,⟨Z651,(R u62 Z1507 62),(R u63 Z2396 63),Z3684⟩,⟨(R Z938 u23 23),(R u98 Z1840 98),Z2681,Z3880⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4007,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1214,(R Z2115 u97 97),Z3007⟩,⟨⟨Z521,(R Z4110 u103 103),Z521,Z521⟩,(R Z1391 u123 123),Z2266,Z3489⟩,⟨(R Z718 u80 80),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2487 u80 80) u128 128),Z3759⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),(R (R Z2726 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨Z329,(R Z4027 u23 23),Z329,Z329⟩,Z1260,(R u98 Z2160 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u79 Z555 79),Z4128,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1423,(R u125 Z2308 125),Z3564⟩,⟨(R u32 Z791 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2586 82) 98),Z3803⟩,⟨(R Z1046 u23 23),(R Z1983 u55 55),Z2783,(R Z3928 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3933,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1064,Z2015,Z2859⟩,⟨⟨(R u79 Z343 79),(R Z4032 u23 23),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1273,Z2172,(R Z3123 u128 128)⟩,⟨⟨Z565,Z4134,Z565,Z565⟩,Z1436,Z2329,Z3579⟩,⟨(R u32 Z796 32),Z1754,(R (R Z2615 u55 55) u59 59),Z3826⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3953,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1107 82),Z2054,Z2912⟩,⟨⟨Z406,Z4054,Z406,Z406⟩,(R u82 Z1316 82),Z2223,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z627,Z4153,Z627,Z627⟩,(R u125 Z1482 125),Z2359,Z3635⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),Z2654,Z3861⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3995,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2089,(R u62 Z2966 62)⟩,⟨⟨(R u65 Z452 65),Z4093,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1362 u31 31),Z2249,Z3422⟩,⟨(R u79 Z657 79),(R u62 (R u32 Z1516 32) 62),Z2450,Z3716⟩,⟨Z952,Z1867,Z2696,Z3885⟩⟩,⟨⟨⟨Z244,Z4012,Z244,Z244⟩,(R Z1234 u96 96),(R u34 Z2128 34),Z3085⟩,⟨⟨(R u79 Z539 79),Z4116,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1398,Z2272,Z3498⟩,⟨(R Z723 u80 80),(R u34 (R u1 Z1666 1) 34),Z2525,Z3765⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),(R u125 Z2744 125),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1072,Z2019,Z2878⟩,⟨⟨Z362,Z4039,Z362,Z362⟩,Z1285,(R Z2191 u59 59),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z600,Z4138,Z600,Z600⟩,(R Z1443 u96 96),Z2333,Z3595⟩,⟨(R u18 (R u1 Z836 1) 18),Z1766,Z2623,Z3833⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3957,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1114 82),(R Z2059 u103 103),Z2932⟩,⟨⟨(R u1 Z421 1),Z4058,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1325 82),Z2228,Z3321⟩,⟨⟨(R Z639 u15 15),Z4158,(R Z639 u15 15),(R Z639 u15 15)⟩,(R u125 Z1493 125),(R Z2378 u126 126),Z3644⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),Z2665,Z3868⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3999,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1197 32),Z2097,(R u62 Z2977 62)⟩,⟨⟨Z491,(R Z4103 u103 103),Z491,Z491⟩,(R (R Z1367 u31 31) u59 59),Z2255,Z3446⟩,⟨Z669,(R (R Z1549 u96 96) u126 126),(R Z2459 u64 64),Z3725⟩,⟨Z963,Z1877,Z2706,Z3899⟩⟩,⟨⟨⟨Z287,(R Z4018 u23 23),Z287,Z287⟩,Z1241,(R u98 Z2145 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u79 Z544 79),Z4120,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1403,Z2276,Z3517⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2541,Z3787⟩,⟨(R u82 Z1010 82),(R u98 Z1944 98),Z2756,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3943 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1081 18),Z2026,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z389,Z4043,Z389,Z389⟩,(R u18 Z1293 18),Z2198,(R u62 Z3194 62)⟩,⟨⟨(R Z612 u80 80),Z4143,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1453,(R u62 Z2339 62),Z3615⟩,⟨(R u82 (R u65 Z862 65) 82),Z1792,(R (R Z2642 u119 119) u123 123),Z3841⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3982 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1121 82),Z2067,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z434 65),Z4062,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1332 82),Z2232,Z3327⟩,⟨⟨(R u79 Z647 79),Z4163,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u32 Z1502 32),(R u63 Z2388 63),Z3670⟩,⟨Z925,(R u98 Z1837 98),Z2678,Z3876⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4004,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1205 u23 23),(R Z2111 u97 97),Z2994⟩,⟨⟨(R Z511 u66 66),(R Z4107 u103 103),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1381,Z2261,Z3458⟩,⟨Z694,(R u32 Z1618 32),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3741⟩,⟨(R u18 Z973 18),Z1905,(R (R Z2721 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨Z304,(R Z4024 u23 23),Z304,Z304⟩,Z1254,(R u98 Z2154 98),Z3111⟩,⟨⟨(R u79 Z550 79),Z4125,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u32 Z1411 32),(R Z2299 u61 61),Z3553⟩,⟨Z788,(R u98 Z1739 98),(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨Z1032,Z1960,(R u62 Z2768 62),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3949 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1088 18),Z2031,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z401 u80 80),Z4047,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u18 Z1302 18),(R (R Z2217 u111 111) u123 123),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R Z617 u80 80),Z4147,(R Z617 u80 80),(R Z617 u80 80)⟩,(R (R Z1470 u31 31) u61 61),(R u62 Z2348 62),Z3619⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R (R Z2646 u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨Z139,Z3986,Z139,Z139⟩,Z1167,Z2080,(R u125 Z2957 125)⟩,⟨⟨(R u65 Z446 65),Z4083,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1343,Z2239,Z3335⟩,⟨Z652,(R u62 Z1509 62),(R u63 Z2399 63),Z3686⟩,⟨(R Z940 u23 23),(R u98 Z1841 98),Z2682,Z3881⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4008,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1215,Z2117,(R Z3012 u126 126)⟩,⟨⟨Z522,(R Z4111 u103 103),Z522,Z522⟩,(R (R Z1392 u95 95) u123 123),Z2267,Z3491⟩,⟨(R Z719 u80 80),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2488,Z3760⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),(R u125 Z2731 125),Z3909⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z4028 u23 23),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1262,(R u98 Z2161 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u79 Z556 79),Z4129,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1424,Z2309,Z3572⟩,⟨Z792,Z1746,(R u98 (R u82 Z2587 82) 98),Z3806⟩,⟨Z1051,(R Z1984 u55 55),Z2795,Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3934,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1065,Z2016,Z2871⟩,⟨⟨(R Z349 u103 103),Z4034,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1274,Z2177,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z590,Z4135,Z590,Z590⟩,Z1440,Z2330,Z3589⟩,⟨(R u32 Z797 32),Z1763,(R (R Z2616 u55 55) u59 59),Z3827⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3954,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1108 82),Z2055,Z2920⟩,⟨⟨(R u1 Z414 1),Z4055,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1319 82),Z2224,Z3317⟩,⟨⟨Z628,Z4154,Z628,Z628⟩,(R u125 Z1483 125),Z2368,Z3637⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),Z2655,Z3862⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3996,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2091,Z2969⟩,⟨⟨Z455,Z4095,Z455,Z455⟩,(R (R Z1363 u31 31) u59 59),Z2250,Z3427⟩,⟨(R u79 Z658 79),Z1532,Z2453,Z3719⟩,⟨Z960,Z1868,Z2697,Z3886⟩⟩,⟨⟨⟨Z275,Z4013,Z275,Z275⟩,Z1235,(R u34 Z2131 34),Z3086⟩,⟨⟨Z541,Z4117,Z541,Z541⟩,(R u32 Z1399 32),Z2273,Z3500⟩,⟨(R u79 Z761 79),(R u34 (R u1 Z1668 1) 34),(R Z2537 u97 97),Z3773⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R Z2749 u119 119),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1074,Z2020,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z372,Z4040,Z372,Z372⟩,Z1286,(R Z2193 u59 59),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z601,Z4139,Z601,Z601⟩,(R Z1445 u96 96),(R u62 Z2335 62),Z3596⟩,⟨(R u18 (R u1 Z838 1) 18),Z1770,Z2630,Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3958,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1115 82),(R Z2060 u103 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4059,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1328 82),Z2229,Z3323⟩,⟨⟨(R Z640 u15 15),Z4159,(R Z640 u15 15),(R Z640 u15 15)⟩,(R Z1494 u95 95),(R Z2379 u126 126),Z3654⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),Z2670,Z3873⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4000,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1199 32),Z2102,(R u62 Z2978 62)⟩,⟨⟨Z497,(R Z4104 u103 103),Z497,Z497⟩,Z1369,Z2256,Z3447⟩,⟨Z671,(R (R Z1550 u96 96) u126 126),(R Z2460 u64 64),Z3733⟩,⟨Z966,Z1887,Z2707,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4020 u23 23),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1242,(R u98 Z2148 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u79 Z545 79),Z4121,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1404,Z2277,Z3521⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1735 98),(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),(R u62 Z2761 62),Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3944,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1082 18),Z2028,Z2898⟩,⟨⟨Z395,Z4044,Z395,Z395⟩,(R u18 Z1296 18),Z2200,(R u62 Z3195 62)⟩,⟨⟨(R Z613 u80 80),Z4144,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1455,(R u62 Z2341 62),Z3616⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1793 u97 97) u103 103),(R Z2643 u119 119),Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3983,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1156,Z2070,(R u125 Z2944 125)⟩,⟨⟨(R u65 Z437 65),Z4063,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1334 82),Z2233,Z3328⟩,⟨⟨(R u79 Z648 79),Z4165,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u32 Z1503 32),(R u63 Z2390 63),Z3680⟩,⟨Z926,(R u98 Z1838 98),Z2679,Z3878⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4005,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1211,(R Z2112 u97 97),Z2995⟩,⟨⟨Z512,(R Z4108 u103 103),Z512,Z512⟩,(R (R Z1389 u95 95) u123 123),Z2262,Z3473⟩,⟨Z695,(R u32 Z1620 32),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3756⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),(R (R Z2722 u55 55) u61 61),(R Z3906 u103 103)⟩⟩,⟨⟨⟨Z307,(R Z4025 u23 23),Z307,Z307⟩,Z1256,(R u98 Z2157 98),Z3113⟩,⟨⟨(R u79 Z551 79),Z4126,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u32 Z1412 32),(R Z2300 u61 61),Z3559⟩,⟨(R u32 Z789 32),(R u98 Z1740 98),(R u98 (R u82 Z2577 82) 98),Z3800⟩,⟨Z1043,(R Z1979 u55 55),Z2776,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3950,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1089 18),Z2051,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z403 u80 80),Z4048,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,(R (R Z1471 u31 31) u61 61),(R u62 Z2349 62),Z3620⟩,⟨(R u82 Z901 82),(R u34 Z1800 34),Z2647,Z3858⟩⟩,⟨⟨⟨Z172,Z3991,Z172,Z172⟩,(R Z1176 u95 95),Z2083,Z2958⟩,⟨⟨(R u65 Z447 65),Z4085,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1344,Z2240,Z3337⟩,⟨Z653,(R u62 Z1510 62),Z2435,Z3697⟩,⟨Z948,Z1852,Z2690,Z3882⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4009,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1218,(R u34 Z2119 34),(R Z3016 u126 126)⟩,⟨⟨Z528,(R Z4112 u103 103),Z528,Z528⟩,(R (R Z1393 u95 95) u123 123),Z2268,Z3493⟩,⟨(R Z720 u80 80),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2499,Z3762⟩,⟨(R u82 Z997 82),(R u34 Z1918 34),Z2733,Z3910⟩⟩,⟨⟨⟨Z332,(R Z4029 u23 23),Z332,Z332⟩,Z1264,(R u98 Z2163 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u79 Z557 79),Z4130,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1428,(R u125 Z2312 125),Z3574⟩,⟨(R u32 Z793 32),Z1751,Z2594,Z3813⟩,⟨Z1052,Z2011,(R Z2801 u126 126),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3935,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1070,Z2017,Z2872⟩,⟨⟨Z353,Z4036,Z353,Z353⟩,Z1277,Z2179,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z595,Z4136,Z595,Z595⟩,(R Z1441 u96 96),Z2331,Z3591⟩,⟨(R Z799 u15 15),Z1764,(R (R Z2619 u55 55) u59 59),Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3955,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1109 82),Z2056,Z2921⟩,⟨⟨(R u1 Z417 1),Z4056,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1322 82),Z2226,Z3318⟩,⟨⟨Z637,Z4155,Z637,Z637⟩,Z1490,Z2370,Z3639⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),Z2656,Z3864⟩⟩,⟨⟨⟨Z194,Z3997,Z194,Z194⟩,Z1182,Z2093,(R u62 Z2971 62)⟩,⟨⟨Z469,Z4097,Z469,Z469⟩,(R (R Z1364 u31 31) u59 59),Z2252,Z3432⟩,⟨(R u79 Z659 79),Z1534,(R Z2456 u64 64),Z3721⟩,⟨Z961,Z1872,Z2699,Z3895⟩⟩,⟨⟨⟨Z281,Z4014,Z281,Z281⟩,Z1236,(R u34 Z2132 34),Z3087⟩,⟨⟨Z542,Z4118,Z542,Z542⟩,(R u32 Z1400 32),Z2274,Z3503⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u34 (R u1 Z1669 1) 34),(R Z2538 u97 97),Z3774⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),Z2753,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3941,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,Z2021,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z383,Z4041,Z383,Z383⟩,Z1288,(R Z2195 u59 59),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z607,Z4141,Z607,Z607⟩,(R Z1446 u96 96),Z2336,Z3613⟩,⟨(R u18 (R u1 Z840 1) 18),Z1780,Z2636,Z3837⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3959,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1119 82),Z2064,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4060,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1329 82),Z2230,Z3324⟩,⟨⟨(R u79 Z645 79),Z4160,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1500,(R Z2380 u126 126),Z3661⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),Z2671,Z3874⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4002,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1200 32),Z2103,Z2981⟩,⟨⟨(R Z509 u66 66),(R Z4105 u103 103),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1370,Z2257,Z3451⟩,⟨Z674,(R (R Z1552 u96 96) u126 126),Z2472,Z3735⟩,⟨Z967,(R (R Z1900 u97 97) u103 103),Z2710,Z3901⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4022 u23 23) u103 103),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1248,(R u98 Z2151 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,(R u32 Z1406 32),Z2281,Z3524⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1736 98),(R u34 (R u18 Z2557 18) 34),Z3791⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),(R u62 Z2762 62),Z3921⟩⟩⟩,⟨⟨⟨⟨Z88,Z3945,Z88,Z88⟩,(R u18 Z1083 18),Z2029,Z2904⟩,⟨⟨Z398,Z4045,Z398,Z398⟩,(R u18 Z1297 18),Z2205,(R u62 Z3196 62)⟩,⟨⟨(R Z614 u80 80),Z4145,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1464,(R u62 Z2343 62),Z3617⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1794 u97 97) u103 103),(R Z2644 u123 123),Z3848⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3984,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1158,Z2076,Z2946⟩,⟨⟨(R u65 Z441 65),(R Z4079 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1337,Z2235,Z3331⟩,⟨Z650,(R u62 (R u32 Z1504 32) 62),(R u63 Z2394 63),Z3682⟩,⟨Z937,(R u98 Z1839 98),Z2680,Z3879⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4006,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1212,(R Z2114 u97 97),Z3001⟩,⟨⟨Z516,(R Z4109 u103 103),Z516,Z516⟩,(R (R Z1390 u95 95) u123 123),Z2265,Z3488⟩,⟨Z704,(R u32 Z1623 32),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3758⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),(R (R Z2724 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z4026 u23 23),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1259,(R u98 Z2158 98),Z3117⟩,⟨⟨Z554,Z4127,Z554,Z554⟩,(R u32 Z1413 32),(R Z2302 u61 61),Z3561⟩,⟨Z790,(R u98 Z1742 98),(R u98 (R u82 Z2583 82) 98),Z3801⟩,⟨(R Z1044 u23 23),(R Z1982 u55 55),Z2782,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3951,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),Z2052,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z404 u80 80),Z4051,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u18 Z1306 18),(R (R Z2221 u111 111) u123 123),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z625,Z4149,Z625,Z625⟩,(R (R Z1473 u31 31) u61 61),Z2356,Z3632⟩,⟨(R u82 Z902 82),(R u34 Z1801 34),Z2652,Z3859⟩⟩,⟨⟨⟨Z184,(R Z3993 u103 103),Z184,Z184⟩,(R (R Z1177 u95 95) u119 119),Z2086,(R Z2962 u123 123)⟩,⟨⟨(R u65 Z449 65),Z4088,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1349,Z2241,Z3339⟩,⟨Z654,(R u62 (R u32 Z1513 32) 62),Z2446,Z3703⟩,⟨Z950,Z1854,Z2691,Z3883⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4010,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,(R u34 Z2122 34),(R Z3017 u126 126)⟩,⟨⟨Z532,Z4114,Z532,Z532⟩,Z1394,Z2270,Z3495⟩,⟨(R Z721 u80 80),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2511,Z3763⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),(R u125 Z2735 125),Z3911⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z4030 u23 23),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1265,Z2170,(R Z3121 u123 123)⟩,⟨⟨Z558,Z4131,Z558,Z558⟩,Z1429,(R u125 Z2321 125),Z3575⟩,⟨(R u32 Z794 32),Z1752,Z2597,Z3816⟩,⟨Z1053,Z2013,(R Z2804 u126 126),Z3931⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
