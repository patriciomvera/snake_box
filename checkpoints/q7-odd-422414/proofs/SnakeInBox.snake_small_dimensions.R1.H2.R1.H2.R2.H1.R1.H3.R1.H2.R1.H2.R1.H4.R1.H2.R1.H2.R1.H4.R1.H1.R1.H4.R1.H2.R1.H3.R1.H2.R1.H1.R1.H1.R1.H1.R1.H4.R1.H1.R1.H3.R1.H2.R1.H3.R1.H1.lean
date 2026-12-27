import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2387278 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443154611) (lf 14832853203) (lf 3342667)) (node (lf 14027071633) (lf 106115557138589) (lf 136905372803303) (lf 100065222246416)) (node (lf 157231907782670) (lf 1663051) (lf 68727597867061) (lf 16912769148)) (node (lf 15637749927) (lf 63227757764691) (lf 3482023) (lf 15436824678))) (node (node (lf 11208351879) (lf 100617327796375) (lf 139103053766813) (lf 3375457)) (node (lf 7748434236364146507923) (lf 12953526433) (lf 8389533805) (lf 11677319192)) (node (lf 4362346521) (lf 14027432139) (lf 66527500640313) (lf 113261912113206)) (node (lf 1548461) (lf 7852433491) (lf 3227941) (lf 136354877866086))) (node (node (lf 10403045515) (lf 35737953443865) (lf 827491) (lf 3375473)) (node (lf 47832446984199) (lf 56630687948871) (lf 1657395039200706664) (lf 100066027552796)) (node (lf 1417385) (lf 1504246261309030414) (lf 16913416410) (lf 126456722931776)) (node (lf 12953444521) (lf 47834326425623) (lf 3473719) (lf 12953444521))) (node (node (lf 3154239495) (lf 4093992987) (lf 127558852821190) (lf 3219847)) (node (lf 1286173) (lf 963883583378350214) (lf 16443662547) (lf 13825064995)) (node (lf 88859811120682653817520134) (lf 7583965261) (lf 8658067521) (lf 15369617486)) (node (lf 3691421747) (lf 8120901719) (lf 3440961) (lf 3691421747)))) (node (node (node (lf 1204363) (lf 16443220149) (lf 990912328639266970) (lf 3539279)) (node (lf 5570224147) (lf 139101174472861) (lf 136905372803273) (lf 117657408552976)) (node (lf 270365) (lf 120410416455883) (lf 139104933028083) (lf 113261375242286)) (node (lf 1400875) (lf 120410953392339) (lf 3244303) (lf 16913219708))) (node (node (lf 13356032135) (lf 101167352037526) (lf 6241853521) (lf 3539297)) (node (lf 116560313360530) (lf 680003) (lf 8389500973) (lf 13825064984)) (node (lf 12886220944) (lf 14832771277) (lf 13872528070709319761976) (lf 15369420854)) (node (lf 1433647) (lf 14564368595) (lf 3162407) (lf 138554572243056))) (node (node (lf 13624500363) (lf 94300641405253634983526424) (lf 1876195) (lf 3539313)) (node (lf 100065692762246) (lf 98530627489893313900199942) (lf 16175177961) (lf 117658213859356)) (node (lf 1876141) (lf 113813078204559) (lf 14020102025498824900700) (lf 138551351017536)) (node (lf 16174669969) (lf 1540278906820018198) (lf 3211577) (lf 16174669969))) (node (node (lf 96216999387275) (lf 172627352436762) (lf 127008761233574) (lf 3506557)) (node (lf 8117288054694580748428) (lf 5436416071) (lf 16309313747) (lf 1785891)) (node (lf 127005875314855) (lf 62127843385361) (lf 1056881) (lf 136353267253326)) (node (lf 7717937171) (lf 5973385241) (lf 3547567) (lf 7717937171)))) (node (node (node (lf 1105927) (lf 31339772698647) (lf 8389369933) (lf 3342675)) (node (lf 10134659219) (lf 1581121) (lf 9150666052578913616040) (lf 126453501706256)) (node (lf 4362346513) (lf 119860459298954) (lf 139104933028021) (lf 15369355310)) (node (lf 352267) (lf 133605361377491) (lf 3359007) (lf 16108003440))) (node (node (lf 1812062219) (lf 66524279136309) (lf 1585337443753328672) (lf 3211625)) (node (lf 3691192343) (lf 1745097) (lf 139104396091597) (lf 1875992)) (node (lf 811043) (lf 15906480269) (lf 136905574121688) (lf 136351656640566)) (node (lf 1360112928808026126) (lf 16443449557) (lf 3359023) (lf 1360112928808026126))) (node (node (lf 918828891648401546) (lf 106115288719529) (lf 1892455) (lf 3277173)) (node (lf 84628054252200188107210760) (lf 127007486189767) (lf 64329148555347) (lf 136349911810076)) (node (lf 30239724216359) (lf 114363102445710) (lf 16980549869) (lf 15435874371)) (node (lf 12953395345) (lf 118211661586583) (lf 3391803) (lf 12953395345))) (node (node (lf 113811198697611) (lf 4362575917) (lf 62129454243881) (lf 3441023)) (node (lf 8117414157133615890572) (lf 7047094345) (lf 1099011914909499570) (lf 15436374118)) (node (lf 6715398561535624495238) (lf 132505178595529) (lf 3187075) (lf 15369683030)) (node (lf 1089971177462849698) (lf 103972048106303450790821912) (lf 3260741) (lf 1089971177462849698)))) (node (node (node (lf 2617434119) (lf 1396146124410372118) (lf 139103053766869) (lf 3211609)) (node (lf 12013723795) (lf 1441222253865304096) (lf 199018853187626) (lf 138548129792016)) (node (lf 35736342732817) (lf 7315497035) (lf 9298276040562678857908) (lf 136351119769646)) (node (lf 4094009387) (lf 1089988771796639890) (lf 3490079) (lf 16912449637))) (node (node (lf 5033385995) (lf 66524279136297) (lf 7718363235) (lf 3391851)) (node (lf 5838659603) (lf 125358554317000) (lf 1135037413527748780) (lf 16643981336)) (node (lf 1859747) (lf 44535523106831) (lf 136904768684216) (lf 117660629778496)) (node (lf 96218677297294) (lf 1761367) (lf 3506479) (lf 96218677297294))) (node (node (lf 3154255887) (lf 136902151184553) (lf 1612345298024710182) (lf 3375481)) (node (lf 221195) (lf 127008023109831) (lf 1666395641519816754) (lf 12214255651)) (node (lf 56628003266567) (lf 5436465225) (lf 3129472) (lf 16912449603)) (node (lf 864786797510852752) (lf 118211594469526) (lf 3522875) (lf 864786797510852752))) (node (node (lf 1187857) (lf 8389107757) (lf 66528037642281) (lf 9663873040)) (node (lf 1812127759) (lf 15638012103) (lf 66528306159669) (lf 16241680498)) (node (lf 7046766631) (lf 132505178546321) (lf 3293443) (lf 136353804124246)) (node (lf 4094107701) (lf 119311374647496) (lf 3211591) (lf 4094107701))))) (node (node (node (node (lf 1138823) (lf 12685090997) (lf 14832853195) (lf 3359055)) (node (lf 1204243) (lf 139101174472885) (lf 132506789404873) (lf 105562780467216)) (node (lf 1318945) (lf 5302231115) (lf 112434528969722038816768052) (lf 100067235512366)) (node (lf 1515689) (lf 63227757748243) (lf 3514795) (lf 16107913328))) (node (node (lf 13355835527) (lf 101167352135846) (lf 139103053717661) (lf 3440993)) (node (lf 99516339626131) (lf 106115490054304) (lf 7584194637) (lf 12214255640)) (node (lf 4362346513) (lf 14832738507) (lf 13872528070710125199448) (lf 117659958689846)) (node (lf 1417357) (lf 6241853525) (lf 3260709) (lf 138553901154406))) (node (node (lf 13624270987) (lf 66524816023593) (lf 860261) (lf 3457393)) (node (lf 84023517546404981246148614) (lf 47834057990151) (lf 1657395039200706640) (lf 105563585773596)) (node (lf 1482921) (lf 1504245711217672206) (lf 2072701) (lf 131954281152576)) (node (lf 16174669993) (lf 1540279456911474758) (lf 3506487) (lf 16174669993))) (node (node (lf 5301723143) (lf 3422904347) (lf 127558852821158) (lf 3375485)) (node (lf 85837127663781805736280084) (lf 1035941177416278150) (lf 16443662515) (lf 13825761358)) (node (lf 100617059377319) (lf 62127843418129) (lf 8658034801) (lf 126457662455886)) (node (lf 7717953587) (lf 5973401625) (lf 3473729) (lf 7717953587)))) (node (node (node (lf 1335435) (lf 9002857885867424759956) (lf 1810525) (lf 3162451)) (node (lf 3422773267) (lf 139100905971869) (lf 136905372803241) (lf 14630912016)) (node (lf 2214797329) (lf 113813212455051) (lf 136905641320661) (lf 117659421818926)) (node (lf 3154485291) (lf 133605092925651) (lf 3211543) (lf 15435874405))) (node (node (lf 22541666230281) (lf 100617260679318) (lf 6241853473) (lf 3309923)) (node (lf 1237015) (lf 811075) (lf 68727060930637) (lf 14362001432)) (node (lf 319523) (lf 15906513101) (lf 136905641238745) (lf 126456051843126)) (node (lf 166029410254886) (lf 14832804051) (lf 3211559) (lf 136355683172466))) (node (node (lf 7453250302387237781643) (lf 94300641436780481642561560) (lf 1908965) (lf 3391859)) (node (lf 117657878806662) (lf 98531217785703672605851654) (lf 16175145169) (lf 14631010332)) (node (lf 1876149) (lf 114363102478534) (lf 14020102025498824900668) (lf 13825065027)) (node (lf 12953428113) (lf 119311441748167) (lf 3277113) (lf 12953428113))) (node (node (lf 113809185431691) (lf 172626681348122) (lf 1908841) (lf 3359103)) (node (lf 8117414157133615939732) (lf 5973286983) (lf 16309313715) (lf 1786019)) (node (lf 100617059360903) (lf 7583965201) (lf 8657969217) (lf 138552290541646)) (node (lf 100617462112403) (lf 8120901705) (lf 3178821) (lf 100617462112403)))) (node (node (node (lf 1543626759) (lf 1396146674501828646) (lf 6241755165) (lf 3424599)) (node (lf 10403094675) (lf 35738222010401) (lf 7315677227) (lf 131951059927056)) (node (lf 270353) (lf 1679437) (lf 136905641074869) (lf 126455514972206)) (node (lf 96218878664843) (lf 120410953375891) (lf 3408159) (lf 16242221170))) (node (node (lf 2885804043) (lf 35737953558569) (lf 1585337443753263136) (lf 3309929)) (node (lf 5838675991) (lf 1876169) (lf 139104396091565) (lf 15435874328)) (node (lf 1368227) (lf 8707854109071898132620) (lf 136905574121656) (lf 138550679928886)) (node (lf 11745452199) (lf 14564368533) (lf 3408175) (lf 11745452199))) (node (node (lf 918828892453732493) (lf 136902151184567) (lf 1612345848116297798) (lf 3309941)) (node (lf 1269787) (lf 113812943986823) (lf 64329148555315) (lf 138548935098396)) (node (lf 56628003282983) (lf 113813011087502) (lf 16980549853) (lf 16107044931)) (node (lf 16174817449) (lf 118761685926086) (lf 3440955) (lf 16174817449))) (node (node (lf 113811198697607) (lf 4362575901) (lf 66527500755017) (lf 3473791)) (node (lf 2214813719) (lf 7047159881) (lf 2007157) (lf 16107044899)) (node (lf 8486285992611741450374) (lf 114912858284177) (lf 3195139) (lf 126458199326806)) (node (lf 1089970077883973778) (lf 136903762043093) (lf 3293509) (lf 1089970077883973778)))) (node (node (node (lf 4764917767) (lf 101717107957927) (lf 121510733455517) (lf 3178845)) (node (lf 14161207443) (lf 1441222253865271328) (lf 199018852991018) (lf 10469212184)) (node (lf 4362346525) (lf 6241787981) (lf 2039929) (lf 138550143057966)) (node (lf 7315234859) (lf 1089990970819895442) (lf 3522847) (lf 16913309820))) (node (node (lf 5033517067) (lf 66524279136281) (lf 106994141352965631956762658) (lf 3457387)) (node (lf 3691175943) (lf 1630279) (lf 1974385) (lf 16912449560)) (node (lf 10773348927599370633250) (lf 43435743043599) (lf 2072819) (lf 14631305280)) (node (lf 12953444525) (lf 48934106587207) (lf 3522863) (lf 12953444525))) (node (node (lf 5301739535) (lf 864792845495992488) (lf 128108608643239) (lf 3424633)) (node (lf 120407060603027) (lf 118211393151111) (lf 1666395641519685682) (lf 12215148598)) (node (lf 56628540137479) (lf 7583965263) (lf 8658067577) (lf 117661569302606)) (node (lf 1080959579624636560) (lf 1777753) (lf 3350935) (lf 1080959579624636560))) (node (node (lf 44532435656719) (lf 8389107741) (lf 108807456308923179341512744) (lf 85771570872336)) (node (lf 157232310468630) (lf 14564335817) (lf 68727329415253) (lf 16643981347)) (node (lf 7046897705) (lf 941365585509941392) (lf 3326211) (lf 138552827412566)) (node (lf 7852204085) (lf 136354006221012) (lf 3342663) (lf 7852204085))))) (node (node (node (node (lf 1204359) (lf 12416622741) (lf 14698569931) (lf 3457359)) (node (lf 1543675923) (lf 106115557073053) (lf 136904835915977) (lf 9664225296)) (node (lf 2214830105) (lf 5302214667) (lf 112434676543674628493180980) (lf 105564793733166)) (node (lf 1908905) (lf 12470386349580669698066) (lf 3547567) (lf 16242131058))) (node (node (lf 11208417415) (lf 101167352135830) (lf 139103053652125) (lf 3490145)) (node (lf 117108525670547) (lf 581699) (lf 7584194605) (lf 12885426200)) (node (lf 106113677893777) (lf 15906480331) (lf 13872528070710125199416) (lf 14631223350)) (node (lf 1941677) (lf 7852499029) (lf 3309861) (lf 133057014022256))) (node (node (lf 11476885643) (lf 66524816023577) (lf 893029) (lf 3482023)) (node (lf 118209782145171) (lf 56630151012359) (lf 1657395039200673872) (lf 10469531676)) (node (lf 1876137) (lf 114912858300615) (lf 68727329366109) (lf 133053792796736)) (node (lf 12953444497) (lf 1540279456911474710) (lf 3522871) (lf 12953444497))) (node (node (lf 5301985295) (lf 172627352502314) (lf 1044962122311188646) (lf 3391869)) (node (lf 85837127663781805736280076) (lf 1035945575462789254) (lf 134706483716275) (lf 14362001443)) (node (lf 127005338443943) (lf 7583965257) (lf 1056889) (lf 131955220676686)) (node (lf 3691405331) (lf 66526426882073) (lf 3506497) (lf 3691405331)))) (node (node (node (lf 1335443) (lf 1499191) (lf 8389369941) (lf 3277139)) (node (lf 5570256915) (lf 139100905906333) (lf 8855486620552901755048) (lf 9664503824)) (node (lf 4362346521) (lf 120410416439435) (lf 136905641320629) (lf 14631157806)) (node (lf 368683) (lf 118211795902611) (lf 3424537) (lf 15436914790))) (node (node (lf 1138699) (lf 1515577) (lf 5973352481) (lf 3424615)) (node (lf 1677910035) (lf 11953940565911115726914) (lf 68727060930605) (lf 1785880)) (node (lf 352291) (lf 14027432077) (lf 136905641238713) (lf 131953610063926)) (node (lf 166029410254862) (lf 16443416787) (lf 3309863) (lf 138554706460786))) (node (node (lf 112709673787531) (lf 106115288719541) (lf 1941733) (lf 3424627)) (node (lf 117659959222418) (lf 98531217821732469624815622) (lf 132506990739664) (lf 126454307012636)) (node (lf 1026919682631073954) (lf 936862535504150670) (lf 14020102025498824769596) (lf 14362001475)) (node (lf 16174817453) (lf 119311441748119) (lf 3309881) (lf 16174817453))) (node (node (lf 113809185431687) (lf 1548349) (lf 66528037642343) (lf 3383707)) (node (lf 8117414157133615939724) (lf 7047028807) (lf 16309182643) (lf 1876131)) (node (lf 127005875364007) (lf 132505178595533) (lf 1056833) (lf 14631485526)) (node (lf 133602945179827) (lf 5973286937) (lf 3195205) (lf 133602945179827)))) (node (node (node (lf 2617368583) (lf 1396146674501828630) (lf 8389369885) (lf 3490135)) (node (lf 12013707411) (lf 1441222253865304120) (lf 7315480619) (lf 133050571571216)) (node (lf 532513) (lf 5436448843) (lf 9150688575524852891828) (lf 131953073193006)) (node (lf 94569476931722) (lf 133605092909203) (lf 3440927) (lf 16643981413))) (node (node (lf 5033287691) (lf 35737953558553) (lf 1585337443484827680) (lf 3342697)) (node (lf 47832447000599) (lf 1745101) (lf 1135039063399366828) (lf 16107044888)) (node (lf 1400995) (lf 1695823) (lf 136905573990584) (lf 12885450816)) (node (lf 11745452175) (lf 16443482325) (lf 3440943) (lf 11745452175))) (node (node (lf 1171471) (lf 136901614297257) (lf 1612345848116297766) (lf 3342709)) (node (lf 237595) (lf 127008023060679) (lf 64329148424243) (lf 11677319203)) (node (lf 30239724199943) (lf 1712209) (lf 16980484317) (lf 16241279043)) (node (lf 16174620817) (lf 118761685926038) (lf 3473723) (lf 16174620817))) (node (node (lf 783705509597364358) (lf 8389140541) (lf 66527500754985) (lf 3506559)) (node (lf 2214813711) (lf 14027399367) (lf 68727597867123) (lf 16107462768)) (node (lf 8486322021408760414342) (lf 132505178595473) (lf 3227907) (lf 131955757547606)) (node (lf 1482805) (lf 136903762043081) (lf 3342661) (lf 1482805)))) (node (node (node (lf 4765048839) (lf 101717107957911) (lf 139103053766861) (lf 3244381)) (node (lf 12013756563) (lf 12953559225) (lf 199018181902378) (lf 286744)) (node (lf 35736342700049) (lf 5436448781) (lf 66528306077785) (lf 105565330604086)) (node (lf 1417387) (lf 5973385299) (lf 3178789) (lf 131956831289446))) (node (node (lf 9597722763) (lf 35737953542169) (lf 126459139874978) (lf 3342701)) (node (lf 5838659591) (lf 47834058006599) (lf 62129722695761) (lf 10940022812)) (node (lf 1417379) (lf 1504246261309063238) (lf 2072795) (lf 12885729344)) (node (lf 11745468561) (lf 48934106587159) (lf 3359031) (lf 11745468561))) (node (node (lf 3154239499) (lf 4094058539) (lf 128108608413863) (lf 3449251)) (node (lf 120407060603019) (lf 127007486173319) (lf 1666395090623021106) (lf 12885426211)) (node (lf 88858040197222780681601030) (lf 5436465169) (lf 8658067569) (lf 14631419982)) (node (lf 1080969475229286544) (lf 5973401685) (lf 3375425) (lf 1080969475229286544))) (node (node (lf 10805715087) (lf 68723839311925) (lf 108807751456828358694338600) (lf 10939924496)) (node (lf 157232310468622) (lf 15638077641) (lf 68727329415221) (lf 16644333688)) (node (lf 1384615) (lf 1080978823225868432) (lf 3350935) (lf 1785957)) (node (lf 12416622771) (lf 136354006221000) (lf 3162443) (lf 12416622771))))) (node (node (node (node (lf 1335431) (lf 16443187381) (lf 14698504347) (lf 3490127)) (node (lf 1812127763) (lf 139101174472877) (lf 136904835915945) (lf 113259361976336)) (node (lf 4362346525) (lf 12175202411205714526218) (lf 112434676557187076642734132) (lf 11677491246)) (node (lf 15637881001) (lf 12470512450370236071954) (lf 3383707) (lf 16644784248))) (node (node (lf 13355901063) (lf 828762948696850582) (lf 1135028616763703500) (lf 3514795)) (node (lf 117110136348821) (lf 614467) (lf 8389501005) (lf 548888)) (node (lf 10805805200) (lf 13758980237) (lf 13872528070710125068344) (lf 12214640694)) (node (lf 12684992653) (lf 7852433429) (lf 3326245) (lf 136355548954736))) (node (node (lf 13624369291) (lf 66524279021593) (lf 958565) (lf 3506545)) (node (lf 118209782145159) (lf 56630687883271) (lf 132507057856721) (lf 113260167282716)) (node (lf 1482925) (lf 114912858267791) (lf 68726792364093) (lf 136352327729216)) (node (lf 16174817455) (lf 1540279456911376406) (lf 3178809) (lf 16174817455))) (node (node (lf 81605370723237347941498886) (lf 172627352502298) (lf 127558852591782) (lf 3416479)) (node (lf 6936696433977169445004) (lf 1646665) (lf 134706483585203) (lf 14362632278)) (node (lf 100616656707719) (lf 5436416017) (lf 8658034753) (lf 133054732320846)) (node (lf 7717969971) (lf 8120901717) (lf 3522881) (lf 7717969971)))) (node (node (node (lf 89070240874630) (lf 31339772796967) (lf 6241820701) (lf 3293523)) (node (lf 5570453523) (lf 1135012671898681516) (lf 9150634525732254580904) (lf 15369109520)) (node (lf 270361) (lf 113263389532298) (lf 139104933028053) (lf 11677769774)) (node (lf 385067) (lf 120410819158163) (lf 3490077) (lf 16107044965))) (node (node (lf 1006739467) (lf 35737953558581) (lf 1585337443753328720) (lf 3457383)) (node (lf 1677910023) (lf 1679561) (lf 110016824881924623227781164) (lf 827416)) (node (lf 417827) (lf 15906611405) (lf 136904835801273) (lf 133053121708086)) (node (lf 166029410222094) (lf 14832836821) (lf 3326247) (lf 138555109113976))) (node (node (lf 95118293049483) (lf 136901614297269) (lf 2007269) (lf 3178869)) (node (lf 117659959222406) (lf 118211393167559) (lf 1990771) (lf 131951865233436)) (node (lf 1368103) (lf 114363102478478) (lf 14020102025498287898684) (lf 1785923)) (node (lf 16174653585) (lf 119311441649815) (lf 3359035) (lf 16174653585))) (node (node (lf 113811198713999) (lf 4362575925) (lf 62129454243913) (lf 3408255)) (node (lf 8117414155484147122316) (lf 5973352521) (lf 133605898215603) (lf 15435874339)) (node (lf 127005875298439) (lf 114912858316945) (lf 3162371) (lf 14362124374)) (node (lf 133602945163411) (lf 8120901657) (lf 3227973) (lf 133602945163411)))) (node (node (node (lf 4764852231) (lf 1396146674501730326) (lf 12839492372788570325020) (lf 3539287)) (node (lf 10403111059) (lf 11806492703664571351072) (lf 199018853187658) (lf 136349106503696)) (node (lf 2214830105) (lf 6241755211) (lf 9298262528114529304756) (lf 133052584837166)) (node (lf 1417261) (lf 981902380739747986) (lf 3473695) (lf 16644874360))) (node (node (lf 2885902347) (lf 66524816023607) (lf 1859683) (lf 3359083)) (node (lf 3691175955) (lf 1876181) (lf 1080994217999302828) (lf 16241279000)) (node (lf 1466531) (lf 44535523139655) (lf 1121530463204868280) (lf 113262583201856)) (node (lf 11745419407) (lf 16443416725) (lf 3457327) (lf 11745419407))) (node (node (lf 1140973575) (lf 136902151184565) (lf 1612345848116068390) (lf 3252619)) (node (lf 221203) (lf 118210990497927) (lf 1666395641519816786) (lf 11678277678)) (node (lf 56628540203047) (lf 5436465229) (lf 1139544861982818492) (lf 16643981379)) (node (lf 16174817425) (lf 118761685827734) (lf 3506491) (lf 16174817425))) (node (node (lf 927820697673220230) (lf 8389107765) (lf 66528037642313) (lf 3539327)) (node (lf 2214780943) (lf 14564270279) (lf 66528306159701) (lf 16241279011)) (node (lf 3825541159) (lf 132505178579089) (lf 3260675) (lf 133055269191766)) (node (lf 7852171315) (lf 1117012018962530504) (lf 3162439) (lf 7852171315)))) (node (node (node (lf 10134610055) (lf 101717107859607) (lf 121510733389981) (lf 3318163)) (node (lf 14161436819) (lf 12953559201) (lf 1941613) (lf 1335320)) (node (lf 2214797329) (lf 7315628109) (lf 66528306077753) (lf 12214362166)) (node (lf 12684992683) (lf 6241820755) (lf 3195173) (lf 133056342933606))) (node (node (lf 11476770955) (lf 66524816023605) (lf 133056209641634) (lf 3285391)) (node (lf 5838921751) (lf 56630687899719) (lf 13577380161132188991568) (lf 95667980976156)) (node (lf 1482915) (lf 1504246261309063182) (lf 1990875) (lf 15369502784)) (node (lf 16174669997) (lf 48934106488855) (lf 3424567) (lf 16174669997))) (node (node (lf 5301723147) (lf 4094058523) (lf 127008828350631) (lf 3187075)) (node (lf 119857170497674) (lf 127008023044231) (lf 16443662563) (lf 12886237248)) (node (lf 88859811084653856798556166) (lf 62127843434513) (lf 1056893) (lf 13825253454)) (node (lf 1466419) (lf 5973401673) (lf 3408193) (lf 1466419))) (node (node (lf 14026940557) (lf 68723839311917) (lf 108807751488355205353373736) (lf 95667175669776)) (node (lf 157232310435854) (lf 15638143177) (lf 68727597867093) (lf 16912449571)) (node (lf 12416524455) (lf 1728595) (lf 3449251) (lf 1876186)) (node (lf 12685058227) (lf 136354006204616) (lf 3244363) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x114a3d8c35b0679 0x11523d9c2a50556 0xae23dac12b0262 0xbd41a747b785f6) (w 0x1640d647b986a6 0x164633685908f77 0x17723dec3ef0d65 0xfbc35a47bf8cda)) (q (w 0xdbc1a747c18f4e 0x16142f347c380de 0x1e823e2c29b0bcf 0x160c2f247bd8f7a) (w 0x196a3e3c5990536 0x17862f087c98cba 0xffa3e5c29b0a4a 0x19b42d847cd85f6))) (q (q (w 0x196c32e86228f9f 0x196e29384350c47 0x148a3e8c1150869 0x164431047d388da) (w 0x15623ebc0ff0fab 0x19622c3c5870cd6 0x19b431047d98cda 0x1f76336866a8fb7)) (q (w 0x10d43efc5590c42 0x173e33685ce8fc3 0x1f8e3ce836b0d21 0x1164317c5810c5d) (w 0x1f763ee86588fcb 0x1fa63e987e78ab2 0x16f22d8c7bf0b61 0xfbc35547d98fb2)))) (q (q (q (w 0x1fb60c084908fd7 0x1eda3f7c01f06a1 0x1fce1a887f18642 0x19ac3fac66d0c81) (w 0x1fe62ac84c50fef 0xdbe1b783730571 0x6aa2cdc5850b35 0x1f3c32047fb82ae)) (q (w 0x1ffe33a85588ffb 0x165a400c5990b06 0x1b3a401c5b70c8a 0x2cc356480584e6) (w 0x202615d8350900f 0x202e22c814f0455 0x20361b5811f0869 0x6b23f9c7f306a5))) (q (q (w 0x1484262480f831e 0x190414d84351023 0xa52409c5dd0c42 0x81c28c481584ea) (w 0x140413b854a8a33 0xbec1eb48178ab6 0xb540b9481985ea 0xdb415c481b8052)) (q (w 0x3fa40ec2f505c6 0x177240fc10f0162 0xea43f848218b9e 0x208e0b684628fe3) (w 0x1c1438e87410902 0x1892412c7470e86 0x20a62f288278c4e 0x181a302c6450c09))))) (q (q (q (q (w 0x15fc2df46078c4e 0x16fe3ea84328aff 0x1cea415c6670ba1 0x1bac007482d8ada) (w 0x20be380800e8dd7 0x17d236fc6df001d 0x20c62d382ad0afa 0x1562419c2d90695)) (q (w 0x16042db46718ce2 0x20de2f181af106b 0x3a41cc22d042d 0x16f2376c2b90dda) (w 0x85c2dec5dd0cda 0x20f62c185c29077 0x1654309c65d0c25 0x3a420c3c7107f))) (q (q (w 0x191433946db8db6 0x6bc421c5590b6e 0x16ee2c285ba908b 0xae2423c16d0455) (w 0xf84398441d883a 0x199c33248498e46 0x160e2c185989097 0x167a2ccc1810299)) (q (w 0x172609d85c90cc2 0x1c6c426c1bb0299 0x1c6a427c79b0e02 0x532427c84f0382) (w 0xab2373c7710dce 0x1c040a647718bd6 0x15f42d347018f36 0x142429a457d8276)))) (q (q (q (w 0x21360e0884c8b4f 0x14e4227850d0b31 0xa622ccc1330a6a 0xe4c1ea48519052) (w 0x4cc09b822a90a7 0x215e21c86b290ab 0x180a41bc8370531 0x216e31088598cda)) (q (w 0x21763d184810f51 0x1cc242fc5090a61 0x4dc11148618aca 0x165c07f48638266) (w 0x1d22dbc5b70b02 0x21961a8834b0086 0x3fa433c1ff0445 0x219c42648419082))) (q (q (w 0x119a426c86302da 0x5b40dc486382da 0x9d413986d290cf 0xa643df866a90d3) (w 0x1f1c07f47bf8ab2 0x1b5e36b800e8f8f 0x3a42ac855001d 0x16dc0d746e38dc6)) (q (w 0xe361c683d48b6f 0x19d20b9c13302e5 0x200407f46758c4e 0x15a42b287a690d7) (w 0x112c227853290db 0xbec190837c90df 0x190a438c35106a6 0xf8438c48738b02)))))) (q (q (q (q (q (w 0xad41be48758e16 0x19b431b48778562 0x19b616e83508c6f 0x21e613d818f04d1) (w 0xc42326c65d0c99 0x21ee1a883530642 0x1e020ecc18303b1 0x14a243ec72502ae)) (q (w 0xd541a8487f8cb2 0x220e22684b89103 0x208614b882104cd 0x1674442c65f0add) (w 0x149a443c13b0002 0x199c325488989ee 0x22360c781b09117 0x223e0d685b10531))) (q (q (w 0x15be2b8856f0001 0xd422b8c2f505c9 0x15c41a74891804e 0x6740ca457186a6) (w 0x16ce33385b29127 0x225611a82370d71 0xae244bc18f0e31 0x16142ec489986e2)) (q (w 0x176627a854c8b0b 0x198a44dc23b0d59 0x11b443f489d8b9e 0x180e3fa860290ff) (w 0x160632185810bc5 0x13722f1c23b0d51 0x106420e464383ce 0x10761d885148833)))) (q (q (q (w 0x16f614b85bd0429 0x18ea325c5b30c95 0x79c133463b8c8a 0x1fd633386388c8b) (w 0xd4244fc3ad0731 0x10e424e48a186e2 0x22962c282649147 0x18e23fec7fd0359)) (q (w 0x127c26645b38b66 0x182e32f860a8c73 0x17ac2fec65f0bf9 0x1daa453c2ad060e) (w 0x12842a748a989ea 0x22b611d87469157 0xf641ea82f705c5 0x22c60108350915f))) (q (q (w 0x18b2459c4a10985 0x5fc112462d8cba 0xb641a948b582e6 0x22e613d86c2916f) (w 0x22ee012802907b1 0xf5245ec2cf0695 0x51c0ee48bf85ee 0x1fc63f883d69183)) (q (w 0x123e2668185091d 0x8aa461c2db07b1 0xeac15c48c583be 0x14e41038516918f) (w 0x10e43a048c98a62 0xd161a283d29197 0x1232466c46b0a71 0x233e2988535030e))))) (q (q (q (q (w 0x3a45ac8b50455 0x22142f5469f8d3e 0x221a2f5c2ad0002 0x14ca442c1e103ca) (w 0x85c22a822d08d6 0x20c6418813a91a3 0x1d2221ec4490879 0xb82469c55f0ada)) (q (w 0x214421848d585ee 0x235e1b5843490a3 0x14d246cc6270c8d 0xf6246dc531030e) (w 0x16434048bf917e 0x2cc07d48dd8e06 0x15643ee852691bf 0x10c2470c4f50fbb))) (q (q (w 0x91c06848e38fbe 0xbd4233402b8056 0xcbc25c40d185fa 0x127413184dc848f) (w 0x239625084968973 0x91a473c2450535 0x10d2123c4cd034a 0x35407d47d58faa)) (q (w 0x23ae16c83d891d3 0x2192476c17d0371 0xd3a477c3510042 0x1892478c0470082) (w 0xd9425f48d991b2 0x43c35048f388de 0x20f641e861491eb 0x12fa3eac7d501f5)))) (q (q (q (w 0xd6421a48f786b6 0x23ee40080fa91f3 0x5ca47ec3ef0861 0x19d430a48ff82fa) (w 0x156233ac3c70ab2 0x105447149018cde 0x241605986a09207 0x19ba483c3ef0d41)) (q (w 0x1564332c6650cce 0xab2484c5490cdf 0x48435045f58bea 0x241648283c69217) (w 0x10ca486c05501fd 0x131c298490f86aa 0x19ac3ed842e898f 0x1f6e1f186a08cd7))) (q (q (w 0x19d230ac6270c29 0x19942a74911817e 0x161433b46658ab2 0x1712135c55904d6) (w 0x85433b85c58bd2 0x2d411d85e98ab2 0xf4c01383d49227 0x245e09088e2922b)) (q (w 0x24661a780230695 0x156248dc01f06a5 0x19a42a746738ce6 0xf4a312c6250c4e) (w 0xb92334c91505c6 0x8a248ac34b1232 0x5ca48ec029004e 0x247e1118225004a))))))) (q (q (q (q (q (q (w 0x1562490c0bf01f5 0x11b422947f78fee 0x249612882229247 0x14e2493c09b0449) (w 0x24a6243846302fe 0x121c495c16908c5 0x17be2f782ac925b 0x1184231802905c1)) (q (w 0x24c616e8468925f 0x1fb623087ed08d1 0x17462e886671201 0x1204298426984d2) (w 0x24ce47a84328ccf 0xf5249ac1810919 0x17cc156493787fe 0x11640bc847e8be7))) (q (q (w 0x19ac2ac493988a6 0x24ee47a88e28cd7 0x99a49ec0bf0429 0x1f7c21945d18ba2) (w 0x1ec616087b0927f 0x13324a0c2d907a5 0x16c43549438902 0x251e15d8340928b)) (q (w 0x10f24a4c2530a69 0x4dc0f9443d8272 0x5c6099817083e7 0x145a28ac44f0a29) (w 0x4e421f4517889e 0x65609a8194887f 0x7c20bac13302e9 0x113c28c41f1826e)))) (q (q (q (w 0x12de22684b68a33 0x1242246c44b0919 0x113425a44918896 0x1076227841c896b) (w 0x206a449c1351125 0x158c3e9481b8266 0x11ee221847a8fa7 0x1f42282c4470a09)) (q (w 0xa9416647d18ada 0xc1e1538306859b 0x11fa23ec44308f9 0x111c283447f8886) (w 0x140e22385028a0f 0x12ba0aec12b02b9 0xaa41c344af888a 0xe161548384870f))) (q (q (w 0x57a0b0c12b02c1 0xa94165415f8256 0xb2615282c88597 0x203221dc1310875) (w 0x15a446b480d8ad2 0xa7614e884c91af 0x204a426c56d10a1 0x15e400048138ace)) (q (w 0x15ee2bd80008af3 0x22b9c5730001 0x15dc00045758aea 0x15de2ce813a8003) (w 0x4ea2cec59f0275 0x168c09d459f8b42 0x4ee2d2813a8b43 0xab22d1c5ed0559))))) (q (q (q (q (w 0x19dc2ac42ad8be2 0x163632e858c8ab3 0x17da2c7c6270b1d 0x197c2d445a58cbe) (w 0x15ce33085728b53 0x168a2cec6610b39 0x195c2ba45a38cc2 0x167e32b859e8aeb)) (q (w 0x22f6c6570bdd 0x18fc2d040018c7e 0xab631f82ac8b43 0x15e22f7c61f0c1d) (w 0x187c2f945798c3e 0x16be2ed85ae8be3 0x3a2bdc5db0af5 0x4fc00741338266))) (q (q (w 0x4e609c800e827f 0x3a09ac135001d 0x4f40074137826e 0x176e378800e827b) (w 0x3a2f9c6f9001d 0x1af400745f78dea 0x187e37e800e8c1f 0x532007c67d001d)) (q (w 0x2c0a64007800e 0x36006814c8017 0x53622082ab0875 0x205221dc449087d) (w 0xaec1a5443f8ac2 0x18fe0d288828c4f 0x195e0058007026d 0x20c232ec273052d)))) (q (q (q (w 0x22d223ac47308ea 0x177232fc0050136 0x1fdc26146618b0e 0x19f61e682248cef) (w 0x123a35ec3091229 0x10c18846f18962 0x133237ac3510696 0x18ec33946f98c7e)) (q (w 0x15ea37ec71511ca 0x214605e88158172 0x9fc2be488381fe 0xb0c15e85ea84ff) (w 0x9d42c082989297 0x1fde3fb84be8b03 0xe5a4a6c6610535 0x1784294494f8136))) (q (q (w 0x15ec30845e18536 0x3400386d692a3 0x20c24aac00b12a7 0x12041234957831a) (w 0x256e250871492b3 0x88a4aec4a10ced 0x14fc386495f82fa 0x258e16f83d892c3)) (q (w 0x23ea330c661052d 0x2ac1eb49658156 0x25a632084c292cf 0x20224b5c0430dad) (w 0x254a404c3c700aa 0xa8c0e681d30502 0x12ac41849538e22 0x147c26244ab895a)))))) (q (q (q (q (q (w 0xa8c0d081da895b 0x1964256852892db 0x12b632c85230c82 0x24ba4b7c4a1097d) (w 0x13cc29a49718902 0xf524b9c54d045a 0x9d43df4975843e 0x25e6129853892ef)) (q (w 0x2a232fc09f0cbd 0x24e07880ed0126 0x17aa4aac71112a9 0xd6c335497b80c6) (w 0x148c0bd847a8cd7 0x109415c497d8fba 0xad41ff44238846 0x26060e7895492ff))) (q (q (w 0xa5a4c1c17d08c5 0x11b426249858242 0xf4c04d839a930f 0x120c230498987ae) (w 0x1c624c6c2d51317 0x11ac31c498f920e 0x1c140eb867e9323 0x11824c9c121023e)) (q (w 0xb5423049958876 0xbe417a84cc932f 0x75c14d87049333 0x238c4c986a09337) (w 0xf1c00983429327 0x7ec28242c38586 0x2412282c5230a52 0x267616086710c26)))) (q (q (q (w 0x267e18d83170679 0xcf401a80130af5 0x267438549a18682 0x2241c3499d90ea) (w 0x1c5a4d1c3c3078e 0x269e38689a58a7e 0x18c433887c912f9 0x3dc1a049a98b46)) (q (w 0xd6415e8435078e 0x1c6c20884f51352 0x1c1c38789a70a7a 0x21d4385870d0e32) (w 0x19c4309899d0976 0x3de3ff88270c0e 0x103415ec53d0e35 0x25f207bc70d01ee))) (q (q (w 0x1c5243ac5a30c62 0x1c541ad899d92ba 0x17b430e8416934f 0x3dc4d382bc8bdb) (w 0x23c1c240f78e1a 0x1b5a047c4d909ae 0xa04005461d81ba 0x254c15181d3039a)) (q (w 0x10d4081890b0e0a 0x13d411689a906b2 0x1c1c387871111c2 0x114425d87ff104e) (w 0x10443868719134a 0x242e20a86bf081a 0x1dc43058439011d 0x1c3c27a852308e6))))) (q (q (q (q (w 0x19c43e4864d0e0e 0x26a44a9c40d0822 0x1c1c387835906b6 0x269627a840d0822) (w 0x1c6448589530e25 0x3dc29f87170772 0x12844b4490b8e1a 0x2694485871512a7)) (q (w 0x1c3438c853f0e2e 0xaf42c380f70772 0x31c4b140f78e1a 0x258e1c986d69217) (w 0x125a4b4c2bb07ad 0x3da4d2c31f062e 0x18d207bc719120e 0x264c38a49a98afa))) (q (q (w 0x1c6448380f70cd6 0x11a417c846281ef 0x264e02f85ea8cd7 0x25fa4d5c2df07ad) (w 0x16fc07d497f855e 0x26b616083c28b7f 0x13fc25582430529 0x13fe2a7854d0a02)) (q (w 0x26be15882d51311 0x1be24d8c275052d 0xae24d9c2af0906 0x14ca20dc41f0836) (w 0x7a426d49b589e6 0x26e62a28496936f 0x23244ddc3cb0811 0x1be449782b5064a)))) (q (q (q (w 0x120423089b3099a 0x189421949bd8876 0x5c2312c41504f6 0x26fe23184610052) (w 0x8ac11481fd03e5 0xd6c4ac87149383 0x266a4e1c71106aa 0x19fc2448539045a)) (q (w 0xd6c1ae83db0e2a 0x3dc205843311c6 0x15642f387ff104e 0x60c4c0837a8cff) (w 0x2e41e4437b899a 0xd5c4c949818706 0xcf41a1838106b2 0xb0416189810786))) (q (q (w 0xfd41f982b88587 0x266e24284609327 0x24ba4cbc485132d 0x25ea4e2c46105ee) (w 0xb0c1a183dd00be 0xd5c1ac82c11302 0x199c1da88c88587 0xca43db497b8902)) (q (w 0x122446447b7875e 0x42433f49c78562 0x19fe20c84210d7e 0x118c4df838912e9) (w 0x24a4464892f0a72 0xf4a4bac481138e 0x25d44d3496392c6 0x3dc38d83350e22)))))))) (q (q (q (q (q (q (q (w 0x26f406d861c9393 0x105421a86bf06aa 0x1c442c388e30c42 0x118416f871b066a) (w 0x187607b843b0902 0x18724dec2750531 0x12044e286a1021e 0x27241ed80f7066a)) (q (w 0x187638d89a70876 0x23ec045805f0add 0x9742a5408b90d6 0xdec26c849f0932) (w 0x14e415a851309e6 0x1c6c38b88c90a62 0x12e21bdc711138e 0x10e443588fb0676))) (q (q (w 0x24043fa86710c9a 0xf5c1bf80ab11ea 0xaec160870b07a6 0xcd41bd846b08a6) (w 0x161c331843901ee 0x1fd4338864d0c5a 0x1c5c30e87131202 0xcdc4dc808e8677)) (q (w 0x182c047c9390582 0x10342f887710c66 0x10d4471835906ae 0x18b42c386210872) (w 0x24043fa86710c9a 0x12ec19d83db11ea 0x1c6c30e8713134e 0x3dc28d87070e1e)))) (q (q (q (w 0xcf219bc70d0e2e 0xb0430a86070586 0x5fc10f81708587 0xcee1eb8465004a) (w 0xdee288824f0a65 0x640ae85790b59 0x24441e3830502f2 0xb0c22984591302)) (q (w 0x1b54383870f0582 0xcda0aec6150872 0x267219bc70d0a7a 0xcd438889c312ea) (w 0x119638d843b01ee 0xf742f886331271 0xb0c0ae830307be 0x1b54383870f0582))) (q (q (w 0x2ac045415d8872 0x1dc415d82c507ae 0x11ac189835908a6 0x232415c843309f6) (w 0xeac08484d709ba 0x106c33486bf06fe 0x19340ae870b138e 0x19c425d86210c5a)) (q (w 0x10e44d385870ffe 0x1c3c38884650e26 0x146c19a86d50e0e 0x1c6c205871701ee) (w 0x3de1ed893a8117 0x14e2045c40b0116 0x19fc045415d8676 0x22e3868711066e))))) (q (q (q (q (w 0x135a161c0250191 0x1182162c6710c9a 0x93c29a433788d6 0x11962c084c48677) (w 0x12e624681430a2d 0x16061ec845d0451 0x1876231817d137d 0x3ea19dc50d0675)) (q (w 0xad41fc46698162 0xd6c4b7467f855e 0x22e4b0808a8d7f 0x189a49cc0030191) (w 0x61424646278602 0x25d616c846092df 0x245201dc03b114d 0x114a453c34b05ee))) (q (q (w 0x20cc15d87130872 0x1fbc1eb499d8696 0x143c46747ef85b6 0x12040b949a78562) (w 0x7dc28349b98916 0x26720fbc4d709ba 0x18b40878309121e 0x1a8415c846b0c42)) (q (w 0x265c4ba85870ce2 0x1c2c4a083890876 0x22c38487170e22 0x270e3ed893a921f) (w 0x243e38680f7121e 0xad42a486f912b5 0x1c4429888c909e6 0xaec4b145498e36)))) (q (q (q (w 0x10e44ce8453061a 0x14f42a4495b8fde 0xd5438b895b08d6 0x1884331862d1266) (w 0x1c2438585870ce2 0x1c4c4e1870d0116 0xd4207bc0f7121e 0xb6441987ef12d6)) (q (w 0x13cc11685368a93 0x24ce46c84c2921f 0xf141e1801b0595 0x152404d83d68037) (w 0x26222a4c94105b2 0x23aa4adc2b1059e 0x5c41c48963818a 0xc3401082b90dae))) (q (q (w 0x20cc1a882ff0612 0x60416c87110a92 0x188e31184308a93 0x17e236bc9071275) (w 0x1b5c38c49078b46 0x2fc07f40f781ee 0x24ee12982a28daf 0x140e2f886530a05)) (q (w 0x119a4b5c0170595 0xbe41a549c388d6 0x272e06283d49393 0x133207bc96101ed) (w 0xdb444c4961864a 0xdc424486f89133 0xdc445e49cd8572 0x273e29f8310917b)))))) (q (q (q (q (q (w 0xfde15782b507ed 0x18fa4e8c2cf0de9 0x258437c463f864a 0x18fe31f848e92c3) (w 0x14fc37a82f90df1 0x231a4e9c371055e 0x1f9c29448c78646 0x27562f886528fcf)) (q (w 0xd5425f88d90869 0x25d4234846b0a92 0x23cc01d454985b2 0x1bf43fa88730932) (w 0x1c3c21c89010ce6 0x1c54250808b0e0e 0xd4c2cd890c8077 0x12fc20280ab0c92))) (q (q (w 0xf6c21483d307ae 0xb644ba854908d6 0x12fe045870901ee 0x184c1e3896b10d5) (w 0xd407e45498ce2 0x1bf60c880d90936 0x1dc42d288510a91 0x103421483650bea)) (q (w 0x166c37e86770822 0x1c2c48085590fea 0x128401d8713097e 0x1b54383870f0e2a) (w 0x1c34208840d0116 0x12044ba403b81ee 0x152623586f8897f 0xd3c15d830908a6)))) (q (q (q (w 0xd24204467786a2 0x1262428c3d90e2b 0x135c26e854504c6 0x2ac069885106fe) (w 0x19dc02a886b01fa 0xd5425f87130872 0x18b42cd8621086a 0x15642c387f51116)) (q (w 0xec20589010ce2 0x3dc38d870d0876 0x151604587090e2e 0x10e437e8307092d) (w 0x1dc443a849f0bfa 0x11ac1788355099a 0x166c3108523086a 0x15642c387f50f92))) (q (q (w 0x13d425d89010ce2 0x1c3c2a286fd8e32 0xec208840d0e0e 0x1c5c07b871b0876) (w 0xd1420445458116 0x19dc1b689cd0712 0x21ac47d805501a6 0x26721a2c6710c5a)) (q (w 0xb6c464881d08d6 0xf541eb8389080a 0x18b421c83450156 0x1c4425f86710e26) (w 0x22c38487170876 0x1c2c2a283db131e 0x1c3421d803b0816 0xd1638d871701ee))))) (q (q (q (q (w 0x120423082bb1209 0xbc422944bf8876 0x3642bd85f505d2 0x21ac07e80bd0172) (w 0x1c4c21c867700aa 0x188421a8355097e 0x161c309862d0b36 0x1c1c38786710ab2)) (q (w 0x1c5c04587090daa 0x151615d8880897f 0x1c1c38784bf0df9 0xec0458411081a) (w 0x1c6c07b870d0876 0xd143ed8717068a 0x9d40f385bc8077 0x1c3429f803a8117))) (q (q (w 0x3de0b789308077 0xd160b782dd08cd 0x250225fc3a90735 0x16f616c83d70136) (w 0x1b5623082ff0fd9 0x5c237ec2d11335 0xcac15c470f82fa 0xec29e870c8657)) (q (w 0x161c43f403b91ea 0x1c4e0ef82228e23 0x14d238cc4c90a65 0xcbc266471b8a22) (w 0x157c15e432f8572 0x118201dc70d0076 0x14fc46442bd8902 0x1f6e12c85388e1b)))) (q (q (q (w 0x133240ec5790ca5 0xec428b48758a56 0x24cc46b487f8a66 0x824299488186d6) (w 0x241613d854e91eb 0x2436012809b0265 0x1a8a498c2db07ad 0x1054399493387c6)) (q (w 0x914398496b8d82 0x251e4a383d6931f 0xb6c1eb83a90fe5 0x3642bd499b9186) (w 0x8f414b499d81ae 0x2c36d423d84de 0x1c3a4ebc729001a 0x275a387c021036e))) (q (q (w 0x43c35149d7800e 0x276e05986a293b3 0xd4a4eec53f0875 0x5d40dc49df80e2) (w 0xa40dc417591da 0x224e44981b893c3 0x118a420c0b31081 0xea44a749e382ca)) (q (w 0xfec15883fc929f 0xff64ea850487f7 0xa8a282c72913ad 0xa0428249d58502) (w 0x11b42f049d7850a 0x3ac0d380508bc3 0x2274455405181d2 0xd42075c27b10f2))))))) (q (q (q (q (q (q (w 0x10220d3c2db00da 0xd2c1a987b70082 0x12e4467489d861a 0x13cc29b44b99192) (w 0xf4c48683d69193 0x279e21d846893cb 0x1ff24f4c1e70429 0xa6a3fec8b3031e)) (q (w 0x12fc1eb483b9076 0x4da4f5c2db1186 0x1fc41a849ed8132 0x27be254854a8fe3) (w 0x221a4f8c393115d 0x14f43b541998332 0x27d6187840893e7 0x6e24fbc16d0451))) (q (q (w 0x20ea4fcc1350266 0x6040b8483b846a 0x6aa4fdc46108d2 0xea41eb49fd831e) (w 0x11a24ffc2db1186 0xbfc23342df85be 0x280e16c84689403 0x8924fdc2d913f5)) (q (w 0x5cc0a1817f03e6 0x54c4434a059382 0x1054075488782b2 0x28264378796940f) (w 0x241e15289070591 0x1c92505c32906f9 0x16ec0d54a0d8a7a 0x28460f38212941f)))) (q (q (q (w 0x112422589750f19 0x285627489409427 0xb6445b87f111d5 0xea41e587f28fe3) (w 0x16c62d881aa942f 0x286617f82f907ad 0x286e50280211381 0x11a250ec3db12d1)) (q (w 0x149250fc0210046 0xdac3d24a2189ea 0xabc40c89d09447 0x9940a787129033) (w 0x1c4e2dd85850356 0xd42450c2d31141 0xdc61b886f905f2 0x6aa4e8c48108c5))) (q (q (w 0x992512c463029e 0x1ab213bc1e104ee 0xb445004a27816a 0x63c21c84989403) (w 0x28ae19183109453 0x152a516c2f905c9 0xbdc1724a2f8942 0x28c621c84d885ef)) (q (w 0x1a1a519c4890999 0xd0251ac06500b2 0xd7c2624a378582 0x210e42181b09473) (w 0x211251dc06510d5 0x44c3414a3d82ae 0x290606a86c6947f 0xcfa521c0d50d9d))))) (q (q (q (q (w 0x15a447b4a4586b6 0x2296452855891ef 0x19439b4a4784ea 0x1a540e287449493) (w 0x2c00385f29497 0x6ec00345f38f26 0x6ec32b4a4d8382 0x3436f4a4f8382)) (q (w 0x294639f80070016 0xb82311c6230a4d 0xdac3b24a538cd6 0xfbc34d4a5586ba) (w 0xfbc3564a578da2 0xe6c49b4a598f0e 0x1e2249bc2af056a 0x1d9a52dc6cb082a))) (q (q (w 0x11d43d147679152 0x110c27a84f90dfe 0x1a6427a86949153 0x297e21c872a94bb) (w 0x14cc29a82ff1269 0xac449a853894c3 0x298e53085170762 0x10ca532c55d0981)) (q (w 0x11b42604a6786b6 0x29ae32684dc94d3 0x14ca48bc56d122d 0x29b628885570406) (w 0x1fda1bcc3790571 0x12423fbc55d0942 0x29be297818705fe 0x118a538c18f0931)))) (q (q (q (w 0x11c06f4a73890e 0xb9419186f4808f 0x15943d74323922a 0xa342ab4a758abe) (w 0x94c1114a778846 0x15b411a894c94f3 0x1f943394a7b8242 0xa44f247e58872)) (q (w 0xbf42484a7d8006 0x1a7c1f2861e94ff 0xf841f186b89503 0x139c04f81f29507) (w 0x132c24644e78402 0x1fac3bc4a8585fa 0x8041114a879506 0x2a2e00581329513))) (q (q (w 0x8a4111809903e5 0x28b45428350951b 0xdc61578370950b 0x2a3e15783110f71) (w 0x14e2082c1050cd1 0x2a1a17cc3d305f2 0x1412334c3db0a72 0x1c82548c1d3039a)) (q (w 0x1c82549c72d06b6 0x276c3914a9580ca 0x253e1e6894e93b7 0x28fa49ac44b1269) (w 0xf843f54a3f822a 0x26f62b089bc8fd7 0x195a459c55d1165 0x156c2ec4657801a)))))) (q (q (q (q (q (w 0x22ae2ae88aa8bb3 0x299a159c2b3138d 0x158c53449c78ad2 0x2a5e2b6898494cf) (w 0x269a17cc3f505f1 0x111c28149a7856e 0x1afe2b486be8a07 0x281a075c55d01d5)) (q (w 0x21bc5304a078ad2 0x29de0a48a7694c3 0x23823f4c5630fd1 0xabc35e48e18ab6) (w 0x11962ae84648d7b 0x2202255c4450955 0x4ac44348818ad2 0x11d62218474910f))) (q (q (w 0x12b2454c4f71151 0x159c47344ad8ac6 0x33400280ce91cf 0x33e2b488f2819b) (w 0x1c32479c3f512b5 0x157c312470d8a7a 0x256e2b089768c4b 0x1782523c561148d)) (q (w 0x15743fe45e18ad6 0x2a164768a848ffb 0x19a54cc2730f7d 0x1b4a54dc5750b12) (w 0x5ac4e04a9d8212 0x2a8621c8454953f 0x2a8e3b5835d0d31 0x2a9633d835d0d8d)))) (q (q (q (w 0x5ca553c53d0e75 0x2a34554c1f3000a 0x2ab617183d69557 0x2982557c01f0451) (w 0x2a3c1724ab182da 0x2ad655882289567 0x1246231866b0921 0x2ade3d1846d0f5d)) (q (w 0x1e1a55cc53d0f45 0x26a423e4abb8a7e 0x26a6240853288fb 0x89255ec1eb0445) (w 0x1eaa55fc5330402 0x27e2560c79f08da 0x29340058ac3801a 0x176a562c1bb0382))) (q (q (w 0x6ec526800b001a 0x1d041268ac78382 0x3430f4ac98f1a 0x1e5c565c0070016) (w 0x6ec1268253159b 0x294c2344acf8306 0x2206250888094a7 0x2b463bb84f50ef5)) (q (w 0xcc626683310df1 0x32a569c3f31291 0x13d43cd4ad5804e 0x17ca56bc7970f26) (w 0x3430f882f09ea 0x2b5e56b80070016 0x1c005800d0271 0x5b42484ad98892))))) (q (q (q (q (w 0x2b76006813295b7 0x1e9256fc3ad0a2d 0x1cc2570c7a909ea 0xed425c4ae389ea) (w 0x123417e89c895cb 0x2726236852485fb 0x15ea573c02906a1 0xf6c4bc4ae9815e)) (q (w 0x236646c88b295d7 0x2aba576c3cf0195 0x6142484aaf8042 0x2bc6062822495df) (w 0x1762579c16d0445 0x25e257ac55b0cde 0x95456c4af790fe 0x133c2a04af9849e))) (q (q (w 0x2c006869e95f7 0x2bf635880070d62 0x4d600680070269 0x3400580070dc5) (w 0x3543654aff8ec2 0x49a581c0fd1603 0x12242118b0583ae 0x155c28d8a090a66)) (q (w 0x2a4238cc7190546 0x12044df4b078446 0x136432581aa937f 0x26fc2ed843902ae) (w 0x2b64583820d03ce 0x7344aa818f0266 0x3400580070be6 0x113c28485110cae)))) (q (q (q (w 0x74c0e3871909e6 0x16ec407464b839a 0x136423589b48e33 0x55c317864d08aa) (w 0x176c2ea85d30872 0x6a40c789bf04ca 0x25522e9c1e7041a 0x9b42e985d5838e)) (q (w 0x1c56c853b0be6 0x146c504800d0016 0x174e3258283050e 0x4cc2e982230a09) (w 0x2c32b800d000e 0xa0c143851b1412 0x63c13242878c96 0xa1e0e982868ba7))) (q (q (w 0x1e02325c5090a65 0x20d44fe49b58872 0x55c0f382130b82 0x2c1e29d85f30b83) (w 0x94c282822d0bb6 0x2c26143825704b2 0x94c282822d160d 0x1e34143825704b2)) (q (w 0x96412b8b09000e 0x2c1c3c64b09850e 0x14141168b090016 0xa1c12b825904a6) (w 0x14ec2e08792960f 0x8b4583800d0f1a 0x94c12c82570a0a 0x94c0d489bf050e))))))))) (q (q (q (q (q (q (q (q (w 0xa1c12b825915b2 0xa1c12c82570baa 0x2fc05886aa850f 0xa1e0e682868b83) (w 0x2c00680070dd5 0x2c1e2b287e08bab 0x3a2e0c5c113b5 0x1c2ed49db8016)) (q (w 0x2c263c6800b001a 0x17ca585c2830545 0x283c2ac45f3801a 0x16438c8558961b) (w 0x1a2c3c385650e33 0x2c4604684dc961f 0x75c0e38b0f0075 0x19ca587c2870a7a))) (q (q (w 0x1941a14b138aba 0x2c5e05f8216962b 0x6bc0d580330331 0x2c6e06a81049633) (w 0x4ea4c2c2351309 0x7ee223817703f6 0x16da58ec4870fb5 0x14f43b64b1f80ca)) (q (w 0x14c2591c77b1643 0x29c2592c44f0896 0x8dc4a64b278942 0x15741af895c9653) (w 0x2cb602c80fc9657 0x2a5a597c40d0be1 0x9f413f4b31848a 0x104420685f484fb)))) (q (q (q (w 0x23e61f588f884ff 0x2a32597c411165d 0x18ac0a64b33899e 0x6b400a8160829b) (w 0x640af462b8356 0x2bbe5778462966b 0x8c611c82310af9 0x18aa59bca870fb9)) (q (w 0x1f42315c5770b52 0x1541a84b3987b6 0x2cf6036866c9677 0x294a59fc63b0931) (w 0x15ec13f4b41943e 0x2d1603988929687 0xd3a5a3c30d1219 0x2d2e0358b49861a))) (q (q (w 0x1aae2ee89850d55 0x29ca4c2c0d90add 0x161c355416582ca 0x1aae13a85610e46) (w 0x2c4a539c0d50d91 0x19825a6c4a1167e 0x1aac39c4b4f822a 0x2d4614286e68d57)) (q (w 0x2c4c1b588731165 0x2d461408b5096a7 0x7143ba8b530d11 0x2c4a355c6ab038e) (w 0x95c29a4b5390e6 0x24fa5abc50d16ab 0x15741b58b59882a 0x2d7605d856e96b7))))) (q (q (q (q (w 0x21400982ef0bd5 0x153418e802f074e 0x3f407d84310866 0x209c33180e501c6) (w 0x175c2e7858f0b06 0x9ec06a841504ce 0x14fc3b6402f8abe 0x38e0d180e6810b)) (q (w 0x2c8a072c3a10a0d 0x79c2e842ef8d56 0x1ee4505834e863b 0x141e2b189c8874f) (w 0x3fa2c7c51116a9 0x4543df45cf8176 0x15841168b4e8baf 0x15842eb46ab84ea))) (q (q (w 0x175e3bd873904ea 0x115422c82ed08fd 0x6c407c821888ff 0x261606b89849393) (w 0x5540a88a0b8aee 0x99413b89c904f2 0x16142e285bb04d6 0x79c591c18f0ab2)) (q (w 0x1d343b786e50abe 0x1c2c39180850eee 0x2d72042c77b05de 0x95c15142ef816e) (w 0x1c8e0c788a48e17 0x2262452c56d169d 0x39426e4b4f8a1e 0x2c8404240e589b2)))) (q (q (q (w 0x18402e8578810b 0x200e40181ac96ab 0xfc62d1861907e1 0x1efa1bbc37706f1) (w 0x2cbc31943798ada 0x15b411686608c33 0x2d7e21c8b4c96bb 0x2d86530820114c5)) (q (w 0x15b45b1c22d1299 0x2d9e2b6894c96cb 0x25ba5b4c53b0875 0x169c325896f85fe) (w 0x123417f85348b4f 0x24aa5b5c37b0a22 0xc64257492b830e 0x12be31e84ae96db))) (q (q (w 0x1fe22ebcb210bad 0x1fd424e47f988da 0x2dbe21c8b219202 0x2dc60ff82030445) (w 0x28925b9c1631519 0x2ac1144a25831e 0x2dd60d880ff029e 0x93412881cb0dcd)) (q (w 0x2d425bbc0850bae 0x175c5bb82a303a2 0x12040e3891e96a3 0x8dc3604b7784a6) (w 0x2dee3eb843496f3 0x1cb25bec1bf0f49 0xf225bfc5050916 0xa6a5c0c2a50552)))))) (q (q (q (q (q (w 0xdac3d44b838466 0x2e1e1178576970b 0x2e2601d8a4910d5 0x2e2e39584810e59) (w 0x2954343835b0d25 0x2e361df834094ab 0x10c41b583e10f4d 0xf8c3524b8f8866)) (q (w 0x10d41ae875c9723 0xebc17f83f89727 0x1a8a5cac5350a66 0x1a924c7c895131e) (w 0x3fa456c895115a 0x2e660598b9780ca 0x195a09ac00b0269 0x17ca5cdc1cf03aa))) (q (q (w 0x4cc11145f38f26 0x104c20785f48f27 0x2e760b48a8c8827 0x148a134c18f04d1) (w 0x14e25cfc4470886 0x9f413f4ba18902 0x1c00689da9747 0xc00280de93b7)) (q (w 0x2e96287853481bf 0x30a3c9c1370f25 0xbc428140c38b16 0x162e16084588a07) (w 0x1da25bccb790da1 0x17da5d3c721046e 0x2ea60058007001a 0x46e2b6811b1531)))) (q (q (q (w 0x1df4374874f1061 0xaec19b88f68adb 0x17262e4824a866f 0x17aa418c50d0a65) (w 0x4243614a998702 0x2eb625889429757 0x2a820cec19d0269 0x35407e4baf82ae)) (q (w 0x1940848b029763 0x2b625d9c75d0d96 0x44c33d4bb5839a 0x157c3d4467b8212) (w 0x51c0ed4bb78ad2 0x23a25dcc14303b7 0xbc3634bbb8212 0x2ef63a5875f0ed6))) (q (q (w 0x2efe08a810f0d49 0x1a245e0c05910d5 0x7441268acc9787 0x1f825e2c2a30396) (w 0x42434d4bc786d6 0x2c141514109821e 0x2ea63c88ba8960b 0x28ea5e4ca4111f5)) (q (w 0xfbc3b44bcb8166 0xd6c3f04bcd8d52 0x17563bf85d4979f 0x1f825e8c24f0e35) (w 0x1a3c4ed4bd394aa 0x1aec1f787ae93b7 0x2f5e52d88e297ab 0x1b425ecca3510d5))))) (q (q (q (q (w 0x10543b54bdb882a 0x10543674bdd8d8e 0xf8c3bd4bdf8f52 0x2f6c3d74be18d76) (w 0x2f341ad87c097b7 0x19e25f1c4310866 0x1aca5f2c113021e 0x23842f94be787c6)) (q (w 0x1ad408b86ce97d3 0x2fb65b88a8c97d7 0x2d0a5ecc1d717b1 0xd9402e806101ae) (w 0x1d7c3b2886b11f6 0x2cc5ec874b0dc2 0x2d0e3ef84351796 0x20225e5ca090cad))) (q (q (w 0x2026338886b0c26 0x2fbe1aa8bd98166 0x1f825a1c7e11686 0x43c5a14bef97de) (w 0x1daa5a1c10f11c6 0x2fc6059810f1476 0x20263f083551011 0x2d0c5f8810f17dd)) (q (w 0x2fc64e289789687 0x22641fc82d111dd 0x25e410085130446 0x26a424081d715ee) (w 0x186423d4bf384a6 0x148c015843505e2 0x16443e4858d0c42 0x43c02c80ff0b2a)))) (q (q (q (w 0x11ee08788088057 0x163651a8a5516f5 0x186634588810f05 0x2fca440ca3b1791) (w 0x2d0a5bdc25310de 0xe941fe4b4387c6 0x1fa41b2831b0f92 0x2c1c471867108da)) (q (w 0x2d0e29e8b4287fb 0x2d0c5e4ca3b0eb9 0x11ea5a1c0b3021e 0x11ee5a180b307c6) (w 0x2d0e0a1817d1519 0x8a41ec8029115d 0x1941ad87fc97e7 0x2fd63bd875b0eea))) (q (q (w 0x1d6c3ba8a87179d 0x1641b587fc97ef 0x2d460928b508ffb 0x252429983f50919) (w 0x166c5d94bf984a6 0x68c0774bfb8c52 0x2fec5f14bfd850a 0x296421a4bfb94b6)) (q (w 0x295407e85910c42 0x3c40698125146a 0x29645c94bff81de 0x109c0774b938d16) (w 0x188447e87869803 0x2ecc47eca5b0b22 0xa840714bb3821e 0x1f5c5c940e3850a))))))) (q (q (q (q (q (q (w 0x2c7c3ae47d7946a 0x89411180ab029e 0x300e51a81ae9727 0x43c52c86190f11) (w 0x13b433e8948980b 0x116c27844e189c2 0x28d42db445b8a66 0xf4c29584608cfb)) (q (w 0xf3c22e8978980f 0x29e422d84df180e 0x11a222dc4e1044a 0x14cc2c08221079e) (w 0x116c27584e31292 0x43c5c9445b89c2 0x1f5c0eb84908b03 0x2e4e08780ab0442))) (q (q (w 0x2ffe142804f17fd 0xebc32b81cd17f6 0xb541ff82b70766 0x2e4c1ec83d510aa) (w 0x7bc27584ed1216 0x1db422d858103da 0x1606087847b0a7e 0x242e10f83d108d1)) (q (w 0x18a42dd81cb1805 0x7345ff840b17c6 0x8ac0a7816f0266 0x2ecc2ea80a91216) (w 0x1db41ca838b09d2 0x934087847b0a7e 0x1752485c58104a6 0x43c3eb8b938396)))) (q (q (q (w 0xffc1d884f097f7 0xf641ea82d508be 0x11ec3b6890b0456 0x9341298bfb0156) (w 0x195a22fc53f0b02 0x118c225890b839a 0x117c275821b0922 0x117e2c0824d04a6)) (q (w 0x2f2c2c0c1cd17f1 0x94c48f81ed09c6 0x14fc3b681a90a36 0x2fca5ffc45f08f6) (w 0x7b42768bfb0156 0x14fc3b681a9123e 0x300e5ff845f08f6 0x2ecc2ea80a901c5))) (q (q (w 0x1406f88bb0716 0x1db40d4822b116a 0x2fec055845f08f6 0x14fc5ff8c03049a) (w 0x7340e58c0481c7 0xb5c1ff82b70cae 0x13b41ec83d5115e 0x9345fd80ab01c6)) (q (w 0x1db422f8bff1806 0x1f5a071c47b0a7e 0x8a4055845b03a2 0x14ca0b4c25102d2) (w 0x8a45f9818109ce 0x74c2c642d7844a 0xbe417183d307b6 0xb5c05580c709c2))))) (q (q (q (q (w 0xb5e0b4825103a2 0x2ac11284ed17e5 0x5a416b81d10fae 0x43c3b680e304a2) (w 0x2e12071c53f08f6 0x5a621a868b0c32 0x3fc16bc0590d15 0x1386314859b08bf)) (q (w 0x138c2c0458d82d2 0x116c48f81ed0cae 0x1a5a22dc1a910de 0x2f541f787c10ffa) (w 0x1866087858d0b03 0x238c3ebcbbb14ad 0x82a45dca5b11fa 0x25d426f8899014e))) (q (q (w 0x25d2053c2810996 0x29c0e684cb15b2 0x43c47e845e814f 0x25d43e68a14970b) (w 0x2e140538a7f10ee 0x114416c88ef1426 0x1db40d4891f0446 0x29e071847b0a7e)) (q (w 0x7b42ea81cd0c31 0x11ec3b6845b014e 0x2a2a053c0ab0a7e 0x72c09282a30502) (w 0x10dc0c7849c8c33 0xdcc31b87ed0f9b 0xd4c1a886210602 0x3fc3eb80550862)))) (q (q (q (w 0x75c30c8a5b11fa 0x88c22882d91426 0x2ac08781a9123e 0x2e4a31bc0c5018e) (w 0x116c053863703da 0x11ec29f80e30eda 0x116e53f8864814f 0x230a31bc4ed11d5)) (q (w 0x8a431b817309da 0x1b541eb47d7844a 0x1db405387d691fb 0x38c29f847b0352) (w 0x1f5406980ee814f 0xebc1aa8285009e 0xffc4328b850766 0xf6c5378a0103ae))) (q (q (w 0x13a409c8ad91282 0x6a416c8a0308ce 0x87c129824d021e 0x1db406280c7014e) (w 0x11ec29f80e30156 0x17540a488988faf 0x7342ea4a018716 0xc846004a15849a)) (q (w 0xca42134047808e 0x11c1a9804101de 0x2a4142813d009e 0x21945c288770baa) (w 0x43c45d40418352 0xa1402780ee808f 0x21dc2ea813d11e2 0x13c428c83b7076a)))))) (q (q (q (q (q (w 0x2ac3b6804107a2 0x10f450a80471726 0x1db406380c50fae 0x14fc23d80ab043a) (w 0x38c0538253049a 0x2804477822a8083 0x23ac31b82d903ae 0xb6c50088ee809f)) (q (w 0xa1611588b51186 0xf541ff82b71215 0x13c0eb828509da 0x10407181a913a6) (w 0x29c12682530eda 0x1fb2027c47b0a7e 0xb64509881909d2 0x5a2142c45111d6))) (q (q (w 0x43c3ef816994b2 0x2a3c1ff43b78a7e 0xc4ff806d14fa 0x195a213c22b116a) (w 0xade1ff82b70396 0x109c40c84ed07aa 0x1db40278285076e 0x14fc23d81a90082)) (q (w 0x29c129824d01c6 0x13e0be89248083 0x16341ed84e31291 0x13e055804f03a6) (w 0x13c0e984e102d1 0x74429f810f0156 0x5f4114404f8082 0x1060208251009e)))) (q (q (q (w 0x13e06280c70271 0x2fc2053c10f1101 0x25e2071cbf50902 0x5a624082bd079e) (w 0x2f7452080eb0d8d 0x186458f876b0eca 0x38c57881690cfa 0x94c0d4891f10de)) (q (w 0x29e4012843b029e 0x29cc50342858156 0x1ff43448b510d92 0x6a43bd8b7b0eea) (w 0x25241e6889c857b 0x76c43b85170266 0x3aa1dbc02510ca 0x183c075c41501aa))) (q (q (w 0x22da1ffc82f0bee 0x18641ff830d00d6 0x2bc40b482d9076e 0x10ec2a08285057a) (w 0x6a453c891f004a 0x21bc020847b021e 0x4945e1416984a6 0x1d343b7802f0d92)) (q (w 0x203a142c77b0dca 0x28d407f8597106a 0x75c2658865076f 0x31c1e7846917f2) (w 0x2524299843b050a 0x7cc0ff82011276 0x5a40ef80990442 0x11ec08781a904a6))))) (q (q (q (q (w 0x2b320b4c0ab0082 0x72c142c70117d2 0x43c0eb867c884f 0xac47144e18156) (w 0x1de4543868915a2 0x43c3bd874d0ede 0x25d426588648057 0x11ec0d4802b05b2)) (q (w 0x94020843b0156 0x13840eb84bb08a2 0x19f2270c14f02d2 0x28ec3b044e3821e) (w 0x13a430c888089d3 0x43c5fa80c509c6 0x940a780ab08f6 0xb6422d897489c7))) (q (q (w 0x23ea22dc1a91786 0x20ca274cb5114e6 0x1b541e98a7f080a 0x13a416c89751426) (w 0x1384271854108b6 0x88c48f802508a2 0x2ac23d810f0352 0x116e020843b02d2)) (q (w 0x10ec2288a030055 0x1a5c47086988057 0x138607f80590d2a 0x1a5a271c1cd0509) (w 0x138c276c3ef1782 0x1040b480ab021e 0x75c22d824d045a 0x160440084e089c7)))) (q (q (q (w 0x2b2a270c0ab021e 0x109c1f787970396 0x93427184e1084f 0x5a4020845b045a) (w 0x10d41ad8bde88b7 0x43c1db44e197ba 0x37420443b78156 0xf4409b863f09c7)) (q (w 0x102c1aa8865059e 0x13b404c8431086a 0x15045e180c70fbe 0x2c140eb83b70056) (w 0x11ec08781a90976 0x2dc40a5821d0156 0x10404c81f30442 0x29c5a480468057))) (q (q (w 0x1f409280c707fe 0xac0ed84e90102 0x8840f98b710546 0x5a422d8099043a) (w 0x11ec08781a90156 0xed428b402b8082 0x27c5fe83d9172a 0x7cc22e809d012a)) (q (w 0x76c0938af71796 0x21bc5b0851b12da 0x11e1298229044a 0x1f61298abf15ed) (w 0x132c4778a351089 0x6a44dc802903ae 0x2041994095829e 0x51c0ff84b51276)))))))) (q (q (q (q (q (q (q (w 0x264c0f98855009a 0xf5c04f84050802 0x1504129822507b2 0x13415e80e2809b) (w 0x2d84023816f08ba 0x8a421d807d012a 0x6a4129886f044a 0x53c0c78b0c808f)) (q (w 0xac03ec229009b 0x2b341f78284812b 0x254126822d039a 0x11ec020802b008e) (w 0x1ebc01786d0812b 0xbe3ab86fb0f2a 0xf641ea881b056d 0x27611281f3013e))) (q (q (w 0x29e3d488e10f49 0x6ac032812d1779 0x138421840e3835e 0x49407185b9104e) (w 0x8940ef81ff0546 0x38e0d4824d03b6 0x11c04a858117a5 0x43c23d80410056)) (q (w 0xfbc30c802e824f 0x2740a580e303d6 0x8a40ef814f02de 0x2540d48bf7044a) (w 0x11ec020802b008e 0x934213402f821e 0x11c017809d845a 0x49c020847b0056)))) (q (q (q (w 0x10545a886c8805f 0x1dd43fe88e30d12 0x23f2071c77b150e 0xbc093c2d91426) (w 0x254071843b08a2 0x11ec020802b008e 0x76c554402f821e 0x1e9a071c2250452)) (q (w 0x5a63d786970ffa 0x1f843ee836b14b9 0x38c1168169014e 0x11ec01580470b02) (w 0x6a404a8041021e 0x27403e402f805e 0x11ec0158047005e 0x2d1c419402b8082))) (q (q (w 0x1fb453f8941135e 0xb6450989750daa 0x1e9a017c49108a2 0x1eac3d0889716be) (w 0x114409340478f5e 0x286c5738a04812b 0xa4502409d9382 0x2e72071c65f1382)) (q (w 0x74c01541278286 0x1a642508a2882d3 0x22320edc6930d2a 0x16ec3fa81db00b2) (w 0x2c1c2ac89010fc6 0x43c0e88a63008e 0x6a40938169028a 0x1040a18a8d029e))))) (q (q (q (q (w 0xf520b4c02b04a2 0x21ac0558a050cbe 0x19a44bc869700b2 0x6a454681670302) (w 0xf6c12881270286 0xac0b483ef03a2 0x1f72015c041021e 0x1242020ca3b0ece)) (q (w 0x2f3c57f4169843e 0x29c3d341db9752 0x1a4c52e87d2814f 0x49a10ec6970fc6) (w 0xb641eb428584a2 0x2c0038adc856f 0xed62748bc2857b 0x29621dbcb0f0055))) (q (q (w 0xd6c3ae43ff8a7a 0x1943ae44278f06 0xaa25ac0ff08b7 0x14f45e444e18a76) (w 0x13a6055802b021e 0x13b61cd894f1749 0x16da28bc2d90fe5 0x25041f9851700aa)) (q (w 0x314501814f09da 0x14f4055886f0eda 0xbc1da44ed8876 0x10ec055812709da) (w 0x94c1288168876b 0x43c274843b076a 0x13841db802b08f6 0x1884213843482d3)))) (q (q (q (w 0xe6a1dac4b50b22 0x13a604f84e715a6 0x13b63ba8bcf0eb5 0xa0c25b83ab0aad) (w 0x7cc49b839b028e 0x1242141c09f09ce 0x1f41298251009a 0xedc270843b02d2)) (q (w 0x8942748bf2809b 0x1f629e83b50156 0x2ac112828317e5 0x1f603e853d1792) (w 0x76c3f081cb14a9 0x13b403e824d04a2 0x247c00281f280fb 0x1444546818102e6))) (q (q (w 0x251a0b4c9790a6a 0xd6c3ff80ab0c0e 0x2a1c5e680651476 0x5a21d5c3db0f82) (w 0x1f41ed83ab04a6 0xac23d810f0352 0x1f602684e1076e 0x1b240ac840f120d)) (q (w 0x12f45a8845508a6 0xdac1b08a710d12 0x10e41b287f50c5a 0x240433887e111c6) (w 0x1dbc3bb87730eea 0x2fe428881f28757 0xed60628b43123e 0x139c207c8c311fd)))))) (q (q (q (q (q (w 0xed4112822914c2 0xcd40d4810f0756 0xe944ce85f4876b 0x11b43f487b50f66) (w 0x1e0c3c08b9f06ca 0x23ec43580610f0e 0x19c431685870cb2 0x12f63f088e30636)) (q (w 0x8941148283081d 0xeac29e84bd0156 0x43c1da83350352 0x21ac030899c8507) (w 0xdfc1ea80ab11f6 0x17c42fa865303ee 0x222c538849d0632 0x225c48084390fea))) (q (q (w 0x1eac3ab86fb0f2a 0x5a40fbca870f7a 0xf6c1f483ed07de 0x6a42a1810f0506) (w 0x1e0c388878082d3 0x94c116853d0f0e 0xfbc0fb428382d2 0xa0c1ed83e907da)) (q (w 0x13403e816904a6 0x11ec08781a909c2 0xae1db802b0a86 0x13601383cf11a9) (w 0x72c09289d515f9 0x1ff407586790d36 0x25e203ec6bb0d6a 0x1645ba40eb8902)))) (q (q (q (w 0x75c33c41698226 0x15642c185bb02d2 0x5a6015818f0ffe 0x1aec35a87fd0cf1) (w 0x7dc0e8807c83ef 0x2a3203ec02b02d2 0x5ca0b4c86f14c6 0x2aac48f42838052)) (q (w 0xed62508a688757 0xede3d28ae11461 0x1e8c3cf84f5145d 0x73457e440f8f3a) (w 0xac03e8251049a 0x2bf40e581f688f7 0x1f423d8251049a 0x14f4356407d8056))) (q (q (w 0x1b2a015c07d0056 0xdac5ef407d91d2 0x196447187e1043a 0x2d6c3bd41f78b0e) (w 0xf8434487750d92 0x1e4a0fbc51b03ee 0x1054552447b861a 0x12f647187e11546)) (q (w 0x138635a83e30ee9 0x1b22274c8ab0f05 0x1fa2276c69b07c6 0x1c442fb451789ea) (w 0x7ea28cc5db0c3e 0x2c9438641fb8256 0x16363c68ac68b03 0xa6a307c24f157d))))) (q (q (q (q (w 0x122c5bb46198ad6 0x11f6221847c8c3f 0x221231bc5650cb5 0x21bc5314653825e) (w 0x19a64378b608cb7 0x23e227fc56b09fd 0x159c594467d8aca 0x1b562ae895c8d93)) (q (w 0xede3d383b70f39 0x1e0a10ec36b0439 0x934585470d94ce 0x1d863028a368eb7) (w 0x2b3437383e50fb9 0x14623b7cafd15ae 0xea420445199502 0x1f9c4708ab68f2f))) (q (q (w 0x72c1408acc8f3f 0x1ed62508a668f67 0x14623ebcb810e99 0x1b9c003800b001a) (w 0x50c5b9803a8a33 0x23623efc2510056 0x1e9c34b8b8f06d6 0x1ad23bcc7790f5e)) (q (w 0x295410e877517b2 0x161c3f0865906aa 0xec0e28103150e 0x1f7c21d8adb0056) (w 0x1f8210ec02b0076 0x1f7e0818a550fd6 0x1e7e3f3879f1581 0x76e57e8bef03b5)))) (q (q (q (w 0x8743f5c1c70075 0x9343b7421d8056 0x1dbe0dd81c1045a 0x1de20fbc67b03ed) (w 0x2f6c36886b9022e 0xa8a0fbc1c503ee 0x112456c829d049a 0xa760dd81c115b6)) (q (w 0x1fa42c641f783ee 0xa045d48acd15ae 0x7dc543876f0546 0xec14e81bb0382) (w 0x29a0fbc21d0056 0x1fac0fb40a78f3e 0x14fc5eb41f78056 0x1f7a10ec1f7150e))) (q (q (w 0x2bf405984499012 0x7140dd81c10dce 0x1e0a3b7c103150e 0x11243b9477988da) (w 0x13cc32c85230ef2 0x14fc051820b0b0e 0x8940b580ab0196 0x8743b781ed0446)) (q (w 0xec0e282a10206 0x82e543802b03ee 0x82c3d38bc70d2d 0xec0e28103150e) (w 0x13ac111420b8056 0x7041058adb02da 0xac0fb803b0542 0x494366420b853e))))))) (q (q (q (q (q (q (w 0xa7e3f089030fc6 0x11263448bd90cf1 0x1e8a344c53f0f05 0x1dea14fc103053e) (w 0xed42c646cd87c2 0x4ea1dac2a30502 0x238c5978519032e 0x11dc37787510f1a)) (q (w 0x14a4388850108f2 0x8b41268251166e 0x19643208b9f076a 0x87455d8a870b0e) (w 0x82c0fb802b0076 0x1ebc1fe87a2843b 0x133c10e87590f32 0x7dc3448a8703ee))) (q (q (w 0x8b43888ac883ef 0x161c3208291076a 0x7443d9421d950e 0x1ae44068697178a) (w 0xac01d8109043a 0x42654385870c42 0x82c084810f0d75 0x714349410983ee)) (q (w 0x7dc08486b5023e 0x82c14e802b0076 0x1faa084c02b0076 0x42608481f78056) (w 0x241a105c02b0075 0x764918455003a 0x7042c687b51751 0xaec4b3421d8376)))) (q (q (q (w 0x2ea45a9821c876b 0x6ec0e081a9109e 0x1ed43de829e843b 0x241a14fc5870c82) (w 0x128c1b4801509ee 0x21ac26c892308aa 0x10e45338a39098a 0x1e643d18ab70d32)) (q (w 0xee4055829f0f5a 0x19c431685870c82 0x240444583b70206 0x1e8c55b8aa086d3) (w 0x53c14fc29f0f5a 0x7ac1db83691382 0x8740e2810903be 0x19c431689011116))) (q (q (w 0xbb42fd82c887fb 0x251402b899d08aa 0x1e7434984390fca 0x19c431687a50ea6) (w 0xa7c164c8fb10d6 0x2ac1b4814f025e 0x40c1fe82250446 0x18b410581c50772)) (q (w 0xb2214fc1090ce2 0x1eb2164c6f317d6 0x11b43da84550872 0x8940a780ab0592) (w 0x7fc1408b71081e 0x18b414f82a304da 0x161c33886410cc6 0x82c0e283b9043a))))) (q (q (q (q (w 0x17fc18341098212 0x6340c884710b3e 0x18ec260849706c6 0x2cac0fa8b4d0c82) (w 0x161c58984a10daa 0x1e8456686970872 0x1bec3ca87af0f4e 0x7140dd81090f56)) (q (w 0x82a084c20b0382 0x876084824d043a 0x42410e8acf008d 0x4261f786b6808f) (w 0x19043da853f0f11 0x1e0210ec0470b0e 0x1a24023821d0a7e 0x11e0238abb008e))) (q (q (w 0x299210ec14316e5 0x604017429f8956 0xbe4ba8a03012a 0x82c04ac43b15b5) (w 0x99a0c0c047050a 0x70424842c981aa 0xbb60b6822309d6 0xa7204ac1c10129)) (q (w 0x82c0c082ed0542 0x94410e4047808e 0x9461ca89628303 0x1e1a023c1f7008d) (w 0x247a14ec7810e1a 0x76c37342a192be 0xd542248a5483b7 0x1ffc41387e111ae)))) (q (q (q (w 0x202452a42ed950e 0x1dd435a87e10166 0x7140818a8705da 0xf8456642ed8416) (w 0x43c0ed43638dce 0x6ec3ad818115fa 0x14ec023820b05da 0x6ec3ad8363008e)) (q (w 0x82c17681c1008e 0x10e427b801c83b7 0x2c242f9846d0fa6 0xbb629e8786803b) (w 0x209c1b1c8d70d15 0x40c29e81c50ffe 0x1e0a1b4c0470416 0x11c1b483fd8a7a))) (q (q (w 0xd8429d801c86d3 0x18b4256835b06ca 0x19c42c384470f92 0x2b345d4846d0fd2) (w 0x1d6c0dd81c11612 0x82c0ed83b906d2 0x25a4229401d808e 0x1adc47484390156)) (q (w 0x11a0edc3db14ae 0x224a00ec01d07fe 0x7dc00e4369829e 0x82c29d8094803b) (w 0x760fb8047003a 0x1ad2023c11311ad 0x11b451040958166 0x2f543e086590d6e)))))) (q (q (q (q (q (w 0x29c2c383ef0f7a 0x7de0628852814f 0x1d0c3a485170e89 0x145c35b43ff8e82) (w 0x91435a86bb0d66 0x9d459843ff87fe 0x103e3a187a90d6a 0x29921ffc3ff014d)) (q (w 0x14845ea87c10942 0x161c05383ff0c82 0x91438840a7803a 0x14fc3c0873b0d5a) (w 0x742c385dd081e 0x10ac4ad40a7814e 0x161c2ee866309fe 0x1a7435386a504ea))) (q (q (w 0xfac5ea87c10d5e 0x29e00e80a707de 0x238c13f827d0f7d 0x8ac04f89c084fb) (w 0xffe1f786a487d7 0x1ab2207c5b10531 0x1e0452c85e1048a 0x29c00e8aa70a7a)) (q (w 0x11262678a048857 0x10ae00e8bbf0855 0xf6c1f083d50bad 0x11e604b869e88ef) (w 0x29e21583fd014d 0x1b7a215c1151755 0x745df44ab822a 0x13ae4ad87ae895b)))) (q (q (q (w 0x29c00e874705da 0x13ae29e84ea85db 0x29c3a3811505d9 0x239c35640a7803a) (w 0xac41d48aac85db 0x4c426e439b8736 0xdb402944ff825e 0x90c239827c80a7)) (q (w 0x1f2427a88e10a46 0x177417645018ce2 0x22ba28bc58705db 0x1bc415c439b8736) (w 0x15f412185288a33 0x146227cc4f91152 0x1cea28cc2b506da 0x1ab228bc01d0a2e))) (q (q (w 0x9d42c385dd1662 0x163639d853b0f12 0x1b943bb85010ef5 0x14061e287d70ee6) (w 0x9f63aa86f704f9 0xd5423586390931 0x1f842918439031e 0x240432c87f507fe)) (q (w 0x1d143a4858709ea 0x1022cfc03b0e82 0x256c35d4041848a 0x228a020c0ab0082) (w 0x16c63d187ad031e 0x14041e8834b0081 0xdfc32f8a050156 0x1ffc30a803b0812))))) (q (q (q (q (w 0x102c2c38659173e 0x1063f0835511c6 0x90c27a82e704f9 0x112c3f385230c7e) (w 0xc042d8896108d6 0x1f845cf83550082 0x161c32c80a70b3e 0xec28b89010fea)) (q (w 0x256c5ea4041803a 0x29c00e859f0082 0x11ac4b084088083 0xb14291837f04fb) (w 0x10e432c840b06aa 0x1d042c388e30fc2 0x1d141ff874909ea 0xd3c1c488988a03))) (q (q (w 0x27c493459f8ae2 0x145c4ad85008b63 0x175a2f0c01d014e 0xaec41783c30726) (w 0x1e6c2cf834b00e2 0x724551459f86fe 0x1ffc30a84090b3e 0x12ba2cfc3550816)) (q (w 0x11ac0cd852309f2 0xc044b08497093a 0x1fd41aa831b0b3e 0x238c3f084390cb2) (w 0x1d643d685871202 0x17843cc87a30dfe 0x145c02085010976 0x2f52020c01d014e)))) (q (q (q (w 0x2812020c0410bc2 0x14f428b419b8cbe 0xb12020c041093b 0x1adc0ed84390a3a) (w 0x18b43ff85830f7a 0x1020edc3ef0ce2 0xd2a020c5170a7e 0x105436144af9132)) (q (w 0x21a413444f98e92 0x23c2280c8e309f2 0x7243f084bd06aa 0x34c06e85010076) (w 0x20bc4ad86de897b 0x13e443487be8a03 0x12f428080db11c6 0x11dc1bf81da897b))) (q (q (w 0xf842eb80d312ca 0x89a0edc0dd003a 0x4cc41786df0d56 0x7dc0ed8479026e) (w 0xf6c1f083ef0bae 0x29c00e8541097a 0x1f1431440418082 0x10624e804083b7)) (q (w 0x14fc020801d0b19 0x1cfa020c4ad0082 0xe0c54c43ef822a 0x11e602087868707) (w 0x11e224ec3751695 0x743a3811509d6 0x1540d644798082 0x12f60b58b44895b)))))))))) (q (q (q (q (w 0x27aa28bc005153d 0x29bc113451d800a 0x119e50184ef08ce 0x13be225844d0999) (w 0x280a2a0c0c513e1 0xb642de89e50272 0x224c02284088b1b 0x16f62f389bc8b3f)) (q (w 0x1b02093c92b024d 0x25c4fa45e190f2 0x8ec35840978012 0x18e657288ce8bff) (w 0x476349811d0d69 0x271231fc0030621 0x13bc4e646898902 0x26fc24089828d57))) (q (q (w 0x131e26385568dcb 0x1c72373c7910571 0x7c1eb46f1915a 0x15743d340238046) (w 0x1d6e00e870d8ab6 0x1dbe435805b0d15 0x1dce39480b10d61 0x1a623b7c76f0eb9)) (q (w 0x45439d477780b6 0x1dee0e4803a8ef3 0x1a1e39b81230d0d 0xea385c2810e15) (w 0x434358478d838a 0x1e6e0eb8be48d63 0x210a3cfc50d0ccd 0x2c9446747b382ae)))) (q (q (q (w 0x1ef611a8a968f6b 0xea3e2c5650ed1 0x7145f247d3831e 0x1f7e40287428faf) (w 0x2e5a3f1c55f0ed5 0x1fb639686b50162 0x1cb23fec0b10cf1 0x169a402c79d02ae)) (q (w 0x253c11248098306 0x1d9e3b38768901b 0x8ac11681df1041 0x1eb240cc16d13ee) (w 0x15a42af87a5050e 0x21fc24587da9037 0xa1c0a1848b04b2 0x1f6e0f68bca84b3))) (q (q (w 0xd42278c80d09e1 0x63c3fd480d923a 0x210608588409043 0x28aa421c10b0d05) (w 0xc8e19189150006 0x1db63c08a370ed9 0x1632422c05b01fd 0xed41a0458d9326)) (q (w 0x2e841038ade876b 0xfb42fa484f8cce 0x4416643e987d2 0x14d2064c0c90bf2) (w 0x2bc2166c24f1512 0x3141c643ed83d6 0x10cc18f84c2871b 0x214e1b086210c82))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,846849518089030855946956030024),(14,136352395354240),(17,118761685377159),(21,106115154051119),(23,74962330121229603585056975),(29,1425454),(32,9150620989088540393593),(35,193521630511121),(38,119310837670039),(39,1022435325195247754),(40,544755278406032920444406988938),(41,72845492303143909704466573),(62,1288149350664634390),(66,14362787926),(69,316950433231964209254878150678),(71,152227352245898735853438927594917670198367073673498505373524025416),(73,66498742345067554189582476),(74,131948912238615),(75,66499000698578074529357971),(78,599232499923529774631753007250),(83,1117024664419754112),(97,118477903405421912725274630),(100,970600002496104893035108171847),(102,14362787991),(103,1657386792527913033),(104,127007620407462),(111,14631002247),(113,73148498539327906527953046),(114,921139219441970303187357696050),(117,9187564043225643098295),(123,1040455772629557383),(130,1288059731944095769),(132,133049028067417),(141,532509),(142,1080943082922844193),(147,1089998118584770729),(153,91819019944070),(154,1026919682631098536),(155,98416089710726),(156,124804368777350),(157,14905419600110310195234),(158,95117554827398),(159,99515601338502),(166,222109000056931),(174,616564265785070719723181228206),(175,10847144907794660253702),(176,10847144912192706764806),(178,1121523315976298665),(180,623997044361407791257462694068),(184,819750800968704134),(185,1035923583082487942),(186,8486322025257252274310),(192,1089977224978096297),(202,11544125578),(204,16616688737389691836617105506075492358),(205,73148498539319109830754438),(206,125356406562984),(211,968388282986668167),(236,864792844959056016),(237,1589841041568497696),(248,133053122248883),(249,133052988022930),(251,986407080079843475),(253,1819518574713471015),(261,106115154428032),(270,1089972277175771305),(280,123617129618052973334986786),(286,11806492703664101392409),(291,9298244508218461757648),(296,8966158069548157690003),(300,1121529364297031849),(308,70372771094554),(309,70372099964954),(315,1414199006162493482),(318,623994625698017236170212327529),(319,15053106169082238533698),(321,1035937327380496551),(322,1089998116370178217),(323,139104932995265),(334,13577920662914650030188),(335,61147023387112470661561340508800090146),(336,1035929081647349934),(342,14794739153262386675778),(345,9298280542513911234761),(347,1040450275608486038),(350,1026919682631073959),(353,100066766545042),(354,576524531696156754),(356,172627352502301),(357,12027736546106405347334),(358,1121515066753458342),(363,119856431489039),(367,1040455773166289031),(374,1855602901364776992),(375,14351864157160289263626),(379,1035947225669755014),(380,1121514518809747640),(382,8855486620551492485288),(387,1486230763086635018),(398,576523978249003034),(401,69521389070624137638699208),(405,1067478470241165512),(407,72846340947973834312122568),(408,1135039612819472525),(411,111229698818183583326920775),(413,1121529912375042229),(418,1044962121035997319),(433,12987489691782712328224),(436,96216798019623),(439,1026937277300465809),(440,1135039611141693582),(443,1085492868750647441),(444,4362567712),(445,1139547610493149365),(449,19109680895795185690677187267669344262),(450,1522263958689046546),(451,1522279351851835410),(454,972895731307700371),(461,599232500292500697545736077446),(467,8855432564711244300430),(469,73148498417721920294600872),(474,100953275899579284265820174),(475,916151800548492188689950965810),(500,15052993573043099418649),(501,1089987120582672534),(502,968375087236817043),(503,15369502753),(504,2434136767347830231678982132613144),(507,136354006221005),(509,16644776150),(510,16980508784),(511,105561237168192),(519,38688024574639534816673824),(521,15052993575241854238749),(524,1139536064883155144),(525,1026942225773822109),(526,1117027414004408500),(529,1139536064882999453),(531,131956026753105),(533,12886179873),(541,1982691),(542,1884387),(543,175930249584696),(548,69519986919880963575038067),(557,119860592238607),(559,10552519474048621871126),(562,4612194982365254656032),(563,330794342172799683370721218246018749218966),(570,2454431560583041301546289728946210),(571,945861484931391577),(572,1117019163707097216),(573,66196326490279354777616518),(574,297137347494716228791800496162),(575,891425031574052344718489354278),(582,1080992019110232232),(583,74962293209726508034818248),(584,9150666051479267508390),(590,1085487920612253835),(597,864771402066083873),(598,166035852746794),(599,8892357580805170086086),(602,10552519508133482332182),(603,131957301805228),(604,5111783787408652626005325860470984),(606,932345739924816007),(607,1089990971155439762),(611,626472924513770026206316077244),(624,131955757547609),(625,8117553796212875042955),(627,16443400371),(628,14020606479784984936508),(629,1117013112164720672),(630,117658213883932),(631,16175112400),(632,604188189753717388217981264050),(636,1135012669683376192),(639,203417369329699),(640,9298023784551680098336),(641,2434178864865653283477311055216692),(642,819754099772031030),(643,13872496542763753201720),(650,1117027414004367540),(651,1089971726882881671),(652,626472622171585122908306514120),(654,8929206034605582499975),(672,69521315270132644193656966),(674,113808983597127),(676,1135039611208826985),(684,3539072),(694,65889556564314830814937128),(695,14351864145614343323654),(696,8486466158039661658246),(697,14499438098204019736582),(698,14647012050793696149510),(699,14315123789751604543522),(700,14942159955973048975366),(701,15089733908562725388294),(702,15089887040847405711394),(703,3449143),(704,1121523865262686420),(705,3514655),(706,3547451),(707,3383424),(709,13208332681419566997542),(710,616563963442885807079188152454),(711,1139547609419489461),(712,3383583),(716,9187573042176412975271),(717,3547423),(718,14499591230488700059682),(719,544759813722733556204414746766),(720,14794739135668052885538),(721,14499591248083033849922),(722,3187015),(723,9335174031211019157688),(724,3186983),(727,3350823),(728,116010826260627),(729,2973999),(731,211690075355004942),(733,3547439),(734,238052656554016),(735,4722780858017976107030),(736,14362787863),(738,3547447),(740,2434136759790973803798492227059736),(743,1288059732145324039),(744,70372771119130),(745,172627352502319),(746,119858848432296),(747,14362869846),(748,14020088512500852293692),(749,1035908187906162790),(752,94907392157221485462020122),(753,927808048926761015),(755,3547457),(756,576491542320398358),(757,2028448957264014187361744988487686),(758,307039356319737415769300418588),(759,3318099),(760,14942313105852063088706),(761,1089970077414260850),(762,15052993570294320398402),(763,1080944184179867760),(766,3187019),(767,125902202019895),(769,3023183),(770,3481935),(771,3514703),(773,3187027),(775,1121523862846480534),(777,3449175),(778,3514711),(780,1441214007528063008),(782,1044962122311057582),(783,9187564044323611140274),(785,38690090862202111517982752),(786,563009332418183197),(787,114363101438023),(789,50180425894264476946815888659252052002),(790,3449191),(791,3481959),(795,4464634531778367258656),(796,5111783787408652626005326196048072),(797,3481963),(799,119860459298951),(801,1666395090623021111),(802,1414193508939915290),(805,1139547611231748280),(806,3449203),(809,247607957162471252242194317318),(811,1026919683100868776),(813,623997044361407791257462669479),(814,11806492703664302719005),(815,1035943925054292115),(816,576496490458316832),(818,576529479028670524),(819,1121530463808970968),(820,623997044361407791257462661287),(821,127008761258150),(822,1040445877024571527),(823,3121280),(824,3440768),(825,3473536),(826,576509136654090262),(827,7261726632732959085979889155498082),(829,10470162465),(830,1585333594590093344),(831,14564376781),(835,927847086018904097),(836,75264524642109967430238414),(847,80273610948632),(853,76171514199754417752367308),(856,15368462369),(862,8486488679886492393677),(863,1657393389933232207),(868,66524816007200),(870,1135024762164027481),(874,8389533776),(875,1288077325875019790),(877,819735405792378934),(879,864771402066083904),(881,927821796849270862),(882,9187564043226314096814),(883,1080980472493310064),(885,119856566452358),(886,7822338331537795268742),(888,1116998272918487097),(890,981899081869263046),(892,1135039612819472588),(894,1121523315976560841),(896,1135006073687965820),(901,1121502422235349149),(902,136355549028477),(903,12215181455),(904,4722911480553876947000),(905,15975709130773248729130),(906,66499000698578623949652111),(908,8590319633),(909,1139547609419415733),(913,70372771119151),(941,1117024661936726141),(944,15680196381248863199246),(947,9298276038911934242894),(950,100953792421997814362005518),(951,8043708236834030223382),(952,14315123807345938333762),(953,15369420823),(955,1134986279256711183),(956,14631305249),(957,16174424110),(966,12953198638),(969,828762946549137542),(971,8117553800061904306330),(973,16174817313),(975,9187573055923462799541),(984,12322934004626561294410),(985,4722830383870988599310),(986,9187577558973267247304),(987,125359158403281),(988,113813011112078),(989,166029410254865),(990,1441187618913443865),(991,70373106745376),(992,136355548889177),(993,932357836364963985),(994,136353267327054),(995,4722659247633897537550),(996,3449209),(997,38690090862208707044245536),(998,199026838945839),(999,3383599),(1000,193519952724033),(1001,1425451),(1002,4722762843619466625046),(1003,12953444385),(1004,3088695),(1005,73449032767664997121982584),(1006,576527280542253112),(1007,1080969474155085885),(1008,70374650413088),(1009,138552290582606),(1010,576523981134807078),(1011,576527279736946744),(1012,544999334170386520),(1013,16174817326),(1014,86447051359318076710838304),(1015,972895730972352647),(1016,8523422700980246069390),(1017,8412692695292820635790),(1018,3416427),(1019,68727060889680),(1020,576527280341049424),(1021,1360143716006092842),(1022,79168528375824),(1023,3506304),(1024,2351232),(1025,157783073046542),(1026,8855473083357954695207),(1027,14630445079),(1028,9335174031211019157673),(1029,108205613165563492789141574),(1030,7674777880953391005831),(1031,20267261966),(1032,111225898316026437010325561),(1033,15200662114419358572576),(1034,123615875086320927223398406),(1035,1711436585998581813),(1036,4685689757393953524971057843535898),(1037,1121529361075282034),(1038,13761568335255637671942),(1039,157233853964302),(1040,166033168457775),(1041,1044962122311065775),(1042,559606930624056423382736355374),(1043,3514721),(1044,2892097),(1045,3416379),(1046,14631305345),(1047,1134987379708313724),(1048,1121529913448792245),(1049,1040449725382910154),(1050,3481903),(1051,38688024574639534548189198),(1052,1396217593001721878),(1053,38688024552116588206301206),(1054,2810167),(1055,2810143),(1056,3247018808625047150606),(1057,864770297587572761),(1058,1288072926284922897),(1059,1040432131183337622),(1060,1117010367546597430),(1061,3416445),(1062,414379548592275488),(1063,76171514204273961841918163),(1064,544759813907237043329574289551),(1065,1855553422804754464),(1066,824241204979908742),(1067,126451555524632),(1068,3383631),(1069,2892111),(1070,9298280537558256320614),(1071,1139547611231748312),(1072,136351656714294),(1073,1044962120432017583),(1074,7674777888649368436870),(1075,1040432130981970062),(1076,138548934615101),(1077,70370891841550),(1078,16644964481),(1079,16711983288),(1080,8855414550312466382990),(1081,3481969),(1082,9187582063123053093072),(1083,131955691233424),(1085,981898531508961418),(1086,1035947773276839975),(1088,7600761190282103619606),(1089,1012721393541574235948188811274),(1091,2089335797133173826439968242941962),(1092,113643749955256794804297784),(1093,3416435),(1094,166029410222094),(1095,38688024574639534816624654),(1096,936862532081139847),(1097,96218408665226),(1098,136343804387383),(1099,136351119769643),(1100,1085492868750647503),(1101,119854888067127),(1102,68916852369334729495330955),(1103,1103514963975757970),(1104,1085481323139809415),(1106,4362567736),(1107,8486479672687237652682),(1109,1711436585461579836),(1110,136352327213111),(1111,8486470663288824971398),(1112,936862535235461255),(1113,202318529044560),(1115,1040449725315760270),(1116,864776898751234109),(1118,1085485721589465289),(1119,118211594494102),(1120,1080969475833266320),(1121,968389382498336903),(1122,100616455241779),(1123,1026942225236975816),(1124,1121523865061097589),(1125,1035933475129811008),(1126,136903694680169),(1128,7261870236196289693586831184281622),(1129,16913006721),(1130,977398780709625990),(1131,1585329197147226129),(1133,136905573990569),(1134,819750799357165583),(1135,1288077324331466777),(1136,563016481593032760),(1137,70374918914080),(1138,1630371792168960074),(1140,157232310493206),(1141,1040449725517127830),(1142,96218677321870),(1145,9187568539678377894089),(1146,1121523863249158325),(1147,1657386792527921231),(1149,70370891874326),(1151,126455515504774),(1152,3408000),(1153,576529477686001693),(1154,14020102025498287898653),(1156,576529479565672540),(1158,116009685147786),(1159,1121523865060548665),(1160,576509136654090295),(1161,4722911466257004249113),(1163,50583440990233),(1164,114363102478471),(1165,932356186828890247),(1166,109413756493959),(1168,1288077325875019802),(1169,13208413754460270772294),(1172,1121523315976634537),(1174,1121523315976364201),(1175,8560329705974331457736),(1176,972895730904776839),(1177,100061531529270),(1178,1080992019110232231),(1180,100065692762251),(1181,1121502422705299616),(1182,1396163716999209010),(1183,70374918848544),(1184,1040450275608510671),(1185,1121528814205984976),(1186,576504185160384529),(1188,1121530462130938039),(1189,16617114724944771795730637837180223498),(1190,70373106712608),(1192,12507189738243388162054),(1193,1855553423610355792),(1194,810743601982406702),(1195,2028448957264014187371642271105058),(1196,76171514199764864455123152),(1197,8389140512),(1200,1135039612819472587),(1205,1135007172125237302),(1207,131957033582809),(1208,75264524642109967228846280),(1209,940909693458729988909940834361),(1210,1044962122311327951),(1211,70377133318176),(1212,1121523865061171383),(1213,623997044361412295409798979800),(1214,7627077366491404415415201427030088),(1215,16644776141),(1216,1540294300318351379),(1218,1751936541212762118),(1219,13577380165530571038800),(1220,8929206035155875692742),(1221,1085494518957547718),(1222,1085494518957662409),(1223,136351656190009),(1224,132505110683753),(1225,1121521666105204940),(1226,133056478109894),(1227,1121523315976626377),(1228,132506990485703),(1229,8412683685340961161351),(1230,1842008533760172038),(1231,1504253408134668358),(1232,8296332496021207130562548075782162),(1233,103375628089503363965288518),(1234,199018182058061),(1235,9335174029561080512725),(1236,1121530463808970936),(1237,1040450275608019079),(1238,12618036865563303231567),(1240,11806492736650255728672),(1241,1135039612752363721),(1242,126458467868771),(1243,1666395641519685651),(1245,66499000730108219589451930),(1246,175930249584672),(1247,75264524642109965081100456),(1248,1089971726278901906),(1249,127006881923177),(1251,1585329197416046624),(1252,767614100285683728870908674075),(1253,972895731106373779),(1254,76171514199763214113824972),(1255,133604354646154),(1256,1121528813870399654),(1259,7121294492848293650486),(1260,12214255649),(1261,810742502202146832),(1262,1859803),(1263,932356186829086859),(1264,896312544523829383),(1265,1044962122311000233),(1267,133056410730662),(1268,1396179110161997846),(1270,98416425255046),(1271,14020102025498824507437),(1273,120410348683342),(1275,1040432681274695830),(1276,788210208669253766),(1277,69823804979453883109982342),(1278,20267261990),(1279,968391031765778567),(1281,1040455773166624934),(1284,15369437304),(1285,247607957051759260403119644678),(1286,16980033590),(1287,238047421874214),(1288,1396179110161997862),(1289,125908511481958),(1291,8412692696942356586638),(1292,128107534688406),(1293,73148498413213370851410063),(1294,118207567044679),(1295,127008760782983),(1297,1090003058870067217),(1298,1360214646318710831),(1299,119852606349335),(1302,1049465171377447046),(1304,1666395641519857714),(1305,1121528814205796553),(1306,113259361722383),(1307,12322888959833724805134),(1308,13577380161131920351249),(1309,576504186167099414),(1310,576517380843626510),(1311,12886081569),(1313,131951865233435),(1314,1504264403250921486),(1315,68723839221802),(1316,927847080649941007),(1317,1089967324742025232),(1318,1026926829993582727),(1319,8412584591307698462866),(1320,864790096045736000),(1321,8523413693231168536710),(1322,131955220938833),(1325,138553096110173),(1326,9298248963432396005392),(1327,1035927977571672118),(1328,9187577558973266985127),(1333,1896078671618916402),(1334,9335174027362191507637),(1335,131957033476281),(1336,199018853187631),(1338,16913465473),(1339,9335151509361906786461),(1340,1121502422369714342),(1341,4362526745),(1342,118761685573767),(1343,1117024664621293736),(1345,16643727447),(1346,576949579437753854169768378502),(1347,16644751449),(1348,1103483076057931942),(1350,1089972277175812262),(1352,1085473625283657782),(1353,1080977172481056822),(1354,927841582420713487),(1357,1582191371073917348503010435743750),(1358,138548935098401),(1360,1612351895497400358),(1363,16980115520),(1367,101167351849095),(1368,75264635363083714307678375),(1369,569518312424582741825109966982),(1370,75264635363083714307678358),(1371,9298276032309361516649),(1372,126458535051366),(1374,828762948898177171),(1377,564555066033151200969620537478),(1378,1026926829993582734),(1386,117661100073106),(1388,124806650757288),(1389,74962256293718160435437736),(1393,9150404784419448447030),(1396,123615100178949695544115210),(1397,1121523863517585497),(1398,977390530680995974),(1399,1117024664487215270),(1400,968375087236792467),(1401,1040432681274720431),(1402,563016481593065532),(1404,1121521114201645228),(1405,16913219699),(1406,98967590600728),(1407,927840490828922958),(1408,14631010331),(1409,1288149350664634382),(1411,66526359715872),(1412,1035926881885814886),(1414,70371898638374),(1415,16980517057),(1416,13651108582381641228307),(1417,28455182449),(1418,1504245711217672239),(1419,1396163716999208998),(1420,411077715929231053555740716837871848407046),(1421,157233853997081),(1422,1121523315305357481),(1424,70375321452586),(1425,316950432678566390093127737378),(1426,16711983320),(1427,1630371792168960047),(1430,1288055334098911249),(1431,14942425704639981224002),(1433,828762948831068275),(1434,10847144907794660253719),(1436,193528609767489),(1437,114363102445583),(1438,1040445877024596103),(1439,233653469462570),(1440,8523413693231168536719),(1446,68727060840490),(1447,76473745672688417816322255),(1450,14942159963120948363279),(1451,1121529912375124149),(1452,576529477149130781),(1454,101709188136992),(1455,563013182924054570),(1457,101713416036384),(1458,12415672352),(1459,4362534944),(1460,2072803),(1461,626472924366146514227314466984),(1462,13429788193594314154028),(1463,576523981134839850),(1464,103916131229862),(1468,9150404801458388541468),(1470,1089967328701857904),(1471,75264229273503114548084790),(1472,188022327369750),(1473,11806492703664235683872),(1475,960671696029278924051612762146),(1476,62266764043574415167062038),(1477,9187527987483609186358),(1478,100948589850123809736286222),(1480,105559089668160),(1483,1288072927291637782),(1484,10551929466763308433433),(1485,1085492866602918033),(1487,1693423836756484184),(1488,1121528813870317752),(1489,2535548816574497813508442351271970),(1491,9150512902143969075257),(1492,1080962878159519856),(1494,9335174030110903369933),(1495,13208386727914703872047),(1496,157232310493198),(1498,1085492317719527592),(1499,16913399937),(1500,131953543463056),(1503,1572897),(1507,576522880616235025),(1509,6789212565475876470904),(1510,136353266999374),(1511,576522880616620064),(1512,1139547609419407541),(1514,138555109113945),(1518,1135020366264770638),(1520,138552827412569),(1521,106394622792125096169013280),(1522,1179681),(1523,126450683027543),(1525,131951865233441),(1526,1089975026022015142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387278,get4 s2387278 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387278 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eaa43cc0c71261 0x1941a041098212 0x1fe03f81dc90ff 0x1232442c3cf0a71) (w 0x2b42bd48a39432 0x22d60c1821c9153 0x200e02c880301fd 0x22ee1278a891351)) (q (w 0x233e00180090195 0x17ae1cf808d0bd5 0x66246cc1770355 0x21c01b801902ee) (w 0x3fc07e81af035a 0xde0fc859b0b76 0x199a0ccc39311d5 0x6944a148e78a1e))) (q (q (w 0x11f60bd847c91df 0xa62315c8d90c55 0xde2f3829b006e 0x402478c10f0d6d) (w 0x25e400e41019002 0x23f60c7826a91f3 0xd6c21a885b0681 0x241e41983f890b7)) (q (w 0x1eae2b2881b0f55 0x4da40dcb910785 0x14c025413780e2 0x5b42344053869e) (w 0x2c0038ac29217 0xc2c2a98332922b 0x234c29e882c8667 0x236c0cf81348aa7)))) (q (q (q (w 0x155a09ac5350406 0x1204264852d0646 0x17041e4419f8912 0x14b641f83c48647) (w 0x264c17b863f114d 0x263c378463f8dea 0x27dc29788228de3 0x2e62416c79d0e5a)) (q (w 0x1544298483f821a 0x234e2598a328aa3 0x122c42f843b1251 0x1f3c21d8a2490bf) (w 0x6fc384829b0bba 0x1cdc57f81cf0d0e 0x144442f84810aa6 0x2e8411686670a12))) (q (q (w 0x12c437e86ec8a13 0x2b64006800b000e 0x142444c88ef1286 0x239c42f844f0a22) (w 0x154426645098cce 0x114c31384968aa3 0x19c4480862d0fea 0x2c2429d85f30872)) (q (w 0x11ac2a9849f0966 0x2bf2313c5510916 0x1e4c116829b0242 0x18b422a815716fe) (w 0x25542c386710bba 0x2c006846b0aa6 0x17cc21c8a51000e 0x44414d46878a76))))) (q (q (q (q (w 0x193422a84d9041e 0x161c33885dd0c5a 0x14d4279879316fe 0x10e4528846b0aa6) (w 0x34003853b0be6 0x12ec277848b0016 0x8b4091894c8ddb 0x1a1c0e4800f0dda)) (q (w 0x2c0038a511612 0x13bc25d8553001a 0x2532003c5510916 0x1a1e2a9822d147e) (w 0xcce28783330571 0x73c19986870a69 0x189c003813d0346 0x4f627785510912))) (q (q (w 0x18b422982bb10c9 0x1d043a284390ce2 0x15442358553027a 0x1c29d81bf039e) (w 0x197c4e5819e827b 0x23fc29d853d151a 0x96e245825a8667 0x136c21c81e70e55)) (q (w 0xdfc3c2850f89ae 0x28fc22f462787aa 0xd4451686270156 0x14f412d853509e6) (w 0x1ffc2c186710c9a 0x19cc41a880f00aa 0x6fc09e83330076 0x68429d8551039e)))) (q (q (q (w 0x1cba09ec553000e 0x115c22981570872 0x1cac53d86b284b7 0xd4415d825b0e82) (w 0x18b441a880f00aa 0x154c01d86710ce6 0x14ec0df855108d6 0x67c150425b800e)) (q (w 0x1fbc0df81a10a7a 0x4f4002825b03e6 0x1e2a880070a76 0x154209ec05510d5) (w 0x253439d419f8992 0x154449425b8aa6 0x115e215825a8667 0x8b40cf85570846))) (q (q (w 0x144429a82030a7a 0x13bc2a88489000e 0x154c49f40078a12 0x1c1ba8355147e) (w 0x12262278b4e833f 0x8b413688a50e75 0x122426385350a7a 0x1e003819f0816)) (q (w 0x19c20cfc3e30fc1 0x1d72244c4d90c9a 0x20ea263c0070a7a 0x1182264c0b1021a) (w 0x114a17ac92f05ea 0x2cc3544509857e 0x189e5d387368aa3 0x19cc4a688731021)))))) (q (q (q (q (q (w 0x1a1e085886a8cbf 0xf22376c10d11bd 0x19bc2a547098c2a 0x1fbe2a987be8cdf) (w 0x23d2408c6050ce5 0x95c41842038406 0x12842ae866e9063 0x20ee1b584328cdf)) (q (w 0x11fa42fc35b0869 0x11ac3e5420f841e 0x200407e447f899a 0xc5618a83068f97) (w 0x20061ee83df0be9 0x2d6242dc56910b5 0x9cc3f748a58abe 0x19d208cc2910232))) (q (q (w 0x9d433247ef8582 0x236e27a89088ccb 0x219a47ac22b0e59 0x43435a4909943e) (w 0x24962a98900923f 0x1d9422a87f31199 0x19c44a282bb0c5a 0x2edc21c87910fca)) (q (w 0x6dc0e281030d26 0x89410480ab1276 0x5a455885130cd2 0x14f43d4875b04a6) (w 0x1e0c0a7879d0f4a 0x9ae0f3826a8eb7 0x125a3c8c2fb06f9 0x1232493c2a70556)))) (q (q (q (w 0x282c07e492985fe 0x2ec117823304e2 0x21ac4a687bf0b36 0x24ae14885530ab2) (w 0xbbc133826f0aed 0x26145c342ef81f2 0x194c17788fb0bd2 0xa442a985590b0a)) (q (w 0x8cc02f806305df 0xa6414d892b04e2 0xa442a985870bba 0x8d405887c69263) (w 0x195e0df8656926f 0x1e12244c4390911 0x154c3ff49479462 0x255621d8a02929f))) (q (q (w 0x2a32311c5650c45 0x1742404c17d1012 0x2576055822503be 0xac4afc5650f0d) (w 0xa1c3f149638076 0x154c26247c58f8a 0xd7e1af83408fc7 0x26a24b2c2f108f9)) (q (w 0xcea4b3c24f0a1a 0x93c0f6850d09e2 0xf8c05a83c68677 0x25a6576887089e3) (w 0x23e425c88f31509 0x5b40db81c512d2 0xbda479c01d004a 0x6ec5e5496d879e))))) (q (q (q (q (w 0x89455a81630402 0x74129851b0452 0x1d9452a86d492f3 0x2bfc28881c50ed6) (w 0x7412981631562 0x279c24649838376 0x804026853305fe 0x70452787db059a)) (q (w 0x264129886f0a36 0x6ec4c1801d14f2 0xbdc3f9498392f2 0x94c4378a8511f2) (w 0x11ec17e498f803a 0x2bc44b488f911e6 0x6dc0b48513131e 0x8840b68ab10366))) (q (q (w 0x74129886f004a 0x25a217ec1c1038a 0x4da23dc871004e 0x264166847b003e) (w 0x94c17e8a79151a 0x2b5209bc1c5003a 0xbfc24684691406 0x2a3404c82cd06f6)) (q (w 0x10ec00e825314f2 0x6dc2888ac485fb 0x21bc09b82fd1562 0x4de0e0801d04a6) (w 0x2ac40db850d1589 0x6ec09b87db14f2 0x146c4bc89830382 0x4de00e825310de)))) (q (q (q (w 0xbf61a9832106a1 0x24ec5f681a10fb5 0x29e4129851b03a2 0x63c40186988643) (w 0x4de09b820a88f7 0x15a409b83fd176d 0xbfc49a4137826e 0x7b45ab883114f2)) (q (w 0x40c2af847a891b 0x2ac5b8893b03ae 0x21c609b82530452 0x21c4479c1cd1795) (w 0x4dc28d825314f2 0x9345b882a290e3 0x21c64388a74849b 0xaa126c24d11e5))) (q (q (w 0x132c04e487190e2 0x7b4100860f1352 0x276129822103d6 0x226406583cf10c9) (w 0xd3a0f5c25310de 0x7ac004807512c2 0x3ac4d485131132 0x894150861f004a)) (q (w 0x94c43781d7013a 0x21bc0e682bc804b 0x72012c02504a6 0x21c4012809d94ea) (w 0x22c2012c1370076 0x1e220b9c1730506 0x20ac13386cb04f6 0x7ae5808b030b26))))))) (q (q (q (q (q (q (w 0x9609b81d30049 0x94143853d12c5 0x1f140154025826e 0x9609b803b004a) (w 0x92133c95d11f5 0xf0a012c137038e 0x12243a2413786fe 0xd4a141c5530e82)) (q (w 0x122603982db0612 0x1a2c9c3e10861 0x5ca3e2c3351326 0x1eac2a9416782ce) (w 0x20ae14384c68f57 0x26c22a0c0050a81 0x15ac14c48658ac2 0x20ee2b4883a8ad7))) (q (q (w 0x10242fc56910bd 0x15a442940418aca 0x21c6086893690a7 0x123a123c4ef048d) (w 0x26c04b448f89de 0x22e2b0808a812f 0x1fe2458c55f1205 0xaa42f547f98ac6)) (q (w 0xe0e15483828bd7 0x23aa25ccb250971 0x2c9431c446788ce 0x15762ae89528c73) (w 0xa6223fc56708fd 0x17742b3c2910aa6 0x25b2479c0ff0b22 0x146c02048f9804e)))) (q (q (q (w 0x158e2b187108083 0x236a09acb250269 0x1584332455b8ab6 0x19961278b6a8ac3) (w 0x2e22388c569179d 0xb6423348db8aa6 0x240e1b781a688cf 0xcae3dc832b069d)) (q (w 0x257a49bc27913dd 0x7600e809d0a7a 0xf542cd80ab01fd 0x254e0df803a813b) (w 0x50c00e82531011 0x121c32582849013 0x88a142c01d04a6 0x146c5048bcb057a))) (q (q (w 0x2022325c01d04a6 0x15a41fe4285850a 0x279a404cbb707fb 0x19940f6895d809a) (w 0x9419a81430e36 0x74129822914f2 0x192c0dd83aa92bf 0x94c2d382850cca)) (q (w 0x257c32543ab803a 0x82a2d3c1bb02da 0xa142d3495f9012 0xa16404820b0756) (w 0x224a190c32117c9 0x2bcc4fb89ed155e 0xeae00e825302da 0x80416689290a65))))) (q (q (q (q (w 0xa1412981690302 0x7453c895f0756 0x146c5048a4c8303 0xeac0c0848d04a6) (w 0x2643c9801d12be 0x741298a790452 0x60625086248133 0x7424681bb0c95)) (q (w 0x257c1d5809902c6 0x12364a2869882c7 0x257c1d581630eb5 0x1b5424645a78132) (w 0x7142d3833514aa 0x89449d80ab0206 0x58c32d86690412 0x298401282851012))) (q (q (w 0x26400e83ab04a6 0x2294276409992be 0x183a0b1c7e117c2 0x50c43580ab1146) (w 0x202400e825302d2 0x16c0b4c53f050a 0x166432d43ab804a 0x252411282290402)) (q (w 0x1f840dd83db0196 0xc00e82530756 0xcd452a80990012 0xa14404802b0076) (w 0x20443b643ab804a 0x22bc2738ab4891b 0x94c0128335044a 0x139e04c8003003a)))) (q (q (q (w 0x14e423586bf0f11 0x21cc310885f07b6 0x2ac07f85970b22 0x94c1d5848d09ce) (w 0xec19a8a55003a 0x16c14288090056 0x12363c183ab804a 0x1e743ba87610ce5)) (q (w 0x16c1d5848d02d2 0x2024012833514aa 0x1f842358aea82d3 0xcd452a801d0fee) (w 0x1a643498809004a 0x2b120b4c169050a 0x7140b442098412 0x8220b4c8090416))) (q (q (w 0x282453088ff036e 0x24ec19080030a36 0x7412981690206 0x257416641698132) (w 0x7040dd8a4f0fb6 0xcd453c822912be 0x94c28d8a09004a 0x5a404c8009003a)) (q (w 0x2640b6820a8133 0xaa04cc80902d2 0x1344ca41698abe 0xa8430f80eb12ce) (w 0x94c0128335044a 0x7340e9864b003a 0x2a8442e40eb8132 0x1f6c30787ab08d6)))))) (q (q (q (q (q (w 0x94c28d80eb0442 0x16d431681a90976 0x192c0b48065035e 0x26414381cd03a6) (w 0x94015814f003a 0x40c0eb847a804b 0x29e428d8259049a 0x5a412982290156)) (q (w 0xae00e8099050e 0x146c0e681d30fb5 0xac04c801d04a6 0x1fac00e802514f2) (w 0x251c3c0401d8132 0xf8c35640259116 0x1aa204cc4350057 0x2c435440eb9636))) (q (q (w 0x1ab4058872482d3 0x82e0c289e28413 0x886002800900ed 0x2192126c7bf0e75) (w 0x2c43524253846e 0xa160e1865684b3 0xf2208fc11f0fc1 0xcba150c219107a)) (q (w 0x212190c3af0f6e 0x1cda197c5d7003a 0x9fa1d5c74306b6 0x11ee218843506b2) (w 0x62e0c582710e25 0x91a246c8750aad 0x25ea123c4cd0aaa 0x1d1a190c4810642)))) (q (q (q (w 0x154c3a18741130e 0x1b1c139873689cf 0x155618982ac89db 0x166635682350e75) (w 0x1b2a083c1070d9d 0x177414c45a78a7a 0x104a14cc2730b22 0x16d621987d107be)) (q (w 0x1152159c4cf0565 0x2ed20bdc17b02ee 0xf843f041d383a6 0x175e37888e088ab) (w 0x47a08ec11d0e85 0x2efc0cf411f86ba 0xd5400e85530d4a 0x1b7c0368351033f))) (q (q (w 0x9c4e0461f803a 0x1ce436f861f0052 0x745df4027803a 0x246415a89ce8053) (w 0x1b7c39c8027033e 0xc2439d4027803a 0xd4416980270572 0x1ce439f819f1232)) (q (w 0x9e00e86df00da 0x1c620cfc4bd0075 0x74341801d0aa6 0x9c00e86df033e) (w 0x67e02c8036804f 0x2402169c05d1029 0x1643494025804a 0x12f600184bc8c3f))))) (q (q (q (q (w 0x1562312c95b0f11 0x28fc312419f833e 0x154c4a6464b9736 0x261446f4657803a) (w 0x23ec16980368cb7 0x1abc34e86a70bea 0xf7c27083e310a6 0xb4e2c3855907ba)) (q (w 0x154c3f083551019 0x26744004669803a 0x214c357869d0d4e 0x161c27083e305a6) (w 0xb4c557866885a7 0x9c008801d0aa6 0xec1978003000a 0x8b432b42d3897a))) (q (q (w 0x1401382d30caf 0x12041a242d38006 0x145b180268cd3 0x1b2e00e85530006) (w 0x3da38cc3751231 0x119c28e475b93ba 0x5bc001804f1356 0x1b41a9404f81ee)) (q (w 0xad418886f506fa 0x121416e800307f2 0x19a43ad804f068a 0x191c413809885bb) (w 0xd142358553098a 0x13c00e8bbf065e 0x1d6c3c186690eb6 0x139429a40998cd2)))) (q (q (q (w 0xb7407b816f0446 0x2641aa866c85bb 0x26402a880e8133 0x8b430c85dd0f9e) (w 0xc002802705ba 0x13c01484bd0076 0x1d6c3c186690eb6 0x10ec07b404f8cd2)) (q (w 0x7c448404f809e 0x122c0b982290133 0x13c48c853d12c2 0xb7601486cb097a) (w 0x2704115853b0c95 0x74127825502e6 0x1401384ef009e 0x26416e84bd0006))) (q (q (w 0x5cc0b3822882e7 0x26625e804f0132 0x89c07481df03d5 0xcec29780df0152) (w 0x12fc21e84cd0a76 0xc2419283270052 0x231c02a80210252 0x69c48c899307ea)) (q (w 0x31c46189ff1336 0x14277809910f2 0x76a027c04f003a 0x21bc0148435045a) (w 0x21e41ed89930e7e 0xdb41aa801d0aa6 0x25dc5f04099809e 0x154c19a83db098e)))))))) (q (q (q (q (q (q (q (w 0x9c01487e1003a 0xc02783550132 0x13e00e8553000a 0x16ec0a782d7035d) (w 0x154c1c885590452 0xb4c06388c3003a 0xdac3474099809e 0x147418482b90dce)) (q (w 0x27fc1aa89190132 0xb4c43c83f5018e 0x742a987e1009e 0x13c169887907b6) (w 0x26600e855316c6 0xb4c03680c71335 0x1b432b886e80db 0x12f401d804f0132))) (q (q (w 0x240c5e3868280db 0x21e406389ff07b6 0x1b439f80270e86 0x742a980050006) (w 0x1d0a014c029009e 0x10aa027c68311ae 0x50c460406d803a 0x2a632f8b068133)) (q (w 0x37e23181870921 0x8fc1218521053d 0x1fec5aa814c81d3 0x536593818f101e) (w 0x59e15e8ad913a1 0x14e20b9c2fd0571 0x5ca0c3c48b0306 0xe2c0b9c2d91426)))) (q (q (q (w 0xd544c841a79282 0x7ae3018a3883b7 0x21942e880f30429 0x17142f3822f03c2) (w 0x1302079c2750ab2 0x126452384d30a06 0x2c4c31d887304ee 0x19bc1d285590b0a)) (q (w 0x12842b0831b04ea 0x784178895683c3 0x1b5426082330636 0x179c5898873087e) (w 0x9d433783a50ab2 0x1d5c37d84a10ac2 0x3cc25d870d0f2a 0x282a079c4bb0e1a))) (q (q (w 0x14f43d641e1847a 0x166c3d58558844f 0x1c5c058805901fe 0x8ae478801d0e5e) (w 0x35c29e814d0f59 0x19cc47d88350c76 0x1bdc3d280b10f56 0x23c400e872f0eaa)) (q (w 0x1c5c115869503ae 0x89a115c6b70f0a 0x179c3a28121137a 0x1adc11585530ab2) (w 0x9044a642278f0a 0x23ec12f82148457 0x8f62ac85c50162 0x288a10bc23b042d))))) (q (q (q (q (w 0x89c3a28a4b038e 0x1c441ad8b8c84ef 0x23bc24082f4853f 0xb5e0fe884685a7) (w 0xb761a9804910f5 0x1f82192c8a907d1 0x42647887ab0212 0x17cc26282571199)) (q (w 0x71c0dd81c10f4a 0xf6c2c38641044e 0x42447887ab0fc2 0x13145be85f284af) (w 0x1c6c29c846b030a 0x26f43d64227844e 0x25341168227068b 0xf6c08482570e8a))) (q (q (w 0x19042ee88f10fc2 0xd12084c7ab0b0e 0x23c43d585870bba 0x89c29e8784844f) (w 0x5ac0b68040844f 0x424113827682d7 0xf1c2a284348213 0x16542c886130c42)) (q (w 0x95e13a856a844f 0x6d600e81b50e09 0x242c0b6804d0599 0x19d41ed82cc809b) (w 0x154c0268a030e72 0x5b421d890b0576 0x136055801d0e0a 0x1a9413bc10b1089)))) (q (q (q (w 0xd3c39b85590b36 0x12440e484cb0d06 0x1244e080ab009a 0x6d4449819d0012) (w 0x5b439f8553024e 0x74382843b1046 0x21ac0378842809b 0x1cdc51f8944836b)) (q (w 0x2ac433855300e2 0x82c24881c90d06 0x1c140b6804d0876 0xf944204345803a) (w 0x4fc06287390d4a 0x6fc3418a51068a 0xaec3a384910392 0x2424105816d1216))) (q (q (w 0x13443380550876 0x1a9209fc01d0e0a 0x154c0628a53036a 0x2ac02a816d003a) (w 0x7ae0f5835e836b 0x1c403487370d06 0x146c41281b50dbe 0x11442a9820d027e)) (q (w 0x242c15d882308d6 0x219c02a843b1212 0x1a600e8705009a 0x280c39c80b30d0d) (w 0x1a0c35281eb0e6e 0x294414281bd0e86 0x1a44fb884703fa 0x134433820b00aa)))))) (q (q (q (q (q (w 0x208c485846b0576 0x5b439f85530876 0x1cea026c01d0e0a 0x1a6026801d0a7e) (w 0x4fe57981ed0509 0x4220dac1a1051d 0x9ec57a41bd8a7e 0x7b627a866e83d7)) (q (w 0x2192105c11112b5 0x211213dc27512e6 0x422142c05b076a 0x7940a6428f8a76) (w 0x2c8c2dd863b03ce 0x1ad20a6c5590ce6 0x15942b486b9050e 0x2c8c0e286a083cb))) (q (q (w 0x157c29f810903ce 0x1a9c34e853d0d76 0x1a9400e86a30d5e 0x1aea1a2cbe5022a) (w 0x1ab20f2c55f03ca 0x16c3904345868a 0x16c3b4435f8d02 0x2d4396437d8d2e)) (q (w 0xa1c34943f98d6a 0x200c2b285690d2e 0x1e8a233c03b0fa6 0x157c34c448b8abe) (w 0x7960f28552898f 0x154c00e855f0e65 0x7c626781f089a7 0x120437288310875)))) (q (q (q (w 0x2c42db44e5803a 0x131c02c81e517ca 0x134c2a9815703ae 0x1b9427281d2898f) (w 0x122a0e9c553003a 0x6a453a81d3098e 0x794058846683a7 0x74430855317ca)) (q (w 0x74c0d48553050e 0x2c0a0e9c55303ae 0x9920f2c5b90b06 0x74c1fe44678ca6) (w 0x122c0e98bb68917 0xec0e3886c83a7 0xff2245c55303a6 0xff62a9848b050e))) (q (q (w 0x74c01d81c7176d 0x4f40e9c3fd0aa6 0xff60e98558827b 0x1efa245c1c50d2d) (w 0x74c3a187df020e 0x23bc3cf8166820f 0x74c03287ca898f 0x13964ad876a89a7)) (q (w 0xa52277c1150d49 0x74c3ff429583a6 0x1e24105868a8a07 0xc3420d84e28a3b) (w 0x2a5407586c68a43 0x1ffc2c1870b00ca 0x2202075c1d3003a 0x49403286a90162))))) (q (q (q (q (w 0x7454a80eb0206 0x188a075ca3503a6 0x8ec29e876717ba 0x1943b48bcd0d52) (w 0x49422d801d152a 0x116e51a80eb0206 0x7ca1c8c3910211 0x143408441f3899e)) (q (w 0x145626785148a1b 0x42221dc4cf0875 0x74c14d44df89be 0x10d60e984348537) (w 0x149a218c1d30861 0x74c294452783a6 0x148e0e985228a53 0x422292c1d30a49))) (q (q (w 0x133c1cc438b8716 0xe561ca81088733 0x153a261c1d30985 0x74c260453b83a6) (w 0x14fe0e9854a8983 0x10ba219c1d30865 0x74c2a6442f83a6 0x142e28581088a8b)) (q (w 0xa5a0f7c1ef0211 0x74c262429783a6 0x152e0e9886a898b 0x227a2a6c1d30f8d) (w 0x133c20e454f899e 0x154e0e98888883b 0x17a22acc1d311c5 0x74c489455f83a6)))) (q (q (q (w 0x15960e987d48ac3 0x26222b4c1d31221 0x74c2c34595899e 0x16de0e987dc8b0f) (w 0x19c22dcc1d312f9 0x74c48045d183a6 0x17ce0e986728bd3 0x223a301c1d311f5)) (q (w 0x133c4e0461983a6 0x191e0e987e08c47 0x286a25cc4cf0971 0x74c3f2464b899e) (w 0xb160e982c48ca7 0x24fa32bc4cf14b9 0x74c2df465f83a6 0x19a60e987228b7f))) (q (q (w 0x2c32336c1d316dd 0x74c5cf467183a6 0x1a1e0e98a3c8ce7 0x2e0a347c1d31475) (w 0x74c5f1469583a6 0x1abe0e988368d43 0xba18ec1d30639 0x133c071402f899e)) (q (w 0x1ade2678bec81c7 0x1f9a1dbc4cf076d 0x74c48246b983a6 0x876267821c8d8f) (w 0x103a053c1d3014d 0x133c0cd440f83a6 0xfae26783ea8337 0x11e21cdc4cf0735))))))) (q (q (q (q (q (q (w 0x133c093447983a6 0x1b2e0e98818824f 0x1dba373c1d30f65 0x133c31c46f583a6) (w 0x1bde267884e8c73 0x22d201bc1d3006d 0x74c2644705899e 0x9ae0e9826a8993)) (q (w 0x1972385c1d310e1 0x74c3f7465d83a6 0x1c5e0e98b208e1b 0x4022c9c1d30b25) (w 0x74c33a410183a6 0x1c6e4b381088ceb 0xa0a133c1d304cd 0x74c0b14283899e))) (q (q (w 0x12fe26784be82c7 0x24da391c4cf12a9 0xcec084472f83a6 0x94612881088677) (w 0x23f2330c1d30cc1 0x74c126473983a6 0x11ee0e9847a849b 0xa622dac1d30b69)) (q (w 0x74c115429983a6 0x67e0e9819e8457 0x9a2190c4cf0641 0x74c054426983a6) (w 0x133c0e980248153 0x145e2678516804b 0x7820d3c1a70211 0x74c08f41e183a6)))) (q (q (q (w 0x8f60e9823c823f 0x132113c1d3044d 0x4fc084404d899e 0x11560e98454827f) (w 0x204213dc1d304f5 0x74c591473f83a6 0x5360e9814c8e8b 0x4220e9c4cf13cd)) (q (w 0x133c22d4109898e 0x131e138856688b7 0x133e00480050b19 0x2cfa2c6c1e70abd) (w 0x12623aac5f30872 0x1d6e2f9863b136a 0xff23b0c3e10f0d 0x6cc23147678b76))) (q (q (w 0x79c05f82188edb 0x1e161eb832e8edf 0xcee38d843d0675 0x190221ec84b0a75) (w 0x226c2af471b8b0e 0xa3c3c3872503ce 0xf4c197479f8a7a 0x90c29483db0776)) (q (w 0x137427b837f0ada 0x88c0fa81df1462 0x10e400e873b1666 0x1e9615d853d051e) (w 0x8b4294842d04b5 0x1314174814f0f4a 0x129425189231542 0x1e0414e843908da))))) (q (q (q (q (w 0x1e0c21d870515b6 0x222c2f9862f10e6 0x1e1c2e887c90bd2 0x1e7c00e853d051e) (w 0x2c44443442d8156 0x1ce43c080310872 0x9bc0a181df0922 0x62c3898b330446)) (q (w 0x222c3be874f0876 0x6b44fe814f0bd2 0x2ac3cf801d0e76 0x16ec216803b031e) (w 0x62e29e828f07fa 0x248c17484f70ad9 0x1fe40a985070946 0xa74138826f0872))) (q (q (w 0x8b406f82950f02 0xec4fe814f0316 0x1e7c00e873b085a 0x179c3c1843b0156) (w 0x18bc43983fd0b76 0x1e1c2e887c90be6 0x1e7a0a9c53d051e 0xeec1df84dd118a)) (q (w 0xf6c15d83d7065e 0x1e0421c85631246 0x18bc3c1843b01be 0x1e1c2f4888b0be6) (w 0x8b40a9853d051e 0x62e2368aa081bf 0x27f401d8adb0f02 0x53c0bf8a110e4a)))) (q (q (q (w 0x1e0c21d822d01be 0x18bc1fe85c50b76 0x14f414787870be6 0x5b44fe803a81bf) (w 0x226c508417f829e 0x1e040bf8725052b 0x16ec3c1814f0316 0x17cc31783fd0b8a)) (q (w 0xa7629e828f0f0e 0x1e1c1fe85c50529 0x54c14e82290e4a 0xa5629e828f01be) (w 0xef41ddc2bb0f09 0x158c49184dd07b6 0x1e021dec28f0872 0xa5410883bd15de))) (q (q (w 0x8a4392879f03ce 0x222c0a980df053a 0x1e1c2f985e90c5e 0x14f43c1828f0876) (w 0x14f4106820881bf 0xff42e281e7042a 0x22440e4153851e 0x130214ac4dd01ca)) (q (w 0xe1214ec4c312ca 0x30632780c10c16 0x39414a83a10112 0xa7424984d909ba) (w 0xc740c8818d03f2 0x17cc43981e704d6 0x3021dec5e91116 0x137407282950742)))))) (q (q (q (q (q (w 0x30614e849309b2 0x8bc2ea81bb0e75 0x63406041f583ea 0x17cc43981e70322) (w 0xef404385e91116 0x163c1ed8362810f 0x71415185d50206 0x10ec0b2853d0376)) (q (w 0x9b42cc80c1851e 0x1d3c2a1808704ca 0x16140f3851b0dd2 0x1144281882707fa) (w 0x10ec0b281f5045a 0x1ce2043c53d051e 0x21c01d888d01f2 0xff42dd81e70422))) (q (q (w 0x12945054087851e 0x1df4374874f0982 0x174c0fc85f310e6 0x5dc2c281550e72) (w 0xa561fe85c50432 0x1cec14980151255 0x124c132826d0182 0x16a432a815f01ca)) (q (w 0x130425285770afa 0x121c14a803b03ea 0x53c0bb846308d6 0x54c11680870432) (w 0x1d3c21d854308a2 0x146c3c1877d0dd2 0x16142e281e701be 0x21cc281882707fa)))) (q (q (q (w 0xa3c2f4888b0be6 0x25bc29a40878a7a 0x28c427980df0a66 0x222c0f380870f02) (w 0x306147853d0bd2 0x228c22983c1065d 0xcba0a9c0ab08d6 0xdfc15d83c107b2)) (q (w 0x155430641f58156 0xa4e19783851326 0x7d4229846f144e 0x2240c181530a62) (w 0xe84060822d042a 0x10e451884dd09e6 0x18bc44580870f02 0xff42f985e90b8a))) (q (q (w 0x1d3c3bf828f03ce 0x37c29e87830efa 0x8b43bc829a810f 0x28c427985330183) (w 0x14f4147801d0e76 0x7429e877882a7 0xe7c20985ec83eb 0x92448b86470636)) (q (w 0x65c2d0857d0b96 0x27f401d821d0baa 0xf6c279814f058a 0x8b429c85331666) (w 0x54c0f181f50536 0x11ac238846f06f6 0x1df4374874f0a86 0x1cec06f851b0f06))))) (q (q (q (q (w 0x10e40438725003a 0xff42dd85870bba 0x14f414785e91116 0x65e0a1866482a7) (w 0x53c0cb80c11665 0x177431781531542 0xa3c22885870be6 0x1c9400e873b01be)) (q (w 0x96a060c53d010e 0x1c9400e8779045a 0x5fa0a9c53d010e 0x1e0404387250ece) (w 0xcba0bfc53d0182 0xb341ed83cf0cea 0x8a459982bb0156 0x1e040a9817f08d2))) (q (q (w 0x37c04387250182 0x306147843b0a7a 0x37e38e81e70505 0x1cb40a9c7110e41) (w 0x1cb411a858c82ff 0x1ce20cbc7430d6a 0x45c45841f583ce 0x8a61ed8558822f)) (q (w 0x45c124ca0d0e65 0x7aa08bc6c107b6 0x45c35141eb882a 0x96e29e8732822f) (w 0xa561ed85d70e61 0x2764114c40b0451 0x6944bf84b6853b 0x16dc2798557161e)))) (q (q (q (w 0xf6c14482a3045a 0x2a440f6872c834b 0x8b4151826d0502 0x1c740d2873311c2) (w 0x696398811707b6 0x6c21b802f065d 0x17e42fa839f058a 0x159c138859d0afa)) (q (w 0x1fa442f872b0e42 0x1c7c36c87270e5a 0x18542c386210bba 0xf6c2ac831b0a06) (w 0x147c121823f05e2 0x1bc429441ed8e62 0xf6c14886590e62 0x147c5b342818b0e))) (q (q (w 0x114452f82c48513 0x18c42fa85b9073e 0x1b64393859d0afa 0x161c32c83db0e3e) (w 0x90c0f684c70976 0xbc414485b7047e 0x1f442ac831b0502 0x177431081a5022a)) (q (w 0xa741ed87310b0e 0x7b60de8724834b 0xa0605582b70b81 0xa262c888590509) (w 0xa760e681cf147d 0xbfc17d82470aad 0x10742598a77051a 0x48427742cd828e))))))))) (q (q (q (q (q (q (q (q (w 0xbee1aa86468243 0x26fa012c1e70049 0x940a0c141037e 0x8342ab84f30876) (w 0x14f414684b3051e 0x5244698422804b 0x102c32f42ff804a 0xa7417f835506c7)) (q (w 0xb361668025804a 0x108a17fc9991315 0x12cc21d82ff0292 0x79c456855e85ff) (w 0x18da1dec3d50156 0x8dc23f835507c2 0x73429e829d0e76 0xa3417f855709e6))) (q (q (w 0xef404243c18966 0xb340e6820d0782 0x940a38515075a 0x12cc14682ff0aae) (w 0xa36012853d0f0e 0x1d02166c8210f41 0xb3436482ff9042 0x6fc01d83fd0b76)) (q (w 0x9414e81cd051a 0xa3602c8686804b 0xa3a166c62f0be5 0x9cc2d34025804a) (w 0x1bc414e80250cc2 0x73439d81cd041a 0x55c33840258a7a 0x6fc01d818f0f02)))) (q (q (q (w 0x10ec01281410a7a 0x392012c20d051e 0x15f43288635041e 0x50611782330b42) (w 0x73610a8b350425 0x83e060879b177d 0x1caa109c52d01fd 0x63c2508755120e)) (q (w 0x1ccc38182b5055e 0x20cc1fb429d8612 0x1b6a1dec36d0dca 0xf2c290840901b6) (w 0x246421d83bd0d7a 0x107c184836d095e 0x45c39482af056a 0x2b8c2a48522877b))) (q (q (w 0xf6c39489930e62 0xf062e887c90a86 0x229c180818f0cd9 0x6a41de872b0782) (w 0xf3e31985b8877b 0x1f2429182f10be2 0x1744323831b081a 0x1b943988ae30ab2)) (q (w 0x276438f872708a2 0xfde21d872d07b6 0x1cb41fb82fb0779 0xef60d483db13b2) (w 0x104e1ed89d905f5 0x134446f82610cdd 0x102418088e50936 0x2cf400d86db01b6))))) (q (q (q (q (w 0x160c20984a108a2 0x17a43fa85030c2a 0x1dc42d2836b0d02 0x191c18d840d06ca) (w 0x264c042871f0e4e 0xae41d485210d46 0x156420581170e52 0x6e19a89d907b6)) (q (w 0x1d5424b8191060d 0x6c20ec72b14be 0x17f42f487f50942 0xc6c20683650ee2) (w 0xf6c4ec86470ab2 0x6e38f8727066a 0x1cb42fe84a10839 0xb9c37e86ab0ee2))) (q (q (w 0x150c38f87270562 0x1dc220ec43b0e42 0x114c15f82c70cb6 0x11ac2408b8b14be) (w 0x107400d872d0df2 0x1c7c36c87270e42 0x18b4323831b0826 0x160c2f487f50ba2)) (q (w 0x1a8c4c980850a06 0x156420685430e52 0x6e4ec83db0e4a 0x1c742b3822b1745) (w 0x1c7c36c872703ae 0x1a042c385dd13b2 0xd6c1ae83590e5a 0x276432385590036)))) (q (q (q (w 0x26a200dc6a307b6 0xa6c282822d0a22 0x1c7421d861d13c6 0x104c14388ef0902) (w 0x6c39985870bba 0x6c39980c113b2 0xe041d282c48457 0x17b41788508857f)) (q (w 0x8ac3958a5f057e 0x1c9c4c980850036 0x45c07087290e3e 0x276432385590636) (w 0x6e2e8862d07b6 0x1c9c5978ae3079d 0xfea115c7310e3e 0x148c235843b12ea))) (q (q (w 0x1f241ed872115c6 0x92400d87310ba2 0x1ae417885ec857f 0x1c9c14a86f10aa6) (w 0x1f2408b80e10e3e 0x1564323831b0ba2 0xa5639889d907b6 0x17b41d2839f0589)) (q (w 0x1cb415f8a5f0782 0x1a041b5835d06ce 0x1c9c0d28295024a 0x104c08b80e10e3e) (w 0x1564323831b0036 0x6c1fd89d907b6 0x6a0d2c67f0037 0x754282429592fe)))))) (q (q (q (q (q (w 0x73c258848d0516 0x45c212835b0e5a 0x54a0e7c3550036 0x1c942a1801b053a) (w 0x276432383550492 0xfdc52f415387b6 0x1caa145c1530492 0xa5428d83f7011e)) (q (w 0x1fd42e8864d0c5a 0x2cbc319828b0bd2 0x1c841ac82ad0c1a 0x1c943818153077a) (w 0x156420687270c8e 0xc4c12489d907b6 0x2e2a047c71f0036 0x1b6a0a9c46b0d7e))) (q (q (w 0x1cca124c0db01ba 0x17c0e7857b08f6 0x1224056872106be 0x92407e80fb0022) (w 0x1c7c36c872701a6 0x1a8c047801b022e 0x27643238725034a 0x160c2c3862107b6)) (q (w 0xc243e141cf8a06 0x72439687110e42 0x26ec1a5428b93b2 0x1a041ae87210612) (w 0x191c1aa81cf0516 0xf6c0d28725083e 0x23c00d811713b2 0x61448a401b852a)))) (q (q (q (w 0x45e0ff81f0811f 0x17420bfc9d902fd 0x81c0b341858c9a 0x70c0df8ba10cce) (w 0x73e11b8296834b 0xaca103c7090a05 0x1d22145c9710d12 0x10214ac8691172)) (q (w 0xfbc4ad4297897a 0x5240a2870114a2 0x1ac41bc429d8296 0x5240a5814514a2) (w 0xd54107865e855b 0x9b42ab840b048e 0x1134225844f055a 0x31c28b420f853a))) (q (q (w 0x83e10780c0818f 0x83c380895b14a1 0x1ac40a58149028a 0x52c0a4814514a2) (w 0x5260de877e828b 0x1ca411685ff1411 0x27a20a5c145003a 0x1714394814b0ee6)) (q (w 0x51400e814907fa 0x28fc03584aa828b 0x14d410f87228293 0xdbc1a6414b8f6a) (w 0x4342a5420f80d6 0x15403586df0d3e 0x7404d80ab06a6 0x152a123c3cd10f2))))) (q (q (q (q (w 0x91c00e80ab147e 0x2ac2a5424780aa 0x153214ec05504db 0x152a156c793045a) (w 0x91c1a9405980b2 0x3c186868a848f 0x3440d3400f80b2 0x3a068c4510e46)) (q (w 0x21e4123801d147e 0x3e055809b079a 0x3ec120805703c1 0x179c2cd829b01fe) (w 0x1ab439d827107fa 0x28fc3a786e90efa 0x28fc12640fb803a 0xc3434580fb003a))) (q (q (w 0x26c1e6887913f2 0x2ac123800f0076 0x10c15686de801f 0x2ac51f800f00aa) (w 0xf3443c801d0136 0x2d9436f400f848e 0x26c1e68879003a 0x26c36f869f021a)) (q (w 0x3ee1e68879003a 0x3441d687b508f1 0xd441b7837506e6 0x1ac10f83cd10f2) (w 0x3ee0a280fb001e 0x14dc3c1846b0fc5 0x3442c38641014e 0xeb41aa83cd003a)))) (q (q (q (w 0x24d429b847881a3 0x69c0a5802e834f 0xeb41e6887901a2 0xdd41b9838b0876) (w 0x1ac07d835106de 0x514123830d001e 0xf3443c80fb0f26 0x2a1c1e2400f8136)) (q (w 0xa419785d10c26 0x26c1bf80ab0196 0x514107400f801e 0x3c1e88ad48197) (w 0x2ebc348400f8136 0x1b343d740d18d02 0x52e22a874681f7 0x190a0d3c00f0199))) (q (q (w 0x7c36d85db0872 0x19341a9809b06fe 0x3c4868a030ba2 0x69c1e883910876) (w 0xb144648696803f 0x34421c818b08d6 0x55c2e8862d051a 0x187c08980fe81a3)) (q (w 0x20e4068418b8d26 0x3461fe85c502ae 0x166348811300b1 0x3444ec88dd0a95) (w 0x140c2c1818b00b2 0x32c4ef803b13f6 0x2ac257801f0006 0xf441e6800f06fe))))))) (q (q (q (q (q (q (w 0x69c1c8843b0712 0xb0a00fc405028a 0x24e202cc09b001e 0x29aa065c00f0136) (w 0x176c21c85d103ce 0x32c188891b0db6 0x165415a809b06fe 0x280c00f83cd07a2)) (q (w 0x3c21d81a700b2 0x152c02a887a801f 0x7c1e880ab17ca 0xe2c48181a70196) (w 0x1bac0a281a7001e 0x3e065801f0136 0xde200fc3990379 0x7c1cb4059852a))) (q (q (w 0x1d0c0c08748803f 0x7449c40cb8d86 0x14a427a80fa81a3 0x51415c41138a4a) (w 0x62e0a284188303 0x25620d3c1450fe5 0x514006420f828a 0x2e0a2800a801b)) (q (w 0x264a10fc1451399 0x5143db4247828a 0xa360a2841a849b 0x266a156c1451139) (w 0x5143f842b9828a 0xb0e0a28a16857f 0x1462163c1451131 0x5141bb4313828a)))) (q (q (q (w 0xd9e0a28914869b 0x6721b9c1450c7d 0x5141b7419d828a 0xaf60a282bc86df) (w 0xcaa1bbc1450f89 0x514190432b828a 0x59e0a281668643 0x42209fc145027d)) (q (w 0x5142904109828a 0xe460a284ce8717 0x23a149c1450525 0x5140d2408f828a) (w 0x6960f381bc828b 0xe1a05ac0b5042d 0x81c1ce808d12a2 0xc403182c10e1a))) (q (q (w 0xbda046c54b0c06 0x8445b342178796 0xec0c787168423 0xada1c3c2ab054e) (w 0xe1a15bc941001e 0x250c3ab4397838e 0xd5403d849f0d92 0x1fd41a1833d124e)) (q (w 0xa9428185e90c0e 0x1a141cb8735054e 0x181c58a407b8392 0xec15382a5129e) (w 0x1ee3a5839700f6 0x24f21cec247056d 0x8d43de86ed04be 0x179c2cd85c50d4e))))) (q (q (q (q (w 0x1cd405f8b810c2e 0x154385439f872e 0xeb61cb87350d4e 0x34c06a80510d89) (w 0xd541ba85650252 0xd4415683af0766 0xeb416181a705fa 0x1d3c15b83db05b2)) (q (w 0x1d34353810d0162 0xe5c39a807b073e 0xaa4155864280f7 0x4445b341a7830a) (w 0x55c16684588223 0xb3611a86a6855b 0x114c19e81db092d 0x17cc31686050c76))) (q (q (w 0xaac15382a50ba2 0xa6a0edc07b0ea2 0xff42f382cd0246 0x11ac26683750d0a) (w 0xa942e8862d08a6 0x17cc31d8497093e 0xa9c03d87510556 0x1cd2091c1db0e96)) (q (w 0x1c1a091c123038e 0x1ec3a88123055a 0x137203dc2ab054a 0xa3c3ac4123830a) (w 0x69c2f9863b11ca 0x1ec3a982ab054e 0x616205842e80f7 0xd0a0d3c1bd0e9d)))) (q (q (q (w 0xaac09141db8e7e 0xb22091c1a70552 0x97c1bc41a784e6 0x740918735022a) (w 0x454301807b0e3e 0x1ec38f801d0e6a 0x18b440542738156 0x9cc09185d103be)) (q (w 0x1c7c15582a50ea2 0x934419427380f6 0x6a41c342a5856e 0x211c14e88668553) (w 0x48c38b81df0312 0x1cd408a82ab054e 0x9cc03d871f003a 0x2ba203dc2a90e0e))) (q (q (w 0x1c5a091c07b015a 0x91435d42739196 0xa762f583c4848b 0xaec16c85690109) (w 0x3160628198854f 0xc0420483930ae1 0x1422884390e2e 0x84439380368553)) (q (w 0x1a3c03281af0256 0x1ec2f9883507fa 0xaae364872c8423 0xab605d815b11a1) (w 0x11cc22982eb0a45 0xb361f584088593 0xcf6221844108a5 0x4ac098858b0ddd)))))) (q (q (q (q (q (w 0xe5e1f18434870f 0x252a1cfc59b07f9 0x2af459943ad80f6 0xf4c0358790875f) (w 0x253a1d9c3530696 0x41a1dec87f0c0e 0x2c439683c1803a 0x14f43d443cb8c06)) (q (w 0xf0606d83c0879b 0x140c2c181050d69 0x1cb406d86cf01a6 0xce432341058782) (w 0x152c27083c18cea 0x4543ba86b50166 0x14d446a81d2879f 0x15fc3d38219100a))) (q (q (w 0xec0b885d10ac2 0x1cb435a81df000a 0x7f40a1877507f2 0x1a4a0a1c1bd03e2) (w 0x1ad40e284e1023e 0xfe40a181970eca 0xd0a08fc775037a 0x2ad41d6821b0666)) (q (w 0x13ec3d384a7092a 0x20c2a285d90a76 0x244f6878f0de6 0x743a18275000a) (w 0x1ed41db41438322 0xabc170890b0cfe 0x50c2058409061e 0x10ec06087a9148e)))) (q (q (q (w 0x17a433186071116 0x77c08285870a06 0x6f404f80050012 0x743a187750eca) (w 0x160c41f4143823e 0x1d0c0a1803b129e 0x1dd435a811f003a 0x20b456d411f8eca)) (q (w 0x49c523818f0076 0x1144060843b0f52 0x742a081f70e86 0x27b40ef81bd041a) (w 0x1ad20a1c0050012 0x3043d482750f7a 0x295421a41718e5a 0xf5408181c507b6))) (q (q (w 0x18840b887430546 0x6b210dc5870bba 0x1d0c151818f08b6 0x177441a803b02e2) (w 0x7f42c385f30436 0x47c0a1811703e2 0x27c002800913da 0x614204411f837a)) (q (w 0x91c229830905e2 0xedc1ed82930576 0x20c06083d507b2 0x161c31083b90f1e) (w 0x13741d085f30c5e 0x6643ce843909b2 0x47c2f4888b03be 0x244f6809f020a))))) (q (q (q (q (w 0x5c603d81bd000a 0x8640fd815b0af1 0x56e03d80bf127a 0x1214449828d0e29) (w 0x208c0b6890b15b6 0x61621d8009024e 0x2ad4116891f0cc1 0x6142f4888b076e)) (q (w 0x19a401d8107037a 0x27b40ef874304ea 0x3043d480050012 0x61604f8105023e) (w 0x1ad204cc06f0131 0x264449814f0992 0xec0c2872d03e2 0x6f43a182750cd2))) (q (q (w 0x1ea408f800903be 0xba416540998182 0x209c2fd84f1072e 0x15c2e1899d0c2a) (w 0x53c46f86d70432 0x5d40dc822708a2 0x1ec05f801d066a 0x2fc35a84e1027a)) (q (w 0x1bcc00281c50d26 0x40c00e872d0eea 0x49452141038546 0x40c01d8bb903ea) (w 0x51c0fe81950546 0x74396811703e2 0x6f408f81710132 0x224a04cc00903be)))) (q (q (q (w 0x40e485816d0692 0x1ad408584e10425 0x53c150410b8eea 0x2fc1a982bb1126) (w 0x211c39681e7022f 0x1402a84050ae2 0x27c1bf81bd0012 0x47e04d83930eea)) (q (w 0x15c442381170e59 0xdfc0048005080a 0x26c1c98775013e 0xd42092c1a5022f) (w 0x3f415d811d06de 0x53c13185830ca6 0x1e7444982a90a06 0x494396801d108e))) (q (q (w 0x6f40048401022e 0x26c082809f071e 0x2542a54117823e 0xe4c3ba801d023a) (w 0x25608b806f023e 0x1a4c08f837f0215 0x1cb405f811700de 0x2561c98775012a)) (q (w 0x42e04a861f0075 0x45e01d8767101d 0x23d2085c10b012a 0x22341e4814f017e) (w 0xd3c1a580550576 0x185441a837f080a 0x27c04d85030be6 0x25401d83930eea)))))))) (q (q (q (q (q (q (w 0x2561c7810b06de 0x26e1168bbf10c9 0x77c338814f0446 0x1d0c06087a9148e) (w 0x177401d818f003a 0x1d141e6409f8b0e 0x79c03d878f0de6 0x6f401d809f0e5a)) (q (w 0x2c4086808a813f 0x26410081f08117 0x8d40454099837a 0x6f43a186b50117) (w 0x2ea2085c53d0f52 0x28405181bb0382 0x83404c8095020a 0x5d2050c09f0216))) (q (q (w 0x91c1c883d30692 0xa340ca84090612 0x8ec3d382f90376 0x2400286b5019a) (w 0x42c1068105012a 0x163411680a1013e 0x2560de80a10156 0x2fac35a8a430795)) (q (w 0x256c3a14095812a 0x1cb406087a9003a 0x743a1891f012a 0x1d0a04ac0950e5a) (w 0x26400e8143079e 0x207a04cc0950eca 0x74396839f0782 0x1384059810f0e86)))) (q (q (q (w 0x1dd43b286b5079e 0xb044cf865e813f 0x16b4400815f06ae 0x18c1e085790af6) (w 0x1a3c301854b01b2 0x28603d85030c0e 0x1ea2051c095013d 0x1d0c29e8af10136)) (q (w 0x17740518099003a 0x1fb43c640998b0e 0x9dc0cb8693021e 0x140c2c186b50162) (w 0x2543b280990e5a 0x2940284095837a 0x26603d857480a3 0x15e2000c07b0001))) (q (q (w 0x1ec2bd409b80f6 0x29603d88828147 0x1dc2066c07b0bd9 0x1ec2fa410580f6) (w 0x43603d85a28217 0x15ca08ec07b0add 0x1ec4d0411f80f6 0x4f603d899c824b)) (q (w 0x11d20a1c07b110d 0x1ec58c414780f6 0x61603d827e82e3 0x26120cac07b16a9) (w 0x1ec01b419780f6 0x69603d83e8806f 0x24c20ddc07b05dd 0x1ec1f841c180f6))))) (q (q (q (q (w 0x7f603d880083e3 0x11ea100c07b1535 0x1ec2da421380f6 0x67e03d819e8437) (w 0x782074c07b01d1 0x1ec0a641e180f6 0x88e03d8466829b 0x1d12113c07b0649)) (q (w 0x1ec046427780f6 0x23600e89d680f7 0xdda068c00901a1 0x7423b427f850e) (w 0x1b0c1cf8bb0850f 0xa8613081ac8527 0x179c2dd80fd0ace 0xa8e4a783fd0b06))) (q (q (w 0x1c441184cb069d 0xf6c37b84e28553 0x197c21a832109f2 0x140c41389bd0296) (w 0xcbc51f83fd0bce 0x1ee41a788b706aa 0x12740de801d061a 0x16ec01d818f095a)) (q (w 0xb2e18682a907fa 0x3ec15d81370715 0x11a433589d1065e 0x19c4369814f0e46) (w 0x185416587490232 0x6f400e818f0a06 0x10ec18682a90076 0x28fc2b340fb837a)))) (q (q (q (w 0x1a6413a85870bba 0x127400e80fb0d06 0x740a480fe81f7 0x2ac281858300aa) (w 0xee42b880710892 0x6f418680090006 0x3fc055864a8233 0x1c42818583147e)) (q (w 0x6f400e800900aa 0x13e20a4c0fb093a 0xa5400e865f06f2 0xe241c5867b003a) (w 0x12741a78355058e 0x3ec08c832f117a 0xa4a07dc149061a 0x1b402a801d06f2))) (q (q (w 0x1b5208cc01d052a 0xde43a4834f06aa 0x22120a4c01d052a 0x1d0a149c60f049e) (w 0x3ec186814906f2 0x46400e829500da 0xc34001857080db 0xe2425c80a68233)) (q (w 0xfac0b68119042e 0x277c3dc838b001e 0x6f4186800300e2 0xeca0a4c06d01f6) (w 0xc341c582af059e 0xaa4007819a8553 0x192a0cdc1bd0006 0x240cd8119119e)))))) (q (q (q (q (q (w 0x29fc2304119837a 0x66e16886fd0696 0x2a0a157c0551119 0xaec22e83c30a62) (w 0xea40a782af06a6 0x3c1cc854f07d6 0x16ec0cd838b06fe 0x49c28183fd0c2a)) (q (w 0xc34004832f0876 0x52408c803b037a 0x7ca0cdc0fb00da 0x4a411280ed03fe) (w 0x3c21d897514de 0xa94154806b007a 0x4640cd88b7056e 0x2403680dd0292))) (q (q (w 0x3ec0de801d061a 0xc7438e400f8a7a 0x1140ba403d86f2 0x1c418688b70006) (w 0xd8c2044045801e 0xb1c0e38a3f0712 0x1141a78355093a 0x162035c071061a)) (q (w 0x18e40e284e70856 0x1ee4146824d074e 0xc3429e834f06aa 0x1b603885870c82) (w 0x10d43e088b317a9 0x1904281882717ca 0x85c1b784b90b0e 0x1ac03684090712)))) (q (q (q (w 0xd543dc89df0006 0x14f445b81bd069e 0x116038830d008a 0x34c21582950079) (w 0x3c0de853d01ba 0x19ec2e08602807b 0x34c06e803d038a 0x102201ec045001e)) (q (w 0x2443b83a7003e 0x1141868071069e 0x260e381c5007a 0x171414d8b170e39) (w 0x2fc424401f8bce 0x21430b83c30792 0x1ac378801e80d7 0xe2c1bf83a90dee))) (q (q (w 0x1db42318053029e 0x2144ef82bb0996 0x6f421d853d001e 0x1142b8834f058e) (w 0x2451f80030f72 0x1c4186803d093a 0x68c025401f837e 0x23b403f40538326)) (q (w 0x1ae03880530096 0x32a036c24d0f2d 0x39c215829506f2 0x1b409a8535040a) (w 0x7741b780810a26 0x118c5778487011e 0x14c035803f0366 0xc2b8834f06aa))))) (q (q (q (q (w 0x6f421d80450a7a 0x24038803d061a 0x195c34b4009803e 0x81c042401f8f76) (w 0x143a01ec37f0b82 0x19340258189003e 0x174425c832d0b76 0xb0c163818107fa)) (q (w 0x2401d88b70712 0xc343dc834f0a7a 0xf41bf800f037a 0x3c18683530576) (w 0x102c33d865e803f 0xd5400f84090716 0x7e18687b9069e 0x197c54e855d17d5))) (q (q (w 0x102c1a783550b0e 0xc34204853d0716 0x21201ec01f093a 0x140c1c486150646) (w 0xd4c1a782bb06de 0xdfc00f800f061a 0x7e18687b9007a 0x7c02a8009022d)) (q (w 0x3f40fa88dc803f 0xf601d85030b06 0x37406985e104b5 0x3c00f83fd0b0a) (w 0x6f40fa80090076 0x7c004803b01a6 0xf7c1ee80cc8013 0x181432f87d1133e)))) (q (q (q (w 0x3e2c386210be6 0xd0200fc68f0075 0x1cc15c403f943a 0x12e449803a808b) (w 0x191a029c16d1175 0x17aa035c35d17c2 0x852036c2e90636 0x1ce11b852709aa)) (q (w 0x1da203fc3c10a95 0x53c0d840818bc6 0xec1a9846900aa 0xb040ed408f9216) (w 0x7e4179847c8197 0x18842b3829b10be 0xb5c4fb40e78bba 0xcfc18b865e81db))) (q (w 0x3ee281860706ae 0xea056c0ad0135 0x47c061411790c6 0x4660b782de8187) (w 0xd1209ac03707f9 0xb540c0410f821e 0x5be13a86988293 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,76473745654660274002067534),(4,14698537099),(5,98967590600843),(6,98967590600851),(7,2515266405157752620117274894008348),(13,119309226369078),(14,1581239),(15,95662813478934),(17,118761685377159),(18,139104395567159),(19,7896138809285666750528),(20,136903090692231),(21,14630461527),(23,74962256293718162583183475),(27,130869909614858166656565262),(29,1425454),(30,6715398548337994235930),(31,100953238713362108937527310),(32,126456119214201),(34,968387731083411591),(35,193521630511121),(37,91268995694638),(38,1040432126954569774),(39,106394327428013047157358624),(40,4462657536921223530864991035064458),(41,9187564043223428407471),(44,1135012669683146784),(52,127005874454574),(53,9298122851644894085137),(54,2028471242300673572443619741220870),(57,7626953570371634206016490975977494),(61,34458186280152716219252758),(62,1288149350664634390),(63,396364601266274326),(64,1117005962520502327),(66,14362787926),(67,16980508727),(69,563013179702435865),(70,869298643206905910),(71,747785607533313108377456795690),(73,66498742345067554189582476),(74,131956093378672),(75,8117553794013985955987),(76,1787947744971800582),(77,1823976541990764550),(78,15975853263563576836110),(79,131955758317680),(80,2028456385809763551136459853578258),(81,1841990940500246534),(82,123623216985037856403734538),(83,136355549855927),(84,544997682688040992),(86,14942015835837506338822),(90,11437526309087280939033),(96,2072816),(97,212942008510136900825406062598),(98,8523382168583600005267),(99,968374536943755379),(100,970600002496104893035108171847),(101,463918595677175822),(102,37480390175749196260900892),(103,1657386792527913033),(104,12953247883),(111,8486367065098192576576),(113,69521020050157225815228531),(114,921139219441970303187357696050),(115,68457675951881792599749374562021949472),(116,61147023406922231557743045054860566562),(117,9187406396345614196751),(118,1040432131384664214),(121,9150148076491640414263),(123,1040455772629557383),(125,43435876941838),(128,1745010702),(129,69823804943422887134879882),(130,1747451636638908488),(131,131954281513072),(132,75264524642104469267742834),(133,1837523629186318408),(134,1769969634775760968),(135,33),(136,4362534929),(137,931007081019790585770514645048),(139,1044962120432017454),(140,1040455773166428295),(141,532509),(142,1751918947952836614),(143,1769933346462318598),(144,12885434401),(145,1841990940970115082),(146,1012735900393213761052850970642),(147,1040455771018829939),(153,91819019944070),(154,3689641574558494621710),(155,1540347076943732806),(156,124804368777350),(157,14905419600110310195234),(158,224852409802758),(159,8892371076209278574706),(160,276899572657911084732245871725231149004965029429477410),(161,255045873156951779398740230154),(162,1121528813870317743),(163,299613227610234533879222730786),(164,1040449725651321031),(165,9150449799522517778464),(166,4612194980164553531426),(169,911199133143313355199035858998),(173,51509958133631061579194132508990128138),(174,616564265785070719723181228206),(175,10847144907794660253702),(176,10847144912192706764806),(177,1135024764311175200),(178,1121523315976298665),(179,9187564043223227007144),(180,113254932602903),(181,100617059360889),(183,1134986275297140752),(184,50180385232885341931806602774471393286),(185,69823399137573463825432678),(186,8486322025257252274310),(189,1612345298024603689),(191,1080977172481114166),(192,14228750536),(194,1837537374155546696),(195,136905372663977),(197,139103053766856),(202,1823983689890152463),(203,213857293524998),(204,8523382168583599734931),(206,12080996520),(207,3689641574558494621713),(210,1837523629521862681),(211,172627688046621),(218,138551351550132),(221,16616668440122389751175401861950816262),(222,1794162),(224,3689704634850291761184),(230,767611684168065468537604784168),(231,11806461178467179749408),(233,127006881923187),(236,864792844959056016),(240,53171148233302504850202539672243216390),(242,1364710544329932814),(245,68727597850653),(246,12214747190),(247,100617327632498),(248,297135835857889432578000748568),(250,63225609969690),(251,986407080079843475),(253,1819518574713471015),(254,1837523629521952844),(256,193132550029904561722414415878),(257,136904768463029),(260,14631223319),(261,8389140497),(263,9298280541963484373200),(264,819698567253188640),(265,123323420671525002253295648),(269,1010265461218737063579378515997),(270,828762948495548531),(271,9298280541962209190092),(272,113259563843727),(273,6368924221690398223423438432845830),(275,247614909260620715815583432710),(276,14832836640),(277,511825889608668849076150633834767496839222),(280,123617129618052973334986786),(286,274750367286427673),(290,1134975283938992185),(291,136903762043084),(292,8080493645739030790198),(296,8523364149785433104498),(297,11806479223652350353440),(299,1441220607819128864),(300,105557411684375),(307,828762940776906778),(308,4026916890),(309,63225609928730),(310,10133700622),(313,8486367028261734055978),(315,4612136408630050545698),(317,940931153109909574209830920224),(318,623994625698017236170212327529),(319,9335174030109829619916),(320,1040450275071410199),(321,8486367028814241333298),(322,827030392408698227366784401425),(323,945856537129066585),(324,124829560836968210466340881),(325,623997044324473768516387455091),(326,121510733349021),(327,2072690),(329,9187523502031762809013),(330,138551351279677),(331,1035941726031044729),(332,157784280924189),(333,175926222979104),(334,3813563557349565451057300626683036591835922438),(335,100949475293838794884833294),(336,1360120625724874766),(337,864726865737416718),(339,8523328116590300037175),(341,8855256877040736411680),(342,886458769066929894236673728519),(343,166035852746790),(345,9298280541962477576307),(347,127008090284239),(350,98967590600871),(351,1040449725315334286),(354,63779392733266),(355,132505379938511),(356,113652235457531251960594505),(358,544759813427500077683198574707),(361,75264524642109967228846253),(366,981898531509198990),(374,1855602901364776992),(378,8560329705974331482318),(379,1035947225669755014),(381,14026473504),(382,113813212414094),(383,11142869353992276074543),(387,1486230763086635018),(393,76473708761179823164465352),(394,1486232412488294410),(405,1067469673812541582),(407,1753174),(408,1135039612819472525),(411,111229698818183583326920775),(413,9187564036076602826866),(414,196819494412358),(422,132505379938449),(431,927841588460568591),(435,810744151738220686),(436,96216798019623),(440,1135039611141693582),(441,75264118755188602257924300),(444,4362567712),(445,1139547610493149365),(446,1117005966950203407),(449,2332724718724998253256490438705158),(450,1522263958689046546),(451,1612415116274950179),(454,972895731307700371),(458,118211661160562),(461,569518312461471699435135221875),(462,1121523315238363340),(463,287),(469,1080977173152145472),(471,828762947891388531),(474,100953275899579284265820174),(475,916151800548483175985420566578),(477,118757322833991),(478,864735114222420015),(501,950360137830416499),(502,968375087236817043),(510,432),(511,105561237168192),(519,2398346971401226076192),(531,131956026753105),(536,193520221224992),(537,193520221159456),(538,193519952724000),(541,1859699),(542,1878069771338743868),(543,175930249584696),(554,66526292607008),(555,119859653607480),(559,10552519474048621871126),(562,4612194982365254656032),(572,136354878382214),(581,1116998822204997648),(583,9150670557827942711496),(598,166035852746794),(602,10552519508133482332182),(606,113811735830663),(607,981904029939548275),(608,202317723697256),(610,202317723664464),(611,175926222888992),(617,43433863675930),(623,16443531378),(626,1135020361030049824),(628,14020606479784984936508),(629,1117013112164720672),(630,927847086824210493),(636,1135012669683376192),(639,203417369329699),(640,9298023784551680098336),(641,428),(645,136905641074802),(646,136905640812658),(651,824254949143666803),(654,138553096011841),(657,1693419988130267224),(658,1693419988130267192),(660,1693419987324829752),(671,1711436585663037500),(672,8486488680436113793171),(677,2147663886),(680,113255536771095),(684,6174736416),(685,563016481593196636),(687,30790016974870),(693,1441214007528095776),(696,8486466158039661658246),(699,14315123789751604543522),(702,15089887040847405711394),(703,3449143),(704,1121523865262686420),(705,3514655),(706,3547451),(707,413),(712,3383583),(713,1585333595462623264),(714,8043753311868605218931),(716,119859652796471),(717,3547423),(719,544759813722733556204414746766),(727,3350823),(728,116010826260627),(729,2973999),(733,3547439),(734,238052656554016),(735,414375148330893334),(736,14362787863),(738,3547447),(740,2434136759790973803798492227059736),(743,1288059732145324039),(744,420),(755,3547457),(756,416),(757,2028471242300489109506482273075206),(759,3318099),(761,424),(763,1080944184179867760),(769,2147696662),(770,3481935),(771,3514703),(773,3187027),(777,3449175),(778,3514711),(780,2398346971401226027022),(785,824250001341431923),(786,138553095364640),(787,9150512907648506642489),(789,50180425894265383714990095573509816354),(790,3449191),(802,1414193508939915290),(803,5906235424),(806,3449203),(809,63228831383590),(814,1441187618644819997),(815,6174670880),(816,35738154893344),(819,1121530463808970968),(820,4026941487),(821,127008761258150),(822,63228831416362),(823,68727262289980),(824,3154460710),(825,206716307021912),(826,48384350666774),(827,7261726632732959085979889155498082),(830,1585333594590093344),(836,75264524642109967430238414),(839,43433863675926),(842,1441187618577784864),(848,12987624852554332733472),(855,2398346971400957591566),(859,851281496925061235),(860,66527433523256),(862,8486488679886492393677),(863,1657393389933232207),(867,1711436585126035485),(868,66524816007200),(869,571983612963129057768741535770),(875,1288077325875019790),(877,819735405792378934),(879,864771402066083904),(881,927821796849270862),(882,9187564043226314096814),(883,463901001343385614),(885,119856566452358),(888,136352328237113),(890,981897978128367638),(892,1135039612819472588),(894,1121523315976560841),(902,463919145969901590),(903,12215181455),(904,62128313196576),(907,6577274922),(908,1085481323206942855),(909,369),(919,208915598835757),(924,3355828250),(938,63229167198250),(941,1035947768781045802),(944,136354072305751),(951,1396179112242372646),(955,1134986279256711183),(957,16174424110),(966,12953198638),(969,828762946549137542),(984,12322934004626561294410),(990,1441187618913443865),(996,3449209),(998,199026838945839),(999,3383599),(1000,193519952724033),(1003,12953444385),(1004,3088695),(1018,3416427),(1019,68727060889680),(1022,79168528375824),(1027,14630445079),(1031,20267261966),(1033,15200662114419358572576),(1035,1711436585998581813),(1037,12618437685380047749184),(1040,166033168457775),(1041,1044962122311065775),(1043,3514721),(1044,2892097),(1045,1139547611097399374),(1047,1134987379708313724),(1049,1040449725382910154),(1053,1585329197415661585),(1061,3416445),(1062,414379548592275488),(1064,544759813907237043329574289551),(1065,226506979254304),(1066,824241204979908742),(1067,126451555524632),(1068,3383631),(1069,4169360520860974448654),(1070,9298280537558256320614),(1071,1585329197147611168),(1074,1441220604597829664),(1075,1040432130981970062),(1085,981898531508961418),(1086,1035947773276839975),(1087,1504246261309030447),(1093,3416435),(1094,166029410222094),(1097,96218408665226),(1098,136343804387383),(1099,136351119769643),(1104,1085481323139809415),(1109,1711436585461579836),(1111,8486470663288824971398),(1119,118211594494102),(1125,1035933475129811008),(1127,14362534027),(1131,1585329197147226129),(1132,1360118426701742121),(1133,7600923345158597246998),(1134,819750799357165583),(1138,1630371792168960074),(1139,9335174030110903435477),(1140,157232310493206),(1141,1040449725517127830),(1143,1121528813870252205),(1145,292766963275579406),(1147,1657386792527921231),(1148,126458401448087),(1151,126455515504774),(1157,1040455772025577647),(1159,1121523865060548665),(1166,109413756493959),(1168,1288077325875019802),(1170,3408064),(1174,1121523315976364201),(1175,8560329705974331457736),(1177,100061531529270),(1182,1396163716999209010),(1185,1121528814205984976),(1191,3506368),(1193,16174653486),(1197,8389140512),(1200,1135039612819472587),(1205,1135007172125237302),(1210,1044962122311327951),(1216,1540294300318351379),(1222,1085494518957662409),(1227,1121523315976626377),(1231,1504253408134668358),(1233,103375628089503363965288518),(1234,199018182058061),(1235,9335174029561080512725),(1236,1121530463808970936),(1237,1040450275608019079),(1238,12618036865563303231567),(1241,1135039612752363721),(1243,1666395641519685651),(1246,175930249584672),(1247,75264524642109965081100456),(1249,127006881923177),(1251,1585329197416046624),(1252,767614100285683728870908674075),(1256,1121528813870399654),(1260,12214255649),(1261,810742502202146832),(1264,896312544523829383),(1268,1396179110161997846),(1273,120410348683342),(1275,1040432681274695830),(1276,788210208669253766),(1281,1040455773166624934),(1286,16980033590),(1287,238047421874214),(1288,1396179110161997862),(1295,127008760782983),(1304,1666395641519857714),(1306,113259361722383),(1307,12322888959833724805134),(1314,1504264403250921486),(1315,68723839221802),(1316,927847080649941007),(1325,138553096110173),(1327,1035927977571672118),(1334,9335174027362191507637),(1336,199018853187631),(1342,118761685573767),(1346,576949579437753854169768378502),(1353,1080977172481056822),(1354,927841582420713487),(1360,1612351895497400358),(1363,16980115520),(1369,569518312424582741825109966982),(1371,9298276032309361516649),(1372,126458535051366),(1389,74962256293718160435437736),(1401,1040432681274720431),(1402,563016481593065532),(1404,1121521114201645228),(1405,16913219699),(1407,927840490828922958),(1408,14631010331),(1422,1121523315305357481),(1430,1288055334098911249),(1433,828762948831068275),(1436,193528609767489),(1437,114363102445583),(1440,8523413693231168536719),(1446,68727060840490),(1454,101709188136992),(1455,563013182924054570),(1458,12415672352),(1459,4362534944),(1460,2072803),(1462,13429788193594314154028),(1468,9150404801458388541468),(1477,9187527987483609186358),(1483,1288072927291637782),(1488,1121528813870317752),(1494,9335174030110903369933),(1496,157232310493198),(1503,1572897),(1512,1139547609419407541),(1514,138555109113945),(1523,126450683027543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387278 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60e0dc81830339 0x64e1c980db0811 0xea079c0f30f5d 0xfc388419b80de) (w 0x53c4e186b8807f 0x29f40118892833b 0x18c09e40238006 0x1541b482188347)) (q (w 0x6ce1fe854b0b8a 0x76e00a80170ca5 0x2e605c83bf0249 0x1ee374807b0f01) (w 0x15aa092c2710c55 0x1cc1e241dd9052 0x1ce3e4857f0c26 0x5c018831b0539))) (q (q (w 0x152c2ac861505d2 0x191c28186750c06 0x1b20f9c6e90efa 0x1564323875f0dc2) (w 0x152c018801700fe 0x140c30a83c50c06 0x5e2818615078e 0x268c036c60b0209)) (q (w 0x18144cf840d06b2 0x17cc2ac86470c26 0x70c01d41ff8ba2 0x3f401c80ca840f) (w 0xd644d6838300be 0x166c3098605133e 0x17cc2ac8647017a 0xb0438683fd0ba2)))) (q (q (q (w 0x57c04d85ac842b 0x17c06c8100842f 0x8e40af85ab023e 0x17140f389e90432) (w 0x49c56d410187fa 0x14a43ec8a10824f 0x2542fb415f88d6 0x1b6410a87208473)) (q (w 0x93605f8727017e 0x96e3b187110f39 0x5a14ec761065d 0x110c0824017849a) (w 0x10e40318453023a 0x267c4c08305146e 0x271c16087b106b6 0x4ac0d8424d870e))) (q (q (w 0x60c4fb41b1825a 0xaa63398794854b 0x3b60b680ed0549 0x3b2152c1c906f9) (w 0x180c07e80ab00aa 0xa1215cc5030b06 0x2ac47942c387b6 0x1912165c6cb054a)) (q (w 0x1d1c39887af04ea 0x8861108622859f 0x1da439082530ed5 0x4cc50142538e6e) (w 0x1c416e886685a3 0xb5625e890b0272 0x283a16bc95b0d31 0xaba16fc3fd031e))))) (q (q (q (q (w 0xabe2348351029e 0x1e1c39d858705d9 0xb6412882d485d3 0xf6c0a7815e84a3) (w 0x57e15b8a0312ea 0xea16acbbf05d1 0x63c31542ed8572 0xbb626982ec85df)) (q (w 0x1e5437d81c10e61 0xc161b5881285f3 0x39e1ad80e70989 0xc3622184450981) (w 0x8860b6822101d9 0xc3e1ab84110865 0xc7612081610d5d 0x209c18782270425))) (q (q (w 0x16ac18e88650bca 0x9d40578123023e 0x256c3648732823f 0x166c30382c2863b) (w 0xb0e1fe85030c8e 0x26da073c64101cd 0x42c301808909ee 0x15dc2be8197023a)) (q (w 0x18402e82711116 0x8fc121836106ca 0x2a409a8379124a 0x3a4399408996ce) (w 0x7f2054c2370db2 0x18c310813d061e 0x152c03f85870c06 0x177426380e681d3)))) (q (q (q (w 0x1ce05f807281cf 0x16616a853d00b1 0x19141678af50e65 0x19842c28b7901aa) (w 0x19444642cf87fa 0x18842dd85930ed2 0x53c01d858707fa 0x120c335832f1046)) (q (w 0x3a2190c43b131a 0x1bec39887af017e 0x188412985930f2a 0xc8419785870bba) (w 0x1a82190c43b131a 0xa3419085870c42 0x102c16a80590842 0x14f416a4059822a))) (q (q (w 0x6600c80c2822b 0x882190c3d107d5 0x166c0e480ff0156 0x102418083430c12) (w 0x34c15d82a50642 0x886165890b02da 0x1a3c446811f0031 0x35c110803b00ca)) (q (w 0x1ebc176827501b2 0x11443ca86fb0ed2 0xff42dd820d0876 0x12444940198772) (w 0x72403b411f90ce 0xc84204811f0086 0xae4485816b01a6 0x203a03bc43b0232)))))) (q (q (q (q (q (w 0xff42dd811980ca 0x1dc01d416b89ca 0x16429e801902d6 0x7f4109401985aa) (w 0x36407c80a500b3 0x1ebc17680e9061e 0x18843ca86fb0ed2 0x1de28185830b0e)) (q (w 0x8b4485891d05c1 0x1dc0b581130076 0x64197892f08d6 0x10ec29e85870cb2) (w 0xbd44d9401985aa 0x14f400c898d0906 0x69a00cc43b05aa 0x1de39886d103ce))) (q (q (w 0xa5416781cf12d5 0x161403b85870bba 0xbe4129407787fa 0x5ae00c85870bba) (w 0x5aa0d3c35d0585 0x6416a853d063a 0x39c3e781ac8033 0x1da43d3889700ca)) (q (w 0xa8a0b5c03b0df6 0x2243b241ad80ca 0x5ac0d6875f0dc2 0x10ec22881270076) (w 0x14f407940898032 0x267a079c7310f4e 0x23da093c31f066e 0x3320b5c443088a)))) (q (q (q (w 0x1dc05480e110ca 0xe8c093816b0a7a 0xb5433e89c70e22 0x190431085dd0876) (w 0xaac28186070b0e 0x1dc313829a80ef 0x22407985870bba 0x23a200cc2d50032)) (q (w 0x35436582990156 0x2efc00c407784ea 0x134524880e8033 0x1d22044c3fd0b76) (w 0xa340c586c303d6 0x102c2c9832f131a 0x42c1f382128153 0x732093c30f0cfa))) (q (q (w 0x8c42928a1102f2 0x1cbc13b81270b5e 0x1d220bcc1e709ea 0x22438e8179022a) (w 0x196433185d10afe 0x1d1c39b85870c42 0x6422886dd0e7a 0x13ac16a4019977e)) (q (w 0x62e0c68264822b 0x6540b885ad02c1 0x314099416180c2 0x31607b80091406) (w 0x586151816106f1 0xaec06981370811 0x2448582b90206 0x582081c5030c2a))))) (q (q (q (q (w 0x33209bc243047e 0x219432e811305e2 0x291c37f41138636 0xe040898137025e) (w 0x63c15d89810786 0x14f4081803b055e 0x164c15483550816 0x179c22883e108aa)) (q (w 0x196431083fd0b76 0x83428186150b0e 0x64062832f022a 0x57a081c2d50876) (w 0x44e15b801b046e 0x13d411582f10a45 0xf84039853d0e66 0x12ec22884550b26))) (q (q (w 0x161c32c86210ba2 0x40c21d8113065e 0x44e00c82d5022a 0x33415d83810785) (w 0xd541b282a906a2 0x11542c983e110a6 0x18542c386590c42 0x17744de811b0a06)) (q (w 0x4d401d41158b0e 0x1a0408a805500de 0x1cc36c872d060a 0x19642e883e10552) (w 0xcbc08180f30b0e 0x10ec16a8113005e 0xebc3c9406f8032 0x1ba079c16d00e7)))) (q (q (q (w 0x9f4291406f977e 0x1d2427c84f501b6 0xaec1e1837f0a7a 0xd542ac80a9055e) (w 0x16ec31086590c2a 0x161c281845507c2 0x31436f832f07fa 0x2421d804d01ee)) (q (w 0x3de378815e8153 0x1b5c1aa82a71675 0x3dc197814b07c2 0x6421d83fd0b36) (w 0x2a4037871d0e8e 0x1bc3a382d50032 0x36407e40a9977e 0xf0c05e838300ba))) (q (q (w 0xd8415782bb078e 0x1b740a5835506ca 0x18543a383e10e7a 0x10ec5df804d0a06) (w 0x1d0c1fe859b0b76 0x1dbc0a781d2809b 0x1714026871d054e 0xbc19783fd07c2)) (q (w 0x6403787470152 0x6616a81bd0876 0x6aa017c5b31119 0x68c301404d8256) (w 0x2dc051406f8a96 0x4d2054c06f0176 0x19427240f780ca 0x134c27682688207))))))) (q (q (q (q (q (q (w 0x145c2d8839a8227 0x115c11681130076 0x1f40558b0107aa 0x10203ec5030b06) (w 0x1e1c01d8113818e 0x145c0714115896a 0x38e1eb83d508f2 0x63c247849f0eb5)) (q (w 0x145c25f803b117e 0x191c1aa8479000a 0x45405580e307b6 0x1d72002c5030b06) (w 0xa743748781042a 0x1400c832f0efa 0x1629e87250032 0x14f4071c6c90f0d))) (q (q (w 0x11541974005800a 0xd3c1a9835505b6 0xc45083130622 0x45602a82a28007) (w 0x10425e803b0006 0x1c9400280190f0e 0x3f2001c53d01c6 0xc053400580be)) (q (w 0x1e1c36487250032 0xec16e81b88007 0xe29e8002814f 0x38e3c586ef05dd) (w 0x44c0e4806b0d31 0x44e0cb857680d7 0x1ae14b806b0ed5 0xc040d687190ed5)))) (q (q (q (w 0x63c0cf87170d32 0x1e64020806b0076 0xc743d184390dfe 0x1ae00c80030f5e) (w 0x46e0c684a90931 0x14a2035c95b00d5 0x2adc3d78bd5048a 0x4be2c386590f52)) (q (w 0x4ba09bc0cf0309 0xc00c806b12b6 0x12645b687168007 0x18f432a80e504ba) (w 0x193413782710afa 0xd404d406b8ba2 0x180c07e87170026 0x3940f4825f04ba))) (q (q (w 0x9c42be813b0caa 0x1934281858304de 0x2a9c3a4412f8ba2 0x148a0afc0030297) (w 0x103413c814707fe 0x156c29f88170822 0x198c32c84f50dba 0x17ac57a41618b0e)) (q (w 0x51a0b8c0d904be 0xa1c2188523081a 0x440b886030156 0x1b740b08041094e) (w 0x196431087410e7a 0x161c33184f50e5e 0xb2406f837f03c6 0x1d042e8862d0cb2))))) (q (q (q (q (w 0x13d414188cb058a 0xc3a3815f0b0e 0x8b413340038032 0x6625e803a8023) (w 0x6f2008c0110cc1 0x111429f40038006 0xc1744041888e 0x239c0c04003977e)) (q (w 0x7940d740df848e 0xec0948a350126 0x29b415e81a1037e 0x12c4194832d02fa) (w 0x265c06f82b5175a 0xc4e8814f0902 0x2e840a281d881bf 0x2bea0a2c2d30d12))) (q (q (w 0xc21d814501be 0x7241bd89be81bf 0x120447781d502ce 0xbd41f988e6828f) (w 0x51e2408147069a 0x57e52d82951099 0x10ec06f814715f5 0x61c08440df8006)) (q (w 0x296c14a843c8213 0x81421f80f10bbe 0x14341018533045a 0x6d4049815e81e3) (w 0xcc4107812901e2 0x1be415a8943093e 0x4241ed8481051e 0x24e001828f0f12)))) (q (q (q (w 0x21643ae82850d15 0x8b414d85dd0b22 0x137c17a40f19742 0xd54240866701e2) (w 0x3c600180df0126 0x1e243e885bd0c51 0x24c1aa80f107b6 0x14ca049c0df051e)) (q (w 0x59c28680f196ca 0x37c24088ef03aa 0x3c2084c0930006 0x24c084834d0a16) (w 0x24e001848101be 0xde2dd81b1006d 0x10ec5a081831665 0x70206fcbd102da))) (q (q (w 0x3c639286e90efa 0x302084c71b02d5 0x3c43ae415f8126 0x1e2412b878281e3) (w 0x24c0af85870bba 0x57e03185ce8127 0x276a0b0c24f07d9 0xcec0e481c3037e)) (q (w 0x5ec035837882e3 0x12ec28d843916ce 0x1744316877d0dd2 0x150c57d417d8f02) (w 0xc49287f502fa 0xd740b8417d8126 0x18a459c8288830f 0x5c44de85bd0bba)))))) (q (q (q (q (q (w 0x5c60018789030e 0xec032818f0c31 0x1e2413a875d02e2 0x2e20b8c17d051e) (w 0xc3c13d810b0852 0x181c1ed83df07ba 0x7fc2ee86210cc6 0x1ec16085870a06)) (q (w 0xa3c3c48171065e 0x1ba43be875d02fa 0x1ee00180930f02 0xb9c17189a70b29) (w 0x5c63be8789019a 0x19bc432846b121d 0x5c20bec2750fee 0xc063807d01c2))) (q (q (w 0xcbc1ef824c80fb 0x10e44d2817d00fa 0x18b43fa80f70076 0xf6c1d186070c2a) (w 0x174449285dd0c42 0x161c323865f0a06 0x1df4213875d0f06 0xc04987810dd2)) (q (w 0xed407f407b80f6 0x188442c86290b36 0x1ec147862480fb 0x24e08481c080f7) (w 0x182203dc07b01e1 0x23bc1aa887f006e 0x24b44e88293057a 0x118415d88230076)))) (q (q (q (w 0x512078c4810876 0x102c20440f7828e 0x11140178a708213 0xec03280f10882) (w 0x10ec4e88823029e 0x10ec07b402f8902 0x3c421d828a81e3 0xbe001802f01e3)) (q (w 0x53c01d818f081d 0x9d421d89d11046 0xbc240853d0ed6 0x1ea017c00300f6) (w 0xa540ee40f78a7a 0x516205828d138e 0x13143cc80370c91 0x47a0a3c06508ca))) (q (q (w 0xa34479840900aa 0x1dc05586cf01ba 0x21742fb862304ea 0x5b42428451012a) (w 0xf6c04e860880ef 0x2561ad885b0682 0x154433811f0b3d 0xc8403b8145012a)) (q (w 0x5b4063890b0576 0x1de00184850876 0x63c04ac2750c31 0x194001845110ba) (w 0xbc07b80770076 0xd6c0a3409d80f6 0x11ac03b803b013a 0x1de07b802f00f6))))) (q (q (q (q (w 0x1940c780950f51 0xaec1ed815c812b 0x1824314887f10be 0xd6c0a38443006e) (w 0x208c01d8065012a 0xc07b80770876 0x37c00f4037805e 0x5ac00783db077e)) (q (w 0x150c04f835b0e22 0x7e19785870c82 0xc3c05e813d00b1 0x1bcc3c787a901d2) (w 0xc0c18f849a80ef 0xf7c13a8261019a 0x15ac4e3816b07ba 0x177400f80770e22))) (q (q (w 0x3542c386410c42 0x24943fa832f05da 0x7e0178003006e 0x17742b5827513e5) (w 0xbc00f87650b0e 0x7e03d81bd00f6 0xb5a017c3f50565 0x14f40d380378392)) (q (w 0x53c446407780f6 0x1a3c2dd80ab0c46 0x1dc01d806507fa 0x19603d801f0a82) (w 0xf6c0fe827b0f31 0x161c33185dd0ab2 0x1e2c02c87a280ef 0xc040a782cc80b3)))) (q (q (q (w 0x16416080cb0ca6 0x34c09e80770816 0x152c07e80ab017a 0x160c2c3862101f6) (w 0x174431683870a06 0x1dc4c080a280b3 0x185432f83570672 0x1de02f80630a06)) (q (w 0x9d407480f90021 0x18b41c3878b0f46 0x7f410a40958ba2 0x2604051833d013b) (w 0x1dc04a82c1133e 0x181c02c806300be 0x18b41c385030c2a 0x14f4032832f0ba2))) (q (q (w 0x16600f800300f6 0x1e72032c2550439 0x161c28d86ef01ce 0x2564ad87a880ef) (w 0x2ac04a835b007d 0xfe28186070a96 0x17744e389bd0f51 0x69204fc5870c42)) (q (w 0x1bfc35d822700de 0xf6c21c817d134a 0x2541ad871102d6 0x27c2c386410bba) (w 0x3dc01f806300be 0x16403b89250fea 0x152a01fc003003e 0x1de2818607053e)))))))) (q (q (q (q (q (q (q (w 0x27204acbe704b5 0x1dc05e813d0f1e 0x160c07d854b01fa 0xd5c007409f8a06) (w 0x1e3c083809d01c2 0x86c00740cb8582 0x1884065835b02d6 0x3e16085870c82)) (q (w 0x9d418780410139 0x18c02f80a3001e 0x18841608981013e 0x140c30a85870cc6) (w 0x17443168387012a 0x7c02c803f065e 0xfe2a8854a801f 0x77c12f8b5d0449))) (q (q (w 0x2ac457837f09ba 0x140c2c1854b01fa 0x80202cc5d10c9a 0x9d4105801101ae) (w 0x1640ed853d0ed6 0x31c371802d0872 0x150437087630352 0x4ec056860280b3)) (q (w 0x904137827103c2 0xde4354806100ba 0x16401d813516ce 0x1774370875f00f6) (w 0x76c10040598b0e 0x82c00880d901ae 0xfc07b876b04ea 0xcbc3b186e10352)))) (q (q (q (w 0x4600f800f00b2 0xec09a853d0205 0x3c3af86e10022 0x3e03d81bd00f6) (w 0x1dac0d381c90d31 0x462c385dd137a 0x14f4008843b0dc9 0x4600180f10006)) (q (w 0x1954050844101c9 0x1bc06b8177045e 0x2fc490876f127a 0x15fc281858303ce) (w 0x1cca00fc5d10c9a 0x291c3d1403f92b6 0xdc108803a80b3 0x22c3544037834e))) (q (q (w 0xde01b87210ed6 0x7c13a804101d1 0x7e2c38663017e 0x2f409e80050145) (w 0xc3c07481fd1302 0x1c9c39980170582 0x18841c3801f0e56 0x140c30a85830b0e)) (q (w 0xcbc27285d10c5a 0x146c00880f7006e 0x16007807b0006 0x36403082710375) (w 0x1a540fa813506f2 0x1ba008c5870bba 0x1bfa00bc1f10246 0x7e0968131169a))))) (q (q (q (q (w 0x2a4c0be40378126 0x177400d87330e5a 0x1e3c0e040418b0e 0x139402080370de6) (w 0xc00280f7006f 0x6f403d4005801e 0x4ac10b4041800a 0x714345406f82ee)) (q (w 0x12d403c803b00f7 0x1e628185830dea 0x1e4045c01d0411 0x24e3c6835e80f3) (w 0x1a0204ac01d0e49 0x1c84549835d03ae 0x1a340bc409f803a 0x4b40e2837d0eee))) (q (q (w 0x1964310826b01fa 0x140c2c185870cc6 0x28601d85d10afe 0x41427b84fb0f5d) (w 0xd040cb844706b2 0xdfc15d84ff09b6 0x140c30383d507ae 0x1eba056c5d10c9a)) (q (w 0x61408584db09ee 0xd6434e813d0bd6 0xf6c32385590552 0x36407c80fb015a) (w 0x2ac228853d0142 0x69c0f380b10176 0x174432685870cb2 0x2861fe85bb0232)))) (q (q (q (w 0xf541eb83890291 0x2fc050832e815b 0x40424540a180f2 0x35c01d82190256) (w 0x1a3c2bf805b00c6 0x79c2e8854b0c06 0x5a402dc0a108a2 0x18c040855e80c7)) (q (w 0x1e202dc05b03ce 0x19e202dc05b037a 0x46401d4063838a 0x69c1fe85bb00c6) (w 0x18e05f80b1065e 0x27a406b806f0431 0x1a3c02f806f83ce 0x57c031854b0c06))) (q (q (w 0x15fc281858308a2 0x3ac57f40638ba2 0x1bc51a81cb03a2 0x180c10c8031002a) (w 0x18c0f381690a96 0x16c22885d10afe 0x1a8a02dc079037a 0x14f439981270246)) (q (w 0xb400e86d90e4e 0x26ac1ea83930db6 0x1884398801b0e42 0x1704055801d0b0e) (w 0xb602d801d00f2 0xb434780930a95 0xb600e805b0e42 0x19040e282890d01)))))) (q (q (q (q (q (w 0x1ccc2358b8b0d7e 0x114400e853d0b02 0x16040a9873280c7 0x21fc42c86410a7a) (w 0xad415d80630076 0x1c8422880ad07ae 0x42a031c09f003a 0xf7c1df80b9133e)) (q (w 0x197c323860707ba 0x2ac031832f0a06 0x1b64393872100f2 0x74016809f0036) (w 0x10542df408180b6 0xc9c077409381aa 0x1b6c0488193012e 0x924046828d01a2))) (q (q (w 0x1ccc4cb80930d82 0x27c29e843b0046 0x8e00e801b163a 0xf4c08683930191) (w 0xcfc15d82eb062e 0x10d430283a310fe 0x2e5c03e85970866 0x18c011803b152a)) (q (w 0x1c8403c84510772 0xb404f801b0e4e 0x8e040805b003a 0x8c197893300fd) (w 0x7402d87210102 0xb42011c079037a 0x840e9402d8272 0x22c0048199005a)))) (q (q (q (w 0x2fc19782d9057e 0xd42010c0230156 0xb641ed802d85f6 0xf840f9405b856e) (w 0x1543c3805b065e 0x18e01080230a96 0xb62a580550059 0x8c15b83db05b2)) (q (w 0x240f381b280f3 0x1fe153802c80fb 0x84031807d0045 0x7e42e6824a80c7) (w 0x1bec33488d9032a 0x79c4f480d7031e 0x1fc19783e107c6 0x152c301857f0b76))) (q (q (w 0x7414885d107fa 0xec01080790046 0x214c0fe406380c6 0x2e8409e878300f3) (w 0x27a43b7822d002a 0x1df40f986e907b6 0x180c02a805b065e 0x8c00e82090a96)) (q (w 0x18c2e8857f0b0e 0xadc1f9817280b7 0x1f402d408188a2 0x92a02dc0230042) (w 0x5dc0fc811d0b8e 0x35c3b786690256 0xec03081e713d2 0xcbc03f83e300b6))))) (q (q (q (q (w 0xc421d86fd0102 0x842a5860300aa 0x18c28d85d10afe 0x86011801d0522) (w 0x74011801b0501 0xaec01640318042 0xc435183e30cea 0x8400d82b7065e)) (q (w 0x7b4010c023003a 0x840de402d803a 0x8ec153819c8063 0x15fc35683e5016a) (w 0xc401187870ba2 0x16e016832f003a 0x11450f87cd0075 0xe5418080430dd6))) (q (q (w 0xd5415f88eb1066 0x1fc32387f50156 0xb4010801d0bd2 0x16c15b83db0062) (w 0xac03f40218046 0x8c00e832f017e 0x152a015c031005a 0xe7417e80550412)) (q (w 0xac00e803105b2 0x8608780230042 0x532011c0f50541 0x2d34399402b8efa) (w 0xb652f872d031e 0x55c3c582770f45 0x79c0fa89c90256 0x17442bf818f005a)))) (q (q (q (w 0x8429e83fd0b76 0x21f44e4402d803a 0xb404a81e703ea 0x17441fe857f0b76) (w 0xb60c78021003a 0x254018c03b037a 0x1e24374802a8087 0xb4021828f0f06)) (q (w 0x422015c0310076 0xc0426e88ab06fe 0x2d7c472826304c2 0x6f4069872b14be) (w 0x19342c386630e5a 0x842f487f50ba2 0x5d2016c01d0e66 0x1a8a018c35313c2))) (q (q (w 0x1c840bf830f044e 0x6240c883010062 0xac52f8b5f11ca 0x1cb436c87270e56) (w 0x1fd42c38621003a 0x4c02a80210bd2 0xb430180fd037a 0x7428185830e66)) (q (w 0x4e00e87250a7a 0xe12016c0210d65 0xc626e84d90742 0x4f4308802d0872) (w 0x193405f80bb0162 0x7c0f380d70ba2 0x12940c68754805b 0x1bc21c84d903f6))))))) (q (q (q (q (q (q (w 0x27a410c80150136 0x6a400f802d0a96 0x3642e8864d0afe 0x2016c1e701ae) (w 0xe841c2860d055a 0x137426c815b09e6 0x1ea41db84390236 0x79c016879d0de6)) (q (w 0x1744326862d0afe 0x36401085e90fea 0x4c01581bd01ae 0xe14208806c805b) (w 0x9841d0815b1156 0x2d7c51884dd0236 0x15fc33181e70872 0x17a43fa85d10c9a))) (q (q (w 0x1df437480d701b2 0x161c32084a1019e 0x98418a849a8087 0x614274865f138e) (w 0x161c33186210c02 0x12843be85e90fea 0x152c02b807a808b 0x33c022813d0176)) (q (w 0x1e0c3c486e90942 0xac06c802d0f02 0x8400985870c82 0x183442b8030805b) (w 0x9ac09681910002 0x174432681bd03ce 0xc610486028003 0x6144e3883b00cd)))) (q (q (q (w 0x11604c80a30b12 0x11401a80330935 0x188425080cf0efa 0x17a43fa85870c82) (w 0x1aec281858301fa 0x2ec05b81a9003e 0x1e043c186030162 0x2dc05d80b10002)) (q (w 0xac01689210c06 0x8400985030b06 0x601587d70182 0x740f64013838e) (w 0x1e2c13b8ab88057 0x2724095887d02ae 0x63c00e81f503ce 0xff42dd85d10afe))) (q (q (w 0x1b9c3c0402d8042 0x117a019c0f9037a 0x160c0c78033037a 0xec01680210a06) (w 0x2cb43fe8602805b 0xec2818583005a 0x75c46e402d83ae 0xce01d801d111a)) (q (w 0x84c04e82270185 0x14f418387330d1e 0x35c392813d0c02 0x188436c872701b2) (w 0x1cac3aa83190b0e 0x116010801d031e 0x56402281d70079 0xff438b85bb0066))))) (q (q (q (q (w 0x1cac01d818f14be 0x7600e8021005a 0x4c00e802d0055 0x2912000c10f0002) (w 0x4e02f80fd0072 0x7625084150d8d 0xea010c1a900e9 0x6dc01d402b82da)) (q (w 0xce038803a805b 0xea01cc9f90075 0x6a446d403d950a 0x15e0d488fe808b) (w 0xea02dc1a90dc9 0xd9c01d405f82ca 0x18e579803a80c3 0xea033c13f0075))) (q (q (w 0x60c01d405380a6 0x1c60d9803a80db 0xea032c0650075 0x3cc01d407581da) (w 0xee128803a80f7 0x27a203ec0010005 0x110426c407f84b2 0x4ac089408b888e)) (q (w 0x1b5c3b78921002a 0x246000873a811b 0x1aec11a823d0f79 0x2a2049c5870bba) (w 0x181c1fe859b0026 0x256c04940958a06 0x1a940588070812f 0x40f380c1012e)))) (q (q (q (w 0x455340718012 0x25409b89c68133 0x1d243a187370942 0x190431086dd0e82) (w 0x83401b40958b0e 0x22c060809500fa 0x42e8864d03ce 0x1664330403780e2)) (q (w 0x22c28d8439025e 0x150c2e8864d03ce 0x1e042c385dd0d2a 0x1f404c86e90002) (w 0x10c3c44071806e 0x1e0c3c0820d0062 0x45df8071006e 0xde4ad87a28063))) (q (q (w 0xff42dd800105fd 0x208402c40438062 0x10c06081e7031e 0xc61fe85bb0062) (w 0x2041ed819b009d 0x540374043856e 0x2fc36b892101b2 0x13e04280158ede)) (q (w 0x19e202cc89516cd 0xf6c35a819b11ae 0x1be4cb82b70102 0x4c05482f30309) (w 0x1cdc47b885f138e 0x161c32086210086 0x140c30383fd0b36 0x2144cb87430dba)))))) (q (q (q (q (q (w 0x1d0c2508003002a 0x10ec10680010e92 0x166c060803108a2 0x79c04583fd0b8a) (w 0x10200ac5d10c9a 0x1bc02740418002 0x188421d820d0082 0xff42e2859b0b0e)) (q (w 0x1642288b67046a 0x560878031002a 0x1d0c0a680c10e91 0x5400086dd0e7a) (w 0x22c00f80108063 0x462e8864d03ce 0x132021c2770f51 0x44021404d825a))) (q (q (w 0x13406081e70116 0x19341fe85bb0062 0x19a2008c0150ba2 0x16ec00881f50046) (w 0x4600a81e707fa 0x400ac1bd0e75 0x400880148047 0x256c04380930023)) (q (w 0x48400840318022 0x502008c0310002 0x161421c806b0316 0x17a43fa862d07fa) (w 0x174432681e70116 0x12ec35980318466 0x4403e851b0a86 0x8d434e8b67046a)))) (q (q (q (w 0x10e147809916ce 0x1444508822d1351 0x17c2318167029e 0xa3c24080250876) (w 0x441fe85c50086 0x2da402d402580fa 0x4410680250086 0xe12012c10f00fa)) (q (w 0x2c42f7860301ae 0x5ec2e4808d0276 0x13f408d84dd00fe 0x1d04465874909f6) (w 0x17142cd86dd0506 0x17a43fa862d07fa 0x19340f3808b0a36 0xc43d140438ba2))) (q (q (w 0x10c5b3895b0dfe 0x9403e851b0976 0xc608780010022 0x9404940438046) (w 0x6f42cc404f8086 0x177443280310002 0xc6021804f0b0e 0x10e16386bd043d)) (q (w 0xc60008bbf0061 0x250c4b0832b0e6d 0x191c341835506ba 0xf6c1d8877b0e1e) (w 0x28441168ba11352 0x83421d89d1029e 0x541fe85c50902 0x44012803100fa))))) (q (q (q (q (w 0x197a00ac10f0002 0x5541118547021e 0x203c0d5803502a2 0x1c5c24f894306aa) (w 0x63c21b811b14e2 0x16143fa801500b6 0x1d241fe85e90b76 0x4410680010e7a)) (q (w 0x4603e8031004a 0x25a00ac309069d 0x40908011004a 0xfc38e40118022) (w 0xc60088001004b 0xde201ac19b0a39 0x2832027c471025e 0xd3a018c0310022))) (q (q (w 0xf6c123830905f6 0xa4004803903ee 0x30457d803100fa 0x7dc114885080b3) (w 0xd439d405b8726 0x2ac069885500b6 0x154019854b01fa 0x166c014800100b2)) (q (w 0x1f401880c107fa 0x1d2446588e4806b 0x2a8421c804e80b3 0x1644ad87990f46) (w 0x8e4025801f029e 0xa428d80010012 0x17a43fa85d10c5a 0xa42b8830115f6)))) (q (q (q (w 0xd403e80310182 0xc1c208883a809f 0x1663a480590d06 0x1e6434c8079008d) (w 0x180402c895b0c42 0x161c310801f014a 0x3f406c85e90fea 0x1e0a00fc3fd0b36)) (q (w 0x66c019801f0472 0xd4197804f00aa 0x30401483350002 0x24200fc07d0062) (w 0xa3c0de80358c4a 0x1baa00fc01f008f 0x233c025404f8066 0x10ec501805980ea))) (q (q (w 0x4440b7405b8056 0xcc03d822d0cc2 0x1a4060805b0336 0x1f400f80310052) (w 0x4012828f0063 0xec02c40258022 0x7c012802b037a 0x2d94031403b8062)) (q (w 0xa401d804f03de 0x1f401881bd00d2 0x7e087801f004a 0x960258009014d) (w 0x3fa018cab310f5 0x26f4399403b900e 0x6c2c3882b0bba 0x400180110e3a))))))))) (q (q (q (q (q (q (w 0x6c147803e8037 0x438e801f066a 0xe340c0401b8022 0xaf2017c02f048e) (w 0x944a9803d06f6 0x15c401882f70092 0x9600f853d0032 0x184185816110a9)) (q (w 0xbf44a9834f11f2 0x7c012827f06da 0xe7c01d40258032 0x15429e827f065e) (w 0x7c0008007004a 0x6c03e8065066a 0xb429780728063 0xc4258836d099a))) (q (q (w 0x19400c80250066 0x7c00080070036 0x58a012c33500fa 0xd541ba812900a2) (w 0xb94201840706a2 0x410f802f0ae2 0x2bec004803906e2 0x6400f807d004a)) (q (w 0xdb400a402d8036 0x7c0128afb005a 0x4cc1368622802b 0x9457d80090032) (w 0x14200cc0550036 0xb615880db051a 0x160c0598bb10d35 0xcbc01685030a96)))) (q (q (q (w 0x410f802f0252 0x584006402d8012 0xb415a804312a6 0x5402a819b0032) (w 0x1f40128afb00ca 0x2a00ac01b003e 0x2e00f820712a6 0xcec4a982070019)) (q (w 0xcec00586eb037a 0x5403e8029037a 0x2742005c01b003e 0xac00f807d0876) (w 0x23ba006c01b0016 0x2be408b806d068e 0x1f4240805313a2 0x2c015800d00ce))) (q (q (w 0x2e087801f0036 0x2d9c2dd826f0249 0x63c006c3fd06f2 0x4bc2dd88d8802b) (w 0x297c1fe837916ce 0xa3c4ec87270db2 0x438e807d0a36 0x44399800b031e)) (q (w 0x64228800c8033 0x1b6438e818f12b6 0x4400089d90e4e 0x2d7c0a5400d8016) (w 0x2c0008741031e 0x3403e80290472 0x50c33840198012 0x1743cc801b831e))))) (q (q (q (q (w 0x9c44ad80e30106 0x16ec0fc85010546 0x41fe837916ce 0x6429e800b0022) (w 0x24006807d0052 0x6a00fc0910033 0x161c320830d00ba 0x7a406b87388037)) (q (w 0x6c07140258016 0x2d9c15181f904e2 0x2c008800106f2 0x943c183fd0b76) (w 0x660238019003e 0x102415d837f1035 0xc0414680db011e 0x128400e849b0d86))) (q (q (w 0xcbc29e80270e92 0x24437e80c50012 0x1d0c00c800d0876 0x249442587f5031e) (w 0x16ec28186150002 0x8c03e800b07fa 0x5618680148037 0xa400880090472)) (q (w 0x1342c3864108a2 0x1f400583fd0b76 0x2c0088014803b 0x1e0c2c3864108a2) (w 0xff42dd804d003a 0x3400c801b0016 0x1adc2ab4015821e 0x15c266852f0a56)))) (q (q (q (w 0x102c1aa83730962 0x3401485590c8e 0x400383db0016 0x14f419a807d002a) (w 0x840178570800f 0x66014837506da 0xc0400c84ad0ced 0x1d0446582730dbe)) (q (w 0xff42dd80090052 0x20ba00dc5d10c5a 0x26f43d1401d937a 0x7400c83010cda) (w 0x19da00cc18f0052 0x17443168439022a 0x63c00d8019006e 0x3400085870bba))) (q (q (w 0x1c005807d002a 0x1e00380350012 0x27440a782df0015 0x54003807d0876) (w 0x1c72003c10f008e 0x1c0088001000a 0x2ac1ed83ba800b 0x11438883bd00ee)) (q (w 0x1c0008a490e6e 0x93400b81848013 0x2643a484a1019e 0x18b44d283a30026) (w 0x160c30386150fea 0x190449285d10cbe 0x161c28186470c42 0x1b7403487411196)))))) (q (q (q (w 0xeac39b87430e7a 0x4001851b000e 0x43a183ab0012 0x140078007000a) (w 0x2efc02380070002 0x1c02040038002 0x69c3bd8682800b 0x400180070e6e)) (q (w 0xcbc1f182148007 0x1b7439d81bd0006 0x1c35287370e7a 0xe00280010e82) (w 0x17ac1d288cb09ad 0x1564109841706b2 0x89c0de861b0c8e 0x1cec0cb813d1116))) (q (q (w 0x209c05780d901aa 0x114269892501f6 0x1cdc39e86dd129e 0x435280071492) (w 0x1c72001c003000a 0x400380110112 0x2efc02380050006 0x2)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h29 h31 h45 h48 h53 h55 h59 h61 h76 h79 h88 h95 h97 h112 h117 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2387278 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1323 82),(R u125 Z2308 125),Z3670⟩,⟨(R u88 Z399 88),Z1538,Z2678,Z3901⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1852,Z2978,Z4016⟩,⟨(R u82 Z1000 82),Z2067,Z3335,(R Z4127 u45 45)⟩⟩,⟨⟨(R u65 Z126 65),Z1381,Z2365,Z3758⟩,⟨Z455,(R u88 Z1649 88),(R u53 Z2755 53),(R Z3922 u76 76)⟩,⟨(R u48 Z796 48),(R u98 Z1932 98),Z3091,Z4038⟩,⟨(R u88 (R u82 Z1113 82) 88),(R u34 Z2125 34),Z3491,Z4156⟩⟩,⟨⟨(R u65 Z231 65),Z1411,(R u34 (R u18 Z2551 18) 34),Z3826⟩,⟨Z532,Z1763,(R (R Z2881 u24 24) u55 55),Z3944⟩,⟨(R u82 Z906 82),(R (R Z1983 u47 47) u55 55),(R u125 (R (R Z3175 u93 93) u117 117) 125),Z4073⟩,⟨(R u88 Z1213 88),Z2185,Z3577,(R u88 Z1213 88)⟩⟩,⟨⟨(R u15 Z317 15),(R u29 Z1455 29),(R (R Z2641 u119 119) u123 123),Z3868⟩,⟨Z671,(R Z1794 u97 97),(R u125 Z2944 125),Z3993⟩,⟨Z941,(R u48 Z2025 48),(R u63 Z3268 63),Z4107⟩,⟨(R u29 Z1236 29),(R u48 Z2229 48),Z3616,(R u29 Z1236 29)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1332 82),(R Z2324 u111 111),Z3688⟩,⟨(R u1 Z421 1),Z1542,Z2690,Z3907⟩,⟨(R u48 (R u15 Z781 15) 48),Z1880,Z2992,Z4022⟩,⟨Z1023,Z2091,Z3385,(R Z4132 u45 45)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1392 u95 95) u123 123),(R u48 Z2446 48),Z3764⟩,⟨(R (R Z509 u66 66) u76 76),(R u34 (R u1 Z1668 1) 34),(R u53 Z2762 53),(R Z3928 u76 76)⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u98 Z1942 98),(R Z3096 u59 59),Z4043⟩,⟨Z1129,(R u98 Z2145 98),Z3498,Z4164⟩⟩,⟨⟨(R u65 Z239 65),Z1418,(R u98 (R u82 Z2577 82) 98),Z3832⟩,⟨(R (R Z559 u76 76) u79 79),Z1768,(R u88 Z2898 88),Z3950⟩,⟨(R u82 Z912 82),Z1997,(R Z3198 u61 61),Z4078⟩,⟨(R u88 Z1218 88),(R (R Z2196 u47 47) u59 59),Z3582,(R u88 Z1218 88)⟩⟩,⟨⟨Z329,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3878⟩,⟨Z719,(R u34 Z1800 34),(R u125 Z2955 125),(R Z3997 u45 45)⟩,⟨Z952,Z2030,(R u63 (R u48 Z3272 48) 63),Z4112⟩,⟨(R u29 Z1254 29),(R u48 Z2236 48),Z3620,(R u29 Z1254 29)⟩⟩⟩,⟨⟨⟨Z88,Z1349,(R u48 Z2343 48),Z3706⟩,⟨(R u65 Z434 65),Z1606,Z2699,Z3912⟩,⟨(R u15 Z785 15),(R (R Z1903 u97 97) u117 117),Z3004,Z4027⟩,⟨(R u53 (R u29 Z1043 29) 53),Z2102,Z3460,Z4146⟩⟩,⟨⟨(R u1 Z205 1),Z1398,(R u48 (R Z2458 u47 47) 48),Z3794⟩,⟨(R u15 Z518 15),(R u98 Z1736 98),Z2793,(R Z3933 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),(R (R Z3118 u123 123) u128 128),Z4048⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3536,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R Z296 u66 66),Z1425,Z2594,Z3847⟩,⟨Z590,Z1778,Z2920,Z3959⟩,⟨Z922,(R (R Z2009 u111 111) u119 119),(R u125 Z3208 125),Z4091⟩,⟨(R u88 Z1225 88),Z2211,Z3591,(R u88 Z1225 88)⟩⟩,⟨⟨Z342,(R u29 Z1502 29),Z2654,Z3883⟩,⟨Z723,(R u34 Z1811 34),(R Z2962 u123 123),Z4006⟩,⟨Z964,Z2043,Z3318,Z4117⟩,⟨(R Z1283 u93 93),Z2247,Z3637,(R Z1283 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1367 u31 31) u59 59),Z2361,Z3726⟩,⟨(R u65 Z446 65),(R (R Z1630 u24 24) u31 31),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3917⟩,⟨Z791,(R u34 Z1911 34),Z3017,Z4032⟩,⟨(R u18 Z1081 18),(R Z2114 u97 97),Z3465,Z4151⟩⟩,⟨⟨(R u1 Z212 1),Z1403,(R u53 Z2499 53),Z3803⟩,⟨(R u15 Z525 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2804 u117 117),(R Z3938 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1965,(R (R Z3122 u123 123) u128 128),Z4068⟩,⟨(R (R Z1181 u95 95) u119 119),Z2170,Z3542,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z308 15),Z1438,(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨(R u29 (R u15 Z632 15) 29),Z1789,(R (R Z2934 u59 59) u61 61),Z3983⟩,⟨Z936,(R u48 Z2016 48),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4101⟩,⟨(R u88 Z1229 88),(R (R Z2222 u111 111) u123 123),Z3596,(R u88 Z1229 88)⟩⟩,⟨⟨Z353,(R u29 Z1509 29),Z2665,(R Z3895 u76 76)⟩,⟨(R u15 Z735 15),(R u98 Z1828 98),Z2969,Z4012⟩,⟨(R u18 Z974 18),Z2056,Z3325,Z4122⟩,⟨(R u18 Z1299 18),(R (R Z2271 u76 76) u112 112),Z3644,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1325 82),(R u125 Z2310 125),Z3680⟩,⟨Z406,Z1539,Z2679,Z3903⟩,⟨Z777,(R u53 Z1855 53),Z2989,Z4017⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2080,Z3337,(R Z4129 u45 45)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1389 u95 95) u123 123),Z2374,Z3760⟩,⟨Z491,(R (R Z1655 u95 95) u128 128),(R u53 Z2756 53),(R Z3923 u76 76)⟩,⟨(R u48 Z797 48),(R u98 Z1936 98),(R Z3092 u59 59),Z4039⟩,⟨(R u88 (R u82 Z1114 82) 88),(R u34 Z2128 34),Z3493,Z4157⟩⟩,⟨⟨(R u65 Z233 65),Z1412,(R u34 (R u18 Z2557 18) 34),Z3829⟩,⟨Z536,Z1764,(R (R Z2883 u24 24) u55 55),Z3946⟩,⟨(R u82 Z907 82),(R (R Z1984 u47 47) u55 55),Z3177,Z4075⟩,⟨(R u88 Z1215 88),(R (R Z2191 u47 47) u59 59),Z3578,(R u88 Z1215 88)⟩⟩,⟨⟨(R u15 Z318 15),(R u29 Z1464 29),(R (R Z2642 u119 119) u123 123),Z3873⟩,⟨Z694,(R Z1795 u97 97),(R u125 Z2945 125),Z3994⟩,⟨Z948,Z2027,(R u63 Z3269 63),Z4108⟩,⟨(R u29 Z1242 29),(R u48 Z2230 48),Z3617,(R u29 Z1242 29)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1337,Z2329,Z3697⟩,⟨(R u1 Z423 1),Z1545,Z2691,(R Z3908 u45 45)⟩,⟨(R u15 Z782 15),Z1882,Z2994,Z4023⟩,⟨(R u29 Z1025 29),Z2093,Z3424,Z4141⟩⟩,⟨⟨Z158,(R (R Z1393 u95 95) u123 123),(R u48 Z2448 48),Z3773⟩,⟨Z512,(R u34 (R u1 Z1669 1) 34),Z2767,(R Z3929 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),Z3111,Z4044⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u98 Z2148 98),Z3500,Z4165⟩⟩,⟨⟨Z244,Z1420,(R u98 (R u82 Z2583 82) 98),Z3835⟩,⟨(R (R Z560 u76 76) u79 79),Z1769,(R u88 Z2904 88),(R Z3951 u45 45)⟩,⟨(R u82 Z914 82),(R (R Z2005 u111 111) u119 119),(R Z3199 u61 61),Z4079⟩,⟨(R u88 Z1222 88),Z2198,Z3585,(R u88 Z1222 88)⟩⟩,⟨⟨Z330,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2647,Z3880⟩,⟨Z720,(R u34 Z1801 34),(R u125 Z2956 125),(R Z3998 u45 45)⟩,⟨Z960,(R u48 Z2031 48),(R u63 Z3273 63),Z4113⟩,⟨Z1264,(R u48 Z2240 48),Z3632,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1363 u31 31) u59 59),(R u48 Z2344 48),Z3719⟩,⟨(R u65 Z437 65),Z1618,(R u53 Z2707 53),Z3914⟩,⟨(R u48 (R u15 Z786 15) 48),Z1905,Z3007,Z4028⟩,⟨Z1052,Z2103,Z3462,Z4148⟩⟩,⟨⟨(R u1 Z206 1),Z1399,(R u48 (R Z2459 u47 47) 48),Z3799⟩,⟨(R u15 Z519 15),(R u98 Z1737 98),Z2794,(R Z3934 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1955,(R (R Z3119 u123 123) u128 128),Z4049⟩,⟨(R u88 Z1156 88),(R u98 Z2158 98),Z3538,(R u88 Z1156 88)⟩⟩,⟨⟨(R Z299 u66 66),Z1427,(R (R Z2615 u55 55) u59 59),Z3848⟩,⟨Z618,Z1779,Z2921,Z3960⟩,⟨Z924,(R (R Z2010 u111 111) u119 119),(R u125 Z3209 125),Z4095⟩,⟨(R u88 Z1226 88),(R (R Z2217 u111 111) u123 123),Z3593,(R u88 Z1226 88)⟩⟩,⟨⟨Z345,(R u29 Z1503 29),Z2655,Z3884⟩,⟨(R u15 Z725 15),(R u34 Z1813 34),Z2965,Z4009⟩,⟨Z966,Z2044,Z3319,Z4118⟩,⟨(R Z1286 u93 93),Z2252,Z3639,(R Z1286 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1369,Z2362,Z3742⟩,⟨(R u65 Z447 65),(R (R Z1631 u24 24) u31 31),(R (R (R u53 Z2724 53) u55 55) u61 61),(R Z3918 u76 76)⟩,⟨(R u48 Z793 48),(R u34 Z1916 34),Z3071,Z4033⟩,⟨(R u18 Z1083 18),(R Z2115 u97 97),Z3467,Z4152⟩⟩,⟨⟨(R u1 Z213 1),Z1404,Z2512,Z3806⟩,⟨(R u15 Z529 15),Z1746,Z2859,(R Z3939 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1971,(R u127 (R u125 Z3151 125) 127),(R Z4069 u45 45)⟩,⟨(R u88 Z1210 88),Z2172,Z3543,(R u88 Z1210 88)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1441 u76 76),Z2624,Z3860⟩,⟨Z651,Z1790,(R (R Z2935 u59 59) u61 61),Z3984⟩,⟨Z937,(R u48 Z2019 48),(R u63 Z3265 63),Z4103⟩,⟨(R u88 Z1231 88),Z2223,Z3613,(R u88 Z1231 88)⟩⟩,⟨⟨Z362,(R u29 Z1510 29),Z2670,Z3896⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1836 98),Z2971,Z4013⟩,⟨(R u18 Z985 18),(R Z2059 u112 112),Z3327,Z4123⟩,⟨(R u18 Z1303 18),(R (R Z2272 u76 76) u112 112),Z3651,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1328 82),(R u125 Z2319 125),Z3684⟩,⟨(R u1 Z408 1),Z1540,Z2681,Z3904⟩,⟨(R u15 Z778 15),(R u53 Z1868 53),Z2990,Z4019⟩,⟨(R u88 (R u82 Z1009 82) 88),(R Z2086 u45 45),Z3339,(R Z4130 u45 45)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1390 u95 95) u123 123),Z2375,Z3762⟩,⟨Z492,(R u34 (R u1 Z1663 1) 34),(R u53 Z2757 53),(R Z3925 u76 76)⟩,⟨Z817,(R u98 Z1937 98),(R Z3093 u59 59),(R Z4040 u45 45)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R u34 Z2134 34),Z3495,Z4162⟩⟩,⟨⟨(R u65 Z237 65),Z1413,(R u34 (R u18 Z2560 18) 34),Z3830⟩,⟨Z554,Z1765,(R (R Z2884 u24 24) u55 55),Z3947⟩,⟨(R u82 Z909 82),Z1985,Z3194,Z4076⟩,⟨(R u88 Z1216 88),(R (R Z2193 u47 47) u59 59),Z3579,(R u88 Z1216 88)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R u29 Z1469 29) u31 31) u61 61),(R Z2644 u123 123),Z3874⟩,⟨Z695,(R Z1796 u97 97),Z2947,Z3995⟩,⟨Z950,(R u48 Z2028 48),(R u63 (R u48 Z3270 48) 63),Z4110⟩,⟨(R u29 Z1247 29),Z2233,Z3618,(R u29 Z1247 29)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1341,(R u48 Z2341 48),Z3703⟩,⟨(R u1 Z424 1),Z1546,Z2696,Z3910⟩,⟨(R u15 Z783 15),Z1893,Z2995,(R Z4024 u45 45)⟩,⟨(R u53 (R u29 Z1032 29) 53),Z2094,Z3434,Z4142⟩⟩,⟨⟨Z194,Z1394,(R u48 Z2453 48),Z3787⟩,⟨(R u15 Z513 15),(R u34 (R Z1729 u2 2) 34),Z2768,(R (R Z3930 u45 45) u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1944 98),Z3112,Z4046⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),(R u98 Z2151 98),Z3505,Z4166⟩⟩,⟨⟨Z277,Z1421,(R u98 (R u82 Z2586 82) 98),Z3837⟩,⟨(R (R Z561 u76 76) u79 79),Z1770,(R (R Z2906 u119 119) u128 128),Z3955⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2006 u111 111),(R Z3200 u61 61),Z4081⟩,⟨(R u88 Z1223 88),Z2200,Z3586,(R u88 Z1223 88)⟩⟩,⟨⟨Z333,Z1500,Z2652,Z3881⟩,⟨Z721,(R u34 Z1802 34),(R u125 Z2957 125),Z4004⟩,⟨Z961,Z2040,(R u63 (R u48 Z3274 48) 63),(R Z4114 u45 45)⟩,⟨Z1265,(R u48 Z2241 48),Z3633,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1364 u31 31) u59 59),(R u48 Z2345 48),Z3722⟩,⟨(R u65 Z440 65),(R (R Z1628 u24 24) u31 31),(R u53 Z2710 53),Z3915⟩,⟨(R u48 (R u15 Z787 15) 48),(R u34 Z1906 34),Z3015,Z4030⟩,⟨(R (R Z1074 u93 93) u117 117),Z2106,Z3463,Z4149⟩⟩,⟨⟨(R u1 Z207 1),Z1400,(R u48 (R Z2460 u47 47) 48),Z3800⟩,⟨Z522,(R u98 Z1739 98),(R Z2801 u117 117),(R Z3936 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1958,(R (R Z3120 u123 123) u128 128),Z4065⟩,⟨(R u88 Z1158 88),(R u98 Z2160 98),Z3539,(R u88 Z1158 88)⟩⟩,⟨⟨Z300,Z1429,(R (R Z2616 u55 55) u59 59),Z3849⟩,⟨(R u29 (R u15 Z621 15) 29),Z1780,Z2922,Z3981⟩,⟨Z934,Z2011,(R u125 Z3211 125),Z4097⟩,⟨(R u88 Z1227 88),(R (R Z2219 u111 111) u123 123),Z3594,(R u88 Z1227 88)⟩⟩,⟨⟨(R Z347 u79 79),(R u29 Z1504 29),Z2656,Z3885⟩,⟨(R u15 Z726 15),(R u98 Z1826 98),Z2966,Z4010⟩,⟨Z967,Z2047,Z3321,Z4120⟩,⟨Z1288,Z2257,Z3641,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1370,Z2363,Z3745⟩,⟨(R u65 Z449 65),(R u88 Z1643 88),(R (R (R u53 Z2726 53) u55 55) u61 61),(R Z3920 u76 76)⟩,⟨Z794,(R u34 Z1918 34),Z3085,Z4035⟩,⟨(R u88 (R u82 Z1103 82) 88),(R u34 Z2119 34),Z3488,Z4154⟩⟩,⟨⟨(R u65 Z221 65),Z1406,(R (R Z2537 u97 97) u117 117),Z3817⟩,⟨(R u15 Z530 15),Z1751,Z2871,Z3942⟩,⟨(R u82 Z902 82),(R (R Z1979 u47 47) u55 55),(R u127 (R u125 Z3153 125) 127),Z4071⟩,⟨(R u88 Z1211 88),Z2174,Z3572,(R u88 Z1211 88)⟩⟩,⟨⟨(R u15 Z314 15),(R u29 Z1452 29),Z2630,Z3861⟩,⟨Z653,Z1791,(R (R Z2938 u59 59) u61 61),Z3987⟩,⟨Z938,(R u48 Z2020 48),(R u63 Z3266 63),(R Z4104 u45 45)⟩,⟨(R u88 Z1234 88),(R u48 Z2224 48),Z3614,(R u88 Z1234 88)⟩⟩,⟨⟨(R u88 Z387 88),Z1513,Z2671,Z3899⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1837 98),Z2972,Z4014⟩,⟨(R u88 (R u82 Z997 82) 88),(R Z2063 u112 112),Z3328,(R Z4125 u45 45)⟩,⟨(R u82 Z1316 82),(R (R Z2274 u76 76) u112 112),Z3661,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1329 82),(R u125 Z2322 125),Z3686⟩,⟨(R u1 Z417 1),Z1541,Z2682,Z3906⟩,⟨(R u15 Z780 15),(R Z1874 u45 45),Z2991,Z4020⟩,⟨(R u82 Z1011 82),(R Z2089 u45 45),Z3341,(R Z4131 u45 45)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1391 u123 123),(R Z2376 u112 112),Z3763⟩,⟨Z504,(R u34 (R u1 Z1666 1) 34),(R u53 Z2761 53),(R Z3926 u76 76)⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u98 Z1938 98),(R Z3094 u59 59),Z4042⟩,⟨(R u82 Z1119 82),(R u34 Z2137 34),Z3496,Z4163⟩⟩,⟨⟨(R u65 Z238 65),Z1414,(R u34 (R u18 Z2561 18) 34),Z3831⟩,⟨Z558,Z1766,Z2897,Z3949⟩,⟨(R u82 Z910 82),Z1991,Z3197,Z4077⟩,⟨(R u88 Z1217 88),(R (R Z2195 u47 47) u59 59),Z3581,(R u88 Z1217 88)⟩⟩,⟨⟨Z323,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨Z718,Z1799,Z2948,Z3996⟩,⟨Z951,(R u48 Z2029 48),(R u63 Z3271 63),Z4111⟩,⟨(R u29 Z1248 29),(R u48 Z2235 48),Z3619,(R u29 Z1248 29)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1343,(R u48 Z2342 48),Z3704⟩,⟨(R u1 Z426 1),(R Z1548 u93 93),Z2697,Z3911⟩,⟨(R u48 (R u15 Z784 15) 48),(R (R Z1901 u97 97) u117 117),Z3003,Z4026⟩,⟨(R u53 (R u29 Z1038 29) 53),Z2097,Z3456,Z4145⟩⟩,⟨⟨(R u1 Z195 1),Z1395,(R u48 (R Z2456 u47 47) 48),Z3789⟩,⟨(R u15 Z517 15),(R u98 Z1735 98),Z2779,(R Z3932 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z3117,Z4047⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),(R u98 Z2154 98),Z3506,Z4167⟩⟩,⟨⟨Z281,Z1424,(R u98 (R u82 Z2587 82) 98),Z3842⟩,⟨(R (R Z563 u76 76) u79 79),Z1777,Z2912,Z3957⟩,⟨Z917,(R (R Z2008 u111 111) u119 119),(R Z3201 u61 61),(R Z4083 u45 45)⟩,⟨(R u88 Z1224 88),Z2205,Z3589,(R u88 Z1224 88)⟩⟩,⟨⟨Z336,(R u29 Z1501 29),Z2653,Z3882⟩,⟨Z722,(R u34 Z1810 34),Z2958,Z4005⟩,⟨Z963,Z2041,Z3317,Z4116⟩,⟨Z1277,(R u48 Z2242 48),Z3635,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1366 u31 31) u59 59),(R Z2354 u45 45),Z3724⟩,⟨(R u65 Z443 65),(R Z1629 u31 31),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3916⟩,⟨(R u48 Z790 48),(R u34 Z1910 34),Z3016,Z4031⟩,⟨Z1076,(R Z2112 u97 97),Z3464,Z4150⟩⟩,⟨⟨(R u1 Z211 1),Z1401,Z2488,Z3801⟩,⟨(R u15 Z524 15),(R u98 Z1742 98),(R Z2802 u117 117),(R Z3937 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1959,(R Z3121 u123 123),Z4067⟩,⟨(R u88 Z1161 88),(R u98 Z2163 98),Z3540,(R u88 Z1161 88)⟩⟩,⟨⟨(R u15 Z305 15),Z1433,(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨(R u29 (R u15 Z630 15) 29),Z1781,(R (R Z2933 u59 59) u61 61),Z3982⟩,⟨Z935,(R u48 Z2013 48),(R Z3229 u128 128),Z4099⟩,⟨(R u88 Z1228 88),(R (R Z2221 u111 111) u123 123),Z3595,(R u88 Z1228 88)⟩⟩,⟨⟨(R Z348 u79 79),(R u29 Z1507 29),Z2664,Z3886⟩,⟨(R u15 Z729 15),(R u98 Z1827 98),Z2968,Z4011⟩,⟨(R u18 Z972 18),Z2053,Z3323,Z4121⟩,⟨(R u18 Z1297 18),(R Z2270 u112 112),Z3642,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1375,Z2364,Z3756⟩,⟨(R u65 Z452 65),(R u88 Z1646 88),Z2753,(R Z3921 u76 76)⟩,⟨(R u48 Z795 48),(R u34 Z1922 34),Z3086,Z4036⟩,⟨(R u82 Z1107 82),(R u34 Z2122 34),Z3489,Z4155⟩⟩,⟨⟨(R u65 Z226 65),Z1407,(R (R Z2539 u97 97) u117 117),Z3823⟩,⟨(R u15 Z531 15),Z1754,(R Z2880 u55 55),Z3943⟩,⟨(R u82 Z903 82),(R (R Z1982 u47 47) u55 55),(R u127 (R u125 Z3162 125) 127),Z4072⟩,⟨(R u88 Z1212 88),Z2179,Z3575,(R u88 Z1212 88)⟩⟩,⟨⟨(R u15 Z315 15),(R u29 Z1453 29),Z2636,Z3866⟩,⟨(R (R Z670 u79 79) u93 93),Z1792,(R u125 Z2943 125),Z3988⟩,⟨Z940,Z2021,(R u63 (R u48 Z3267 48) 63),Z4106⟩,⟨Z1235,(R u48 Z2228 48),Z3615,Z1235⟩⟩,⟨⟨(R u88 Z395 88),Z1515,Z2673,Z3900⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1839 98),Z2977,Z4015⟩,⟨(R u82 Z998 82),Z2064,Z3333,(R Z4126 u45 45)⟩,⟨(R u82 Z1319 82),(R (R Z2275 u76 76) u112 112),Z3665,(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
