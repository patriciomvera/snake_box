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
private def s2387278 : Store4 := (node (node (node (node (node (lf 90119) (lf 12416622771) (lf 190221686292554) (lf 3162439)) (node (lf 10035389081661512728588) (lf 106115557138589) (lf 108807751488355205353373736) (lf 3375481)) (node (lf 270365) (lf 1663051) (lf 66528306159669) (lf 12885426211)) (node (lf 3154485291) (lf 5839167571) (lf 3350935) (lf 133054732320846))) (node (node (lf 10134610055) (lf 1396146124410372118) (lf 138553297895628) (lf 3211609)) (node (lf 14161207443) (lf 12953526433) (lf 199018181902378) (lf 9663873040)) (node (lf 12886220944) (lf 7315628109) (lf 66528306077785) (lf 16644333688)) (node (lf 1433647) (lf 7852466261) (lf 3440927) (lf 16643981413))) (node (node (lf 10403045515) (lf 66524279136281) (lf 1876069) (lf 3408231)) (node (lf 47832446984211) (lf 56630687899719) (lf 62129722695761) (lf 1335320)) (node (lf 1482925) (lf 1504246261309063238) (lf 1121530463204868280) (lf 12214362166)) (node (lf 12953444497) (lf 1540279456911474710) (lf 3522863) (lf 12953444497))) (node (node (lf 5301739535) (lf 1116998273120764072) (lf 128108608643239) (lf 3244397)) (node (lf 1286173) (lf 963883583378350214) (lf 1666395641519685682) (lf 95667980976156)) (node (lf 100617059360903) (lf 7583965261) (lf 8658067569) (lf 131954281152576)) (node (lf 7717953587) (lf 8120901719) (lf 3178813) (lf 7717953587)))) (node (node (node (lf 1335431) (lf 12685090997) (lf 1810525) (lf 3457359)) (node (lf 14027071633) (lf 139101174472861) (lf 136904835915977) (lf 3187075)) (node (lf 4362346513) (lf 5302214667) (lf 112434676543674628493180980) (lf 14362001443)) (node (lf 96218878664843) (lf 7718199315) (lf 3547567) (lf 15369683030))) (node (node (lf 13355901063) (lf 100617327796375) (lf 6241787937) (lf 3490139)) (node (lf 7748434236364146507923) (lf 680003) (lf 7584194605) (lf 100065222246416)) (node (lf 811043) (lf 14832738507) (lf 13872528070710125199448) (lf 105564793733166)) (node (lf 166029410222094) (lf 16443416787) (lf 3178789) (lf 131956831289446))) (node (node (lf 13624500363) (lf 66524816023593) (lf 958565) (lf 3539303)) (node (lf 84023517546404981246148614) (lf 98530627489893313900199942) (lf 1657395039200673872) (lf 548888)) (node (lf 1368103) (lf 114912858267791) (lf 14020102025498824900700) (lf 15369420854)) (node (lf 16174817453) (lf 119311441748119) (lf 3408183) (lf 16174817453))) (node (node (lf 3154239495) (lf 21072674858) (lf 127558852821158) (lf 3375473)) (node (lf 8117414157133615939732) (lf 5436416071) (lf 16443662515) (lf 117658213859356)) (node (lf 8486285992611741450374) (lf 7583965201) (lf 1056889) (lf 14362001475)) (node (lf 92487031301390908245950482) (lf 5973385241) (lf 3375425) (lf 92487031301390908245950482)))) (node (node (node (lf 89070240874630) (lf 9002857885867424759956) (lf 761885) (lf 3162451)) (node (lf 5570224147) (lf 1581121) (lf 8855486620552901755048) (lf 3416479)) (node (lf 2214830105) (lf 13691871370) (lf 136905641320629) (lf 1876131)) (node (lf 4094009387) (lf 133605092909203) (lf 3244303) (lf 136353804124246))) (node (node (lf 5033271307) (lf 101167352037526) (lf 1585337443753328672) (lf 3408225)) (node (lf 1237015) (lf 1745097) (lf 68727060930605) (lf 15369109520)) (node (lf 1859747) (lf 15906513101) (lf 136905641238745) (lf 11677769774)) (node (lf 11745419407) (lf 16443482325) (lf 3309861) (lf 133057014022256))) (node (node (lf 86321394720907) (lf 106115288719541) (lf 2007269) (lf 3342697)) (node (lf 117657878806662) (lf 127007486189767) (lf 16175145169) (lf 1875992)) (node (lf 56628540203047) (lf 114363102445710) (lf 16980549869) (lf 136351656640566)) (node (lf 16174620817) (lf 972895731106496662) (lf 3522871) (lf 16174620817))) (node (node (lf 96216999387275) (lf 4362575917) (lf 1908841) (lf 3539313)) (node (lf 2214780943) (lf 7047094345) (lf 16309313747) (lf 131951865233436)) (node (lf 7046897705) (lf 132505178595529) (lf 1056833) (lf 16241279043)) (node (lf 819754100241744018) (lf 103972048106303450790821912) (lf 3522881) (lf 819754100241744018)))) (node (node (node (lf 4764852231) (lf 30239992635415) (lf 8389369933) (lf 3424599)) (node (lf 12013707411) (lf 1441222253865304096) (lf 7315480619) (lf 3441023)) (node (lf 4362346521) (lf 7315497035) (lf 9150688575524852891828) (lf 16107462768)) (node (lf 1417387) (lf 5973385299) (lf 3277079) (lf 16107044965))) (node (node (lf 9597722763) (lf 35737953558569) (lf 7718363235) (lf 3514795)) (node (lf 5838675991) (lf 1876181) (lf 139104127393965) (lf 136349106503696)) (node (lf 1417379) (lf 8707854109071898132620) (lf 136905574121688) (lf 133052584837166)) (node (lf 16174669997) (lf 48934106587159) (lf 3408175) (lf 138554706460786))) (node (node (lf 918828891648401546) (lf 136901614297257) (lf 1612345848116297798) (lf 3457387)) (node (lf 48932092846089) (lf 127008023109831) (lf 64329148424243) (lf 16643981336)) (node (lf 100617059377319) (lf 5436465225) (lf 16980484285) (lf 117660629778496)) (node (lf 1080959579624636560) (lf 118211594469526) (lf 3440955) (lf 1080959579624636560))) (node (node (lf 113811198697611) (lf 8389107757) (lf 66527500755017) (lf 3277173)) (node (lf 19193315342) (lf 15638012103) (lf 1099011914909499570) (lf 11677319203)) (node (lf 1515689) (lf 132505178546321) (lf 3227907) (lf 13825253454)) (node (lf 7852171315) (lf 136354006221012) (lf 3227973) (lf 7852171315))))) (node (node (node (node (lf 9518817198302440800262) (lf 12685058227) (lf 23220420690) (lf 3211591)) (node (lf 10035389081661512712200) (lf 139101174472885) (lf 136905372803303) (lf 3424633)) (node (lf 2214797329) (lf 5302231115) (lf 68727597867093) (lf 12886237248)) (node (lf 368683) (lf 7718215763) (lf 3449251) (lf 136353267253326))) (node (node (lf 11208351879) (lf 101717107957927) (lf 6241853521) (lf 3359067)) (node (lf 12013756563) (lf 106115490054304) (lf 1941613) (lf 9663963152)) (node (lf 319523) (lf 6241755149) (lf 66528306077753) (lf 16912449571)) (node (lf 25841409253391) (lf 7852499029) (lf 3473695) (lf 16644874360))) (node (node (lf 13624270987) (lf 35737953542169) (lf 827491) (lf 3424615)) (node (lf 3691175943) (lf 56630687948871) (lf 13577380161132188991568) (lf 11677319192)) (node (lf 1876141) (lf 1504246261309063182) (lf 2072819) (lf 113261912113206)) (node (lf 16174817455) (lf 1540279456911376406) (lf 3162419) (lf 16174817455))) (node (node (lf 43433863553039) (lf 4094058539) (lf 128108608413863) (lf 3309933)) (node (lf 10478164998020239958028) (lf 1035941177416278150) (lf 1666395090623021106) (lf 100066027552796)) (node (lf 127005875364007) (lf 5436448785) (lf 1056893) (lf 133053792796736)) (node (lf 3691405331) (lf 5973401625) (lf 3244349) (lf 3691405331)))) (node (node (node (lf 1204363) (lf 12416622741) (lf 761941) (lf 3490127)) (node (lf 7674566190327676371080) (lf 139100905971869) (lf 136904835915945) (lf 3219847)) (node (lf 270353) (lf 5302214667) (lf 112434676557187076642734132) (lf 14362632278)) (node (lf 95669055742114) (lf 102158438002440724053245970) (lf 3383707) (lf 126458199326806))) (node (node (lf 13356032135) (lf 101167352135846) (lf 5973352481) (lf 3539291)) (node (lf 117110136348821) (lf 811075) (lf 8389501005) (lf 105562780467216)) (node (lf 1368227) (lf 15906480331) (lf 13872528070710125199416) (lf 11677491246)) (node (lf 1360112928808026126) (lf 14832836821) (lf 3195173) (lf 133056342933606))) (node (node (lf 7453250302387237781643) (lf 66524816023577) (lf 1876195) (lf 3178857)) (node (lf 118209782145171) (lf 98531217785703672605851654) (lf 132507057856721) (lf 13825064984)) (node (lf 30239724216359) (lf 114363102478534) (lf 14020102025498824900668) (lf 126456051843126)) (node (lf 16174653585) (lf 119311441649815) (lf 3424567) (lf 16174653585))) (node (node (lf 5301723143) (lf 21072592938) (lf 1044962122311188646) (lf 3457393)) (node (lf 8117414157133615939724) (lf 5973286983) (lf 134706483716307) (lf 10469810204)) (node (lf 8486322021408760414342) (lf 101553901283135817486237712) (lf 8658034753) (lf 1876035)) (node (lf 100617462112403) (lf 8120901705) (lf 3408193) (lf 100617462112403)))) (node (node (node (lf 1105927) (lf 1499191) (lf 8389369885) (lf 3342675)) (node (lf 5570453523) (lf 35738222010401) (lf 9150634525732254580904) (lf 3359103)) (node (lf 2214830097) (lf 1679437) (lf 139104933028053) (lf 15435874339)) (node (lf 7315234859) (lf 117661972979858) (lf 3490065) (lf 138552827412566))) (node (node (lf 2885804043) (lf 100617260679318) (lf 1585337443753263136) (lf 3440993)) (node (lf 1677910035) (lf 1876169) (lf 110016824881924623227781164) (lf 126453501706256)) (node (lf 434217) (lf 14027432077) (lf 136905641238713) (lf 15369355310)) (node (lf 96218677297294) (lf 16443416725) (lf 3326245) (lf 136355548954736))) (node (node (lf 95118293049483) (lf 136901614297269) (lf 1892455) (lf 3359083)) (node (lf 117659959222418) (lf 113812943986823) (lf 132506990739664) (lf 15435874328)) (node (lf 56628003266567) (lf 113813011087502) (lf 16980549853) (lf 138550679928886)) (node (lf 16174817425) (lf 118761685926038) (lf 3211577) (lf 16174817425))) (node (node (lf 113809185431691) (lf 4362575901) (lf 66528037642343) (lf 3391859)) (node (lf 19193397270) (lf 7047159881) (lf 16309313715) (lf 133051376877596)) (node (lf 1384615) (lf 114912858284177) (lf 3162371) (lf 16643981379)) (node (lf 1089970077883973778) (lf 136903762043093) (lf 3547567) (lf 1089970077883973778)))) (node (node (node (lf 4764917767) (lf 1396146674501828646) (lf 8389369885) (lf 3473751)) (node (lf 14161191059) (lf 1441222253865271328) (lf 199018853187658) (lf 3473791)) (node (lf 4362346513) (lf 5167996941) (lf 9298262528114529304756) (lf 16241279011)) (node (lf 1548461) (lf 6241820755) (lf 3522845) (lf 16108003440))) (node (node (lf 10403029131) (lf 35737953558553) (lf 106994141352965631956762658) (lf 3539297)) (node (lf 47832447000599) (lf 125358554317000) (lf 1080994217999302828) (lf 138548129792016)) (node (lf 1482915) (lf 1695823) (lf 136905574121656) (lf 136351119769646)) (node (lf 12953444521) (lf 48934106488855) (lf 3440943) (lf 138555109113976))) (node (node (lf 1171471) (lf 136902151184565) (lf 1612345848116297766) (lf 3506539)) (node (lf 10470252690) (lf 118211393151111) (lf 63228563054643) (lf 16912449560)) (node (lf 127005338443943) (lf 7583965263) (lf 1139544861982818492) (lf 12885729344)) (node (lf 1080969475229286544) (lf 1777753) (lf 3473723) (lf 1080969475229286544))) (node (node (lf 113811198697607) (lf 8389107741) (lf 66527500754985) (lf 3309941)) (node (lf 1318945) (lf 14564335817) (lf 2007157) (lf 11678277678)) (node (lf 1908905) (lf 941365585509941392) (lf 3260675) (lf 15369617486)) (node (lf 4094107701) (lf 136354006221000) (lf 3260741) (lf 4094107701))))) (node (node (node (node (lf 1138823) (lf 12148170901) (lf 23220420682) (lf 3359055)) (node (lf 9731956877) (lf 106115557073053) (lf 132506789404873) (lf 3449251)) (node (lf 4362346521) (lf 630859) (lf 68727597867061) (lf 13825064995)) (node (lf 385067) (lf 7718232147) (lf 3482023) (lf 138552290541646))) (node (node (lf 13355835527) (lf 101717107957911) (lf 6241853473) (lf 3391835)) (node (lf 14161240211) (lf 581699) (lf 8389533805) (lf 10939924496)) (node (lf 352291) (lf 7315496973) (lf 66528305946681) (lf 16912769148)) (node (lf 166029410254886) (lf 14564368595) (lf 3490079) (lf 16912449637))) (node (node (lf 11476885643) (lf 66524816023605) (lf 860261) (lf 3457383)) (node (lf 5838659591) (lf 56630151012359) (lf 1657395039200706664) (lf 12214255640)) (node (lf 1876149) (lf 1504246261309030414) (lf 2064626) (lf 117659958689846)) (node (lf 16174669969) (lf 1540278906820018198) (lf 3309875) (lf 16174669969))) (node (node (lf 3154239499) (lf 172627352502314) (lf 127008828350631) (lf 3342701)) (node (lf 6936696433977169445004) (lf 1035945575462789254) (lf 16443662563) (lf 105563585773596)) (node (lf 127005875298439) (lf 7583965257) (lf 8658067521) (lf 136352327729216)) (node (lf 7717969971) (lf 66526426882073) (lf 3309885) (lf 7717969971)))) (node (node (node (lf 1335435) (lf 16443187381) (lf 761933) (lf 3539279)) (node (lf 1204243) (lf 139100905906333) (lf 136905372803273) (lf 3375485)) (node (lf 532513) (lf 614411) (lf 139104933028083) (lf 1876003)) (node (lf 94569476931722) (lf 133605092925651) (lf 3244301) (lf 131955757547606))) (node (node (lf 1138699) (lf 101167352135830) (lf 1585337443753328720) (lf 3318163)) (node (lf 116558702747794) (lf 11953940565911115726914) (lf 8389500973) (lf 113259361976336)) (node (lf 1400995) (lf 13758980237) (lf 13872528070710125068344) (lf 113261375242286)) (node (lf 11745452199) (lf 16443449557) (lf 3227941) (lf 136354877866086))) (node (node (lf 9887797121270329483274) (lf 94298575369917379513745432) (lf 1908965) (lf 3211625)) (node (lf 118209782145159) (lf 98531217821732469624815622) (lf 16175177961) (lf 14362001432)) (node (lf 56628003282983) (lf 936862535504150670) (lf 14020102025498824769596) (lf 131953610063926)) (node (lf 12953395345) (lf 118211661586583) (lf 3473719) (lf 12953395345))) (node (node (lf 5301985295) (lf 1548349) (lf 127558852591782) (lf 3482023)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 134706483716275) (lf 15369207836)) (node (lf 3825541159) (lf 132505178595533) (lf 1056881) (lf 15435874371)) (node (lf 133602945179827) (lf 5973286937) (lf 3473729) (lf 133602945179827)))) (node (node (node (lf 1543626759) (lf 31339772796967) (lf 8389369941) (lf 3359063)) (node (lf 10134659219) (lf 1441222253865304120) (lf 9150666052578913616040) (lf 3383707)) (node (lf 4362346525) (lf 5436448843) (lf 139104933028021) (lf 15436374118)) (node (lf 7315365933) (lf 133055135768722) (lf 3162391) (lf 15435874405))) (node (node (lf 5033287691) (lf 1515577) (lf 1585337443484827680) (lf 3473761)) (node (lf 1677910023) (lf 1745101) (lf 139104396091597) (lf 131951059927056)) (node (lf 10773348927599370633250) (lf 15906611405) (lf 136905641107641) (lf 126455514972206)) (node (lf 12953444525) (lf 9003002018649834406036) (lf 3162407) (lf 138554572243056))) (node (node (lf 112710479126669) (lf 106115288719529) (lf 57731273482279) (lf 3391851)) (node (lf 117659959222406) (lf 127008023060679) (lf 1990771) (lf 16107044888)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 16980549821) (lf 12885450816)) (node (lf 864786797510852752) (lf 972895731106496662) (lf 3359035) (lf 864786797510852752))) (node (node (lf 113809185431687) (lf 8389140541) (lf 62129454243913) (lf 3424627)) (node (lf 19193397262) (lf 14027399367) (lf 16309182643) (lf 136349911810076)) (node (lf 12416524455) (lf 132505178595473) (lf 3187075) (lf 16912449603)) (node (lf 1482805) (lf 136903762043081) (lf 3178821) (lf 1482805)))) (node (node (node (lf 4765048839) (lf 1396146674501828630) (lf 139103053717661) (lf 3490135)) (node (lf 10403111059) (lf 12953559225) (lf 199018853187626) (lf 3506559)) (node (lf 106113677893777) (lf 6241787981) (lf 9298276040562678857908) (lf 16241680498)) (node (lf 1417357) (lf 7852433491) (lf 3359007) (lf 16241279077))) (node (node (lf 11476770955) (lf 66524816023607) (lf 126459139874978) (lf 3309923)) (node (lf 3691175955) (lf 1630279) (lf 1135037413527748780) (lf 10469212184)) (node (lf 1482921) (lf 44535523139599) (lf 136905573990584) (lf 138550143057966)) (node (lf 11745435793) (lf 47834326425623) (lf 3457327) (lf 11745435793))) (node (node (lf 1140973579) (lf 136902151184553) (lf 1612345848116068390) (lf 3539307)) (node (lf 10470252682) (lf 127007486173319) (lf 1666395641519816786) (lf 10469269532)) (node (lf 100616656707719) (lf 5436465169) (lf 3129472) (lf 15369502784)) (node (lf 1466419) (lf 5973401685) (lf 3506491) (lf 1466419))) (node (node (lf 783705509597364358) (lf 68723839311925) (lf 66528037642281) (lf 3342709)) (node (lf 2214830105) (lf 15638077641) (lf 68727597867123) (lf 12214255651)) (node (lf 15637881001) (lf 1080978823225868432) (lf 3293443) (lf 126457662455886)) (node (lf 7852204085) (lf 136354006204616) (lf 3293509) (lf 7852204085))))) (node (node (node (node (lf 1204359) (lf 16443154611) (lf 23220338762) (lf 3440975)) (node (lf 10805715087) (lf 139101174472877) (lf 132506789404841) (lf 3539321)) (node (lf 270361) (lf 647243) (lf 112434528969722038816768052) (lf 13825761358)) (node (lf 352267) (lf 5839151123) (lf 3514795) (lf 14362124374))) (node (node (lf 11208417415) (lf 101717107859607) (lf 8657805393) (lf 3440987)) (node (lf 14161436819) (lf 614467) (lf 7584194637) (lf 95667175669776)) (node (lf 417827) (lf 14027432139) (lf 66527500640313) (lf 100067235512366)) (node (lf 166029410254862) (lf 14832804051) (lf 3522847) (lf 16913309820))) (node (node (lf 13624369291) (lf 35737953443865) (lf 893029) (lf 3506535)) (node (lf 5838921751) (lf 56630687883271) (lf 1657395039200706640) (lf 12885426200)) (node (lf 1026919682631073954) (lf 1504245711217672206) (lf 2072701) (lf 12214640694)) (node (lf 12953428113) (lf 119311441748167) (lf 3359031) (lf 12953428113))) (node (node (lf 5301723147) (lf 21072674866) (lf 127558852821190) (lf 3285391)) (node (lf 8117288054694580748428) (lf 1646665) (lf 16443662547) (lf 113260167282716)) (node (lf 6715398561535624495238) (lf 5436416017) (lf 8658034801) (lf 138551351017536)) (node (lf 7717937171) (lf 8120901717) (lf 3350935) (lf 7717937171)))) (node (node (node (lf 1335443) (lf 16443220149) (lf 1024093) (lf 3244369)) (node (lf 3422740499) (lf 1135012671898681516) (lf 136905372803241) (lf 3391869)) (node (lf 35736342732825) (lf 113813212455051) (lf 136905641320661) (lf 1335397)) (node (lf 1417261) (lf 118211795902611) (lf 3162383) (lf 133055269191766))) (node (node (lf 2885787659) (lf 828762948696850582) (lf 1585317652275527712) (lf 3375457)) (node (lf 116560313360530) (lf 1679561) (lf 68727060930637) (lf 117657408552976)) (node (lf 1466531) (lf 14832771277) (lf 13872528070709319761976) (lf 117659421818926)) (node (lf 11745452175) (lf 14564368533) (lf 3260709) (lf 138553901154406))) (node (node (lf 9887797121271134789642) (lf 94300641405253634983526424) (lf 1941733) (lf 3309929)) (node (lf 100065692762246) (lf 118211393167559) (lf 16175177937) (lf 827416)) (node (lf 56628540153895) (lf 114363102478478) (lf 14020102025498287898684) (lf 133053121708086)) (node (lf 16174817449) (lf 118761685926086) (lf 3506487) (lf 16174817449))) (node (node (lf 81605370723237347941498886) (lf 4362575925) (lf 127008761233574) (lf 3506545)) (node (lf 8117414157133615890572) (lf 5973352521) (lf 134706483585203) (lf 126454307012636)) (node (lf 7046766631) (lf 114912858316945) (lf 8657969217) (lf 16107044931)) (node (lf 133602945163411) (lf 8120901657) (lf 3506497) (lf 133602945163411)))) (node (node (node (lf 2617368583) (lf 31339772796951) (lf 6241820701) (lf 3408215)) (node (lf 10403094675) (lf 11806492703664571351072) (lf 7315677259) (lf 3408255)) (node (lf 2214797329) (lf 6241755211) (lf 136905641074869) (lf 16107044899)) (node (lf 7315234829) (lf 1744981) (lf 3211543) (lf 15436914790))) (node (node (lf 5033517067) (lf 35737953558581) (lf 1859683) (lf 3490145)) (node (lf 3691192343) (lf 1876173) (lf 139104396091565) (lf 133050571571216)) (node (lf 1384611) (lf 15906480269) (lf 136904835801273) (lf 131953073193006)) (node (lf 11745468561) (lf 1761367) (lf 3359023) (lf 136355683172466))) (node (node (lf 112711552966797) (lf 136902151184567) (lf 56631493189671) (lf 3441003)) (node (lf 48932092846103) (lf 118210990497927) (lf 64329148555347) (lf 16241279000)) (node (lf 88859811120682653817520134) (lf 5436465229) (lf 16980484317) (lf 113262583201856)) (node (lf 1080969475363537064) (lf 118761685827734) (lf 3391803) (lf 1080969475363537064))) (node (node (lf 113811198713999) (lf 8389107765) (lf 62129454243881) (lf 3178869)) (node (lf 157232310435854) (lf 14564270279) (lf 133605898215603) (lf 138548935098396)) (node (lf 15637749927) (lf 132505178579089) (lf 3195139) (lf 117661569302606)) (node (lf 4094074931) (lf 119311374647496) (lf 3195205) (lf 4094074931)))) (node (node (node (lf 10134560903) (lf 1396146674501730326) (lf 139103053652125) (lf 3539287)) (node (lf 12013723795) (lf 12953559201) (lf 199018852991018) (lf 3539327)) (node (lf 10805805200) (lf 7315529805) (lf 2039929) (lf 16643981347)) (node (lf 1941677) (lf 6241853525) (lf 3408159) (lf 16242221170))) (node (node (lf 13624254603) (lf 31339772715033) (lf 133056209641634) (lf 3342691)) (node (lf 5838659603) (lf 56630151028807) (lf 1974385) (lf 286744)) (node (lf 1876137) (lf 43435743043599) (lf 136904768684216) (lf 105565330604086)) (node (lf 16174669993) (lf 1540279456911474758) (lf 3506479) (lf 16174669993))) (node (node (lf 3154255887) (lf 864792845495992488) (lf 1612345298024710182) (lf 3178861)) (node (lf 10403070090) (lf 127008023044231) (lf 1666395641519816754) (lf 10940022812)) (node (lf 127005875314855) (lf 62127843434513) (lf 8658067577) (lf 126456722931776)) (node (lf 3691421747) (lf 5973401673) (lf 3522875) (lf 3691421747))) (node (node (lf 927820697673220230) (lf 95509714830349899516968988) (lf 108807456308923179341512744) (lf 3252619)) (node (lf 2214830097) (lf 15638143177) (lf 66528306159701) (lf 12215148598)) (node (lf 1400875) (lf 1728595) (lf 3326211) (lf 131955220676686)) (node (lf 7852236853) (lf 6241804363) (lf 3342661) (lf 7852236853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e0c3dec35b0681 0xaac22c47bf8f66 0x4a422d47c1854a 0xbec15d47c38246) (w 0xd4c17a834e8f8b 0x116415e83ce8f8f 0x1f2e02f81a68f93 0x17a42cec6950b39)) (q (w 0x190c34285ba8f9b 0x1f461f786d28f9f 0x1b523e9c6950bd1 0x3ca3eac7b307de) (w 0x16242f847d7821a 0x1eb23ecc29b0be3 0x161c2f747d18fa2 0x1a0a3edc5a50536))) (q (q (w 0xbec1fe47dd8d0a 0x16de34a85b68fbf 0x10d434186850c65 0x43421a46838a5a) (w 0x1f8e23985288fc3 0x3dc3f2c59d0c5d 0x162c349855c8fcf 0x1fa634a862e8b17)) (q (w 0x18bc3f5c6950d25 0x1fbe21a87ed8aba 0x1aca2eac6950ba9 0x19123f8c7a906d2) (w 0x1fd622f87f38b0a 0x15743f5c7eb0d01 0x1b323fcc7e30fef 0x8d411647fb87de)))) (q (q (q (w 0x1ffe0bb84948ffb 0x1f12400c02106a1 0x20161a88803864e 0x1a4c403c6950cd1) (w 0x202e2ae84c91013 0xaea406c2af0621 0x169a1b7c36f06e6 0x203e07a85a78b12)) (q (w 0x164a408c55d0d3e 0x5440d245938c72 0x20562db86689027 0x157240bc4110de1) (w 0x16942c388198d3a 0x16f433685a29037 0x207e13986f0903b 0x8b2410c2bd06a1))) (q (q (w 0x43407a48238162 0x20164028352904b 0x1322413c185034d 0xa6c21a88298a4e) (w 0x20ae2f4862f0cd2 0x7a42d486890b85 0x118c24945c3826a 0xc3c1a5482d85f2)) (q (w 0x20c613a8294905f 0x152a28ec20d0a39 0x20ce2af850504ee 0xf5a23ec47d0989) (w 0x3d241ac2f505f6 0x2dc07b4837903a 0x8040f84839820e 0x20ee2ea85e883e3))))) (q (q (q (q (w 0x11a241ec3a51005 0x1d7c241883f82c6 0x1d943b087290e7e 0x210e31c86369083) (w 0x211e21988458bde 0x182a304c66d0c11 0x21262df860b8c72 0x10ca2c1c5830b95)) (q (w 0x1a442f545cb8fca 0x1a54311484b8d1e 0x1772426c62f0c47 0x1a442eb484f8b0e) (w 0x18a2429c59f10a3 0x188c346484f909e 0x215e423829890ab 0x4242cc7250021))) (q (q (w 0x16042ff47038e06 0xd2a42dc5b3055a 0x1a642ae485d85b2 0x217e2c285bc8d33) (w 0x36e06e800b01b5 0x37615d87110021 0x168430cc6850c31 0x1a5430a47118786)) (q (w 0x21862c185a08c2b 0x1a6a37fc6ff0021 0x15742de88638cda 0x1702433c1a910cb) (w 0x186430345c18b12 0x21a60b182328c0f 0x1692435c6910d1d 0x1a2c2d545878b0e)))) (q (q (q (w 0x51a2d2c1350ba6 0x1c9439e886d836a 0x6ec39e486f8f4e 0x1c2c0a3486f90de) (w 0x17d4156470b8f12 0x1e9c392814690e3 0x4d42c085b28e4b 0x16ce286853c8b03)) (q (w 0xa623d3c1bb10d9 0x4bc1194845908a 0x1a54302486d8256 0x189243ac62f10e7) (w 0x21e630b88778d22 0x21ee3d784830f69 0x168a43ec50d0a71 0x22061a2887f8c12))) (q (q (w 0x220e2b885690ec9 0x8aa442c5690ea1 0x3da443c12b025e 0x3da440c77f1102) (w 0x16f62de85850b46 0xd441a5804300f9 0x222e101822a9113 0x1e9a446c71101ed)) (q (w 0x1e9e44381631116 0x6ca443c16308d9 0xb94024888b82c6 0x223e03c8351069e) (w 0x1bda448c3850f55 0x1a4a449c27504e6 0x1f4e2ae82990fa6 0x1bca44ac2730ddd)))))) (q (q (q (q (q (w 0x11cc22e489784e6 0x1f6e3ed80f69133 0x93e3d085a5049d 0x422d2c6fb0021) (w 0x1c1c00846fb90da 0x21b62b487ac8e0f 0x3b22dec5bd0351 0x5a244dc41f051a)) (q (w 0x18e434e41698256 0x227640d80f68d3b 0x227e2b685690f65 0x228622684510a75) (w 0xd4c17d832706f9 0x161433548a386a2 0xac415a837c914b 0x194e34a8652914f))) (q (q (w 0x9a2454c2dd06a1 0x22b613d88ab830a 0x19d2457c8150989 0xc9c18848b18d0a) (w 0x752459c35106a6 0x1a442e448b582f2 0x22e6340852e916f 0xa5a45dc44f0979)) (q (w 0x20ec13348bd8bd2 0x46436648bf852e 0x230e34485729183 0x231609a80030b52) (w 0xa463c6910ce5 0xb922b9c5750ae6 0xa41a8457585ea 0xd4c2ba834e9193)))) (q (q (q (w 0x6360cc818c8aeb 0x1b622dcc6910b71 0x9a2465c23b047a 0x61439d483b9076) (w 0xf4615e83d0919b 0x177a467c3710575 0x175434645898b12 0x23462c285cc8bbf)) (q (w 0x181245cc4731171 0x16142f64605900e 0x148426e45858cd6 0x19ae45781a68bdb) (w 0x19ca403c3ad0a31 0x19b432c45b98b72 0x19b646886448cb3 0x1952339c1e504cd))) (q (q (w 0x17262e486558d22 0x12ea457c37106a1 0x10e425048d1899e 0x19d4342865691a7) (w 0x20540d346758942 0x18463448610902b 0x12942a748d58bea 0x2366120876491af)) (q (w 0xf641e982f705c5 0x2376011835091b7 0x190a46fc4a5098d 0x5d411646438d0a) (w 0xb641a9468582d2 0x238e13d86e491c3 0x2396013802b07b1 0xf4c473c3ab0575))))) (q (q (q (q (w 0xf4a474c32f106a 0x20f41eb48eb85ee 0x134c0bd8492907b 0x23be16d83d891db) (w 0x8ca45bc8b70c49 0x83428d48f183ba 0x1d7a479c5390a7e 0x11c429f48f58872)) (q (w 0x14f40be849091ef 0x196424f48f98a72 0x1a163428232893f 0x17d2360c6c10021) (w 0x17d615680031186 0x230e0ef81e31189 0x14ea09bc1370021 0x216c09a48fb88e2))) (q (q (w 0x23f60cd82a290b7 0x1d9a21ec44b0879 0xb8247fc5630ae2 0x2114218490185ee) (w 0x240e1b48434908b 0x14f2482c6390cdd 0xf62483c53902fa 0x17c35448eb91d6)) (q (w 0x1f9421849098e4e 0x3ca486c0f31217 0x1a442cf490f8172 0x15743f5852c9223) (w 0x10c2489c4fd0fd7 0x21dc34b49158fda 0x24662ae8401122f 0x87248dc563081e)))) (q (q (q (w 0xe140f28403116e 0xc0c18485f4916f 0xbf417a846c8607 0x214e42982688613) (w 0x14a225ec3350979 0x2444312491d89f6 0x244620280f30c4b 0xe061c383810be9)) (q (w 0x101248fc24b0535 0x67c25e4921860e 0x1f9421a44bd89a6 0xd74492c0f51247) (w 0xb641ec492780c2 0x24ae20784049253 0x2222496c1730365 0xd3a497c3510046))) (q (q (w 0x10c2498c0470082 0x18da499c403109a 0xd942614637920a 0x41c361490588ea) (w 0x2186430821c926b 0x74c394493781e6 0x248e49180f29273 0x3ca49dc35b0985)) (q (w 0x11a2388c0c70e22 0x10d249ec15f090e 0x206c079493f86b2 0x250e1f784309283) (w 0x5a24a2c4091229 0x1a7430e494782e6 0x25261e1869d8aba 0x24524a5c6970ab9))))))) (q (q (q (q (q (q (w 0x2e4361494d881e 0x25461f786c2929f 0x1a3e34786910d2d 0x254e2a486978aba) (w 0x1b0a2ffc5ff0559 0x255e39489558232 0x11642ae88630c89 0x171a322c73708e6)) (q (w 0x212c2a745c78fd2 0x18bc1aa84329097 0x132c29c4863869e 0x1a4c3f4842c8997) (w 0x25661f186c28fd3 0x252230ec6390c39 0x1a3c2a7495b818e 0x162434f468f8aba))) (q (q (w 0x17424aec55d04d6 0x87434f85d18be6 0x2ec120895f8aba 0xf3c01483d292c3) (w 0xd3c012834a92c7 0x259e4ac872e92cb 0x15724b4c02106a5 0x1744110469b8d36)) (q (w 0x258c17183ce92d7 0xd2c4b282e492c7 0xac014823092db 0x25c612c853e92df) (w 0x5a24b9c35b098d 0x25d6115822d004e 0x10ca4bbc64308b1 0x31c0794979909a)))) (q (q (q (w 0x2026404855c92f7 0x19ea4bec24b0d85 0xab428485fd0c5a 0x2606239845892ff) (w 0x8aa4c1c1790461 0x5d429f498584aa 0x11a24c3c48b08d2 0x262e245898982be)) (q (w 0xb822fcc5f90559 0x263623384690056 0x11ba4c7c2dd08dd 0x252a3ffc4670ffe) (w 0x9a42ebc5d70d22 0x264624185388d23 0x10ca4c9c62f0865 0x1a543178995926a))) (q (q (w 0x103c349c55d0d26 0x265e2a1873c8d2b 0xf3a4ccc1770921 0xff41e9499b87fa) (w 0x17f62fe82ac933b 0x116422f816f0901 0x1fa63f4855c933f 0xab24d0c9351229)) (q (w 0x18e431448d591aa 0x18e63fc87368c53 0x1cd2322c6450e69 0x25f439446398c72) (w 0x175e2eb826692fb 0x100a4d1c7ed0865 0xf3a48bc55d122e 0x120c26949a585b2))))) (q (q (q (q (w 0x26a6030889c934f 0xd124d5c06101e9 0x95c29e49ad857a 0x10f6098843c935f) (w 0x59a0f9c12f03e5 0x114428c41678256 0x146e228851a8a33 0x62a21fc131087d)) (q (w 0x4ac0b5418b825a 0x20b6226882c82d7 0x12ea28ec4510a39 0x113424844bb889e) (w 0x125622684948923 0x7c2249c44d0925 0x114440341f1825e 0x636096818c900f))) (q (q (w 0x11fa3f1c5670fc5 0x1124284447f888a 0x1f862b887e08a13 0x1202166c2a50599) (w 0x11242854481888a 0x141e22485068a17 0x5520f4c12703d1 0x111c25941558246)) (q (w 0xe2e154838a8967 0xb2a0abc12302ad 0xa9416442cb854a 0x10ee094843a8593) (w 0x234244dc0571135 0x159c23e48d1889e 0x240e2b6890288fb 0x1e9a2e1c1270b85)))) (q (q (q (w 0x1c7c12747a7853a 0xc0e1538302849f 0xe02422c5711089 0x15ac41543818552) (w 0x26c608180f29057 0xa2bec57d0005 0x15dc001457f8afe 0x15e62bc80028aef)) (q (w 0x4d2001c57b0005 0x16ac09a457b8b52 0x16ae2d681348b53 0x4d22d6c5af0269) (w 0x17dc15641358b62 0xab62fd82ac8b5f 0x166a2aec69f0ab9 0x1a24300459b8be6))) (q (q (w 0x163e344858e8b63 0x16d22cac6890b29 0x1a2c2bb45b58d12 0x16a634585a88aef) (w 0x15e22d7c68b0b5d 0x19fc2d545798cfe 0x17ce33f85f88b57 0x16b2001c6670005)) (q (w 0x199c15645ad8cce 0x15f6316857c855b 0x15fa2fbc62d0bf9 0x4ac008457f8bce) (w 0x4ee09d80108257 0x42098c1310021 0x4bc008412d825a 0x4e609c8010825f)))))) (q (q (q (q (q (w 0x422f3c70f0021 0x1c7400845f98e2a 0x17f638c80108bf7 0x42300c6df0021) (w 0x1a94008462d8e42 0x2600481468023 0x51a006c00d028d 0xaac21d400f801e)) (q (w 0x112c21f41478886 0x10ee0bb882c8557 0x20c221fc33111a1 0x1444746678aca) (w 0x1a2608589268cff 0xd2a345c5631299 0x21dc203469f857a 0x22ea36fc94b0d4b))) (q (q (w 0x1c56476870f833e 0x1c660068009025d 0x1ca238ec3071231 0x11ec42d47218546) (w 0x284342482d88f2 0x162c2f44831800e 0x22ee40484c6911f 0x14ba468c3c90459)) (q (w 0x12d4476491992fa 0x253643f80f4924f 0x10c18849b3868e 0x26de1a8834b136b) (w 0x1a6a387c70f09a5 0x2fc2bf49b98cb2 0x1cdc252868e9377 0x26f640484c28d1f)))) (q (q (q (w 0xa6a4dfc4131241 0x212c14c49c1911e 0xe4e05083929097 0x3400780090b49) (w 0x271602d80f49387 0x1ff24e3c4830979 0x129445d47fd83ba 0x7560cd81d49177)) (q (w 0xf624e4c1730455 0xe2418149cb85be 0x273e15e8340939b 0x270a34bc6970a99) (w 0x2746399825b04ba 0xd42447c88f052d 0x274e021800505ca 0x131a4eac4d90a99))) (q (q (w 0x79449b49d78946 0x276e058894093b3 0xdfc1ff89cf079d 0x277e05883d693bb) (w 0x131a4f0c0bb0781 0x13ec26e49e38cd2 0x279e326847e93cb 0xefc24d86590c35)) (q (w 0xe1418382c30872 0x27ae02185a493d3 0x20861e1805b1041 0x12be25884af10b5) (w 0x1a0429785230991 0x12c634085290cd2 0xf4a4f6c4a50985 0x9d43e949ef86fe))))) (q (q (q (q (w 0xa6c2c284c893e3 0x27ce12b853e8b0b 0x189a418c0a71061 0x25c05746279162) (w 0xf6204bc0ef01d6 0x11c426949f5804a 0x126c0c984b293ef 0x270a4fdc4a113f3)) (q (w 0x45442249c38e66 0x235646a838a93fb 0x1ef4166c0190599 0x1fa24ffc35b0686) (w 0x5c423f47e986b6 0x135c500c7eb0a52 0x27ec34c87dd0872 0x16bc2f9864d0cc2))) (q (q (w 0x1954183871d0706 0x11c448c46619296 0xd7426986a703a6 0x74c4ab491986aa) (w 0x10c44abc35d0d4e 0x10e424d4a03885a 0xaea502c4a3060e 0xff220ec41d083e)) (q (w 0x16043324a07856a 0xe0c1c485f49413 0x12842538187080e 0x11cc21c82bf0986) (w 0xaf400c87ff0e6a 0x1cdc1ad87bd0686 0x1be439587310e66 0x2482505c3070e76)))) (q (q (q (w 0x11a2506c94b10ee 0x270c2438a0f82e6 0x101a508c3b50156 0x1b845088a1386fe) (w 0xaec39a8a0d0822 0x155c25a84b7140a 0x282c18387330aa2 0x2064305869b114a)) (q (w 0xaac4a588770caa 0x280a502c5430e72 0x280e40c884312a2 0xc1c21189dd080d) (w 0xaf448c834093bb 0x255414b4919879e 0x9b4144872912fa 0x2774509891892ab))) (q (q (w 0x21dc34c87dd060e 0x280c40c860b1296 0x25f61c284069233 0x281448c49dd8e5e) (w 0x182c34d88a51416 0x277415586551032 0xc1c39d894b10ee 0x1c8248cc5430e72)) (q (w 0x135c3f582350496 0x156424d86c3080e 0x252c32a88770946 0x135e1ed85430e72) (w 0x10b41ac83570cc1 0x1c8608c82968cc3 0xff41d689550ab5 0x198420484110dc2)))))))) (q (q (q (q (q (q (q (w 0x12fc48c83db09ae 0x182c42188a51416 0x1a6c2f888770caa 0xc1c2ae894b1032) (w 0x1cf42a187390556 0x135e39d872b0e62 0x103c27e84a50a91 0x1fa2330c94b10d6)) (q (w 0x135a48cc73b12a2 0x10d226bc73b0cc2 0xf3a330c0fb12a2 0x277615e895586fe) (w 0xe242034a038802 0x27fc23984c8940b 0x25f434d88a506b6 0x102c2d78603060e))) (q (q (w 0x135c1738919081a 0x182c31488430cc2 0x1cac398835b1032 0x2841ca44d78e76) (w 0x1cea330c3d7079e 0x74c35349ff92a2 0x282e08c81170e52 0xd74353891f1271)) (q (w 0x210c3618a0b086a 0x119a49cc73b1032 0x17c449c4a118556 0x27fc26b87370aba) (w 0x24e616a846689af 0x284e17c82f509a5 0xb361a182cd0681 0x285648a8a0b0d85)))) (q (q (q (w 0x245442189570859 0x246439b89ff1032 0x14bc0fe85089233 0x103c4cb49578a52) (w 0x135e26b87391232 0x246618e83170681 0xd0401a80150afd 0x19345004997868a)) (q (w 0xcb40454a178b5e 0xcb625289e28117 0xff24e5c0cd1395 0xaf41eb49e385ee) (w 0xc8418b849a9433 0x1fa450a8736862f 0x11bc17c8468942b 0x27de4fb84589437))) (q (q (w 0xf5a4fec27313f9 0xabc50342df85be 0x28762e580f2940f 0xefa50fc0c50605) (w 0x92414a4a218586 0x15342828503095e 0xb5433042958a9e 0x9d414b44af8562)) (q (w 0x14162c0867c8a07 0x1382511c4fb0a75 0xac0b34a2583ce 0x7ca513c46908ce) (w 0x28a611982310402 0x28ae11a83db0a79 0xaea516c2350535 0x119a517c3f507e6))))) (q (q (q (q (w 0x122449c4a318912 0x119c17b898c9273 0x28d62f88a2c9467 0x1f1251bc0b91245) (w 0xa623e2c3ab065e 0x94c29d4a3984ea 0xe6c2ff4a3b8a2a 0x28fe1ed89a0947b)) (q (w 0x1372520c027019d 0x119a521c6991162 0x94c29e4a4588e2 0x29264c389c2948f) (w 0x146a525c48b12e1 0x101a526c491027a 0x18a44954a4f8602 0x294639e83071032))) (q (q (w 0x294e145828d1385 0x294c2ad85130cc1 0x1044370897d0e5e 0x295615e87390812) (w 0x1ef426184a3080a 0x120c245873706b6 0x11c4528830709ae 0x18a4305858b0cd2)) (q (w 0xe242bf4a579032 0x102c2ff8407030e 0x1be43958731081a 0x255438e4a598942) (w 0xb1415f872f14b2 0x10e422c82bd0586 0x190c32a8a570e6a 0x206434c894b0c52)))) (q (q (q (w 0x295e23883070e72 0x1cda524c4b71491 0x25ce2518a4912e6 0x134c2338355139d) (w 0x29540ba846a939f 0x273c39b87bd057a 0x14e429f851512e6 0x1b0c390872888d7)) (q (w 0x98c0f2872704ae 0x14fc27d823509be 0x1cd421c84a10a72 0x18a4458865508d6) (w 0x252c2f486690c16 0x1ce42c588190d32 0x135c52883070556 0x273c39b446b94ae))) (q (q (w 0x11ae2358a0c92e7 0x1a2a4e6c3831399 0x1fa439b86c31416 0x273e207846b07b6) (w 0x8c2505c0b101e5 0x1012524c3d908c6 0x294c2ad484d909a 0x104425186e114ab)) (q (w 0xd6c3f484c30812 0x122c2c587370cd2 0xf6c23885310906 0x135c4e7873d08d6) (w 0x1ef425c897294af 0x119c4c582bd1386 0x135c3998a2f1476 0x295c4e7873d08d6)))))) (q (q (q (q (q (w 0x28ca26bc8190c16 0xaac52b846b0676 0x11a40b98a268f7b 0xaac3de84d712e7) (w 0x288226bc30714ae 0xf6c50a47bd870a 0xafc52c446b88d6 0x273e21c8307058a)) (q (w 0x117c1ac801714b1 0x11ac4e78341068e 0x190c32a83070872 0x1a644a5860b0c52) (w 0x1ce426b87351032 0x135e34e87bc88d7 0x3ca34ec511148d 0xad41fb49cf816e))) (q (q (w 0x41c3454a15855e 0xd6c4f64a218d86 0x11ac2a18a5093db 0x291e00280ce88d7) (w 0x124234fc3010d3d 0xb642334a5182f6 0xd2c17b896c94af 0x29761c2891694b7)) (q (w 0x1cd452fc43908b1 0xd2c42e8a61857a 0x269453083ce94c7 0x27141a74a6186fe) (w 0x299e235872d14cb 0x1a52534c3011255 0x161c5348a670856 0x10ae51088190c52)))) (q (q (q (w 0x1a5616d880107ad 0x23e2215c42b0e79 0x298420048018a26 0x1602200ca630602) (w 0x9642ff89c3031e 0x79439b872708ea 0x1cc42a884d303c2 0x145423886f90e56)) (q (w 0xaec0b783830626 0xb3c22f84dd09be 0x1cd43308439057a 0x14fc52b84fb0a26) (w 0xaac20084710a72 0x10ac235872d0e66 0x22c432188190c52 0x20020b7c7390d32))) (q (q (w 0xd5434944018562 0x142a0b7ca3f02de 0x10ae26e84e303f2 0x5bc3978a5d0e71) (w 0x1a4e1f189e082df 0x217434a89eb06a1 0x18dc263480185b2 0xefc00d82ca93c3)) (q (w 0x2841eb42cb8782 0x20064d282d91002 0x27ae15882cf0cc1 0x24a2510c6950b49) (w 0x25444d04a3f8196 0x4d425484c494c3 0x14bc22d85f702da 0xd941b084ff0a02))))) (q (q (q (q (w 0x1cc439b863908e6 0x19a421c86f90e56 0x1a64321858b0d02 0x16bc30146398e6a) (w 0xa1c14189c28c07 0x11ec0a7845a94cf 0x5bc530873a829f 0x29a6180834e82df)) (q (w 0xa8a535c11d0545 0x19ec2834a6d84ae 0xca447345078bee 0x20041aa899491cf) (w 0x1cb41ed87ed12ce 0x169c079480188d6 0xe841828506932b 0x18a44828549080a))) (q (q (w 0x206413b86690d1a 0x1cc4252868f0b16 0x1cf439b84d50e56 0x141a182c8010e6a) (w 0xf4a347c1ff0742 0x29be1c888018196 0x15262a7868f0a91 0x150c0b783051341)) (q (w 0xc164d0895102de 0x2174347c32b09a5 0x29924a8c36d0906 0xdb44674a71861e) (w 0x26942758a56919f 0x13e2275c4831322 0x143c1e9853d044a 0x29c45104a73871a)))) (q (q (q (w 0x12343874a2186da 0x9aa538c2bb06e2 0x23542a480930932 0x1014219839905de) (w 0x21dc435862f0806 0x3d42cf859d10a2 0x16c03986a70216 0x29c41878313069e)) (q (w 0x1ccc5378a730b4a 0xedc26a872b0e62 0x1cf439d84eb087a 0x11ac39683db0d2a) (w 0xe4424b87c88933 0x134c2388a211256 0x10cc17785490946 0x18bc26a872b0e62))) (q (q (w 0x18a42c3858b0d1a 0x1cd434c86431032 0x1cb439d83db09d6 0x152649a831308d6) (w 0x14f427c809f03e1 0xe3428781f187a6 0x1ccc24c854914e2 0xf6c275843d0e7a)) (q (w 0x1266235872d0e76 0xe342878a7303e1 0x10f424c836d14e2 0x11ac396873309d6) (w 0x26844b383db0e76 0x5bc2a1830502de 0x21744da835082df 0xb3c4db41f185b2))))))) (q (q (q (q (q (q (w 0x1266347870e860b 0x1c3a275c30106a5 0xdc415789b705f2 0x5be530816e8a93) (w 0x19ea2d2c7f70a5d 0x18dc21a47c98bee 0x120c52b47f78986 0x259e16e83529257)) (q (w 0x285a495c92b13fd 0x1a0421a852905e2 0x103c39e42f18c5e 0x5944c749a182de) (w 0x59416e846c931f 0x285e4e28350936b 0x18bc2c3843506aa 0x11ac396858b1032))) (q (q (w 0x29861d283949443 0x11ac39682d91441 0xf5c05089a49443 0x28843974a7185b2) (w 0x116c00e84589443 0xffc24d8a590982 0x151c21c86390856 0x195440c86290e6a)) (q (w 0x1a64321894b118e 0x1cdc1b285f70cf6 0x1034205872b0e62 0x162c317843502de) (w 0x742bf46399342 0x116c22c86650712 0x11c42598407030e 0x126c25084d30326)))) (q (q (q (w 0xd2c4db8301096a 0x10342a386f90e56 0x2992539c439097e 0x128c24d8a758602) (w 0xaf422c847109a6 0x190c21a835514e6 0x18bc2c386290caa 0x162c40c894b0d32)) (q (w 0x288439a86390872 0x1cb40b789a10e72 0x89c29e463988d6 0x1ffc0bb802702ce) (w 0x24ac33083d70752 0x2694257846f08ce 0x24ae1ed873305b2 0x13741bf8a0b07a5))) (q (q (w 0x1cec238853909f6 0x10e41ed864508b2 0x252c46388190b0e 0x191639a86990c86) (w 0x116c23989550855 0x16c433d82c9003a 0xaf417588710bee 0x1cac39887370c8a)) (q (w 0x102c20689a10a8e 0xf6c235872f02de 0x190c4a588c70872 0x2952322c7350d32) (w 0x27fc28989070996 0x29cc1b683710576 0x104437084090e66 0xffc4fd495587b6))))) (q (q (q (q (w 0x198c4cf852109ba 0x116417985f70c9e 0x191425f8955057a 0x18a432a88c70c86) (w 0x10e440c894b0d32 0x18e4155892b0e6a 0x1cb439587310e5e 0x10344d0854708d6)) (q (w 0x14860b787390816 0x18e623382ff0ffd 0xd9443885b10595 0x2064317861d086a) (w 0x1cac39887370b16 0x28ec0b3464588d6 0x134c0b9819f1386 0x1864319843506aa))) (q (q (w 0x11a415e82dd077e 0x101a319c48308ce 0x156c27d82f10c46 0x121c25a830114a6) (w 0x1cc423389b70696 0x12fc22982ab0e56 0x29d420342f18e76 0x187c30b85a710ee)) (q (w 0x102417882bd077e 0x191431984110dc2 0x5bc206840b08a6 0x148439c83850556) (w 0xbc6235872d1342 0x18bc30a894f0781 0xe141788355086a 0x15fa178c7390a42)))) (q (q (q (w 0x23c2ff8a59061a 0xefc271801b0582 0x18a432a88c70782 0x10e440c894b0c3a) (w 0x1cac39882f10e6a 0x5bc205840d0df2 0x256439c8521070a 0xb44518416f8a42)) (q (w 0xbc60b9816685a3 0x1322235c7c90855 0xda448184878c6e 0x26842a1816e8a43) (w 0xe141e0416f926a 0x185e1c283be8c2b 0x9a2319c58b1171 0x7741154645909e))) (q (q (w 0xabc17b89b68dc3 0x14dc53382a28df3 0xa8a427c4d302f6 0x213c25b855913a2) (w 0xa7c298855a909f 0x133429d429f89a6 0x154425b89d11173 0x1024426842e9257)) (q (w 0xf6c42780fb053e 0x1cec2b1873d1256 0x1cdc2b887290ad2 0x145429e484d8ada) (w 0xd7442689d1126b 0x7240e989c30d4e 0xc1c49584d302f6 0x15a439d85710e52)))))) (q (q (q (q (q (w 0x158c39e856d0e6e 0x270c28a8540909b 0x134c25b81cf13a2 0x270c28a855a8a83) (w 0x1f140e781c914ce 0x27424a7c92b0e66 0x253c268853f0392 0x15c4394872d109a)) (q (w 0x15b439b85690e76 0x21360b785630e7a 0xa7e495829f109d 0xcd615d833509a5) (w 0x137c15686790a15 0x10bc0f2838306ce 0x210c46387270806 0x191c32082310c52))) (q (q (w 0x296c53181690796 0xc4c19489650696 0x1cd415d81f50872 0x120c24689c30d4e) (w 0xa840e481d308e2 0x1ce426980fb02f6 0xeac2a1892b109e 0x1cc4399829f0812)) (q (w 0x1cec2b887290e56 0x1cdc2b1873d0ad2 0x1ca44a783db0ada 0x1cf42b4873b0ae2) (w 0xa7e2b687370ac6 0x7244e889351385 0x156a2a0c541091e 0x1a9e495890714ce)))) (q (q (q (w 0x874336c66d08b1 0x23a41e780b1057a 0x1cbc05d88b68e57 0x1c9c36181e50e56) (w 0x11c411a82570872 0x150c29c853d0e72 0x1a9c1d384090e66 0xaec28989910e6a)) (q (w 0xa7c2a0836d06e2 0x1ca439d87370e7a 0x15c42b4856d0ac6 0x5be426816f0e66) (w 0x14fa14fc48308cd 0x14c4269454184ba 0x14ec1d6851a8d4f 0xda44f089028e57))) (q (q (w 0x1cce107853a8e63 0x153a39ac4870869 0x284095473784f6 0xb6c1eb4739804e) (w 0x213612587508e7b 0x28e2427c9ad07ad 0x2012423c40f108e 0x23bc16d83d7074a)) (q (w 0x23a61f78914916f 0xd3a495c375069d 0x7f42a6494f80f2 0x12ca13ec27d052e) (w 0x10444fe4955863e 0x9bc121829692b3 0x3c00686fe9343 0x6c417849ad8e92))))) (q (q (q (q (w 0x244d642f18046 0x274608386c4935b 0xd4a4f0c0b90d89 0x5ac0d949fb80f2) (w 0x6340d949fd925a 0x223605c888c831b 0xe4a4ffc15b08d1 0x21e41df4393874a)) (q (w 0xac41fd4879880e 0x1f244ab43f987f2 0x1f263a489ac87f7 0x20624d6c2810545) (w 0x177c46b4a218ae2 0x27da2efc27b115a 0x1d41a849f78fe6 0x293447c4a3185b6))) (q (q (w 0x1ce41eb48f391e6 0xaac2374a4d879e 0x8760f2821c94a7 0x205646f81851029) (w 0xf5a41dc83b0531 0x295616d88ef14c2 0xd4252cc09f025d 0x12b42a5483d907a)) (q (w 0x298e0c888c4895b 0x6ca533c1630461 0x27f2539c12d0256 0xd441a782d90092) (w 0x29d6268853893fb 0x119c237817702cd 0x29de0c281a482cf 0xb6c47783a507ad)))) (q (q (q (w 0x29ee16c846e94f3 0x8b20b3c2d902cd 0x5a409e817503e6 0x5344624a7d9452) (w 0x106c2ef4a7f82a6 0x177e45087a28837 0xb2615286030591 0x1382301c32f06f9)) (q (w 0x17040d24a81918e 0x2a160f2821a9507 0x112c2268a570f2d 0x2a2627889a4950f) (w 0xb64470883d1251 0xe941e38804907b 0x15e42c6804c878f 0x29f40118a28809b))) (q (q (w 0x8c012846e9517 0x2a3e27e852a951b 0xc12548c3690f61 0x29a2182c2af106a) (w 0x524370483586aa 0x1624370c1a504ca 0xb4c4574a698b82 0x22be241846885a7)) (q (w 0x2a4e23481490349 0x9de0ef827704c9 0x2a560c284390939 0xc42478c14911e1) (w 0xbe41724a978652 0x2a6e17b82e49533 0x134a54ec43909bd 0x15bc3354a9f891a))))))))) (q (q (q (q (q (q (q (q (w 0x1b402f86ac8cd7 0x2a8e1af84c89543 0x1fde2b6835b0fed 0x219a552c06d1139) (w 0x42c355486782a2 0x24ee2b6893a954f 0x1d8a554c06d0ead 0x17ea555c6b70382)) (q (w 0x2ab63cf800d0012 0x2abe0dd81b50011 0x2ac60dd81b50e31 0x1c0a559c3a70729) (w 0x1d74004800d001e 0x2ade50d82e0956b 0x2ae63af82c30eb1 0x2aee1ae83690efd))) (q (q (w 0x2af620784110ded 0x2afe37a83ef0d79 0x160431fc63f028d 0x2b0e18383409583) (w 0x8ca562c3070685 0x5840d94ac782c2 0xad41ca899c9593 0x10e43a5499d855e)) (q (w 0xacc226898c9597 0xaac2344acd8896 0x14f417f8998959f 0x266429f4ad18a76) (w 0x2b4428d83ad0562 0x2b4e2b084c48a37 0x131256ac35b0865 0x181c1a04ad788e6)))) (q (q (q (w 0x22c42714341877e 0x156c104853a8c0f 0xde415d4ad98a2a 0x158425289bc86f3) (w 0x5f417f8494937b 0x61424e4adb8a6e 0x2b7e245846895bb 0x26da570c04701bd)) (q (w 0x2b8e4b682e50652 0x2b962b185690f75 0x104448787e5085d 0xa342ad442f87c6) (w 0x95c1154ae7883a 0x15c411d89c095d3 0x1fd434d4aeb8232 0xac52647f58872))) (q (q (w 0xbf424a4aed800a 0xf841f186d895df 0x13bc05381f295e3 0x134424844ef840e) (w 0x1fec3c842fd85fa 0x81c11547fb95e2 0xf3c17c896295e3 0x2bce1f186d692c7)) (q (w 0x7ca57ac00d0255 0x2bde118822b013e 0xd424fec07913f9 0x1f1a17eca9905fa) (w 0x273a57cc2af0622 0xbe429f4afb81fa 0xfdc29c42f9879e 0xacc22882b9089a))))) (q (q (q (q (w 0x73c0e487c88567 0x1d341ad874295fb 0x27864f0874495ff 0x2c062ff80650afd) (w 0x215a581c3af07f9 0x10fa42bc273022a 0xf241c9443f833e 0x2ace0528ab28727)) (q (w 0x2a9a4ccc44d1331 0x159451c4aa7821a 0x237e2b088de9473 0x2a7a38cc00f0e31) (w 0x158446b4a9f86e2 0x2b1e0668ac691af 0x2b5237cc2fb0df1 0x159c56b4ad58ada))) (q (q (w 0x2c162b8872095af 0x235217cc3f505f1 0xae420048d58552 0x141e22485068803) (w 0x27f24f6c56d13d9 0x15b420d49fd800a 0x2b464508ad08837 0x2b9a07ec0fd085d)) (q (w 0x159c3fc442f8286 0x244e2af89128ff3 0x1cc2573c56d0fd1 0x159413e47318ada) (w 0x29fe0918a7e84fb 0x12c2416c4451059 0x15ac48f44b18ace 0x34c00380d48acf)))) (q (q (q (w 0x3562b6890481a7 0x211a482c3f513d5 0x15944f848478ae2 0x20562b08814923f) (w 0x1f4a17ec92d05f9 0x1644037492d84e6 0x844fa49eb8af2 0x2c1e0b08a2893eb)) (q (w 0x116a584c19510b5 0xd7435d4b0b8872 0x9444e14b0d8f0a 0xdfc46d4b0f84aa) (w 0x2c4e2a18af69623 0x2bdc0f9800702d1 0x2c5e17183d6962b 0x2b4258cc0210461))) (q (q (w 0x62409c4b1b82c6 0x6260f681ef156a 0x8c258ecaf905c9 0xc0443c4b1f9636) (w 0x1252590c34f057a 0x221a24ac4691436 0x932591c471057a 0x1eea126c5a90ba6)) (q (w 0x14ea2d4c7af08e6 0xb041c045d38906 0x2c9e0f5822a964b 0x2ca629d82070459) (w 0x7b42888b1b0455 0x1eac23987b69657 0x2cbe0078a72965b 0x6d40dd8aaf001a)))))) (q (q (q (q (q (w 0x3400785f89663 0x2cce0dd81b5155e 0x24006800f0c59 0x11ba59bc7a3166b) (w 0xc1c2034ab7956e 0x2cee18384a09673 0xcde26983370e1d 0xf4a38ac3550e29)) (q (w 0xfcc4d74b3d8752 0x2d061c284dc967f 0x4c25a1c02901a1 0x112c004800d001e) (w 0x2d1e0b18494968b 0x345a4c00f0255 0x104e20986f49697 0x259a5a6c4391301))) (q (q (w 0xac1a8496780f6 0x2d4605a857e969f 0x237a5a9c3db13e5 0xf2c0684b558c6e) (w 0x8e0118b1896af 0x8b258cc17b0929 0x58c1154b598196 0x94c12c8b4496b7)) (q (w 0x2d7e26a854496bb 0x1b44006800f0d81 0x4b25b0c6d10012 0x1c1a5b1c00f0012) (w 0x1dec007800d0012 0x2d960e9811e8e0f 0x177c29d848d083a 0x22e4151855b0a3e)))) (q (q (q (w 0x2bf61158afc9173 0x6925b3c483144d 0x5442dcc4df0b72 0x7945b385f90872) (w 0x4ac5a28afd0426 0x2ab40e489c3030a 0x1c64007800d0012 0x13ec228850d0a2a)) (q (w 0x7240e781c31172 0x2bf62e088269173 0x116c26f84711445 0x10e40a887f31162) (w 0x9942fc85db0bb2 0x84c0d0818516ce 0x70c4e145d983ca 0x2ab413685d90bb7))) (q (q (w 0x340048b450a86 0xa1c28f85df001e 0x1f222ecc8b90506 0x2409585d90456) (w 0x177c0068719001e 0x22e414182870a3e 0x143429d45d9839e 0x15562aa853a9173)) (q (w 0x54456e85c90435 0x288e18389108b93 0x17260f284390b91 0x86c2e6885f14ed) (w 0x2ab410dc15103ca 0x8d42fc85cd8a86 0x96c12e82570f92 0x8d42e64b698bb2))))) (q (q (q (q (w 0x96c12e82570f92 0x2da400487970bb2 0x2da62ec825d04b6 0x2da400685cd0f2d) (w 0x97412b87c9046a 0x1e7a2e6c5d904b6 0x3c3cb85430436 0x96c3e482350b9a)) (q (w 0x2d9c2ec825704ba 0x9745a282570342 0x96c2ed85d904b6 0x1b322e6c5d904ba) (w 0x17322ecc0c7016e 0x104421945cd8392 0x206430088430226 0x4431680ef0ad2))) (q (q (w 0x2415a83b300b2 0x83428c800d001e 0x74c0e4835508a2 0x73c269855b0542) (w 0x268a2edc5430b9a 0x86c3d64b698ad2 0x2cd41288a270ea2 0x2cd611a82ab0f6e)) (q (w 0x172456e88851371 0x15a447445c98872 0x1f44436891491d3 0x2dae47486d690db) (w 0xaac513886d0b92 0x21b60b78b35046a 0x21b412888e916c1 0x1802436c16f166a)))) (q (q (q (w 0x3400780090822 0x1bcc2e486ee91d3 0x94451384110b93 0x5bc11a82ab11d2) (w 0x1804089801091d3 0x2db6006800f0012 0x172408981110d41 0x21b45b68251144e)) (q (w 0x5bc11a82ab11d2 0x3a401d80588b93 0x15a44dc405981de 0x11a42fc843915ba) (w 0x3c0048aad0256 0x172402c820b001a 0x74c0e1816f166a 0x113c15581790542))) (q (q (w 0x15a43f745c98946 0x23a65b083ef10db 0x27824dcc0610689 0x2b143a145d98bb2) (w 0x12dc25a85c893c3 0x17262a185cd0bb6 0x1ae22edc837034d 0x41c2ed805f11d2)) (q (w 0x2d841aa81d30b9a 0x42474c1c9030a 0x15a42164b6d801a 0x23a45874b6f87de) (w 0x7240e181cf04a2 0xa742e4855709a6 0x3c00485f891d3 0x544587c797001a))))))) (q (q (q (q (q (q (w 0x15a434d885f034a 0x1f244e18b37030a 0x1b4c0a88a8496e3 0x210c5b786d70d8a) (w 0x15a42ae88190ba2 0x51411a816f166a 0xd544748a2716e2 0x73c26981c30392)) (q (w 0xa742e484090aae 0xa762a182ab0b9a 0x2ab22e4c2830545 0x21241a148e9801e) (w 0x17c2ed4849834e 0x2cd6541855c955b 0x2bf602f8afd0ab9 0x2dbe02f810b01e9))) (q (q (w 0x7740f2822b0d51 0x6140d2826b0292 0x157442885c115fa 0x2dc62b481d31296) (w 0x2dce0c2810b1559 0x2dcc35c4b758d6e 0x5bc0e98b7516e2 0x17342a1829d0386)) (q (w 0x2dc62b0869a853b 0x6a40d2803314c5 0x2dce1d6851c94c7 0x220a390c23b0e41) (w 0x16f25bac8ff0a2a 0x113429c4b7780da 0x129456e4b7988a2 0x2df611e89c096f7)))) (q (q (q (w 0x268c374840901d5 0x2dfe1aa8571125a 0x2ab25c0c05f01e9 0x92c5824b83830a) (w 0x13141b08b08960b 0x6f43854b858992 0x10542ff4b87836e 0xfac49f4b898832)) (q (w 0x2e2e26a8af6927f 0x2c625c6c63d028d 0x55a58cc83f02c6 0x55e0d281a7002e) (w 0x2e141f384ff0a51 0x15ec2da8156970b 0x2e4603a88a8971f 0x10ca5c9c6590939))) (q (q (w 0x2a3455b4b95881e 0x2e6603d818c972f 0x1c862f487210d99 0x1c820adc15b15bd) (w 0x9d42b287450b16 0x12945c98b708e43 0x6fc0dc870a95bf 0x2e76086888e9737)) (q (w 0x1c2a390c7210eb1 0x229446f4b9f850a 0x2e7a5d0cb7106d2 0x2e843574b9f8502) (w 0x1c840e181c10f1a 0x2e8608386cc8e43 0x70435781030d99 0x2e964528b709747))))) (q (q (q (q (w 0x14445d3c25b0a79 0x15841b48b949753 0x2eae0618572972b 0x2eb62b1840f1439) (w 0x2482072c19d01c9 0x150c3c94baf8c4a 0x10442014bb18e42 0xe761ce850a9767)) (q (w 0x8ec5d889d90f1d 0x1d643a286cd0bb2 0x1e3a5d8c7591182 0x2ede0f28bb58a86) (w 0x8725dcc1e50bad 0x1e3c12089030b8e 0x150c36685d90ff6 0x70c3c687910e8a))) (q (q (w 0x171e5d181c10d5e 0x2e8e36685d91361 0x180e3e38603069d 0x2ec439085c70f25) (w 0x14f41ed87308b8f 0x156c15184a301f6 0x1c2c141851504b6 0x6ec0e081b50d5e)) (q (w 0x1e4c2e385cd0f1a 0x2e8a398cbb10e42 0xda4219863b0b4e 0x15b420481c10d5e) (w 0x171c5d085cd0f1a 0x1c843c987311762 0x1c8628a8ba68b8f 0x9d42b2810d0fa5)))) (q (q (q (w 0x1202398c7930eb2 0xbb622d845f05da 0x20642c388390d99 0x78c4ae44818ac6) (w 0x15ec0a58a769073 0x120403280690ae6 0x9dc45582791072 0x1c243c38769030a)) (q (w 0x17042e3872f0e8a 0x1e4c2b1855d0b12 0x9de0c2895c8297 0x2f45d5448183ca) (w 0x1536207854c9073 0x233a455c5711739 0xe742714a778a26 0x12043c7439d89be))) (q (q (w 0x1d143ac85710a86 0x12060a585c70e5e 0x2e7603480650af9 0x25725d1c56d04ed) (w 0x6143c781e50ad2 0x1cbc3a287910a86 0x1d125d3c14b0b8e 0x171c3978ba3176e)) (q (w 0x52c5d385cd0f1a 0x20740d3414b8902 0x94c12c870a834f 0x16bc31083f08903) (w 0xdde1bb837887e3 0x146a1bcc5710fa5 0x1b322e3cad1040e 0x162c2f487910ace)))))) (q (q (q (q (q (w 0x10e427146218ae2 0x188631087588d9b 0x1d160a582531735 0x156a40ec26d0fa5) (w 0x1f4c5d1c40904da 0x133429e83db122a 0x15c45cd8a3b0a2a 0x1e343a2814b0f1a)) (q (w 0x1d1639887590c42 0x15c45cdc2351381 0x2eae2b889c0974f 0x20ac1b28b851769) (w 0x1c243c387690fa6 0x15c42c586810cd2 0x2eac2398249048a 0xaaa5c2c7910f16))) (q (q (w 0x12fc58c8bb18a86 0x1cc43ac8b850296 0x294258cc72f0e8a 0x16cc45c8b8585fe) (w 0x124417f853c976b 0x28f25dbca3b0a2a 0x16043f7891506c2 0x290c29f81e107b6)) (q (w 0x11d423b818f09be 0x116c38584fb08e2 0x2bdc0a4815915a2 0x12fc38487870ed2) (w 0x252c463878f0296 0x28f63c586990c86 0x10e451e813d176d 0x52c3c585430f1e)))) (q (q (q (w 0x14843574a3d897e 0x22e45c383db08e2 0x148625f8b2b0b66 0xf433f808916fd) (w 0x296403b888b008a 0x80c01482e103b6 0x262c50d846f0282 0x8ac29082ab15ee)) (q (w 0x2e9c51e816314ce 0x1cbc3a284bf1632 0x1cc43ac85710296 0x1160be8988807b) (w 0x14ac29783a10a11 0x142650484b285c3 0x1422290c3190965 0x12840d28319029a))) (q (q (w 0x1a6c32a885f15ba 0x150c3c784391296 0x1e1c3e9827104de 0x61425f85470e12) (w 0x10ba295c5710f16 0x269c509898d14ee 0x262c233870b096e 0x9cc37485430556)) (q (w 0x14ac2418a3b0fa6 0x14ae0a585710f12 0xe7233fc5711039 0x29fc2c081e70cfa) (w 0x209c0d2816d006a 0x231c42f829b0942 0x252c34d85e90caa 0x1da43c784390b16))))) (q (q (q (q (w 0x150c0c287090f0e 0x1e2c3e9827104de 0x1b82384c51f0a8e 0xa642f485b70baa) (w 0x52c24081850ae2 0x16c1a787768dc3 0x19ac3fb83310656 0xf6c2ad84a30976)) (q (w 0x11c4244853d083a 0x262c3858a3b0a2a 0x9cc37485430556 0x6143c484810dc2) (w 0x14ac3c6867f0e12 0xfda240c5710296 0x14ec29f851305ee 0x16dc2f4829b046a))) (q (q (w 0x11a42338149034a 0x16c2ed466b8ae2 0xd541ad877706a2 0x6942db86690992) (w 0x14cc57b814908c6 0x19ac2388489085e 0x14ac3c6814b0ae2 0x2192335c5430282)) (q (w 0x28d457b467f8ae2 0x11a423884c50ce2 0x128c33f81a50292 0x1ba42a182ab0cd6) (w 0x12040a0837904e6 0x14ac3c681850e12 0x15c40a5803d0c42 0x202a01ec7310eb2)))) (q (q (q (w 0x1954250448188e6 0x230401e452b9296 0x824115403d8eb2 0x1b407a46218406) (w 0x19c60ac8af68cd7 0x8c233fc1851525 0x6ac07b81490162 0x103c4858b808357)) (q (w 0x15e42c646e18ac6 0xbc0cb804c8b1b 0x153c05980b5064a 0x21ac07980e304d2) (w 0x18c42d3859b0b12 0x1c2a017c27b0c76 0xf41288255038e 0x7345cf404d8296))) (q (q (w 0x13601e804d0546 0x95c24181c312e9 0x65e345876681c7 0x10d213dc40f0f75) (w 0x6e43d843258fce 0x1f24247874c8b37 0x1c2611c829a8c63 0x1cbe063886112f5)) (q (w 0x1ad2398c3690f69 0x1d1655d86ad06b6 0x1b1234bc40f0d2d 0x1b1a3fbc8cb109a) (w 0x1c6240ec8cb11b2 0x344118484d84b2 0x21960068b6290c3 0x230631483b90805)))))))) (q (q (q (q (q (q (q (w 0xe6418a80691601 0x100c20280f50712 0x245443b82ef0b4e 0x10444a589a30aba) (w 0x242e15e861691b3 0x245440c88c11281 0x2626208890c9183 0x8aa474c79f11d1)) (q (w 0x18c355498b8256 0xc1c4d94a098eae 0x103c35d4a1380da 0x28d62b9865e9437) (w 0x1d6251ecbaf01e9 0x57c57b4a938ae2 0x2c060c286909577 0x2c6622484450a51))) (q (q (w 0x91412482710269 0x120c29f4b2b8bee 0x2dfe18a840496c7 0x10344a589a310ee) (w 0x240078b6c970f 0x1400380de96db 0x262e097898a973f 0x1eec5ddc40f1181)) (q (w 0x165e2cb80c8977b 0x2efe15282a71365 0x2f065ce80bf1281 0x273620289cd0805) (w 0x1e0a5e1c4a50efd 0x2cda5e2c743047a 0x18025e3c7c9047a 0x18060068009001e)))) (q (q (q (w 0x2f261ef83590fdd 0x34004800f0bf9 0x7941c284e29797 0x15c408a892c979b) (w 0x24b620585fe822b 0x291615e8a451275 0x17fa5e7c5110a75 0x1a4078857f170e)) (q (w 0x77413b4bd180ca 0xf0459283c297a7 0x17fc23c8956964b 0x2f042bf840b0cf6) (w 0x3c405f868b122a 0xf840348065164a 0x1a6430c858b0d02 0x10345bf842c88f3))) (q (q (w 0x252c317887708f2 0x1b9223cc3e10b16 0x61413549578202 0x2dfe20886e4964b) (w 0x24825e0c4b5134d 0xc342034bd58822 0x21960cc886497af 0x18aa5ecc1511615)) (q (w 0x2f540808bdb901e 0x2f765c086ac97ab 0x2cda5efc1c91689 0x1bd25f0c2870506) (w 0x1ed2456c7bb115a 0x26fa5f1c56d0ac6 0x5040ec49bf97b6 0x4040794bdb827a))))) (q (q (q (q (w 0x1b8608586e097cb 0x2f9e36a81190ec1 0x2fa608681070d8d 0x1fba5f5c0b91281) (w 0x71c5b04bed86d2 0x2fbe08581070d42 0x1af25f8c9890de9 0xa8a5f9c1070202)) (q (w 0x1e6c5e54b6596ca 0x1b2c1f787829797 0x2fde1ad87ee97eb 0x2cda5fcc66b17e9) (w 0x1a825fdcb6107de 0x2fd41ae86b907de 0x24d25fec4310866 0x1ac45b64bff84a6))) (q (q (w 0x2d84088860096db 0x1b6c1f787ba8c03 0x10c42078b0c9803 0x1c140174b0d886a) (w 0x169c33586e70f0a 0x103c600402f8c76 0xf8c3c94bfd97fa 0x2ff45864c038db6)) (q (w 0x2fd41ad87d497fb 0x1a82602c4310866 0x1bb2603c10b020e 0x18063008b610222) (w 0x2432604c62115ed 0x177c38c490d881e 0x227430c88209817 0x303605c88218d32)))) (q (q (q (w 0x2faa607c7ef06aa 0xd544104c11820e 0x1d1419248218fde 0xa245354c139542) (w 0x1f741d183fa94d7 0x11cc3fc8365063a 0xfee43689150d32 0x305609e817315ed)) (q (w 0x236a60bc1c90e15 0x306611883d90056 0x205602f83691029 0x19aa026c11d0099) (w 0x1ddc2078baf975e 0xfd42484c1b8f26 0x307612b89af0a76 0x3b260fc9950c75))) (q (q (w 0x103c4884c21833a 0x188c2014c238e4a 0x309655e8c050c5e 0x3d42ce862f17f9) (w 0x3bc08e8c279542 0x1c1c1838c229853 0x30ae18089109847 0x22b2616c42101d9)) (q (w 0x1674428862f1286 0x24ca456cabd0b3e 0x41c55e88ad17f2 0x103c1f789329287) (w 0x2fe60838725166e 0x39614282a101c9 0x1f9e55087e717f9 0x2ddc3c28bf51219)))))) (q (q (q (q (q (w 0x8b411580b10292 0x2ff655081a8921b 0x309a617c80f0c75 0x23444d74c27820e) (w 0x13e2273c4e709ea 0x119a230c53b08c2 0x27ca468c3cf0a62 0x139446883cb08c6)) (q (w 0x139c1168ae908c2 0x8a41e5846e88c3 0x13a44d7853b1492 0x1186273846109e6) (w 0x1252468c1071219 0x2c411487e703a6 0x14c614490d820e 0x17c0174a49850a))) (q (q (w 0x22b460282a901ea 0x7245248abd184a 0xae41d783ab0e32 0xf4c37d82d507fa) (w 0x13d44e5890d07b2 0x23440f681ef09e6 0x41c6088c1b08c2 0x89c1e6846e805f)) (q (w 0x17040e38bfc91a3 0x29242048c050c76 0x5240b2812b0392 0x2fe405788d10466) (w 0xe441c684f11286 0x41c6088c1b06fe 0x2346017825704a2 0x41c3f381c71845)))) (q (q (q (w 0xff41d684f8921b 0xf641e982d508ca 0x304460d88d10466 0x95c48680b1020e) (w 0x1c6216ac02f04a2 0x11a422684658392 0xb542798223092a 0xbe017825104ae)) (q (w 0x302c111c1c91839 0x95c4ba81ed09d2 0x304460d81a10a3e 0x306216ac02f020e) (w 0x7b427a890d0162 0x304460d81a112ea 0x234616a802f020e 0x250c5fc80af01c9))) (q (q (w 0x2e7c472837f071a 0x6841198685000e 0xbc0838c111836 0x2344128890d0162) (w 0x71c61340e585aa 0xb5c1fe82b90e32 0x13d41ec83d311b6 0x94448680b101ca)) (q (w 0x306c01782d511a2 0x1f9a017c1071822 0x8c40588461039a 0x14ea072c25502be) (w 0x8c460c817709de 0x73c60942d5845a 0xbe417183cf07b6 0xb5405880cd09ce))))) (q (q (q (q (w 0xb560728255039a 0x2c411684f51831 0x39416a81cd0fce 0x41c60d802f04aa) (w 0xfb446a402f9822 0x100c218809307d2 0x214443b862f164a 0x2eb42cf859d062a)) (q (w 0x103c08380f31222 0x210c5ca86ae8127 0x305c2ee878d038e 0x7740f68719164a) (w 0x1e2404980b1045a 0x135408387930f0e 0x286c207873081cb 0x2c9216ac4350862))) (q (q (w 0xb5e16a863b0b12 0x7b438c84e90445 0x684450846112ea 0x1f5440a86b88447) (w 0x41c16b8c0107de 0x1186220809285f3 0x2afa273c7190e4a 0x22b448a873197ca)) (q (w 0x71c27347e7957a 0x233c055821091a3 0xa042688a5709ca 0x13445a28a568157) (w 0xd4a055c0ab0392 0x22b407b805b1856 0x2a22472c107157a 0x2bbc4538a570fbe)))) (q (q (q (w 0x24bc54388e50156 0x25d4115845305b2 0xbc60880e50342 0x139c0e482f88157) (w 0x135405581dd03da 0x2c460880e50446 0xa8c1408af48157 0x128217cc1c7023a)) (q (w 0x194c3ff8437030a 0xd44317830106e6 0x1cc402d843106a6 0xbe455e88ad01ee) (w 0x114c16c8a8703a6 0x41c0d089750456 0xbe606580cd0162 0x2ac17c81ed11a1))) (q (q (w 0xbc07284d50446 0x286a055c0b11822 0x2e5435c422380be 0x30041f787d505f3) (w 0x139e27a892886e7 0x139c0b484f511dd 0x394055822d0462 0x2ae0178c110342)) (q (w 0x3963c987870125 0x74c44483551245 0x13c44d283db15b6 0x68416c8a7b08da) (w 0x3340558227020e 0x135401780b101ca 0x50c46742279822 0x194e1bf838d17f2))))))) (q (q (q (q (q (q (w 0x13e41e783ad1335 0x1c92398c8890ca6 0xd540e487df975a 0x13e428e82b50e1e) (w 0x124c0e98731079a 0x2c412881070a92 0x95c112843d019a 0x2b841938c2c8927)) (q (w 0x3b419784208e63 0x14c39883530082 0x1f7c05782850272 0x22244728355114e) (w 0x24a057c1070342 0x24e00687250bce 0x3b2210c1070fcd 0x4e4498828500a6))) (q (q (w 0xecc1d888a70126 0xf3427c84510a3a 0x135405880e5015e 0x1c94230809280a7) (w 0x124c2108053038e 0x3340658227087a 0x684058822501ca 0x95c12884d51822)) (q (w 0x1aba029c02f0156 0x1c2c3fd86e1038e 0x24bc11940938f26 0x139c16c81d30ca6) (w 0x194c49740af9252 0x8cc34288ef05b6 0xff415c846481cb 0x74c07284f507a6)))) (q (q (q (w 0xbc0d08549015e 0x94412b809300a6 0x1ffa057cc110156 0xb64543830509e2) (w 0xb52072c4531252 0x41c3f6822586e6 0x2bb457c83fc844f 0x1a140028a7900ea)) (q (w 0x71c38c42858466 0x13d41e983fd0572 0x3941138285060a 0x6840298093015e) (w 0x95c128802f1822 0x5cc4c2402f8156 0xf6c27489ae80a7 0x14c0ee81cf05ae))) (q (q (w 0x73c60f822480a7 0x73408380b100a6 0x5cc1184053805e 0xbe017825500a6) (w 0x14e06580cd0261 0x1512049c1071281 0x2c4049402f805e 0x5240c28b348157)) (q (w 0x233a072c231015f 0x2a1c49783d7074a 0x896229892905b2 0x89e3da89130f61) (w 0x2a1c31c84af0ffd 0x29f2142c45305b2 0xb565148a8b169e 0x20c4514802b14f9))))) (q (q (q (q (w 0xdce09e8aba85af 0xec65e58bf70e0d 0xdca113c2270f65 0xb641eb43b384aa) (w 0x1c64004868487fb 0x118655686b88843 0x6844668bf114d6 0x102448e855a88cb)) (q (w 0x16743ee862f0862 0x11c426680f30b42 0x245a44493853a 0xa0c57b84e7801a) (w 0x17340e484650926 0x119614e844d0766 0x124e2e681c9166d 0x13a611a82510b4a))) (q (q (w 0x150c1d980b108ca 0x156a232c29d08e2 0x81c5b284cd083a 0x72411687190506) (w 0x121614e8485089a 0x89653d81d30449 0x11c423284e90909 0x11962a183b3053a)) (q (w 0x81c2ad84cd0539 0x73c0b444858506 0x8c424281f3000e 0x11c42d24485845a) (w 0x94412a829d0926 0x10244ed8485046a 0x150c0d08465122a 0x284a232c107005e)))) (q (q (q (w 0x8941eb8bf5057a 0x1fec1ed81a113b6 0x10aa112c2ab0b9a 0x193433c899f13ba) (w 0x127418c85af055a 0x195446386430942 0x1f4421c894b0d32 0x23342a187b7044a)) (q (w 0xf6c25f85470342 0x17343d087730ff6 0x11941f483ed07de 0x1b9a112c02f020e) (w 0x119640b835b1312 0x12161e989e307b1 0xba249c50d15a1 0xb6440244e98a86))) (q (q (w 0x10c4232843489e3 0x3cc535859d0c5e 0x2cfc1ca44659826 0x1dda2a4c0a709de) (w 0x156a2f3c78d17ee 0x50414184bb074e 0x13bc0f9899d072a 0x2bc24a4639814e)) (q (w 0x2ac072825704aa 0x2ae11284e90556 0x1b4057c837104d 0x193610381f281cb) (w 0x2c411685491831 0x18e460c446588ca 0x11944a080b1045a 0x1fbc0e3874488cb)))))) (q (q (q (q (q (w 0x119412882550762 0x1c0f944658bce 0x2bdc0bb816912ea 0x5de4f9853d0a2a) (w 0x2064058860b109d 0x2fd40368aa506b6 0x15261ed87d50ff6 0xf6c2a4825702ed)) (q (w 0x304408381a108ca 0x2ac2748225005e 0x54c20b82c888cb 0x13422d84590dd2) (w 0xd8456e86af0982 0xd9432a864306d2 0x1a643f789150872 0x1e3c3c5878d1296))) (q (q (w 0x14540f9404d8f0e 0x32c60a8975183a 0x105e477894682a7 0x8b41188ad109de) (w 0x684083804d02a6 0x18e420b41538676 0x2504058822d0462 0x54c19d81a1009a)) (q (w 0x276c1e94153820e 0x17dc33d842b06fe 0x231c56e84a10632 0x23344a584390caa) (w 0x1f443db87730f42 0xfbc0bb84178ff6 0x54c1ed83e907da 0x54e0d08547020e)))) (q (q (q (w 0x5de4038b3d0a31 0x2c25c831114c9 0x156c22782d50842 0x236437644ef8812) (w 0x23a458c870d0ed6 0xa241438be10842 0x24c058817709de 0x24542c3868106aa)) (q (w 0x13440c858b0fde 0x94419d81a1020e 0x1360a9825704aa 0xfa41f683ef082d) (w 0x54c12b804d07b6 0x68427480ab08ca 0xbc2a38c11020e 0xf2c480402f844a))) (q (q (w 0x67c0ec404d8052 0x4744d68b608127 0x106c35086bd038e 0x2ae36d86d5102a) (w 0x6aa0a9c48313e5 0x1a820bbc10b00be 0x161c2e0817703a6 0xbc0c288190aba)) (q (w 0x1b5440a86a082ef 0x73405541ab8db6 0x2ae01781770356 0x5de450851b15ed) (w 0x25d20ecc02b02d1 0x7245b04225962a 0xbc055825504a2 0x2d840e381aa882f))))) (q (q (q (q (w 0x2ac20b825504a2 0x1f2c35040ab805e 0x2dbc35041ab94d6 0x94412a8b61038e) (w 0x15742c385c10356 0x2ac01781851032 0x150c46c86d68357 0x1b2435f86cf0156)) (q (w 0xbc0d586bd17e6 0x2ae53f8b34805f 0x57e0af817b08d1 0x6ae36a83e30f19) (w 0x2cca20bc4fd0ff1 0x94c594441b8f2e 0x11962b7829a8843 0x2fa2071c48f01c5))) (q (q (w 0x111c28444e997de 0x14262b4868289df 0x230a28cc57110ad 0x158c34b4549824e) (w 0x146e450851a8bcf 0xa522e3c8a10b8d 0x15a449f42958ade 0x15362b1854c8c73)) (q (w 0x22ea2b5c56b16f9 0x185c3b446538ac2 0x172233dc2a50ee2 0x244c2d445c984a2) (w 0x3fc07a46838b4a 0x3fe35b86f300be 0x29a2140c281166d 0x129456b4697830a)))) (q (q (q (w 0x20cc2218ac08dc3 0x11f62528b7b08fa 0x1a0e2d286831659 0xec65b08c0f0761) (w 0xa8a374c1c302dd 0x112c5a287a704a2 0x1bb60da81bb168e 0x8aa113c683044d)) (q (w 0x1a82341c16309e6 0x1e4a357c6af181a 0xfec3d7473187c2 0x1e2e08386da8ed3) (w 0xa02209c4130e6d 0xa0615181bb036a 0x5ba39bc02f0dd1 0x741644793805e))) (q (q (w 0x1f2e4c087a788b6 0x6ec20d86e11795 0xaf44ef47df836a 0x2f2c5d287de8fcf) (w 0x6d40dd81a110de 0x11dc23a885a8fbf 0x9443ef879288eb 0x201e1f786d68fff)) (q (w 0x1b6c40ac0b11361 0x7040f686bb045a 0x1b842ae85a70fbe 0x162c334802f02de) (w 0x9e453446e18a8a 0x1b4a23ec18508fa 0x7b4359822d102a 0x11f40b7841b0382)))))))))) (q (q (q (w 0x1a342d3871309aa 0x15742c588a50cb2 0x151437087af16e2 0x11f634b816e8837) (w 0x1ad411688150da9 0x1e4c3ef81c103da 0x151420d855d0b4e 0x104c37a441b8ffe)) (q (w 0x3ec08e82f88827 0xbe62c5862f0f66 0xa8c140826d08f9 0x2cd2140c55d05f2) (w 0x5bc4668b7b08aa 0x95459b81b5098a 0x1a34209828104a2 0x2dc42c588a50cb2))) (q (q (w 0x1eb43dd87b3094a 0x4f433842818836 0x104e1558b4685f3 0x106e14083b30f26) (w 0x8ac27981bb0929 0x6ec209445582c6 0x115415086ec8827 0xa0614087930836)) (q (w 0x26b2150c3db13dd 0x95417c441b84a2 0x11f61c88a3e88ab 0x25d2140c7370501) (w 0xec438544f39392 0xd5435787448763 0x206442187ef1206 0x6718ff6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(17,101167351849095),(23,106115154051119),(30,14362869846),(34,1040455771153162409),(38,119310837670039),(41,1022435325195247754),(44,544755279439118145865691332752),(69,62871706699349633019265160),(73,1080994214375129232),(75,66498742345067554189582476),(85,21269737268355787140287352932929781770),(87,3154378766),(105,14362787991),(106,1657386792527913033),(109,1278107),(110,7822338331537795268742),(113,9187564044323611140274),(114,5301985312),(126,47834124754969),(127,10552627567043258761263),(138,532509),(149,91819019944070),(150,94018043199622),(151,98416089710726),(152,124804368777350),(154,14905419600110310195234),(155,92918531571846),(156,95117554827398),(157,99515601338502),(163,194621209362531),(165,14362787926),(167,13208413748962376736809),(169,9187564043225643098295),(170,10846928735012546469894),(171,91284746525816695866867752),(173,1121523315976298665),(175,127008761110697),(179,69823804979453883109982342),(180,1035923583082487942),(181,1035927981128999046),(183,1425454),(187,623997044361407791257462694068),(196,4929100957977402469016370397888576),(197,11678351531),(198,96218408665226),(203,1135012665119735840),(211,157783073046542),(213,131955757547609),(234,864795043982278800),(236,1035937327380496551),(244,11289920813158069854226),(248,1040449725382910156),(249,133052988022930),(269,517970585754984495),(270,1396179110161997846),(273,1134986277176074255),(274,73148498417721920294600872),(275,5111781311528574055189794104475704),(294,2028399433919380983149711151349784),(295,614054529363309102598229131288),(315,8590344239),(317,138555109081181),(318,114859759342597481028821024),(320,1135043458492719232),(322,74962330121229603585056975),(330,4237577169922119083631047376055497164277121058),(334,139104396050625),(335,1121528813870399686),(336,118207567044691),(341,1982691),(342,14794739153262386675778),(345,16711983318),(356,247614002861602096447494873094),(357,846849518089030855946956030024),(358,827042477460455760500823244872),(360,1121523315976560841),(361,1085481323139809415),(362,599232499923529774631753007250),(363,73148498539327906527953046),(367,1040450275608019079),(368,7627107077052457967525339045756980),(374,891425031574052344718489354278),(376,12215181455),(380,1089972277175771305),(382,576949579437753854169768378502),(385,247613398214211335395356065798),(386,118211393167510),(388,127007620407462),(395,199018182058061),(402,4722762843619466592270),(406,1855553423610355792),(410,72846340947973834312122568),(411,1135039612819472525),(416,26599578134329822517215302),(439,1026937277300465809),(441,1089998115766198441),(443,1085492868750647441),(444,4362567712),(448,247614305056154502556540813318),(453,12470512451469814947858),(457,14564352151),(462,921139219441970303187357696050),(472,594275903029934492651340103712),(473,1089998116370178217),(483,8412692696942356586638),(488,972895731106103367),(504,2434136767347830231678982132613144),(508,16644776150),(509,21270163250965454835942612282177503264),(510,1040450275608486038),(512,9335174029561080512725),(521,74962330121229601370202287),(523,4612231017211802476632),(525,869295345544462493),(526,1139536064882999453),(528,1121523862846480534),(533,921139219441970303187357958226),(535,9335151509361906786461),(541,136355079839911),(542,1884387),(543,1941713),(554,1089977224978096297),(560,9150233644880131080224),(562,1441214007528063008),(565,503638508511097500995821946896978467684418),(570,18777475348516194467834805788690710562),(572,21270102386402158305244654156669796367),(574,8966158069548157690003),(575,13282160193960348811304),(576,576527280341049424),(578,1117010919316668566),(579,1589841044790116432),(584,1080992019110232232),(585,76473745663680668939780263),(586,9150666051479267508390),(588,1135039612819472587),(591,233653469265962),(598,14020102025498824507437),(599,1089998117913944265),(600,15200662114420969373776),(601,13429788193594314162220),(605,131957301805228),(606,9298244508218461757648),(613,9187577559523492823249),(619,4722884453457547944015),(627,1026919682631073959),(628,12080971809),(629,113812742193227),(631,307042983687456028022492430370),(632,69823878775441777262977166),(633,1035929081647349934),(641,11806492736650255728672),(642,13761721467540317995042),(643,297140974714950986839901093940),(644,4464634531778367258656),(645,13724936103172250435636),(652,50582904119325),(653,623997044361407791257462669479),(654,1135043461982617785),(656,13429788193594314154028),(661,70375321452586),(672,1121523865061171369),(676,247607957162471252242194317318),(678,208915598835772),(682,1139547610493198520),(686,3539072),(691,1441218405574377497),(693,66524816007200),(697,14351864145614343323654),(698,8486466158039661658246),(699,14499438098204019736582),(700,14647012050793696149510),(701,14315123789751604543522),(702,14942159955973048975366),(703,15089733908562725388294),(704,15089887040847405711394),(705,3449143),(706,38689795660247138023440416),(707,3514655),(708,3547451),(709,3383424),(710,9924645567924050935814),(711,3186959),(713,3514641),(714,3186967),(715,118477903405421912725274630),(717,1089967328701857904),(718,3383583),(722,576527279736946744),(723,3547423),(724,9298276032309361516649),(725,14647165183078376472610),(726,14794739135668052885538),(727,14499591248083033849922),(728,3187015),(729,1139547611231617208),(730,3186983),(731,3383599),(732,35063091961341453690814502),(734,211690075355004942),(736,3547439),(737,282280554095039643588122443794),(739,623997044361407791257462661287),(740,1139516820879220896),(741,1292603467974180896),(742,139104932995265),(744,3547447),(745,1121530463808970936),(746,3383611),(747,8590426162),(748,14362787863),(749,25841342087182),(751,15369437304),(755,8389558332),(758,111830102944390724457275474),(760,3547457),(761,14647165200672710262850),(762,2028448957264014187361744988487686),(763,14942313105852063088706),(764,1035908187906162790),(765,1089951383434608754),(766,1080944184179867760),(767,15052993570294320398402),(768,810742502202245153),(769,8855432564711244300430),(770,3023183),(771,1896078671618916402),(772,3481935),(773,3514703),(776,3187027),(778,1540294300385599510),(779,1540294300385599558),(780,3449175),(782,3514711),(784,103916131229862),(785,3383643),(786,2842911),(787,3039579),(788,3514715),(790,1116972981198831736),(792,75264229273503114548084790),(793,4722911480553876947000),(795,3023201),(796,1585333594590093344),(799,224308023312483),(801,3449191),(802,23287267370),(806,134706416214162),(809,8389533776),(810,3416427),(812,3481963),(816,1089989871509602502),(819,175930249584696),(821,157235464757280),(822,1400676665629884486),(824,74962256217111883101904928),(825,172631043571767),(826,203965984227370),(829,1540364127829688387),(831,1360214646318710831),(833,8966158076143683952815),(834,8486326530506415587462),(836,70374650404881),(837,8389328928),(839,1085495067505434827),(840,8590426154),(841,1540278906819895321),(842,972895730972352647),(844,3440768),(845,3473536),(846,1121529912375042229),(847,114363101438023),(850,27985068106),(851,9187582063123053093072),(864,80273610948632),(870,1666395090958565426),(879,8590606410),(884,16174817326),(892,14564319433),(893,824241204979908742),(895,819735405792378934),(897,864771402066083904),(899,927840490828922958),(900,11806492703664235683872),(901,963869287847886934),(903,1135039612819472588),(904,396364600662482976),(906,623996742093014362358306898001),(908,1026919683100868776),(910,70374918864975),(912,1139547609419489461),(914,1135006073687965820),(917,76171514204269013099806900),(919,391843957598208032),(920,1135024762164027481),(921,1121523863249158325),(922,4722875446808048959520),(923,132504104657024),(924,116009685147786),(926,972895730904776839),(930,131955220938833),(948,343042843757640262473796587270706257477664),(965,16912449569),(969,106115154428032),(979,487301631484064890391735115939970007236679),(990,12618090917005236035663),(991,100954456603859264345817158),(992,196819561537603),(993,196819561537571),(994,125359158403281),(995,113813011112078),(996,819754099772031030),(997,3991998105980026342657801176832315484315156552),(998,2629919),(999,2941231),(1000,136354877718617),(1001,70373106745376),(1002,136355548889177),(1003,19193667606),(1004,1950129011758137376),(1005,4722659247633897537550),(1006,3449209),(1008,193519952724033),(1009,13872496542763753201752),(1010,2892063),(1011,118761684787223),(1012,576522880885129295),(1013,576527280542253112),(1014,2891904),(1015,70374650413088),(1016,1080990364070625361),(1017,3481959),(1018,576523981134807078),(1019,136351656190009),(1020,544999334170386520),(1021,16644751449),(1022,100615380738099),(1024,972895731106373779),(1025,1026940026280878283),(1026,8412692695292820635790),(1027,133049028067417),(1028,3022976),(1029,70376328331344),(1030,13624746122),(1031,29058400270),(1032,8590196750),(1033,1360143716006092842),(1036,3506304),(1037,2351232),(1038,136352327213111),(1039,1080949679992610877),(1040,7637528555652408147990),(1041,101167352135703),(1042,19193667598),(1043,20267261966),(1044,111225898316026437010325561),(1045,15200662114419358572576),(1046,2454431560583041301546289728946210),(1047,936862535705477259),(1048,1035943925054292115),(1049,1711436585998581813),(1050,113808983597131),(1051,20334247950),(1052,14351864157160289263626),(1053,576496490458202144),(1054,8523422700980246069390),(1055,1044962122311065775),(1056,559606930624056423382736355374),(1057,3514721),(1058,414379548592275488),(1059,68724845977632),(1060,2951834876849175216142),(1061,38690238400125902631960608),(1062,75264044819574826139541676),(1064,3416379),(1065,19260735530),(1066,3121499),(1068,1134987379708313724),(1070,1040449725382910154),(1071,3481903),(1072,7896035226495579472006),(1073,124526997282158519394205728),(1074,125356406562984),(1075,576517380843626510),(1076,1040432131183337622),(1077,3416445),(1078,66526359715872),(1080,14315123807345938333762),(1081,3383631),(1082,2892111),(1083,3416411),(1084,396364601467945030),(1085,9298280537558256320614),(1086,1139547611231748312),(1087,2744607),(1088,594273482669123684320260833294),(1089,16644571265),(1090,136351656714294),(1091,1044962120432017583),(1092,7674777888649368436870),(1093,1040432130981970062),(1094,3247018808625516978190),(1095,576496490458316832),(1096,1089997560506671187),(1097,138548934615101),(1098,1035913683047817277),(1099,1089956879381569597),(1100,13208413754460270542886),(1101,9334975834338937225364),(1102,70370891841550),(1103,16644964481),(1104,16711983288),(1105,8855414550312466382990),(1106,3481969),(1107,131955691233424),(1108,1040445877024571527),(1109,4362567736),(1111,1121528813870399654),(1112,3449203),(1113,113812742193290),(1114,864792844959056016),(1115,8412683685340961161351),(1116,1139547611231748280),(1118,15200693613227128848416),(1119,4722659249834531635232),(1120,70374918905888),(1122,2028404384168011861222355525255174),(1123,3416435),(1124,936862532081139847),(1125,136343804387383),(1126,136351119769643),(1127,1085492868750647503),(1129,1630366293939535914),(1130,282280555275775397087943393298),(1131,1711436585461579836),(1133,8486470663288824971398),(1134,936862535235461255),(1135,202318529044560),(1136,1040449725315760270),(1137,864776898751234109),(1139,1026942225639629000),(1140,1089970077414260850),(1141,118211594494102),(1142,74962293209726508034818248),(1144,100615380688935),(1145,5111783787408652626005325860470984),(1146,1035933475129811008),(1147,136903694680169),(1148,75264635363109006095352008),(1149,136905573728361),(1150,106115221528736),(1151,16913006721),(1153,1585329197147226129),(1154,1121529362552316105),(1155,136905573990569),(1156,819750799357165583),(1157,1540340481685913687),(1159,157236001505305),(1160,50582501195798),(1162,70374918914080),(1163,8590688338),(1164,1504253408134668358),(1165,8389279818),(1167,8389140512),(1168,23220420687),(1169,576509136184016918),(1170,576509136184016910),(1171,626472622171585122908373622984),(1172,1040449725517127830),(1173,1085481323206942862),(1174,15052993575242122723394),(1176,114363102093451),(1177,576511335744552992),(1178,1139547609419415733),(1179,252231819058216982),(1180,1121523315976626377),(1181,1657386792527921231),(1182,1085494518957400233),(1184,8590196758),(1186,121504625524768),(1187,126455515504774),(1188,576509136654090262),(1189,3408000),(1190,22481731598),(1191,936862535503962251),(1192,9187564043225576104141),(1193,576529479565672540),(1194,13429788193594314203180),(1195,105563585773601),(1196,5906112541),(1197,576509136654090295),(1198,8590344234),(1199,576491542320398358),(1200,4722911466257004249113),(1201,8597218685024632193230),(1202,114363102478471),(1203,1040445326933483655),(1204,932356186828890247),(1205,1950088878576943126),(1206,8486466158589753508040),(1207,109413756493959),(1208,1121523865061089449),(1209,1044962122311057582),(1210,8486331036855090659496),(1211,1896072624640639046),(1212,1562819445616410656),(1213,157236001693728),(1214,190223229837386),(1215,2515308503280075497729613917339700),(1216,13208413754460270772294),(1217,100616656699542),(1219,1121523315976634537),(1221,828762946549137542),(1222,8560329705974331457736),(1223,1040455772629557383),(1224,1121530463808970968),(1225,1855553421395492896),(1226,29058400278),(1227,8296332496021207130562548075782162),(1228,1080992019110232231),(1229,9150553451042149302470),(1232,11806492703664101392409),(1233,70374918848544),(1234,1040450275608510671),(1235,1121528814205984976),(1236,576504185160384529),(1237,157235464634385),(1241,355825057190379534),(1242,1044962121035997319),(1243,114363102494918),(1244,1504246261309030417),(1245,123615875086320927223398406),(1246,68727060889680),(1247,562993386278330382),(1248,70373106712608),(1249,810743601982406702),(1250,19194306592),(1251,76171514199764864455123152),(1254,856689267492560260162136588294),(1255,157233854021657),(1256,12214255649),(1257,69521130771167260804972683),(1258,940873120095320660024565923891),(1259,1657454963591094352),(1260,517944747164434454),(1261,10134487072),(1264,12323352882822146080782),(1266,1666466560019808338),(1267,14462751814677760114728),(1268,4243237582343708008527),(1269,1582191371073917348503010435743750),(1270,1657393389933232207),(1272,70377133318176),(1273,1121523865061171383),(1274,118211594018951),(1275,128457260727661745998151750),(1276,901329760961728951386278281259),(1277,932356186829086859),(1278,7933036814229268979851),(1279,1044962122311000233),(1280,7627077366491404415415201427030088),(1281,12766119794730196353095),(1282,190223229730835),(1283,16644776141),(1284,7600923328665922953231),(1285,19194372128),(1286,8590688335),(1287,127558852821161),(1288,133056478109894),(1290,14564376781),(1291,1288143856530407456),(1292,118761685434439),(1293,138548129538064),(1294,576511335207272470),(1295,2028456387322359833842973107478546),(1296,3506241),(1297,50582836740118),(1298,1666395641519685651),(1299,8560329705972183711912),(1300,1089971726278901906),(1301,136905572950073),(1302,1441253594174595104),(1303,1121521666105204940),(1304,968388282986668167),(1305,8560329705974532849870),(1306,13466420430076284846086),(1307,4722762847470978596889),(1308,175930249584672),(1309,1139547610493149365),(1310,50582836740110),(1312,100066766545042),(1313,576524531696156754),(1314,111229698818183583326920775),(1315,100065692762251),(1317,1121523315305275561),(1318,972895730300936330),(1319,23221330002),(1320,131957033582792),(1321,133056410730662),(1322,8929192519404828639367),(1323,1044962122311327951),(1324,98416425255046),(1325,8486479672687237652682),(1326,70376462450775),(1327,1612351895497400390),(1328,133055471313042),(1329,411077715929231053555740716837871848407046),(1330,1288143856530440224),(1331,1040432681274695830),(1333,1139516820946133137),(1334,1121502422705299616),(1335,1094493471136735379),(1336,1040450275608486035),(1337,788210208669253766),(1338,1121530463808848081),(1339,76473745672688417816322255),(1340,968391031765778567),(1341,1040455773166624934),(1342,73148498413213370851410054),(1343,2089335797133173826439968242941962),(1344,1878064824006098994),(1345,238047421874214),(1346,1396179110161997862),(1347,125908511481958),(1350,127008760782983),(1351,113643749973274493660758072),(1352,1090003058870067217),(1353,117660630130774),(1354,1630366294275317807),(1355,14832722058),(1356,1049465171377447046),(1357,1035947225669755014),(1358,1666395641519857714),(1359,1121528814205788361),(1360,113259361722383),(1361,13577380161131920351249),(1363,12886081569),(1364,927847080649941007),(1365,1089967324742025232),(1367,1026926829993582727),(1368,8412584591307698462866),(1369,133055739748507),(1370,864790096045736000),(1371,8523413693231168536710),(1372,8486466149785069477952),(1374,16912711773),(1377,183623811194950),(1378,183623811194894),(1379,968374537145409671),(1380,824254950485901447),(1381,1035927977571672118),(1382,127008962691278),(1383,133056478109862),(1384,9187577558973266985127),(1385,1657393389933265000),(1386,1585329197416046624),(1387,1657391190910009447),(1388,9335174027362191507637),(1389,131957033476281),(1390,199018853187631),(1391,68727060840490),(1392,13624369298),(1393,69521389052606440527167622),(1394,16913465473),(1395,62128581705807),(1396,1121502422369714342),(1397,4362526745),(1400,1103483076057931942),(1401,133048558100567),(1403,1089972277175812262),(1405,157233853997081),(1406,8590319633),(1407,1080977172481056822),(1408,8590426159),(1409,136354006106261),(1410,1441218405574606873),(1411,8929048386624566739079),(1412,18112759891526742782501747786997104674),(1413,1612351895497400358),(1414,106394770212921213654335520),(1415,1035926881885814886),(1416,8486470661086043488339),(1417,1139511873076887718),(1419,69521204589668203077222534),(1420,1693423836756484184),(1421,75264635363083714307678375),(1422,69521130766659259036942470),(1423,75264635363083714307678358),(1424,62871780468301629917683794),(1425,1040432130981437511),(1426,21072592943),(1427,828762948898177171),(1429,20106601885204116591857460577044996130),(1431,564555066033151200969620537478),(1432,1026926829993582734),(1434,70371898638374),(1435,1116991675178483832),(1436,23220338767),(1437,199018181943338),(1440,1666395641519816791),(1441,117661100073106),(1442,124806650757288),(1443,74962256293718160435437736),(1445,8412526040113757872262),(1446,13208413755560453529670),(1448,123615100178949695544115210),(1449,1121523863517585497),(1450,194072191836240),(1451,977390530680995974),(1452,968375087236792467),(1453,1040432681274720431),(1454,1121521114201645228),(1455,2064499),(1456,98967590600728),(1457,1121528813870317752),(1459,75264524642109965081100456),(1460,66526628151328),(1461,1089937637928304672),(1462,810742502202146832),(1465,1135043461982658745),(1466,134703060787329),(1467,355810211635920918),(1468,16711983320),(1469,1630371792168960047),(1471,105563586011200),(1472,157233317150737),(1473,3154378769),(1474,131957033582809),(1475,8590565408),(1476,15053106169082238533698),(1477,828762948831068275),(1478,222109000056931),(1479,50180425894264476946815888659252052002),(1480,1040445877024596103),(1481,233653469462570),(1482,1585335795894714385),(1483,8523413693231168536719),(1484,932341341274325127),(1485,101713416036384),(1486,14942159963120948363279),(1488,14362001441),(1489,1139544861981777981),(1491,12415672352),(1492,1121529912375124149),(1493,4362534944),(1494,68724845707286),(1495,50582836863008),(1496,2072803),(1497,23220338717),(1498,9335174031211019157688),(1499,626472924366146514227314466984),(1500,70376462188599),(1501,70377133498400),(1502,9298275976233999851552),(1503,43435205853198),(1504,9335174030110903369933),(1505,1080977168656080974),(1506,9150512902143969075257),(1507,74960116241692341310070841),(1508,576508586361430048),(1509,1080962878159519856),(1510,1666395090623062071),(1511,1121529913448792245),(1512,21269676381514708833382162803200245775),(1513,12013535279),(1514,5301837838),(1515,23220338699),(1516,13208386727914703872047),(1517,131953543463056),(1518,10552465430855173922848),(1519,1085492317719527592),(1521,16913399937),(1522,19193372694),(1523,131954281152545),(1524,1572897),(1525,70374582911001),(1526,576522880616235025),(1529,1277985),(1531,576522880616620064),(1533,1116991675178483801),(1535,1139547609419407541),(1536,138555109113945),(1537,138552827412569),(1539,1179681),(1540,1089975026022015142),(1541,6789212565475876470904),(1544,8590647321),(1552,8117414164280441520276),(1559,23689691150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387278,get4 s2387278 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387278 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbc05c88210e89 0x1fec338878d0daa 0x19c63c981c101f6 0x1a5e38583e1166d) (w 0xec2357c05d0afd 0x172422a8b61020e 0xa043c98671036a 0x172434b82810a86)) (q (w 0x19c40dd8281036a 0x13fc3e543b18f26 0x23a423987e30872 0x104437a4671961e) (w 0x245448186b9023a 0x1a5e40c884301f6 0x3cc22c801b0591 0x2aac23984390816))) (q (q (w 0xc741ad83650fe2 0x161c48a87ef1206 0x2c6432188191086 0x70414886990fba) (w 0x1e4c1db80fb0d2e 0x2cc35746978762 0x3cc07a85ff016a 0x1ad41b386d50816)) (q (w 0x206418e85870382 0x1dbc3cc89150fde 0x3ec3c986970e2e 0x19c234bc2810a86) (w 0xd6c1b283610a86 0x11243ee86430962 0x11cc3fc86990b16 0x6ec5878b371796)))) (q (q (q (w 0xedc34b85c9036a 0x12c614087930762 0x10e40588a1908b1 0x19c61ed86d701e6) (w 0x1a5e15e81491131 0xfbc07d84730ce1 0x1a6432188190b0e 0x19c61d884b10fa2)) (q (w 0xaf427188f108bd 0x1abe1e983d706fe 0x161c46386431416 0x10e440c894b0d32) (w 0xec433887ad0f6e 0x150c07d84b107b6 0x6ec5fd43b18502 0x1f541d885c9036a))) (q (q (w 0xec614087930962 0x1aba258c1490319 0x1cdc1d846718162 0x1e4c2a184128763) (w 0xa0639b82810762 0x26021d8c10b1205 0x30bc5ca4413857a 0x1bb60f78b588dc3)) (q (w 0x1a0436b8473151d 0xfbc3e88c010faa 0x1d8a113c2270b16 0x1d7c3b08767082e) (w 0x1b4c20b86d68e6f 0x1cdc12586d50db6 0x1cde3ba8768882f 0x1ed436a82751609))))) (q (q (q (q (w 0x105c11347698ec2 0x1f542528ad2882f 0x105c33485271802 0x89e140858b044e) (w 0x1da458c840f0e6d 0x162c48a85e90d02 0x89c1408be909aa 0xa54212891e844f)) (q (w 0x9d42c585e90d1a 0x1b3c35f86c90d8e 0xfbc1f58c010faa 0x28a2113c281044e) (w 0x2b0a14ac233014e 0xfbc363441786b6 0x1b4c12589c0884b 0x1da612586d68e6f))) (q (q (w 0x15fc3c6c3651259 0xfbc05984350862 0x1f7e2a18a7c8f97 0x92412284471611) (w 0x2b5c1b087c10f86 0x19a4415864308ca 0x162c34c83790bd2 0x276c3ef47e388e6)) (q (w 0xa045f4800b044e 0x23043c684348fbf 0xc2cc80c907c2 0x1a403287cb0afe) (w 0x2e1c317858701ea 0x84c4a0858b1032 0x1c043ad875502de 0x2fa41408703011a)))) (q (q (q (w 0x1fe2001c7df0502 0x111c1f383fb09fe 0xd9456b87c10fc6 0x1a6424086690c86) (w 0x1cdc2a384730b16 0xa045f48003044e 0x108c24b84c28007 0x89e23984070806)) (q (w 0xf6c1f083d30079 0x23c13880aa87f7 0x614592826903ee 0x15742c487990ede) (w 0x1d844a0882500ca 0x5bc14088190b0e 0x1d8408680030f52 0x21c2001c2810006))) (q (q (w 0xd9420580ab8b1e 0x21b448a890300de 0x12062c5862f17ee 0xdfc1eb82270825) (w 0xf6c1f083fb007a 0x2c400a8b870902 0x1d6c3aa894101ea 0x18a42c3858b0cd2)) (q (w 0x1d7c34c86431032 0x65456b4227805a 0xe8c2ff85810fa6 0x18cc3fc8249048a) (w 0x19a423987c10f86 0x1a0458c86990c86 0x544a044138b16 0x104c3b680f50902)))))) (q (q (q (q (q (w 0x245458c836106ca 0x161c2c5868110da 0x108c41544819032 0x282c1fd837f0806) (w 0x162c01682810902 0x89c40c86290b0e 0xe5c24242278502 0x2442bf86130716)) (q (w 0x169c07980f5002a 0x10c4499863b06fe 0xd94055806e890b 0xc0d082268157) (w 0xd841b28412844f 0x2262209c86d122a 0x1dc1a882bd0962 0x240c1aa87570d56))) (q (q (w 0x162c317886d17ee 0xa5224bc6990c86 0x29bc1fd83d70d2e 0xf8401e858f8196) (w 0x190c381849707b6 0x163c36044978d32 0xf6c1f083ef007a 0x1a6432184970826)) (q (w 0x125e05c86d28827 0x1dc1a882bd0786 0x18741aa87f10efa 0xf440c886d17ee) (w 0x136412587ea8b1f 0x23542ca895d0192 0x209420388710066 0x12044a080010816)))) (q (q (q (w 0x161c48a87950eda 0xd941b088190c52 0x1dc1a7830110da 0x2fdc1aa87f10efa) (w 0xedc04681a110da 0xa043af82130b1e 0xa0420985f90fa2 0x982000c2270006)) (q (w 0xe4c581370276 0x1d5a064c10d12ad 0x4343af4137821a 0x104e59c8756844f) (w 0x4240c28117d1 0x2f241b3806e8003 0x15fc2bc85ff0b22 0x20b22c7c015017e))) (q (q (w 0x2c144d085a504e2 0x16562c585e90496 0x1f4c2cccb2b0535 0x184e2c585e906ce) (w 0x1c5c20585950da9 0x2454436831d0ede 0x1ea414087610faa 0xa040008be70002)) (q (w 0x91c53f8a628003 0x3d403486d90166 0x1e843b9871f0fae 0x9bc138802d0e76) (w 0x170440c85870eca 0x17a423283790aba 0xa043b287b30b16 0x692319c0010f5a))))) (q (q (q (q (w 0x3d40328a7f119a 0x161c04687a10ee6 0x9c42ae85c11032 0x1d9439d837904de) (w 0x1eb4319862d0502 0x11dc12746338002 0xda448184c901ae 0x101a06bc6690c5e)) (q (w 0x15e4180824f8122 0x1bc02885910096 0x25740bf80d70d72 0x2c400a822d03ba) (w 0xcec03c87d701ea 0xb431981a10426 0x1bd440c86290b0e 0x9c438f8773022a))) (q (q (w 0xa6c11a87d304de 0x1ecc3d6858b0bd2 0x14614080010eca 0x1324206840b08e9) (w 0x1443c1835b15aa 0x1c7c3e9827104de 0xa043b287a10ee6 0x1eb42c586690c5e)) (q (w 0x2352028c0010f66 0x169c3eb406f8122 0x121421880b10c76 0x218a06bc7730e3e) (w 0x100c15d8623061e 0xf5c1bf838d059e 0x20d450e411587a6 0xf6c08a80b11222)))) (q (q (q (w 0x35e01687a301ae 0x1602055c3690155 0x2fac36c411584e2 0x100a167c0010f22) (w 0x206431489150542 0x160423b84588543 0xe2c138826f09b6 0x1844203869112ba)) (q (w 0x21c416480350066 0x18a41b280ab0bfe 0x2ae34c86431032 0x29bc3db84390d5d) (w 0x102c05587ef07b6 0x190c07a80150542 0x25045c38587118e 0x1c7c40c894b0d32))) (q (q (w 0xa043b287a10ee6 0x2ae06583b7011a 0x2a40ac820b04c1 0x7bc1c886ed0466) (w 0xcec05540a98196 0xc0a130c7b30342 0x1efc173830380d6 0x198415e82e3068a)) (q (w 0x2b541c783db073e 0x1e0c46d835b17ee 0x2064317860b04c2 0xb3c06580a90b16) (w 0x18cc028862d011a 0x1eb43d0871f0502 0xa82028c0010f66 0x1fba130c9410162))))))) (q (q (q (q (q (q (w 0x17d2167c36507be 0x230406280bf0816 0x1dcc38f8b870fae 0x20642c3802d0f42) (w 0x984171c791059e 0x43d982810eca 0x1fbc17482c885cf 0x5241ed845f17ee)) (q (w 0x1e8421c8a290d5e 0x252c46387b7076e 0x5405886990c86 0x250440c858701ea) (w 0x1d94171800b0f5a 0x103420587b30502 0x1eec2a1800105ce 0xb2600082e7081e))) (q (q (w 0x22ac2eb80b10ff9 0x23043c842e39282 0xe1413781e885cf 0xcc203869112ba) (w 0x17fc2e2857f006a 0x3d4062840b0bee 0x161c31487d705ce 0x1e4440c8b87059e)) (q (w 0x2343d087730e3e 0x13e42a18b72859f 0x18cc0d080aa8717 0x84c16788db0676) (w 0xa043b287ad0f66 0xb2431680a5013a 0x1d94086800100a2 0x2c5a000c2810002)))) (q (q (q (w 0x1461ca82b1074a 0x2ae093812909c5 0x2fc16085ff0afe 0xe1430a8617018a) (w 0xb3e1c286cc8593 0xe3e3af87f50ec5 0x11e407a43a59382 0x11d6335877c88bf)) (q (w 0x29f223cc71b08bd 0xe02242c00b13b6 0xf0438d82c705d2 0x18543d586150786) (w 0x14602888da858f 0x1c6c2bcc58f01e9 0x206430e85870592 0x103420586991162))) (q (q (w 0x6840168591922a 0x184438985788c23 0x103433d8b19058e 0x161c30e87dd0816) (w 0x206434c891510da 0xf41f081a1005a 0x1bcc3fa86ee8af3 0x8b40f9820501da)) (q (w 0x1f4c14d826d046a 0xd4401f82bd071e 0x28a403c8149069e 0x10441aa89db00a2) (w 0x2c48a886d0812 0x8162c585e90af2 0x190c22e85270535 0x149e2c585e90d32))))) (q (q (q (q (w 0x1e545c3859905c5 0x52429387130eda 0xf5c3638a29057a 0xfbc1f383eb1416) (w 0x161c2f4820507b6 0x15e400588190b16 0x2c32102c4850502 0x103430944858fda)) (q (w 0x1c8c3ba86bb0816 0x245443687670f4a 0x49c4ae45278d16 0x165436d4579824a) (w 0x1d9c39187750b2b 0x103420583e10b33 0xf8448a868b0a86 0x150c3d74611807a))) (q (q (w 0x184634586110c27 0x150c206840b0b31 0x1666140868b122a 0x1a12319c71d0d95) (w 0x81450583fb09ea 0x13d614088190b0e 0x166634585990c25 0xaea27ac20509ea)) (q (w 0x23c5e84613924e 0x1dd459280f51282 0x20642c387a50e46 0x165234bc55d0b12) (w 0x1dd448a840b081a 0x1a2c3d787670e46 0x18cc180894e8b2b 0x282c1fd837f1236)))) (q (q (q (w 0x20644d1858706aa 0x18ce20783ef0502 0x20b42c0824905c1 0x17fc138826f0cf2) (w 0x1f745c382e3055a 0x1d9c39187750d32 0xfac31987af0f4a 0x1354140859507ce)) (q (w 0x81610284f50a86 0xab63b185670dad 0xb861c28bd70591 0x13d6170866b0f01) (w 0xd5430b82bd142d 0x18a42c384f508f2 0x2c6421a86991162 0x10c4206840b0d02))) (q (q (w 0x19ec01e858b0c5e 0x11e60b788190c3a 0x11e22cac9c50ae9 0xc2c20344798502) (w 0x21c42d885730596 0x185430b801b05d2 0x17e43d58891011a 0xf433d84790e26)) (q (w 0x81440c86290c3a 0x102c3408b19086a 0x162c3178431081a 0x774592430b8502) (w 0xc2c00180cb0d0a 0xa04102855d0b12 0x13d423a430b82de 0xf433d859508eb)))))) (q (q (q (q (q (w 0xf5c16b83fa88f3 0xf6c1f0803d1416 0xa0440c85870616 0x13d614086110617) (w 0x7bc418838b14dd 0x13d4308c0030dda 0xa04185843d040a 0xf84308803c89eb)) (q (w 0x10f4140820509ea 0x159c360430b8616 0x13d62c585e90e06 0xabc15b832b11d9) (w 0xb8215bc9b70696 0x2f5c2b942e19632 0xba443882e10e26 0xe1430a86170036))) (q (q (w 0x13d4156808d1632 0x22c4205840d0cf6 0x17a4340861d0c52 0x206434c89150fde) (w 0x81401e83e10b16 0x16c25842ad8502 0xadc15e80f50fea 0x236c1bf841285c3)) (q (w 0x161c065828105c2 0xc42170c8190c52 0x6341a7843b0d1e 0xd2e15b80f500b6) (w 0x236c0538a2d16b1 0x1d8a1a5c0cb0696 0xd541a5875f05c2 0x20643f785e90b0e)))) (q (q (q (w 0x414080030b16 0xb86102830b055a 0xd2e15a836d0c25 0x2d640a482350749) (w 0xf5c0538295057a 0x32c17083db07f6 0x81414082ad0006 0xb863458858855b)) (q (w 0xa1d2c5990559 0xf841d240038152 0xc2c1568003007a 0x156a054c281040a) (w 0x8160f982070406 0x1df2156cab90ead 0xe141648407060e 0x1eac23a85908593))) (q (q (w 0x102c33d85750592 0xb4570803d058e 0x161c05480df0082 0x22c440c86290c3a) (w 0x24543f7831d0d32 0xa042c586811632 0xd3c4ed8050858f 0x2a406f804115c2)) (q (w 0xb1e16387ef06aa 0x3421f828b0ab5 0x28a453e81590372 0xe5449882b90752) (w 0x276c1fd80511566 0x36c1f0803d0a8a 0x405482c701be 0xc4423c42c78502))))) (q (q (q (q (w 0xb941df82af0736 0x18742c3803d057a 0x1a6445888190c52 0x19ec23a430b863a) (w 0x18742c3803d0816 0x1a6445888190c52 0x5bc18582b7063a 0x24542c586811632)) (q (w 0xfec3f783550016 0x2a4163809d014a 0x1652185c0010502 0xadc17282af0622) (w 0xe145eb82c8874b 0x3d4033858e8593 0x25041d282c90f02 0x161c2bc840b0cf6))) (q (q (w 0x22c440c86290c3a 0x1fbc18e83550d32 0x162c3408b19122a 0xfec005830b0342) (w 0x2a4163809d014a 0xb26140803d0002 0x8d40a4829b071d 0x17a415e8b590466)) (q (w 0xf6414080a30b16 0xb1c05282c9013a 0x48402c42c78152 0xb263ec863a80b3) (w 0x11e02380410ae9 0xc2e3af8a950ec5 0x150c3d7877508bd 0x169c345857909aa)))) (q (q (q (w 0x1a643ee8b190aba 0xe3e01e83e102de 0xb840e280470909 0xac415a871485c3) (w 0x114411a851d0a12 0x29427c822d09f6 0x150c17080a3013a 0xa0401e83e1071e)) (q (w 0x10f416380a90002 0x2a62cc82c6813b 0xa8420785430d2d 0x2742ae85a71416) (w 0xfac1f3816f058e 0x103c15040a98152 0x15742d38a0b05c3 0x2740e285271802))) (q (q (w 0x416380a90a86 0xe2c5ac409d8502 0x276240809c8153 0x1eea163c10d0eb9) (w 0xc04469438b8a86 0x1e0c1ba834f119a 0x2e04335805b0d72 0x252c2c38655104a)) (q (w 0x1d9408680011032 0x1edc3d6873b0502 0x247c1c5438f813a 0xe3c1408765021a) (w 0xe14527438b813a 0xe963c8838f8aea 0x5241ec82bd0fe9 0xe943578a29078e)))))))) (q (q (q (q (q (q (q (w 0x2c431486431162 0x10e44a088190d32 0x18b43d687a300f2 0x71435c43bf8f6e) (w 0x20642c384139356 0x1d9408683bf0f06 0x274000838b0502 0x43403c80d6877f)) (q (w 0x169c20940d789aa 0x35c3c189210c56 0x4342078bbd05ce 0xa043b285430f76) (w 0xe2c1df8001013a 0xe9206bc09d0c5a 0x161c314882500b6 0x1edc14087651442))) (q (q (w 0x2c0c02c42e7813a 0x71421c834b0d5e 0x1eec37a81b9060a 0x22c413682730812) (w 0xb8c15082e10c86 0x32c08687a30d32 0xe2c00087b705ce 0x1eb4140876501ae)) (q (w 0x1ff41334059813a 0xa862f785dd052e 0xf7436f8a1f0789 0xe1426b8bc90586) (w 0x2ce2170c8190c3a 0xb9e46d82e386fe 0x18a417087910196 0x1edc02c87831032)))) (q (q (q (w 0x4343d687a10e3e 0x35c04682810eca 0x2ef43c84059813a 0x43402c80030a86) (w 0x2c140809d0eca 0x2e62001c38b01ae 0x1c583405982c2 0xb860038a5481af)) (q (w 0x13dc2368adb045d 0x113c269422f94f6 0x4c453d4305889a 0xe2e16c8a71149a) (w 0xdca1d2c5f11471 0x141884045808a 0xefe2418a3286e7 0x104e5b38483141d))) (q (q (w 0x1cfa21dc4cb0ab5 0x24843c2445f903a 0x9401083d688db 0x11e605b86da88eb) (w 0x12063a480b70da1 0x100a242c0610d75 0x2b0a258c0f30c4a 0xc1c43986231406)) (q (w 0x23fc20482608997 0x13d62a18aa709af 0x70c0b78aa1015d 0x135a27ac4f5180e) (w 0x23fc50644d78a86 0x135c20481370a86 0x135e0e2816e826f 0x4de27a81d3026d))))) (q (q (q (q (w 0x1ab227ac4cb1325 0x98227bc7570236 0x7040b745098ac6 0x149e20485088a3b) (w 0x1b522bcc1070d95 0x132c196458f820e 0x15e42b1858f06b6 0x13d2265c4090a4e)) (q (w 0x1ed45f1835b0f16 0x102409b84cb0f0a 0x41436844cb8a86 0x13d61ed8944820b) (w 0x2452293c7e90f69 0x15e41ed840917c6 0xd6c5aa842c8b23 0xf6c20484f50b1e))) (q (q (w 0x4dc5f185910a4e 0x132c1ed85430812 0x132e2888990826f 0x13d61ae85cb1355) (w 0x25c2293c6450805 0x2de447c458f891e 0x235c42a89208b23 0x4344bc84048b2b)) (q (w 0x4fc2268a268b33 0x9cc45e45cb8896 0x15b42b887608c23 0x18ae2b487828c27) (w 0x5ba316c569166d 0x7046034633830a 0x1a1640f87608c8b 0x2ed2347c5630f09)))) (q (q (q (w 0xe4c116469782f2 0x2b1c065812c8727 0x77445f412d8466 0x58c5338233046a) (w 0x1b060108ac88d5f 0x158c3d885cd0f71 0x123c2a046cd8ada 0x4f4247825d0e56)) (q (w 0x7b460545418b9a 0xe4e1c984f88dbf 0x204a377c96f06a1 0x40c44646f5830a) (w 0x1c7608186aa8e2b 0x2b8c4b68005152d 0x1cde1618b0e8e57 0xe2a39dc06101ed))) (q (q (w 0x1f9c1a2447588ea 0xfa41f685fe8edb 0xc1c0c288488ee7 0x94c578853c8eeb) (w 0x1e360f58b588f17 0x131a3c8caf30f1d 0x18bc33484330642 0x33439e47bf86c2)) (q (w 0x1f2e40387b68e7b 0x10ca3e8c06d0689 0x15fa3eac357081a 0x69c07b47d98166) (w 0x174a0d3c05f01ef 0x3423efc25315e2 0x6923f1c0050016 0x1da43db47e782da)))))) (q (q (q (q (q (w 0x1fa628989908ed3 0x23a23f6c19f134d 0x1f9c5c747f18396 0x1fee08386d68ff3) (w 0xa023fec81b01f1 0xeb429d47ff93e6 0x11a416881750576 0x2bac36b41758916)) (q (w 0x15a436687b6900f 0x4be03c812e8d9b 0x1b1a40ac0b90d8d 0x1b0406848178206) (w 0x138c31384068d83 0x206e0b1846e8c4f 0x1d8a40ec61d0c2d 0x8b439f481f94be))) (q (q (w 0x101a410c0b1018e 0x28d425946258c4a 0x213e0d4816e9093 0x21560068009165d) (w 0xce242bc5711569 0x1aaa42dc30f0aa6 0x218e55385711706 0x215c437c1b902de)) (q (w 0x14fc29e848f16ea 0x14e45ba8856911b 0x2a7c2468891896e 0x207c3af48ad91fe) (w 0x3d42d086430ae2 0x107c02d82bd0192 0x27f42ad818d0cc2 0x215c129820902d6)))) (q (q (q (w 0x11c44a88695116a 0xaec25a84d30a66 0x233c47f8179115a 0x21bc441888d16f2) (w 0x5ae30988ff0a86 0x1d7c3b1821b0e7d 0x66c42b481f8ae2 0x14f4483886f8412)) (q (w 0x23fc0b588830a26 0x22ee266855a911b 0x220c2898539074e 0x8721d3c8ff0c26) (w 0x1d8c39f84390cda 0x14e423885710ebe 0x19b6058853d046a 0x2f9421c89770b41))) (q (q (w 0x15c43af87630dca 0x94c42b84b7085e 0xf3c05882bd0cda 0x150c44683a707a6) (w 0x14e4483853d08e2 0x184c44185130fd2 0x5ae47f816b0562 0x1412158c32914c9)) (q (w 0x7ec1c1850b047e 0x138c26f821d0322 0x231c2c1867304d6 0x7942cf85a110a2) (w 0x2dc3b180f30872 0x23fc2a3873f0a86 0x296211fc7010eb6 0xf64417822b13ea))))) (q (q (q (q (w 0x116c15e8149100a 0x814411432988b2 0x19242d382b101e6 0x215c3c683950652) (w 0x218c21c816f0372 0x14dc23885430ec6 0x1d7c269823f091e 0xfcc46788ff12a2)) (q (w 0x1b1c3ae8a2f0c26 0x147c0b58aa70ae2 0x4fc0a18856840b 0x12d4102423f828a) (w 0x8fc30988ff145e 0x1d7a0b5c88302d6 0x144c53a42058ae2 0xdc447f836d0576))) (q (q (w 0x156a158c883047e 0x120c26685330e56 0x22442694329891a 0x23fc0b5886f0652) (w 0xdc644182b102f2 0x14fa185c5710615 0x19d45e643cf899a 0x15c43b1873f0872)) (q (w 0x6e40b78225030a 0x81429e851510ae 0x25b424783011526 0xf3c54f89a709a6) (w 0x23fc15883710b66 0xac6309888302d6 0x21ba1b8c5710ec5 0x1be415843cf82f2)))) (q (q (q (w 0x150c0d88ace8a0b 0xaec1d685d3116a 0x120c4d387ed096a 0x8fc441896d069e) (w 0x23fc0b582b10a0a 0x120c5d884668a17 0x19b62a188fe8c93 0x2a140d085711081)) (q (w 0x147c25f825316ce 0x156a33ac23508a6 0x215c395c4b70336 0x52430f85d10cea) (w 0xdc40ba84690c2e 0x192415e866d0556 0x2a4c1ed84830ba6 0x23fc1b687c502d6))) (q (q (w 0xac411f88cf075a 0xeb439588fe82eb 0x134429d461f8562 0x8240bc88568c93) (w 0x19d4267855a8ceb 0xeb43e2861f0c92 0xac411f850b119e 0x133e309888311fe)) (q (w 0x14c424781d50ab5 0x23fc1b684b509a6 0x22d432441d58562 0xeb40b5831113a6) (w 0x1d7447381d50576 0xa3415884cf0a0a 0x11c01f88ff01da 0xebc188800502d6))))))) (q (q (q (q (q (q (w 0x239c0d081d50576 0xac426785050eba 0xeb407e86e4875b 0xc4436389d306aa) (w 0x5ac3ac861303aa 0xac4267875d11ce 0x75644181a10a0a 0x104408988210961)) (q (w 0xa2c10183850dca 0x150c2ad853706e2 0x215c25a8b7515b2 0x274c0dc81bf0622) (w 0x1aac0b5875911fe 0x141415884cf11ce 0x184c3ae81d502de 0x3f407386e48227))) (q (q (w 0xfc02386c70242 0xdb41d78311000a 0x184c08983551006 0x133c473816b0eb2) (w 0x220c3ae85050562 0xe1443c40478ae2 0x26dc15e854306e2 0x2a4c0ba89a7096a)) (q (w 0x5ac47f88830c26 0x133c18082b107b6 0xdd43094047808e 0x8d440f40e7808e) (w 0x215c4d3853d04a6 0x72c0e2816f1106 0x155c2a984d302f6 0x39c47f8543008e)))) (q (q (q (w 0xf3c2ad40fd8c26 0x72c42b8b750a7a 0x3f444181d111fe 0xed2089c613008e) (w 0xaec29e820b074e 0x12d42ac855110ae 0x7444568113096e 0x23fc02380fd1106)) (q (w 0xc2a07ec613047e 0x5bc51d8a270cb2 0x185c0e284cd0c36 0x26dc51782bd1526) (w 0x128c25b84b510ae 0xf6c11f82ab01ce 0x23fc2a1837101fa 0x184c023888303a2))) (q (q (w 0x2a6c1b98a5a8227 0x20120b5c9b7145e 0x209c22c805b057a 0x197432b85c10c86) (w 0xce4042834e82eb 0xad40ba84a10602 0x5bc21c818502d6 0x269c0e28471040a)) (q (w 0x220c1b8811309a6 0x39c47f8543008e 0x21607e8613047e 0x16c0c280c90bb5) (w 0x10740e2834f02de 0x3f437c808511ce 0x11c0738613047e 0x15c43ab404791fe))))) (q (q (q (q (w 0x27dc30d4085808e 0xb0c4f487bd0946 0x109c49040e78872 0x191c30586291586) (w 0x3f621c808508b2 0x12cc32f8a050ae5 0x2cec09281870306 0x191c32086290caa)) (q (w 0x79c3134113860e 0x60c42441758712 0x2e8c49041d5830e 0x162431482b184d2) (w 0x75459d865d0cb6 0x1f0c183854702ea 0x3f415282c50226 0x184c25f88ff0a8e))) (q (q (w 0x1d6a07ec439010a 0x61c15841138ae2 0x17fc1c18406854b 0xafc15281750afe) (w 0x1f0c22d8459003a 0x162432186290f82 0x126c32e86570cb6 0x134c238853101fa)) (q (w 0x2a4c5178313096a 0xf6c47f843901ce 0x44c441823f0c26 0xdc2073c085060e) (w 0x81447f80e70a86 0x28bc5d88a3281cf 0x39c24189a7096a 0x184c441804711fe)))) (q (q (q (w 0x7942dc40e7847e 0x15c450440fd82a2 0x1dd40424113808e 0x812152c0e706aa) (w 0xd0415e82c3053e 0xf6c2a18371070a 0x220c1f98a9306aa 0x8fc0738377060e)) (q (w 0xa7e042861311fe 0xa7e14f866d0555 0x215a089c2a50226 0x13440dc81bf15b2) (w 0xcc4309888311fe 0x44c0b7829f06f6 0x8fc07387c505f6 0x2ec39f4047808e))) (q (q (w 0x64c13440e78d8e 0x1fdc22f4113832a 0x8fe2a885388327 0xa7e4c889630a71) (w 0xa961a1887f1355 0x1aaa158c94d0685 0x1840b781c50ae2 0x261a15fc61300da)) (q (w 0xb0e247887d0556 0x128418b87c303a9 0x190c16281750936 0x28f44d984390caa) (w 0xdc42cf85a1177e 0x151c183866d01ea 0x2fa415f84bf11fe 0x184c241820508e2)))))) (q (q (q (q (q (w 0x198454941759106 0x26cc15e8407070a 0x11c0ba887d06e2 0x167c43b88ff1106) (w 0xc1c5f482bf01ea 0x11c47f85390a26 0x3d2023c1751106 0x11c04241758c4a)) (q (w 0x16dc155867e808f 0x6e4396829b0bd2 0x1d5c38381cb09ee 0x14541618483008e) (w 0x2d8c11a89910a1a 0x12d416880dc810b 0x2d14007800d0012 0x21446787ed134e))) (q (q (w 0x1fa416184510a2a 0x8fc26940859322 0x116434f849a81bb 0x1a644a586430caa) (w 0x2c3c2a188e90872 0x11c402384a3096e 0x2d82102c0dd091e 0x262c11a829b0232)) (q (w 0x190c22d81510c62 0x270c2c586990bd2 0x340078471008e 0x23a421c8ab50012) (w 0x42414d423f8a86 0x22c422d84df042a 0x162c34c85e90c86 0x14f427d898b0c62)))) (q (q (q (w 0x10e455a8471008e 0x3c004854311d2 0x12fc182848f001a 0x8d408d89c0857f) (w 0x8fc0e28011057e 0x340048ab5161e 0xc1425f8047001e 0x2702004c0dd091e)) (q (w 0x3e0238235154e 0x46e289885b0575 0x72c08d800f0a79 0x8140048139033a) (w 0x3e18280dd091a 0x190c22c82bd1111 0x1d7c3b184390d32 0x3742388047001e))) (q (q (w 0x242a181b90396 0x20c44008328801f 0x46e4a3854315ee 0x1d2a0cec48f04bd) (w 0x1384102c43903ca 0x26c44d80ff09ba 0x26e1e9837f014a 0x26c0588aa701e5)) (q (w 0x144c15d83511532 0xc140ce853d09f6 0x161c34c88b1091a 0x217c413805b1032) (w 0x3c08d816f0d36 0x150c06e81cb0372 0x3e02380090336 0x11640a884390e9d))))) (q (q (q (q (w 0x2bac369409b88ba 0x26c3af80ff8e96 0x209c02d8351057a 0x1a6434d864310be) (w 0x374238804702de 0x26e00485430372 0x6e40cd832909e5 0x1c04d81f30d2a)) (q (w 0x3740048543001e 0x3e26680dc8013 0x63204dc04704c1 0x32404d411b80b6) (w 0x3c2ad8409083a 0x145429e82090652 0xc1406e848d0012 0x11c4d14009810a))) (q (q (w 0x241ba8355154e 0x26e2288a76801f 0x37613688ab16fd 0x374146888f1569) (w 0x2a9c483826d008e 0x14f41ba8209046a 0x3c204809b0876 0xf8c3f740098012)) (q (w 0x43c2c58610801f 0x8d421786cb0dce 0x12dc29c853d091a 0x26e2c78bff0e0e) (w 0x37626f88b10d31 0xe143bb86711281 0x1a6452186431162 0x1e040e584f70872)))) (q (q (q (w 0x1c1c04d84fb0a1a 0x1d5c023858f17fe 0x26e04280090efa 0x13ec1bf829f0eed) (w 0x22c426f84e3179a 0x1e040f284390d32 0x26c3a1877d0a86 0x21602380850012)) (q (w 0x43e4c682f508cd 0x20a20cecbc50ead 0x8fe34d89c1114a 0xd1a12fc1031139) (w 0x98630580f9077a 0x1282146ca811295 0x3e214fc1250252 0xcfc1e242bf80da))) (q (q (w 0x1a6a07cc40701f2 0x127c34d42c38c12 0xbd62078430858b 0x75a104c2090e65) (w 0x2f3a17dc13d0282 0xd6c21a430b84b6 0x85610a82ec8653 0xb12176c2f106a1)) (q (w 0x103c4d142c5860e 0xcc61c28b3885e3 0xd42fa43418e86 0x100c20280910732) (w 0x3d400a8629170e 0xbbc4a088190b0e 0x1d7a1a3c9a3122a 0x60c46243719302))))))))) (q (q (q (q (q (q (q (q (w 0x3d41348033002a 0x214440c85871282 0xf7c2ff43739296 0x184152437b87ba) (w 0xe6627e8952854b 0xe9e1b1836710e1 0xa921d6c8fd008d 0x1ad43bf8745060e)) (q (w 0xed6546888a854b 0xef606580cd0bf9 0x227a1e2c0471295 0x190c22d84711476) (w 0x172407d80f30b42 0x52405881b51796 0x81c5e543cf82b2 0x95c58d822d036a))) (q (q (w 0x1ec421c83cf113e 0xf3e2a281590f52 0x2c6c0da85151795 0x15141e7828104ae) (w 0x25ac2ae43cf82b2 0x117e0f2895c8877 0x2042246c2ff0921 0x1286148849f808e)) (q (w 0x20e4133826f0af5 0x15742c485491282 0x1ac258c291008e 0x1284138823900ce) (w 0x162c2f482990536 0x22a259c291008e 0x2dc4a0408b864e 0x13360dc8718896f)))) (q (q (q (w 0x34206ec43901b9 0x11c40c44cf945e 0x13861c284e089bb 0xb921cac3a90729) (w 0xccc1a643a98796 0xabc18783a90096 0x2bda025c005099e 0x175a1d4c1730d2e)) (q (w 0x133e058822d03ba 0x13de31585cd0d1d 0x174a1afc35f0689 0x1a72282c2530a22) (w 0x94c0f685110726 0x142e5ab88a28727 0x1ffc479890505f9 0x58c0d881c10a16))) (q (q (w 0x2a6a286c281004e 0x6d460545458796 0x8b458f8159040e 0xa0412b851f0462) (w 0x1dfc3a286528a93 0x1c1c28a81c10f0a 0xa0412b81591636 0x294c2484551836a)) (q (w 0x13429d82ff0aa7 0x2ac436f878b040e 0x95c450851f0376 0x15441408ae9013e) (w 0x20122a8c549036a 0x228417e87ff1536 0x14322acc28104ae 0x5dc28b855916b2))))) (q (q (q (q (w 0x58c58d81ad0362 0x95c45080270452 0xa428541ad8502 0x84097450b9146) (w 0x2bdc04f878b0a16 0xa0412b81ad15d2 0x29ec5a1412f8382 0x28ec17f849108de)) (q (w 0x2ba457b809f0f16 0x6b6155828104ae 0x2c6c0d885151661 0x95c450812f035a) (w 0x2cc2097c1bb0502 0x2ba458d81b10a22 0x6ec0da812f0dbe 0x228428f85490aa2))) (q (q (w 0xd42097c28104ae 0x29b20d6c353064e 0x66c36f4087810e 0x147c0e68a6d1812) (w 0x1aea193cae904ae 0x302a286c185034e 0x29b40e682030336 0x1e4a2a4c2570a3e)) (q (w 0x254056412f825e 0xa0c49a8211075e 0x71c5a540958a2a 0x1cc02540ad839a) (w 0x29ac04a80ac8097 0x2ba4116802717c6 0x1ce09782571142 0xd4423182d910c1)))) (q (q (q (w 0x12442b6877f1722 0x24d404382ff0112 0x95c10181eb1476 0x227c039854917c6) (w 0x95c4508719025e 0x4bc44f8073038e 0x5cc5894073839a 0x4bc5f18255027a)) (q (w 0x9542a182f8810f 0x25644f812e8113 0x2b60da8b8302dd 0x142c53d81af0d81) (w 0x2c6c17f8b270922 0x145451d8935163e 0x150c155825717b6 0xeb407d80ac8407))) (q (q (w 0x1ad412b82031796 0x1cc097877f17c6 0x4bc2b68095010e 0xbfc026855280e7) (w 0x24d458f8b1b0a86 0x2662043c5151476 0x2ea41858ae905fe 0x158c286409583da)) (q (w 0x188453681d301f6 0x1cc12b82310162 0x4be0e48c0a815b 0x147c12b8ae9015a) (w 0x188415140ad80e6 0x2b4572420384a2 0x4be101812e815b 0xb52056c0ad005d)))))) (q (q (q (q (q (w 0x81c21085d309a2 0x95c11481eb03da 0x3441e5888883d7 0x80e12b88a1119e) (w 0x2c03e8499069d 0x174c28b88cf0406 0x13cc071802702a6 0x22840e981eb045a)) (q (w 0x724273402784ae 0x9e01382571142 0x9c03ecae50501 0x9e039816f015a) (w 0x2b60b481d911b9 0x9e03981cf004d 0x73c0e485c90c59 0x173446641d98b9a))) (q (q (w 0x3ec0e9846083d7 0x1734140856903b2 0xa040b7856903d6 0x9e03980270b9a) (w 0x5bc01384f7005d 0x13642a6402780e6 0x133c4a041eb8806 0x1cc0e180268407)) (q (w 0x106c08e8bda804f 0x1d64167876280e7 0x3743b142118ebe 0x10c206ec0470ebe) (w 0x28bc004425187c2 0x57405642558676 0xb56366804682bb 0x140a042c5cd0109)))) (q (q (q (w 0x15bc14c43af8aca 0xbd62b182f48797 0xca20ecc1d9008d 0x15a404e43298ada) (w 0x106e2b687be813b 0x23b2230c3050979 0x15b439a4305860a 0x12f62b885988933)) (q (w 0xf4a267c10b09e9 0x15bc2c240a7814e 0x8be117892889b3 0x752196c5610659) (w 0x2c02541d5824a 0xa4402382988097 0x13d601485448533 0x29a04ec51f0139))) (q (q (w 0x157c1cc40a7813e 0x13de1298bb68733 0x8ba281c56d17ed 0x11c5e9422f85b2) (w 0x145e1b78a308a17 0xb6400284f11499 0x59e0b38a7b151a 0x19aa256c2790959)) (q (w 0x13c607d860d0b4e 0x3ec1a184271479 0x1ba4278806d060e 0xa0403e889f03b2) (w 0x6e40b7407d804e 0x1f412b83a883b3 0x95c5894281827a 0x22e41d943a980fa))))) (q (q (q (q (w 0xece03e82570916 0x177c60584e70455 0x109e03e82570a3e 0x109c140c3b30501) (w 0x22421343b38b92 0x2240438bca89e3 0xcec031816f036a 0x21e03e8257004e)) (q (w 0x21c35a806d0a39 0x6d42784087804e 0x21c5ea80268113 0x6d442740878ada) (w 0x21e0438be289e3 0x95c1d683b317c5 0x2c6c5ed43ad80fa 0x151603e82570a2a))) (q (q (w 0xc6c018858d009d 0x164c30580810686 0x16fc5bb80b50166 0x63c0da84f102de) (w 0x1842a28173084e 0x1b5435a8be306ba 0x1bc43b78717023a 0x5241d680fb0ada)) (q (w 0x2c4a018c087004e 0x13e03e82570282 0x1cc1ed85030de1 0x95c01383a9126a) (w 0x13c1d980fb010e 0x13e03e803117c6 0x7b4039c04d14a5 0xcec09e893509ee)))) (q (q (q (w 0x95c1188ae9004e 0x13c044808180fa 0x892018c03117c6 0xa0427b8427036a) (w 0x13e03e8257176a 0x6d40b18081084d 0x21e01887928103 0x1e4c02782810101)) (q (w 0xc9c603404f8062 0x2964011818c8103 0x95c0b18b5b14ce 0x123429d408980fa) (w 0x5dc22a82070f16 0x21c044804f04ae 0x2aba0bbc07d15d2 0x25412b851f0bbe))) (q (q (w 0x1f4043808902ee 0x2ba4118809f1316 0x109a04fc07d04ae 0x56403e8095036a) (w 0x2560438089013e 0xf3a0acc9a90d75 0x27c0438089012a 0x1d14329815882ef)) (q (w 0x3ec0e081770676 0x83c1168a6d0162 0xc404a851b0b8e 0x95c5688027009e) (w 0x21c04f807d0112 0x1d141618ac48113 0x9c03080310676 0x1fbc2388b52812b))))))) (q (q (q (q (q (q (w 0xcec3a2807d137a 0x1aec35a8031004e 0x2cc2027c095009e 0x7040274095841e) (w 0x252027c0310f26 0x177c56889470362 0x29b404080050a3e 0x1f412b804f01f6)) (q (w 0x1cc3c5404f8112 0x6ec0da8ab10dbe 0xcec5748231010e 0x95c28f85df004e) (w 0x13c044800b00fa 0x1cc0b1879280e7 0xba018c031009e 0x134508404f8ac6))) (q (q (w 0x13cc07181530a0a 0x95c013833b045a 0x7240e7842700fa 0x2c2c43d40738062) (w 0x1b7c21082d508e2 0x95c28f80730452 0x16ec32181a1097e 0x109c027806d0352)) (q (w 0xc42e681c9039e 0x9c017814900fa 0x3ec0e9850c804f 0x2ba428f8541025e) (w 0x13c12b82310162 0xbe03e80310b9a 0x147c0e481cf0dbd 0xbc018807d04ae)))) (q (q (q (w 0x1ba403e802715d2 0x231c27040278062 0x10cc2078c02805f 0x4e2018c3b7086a) (w 0x28f2027c0cd0196 0x100a039c75716fe 0x3a4064407d86fe 0x2dc3a9408181f6)) (q (w 0xec07740878db6 0x27fa01dc0df01b6 0x5cc4c1408982f6 0x3ec01d8080812b) (w 0x10602080de8077 0x1fa040c4b70d95 0xd1a04fc0070016 0x265432e40c98822))) (q (q (w 0x206040874281b7 0x1dfa06fc40f0f09 0x10407640e380da 0x6fc26640398072) (w 0x4d4123829a8083 0x212a074c3f10bee 0x16c432540ed84ea 0x1f1419a412f8596)) (q (w 0x9c0a541398756 0xd6c3ab403d807a 0x1a9c2ad41538ec2 0x134c2ab846082b3) (w 0x1bb429a84f882ef 0x10f40548a6f03de 0x29bc0f7839108fa 0x72625b86d68153))))) (q (q (q (q (w 0x81e37382730ead 0x1374352858704c1 0x83e0368307078a 0x178c02d84a104fd) (w 0x5240b685ab0366 0x7ec0bf818302de 0x9ac592821d0442 0x1684428858304ce)) (q (w 0x1b7437580f30b3e 0x150c37981e50a8e 0x8961ed82f4843b 0x21741a880430715) (w 0x1e9c22c40438d2a 0xc5418f849a8453 0x5c40b6845a84af 0x73e0e78bde82db))) (q (q (w 0x1572130c3e10fdd 0x2fa40074281808e 0xd5401380470d8e 0xc6e0138be8801f) (w 0x8cc0c6850b02dd 0x3c1a8802b0052 0x9c38180750eb2 0xa602c816e801f)) (q (w 0x11c05888171139 0x9c0238afc8057 0x1c0c01480270d56 0x26ea007c00f004e) (w 0x2d043c3402980ca 0xc7e22484430f3a 0x1ad2017c02f1295 0x1402c432780be)))) (q (q (q (w 0x9c02389c080b3 0x2504014880e866b 0x1b3c35f86c90bfe 0xf7c0d583e30836) (w 0xa62c5855d07ba 0x11c3f783550ddd 0x11c0148023004e 0x5bc01e8013004e)) (q (w 0x8d419a402380b2 0x1c00780230053 0x120c4da4023800a 0xd0e1ba8964866b) (w 0xb821a3ca370da9 0x1402982df045e 0xd4a117c98f02ca 0xc444db837d00ea))) (q (q (w 0xb7400283f7056a 0xcd411789b50912 0x19bc421803085bb 0x26d423880470992) (w 0x8bc0138be9007a 0x6ac1a34031866a 0x11c2d98be90062 0x8bc16e803d004e)) (q (w 0x8d426c4031866a 0xc6c4da84710062 0x8bc0028007001e 0x13b429e4031866a) (w 0xb744c781650456 0xc41aa88a882cb 0xc402d88268063 0x8d423285e90b6e)))))) (q (q (q (q (q (w 0x14003800f02ca 0x8bc18d805902de 0x304436a4031866a 0xf401380470062) (w 0x263a018c335045e 0x3ca018c0310556 0x1b6a0b2c3af0f9a 0x8446441ab921e)) (q (w 0x2b428582328457 0x5bc018802704b2 0x8c2056c22b00b2 0xc411580ad02ba) (w 0x8d416440ad80b2 0x1d74450831b086a 0x11c39e83db145e 0x2b41b68355004e))) (q (q (w 0x26c4f88c0282bb 0x9c023833b07b6 0x574007831b0fde 0x1c00280ad06aa) (w 0x6a2056c027008e 0x17040a484930446 0x11c2ae89150462 0x1cf41ed80cd004e)) (q (w 0xb8401880ad0046 0x2e6c0568023019a 0x22da018c027008e 0x8e0118075019a) (w 0xc401180291141 0x9c1404023815a 0x164011816e8053 0x145c5f686aa8047)))) (q (q (q (w 0x1cf40668a7907b6 0x8c3ae800f0ec2 0x9c0238007000a 0x1d82007c31b015a) (w 0x21b2011c6ab1206 0x14942f34031847e 0x125203ac88f122a 0x2e32056c46902fa)) (q (w 0x6144138813173a 0x2dc10e415d96f6 0x2d14457421d8d7a 0x1344176422389ce) (w 0x8ae16c8a5714f6 0x14fa117c1ad0575 0x59a11fc48f02f2 0x2a1c1174281950e))) (q (q (w 0x1814551422f85b2 0x4940948b3a8593 0xb7e2b182f085bb 0x1eda176c4870865) (w 0x1fec0e442f196d6 0x72616a80270e9e 0x4640e48047096d 0xc6e36b81c90ec6)) (q (w 0x120c3f68a3b11d1 0x1a2c3dc85670f6e 0xaac2ae893d0be2 0x7243b18119008e) (w 0xd1e0e887f0866b 0x17ec498818b0095 0x5041298b270462 0x3c04d8169068e))))) (q (q (q (q (w 0x1ee42b387b703a2 0xcd42c5868b0bd2 0x464023879f06ea 0x12e19d81c90ec6) (w 0x10341b281150bfd 0x1fbc12382430816 0x1ec44e08379122a 0x1e743b8871b0096)) (q (w 0x7243b18119008e 0x106c13880e88097 0xde42c582430bd2 0x1e743b8871b1382) (w 0x7243b18119008e 0x3a61f783ed07d2 0x25d429e80a70c99 0xebc3b140a796c6))) (q (q (w 0x17c401441698392 0x1ee4053823502d2 0x3a43d8809b047e 0x2bcc1f7878f0f6e) (w 0x46419d804b07b6 0x1d3c0e487630dae 0x9c43b140298636 0xd642ff404b8392)) (q (w 0x1dcc48a87ef0816 0x26e40c88430faa 0x11c3b1804b0fa5 0x26842c0404b8392) (w 0x26c2c585e90e36 0x11c02587710f3a 0x1b5c08c80290f02 0x2702014c1c90ec6)))) (q (q (q (w 0x11c01480a7848e 0x7243b186d70232 0x1dcc19180828053 0x164c4d187ef01b2) (w 0x102c48a40839032 0xd8c1b387730bee 0x12c2c081350106 0x1dc438d89c10486)) (q (w 0x1adc08c80470f3a 0xa436b81c90ec6 0x91c08c89c08053 0x11c3b186d70052) (w 0x93c4a040298392 0x3e2025c8190c52 0x2a42041c387017e 0xa43b18aab0386))) (q (q (w 0x1fb4241810e81b3 0x3e6100886881d3 0x5a61a980491165 0x1fba0c5c7d90ee5) (w 0x7263fd82d50f96 0x117415e8a4d0f21 0xb5434c86430292 0x96c47b424f87b6)) (q (w 0x6ec3d888e90992 0x19a401481c3036a 0xb543f783db0b16 0x23a218dc1c90ff6) (w 0x11c40bd84c90b36 0xc8e01489350a7e 0xc8c19aca390f71 0xc6c3b189c1046a)))))))) (q (q (q (q (q (q (w 0x1fec3f783db0392 0xb542c586690bd2 0xc6e403874e8393 0xb542c585e90669) (w 0x26461043238ff6 0x2660a081f30146 0x145451d88bb09ed 0x299c116809911d2)) (q (w 0x250204cc02905f2 0x9b404c80b10ff6 0x245420489c1046a 0x1fec16a87d3112e) (w 0x27043b4831b0646 0x276a04cc7fb05aa 0x93a051c7fb05aa 0x8b4238864d0016))) (q (q (w 0x2ffc29f853d15ee 0xa453387ab07b6 0x270411a80a305e2 0x72404c84230646) (w 0xa618d87fb05aa 0x2660b081630139 0xa60e4802901b1 0x1ca2051c2c306bd)) (q (w 0x1e2a06cc027035e 0x50640d8163009a 0x1d644a483db0f15 0xaf4023814114f6) (w 0x1ca40b182ab1036 0x1cea0a0c0b1004e 0x15742d386c70206 0x1344355834f0eae)))) (q (q (q (w 0x2c40a08495038a 0x219400580491452 0x11c02280d9031a 0xaac41f81630eba) (w 0x1c7206cc0270e52 0x26a20a0c89d00ee 0x11c03c8757154e 0x71435580b11116)) (q (w 0x3641558089092a 0x586013872902c6 0x1d6436383e50e29 0x2ad40b0813b0196) (w 0x12540e281b90d56 0x58c40d82bd0eca 0x16c15583b50112 0x9c39480d91116))) (q (q (w 0x2adc0a086c68277 0x58c01380470196 0xd7a0a0c0b100b6 0x1d5c35581618592) (w 0x504381807900e2 0x84c09d851f1082 0x20fc2388453008e 0xaac1da881b057a)) (q (w 0x1ca406c888b00b6 0x2e412f413b804e 0x5843ab8a7b0eb2 0x6dc3b086ab0d8e) (w 0x21a41008ab50082 0x22402d813b14ce 0x11c415e80d91116 0x11c155883f1036))))) (q (q (q (q (w 0x9c39481630eba 0x7bc01588688113 0x22403d80790e06 0xf0a015c0270e52) (w 0x26fc37240b99646 0x150c09b87670072 0x82c36387e30206 0x1fc0dc800d0c42)) (q (w 0x1d5c355875d013e 0x10206cc0270042 0x5f406c88690402 0x224355802b0eba) (w 0x366013872902c6 0x40c09b803900e5 0x82c43486c70fc6 0x6e400681ed0c42))) (q (q (w 0x221c012807f037e 0x22404f875d01b2 0x1aac015872902c6 0x7b40204025804e) (w 0x1d74012803996b6 0x9601380890e52 0x11c23888091545 0x28a020c6ab0ec2)) (q (w 0x11c0208887057a 0x1d5c01287610e52 0x9601386ab0056 0xae0af81790d05) (w 0x222c0cc808903b6 0x1060138729004a 0x2c00288e101a1 0x45c192400b8092)))) (q (q (q (w 0x9c023835d07de 0x1d94355800b0eae 0x21a405886c70a0a 0x1040df8ab503da) (w 0x224012888b0332 0x940c680270e52 0x96013872902c6 0xf0a020c0610ead)) (q (w 0x10dc30e852b067e 0x2c3ab8ab71032 0x11c05886c707ca 0x58c08d800502fe) (w 0x1ca4012805b1116 0x622039c0270eb2 0x222c0448869012a 0x76a03fc0270e52))) (q (q (w 0xac0138ab50a0a 0x1403f80730eca 0x222c0cc80890236 0x1ca40b1802500b6) (w 0xb64020402b804e 0x1ce013817b110e 0x21a4096800b0081 0xac0398ab503da)) (q (w 0x9402d888b0332 0x9c39481630d56 0x36c59d400b8112 0x238409b87570076) (w 0x1c4445817f0092 0x2c431080cb00a6 0x2b421b820b10d2 0x7b45ad825302c6)))))) (q (q (q (w 0x6dc0de8ab50112 0x2c0138729038a 0x169430e80b8804b 0x943ac83e51032) (w 0x8d412986c70eca 0x7b44348b5b0162 0x11c0db81bd156a 0x2c04480270e52)) (q (w 0x960cd828e8017 0x2b0a015c1dd16b5 0x1db439d403b8586 0x9c2ec404180c2) (w 0x102c206887080a7 0x1fe2a1802880e7 0x19640f281e302b9 0x157434d82770b82))) (w 0x1b642e686d48113 0x4ac5690ada 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150666050926625734784),(1,9150620989089882620032),(4,76473745654660274002067534),(5,127005874454574),(6,1026919682631073931),(7,136903090692231),(8,657604719695413264),(17,106394327428013047157358624),(18,138551351550132),(19,1581239),(20,1982578),(21,1040432681274695731),(23,576524531696066610),(24,4722911480552333254688),(28,73451135912689120964960431),(29,70374113534022),(30,1753174),(32,827030392408698227366784401425),(33,8523368657784785199302),(34,1089998118584770729),(35,1572993),(37,70373710495763),(38,119310837670039),(39,968374536809668746),(40,73148498557346151113310342),(41,14362877975),(44,113811735830663),(55,282280555275775397087943393303),(57,1747451637242855490),(58,38690238458672697787777056),(62,23221395548),(63,2072690),(64,927841587387023392),(65,12766687287315572318227),(66,1139547611097399374),(67,138550679928855),(68,38690238422629606446456866),(69,7564079388915934544008),(73,1080994214375129232),(74,139101173981208),(75,66498742345067554189582476),(76,100617059360889),(77,123315156417578443341037593),(78,126456119214201),(83,576496489183051801),(84,1094492920844050579),(85,203417369329699),(87,3154378766),(100,4722816879118547943453),(105,14362787991),(106,1657386792527913033),(107,1089971726882881671),(110,8929260065150619615282),(111,138552290287694),(113,1080977167783157775),(114,5301985312),(115,864791189852258327),(116,75264524642109967228846253),(118,4722929492202868973600),(123,211692274378260494),(124,8523229028602338467990),(126,35063091983885840643645482),(127,126456051843137),(130,15368462369),(135,8560329705974331482318),(137,21073076269),(138,123616354697178089397747746),(149,91819019944070),(151,893896075285153764909821575240),(152,124804368777350),(154,14905419600110310195234),(156,8892375604000712237256),(163,194621209362531),(165,14362787926),(167,13208413748962376736809),(169,1080977173152145472),(170,10846928735012546469894),(171,91284746525816695866867752),(172,626472924403067043765989015740),(173,1121523315976298665),(178,562985691307573270),(179,571997215260460432665081200814),(180,113812742430862),(181,75264118800224598531629260),(182,1612345298024603689),(183,1425454),(186,45084943056910),(187,132506722214096),(197,2028461336664185536115473922473990),(198,96218408665226),(201,136352328237113),(203,1135012665119735840),(206,9150512907648506642489),(211,211692274378260497),(213,1288168040215273504),(214,113813212414094),(231,132506386440372),(234,307042983687456035719006535686),(236,16174653486),(244,11289920813158069854226),(245,114860718573301960121221171),(248,1040449725382910156),(257,828762945340538912),(258,1035927977571672115),(259,927847086824210493),(260,136904768463029),(263,105558955384879),(264,111834567574430449008115762),(266,59822521210098784730594229708680224808),(269,517970585754984495),(270,1139496471322951708),(273,75264524642111064458494120),(274,193528610136096),(275,126456722931745),(276,59485062437019639940397353020015870024),(277,8892371099301170503862),(279,69823399137573463825432678),(287,136905372663977),(294,2028399433919380983149711151349784),(296,12987084355170455969824),(298,626472924403031012219519860928),(299,199018181959757),(304,576527278596030496),(315,8590344239),(317,138555109081181),(318,114859759342597481028821024),(320,571996610391708742179544744038),(322,74962330121229603585056975),(326,576524531696025650),(330,1089987120582672534),(332,175926223011872),(334,139104396050625),(335,24294015011),(336,129361814882706616601772064),(338,1080977169931173920),(341,1982691),(342,8486466157489234174016),(344,360331405865254926),(345,16711983318),(347,9150670554527931424966),(351,157235464757270),(354,70375992582186),(355,15369502753),(357,846849518089030855946956030024),(358,827042477460455760500823244872),(359,1666395090958606386),(360,1121523315976560841),(361,1085481323139809415),(363,73148498539327906527953046),(366,24294055971),(367,8389263392),(368,1089989321216409735),(369,23221395535),(371,104580569867326509655572559),(374,4722875446808317394976),(378,193522435817504),(380,1089972277175771305),(381,131954281717934),(382,576949579437753854169768378502),(385,247613398214211335395356065807),(386,9150670557827942711496),(388,127007620407462),(389,1121529913448865973),(395,199018182058061),(399,203425893236837),(403,1080943082922696719),(404,1585329197147611168),(406,226507784855632),(408,190223229837391),(411,1135039612819472525),(416,12766074740593524400182),(417,1085481323206942855),(421,626472622171585122908306514120),(439,1026937277300465809),(440,886434588447054839993682411584),(441,2596396037224760757459627656085522),(443,1085492868750647441),(444,4362567712),(445,15052993573043837698114),(448,247614305056154502556540813318),(455,856724028316249778152612454487),(457,1121529913046130869),(458,134706416476306),(460,563016481593196636),(462,921139219441970303187357696050),(466,238052656554016),(467,14315123807346273828881),(471,1441220604597829664),(472,193521630511121),(478,8855405529915917942896),(479,75264524642109967430238414),(482,3408064),(483,8412692696942356586638),(485,1441214007528095776),(488,972895731106103367),(504,2434136767347830231678982132613144),(508,16644776150),(509,945861484931391577),(510,1040450275608486038),(512,9335174029561080512725),(521,9187564043226314096814),(523,183626025787462),(526,1139536064882999453),(530,105561237168192),(533,921139219441970303187357958226),(535,9335151509361906786461),(541,576490992228941846),(542,1884387),(543,1941713),(559,70376462147626),(562,1441214007528063008),(565,503638508511097500995821946896978467684418),(566,1558384023360733276),(570,8523368657784717566090),(572,138546787049495),(574,8966158069548157690003),(575,13282160193960348811304),(576,15369420823),(578,1134986279256711183),(584,1080992019110232232),(587,126450683011095),(588,508963938403745824),(591,12885164046),(598,1711438235534524461),(599,1089998117913944265),(600,16616688747294118882158346825508143110),(601,30226060373202688702431264),(603,70372435427353),(605,131957301805228),(606,50582904193089),(613,9187573055923462799541),(615,70374918840337),(619,16174424110),(620,4169432579004432842784),(627,1026919682631073959),(628,12080971809),(629,113812742193227),(631,307042983687456028022492430370),(634,126458401448087),(635,76473745650164369345388712),(641,62128313196576),(642,9187573055923462529205),(643,297140974714950986839901093940),(644,118205889347616),(652,50582904119325),(654,12953198638),(656,13429788193594314154028),(659,50583038296106),(661,70375321452586),(678,208915598835772),(682,1139547610493198520),(686,3539072),(693,66524816007200),(697,14351864145614343323654),(698,8486466158039661658246),(699,14499438098204019736582),(700,13825064993),(701,14315123789751604543522),(702,14942159955973048975366),(703,15089733908562725388294),(704,15089887040847405711394),(705,3449143),(707,3514655),(708,3547451),(709,3383424),(711,1121528812863414441),(712,9187577558973267247304),(714,563012082002944060),(715,118477903405421912725274630),(718,3383583),(722,576527279736946744),(723,3547423),(724,9298276032309361516649),(726,14794739135668052885538),(727,14499591248083033849922),(728,3187015),(730,3186983),(734,211690075355004942),(736,3547439),(737,282280554095039643588122443794),(741,127008962429102),(742,139104932995265),(744,3547447),(745,1121530463808970936),(746,3383611),(747,8590426162),(748,14362787863),(758,111830102944390724457275474),(760,3547457),(761,14647165200672710262850),(762,2028448957264014187361744988487686),(763,14942313105852063088706),(764,1035908187906162790),(766,1080944184179867760),(767,15052993570294320398402),(768,810742502202245153),(769,8855432564711244300430),(771,1896078671618916402),(772,3481935),(773,3514703),(778,1540294300385599510),(779,1540294300385599558),(780,3449175),(782,3514711),(785,3383643),(788,3514715),(793,1425451),(795,3023201),(796,1585333594590093344),(799,224308023312483),(801,3449191),(802,12953444385),(810,3416427),(812,3481963),(816,1089989871509602502),(819,175930249584696),(821,157235464757280),(825,172631043571767),(829,1540364127829688387),(834,1080969474155085885),(836,70374650404881),(837,8389328928),(840,8590426154),(841,1540278906819895321),(844,3440768),(845,3473536),(855,571983612963129092403693584416),(880,563012077975904270),(890,166033168457775),(893,824241204979908742),(895,819735405792378934),(899,927840490828922958),(900,11806492703664235683872),(901,963869287847886934),(903,1135039612819472588),(904,396364600662482976),(912,1139547609419489461),(914,1135006073687965820),(919,391843957598208032),(920,1135024762164027481),(923,69519876230419213707763783),(924,116009685147786),(930,131955220938833),(966,968375087236817043),(990,12618090917005236035663),(995,113813011112078),(996,819754099772031030),(998,2629919),(999,2941231),(1000,1504246261309030447),(1002,1585337442880823328),(1003,19193667606),(1005,4722659247633897537550),(1006,3449209),(1007,9187564043223428407462),(1008,193519952724033),(1009,14362534027),(1010,2892063),(1011,1360118426701742121),(1012,9335174030110903435477),(1013,576527280542253112),(1014,1121528813870252205),(1015,70374650413088),(1017,3481959),(1018,576523981134807078),(1020,50180425894265383714990095573509816354),(1022,8590114830),(1029,70376328331344),(1030,13624746122),(1031,29058400270),(1032,8590196750),(1033,1360143716006092842),(1034,105558955261975),(1036,3506304),(1037,1040455772025577647),(1038,1932107467966832710),(1042,19193667598),(1043,20267261966),(1045,15200662114419358572576),(1046,2454431560583041301546289728946210),(1049,1711436585998581813),(1050,113808983597131),(1051,20334247950),(1052,14351864157160289263626),(1053,576496490458202144),(1054,8523422700980246069390),(1055,1044962122311065775),(1057,3514721),(1058,414379548592275488),(1059,68724845977632),(1062,75264044819574826139541676),(1064,3416379),(1065,19260735530),(1066,8412526041763293757582),(1068,1134987379708313724),(1070,1040449725382910154),(1074,125356406562984),(1075,576517380843626510),(1077,3416445),(1078,66526359715872),(1080,14315123807345938333762),(1081,3383631),(1082,2892111),(1083,3416411),(1088,594273482669123684320260833294),(1090,136351656714294),(1091,1044962120432017583),(1093,1040432130981970062),(1095,576496490458316832),(1097,138548934615101),(1098,1035913683047817277),(1100,13208413754460270542886),(1102,70370891841550),(1103,16644964481),(1104,16711983288),(1106,3481969),(1107,131955691233424),(1111,1121528813870399654),(1112,3449203),(1113,113812742193290),(1114,864792844959056016),(1115,8412683685340961161351),(1120,70374918905888),(1123,3416435),(1125,136343804387383),(1126,136351119769643),(1127,1085492868750647503),(1131,1711436585461579836),(1133,8486470663288824971398),(1135,202318529044560),(1136,1040449725315760270),(1137,864776898751234109),(1141,118211594494102),(1146,1035933475129811008),(1147,136903694680169),(1149,136905573728361),(1153,1585329197147226129),(1154,1121529362552316105),(1156,819750799357165583),(1157,1540340481685913687),(1160,50582501195798),(1162,70374918914080),(1163,8590688338),(1164,1504253408134668358),(1167,8389140512),(1168,23220420687),(1169,576509136184016918),(1170,576509136184016910),(1172,1040449725517127830),(1173,1085481323206942862),(1177,576511335744552992),(1179,252231819058216982),(1180,1121523315976626377),(1181,1657386792527921231),(1184,8590196758),(1187,126455515504774),(1188,576509136654090262),(1189,3408000),(1190,22481731598),(1194,13429788193594314203180),(1196,5906112541),(1197,576509136654090295),(1199,576491542320398358),(1200,4722911466257004249113),(1203,1040445326933483655),(1204,932356186828890247),(1209,1044962122311057582),(1213,157236001693728),(1214,190223229837386),(1215,2515308503280075497729613917339700),(1216,13208413754460270772294),(1221,828762946549137542),(1224,1121530463808970968),(1227,8296332496021207130562548075782162),(1229,9150553451042149302470),(1233,70374918848544),(1234,1040450275608510671),(1235,1121528814205984976),(1243,114363102494918),(1244,1504246261309030417),(1250,19194306592),(1251,76171514199764864455123152),(1254,856689267492560260162136588294),(1255,157233854021657),(1256,12214255649),(1258,940873120095320660024565923891),(1259,1657454963591094352),(1260,517944747164434454),(1264,12323352882822146080782),(1266,1666466560019808338),(1267,14462751814677760114728),(1269,1582191371073917348503010435743750),(1270,1657393389933232207),(1276,901329760961728951386278281259),(1277,932356186829086859),(1279,1044962122311000233),(1280,7627077366491404415415201427030088),(1283,16644776141),(1290,14564376781),(1293,138548129538064),(1296,3506241),(1297,50582836740118),(1298,1666395641519685651),(1299,8560329705972183711912),(1301,136905572950073),(1303,1121521666105204940),(1308,175930249584672),(1309,1139547610493149365),(1312,100066766545042),(1313,576524531696156754),(1314,111229698818183583326920775),(1315,100065692762251),(1317,1121523315305275561),(1320,131957033582792),(1326,70376462450775),(1328,133055471313042),(1331,1040432681274695830),(1333,1139516820946133137),(1337,788210208669253766),(1341,1040455773166624934),(1343,2089335797133173826439968242941962),(1345,238047421874214),(1346,1396179110161997862),(1347,125908511481958),(1357,1035947225669755014),(1358,1666395641519857714),(1360,113259361722383),(1363,12886081569),(1364,927847080649941007),(1370,864790096045736000),(1374,16912711773),(1377,183623811194950),(1378,183623811194894),(1381,1035927977571672118),(1382,127008962691278),(1386,1585329197416046624),(1388,9335174027362191507637),(1389,131957033476281),(1390,199018853187631),(1391,68727060840490),(1392,13624369298),(1394,16913465473),(1395,62128581705807),(1405,157233853997081),(1407,1080977172481056822),(1408,8590426159),(1415,1035926881885814886),(1416,8486470661086043488339),(1420,1693423836756484184),(1422,69521130766659259036942470),(1424,62871780468301629917683794),(1426,21072592943),(1427,828762948898177171),(1432,1026926829993582734),(1434,70371898638374),(1437,199018181943338),(1443,74962256293718160435437736),(1446,13208413755560453529670),(1448,123615100178949695544115210),(1453,1040432681274720431),(1454,1121521114201645228),(1455,2064499),(1456,98967590600728),(1457,1121528813870317752),(1459,75264524642109965081100456),(1460,66526628151328),(1462,810742502202146832),(1468,16711983320),(1472,157233317150737),(1473,3154378769),(1474,131957033582809),(1475,8590565408),(1476,15053106169082238533698),(1477,828762948831068275),(1481,233653469462570),(1482,1585335795894714385),(1483,8523413693231168536719),(1486,14942159963120948363279),(1488,14362001441),(1491,12415672352),(1493,4362534944),(1494,68724845707286),(1495,50582836863008),(1496,2072803),(1497,23220338717),(1500,70376462188599),(1501,70377133498400),(1504,9335174030110903369933),(1505,1080977168656080974),(1507,74960116241692341310070841),(1509,1080962878159519856),(1510,1666395090623062071),(1515,23220338699),(1516,13208386727914703872047),(1518,10552465430855173922848),(1521,16913399937),(1524,1572897),(1529,1277985),(1535,1139547609419407541),(1536,138555109113945),(1537,138552827412569),(1539,1179681),(1540,1089975026022015142),(1544,8590647321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387278 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8c10681cd09d1 0x25436d409f81f6 0xf443e840958ac6 0xdfc30583db0162) (w 0x245c40c8ae70ffa 0x28e04a806d06b6 0x2c449488670da5 0x23dc36c40ad8ffa)) (q (w 0x10b444c845d07b6 0xd3c1a98355057a 0x54410f8235012a 0x16c07888e10da6) (w 0x18a42028301015a 0x1744321837f0c5e 0x1a6448b858b1032 0x25401386c50aba))) (q (q (w 0x28c365810d0d8e 0x1b52051c10d0d8e 0x43436380a303a6 0x4340e086c68147) (w 0x275c2ad40ad8d86 0xa240e9809f0daa 0x102420784290db6 0x162c33480ad0146)) (q (w 0x4343638bf3012a 0x1aa40308742813f 0x28e2b6874c80c3 0x1ad2056c5690869) (w 0x15a42b686b90b9a 0x2e60b78633034e 0x1aea065c5630f5d 0x25402340d18ac6)))) (q (q (q (w 0x204c3e78bd8812b 0x9c2b1875281b3 0x23ec06c40db808e 0x104c18582aa81b3) (w 0x16f2078c0270906 0x17c04a8c07016e 0x11c0a881d301a2 0x3c40e7405f81b6)) (q (w 0x34602380270826 0x2b94068805f0195 0x2dc05c405f8342 0x22140238c07012a) (w 0x68402385cd004e 0x17e02381d300be 0x2f2a05cc56d0de1 0x15b419340cb8ada))) (q (q (w 0x71c0e680ca81a3 0x13ec06c40db808e 0x10e410d80fd046a 0x3c62b687a881b3) (w 0x34404a80b701ed 0x14cc06d82a301f6 0x17c0c280470a2a 0x36c12d8a6a81a3)) (q (w 0x34420e855b0126 0x24e02f81a1008e 0x2e4068cafb0129 0x25cc24584890126) (w 0x6842e585430556 0x161c02f8047004e 0x364078826b0bba 0x150c014818503ca))))) (q (q (q (q (w 0x17c051409380be 0x24c06cc047004e 0x17742c380d08127 0x150c01481e504ca) (w 0x9b402f81850172 0x36402380930512 0x2f8a049c05f113e 0x32a02fc09300be)) (q (w 0x24e023825d04b6 0x17c0b781c3113d 0x15b444040b9808e 0x217402d82bd0e8a) (w 0x5240a581b308de 0x9ac110861502fe 0x186421f84bb0656 0x16842ad88510b06))) (q (q (w 0x2dc4e7841d0b3e 0x301c1558095023e 0xf6c15181450382 0x145429d82ff0922) (w 0x32c0f287210126 0x17c0b781b50376 0x173405185430052 0x24e02380270172)) (q (w 0x5bc0e181bb0195 0x24c141828700be 0x70c5f14093808e 0x24c023805f02de) (w 0x275202fc55d008f 0x162c2eb89170d1a 0x132c1114093808e 0x247c3c240958fda)))) (q (q (q (w 0x39a05cc0e50147 0x43436340cb821a 0x366023881881a3 0x99a06dc0471015) (w 0xdc43b040f184ea 0x7940d1843a81ef 0xa207ec04708be 0x135415541038a22)) (q (w 0x46e2728028822f 0x10d208fc0470535 0x11c218412d808e 0x4ee023852c826f) (w 0x14a20a0c0470a5d 0xe340144151808e 0x57e1c8802882bb 0x130a0b0c047098d))) (q (q (w 0x11c2a7417b808e 0x62602384c482fb 0x10ca0ccc0470a95 0x11c21641a3808e) (w 0x6be2878028834f 0xa5a0dac1ef0051 0x11c44e41bb808e 0x73602387da8393)) (q (w 0x1a220e7c0471229 0x11c4af41db808e 0x7be023896083db 0x24ca0f9c0471245) (w 0x11c4ad4201808e 0x87e26a86608437 0x1faa110c0470b15 0x11c500422d808e)))))) (q (q (q (q (q (w 0x97e0238698849f 0x1a6a147c0471295 0x11c4a04297808e 0xaae26a84ae8537) (w 0x1fba161c4d51209 0x11c3fa42c9808e 0xbc60238a4285ab 0x175a17fc0471345)) (q (w 0x11c59a430b808e 0xc8e02388c08637 0x219a192c0471631 0x11c5c34327808e) (w 0xcd602386908657 0x304219fc0470e11 0x11c5dc4347808e 0xa1626a828486bf))) (q (q (w 0x302216bc4d505ad 0x135433d436389aa 0xe1e02385a486e3 0x217cc4d505f1) (w 0x11c1504001808e 0xa5626a82948543 0x142170c4d505c1 0x11c001405189aa)) (q (w 0x11626a80448007 0x133a1c5c0470d5d 0x11c48b438d808e 0xea602387d48723) (w 0x117a1d5c04714b9 0x11c1b943ad808e 0xece02384b686e7 0xb121dac0470a55)))) (q (q (q (w 0x11c06442c5808e 0x94602382508193 0x25221e1c0470ff9 0x11c5dd43cf808e) (w 0xf96282802887a3 0x80a108c4d50421 0x135406e4203808e 0xfde26a8a6081bb)) (q (w 0xe52146c0470519 0x11c256439589aa 0xe4e1c980288837 0x2492210c47d0051) (w 0x11c4474427808e 0x3b602380ec8853 0x204213bc04704ed 0x11c040442d808e))) (q (q (w 0x2a605480288103 0x2c02053c047014d 0x11c1764431808e 0xc6023803085db) (w 0xba03ac04700e9 0x135418f402f808e 0x26e023809a863f 0x12a06bc4d501ad)) (q (w 0x11c41d404b808e 0xe601c80288867 0xea130c04704c1 0x11c044403b808e) (w 0xa604a8028808f 0x8dc2bd82710531 0x32044c5f10472 0x2e4a04ac1bd036e))))) (q (q (q (q (w 0x1df40dec2970872 0x10d61ed82c88533 0xf961f2843d0725 0x19a20bec86b02f9) (w 0x4f427b44378442 0x10ee30e80d8827b 0x45c23782bd0c2e 0x10fe01e807f07b6)) (q (w 0x2e2c1788205005d 0x1fc1c284fb0a2a 0x8165c2853a805f 0xbe01e843f005e) (w 0x2ec54284570da5 0x22c42c18235179a 0x18741e0861704be 0xf6c03f838501b2))) (q (q (w 0xe8c2fa40bb807a 0x79c2018bd7062e 0x2b2c16782c105e2 0x22c431486fd0e96) (w 0x6c14b865904be 0x18741c283c10c2e 0xdc405d807f01b2 0xc7c1ed80d90c3a)) (q (w 0x1fc01e825f1162 0x138c21c84968037 0xf04058823303ba 0x22c400d807f070a) (w 0xf6c06c825f0c3a 0xbc56d8469007a 0x10ba00dc07f022e 0x2fa45d3402f8972)))) (q (q (q (w 0xbc37140bb8522 0xbc5b041dd8f92 0xaec0ee821d016e 0x10440eec29b0902) (w 0x9c12e825b039e 0xbc09e884c859f 0x2c4372873f0466 0xa6c06483b30576)) (q (w 0x1d6c3aa87010d8e 0xfd41ed82cf0eba 0x6c05d853507e6 0x96c0838b608177) (w 0x2fa460381c704ba 0x29442aa40bb8176 0x79406e41c78546 0x71c5f442338e7e))) (q (q (w 0x73a0e3c3f501f6 0x1fc27d82f107fe 0x1fc09e8b8a84b7 0xb3e0f28a9c84bb) (w 0x140c1b284c10451 0x2b2c3a6825b0936 0x8cc07f82cf0e8e 0xb240e7831d0816)) (q (w 0x71c1db83db09f6 0x97c45886430036 0x2ec12e82970cb2 0x3fe05d820500fe) (w 0x10443548a6b0dc5 0x1d3416481cf06d2 0x96e1d986a0840b 0xecc36a42cf94d6))))))) (q (q (q (q (q (q (w 0x104410e82cf1206 0x87606c8843039e 0x97407f83db040a 0x2ee00d80bb038e) (w 0x3fe3a685030e85 0xa2430041c7843a 0x3ec1518283050e 0x6cc17d41c7838e)) (q (w 0x7741d6805b02fe 0x1fc0e78411085a 0x8c40e38be901fe 0x122c56d8531009a) (w 0x2ec234846f14f6 0xf6c00d83f507e6 0x9da00dc07f022e 0x10440e7404d83ca))) (q (q (w 0x1b14371811107b6 0x3fe21d86148177 0x15cc07a803512f9 0x21b40e782e900e6) (w 0x161c07f80bf018a 0x12ea088c0d90c52 0x156c14e819f140e 0x8b41c384fb08e2)) (q (w 0xf6c14482a3046a 0x71e2918baa82ff 0x77605883fd0bb1 0xb22068c11901a1) (w 0x1340b7411986aa 0x87603f81b9040b 0x19e432882150739 0x8dc11c85ad0b02)))) (q (q (q (w 0x704102807e842b 0x9c4e8810b0d62 0x134322816e840b 0x8de03f802713a2) (w 0x2fa207ec0fd0785 0x274408c4237846e 0xf6c345425d87b6 0x2eac39f428393a2)) (q (w 0xefc3de874a850f 0xcec1ad874d022e 0x1d24517814b07b6 0x97448589b68513) (w 0x1d0c3a48a2f0296 0xb2412f86190512 0xb2a144c9d107b6 0x7c40a582a3870a))) (q (q (w 0xa1a165c4530e86 0x11fc354817103a6 0x27441ad835d0e9a 0x6c40b3417188a6) (w 0xa8c0a58a7b045e 0xabc22987490e86 0x6140ab4167856a 0x1cfc39383870492)) (q (w 0x269c0e981c50ea2 0x5c43a686a9096a 0x193c0b3835b06ba 0x1d4c2fb85b10b6a) (w 0x1d1c207840b00e6 0x186422981170e82 0xb2418e835504be 0x17044e883db039e))))) (q (q (q (q (w 0x4bc127415780be 0xb2a097c3a30736 0x52c09788710b62 0x1f7430c831d03e2) (w 0x73c12f82c904ba 0x1d043a3845307b6 0x1d4425f874313a2 0xfe408b8284825f)) (q (w 0x52a0b3c7430512 0x4bc17481f10c2e 0x97414481670c32 0xf6c3a1825f0592) (w 0x71c116412f93a2 0x5c0aa4167870e 0x10b423d82d51702 0x2b2c15b8229057a))) (q (q (w 0x1d0c09785b50e96 0xd741b383a70e9a 0x1b14354834706d2 0x1d043a3817f023a) (w 0x102412e82c90176 0x190c0e7840d0816 0x1d4406c858704be 0xf6c34587530512)) (q (w 0x64c0b3411d93a2 0xa243a8811d0e7e 0x285408ec9d107b6 0x556503811c825f) (w 0x102c45883ff08d5 0x73c12f83b506ce 0x1d043a38acb0592 0x21d44f0416793a2)))) (q (q (q (w 0x1d0c1ae8063025a 0x6140b384530502 0xad439389d1022e 0x1f22031c51f0626) (w 0x12d40ac828b03a2 0xd6c3a6812d8396 0xd5408e80bb083e 0x4b620f812c82b3)) (q (w 0x6140ab8acb0769 0x55e393811d0602 0x1d2c25181850379 0xd940ab885d0672) (w 0x5643a1812d0e9a 0x18c354805506aa 0x107c097815507b6 0x47439387530176))) (q (q (w 0xa0c4e883db0592 0x101c26d83b480ab 0x2144019803504d6 0x2744216828f10ee) (w 0x26c1d389ea80c7 0x2cc031857f0ae6 0x10b414d840b016a 0x1bf43a381cf0592)) (q (w 0x6841ed89d10e82 0x88a02ac6c500aa 0x6e45b18991041a 0x238c3b34063837e) (w 0xfbc36840bb9126 0x4b639b803a823b 0x247a097c0590139 0x4fc3928ab5058e)))))) (q (q (q (q (q (w 0xde20aac1450286 0x51409f8ab5020a 0x8dc17f41578286 0x156c204817706aa) (w 0x1134228815704da 0x35a0aac155089e 0x20fc0008159819a 0x59e0aa844d0896)) (q (w 0x2d320b8c0cd05c1 0x87c54387a3057a 0x2b541ed877b16f2 0x190c15c82c7039e) (w 0x5de0aa879b04be 0x10240bb83ab0e15 0x51409f82210c5e 0x16400041778286))) (q (q (w 0x1134225883f0566 0x1a4c368417f82aa 0x18640bf87490363 0x1fc1c283b704be) (w 0x2b341ad812c82ff 0x5141db817f0ef6 0x5543cd8143027e 0x22840b38bc6825b)) (q (w 0x1e2416381bb046a 0x5dc2ad826d025a 0x113c22882210bd2 0x50c0a2813f156a) (w 0xe241c8412d80fe 0xed42bd830d0ae6 0x5c5878439029a 0x156c41384690812)))) (q (q (q (w 0x9bc13885c10292 0x55c02f831b04da 0x1fc096816f030a 0x113422084510896) (w 0x2ad43b5870d089e 0x4b60a18145027e 0x4b4392891f1569 0x4140a28143027e)) (q (w 0x5140a1813f156a 0xe1430c81b0820b 0x1d24385807f04be 0x51408280270286) (w 0xaf420b412d827e 0x1e5c54384670ef6 0x1e8a0a6c44d0896 0x87c5bc82bd1302))) (q (q (w 0x8140e741558572 0x113c228855b0812 0x53421c815507b6 0x97c32182970c12) (w 0x1fc226829d0f36 0xd7a096c105025a 0x1d2403f812d04da 0x5ba096c105004e)) (q (w 0xda45b681c10dea 0x8843178749034e 0x9c207805f0b82 0x4fc0968725020a) (w 0x1e8a0a6c1450286 0x5341ed8b79023a 0x1ac41b4832c823b 0x4743cb8a270382))))) (q (q (q (q (w 0x9c110844d0896 0x4fc0968725020a 0x2c3a08ec1450286 0x70c0b78a270dea) (w 0x17c2e0811d0f36 0x50c3a4844d0896 0x4fc0a28105004e 0x476058829a820b)) (q (w 0x1eea096c02717d2 0x1f5c3b2413f8e62 0x51650d81a28287 0x8ba069c12d01a5) (w 0x114c39c84750612 0x10e1e683c90086 0x536050812d1481 0x55609680a1148d))) (q (q (w 0x10e412f81e50c0d 0xc444b486ff0bf2 0xad4050837f02aa 0x29ec1e483cd043e) (w 0x4b408b80d3029a 0x72402d88b2829b 0x5541e680b1180e 0x7c067415781a6)) (q (w 0x2841a683110116 0xdbc0aa83cd025a 0x34c0a6815d02ae 0x7e082811d01f6) (w 0x16c01083270bf1 0x10c050816f003e 0x34c0a6815d02aa 0x7e096811d13a2)))) (q (q (q (w 0x55c00f80771165 0x7e06983cd02aa 0xda446f86371729 0x10e08282ba8043) (w 0x32045c105138d 0x414517400d820a 0x33e082841c8143 0x20f2069c105116d)) (q (w 0x4141e340fb820a 0x4b608288ce823b 0xd2a0a6c1051661 0x4141bb4155820a) (w 0x59e082885482af 0x21920b5c10502d5 0x4142734177820a 0x69e082825482ff))) (q (q (w 0x88a09cc1050271 0x41401c41b1820a 0xa608280288073 0x18a04ac1050129) (w 0x7c1fe4063820a 0xa9c203401f934a 0x4245d541058552 0x36431481048213)) (q (w 0x6ee2f8811e820b 0x2d420e3c06701e9 0x71c07981050166 0x1d6c3638be90136) (w 0x41402f85a70e02 0x3fc27d8a2a8137 0xed20e5c28d03da 0xdfc1ea420591ea)))))))) (q (q (q (q (q (q (q (w 0x83622c84e3057a 0x88e07a87cd023d 0x3ca114c24b0db5 0x102c4bf422d90a6) (w 0x52a11bc105081a 0x86e15e82d90436 0x2eaa0cec19d1755 0x93e14881938326)) (q (w 0x2b212ac0b101f5 0x20e403940ad87c2 0x73c2c38359038e 0x97608280d90592) (w 0x1cc140c2eb0075 0x2e2a141c1050846 0x1f941284285964e 0xa1e562877e84a3))) (q (q (w 0x896421822507a5 0x2cea144c07f0f69 0x8da145c30713f2 0x4ec09b82f503f2) (w 0x167417487dd0c5e 0x1c440f9872f0b42 0xdaa0fcc0c712f6 0x20e430781c700ba)) (q (w 0x41420580730be6 0xa76082857c851b 0x17da153c1050afd 0x41443842a9820a) (w 0xade08285fe8567 0x15ca15cc1050b5d 0x4142bb42bb820a 0xb2e0828996858f)))) (q (q (q (w 0x29fa167c1050a0d 0x41441642e1820a 0xbd60828b8885d7 0x20e217dc1051739) (w 0x4140ea4309820a 0xc76082837283ab 0x12ca193c1050961 0x4141f8432d820a)) (q (w 0xd1e082837a8673 0x27aa064c1050191 0x414023434b820a 0x1ce0828072808f) (w 0x4420c5c1050315 0x1e42fe4105820a 0x69e2e681a68223 0x3221a6c02707f5))) (q (q (w 0xd7c39f40c98202 0x3d4026890886d7 0xdbe0b780d90b0e 0x5d21b8c2bb0565) (w 0x6340b7437386fe 0xdde0b187de831b 0xd761ae8c030591 0xeec1658919068d)) (q (w 0x33406940c18182 0xc2c10b829a819b 0x1fcc458821481a7 0x97c5d5843904e2) (w 0x15ac48f8379052e 0x276210bc7170f32 0xf214bc23b016e 0xa5c36a437b81f6))))) (q (q (q (q (w 0x85e10b87a8852f 0x24da1c3c2bb0af5 0x299a120c241016e 0x90436540f981f2) (w 0xce019834a8713 0x1e0c3a181e50711 0x9060f282408713 0x71c31c830900e5)) (q (w 0x1c8c3d285871086 0xfac1b8439b881e 0x68c18a80350706 0x3d42028bb3026e) (w 0x10442c386291086 0xdc61d986ca862b 0xe8e07a806b1399 0x5ba1d3c0b30539))) (q (q (w 0xa341d143ab910e 0x1ca146c29b01ea 0xb1c2cb43a38576 0x3d4079806b058f) (w 0xf9c15943b3838e 0x161c0e3830904ba 0xd6c14643c181b2 0x18a42c3835706b2)) (q (w 0x3940b7428d81b2 0x41c04f8c06878f 0x41e13a86ba813f 0x5de0d9817902ed) (w 0xb3a03bc07702dd 0x1d413e83590742 0xb7c345854d0126 0x21ac1958275081e)))) (q (q (q (w 0x1d611085e9051e 0x24e1eb811d07b1 0x18bc14d83a90781 0x6416a411d8442) (w 0xeec1654017802e 0x2c41504019817e 0x9c43fc41798c52 0xa861aa81f284fb)) (q (w 0x2072165c68b0db5 0x1ca082ca21020a 0x185c17482a30b62 0x3640e782c90c3a) (w 0xb3e0df816e8547 0x2d1a16acbd70575 0x3141534045808a 0xa6c1958347017e))) (q (q (w 0x18a45eb43598546 0x1ea21d0c0d906b2 0xe821e4c77d0a06 0x31416a43a1870a) (w 0xe141918073017e 0xf7c1f081430e3e 0x1c5c0824143807a 0x25ec3a942d58ec2)) (q (w 0xe8605583a087ab 0xf661c2828f118e 0xf621f7c0c70535 0x52c14788c7063e) (w 0xd064bd834087b3 0x25ea1f8c17714cd 0x7e2128c40f04a2 0x641a341f9847a)))))) (q (q (q (q (q (w 0xc943d043f58c16 0x58c07c83f0864b 0x1bf406486e281f3 0xcf420243f18e8e) (w 0x16c07c43f985fe 0x161c14d80f50162 0xc2414143fb81b2 0x1e843a883fd84ba)) (q (w 0x100e06c8587038e 0x154171c2e307a5 0x197c221828a882f 0x105c145c3090782) (w 0xea41fc84030c72 0x161c07a81c71086 0xb7414d80b101b2 0x12fc2a38341007a))) (q (q (w 0xf1432a88770676 0x10761fd80d90b0e 0x9ec207839b0ea5 0x161c07a829b07f2) (w 0x21dc20e827b81b2 0x1021cdc3fb078a 0xcc45d0441d87b6 0x21dc1cd841f813e)) (q (w 0x21dc20f83c7078a 0xaea1cdc07f078a 0x1d1c15983070096 0xa2c06c8587038e) (w 0xfe4201840b0c72 0x71c16e88430752 0x161c07a806b0536 0xfec13d428b81b2)))) (q (q (q (w 0xf1c1cd83c510ee 0xe6e0e28aa684f7 0x2e841cd820f02dd 0xe2a107c27b013e) (w 0x8d4015427b8162 0x167c428816501e2 0xae13a827b01e6 0x59639f82410d8d)) (q (w 0x2eaa120c05b04a9 0x9c417d81350492 0x2c9421881e703c2 0x17c216816f0b12) (w 0x1de4382878307f6 0xd6212ac20f0eae 0xf418f83850156 0x2c402d806501f6))) (q (q (w 0xf1414d842d118e 0xfec0b7820f08a6 0x15ac3a1425584aa 0xf6213dc7570f06) (w 0x9ec08b84530456 0x10b2115c20f04aa 0xf6414d82418482 0xe2e590835084ab)) (q (w 0x7a60f482fb0b89 0x4ac53d439b83ee 0x7dc04781e88257 0x7de115807e83d3) (w 0x7dc10780a30ead 0x1e40b4888a841f 0x107e02c881b0262 0xc0402d83731335))))) (q (q (q (q (w 0x21741a882af056a 0x7ca0f8c2d903e2 0x4b40ae89290162 0x7c1ed81f106aa) (w 0x279a0aec22b041e 0xd9c11b82b90266 0x4dc056840b081a 0x1eec09f813b0282)) (q (w 0x1aec31d86870f4a 0x2c11a802b0376 0x114c0d081c50072 0x1aea099c03d097e) (w 0xe6c218413b923e 0x247c39182770096 0x4ec1ba834f0602 0x84c057805b1706))) (q (q (w 0x6ee40a829a8277 0xf4099816f0276 0x8ac0fb820f02ba 0x4fc0fc87528267) (w 0x4ee1e887bb0f4a 0x1cfc3b382510ec9 0x4cc01e81f70276 0x2a0a099c22b02ba)) (q (w 0x107a09dc05f030a 0x4ca09fc2d90842 0xfec0b7413397d2 0xf1c08b804482bb) (w 0x7c60c287f8808b 0x17c12282710b82 0xfec0b78bab06f2 0x1de4382878303e7)))) (q (q (q (w 0x1161098453008a 0x1120aec0e502b9 0xc242bd40458266 0x1c7c196875083ef) (w 0xfac12e41f98f42 0xa5c3a6411d823a 0xea115c133041f 0x2c401e83d7057a)) (q (w 0x140c14d826107b6 0xe240fc822b06b6 0xda4415403b808a 0x3ec1ac803c808b) (w 0x5bc058805b00ca 0x114c216829b07f6 0x1e8438f822b8676 0x9463cc822a846f))) (q (q (w 0x49c3fc42978e2e 0x9c418f8277030a 0x11941e580fb048a 0x231c02d80b102de) (w 0xa6c1fd85f10b82 0x114c02f83c5085a 0x4cc11b82970426 0x114c12a42378076)) (q (w 0x8dc01d82558676 0x273c363403b821a 0x17c0ae85a70e7e 0x8ac0b2410d8eae) (w 0x2fa4086875b0e02 0xa6a01dc03b0eca 0x5743a6810d823a 0x1ecc3cc87170efe))))))) (q (q (q (q (q (q (w 0x102c154411d8266 0x5743c14165826a 0x1de438281f2846f 0x84c229823702ba) (w 0x8de38f840283e7 0x8dc13082e30079 0xd6c2818ad507b6 0x884317829b0162)) (q (w 0x4740f980d90c52 0x1eea08ec1f3033a 0x7ce13a819d80fe 0x16c05880f91199) (w 0x175407a80f304d2 0x7cc1e585e90b3a 0x8de48f828883e7 0x170c1c0812504d5))) (q (q (w 0xd541b283250716 0x162419580ad07c2 0x884340862f00be 0x2c407d803d017e) (w 0x914124827100b6 0x127c03480650536 0xfec0b78bab06f2 0xec099823703e6)) (q (w 0x62201dc11d0426 0xdea056c445088e 0xa6c02d80b1018e 0x45418e411d885a) (w 0x102c1b280bf056e 0xc8c130829b0656 0x91412487470dfa 0xec1274115847a)))) (q (q (q (w 0x1ee03d81108077 0x2a088c05b0859 0x43439f413381ca 0x1d6c38087570266) (w 0xa82086c03b0eca 0x16c07d83510162 0x7c16c83db015e 0x6ec01e41338016)) (q (w 0x4ce086803b0266 0x434099811d0e7d 0x68a01dcbe90076 0x1d4a086c3570832) (w 0x107208ec91f0ad6 0x36416485a70c16 0x13fc512413380be 0xaec15b829b0122))) (q (q (w 0x9c4463857b0b02 0xd841b2806900ca 0xde41e282450492 0x6265d58031085a) (w 0xa52018c35b0061 0x1b424f41bb879a 0x1c140c4877e83e7 0x291448c41898ef2)) (q (w 0x111c49d42378642 0x60c132423d888a 0x58c142898a848b 0x48e09181a48493) (w 0xa6c06180bd054d 0x93e0728782834b 0x142142c1590139 0xb5a001c003014a))))) (q (q (q (q (w 0xf5c1e9800301ae 0xe00188da80a3 0xc1425182c50531 0xfdc0b788eb030a) (w 0xd54001800701ae 0x2c402883db0592 0xe06c858701e6 0x1e04e83310f05)) (q (w 0x19417480ab0745 0x18742168617070a 0x73c12f88b101b2 0x2960b780518592) (w 0x161c0a1800701ae 0x22c418f80d90c52 0x2fc06280b104be 0xc01d803d0536))) (q (q (w 0xa2c3a140038076 0xf1431486550006 0xe25f854701b2 0x84c06c86290515) (w 0xf1432a821304f6 0x12fc2a38003000f 0x126c02581d48007 0xa6c2168015076a)) (q (w 0xbcc1db83388513 0xe5c22c81430316 0xd5409682bd0592 0xc04186834f06a6) (w 0x18a432186550512 0xcac02d80150b0e 0x36421c825f078a 0x1c7c3d6842d0536)))) (q (q (q (w 0x4b625f803b0f42 0xd5416d82610079 0x554188834f06a6 0x127a002c00505a6) (w 0x4b404e800500b6 0x1600185470076 0x126c20283210511 0x11641ff85ec82ab)) (q (w 0xd5415e8b6910da 0xa24180834f06a6 0xcac32188b10caa 0x10b402d825f078a) (w 0x4b4002874b1596 0xc25f85470076 0x151c2b5812c800b 0x272001c0050006))) (q (q (w 0x79c1634005819a 0x2c406b8000819b 0x93c3eb875102de 0x622096c0d90b0e) (w 0x1c14082418981ca 0xc7c1f082d50a06 0x41612f88b1007a 0xada0fcc1f90f05)) (q (w 0x6240b7424f881a 0x84c0968105050a 0x1d32082c0030076 0xc40018547000e) (w 0x1e082827b03f2 0x50c07f80bf00a1 0x5c40b7803d063e 0x161c000801300b2)))))) (q (q (q (q (q (w 0x97c45880d90c52 0x6003803b0006 0x60c0c3833f064d 0x1f5c3a880c3075a) (w 0x8842f487a10e3e 0xd2a009c0d90b0e 0xd4c01683010096 0x16c19d81a11166)) (q (w 0x45412580cc8063 0x5bc5d58b2500ca 0x260400b82bd0062 0x1bf4565842d0536) (w 0x162412f86430e96 0x4c107804500be 0xec11080070002 0x4009856b0006))) (q (q (w 0x5bc0b481b28003 0x1e5438981f08007 0x7141ae86ba800f 0x7ac0784013850a) (w 0x17ac2ea862310d6 0x1e12022c2750bd2 0x1e12009c12f0026 0x1aec18081f30686)) (q (w 0x5bc0c28b83076a 0x1ebc21c809d0026 0xec00087bb023a 0x8a40a04013923e) (w 0x1ed42d487bb1802 0xbd2066c2210d02 0x247c06640d581aa 0x6000803b0026)))) (q (q (q (w 0x98c24e85210769 0x1604332867d073a 0x97c458826f04e2 0x5401a829c8027) (w 0x98c14d80f5076a 0x4d433e839d03ce 0x161c13782710b02 0x33612f88b101b2)) (q (w 0x41612b84a702f5 0x64414d81f70499 0x5b424d81bd006e 0x4560fd825f0c86) (w 0xa6c09a80b5074d 0x6f408a80370322 0x97c321816d0936 0xc6420240b583f6))) (q (q (w 0x2d40ca84ef0642 0x18a43ad870103f6 0x5b41e2865501b2 0xc7205ac25f0c86) (w 0xa6c185808f03c2 0x23d40b680b5022b 0x12fc3af875b0e02 0xec000825f0c86)) (q (w 0x1cfc1a68140816b 0xa7409a814f08f6 0x54280837f0122 0x3d406e84e30162) (w 0xdc0c882630536 0x1d6c380849b037a 0x161c11086810ebe 0x97c458864301b2))))) (q (q (q (q (w 0xde47a83c50caa 0x25541f382a90cc5 0xbfc0e7825705de 0xbc41ff8154823b) (w 0x474204855b09f6 0x9b401b84a3032a 0x18a43b384bf0eb6 0x23d41e2865501b2)) (q (w 0x27405880d6806f 0x2b740b7836b0536 0x27647a83c50caa 0x3d400a81e703a9) (w 0xc5c14d83350616 0xdc04e8113023a 0x161c25f87650eb6 0x195402f858901b2))) (q (q (w 0xec47a80b5078a 0xa1439f40378002 0xab431c83c102de 0x1d6c38087571552) (w 0xec204ec2210c5e 0xaec039834b07d6 0x12c2028185030e 0x18bc3ad8701040a)) (q (w 0x13ac06c86290442 0x1954082809d0676 0xaf41108669078a 0x11cc47a845b003a) (w 0x16c12f86430ebe 0x97c321876101ee 0x161c47a80f50536 0x43b2803701b2)))) (q (q (q (w 0x10940a8401d8076 0x106420a827905d6 0x1c041cc81991066 0x884346868109fa) (w 0x54420a82ea806f 0xa6c058834d026e 0x1d7c38080370956 0x13f420d86810c5e)) (q (w 0xdfc0f082210d1a 0x37447a82f10466 0x43b2801d09fa 0x26411840018076) (w 0x18a420883f8803b 0xc24044403781b2 0xa6c02f810900ba 0x266000819c8113))) (q (q (w 0x7204ec00100fd 0x8d4101401d974e 0xb94016880c816b 0x164018834b0aea) (w 0xb602d833b0342 0x740b780050171 0xf2002c29b0162 0x10b402d80050356)) (q (w 0xec04c80d90b0e 0x27414d8087013a 0x7602c816e800b 0x9d4018c0b50851) (w 0x103c2844005800a 0x16002819280b3 0x10b406c862907f1 0x20d448840878eae))))))))) (q (q (q (q (q (q (q (q (w 0xe4204cc40f175a 0xf441f583e700de 0x1d6c3b38197081e 0x403f832b0536) (w 0x65f480050eca 0x163c281db0d75 0x1be05087e90085 0x5bc55088370351)) (q (w 0x5cc56c817f0372 0x1bc5e084b5065e 0x22bc0a484831272 0x18c45a406f8002) (w 0x27607483bf16c6 0x45c04e806f16bd 0x28ec5b3406f8002 0x1fb40e881b1038a))) (q (q (w 0xfcc3f4409d8906 0x120c04e8157021e 0x2af405d8844813b 0x1bc04e8b5e816b) (w 0xa2037c001022e 0x2ec0be4029847e 0x199c07785eb157a 0x82429d82350416)) (q (w 0x25c05a409d8206 0x22c090809d004a 0xad44d384a3066e 0xf6c241807f0e1e) (w 0xa41ed80050052 0x512014c00100fe 0x21cc4218bdd0082 0x5bc2f485ef0b3a)))) (q (q (q (w 0x2d8c11a8063023e 0x10408d810e8083 0xd5403f84831322 0x106000806f0052) (w 0x143f083a50c75 0xa41aa804107b6 0x14ea002c06f00fe 0x6c40818029974e)) (q (w 0x1bc24187ed03a2 0xa2020c0050002 0x140208157035e 0x16000848300de) (w 0x5da014c47101b5 0xa92020cbff02c6 0x2b0c35640638052 0xaf406c81090c16))) (q (q (w 0xada037c235043e 0x1a8c1d480f30032 0x182c1ee83df0d5a 0x424222862f0b0e) (w 0x36c11080d90592 0x8d4289806f007a 0xa94031853f0a72 0x10d400080050e8a)) (q (w 0x286a00cc0050e8a 0x1d1417f80df0266 0x26e2031c019000a 0x182c06f8a1b0776) (w 0x36416482ff0536 0x1bc031803c80df 0x6600287450032 0x1c1a031c117107d))))) (q (q (q (q (w 0xf4c1de804f06b6 0x206c02081bb00e2 0x2ffc0b181171716 0x1c5c3cc828c809f) (w 0xd6c1b8406f8efe 0x118c5c5407180de 0x10bc2898533043e 0x6142198207033e)) (q (w 0x5bc244835b0e0e 0x2bfc5ff848b009e 0x4002801900e2 0x2760ae877e8117) (w 0x140388aff0116 0x2e5c0bb8b8a8117 0xa8a05ac163022e 0x161c191866b0846))) (q (q (w 0x2ffc05a40bb81b2 0x2bfc1ad806e816b 0x2ec0b780b507b2 0x97c458831f08a6) (w 0x404580bb807a 0x58c00d408b800a 0x1b9c01781d681b7 0x12240ae80a112b2)) (q (w 0x36c29883db0916 0xbe04580050002 0xbc074c07100a9 0x292017c08b000a) (w 0x2fc18f805514ce 0x22c405880c7018a 0xbc01e825f01fe 0x404583db0a6e)))) (q (q (q (w 0xaec0398136805f 0x210c07980b30316 0x17bc03280690b3a 0x1c1436582230bd2) (w 0xd6c1b284650ef2 0x13c0b7809d00e7 0x6400280011496 0x10c189853f046a)) (q (w 0xbc29c85130556 0x1c457f40198002 0x59200cc0050032 0x13e21988450302) (w 0xadc1c1840b0401 0x90c02782710b02 0x1c143658073048e 0xd6c1b083650ef2))) (q (q (w 0x36c0b783db013a 0x3a40008019000a 0x14200cc0050032 0x31405f80bb07b6) (w 0x161c031816f01e6 0x97c458831f01b2 0x31c07f404f807a 0x13c05d83db00aa)) (q (w 0x40178019007a 0x2c40e64019800a 0x6ec11a805b07a6 0x45c5c5817708de) (w 0x1364143402f82c6 0x87c289853d046a 0x168c3048345057a 0x93a027c06d0cd6)))))) (q (q (q (q (q (w 0x91c12182ed0b02 0x13640c783ed07d2 0x1c1436587070932 0x292c02787790efe) (w 0x25343e8404f97fe 0x62c3f0405180da 0x1a42ce884301e6 0x88c2f485ef00ca)) (q (w 0x1dfc38286cb08ca 0x10c15e831300a2 0x14e411a8513043e 0x13c22284710a7e) (w 0x2ffc017816f0556 0x13e0718426805f 0x203c036870503e1 0x58422281fb032a))) (q (q (w 0x13c24c84650796 0x18d42f885c1114a 0x5bc1ed87e10c76 0x84c229802f01b6) (w 0xee43e883a0805f 0xc7c30582c90776 0x161c079825f1162 0x2d2027c03d01b2)) (q (w 0xbc027816f01b6 0x10dc11e402f88a6 0xf4c0468394809f 0x62c1db80b1058e) (w 0x1ac1bf80ab065a 0x2c407a83d300ce 0xb2414d85871162 0xc4c02780d904be)))) (q (q (q (w 0xa429c85130086 0x64017820f0556 0xbc04080050002 0x10d400080050032) (w 0xc0c21640298032 0x161c37e808312fa 0x25ec06c86290c3a 0xf7c1ee80d90b0e)) (q (w 0x22c418f83d90592 0xbc014803d04be 0x1422980010032 0x9d402283ca8033) (w 0x5743bf878501be 0x1e140f280f08053 0x1bc02f835b0b12 0x9d41af402f95fe))) (q (q (w 0x1d4a022c7b50e9a 0x1f2028c723065a 0x15431783d30c46 0xd7c01e81a30162) (w 0x9d41e8840f175a 0x146027805100c7 0x11402880630f09 0x1400c8029005e)) (q (w 0x1ed401583c68033 0xd6c05140298efe 0x5743c240298052 0x6403f8029108e) (w 0x1d43da4029800a 0x1652015c0a306b6 0x1d0c3a68275081e 0x11e414d402f8ea6))))) (q (q (q (q (w 0xac01782df00a3 0xa4002801900fe 0x35c588803c800b 0xcf40b7897d080e) (w 0x10b407286290162 0x45200cc0d90536 0x19545d5816d0026 0x97c1e284390c86)) (q (w 0x147c3be87790e0a 0x6e40b340298002 0x5bc1ed8bff0b1e 0x10b407282c900b6) (w 0x12fc2a380290032 0x94c3c640198002 0x6600c8b5e8057 0x10b405c84d70909))) (q (q (w 0x2db2017c07f0f0a 0xf940e281bf0372 0x18c5d7816e80c7 0x1c1a031c40f071a) (w 0x892036c1bf0372 0x8b42ee837f0162 0x5bc0c282690a4e 0x103c13a806300da)) (q (w 0xbc1e8803d07ca 0x6600080050032 0xa6c31480b105cd 0x5b45d5402f81b2) (w 0xc421c8643019a 0x1de4382825f00b2 0x147c0ac802f0efa 0x10e4066402f8002)))) (q (q (q (w 0x29c1bc805900c7 0x1b2c3be87790e0a 0x147c017816f01ca 0x185a017c001000a) (w 0xadc1a383c90582 0xd400a80bf054e 0xa6c216832b0816 0xc7c055832312fa)) (q (w 0x97c30e86291162 0xbc01e838501b2 0x140a017c019000a 0xd6c06c829b07ea) (w 0xf443da87a50e46 0xeca01ac323081a 0x140c02585870316 0x19c03580d90536))) (q (q (w 0xd6c25e82b1081a 0xc1c3da87a50e46 0x5e45114067876e 0x19c13a840f1242) (w 0x3b2033c21300fe 0x1fc3c280df1786 0xd43c2406780ce 0x19c01e83d100fe)) (q (w 0xf5200cc02f0032 0xf4406c858700fe 0xa0c12e402f807a 0x9bc33e839d0886) (w 0x79433981a50612 0x105c0e382dd07f2 0x2c401e80590052 0x147c14d842d0682))))))) (q (q (q (q (q (q (w 0x22c406c86290b0e 0x195402f858904be 0xa625f8001078a 0xb7410b804f0659) (w 0x2c406c8629082e 0x18c33940358536 0x1de43828743067e 0xf402c80350efa)) (q (w 0x8842f4851f0682 0x162406c86290b0e 0xf1432a802900be 0x1600c80050002) (w 0x1c8c23681c707f9 0x18a43a987850f4a 0x36414d80590b0e 0x14014c02f00fe))) (q (q (w 0x96417c40058032 0x116423b80cc8033 0xd648f8752805f 0x13e2c8837f13c9) (w 0x4940948adf0e45 0x19e1ed82ca80c7 0xa2035c3ef0079 0x16436d4029804e)) (q (w 0x5340fa827e80db 0x64418480370bc2 0xd7c02d816f024a 0x10b40e3866b075a) (w 0x151c06c85870522 0xf436580b700da 0xa414d80c7016e 0x39428e80608053)))) (q (q (q (w 0xa40138743085a 0x31c120803c8053 0x4c409540378052 0x1be08c835080c3) (w 0x1ba01bc0370535 0x3ea037c1c900b6 0x2c4063803d138a 0x7c1f9822e80e3)) (q (w 0x1540ee407388a6 0x1d601b80270052 0xf8c1e782bd00dd 0x7c01e80750d8a) (w 0xa4013803700aa 0x259c4fd8060806f 0x5d4057830102de 0x24a402d837f02be))) (q (q (w 0x2c402982d901f6 0xa614d80370052 0xa7c1da82a70c7d 0xde1478655030a) (w 0x3f2029c6450051 0x2e8401389d1018e 0x1be0148061813e 0x1be037805302dd)) (q (w 0x86c2238319068d 0xc040a3835315ba 0xbec15380370c7a 0x114c13b812703c6) (w 0x1a402d828f0caa 0x274406383c300ca 0x1bc0b7809f1742 0x1be0298029004e))))) (q (q (q (q (w 0x3642c382bf0af1 0x2e8401389d1018e 0x5bc0378029013e 0x2b7c3a9402980a6) (w 0x134565874d030a 0x1be14e85e480a7 0x19404781e104fe 0x2c94218811300d2)) (q (w 0x10b40de80e10536 0xa443a586fd07e2 0x18402f8589030a 0x151c0268029004e) (w 0x14e014802700a6 0x1bd43d480470f5d 0x17c2e08277024e 0x10c203ac02713a2))) (q (q (w 0x10b414d827703d2 0x14c01386fd00fb 0x86409d408182de 0x5bc040829b04ee) (w 0x2b74254827e8103 0x17943d481470202 0x151c17d86f50c7a 0x77c0f185c10caa)) (q (w 0xa3c03a83c3024e 0x31c13b843100be 0x20404f8ba113a2 0x9c148816f00a6) (w 0x62c36240538052 0x7fc23b838680eb 0x138c26f820d0122 0x97c458864304ce)))) (q (q (q (w 0x206058805f0b12 0x1aa41d8805d00e9 0xcac31780150382 0x14c110842d0536) (w 0x9c3a686fd0e8e 0x1d602c87ae80bb 0x137c22480670101 0xeb421c8191030e)) (q (w 0x97c458835f03ca 0x19e14d80b70186 0xf414d80b700d9 0x17406c858712f6) (w 0xe7418a827e80db 0x11240ff85e10cee 0x4940c384df0612 0x7941d684390322))) (q (q (w 0x36412f88b106be 0x20614d80c3017a 0xa6c05b86d300fe 0xa4402e806d0a8e) (w 0x14e02986450052 0x14a02ec06102dd 0x2e0412d40618386 0x74c0b780d90b0e)) (q (w 0x9c0e9836e80db 0x5bc03686fd00fa 0x186029802700c2 0x14c03081c300b9) (w 0x1df4180892a80bb 0x19437a80370d66 0xafc0f1805b00d2 0x161c2e082770786)))))) (q (q (q (q (q (w 0x70c0b780d900be 0x2e84063802900a6 0x42c01389d1013e 0x9aa013c05d00c2) (w 0xa602f858903c2 0x5ba01bc16302dd 0x6dc0b7405380f2 0x186539816e80bb)) (q (w 0x251a036c2fd02dd 0x68420940798342 0x22e0ad816e8107 0x5ba046c16702dd) (w 0x2d6c0b7408f93fe 0xe601c816e8123 0x5ba04ac09502dd 0x5dc0b7409d86ee))) (q (q (w 0x1ee03d816e8147 0x5ba00cc01902dd 0xb40b740418082 0x29607c816e805b) (w 0x5ba053c24902dd 0x27c5d040ab827e 0x2be1c281ca813f 0x10a059c0270001)) (q (w 0x10e16180a10802 0x2d6224844309bd 0x21a05bc02717d1 0x21e0138767081e) (w 0x1d940f281ef0d8d 0x69205cc09f004e 0x2ee02f85a7038e 0x2641b480770d55)))) (q (q (q (w 0x2663b38761175a 0x151c01380810ebd 0x2ec06a8ad48103 0x1d9c3b08757094a) (w 0x19a431787010ebe 0x30c01940c58442 0x20941d68089017a 0x2d402f85a701e6)) (q (w 0xce12f88b103ca 0xcec01981250759 0x19c10840338102 0x9c380875f0ec2) (w 0x2260f2825f1162 0x1ac03a806300cd 0xcc1098089008a 0x9c00280808067))) (q (q (w 0x1140028086808b 0x9c5f480270066 0x11621c87a88067 0xec019c04d0065) (w 0x1dc011403b804e 0x8e00f807307b6 0x52a031c0e7015d 0xb44011806792f6)) (q (w 0x169c110862f0426 0xc1c166402380be 0x304057406b88a6 0xa0415985b100d6) (w 0xca456a839f046e 0x1c04011875702a6 0x19a431781e50eb6 0x1d8406c860b0442))))) (q (q (q (q (w 0x9c01981170076 0x27c03180b88047 0x84c01381e50046 0xee4658baa8047) (w 0x1b5403b89030d41 0x24e400f807307b6 0x160138004803f 0x8ec110862f003e)) (q (w 0x8c01d81171756 0x169c10980670066 0x7e02680b700be 0x1fa011c1250245) (w 0x31c04c401f803e 0x84c06280590296 0x9c00f87670eb6 0x9c03880988067))) (q (q (w 0x17c2d38033003e 0x105417982b68067 0x2b544f6810d0176 0x1c0401987570a06) (w 0x18bc3b387610eb6 0x9c00f82210cd2 0x1d843b38047016e 0xce00f80270e02)) (q (w 0xcc48f801f00a1 0x9c0688032803f 0x91410a401f803e 0x17c2c484390026) (w 0x2d414786550c86 0x8e412f88b103ca 0x151c25f86d30027 0x8ec00f80b30a3e)))) (q (q (q (w 0x2eac11d86bf1756 0x174a019c07f0102 0x52428a8a85046a 0x45c04584690362) (w 0x1fc01dc483043a 0x7c02f85d10066 0x2ec404140478166 0x7c10980470066)) (q (w 0x20742e740338166 0x12d4050814b0076 0xf6c17b813915b2 0xaf40d885151322) (w 0x45c0418467011e 0x2cc241821d0426 0x654132403b803e 0x19e42d68183037a))) (q (q (w 0x23d40fe839d02da 0x162438080dd0ebe 0x22c405a864300be 0x32c0f6404784be) (w 0x27c0f28213004e 0x4c113404d8066 0x11c1498265024a 0x17c2c481e5009a)) (q (w 0x151c00f84bf004e 0x1fc01980b30a3e 0x52a009c07f0076 0x9c3b3805907a2) (w 0x14200fc0130426 0x9d406940138026 0x4c11085e9075e 0x4e0138be9003e)))))))) (q (q (q (q (q (q (w 0x9c00fc0350e7d 0xf4401e40338026 0xee013876700b2 0x2f5c21582a70cf9) (w 0xc8c1c280bf0816 0x11e14d825f1162 0x52c161804f07a5 0x5c14d80b1008e)) (q (w 0x1bf428f8547085a 0x3643148acb00aa 0x2cc12f88b10e96 0x48200bc0330026) (w 0xad402b809700ba 0xb0c0218033819e 0x1b94023819b007a 0xa6c21680c9002a))) (q (q (w 0x1c043ad88f5156a 0x151c00c851f004e 0x3643148017027a 0x1b7401740478166) (w 0x225421c86850dd6 0x10c04982bd0066 0x151c28f80270586 0xa6c058825f0c86)) (q (w 0x10b402d808d0336 0xc41398019027a 0xbe02380b3002e 0x16c017838f0079) (w 0x18a400b800f085a 0x5e5af80b301b2 0x4c013801f00fe 0x2af428c86f6805f)))) (q (q (q (w 0x102409080ea8063 0xc04570803f097a 0x48404b4033804e 0x180c453837d0666) (w 0xc401987c7069e 0x9c3b386bb06d2 0x8601086aa8063 0x17ac435840f11ad)) (q (w 0xc40108a3904ea 0x247c3da4021804e 0x25401380210ec2 0x9c0548061004a) (w 0x10f4007839300fe 0x8601780b3002e 0x541dc83b10059 0x3d414d84070096))) (q (q (w 0x169c110862f007a 0xa7c06c862900be 0x1ed200ac28f0caa 0xc0401e801507a2) (w 0x1fc00780210aea 0x560598017005e 0x1ec42c86e10021 0x46029807700b6)) (q (w 0x95400ac1110029 0x2e2c0888040802f 0xdc059801b17fe 0x63200dc015002e) (w 0x29ec010c0a50fc6 0x41a012c037022e 0x29c11a84290212 0x6c012807700a6))))) (q (q (q (q (w 0x5400b800f0016 0x7c03f80178166 0x8200dc013004e 0x5400d80370156) (w 0x2e9c048401f802e 0x3c00f8011036a 0x2cc00b807f0016 0x2e05b80150036)) (q (w 0x1d4a008cb1d1165 0x88404285e91472 0x4009873f00aa 0x1fc01a4001804e) (w 0x1cfc005833b0002 0x5fa000c013004e 0xc0ec806d1476 0x15d40088a9b0092))) (q (q (w 0x1bea001c00b003a 0x13d4046830f0056 0xdb40d681d9069e 0x740058003034e) (w 0x2c01380090222 0x405980190676 0x764006400396be 0x182006c00b059e)) (q (w 0x3408880110152 0xc059800f07ca 0x22ba001c0010016 0xdc00580b3022e) (w 0x1fb2006c0010006 0x2d741d580a30692 0x2cc241809d115e 0xc01b800d0072)))) (q (q (q (w 0x605b800b0002 0x2eac2e0826f04f9 0x614001c05f06f2 0x3342e087e68017) (w 0x2b2c02f83791756 0x1fc4e887470dfa 0x9c39f80b30a3e 0x4c3a98001030a)) (q (w 0x342298002801b 0x1bf439f8185123e 0x4c01389d10e8e 0x1d6c11540038002) (w 0x3600180270e02 0x460c282e10635 0x79c13f806900dd 0x324216830d0952))) (q (q (w 0x6f421882770052 0x1d7c0c288f5076a 0x9c380875b0ec2 0x19400840158002) (w 0x461108669015a 0x5e00081e704ed 0x7ec1388011000d 0x9c1bc8bab093e)) (q (w 0x17c2e080010026 0x1f9c0668268800f 0x1e640c280451756 0x17040118017000e) (w 0x9c1e2805f10a2 0x5400080b30a3e 0x1a008c547000f 0x1e008803b123e)))))) (q (q (q (w 0x4c013870100f9 0x8c03e40118002 0x4009805f0b82 0x34003c007002b) (w 0x2b4005400d8022 0x19a422980010026 0x170401182510442 0x8c03e800100be)) (q (w 0x4009805f0b82 0x1e0018007001a 0x61421c87e70199 0x1a005c05f0b82) (w 0xd8c2ad4007816e 0x1e426985370a62 0x10241aa816b096a 0xc00781cf0592))) (q (q (w 0x9c00483db0002 0xe19d80b3000e 0x1ebc5d5800b0861 0x147c00087230f4a) (w 0xc01d891f0166 0x52409d80008007 0xc0598117115e 0x605b8015000e)) (w 0x26c3ab4003800a 0x2fa400180270002 0x4e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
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
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u109 := (R u45 Z2276 45)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have good : Claims4 f s2387278 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1316 82),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3642⟩,⟨(R Z377 u24 24),Z1538,Z2673,Z3858⟩,⟨(R u48 (R u15 Z781 15) 48),Z1852,Z2969,Z3987⟩,⟨(R u29 Z1025 29),(R u45 Z2065 45),Z3328,Z4111⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1367 u31 31) u59 59),(R (R Z2376 u109 109) u112 112),Z3726⟩,⟨(R u65 Z447 65),(R u88 Z1649 88),(R (R (R u53 Z2726 53) u55 55) u61 61),(R Z3895 u76 76)⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u34 Z1922 34),Z3085,Z4014⟩,⟨Z1129,(R u34 Z2131 34),Z3463,Z4149⟩⟩,⟨⟨(R u65 Z231 65),Z1404,Z2541,Z3786⟩,⟨Z528,Z1754,Z2871,(R Z3921 u76 76)⟩,⟨(R u82 Z910 82),(R (R Z1979 u47 47) u55 55),(R Z3123 u128 128),Z4036⟩,⟨(R u88 Z1216 88),(R (R Z2193 u47 47) u59 59),Z3543,(R u88 Z1216 88)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1446 u76 76),Z2624,Z3813⟩,⟨Z671,(R Z1794 u97 97),(R (R Z2935 u59 59) u61 61),Z3943⟩,⟨Z960,(R u48 Z2025 48),(R u63 Z3266 63),Z4075⟩,⟨(R u29 Z1242 29),(R u48 Z2229 48),Z3598,(R u29 Z1242 29)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1325 82),Z2329,Z3684⟩,⟨(R u88 Z399 88),Z1542,Z2681,Z3866⟩,⟨(R u15 Z785 15),(R u45 Z1867 45),Z2990,Z3995⟩,⟨Z1052,(R u45 Z2083 45),Z3339,Z4117⟩⟩,⟨⟨(R u65 Z129 65),Z1381,(R u48 Z2450 48),Z3739⟩,⟨Z455,(R u34 (R u1 Z1668 1) 34),(R u53 Z2757 53),Z3901⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),(R Z3092 u59 59),Z4019⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),(R u98 Z2151 98),Z3488,Z4154⟩⟩,⟨⟨(R u65 Z239 65),Z1412,(R u34 (R u18 Z2561 18) 34),Z3792⟩,⟨Z536,Z1768,(R (R Z2884 u24 24) u55 55),(R Z3926 u76 76)⟩,⟨Z917,Z1991,(R Z3198 u61 61),Z4043⟩,⟨(R u88 Z1223 88),Z2200,Z3574,(R u88 Z1223 88)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3826⟩,⟨Z720,(R u34 Z1800 34),(R u125 Z2945 125),Z3950⟩,⟨Z966,(R u48 Z2031 48),(R u63 (R u48 Z3270 48) 63),Z4081⟩,⟨Z1259,(R u48 Z2236 48),Z3614,Z1259⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1337,(R u48 (R u45 Z2333 45) 48),Z3697⟩,⟨(R u1 Z421 1),Z1606,Z2696,Z3875⟩,⟨(R u48 Z790 48),(R (R (R Z1903 u97 97) u109 109) u117 117),Z2995,Z4004⟩,⟨(R u18 Z1081 18),Z2106,Z3385,Z4122⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1392 u95 95) u123 123),(R u48 (R Z2458 u47 47) 48),Z3759⟩,⟨Z512,(R u98 Z1736 98),Z2768,Z3911⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1943 98),Z3111,Z4026⟩,⟨(R u88 Z1161 88),(R u98 Z2160 98),Z3495,Z4162⟩⟩,⟨⟨Z275,Z1421,(R u98 (R u82 Z2587 82) 98),Z3800⟩,⟨(R (R Z560 u76 76) u79 79),Z1778,(R u88 Z2904 88),(R Z3933 u76 76)⟩,⟨Z935,(R (R Z2009 u111 111) u119 119),(R u125 Z3208 125),Z4048⟩,⟨(R u88 Z1227 88),(R Z2218 u111 111),Z3579,(R u88 Z1227 88)⟩⟩,⟨⟨Z329,(R u29 Z1502 29),Z2647,Z3832⟩,⟨(R u15 Z729 15),(R u34 Z1811 34),(R u125 Z2955 125),Z3957⟩,⟨(R u18 Z985 18),Z2043,(R u63 (R u48 Z3274 48) 63),Z4097⟩,⟨(R Z1282 u93 93),Z2247,Z3619,(R Z1282 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1355,(R u48 Z2343 48),Z3719⟩,⟨(R u65 Z440 65),(R (R Z1630 u24 24) u31 31),(R u53 Z2710 53),Z3883⟩,⟨(R u48 Z796 48),(R u34 Z1911 34),Z3015,Z4010⟩,⟨(R u88 (R u82 Z1103 82) 88),(R u34 Z2119 34),Z3427,Z4145⟩⟩,⟨⟨(R u65 Z221 65),Z1399,(R u53 Z2499 53),Z3763⟩,⟨(R u15 Z519 15),(R u98 Z1742 98),Z2799,Z3916⟩,⟨(R u82 Z902 82),Z1955,(R (R Z3118 u123 123) u128 128),Z4031⟩,⟨(R u88 Z1212 88),Z2174,Z3538,Z4166⟩⟩,⟨⟨(R Z296 u66 66),Z1429,(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨Z585,Z1789,Z2922,(R Z3938 u76 76)⟩,⟨Z948,(R u48 Z2016 48),(R u125 Z3212 125),Z4068⟩,⟨(R u88 Z1231 88),(R (R Z2222 u111 111) u123 123),Z3593,(R u88 Z1231 88)⟩⟩,⟨⟨Z342,(R u29 Z1509 29),Z2655,Z3847⟩,⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R u98 Z1828 98),(R Z2962 u123 123),Z3981⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2056,Z3321,Z4106⟩,⟨(R u18 Z1297 18),(R (R Z2272 u76 76) u112 112),Z3635,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1319 82),(R (R (R u45 (R Z2299 u13 13) 45) u47 47) u61 61),Z3644⟩,⟨(R Z379 u24 24),Z1539,Z2678,Z3860⟩,⟨(R u15 Z782 15),(R u45 Z1854 45),Z2977,Z3988⟩,⟨(R u53 (R u29 Z1032 29) 53),(R u45 Z2070 45),Z3333,Z4112⟩⟩,⟨⟨(R u65 Z126 65),Z1369,(R u48 Z2446 48),Z3733⟩,⟨(R u65 Z449 65),(R (R Z1655 u95 95) u128 128),Z2753,Z3898⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1923 34),Z3086,Z4015⟩,⟨Z1141,(R u34 Z2134 34),Z3464,Z4150⟩⟩,⟨⟨(R u65 Z233 65),Z1406,(R u34 (R u18 Z2551 18) 34),Z3787⟩,⟨(R u15 Z529 15),Z1763,(R Z2880 u55 55),(R Z3922 u76 76)⟩,⟨(R u82 Z912 82),(R (R Z1982 u47 47) u55 55),(R u127 (R u125 Z3151 125) 127),Z4038⟩,⟨(R u88 Z1217 88),(R (R Z2195 u47 47) u59 59),Z3553,(R u88 Z1217 88)⟩⟩,⟨⟨Z310,(R u29 Z1452 29),Z2630,Z3816⟩,⟨(R Z695 u13 13),(R Z1795 u97 97),(R (R Z2938 u59 59) u61 61),Z3944⟩,⟨Z961,(R u48 Z2026 48),(R u63 (R u48 Z3267 48) 63),Z4076⟩,⟨(R u29 Z1247 29),(R u48 Z2230 48),Z3601,(R u29 Z1247 29)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1328 82),(R u48 (R u45 Z2330 45) 48),Z3686⟩,⟨Z401,Z1545,Z2682,Z3868⟩,⟨(R u48 (R u15 Z786 15) 48),(R u53 Z1868 53),Z2991,Z3996⟩,⟨(R (R Z1071 u93 93) u117 117),Z2088,Z3341,Z4118⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1389 u95 95) u123 123),(R u48 Z2453 48),Z3741⟩,⟨Z504,(R u34 (R u1 Z1669 1) 34),(R u53 Z2761 53),Z3903⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1937 98),(R Z3093 u59 59),Z4020⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2154 98),Z3489,Z4155⟩⟩,⟨⟨Z244,Z1413,(R u98 (R u82 Z2577 82) 98),Z3793⟩,⟨Z554,Z1769,Z2897,(R Z3928 u76 76)⟩,⟨Z922,(R (R Z2005 u111 111) u119 119),(R Z3199 u61 61),Z4044⟩,⟨(R u88 Z1224 88),Z2205,Z3575,(R u88 Z1224 88)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),(R Z2644 u123 123),Z3829⟩,⟨Z721,(R u34 Z1801 34),Z2946,Z3953⟩,⟨Z967,Z2034,(R u63 Z3271 63),Z4088⟩,⟨Z1264,(R u48 Z2240 48),Z3615,Z1264⟩⟩⟩,⟨⟨⟨Z88,Z1341,(R u45 Z2339 45),Z3706⟩,⟨(R u1 Z426 1),Z1618,Z2697,Z3880⟩,⟨(R u48 Z792 48),Z1905,Z3003,Z4005⟩,⟨(R u18 Z1083 18),(R (R Z2112 u97 97) u109 109),Z3397,Z4123⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1393 u95 95) u123 123),(R u48 (R Z2459 u47 47) 48),Z3760⟩,⟨(R u15 Z513 15),(R u98 Z1737 98),Z2779,Z3912⟩,⟨(R u18 Z891 18),(R u98 Z1944 98),Z3112,Z4027⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),Z3496,Z4163⟩⟩,⟨⟨Z281,Z1424,Z2594,Z3801⟩,⟨(R (R Z561 u76 76) u79 79),Z1779,(R (R Z2906 u119 119) u128 128),(R Z3934 u76 76)⟩,⟨Z936,(R (R Z2010 u111 111) u119 119),(R u125 Z3209 125),Z4049⟩,⟨(R u88 Z1228 88),(R (R Z2219 u111 111) u123 123),Z3582,(R u88 Z1228 88)⟩⟩,⟨⟨Z330,(R u29 Z1503 29),Z2652,Z3835⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),(R u34 Z1813 34),(R u125 Z2956 125),Z3958⟩,⟨(R u88 (R u82 Z997 82) 88),Z2044,Z3317,Z4099⟩,⟨(R Z1286 u93 93),Z2252,Z3620,(R Z1286 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1363 u31 31) u59 59),(R u48 Z2345 48),Z3721⟩,⟨(R u65 Z441 65),(R (R Z1631 u24 24) u31 31),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3884⟩,⟨(R u48 Z797 48),(R u34 Z1912 34),Z3016,Z4011⟩,⟨(R u88 (R u82 Z1113 82) 88),(R u34 Z2122 34),Z3458,Z4146⟩⟩,⟨⟨(R u65 Z225 65),Z1400,Z2512,Z3764⟩,⟨Z522,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2802 u117 117),Z3917⟩,⟨(R u82 Z903 82),Z1958,(R (R Z3119 u123 123) u128 128),Z4032⟩,⟨(R u88 Z1213 88),Z2179,Z3539,Z4167⟩⟩,⟨⟨Z300,Z1433,(R (R Z2616 u55 55) u59 59),Z3808⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),Z1790,Z2932,(R Z3939 u76 76)⟩,⟨Z950,(R u48 Z2019 48),(R Z3229 u128 128),Z4071⟩,⟨(R u88 Z1234 88),Z2223,Z3594,(R u88 Z1234 88)⟩⟩,⟨⟨Z345,(R u29 Z1510 29),Z2656,Z3848⟩,⟨Z777,(R u98 Z1836 98),Z2965,Z3982⟩,⟨(R u88 (R u82 Z1009 82) 88),(R Z2059 u112 112),Z3323,Z4107⟩,⟨(R u18 Z1299 18),(R (R Z2274 u76 76) u112 112),Z3637,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1322 82),(R (R (R u45 (R Z2300 u13 13) 45) u47 47) u61 61),Z3680⟩,⟨(R u88 Z382 88),Z1540,Z2679,Z3861⟩,⟨(R u15 Z783 15),(R u53 (R u45 Z1860 45) 53),Z2978,Z3993⟩,⟨(R u53 (R u29 Z1038 29) 53),(R u45 Z2076 45),Z3335,Z4113⟩⟩,⟨⟨(R u65 Z127 65),Z1370,(R u48 Z2448 48),Z3735⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1663 1) 34),(R u53 Z2755 53),Z3899⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1924 34),Z3087,Z4016⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u98 Z2145 98),Z3465,Z4151⟩⟩,⟨⟨(R u65 Z237 65),Z1407,(R u34 (R u18 Z2557 18) 34),Z3789⟩,⟨(R u15 Z530 15),Z1765,(R (R Z2881 u24 24) u55 55),(R Z3923 u76 76)⟩,⟨(R u82 Z914 82),(R (R Z1983 u47 47) u55 55),(R u125 (R (R (R Z3175 u93 93) u109 109) u117 117) 125),Z4039⟩,⟨(R u88 Z1218 88),(R (R Z2196 u47 47) u59 59),Z3560,(R u88 Z1218 88)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2636,Z3817⟩,⟨Z718,(R Z1796 u97 97),(R u125 Z2943 125),Z3946⟩,⟨Z963,(R u48 Z2028 48),(R u63 Z3268 63),Z4077⟩,⟨(R u29 Z1248 29),Z2233,Z3603,(R u29 Z1248 29)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1329 82),(R u48 (R u45 Z2331 45) 48),Z3688⟩,⟨Z406,Z1546,Z2690,Z3873⟩,⟨(R u48 (R u15 Z787 15) 48),(R u53 (R u45 Z1872 45) 53),Z2992,Z4002⟩,⟨(R (R Z1074 u93 93) u117 117),Z2093,Z3375,Z4120⟩⟩,⟨⟨Z194,(R (R Z1390 u95 95) u123 123),(R u48 (R Z2456 u47 47) 48),Z3756⟩,⟨(R (R Z507 u66 66) u76 76),(R u34 (R Z1729 u2 2) 34),(R u53 Z2762 53),Z3906⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1938 98),(R Z3094 u59 59),Z4022⟩,⟨(R u88 Z1156 88),(R u98 Z2157 98),Z3491,Z4156⟩⟩,⟨⟨(R Z270 u2 2),Z1415,(R u98 (R u82 Z2583 82) 98),Z3794⟩,⟨Z558,Z1770,(R u88 Z2898 88),(R Z3929 u76 76)⟩,⟨Z924,(R Z2006 u111 111),(R Z3200 u61 61),Z4046⟩,⟨(R u88 Z1225 88),Z2211,Z3577,(R u88 Z1225 88)⟩⟩,⟨⟨(R u15 Z320 15),Z1500,(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨Z722,(R u34 Z1802 34),Z2947,Z3954⟩,⟨(R u18 Z972 18),Z2040,(R u63 (R u48 Z3272 48) 63),Z4091⟩,⟨Z1265,(R u48 Z2241 48),Z3617,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1343,(R u48 Z2341 48),Z3716⟩,⟨(R u65 Z434 65),(R (R Z1628 u24 24) u31 31),Z2699,Z3881⟩,⟨(R u48 Z793 48),(R u34 Z1906 34),Z3004,Z4006⟩,⟨(R u18 Z1094 18),(R (R Z2115 u97 97) u109 109),Z3422,Z4141⟩⟩,⟨⟨(R u1 Z207 1),Z1394,(R u48 (R Z2460 u47 47) 48),Z3761⟩,⟨(R u15 Z517 15),(R u98 Z1739 98),Z2793,Z3914⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),Z3113,Z4028⟩,⟨(R u88 Z1210 88),Z2166,Z3498,Z4164⟩⟩,⟨⟨Z288,Z1425,Z2598,Z3803⟩,⟨(R (R Z563 u76 76) u79 79),Z1780,Z2912,(R Z3936 u76 76)⟩,⟨Z938,Z2011,(R u125 Z3210 125),Z4065⟩,⟨(R u88 Z1229 88),(R Z2220 u123 123),Z3589,(R u88 Z1229 88)⟩⟩,⟨⟨Z333,(R u29 Z1504 29),Z2653,Z3837⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47),(R u98 Z1826 98),(R u125 Z2957 125),Z3959⟩,⟨(R u82 Z998 82),Z2047,Z3318,Z4101⟩,⟨Z1288,Z2257,Z3632,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1364 u31 31) u59 59),Z2374,Z3722⟩,⟨(R u65 Z443 65),(R u88 Z1643 88),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3885⟩,⟨Z817,(R u34 Z1916 34),Z3017,Z4012⟩,⟨(R u88 (R u82 Z1114 82) 88),(R u34 Z2125 34),Z3460,Z4147⟩⟩,⟨⟨(R u65 Z226 65),Z1401,(R (R Z2537 u97 97) u117 117),Z3773⟩,⟨(R u15 Z524 15),Z1746,(R Z2804 u117 117),(R Z3918 u76 76)⟩,⟨(R u82 Z907 82),Z1962,(R (R Z3120 u123 123) u128 128),Z4033⟩,⟨(R u88 Z1214 88),Z2185,Z3540,(R u88 Z1214 88)⟩⟩,⟨⟨(R u15 Z302 15),Z1438,(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),Z1791,(R (R Z2933 u59 59) u61 61),Z3941⟩,⟨Z951,(R u48 Z2020 48),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4072⟩,⟨Z1235,(R u48 Z2224 48),Z3595,Z1235⟩⟩,⟨⟨(R Z347 u79 79),Z1513,Z2665,Z3849⟩,⟨(R u15 Z778 15),(R u98 Z1837 98),Z2966,Z3983⟩,⟨(R u82 Z1011 82),(R Z2063 u112 112),Z3325,Z4108⟩,⟨(R u18 Z1303 18),(R (R Z2275 u76 76) u112 112),Z3639,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1323 82),(R (R (R u45 (R Z2302 u13 13) 45) u47 47) u61 61),Z3683⟩,⟨(R u88 Z387 88),Z1541,Z2680,Z3864⟩,⟨(R u48 (R u15 Z784 15) 48),(R u53 (R u45 Z1866 45) 53),Z2989,Z3994⟩,⟨(R u53 (R u29 Z1043 29) 53),(R u45 Z2077 45),Z3337,Z4116⟩⟩,⟨⟨(R u65 Z128 65),Z1375,(R u48 Z2449 48),Z3737⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1666 1) 34),(R u53 Z2756 53),Z3900⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),Z3091,Z4017⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),(R u98 Z2148 98),Z3467,Z4152⟩⟩,⟨⟨(R u65 Z238 65),Z1411,(R u34 (R u18 Z2560 18) 34),Z3791⟩,⟨(R u15 Z531 15),Z1766,(R (R Z2883 u24 24) u55 55),(R Z3925 u76 76)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1984 u47 47) u55 55),Z3177,Z4042⟩,⟨(R u88 Z1222 88),Z2198,Z3572,(R u88 Z1222 88)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3823⟩,⟨Z719,Z1799,(R u125 Z2944 125),Z3949⟩,⟨Z964,(R u48 Z2029 48),(R u63 Z3269 63),Z4078⟩,⟨(R u29 Z1254 29),(R u48 Z2235 48),Z3613,(R u29 Z1254 29)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1332 82),(R u48 (R u45 Z2332 45) 48),Z3691⟩,⟨(R u1 Z420 1),(R Z1548 u93 93),Z2691,Z3874⟩,⟨Z789,Z1882,Z2994,Z4003⟩,⟨Z1076,Z2094,Z3382,Z4121⟩⟩,⟨⟨(R u1 Z200 1),(R Z1391 u123 123),(R u48 (R Z2457 u47 47) 48),Z3758⟩,⟨(R (R Z509 u66 66) u76 76),(R u98 Z1735 98),Z2767,Z3907⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1942 98),(R Z3096 u59 59),Z4023⟩,⟨(R u88 Z1158 88),(R u98 Z2158 98),Z3493,Z4157⟩⟩,⟨⟨(R Z272 u2 2),Z1418,(R u98 (R u82 Z2586 82) 98),Z3799⟩,⟨(R (R Z559 u76 76) u79 79),Z1777,(R u88 Z2901 88),(R Z3932 u76 76)⟩,⟨Z926,(R (R Z2008 u111 111) u119 119),(R Z3201 u61 61),Z4047⟩,⟨(R u88 Z1226 88),(R (R Z2217 u111 111) u123 123),Z3578,(R u88 Z1226 88)⟩⟩,⟨⟨Z323,(R u29 Z1501 29),(R (R Z2646 u119 119) u123 123),Z3831⟩,⟨Z723,(R u34 Z1810 34),Z2948,Z3955⟩,⟨(R u18 Z974 18),Z2041,(R u63 Z3273 63),Z4095⟩,⟨Z1277,(R u48 Z2242 48),Z3618,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1344,(R u48 Z2342 48),Z3718⟩,⟨(R u65 Z437 65),(R Z1629 u31 31),(R u53 Z2706 53),Z3882⟩,⟨(R u48 Z795 48),(R u34 Z1910 34),Z3007,Z4009⟩,⟨(R u18 Z1095 18),Z2117,Z3424,Z4142⟩⟩,⟨⟨(R u1 Z213 1),Z1395,Z2488,Z3762⟩,⟨(R u15 Z518 15),(R u98 Z1740 98),Z2794,Z3915⟩,⟨(R u82 Z901 82),(R u98 Z1950 98),Z3117,Z4030⟩,⟨(R u88 Z1211 88),Z2170,Z3536,Z4165⟩⟩,⟨⟨Z293,Z1427,Z2610,Z3805⟩,⟨Z575,Z1781,Z2920,(R Z3937 u76 76)⟩,⟨Z941,(R u48 Z2013 48),(R u125 Z3211 125),Z4067⟩,⟨(R u88 Z1230 88),(R (R Z2221 u111 111) u123 123),Z3591,(R u88 Z1230 88)⟩⟩,⟨⟨Z336,(R u29 Z1507 29),Z2654,Z3842⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1827 98),Z2958,Z3960⟩,⟨(R u82 Z1000 82),Z2053,Z3319,Z4103⟩,⟨(R u18 Z1293 18),(R (R Z2271 u76 76) u112 112),Z3633,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1366 u31 31) u59 59),Z2375,Z3724⟩,⟨(R u65 Z446 65),(R u88 Z1646 88),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3886⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u34 Z1917 34),Z3071,Z4013⟩,⟨(R u88 (R u82 Z1115 82) 88),(R u34 Z2128 34),Z3462,Z4148⟩⟩,⟨⟨(R u65 Z227 65),Z1402,(R (R Z2539 u97 97) u117 117),Z3774⟩,⟨(R u15 Z525 15),Z1752,Z2859,(R Z3920 u76 76)⟩,⟨(R u82 Z909 82),Z1971,(R (R Z3122 u123 123) u128 128),Z4035⟩,⟨(R u88 Z1215 88),(R (R Z2191 u47 47) u59 59),Z3542,(R u88 Z1215 88)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1441 u76 76),(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z1792,(R (R Z2934 u59 59) u61 61),Z3942⟩,⟨Z952,Z2021,(R u63 Z3265 63),Z4073⟩,⟨(R u29 Z1236 29),(R u48 Z2228 48),Z3596,(R u29 Z1236 29)⟩⟩,⟨⟨(R Z348 u79 79),Z1526,Z2670,Z3854⟩,⟨(R u15 Z779 15),(R u98 Z1839 98),Z2968,Z3984⟩,⟨Z1023,Z2064,Z3327,Z4110⟩,⟨(R u18 Z1306 18),(R u45 Z2281 45),Z3641,(R u18 Z1306 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
