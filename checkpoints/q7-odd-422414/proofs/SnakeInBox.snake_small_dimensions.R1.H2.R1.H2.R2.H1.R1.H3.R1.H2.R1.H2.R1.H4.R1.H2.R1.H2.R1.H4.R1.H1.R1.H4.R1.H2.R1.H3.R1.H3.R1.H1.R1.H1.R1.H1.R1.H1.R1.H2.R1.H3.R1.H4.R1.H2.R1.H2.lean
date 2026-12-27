import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s2563650 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128657491050586) (lf 155655) (lf 155655)) (lf 102266796671155) (lf 119311441764505) (lf 3211577)) (node (lf 1812111379) (lf 630851) (lf 53332555800609) (lf 3309929)) (node (lf 18144022421519) (lf 6241755211) (lf 58830516477995) (lf 10470227992)) (node (lf 12416524455) (lf 120410953392339) (lf 958573) (lf 113261375242286))) (node (node (node (lf 109962438246537) (lf 128658296356966) (lf 109962438246537) (lf 109962438246537)) (lf 1396146674501828630) (lf 50033349713947) (lf 3211591)) (node (lf 47830836387863) (lf 56630151012359) (lf 106993846205060452603936802) (lf 3391859)) (node (lf 2214797329) (lf 1695823) (lf 893005) (lf 136349643374616)) (node (lf 12550774955) (lf 14295916693) (lf 3416479) (lf 12214640694))) (node (node (lf 112710479126669) (lf 66524279136281) (lf 53332555817037) (lf 3359063)) (node (lf 48932092846103) (lf 7047094345) (lf 1892455) (lf 3219847)) (node (lf 1482925) (lf 1712209) (lf 1666395090623021106) (lf 16644276344)) (node (lf 25841409253391) (lf 47834326425623) (lf 3244315) (lf 16644522104))) (node (node (lf 1187857) (lf 102816283967642) (lf 1008927827197264028) (lf 3408225)) (node (lf 155033153003538) (lf 58829979639883) (lf 127008761233574) (lf 9663922192)) (node (lf 127005338443943) (lf 123709085573265) (lf 136905641320629) (lf 11677319203)) (node (lf 401449) (lf 53332287348809) (lf 3162411) (lf 126457662455886)))) (node (node (node (node (lf 1006706695) (lf 15369764960) (lf 1006706695) (lf 1006706695)) (lf 12148170901) (lf 136903762043081) (lf 3440961)) (node (lf 3422773267) (lf 1745097) (lf 12986944728738600452128) (lf 3457387)) (node (lf 10551681742394114621454) (lf 6241755149) (lf 1630361895557480490) (lf 100065759117336)) (node (lf 11879653513) (lf 119861130461395) (lf 3129438) (lf 11677769774))) (node (node (node (lf 1400973) (lf 136355146301546) (lf 1400973) (lf 1400973)) (lf 101717107957911) (lf 12765570287405265141786) (lf 3195211)) (node (lf 47832446984211) (lf 118211393167559) (lf 128658297356515) (lf 3277173)) (node (lf 123705863938201) (lf 12322848423588720623686) (lf 7315726385) (lf 12215091254)) (node (lf 129205167055019) (lf 14832803989) (lf 3547567) (lf 133053121708086))) (node (node (lf 25840603766799) (lf 66524279021593) (lf 6510321749) (lf 3539287)) (node (lf 84628054252200188107210760) (lf 14564270279) (lf 1612345848116297798) (lf 3441021)) (node (lf 1368103) (lf 5436465225) (lf 133605898215603) (lf 1523742)) (node (lf 1360112928808026126) (lf 12617996332616565440534) (lf 3473695) (lf 15033172035))) (node (node (lf 82209907429036952849072140) (lf 102816283967642) (lf 6510338135) (lf 3514795)) (node (lf 120409073885339) (lf 120410416455883) (lf 7047274537) (lf 12483428368)) (node (lf 126455515512999) (lf 941365585509941392) (lf 1117027413064843444) (lf 13825064995)) (node (lf 97318457409704) (lf 66526426882073) (lf 3440943) (lf 119861129461846)))) (node (node (node (node (lf 4764852231) (lf 136354475212896) (lf 4764852231) (lf 4764852231)) (lf 16443154581) (lf 136903762026649) (lf 3547567)) (node (lf 117108525703317) (lf 1876181) (lf 15101305041) (lf 3375473)) (node (lf 10551960965571011592206) (lf 13758980237) (lf 129207851638955) (lf 117657945423896)) (node (lf 15637749897) (lf 1744981) (lf 3187075) (lf 133052584837166))) (node (node (lf 1663119) (lf 101167352135846) (lf 120960977617098) (lf 3440975)) (node (lf 47832446984199) (lf 117661570236615) (lf 827491) (lf 3375481)) (node (lf 319523) (lf 114912858300615) (lf 202317388120112) (lf 14362574934)) (node (lf 11879686315) (lf 52232775721043) (lf 3244301) (lf 14362820694))) (node (node (lf 43432789794823) (lf 136901614297257) (lf 123709890977997) (lf 3359067)) (node (lf 119307280490633) (lf 15638077641) (lf 128108608643271) (lf 3383707)) (node (lf 30239724199943) (lf 6510223437) (lf 1099011914909499570) (lf 14630469662)) (node (lf 96768768655502) (lf 118211661586583) (lf 3195173) (lf 15704342595))) (node (node (lf 114910844559497) (lf 401441) (lf 6376087631) (lf 3342691)) (node (lf 720662262378037388) (lf 14698520779) (lf 8121032745) (lf 119856431841296)) (node (lf 3825541159) (lf 63227757764691) (lf 66527500640313) (lf 1876003)) (node (lf 1466419) (lf 66526963769417) (lf 3162419) (lf 126458199326806)))) (node (node (node (node (lf 9740205152083657170950) (lf 16241279077) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 31339772796951) (lf 51133398278219) (lf 3260741)) (node (lf 1237015) (lf 56630151028807) (lf 15101206689) (lf 3482023)) (node (lf 53328528793625) (lf 15906611405) (lf 129207784521898) (lf 15369175064)) (node (lf 163834346430498) (lf 7852466261) (lf 3285391) (lf 113261912113206))) (node (node (lf 909820593553129612) (lf 1515577) (lf 990912328639266970) (lf 3244369)) (node (lf 14362787991) (lf 5436416071) (lf 1876195) (lf 3473785)) (node (lf 160535408869410) (lf 936862535504150670) (lf 64329148424243) (lf 1876124)) (node (lf 15906218125) (lf 52232775720983) (lf 3490065) (lf 1876154))) (node (node (lf 11745239183) (lf 833265998702641304) (lf 123709890928797) (lf 3244381)) (node (lf 7969822190145161576584) (lf 1663051) (lf 127558852821158) (lf 3506559)) (node (lf 88858040197222780681601030) (lf 123709085573325) (lf 7852679253) (lf 15435874334)) (node (lf 3288719401) (lf 118211594469526) (lf 3326245) (lf 119860592590926))) (node (node (lf 7674638247921714299016) (lf 614467) (lf 6375989279) (lf 3457383)) (node (lf 990878240020267148) (lf 15772278987) (lf 136904835670185) (lf 126453501706256)) (node (lf 7046832169) (lf 63227757748243) (lf 1693419987324829752) (lf 16643981347)) (node (lf 102816619602099) (lf 103972048106303450790821912) (lf 3408183) (lf 123159932829786))))) (node (node (node (node (node (lf 548871) (lf 133055537627226) (lf 548871) (lf 548871)) (lf 133053122248883) (lf 123709622509769) (lf 3350935)) (node (lf 1812127763) (lf 696393) (lf 53332287299617) (lf 3342697)) (node (lf 52229017165847) (lf 6241787981) (lf 1630362445917470794) (lf 10200793112)) (node (lf 11342766217) (lf 133605092925651) (lf 958557) (lf 117659421818926))) (node (node (node (lf 109962438312073) (lf 133056342933606) (lf 109962438312073) (lf 109962438312073)) (lf 1396146674501730326) (lf 12765570287955625001034) (lf 3293511)) (node (lf 47832447000599) (lf 98530627489893313900199942) (lf 106994141352965631956762658) (lf 3424627)) (node (lf 6509830169) (lf 44535523139655) (lf 130307900154029) (lf 1277982)) (node (lf 129205167038635) (lf 14832836821) (lf 3449251) (lf 15369420854))) (node (node (lf 1171471) (lf 3825541145) (lf 6510321755) (lf 3408215)) (node (lf 48932092911641) (lf 7047159881) (lf 57731273482311) (lf 3375485)) (node (lf 1876141) (lf 53331750412365) (lf 134706483716307) (lf 286750)) (node (lf 1360113478899417126) (lf 12617996333166656897094) (lf 3326235) (lf 13825065027))) (node (node (lf 26940249612303) (lf 12550815914) (lf 995415378645057692) (lf 3440993)) (node (lf 155037179535378) (lf 12175256455500821782594) (lf 1908841) (lf 9663963152)) (node (lf 127005875314855) (lf 123709085556881) (lf 134706483601589) (lf 12214255651)) (node (lf 401425) (lf 66526963769431) (lf 3309867) (lf 128656685744206)))) (node (node (node (node (lf 2617319431) (lf 126458870415456) (lf 2617319431) (lf 2617319431)) (lf 16443154611) (lf 119311441666201) (lf 3473729)) (node (lf 5570256915) (lf 1876169) (lf 12986944728738332016672) (lf 3506539)) (node (lf 10551960966121102983190) (lf 14027432139) (lf 130307900334283) (lf 12483493912)) (node (lf 15637815465) (lf 133055269994707) (lf 2040033) (lf 15369355310))) (node (node (node (lf 1663117) (lf 136355683172466) (lf 1663117) (lf 1663117)) (lf 101717107859607) (lf 121510733439179) (lf 3244363)) (node (lf 30238650327047) (lf 127007486189767) (lf 133056343867619) (lf 3309941)) (node (lf 123705863938193) (lf 12322848423588720623630) (lf 7315529777) (lf 1523868)) (node (lf 15772016811) (lf 16443416725) (lf 3383707) (lf 136351656640566))) (node (node (lf 43432789811215) (lf 11511308765289750265880) (lf 6510321741) (lf 3178841)) (node (lf 101715094462613) (lf 15638012103) (lf 1612345848116297766) (lf 3473789)) (node (lf 30239724216359) (lf 6510223439) (lf 134156727894226) (lf 548894)) (node (lf 97318524477583) (lf 119311441748167) (lf 3490079) (lf 827459))) (node (node (lf 82209907429036952849072136) (lf 102816283967642) (lf 6510338127) (lf 3539297)) (node (lf 14698373275) (lf 129206509478091) (lf 66527500755017) (lf 9664225296)) (node (lf 126456052383911) (lf 1008921229187940496) (lf 2039929) (lf 14362001443)) (node (lf 97318457409680) (lf 66526963769429) (lf 3457327) (lf 123159664394326)))) (node (node (node (node (lf 2617434119) (lf 15435874405) (lf 2617434119) (lf 2617434119)) (lf 1098979476296319124) (lf 123709622395033) (lf 3178821)) (node (lf 117110136316053) (lf 125358554317000) (lf 15101304993) (lf 3408241)) (node (lf 1318945) (lf 14832771277) (lf 129758144512202) (lf 119856968712216)) (node (lf 8560118009301034123400) (lf 5973385299) (lf 3195139) (lf 136351119769646))) (node (node (lf 1400987) (lf 101167352135830) (lf 990912328639266970) (lf 3457359)) (node (lf 118209782161559) (lf 126457663258823) (lf 860261) (lf 3408249)) (node (lf 352291) (lf 114912858267791) (lf 202317387923504) (lf 14631010394)) (node (lf 15906218155) (lf 48934106587207) (lf 3326221) (lf 14631256154))) (node (node (lf 43433863667727) (lf 136901614297241) (lf 123709890977949) (lf 3391835)) (node (lf 119309428007061) (lf 14027399305) (lf 128108608413863) (lf 3408255)) (node (lf 56628540203047) (lf 6510223433) (lf 133605831098546) (lf 15033171998)) (node (lf 96218677297294) (lf 118761685926086) (lf 3227941) (lf 16241279043))) (node (node (lf 114910844690577) (lf 3825606689) (lf 6376087583) (lf 3359079)) (node (lf 8117288054694580748428) (lf 15772262603) (lf 108807751456828358694338600) (lf 123154966773776)) (node (lf 2751782921) (lf 63228026200147) (lf 1693419988130267224) (lf 15435874339)) (node (lf 63225610002451) (lf 53332287234073) (lf 3277107) (lf 128657222615126)))) (node (node (node (node (lf 92919001391241) (lf 16242221170) (lf 92919001391241) (lf 92919001391241)) (lf 31339772698647) (lf 51133398278171) (lf 3293509)) (node (lf 17044108140563) (lf 56630687899719) (lf 1013430876934635680) (lf 3506545)) (node (lf 2214846481) (lf 14832738445) (lf 1941613) (lf 126454038577176)) (node (lf 102816082665643) (lf 14564368595) (lf 3293443) (lf 117659958689846))) (node (node (lf 17985798157) (lf 3825655849) (lf 120410617757850) (lf 3162451)) (node (lf 1253401) (lf 5973286983) (lf 1908965) (lf 3506553)) (node (lf 1417385) (lf 114363102478478) (lf 1666395641519816786) (lf 15436316774)) (node (lf 1433647) (lf 48934106488855) (lf 3522833) (lf 15436562534))) (node (node (lf 13892722831) (lf 1116994424628740264) (lf 123709890863261) (lf 3162463)) (node (lf 7969822190145161560200) (lf 50033081294923) (lf 1044962122311188646) (lf 3539327)) (node (lf 88859811084653856798556166) (lf 114912858316945) (lf 8121131093) (lf 15704342558)) (node (lf 3288719377) (lf 1777753) (lf 3162407) (lf 123159127523406))) (node (node (lf 7674638256168252850316) (lf 680003) (lf 105784551419033653416149022) (lf 3506535)) (node (lf 990879889489035404) (lf 15772377291) (lf 1049465172316979368) (lf 128652524994576)) (node (lf 7046897705) (lf 63228026183699) (lf 16712016089) (lf 100067235512366)) (node (lf 133602945179827) (lf 103972048137830297449857048) (lf 3424567) (lf 14630559834))))) (node (node (node (node (node (lf 548883) (lf 136354072559706) (lf 548883) (lf 548883)) (lf 133053390684339) (lf 136904298930391) (lf 3375425)) (node (lf 3422740499) (lf 11953940565911115726914) (lf 12986944728738600517712) (lf 3359083)) (node (lf 52229017165839) (lf 7315529805) (lf 1630362445917470762) (lf 10200834072)) (node (lf 15637749927) (lf 133605361361107) (lf 893021) (lf 119858445107246))) (node (node (node (lf 1171597) (lf 136354877866086) (lf 1171597) (lf 1171597)) (lf 1396146124410372118) (lf 12765570287955625000986) (lf 3342663)) (node (lf 30238650327059) (lf 98531217785703672605851654) (lf 106994141370980030466244642) (lf 3473779)) (node (lf 6509830161) (lf 44535523106831) (lf 130307430383788) (lf 1277987)) (node (lf 15772000427) (lf 16443449557) (lf 3482023) (lf 126456051843126))) (node (node (lf 17043571204103) (lf 8120639529) (lf 6241869909) (lf 3424599)) (node (lf 48932092846089) (lf 5973286921) (lf 57731273482279) (lf 3391869)) (node (lf 1876149) (lf 5436465229) (lf 134706483716275) (lf 11677319198)) (node (lf 1360113478899417102) (lf 12617996333166656897046) (lf 3359007) (lf 14362001475))) (node (node (lf 44532435656719) (lf 12550815898) (lf 1008927826794610844) (lf 3473761)) (node (lf 12550643867) (lf 12175328513094859710530) (lf 8121032807) (lf 95667175669776)) (node (lf 127005875364007) (lf 123709085524113) (lf 1117027414004498644) (lf 1523747)) (node (lf 97318524526737) (lf 53332287348761) (lf 3326251) (lf 133054732320846)))) (node (node (node (node (lf 1543626759) (lf 128657893703776) (lf 1543626759) (lf 1543626759)) (lf 12416622741) (lf 136903762043033) (lf 3506497)) (node (lf 5570453523) (lf 1745101) (lf 123709890961617) (lf 3539307)) (node (lf 10551960966121102983182) (lf 14832738507) (lf 130307900334251) (lf 10201096216)) (node (lf 12416524425) (lf 133055538430163) (lf 2031840) (lf 126455514972206))) (node (node (lf 1269903) (lf 100617327796375) (lf 121510733439131) (lf 3342667)) (node (lf 47830836371463) (lf 127008023060679) (lf 133056612303075) (lf 3342709)) (node (lf 123705863905425) (lf 12322848423588720590862) (lf 7047094321) (lf 1278019)) (node (lf 15772115115) (lf 9003002018649834406036) (lf 3211529) (lf 1523779))) (node (node (lf 43433863553039) (lf 101717107974297) (lf 12839366271999406669900) (lf 3211609)) (node (lf 101715631349911) (lf 13490512009) (lf 1612345848116068390) (lf 3539325)) (node (lf 56628003282983) (lf 53331750412305) (lf 134156727894194) (lf 13825064990)) (node (lf 96768768688294) (lf 119311441748119) (lf 3522847) (lf 1876035))) (node (node (lf 82209907429036952849055752) (lf 466993) (lf 6510338079) (lf 3162467)) (node (lf 119859250954395) (lf 13893214411) (lf 66527500754985) (lf 113259361976336)) (node (lf 126456052433063) (lf 1728595) (lf 66528306077785) (lf 14630469667)) (node (lf 97318457376912) (lf 53332287332377) (lf 3506479) (lf 14362124374)))) (node (node (node (node (lf 4764917767) (lf 15436914790) (lf 4764917767) (lf 4764917767)) (lf 1499191) (lf 1794139) (lf 3195205)) (node (lf 116560313385109) (lf 1630279) (lf 15101272273) (lf 3441009)) (node (lf 18144022437905) (lf 15906513101) (lf 129758144512170) (lf 123155503644696)) (node (lf 1400875) (lf 6241820755) (lf 3227907) (lf 12483739702))) (node (node (lf 1663131) (lf 101167352037526) (lf 120960977617050) (lf 3490127)) (node (lf 12215058583) (lf 126458200129735) (lf 893029) (lf 3424633)) (node (lf 417827) (lf 113813078204559) (lf 202317119488048) (lf 15033663584)) (node (lf 11879686285) (lf 48934106587159) (lf 3211535) (lf 15033909344))) (node (node (lf 9961593097067841052678) (lf 136901614280857) (lf 121510733455517) (lf 3473755)) (node (lf 7969714099905612644488) (lf 15638143177) (lf 127008828350631) (lf 3441023)) (node (lf 56628003266567) (lf 6510223377) (lf 2007157) (lf 827422)) (node (lf 1450033) (lf 118761685926038) (lf 3260709) (lf 16643981379))) (node (node (lf 6493974569610265067656) (lf 175925618933792) (lf 6376054863) (lf 3408231)) (node (lf 990879889489084564) (lf 129207314800843) (lf 136904835915977) (lf 9664503824)) (node (lf 3825606697) (lf 63228026216531) (lf 1693419988130267192) (lf 15704342563)) (node (lf 1378131176212152338) (lf 66526963769369) (lf 3309875) (lf 133055269191766)))) (node (node (node (node (lf 110511187435657) (lf 16643981413) (lf 110511187435657) (lf 110511187435657)) (lf 30239992635415) (lf 51133398212635) (lf 3342661)) (node (lf 17044108140551) (lf 56630687948871) (lf 1859683) (lf 3539313)) (node (lf 53328528793617) (lf 15906480269) (lf 893035) (lf 128653061865496)) (node (lf 11745468587) (lf 14832804051) (lf 3326211) (lf 119858981978166))) (node (node (lf 10537279629) (lf 3825655833) (lf 1810525) (lf 3277139)) (node (lf 48930482233367) (lf 7047028807) (lf 1941733) (lf 3539321)) (node (lf 1482921) (lf 114363102445710) (lf 1666395641519816754) (lf 15704752234)) (node (lf 26941189349415) (lf 52232641470535) (lf 3424537) (lf 15704997994))) (node (node (lf 113811198713999) (lf 1116994424494424216) (lf 1008927827197329612) (lf 3318163)) (node (lf 1269787) (lf 58829174317131) (lf 1044962122311188646) (lf 83572547584016)) (node (lf 88859811120682653817520134) (lf 123709085573321) (lf 13724918087124272316500) (lf 16241279006)) (node (lf 401455) (lf 53332287348821) (lf 3309863) (lf 13825253454))) (node (node (lf 7674638256168252850312) (lf 811075) (lf 1843297) (lf 3539303)) (node (lf 18144022454295) (lf 1679437) (lf 1117020815994978472) (lf 133050571571216)) (node (lf 7046766601) (lf 102157552558725185994768402) (lf 1121530463204868280) (lf 12483674158)) (node (lf 133603213615283) (lf 123709622509781) (lf 3473719) (lf 15369715802))))) (node (node (node (node (node (lf 1161964990027153414) (lf 15033213024) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 12416622771) (lf 123709622509721) (lf 3408193)) (node (lf 5570224147) (lf 1679561) (lf 12986944728738600517664) (lf 3391851)) (node (lf 17044242358287) (lf 7315628109) (lf 1630362445917274154) (lf 95667712540696)) (node (lf 12416589993) (lf 133605361377491) (lf 208914994790492) (lf 123156980039726))) (node (node (node (lf 1269901) (lf 133056611369066) (lf 1269901) (lf 1269901)) (lf 101717107957927) (lf 12765570287955624935450) (lf 3162443)) (node (lf 47830836371475) (lf 98531217821732469624815622) (lf 133606435250403) (lf 3539315)) (node (lf 88521223381137) (lf 43435743043599) (lf 7315726417) (lf 11678220334)) (node (lf 12550791339) (lf 16443482325) (lf 3514795) (lf 128655075131446))) (node (node (lf 43431850270727) (lf 8120639513) (lf 6241869901) (lf 3490135)) (node (lf 84628054252200188107210772) (lf 14027399367) (lf 57731273252903) (lf 3416479)) (node (lf 125356406571176) (lf 53331750412361) (lf 134706483585203) (lf 12214255646)) (node (lf 1360113478899384334) (lf 12617996333166656798742) (lf 3440927) (lf 14630469699))) (node (node (lf 44533509398543) (lf 12550750362) (lf 6510338139) (lf 3490145)) (node (lf 14698127515) (lf 12175328519691929477186) (lf 7047274569) (lf 100065222246416)) (node (lf 100067236446375) (lf 1008921229322191048) (lf 1103514964915290292) (lf 548899)) (node (lf 97318524493969) (lf 66526426882121) (lf 3359023) (lf 136353267253326)))) (node (node (node (node (lf 2617368583) (lf 133055940280416) (lf 2617368583) (lf 2617368583)) (lf 16443187381) (lf 123709622493337) (lf 3522881)) (node (lf 99516339658901) (lf 1876173) (lf 15101305049) (lf 3285391)) (node (lf 10551960966121102950414) (lf 15906480331) (lf 130307900137643) (lf 113259898847256)) (node (lf 15637881001) (lf 133055538446547) (lf 3162371) (lf 128654538260526))) (node (node (lf 1400975) (lf 828762948696850582) (lf 121510733373595) (lf 3359055)) (node (lf 47832447049751) (lf 127008023109831) (lf 1876069) (lf 3252619)) (node (lf 123156108083344) (lf 12322848423038629232654) (lf 202317388120144) (lf 13825704014)) (node (lf 1053944579064430763) (lf 1761367) (lf 3227913) (lf 13825949774))) (node (node (lf 25840603750407) (lf 101717107875993) (lf 123709890978005) (lf 3342681)) (node (lf 101715094462601) (lf 14564335817) (lf 1612345298024710182) (lf 3359103)) (node (lf 56628540153895) (lf 5436465169) (lf 134156727763122) (lf 14362001438)) (node (lf 96768768688270) (lf 119311441649815) (lf 3178789) (lf 15435874371))) (node (node (lf 114908697043081) (lf 466977) (lf 6376087639) (lf 3309923)) (node (lf 121506572181645) (lf 129207314784459) (lf 8121032777) (lf 117657408552976)) (node (lf 1384489) (lf 50033618231379) (lf 66528305946681) (lf 15033172003)) (node (lf 97318323159184) (lf 66526426865689) (lf 3522863) (lf 15369683030)))) (node (node (node (node (lf 4765048839) (lf 15705350250) (lf 4765048839) (lf 4765048839)) (lf 31339772796967) (lf 52233044189259) (lf 3227973)) (node (lf 116560313417877) (lf 47834058006599) (lf 15101272225) (lf 3457393)) (node (lf 2214846489) (lf 14027432077) (lf 129758144315562) (lf 10201374744)) (node (lf 163830319898658) (lf 6241853525) (lf 3260675) (lf 12214362166))) (node (node (lf 1663147) (lf 100617260679318) (lf 120960977551514) (lf 3539279)) (node (lf 14362542231) (lf 1646665) (lf 958565) (lf 3449251)) (node (lf 811043) (lf 114363102478534) (lf 1990771) (lf 1278053)) (node (lf 15906250925) (lf 52232775721031) (lf 3244303) (lf 1523813))) (node (node (lf 9961593105863934074886) (lf 136901614182553) (lf 121510733389981) (lf 3490139)) (node (lf 7969822190145161576596) (lf 15638012041) (lf 127558852821190) (lf 3473791)) (node (lf 56628540137479) (lf 101553310987325458780586000) (lf 8121131123) (lf 1875998)) (node (lf 3288719401) (lf 118761685827734) (lf 3309861) (lf 117661569302606))) (node (node (lf 7674566190327676371080) (lf 581699) (lf 6376054815) (lf 3424615)) (node (lf 990879889489084556) (lf 14698537163) (lf 136904835915945) (lf 15369109520)) (node (lf 3288670217) (lf 50033618214931) (lf 1693419988130136120) (lf 16241279011)) (node (lf 1378164161560985618) (lf 103971162662587912732344344) (lf 3359031) (lf 136353804124246)))) (node (node (node (node (lf 109961364504713) (lf 16644874360) (lf 109961364504713) (lf 109961364504713)) (lf 1396146674501828646) (lf 52232909905995) (lf 3162439)) (node (lf 30238650343447) (lf 47834057990151) (lf 63229100089443) (lf 3359091)) (node (lf 6509830175) (lf 8707854109071898132620) (lf 7315742797) (lf 133051108442136)) (node (lf 129204361732267) (lf 16443416787) (lf 3350935) (lf 123157516910646))) (node (node (lf 13758505101) (lf 8120639543) (lf 53332555817045) (lf 3342675)) (node (lf 48929945346057) (lf 5973352521) (lf 2007269) (lf 3187075)) (node (lf 1876137) (lf 113813011087502) (lf 1666395641519685682) (lf 16241623154)) (node (lf 26941189316623) (lf 52232641470487) (lf 3490073) (lf 16241868914))) (node (node (lf 13892968591) (lf 102816351084699) (lf 1008927827197329564) (lf 3375457)) (node (lf 50029859659795) (lf 58829979623499) (lf 127558852591782) (lf 10470162448)) (node (lf 100617059377319) (lf 114912858284177) (lf 136905641320661) (lf 16643981342)) (node (lf 3288719377) (lf 66526426882133) (lf 3326247) (lf 15369617486))) (node (node (lf 7674638256168252833928) (lf 598083) (lf 53332555800657) (lf 3211625)) (node (lf 18144022454287) (lf 5436448843) (lf 1925227) (lf 136349106503696)) (node (lf 11879653543) (lf 102158438020455122562727954) (lf 7852630109) (lf 11677491246)) (node (lf 133603213631667) (lf 136903762043093) (lf 3522871) (lf 126458467762266))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1a416c38707a5 0x1b92417c6f303be 0xca2418c1e303ba 0xf52419c34b08d6) (w 0x132a41ac2330a8e 0xa4a41bc131026e 0xb1c19d4839859e 0x20c429a483b867e)) (q (w 0x20fe02481c4907b 0x1712420c6d10ce5 0x1adc2f445c58da2 0x211636886049087) (w 0x174423c35b0675 0x183e2d4860e9093 0x172c13a85a70c19 0x213606e82649097))) (q (q (w 0x1824427c6b70d69 0x1ad435b869490a3 0x21560f1827490a7 0xa4a42bc4a709ad) (w 0x1b442f348598816 0x1ad435b86628bcf 0x47c236848a8cc7 0x216e27285728d6b)) (q (w 0x162242ec5c50cbd 0x21862d3885f8db2 0x219608788638b96 0x219e2d586cf0b11) (w 0x1b4435848698d62 0x21b6368865e90d7 0x1b3a437c85d0d69 0x21ce32f88718da2)))) (q (q (q (w 0x21de24588758b12 0x132443cc8410d61 0x1b8243dc4e510b6 0x19742eb487d86aa) (w 0x21fe14281390c36 0x9d2440c8690aed 0x19e2428c57710a2 0x221626788838b4a)) (q (w 0x42a443c1810465 0x21a442d486f90de 0x222e43886b09113 0x10c2435c86b0bed) (w 0x21a42ba488d85ea 0x22460c284fc911f 0x20e2449c3870861 0x225e19e88958616))) (q (q (w 0x1b3c44cc6d10d21 0x226e27285890a6a 0x22761ad835f0525 0xad244fc8750d69) (w 0x1732450c33f1076 0x19a42dc48a38b52 0x70a452c69b0b73 0x65413348a782a6)) (q (w 0x22ae0ff82329153 0x98a456c5e70d21 0x77413a48af83fe 0x16242d486da9163) (w 0x17ac34c85c89167 0x22de2348588916b 0xf0a45cc2950679 0x52411b48bb852a))))) (q (q (q (q (w 0x1b542c448bd899e 0x230633b85a3117f 0x10da44bc897067d 0x230e17b833f005a) (w 0x1d4241ec4e51079 0x1d4a462c46708da 0x231646287f908e6 0x231e08f811b0de5)) (q (w 0x122c464c5710a69 0x181432f869104ea 0x1fa415787fe9197 0x233e1b0833c919b) (w 0x87a2f8c6bf0be1 0x83c2b448d1847e 0x7642788530841f 0xb1c16783d683b3))) (q (q (w 0x235644c867291a7 0x214c29848d78a5e 0x236628e84e50af2 0x16942e4884d0219) (w 0x27c08748db8bd6 0x81c10048dd8232 0x22561cd889491bf 0xa1432c86af0c2d)) (q (w 0x59426c444d889a 0x238633486668cb3 0x1a64319460d8c1a 0x18d6334863491c7) (w 0x168c2fd48e58bda 0x239e42e84888b47 0x1942474c46f0ea1 0x39c3d948eb8da2)))) (q (q (q (w 0x167c30e48ed81ca 0x23c62ec828511df 0xcda479c35d0525 0x114447948f5855e) (w 0x22ce45985fe91e7 0x1fa242cc40110b1 0x17aa47bc47108ea 0x8e411148f98b4a)) (q (w 0x23f61ac829291f7 0x23fe3a684770fad 0x23fc23c84750e9d 0x240636885f691ff) (w 0x171c481c6b70c89 0x241e3688640920b 0x1a722e3c5a30b8d 0x1b5a484c5350b52))) (q (q (w 0x17ae2c485eb0d32 0x16a42f7490b838e 0x73a486c1c70b53 0x8fc3fb490f833a) (w 0x59411b49118f36 0x1e6c1f187aa9227 0x1b1c36249158f3e 0x169e2d385ca922f)) (q (w 0x20422e5c8450c81 0x174248cc79f047e 0x246e09c86010d82 0x17ca48ec2530465) (w 0x16662ea81f70b32 0xa1248fc7ef028d 0x167c2ec49218c26 0x17c0e9459f8272)))))) (q (q (q (q (q (w 0x10da491c1a70bb3 0x11a43a9492585ee 0x12fc2a6492788ee 0xcc13149298972) (w 0x179c32f492b84ca 0x6a428b492d838e 0x24c62538514925f 0x18ba499c4690911)) (q (w 0x24de32f89358da2 0xcf249cc6c70ca5 0x238c2e4493b8552 0x17ee42185fa927b) (w 0x210e3a284770f05 0xcf449fc031066d 0x1d5c23b87ee9283 0x1e0423c87449287))) (q (q (w 0x23a6474874e928b 0x23a423b84730fd1 0x251e17b843091d3 0x1ffa4a4c16503a5) (w 0x1d224a5c82306ea 0x11cc40249239246 0x1394266494d8ebe 0x1d7c23c87e6929f)) (q (w 0x1d7c23b87f692a3 0x212e425810e92a7 0x1d3a48dc91b0495 0x249e49387eb08da) (w 0x2556405846d0eb1 0x1d744abc49f0eb5 0x256e24f880c92b3 0x25764ac846d101e)))) (q (q (q (w 0x20224afc209012d 0x152a4b0c75708da 0x73a4b1c4b9097e 0x259e02f8965834e) (w 0x25a60e388b5021d 0x1a5a36cc6690db1 0x145c256496b8b4a 0xf8c3c9496d806a)) (q (w 0xc54292496f8f06 0xa341b54971897a 0x1b4434249738512 0x9d24bbc6b112eb) (w 0x22b4298497983b6 0x1a8e35b86a292f7 0x25f6014802f00e9 0x1a124bfc6d10d3d))) (q (q (w 0x54c3ff4685908a 0x25fc34848458f3a 0x1a8436385f89303 0x26160f882629307) (w 0xcf24c3c6b10af1 0x81c13249898682 0x161c48b86b29317 0x17ec0e446b38aea)) (q (w 0x263e35f858e931b 0x264609c80070b9e 0x1a824c9c5570ebd 0x25fc35849958d8e) (w 0x14f44c18220932f 0x15dc1dc82209307 0x16ac2d086b10bf2 0x15da1dcc69f0d42))))) (q (q (q (q (w 0xefc1d8822110d6 0x133a1dcc3b90a7e 0x1b1c33a43bf8292 0x8fc41445a18d42) (w 0x5240f8822e8bf3 0x16442c78006845f 0x16462ab853e8b1f 0x19d611e823f0e41)) (q (w 0x140a350c23f0ef5 0x54c267486b8a3a 0x12ae25c84aa9333 0x14624cdc5a50bf9) (w 0xcfa4cec033006a 0xc428c499f85ea 0x155c1dc49a1805e 0x268e11f82748773))) (q (q (w 0x15e24c3c4e5130d 0x226431749a589ca 0x16962d2860a8c5f 0x2266235846d0e99) (w 0x22643ed84790ea5 0x269e46282f51133 0x1a5a4d4c19503a5 0x26ae13a85a58b4a)) (q (w 0x11b43a349ad8a66 0x25ec0e249af8f3e 0x26ce23687449363 0x11b43ad49b58f0e) (w 0x1a6434449b7901a 0x26e60bf81ce8d13 0x1a1a4cdc99b0cf1 0x22b40e246878d8e)))) (q (q (q (w 0x136e0a484da915b 0x184c31dc6bf0c75 0x189e35f86269377 0x10ea479c44f11e5) (w 0x20c429849bd85ea 0x27064838690937f 0xf5415483fd0525 0xb2415949c387b2)) (q (w 0xf5a4e2c3d907aa 0x272620189c78552 0x14ca4e5c3870875 0x1adc33b49cd8a3a) (w 0x25ee4bd81c6939f 0xcfa443c88702d1 0x114421b49d1855e 0x2756016833a93a7))) (q (q (w 0x10c24ebc4510525 0xe8c14949d988a2 0xc4c46983d513b7 0x277e16483d493bb) (w 0x7ba4f0c30d0869 0x22541eb49e38282 0xff42018292912b 0x88c2fd81c293cb)) (q (w 0x16ac34f853a93cf 0xe7414945ab893e 0x27a622789d68d3f 0x27ae2ab83e90aed) (w 0x7ae0f6813b03d5 0x1a420f6c33107a5 0x266c11149ed9202 0x1a24283499b899a))))))) (q (q (q (q (q (q (w 0x23f61ae88fc93df 0x712456c8ad0a65 0x24242f749f191f2 0x242644382368bdf) (w 0xa14003898f0c25 0x27ce24e854c931f 0x1f5a4fac1ff046d 0x23de47b87d908de)) (q (w 0x1e0a4fbc1ff04d5 0x1e124fcc78108ea 0x12a24fdc78308de 0x11ac3c344a98972) (w 0xa3423049fd8f02 0xd54245445f88be 0x27fe01a833e88c3 0xf52500c6690d35))) (q (q (w 0xe9c2a54a03870e 0x281e1c28435140b 0x23f4504c2f5066d 0x129c3c6829d0f02) (w 0xf62505c2950f16 0x12437349df93be 0x4e2507c77b141b 0xc6c03c45998b32)) (q (w 0x73c4184a118626 0x278421d4a1383aa 0x11dc050810a93c3 0x285e0ff8552942b) (w 0x220250cc4d50955 0x21d42434a1b8aae 0x287e49c86d2943b 0x110c510c5890846)))) (q (q (q (w 0xb6c4c74a2388ce 0xb4416384de944b 0x28a6253854a944f 0x28ae21a80350861) (w 0x171e11085c7021d 0x263a516c2cd0045 0x562517c37706de 0x28c626784c909d2)) (q (w 0x1a64519c6d70b11 0x104c2078292946b 0x21864308656946f 0xf6251cc313086d) (w 0x110c2134a3b855e 0x26e64dc81d2947b 0x16224eac03513a9 0x193c1fd4a3f8da6))) (q (q (w 0x9d430182c30ae2 0x1c0ee859d0a6a 0x161429943fb8ede 0xfec1b088311483) (w 0xd0414a83c3072e 0x9e416c833b067e 0x194c3228429084a 0x1b1c35b86050d22)) (q (w 0x1b3c36986d50da2 0x10c02780a70b12 0xdd40868a150216 0x821fdc86301ba) (w 0x3540c6c0d7031a 0x12541b084990122 0xcec41d872711fa 0x264430842905b2))))) (q (q (q (q (w 0x285408580430e0e 0x1e2c3c38863021a 0xfee06e837507f6 0x18141b0883104e9) (w 0x1b3c1ed86d10936 0x18b2521c5891436 0x1c172859d0c06 0x1c1c1238578948b)) (q (w 0x21a64348578948f 0x28043334a49848e 0x292e17488469403 0x13a4526c1e10a61) (w 0x186c32e85d70272 0x1b0c2c38399050a 0x7fc2a64a4f8d22 0x294e138848894a3))) (q (q (w 0x295627383530a5d 0x784298817b04e9 0x23c252bc6910c0a 0x295c24381390732) (w 0x197c3c487610efe 0x1d12478c35306a2 0x23c42c34a57823e 0x2932478c9b30d86)) (q (w 0x23c42444a4d89e2 0x13f2478c65f1366 0x7c42a749b38abe 0x22ce459822094b3) (w 0x18ca52dc1250dc9 0x155452c4a5d946a 0x218e431810a94b3 0x1d1252fc34b0a5d)))) (q (q (q (w 0x6b44fb4a618232 0x298e1a3848a93ef 0x5a2532c4431439 0x1b1c51f4a6782fe) (w 0x3e43934a698d8a 0x162436c864694d7 0x161a536c3c70db3 0x47c50e4a6994d2)) (q (w 0x187630e828494df 0x13ea538c0d70e0d 0x8a42be85250276 0x157c1ff854f07aa) (w 0x15141184a73851a 0x6940b4825d0a32 0xf5405985250276 0xa343c58563074a))) (q (q (w 0x230646084c88ac7 0x1d142398a7589ca 0x29e6059870694ef 0x153c53dc1ff0ef9) (w 0x158e3c58a730ac6 0x237c09e84fb0af9 0x33c03a4a738402 0x9642c5836b019a)) (q (w 0x99c2be89d5005a 0x4ec0db81b909f6 0x143453981fd0a4a 0xffc2a5854f07aa) (w 0x15d2066c28d0abe 0x19cc36886b10d42 0x6cc28c849d0992 0xf4c14a852509ca)))))) (q (q (q (q (q (w 0xa343c58555074a 0x21e42bc40cf8f1a 0x9663c684e50992 0x884243886d0bed) (w 0x110c3a2809f0232 0x1c1c120846703e2 0x153c3bd83db0802 0xd04244450d819e)) (q (w 0x10c368833b0cbe 0x47c11085c70bee 0x1d14221877b0d42 0x119c28683d50132) (w 0x1e4c067854f03e2 0x1e142b1878b019a 0x17f435082208a1b 0x139426486790d32))) (q (q (w 0x171e04c878d0ef6 0x171a2fbc8d70991 0x27944e183d3052a 0x12740f8850d0f0e) (w 0x1e4c067854b0a9e 0xa343c58563019a 0x162c02d836a819b 0xad419b833f051a)) (q (w 0x143651a8696819f 0x1e4c27285638a5e 0xad419b8341019e 0x1e3428d80cd13f6) (w 0x11c40918a64819b 0x279420087870e0e 0xa343c583d307b6 0x162443888f0819f)))) (q (q (q (w 0x146c3a2811f0886 0x294c29945c788e2 0x1212339c65f0d22 0x162422186cf10da) (w 0x21b62c587868d2f 0x19a432345c78b8e 0x21e60578a6c90e3 0x127446bca750f19)) (q (w 0x2302529c54b146b 0x13940d98519093a 0x11c4146878b0a4a 0x171c3c9829d0f02) (w 0x1e0415980cf0f06 0x3363c68785019a 0x10ec067c0e70e4d 0xbe415940cd819a))) (q (q (w 0x22243c645c787a6 0xac01a8a6a94db 0x142c2a583a70756 0x214c29740cd819a) (w 0x18442ff450b90b6 0x28c12088b294d7 0x110c5308a1c94e7 0x94c2be4a758e0e)) (q (w 0x29fe43a848494fb 0x4b424d4a818682 0x223e350888e9507 0x2a162978a010909) (w 0x59a543c2630ef9 0x129c4d984d9045a 0x2a2409d85249513 0xe943c5828d07aa))))) (q (q (q (q (w 0x334253854b0aa6 0x135c17c82b09513 0x6cc4d98a8b8a32 0x8924d9c4a70276) (w 0x26cc2924a8d94d6 0x152c3c5828d1512 0xf4a066c0cd094e 0x1ec37249b38566)) (q (w 0x10c031811303aa 0xd5402d86e480c7 0x1b3c368865f090a 0x29545274a898b12) (w 0x1b3c3688691151f 0x1d843bf85891512 0x2a2619d878d0f12 0x197c3488a8f0909))) (q (q (w 0x1dfc2c486cf0da2 0x2a3e3c687890ec2 0x2a3a548c3db07a5 0x2a2654487810696) (w 0x2a22547c2b5066d 0xbf428d844308ce 0x3341498315061e 0xd2c2994a938f16)) (q (w 0x2a5e2398744952b 0x12742c58a770f25 0xa543c6802f0a32 0x1d1253bc3370676) (w 0x162c2b44a998142 0x1e0a54dc78b0416 0x13241ed829d07aa 0x1adc35886770af2)))) (q (q (q (w 0x1b3c36a80990da2 0x1dec35085891166 0x162c3c98a7b09ca 0x7c454d854b093a) (w 0x29dc3c084710f1a 0xc3c18a8a930f0e 0x2a6e066878b0526 0x223e2728555111d)) (q (w 0x4f444781690461 0x162c3c9820f0ad2 0x1e042388a9b0a9e 0x1e3418a830f14ee) (w 0x1e1c3c580cd0526 0x4f40b4488f9526 0x10c43c24a778462 0xc64187888f1527))) (q (q (w 0x223e3c580cd0526 0x13640b181ad0401 0x82c0a3856909ee 0x129c2a585530a32) (w 0xa4c1878523111e 0x2a22066c78b019a 0x295c244488f8a36 0xc54221888e9513)) (q (w 0x2a1a54dc46705fa 0x14940d985190a92 0x1e1c066878b1536 0x14bc4e083c29537) (w 0x288a4e0c34b053a 0x2a6c16c80cd06da 0x18c1964a9b8f0e 0x1a44318848b0a66)))))))) (q (q (q (q (q (q (q (w 0x191436886b70cbe 0xd2c23483c30c82 0x150c019851880c7 0xa4c1878319086e) (w 0x2a6c3c2878b070a 0x2bc0854631819a 0x18442e68745153b 0x223c2c484810db6)) (q (w 0x10dc06e84690ef6 0x1e0414e80630632 0xc7418782fd151e 0xe1c3c1878d062a) (w 0xa4c28d836d0f0e 0x33454d8785070a 0xf6c3188a7d0f16 0x17dc27183e50e0e))) (q (q (w 0x186c32e866f094a 0x18c1f083dd050a 0x14dc27f877f06da 0xd2c14e87890ec2) (w 0xbf418e8a8f0f02 0xa4c3c3830f062a 0xe1c3c1878b070a 0x1e340668a9b0f0a)) (q (w 0x2a3c3c040638a36 0x1e4c4b784e51382 0x11a4187831500c6 0xe1c1c287830526) (w 0x1e2c3c38a9b0f0a 0x1e34066836d0a36 0x173636c83c280c7 0x1432318c58b00c5)))) (q (q (q (w 0x20c43a2853108e6 0x1c1a447c33b00b6 0x27061ed84071492 0x91c524c12d0e0d) (w 0x1ac429885791062 0x4ac3934a7d8d22 0x1a4429888311537 0x126c2c486cf0da2)) (q (w 0x223c3c084711382 0x1e3427283870f0a 0x19b435f8612911f 0xd242ad84a5050a) (w 0x19ec297885b0992 0x1b4433486910d62 0x13941e186410c8e 0x12942fb4641853a))) (q (q (w 0x1b9432e834f0cde 0xa14383812d0c36 0xf9c1ef83e90936 0x27e414e864107b6) (w 0x223c3c18a8f0f02 0xbf41878319062a 0x14dc3c487610efe 0x3341b6851b09fe)) (q (w 0x18c43c984e500c6 0xbe454746418f1a 0x190406682930706 0x241c53e46478f16) (w 0x4a4393488f8786 0xfa454fc7071383 0x1e0414e888f1543 0x1e0c272849b0c8e))))) (q (q (q (q (w 0xe741c2838313f6 0x19043c582930736 0x1e3403186310f26 0x18e28d80cd06da) (w 0x146c27283410ac5 0xe141c189fb00c6 0x3343c586410526 0x18e3c686310f26)) (q (w 0x1322318c65d0d55 0x4b4372464189ca 0x223e53787448c8f 0x89e2be822711bd) (w 0x51a537c2d90a31 0xe7c2b082930a46 0x2a8e0b184d88a47 0x7ec2a64aa589ee))) (q (q (w 0x1fc3724aa78ac2 0x121424383550226 0x161c36286c70cc2 0x10da330c4670886) (w 0x19843c286c58066 0x136428c818302fe 0xc3c18c8315063a 0xe7c291829309ee)) (q (w 0x33428d878b0aaa 0x89a291c063094e 0x135c26c83cb035a 0x1e041a58a8509c6) (w 0xc3c18a88f50a32 0x146c3c582930712 0x18c25385230a9a 0x18c43114227819a)))) (q (q (q (w 0xd4c00a82a50aba 0x161c1e183c50696 0x197c3618643090a 0x194432986d10d8e) (w 0x6cc28c82d90846 0xe441c185250f06 0x119c2218227051a 0x1e2c3c4877f082a)) (q (w 0x3341b6851b0a6e 0x15ac03184a70982 0x148e3628518844f 0xe14149830f0632) (w 0x89c3c284a70c63 0x21b43c580cd00c6 0x185e30b8284844f 0x1e041a588670ce5))) (q (q (w 0xe24187831511ea 0x1054031851b0526 0x3343c5844308ce 0x44c07d87268c87) (w 0x186414283510912 0x161c2ae86a90d1e 0x1944368865f0d86 0xf8428c82d90846)) (q (w 0x14943c181b30372 0xe441c183a1073a 0x119c2218643051a 0x146c29b87890efe) (w 0x15ac03184a706da 0x21b43c580cd044e 0x18c63188784844f 0x129c066878b044e)))))) (q (q (q (q (q (w 0x13f4545422780c6 0x135a321c13b0366 0x198627186518562 0x19ce26b889109c1) (w 0x1df2362c4e30a5d 0xc3c28c8891835a 0x3343c583830526 0xe240664a85894e)) (q (w 0x2a2e0318a85082a 0x2a2c14686430a49 0x18c3c584a7150a 0x3343c58631044e) (w 0x145a031c063094e 0x18c17580cd9122 0xd2c2338696844f 0x89c4d983db0f02))) (q (q (w 0x1c9a113c78b0526 0x1e14177843108ae 0x1e2c14982270c63 0x47c244422790da) (w 0x162436786d10cbe 0x49432f89328c87 0xd6c36786e50da2 0xbac54785890682)) (q (w 0xf2234bc78308d2 0x55c5178a250152 0x197433784a5099e 0xf841ee82850c36) (w 0x19dc31984851066 0x1adc34c865f0c8a 0x1b3c36a86d70da2 0x16241a5829d08d2)))) (q (q (q (w 0x1dfc34b87811123 0xbf427f87890ec2 0x1dec3c6878b0526 0x18c4221878308d2) (w 0x2a3a318c78b0526 0x24ce14988fd05d6 0x89c29b863110d9 0x2a1617789d88c63)) (q (w 0x3c2674a8b8f0a 0x19bc2ee84a51462 0xf74142861b0cba 0x18cc242832d07c2) (w 0x1adc34c865f0cee 0x1b3c36a86d70da2 0x11a43c487610efe 0x13ea2eec34b053a))) (q (q (w 0x17742c444fb830a 0x13fc29b86970f02 0x11a410a878d05fa 0x1e0a34bc4430f06) (w 0x2a3c3c085dd116e 0xbbc218843d0626 0x13fc29b86970f0a 0x1e0c3c5829305fa)) (q (w 0x18c410a878d044e 0x22443bd422790da 0x17763c487610efe 0xa541e9802f112d) (w 0x1b5435b86770992 0x127428b878b0b12 0x1e2c14982eb0a26 0x1e4c272846700c6))))) (q (q (q (q (w 0xcc4f046318f0e 0xbac28b86310f0a 0x18c63c5829300c6 0xa6430dc61b0509) (w 0x12742eb84c90cba 0x156c0ba854b0272 0x216c2bc85350aaa 0x19a435d867b0d36)) (q (w 0xd2c27284850cce 0x1e1417784308ccf 0xf6c333843d0886 0x18c43c089fd1366) (w 0x1e243b0877f0f0e 0x1e2c14982fd0f1a 0x1c1a318c2270f26 0x11cc2c4467b848e))) (q (q (w 0x1a5c4ec87848d2f 0x19e434c86d70e8a 0xcdc24e82950992 0x139417583590a26) (w 0x222c2bc46798f1a 0x152a35dc2410d2e 0x82c2b4486d893a 0x962445c54b0aa6)) (q (w 0x222c24e8793048e 0x23bc2ef42598f16 0x156c1248159050a 0x19dc42d85790996) (w 0x1b5436886b70d62 0x1d1435d86970d9e 0x13943c487610efe 0x1e2c445849d0f26)))) (q (q (q (w 0x1e3412c82990542 0xf6c20387071516 0x18c433c87811366 0x1e2c14982fd00c6) (w 0x2a3a0acc2270f26 0x199c3c082eb1502 0x1d843bf896f0886 0x1e343c982fd0f12)) (q (w 0x2302124c78308de 0x1e1c4998781053a 0x1394149846f0492 0x222c24e878d0f26) (w 0x5643c1878b044e 0x27e44b786668493 0x114454787870f02 0xbbc218843d0626))) (q (q (w 0x1dfc0ac82490f0a 0xbf43c687890ec2 0x89c3c9878b0526 0x89e44f874482b3) (w 0x1222124c3db111d 0x26ec142425990ea 0x171c06642a186fe 0x195a2efc3ff019b)) (q (w 0x197c54446318cd2 0x195e2c486cf0da2 0x27ec54783410886 0x1772333c787082a) (w 0x1e0414e883305b6 0x14dc3be81ff0cce 0x18cc3c3844309fe 0x1e0c2c486d70d32))))))) (q (q (q (q (q (q (w 0x177620a89fb0f1a 0xd442648527149d 0x287424483e10766 0x19dc36786d10cbe) (w 0x295c2c486d50d6e 0x194c2ee82d90846 0x110c2c486d30d8e 0x1e243b0877f0f0e)) (q (w 0x1e343c1841513f6 0x127403185df0b16 0x5642af854f0a96 0x177e075843a8bbb) (w 0x171c28b80330875 0x97c3be466787fe 0x1aee28b843b0cf3 0x1e0414e8a5d1065))) (q (q (w 0x153c35d82d905ea 0x199c3c184690abe 0x17743c2858b0f0e 0x17760ac878d00c6) (w 0x144a333c0af0441 0x2441d645c78b8e 0x22461fe89b2875b 0x15e244fc9fd13f2)) (q (w 0x1dec35082210776 0x184435885ff14f6 0x162436786db0da2 0x7c43c688d709ca) (w 0x1e0c2ee87930bff 0x22de2a5849d0a9e 0x1454460c0370a25 0x1484223858691df)))) (q (q (q (w 0x1b0c30982851377 0x1b3c33686d10d7e 0x29b42c484a507ce 0x1e243b0877f0bfe) (w 0x8c22ffc4ff0a6e 0x132c11c86a10292 0x1adc35886770aea 0x162436786d50da2)) (q (w 0x13942ff8553093a 0x1e342ee87930722 0x1e0c45b81590aaa 0x171e2a285c68c27) (w 0x294c2e38a350aa5 0x18c1fe83d3052a 0x171e2ee879302b2 0x29d2066c0630199))) (q (q (w 0x1e2c06683db10b2 0x171c3c38159051a 0x91c53c45c78c26 0xa7452946138d42) (w 0x1e34227888d0f02 0x13ac1a182a093b3 0xf0c2648329010e 0x191433b8633078e)) (q (w 0x1b5436b86b70d32 0xb64150c589053a 0x14dc3c4877f0d76 0x126a275c7850722) (w 0x19161a0834f0c8e 0x1b92323ca5d0651 0xd041a7849b1536 0x191e3c6829d0c8e))))) (q (q (q (q (w 0x14dc3c4877f0541 0x17743c981590722 0xa862e3878d05b2 0x12742a986790a29) (w 0x191c3c3896f0542 0x10d444682d90f02 0x18c45b83a70862 0x171c3c285dd02b2)) (q (w 0x13ac3c042a18f06 0x2764446849d0f0e 0xe941d1854b0a9e 0x18c3c182a107b6) (w 0x17743c981590f1a 0x26ca150c5c70f0a 0x13ae1fe844f111a 0xe8c2eec0cf0869))) (q (q (w 0xe8c06646479366 0x1e141508647111a 0x1e1a066c1590b8e 0x27ec234888d089e) (w 0x2a5c3c242a18f06 0x227c15084eb0b8f 0x3360ac80cd136a 0x110c34b88730911)) (q (w 0x162450f842482b3 0x13ae46b87928543 0x20ca323c3611079 0xabc1e94677853a) (w 0x24c425388c08cf3 0x33603180cd0d2f 0xcb235dc04b0219 0x1a641eb8633052a)))) (q (q (q (w 0x162443286d70132 0x1a6611e82748c67 0x15fc07a812b137d 0x10a406e85ff0e4e) (w 0x1b1c34886530846 0x162436786d30da2 0xb642c5879309ca 0xdb403185490a26)) (q (w 0xe841c887850f1a 0x3343c58293073a 0x13ae2c584ea8bff 0x191a329c78d053a) (w 0xc419e46478682 0x1a443238a8f0d8f 0x1b3c46b86d1052a 0x1e042c585890f26))) (q (q (w 0x27ec3c687830ca6 0xe7c2ff854d093a 0x1e0c066878b0526 0x12fc2b245ff93f6) (w 0x159e25f85668acb 0x15a2107c4bf041d 0x12ec27e4569897e 0x149625e852489fb)) (q (w 0xb9a153c277054d 0x9e417242e784f2 0xb8e13c82e285cb 0x13ca0ccc1330331) (w 0x12dc2ae44f38966 0x7de09a81f68abb 0xdfa0fac13503e9 0x9ec1be437f84f6)))))) (q (q (q (q (q (w 0x65e099819686fb 0x56a0aec13102b9 0x9dc152415b8262 0xa8e13b82a2854b) (w 0x1282251c1370945 0x4dc25244a1826e 0x191e23688dc894b 0x2912329c4671479)) (q (w 0x4cc4c846cf84f2 0x1b4e13c8a248da3 0x28ba36ac46714c9 0x11b443746d784f6) (w 0x566236815890df 0x1a2cdc59b000d 0x164c003459d8b3a 0x16562ca80068b27))) (q (q (w 0x4e2003c597000d 0x174409c45978b9e 0x17462e981388b9f 0x4e22e9c5d50271) (w 0x185414241398bae 0xa1630c82848bab 0x162223dc65b08f5 0x1adc2de45898db6)) (q (w 0x16fe33485be8b7b 0x19b22ddc6110b75 0x1afc30f45d78d7e 0x176e35f85da8c23) (w 0x11ea2f0c6bf0bc1 0x1b04314447b8d7e 0x164e36085928c2b 0x17522e7c6c10b9d)))) (q (q (q (w 0x1abc2d745d58d82 0x165635785948b5f 0x185a2e8c6af0ba1 0x1a3c00346178d5e) (w 0x174e34785d2800f 0x188a142c68f0509 0x19742cd46198cba 0x186e32e861a8b37)) (q (w 0x170a2d9c6030b65 0x180c2f245c38c06 0x1676301859c8bcb 0x1282251c27d0945) (w 0x9f425244a184fa 0x128e25884a2894b 0x1292250c4b10941 0x12e425644a58962))) (q (q (w 0x180e23b8a9c895b 0x21e230fc03312d9 0xe142ff462388ee 0x1e2c06682930706) (w 0xf9c1ef861a8bff 0x19bc32dc3c30c53 0x235c45f84a51206 0x1dfc3c4858b0f26)) (q (w 0xbf41b684ff0a6e 0x1e0414e80cd0bfe 0x1e2c4fd87831266 0x19762ff828d0f1a) (w 0x19a61a083631079 0x4a407c82090129 0x10a424d80dd0e4e 0x144c16c8311061a))))) (q (q (q (q (w 0x2a5c146836d0a92 0x19b622d87268623 0x15d42c08583149d 0xa641eb86130af2) (w 0x153424e88d7052a 0x1d843bf87890622 0x24e443384e505fa 0x19a445f884f147e)) (q (w 0x1e3454b8a3312d6 0xf6c2038a468533 0x1abe14a83368d1f 0x1e0424e82eb11ae) (w 0x1a3c18882990a9a 0x19a427288bf109e 0x28fc49c8a3312d6 0x1a8214cca970f1a))) (q (q (w 0x83c2ba8613106a 0x213c34782990aaa 0x162c3c984e5117e 0x2a5c031828d0f1a) (w 0x1e1432e85ff019a 0xf24083832e8533 0x24e448188e30852 0xc4651f88bf1466)) (q (w 0xbbc289849d09d5 0x24cc2898a0b13f2 0xa641c382ef0f06 0xa3406680630f16) (w 0x18c34b42998bfe 0x147429742998532 0xa643c784e509d7 0x237a2ffc58b0f26)))) (q (q (q (w 0x9b42ba465d8452 0x25ac35885310d1f 0x2a5c35bca3310ce 0x1e4c2aa84e50a3a) (w 0x1e34254858b0a96 0x1afe14c878f0f0a 0x1e34519896b0bfd 0x292441845ff8682)) (q (w 0x25ac53e853107d2 0x17fc51988670936 0x162c3c9851d09ca 0xe0c1cd878313f6) (w 0x1e3c3c686bf073a 0x17fe3c582930532 0x17fc1c2844f1455 0x21fa2ffc78b0526))) (q (q (w 0x91c13a46bf857e 0x1b6e43386048d83 0x28fc49c884d0849 0x21ce2868532909b) (w 0x8d22fac59b0be9 0x8e435086130292 0xafc15c8579099a 0x7842cf83890c3a)) (q (w 0x220c2ad852f0a62 0x28cc35b86910d62 0x1d843bf878910ce 0x222c28e8a9709ca) (w 0x1e2c3c2858b0f26 0xa643c7878d0952 0x21e62ff82fd051a 0x227e36c8a990789))))))))) (q (q (q (q (q (q (q (q (w 0xd6433489f90a19 0x18a40f08138916f 0x219c3488a7d0a62 0x23063b0877f0f12) (w 0xf0a46ec2e9151d 0x2304438849b07b6 0x1e044fc829d10be 0x13943c188b711ba)) (q (w 0x1e4c28e836d070e 0x21e4228858b1116 0x1e2c2ff828d05fa 0xa643c7878d0952) (w 0x21e653582208bff 0x154a45bc39d1409 0x28ca46fc54d073e 0x24ce3c7886b0d12))) (q (q (w 0x11c41c18a2b0f09 0x27ea4b6c78113f2 0x1c9a4dfc3850706 0x138c35b49d988b2) (w 0x12742a586510aaa 0x1e3c28e87931266 0x138c11684d893f3 0x26445986b70ef6)) (q (w 0x237c2a5855503e2 0xf543098933093a 0x28ac3c282e113f2 0x276428e858b0f26) (w 0x17fc3c582930f02 0x24ca4fdc2990f1e 0xc443a249fd893a 0xb844fe8673052a)))) (q (q (q (w 0xe141c187850f06 0x1e042c5878b06da 0x281614c878f0bfe 0x1e141fe82e113f1) (w 0x27645028a2b13f6 0x17fc14c878f0f02 0x27e62c5878b0526 0xd844fdc8310a65)) (q (w 0x29c2ce4a058682 0x18743a2810f015a 0xcec460804309de 0x1dfc3c482d905be) (w 0x162c3c983910ec2 0x1a44502885f0b4e 0x2306089851d10ce 0x155435b84f10b3d))) (q (q (w 0x1274251854b0ce2 0x282e29b87610f12 0x24cc16c88c11525 0x1a44502849b1416) (w 0x130433c878310ce 0x1e3c28e89d90f26 0x2b436b48c18b16 0xb7c1e183c70e8a)) (q (w 0x15e43c2829509de 0x1ac44818431066e 0x24cc43388bf05b2 0x1c1c2a58247093a) (w 0x125420783a50f06 0x276446083db07fa 0x162c3c987610f12 0x65454348c18f1e))))) (q (q (q (q (w 0x287e24e85490a0a 0x1e3c51986890a3a 0xa5455083c2944b 0x281424d8a250ce6) (w 0x219c45f86911206 0xe741c1839b0f06 0x17fc4fc88c106da 0x162c3c9878b0526)) (q (w 0x230614c878f0a3a 0x19e24b6c9d912d9 0x26fc4b6884307fa 0x1e2c14985ff1182) (w 0xca414a86729183 0x217c4998635093a 0xa5c4c7496d8f16 0xe0c33c49bf853e))) (q (q (w 0x2896277887e93f3 0xdb44364a2f89e2 0x28c64b5853290db 0x140c14a849d0ce5) (w 0x1a4449a89750652 0xd041b188310a66 0x91c1a789ac947b 0x4ac38386e51062)) (q (w 0x126c39381130252 0x1e4c28e8a3d0cda 0x17fc3c582e10b16 0x26b614c878f1182) (w 0x91c51ec6db04e9 0x4a409587071062 0x44c3c98a458e4e 0x162c336849b148f)))) (q (q (q (w 0x23044d6878106b2 0x198624e86608cdb 0x6544d6c9d504cd 0x222c24e85050efa) (w 0xcdc14a83c306da 0x1e2c16c82e10f02 0x19cc1b688ba9493 0x21ac529c49d1116)) (q (w 0x217c34388711492 0x14743c58783147e 0xb8447a87809493 0xf2c3394a5d85b2) (w 0x1e2c499849d1416 0x1e4c3c7851d0982 0x1254524878f14ba 0x230414685ff0b16))) (q (q (w 0xa643c7866d07b6 0x282e2ce863e8cdb 0x2926271814909bd 0x21ca4f9c1f113e5) (w 0xd8c41888738a3a 0x230414c878f0682 0xa5450f867294bb 0x1e2c218836d0786)) (q (w 0x294c4994a1f8a3a 0x1e0c3c58a1f05b2 0x217c4388a3f0d0e 0x2a7c24d4a1f8f1e) (w 0x1e0c50f83db07d2 0x1e14228828d0bfe 0x29743c988c10cda 0xb644fe45ff8532)))))) (q (q (q (q (q (w 0x17fc1c384311116 0x114414682990f16 0x162c460866d0f0a 0x10c417489448533) (w 0x171c2288843070e 0x1b4a14cc8c10532 0x1094213837b86f6 0xa5419445ff88e2)) (q (w 0x1e2c4ec82928cdb 0x2766471832e9183 0x287e297862f0651 0x21344ca81f10a7d) (w 0x172c13a4a53947e 0xfa412380a1078a 0x4a441887070e8a 0x287a2e5c1130256))) (q (q (w 0x146c29281b314de 0x12ac272829d11de 0x196a50fc7810f1a 0x1284339866f052a) (w 0x2654438853b093a 0x196e2608a3f10be 0x219c32d86c31375 0x1dfc3c4878b143e)) (q (w 0x1e442ab837509fe 0x26ee1a087930532 0x241c19f82950791 0x9d442586050086) (w 0x1a863bd86a1015e 0x91c383809101e9 0x146c2894a1f84ea 0x46c1fd8a1e94bb)))) (q (q (q (w 0xd84372847d0e8a 0x20c439386db0936 0xa4c24d89bb06c2 0xa643c888c10f16) (w 0x172c39343fb8f26 0x1e4c1ba83fb1377 0xf4a1fdc2990f22 0x19b61b684190cda)) (q (w 0x23bc29281b3150d 0x14fc29d81f1093a 0x14845178574943f 0x19b41ea85870c26) (w 0x265431a8a1f06da 0x28fc42f86b10d86 0x1dfc3c4878110ce 0x1e2c14983910ec2))) (q (q (w 0xd0414c87910aae 0x1492336c8c10936 0x299628c8a2f8366 0xcc42558a6f8a26) (w 0x29c253ac3d30cf2 0x184e11c8613048e 0x1b6c13a811b0e89 0x20c453a83a10c26)) (q (w 0x126c33683610dca 0x1e0c460878b0526 0xfee3c9829907f6 0xfec309c1131489) (w 0x19cc3c643fb8f26 0x2916328878c8cdb 0x1e044b6c2e112d9 0x1a442728a050f1a))))) (q (q (q (q (w 0x126c1a088670d6e 0xa643c885571182 0xfec3c7851d0f26 0x91c50d43fb948e) (w 0x1c1c1ed889e940b 0xff43c18375081e 0xa643c8878b0526 0xa5c36943fb87f6)) (q (w 0x1a0244fc29f081f 0x19842b946818c36 0xbd421b46618a76 0x216c4bb886a948f) (w 0x28aa4bbc557093e 0xa743364a718702 0x10da336c78b052a 0xca416c8a75819e))) (q (q (w 0xdb429d849d0cda 0x217c35186351456 0x1e4c2ab8781117e 0x127c3c6466d8682) (w 0x1e3c25689330ce6 0x223416c8a798662 0x29ee3c8878b0862 0x219c52186911191)) (q (w 0x2a06102823094fb 0x8409e818301d6 0x46c53e4a8781b6 0xd0414c87910e8a) (w 0x126c1b088310dca 0xbd453c4a7d9182 0x29e63c8878b05b2 0x1c1c54382391485)))) (q (q (q (w 0x1d14502811b0d42 0xe8453c843714fa 0x1b944188a7b06da 0x1e2c149866d06c2) (w 0x126c3c982990f22 0x19b61fd87851182 0x19b42ee836d1375 0x1e2c1498a710f06)) (q (w 0xfec3c287931182 0x19b41cd85dc8cdb 0x1e2c14983fb0f0a 0x29c442143fb9182) (w 0x1e2c14983fb0b8e 0x148443f43fb9182 0x91c0908a3c8bbb 0x1a861ba87828cdb))) (q (q (w 0x210e2ce86250549 0x230616c80dd086d 0x29ba4ddc58b07f5 0xdb41ea4a4385ea) (w 0x9d42d2853494f3 0x20c436087068b4b 0x1b0609581130252 0x37453dc1f104c9)) (q (w 0x1a8c427866094fb 0x2882330ca6d117e 0x441534a2185c2 0x29fe1a58a7e854f) (w 0x2384543c34b1511 0xdb42114a8b90be 0x9261248786951f 0xcac1948621054d))))))) (q (q (q (q (q (q (w 0x2a4e1f8847f0baa 0x13c429a81750ae9 0x2a6628e8586952f 0x108c14a836d07a5) (w 0xe341e94a9b9066 0x2a7e24e853c953b 0xa9e19582a70651 0x144a550c4a71115)) (q (w 0xd2c1134aa9894e 0x2aae2218a8a844f 0xca2556c0b307ad 0x1672557c3030602) (w 0x135a558c32d001a 0x21c1bf4ab3852a 0x18fa55ac3c3078e 0xf1c043837f1562))) (q (q (w 0xd1c14b8ab78786 0x33415b82849573 0xf0c55a836d0c7a 0xa163c8877f0f12) (w 0x1e2c14983850199 0x2a7e0f88a9e8c7b 0x155c54b8a250ae5 0x28cc4b588bf109e)) (q (w 0x89e4b78226944b 0x14f429d808d06f9 0x2ad6073843686fb 0x28aa173c2e70651) (w 0x2af621e8abb870e 0x2af43c8834b1449 0x1dfc3c4844b0892 0x2aac3c287930ec2)))) (q (q (q (w 0xb6455a4abd844e 0xebc3bf87891526 0x2ad2549c43d07d6 0x127c3c78abf85f6) (w 0x112c3c2843d1526 0x1a8c31a837d0e4e 0x248431d88bf10be 0x1dfc3c4844b0aae)) (q (w 0x18ee1f583f1075e 0x140a549c29507ad 0x89a560c3070602 0x1e4c55e8aab0c76) (w 0x10f41138abb0f22 0x1a0a113caab0f0a 0xbbc31e463b8b3e 0x272c07384648c7b))) (q (q (w 0x2b0e15683d2957b 0x332562c60d090d 0x2b1e3c58aa10512 0xbec14382891579) (w 0x282a55ec387019a 0x14ec29e837d011a 0x89e1138a8a811b 0x10da1bec5571531)) (q (w 0x1492545c0eb05f6 0x146403181b3050e 0x1362031c4a71552 0x29da564c4e10596) (w 0x42a565c569041e 0x7c411048e791ce 0x2b3e3028274959b 0x6b4568c0e504cd))))) (q (q (q (q (w 0xa341c58a8495a7 0x1e34334849a95ab 0x25ac330865b07b6 0x26ec17e85cb1466) (w 0xc843bf87890f16 0x1e4c2ab82270f0e 0x1e0c3c2837509fe 0x22fc3518a1e8b97)) (q (w 0xdd42ab85cb050e 0x1c9c3c987830f0a 0x196e1b6888a8b97 0x2b1c330c2d9151d) (w 0x127432d4a8f80c6 0x2b1e05686d28cb7 0x291256bc29d0785 0x147435b84e309ca))) (q (q (w 0x1e442ab878f095a 0x294c21e85ca948b 0x291456a878506ea 0x1df43c183211376) (w 0x1e1c3c987910aae 0x19ec50d45cb844e 0x29161ed84130cf7 0x289416c83b30651)) (q (w 0x14ec1b683710862 0x14cc26b8521093a 0xb1c41e88310f1a 0x1e241a0836505a2) (w 0x89c3c387610efe 0x18d445f86a30f06 0x155c519896b10be 0xfa45024a258f26)))) (q (q (q (w 0x2914512849a940b 0x1e0c50287071382 0x289611387870f26 0x289456ac4530e4d) (w 0x172c11387870f22 0x14741b289fa944b 0x10f43c786450936 0x1e141ba8a53143e)) (q (w 0x281438389c1144a 0x155c2e58287148a 0x89c3c387930f22 0x22fc351877d0f06) (w 0x128a2e5ca3312d6 0xb842cb89330bae 0x13c43c68a8f0f1e 0x1c1c123857909ca))) (q (q (w 0x1d843c483db0826 0x24e445f884f0f26 0x1e1c14c8537147e 0x14743c74645844e) (w 0x27ee42b878c9383 0x1e3442b89fd09ad 0x15e421b84e505b2 0xb543838247019e)) (q (w 0xa641ed84130592 0x14cc42b89c0819f 0xb1c41e88310f1a 0xa641a0836505a2) (w 0x19142c188809383 0x33c3838785048e 0x1e4c24d83db0826 0x1e1c14c88bf109e)))))) (q (q (q (q (q (w 0x196c43540cf844e 0x28fc34382e11442 0x196e0d185248c8b 0x1e143228ad30f1d) (w 0x1e2c21e872708a6 0x172c14c82890efa 0x1c9a4fec2270f0e 0x27f40678a058d82)) (q (w 0x1e1c3c985cb1382 0x25ac2c4860f044e 0xdd452940cf9466 0xb4424d45cb8aae) (w 0x196c28949fd85aa 0x1484297465b8a32 0xbbc53a4a1f868a 0x135c24e853a944b))) (q (q (w 0x20f41e9878d06da 0x126c1a08365058e 0x28941fd89e513fa 0x183c351896b140a) (w 0x1e2c2c488bf1466 0x155c1138787019e 0x19ea41ec7930f22 0xa9a33dc3db080e)) (q (w 0x3a430c843705b2 0x13bc1a0877d0272 0x126c39384e509e2 0x19ec28e8a050d6e) (w 0x162442f860f0c6a 0x1d843c4883d0f1e 0x89c3c380cf075e 0x2b543c987910aae)))) (q (q (q (w 0x17fa41ec2270f0e 0x11c1b984210832 0xcb419484ef0a76 0x144c14a8535093a) (w 0xc2c54e86e51062 0x1e241468363062a 0xd043c287910ec2 0xa241638a9c8bff)) (q (w 0x1e344b6878e93fb 0x27f44dd86690bfe 0x25ac502849b0682 0x183c35189390c6a) (w 0x28fc42f8a330cf6 0x1e1c0678589117e 0x1e4c3c88557044e 0x2a722ffc83d0f0a))) (q (q (w 0x23ba334c289055a 0x116c1fd86690956 0x161c3c787270a36 0x28fc33d891706fa) (w 0x155c41e85ff087a 0x1e1c06787930f22 0x14344e043fb844e 0x1434309849a8a1b)) (q (w 0xfec14c84030f26 0x14361138787019e 0x222c14a82ad1469 0x1e4c3c58387105a) (w 0x17fe14c84030512 0x19143c78ad30ef9 0xa24231843d0f16 0xa642ff8785050e))))) (q (q (q (q (w 0x1e1c06783fb0a1a 0x26453c40cf844e 0xfee250853a844f 0xa4a286c1ff0461) (w 0x28ba2ffc45708aa 0x184e28985190632 0xc0417386271241 0xd2c33b83e1053a)) (q (w 0x1a042794645872e 0xb0c224844b0cef 0x14cc244848b02f2 0x217c4b588e10a5e) (w 0x18bc29946819466 0x25b60b384d8907b 0x8dc11a82070409 0xde405383c89383))) (q (q (w 0x10241ff829293fb 0xb9c1d9853a940b 0x24842eb86270942 0x12241ee83e10afe) (w 0x238c47085210d6a 0x28cc42f86810d46 0x1ad608f834b117e 0xa54517c4f509ad)) (q (w 0xb6417788330526 0x12740464a358a26 0x1224224857f146a 0x238c470851b00a2) (w 0x217c34086330d46 0x13042b588bf1466 0x1e243c58a710696 0x1d143c887610efe)))) (q (q (q (w 0x1e0c3c380cf0f0a 0x2345128a04811b 0x1e2c08f86b50f06 0x1e442b5877f0f12) (w 0x1e1427f87450f0e 0x1212046c0cf0982 0x167a2bfc44907ba 0x2954297861d09d2)) (q (w 0x18ce3b0877f0f12 0x18cc28d82fb0a25 0x47c24484490896 0x217c4708a3312d6) (w 0x1e143a287870696 0x236046878d0956 0x1ad61d183131071 0x1e1c1a5843d0c85))) (q (q (w 0x10c2046c745011a 0x47c34048398716 0x13042b5877f0f12 0x1ac05f810e8d03) (w 0x19de0bc8676944b 0x28d629785330586 0x33c1a5851d0d01 0x1e242cf46818f1e)) (q (w 0x15642c34a458ec2 0x13a4522861d0892 0x147416e8a550a5e 0x1dfc3c489330696) (w 0x219c3618691093e 0x1e44340878d0f1e 0x23604687450f0e 0xb9c028859d0c59)))))))) (q (q (q (q (q (q (q (w 0xb7614e89fd065a 0x1a062cb85e1032d 0x24ce45f86a30a75 0x234522c58b019d) (w 0x294e16c8a5c811b 0x2363c38aab0119 0x26ea52ec01b01b1 0x23253ac289051a)) (q (w 0x127428a408d948a 0xdee1b9837a948b 0x1b6636c837515ad 0x18f627a863d00c5) (w 0x29e649a88eb1535 0xa0e2ae828309e5 0x992547c3130525 0xd2c2754a9b83fe))) (q (q (w 0x21c42248ab695ab 0xa7442f8a7f0c6a 0x7f42a74ab78696 0x2ae433b4ad78ac2) (w 0x29fc2bf85330896 0xd2c28e8ad5156e 0x18d443386910cbe 0x1e1a33bc85f10e2)) (q (w 0x220c264488f911e 0x2aae55587869573 0x219c32f8a870f0d 0x2b660f8821e950f) (w 0x27ee14a829d13f5 0x18f43c68645156d 0x1dfc3c48ad50f1e 0x1a443c385370ec2)))) (q (q (q (w 0x1e0c42f863510ce 0x33c543843d1576 0x138c0468aab0f0a 0x18ac1f086168c7b) (w 0x13fc4fd82e7050a 0xa1629b877f0f12 0x147433b86331469 0x1e241a582850f1e)) (q (w 0x14dc2b587610efe 0x21c431a88670d22 0x1e1c225844910be 0x2a1c21e8abb0f06) (w 0x2345558785019e 0xe242a5408d8c7a 0x33c2c5808c850b 0x33e16c86ae811b))) (q (q (w 0x18ae1ba8a230786 0x23ac1e180cf0845 0xa3441c4633920e 0x18aa31eca430c26) (w 0x197c43884850682 0x135a315c86710be 0xe6c4464645855e 0x1abe02d833e8cef)) (q (w 0x16c41cc2f9067d 0xabc54e8973120f 0x189c17249fb882a 0x16c19d4a359242) (w 0x1b1e36388f4950f 0x25ac3624aab855e 0x12b4332851d0c8a 0xd044fd84890f1e))))) (q (q (q (q (w 0x19963c287871556 0x146c28e88ef0f1d 0x12241a98351149e 0x12ac36a88670cbe) (w 0x1e2452b86650f1a 0x2343c087610efe 0x9263c282490f0e 0x295c24483511469)) (q (w 0x288c1f083dd0cbe 0x1dfc3c4862b10ce 0x18ae1ba808d0f02 0x19962aa82390af9) (w 0x23c2315c4ff0c55 0x1e3c28e886714ae 0x9243c1862b0d8b 0x9263c887870f0a))) (q (q (w 0x1b92315c34104b1 0x197c2448355150e 0x23c6046878110ce 0x23c231ec2f50c79) (w 0x2343c082f514ae 0x9243628a570c56 0x280429942498f0e 0x1b162ff84368c57)) (q (w 0xf141e180150549 0xa241548a9c91e3 0x295e017833a93f7 0x19da55bc2f90a32) (w 0x275421b46778746 0x23d256ec2f515b7 0x198c2434adf85ee 0x2b860f0859e8cc7)))) (q (q (q (w 0x53e276814f0995 0x43a276c2170ae9 0xdd43194ae3815e 0x2b961e6857c8c67) (w 0x16c573c2d90675 0xaa4066836d1446 0xaa40664ae99282 0x1a0c3568282819b)) (q (w 0x14bc29981790b3e 0x186c355855c8507 0x10344fc82928d07 0x1b94383835b06be) (w 0x1e2c0928a611556 0x298618689da8d57 0x22322e6c2950b99 0x1a0a55ec387157a))) (q (q (w 0xa0e2c3828306a2 0x2aac1a086ab0911 0x18e17c80628d57 0x219c34886c30505) (w 0x1e24031878f0a3a 0x130429b87610efe 0x1aac3c183dd07c2 0x2343c0879310ea)) (q (w 0xa0e1cc868280c7 0x16c355c2f90675 0xd041aa86e515d7 0x2bbe2af854a95db) (w 0xf4a141c2830b0d 0x227457440cd819a 0x2bb42448a5b0f16 0x2af43c280cd0706)))))) (q (q (q (q (q (w 0x1e1c04687810f06 0x33644783db0492 0xb6417a8a230f09 0x132414a83b3066e) (w 0x186c293866f094a 0x1e241a083510506 0xf741f084ff0efe 0x22fc36189cf1512)) (q (w 0x1e043c6853710ce 0x18c43a80cd011a 0x149e3c38249111e 0x14bc35484e90ba5) (w 0xa0c1cc83510aba 0x1a443618a550b0e 0x149c3c7851d10ce 0x1dfc3c480630f1a))) (q (q (w 0x92429b87870ec2 0xd0432b4063911e 0x1e042b5896f1556 0x21d40664249811a) (w 0x1e1c447806307c6 0x14bc1a88a4e819b 0x1e3c28e88670d22 0x1d843bf8789019a)) (q (w 0x9243c684e507e2 0x18e0318787111e 0xcda066c2eb108d 0xc3434f424985d6) (w 0x1e4c2e5877c8a4f 0x195e2f981f48b97 0x1e0234fc1f10a81 0x1c9c073808d124a)))) (q (q (q (w 0x10f43c384430f0a 0xb54339406380c6 0xaac51746a989ae 0x15e429682748efb) (w 0x238442786050916 0x211e42f88bf10ce 0xf12447ca010a69 0x1a84214496f86ea)) (q (w 0xcec19e82d9055e 0x17361ba85cc8d43 0xabc20d83c30f05 0x21c419e86a1052a) (w 0xdd41e146a18c62 0x1b0c1be878e945f 0x1e0c4dd863305d6 0x233c19d82af0592))) (q (q (w 0xf6c3c58a7511fa 0x29b402d858b0f26 0xf6c2c587930aae 0x1e2c53a88fd0936) (w 0x18c04687810256 0xb2402d88ce8c67 0x126c31987910532 0x4ac3c58a7511fa)) (q (w 0x1e14031808d0f02 0x29b4350885e8c67 0xb2414c87910aae 0x1e0453a88fd119e) (w 0x162c3c9878b011a 0x18cc02d83db00c6 0x29d447e849b0f0a 0x2343c0812b0f16))))) (q (q (q (q (w 0xb244dd463380c6 0x18cc02d88cf1496 0x1e2c53a88fd0936 0x18c04687810256) (w 0x5bc1b785dc8c67 0x18c40f485310846 0x217c0ea81b50d22 0x1f403b84e510ce)) (q (w 0xb3416c878d0f06 0x233c19d82ab0552 0x23f43b0877f0f12 0x1e2c046878114ea) (w 0xadc031858b0f26 0x4ac046878100b6 0x1e1422d89bb087a 0x6d6031863308a6))) (q (q (w 0x2502319c867130d 0x19ec3c946a18552 0x12b233dc0630b16 0xa1c339833705d6) (w 0x21422e6c5370b9a 0x28dc3838121048e 0x29b433d87830b9a 0x1e0453a88fd07b6)) (q (w 0x1e4c2ab878b011a 0x172a2e6c0630b16 0x27ec3c180630b16 0x126c21e845b1376) (w 0x29d447e85370b9a 0x1b943c5808d0f02 0x172e3c280631062 0x1736209866d0e0d)))) (q (q (q (w 0x29d4336c8fd1281 0x18c04687810f16 0x12741c4888a8ec3 0x1d8414a82ab11ae) (w 0x172c3c882990d42 0x2343c08a7511fa 0x162c3c981b50f16 0x1b6c36045cb80c6)) (q (w 0x162c3c985cb0db7 0x22ec3c145cb80c6 0x19ec26b83db072a 0x1e3424d8303089a) (w 0x13bc360853306fa 0x1b0c43884e309ca 0x217c35b86050d22 0x14dc2ab84ad10ce))) (q (q (w 0x23f423e877f0f12 0x1e2c046878114ea 0x1e3c28e858b0f26 0x1734031444d80c6) (w 0x1b6c24d45cd8f26 0x11343c882990b9a 0x172c20a845315ba 0x1b942c588310f26)) (q (w 0x18c53a88fd036a 0x18e3c5808d0f02 0x1c9a046c2a91059 0x17c40fb406380c6) (w 0x52424e84ca836b 0xb540c584fc8533 0x172e2538672889b 0x17362b481410a49))))))) (q (q (q (q (w 0x19ee2cb85e10331 0x99a360c1ab0a2d 0x47c3a346db834e 0x1d8620383d68dcb) (w 0x14623c4c2470f55 0x13c42ee478b894e 0x17c19d478d89de 0x1e4e06f859a8f1f)) (q (w 0x214622d84590525 0x212245dc1d70271 0x1e8c0a3484985d6 0xe941cd854a919f) (w 0x261e0d4826691af 0xcfa46bc4a711ad 0xe6c1c449bb80be 0x26e40b581d29497))) (q (q (w 0x275e1d189d682d7 0x1dc03d81891459 0x2aa42538a64949f 0x7f42b0854c94b7) (w 0x29962b6858683fb 0x1b42436c86d10d5 0x71408485410112 0x1a442d488a312fe)) (q (w 0x26dc4ae89cd0d3a 0x5340aa80990a32 0xf5c40784ab06da 0x1ad44e5843b0f0e) (w 0x230c017802d00be 0x130440388090f92 0x10c46289270ea6 0x42644c83370682)))) (q (q (q (w 0x23141e8802d0875 0x1e1e44c8335124e 0x8dc10382670409 0x26d40a989af046a) (w 0xbc016805f1396 0x255419a8149118a 0x1e1c4938899055e 0x24642068714866b)) (q (w 0xb419f4787847a 0x26be44c8927055e 0xc4c21b80eb0e91 0x231449388d306d6) (w 0xcd40e34a6d80c2 0x26dc4e6869d0b52 0xcdc19d8043156e 0x226426084ab14da))) (w 0x536c75306aa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979736741134342),(49,11677712430),(70,8966104026902922125513),(102,1058459725644046478),(103,114363101438023),(132,37222481418985060534255723864077426720),(156,222108060024866),(167,13208413748962376736809),(172,436899197002973215),(173,10847144907794660253702),(174,10847144912192706764806),(181,1035927981598785678),(198,534850549165912247018506551433),(203,19998818347),(204,19999309867),(218,213862662430738),(236,1657391190573965353),(245,11879694480),(246,7969961829225159319755),(250,168228903346194),(251,168232929878034),(254,1121529913046163637),(263,136355885252793),(275,118761684885527),(279,828762946816860199),(292,1058460275534569670),(300,436900847076114464),(321,63140763971218915807341201539184787522),(322,9003105606939157643476),(332,1612413472376422503),(336,423388948615282714),(337,12027664488512367419398),(338,12027736546106405347334),(339,6775131975356348764950071230414920),(366,255945292832306852942358054504686526229012144997023775),(369,1486237360290627659),(370,1486246156383649867),(371,6775141880085588885621298107613254),(392,232760233658150531925342208031),(410,1008915727535300647),(445,2332724719933924086383570313297926),(446,1711434386572664924),(447,12470512453668838203410),(470,73752592536779443454320793),(476,36574249222369282846285874),(479,1612380482732572742),(509,111838699131638170830815314),(519,16617195862012337906097615151594356742),(550,136355079987377),(559,123160135155868),(560,12986944728738331623441),(573,117571578160276287869534238),(592,194620672491619),(593,194621209362531),(594,194621209395299),(596,15705358563),(597,16242229475),(598,16242262243),(621,1044962122311188519),(629,202317321011280),(630,113643491678315715204898855),(633,13282196222757367775272),(637,1049465172316979367),(638,136355079848104),(645,36574286174413574424428624),(646,1094477526137757862),(657,1058470172011749578),(658,15906472108),(659,1026942225236975816),(686,1675405039932162132),(689,59380607991888),(690,136355885498580),(691,134706416484532),(692,136355885252788),(703,12986944728738264948816),(708,3539038),(711,1751936541212688390),(712,1666398390298755122),(713,1769950939722170374),(714,1787965338231652358),(715,213311967002658),(716,4206308036808745959442),(717,1823994135250616326),(718,1842008533760098310),(719,224856839094306),(720,3039591),(721,3449143),(722,468418345470132256),(723,3514655),(724,3547439),(725,15237533085669964701778),(727,3252489),(729,3350797),(732,3514641),(733,3547409),(734,3449113),(735,3514649),(737,3350811),(738,3383583),(739,119858445148206),(741,74962366992199753001402566),(742,1117027413668823244),(743,216060746072098),(744,218259769327650),(745,220458792583202),(746,14499591248083033849922),(747,3187043),(748,113811198918822),(749,3186983),(750,32946918311655342468300834),(751,120410617757883),(752,3186987),(754,3350827),(755,3383599),(757,2482270),(759,166582991585328),(760,3186995),(762,1382641371768307718),(763,3984965150913935835206),(764,1117021357562339383),(765,2548015),(767,1026942225773822109),(769,10551929453568162258970),(774,2892097),(775,3547457),(776,3187015),(777,129207784677578),(778,3219787),(779,14647165200672710262850),(780,3318087),(781,14942313105852063088706),(782,15052993570294320398402),(783,1090000867498418331),(785,396364600662482975),(787,3187019),(788,122408203798455938494070850),(789,194071050715184),(791,3023183),(792,3514715),(793,544992186069614648),(794,3514703),(797,198468560027682),(798,8929282601847367581903),(800,1612355193965133894),(801,436900847076114463),(802,1044962122311327951),(803,10551974489564368805902),(808,8560329705974331457736),(809,1558298803491651610),(811,219905949851666),(812,1044962122311065775),(813,1058470170937868475),(814,102266997989527),(816,12766097270135124099163),(817,13909281932424078098464),(818,1121523865060548665),(819,11437373169657520209951),(820,8929264583050610270409),(822,1026944424327372998),(825,9150625517433353994438),(826,136349642858551),(827,1058466323519676623),(828,1040450275608510671),(829,477436538968670242),(832,450385254390497314),(833,297140974715023048832254017602),(834,2974017),(835,3416427),(836,3481963),(839,1693419988130267185),(843,133606502392039),(844,1441182120549810201),(847,1666430276136091730),(848,118211460325577),(849,3449203),(852,9150625517433354133702),(853,129206576603278),(855,113813011087505),(857,4464634542775094444088),(858,125359158403281),(859,544999333834850398),(861,86441664446133808216096785),(863,247614909555980318217855107106),(864,129758144315567),(866,8412701696994047139994),(867,1040449725382910150),(871,32039412254177977467813894),(872,3689646075959501275142),(873,2028466290842674116885172300431366),(874,53332421574688),(875,247615514129579597174357114886),(876,34760417766588171598618703),(877,12550791322),(882,100062068129825),(944,1013428126947156118),(958,1121523315976560841),(963,67707852753721205614649399),(964,1116992766971658265),(965,1094503917571096746),(966,36574027906483543310090274),(967,114363102478511),(969,122407096840658888262115334),(1046,1094495120471548102),(1047,1008901983707070513),(1048,11678122033),(1049,1504255607157899334),(1050,74055672541911589154381974),(1051,196819561537571),(1052,129206509420686),(1053,113813011112078),(1054,184175446065200),(1055,11142049619144025038865),(1056,3383655),(1057,252563344724350999822212415494),(1058,8486484158686758821927),(1059,4464548966684518973472),(1060,1058459725644292241),(1061,28411823012470417455759374),(1062,6899883975984265519186),(1063,3449209),(1064,1026944424931295389),(1065,3088753),(1066,175925618802705),(1067,1094503917638443206),(1068,1026940026482163865),(1069,1693419988130259032),(1070,2892063),(1071,3506270),(1072,2842718),(1073,423355959239458838),(1074,423355959239426062),(1075,3383390),(1076,544992735825428536),(1077,199018786078794),(1078,13356541721272637874250),(1079,29319698112917294823981078),(1080,3514711),(1081,58830180974640),(1082,2891870),(1083,436900846807679008),(1084,1950089428668399638),(1085,4464634540025912688710),(1086,79171347423262),(1087,30226244885683271100596258),(1088,544999332895195192),(1089,3481959),(1090,1914086473058533414),(1091,8486326530506415726742),(1092,544999333499224152),(1093,9150679560628882538706),(1094,1058466873409683663),(1095,194070782279728),(1096,69521536631065378811396296),(1097,1094495670428688586),(1098,68916704768359992030445718),(1099,8412692695292820635790),(1100,15034073183),(1101,544992186069549104),(1102,1026937277300465809),(1103,2028466291749552967052931537059858),(1104,1035945575932575886),(1105,3547423),(1106,3023121),(1107,11142297321521979711530),(1108,12550619179),(1109,1094477526137757846),(1110,3984857034282886316046),(1111,133603213631658),(1112,175925618925600),(1113,423369154989801494),(1114,2482463),(1115,133605831188693),(1116,114363101986887),(1117,1819509228327788578),(1118,108205613165563492789141574),(1119,3440734),(1120,120960976511003),(1121,120960977592518),(1122,15034171487),(1123,123154966257695),(1124,13577348622738778431536),(1125,124523823969273488976773152),(1126,8043712770668483002454),(1127,819754099772031030),(1128,1396182408629731366),(1129,118211527385238),(1130,3023207),(1131,1094503917571219669),(1132,4464594007628595003440),(1133,91583030719784140222488590),(1134,69521315265630145689002184),(1135,133605831123122),(1136,3514721),(1137,3481935),(1138,2744623),(1139,240188780772685932243049463830),(1140,14631485535),(1141,3383643),(1142,10537361498),(1143,15839617250),(1144,6937391252185562137352696987500616),(1145,8412728729038447321295),(1146,1040449725382910154),(1147,119861130412127),(1148,3481903),(1149,1396217593001721878),(1150,1026944424327389391),(1151,14362984543),(1152,3383607),(1153,3449175),(1154,2810143),(1155,129206509420689),(1156,1035928531555958934),(1157,423364756406321166),(1158,1950085030084919310),(1159,96768768712846),(1160,1117010367546572857),(1161,1040432131183337622),(1162,9150593984536427307062),(1163,3416445),(1164,1117015865104793657),(1165,36271464193988485410209816),(1166,1121496924475826326),(1167,963869287847886934),(1168,14315123807345938333762),(1169,113811198885918),(1170,120960977592474),(1171,15034138719),(1172,16309330098),(1173,1532082),(1174,1589797059895279630),(1175,1062978718233223343),(1176,1094504467595583658),(1177,522480785271013458),(1178,3383631),(1179,2892111),(1180,3416411),(1181,968388282987126926),(1182,2744607),(1183,114363102445711),(1184,13960339654),(1185,15369683039),(1186,113261375381550),(1187,120960977617103),(1188,1040432130981970062),(1189,8929260079443331440723),(1190,136354072559711),(1191,1612355193964904486),(1192,136353267253343),(1193,136353804124255),(1194,126458870415455),(1195,1053905541636317214),(1196,1089999759597133854),(1197,8634085096041432768608),(1198,8929278097140443013215),(1199,116560246309013),(1200,15369764959),(1201,16309330130),(1202,102816149790862),(1203,113812004274351),(1204,232747236229651964539936358414),(1205,3481969),(1206,8560329705972183711912),(1207,103367400751576146292432918),(1208,15906513068),(1209,123159598211216),(1210,3383659),(1211,4464630038625644118090),(1212,1441182670238515217),(1213,3984965120673943175182),(1214,792727553399988360),(1215,3383667),(1216,3039601),(1217,35063091961344752762634262),(1218,12550750259),(1219,129205167055002),(1220,113812742193233),(1221,102816753819802),(1222,1400645325454360590),(1223,247613398103517356855681761286),(1224,3689646074309831180294),(1225,136347294523422),(1226,3416435),(1227,3088755),(1228,13208332681418425950255),(1229,31435871654542306642804758),(1230,15772434587),(1231,1058466322848465038),(1232,15772434575),(1233,1441218404903419936),(1234,1693419987257720888),(1235,129207650312287),(1236,96218408665131),(1237,202863653814304),(1238,114363102355626),(1239,1040454672782155871),(1240,3984965120673943207950),(1241,8486475169637500305608),(1242,123156980031534),(1243,128657893703775),(1244,96218677321870),(1245,113813011087535),(1246,1058466323049865370),(1247,2028456387322359838346025126608914),(1248,1089973376687325334),(1249,68917073721256414755258518),(1250,1035946125889749142),(1251,972895730905194646),(1252,1013428127551529110),(1253,1094495120404332698),(1254,202317320814640),(1255,3449191),(1256,1040449725315760270),(1257,1013430326440575130),(1258,13960339611),(1259,8412728729038447386824),(1260,15680155844453767626766),(1261,1026942225639637192),(1262,8412710711340798976150),(1263,118211594494102),(1264,120410617782426),(1265,99517681959056),(1266,1026944424662982860),(1267,16926990832651539952484374),(1268,1026944424931451080),(1269,13872496542212252172313),(1270,3023159),(1271,1914089222441615402),(1272,1914056233065988110),(1273,134156726853683),(1274,1094477526070509718),(1275,1094503914618151066),(1276,8966158070098450620623),(1277,8929206035155875651785),(1278,103367400751573946060759059),(1279,113812742299790),(1280,3023201),(1281,1094495120471548054),(1282,1121521666105204940),(1283,1094498968963555482),(1284,1058466322915647686),(1285,1526756559844163590),(1286,6715263390866586460175),(1287,6715398548333900587023),(1288,8154384215269987958920),(1289,93468153200689),(1290,10551929440923711389721),(1291,1094498968359362743),(1292,133056142303399),(1293,544998783139381304),(1294,436900847076180000),(1295,202317119479885),(1296,3948026620722459328591),(1297,53332421525578),(1298,389328223416177169592316521737857825644558),(1299,127007620407462),(1300,1099011915513651410),(1301,14765744338),(1302,109412682498185),(1303,103367400751576146292432966),(1304,233653469315120),(1305,3473502),(1306,262473514573395310948597170242),(1307,1026944424662892697),(1308,986403231118213274),(1309,1040449725517127830),(1310,51680804995104),(1311,3407966),(1312,202316381290544),(1313,1058470171944542412),(1314,129758144053347),(1315,1058466873409659034),(1316,127006881423399),(1317,119861331804371),(1318,202318260568105),(1319,62871485144761566481203340),(1320,1099011914909311159),(1321,129207783759947),(1322,1657384043413250121),(1323,114363102478507),(1324,133604756594739),(1325,1094503917571113162),(1326,65288783422205408773849233),(1327,1657384043480358991),(1328,1026942225639629000),(1329,106389051217824415813804064),(1330,14020070490954846142553),(1331,126455716888743),(1332,63778922938460),(1333,3547447),(1334,40213690632418037519501454951267418129),(1335,129207784538314),(1336,120960977658069),(1337,4464535452035131523097),(1339,8486331036855292018862),(1340,8377170021388453065394537611518026),(1341,12550619187),(1342,12549775387),(1343,436900847076180047),(1344,8929061902373466046630),(1345,8302025743848535433361),(1346,1058469622188753101),(1347,114363102478481),(1349,129207382007995),(1350,1950088878576943126),(1351,1026942225304133832),(1352,118211594469465),(1353,118761685434439),(1354,1657384043010449456),(1355,13873608934620693921833),(1356,208914994782300),(1357,133603213631642),(1358,8929206035155875692742),(1359,1666456668710273139),(1360,74962366992199753001500882),(1361,1044962122311065769),(1362,1121523315976364201),(1363,1121529913046130869),(1364,1094504467595583690),(1365,127008023118031),(1366,972895730301067417),(1367,12322848430735546228806),(1368,67963555842068352477073370509482319890),(1369,127558852821063),(1370,120960977551517),(1371,129207784571087),(1372,1914087023150121030),(1373,133605428519127),(1375,129207382007965),(1376,1630361895557636173),(1377,1040450275608510665),(1378,11843246596168608317472),(1379,136128068501605072126751667825461470355474),(1380,127008761258150),(1381,74962440756647601322213550),(1382,1396214294534086678),(1383,226503153811488),(1384,12550750365),(1385,15772115101),(1386,1657383493724545103),(1387,1121529911972421813),(1388,1396214294534086694),(1389,990912328505090250),(1391,1040451924875935951),(1392,224856839168034),(1393,86441664482175249685929998),(1394,75264635327071961598066839),(1395,114363101986891),(1397,129206576603281),(1399,1121529913046376658)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563650,get4 s2563650 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563650 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26bc4698a3906d5 0x231444c892711ea 0x10ec4ee89d49473 0xe1c53649dd8862) (w 0x18451c895513ba 0x231444c892712c2 0x27762ff872280c3 0x231414983810862)) (q (w 0x226417b8961124e 0x22641ad835f118a 0x28e621888c486b7 0xd6e1ad8a871131) (w 0x29b614983a30869 0x231444c82f706b5 0x1ad4016843286b7 0x29d617b8337067e))) (q (q (w 0x2264493896107a6 0xaa44ee4a89918a 0x249c44c8a8913bb 0xbdc51c8961118a) (w 0x14ba51cc899118a 0x139429d89819302 0x14ea544c75f1326 0x15542be45a18b42)) (q (w 0x2154332853a957b 0x1a74348860f12fe 0xb4409281e3139a 0x19961aa8293140a) (w 0xc4c46288c31131 0x1b843a989610cca 0x1d741c0836d06b6 0x199649388c5070e)))) (q (q (q (w 0x226433282f7066d 0xd6c37083551512 0x25744db851d0ea6 0x249c46283870eba) (w 0x248a332ca3906da 0x1a4442084cf0292 0x78c03089cd136a 0xaa41e8829305da)) (q (w 0x25741aa8665052a 0x26dc51c83870702 0x231444c892712c2 0x1861ad86e10ea6) (w 0xa4c332c315156d 0x144c49389610552 0x2822491c9a71132 0x14640d9892312e2))) (q (q (w 0xe1c1c084ab0a26 0x269c4628899124e 0x282435a83d29247 0x22344ee89a7911a) (w 0x249c4b080611246 0x18626088c51132 0x14ca4eec1f11255 0x145c3488a398a36)) (q (w 0x71c2568a898bce 0x231256ec64503be 0x1192574c89905ee 0x10dc1c083190bfe) (w 0x138425689a70a2e 0x272c47a8961144e 0xcfc01788c5135e 0x1d6449382af15d2))))) (q (q (q (q (w 0x71a4d3c89900c2 0xb4456e4a899512 0xd0421b83130526 0xabc19f804311ea) (w 0xd6c37089611396 0x26d401788c5135e 0xabc574833f00be 0x22640308759124e)) (q (w 0x19e21adc9a70292 0xabc1ad838114ea 0x249c4b080610eb2 0x74a030c8c51132) (w 0x177c3da435b8292 0x11b444c88c505ee 0x6f428249a780c2 0x220c34485310996))) (q (q (w 0x17bc0e349af92d6 0x10dc07587b48bdf 0x2b76030846d118a 0x2b72574c68910d5) (w 0x2b76462889905ee 0x71a576c05b1131 0x26d433e85a9105e 0x2bb419a805f099e)) (q (w 0xcdc19d82950086 0x23d44aa892312ba 0xe1c030846d1132 0x269c56e842b124e) (w 0x4244864335918a 0xd044e6811b0d3a 0x26d4024882f0552 0x10ac41d835f0de6)))) (q (q (q (w 0x2b7418982931132 0x231419a89610702 0x248c4db8955124e 0x426030846d134e) (w 0x289c25681491511 0x424168834109ae 0x10ac1c3883b005e 0x26d4024882f0552)) (q (w 0xc4c149835f0de6 0x249c4d3838115ba 0x226419a8961118a 0xaa44dd806108da) (w 0x10ac19a83130526 0x23144d3838115ba 0x1864b089271132 0x10ec21b839d151d))) (q (q (w 0x80219ac2c70213 0x20ee2a9854b0416 0x154a44ac8950679 0x22661c3854b0416) (w 0xe1c44c82010aa5 0x27841648a6c918b 0x8d2486c3d907aa 0xf4421d492382ca)) (q (w 0x255613287b0924f 0xcec157803702d5 0x6140b3495d867a 0x1e7a4b0c4d709c2) (w 0xb5426f47878f0e 0x26d615784e0934f 0xcd619f83350675 0x289a4dbc2ad0525)))))) (q (q (q (q (q (w 0xabc4b04a6d8292 0x2a3e1b685409513 0x4f40c082050465 0x14ea102c9c102d2) (w 0x146c28b4add893e 0x2bc62f0859695db 0x70a579c9950a7d 0x191440a4af58b52)) (q (w 0x1a6257bc4b90976 0x225451d469983ba 0x225a44ac2af13a2 0xe257cc39b0796) (w 0x2a4a57dc1b30372 0xab41eb4a9387b6 0x2bb60ca8aec95fb 0x177c1c5839d086d))) (q (q (w 0x2c061ce838a95ff 0x269a581c1531015 0xb2c15a49a78556 0x2c1e16482b4960b) (w 0x1462584c49f0a79 0x26c2585c515061e 0x14c37049b183ba 0x1243764b0d809a)) (q (w 0x18a587cb0d0e9a 0x1b543ec4b11928a 0xa741964b138fb6 0x2c5e1a78534962b) (w 0x219258cc5eb0391 0x2c0c3cf4b1b80a6 0x2c7605783c49607 0x212a4e9c2ef13a5)))) (q (q (q (w 0x288c3a94b1f813e 0x2c8e1a5832a9643 0x2c9616782d10af9 0xb6428d883d1065) (w 0x20f61a585190a2a 0x99c593c02d039d 0x1d5c0a3819b1653 0x2cb61ce838c9657)) (q (w 0x83a597c757028d 0x15da107c54d11be 0x2b2415846638cc6 0x2cce25384e09663) (w 0x138259ac4a709b1 0xe741c44b37852a 0x2cee33884a29673 0xb841944b3d8b3e))) (q (q (w 0xa544ec8654967f 0x110c39949d98846 0x2d0e2ab87e49683 0x1e925a2c5570df9) (w 0xb6c36b4b47893e 0xa2c25d865085b7 0xa1c14484628517 0x2d2e5a087349693)) (q (w 0xf525a6c51d0eb5 0x1640e74b4f816a 0xd941494b51834e 0x5045954b5386c6) (w 0x1afa595c1b70276 0x161c29781750606 0x2c00c41758a62 0x184433400b858a))))) (q (q (q (q (w 0x2d561a584888d7f 0x7745abc4e50a61 0x2d6e308859696b3 0x2d7651f86870a09) (w 0x10d25afc2e1084d 0x16842644b6181d2 0x2d8e1598a9c8b43 0x1d422b1c51d0ac5)) (q (w 0xb2442b4b658886 0x58c1004b6785aa 0x2aa4253866496d3 0x2dae17c8a5b05f2) (w 0x1d225b6c0f90e45 0x5244684b6f835a 0x25b25b9ca6b16e3 0xbec1c44b7589fa))) (q (q (w 0x1d4c0ee883c96ef 0xab45bb888a96f3 0x2dde25387570512 0xe0c2a583ab16d9) (w 0x22dc01580350562 0xdc5858b770526 0x2db65b584a70eae 0x20d25bbc28d14b5)) (q (w 0x25b40fd854d041e 0x26c241ac13d09fa 0x62c0c88079161a 0x8040b184d909c6) (w 0x20d42b48b2f0a9a 0xc5444583d10796 0xac43a28b770526 0x26840d581ad0052)))) (q (q (q (w 0x146c5b5874d0eae 0x14640ca8aa90366 0x1e241ac4a716da 0x7240e18b0f03aa) (w 0x6ac01487450bd6 0x2db428c81951342 0x2dac47f82cd058e 0x20d45648149055a)) (q (w 0x8d41004835894e 0x1d142c58b789363 0x26843a68295039e 0x20d40d28515036e) (w 0x2c2a41acb6b094e 0x20d4477852516de 0x162c0304835894e 0x13f41438a5a961b))) (q (q (w 0x2cbc0fd854d0ac2 0xdc0d581a512c2 0x215c25384e1030a 0x2cac1004b6b906a) (w 0x25ea595c14102ca 0x1e43708b0f03be 0x215c27189a105f2 0x146441a84e10292)) (q (w 0x129c5b585150a36 0x15a42a68b2b0e8a 0x13f414482d105ae 0x20d442b84e1030a) (w 0x14940dc81b70282 0x129c5b585151616 0xb642c58b208e8b 0xe143a8836d0a32))))))) (q (q (q (q (q (q (w 0x13d4149855f0a96 0x2dac585883510ae 0x1d163a28757094e 0x20d61b0805d0675) (w 0x221624f88851465 0x25ee3d583e90e11 0xda2590c2d109f9 0x1f5a595c289051a)) (q (w 0x203a5b5c70f07ca 0x7325b6c71f07ca 0x17c4ae4b6f805e 0x2dbe5b781d092bb) (w 0x1d4a5bbc7450eb9 0x231e46386e1024a 0x1e625bcc34b0f31 0x100c4eb4b7b80a6))) (q (q (w 0x13ee25d84fa93af 0x2c72005c1730015 0x11bc4b7417388ee 0x187e25c861e92df) (w 0x15fa35dc4790d75 0x11dc4fe446988d2 0x27f623b8ae28aff 0x222a571c46d10bd)) (q (w 0x12dc341488b92c6 0x28d613c8a348d07 0x237236cc4710db1 0x12d42ee48dd850e) (w 0x1e36259878c8bbb 0xb72188c4790621 0x11bc51742dd88f2 0x28be20489fa88df)))) (q (q (q (w 0x2d5258ec46b1645 0x11ac53f4b2388d6 0x28862388a2094ff 0x16de2ca85b700ad) (w 0x2d5646f85690a99 0x215a5bec43d0869 0x127c2654b7f8562 0x2e0e33884a49703)) (q (w 0x2e1625c84bd11dd 0x13f25c3c2b307ad 0x13ca5c4c4d91592 0xd3c3ed463b8c76) (w 0x2c2c2924b8b8de6 0x13944154b8d8a2a 0x13944144b8f9046 0x207c0a34b919042))) (q (q (w 0x2cc659884e09727 0x28e25cac2f91141 0x152421d4a3992d6 0x25bc3f54b97895a) (w 0x1fd25ccc80f0ff2 0xb842844b9b8aae 0x2e7e2aa8550973b 0x8ca5d0c1a91651)) (q (w 0xdd429d4ba38166 0x2e9e22d89e4974b 0x2ea640f85571035 0x22940354bab828e) (w 0x2eb625c8146914b 0x159a5d7c1f9028d 0xd3c3f24bb1873e 0x155c3d54bb38dfa))))) (q (q (q (q (w 0x2ede01a8266976b 0x15d24bdc97b0f35 0xe1c2a54bb989ca 0x27604e859c9777) (w 0x177a5dec0e9086d 0x2b8430e4bbf85f6 0x66e0cd81cc9783 0xf541ec82c913b5)) (q (w 0x2f0e074872293b7 0x159e0ff81f90acd 0x14525e2c0b30e05 0x1b825e3cb8d036e) (w 0x62c5c44bc983be 0x2f360b282309797 0x1d325bec36d16f9 0x1d143ad4bcf853a))) (q (q (w 0xdc4e547458eba 0x10ac19b4bd18066 0x11cc3814bd387a6 0x11e43814bd58e26) (w 0x1f7c0a34bd78e1e 0x1f840a9879897b3 0x1f6c17087f897b7 0x2bc04f871097bb)) (q (w 0x266e0a9899a97bf 0x2f8607d802701e9 0x2f8e23884730e99 0x2f7c38480a10f35) (w 0x2f9e404814697cb 0xcaa5f4c815028d 0x141a472c1c511ca 0x2bd42c44beb85b2)))) (q (q (q (w 0x1eac0a9882495eb 0x24361c3890c97db 0xb5616582d51059 0xcba5f7c8fd13a9) (w 0x88a5f8c29d00a6 0x26ac5ac4bf3815e 0x15544f949ab83ba 0x273c2ba88d10996)) (q (w 0x14924f9c84f0b46 0x14c3ed431d863a 0x2fde029896897eb 0x3d4078804108b9) (w 0x2e664388b9897f3 0x1ec03b818903d1 0x1c6c08b875897f7 0x28f611f8a3c97fb))) (q (q (w 0x95612a825717b1 0x3da5ecc1ff0a9d 0x29dc5aa4bff887a 0x14643f94a77841e) (w 0xb6424e81950a02 0x1ec40ff8a769803 0x300e08f874e94ef 0x1fa2602c4490c35)) (q (w 0x2f1c5944c0785ea 0x302e3d88c098352 0x1fcc3d88ad30e61 0x15545288b9a981b) (w 0x884081874e981f 0x303c2a6879b03e2 0x15d413a87b10aaa 0x9945f788fe9823)))))) (q (q (q (q (q (w 0x285c52881ff073e 0x213c60889110f62 0x1a543078a6b10ce 0x1fbc298869d0d22) (w 0x126a5f7c58d0fee 0x23fa609c43d07b6 0xafc30d4c1592ce 0x156c283857905fe)) (q (w 0x22fc35b8689109e 0x65460a851d1466 0x1f143d88b290272 0x3056272876b0fda) (w 0x234460bc14916dd 0x7c43d88c0f0f36 0x213c2ba85550a9a 0x14bc34e869514d6))) (q (q (w 0x305628e84e5182a 0x305260cc1950a0d 0x2fbc0ea81e104da 0x305628e87f709ca) (w 0x213c6088a771221 0x1a543078a6b10ce 0x7745ac869d0d22 0x130424e8c150f06)) (q (w 0x1fdc272849f0fea 0x2faa53bcc0d0a3a 0x1740e7833b032a 0x3046601827497d7) (w 0x23ba60dc1990385 0x1a4424e85310a36 0x29dc2c5806110ce 0x1f5c3298c06983b)))) (q (q (q (w 0x1464133883d01ba 0x13140e181951802 0x1e0c2c587eb0986 0x307424e8a771812) (w 0x162442f85a90c62 0x1ec453b858b00c2 0x302c3c1483d8fe6 0x12743f9883d03ba)) (q (w 0x7940f3891e907b 0x9bc36a4c0197d6 0x301e28e84430506 0xcec60382f70fd1) (w 0x30043c181c70086 0x1f5c37787b103fa 0xd441a58355098a 0x27342988a550682))) (q (q (w 0x1b0c2d486891822 0x162451986050d22 0x12743f687c510ce 0x162c3f580610ad6) (w 0x127c3fa8a770a3a 0x112430e44c5907a 0xe643414c018896 0x9645348a1d06a2)) (q (w 0x1a4452a8ae11802 0x2faa603c51d10ce 0x301a60ec7d70682 0x20f424f84c51806) (w 0x15ac3b587ed0f8a 0x29dc2c587eb00c2 0x20f60ca8b8c898b 0x298a53bc2fb0a31))))) (q (q (q (q (w 0x112c6024a6387e2 0x30160a588d0971b 0x301e2a6879b03e2 0x1afa60fc5371501) (w 0x155c59e4c218b16 0x23b453d853e967b 0xc0c30e8445072a 0x19c4251837d0aae)) (q (w 0x14c427784f10b3e 0x187229fc51d139a 0x15d4180839709de 0xdf42ab85070aee) (w 0x19c459484a3032a 0x9b40ee8ae10f06 0x1cc428e853f03aa 0x25ac61087f70f62))) (q (q (w 0x25d44bf8917109e 0x181430386090c16 0x13143b587ed0f8a 0x5945b7460b981a) (w 0xd4c0bd863a9847 0x1fb460889cd0a62 0x1222612c51d0ed6 0x1fa260ecb23183a)) (q (w 0x307421e8443177a 0x2ca40ca850705b2 0x7740f187830dde 0x28cc3448c2503aa) (w 0x197c3488c030a3a 0x162c61080610fd6 0x13c45f74c1d8ad6 0x1dac3f68b9b167a)))) (q (q (q (w 0x1cc460e87f7093a 0x1474262860b0f62 0x2f41fb4bef981a 0x5243cd864f0446) (w 0x13c426c86590b3e 0x15d41cb84e309de 0x1dac3f6826f0aee 0x193e26287f1093a)) (q (w 0x308c32c81651795 0x1a54427864e9797 0x1fb43e2853f0b0e 0x11f428e87f70ed6) (w 0x244413a8bef0b1a 0x307424e87f11796 0x131460687b10e62 0x193e4bf89010c16))) (q (q (w 0x114c14982ab11ed 0x135c24d845908b6 0x15dc1a084e307b6 0x25ac42789cd0a62) (w 0x219c32786cb0d92 0x2fbc28e858d0fee 0x2f2c48882750226 0x30743f7849d0fe2)) (q (w 0x131460687b10e62 0xd04609464f8c16 0x1b0c4e685770b0e 0x44c32786910d62) (w 0x2fbc5e5891104ea 0x16343fb87f1093a 0x182c3d88731183a 0x193e606851d098a)))))))) (q (q (q (q (q (q (q (w 0x2e6c6078c071679 0x12743b587ed0aaa 0x41423d48f7898a 0x19440e384470642) (w 0x165c16381490c3a 0x126c26c84d70b3e 0xe5c27184ef09e2 0x9bc2bb857507b6)) (q (w 0x163423e849d0226 0x161c21e88670bce 0x193c3c1890111ee 0x14fc34a884f0a3a) (w 0x1ec43988c1d0fee 0x1fc4606897f0c16 0x1f143f6876b098a 0x3d4048838a820b))) (q (q (w 0x128c0748b610a6e 0x167c094867111d2 0x9d412382450e22 0x1fb42c3843d020a) (w 0x219c28e858d0ed6 0x193c3c1890111ee 0x182c3988c1d0fee 0x4163d884c5181a)) (q (w 0x65413380eb11d1 0x138c26c81490386 0x414365896b0a62 0x1fc424e85e710ce) (w 0x303428e84c50f62 0x99a082c64f0f06 0x18740ca844511da 0x16a40a483030386)))) (q (q (q (w 0x167c35384d90b0e 0x14fc27184ef167a 0x1b0c4e6853103b2 0x193c3c181050d22) (w 0x1dac3f687c50a3a 0x30743fb87f1093a 0x303430587b10e62 0x3c0ae4105898a)) (q (w 0x2ef20aec1c3038a 0x141c47482d908a6 0xac223dc97510ce 0x135c24d82c706c2) (w 0xdf41ed84e3087a 0x1ac436185770aea 0x4ac251819508f6 0x1bbc59e86711652))) (q (q (w 0x78c0f08ae10f06 0x1fb42c6851d03ba 0x1fdc3f8849d0ed6 0x182c3d88731183a) (w 0x9b40ea84c5181a 0x4c0ad4105820a 0x1316532848488f7 0x25d402f89a90a09)) (q (w 0x138c29886911662 0x1a0229fc65902ca 0x1a24298850509d2 0x14744338a330d22) (w 0x1fcc28e853f0fe2 0x1fb42c580611816 0x14fe0dd81050ed6 0xb6421e84310fd1))))) (q (q (q (q (w 0x21ac1be836d083e 0x25d44bf891715ba 0x2e6c34886930d6e 0x147460a85310fea) (w 0x13940828c0b0fe6 0x14fc3fb8bcb0fe2 0x141411d8680883f 0x28cc30286891822)) (q (w 0x4143b587ed10ce 0x1fac60587f30a3a 0x1e6c0dd858b00c2 0x99c07488e88a7f) (w 0x25d44338505032a 0x193e34085048c17 0x277410f48f78a3a 0x52447b868d14d6))) (q (q (w 0x139427887f109b2 0x182c348853109c6 0x1fcc28e87b10e62 0x4143b587ed1816) (w 0x14fc3fb879b0376 0x107e20f853f1222 0x186c12583ed1439 0x173c09c8601171a)) (q (w 0x3044160835102f6 0x25ac30285310a66 0x1fb43e28a3310ce 0x300c030856b0ed6) (w 0x291a125c58b0fd6 0x23a447f845301d2 0x14c229fc73110ce 0x1cc22e7c5750b02)))) (q (q (q (w 0x147408287b10c16 0x2d840ff838a8c03 0x11143f488ed12aa 0x10f4181861b0722) (w 0x1ec43988c0f0b0e 0x14c40ec84ef0272 0x180434886c3139a 0x1fb43e2824b0fee)) (q (w 0x147420f87830ed6 0x287247bc215181a 0x2e3430d8a690732 0x8ec1a883530272) (w 0x1a446018c11139a 0x308403087eb0c0a 0x1dac3f687c50b16 0x9403e47eb8a3a))) (q (q (w 0x136400d817f00fe 0x1fc4377871112da 0x45c089834109c6 0x27342988b590236) (w 0x1814348874f1162 0x24443d887310c16 0x1e0c08287eb0fee 0x1e6c606851d083e)) (q (w 0x176c0ae441f91ee 0x6ac2ec415d8b2e 0x182e07487308bb3 0x1fcc3d8853f0d7d) (w 0x182e30589548a7f 0x14fa35fc1ff1255 0x10c19e453f8c02 0x1c460218ae68c03)))))) (q (q (q (q (q (w 0x92e28e87eb0495 0x182c0ca88e916b9 0x1ec408281ff115e 0x3a417087e88fd7) (w 0x65417f826706ae 0x1474082850510d6 0x40c566860a915f 0x1a1c5358a3f11d2)) (q (w 0x9bc08d88af0d1a 0x40e3a787310f62 0x1e6c081891104e9 0x13bc2e886390fd6) (w 0x273423e853109e2 0x1dac3f6858d0a3a 0x12b429f86910c0a 0x92c3fb841f09fe))) (q (q (w 0x6ac0e74103981a 0x28cc344864e8497 0x17447f441f8a3a 0x1dac3f6841f12ca) (w 0x1ec460681e1020a 0x1e0c0ea81e30dde 0x243a081c10303ba 0x110c244410580b2)) (q (w 0x14fe02f81ce883f 0x23a22e8c51d16b9 0x2c5a305c8ff05ea 0x237c1c4464f83c6) (w 0xd6446e468d8aa6 0x107e1aa841e8ed7 0x2f023c1c0ab0b1d 0x147429847eb86a2)))) (q (q (q (w 0x1e0e0528782915f 0x54c5ac89ed11a1 0x23de027859a91bb 0x165a487cbe50e9d) (w 0x22d40e249118f06 0x25561078232916b 0xcd24b2c4a71661 0x26a628c89a10066)) (q (w 0xfe62ea864d07f1 0x19360d881b70a2d 0x2a8a4f6c49f0a81 0xb6419c4a47831e) (w 0x13943478b5694cb 0x2a8e0af8a808d1f 0x8d2388c7110a0d 0x1cfa573c1490132))) (q (q (w 0x8fc3944b298aae 0x2e6e1ba859096bb 0x4e22fac5f503ed 0x69c5684bc18f26) (w 0x300e1f186d497df 0x301e2ca85c101c5 0xdfc07185c30c7d 0x9ec1e440e38116)) (q (w 0x74403145c384ee 0x7540218149037e 0x4d404485f48c7f 0x302e14a83388beb) (w 0x2662606c02901f1 0x1446034c0f853a 0xd541a586ec9823 0x305627b84de9827))))) (q (q (q (q (w 0x159a60ec04f0f25 0x18144bc4c21874e 0x7940e7497990ce 0x2dee5bd8746984b) (w 0x1e2633a87890e11 0xebc5f280a30e05 0x30a6029810e984f 0x30ae0f3815f03a1)) (q (w 0x11ba485c1531215 0x106c1e24c2d852a 0x217c50e886310e2 0x30c61a58876985f) (w 0x30ce37f823f0dcd 0x2c8a54ac1dd1529 0x297a61aca951402 0x2c8a500cb231402))) (q (q (w 0x234252fc34b111e 0x2a022fdc1c90bf6 0x16bc2d84a8182c6 0x52411c82348b5f) (w 0x1bea2d8c1c704ea 0x2bc3ce4c3785c2 0x37c4c74c398fd2 0x30f615d82a49877)) (q (w 0x96449c82ff084d 0x99a61fc441147e 0x167c6004c418342 0x311604880f29887) (w 0x2972623c1830469 0x4c40e44a5d849e 0x77451e4c498266 0x31363c685349897)))) (q (q (q (w 0x1da4c6c98d0449 0x149428b4c4f807a 0x314e28d8b5898a3 0x136259bc49d166d) (w 0x17040704c558302 0x165604580e18b2a 0xdee213837b0849 0x1f8a2e0c29d099d)) (q (w 0x2d743a04c578a3a 0x1e6411f87e696bb 0x233c11f8b9298b3 0x316e04880da919f) (w 0x3176208809101ad 0x1fec3b687c710fd 0x318600e8c4e98bf 0x362631c18302d1))) (q (q (w 0x60c06c4c47988e 0x319e021833898cb 0x51a21cc43d0871 0x54c5c04c698362) (w 0x1eec5dc87c098d7 0x31be0b38b8898db 0x31c63d780530e91 0x22b60ca851b1159)) (q (w 0x1c0a566c0af1599 0x30ba639c11f0246 0x1f9a617c3e50142 0x1f0263ac70f07ea) (w 0x16ec5124c7787ea 0xa5426f4a259146 0x31ee37b814698f3 0x31d263bcc770e15))))))) (q (q (q (q (q (q (w 0x31d624384890696 0x3c407b83a90129 0x31fe4d08b9498fb 0x1ba2640c6a907ad) (w 0x10ca641c10f0092 0x2bdc640443381ce 0x2b7c3344c81855e 0x191435486731642)) (q (w 0x2b7e26082af15ee 0x2a02590c4c11901 0x12ec26b4a81827a 0x32164b885169903) (w 0x1462643c2af07ad 0x31342994c89835a 0x35c1d0895e989b 0x35e0598ba307aa))) (q (q (w 0x27324afc0b30409 0x14745344ba386aa 0x323601e8bfe9917 0x323e0b1818b09b1) (w 0xf9638583e50f61 0x82648ca7f0e5d 0x8a623c0d9188e 0xb4e03a807b05a6)) (q (w 0x4120dcc1b90639 0x854613410583ca 0x2c5623a8b14863b 0x2fc259fc471167d) (w 0x11e45fb447588ea 0x11ae2358a6297e3 0x18ea20fc467083d 0x4cc34044678966)))) (q (q (q (w 0x1a0609b8b3c8c77 0x2c6a236c46d11cd 0x45451248e788f2 0x298e2388b5e944b) (w 0xdea340c4b70d01 0xdf437d437b88e2 0x6ce0d9814688e3 0x1d6258dc51d1019)) (q (w 0x45436f4b3d979e 0x14745ab41158e02 0x170e2e187c496bf 0x214e5ab885310b5) (w 0x1ed25e7c1651711 0x195a3d8c7b107c6 0x4f45514007800e 0x5d62ee81748caf))) (q (q (w 0x19144da818515bd 0x2b0e56182929547 0x28ac56fc8b71115 0x4543914bf7870e) (w 0x2e4c1f18be6822b 0x1ec43e04b93923e 0xbe464286aa8f63 0x309e01b81ce97cf)) (q (w 0x70a125c0590495 0x48c3854c8583ba 0x7fc44389f49927 0xcec0db8970910f) (w 0xbe402f81cf0a2e 0x39c36241b78356 0x325623e858c93eb 0x22c264bc0e50e45))))) (q (q (q (q (w 0x14dc1024c998c1e 0x32761a5889a9937 0x3c253bc1ab14ed 0x47c3914c9f824e) (w 0x328e08f874c9943 0x1da652c11f0eb1 0x82407c4ca7803a 0x32ae17a88a09953)) (q (w 0x3e2656c11f0ebd 0xe6c5c34caf8756 0x15025c3c38d0512 0x295a658c135026e) (w 0x2f1c0e74a57806e 0xdd44f64bc79342 0x2e1e5c389c493db 0x32ce3a68a210eb5))) (q (q (w 0x2bfa5e3c1ab178d 0x228265ac267006e 0x242265bc035005a 0x3946504cb98a92) (w 0x32f645b845c9977 0x228265fc11f0ead 0x330617b805f1396 0x330e3ad84770fe5)) (q (w 0x331617a81091411 0x2f8c3a884790fb1 0x331e17a833497c7 0xec61d883b70b41) (w 0x1f7a1dbc3fd0ad1 0x1f82664c75708f2 0x1c3a665c75908f2 0x11cc3ac4ccd822e)))) (q (q (q (w 0x11cc3fe4ccf8ffe 0x11dc3a44cd18eae 0x14362868cd38206 0x83e1298229041d) (w 0x8b409e858b16a9 0x2dc107850d02d2 0x32dc660420f80c2 0x83e254820f0a1b)) (q (w 0x83c286888719a5 0x27dc669420f91fe 0x83e47f820f196e 0x1436030858b17ed) (w 0x2c342b4814118a1 0x10c42278bd10a9e 0x14342548a8505f6 0x2c36107838700c2))) (q (q (w 0xaa46658c530a2d 0x2fdc0e98b1097ef 0x254432088410d22 0x151411682290afa) (w 0x2f4414a849d161a 0x332c16a89cb005a 0x10c422782930552 0x27941ea882d05f6)) (q (w 0x18428684a9150a 0x83e107838712c6 0xf3c16ac8fd066d 0x19b2286c06107fa) (w 0x19b6030838307a2 0x2c363a484730f65 0x33445f1866d142e 0xb5250bc20f11d2)))))) (q (q (q (q (q (w 0xb56030838307a2 0x210434886b10b9d 0x1394123864117ef 0x162c2e3894d03ba) (w 0x2f8c6678061036e 0x139412385a498a3 0xf4c14a8c508b4b 0x12a417c850d05aa)) (q (w 0x33445f18a17093a 0x83c47480b317aa 0x1e3c4438b0c85ab 0x27241c1829305da) (w 0x23a416a8cd100c2 0x10141db450d841e 0x154c2a583d503f6 0x23a416a80610a1a))) (q (q (w 0xe0c4e143b7841e 0x2f52286c35911fa 0x32e41ea840718a2 0xcdc19d829500be) (w 0xedc24e84a905f2 0x23a416a8cd10a1a 0x83c5f18061041e 0x1d644bb875c841f)) (q (w 0x1fc423b875885ab 0x154e28e89aa876f 0x21ec35883bd0b55 0x25644c983b110b6) (w 0x254c23b84e50eba 0x83c030858b0206 0x12ac31e8cc3076e 0xec647f88e9041e)))) (q (q (q (w 0x2a421dbc0eb15fd 0x2b742b9829506da 0x21044bf884f0c82 0x139424f86c30d92) (w 0x7b60f68430877b 0x25dc16a84731005 0x127c37e42d5999e 0x25d42e3864117d6)) (q (w 0x7540ee81e31082 0x269446c82950d62 0x2f5416c8247066e 0x333c1ed840705aa) (w 0x16ae030851d17c6 0x18f640084730eb5 0xcfa3f8c4730de1 0x50c0f7488787a2))) (q (q (w 0x1e3c41a8b2711fa 0xcc44382051372 0x10dc1c080eb005a 0xec41078061128e) (w 0xef41be420585ee 0x205c5d4881f0f1f 0xcda443c8151036 0x18424889d5124e)) (q (w 0x236610282f70762 0x2ea440f83bd0b0d 0x205c2c5851d1036 0x23644e48293102a) (w 0x81421e8451089e 0x8161d8820f00c2 0xf344f282f10861 0x11e43f243bd80c2))))) (q (q (q (q (w 0x21ac4ac849f11b3 0x1474297869112ea 0x1d6c23c87e2924f 0x236646c875c92b3) (w 0x10c44bf836d15b9 0x249c29782d90d22 0x256428e84e50aae 0x75460b492791b2)) (q (w 0x26bc13a84cb1622 0x1ae4089860f1082 0x15d424d86bd0d62 0x155c49382470682) (w 0x2f5c2c5895109ca 0xec403080b3077a 0x236424f851d1992 0x8146658959041e))) (q (q (w 0x2b744cb885a877b 0xf6c20289510aae 0x155c2d0492780c2 0xa542c5895109ca) (w 0x27141b6892707ae 0x127c1d88061077a 0x332c4ac820f11b2 0x155c3c743bd840a)) (q (w 0x16842c589508b43 0x256446c83bd087a 0x83c03082051996 0x12ac29142058762) (w 0x184c102820f05f6 0x83c255820505f6 0xef620189fa840b 0x1841fe88fd0b55)))) (q (q (q (w 0x33445f183b1041e 0x148e102894d0c7a 0x91c5ea826712bd 0x275452b81131356) (w 0x171c5f180610936 0x4845a245ab999e 0x139412385a50aea 0x841d080d48b4b)) (q (w 0x2cc623824f1386 0x12642d2802197aa 0xd041b0835911fa 0x2d6434a884f0b56) (w 0x334466785c703ba 0x93e0308be3077a 0x7544a788d516ad 0x74c0e782950292))) (q (q (w 0x16ae02f8a57067a 0x16942ba81e31689 0x213c01084e5048e 0x23f424c852f0d2a) (w 0x16ac1a0836106b2 0xef46688523049e 0x18410783b117c6 0x1474667894d09ca)) (q (w 0x1d72010c2050c7a 0x1682127c80308e6 0xec44a68021087a 0x18f4107824f199e) (w 0x86030858b040a 0x144c1ac8afb0a49 0xbe455b89a1133a 0x1841028be30042))))))))) (q (q (q (q (q (q (q (q (w 0x21ea010c20f0956 0x147428540cf819e 0x81627288171752 0x83e28e898115b9) (w 0xec60ef87f11791 0xf4a285ca390a2d 0x3ac21b45238cda 0x11e43d745a585e2)) (q (w 0xbdc56d45ab8e46 0x1e3e47f88e90cdb 0x1c8a3f8c1dd038d 0x21ee229810308ee) (w 0x1e3e47480610f1e 0x82354cc810d51 0x19ca493c78f1556 0xe1c4afc3cb095a))) (q (q (w 0x1ebc23c874892ef 0x1a741238c989303 0x138c059853117ae 0x1e3c01084d707ae) (w 0x16aa4cbc1dd124e 0x1694178843701ce 0x25144cb82ad0526 0xe1c1c084ad1796)) (q (w 0x8408984971456 0x14744a88cc90f1e 0x16ae493806112b2 0x126c20189771455) (w 0x33243c780210b56 0x1caa2d5c061124e 0x2a2c21b897781ce 0x14c22d5c5ab05f6)))) (q (q (q (w 0x138c4b5899783ba 0x2f2c26b86cb128a 0x2564256851d06fa 0x1b2e46c89510042) (w 0xfbc392872d0f19 0x1b0c2bb85750b0e 0x127429d897f0d62 0x155c12386cb0c26)) (q (w 0x23641b6842b17ae 0xf5c41683d30166 0x114c4f28293055a 0x16ac21e8451089e) (w 0x840308cc912a2 0x1842c589270f1e 0xda21f7c92717c6 0x16a42d281c714da))) (q (q (w 0x2c3c299869d1302 0xe044a28b5303ba 0x12b4515851d1796 0x33241a0802112b2) (w 0x23fc03083ef0b16 0x2a2c4c0436997c6 0x2aec5f183690b57 0x1842488be311fe)) (q (w 0xe0447e436987de 0x71c52485348d97 0x1a9c35285a912d6 0x1e3e1f783410042) (w 0x23f44f283810cf1 0x2bdc03083ef06b2 0x1e3a493c0210982 0x26ec02185c71062))))) (q (q (q (q (w 0x155c17c853b13a2 0x2a8c4a6849d095a 0x93c15783610b16 0x2bdc4f2867906da) (w 0x1841f783590982 0xda4493802106d2 0xcc41db87488f1f 0xd7401084ad0ce6)) (q (w 0xfbc1b4894311d2 0x1842c5810308ee 0x187c51c86a4924f 0x10dc1b6849d0a76) (w 0x249c305888d1486 0x1b843ae81e30aae 0x162c081895308ee 0xda41ac83610682))) (q (q (w 0x1e3c474806107de 0x19e44798b2c8c17 0x123401084c115ee 0x23ca3c7c3ef00c2) (w 0x1843c788e91286 0x182e305836907de 0x2bdc47e89e513f1 0xda41ac80210982)) (q (w 0x86305806107de 0x23f44798385128d 0x182c01088e91286 0x861f7806106d2) (w 0x1e621b4ca471501 0xfbe010874708f2 0x258223cc4e309b5 0xa4c15680eb0db6)))) (q (q (q (w 0x260451583810b4a 0x136e47f8cc90042 0x25fc56e836d1455 0x332c27285750d62) (w 0x155c4ac84ad09b6 0x162c4a8823f11b2 0x136e2d583ef00c2 0x20522d2c2e913c9)) (q (w 0x19b426d4205840a 0x1d1c23b879a8b57 0x2f0c132460b8042 0x8fc3ae83b903e2) (w 0x40c4a9847719a6 0x290c55182048773 0x10144f284b9103e 0x83a102c06107b6))) (q (q (w 0x2ea440b881509ca 0xe0447e881b103e 0x12e447e420f86da 0xd644468a430702) (w 0x2a8c10781ec8f1f 0x8143c784ad0b16 0x136c2d583590682 0xbdc1db41ed80c2)) (q (w 0x7145768532840b 0x1a9c35285a912d6 0x7b41dc860a841f 0x1e720f6c0610b16) (w 0xee6010874708e6 0x155c5f180cf05a9 0x33e1278ccf093e 0x2b0415d841718bd)))))) (q (q (q (q (q (w 0x25d4264814f10d6 0x8fc2ba86b11082 0x127c06785a1072e 0x23a45518ccf09ca) (w 0x25342ab83b917c6 0x12b40f6863d049e 0x132c2768b08819f 0x1a54420897f109e)) (q (w 0x139424f852f0d22 0xd04551851d199e 0x23a431e84ad019e 0x25342ab83b917c6) (w 0x2792067c1ed049e 0xbe447a414f85d6 0x9c442a86e885ab 0x146428d81a910a6))) (q (q (w 0x54c2e388490a26 0x183c42089e5129e 0x1af43588241052a 0x53c42d8bd5066e) (w 0x23a403083db080e 0x105e5f183b919a2 0x7542e38ba11619 0x1af430782751162)) (q (w 0x126c089823f0aea 0x333c25584e5082e 0x2f8c474806105aa 0x93c4a685570772) (w 0x18220bc1ed019e 0x136e66888e913ca 0x171c02183b1041d 0x14ec17c89bb13a2)))) (q (q (q (w 0xabc33c849d06da 0x2f8c12788e91546 0xee2107c1ed09b6 0x11cc37044ed847e) (w 0x25ac29a81e30de2 0x139411f85750d72 0xd841ac820f199e 0x155c06784170682)) (q (w 0x93c5f18061129a 0x142a067c1ed0772 0x88c4f385fd032a 0x333c1dc81530762) (w 0x1842c580ce83db 0x23fa107cabb019f 0x2d8439143b18cda 0xec447e838519a6))) (q (q (w 0x23fc4a1810308ee 0x83e0678061041e 0x23d218ec31d121d 0xec603089e505da) (w 0x222c1e5893f15f1 0x2f8c1fe83b10952 0x1842c580cf19a2 0x171a1d8c20f11d2)) (q (w 0x333c2a9841792ba 0x126c08984ed1556 0x1842c5894d0762 0x18f44748be30042) (w 0x7c45cf43b1841e 0x213c11f82210aea 0x14bc34e869514d6 0x162c28e894d09ca))))) (q (q (q (q (w 0x26433c8ccf0952 0x23f428689e50706 0x18f41d8834106b2 0xee46688be300c2) (w 0xec6067820f11d2 0x2104320849d1115 0xa541e589a50d62 0x23d419b8241199e)) (q (w 0x101c1fe814f17aa 0x253406783b907b6 0x2f8c668858b0762 0x53e107806111d2) (w 0x145c2e3851b1355 0x44c0108a5712ba 0x162c4a6849b09da 0x53c16a8ccf00c2))) (q (q (w 0x83c4748be30762 0x83c5f183b105f2 0x162c276894c829f 0x171a239c20f00c2) (w 0xcc423981ed036e 0xe0c04c83d30cf2 0xd6447e850d09b6 0xec40a7834106c2)) (q (w 0x83c4748be319a2 0x2542067c061019e 0xfbc030858b047e 0x88c23c8574829f) (w 0x1b343648a6b109e 0xab41eb837d0132 0x25641f780cf087a 0x168466541ed8aae)))) (q (q (q (w 0x53c2c5895103da 0x236421e84ad12b2 0x113c228829313ca 0x7b66648061019e) (w 0x260c0f882651301 0x10b404c8613093a 0xfbc1e983d70856 0x155c2288cc913ca)) (q (w 0x184a107c0cf00c2 0x83c15684ab05f6 0x7b40a7858b12a2 0x114466488d90526) (w 0x53e03080cf089e 0x7b655182d50959 0x12ac1498a43110d 0x123c5e981ed0552))) (q (q (w 0x113c228843d0b16 0x53e067814f00c2 0x1ac41108a590ae9 0x132433e884114d6) (w 0x222c11f84e5093a 0xab4665858b12a2 0x2794149882d052a 0x276c04c844f07de)) (q (w 0x258c067806108a2 0xa4a0f6c14f070e 0xe1c4b189e5011a 0x113c228814f03da) (w 0x33a0a7c061019e 0x53e0a780610922 0x53c067887b00c1 0x2a8c2d08cce829f))))))) (q (q (q (q (q (q (w 0x253421e863d095a 0x33c4748be3049e 0x12ac55b41ed829e 0x23a45f181ed05aa) (w 0x53c276420f829e 0x12ac32d8b0c849f 0xe741e986790662 0x83c1ac848d11fa)) (q (w 0x23a4067806103da 0x7b60a78cd117c6 0x171c2a681f111b9 0x8fc359895d0aaa) (w 0x2aac66784a909ca 0x33c21e80210a3a 0x7b44a683b917c6 0x83e0a7863d11d2))) (q (q (w 0x7c434e824f10f1 0x12a427285510a5e 0x26433c851d199e 0x23f42868383074e) (w 0x18f41078341091a 0x33445f180cf00c2 0x23a40f6894d0772 0x54c2e3420f829e)) (q (w 0x222c2938612849f 0x2fdc26542d5916e 0x8fc272815303ba 0x12742538ccf082e) (w 0x3344067802105aa 0x7b4474894d0772 0x860a78be3041e 0x100c15485231391)))) (q (q (q (w 0x7b466880610042 0x860a78be311d2 0x145c11281ab049d 0x17dc33e851b14d6) (w 0xcc40f884e50c82 0xf4c2a78ccf052a 0xe9c04c849d094e 0x23f428682d50706)) (q (w 0x841a0848d06ba 0x1844a681ed041e 0x33445f188e9019e 0x1842c5814f0772) (w 0x1861c28a2a8043 0x1eba067c9b71059 0x5aa0a7c6e90c9e 0x83404b41ed834e))) (q (q (w 0x219a04bc0d501b2 0x46c36f420f8042 0x1e8c04f8718849f 0xcc6659875085ab) (w 0x1e9c41080531215 0x1f6a1d3c0210eb6 0x47c40643b19946 0xfbe08f87508773)) (q (w 0x218220bc3b90eb5 0x45c380442b8042 0x11ce0108a1c885b 0x118a026c04d11c9) (w 0x1a5c2538319116e 0xa1c144845c88ef 0x840a98b1888f3 0x136e1f787f8891b))))) (q (q (q (q (w 0x1a5c25383191979 0x142e24e8ade89db 0x158a286c9631585 0xd2c53f8c8b0ada) (w 0x198452d45238042 0x2d522a8c0211542 0x2b241eb8141045a 0x1a5c25382ad0a4a)) (q (w 0x96601082588aa7 0x21aa2b6c02114f1 0x46c37645a185c2 0x328439a45ab8e9a) (w 0x17de1a5874c8b8f 0x129c305c2ad12c1 0x196e32087588c7b 0x2b2a330c78904e9))) (q (q (w 0x168234bca5103fe 0x10b439146a5893a 0x1a1c2aa886c885b 0xb8451f8c8b1442) (w 0x84397873d0d4f 0xe7444846b3887a 0x1af60d685168d73 0x118c18c830d0e56)) (q (w 0x2d2422f84770d72 0x1a9a22fc7330d66 0x315c2c344638042 0x1be40a986e688ef) (w 0x17ae01085ea8d4f 0x108c53180470b29 0x197c49a88eb0656 0x84170834d0912)))) (q (q (q (w 0xd3608f8748808f 0x1d2c3a180470dc1 0xdb44ec40478eb6 0x165601083d507ae) (w 0x1ef21a6c34d0f69 0x1ace21e87af1442 0x301a35cca211019 0x239c08680a50156)) (q (w 0x169c3a883ef00a6 0x843b687c710be 0x161c52686808d93 0x25ac34486c30b42) (w 0xb84211865511d6 0x143232ac0210a3a 0x143622c845b174e 0x1a4436184c515a9))) (q (q (w 0x1474345897511c2 0x1682262c0210696 0x14343da84c50a16 0x1ef43e0865506da) (w 0x130421e87b90f5e 0x142e010884c898b 0x1a061b6843d0a92 0x7c456485a316e1)) (q (w 0x1e642858851117e 0x8421e87df0fce 0x205c32a881e8a17 0x12e4340850c8cab) (w 0x2fbc30588508a1b 0x10f428586550a1a 0x1434445836d0982 0x13142c686bf08b2)))))) (q (q (q (q (q (w 0x9c44e644c588be 0x25d447086911646 0x65a285c34b0d16 0x141c25186710bca) (w 0xb8428e850b10d6 0x13043d787bd0f6a 0x315c28241978376 0x58460a450d8fc6)) (q (w 0x10f45f7819682c3 0x117c262858b0a6e 0x1ed428585a0832f 0x2d3a285c7af0f7a) (w 0x24ac2a2857d04ae 0x2b440d08ad7175a 0x142c1e984d10d7e 0x10f422f858b093a))) (q (q (w 0x2b1434c4545898a 0x1f6c3cc870f0246 0x1a14458460b8042 0x195640687870b42) (w 0x2e743d386990e39 0x19ac32f860f12ea 0x6540898655090e 0x1274072826718fa)) (q (w 0x30d232ac02107b6 0x19543054681969a 0x162c21e86bf00c6 0xc6c20683db15ae) (w 0x151401084b9140a 0x162c0cb849d0a16 0x151621e845f098a 0xa0a32ac0e504c9)))) (q (q (q (w 0x1a641f98607122e 0x1e64387860b0762 0x1f6c3ee87c318ae 0x15142a486548c0f) (w 0x13142c5849d0a16 0x15b2285c43d08be 0x30d43488c93081a 0x7741a5851d139a)) (q (w 0x1ef43da806305c2 0x11da2a2c0210f5e 0x13dc2be86c30aaa 0x14340a3825512ea) (w 0x95613381950342 0x19c40a3816f0b3d 0x99c12a84a30342 0x1f74260853701ca))) (q (q (w 0x15ac29b86070ed2 0x10f435f878103fa 0x2e2c02642558b16 0x8440686f305c2) (w 0x1340938bfa809b 0x2d40ca802f0342 0x18c0ee80e504ce 0xb8402985950042)) (q (w 0x84031880d0ea6 0x151c62a857c809b 0x11a23bc4f7169e 0x2640ee88c717e2) (w 0x5fc0c183d51422 0x15f426c85470292 0x51c27b847704ae 0x994133802f0342))))) (q (q (q (q (w 0xa3c2c5843d01ca 0x77452f404783fa 0xc4c023804c84af 0x162c2a282550636) (w 0x18c14782fd087a 0x162c2a286bf0042 0x14c58f4047887a 0x1e1c3a9871503ba)) (q (w 0x44c53f80210f3e 0x182c0fe80e518fa 0x103435f83db00c6 0xc6c2c5843d0042) (w 0x22dc22e8545008e 0x13142c581970a16 0x22ca023c45f087a 0x1afc3ce823f13ba))) (q (q (w 0xf5c04c8021100a 0x1ff45d38851055a 0x1fe42918804809b 0x20043d9843d009a) (w 0x1e141f78c34809b 0x1342c587f917de 0x1f643d988010a3a 0x11e22f843d008e)) (q (w 0x222c1b68bef0d65 0x117c02384a9116e 0x315c5ac87e0809b 0x7741d341978fce) (w 0x219c34881971442 0x10f4026869700c6 0x22dc445836d0d66 0x13601080470952)))) (q (q (q (w 0x14c0ee890b0f39 0x2fbc3a887850d2e 0x843ff84a9116e 0x117c02687d90f66) (w 0x65e2c5804d808e 0x295414183b11439 0x28fc43389170d22 0x1f743e18c570fc2)) (q (w 0x203212ac0210fb6 0xa3e1ed846314fe 0x28841dc834b02b1 0x26cc1b686b90662) (w 0xbf412a8479051e 0x65c25488b708ba 0x14dc023804d0ad6 0x139c1414255887a))) (q (q (w 0x28fc53f8563122e 0xd2c28e87fb0f8e 0x11743fc82fd0042 0x22dc29b843d032e) (w 0x1ffc40087d90ad6 0x11c254804d04aa 0x2b8450f861c808f 0x156c2c084e516ae)) (q (w 0x1ac42a88c6d0f76 0x28fc43389390d22 0x1d943dc8795047e 0x843e087ad0f6e) (w 0x132c02c835a809b 0x22fc34889cf029e 0x129c3dd84e510ce 0x1f040d58bc7093a)))))))) (q (q (q (q (q (q (q (w 0x1d220a7c021008e 0x65e3da834b0c86 0x116c22c843d0099 0x1363dc8851056e) (w 0x2bc212ac553008d 0x7140e38199029a 0x1eec5198c7111f2 0x214402681dd04aa)) (q (w 0x13fc22f845b174e 0x1edc3b287b9008e 0x840a787af00c6 0x1eec0ee8c9c809b) (w 0x11c02684ed0f6a 0x1ebc0a780630f82 0x2fbc22f404d8042 0xc64186892e829f))) (q (q (w 0xe741d189b284ab 0x1d6218dc45d051f 0x117a198c6f90236 0x136026804715a6) (w 0x22fc1adc23f13e5 0x236a1d1c4e502a6 0xe9e0e485fb03e2 0x1321dccb0f0389)) (q (w 0x65c3d7404d8b16 0x1af4010804d087a 0xa3c22e830d0632 0x13423c804709da) (w 0x1e141d187fe809b 0x117c428814f0c7a 0x1e743d987fd008e 0x53e010804d100a)))) (q (q (q (w 0x1d441f78053074d 0x145c3c2819502a6 0x117418c830d04aa 0x13b43fc87ff051e) (w 0x1f64023814f08f2 0x134402879d0f66 0x1e120a7c58b0042 0xc6c3d982550d92)) (q (w 0x53c23c84ed0ff2 0x1343ce87d9008e 0x1ecc47689f6829f 0x134023814f08be) (w 0x13601088be808f 0x1c8a0a7c0211479 0x312c4084197849e 0x21d463a424f8042))) (q (q (w 0xc66656881084ab 0x95218dc6e50f3d 0x8415042558042 0x11c1478b628543) (w 0xe9e5a187e68747 0xfbe4288ba70cd1 0x42a22fc0210cc5 0x84087410b8042)) (q (w 0xf0e01083c2821f 0x121a231c0210915 0x8408644778042 0x4460108110821b) (w 0x1092213c021084d 0x8421144258042 0x11e601084888847 0xf1a242c0210909))))) (q (q (q (q (w 0x841e443c78042 0xf1601083c48793 0x232a214c0210851 0x8419544878042) (w 0xcb6010832c8657 0xcba194c0210651 0x84432432f8042 0x122e01089688913)) (q (w 0x1182262c0211095 0x8450d44618042 0x142e01088b289db 0x2202286c02114e5) (w 0x8435b45238042 0x151e01085888a8b 0x217a2a8c021147d 0x8451945538042))) (q (q (w 0xb9e01082e68adb 0x2ac2153c021054d 0x8443145898042 0x17ee0108aae8b2b) (w 0x23c2031c02100c5 0x8443b46078042 0x158e01085628c17 0x24ca31ec0211109)) (q (w 0x8444446438042 0x198e0108a688cab 0x21ca2e8c0210ba1 0x8457a46698042) (w 0x1a2e010890a8d0b 0x30fa31fc0210c7d 0x8451246978042 0x1ade0108c2e8d67)))) (q (q (q (w 0x18ca35cc0211895 0x8464546338042 0x1b260108c828d7b 0x170a366c02110d1) (w 0x844bc45c38042 0x1e060108c308dcb 0x226a3c2c021108d 0x84614478f8042)) (q (w 0x1e6e06e84288043 0x18a1d1c9e90745 0x21c41e34841839e 0x2f9418e8746908f) (w 0x212e0e88062863b 0x43a426c9050791 0x2edc28c48538096 0x217e17488f490ab))) (q (q (w 0x3ca42ec85d08f1 0x114c1f74861807a 0xfb41f9861c87df 0x219602d833c90c7) (w 0x1a4423c83070a65 0xcb2183c3510cbe 0x82c5d8486780a6 0x195a105c23307aa)) (q (w 0x22d40874869830e 0xe54045898e90db 0x21d60b881c290e7 0x20c00981711321) (w 0x16a4087810d038e 0x24dc23c48779146 0x21ee0bd846690f3 0x21d40ae48818a62)))))) (q (q (q (q (q (w 0x183c43b827482bb 0x31c040810a90eb 0x16a42d840818136 0x82c2be40c78c1e) (w 0xb2c27d82348417 0x103412983d70416 0x21de107865e8b63 0x47c3ae4885890a)) (q (w 0x22161f18884910f 0x444444c8a30a8d 0x224618a8516911b 0x226e37e811b0eb9) (w 0x1244089805b189d 0x226c39f8851003a 0x22ce443880f1036 0x128c2d08ad3104d))) (q (q (w 0x13c4272859f0ce2 0x1efc138826f0b9e 0x15b434886b10d12 0x20ac45987e5041e) (w 0x1cfc229858b1006 0x221c40787771032 0x1cfc01a80f69167 0x22fe06880fa916b)) (q (w 0x126c51b88b5063d 0x203c40d88b30226 0x10439f431f910e 0x22cc24d8a37063e) (w 0x221c407881b0226 0x22d645f8076863f 0x22d40dc802d01ed 0x126c18f81b90e7e)))) (q (q (q (w 0x221c40788b30226 0xc7e10786908373 0x311245ac51b0a66 0x22fe089873f007a) (w 0xcc28c8669104d 0x22d445f80350c3e 0x22cc0dc8b530682 0x9c4443880f1036)) (q (w 0x45c3ae41b99136 0x6e60dc871f0c3f 0x2822443c13d09f9 0x20fa44dc2cf0592) (w 0x110c211483f83be 0x22d649c84289167 0x1382317c62f0659 0xdd415044e182ca))) (q (q (w 0x232e1a08328917f 0x18a46cc3750851 0x228c08648db838e 0x10c53248dd8c6e) (w 0x295c02f803891cb 0xeda474c2f713aa 0x53c37f48f1806e 0x237646e832a91ff)) (q (w 0x2b3a478c8f1035d 0x1a2c3ca4905841e 0x10c244490b8f76 0x249e1ba83c8921f) (w 0x2412499c0dd0b29 0x96439a49378472 0x250e351804c927f 0x14d24a2c43d08f1))))) (q (q (q (q (w 0xa6c264431f863e 0x25364388552928f 0x15b4482896b1191 0x250e4a185409193) (w 0x28520cfc19f1849 0x25341e44951822e 0x2566535854692a7 0x18d408883c1065d)) (q (w 0x258e0ee890492bb 0xdd44b4caf30aa1 0x111461d842892eb 0xa7c14b8939088e) (w 0xb8418885511442 0x12dc258864292f3 0x4cc09b850892ff 0x25fc13b89789303))) (q (q (w 0x1a1c4c083750622 0x442188c2e10aa2 0xc9c1e4497980a6 0x15b24bfc4290222) (w 0x27bc2b6498191c6 0x269622184769307 0x7a24d5c0990b29 0x42a0a0c13d0282)) (q (w 0x1a242b649af81ba 0x26de31f82229367 0x26e626588830ad9 0x16624e1c35508f1) (w 0x87c11189c5810a 0x24142a381e114d6 0x276e1a5846293b3 0x260a4eec1e31745)))) (q (q (q (w 0x2224086498385c2 0xbbe1778bbc93cf 0x1d1a4f7c44304b1 0xbfc17149f3821e) (w 0xf741f0861c93ef 0xd241a2861c93f3 0x211e42385529423 0x244c84a15853a)) (q (w 0x32413a808102ee 0x155c3314009821e 0x1e2418e84c48193 0x285e36b83c282ef) (w 0xcec19e82c914c1 0x74c02c81ee8593 0xb40e94a1b96de 0x26cc2844a1d845a))) (q (q (w 0x26ce51b849a8a13 0x11bc1e38c390ea1 0x28ce11f87c0944b 0x28e60a485eb038d) (w 0x126c4288bb70e55 0xbb403b8a37003a 0xd8401880370056 0x28f41b08a86947b)) (q (w 0x1d740dc89fc947b 0x2a342a34a3f8f52 0x291e2ab853c9487 0x228c0e2810f1791) (w 0xb3c1b54a498b52 0xdae0578488859f 0x293617c81ab0a31 0x13124d4c2f51351))))))) (q (q (q (q (q (w 0x266a52cc23d013e 0x14c197499b89ca 0x2986024848a94bf 0x2136057884d13f9) (w 0x19a2534c02d0db5 0x7741dc4a6d8696 0x29ce58b86e08773 0x1f8c3f089ed0fad)) (q (w 0x1d4a53cc7d90fca 0x29fe6398715022e 0x1f6a4adc95b1015 0xf12540c75311ce) (w 0x134481847316fa 0x2a360ee89cc9517 0x24142ca82431781 0x1c543fc811703ba))) (q (q (w 0x201c3e4876f0ea6 0x2abe5a685309523 0x1d32493c29d124d 0xc2c4484a7394e6) (w 0x308465785669123 0x28544a583c49563 0x2b0e58d89969297 0x1a8c53c894b0205)) (q (w 0x252e2a9804d10e2 0x3ac65a83cd0bbd 0x1d3412b875294f3 0x1d4a12bc75316ca) (w 0x24f452f4ac596ca 0x26ac391493d8042 0x2ac24d5c0dd01ca 0x2b2639782670052)))) (q (q (q (w 0x1c8a565c9ab04cd 0x2b2c0148ab111ce 0x26ae04c89ab1592 0x171c46380e510c1) (w 0x29a40e94ac98226 0x99a534c22d034e 0x14c3ac4acb805a 0x2d2c6488734959f)) (q (w 0x162c13380eb01ca 0x32fc4044ad787b6 0x26ac1d58ac895b7 0x18c2c58c210ace) (w 0x2b442e3456794d2 0x2b766098b8a9357 0x374075859504ad 0x26427189ab04ce))) (q (q (w 0x95e53480630b16 0x8a412b8ad70af9 0x21b459742578ace 0x774587801f0326) (w 0x7e03188c703d6 0x1d343a98ac50d01 0x64c4738b128327 0x44c5fc85c68327)) (q (w 0xffc04a801f0326 0x29e44a580b30812 0x2642be84d907b6 0x231a00fc4ad00c6) (w 0x96203ac11300ea 0x2dc54081271682 0x4241b3828d153a 0x2644be80790682))))) (q (q (w 0xacc01b8029005e 0x21b434e8a72812b 0x2540ee8b0f1492 0x13dc0c8818b00ea) (w 0x12ec2bd814709f2 0xa401b801f09c6 0xbc12f81a1035a 0x18c2b38257032a)) (w 0x7fc0f8858b14d2 0x8b4114809903f2 0x3f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,2435213440149367177222),(4,3568508561317665567577733999289327619426951190),(5,1188999232510689289),(15,9187406393047214612631),(16,10551893420373096783894),(35,1094496220117393614),(38,420),(48,133605428519125),(49,1425454),(58,8264934056631018258465),(64,708186330525489717430808944659),(70,8966104026902922125513),(75,65289816399338940839149704),(78,123615100178952994213257234),(99,130872972157180921396854798),(100,66528171884636),(102,1058459725644046478),(103,601708682971479263127449272524),(107,65289927187904618030137497),(112,2435123356611477913606),(113,513459841181311003),(129,1753174),(130,11745468561),(132,8412701700842472407194),(133,1288047087694594070),(134,1288047087694594062),(135,1288047087694561294),(136,1288046537603203086),(138,85772108693537),(156,222108060024866),(160,12148154542),(167,66524144861216),(172,436899197002973215),(173,10847144907794660253702),(174,6125540270296067348019052877791266),(176,1121523314097250473),(181,1035927981598785678),(185,12617969311018801094687),(186,4237642502640841575404974045994401460188938274),(187,614082943732197415374876303374),(198,534850549165912247018506551433),(203,10470162465),(204,19999309867),(205,842269899086995622),(207,1058442131310518414),(217,1067478468093370536),(218,213862662430738),(219,15772278959),(220,16241279009),(236,1657391190573965353),(246,1035930730847658126),(250,168228903346194),(251,168232929878034),(254,1121529913046163637),(258,1089991520709894331),(261,616567288136468207895427080342),(263,413),(275,118761684885527),(279,828762946816860199),(292,1058460275534569670),(293,129204428857489),(295,9150593919656718098464),(298,9150512885652569948192),(300,53332488618016),(321,63140763971218915807341201539184787522),(322,9003105606939157643476),(325,1040457423172321486),(327,8486497687635838484680),(332,1612413472376422503),(336,50583642456090),(337,12027664488512367419398),(338,12027736546106405347334),(339,827042477460455760500823244872),(356,8412710712440176369806),(359,1008925627570028688),(361,53198934889711963091353740),(362,1031424380426772503),(365,2028466291749516073564784185065478),(366,31243321878943707634555287773012210295862385197087),(369,1486237360290627659),(370,1486246156383649867),(371,827043686533867342118183862342),(375,8670960626971792859293),(387,1855536377958367264),(392,4243233072146943696927),(396,136354475212833),(397,123157516566561),(398,117659959230487),(399,6979977264),(404,1504246261309063238),(405,1504246261309063182),(406,1504246261309030414),(407,1504245711217672206),(408,126453501706273),(410,8412701699742960402574),(422,15033909281),(429,127248408177052279909048358),(436,8929264587446643253417),(437,391843406298734606),(445,57491443542417847953778846112267059206),(446,1711434386572664924),(447,12470512453668838203410),(465,569521335145023207765188395208),(467,1117025762320228430),(470,73752592536779443454320793),(472,123159127375905),(475,1089991520709853371),(476,1360200346827612202),(478,8929237561452778873033),(479,1612380482732572742),(481,1540279456911474758),(482,1540279456911474710),(483,1540279456911376406),(484,1540278906820018198),(498,963872585040011353),(503,73148535509391543813988509),(508,2434136767347830231678982132613144),(509,111838699131638170830815314),(519,16617195862012337906097615151594356742),(523,128657893703713),(527,1585320401255530513),(529,1558296054712647754),(530,1558296054712647706),(531,1558296054712582170),(532,1558295504352788506),(533,347),(534,10470228001),(537,990912328639266973),(540,986403780672307293),(550,136355079987377),(559,36574286124867380446691360),(560,1585320401054203921),(561,1585320401054597152),(563,4427691511731091472418),(564,1585320400987529296),(565,12987052816778052313120),(566,29319845686869884500394006),(567,12618090910408166268998),(568,114856586588201142180347920),(569,53332488683552),(570,100949106358957323512569887),(571,1585320401323098144),(572,1585320401323032608),(573,10847144907794660253719),(578,1585320401323098192),(579,15200662105623265411104),(580,17594266599438),(581,14508844000472858901004302),(582,463901001343385614),(592,194620672491619),(593,194621209362531),(594,194621209395299),(596,15705358563),(597,16242229475),(598,16242262243),(610,2066251526631850164238),(621,123159932780577),(624,1040455772025577647),(629,202317321011280),(630,66528171720760),(633,13282196222757367775272),(637,128108541313191),(638,136355079848104),(644,58830449360938),(645,30790016974870),(646,544983387359035417),(657,66528238829624),(658,15906472108),(659,1026942225236975816),(671,113811266068650),(674,66528238993512),(675,432),(680,416),(681,428),(686,1675405039932162132),(689,7181500496),(690,136355885498580),(692,136355885252788),(694,424),(703,12618090908207934595091),(708,8296332496021207130562548075782162),(711,1751936541212688390),(712,1666398390298755122),(713,1769950939722170374),(714,17594266632214),(715,213311967002658),(716,4206308036808745959442),(717,1823994135250616326),(718,1842008533760098310),(719,224856839094306),(720,1630361895557619791),(721,3449143),(722,68917073739274662092333259),(723,3514655),(724,3547439),(725,113259361976353),(727,2203913),(728,75264561531088465625817238),(729,3350797),(731,193138595101796551330933891078),(732,3514641),(733,3547409),(734,3449113),(735,3514649),(736,13208332681419566997542),(737,188030850195478),(738,3383583),(739,15033663521),(741,74962366992199753001402566),(742,1117027413668823244),(743,13873608934619888418864),(744,7181451306),(745,220458792583202),(746,14499591248083033849922),(747,3187043),(748,129206509232294),(749,3186983),(750,4021768550024229486626),(751,120410617757883),(752,3186987),(754,3350827),(755,3383599),(757,303),(759,3837283081693209870350),(760,3186995),(762,513446644826726406),(763,113256207884318),(764,1117021357562339383),(765,1504253408134668358),(767,1026942225773822109),(768,114363102445583),(769,10551929453568162258970),(771,846849518089030855946956030024),(773,53332220182560),(774,2892097),(775,3547457),(776,3187015),(777,129207784677578),(778,3219787),(779,14647165200672710262850),(780,3318087),(781,14942313105852063088706),(782,15052993570294320398402),(783,133048557641753),(785,396364600662482975),(787,3187019),(788,122408203798455938494070850),(789,194071050715184),(791,1661872248266997774),(792,3514715),(793,66527366414392),(794,3514703),(797,54978668748840),(798,517972787932479526),(799,3288653839),(800,1612355193965133894),(801,63779392733266),(802,1044962122311327951),(803,10551974489564368805902),(806,129206173704365),(807,202317119479825),(808,8560329705974331457736),(809,1558298803491651610),(810,66528238952536),(811,8929061902373466005673),(812,1044962122311065775),(813,13208904651217364893726),(814,102266997989527),(816,11807033199947459985440),(817,7785513052),(818,1067482319471370445),(819,11437373169657520209951),(820,7181303856),(822,120960977600719),(825,9150625517433353994438),(826,136349642858551),(827,1058466323519676623),(828,1040450275608510671),(829,477436538968670242),(833,36272091640008665385730114),(834,26391433527334),(835,3416427),(836,3481963),(837,463901001410535438),(838,1094498968896454834),(839,13873608934620694151271),(843,436899196801646618),(844,1441182120482701337),(847,1666430276136091730),(848,118211460325577),(849,3449203),(850,1630427866859266127),(851,8486322008206566809616),(852,1117019716349272262),(853,129206576603278),(855,113813011087505),(857,1072082975572320985181528924174),(858,125359158403281),(859,3579078225696647274521),(860,66524144853024),(861,10551893412126692425745),(862,7785504860),(863,16308986039),(864,129758144315567),(866,8412701696994047139994),(867,1040449725382910150),(868,86445058939785592957034518),(869,68917073739273562312286415),(870,66527433523256),(871,32039412254177977467813894),(872,3689646075959501275142),(873,2028466290842674116885172300431366),(874,53332421574688),(875,247615514129579597174357114886),(876,4243215057748501389391),(877,12550791322),(882,30789479956497),(904,109415461452963107158966287),(930,127001244287006),(944,1013428126947156118),(949,8486515704233438339277),(958,1121523315976560841),(960,53332220174368),(961,14351864157160289329175),(962,544988887131815968),(963,8265118744350733107257),(964,136351656902713),(965,1094503917571096746),(966,4464603015927093018658),(967,66527366348848),(969,122407096840658888262115334),(973,1558330689328922698),(984,1117015867253014617),(1013,247617327407619545277181337634),(1016,166029410222094),(1046,1094495120471548102),(1047,1008901983707070513),(1048,11678122033),(1049,1504255607157899334),(1050,1013423729169260689),(1051,196819561537571),(1052,129206509420686),(1053,1094498968359354550),(1054,129207784276011),(1055,1360112928807968785),(1056,96768432914478),(1057,252563344724350999822212415494),(1058,8486484158686758821927),(1059,48384350666774),(1060,1058459725644292241),(1061,96768164479022),(1062,26297162157928485549760526),(1063,3449209),(1064,1026944424931295389),(1065,10551893412126692392977),(1066,129207784399018),(1067,1094503917638443206),(1068,1026940026482163865),(1069,1693419988130259032),(1070,1292586425543950368),(1071,8523382168583667310797),(1072,8117288054694580748433),(1073,123314123386405014953541657),(1074,114363102445713),(1075,12322785372643577421855),(1076,8929061901823307538601),(1077,199018786078794),(1078,14508844018487257410486286),(1079,29319698112917294823981078),(1080,3514711),(1081,2028471242300489109524074929020934),(1082,8782530966338077492384473463119886),(1083,353),(1084,1508759207657734176),(1085,4427691511731091611682),(1086,79171347423262),(1087,30226244885683271100596258),(1088,911160140673584447870495752226),(1089,3481959),(1090,544988887400505424),(1091,136355079848117),(1092,287),(1093,1117026313418997970),(1094,17044175241230),(1095,194070782279728),(1096,129206643695786),(1097,1094495670428688586),(1098,8523422700980246069390),(1099,8412692695292820635790),(1100,1094498968963571893),(1101,1058466323519627465),(1102,1026937277300465809),(1103,2028466291749552967052931537059858),(1104,1035945575932575886),(1105,3547423),(1106,111526358554691710335696904),(1107,11142297321521979711530),(1108,12550619179),(1109,1094477526137757846),(1110,8744526850458294542350),(1111,202317321011248),(1112,175925618925600),(1113,1558298803491717194),(1114,1878051077896093722),(1115,133605831188693),(1116,114363101986887),(1117,1819509228327788578),(1118,108205613165563492789141574),(1119,517964540790104090),(1120,120960976511003),(1121,120960977592518),(1122,8966135553749580988598),(1123,15033565217),(1124,544984488548368416),(1125,1504317179809054790),(1126,8043712770668483002454),(1127,9150404814659709632569),(1128,1396182408629731366),(1129,118211527385238),(1130,3023207),(1131,1094503917571219669),(1132,12765664862997775466522),(1133,1360182748199043086),(1134,24181431311140196295327758),(1135,133605831123122),(1136,3514721),(1137,3481935),(1138,936862535234707471),(1139,355810211233259542),(1140,986402681496395916),(1141,3383643),(1142,10537361498),(1143,15839617250),(1144,73148646149317538956542123),(1145,8412728729038447321295),(1146,1040449725382910154),(1147,122406174417886809864421391),(1148,3481903),(1149,1396217593001721878),(1150,1026944424327389391),(1151,9150233609146070204432),(1152,3383607),(1153,3449175),(1154,3758489632),(1155,129206509420689),(1156,1035928531555958934),(1157,8486340043495864393742),(1158,8966144560948835467414),(1159,78617229123606),(1160,30225580708303431048355863),(1161,1040432131183337622),(1162,9150593984536427307062),(1163,3416445),(1164,1117015865104793657),(1165,36271464193988485410209816),(1166,1121496924475826326),(1167,963869287847886934),(1168,14315123807345938333762),(1169,1040432681274695830),(1170,120960977592474),(1171,103367400792108542871592982),(1172,16309330098),(1173,1532082),(1174,1589797059895279630),(1175,1062978718233223343),(1176,1094504467595583658),(1177,85214298890262),(1178,3383631),(1179,12415533088),(1180,3416411),(1181,968388282987126926),(1182,23879015370789649801011222),(1183,1008892084612628512),(1184,13960339654),(1185,63228495937586),(1186,1585388571379499040),(1187,13208337187768711700553),(1188,1040432130981970062),(1190,343),(1191,1612355193964904486),(1192,1288077324264357913),(1193,47834259308566),(1194,9150679559526484951190),(1195,1053905541636317214),(1196,311),(1197,8634112177563386011744),(1198,8701861847966236941350088009269262),(1199,5030636815415312259349856510435528),(1200,1040455772025569454),(1201,3758481440),(1202,8966176092743230144678),(1203,113812004274351),(1204,63779392602162),(1205,3481969),(1206,8560329705972183711912),(1207,12618090910408166268950),(1208,15906513068),(1209,123159598211216),(1210,522480784801194034),(1211,14698365083),(1212,10551893420373029634070),(1213,9150548930945954291766),(1214,792727553399988360),(1215,57496048109911269118111202800784588822),(1216,335),(1217,486447589735653418),(1218,12550750259),(1219,129205167055002),(1220,113812742193233),(1221,102816753819802),(1222,16624574905800796888285198),(1223,247613398103517356855681761286),(1224,3689646074309831180294),(1225,136347294523422),(1226,3416435),(1227,202317388120111),(1228,13208332681418425950255),(1229,36573806387904480635379734),(1230,15772434587),(1231,1058466322848465038),(1232,15772434575),(1233,1441218404903419936),(1234,1585320401255989280),(1235,1040450824827379878),(1236,1058471271926030543),(1238,114363102355626),(1239,1288114707726852118),(1240,6863017556719449718934),(1241,68917073743773313178796185),(1242,1040455773166624934),(1243,11437233557518913028111),(1244,57181517660198),(1245,113813011087535),(1246,1058466323049865370),(1247,2028456387322359838346025126608914),(1248,1089973376687325334),(1249,1585320401322639377),(1250,4206308036808745959447),(1251,972895730905194646),(1252,1013428127551529110),(1253,1094495120404332698),(1254,202317320814640),(1255,3449191),(1256,1040449725315760270),(1257,1058469622188712090),(1258,13960339611),(1259,8412728729038447386839),(1260,34458075460063491642376224),(1261,1585320401054588960),(1262,202317320953873),(1263,118211594494102),(1264,120410617782426),(1265,99517681959056),(1266,1026944424662982860),(1267,17594266632206),(1268,1026944424931451080),(1269,13872496542212252172313),(1270,111829881547431942942285874),(1271,53332421509152),(1272,1914056233065988110),(1273,10552357294983006568462),(1274,1026941125121343645),(1275,1486237360491970635),(1276,123314123386405015691821122),(1277,8929206035155875651785),(1278,10551929453568162258958),(1279,113812742299790),(1280,3984965147614998290464),(1281,1094495120471548054),(1282,1121521666105204940),(1283,1094498968963555482),(1284,1058466322915647686),(1285,1526756559844163590),(1286,6715263390866586460175),(1287,6715398548333900587023),(1288,15052993570294656000066),(1289,93468153200689),(1290,463919145969901590),(1291,56826525286097205461726660409856114694),(1292,133056142303399),(1293,788224504199708838),(1294,6752314571529672417431),(1295,202317119479885),(1296,481935743771099215),(1297,53332421525578),(1298,846816881224395287228716867654),(1299,127007620407462),(1300,1099011915513651410),(1301,14765744338),(1302,109412682498185),(1303,9187568539678377894089),(1304,233653469315120),(1305,136351924559927),(1306,32040223946947669793529928),(1307,1026944424662892697),(1308,91812442529806),(1309,1040449725517127830),(1310,8412728721337906045073),(1311,10552627581334896435214),(1312,202316381290544),(1313,30239925518358),(1314,129758144053347),(1315,1666398390298886194),(1317,119861331804371),(1318,129207784562863),(1319,62871485144761566481203340),(1320,1099011914909311159),(1321,129207783759947),(1322,1657384043413250121),(1323,13960339627),(1324,2029358038484431085582),(1325,1094503917571113162),(1326,65288746528717261354746001),(1327,12322780866295170981919),(1328,14508844000472858901004305),(1329,12765628834750780792858),(1330,936862535235256395),(1331,126455716888743),(1332,842273747646144663),(1333,3547447),(1334,58830382293040),(1335,129207784538314),(1336,120960977658069),(1338,8412701705241055846598),(1339,129207784661167),(1341,12550619187),(1342,12549775387),(1343,15033630753),(1345,8302025743848535433361),(1346,1058469622188753101),(1347,114363102478481),(1348,8523413693780991590574),(1349,66194370657973198062354454),(1350,202317320814639),(1351,1666447868322136114),(1352,67707889363435294220795910),(1353,118207567044679),(1354,1657384043010449455),(1355,13873608934620693921833),(1356,208914994782300),(1357,133603213631642),(1358,8929206035155875692742),(1359,1666456668710273139),(1360,74962366992199753001500882),(1361,9150675058678522634447),(1362,1121523315976364201),(1363,1121529913046130869),(1364,1094504467595583690),(1365,127008023118031),(1366,972895730301067417),(1367,1657453312712507422),(1368,74053606357936752959897740),(1369,127558852821063),(1370,120960977551517),(1371,129207784571087),(1372,1914087023150121030),(1373,133605428519127),(1374,1121523865061097589),(1375,129207382007965),(1376,1630361895557636173),(1377,13577857603715317104687),(1378,123159932805150),(1379,136128068501605072126751667825461470355474),(1380,1008927275360616481),(1381,12550750351),(1382,11437787517865735675935),(1383,1035883994690215951),(1384,12550750365),(1385,15772115101),(1386,1657383493724545103),(1388,1396214294534086694),(1389,15369764897),(1390,123159127916625),(1392,224856839168034),(1393,28723388447),(1394,75264635327071961598066839),(1395,101167350997015),(1396,233653402353738),(1397,129206576603281),(1399,1121529913046376658),(1400,164383699566626),(1403,125908511481958),(1404,8412692696942356586638),(1406,1040450275608436886),(1408,133055739773139),(1409,8486511180284925698087),(1410,128108541427911),(1411,126458401571015),(1413,129207784546474),(1415,113259361722383),(1418,12322888959833724805134),(1421,128657893728352),(1422,1504255607157899278),(1424,9150625516333104226454),(1425,1585320401323024416),(1426,1121530461661241528),(1428,133051376935029),(1429,117112015798416),(1430,133055739805907),(1431,98967590600734),(1432,1040455773099507878),(1433,1094503917571063974),(1434,1094503917638443174),(1435,127004733890631),(1436,121510666354899),(1437,224308023312483),(1438,1035941169831927838),(1439,12322906976431257542726),(1440,119857237205085),(1442,1089950282781990928),(1443,8486321992267675230262),(1444,121510666248348),(1445,123159933321309),(1446,15704367134),(1448,102816149790865),(1449,1026944424327389329),(1450,1117026313418735794),(1451,1657391190574424112),(1452,1657391190574424111),(1453,179776862355490),(1454,136351656935481),(1455,1657391190507315248),(1456,990912328639144093),(1458,119853277749278),(1459,1094503917571219657),(1460,8523233530552564129959),(1461,7896134288640320413774),(1462,8929233021562488823895),(1463,11812593830),(1465,1950150455992967218),(1466,74961924229792541808378024),(1467,129208119345182),(1468,927841585306673206),(1469,927841582420713487),(1471,73450914556265487358607560),(1472,13208386729564038815782),(1473,224308023345251),(1474,1925349),(1475,8929260079450915717270),(1476,1117019716348870822),(1478,14942313113000029519938),(1479,1117025763930816617),(1480,1117021365884239977),(1481,74961665921321318558793817),(1482,1058472370632253582),(1483,8634098664021563957402),(1484,1062225701984066208323351543830),(1485,13651135613328006242354),(1486,13355924648408021327914),(1488,129205167063215),(1490,13651113095330339184727),(1491,8412728729038313152669),(1492,136355684065397),(1493,9150675030637351862389),(1495,8412557571359201657000),(1496,134706416476340),(1497,1089984369185931345),(1498,1116992770998689846),(1500,1693419988130259000),(1501,1099011914909573335),(1502,990912328102273181),(1503,129207314825403),(1504,247615513354622668202083311622),(1506,968374535332282392),(1507,15772434607),(1508,79168125919262),(1509,1117019716348993711),(1510,1040432681274720431),(1511,9150625516330956480680),(1512,133605361377451),(1516,1099011913835569335),(1517,8486430115490425069607),(1518,8265123242997524987979),(1519,963853886832238615),(1520,120957017759892),(1523,1058459723429658766),(1524,1035926881885814886),(1525,896331460222980056011221336171),(1526,9150620988537844391975),(1527,12550791325),(1528,23878056036510077672480790),(1529,11437373169657520111647),(1530,8265069139324829949967),(1533,62870562861605474578579596),(1534,126454038577185),(1535,720662262377971805),(1536,15052993577442286829634),(1537,544988887333396512),(1538,11437526291494759424041),(1539,3320711189536635502598),(1540,129207784399023),(1541,936862535503691847),(1542,990885936803037332),(1543,108202661326189092844003375),(1544,222853085791429195569276534799),(1548,1630397080600928330),(1549,11143175551486863466534),(1550,1002758937318736161087940681743),(1551,6863017558368784269427),(1553,127005875372207),(1555,111612242813070),(1557,824254950418817166),(1558,12618469225971206258775),(1561,1116992772810154000),(1563,8633724794875492786192),(1566,12027736552154121953286),(1568,12550774938),(1569,30226724577590381214236706),(1572,166029410197518),(1574,111225639894958075378270242),(1575,7674566196924947480712),(1579,128656685768782),(1580,1117005969499996217),(1581,65289853400915678606860424),(1582,75263491412736369298186390),(1584,62871558931740610635374734),(1585,126455515504777),(1586,65288783422209257534333078),(1587,936862535504150543),(1588,1026919682966642856),(1589,108203104088588605979025455),(1590,13873068562593491091512),(1591,9150625516330889363624),(1592,113262180294671),(1595,1116994972370608217),(1596,127558852329543),(1597,810742502202146832),(1598,6641548528797816651916),(1599,1058472371437617359),(1602,166029410254886),(1603,1040450275608486038),(1604,129207784521915),(1606,720662262378012765),(1607,1040455771018895529),(1610,2031713),(1611,12550627358),(1613,8486340044054076768371),(1615,5792971277609987088524),(1618,126450683093025),(1619,62871558931738411075223692),(1620,8117382642381584810124),(1621,8671005662968670707854),(1624,203417369329699),(1629,102814739865633),(1634,71032804604059206840533146),(1635,8670996655768945770638),(1638,927825091356794911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563650 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122412c804f1521 0x13340df8534812b 0x64c22188cc8327 0x122434889cf1586) (w 0x25414a820f009a 0x1d4c56282588327 0xebc059819303d7 0xcfc1a084f7160a)) (q (w 0xdc52b8335028e 0xbc12f81a1035a 0x162c00f809903f2 0x12ec2718a6900c6) (w 0x9643488ac28327 0xd044d64257841e 0x2d2a12bc4e304ae 0x99c1b3c0eb01ca))) (q (q (w 0x95e031858b04ae 0x12ac2688acb067d 0x64c12b82f91912 0x64e534801f03fe) (w 0x2b4c06e85950e45 0x95e0d6809904ce 0x177c1db8bb115c9 0xd9c1a0893e876f)) (q (w 0x2521b3c0e513aa 0x15f455887231696 0xedc1a083cf0166 0xdc52b833f1142) (w 0x7e4133802f0052 0x64c25684d90452 0x29a4031825706ce 0x264116801f0b16)))) (q (q (q (w 0x23c422e409583fe 0x295c18980b30752 0x3dc63e80f10342 0x39401e826715a6) (w 0x25408985c7118e 0x7e40ff858b14d2 0xbe4256401f803e 0x249204ac9b513a2)) (q (w 0x6b442a419381d6 0x7e60d485148343 0xd941b087df0525 0x95e0ee85348453) (w 0x21ea1b3c34f0659 0x59459843a98582 0x117605183c6876f 0x2dba27cc3cf160d))) (q (q (w 0xcf20afc14702be 0x1d4a185c33f0616 0xcf2245c82f0916 0x134c27d451580ba) (w 0x7e00f823489a7 0x1d322b3c36d0785 0xf8c23b4681999a 0x21561f18462905f)) (q (w 0x159a00fc01f0461 0x12f40d94567853a 0x22861c380b68367 0x28f2114c3630451) (w 0x45c52c48cd825a 0xa3e144828e91e3 0x1ada12fc25f1439 0x9ec43941198232))))) (q (q (q (q (w 0x21ce1d78a248d6f 0x16c249fc56b1929 0x8fc3a345b18166 0x26ae31f8bf29297) (w 0x232a22fc78908bd 0x155429148cb85b2 0x31ec0258b2e935b 0x108c06e8bfe943b)) (q (w 0xb2c2694a258852 0x10dc476872a8597 0x26e2269c415087a 0x26e6405880f12b6) (w 0x42251ec0990911 0x153a524c02d0062 0x3294405465d8cba 0x1c4c04f879c94b3))) (q (q (w 0x3b401380fa94d3 0x1c2c12387c0804f 0x29ce2fa822481db 0x1d7a53cc1e31191) (w 0x28cc3ca494b9296 0xe961d285689503 0x1d4a548c1e30dc1 0x23fc3734ab197ea)) (q (w 0x191e021864691ff 0xf0a013c02701e9 0x90c13a4acb853a 0x186c30e813915c2) (w 0x2c0421d4ad787f2 0x273c2674adf886e 0x6cc28c4ae5809a 0xbdc4fa41b38a26)))) (q (q (q (w 0x1e94057875893eb 0x2bce1b683c495db 0x224a57ac043065d 0x6ac50d4afb85f6) (w 0x2d5c46a86409437 0x118c1a38c0091ab 0x91c3af434788ee 0x25344b74aff8e06)) (q (w 0x127455c856c9603 0x1e9c4d188289573 0x15b4471832e9347 0x2c26170832a960b) (w 0x2c3614e849f0c81 0x83606c820d01a9 0x190a4aec5a712b9 0x46c3734b118942))) (q (q (w 0x2c5e08d86f09627 0x1f5c3ec89750fc9 0x1d0432a873a9633 0x1d7c59e865a963f) (w 0x154c4ae88b48cb7 0x22d602982e10aa2 0x1ffa4aec1dd0a65 0x201440087e9161a)) (q (w 0x22fc53e89688fd3 0xfa43814a7d86ea 0x272c0234b0d8ebe 0xbfc1828502964f) (w 0x5ec0b884ca85ff 0xb1445285349687 0x10041ea42c58586 0x127c3dd48a58706)))))) (q (q (q (q (q (w 0x2d1c3d34b4b8f7a 0x19dc44d8292968f 0x14044e78c0e8cef 0x2604197848d009a) (w 0x178c0cc448d853a 0x226e06e89e68a03 0x146628988ad0a31 0x1ba2456cb130e8d)) (q (w 0x173a589c11b17de 0x83c34886b104e2 0xaac4a0427189ca 0x2cd25b1c8fd169f) (w 0x16840e386fb0292 0x128c5b185ab161e 0x138c278859f0ce2 0x1ac447c86890b9e))) (q (q (w 0x20c4107856d0d22 0x9c437c8b1300c6 0x1b8c37f8c3310a2 0x116408d86f50dee) (w 0x65c4638453162e 0xd7424d42718a6e 0xbe44dd4b138826 0x1aa25b8c2af16c7)) (q (w 0xa4a2bdc4d70af6 0x221246bc8d716ce 0xd044f748858886 0x2df601e80f696cf) (w 0x1bf45c5c04910e9 0x2e2a5cfc7d30eba 0xe6c06a4b8b83b6 0x2eb62e382589747)))) (q (q (q (w 0x1fec40c8ba50fd9 0xf0a258c4b70962 0x2e6c37f47ed87c6 0x146c4ae4b9b8de2) (w 0x2c5e58b8750974b 0x208c4158b5f104d 0x1d444f6875a9047 0x182c5cc49ed8eb2)) (q (w 0x63c5d74b5f8aa6 0x2e6625d8235046e 0x1d7a5d8c8311209 0x99a5dbc721022e) (w 0x24142d38aff135e 0x2e924d7c1dd0aa6 0x2e2c2a34ba58d22 0x2e8e1d08ba29787))) (q (q (w 0x7b2360c2f90d81 0x219c39741ed80be 0x41403185530c6a 0xd041b08723028e) (w 0x65c52e8761052a 0x44c05980d7049a 0x1ce421685c7080e 0x27a459683d481af)) (q (w 0x35c39c849b0166 0x171c089842d080e 0x2974543804694bb 0x1ce40cb89e90a4e) (w 0x35c05983d50936 0x171c089842d080e 0x149c16680968a4f 0x101c24d83d5073a))))) (q (q (q (q (w 0x44c06b80b30ec2 0xe206bc42d0b8e 0x2754176803f14ae 0x23342e3403f80b6) (w 0x149e39c8197085a 0x1cec0a4829d129d 0x1caa52ecbcd0462 0x51c1268a5d175e)) (q (w 0x220c02c81051856 0x149c081872f0ada 0x65c216873901ae 0x35e2e3858b0e82) (w 0x18a52ec5630e79 0x162c2e34a878db6 0x174624f85d0965b 0x1caa5d7c6690e79))) (q (q (w 0x275452b8bd384ce 0xdc5e94bd58682 0x259c3954bd3806a 0x19a40ea81dd00c6) (w 0x10dc5a0496797aa 0x2cb65968259087a 0x146c326895d1081 0xcc016851717ce)) (q (w 0x1cf41078691165a 0x162c39a8bd312ce 0xd2c12c496797aa 0x7540ee8840965b) (w 0x2f5e075872a97ab 0x1cd421e8b41086e 0xd2c5d68bd30b16 0x162c39a89670e5e)))) (q (q (q (w 0x2d060f1890492cf 0x4425d6c03704cd 0x325c02981c715ce 0x4f44f14ae781ba) (w 0x145c1078ba493c7 0x1cf40d68267006a 0x1cf60ee872b0cd2 0x23260ee88c90c15)) (q (w 0x8e40ae8ae71151 0x16a410a84ed10b6 0x83c35885471146 0x13c412285ce9153) (w 0x22a41c98a110b3e 0x25a410786910d62 0x1cdc35f873f1652 0x259c3a0872d0e4a))) (q (q (w 0x1cac49581f103ba 0x2444391473d8e7a 0x142c2a38a6b180a 0x1d0439687250e6e) (w 0x2d7449581f112ce 0x259c395873d0e52 0x74c5b985468e7b 0x24ac13381f1005a)) (q (w 0x1ca43a0872b034e 0x22a639e872712ce 0x1cc2488c0b31245 0x165458f8b87076a) (w 0x2ca406b894912d2 0xb412f81f10e7e 0x1afc39180dd01d6 0x1cac0d386db1256))))))) (q (q (q (q (q (q (w 0x1d0439e87271152 0xcd206bc32112ce 0x65c5e1425f97ae 0x16c03186df0e46) (w 0x1cb4392873700be 0x97c391c0d70e5e 0x97e06b872f0e72 0x135424e88d50e75)) (q (w 0x17645268bd50a36 0x259c3a081ab0d82 0x135614a80d70e5e 0x259c3a081dd0f1d) (w 0x7741c88c4c8bb3 0x83c39a869111fa 0x1cec4e88731110a 0x1cb439287390bb2))) (q (q (w 0xcec1a089670e82 0x13540f18bae8bb3 0x221439a83610dbe 0xd044b387410e62) (w 0xcfc2ec87270676 0x1cbc12f87330e46 0x139452e44d581ae 0x1354157873b036e)) (q (w 0xcfc1a085d90e4e 0x97c39987230676 0x35c39789670e82 0x10c42640d797a6) (w 0x63c5c4425f852a 0x64427e44d589b2 0x260419642d785ae 0x137c27186cc8bb3)))) (q (q (q (w 0x9d44d589fc8d83 0x1b7e30788a314d6 0x156c29183970b0d 0x83c361859f0c3a) (w 0x83c348853109de 0x9142b881748a47 0xc2e185829282eb 0x15c632f89350651)) (q (w 0xc2a2c3cca90401 0xe0c185c2af15ee 0x19742be47238cf2 0x19bc2ac8b108cbb) (w 0x1c96170859b0da6 0x4cc09b8b9d0ee9 0x1cb644784788e4f 0x2762398c11b1681))) (q (q (w 0x13643d48149047e 0x138c5c787910cb2 0x1ddc334856303ba 0x20ac27f84ad1032) (w 0x156c50887e48e67 0x1e4437e854517d6 0x7740f1852d15c2 0x20643e9877703aa)) (q (w 0x1ea239ac3410a3a 0x1cd4411814f1796 0x13fc25680530f22 0x20ac2b6868912d6) (w 0x128a39bc1b90b16 0x166c337873516ae 0x43424480df002a 0x162c4158737065e))))) (q (q (q (q (w 0x6e428e87d30eee 0x25ac2a986350b4e 0x15b434485a105c2 0x11141b78a208e6f) (w 0x1cde39b875c86df 0x6a413380e50e7d 0x77c49689c28e7b 0x16b62c985ac8e83)) (q (w 0x15b424486890e21 0x48c4b187908e23 0x2b5a3bac71f048e 0xfcc426c605060e) (w 0x11cc10783ed16da 0x20643e9877703ba 0x1c7c091847d0f22 0x64c3f247758eea))) (q (q (w 0x25ac21e8585152a 0x1dd43df87910ada 0x1dd611e89628327 0x221640181230da9) (w 0x1ddc0ee820f1099 0x48c3c888190fa6 0x2db41fa83f307da 0x64c38f847d110a)) (q (w 0x75c12189048247 0x218c184806c8327 0x16e412c860b018a 0x484372406d8aa6) (w 0x90e2c5882a818b 0x48c407871f048e 0x1e4438f861f12c6 0xc260ee87908247)))) (q (q (q (w 0x21d402988cd0fc9 0x1ddc184875d173e 0x1e4440d88190fa6 0xc260dc85470246) (w 0xfb609380e916f9 0x1dc077c0ef01b5 0x11cc44e801d07b6 0xfb421e84550bfe)) (q (w 0x48c40d873f024e 0x10c4b18239101e 0x151c43a80530fca 0xc240dc81dd0fa6) (w 0x1efc3c888190eee 0x1654043842887db 0x22542d88c9487eb 0x29405387a90fea))) (q (q (w 0x206c06f85950132 0x48c18481b9101e 0xe6454c41239006 0x306c15f89f915ae) (w 0x9144d2844302b2 0x154c470813902e2 0x154448b856d11f2 0x203c10783070c0a)) (q (w 0x13c2ce880312c6 0xfb409188f70bc6 0x21d402180530fca 0x6e40ee87d30a8e) (w 0x1ddc3c888190612 0x18c406f83f48247 0x21e419541598aa6 0x10ec21a82d9087a)))))) (q (q (q (q (q (w 0x197c4a284308613 0x43446e85c505b2 0x2f0a184c30901ba 0x6e440c87d30eee) (w 0x48e3c881230dfa 0x1d721f6c2d90ca5 0x6e42ca41238246 0xfd63ae80dd0132)) (q (w 0x1bf43f288530eb9 0x48c0d38b510a7e 0x8b411287a88a7f 0x9840a4809903e2) (w 0x1d74244804303a6 0x69c04c854714d6 0xfd60dc83f50246 0x11722d8c2410445))) (q (q (w 0x29c4bf43e987d2 0x81c489445d86ee 0x187e01b833e840f 0x194e1618ae11801) (w 0x20643bb81790271 0x83c3488a4082f3 0x9643e98b8d02f2 0x14ba0bcc8190372)) (q (w 0x1a440bc87918b0a 0x5e60dc8259041e 0x1a440bc82c30f21 0x6e412c860b041e) (w 0x1e4649f882a82f3 0xa0c28e873d104d 0x48c40c87d3060e 0x6e410787bf0d86)))) (q (q (q (w 0x15ac0bc847f057e 0x3064413447f8f22 0x3a416c898704ce 0x200c21e8585177a) (w 0x1efc23f86d508e6 0x15b434481230e7e 0x145437e447f8372 0x48c1a583550fca)) (q (w 0x30243df45158682 0x28640ca8507104e 0xcec0e881cf05b2 0x14543f286fd00ba) (w 0x7541a583550a56 0x15b4344812308fe 0x1c7a0bcc1790682 0x8fc12387a91222))) (q (q (w 0x9220e7c2390246 0xd24440435986b2 0x19a428e8691039e 0x1ddc413820f120a) (w 0x1f9439e84c10372 0x1fd43df81d50246 0x101422684de839f 0xabc44a8c870396)) (q (w 0x206c3df83f5039e 0x1fd40918179101e 0x6a450c81cc8397 0x1cfa0e6c3d71812) (w 0x5e4407881b07de 0x162c40741cf8fea 0x4ac24d444d82f2 0x2a8c39983411766))))) (q (q (q (q (w 0x6e427f84ad089a 0x73c3fa8179101e 0xfd40e6444d8e7e 0x113441387bf0246) (w 0x257a0e6c1cb0fea 0x100c0748b6113a6 0x1cdc3f2444d880a 0x12b44138aa30e66)) (q (w 0x1fd40e684050372 0x200c5d08179101e 0x73c0e58123089a 0x206c3fa81cd13ca) (w 0x1efc39f8179101e 0x48c39e87be8397 0x8fc4db814e839b 0x6e43d48a3f015e))) (q (q (w 0x151c53588a30396 0x19640cd8b98839f 0x2bc29f419b82ca 0x151c451819b0f52) (w 0x48c0dc87bf07ea 0x1d740e684ad0396 0x72e0e782428337 0x209c1078691115d)) (q (w 0x1964271819b03aa 0x72c09181cd095a 0x66e0bc880f0eba 0x203c0dc858b0e65) (w 0x209c411873502f2 0x162c41587bf1812 0x12ac0bc880f0246 0x15b4344820f0d22)))) (q (q (q (w 0x155c32a41238336 0x222a0cdc72102f3 0x13940cd81231572 0x23d414a83cb0e36) (w 0x27941ed82eb0492 0x101439083fd0e32 0xbb4387419b8e1e 0x1e220dcc71913ca)) (q (w 0x13e44a78149046a 0x1c6c2028721052a 0x6e431983370472 0x23f41ed856d1106) (w 0x1c6c1fe87190e1e 0x21aa0dcc4050e42 0x15b434486a9093a 0xb64157871d080a))) (q (q (w 0xff447e81b911ea 0x23f40cd87190e1e 0x66e1fe87190e1e 0x5e639081790245) (w 0x1c2c45583cd17b1 0x18cc2aa82390f12 0x1c6c1ed81790caa 0xfea0bcc4050e42)) (q (w 0x1e342cb83730bae 0x111443f41b98aae 0x1c3438281b90192 0x5ec02686a30e2e) (w 0x127435441b989de 0x2a141b683cb0a76 0x1a8c2b981b90e26 0x13b4107804d0d62)))))))) (q (q (q (q (q (q (q (w 0xbf41ed81230aae 0x130427f871913ca 0x6e6202872102f2 0x6e42e583cb1541) (w 0xff420184050e32 0x238c59f41b982f2 0xd3c339856d052a 0x72c34486a48397)) (q (w 0x2bd452741cb8ada 0x168424e857b052a 0x15b417088e30d12 0x72c36e41cd8082) (w 0x27942018701039a 0x12540cd84050e32 0x66e0dc871d092e 0x1c2c5b083870899))) (q (q (w 0x1c4c247871913ca 0x5e60bc80d70336 0x11c4e486bf0169 0x1c2c38c845310a2) (w 0x127c2d0419b8e02 0x4e43c9837a8373 0x14c0e3814d02aa 0x1c74604870703ba)) (q (w 0x18c42d486870372 0x1c3c2a985470aa2 0xfbc4fd871b0956 0x1c4c15b819b0246) (w 0x1c14380845310a2 0x5e438c87170e1a 0x55621e870b0e06 0x7540ee8b5100c5)))) (q (q (q (w 0x1c020cdc70b0cd2 0x72e24d81b98256 0x1c1410786911899 0x7361c887210e1a) (w 0x7540ee824b00c5 0x6e424d8b53039a 0x5e438c819b0e3a 0x72a0cdc58b02aa)) (q (w 0x5e40aa819b0682 0x13945e5871a82ab 0x155c5c5854500c6 0x1c1409184ad0a8e) (w 0x53c38487170e1a 0x147408d872103c6 0x1c2456986bf0e3a 0x1c840f1811b029e))) (q (q (w 0x162c0aa86dd0e02 0x48a0aac7030e16 0xed421241799666 0x2242a0419b8902) (w 0x10fc22089208373 0x115450280ce8397 0x12c3cc41cd88ae 0x12c3f341cf8dce)) (q (w 0x12424542438dfe 0x1e7c58186f3015e 0xbae04f81548493 0xa54532437b863a) (w 0xfd61eb81028797 0xcba175c2eb17bd 0x46c3af43fb85c2 0x2a44482443f8dfe))))) (q (q (q (q (w 0x63c06d44419296 0x1b320c7c2d709fa 0x13bc1a4853504e6 0x9ce1f3820f0d22) (w 0x1be21a4c05313cd 0x45c36e444d8236 0x46c38144558dc2 0x2632090c4550242)) (q (w 0x115609981350262 0x190a23fc0530bb1 0x122e1ba84818aae 0x125e22385210cc5) (w 0x1eea22ec0df08b9 0x227c19544f98c82 0xbdc2ff84328a2b 0x19b436584308867))) (q (q (w 0x23cc350452b85ee 0x48a295c52b13d2 0xe1c091453f9262 0x7ee0fd8122870f) (w 0x48a2b0c5610245 0x152c091454d8a9a 0x153e2a781228a97 0x1592253c4a70245)) (q (w 0x14dc25645658a6e 0x15262a48122895b 0x80a2a1c5430245 0x14dc1c642038a6e) (w 0xe0e1c18122871b 0xe2a1c2c3850245 0x14dc1c7438b8a6e 0x7fe0ff8122871f)))) (q (q (q (w 0x48a2afc55f0245 0x14dc255457b9396 0x168650381228957 0x48a2ecc88b0245) (w 0x14dc54e466d9542 0x1a9642b81228d43 0x48a354c8b70245 0x2aa409146cb91be)) (q (w 0x1bf641681228de7 0x48a142c2850245 0x23409145cb8b96 0x1c0629b8a2e811b) (w 0x48a383c8c50245 0x14dc4e0471f9132 0x1cce52d81228e43 0x2d120fec1fd0245))) (q (q (w 0x2d5409147358a6e 0x1cf65bf81228e6f 0x2ea239fcbbb0245 0x14dc5d5475d8a6e) (w 0x1e4652881228eef 0x48a3d4c83b0245 0x280c09147bf97a2 0x1f9648681228fa7)) (q (w 0x48a3facaa70245 0x1e2c091468d8d1a 0x200e4aa81228f17 0x48a407c5371545) (w 0x14dc32b48199452 0xef629b83bc8caf 0xda240dc537170d 0x14dc10243698a6e)))))) (q (q (q (q (q (w 0x11e0238122840b 0x48a030c0610245 0x1afc09148239126 0x33e06781228d7f) (w 0xe9a1adc35b0245 0x14dc43443a78a6e 0x82e29b820a904f 0x48a415cb350245)) (q (w 0x14dc4dc482d9536 0x213645081229077 0x48a04ac5370129 0x2bbc09148579252) (w 0x21e629b8ade90d3 0x48a440cafb0245 0x14dc58c4885964e 0x223e55d81229117))) (q (q (w 0x12c2449c8d70245 0x197409144b18a6e 0x1c8e39181228cbb 0x48a44cc8a50245) (w 0x14dc5af427184e2 0xfbe29b83ee913f 0x48a29bc9650245 0x20c446d4123839a)) (q (w 0x20c60488be0839b 0x51a450c5570ae9 0x24120f2c1e703ca 0xcc60641e78f12) (w 0x22a62728b80914b 0xea629983a90a61 0x1faa455c0431311 0x1e043d747eb86a6)))) (q (q (q (w 0x1e043cc48af8f6a 0x23164d6854e916f 0x16440fa85d30be5 0x1a8c3b187a10782) (w 0x1ac42b9817b009a 0xf6c2768557041e 0x2d843ca41f5814e 0x40c43983c306da)) (q (w 0xf141b8887e8783 0xbf41e082bd03ea 0x104c51b810310a2 0x1e5c3b187a1080e) (w 0x21c43a387290f46 0x1ac42b9817b0aa6 0xf6c2768557041e 0xf6c2b584ed0f12))) (q (q (w 0x7d42c587aa83eb 0x1c2408b874683eb 0xf0632f848486e3 0xc6c51b80ef0935) (w 0x44c3d180770082 0x125462d40ef8e52 0x1e8c077831b16a6 0x1e52077c7290226)) (q (w 0x3bc017802d04ce 0x44c22d80fa81df 0x3bc069831b0e52 0x116e51b831a81a7) (w 0x116a069c7a301a6 0x1ca43d180d30082 0x116e5a9849a81a7 0x3ea24ac03d0e51))))) (q (q (q (q (w 0xc6c394811308b2 0x174e07780cb092a 0x32c394802d193d 0xc6a065c0ef092a) (w 0x174c065807716a6 0x32e24a81130f46 0x2d4c12d818700fd 0x3bc3d1831b0b16)) (q (w 0x354048820d092a 0x1ca406981130196 0x244068845a8197 0x26ca068c01d10a2) (w 0x74428804100de 0x1e8c42880d101f6 0x32c00e87290226 0xc7a037c8ad0636))) (q (q (w 0xdb42a540cb89c6 0x1be037837081a3 0x34e04c8c870639 0x1e9a06acbc30ef5) (w 0x151428d851d11de 0x162c3d58bb509ca 0x1502077c7a50956 0x1e4c33784a1000e)) (q (w 0xcac04180150842 0x214c35d83671612 0x1e5c3b186e7039e 0x18d42d3879900de) (w 0x3ee02686a30aa6 0x5421080070b21 0x434196832b0106 0x1bc3cb87630912)))) (q (q (q (w 0x154c31a85a70f3a 0x1e5200ac04d0d46 0x1e9c0cf8525125e 0xfd20cfc2d905c2) (w 0x67c19488d9052a 0x67e0218099020e 0x1dec0cf8bc10b29 0x2a5c00a8b7b00a2)) (q (w 0x162c1b187ab176a 0x1d8c3d0834101f6 0x7d43a3806f0f2e 0x1e743cc80ef0982) (w 0x18d410786b10d22 0x1e5200ac5530c62 0x2ed4081819f94fa 0x162c24d843d07de))) (q (q (w 0x3bc0fa87a30256 0xd3c07d420d8f3a 0x83207dc7990dce 0x1d1c3ce80fb002a) (w 0x29e200ac0ef0982 0x1b9c3d584ed069e 0x4a4095858b0f12 0x1e640fa806f0936)) (q (w 0xcaa07dc01508a6 0x1b9c0e786bb1182 0x114c3cc874700de 0x2d820e7c6350b4e) (w 0x13b43ca897b0702 0x12b2106c7ab0f12 0x63c5388651157e 0x2d4c1b2820d0122))))))) (q (q (q (q (q (q (w 0x154c0e7812b0b16 0x114c07781f50f46 0x5607d8341002a 0x162c0f1883103cd) (w 0x1b9c47e806f0932 0x541ae885106c2 0x67c3ce40fb8f46 0x4a4589843d08a6)) (q (w 0xcf4021848901a6 0x40c3a3806f0556 0x2ed407781f51556 0x34e00a80fb0b16) (w 0x4a4384878913d5 0x1ac406988510936 0x40c2c587ab041e 0x1e8c00a80fb1556))) (q (q (w 0x11a00ac0ef03ea 0x30244b640d388a6 0x3ee2538c0881df 0x3540c7cbef0f29) (w 0x1bc3cb87630f42 0x23345bd40d58e8e 0x1dec0ee88750cc2 0x83c2a38605031e)) (q (w 0x1e8c3cb87630f42 0x1b9c2c5874700de 0x15bc14140d581aa 0x964331847306a6) (w 0x310a0c7c20f0d86 0x14cc0cfc2c102f6 0x24141838531031e 0x1a2a0c7c20f0d22)))) (q (q (q (w 0x2fcc3a441cf8092 0x88423d821e841b 0x1eac22f879e84b7 0xf6c42c8a0513ca) (w 0x1e8c39f855500de 0x10d421e89e10952 0x15c423c431b870e 0x17621a7c06f0696)) (q (w 0x1e641a7879f0b16 0xc6c37e808d052a 0x2784149843d05b2 0xe1c2d084350af6) (w 0x33c5df87a30952 0x1c1c1c389e1140a 0x3ac383431b8f46 0x1aa418d85d8869f))) (q (q (w 0x10d218dc34f070e 0xe1c383831b01d6 0x223c2ff87288637 0x1bc12a434f8f46) (w 0x10244eb879f087a 0x1e8c447834f0816 0x1f9404c89f284ab 0x11dc33588a3085e)) (q (w 0x1bc3d189d70f3e 0x10c447843d07b6 0x3740868746869f 0xb24021834f0af6) (w 0x11dc33588a30d6a 0x1bc3d189d70f3e 0x954447843d07b6 0xd04236874684ab))))) (q (q (q (q (w 0x1e7c4de80dd13aa 0x23433c89e90952 0xc6c1c387a300de 0x1f4c04c888f087a) (w 0x1bc596408d84aa 0x2343cc888f087a 0x35606a8728811b 0x23604682558f3e)) (q (w 0x1ca422b8bbd0f29 0xe6c21942c985d2 0xc6e39487a30526 0x1e9c5a382e30a05) (w 0x1df449086270a3a 0x1e643cb87a1056e 0x19dc18d84ad0f4e 0x1a1c30583030f32))) (q (q (w 0x11cc22487a30aa2 0x7d43cf86d50f3a 0x182c1a5806f07b6 0x7d43cf83db00de) (w 0xc6e160894685c7 0x2ed4276819f0ae5 0xf6c3cb87630f42 0xd3e3d581f50f3e)) (q (w 0x11ca1b1c3750c0d 0xf6c037860b069e 0x13442781f50f3e 0xb2445b42e385c6) (w 0x1bc36a879d05c6 0x7d60fa879f07b6 0x99407a82090405 0x82636a879e8407)))) (q (q (q (w 0xa2a164cb370a81 0x2dac3ed428b8972 0xd3e04c80c685c7 0x205c1b8c49f0915) (w 0x12fc3c884bd03f2 0x130c2bc43f58972 0x7c411a85410472 0x264237890902d2)) (q (w 0x1e441ba881f1602 0x213c48f84b9097e 0x2fa402686a31206 0x10260a2813f0286) (w 0x20fc0e2805306ad 0x185c2f286390332 0x2d5c3c783050c3a 0xdc423e87cd095e))) (q (q (w 0x77420483df07ce 0x25ac47c83f500c6 0x12fc25c87910ada 0x162c40f8b2f0ffa) (w 0x5140a1891f17d2 0x8d2182c7b9027e 0xf54203816904ba 0x26ba0b4c13f028a)) (q (w 0x2cc38c81ad022e 0x18c1c681690132 0x2cbc25e829103f2 0x51409f81430b16) (w 0x12fc3dc8791060a 0x91c38c41698972 0x1a841ed84070af2 0x205c24f8641052a)))))) (q (q (q (q (q (w 0x207c14884e502d2 0x273c42783050b16 0x12fc3dc8791009a 0x4fc0a18be90972) (w 0x46c5e14169828a 0x1f343b884af0dee 0x219c0a48c7884bb 0x9741148053038e)) (q (w 0x18c0ee82910682 0x8a625c84bb0cb2 0x14c0e3814909b1 0x28b212ec4bb0972) (w 0x7a45fd8079025a 0x31ec0158143027e 0x71c02180490676 0x1f7c26c84d70292))) (q (q (w 0x23e4471822904ba 0x196403181dd0ada 0x12ec25c8b2f02d2 0x5a60a18145027e) (w 0x2fcc11c857d119d 0x13431185a307b6 0x51409f84bb097e 0x191448f87a30286)) (q (w 0x5a40a18145027e 0x12e425d84d90292 0x298c21e849a83d3 0xb54083812d080e) (w 0xd042d189390446 0x205c59f804d0aa2 0x5140a18a1d0ffa 0x2e144c087a3027e)))) (q (q (q (w 0x1f7c145858b119e 0x50c0a2813f03d2 0x12ec0b484d90292 0x12ec25c8ab30972) (w 0x2643b082d483d3 0x4fc2c588cf0446 0x8a63d18143028a 0x4fc0a2858b119d)) (q (w 0xfec3ef425d8286 0x1ff440a8af703d2 0x7a45c2881683d3 0x15b44e788e3129e) (w 0x1fbc1148295009a 0x207c12e895917e6 0x7a60b487a30b16 0x2fa4263875d0ae9))) (q (q (w 0xdd41e4829509ba 0x50c09f84b9028a 0x213c0a4881f0976 0x12fc25c82851206) (w 0x247c05787fd0522 0x13409f81450286 0x5a43d1858b04ba 0x192c1fb422983d2)) (q (w 0x205c2758783057e 0x80428581f9013e 0x1d741cc885703e2 0x54c2728bb900c6) (w 0x51426c8be90c66 0x12ec0a1813f0972 0x11f43e68771097a 0x13442783af0292))))) (q (q (q (q (w 0x1e8c40f856d12d6 0x9742c581e90452 0x25a20b4c75702d2 0x2d84132836d03e2) (w 0x1ddc39c845301d2 0x50c0a2813f0f72 0x5a425f873f0b16 0x29ec28541e98972)) (q (w 0x1ce40748b2f015e 0x5a410a825d0f72 0x5140a181e9123e 0xa441c54229827e) (w 0xa162298b6084bb 0x12e43c8825d0e72 0x1e8c0f48169097e 0x1e120b4c7b90452))) (q (q (w 0x2b6a0f4c23f07c6 0x2954600422982d2 0x1dc4257851d15c2 0x9760b488090f9a) (w 0x1e04591865315a9 0x1f343b884af14da 0x83c34881691012 0x14c40bd859e8517)) (q (w 0x12bc12e8c01120a 0x1a4452a87cd0ee2 0x5a4404851d041e 0xe641a88ad682f7) (w 0x5ec35e847308f2 0xa2c3ef8af714aa 0x1f343b884af0a3a 0x2b8c4708229075e)))) (q (q (q (w 0x50c0a2813f165e 0x1a4430281691012 0x12e40fc8817041e 0x16342b587b9097a) (w 0x24fc40f417b82d2 0x12fc23983db0afa 0x8e40b488090976 0x5ec031822912c6)) (q (w 0x25740cf853083f3 0x1f343b884af0b0a 0x258c0ee81691012 0x18c10786910452) (w 0x2b320bdc1f902f6 0x63c42b87a304da 0x2cbc5b0838b0f22 0x151c53585850452))) (q (q (w 0x10f422187fd0e72 0x12bc14884bf0972 0x5a440487cd0ee2 0x50c0bd891f0f72) (w 0x24da0c7c13f028a 0x2e4c1ee857d0fd6 0x12fc239825907b6 0x1f343b884bb095e)) (q (w 0x5ec48f81691012 0x63c09f81450286 0x73a09fc16915b6 0x16c463414383be) (w 0x21f42cf806c828b 0x1d2c3aa80c50326 0x1b8409281db0e86 0x1b602f8063178a))))))))) (q (q (q (q (q (q (q (q (w 0x23e40e3814d1235 0x2dc05d856d0dca 0x10c3ac893f00da 0x76c3a18755042a) (w 0x1b84092805f00c6 0xa940b88b5a80db 0xf240e383e1002e 0x1b9448188f9078a)) (q (w 0x4940ed804d0ada 0x1b843a1875506da 0x10c04c874f0982 0x5243a0401780c6) (w 0x331421b8a27087a 0xb402189730d42 0x1b84157812508fa 0xf34031803111ea))) (q (q (w 0x17c0368321002e 0x138c2f740bb827e 0x3164da86450292 0xd0406280bb0959) (w 0x1b400b803111ea 0x17c03186e103b6 0x1d2200bc0430642 0xe3a00bc0170d7e)) (q (w 0x1d24036c6bf040a 0x3164a683c48177 0x2a44482858b15fd 0xf444a083610242) (w 0x1d6a0a6c0bb0166 0xcfc17c81698cd2 0x5c41a0886482e3 0x21f40b8417b80b6)))) (q (q (q (w 0x1d4c1e8817b002e 0x26ea00bc0bb029a 0x77402d8063184e 0xf4400b81d51522) (w 0x227443240178176 0xce20a6c13f0177 0x14ca0b8c05b113a 0x29fc487417b8682)) (q (w 0x4fc059809911fa 0x5a0c7c017066e 0x65a0cfc043147a 0x67c0e7c11301e6) (w 0xe84357802d004a 0x12220c7c18f073a 0x63c19f419f8092 0x142402786d0831f))) (q (q (w 0x127c244819302b2 0x1bc437486fb0d7e 0x1b7437c82f705f2 0x67c16c86f50dd6) (w 0x254513872283f3 0x76c53042058982 0x76c13586e883b7 0xd41028149045a)) (q (w 0xcf409081f9006e 0x5c1e680b3031e 0xe8447e41db8132 0x10f451280f9025e) (w 0x4fc1b684230e56 0xac13087b30856 0xd40e9822d067a 0x76c03182f7006e))))) (q (q (q (q (w 0xc40c782d90166 0x29fc4b14031831e 0xcf40e9836100c6 0x16c11582390166) (w 0x76e0c780370062 0x32542be84e304ad 0x1a44351854112b6 0x18c0f8820f009a)) (q (w 0xdb40e982050462 0xe7c1c18341079a 0x202c272883a83f3 0x13ec2be8c951022) (w 0x110c3da42298292 0x1a4447587b30846 0x18c271826b04ae 0x8b411489490c8a))) (q (q (w 0xd041e6836d03f2 0xd7c1c184ad073e 0xb6419e8361113a 0xbdc018805b03b6) (w 0x63c01a803705f2 0x18042444031827e 0x76e22988c2831f 0x231c19c835f0211)) (q (w 0x149c07381db028a 0x3ca084c13f05ee 0x514463803d13fe 0x73a0fcc0d70226) (w 0x3ca0e7c02d004a 0xcfa114c02b006a 0x7e424d8361039e 0xe8408980d70452)))) (q (q (q (w 0x4245258b390712 0x4a609482288213 0xac01a80f90e55 0x1b41c483a11672) (w 0x222436440f98062 0x3ca0fcc9bb00c6 0x7e4093803d1266 0x8ae487833e83f3)) (q (w 0x1b407c81f90e55 0x26459c83890742 0x5c01880b70212 0x3e609f817080db) (w 0x5c08480990455 0x5e03682f70062 0x40c14a836d12a5 0x5e00b83d10132))) (q (q (w 0x2a0a018c12710c1 0xf24081406d86c2 0x77402488fe8213 0x31ac37d417186c2) (w 0x2e20fcc6e70df2 0xf4405d422b802e 0x2ee09f822b0706 0x5140878a310b91)) (q (w 0x13942f742578086 0x1d1c3ac875f02a6 0x146c0ee804304ae 0xcdc28b80630682) (w 0x95e17c805f005e 0x9765b884a712c1 0x95a130c5cd0a99 0x8ac1e8825d0132)))))) (q (q (q (q (q (w 0x13140f54257802e 0x2c9411c88c703ba 0x145c2a183150526 0xbc17c89a10682) (w 0x10c1c180631282 0x26412b805f027e 0x20e411580bb07a2 0x1eca05dc22b07a2)) (q (w 0x63a0f5c2590886 0xcda12bc6a112e6 0x1d4c3a882f916ce 0x2ec04c88c704ae) (w 0x241c11583cd07a2 0x25c205dc22b07a2 0x145c51381670276 0x2d8c0178a490956))) (q (q (w 0x28244cf82f51352 0x5c05d8387027e 0x19a205dc22b07a2 0x1d6c3a9887d1792) (w 0x190c55e86fe82cf 0x7e424f88a909c6 0x1344e781430df6 0x54c47d81f982a6)) (q (w 0x67a12bc54714d6 0x47637c880b023a 0x95c0378a0f0911 0x18c5448167023a) (w 0xdb404c80f91376 0xe041e883cd002e 0x2ec1158387095a 0xb6419f411d85ee)))) (q (q (q (w 0xdb45b2842302cf 0x18c43a8875307a2 0x67e115811d0aa6 0x16c0318bc90d15) (w 0x1d640cf804300be 0x72a0cfc0170e8e 0x108c1128089036a 0x151c3188a6b0852)) (q (w 0x52416c82b70aa6 0xdb410289d10616 0x1d443a9874b0eaa 0x18a0dac3830982) (w 0x32c26f42059472 0x17c0318bc9040a 0xe0c44e81b50086 0x5c3a3811d0132))) (q (q (w 0xf441e686c70682 0x32e09f822b033e 0x138c1a085630eb5 0x1b1c06584ad09ae) (w 0x2ec11583d1033e 0x1b6c544816c8197 0xcfc01a80310e56 0x2d44a0897300b6)) (q (w 0xe8405d84ad002e 0xf341e886a1073a 0x74a01ac11d0456 0x1caa05dc05f0c3e) (w 0xcfa0b6c6c90062 0x1cac0798229004a 0x27fa0b6c16d0226 0x169c0b6819f805a))))) (q (q (q (q (w 0x2d405d80630aa6 0xe741d080cb0132 0x4741e683d10d42 0xd600b822b006a) (w 0xcfc2ca80dd1759 0xd456484890086 0x26435083a1073a 0x8ac08e83d1079a)) (q (w 0x1a9c53940358196 0x283c024804f0dd6 0x122453581ed00c6 0x9aa05dc5470b2a) (w 0xb44322816d8a92 0x130419f8723006e 0x5b454441b58d8e 0x67c0da805f005e))) (q (q (w 0xf3404c814d0176 0xf4401a83830196 0x63a05dc0170456 0x7ac3da414d8132) (w 0x47405d814d0682 0x2ee11583d10196 0xbb40158ca70525 0x4fc44e805b01f2)) (q (w 0x2d405d8113118e 0xd41c183d1002e 0x5c424440358456 0x2ee1b080630882) (w 0xcfa065c94b12c5 0x2ec0e781970252 0xd8447e84910742 0xf4404c858b1282)))) (q (q (q (w 0x5c05a80350456 0x203c0b540bb827e 0x23f41c184ad0b16 0x17c4dd833d006e) (w 0xf4401a80bb16c6 0x5e09f80170456 0x26414a83d10211 0x100444b403586da)) (q (w 0x1f0205dc13f079e 0x4fc1494109929e 0x4a609f8858823b 0x27920a6c13f11f9) (w 0x4fc339416d827e 0x63e09f889682e3 0x19b20cfc13f146d 0x4fc0a341b5827e))) (q (q (w 0x81609f8a04828f 0x172a114c13f0d69 0x4fc53a422b827e 0x97609f889484af) (w 0x2be2145c13f0669 0x4fc5a94291827e 0xade09f88f28527 0x1b12168c13f0fc9)) (q (w 0x4fc2d242d5827e 0x33e09f80ce85db 0x2e9a182c13f13d1 0x4fc4284335827e) (w 0xd7e09f83a286af 0x31a21b8c13f1199 0x4fc44e438d827e 0xe7609f89a8871f))))))) (q (q (q (q (q (q (w 0x27d20afc13f02bd 0x4fc663439f827e 0xf3609f88928747 0xfba091c13f0245) (w 0x4fc21943cf827e 0xfd609f852a87df 0x275a0f2c13f03c9 0x23c078413f827e)) (q (w 0x28e05185b087ef 0xe4c0458a0b06fd 0x14414e8a1512a6 0x9921bfc4890b2a) (w 0xcb21fdc26f159a 0xec034432d8a2a 0x16cc2a9803b8b72 0x14cc25a851f0c3a))) (q (q (w 0x1a60ef82c5072e 0x4c04185ad0015 0x43c086806b0262 0x228c2dd86b3038e) (w 0x11e4034869d0b52 0x4e43b81df08c2 0x2fc01d85af0031 0x43c230853502fa)) (q (w 0x169c470869100d6 0x77c2f685e70b72 0x2c2d7803a8033 0x23840878461017e) (w 0x154c2dc806b0b4e 0xc13f8019038e 0x10c0ef80130502 0x2e10d89048007)))) (q (q (q (w 0x6543d6889b04cd 0x170a009c5eb038a 0x321a00cc7c5015e 0x81401dc679002e) (w 0x9dc4c08a5e80d3 0x2fe3e1806b84f2 0x5f613d827d0901 0x9fe13d82791165)) (q (w 0xa0613d827712a5 0x9f413b815315c9 0x9dc4cc42c58f9e 0x2614468440184fa) (w 0x102e574856c8813 0x1f52215c27d04f2 0x29fc34c417d82fa 0xec20684050e1a))) (q (q (w 0x1f0c00c84010f9e 0x1340358903139e 0x1dfc3a5820f0c0a 0x654204401982fa) (w 0x19f42d48a6b114e 0x9f413b81530c82 0x52c2cb406b83ba 0x1f2200c7670f96)) (q (w 0x20ac4b6817f0306 0xd0403284e30dd6 0x10c4b585330a62 0x85420481c70bfa) (w 0x146c08984a703ba 0x1dfc03587cf0a7e 0x87c0ec85988813 0x17a42f385a30d22))))) (q (q (q (q (w 0x146c2f084010812 0x1f2c0ca853f0332 0x1f3c11f80050ece 0x163bf87d100d6) (w 0x25b4386818118c9 0x138c1ed80bd1056 0x15342aa85750aee 0x88c10f809903e2)) (q (w 0x213c08984a7042a 0x138c2e741818b46 0x1a440c081491056 0x6062f485e7109e) (w 0x36411080bd0e19 0x20642a6803503e2 0x15d42bc855507b6 0x129c42785a31206))) (q (q (w 0x1f437540358226 0x1a5429a834100ca 0x138c16b818b006a 0x5e44158b8909aa) (w 0x70c0e281490086 0x8fc0ee80050302 0x1f5403587cf094e 0x1ae408987d10efe)) (q (w 0x51a002c77f0ad6 0x14c428d853f0346 0x129c0fe84e309ee 0x4ec41e8684806b) (w 0xd4415896d0292 0x83c34880050faa 0x129c3bf81dd042a 0x10ac00c82c50fa2)))) (q (q (q (w 0x101401d40058efe 0x9ec13b87ec8033 0x1962538a88806b 0x1eb2002c0050f59) (w 0x1ae002821503da 0x20cc3ea858b0f91 0x15b44e788e30c82 0x9f413c8277009a)) (q (w 0x1ae3e7806b0f86 0x5b203ec40b0fa1 0x21ac3e840bd86b2 0x9e42b6868904fa) (w 0x6040d482628303 0x1a8c3d6854103e2 0x1413d827d009a 0x60407d87ac8303))) (q (q (w 0x9e403e800500d6 0x3a406b400584fa 0x1e5c3d681ff04ca 0x2604419406b800a) (w 0xf0203ec27904ee 0x3ee13f844311d6 0x154449c879b1059 0x143cb827b04f2)) (q (w 0x1ae3d6806b0f8e 0x1ac13d827d1285 0x22f20c5c1f10303 0x60402681f1139e) (w 0x8e400f87ac8353 0x1f243a5811f120a 0x1344e784cf0292 0x9dc13e80050f2e)))))) (q (q (q (q (q (w 0x7443bf41c38f9e 0x1f540e181d5037e 0x10c2678149127e 0x9dc0268489139e) (w 0x1f243a5811f04fa 0x1f3c0d480990f9e 0x143cb827d04ee 0xec11488f48353)) (q (w 0xd0407d87c68387 0xabc1ed894104ae 0x5c14087c50076 0x3ee0d487c90132) (w 0x1d2c08f81dd0025 0x6a412e80430f92 0xd448e87d48027 0x28443881f10e1a))) (q (q (w 0x1f1414085530302 0x1d2c3e480fb0026 0x1d2c05f80050f2e 0xd603e87c88027) (w 0x4c3bf818b1225 0x1f600287970352 0x43c3e280430129 0x1f0c03e80990502)) (q (w 0x5942a388a3006a 0x47c03580130efe 0x1f2400287970e96 0xff40c740058352) (w 0x5f2009c2af0076 0x16002806b0b16 0xd62538bc712c1 0x162c11582890369)))) (q (q (q (w 0xa242c5822a80d7 0x13d4116826080fb 0x1f41c4811d07ae 0x14fc58583cd00d6) (w 0xd43528179094e 0x1f6143873280d7 0xdc0d987f509fa 0x1a940c284a700d6)) (q (w 0x6d201ac03502f2 0x47415683890b16 0x1ae01a84a71616 0x4ec27e82f90e79) (w 0x14fc1c180958a4a 0x1ac1448b0b0f16 0x1ea2050c58b094e 0x2e2427e822d01de))) (q (q (w 0x149404a813b07aa 0x2c2c1e6878b0a7e 0x129c03586cb0512 0x1bca035c0a10b16) (w 0x1cca04ac06b006e 0x1ac04a850f051a 0x4f40fd896c8143 0x2da40d940bf894e)) (q (w 0x2fe253882b017e 0x13f426a813d1361 0x3be25380bf0596 0x1cdc401813d16e9) (w 0xf445e381ad01de 0x129c2c581b50562 0x1ac04a850f006a 0x143c03e40358142))))) (q (q (q (q (w 0x472035c06b012a 0x1ac01a84a70cca 0x27201ac0a1012a 0x1f5a035c0050136) (w 0x8d203ec70f12a2 0x114c24d4095926e 0x2760eb859e8137 0x126a050c60d08ed)) (q (w 0xe0408e40ef8526 0x4ee5678bda81f7 0x1ed20bcc2f50af5 0x1adc1e2417d88e6) (w 0x29ac53986028303 0x20aa0c2c0051146 0x188c081418b89ee 0x2bf20c7c295055e))) (q (q (w 0x2fa0d4c11d079a 0x31ba0dac201110e 0x6ac0da8737027a 0x6a41438b0b061e) (w 0x6d625387a90706 0xf340d4838307a9 0xc3c64481b48353 0x14620dac1a9094e)) (q (w 0x1e456e81dd161e 0x2fc647819103db 0x268401a8737028e 0x1caa05fc063094e) (w 0x7ec2a68211114a 0xa444281b5017e 0x6b43798315156e 0xcc01b81ab034a)))) (q (q (q (w 0x2fe25381a91616 0x129c55287f5028d 0x5fc0c181ec8323 0x268401a81470316) (w 0x161c395417f894e 0x6440bf85610a9a 0x22142898063062a 0x6ac0d281ad04ba)) (q (w 0x26744d0802905e6 0x2fc25381a91616 0x129c0d48b0b0f7e 0x5fe62c8962817f) (w 0x4c400587a110e9 0x151c4738053038e 0x60e002856d11f2 0x5fc4b181dd1296))) (q (q (w 0x13c0df81848317 0x2bc2448547120a 0x43c60e810a830b 0x444214191800a) (w 0x16544a983e101be 0x141ba8b010912 0x108c2fd898e834b 0xdd41f383df0da6)) (q (w 0x17043b941a9800a 0x26fa09bc131026e 0xe3c57541b5800a 0x16c0b682ce83db) (w 0x7ee19f833707a6 0x203a0fec3930845 0x182a0ffc03b081a 0x2822100c847064a)))))))) (q (q (q (q (q (q (w 0xcb2108c3a304be 0x8a61a085530c6a 0x151a115c1530145 0x14368422d8dbe) (w 0x97e002862884af 0x1672130c0050b35 0x1430d4263800a 0x9e6002892084ef)) (q (w 0x175213dc0050c39 0x142c7427d800a 0xa06002859284ff 0xa0a146c0050b11) (w 0x143414283800a 0xb1600282dc8563 0x1e32167c0050bb9 0x143c942d7800a))) (q (q (w 0xbce0028b8c85bb 0x3002187c0051321 0x1447b4315800a 0xd660028782867f) (w 0x17d21c0c005180d 0x146084383800a 0x38600280e08713 0x21d21c9c0051899)) (q (w 0x1443143c1800a 0x26002800887fb 0x27e21fcc00507f1 0x145084401800a) (w 0x102600285b6880b 0xd1a205c0050fd5 0x145e14347800a 0x5d600281748857)))) (q (q (q (w 0x1c92217c0050a45 0x140034433800a 0x11060028c42800f 0xdfa0e5c0050395) (w 0x1afc4bb4005800a 0x5141c78c6086ff 0xe7c22988c714fe 0x6ba22bc11301ae)) (q (w 0xe447480790362 0x7b407c803d059a 0xe617b805b071e 0x1ba203cc2f70515) (w 0x1ed435f825906aa 0x10f435f80390d7e 0x10dc21d838508ae 0x1caa01cc0d705ee))) (q (q (w 0xe635f8039073e 0x10dc01c845301ad 0x7ba01cc37f05ee 0xbdc43c40f9904e) (w 0x10ec00b8c9a835f 0xa2a0d8c03905ee 0x1cac07382f700be 0xa1c15481fa83df)) (q (w 0x6c20fdc2f707de 0x6bc01c41b181ce 0x3da0d7c72b01ce 0x53425681ff025e) (w 0x16c012839b157e 0xec0e188f503f6 0x7bc0d881af13a2 0xe417b872b01ce))))) (q (q (q (q (w 0xe60178266804b 0x9407582f70516 0x3ae4e48304804b 0x2e8a097c0e717ad) (w 0x6361cd83a1031a 0xbdc02f812f0515 0x1e7c4e186e6835f 0x8e43c381f88363)) (q (w 0x270c5d887531016 0x154c47081b100c6 0x18c124875283df 0x44c04b811483f3) (w 0x45404d8144822b 0xad45838289059a 0x2e4089805b0666 0x1e208ac079004a))) (q (q (w 0x4540ed41fb828a 0x1e402d819703f6 0xc1415b8b4e822b 0x51417b843703b7) (w 0x7ea08ac079022a 0x1d6208ac11507ea 0x7ee3a38bc90d16 0x774166809702ed)) (q (w 0x123c249894103f6 0x18c01280b90b16 0x45402d8043035e 0x113c15b830508a6) (w 0x25e03c892503b6 0x25c21d801701d5 0x73204bc2f7124a 0x151c2d481ef0d4e)))) (q (q (q (w 0x1e402d804300c6 0x12ac1ce8097022a 0x9417b857b035e 0xbdc21b843d0386) (w 0x3ae17b843b06da 0x1b9c3d383550005 0x1d640a987408007 0xdaa0bbc7470dc2)) (q (w 0x1e402d80030086 0x940758103022a 0x1e7a001c1af00c6 0x1e4021800306d6) (w 0x3ac0818097022a 0x21f412c4003804a 0x1e402d80030ea6 0x10dc21e8097022a))) (q (q (w 0x5dc3a9400385ee 0xd0442e417780c6 0x18aa0e1c21113fa 0x1b9c0d8835503be) (w 0x146c08180630386 0xbc28b878b02ee 0xdb421b843d0006 0x25c07588790876)) (q (w 0x1e4021805b022a 0x7e417b8025035e 0x40c43c80030f16 0xbc08a809701d6) (w 0x9417b807900b6 0x10d2001c12f035e 0x9fc13c4025870e 0x25e1e0854680f3)))))) (q (q (q (q (q (w 0x1ada075c5fb0801 0x88208ac2b90606 0x5de11f85770a72 0x165a0d7c2010911) (w 0x74a0d8c905048a 0x6ac5e3849d077e 0x2b2c2aa80d0839b 0x93410940d190b6)) (q (w 0x10f445f408f811e 0x77e1a5830883b7 0x2c120f7c51d1401 0x2cc57f41f9853a) (w 0x276c161887a83f7 0x806302865f04ea 0x1a103c2071245 0x14d2108c48900a2))) (q (q (w 0xf0433542018402 0xaec13f81ca8427 0x1074194832b0022 0x2c0c521422181be) (w 0x93614086208493 0x2ee12e80bb0075 0x2e4215ac2f105a9 0x3da15bc31f151a)) (q (w 0x61c1c642d58082 0x3da0c3c1d103a6 0x44c07384370056 0x482015c34d08a6) (w 0xac39542f196fa 0xbde1ed803a8057 0x1dc03d81890045 0x55408b87488047)))) (q (q (q (w 0x116404880268313 0x624149802b0226 0x46c374402781ae 0x1bea013c749004e) (w 0xd320c4c7450236 0x7842cb4027804e 0x5e00b83d2860b 0xd5c18fc9c90552)) (q (w 0x65c20383298936 0xcce0898121118e 0x126c18f835701ad 0x18a1bfc0270226) (w 0xdfc1a6439f80ba 0xdfc203858c86ff 0xfc0b6832886ff 0xccc1bf8a7f085a))) (q (q (w 0x13b2194c0270226 0x30c6364333848e 0x155c10786b10666 0x8c01682d48187) (w 0x100c0b6802d8082 0xac06180470936 0x10b4089802702aa 0x2edc1948a7f0242)) (q (w 0x242c02c80628187 0x10c01e807f03aa 0x30dc197407f989e 0x12c23842d586ce) (w 0x18a121c2d50486 0x184c5e382d914be 0x2c5c2d587490486 0x245c40d80b300fe))))) (q (q (q (q (w 0x154414a82cd0c6a 0xa3c5a486a10aa6 0x101c24d843d06be 0xca4013802b0226) (w 0x1fe2c684ab0186 0x11c2c684070935 0x44c19480c300fe 0xd3203fc0270056)) (q (w 0x35a03fc07f0b16 0x44c24d8047079e 0x1fc01d80270056 0x82c16587208057) (w 0x1fe0598aad04a6 0xd32061c02b0699 0xb2061c0c3080e 0xac0b68403066a))) (q (q (w 0x30c53f842d0242 0x3102013c113004e 0xae2e3802701ca 0x171c0728267004d) (w 0xd04334402d804e 0x25f420b807703aa 0x6c01681ad005e 0x44c07283f7028e)) (q (w 0x231c2e38a7f004e 0x171c463803d0056 0x126c04882928037 0xe403b402b8062) (w 0xac2488357003a 0x9c08980e5007a 0xcc200ec01b080e 0xa4509843f0f1e)))) (q (w 0x48404881cf01e6 0x126c1a08361029a 0x35c2c5811306ae 0xa600d803b063e) (w 0x101c24782f10859 0xa600d81130052 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1794255),(2,2312449737668424247267662166745110),(3,243222419706363910),(4,435608955238972847604334823373357428449302),(5,247724370401951767),(9,1040455223410811022),(10,1013409982253522998),(11,972895730905170071),(12,1121523315909517519),(13,15034146849),(14,968360241816281121),(15,1121499123901980838),(16,10551893420373096783894),(17,62871522038249713900306572),(18,990912328974418034),(19,14429929505),(20,118211392782369),(26,1058472921126355058),(29,127008090284239),(31,114363102503057),(35,995415378846400626),(38,420),(48,120960977641586),(49,1425454),(50,71032915266509249380204658),(52,1121523315238363340),(53,1841990941372784663),(54,8302025743848468324497),(55,12214255649),(58,8264934056631018258465),(60,30226244885683268952932358),(62,86446092236734625036361754),(63,75263602232826695399972979),(64,708186330525489717430808944659),(70,986406528108871734),(71,9002835366219818967193),(74,824250001340629024),(75,30224916589484681816432654),(77,8302021240248908120221),(78,1842027226464641058),(80,1445708812874612768),(81,11437526309087280939033),(93,1040449725315358862),(94,8670983143871089336518),(95,1058472920454709362),(98,48384350765078),(99,130872972157180921396854798),(100,66528171884636),(101,1116992766300389406),(102,1058459725644046478),(103,69823546729544850863652978),(104,7627032830268672713271571842261071),(105,8302030246898272804978),(106,15100985398),(107,156),(112,153138881817100294),(113,513459841181311003),(117,8276050092462848744593839612354630),(118,136351925338169),(119,8302025743848803926161),(124,56221802917644587175641203),(125,986406530055766216),(129,1753174),(130,11745468561),(132,13208985751745121009702),(133,1288047087694594070),(134,1288047087694594062),(135,1288047087694561294),(136,1288046537603203086),(138,247616118444906441948684050438),(140,436899197472727065),(142,14228750536),(144,10201727009),(145,75264155662188648540119154),(148,119311441690777),(151,1794203),(155,1612415116274950179),(156,222108060024866),(157,69520835506110756309753871),(159,1013431426891849943),(160,12148154542),(161,463901001343295505),(162,123159195017249),(163,12081004712),(166,123709286916303),(167,66524144861216),(170,123709487775768),(172,409868250168680467),(173,10847144907794660253702),(174,6125540270296067348019052877791266),(175,824257699667894444),(176,1121523314097250473),(179,113812742193227),(180,128648229552158),(181,1035927981598785678),(184,1117019716349132998),(185,12617969311018801094687),(186,63145794026134199823227380016511131682),(187,931024605758256128664122351638),(188,8670956121173276180594),(189,202324166148144),(190,1008908577287110688),(191,9150512902143968927776),(192,465522895184273126349768142905644115214342),(193,6714970653592272502815),(194,34457595844717575797997599),(195,833264898855452814),(196,8634116637182481219617),(197,1117005969499742240),(198,64383085321286005657092240),(199,8523328116583991533599),(200,1002817873374779577945752330262),(201,25841274978329),(203,10470162465),(204,19999309867),(205,856683826994317094600625569815),(207,123709622419609),(208,15772434619),(210,19109721485375612037220243545558081558),(212,31608697296444705490859237808514012121835503763462),(215,29319698144468330805977110),(216,14315218391732326776864),(217,1058470170803470504),(218,247614305093061503704348508178),(219,15772278959),(220,13651108582383788711955),(225,2620635682577669083426277507141292302430101518),(229,14315123814493904920648),(230,13208927198905268756550),(236,1657391190573965353),(237,995358745675096090),(239,66196436693304502038814734),(242,98967926202513),(243,1116992773346951200),(244,544988887064698912),(245,981886979858366496),(246,129206845038737),(247,3948071659467579187232),(250,119309226369078),(251,168232929878034),(252,463918595677175822),(253,9150553435095270105118),(254,12765561280206480253002),(255,8523413693780991352947),(256,68462706006793751885182196916429275168),(257,66497819980831275630149747),(258,136903762043084),(259,1040432131384664214),(260,8264961050187745640480),(262,11437819043063127269414),(263,413),(264,195610848587375916427891621906),(265,874015892652067958760598134798),(272,454633859523945114543345161980447652306971),(275,118761684885527),(276,4239271222677328702707396220436494),(277,93696215596118192817561625),(278,391843957598060575),(279,828762946816860199),(292,569520124632220564321810636822),(293,129204428857489),(294,179772432990214),(295,9150593919656718098464),(298,12214599734),(299,450383604921548806),(300,53332488618016),(301,767611684168065468537604784168),(302,1040449725315334286),(303,14942407690241203429452),(304,222653386473478),(305,224852409729030),(312,74961555096721893122908191),(313,544983388969836577),(315,1824012830304206920),(316,1747451636638908488),(317,1837523629186318408),(318,1769969634775760968),(319,213857293451270),(320,216056316706822),(321,7707612789455434058513330266013768),(322,1013430326775996573),(325,986402131404865678),(326,1012735900393213761052850970642),(328,977399330801049742),(329,123709286916241),(332,1612413472376422503),(336,50583642456090),(337,12027664488512367419398),(338,12027736546106405347334),(339,827042477460455760500823244872),(344,4427745561524495286344),(346,986401031759044762),(347,111230326043575206021562415),(354,3813882065300745560858799776979029577131376671),(356,111834161457776018038775858),(359,490938543703916578),(360,986406526230118514),(361,53198934889711963091353740),(363,544995485342662690),(365,2028466291749516073564784185065478),(366,14942272545964605792262),(369,8265105228602035347534),(370,1486246156383649867),(371,827043686533867342118183862342),(373,1013393482733314071),(374,8302021240799134081227),(375,8670960626971792859293),(377,1824012831176761416),(379,127008023109721),(383,1630361895557537869),(386,213311967076386),(387,1855536377958367264),(388,542281209391555010140188172302),(389,69823399137573463825432678),(391,450381955251453958),(392,4243233072146943696927),(394,1837523630058872904),(396,136354475212833),(397,13208332681419567013961),(398,117659959230487),(405,1504246261309063182),(406,55497297290311987246705503494408912910),(407,1504245711217672206),(415,14942074387581001416719),(419,123323420558933362301591584),(420,355810211233259546),(422,15033909281),(423,130872971697813208642543630),(427,123709890822301),(428,1751930493898842135),(429,127243907139973097386860582),(433,6937391256114866212516770131591240),(436,8523413677836462268531),(437,391843406298734606),(439,481935193746874447),(440,123708950913169),(445,8301854571868054609943),(446,1711434386572664924),(448,405342659973103622),(449,62675585556486),(450,120410819158130),(451,120410953375858),(452,27203745680032234112958479),(453,117661972979827),(454,98967926169768),(455,116562259992721),(457,13577348619989999288354),(462,129207784661199),(463,113809185431598),(465,1058466322848104590),(466,136355885293748),(467,1117005965138223182),(468,111225603109568413039984674),(470,73752592536779443454320793),(472,123159127375905),(475,8523413693231168676015),(476,1360200346827612202),(478,8302016736099458162803),(480,1072086298937728802744458010638),(481,1540279456911474758),(482,1540279456911474710),(483,1540279456911376406),(484,1540278906820018198),(485,936862531476611143),(486,1058472920589369458),(487,8523409193480435769459),(498,963872585040011353),(500,12618117929805699014681),(502,1558357078010716186),(507,6678442016945235763340),(508,297135835857889432578000748568),(509,93698650796019503474155551),(510,15052993577442018426905),(512,15052993577442018517068),(514,1837523629186359375),(516,23575750736072334194630662),(517,3689785710090689847330),(519,16617195862012337906097615151594356742),(523,128657893703713),(527,1585320401255530513),(529,1558296054712647754),(530,1558296054712647706),(531,1558296054712582170),(532,1558295504352788506),(533,3689560502618242146321),(535,299614134193882740616442740770),(537,156546838469044241108743050036489664741382),(540,986403780672307293),(544,3689785715037888118818),(550,1035907085977788447),(554,247723820377620494),(558,856757880895007686586643243027),(561,1585320401054597152),(563,4427691511731091472418),(564,1585320400987529296),(565,12987052816778052313120),(566,29319845686869884500394006),(567,12618090910408166268998),(569,53332488683552),(570,100949106358957323512569887),(571,1585320401323098144),(572,1585320401323032608),(575,360331405596942367),(578,1585320401323098192),(579,15200662105623265411104),(580,17594266599438),(581,544998783407841367),(582,32342566095827116572925966),(587,7785373773),(592,194620672491619),(593,194621209362531),(594,194621209395299),(595,129208120270962),(596,15705358563),(597,15436898419),(598,15705333875),(600,1666451723256750181),(610,2066251526631850164238),(617,120410080755805),(618,1117019716349010086),(621,123159932780577),(624,1040455772025577647),(629,202317321011280),(630,66528171720760),(633,13282196222757367775272),(636,13208904686953036529734),(638,136355079848104),(640,27112849451),(644,58830449360938),(645,30790016974870),(646,544983387359035417),(652,71032730740451889146880014),(667,8671010163818981802098),(671,1062978720179241074),(674,66528238993512),(675,432),(676,124808731189362),(679,134154512908402),(680,416),(681,428),(686,1675405039932162132),(687,136905641074802),(688,136905640812658),(689,7181500496),(690,136355885252723),(691,12618523262569463603279),(692,136355885252788),(694,424),(701,986406529451376754),(703,12618090908207934595091),(712,1666398390298755122),(714,17594266632214),(715,213311967002658),(716,4206308036808745959442),(719,224856839094306),(720,1017933926604423282),(721,3449143),(723,3514655),(724,3547439),(725,113259361976353),(734,3449113),(735,3514649),(738,3383583),(739,15033663521),(744,63229100089386),(747,3187043),(749,3186983),(751,120410617757883),(754,3350827),(760,3186995),(763,113256207884318),(764,1117021357562339383),(765,1504253408134668358),(769,10551929453568162258970),(773,53332220182560),(775,3547457),(776,3187015),(778,3219787),(780,3318087),(783,113812742430862),(791,1661872248266997774),(792,3514715),(794,3514703),(797,54978668748840),(798,517972787932479526),(799,3288653839),(800,1612355193965133894),(803,10552181678238582693913),(806,129206173704365),(807,202317119479825),(810,66528238952536),(811,6863017558368448749683),(812,1044962122311065775),(813,108208011476511041644060702),(814,616567892599378012461369319538),(817,7785513052),(819,11437373169657520209951),(820,7181303856),(826,136349642858551),(829,477436538968670242),(832,113259898847265),(834,26391433527334),(835,3416427),(836,3481963),(837,463901001410535438),(838,1017933376915914866),(839,13873608934620694151271),(843,436899196801646618),(844,1441182120482701337),(847,1666430276136091730),(849,3449203),(852,124259646742642),(853,129206576603278),(859,247616118444883924500303011846),(860,66524144853024),(862,7785504860),(863,12550856818),(864,8523287566047618203704),(870,66527433523256),(871,32039412254177977467813894),(874,53332421574688),(875,247615514129579597174357114886),(876,4243215057748501389391),(879,15975272211790069760031),(894,986407080079966322),(896,9187460451637516640371),(899,8338914727845095194738),(904,515045622238861879591110434838),(911,1017933926738862194),(912,837770147146154099),(915,1630431714076123171),(918,3837359667078345654304),(920,3758350353),(922,648584874647511056),(927,1099002568590942322),(930,127001244287006),(949,8486515704233438339277),(954,30239724142617),(958,1121523315976560841),(960,53332220174368),(962,544988887131815968),(964,136351656902713),(967,66527366348848),(984,1117015867253014617),(991,120410953048178),(1001,986407080079573106),(1012,7261716727097430492021553269260367),(1016,166029410222094),(1018,1121520564311597170),(1031,9150625516333104226419),(1037,8486484176836486152307),(1041,990912328974811250),(1047,12987052816778924843040),(1050,1013423729169260689),(1051,196819561537571),(1056,96768432914478),(1058,8486484158686758821927),(1059,48384350666774),(1060,1058459725644292241),(1061,96768164479022),(1062,986404327072653426),(1063,3449209),(1066,12987052816778589241376),(1071,8523382168583667310797),(1076,1121520566325100658),(1077,199018786078794),(1078,14508844018487257410486286),(1079,29319698112917294823981078),(1080,3514711),(1081,103371201177185291808202822),(1086,79171347423262),(1088,1058466873409724530),(1089,3481959),(1093,65894353303266140340469810),(1094,17044175241230),(1095,120960977657970),(1096,129206643695786),(1100,968391028141899890),(1103,554663031952743786333545431062),(1104,1693419988063158328),(1105,3547423),(1107,11142297321521979711530),(1108,13208413755560050876454),(1109,113812741693455),(1111,1008919578711621664),(1112,175925618925600),(1114,32342123373969347006685210),(1116,114363101986887),(1117,1819509228327788578),(1119,517964540790104090),(1122,7748434218219788238904),(1123,15033565217),(1124,544988886594871328),(1125,1504317188130594886),(1128,1396182408629731366),(1129,118211527385238),(1132,12765664862997775466522),(1136,3514721),(1137,3481935),(1138,936862535234707471),(1139,355810211233259542),(1142,10537361498),(1144,247724369865023502),(1148,3481903),(1152,3383607),(1153,3449175),(1154,3758489632),(1161,1040432131183337622),(1162,9150593984536427307062),(1163,3416445),(1164,1117015865104793657),(1169,1040432681274695830),(1171,103367400792108542871592982),(1173,1532082),(1180,3416411),(1181,968388282987126926),(1182,23879015370789649801011222),(1183,991329),(1184,13960339654),(1188,1040432130981970062),(1189,136351656124446),(1191,1612355193964904486),(1193,47834259308566),(1195,1053905541636317214),(1196,311),(1197,8634112177563386011744),(1198,202317387923503),(1200,1040455772025569454),(1201,3758481440),(1204,63779392602162),(1205,3481969),(1207,12618090910408166268950),(1210,522480784801194034),(1212,10551893420373029634070),(1217,486447589735653418),(1221,102816753819802),(1225,136347294523422),(1226,3416435),(1227,202317388120111),(1228,13208332681418425950255),(1229,36573806387904480635379734),(1231,1058466322848465038),(1233,96723216208173269390852128),(1234,1585320401255989280),(1235,1040450824827379878),(1242,1040455773166624934),(1246,1058466323049865370),(1249,1585320401322639377),(1250,4206308036808745959447),(1251,972895730905194646),(1254,202317320814640),(1255,3449191),(1258,13960339611),(1260,34458075460063491642376224),(1262,202317320953873),(1263,118211594494102),(1264,120410617782426),(1265,12148154512),(1270,916146359718112981084990226462),(1271,53332421509152),(1272,1914056233065988110),(1275,1486237360491970635),(1278,10551929453568162258958),(1286,6715263390866586460175),(1290,463919145969901590),(1291,56826525286097205461726660409856114694),(1293,1058442131243597990),(1295,202317119479885),(1297,53332421525578),(1301,14765744338),(1305,136351924559927),(1306,32040223946947669793529928),(1309,1040449725517127830),(1310,83015275634702),(1314,129758144053347),(1315,1666398390298886194),(1318,129207784562863),(1321,129207783759947),(1322,1657384043413250121),(1323,13960339627),(1324,126458870415393),(1327,12322780866295170981919),(1329,12765628834750780792858),(1330,936862535235256395),(1331,126455716888743),(1332,8043600154838469697559),(1333,3547447),(1334,58830382293040),(1335,129207784538314),(1339,129207784661167),(1343,15033630753),(1344,136351925583929),(1347,12550619182),(1348,8523413693780991590574),(1349,66194370657973198062354454),(1350,202317320814639),(1351,1666447868322136114),(1353,118207567044679),(1359,1666456668710273139),(1362,1121523315976364201),(1365,127008023118031),(1366,972895730301067417),(1367,1657453312712507422),(1368,1008919572671488015),(1370,120960977551517),(1374,1121523865061097589),(1375,129207382007965),(1376,1630361895557636173),(1377,13577857603715317104687),(1378,123159932805150),(1379,136128068501605072126751667825461470355474),(1381,12618036865563303231567),(1384,12550750365),(1385,15772115101),(1388,1396214294534086694),(1392,224856839168034),(1397,129206576603281),(1398,1035927976699158551),(1400,164383699566626),(1401,1540347076943732758),(1407,136349642858526),(1408,517963990832963606),(1409,8486511180284925698087),(1412,12322906976431257542670),(1414,1116976276444995614),(1415,113259361722383),(1418,12322888959833724805134),(1421,128657893728352),(1422,1504255607157899278),(1424,9150625516333104226454),(1425,1585320401323024416),(1429,117112015798416),(1432,1040455773099507878),(1437,224308023312483),(1438,1035941169831927838),(1441,1612345298024603689),(1443,8634112154473641828406),(1445,1053968769125081187),(1446,15704367134),(1451,1657391190574424112),(1452,1657391190574424111),(1453,179776862355490),(1456,990912328639144093),(1463,11812593830),(1467,129208119345182),(1468,927841585306673206),(1469,927841582420713487),(1470,990879889489084561),(1473,224308023345251),(1480,1117021365884239977),(1482,1058472370632253582),(1483,8634098664021563957402),(1485,916150590515426508145647042576),(1499,136349643374625),(1500,1693419988130259000),(1507,15772434607),(1509,1117019716348993711),(1510,1040432681274720431),(1511,9150625516330956480680),(1517,8486430115490425069607),(1518,8265123242997524987979),(1525,896331460222980056011221336171),(1526,9150620988537844391975),(1528,23878056036510077672480790),(1529,11437373169657520111647),(1534,126454038577185),(1537,544988887333396512),(1541,936862535503691847),(1549,11143175551486863466534),(1551,6863017558368784269427),(1553,127005875372207),(1558,12618469225971206258775),(1561,1116992772810154000),(1566,12027736552154121953286),(1572,166029410197518),(1579,128656685768782),(1580,1117005969499996217),(1582,75263491412736369298186390),(1585,126455515504777),(1587,936862535504150543),(1589,108203104088588605979025455),(1592,113262180294671),(1595,1116994972370608217),(1598,6641548528797816651916),(1599,1058472371437617359),(1602,166029410254886),(1604,129207784521915),(1606,720662262378012765),(1610,2031713),(1621,8671005662968670707854),(1624,203417369329699),(1629,102814739865633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563650 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3944ea8361032d 0xa600d80270052 0x6540d383b900c5 0x30cc08d894a8057) (w 0x7c4015826a805b 0xb42a3850b0b52 0x2ab404c802b80de 0x162c01382c711a6)) (q (w 0xa400d8121080e 0x47418b80f68063 0x44c2488b2b0062 0x6c01380e50052) (w 0x264059802a8063 0x126c02383cf1036 0x48420380310136 0x6c2c580290226))) (q (q (w 0x2d32015c02701ca 0x3241e784ab0342 0x45c07b843d01a6 0x7401e8155176e) (w 0x9c08980e50056 0x35c00d858b0052 0x7611e82228037 0x9e09e814105a5)) (q (w 0xf62014c1dd012d 0xa82015c3d70522 0x118a018c595044e 0xc5420083c70572) (w 0x184415240398896 0x37c2ca404784f2 0x3c008863c80ef 0x30e16e88ba812f)))) (q (q (q (w 0x34e05383bb0519 0x1f9a079c96f1009 0x2014414875f0622 0x98c5c1831a81ef) (w 0x5dc1e2414185b6 0x5b642785a31206 0xae400883030301 0x1654244847310e2)) (q (w 0x227c3fc8553108e 0x5de580876d0ff6 0x182c3ee87690229 0x122400881af08e6) (w 0x154c43883c50b2a 0xe144344115908e 0x1fe413180388303 0x5f420d876d0ff6))) (q (q (w 0x16541e2808b11c2 0x154c43883c70022 0x18440e5417d8912 0x21c423782b906c6) (w 0x65e2a984730c16 0x18c434b86cf11b1 0x5b407941a18aa6 0xda45e740f39206)) (q (w 0xa742fd82c482db 0x270a0d3cb230696 0x6be13f84090396 0x100405380ad04c5) (w 0x65e0cb81a50d2e 0x34e06980eb1645 0x132413f84b304f1 0x15fc58a849f00a2))))) (q (q (q (q (w 0xa741a581a70bf6 0x182a075c1371646 0x76c24d41a786a6 0x11bc4a983db01fa) (w 0xdd42a988710226 0x2bc0d287b48397 0x15444ca8cb10f2a 0x248a0e7c10306ea)) (q (w 0x97c3374187830e 0x287c24e84a501a2 0x594103818681a3 0x43404c8043030f) (w 0x76e2a985a70b2a 0x26405780bf0205 0x82e17b8102840f 0x89e3e08a8109d9))) (q (q (w 0x165428580450705 0x187c4a440458912 0x7545b7424380be 0x9ae0b2860f04ea) (w 0x2522121c2af0485 0xb940ac428d8356 0xd240ed8062851f 0x1ed41a589ee8523)) (q (w 0x14f424e816c8573 0x854473821100c6 0x244a108c29101be 0xa4031816d153e) (w 0x155c1088099020e 0x1f042a889950522 0x8463db87650f5e 0xa9c064841d0b29)))) (q (q (q (w 0x14b4294825f06b2 0x4e42cb862509de 0x155c2cf84970aea 0x18d40f086b1044e) (w 0x2a042a9814f041e 0x1d943d787c10f2a 0x1ecc26082110f6e 0x78c1aa84868423)) (q (w 0x3b463b8008854f 0x10c08180bb0e16 0xc842608489034a 0x169c2df87650f6e) (w 0x262a3860f0aa6 0xa4031805d030d 0x1edc0048099020e 0x83c15386e90eca))) (q (q (w 0x65c08140098f82 0x43404c804304ba 0x154c2d380090b2a 0x1d943db83210982) (w 0xf6c01d87b08013 0x2600487b4832f 0x59461189e3183d 0x10ac39880630472)) (q (w 0xa9e3b287b70dd2 0x17425685111291 0x3b2162c83502da 0xb14031896306e2) (w 0x8443d98009054e 0x2a043c287b48013 0xec1ed82c58f82 0x84419084c1039e)))))) (q (q (q (q (q (w 0x65c16242c78012 0x8fc1058784858b 0x20143fc879d03d2 0x7a60048211058e) (w 0x2f601d82af0179 0x2bc1e486df0c91 0x4c14a810306ea 0x1ba41b0805d067a)) (q (w 0x2a0435c80630e62 0x240f487c10f2a 0xd34004c7b30422 0x98414f846e83d3) (w 0x1174250866f04be 0x155c188848b092e 0x154c45188710c62 0x1d943d787c10a8e))) (q (q (w 0xd040e5420b8f6e 0x441ef80468423 0x254c58081110576 0xc042a388a312f2) (w 0xdd42a986310852 0x82c0814047917e 0x1ecc26080090036 0x1ba41b8870a8417)) (q (w 0x45c10581e9058f 0xb1a004c0090236 0x8020f4c1170236 0x61c031420b8696) (w 0x1ecc15c87ae8597 0x175c57081b08573 0xb8443584a30ce2 0x130439387b70f7a)))) (q (q (q (w 0x1f0434387af006a 0x1ecc00482b90aa2 0x1ed40cb86d4859b 0xd043884197859a) (w 0x18ec28e89cd0132 0x8e4122826d1246 0x1ef43db81bb04d6 0x9ae2a3820f0d22)) (q (w 0x12407683710dd1 0x18c4b181dd0782 0x1d943e0854704d6 0xb340cb80350f6e) (w 0x12d429841978012 0x65c3d9426b8966 0x40c2cc8666832f 0x17416c801302b2))) (q (q (w 0x29ac0f086e9106a 0x151c0a7873100c6 0x1e5454086b9058a 0x243db87650f82) (w 0x4e3d98197059a 0x22d452f829f05b9 0x128c5e5866f00c6 0x18d43438503093a)) (q (w 0x154c2a882e10a3a 0x1ebc1a680350f7a 0x6c08184c10eca 0x14da02ec0130012) (w 0xfdc05b41978292 0x61c0f28033007a 0x7460b281d11292 0x2fca02ec05d0f65))))) (q (q (q (q (w 0x24642a38a6b032e 0x40c0378009006a 0x2cc2004c0130036 0xb840a4886b093a) (w 0x1ebc54087bd17e6 0x151c535810300de 0x2400d85510d0e 0x1ecc009811f00ba)) (q (w 0xb1c1a680128013 0x2400981170236 0xd0c22584788013 0x17613085e28027) (w 0xf0416c86371639 0x1edc63881dd0a32 0xa20cbc34b0eca 0x114c395426d80a6))) (q (q (w 0xb360f98388858b 0x2406b8453157d 0xad407d42d38b1a 0x1c82073c0e7086a) (w 0xdc4a440fb87a2 0x9ec1f5834685ab 0x9216dc01308d6 0x11cc2ca843d01ba)) (q (w 0xe1c1ed8a3b0132 0x1efc4a442f18076 0xc240218c7100c6 0x74217bc7af070e) (w 0xb4408141d180b2 0x61404c80dd05a3 0x1e5454088e70692 0x37454543018f5e)))) (q (q (q (w 0x4c464243098b2a 0xc5e1f18308862b 0x1edc3b28c710051 0x5b418fc0630637) (w 0x33a0b6c2d3095a 0x4fe2278451027e 0x15240218a3d1225 0x37421b843505aa)) (q (w 0xb1418f81db1796 0x5b6004816d0b1a 0x151c2d48c710fe1 0x44c0e886e883b7) (w 0x10ba0e8c0d70036 0x7641a2831f84de 0x1ef428e81dd151a 0x1a443db87af0f82))) (q (q (w 0x18c0ed8131041e 0xb4c0b6811b03a2 0x1eba0b6c0090006 0x12242ca8765059a) (w 0xab407341d18a16 0xbac081840707ae 0x8fc0e88099015e 0x1cac22980150f82)) (q (w 0x5b42c68009082a 0x56c00081f6802b 0x165c2ed85f104b6 0xc040a789d903c2) (w 0x1d943e087951502 0x5400484c10f6e 0x60b6804d0b46 0x208a00ac0250205))))))) (q (q (q (q (q (q (w 0x5b43ca40e785da 0x40c540822c82b7 0x56c2568001101e 0x39a0e8c2d302da) (w 0x1022073c03b027e 0x114285800f0112 0x27640c284890b2a 0x2bc19087b70eca)) (q (w 0x56c07381031466 0x42c6800903a2 0x8340a48b308003 0x12b4081804d0b46) (w 0x11600d806f1466 0x1c2c11383db00d9 0x35c22980450dd2 0x40b6811b022e))) (q (q (w 0x11600482d30b1a 0x67c20988ed0569 0x1ba438582930136 0x46c0308113082a) (w 0x11406b8453022e 0x6004858d0002 0x13f42a7813d0749 0x63c0b984df06da)) (q (w 0x7c45f98149134e 0x13428588710b46 0x261ed80af0aa6 0xb92022c0a70341) (w 0x15c0ac85b50c2a 0x18fc04a40578812 0xac14a894f0292 0xae021804d139e)))) (q (q (q (w 0x56413f837304f1 0x1b65ad82a280c3 0xdb44a7822f0b21 0x2cc55683d5052a) (w 0x148409c825f0206 0x8e454080ed048a 0x273c35185750a8a 0x13427283db0d62)) (q (w 0x1d943dd8655041e 0x43e085570f6e 0xd2c1108b22812b 0x26405782d081cf) (w 0x5665bc8854827b 0x56e1c7893b0239 0x5b6591843d1101 0x2f1c02c829903a5))) (q (q (w 0x18c32786e90356 0x1a444e7831b09ca 0xc843dd820f009a 0x18c12586e880b3) (w 0x24144b1873103aa 0xae01580b301da 0xa4076c1b700c5 0x1edc3b287bb0056)) (q (w 0x43e080590f5e 0x4e40ab82dc8057 0x1eec3d981e113b2 0x53c11f87b70eca) (w 0xd6418240598f2a 0x1edc3b28795029e 0x2543e080590b2a 0x342015c0010056))))) (q (q (q (q (w 0x1eec14e84f909ca 0x83c35886910f6e 0x1344e7855310e2 0xac04a84ff0206) (w 0x2e5202cc7c10002 0x7840d840d18086 0x2b416e827f0272 0x169c08180d1021e)) (q (w 0x37c3b287b70aa6 0x1f0402c87af0f66 0x18a02cc0010056 0x273c1a4829d039a) (w 0x169c0868043009a 0x3443d741a18aa6 0x169c08687bb0342 0xac02c81030aa6))) (q (q (w 0x78431d402b8002 0xc6c28e8b571306 0x1ef43dd87b70642 0x1ecc3e0820f0d22) (w 0xd045f586e880b3 0x14bc0ea81e300c6 0x14742728b5716b2 0x1eec3e080590f5e)) (q (w 0x1a1c10786910f7a 0xae01580010aa2 0x110c36a83db0061 0x24fc16287b48063) (w 0xe0202cc7c1004a 0x10540028083015a 0x34400187ae81a3 0xac06e80590206)))) (q (q (q (w 0x43dd8765012a 0xf6400182b280b3 0x1eba068c38713be 0x10c3dd81a11956) (w 0x43404c80d10206 0x6862ca85530b4e 0xcfc13f88bb0361 0x1ba45f587ae8357)) (q (w 0x2b840338341080a 0x2d5c2b1855b03aa 0x18c28e84e50a8a 0x29c0d087bd0356) (w 0x26400680d10206 0x1a1c02c8595021a 0x154c2a886910b4e 0x1edc0158095041e))) (q (q (w 0x43dd87c10eca 0x4a44e3811c8057 0x249c05681a880b3 0x169c36c829d08ba) (w 0x154c31888710c6a 0xac08f87b480cf 0x20944938804812b 0x1eec49387b281a3)) (q (w 0x21c408180fd0f5e 0x8a20d0c01b0aa6 0x1b640e583970202 0xa7445f892708ba) (w 0x1de441288050fce 0x18c443885a70206 0x13435184b10aa6 0x43dd41a98036)))))) (q (q (q (q (q (w 0xf9c1ef81748363 0x155c0bac6551772 0x40c09b81b1036f 0x83c36186b10d22) (w 0x13435184b1139e 0x2540d081a90036 0x6863d780010056 0x68401581e90129)) (q (w 0x28541f386d68343 0x10a40fc810100a2 0x2b1a0e6c01b0206 0x1064565895307ce) (w 0x11742238445039a 0x154c31885a710e2 0x74600d8103053a 0x298c17085fb0399))) (q (q (w 0x73600d8103053a 0x44436b800f129d 0x3e1da83e70766 0x44600d82730205) (w 0xa740fc84210791 0x74c16387ae83a7 0x46c08180fd01fe 0x21c40d88095022e)) (q (w 0x74e015801b0aa6 0x40405681411629 0x18d409b81cd142a 0x1344e785530c62) (w 0x3c00d810306ee 0x1a4400d8103143e 0x139441b85a7041e 0x109c150804d139e)))) (q (q (q (w 0x74c3d785530c62 0xac0d081b10f82 0x7443d7400f8002 0x139441b81d3001e) (w 0x1344e781b10f82 0x12d4347400f8056 0x1ac4348800f096e 0x7a40d887c1041e)) (q (w 0x3e3d9802b012a 0xf1414983db0135 0x3f421a836d070a 0x6c081811301ba) (w 0x232c218414188a6 0xf241ed836d0136 0x159a0d0c453078e 0xb6404d843107b6))) (q (q (w 0x40458a81f90682 0x40c089829d0342 0x154c43886350036 0x35c0d887af08a6) (w 0x686007802b012a 0xd8404d819f0e15 0x35c0d0876b0dd2 0x400d8113012a)) (q (w 0x3c01581170236 0x16a462483c08003 0xae1a587ae801f 0x308a04ac1e104e9) (w 0x686271853503aa 0xb9a0d8c02b03d5 0x9f415d82c309d6 0x8ec04a41cd8c2a))))) (q (q (q (q (w 0x40c1f080ea812b 0x794082815e81d7 0x2dbc3268a1a820b 0x59407d816105f6) (w 0x11e416c84d282bf 0xf0431b866b0656 0x77c0af806303ba 0x57e3b287b70002)) (q (w 0x31c40b0c28d00c5 0xac3d7815f0086 0xa54317415f8572 0x68632c84e10342) (w 0x77454683c10d39 0x1edc0d0806303a3 0x10e40f741d38eca 0xb5427180fb0066))) (q (q (w 0x59432c84e11292 0x74c0218c7100c6 0x1ebc0af87bd095a 0x2df207dc2b90056) (w 0x10f41f2872b024e 0xa9c12c860b01ba 0xac3d780fb0522 0x65c1db806281f7)) (q (w 0x21320afc7af094e 0x15245e6891304a6 0x23a0cbc1a103be 0x1cac5988b970ac2) (w 0x1ba405b8033020a 0x12c0c3894905aa 0x1ebc0b281970086 0x401582f702be)))) (q (q (q (w 0x18c63881d08067 0xbdc0af87bd0066 0x1edc3b2802b01f6 0x6e413140338572) (w 0x43c2ca80510d6e 0x2d2c56083fd00d6 0x1c2c53b83f30f7a 0x1d943db84ab00fe)) (q (w 0xac30583db04b2 0x13435185530b4e 0x21c44e7868701d6 0x18c1cb865f0c6a) (w 0x83c2a9804d0aa2 0xac18d82590c16 0x12e20a80010f76 0xae2028c2510cad))) (q (q (w 0x12e3d780330096 0xe1c591843d1455 0x83c32f82b90096 0x14069878080d7) (w 0x1edc3dd802b053a 0x154c31a820f0cbe 0x1602689cf026e 0xcc20a806b0206)) (q (w 0x1ed43d782b90096 0x83c34882008067 0x1ae01987948097 0x2c8c395843d157d) (w 0x1ebc256820f0cbe 0x158c16184f280ff 0x73433f8a770f7a 0x25459180630892)))))))) (q (q (q (q (q (q (q (w 0x22bc015831b0026 0x130420a856b0f6e 0x83c348865f0c0a 0xae403f85530c6a) (w 0x1ae3d7806b0002 0x4c0258ae10801 0x197c3db87650056 0x2bc08a8013841e)) (q (w 0x2afc3de404b8f5e 0x10f422084e70ac6 0xac04a8b230e56 0x18143db87650f76) (w 0x1ebc3ca820f0cbe 0x1ae01982b900d6 0x374236843d111d 0x19742af80cf13c2))) (q (q (w 0x1f4c37e809909a2 0x21ba03fc707070e 0x1c2c4f0809f01ba 0x1fc1ed840d040a) (w 0xae404683870056 0xae000806b0066 0x2bc18480130f5d 0x130401581030f2a)) (q (w 0x401982b90ad6 0x1224455860a8027 0x1034385402b831e 0x2bc04f81030076) (w 0xec1ff830a80ff 0x524360408f8982 0x1fe03f8488819f 0x1ffa069c3510505)))) (q (q (q (w 0xfc40d340eb8062 0xdb421e81c281f7 0x1ecc0028014820b 0x1e0459180e7087a) (w 0x197c3b287b70f5e 0x3742a98635041e 0x29412682a2800b 0x95a00ac0af0156)) (q (w 0x894073c04f03e6 0x45602685a30912 0xf5414a840d0211 0x7b40d8410987b2) (w 0x50c3748109070e 0x1344e787bb02a6 0x1c2c05781031132 0x27e04c8795013e))) (q (q (w 0x54c02783830449 0x4de13085008213 0xaa4094801700b1 0x4240874017823a) (w 0x1664518a6b0216 0x3402a82810b69 0x16c4cf40558106 0x1ecc20f86e88107)) (q (w 0xba418988228213 0x1c04047410b90be 0x4a60b28062821f 0x18a02fc05f00c5) (w 0x21240314143833a 0x5960b5806282bf 0x2a220b5c1bb12c1 0x252403141878376))))) (q (q (q (q (w 0x65e0dd8a66831f 0x18a0cec1bb18c5 0x6ec03241a1949a 0x3e607c806280cb) (w 0x18a013c1bb004d 0x90c031405180a2 0x69e00d810280c7 0x1d22067c295019d)) (q (w 0x226400b41b98002 0x254c00881ae8377 0x1ecc1f080df06ea 0x37402183a302ee) (w 0x1ed430189fd015e 0x197c3b287b70e92 0xc842a388a3041e 0x19ec45340118206))) (q (q (w 0x1720bbc7650f76 0x340998199010a 0x1a2c453821f0446 0x5da02ec1dd02a6) (w 0x18143db81dd012a 0x5de2a385a9041e 0x7ac0ad83910815 0x1ba4001815f073e)) (q (w 0x1edc3b289050e62 0xd541a88056835f 0x3741d181eb0f66 0x55c24485950086) (w 0x1eec3b284ff0436 0x138c55e40578642 0xa541b684cd12d2 0x89404c83d707aa)))) (q (q (q (w 0x1344e7854714d6 0x1b541c883f882af 0xd4c1a8815f02b6 0xe8c0f581090f66) (w 0x12242ca804301ba 0x103402b81570432 0x6bc11c823d0e16 0x1d240358011075e)) (q (w 0x23843da87b70ad6 0x5dc3dd81b90aa6 0x6e42c5834d09fe 0xb3c16c81fc8023) (w 0xd4c1a8833b0506 0x27bc36a84430682 0xc08487b3073e 0x1edc3b280110ad6))) (q (q (w 0x1b0c2a988e10c62 0x6e41078605012a 0x180c0b6810280af 0x15c3d780050362) (w 0x1d242a985a711c2 0x412002c0110f6a 0xe8c4de84370086 0x27c02c405785ea)) (q (w 0x4410a87bb0e92 0x162c00285470f6a 0x6e42c5834d0372 0x180c06e8056800b) (w 0x15e1f08a348023 0x27e00282d30e91 0xae403f8043021d 0x1ed203fc09f000a)))))) (q (q (q (q (q (w 0x1426087490096 0x1d22025c09f0ad6 0x6c035c7b500d6 0x1d241a68010820b) (w 0x462a388a30f6a 0x40c008834d0095 0x12e1a6806a8023 0x4600181050021)) (q (w 0x1ecc3a4807f039d 0xc8400284c1042a 0x441a682b9069a 0x1fe28d83a88023) (w 0x4604f858b0021 0x44082c4a70341 0x167c13d4157800a 0xf8411d835102b7))) (q (q (w 0x5f40c289ef07ba 0x1ecc0ab80650206 0x81c3b287b70f6a 0x85400280110006) (w 0x1400884ff0e8a 0x19400987b480cb 0x1400884ff0e8a 0x162c1a6809f0b16)) (q (w 0xe7c0b24005813e 0x17444ee81950dd2 0x8543dd87bd0f6a 0x12c002820f0d22) (w 0x4e1ca84048023 0x44032c58b0371 0x10c19c87ae8023 0xa5416c83270682)))) (q (q (q (w 0x26644358a8d0fe2 0x1eec5a587bd02a6 0x151c2d4820f0d22 0x1544343804d139e) (w 0x1c2a008c011000a 0x1ac0ff808f0c8e 0x228c00884ad0e92 0x1ae3da80050a8e)) (q (w 0x2bc0d280030f65 0xc843be806b0206 0x130425687b50096 0x1d2400080050eca) (w 0x1d24000858b0022 0x46032834c8003 0x4cc18a40018002 0x1ae28e83a88097))) (q (q (w 0x157204fc1dd1345 0x55e35e84730732 0xd4c30582c30ac5 0x167c35681570882) (w 0x1d943da81b90ad6 0x181404a80650f6e 0x400287bd041e 0x16052830e8003)) (q (w 0x258c10786910751 0x11ca032c6b903ba 0x8ec36184410506 0x258c107835306a2) (w 0x147435c81dd0cd2 0x6008800082af 0xea008c351085d 0x33c1f4415f881a))))) (q (q (q (q (w 0x476155811c819f 0x87c11181d71389 0x5962a38a6b120a 0x29ac12080cf0145) (w 0x28e2a988710a8e 0x5ea000c0010f29 0xe7c420833b03aa 0x27740ca82d90dd2)) (q (w 0x2d2c28e85d110d6 0x1a443de87bb0f6a 0x3b42a88687041e 0x1b5452a80d2819f) (w 0x1ecc28e844313de 0x1edc3de87bb0f6a 0x34e10786c30d22 0x33c2b580ed0006))) (q (q (w 0x17c0b040cf8b1a 0x36a076c0cf0002 0x24c03880730822 0xe3407c838f04a6) (w 0x212c0a18a57016e 0x26d402882cb031e 0x3b402f8129095a 0x1462c680cf0002)) (q (w 0x17e0348287011d 0xafc1a883dd0561 0x110c4f786d50d7a 0x15ac3de87b50f66) (w 0x41400180630206 0x33c000858d00a2 0x1460dc858b069a 0x141a031c3410795)))) (q (q (q (w 0xd044a0407185be 0xcf2039c2af1192 0x2baa047c17106ba 0x1ba4049c9ef0682) (w 0x1d243da87b30856 0x12ac1ce87650f6e 0x5e465540b780a2 0x10c04987b311da)) (q (w 0x10ac01486e90e56 0x1443a487b70eca 0x3c33581088127 0x7743db804300b6) (w 0x24c3da40cf80a2 0x41c0224093816e 0x1ecc01481a5009e 0x1d943db87490f6a))) (q (q (w 0x43a022c0510642 0x1ed40228103019e 0x130427f81b90e92 0x6ca022c0030126) (w 0x129c55287f505f2 0x6e40008093008a 0x162c1a681b90b16 0x156413b40458372)) (q (w 0x198c52a83510272 0x14745468b430886 0x1eec5a589630f66 0x273c02587b70f7a) (w 0x1343da86910b52 0x144022820f0a8e 0x15ac06940938006 0x11da05bc0030372))))))) (q (q (q (q (q (q (w 0x238448b80cf8506 0x1a6c349835306a2 0x33a069c5310e5a 0x33e32f86c3060e) (w 0x24e0498045016d 0x1ef40ee806b12c5 0x83c34884c10ad6 0x1442a385a90096)) (q (w 0x11602280930372 0xe3c19e803f0239 0x6e42c58044807f 0xcc0dc858b069a) (w 0x6e42c587490002 0x146c1a0895c8003 0x162c1a680008067 0x127434f40018372))) (q (q (w 0x1462e88824808b 0x20a45c885f91141 0x24e10786b10f4e 0x205bc2670001) (w 0x6b400040db8346 0x3a6074800081db 0x2072c0e50001 0x99400040f984d2)) (q (w 0x4264958000820b 0x2087cad30001 0x2a1c000411d8bbe 0x50e5b080008253) (w 0x20b0c98b0001 0x1afc000416d9976 0x5e6644800082ef 0x20bdcad10001)))) (q (q (q (w 0x80c000401f803e 0x63e142800082fb 0x20d0c2ef0001 0x2d1c2a0400187f6) (w 0x68e0528085010e 0xe1c2b486a91455 0x1e920d2c71f0e7e 0x13a422041ad8ba2)) (q (w 0x1d642e8875a835f 0x6b60d687a68363 0x6c20d9c0e501ad 0x2da0d8c1a70002) (w 0x2e6c37741b9832a 0x43400685948387 0x4a2006c5530b4e 0x70411241298366))) (q (q (w 0x7360c581288367 0x3c608980f10b8d 0x32140e288a70275 0x23e4037813b83ba) (w 0x4a4001856d039a 0xcfc24b828e839b 0x167c09c85570c5a 0x9ac0e28bed108a)) (q (w 0x1a4402581dd190a 0xc842b688f9041e 0x11a0e7c0cb0316 0x21143ac8aed01fe) (w 0x32140e288a717da 0x69c2b688f903ba 0x265400d84b100de 0x7340e781290aa2))))) (q (q (q (q (w 0x13fc06d814702de 0x6b20b7c1950252 0x14604980510d72 0x1342d181b10359) (w 0x6540b7812900a2 0x2bc460d4051816e 0x5be0dc88a68127 0x1ffc0d8c2dd0271)) (q (w 0x4ec00580030b2a 0x181404a8685114e 0x7741358029009e 0x23e4025820f0d22) (w 0x7160dc813b8ada 0xd4416c80610845 0x29bc4f7844306a6 0xc066879f0f3a))) (q (q (w 0x10c0278b7b01aa 0x1e8421580290dce 0x18c425581c50ec6 0x25404940618aa6) (w 0x7160a9809383ba 0x1d0c3aa87590e8e 0x15b430288f900c2 0x2082030c4ff041e)) (q (w 0x12c0b781cd80d6 0x83c34881dd12c6 0x2dea0b7c56d11f2 0x70431e804300c6) (w 0x1e9c0148a8d10d6 0x1e843d28b47035a 0x1544343816f0ec6 0x1d32031c20f0d22)))) (q (q (q (w 0xc8c0e382d918ce 0x77443582950682 0x54c4ab863d151a 0x18c3ac87470eb6) (w 0x15b4343869111f2 0x15ac0308551041e 0x3e2031c0510252 0x162c581416f832a)) (q (w 0x7c40b741cf8252 0x73c1128c8503a3 0x1bc0d380af023e 0x1342d1856d11f2) (w 0x162c3a941d38252 0x1d64137805c83b7 0x23e403784ff03a6 0x4a402685a30ada))) (q (q (w 0x74e2c5841680bb 0x8940e3823b01cd 0x9ac0e78bf3190a 0x4a405781dd023e) (w 0x83c348806f034e 0x1342d1856d11f2 0x2cf41a088e481cf 0x77443581c7052a)) (q (w 0x255c0a9863d151a 0x17407387590eb6 0x15b4343869111f2 0x69c0948551041e) (w 0x146028806300de 0x1760e081bd001d 0x452030c0610251 0x4cc274826d002a)))))) (q (q (q (q (q (w 0x220c63582bd0966 0x19ec0a9863d0ada 0x12c11d8c8504d6 0x1a4430281dd1162) (w 0x54c2b688f9041e 0x22c411f81cc802b 0x181400a877303ba 0x150200ac20f0d22)) (q (w 0x95c0f98225010e 0x774642868b012e 0x255c0a98c6b09d2 0x543aa87590eb6) (w 0x168c2b6888311f2 0x142200ac04d0d46 0x70414a834114ca 0x220c45486410f1e))) (q (q (w 0x18f2031c0430ada 0x1741a082d91816 0x2dec0d68a8d10d6 0x2d1c3d380290086) (w 0x1d8c3d087a50e8e 0x1a443448061002a 0x4a4107856d0a8e 0x1860a9868480bb)) (q (w 0x182073c9f10ad9 0x178c60d40618372 0x10c1d18b7a822b 0xf41fb41338252) (w 0x1d642268bfd01ae 0x146028805d0226 0x4a402e806100dd 0x14609481dd00a2)))) (q (q (q (w 0x1b8c37a81ab0dfd 0x25433d405d8092 0x13fc3b988130276 0x452030c20f0c0a) (w 0x13fc025833f03ba 0x1654052856d11f2 0x3742a985a7021a 0x144030812902a6)) (q (w 0x7143ac40618252 0x13fc03087430eaa 0x15b447c820f0c0a 0xfb453740618252) (w 0xc066879f0f3a 0x10c5bd8a0d01aa 0x1d8c3d087470052 0x4a42a9863100c2))) (q (q (w 0x18602880dd0956 0x52066c095061d 0xc3a00ac12900c2 0x83c30288b11686) (w 0x1d8c5a3804d139e 0x340d187a50f42 0x1a8c00a87470b2a 0x14403080dd009a)) (q (w 0x1f74066400d8252 0x264052810304ba 0x13c02185950c06 0x228c107860500a6) (w 0x562a385a90096 0x4a2030c1bf0445 0x2c0e340cd830e 0x1e843b180288017))))) (q (q (q (q (w 0xdac08141158252 0x15fc61e81728277 0x4e430c833f06f2 0x16a4348804b04d6) (w 0x151c107823b10e2 0x13c0ee89630aa6 0x79c535806082e7 0x4a20c3c6750a8e)) (q (w 0x77400541a391ce 0x4a42a384890b52 0x6b60ee81828017 0x85c0ca8a450a79) (w 0x146c2c080e7038e 0x16a403281dd12c6 0x1d0c02686a30a8e 0x3426081290016))) (q (q (w 0x6fe09b81c8837b 0xcfc10b808b12d1 0x8ec2c081390126 0x1944b1860f0b52) (w 0x1f742608547002a 0x13fc0de80530ed2 0x2ac20e2c00d0252 0x15ac0ee858b0416)) (q (w 0x4a43a687430982 0x4a410780cb0d22 0x32e0de81c5001a 0x14c3b48c5700c9) (w 0x4a400684c10016 0x2d34032400b8196 0x4a400681bd8982 0x2e00580cb0e86)))) (q (q (q (w 0xdb42a0821d037d 0x40c0668a3b093a 0x29405780ab0096 0x12242d486a30132) (w 0x13fc0948547009a 0x12b4066813a8197 0x2ec0c340cb8196 0x34005812900be)) (q (w 0xc840b940bb8086 0x41c05d81030252 0x32c2608129002a 0xb7205dc00d0016) (w 0x141a065c1390156 0x41416c81f10366 0x29ac02181290516 0x3362a886870a8e))) (q (q (w 0x182c3a8808310f9 0xec3a983db0daa 0x2a041c0bd055e 0x85c4ba41058006) (w 0x1944b185810126 0x1d442a385a90c1e 0x4a4041874f020a 0x1d543a1800b0982)) (q (w 0x2e27f80bb001a 0x2c00687430379 0x60a005c1290176 0x2dec08a4083813a) (w 0x24e00587470252 0xa409980e90e51 0x4a43d087630e8e 0xf7451a8422813b))))))))) (q (q (q (q (q (q (q (q (w 0x1b541ba82bf06a2 0x2743ce89ef0886 0x154c31883210f42 0x34049803b0206) (w 0x95427f800b03ea 0x1104417409d8016 0x265c1a9806b09e2 0x23840ee8a8d1162)) (q (w 0x1a442a3860f0aa6 0x1e7c05dc51d041e 0x40c3d087630982 0x3543d381f50076) (w 0x340498129013a 0x264549400b8016 0xd2c473878108fe 0x24e0bd80d6801b))) (q (q (w 0xd3c473409d81da 0x51a082c0530a8e 0x3e40b0816301b6 0x41206dc233046e) (w 0x3c335410583ba 0x258c348806a822b 0x7743f18133841e 0x2c26081050ed2)) (q (w 0x4ee2b5809d0252 0x167c35e855904f5 0x273c1a98b430882 0x258c334849f060e) (w 0x1f6c3f1820f009a 0x4143f087dd0ed2 0x4a4005813b03ba 0x914220413b813a)))) (q (q (q (w 0x1f8c4b180fb0d7a 0x1da43ed87e7074e 0x2c09d81050fba 0x162c07dc09d0252) (w 0x1af40728c8c8277 0x1c3c09685570e5e 0x10ac4b186ed048e 0x1f743b487e70fc6)) (q (w 0x274094800b020a 0x4ca07dc13b01f6 0x1d6c082c7430ad6 0x4a407d81dd013a) (w 0x4c2c8412d8982 0x7c41be86690b3e 0x1b0c35182450212 0x1d7c107804d12c6))) (q (q (w 0x1d343aa8743025a 0x3ec0ee809d0eb6 0x29b40ed40138252 0x31a096c12903ba) (w 0x1e3c3a783250166 0x1d7c57f865b0c82 0x1344b189cf025a 0x4c3ac849f0a8e)) (q (w 0x3ec3a6875b03ba 0x4e0058129013a 0x6ac04580890b21 0x1a8c2ca8489009e) (w 0x21c4b4408b809a 0x13c0d54085810a 0x25040178890810f 0x4c157805f00d2))))) (q (q (q (q (w 0x12cc25a8996805f 0x31e05380768167 0x2c6c23985e50801 0x162c29085850332) (w 0x1ac3f983a902ba 0x16a42b5896303ba 0x83c34880b30a8e 0x65404940fb8252)) (q (w 0x8e400f8149190a 0x151c2d4812912c6 0x7c454740938016 0x2c8406d8a3b093a) (w 0xc258802881b7 0x12c06e80db025b 0x16a43518099021a 0x151c02684890b4e))) (q (q (w 0x2c04981290aa6 0xcc28b40db8026 0x4a417c80ed0d56 0x36c021820f0d22) (w 0x1a8c09640338026 0x151c2d4804b009a 0x6540ae40db8252 0x2140d540ed83ba)) (q (w 0x13c3fb85570116 0x200405d87f88117 0x41c2c188be821b 0xa240b8829512a6) (w 0x1a8c0e18975007e 0xdd4021880f009a 0x41c0638006820f 0x22c0278215021a)))) (q (q (q (w 0x1a8c00184b10092 0x12c26080db009a 0x12b440785470b52 0x275405b41078252) (w 0x1c0e1836101da 0x15fc027821512c6 0x10c083808f052a 0x124045855310e2)) (q (w 0x13435180030962 0x16a402584c101b6 0x4a4256880f0a8e 0x24c00580130066) (w 0xce17c8178800f 0x77403140498956 0x2034408895b0052 0x83c34880b31016))) (q (q (w 0xf41b8802280c7 0x1da011c3610256 0x1bfc3788735010a 0x13c06b802300ba) (w 0x2cc21580290086 0x18c1de820f0d22 0xc094804b192a 0x8e2a385a90092)) (q (w 0xf41b8802718f9 0x9e07281290256 0x13c02e80c70de1 0x10c04580d7004e) (w 0x3254031842b0052 0x1a8c01184b10096 0x151c2d48003009a 0x24c00381290092)))))) (q (q (q (q (q (w 0x1cc3a940078026 0x4c01780bd0ebe 0xca011c129000e 0x1d440848375008a) (w 0x1d3c02680030d46 0x12400980070046 0x77408240238026 0x13bc222827a804f)) (q (w 0x2abc1be859f092e 0x9c3af82451326 0x1a4436180030ea2 0x1d0c0ee820f12c6) (w 0x4a4003875b0eaa 0x9e01180130982 0x71c273809700d9 0xbe0ee84cb099e))) (q (q (w 0x52400f81fb0469 0x1d543a183af005e 0x422017cb430472 0x1d3c00189ed03e2) (w 0x255c1908963005e 0x1a8c4e785470b52 0x1d6c0138759009a 0x4c09480070046)) (q (w 0xb242bf40078016 0x5441c081f306f2 0x2ac44bc81c70292 0x21c42d380af0762) (w 0x1a8c2a385a90aa6 0x12c2c581a7009a 0x47c20a85470b52 0x2e094800703ba)))) (q (q (q (w 0x39c0e38151026d 0xec426d8ab108ba 0x154c31888710b4e 0x162c0d385470b52) (w 0x2c2a385a90096 0x1c037811f03ba 0x1f9a005c4ff0252 0x5f2009c7d9008e)) (q (w 0x35c074858d08a6 0x8e003800b0226 0x151c5358001034d 0x154c2d3897901ba) (w 0x9e0d380af0252 0xf7c0a582d7085d 0x1f9c5f984970aea 0x31640ee83a70fb2))) (q (q (w 0x3cc02580b3004e 0x16a453586910d62 0x8c2a3820f009a 0x69c03780af0016) (w 0x39a005c129000e 0x2ac4011c0e90372 0x47c0ee858b0b8e 0x2da017c129000e)) (q (w 0x16342298ab5006e 0xbe01780d701d2 0x162c1d8831109b5 0xce00381a703a6) (w 0x1f6462b8497085d 0x2fcc0a5802703ba 0xcc07b823f0aae 0x1a4402580b3005e))))) (q (q (q (q (w 0x151c10785a914d6 0x69c03781290016 0xc0c211400b800e 0xa7c0da840f065a) (w 0x2fcc2c58c58804f 0x29ac0298ab117b6 0x2bc08f8547111a 0x4a400381a700de)) (q (w 0x2e005805101ba 0x171c55881dd0045 0x12740b84023823e 0x16ac1d383650a76) (w 0xcc029832a8067 0xa541ed809b0682 0xdb40898953078a 0x114c55a82d9031e))) (q (q (w 0x1a8c2a988710c6a 0xe2a019c1a7009a 0xcac1a0849b0736 0xde16c801b0226) (w 0xe9c07381d112d1 0xcc080803703ba 0xdb455a85530c6a 0x35c2c5818f08a6)) (q (w 0x4a4003812f0046 0x7e129801e8047 0x7740e381490b1a 0x151c2d48a7f1562) (w 0x2c2c58033823e 0x291a01bc129000e 0x3e40f88b31093a 0x6540a488ed0036)))) (q (q (q (w 0x20140ee80e7038e 0x13435185470b52 0x10cc1cb8422808b 0x254c15d829f004e) (w 0x154c31886351602 0x844196402786ea 0xa842198445052e 0x9c07e80ad0852)) (q (w 0x1304022837508ba 0x18c443886350b4e 0x151c2d4804b0aa6 0x69c02686a30962) (w 0xcc01b80d70036 0x1c00581290046 0x127426a82308067 0x222c29d814903e2))) (q (q (w 0x1f641d381c706ea 0x16a400d803303ba 0x69c02686a30a8e 0x2c0948023006e) (w 0x3fc0094033800e 0xdc01980530202 0x8c02686a30962 0x1c0d3801b0252)) (q (w 0x67406c40138982 0x2641ed8253003e 0x19c49386d90632 0x29641d88a7f09b6) (w 0x12c42a988710226 0x6c0d3804d0d46 0x11d45298b588047 0x6c3ff87e9100a))))))) (q (q (q (q (q (q (w 0x6a2019c4ab034e 0x154c43880d101fa 0x10cc2144037834e 0x9c08880fd015a) (w 0xdd422e803700ce 0x169c029858b0066 0x154c31888710c6a 0x12c44e7820f0d22)) (q (w 0x8c00d804d0d46 0x69c2a385a90096 0x1c0058013005e 0x5d43f340278252) (w 0x9c3f0858b074e 0x1a8c02584b10046 0x16a434886b10d86 0xbc2a3820f009a))) (q (q (w 0x2c00381a70036 0xc005c1290026 0x10a402181668027 0x8e2a98631111a) (w 0xf4072809101e1 0x231c0058145007e 0x9e0038a7f0b8e 0x534090818d0759)) (q (w 0xd5c04c83db06c2 0xaac4a983c30396 0x21c40058113052a 0x1c0d383750aa6) (w 0xc0c0ec831e805f 0x774546851d06fa 0x1b0c34888051002 0x151c2d4804b041e)))) (q (q (q (w 0x6c02686a30962 0x15941d580f48067 0x44c155802f06ae 0xbe003800b0b16) (w 0xde0b8835d1281 0xcc01b80e5005d 0x4c094809d095a 0x2c01380d70b16)) (q (w 0xa540114027800e 0xf403a402392a6 0xbe0ce8197028a 0x14405780dd0045) (w 0xdd4013800b00de 0x1c0d3801309b6 0xbe017801e8047 0x9c00581290046))) (q (q (w 0x1c53f85c7118e 0x8c0db83188047 0x1b0c358869114b2 0x13435184b1041e) (w 0x151c2d4804b0036 0x4c00381a7004e 0x43c01940238252 0x12ac63f40338252)) (q (w 0xa544a040378036 0x77415b83410396 0x162c06b8033006e 0x83c348800b0046) (w 0x1c0d38129004e 0x43c0b4400b8026 0x4e09481dd0b8e 0x2c3a985f7000e))))) (q (q (q (q (w 0x121429080568047 0xcda013c53308d2 0x9c1a08483185a 0x13fc5628a2305b2) (w 0x21c40ee87530eaa 0x83c348855311c2 0x1d441ba83210252 0x1c0d3800b0006)) (q (w 0x2c4070819a804f 0xa541e488730152 0x1bc01384ad02d6 0x18c443887530e86) (w 0x1d441ba81290aa6 0x1c0d3800b0006 0x25bc02a81c6804f 0x2b142418149084a))) (q (q (w 0xdd40138013003e 0x29fc3a180030ea2 0x2c0ee8753024a 0x16a42a9863110e2) (w 0x1c0d381290a8e 0x4e011858d0642 0x1c3a9816d00a1 0x231a00fc00b0026)) (q (w 0x325453f85c7005e 0x4a40098023003e 0x4e0058753000e 0x9ec1c983030191) (w 0xf7c27882d70b3e 0x774276857507ce 0x162c4c9875f04de 0x1a4400987550e86)))) (q (q (q (w 0x4a4005820f0d62 0x2032003c007034e 0x74387400b8266 0x2d405f401397b6) (w 0x2dec0298012803b 0x77430284c51202 0x1c0bb40139162 0x1f40408380803f)) (q (w 0x1da438782e30232 0x14c55885c50b7a 0x13143028609009e 0xc7408181dd1162) (w 0x25ac03f853e8047 0x21b42e48131032a 0x1c029802117e2 0x8609481dd0982))) (q (q (w 0x9e387823d0f31 0x2ddc09480230042 0x29fc003801d063a 0x29fc01140218ad6) (w 0x2ddc09480210f12 0x5fa010c007003a 0x1c5bb81290346 0x16841e680ee8047)) (q (w 0x48407484530342 0xd4253811301ae 0x842c58023000e 0x76003801d063a) (w 0x29fc010c9630251 0x9c0d681288047 0x1c0c11e8746805f 0x29fc011802f0067)))))) (q (q (q (q (q (w 0xbe02c85468047 0x4c01bc37b01a9 0x4e00e80230252 0x1d1c3ac815302c9) (w 0x1c00987430eaa 0x68a009c01d0252 0x8c0098027006e 0x266a009c0130066)) (q (w 0x1e245db8bfd053a 0x1bc340831d0b16 0x8c009801b034e 0x4e00f8129003a) (w 0x68c3cc80270309 0x40c18e8129000e 0x4a43ba80d4803b 0x7600e802302aa))) (q (q (w 0x19bc0da84a305fd 0xb8416e8b09065e 0x2fcc389815106de 0x29ac34380890282) (w 0x2234285863510e2 0x154c2a38551091a 0x115408b87170e3a 0xc742c580530f12)) (q (w 0x35c03781210d02 0x1c00e801b034e 0x4e01181290026 0x1d1c381823d0041) (w 0x21c457988c4803b 0x2c34286855303e2 0x69c18e858b176e 0x1d1c11e801d0036)))) (q (q (q (w 0x1c01180130e06 0x1dbc0054013803e 0x4fc012400b83ba 0x2cc007401d800e) (w 0x8e10785470d22 0x1c4c013c2131349 0x23c438a87170e0a 0x1a408580190252)) (q (w 0xf6c02f8043000e 0x9c3cf40338076 0xcc3b187a10f3a 0x42c00c81770252) (w 0x17c021800700d2 0x1a62013c03b07b6 0x1d1c56287530142 0xf6c0ee80270e06))) (q (q (w 0x64034803b0216 0x1c00981770252 0x1c11e81848033 0x1dd43a340278252) (w 0xc00940338e06 0x1c7428e8064806f 0xee09480270e0a 0xf74290804f00f1)) (q (w 0x12244f78077057e 0x1c1438986d500ca 0x4a401387150e2e 0x1e7408c879e804f) (w 0x2ddc01a80270e12 0xdc18e81030982 0x9e00381770032 0x12c019803b01f5))))) (q (q (q (q (w 0x40c01385470b52 0x1c0bb81290032 0xbc38d40198982 0x9e00381290eea) (w 0x64c03b804f061d 0x1e84384879d0912 0x9e09480270ec6 0xd6052823b061d)) (q (w 0x1c2406a80c10411 0x13c059804b006a 0x8c53486910b52 0x9c107854712c6) (w 0x4a40ee800702ee 0x1c0bb81290066 0x8200cc0370032 0x1c0bb80190f12))) (q (q (w 0x250415583568033 0x69c08980090936 0x4841b0806f01ae 0x5dc53f858b0f12) (w 0x2600c80070026 0x2ff40a9895917e5 0x1bc0d381290012 0x6453f858b0f12)) (q (w 0x8aa004c00702ee 0x2c340518bfd12b2 0x162c5db80090e06 0x640d38a7f00de) (w 0x2600381770252 0x20743bc8bed02c9 0x77a009c0070252 0xbc094401980a6)))) (q (q (q (w 0xbe4058027800e 0xf74059804b02b5 0x1a4418388f907c2 0x83c2b6802b0476) (w 0xae05781dd12c6 0x234425981350b31 0xb6a019c15306b6 0x1e642a9808311c2)) (q (w 0x1d8c3d0879f0f56 0x202c60187fe806b 0xde0578027104a 0x2fca01dc23f17d9) (w 0x374000403d84de 0x92000c5a3111a 0x11607480070246 0xe1c39780190251))) (q (q (w 0x66004800702be 0x2bc473802b0e5d 0x6609480190206 0x11e3b78b1b00c9) (w 0x6626081290032 0x2cc0258b5b0549 0x1a4447c804f12a6 0xf841ee823b01c6)) (q (w 0x1654107856d0912 0x1c4738a8b030a 0x4a407484c1082a 0x13042b581290016) (w 0x40c00380e9027a 0x1192005c019008a 0xe1c515811d061a 0x1cea00cc0070302)))))))) (q (q (q (q (q (w 0x6408180af004e 0x198a00cc00b0952 0xb6400b893d18ae 0x278414a8555087a) (w 0x1bf439f80250af6 0x4a4004840d070e 0x5e00384a90302 0x1dcc40580bb1041)) (q (w 0x5c08180271026 0x4a400c80e9027a 0x2e04e800b000e 0x1d8c2b581dd0265) (w 0x130409480178f4e 0x265c0d780ce8033 0x83c334869106a6 0x1d8c2b581dd0a3a))) (q (q (w 0x2743d3879f0f42 0x6400387a50252 0x1aa005c09d0016 0x3434887e30ed2) (w 0x57c0ee820f12c6 0x4a4260856b0012 0x20044fb886a801b 0xe40c884a304b2)) (q (w 0x167c09c86710c5a 0x23e42d380b30096 0x1a1c32f86911206 0x15b42a988e70476) (w 0x6142a8820f009a 0x1c0068103015e 0x11c04e81290982 0x1304005809d0252)))) (q (q (q (w 0x7340028026801b 0x23e402780b30096 0x15b4011823b0d22 0x4a40ee8963041e) (w 0x274006856b000b 0x4a404e8016801b 0x83c06740178982 0x110c28e80d309ce)) (q (w 0x1e842b5800703ba 0x1e9c3d281290f3a 0x2c006879f002e 0x1d0c0ab400b813a) (w 0x1d1c00381290eaa 0x274005875b0ea6 0x4a4178818a8017 0xac0bf400d800e))) (q (q (w 0x3408180af11ce 0x36094824f0252 0x201402781b10029 0x181435c8029012a) (w 0x12c10786910166 0x56094856d11f2 0x562006c00b001a 0x7743d08b7b022a)) (q (w 0x1c04681030006 0x2c3d5879f0252 0x22e450b4017801a 0xa44818043009e) (w 0x2aac0818915009a 0xd045bc835306a2 0x1eac00b879d1192 0x343b187a10f3e))))) (w 0x53a006c1290016 0x12243f38c5900c2 0x4a402685a311ce 0x2f))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127242652495624669627596814),(1,1794255),(2,8634112120384754286623),(3,115),(4,152),(5,136904231534624),(6,1040454671438970911),(7,130869909538296972857040910),(8,2454438987317062286975384001249314),(9,74961887138102021863170080),(10,9150625511924318863391),(11,74961001694350748065980438),(13,1761313),(14,1040455223679312026),(15,183),(16,458784),(19,463901000336662550),(22,1116992772810154017),(23,69521499201562002369798166),(24,7932536850888888934426),(25,8539662002535922549144569904431122),(26,614085966932325278774234185759),(27,614087780985299635100604170271),(29,74961887138067387179720743),(30,11437373169106623406111),(31,1040448076047851662),(37,20267261987),(38,420),(48,93693817303194937204064271),(55,12214255649),(56,13355929156955451007018),(67,299611714386699475165250732047),(77,8302021240248908120221),(78,235),(79,96723216208173269390843936),(89,24696889391),(97,247615512727464894893350150150),(98,48384350765078),(101,247615512948794298580473176087),(102,542280304800245239755468619791),(106,15100985398),(107,156),(114,1286299),(117,569518312461003295929179299866),(124,11946770586),(129,1753174),(148,46),(151,1794203),(161,120960977617053),(162,123159195017249),(166,123709286916303),(167,66524144861216),(182,10402668577),(183,11946639403),(196,8634116637182481219617),(199,123709756686493),(207,123709622419609),(210,1117016967100424306),(211,704545),(218,247614305093061503704348508178),(221,7933032308978427805810),(236,1657391190573965353),(263,413),(292,569520124632220564321810636822),(312,74961555096721893122908191),(329,123709286916241),(347,111230326043575206021562415),(377,1824012831176761416),(383,1630361895557537869),(395,66193153172863779785138198),(396,136354475212833),(405,1504246261309063182),(439,481935193746874447),(440,123708950913169),(450,120410819158130),(472,123159127375905),(481,1540279456911474758),(523,128657893703713),(533,3689560502618242146321),(535,299614134193882740616442740770),(558,856757880895007686586643243027),(563,4427691511731091472418),(569,53332488683552),(580,17594266599438),(596,15705358563),(621,123159932780577),(645,30790016974870),(675,432),(680,416),(681,428),(694,424),(719,224856839094306),(721,3449143),(723,3514655),(725,113259361976353),(769,10551929453568162258970),(819,11437373169657520209951),(820,7181303856),(835,3416427),(838,1017933376915914866),(860,66524144853024),(870,66527433523256),(874,53332421574688),(1080,3514711),(1117,1819509228327788578),(1123,15033565217),(1137,3481935),(1148,3481903),(1153,3449175),(1162,9150593984536427307062),(1180,3416411),(1189,136351656124446),(1227,202317388120111),(1271,53332421509152),(1278,10551929453568162258958),(1324,126458870415393),(1327,12322780866295170981919),(1350,202317320814639),(1367,1657453312712507422),(1368,1008919572671488015),(1370,120960977551517),(1377,13577857603715317104687),(1388,1396214294534086694),(1409,8486511180284925698087),(1415,113259361722383),(1421,128657893728352),(1437,224308023312483),(1446,15704367134),(1518,8265123242997524987979),(1529,11437373169657520111647),(1579,128656685768782),(1580,1117005969499996217),(1582,75263491412736369298186390),(1602,166029410254886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563650 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2bc18b80271049 0xbca00cc0af005e 0xdb445d83c30536 0x1ca40438143001e) (w 0x11cc43880a7087a 0x24542a983170a8e 0x1e843cf87ab0f4a 0x69408180190ec6)) (q (w 0x27409484a9000e 0x32a00cc00b001a 0x4c01380310476 0x20943bc8811100a) (w 0x4e01b8103103a 0x3aa011c0610911 0x204c3b987ff0186 0x1c0198128804b))) (q (q (w 0x9440540278b46 0x8c05280ab004e 0x4c11f814f03ae 0x1342d180370206) (w 0x2c00681290032 0x1ec02081ba801b 0x3c24481d50132 0x1ca406f8127010e)) (q (w 0x24541a0805b0062 0x10ac36a89ef0dce 0x1e7c3d5879d006a 0x151c00687630f42) (w 0x2400381290032 0x252c010400d8016 0x7c005800d001f 0xfc11c8c5c8017)))) (q (q (q (w 0x7c433381450172 0x71c0a58466801b 0x23e408f876f1562 0x2a3416080030ada) (w 0x15ac2608ac303ba 0x105c08f820f0d22 0x4a4005806f013a 0xc581803c8007)) (q (w 0x4a408f804d0b46 0xe00581a700de 0x11741a281b514bd 0x105c1d88bdd06de) (w 0x154449c876f100e 0x15b4471804d1206 0x136c0d385530b4e 0x660b785048027))) (q (q (w 0x1c00c849d0d19 0x2a3400980e5001a 0x6c08980091636 0x105c1078691118e) (w 0x1342d185510d0e 0x27409480d7023e 0x2c00181a700de 0x4e0f8868c801b)) (q (w 0xc00684a90492 0x4a400d80af023e 0x2c0d3806f013a 0x2b6407c4003800e) (w 0x4a4642819504de 0x119c0a5800d82da 0x2d34546899706a6 0x1a443a1856b0982))))) (q (q (q (q (w 0x1342d18417041e 0x274094856d11f2 0xc3a9800b00de 0x1342d1800c8033) (w 0x54c005856d11f2 0x1d4c00c8a590252 0xe005806f0006 0x10bc2cf8b3b05fd)) (q (w 0x2c6c0ee8a8d001b 0x15443438417000e 0x274094820f0d22 0x1bc0018319047e) (w 0x54c3b788070016 0x47c11f8bf30296 0x1342d180030632 0x2c0d3806f0252))) (q (q (w 0x2a3427880108033 0x1d543a18b4d03ba 0x69c3a983e30d9a 0x252c20b820f0d22) (w 0x4a400183190032 0xe00f800b013a 0x4bc00e400b8b16 0x37428e80cc8023)) (q (w 0x2bc30189fd002e 0x181404f85530b4e 0x35404e8129041e 0xc00881030006) (w 0x35400580150016 0x1ae400240118006 0x354008809d0252 0x162c00740058006)))) (q (q (q (w 0x16aa002c003000a 0x5341498b0f0656 0x238c1ed809b0682 0xe1416c856d018a) (w 0x114c0c78ab506da 0x1406b8113034e 0x3e0948003000e 0x69c05780010099)) (q (w 0x1c2000c00500de 0x2fcc0ec842f0382 0x1f640ee8c570fc6 0x402987e718b2) (w 0x1342d185510d0e 0x2cc2b688f90096 0x2c007820f0d22 0x1403781a7015e))) (q (q (w 0x241b88129013a 0xbf40cf40018006 0x52c1a0842f0936 0x1bfc5f98a8d0a3a) (w 0x9c40ee802d0312 0x12c08d80b30002 0x15b434885a311f2 0x44c005820f009a)) (q (w 0x4a40018009000e 0x140d3806f013a 0xd040ee82b68003 0xdb406283db0136) (w 0x1a440578113031e 0x1bc000800b041e 0x69c04e800301ae 0x892004c129000a)))))) (q (q (w 0x1342d1850b0076 0x12a400580090026 0x69c00d80af0002 0x4a4003800500de) (w 0x7640064001813a 0x162c3af894b09ca 0x19a43438691155e 0x2d340ee8551041e)) (w 0x43a187550eb6 0xc04e80070252 0x3e 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h30 h31 h32 h55 h56 h59 h61 h62 h67 h69 h79 h95 h96 h97 h123 h125 h126 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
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
  have good : Claims4 f s2563650 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4128,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1282 u73 73) u81 81),Z2253,Z3582⟩,⟨(R u1 Z411 1),(R u34 Z1715 34),Z2448,Z3799⟩,⟨Z729,(R u34 Z1910 34),Z2719,(R Z3918 u14 14)⟩,⟨(R u82 Z998 82),Z2091,(R u62 (R u30 Z3195 30) 62),Z4022⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4153,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R Z1364 u31 31) u59 59),Z2294,Z3644⟩,⟨Z519,Z1765,Z2511,Z3835⟩,⟨(R u32 Z794 32),Z1958,(R u62 (R u56 Z2767 56) 62),Z3938⟩,⟨(R u69 Z1057 69),(R u98 Z2152 98),Z3331,Z4042⟩⟩,⟨⟨Z288,Z1404,Z2331,Z3716⟩,⟨Z575,(R u34 Z1811 34),Z2594,Z3868⟩,⟨(R u82 Z910 82),Z2011,(R (R Z2938 u59 59) u61 61),(R Z3959 u14 14)⟩,⟨Z1141,Z2185,Z3445,(R Z4063 u29 29)⟩⟩,⟨⟨Z353,(R (R Z1494 u94 94) u95 95),(R Z2379 u126 126),Z3759⟩,⟨(R (R (R Z639 u5 5) u14 14) u29 29),Z1866,(R (R Z2646 u119 119) u123 123),(R Z3897 u79 79)⟩,⟨Z950,Z2046,Z2995,Z3981⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2228,Z3517,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4134,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1322 82),Z2257,Z3616⟩,⟨(R u1 Z423 1),(R u98 Z1736 98),(R Z2459 u64 64),Z3806⟩,⟨(R Z745 u31 31),(R u34 Z1923 34),(R (R Z2726 u55 55) u61 61),Z3923⟩,⟨(R u82 Z1008 82),(R (R Z2112 u73 73) u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4026⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4160,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1370,(R Z2302 u61 61),Z3663⟩,⟨Z528,Z1777,(R (R Z2537 u81 81) u97 97),Z3847⟩,⟨Z816,(R Z1979 u55 55),(R u56 Z2872 56),(R Z3944 u14 14)⟩,⟨Z1064,(R u98 Z2161 98),Z3339,Z4047⟩⟩,⟨⟨Z308,Z1414,(R u62 Z2341 62),Z3724⟩,⟨Z590,(R u98 Z1827 98),(R (R Z2615 u55 55) u59 59),Z3876⟩,⟨Z917,(R u56 Z2017 56),Z2958,(R (R Z3965 u29 29) u79 79)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2196 u59 59),Z3464,Z4085⟩⟩,⟨⟨Z377,(R (R Z1498 u94 94) u125 125),(R u63 Z2388 63),Z3763⟩,⟨Z654,Z1880,(R u56 Z2654 56),(R Z3902 u29 29)⟩,⟨(R (R Z966 u67 67) u81 81),(R Z2060 u120 120),(R Z3017 u126 126),Z3993⟩,⟨(R (R Z1230 u96 96) u120 120),Z2233,Z3539,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4139,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1334 82),Z2265,Z3620⟩,⟨Z498,(R u98 Z1742 98),(R u128 Z2475 128),Z3826⟩,⟨(R Z750 u31 31),(R u98 Z1938 98),Z2745,Z3929⟩,⟨(R u82 Z1012 82),Z2117,Z3318,Z4031⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1389 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3683⟩,⟨Z532,(R (R Z1794 u67 67) u97 97),(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨(R u18 (R u1 Z833 1) 18),Z1985,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3950 u14 14)⟩,⟨(R u82 Z1103 82),Z2171,Z3375,(R Z4054 u29 29)⟩⟩,⟨⟨Z318,Z1429,Z2357,Z3733⟩,⟨Z606,(R u98 Z1837 98),Z2623,Z3881⟩,⟨Z934,(R u56 Z2025 56),(R Z2962 u123 123),(R Z3971 u79 79)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2211,Z3489,Z4093⟩⟩,⟨⟨Z398,(R u32 (R u30 Z1620 30) 32),(R u63 Z2396 63),Z3774⟩,⟨(R Z718 u94 94),(R u69 Z1887 69),(R u56 Z2665 56),Z3908⟩,⟨(R u18 Z972 18),Z2067,Z3091,Z4002⟩,⟨Z1235,Z2240,Z3553,Z4118⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4147,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1344,Z2281,Z3637⟩,⟨Z512,Z1752,(R u128 Z2481 128),Z3830⟩,⟨Z784,(R u98 Z1948 98),(R (R Z2752 u119 119) u125 125),Z3933⟩,⟨(R (R (R Z1048 u5 5) u22 22) u29 29),(R u34 Z2131 34),Z3324,Z4038⟩⟩,⟨⟨(R u69 Z244 69),Z1394,(R Z2327 u125 125),Z3691⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R u34 Z1800 34),(R u98 (R u82 Z2577 82) 98),Z3862⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26),(R Z2006 u111 111),Z2922,(R Z3954 u14 14)⟩,⟨(R u82 Z1121 82),Z2177,Z3397,(R Z4058 u29 29)⟩⟩,⟨⟨(R u69 Z329 69),(R Z1441 u96 96),Z2368,Z3745⟩,⟨Z616,Z1852,(R (R Z2642 u119 119) u123 123),Z3885⟩,⟨Z938,Z2039,(R u62 Z2971 62),(R Z3975 u79 79)⟩,⟨(R u56 Z1189 56),(R (R Z2222 u111 111) u123 123),Z3496,Z4104⟩⟩,⟨⟨Z402,(R u34 (R u1 Z1666 1) 34),(R u63 Z2402 63),Z3789⟩,⟨(R Z722 u94 94),(R u69 Z1894 69),Z2693,Z3912⟩,⟨(R u18 Z983 18),Z2080,(R (R Z3096 u59 59) u64 64),Z4013⟩,⟨Z1262,Z2247,Z3574,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4130,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1285 u73 73) u81 81),Z2254,Z3613⟩,⟨(R u1 Z417 1),(R u34 Z1720 34),Z2453,Z3800⟩,⟨Z731,(R u34 Z1916 34),(R (R Z2721 u55 55) u61 61),(R Z3919 u79 79)⟩,⟨(R u82 Z999 82),Z2093,(R u62 (R u30 Z3196 30) 62),Z4023⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4155,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R Z1366 u31 31) u59 59),(R Z2297 u61 61),Z3649⟩,⟨Z522,Z1768,Z2512,Z3837⟩,⟨(R u32 Z796 32),Z1959,Z2789,(R (R Z3940 u14 14) u79 79)⟩,⟨Z1058,(R u98 Z2154 98),Z3333,Z4043⟩⟩,⟨⟨Z300,(R u32 Z1411 32),(R u62 Z2332 62),Z3718⟩,⟨Z584,(R u34 Z1813 34),Z2597,Z3873⟩,⟨(R u82 Z912 82),Z2013,Z2946,(R Z3961 u79 79)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2191 u59 59),Z3449,Z4079⟩⟩,⟨⟨Z361,(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2380 u126 126),Z3760⟩,⟨(R (R (R Z643 u5 5) u14 14) u29 29),(R Z1874 u5 5),Z2647,Z3898⟩,⟨Z952,Z2052,Z3001,Z3983⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2229,Z3524,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4135,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1323 82),Z2258,Z3617⟩,⟨(R u1 Z424 1),(R u98 Z1737 98),(R Z2460 u64 64),Z3808⟩,⟨(R Z747 u31 31),(R u98 Z1932 98),Z2732,(R Z3924 u29 29)⟩,⟨(R u82 Z1009 82),(R (R Z2114 u73 73) u97 97),(R u128 (R u127 Z3296 127) 128),Z4027⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4165,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1375,Z2307,Z3665⟩,⟨Z529,Z1778,(R (R Z2538 u81 81) u97 97),Z3848⟩,⟨Z818,(R Z1982 u55 55),(R u56 Z2875 56),(R (R Z3945 u14 14) u29 29)⟩,⟨(R u69 Z1065 69),(R u98 Z2163 98),Z3341,Z4048⟩⟩,⟨⟨Z309,(R Z1418 u26 26),(R u62 Z2343 62),Z3725⟩,⟨Z594,(R u98 Z1828 98),(R (R Z2616 u55 55) u59 59),Z3877⟩,⟨Z922,(R u56 Z2019 56),(R (R Z2959 u123 123) u125 125),(R Z3967 u79 79)⟩,⟨Z1161,Z2198,Z3465,Z4087⟩⟩,⟨⟨Z378,(R (R Z1499 u95 95) u125 125),(R u63 Z2390 63),Z3764⟩,⟨(R u69 Z664 69),Z1881,Z2655,Z3904⟩,⟨(R (R Z967 u67 67) u81 81),(R Z2063 u120 120),Z3071,Z3995⟩,⟨(R (R Z1232 u96 96) u120 120),Z2235,Z3540,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4141,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1337 u94 94),Z2267,Z3632⟩,⟨Z501,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 Z2477 128),Z3827⟩,⟨Z777,(R u98 Z1942 98),(R (R Z2747 u119 119) u125 125),Z3930⟩,⟨Z1021,(R u34 Z2119 34),Z3319,Z4032⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1390 u95 95) u123 123),(R Z2324 u111 111),Z3684⟩,⟨Z548,(R (R Z1795 u67 67) u97 97),(R u34 (R u18 Z2557 18) 34),Z3859⟩,⟨(R u18 (R u1 Z836 1) 18),Z1991,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3951 u14 14)⟩,⟨(R u82 Z1109 82),Z2172,Z3380,(R Z4055 u29 29)⟩⟩,⟨⟨Z320,Z1430,Z2359,Z3735⟩,⟨Z607,(R u98 Z1838 98),Z2630,Z3882⟩,⟨Z935,(R u56 Z2028 56),(R (R Z2964 u123 123) u125 125),(R Z3972 u79 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3491,Z4097⟩⟩,⟨⟨Z399,(R u32 Z1623 32),(R u63 Z2398 63),Z3784⟩,⟨Z719,(R u69 Z1888 69),Z2671,Z3909⟩,⟨(R u18 Z973 18),Z2070,(R (R Z3092 u59 59) u64 64),Z4005⟩,⟨Z1251,Z2241,Z3559,Z4119⟩⟩⟩,⟨⟨⟨⟨Z184,Z4148,Z184,Z184⟩,Z1349,Z2283,Z3639⟩,⟨Z513,Z1754,(R Z2483 u111 111),Z3831⟩,⟨(R u32 Z785 32),(R u98 Z1949 98),Z2753,Z3934⟩,⟨Z1051,(R u98 Z2145 98),Z3325,Z4039⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u14 14) u22 22),(R u32 Z1399 32),(R (R Z2328 u111 111) u125 125),Z3697⟩,⟨Z565,(R u34 Z1801 34),(R u98 (R u82 Z2583 82) 98),Z3863⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),(R Z3955 u14 14)⟩,⟨Z1129,Z2179,Z3399,(R Z4059 u29 29)⟩⟩,⟨⟨(R u69 Z330 69),(R Z1442 u96 96),Z2370,Z3750⟩,⟨Z617,Z1854,(R Z2643 u119 119),Z3886⟩,⟨Z940,Z2041,(R u62 Z2977 62),(R Z3976 u79 79)⟩,⟨(R u32 Z1190 32),Z2223,Z3498,Z4105⟩⟩,⟨⟨Z403,(R u34 (R u1 Z1668 1) 34),Z2404,Z3791⟩,⟨(R Z723 u94 94),(R u69 Z1898 69),(R Z2696 u120 120),Z3913⟩,⟨(R u18 Z985 18),Z2083,(R u128 Z3114 128),Z4017⟩,⟨Z1265,Z2249,Z3575,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4131,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1286 u73 73) u81 81),Z2255,Z3614⟩,⟨(R u1 Z420 1),(R u34 (R Z1729 u2 2) 34),(R Z2456 u64 64),Z3801⟩,⟨Z733,(R u34 Z1917 34),(R (R Z2722 u55 55) u61 61),Z3920⟩,⟨(R u82 Z1000 82),Z2096,(R u62 (R u30 Z3197 30) 62),Z4024⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4156,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R (R Z1367 u31 31) u59 59),(R Z2299 u61 61),Z3651⟩,⟨Z524,Z1769,Z2513,Z3839⟩,⟨(R u32 Z797 32),Z1965,(R (R Z2805 u120 120) u126 126),(R Z3941 u14 14)⟩,⟨(R u69 Z1059 69),(R u98 Z2157 98),Z3335,Z4044⟩⟩,⟨⟨Z305,(R u32 Z1412 32),(R u62 Z2335 62),Z3719⟩,⟨Z585,(R u34 Z1814 34),Z2598,Z3874⟩,⟨(R u82 Z914 82),(R u56 Z2014 56),Z2947,(R Z3963 u79 79)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2193 u59 59),Z3460,Z4081⟩⟩,⟨⟨Z362,(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2381 u126 126),Z3761⟩,⟨(R u69 Z652 69),(R Z1875 u5 5),(R u56 Z2652 56),Z3900⟩,⟨Z961,Z2055,(R Z3012 u126 126),(R Z3985 u29 29)⟩,⟨Z1211,Z2230,Z3525,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4136,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1328 82),Z2259,Z3618⟩,⟨(R u1 Z426 1),(R u98 Z1739 98),Z2472,Z3809⟩,⟨(R Z748 u31 31),(R u98 Z1936 98),Z2733,Z3926⟩,⟨(R u82 Z1010 82),(R (R Z2115 u73 73) u97 97),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),Z4028⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1381,Z2309,Z3670⟩,⟨Z530,Z1780,(R (R Z2539 u81 81) u97 97),Z3849⟩,⟨Z821,(R Z1983 u55 55),(R u56 Z2878 56),(R Z3947 u14 14)⟩,⟨(R u69 Z1069 69),Z2166,Z3352,(R Z4051 u29 29)⟩⟩,⟨⟨Z310,Z1423,(R Z2351 u14 14),Z3726⟩,⟨Z597,(R u98 Z1829 98),(R (R Z2619 u55 55) u59 59),Z3879⟩,⟨Z924,Z2020,(R (R Z2960 u123 123) u125 125),(R Z3969 u79 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2200,Z3467,Z4088⟩⟩,⟨⟨Z379,(R u32 (R u30 Z1617 30) 32),(R u63 Z2392 63),Z3765⟩,⟨(R (R Z667 u73 73) u79 79),(R u69 Z1882 69),Z2656,Z3906⟩,⟨(R (R Z969 u67 67) u81 81),Z2064,Z3085,Z3997⟩,⟨(R (R Z1233 u96 96) u120 120),Z2236,Z3542,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4142,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1341,Z2276,Z3633⟩,⟨(R (R Z509 u66 66) u73 73),Z1746,(R u128 Z2478 128),Z3828⟩,⟨Z782,(R u98 Z1943 98),(R (R Z2748 u119 119) u125 125),Z3931⟩,⟨Z1023,(R u34 Z2122 34),Z3321,(R Z4034 u29 29)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1392 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3686⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R (R Z1796 u67 67) u97 97),(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨(R u18 (R u1 Z838 1) 18),Z1997,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3952 u14 14)⟩,⟨(R u82 Z1114 82),Z2174,Z3384,(R Z4056 u29 29)⟩⟩,⟨⟨(R Z322 u5 5),Z1436,Z2362,Z3738⟩,⟨Z613,(R u98 Z1839 98),Z2636,Z3883⟩,⟨Z936,(R u56 Z2031 56),Z2965,(R Z3973 u79 79)⟩,⟨Z1182,(R (R Z2219 u111 111) u123 123),Z3493,Z4099⟩⟩,⟨⟨Z400,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u63 Z2399 63),Z3786⟩,⟨(R Z720 u94 94),Z1892,Z2681,Z3910⟩,⟨(R u18 Z981 18),Z2076,(R (R Z3093 u59 59) u64 64),Z4007⟩,⟨(R (R Z1256 u26 26) u29 29),Z2242,Z3560,Z4121⟩⟩⟩,⟨⟨⟨⟨Z185,Z4149,Z185,Z185⟩,Z1355,Z2285,Z3641⟩,⟨Z517,Z1763,Z2488,Z3832⟩,⟨Z786,(R u98 Z1950 98),(R u62 (R u56 Z2755 56) 62),Z3935⟩,⟨(R u69 Z1052 69),(R u98 Z2148 98),Z3327,Z4040⟩⟩,⟨⟨(R u69 Z275 69),(R u32 Z1400 32),Z2329,Z3703⟩,⟨Z572,(R u34 Z1802 34),(R u98 (R u82 Z2586 82) 98),Z3864⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),(R Z3956 u14 14)⟩,⟨Z1130,Z2181,Z3434,(R Z4060 u29 29)⟩⟩,⟨⟨Z336,(R Z1446 u96 96),(R Z2376 u126 126),Z3756⟩,⟨Z618,Z1855,(R Z2644 u123 123),Z3895⟩,⟨Z941,Z2042,(R Z2989 u26 26),(R Z3978 u79 79)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2224,Z3505,Z4106⟩⟩,⟨⟨Z404,(R u34 (R u1 Z1669 1) 34),Z2435,Z3792⟩,⟨Z725,Z1905,(R Z2699 u120 120),Z3915⟩,⟨(R u18 Z986 18),Z2086,(R Z3121 u123 123),(R Z4018 u29 29)⟩,⟨Z1268,Z2250,Z3577,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4133,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u82 Z1316 82),Z2256,Z3615⟩,⟨(R u1 Z421 1),(R u98 Z1735 98),(R Z2458 u64 64),Z3803⟩,⟨Z735,(R u34 Z1922 34),(R (R Z2724 u55 55) u61 61),Z3922⟩,⟨(R u82 Z1007 82),Z2102,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4025⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4159,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1369,(R Z2300 u61 61),Z3661⟩,⟨Z525,Z1770,Z2525,Z3841⟩,⟨Z814,Z1971,(R u56 Z2871 56),(R Z3943 u14 14)⟩,⟨(R u69 Z1063 69),(R u98 Z2160 98),Z3337,Z4045⟩⟩,⟨⟨Z307,(R u32 Z1413 32),(R u62 Z2337 62),Z3722⟩,⟨Z588,(R u98 Z1826 98),Z2604,Z3875⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2016,Z2948,(R Z3964 u79 79)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2195 u59 59),Z3463,Z4083⟩⟩,⟨⟨Z363,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u63 Z2385 63),Z3762⟩,⟨(R u69 Z653 69),(R Z1877 u5 5),(R u56 Z2653 56),Z3901⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2058 u120 120),(R Z3016 u126 126),Z3989⟩,⟨Z1214,Z2231,Z3536,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4138,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1329 82),Z2262,Z3619⟩,⟨Z497,(R u98 Z1740 98),(R u128 Z2473 128),Z3823⟩,⟨(R Z749 u31 31),(R u98 Z1937 98),Z2736,Z3928⟩,⟨(R u82 Z1011 82),(R (R Z2116 u73 73) u97 97),Z3317,Z4029⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R Z1388 u95 95),Z2311,Z3680⟩,⟨Z531,Z1789,Z2541,Z3854⟩,⟨(R (R Z828 u79 79) u96 96),(R Z1984 u55 55),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3949 u14 14)⟩,⟨(R Z1071 u81 81),Z2170,Z3353,(R Z4053 u29 29)⟩⟩,⟨⟨Z317,Z1428,Z2356,Z3732⟩,⟨Z599,(R u98 Z1836 98),(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨Z926,(R u56 Z2021 56),(R (R Z2961 u123 123) u125 125),(R Z3970 u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2205,Z3488,Z4091⟩⟩,⟨⟨Z392,(R u32 (R u30 Z1618 30) 32),(R u63 Z2394 63),Z3773⟩,⟨Z715,Z1886,(R u56 Z2664 56),Z3907⟩,⟨Z970,Z2065,Z3087,Z3999⟩,⟨(R (R Z1234 u96 96) u120 120),Z2239,Z3543,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4144,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1343,Z2278,Z3635⟩,⟨(R (R Z510 u66 66) u73 73),Z1751,(R u128 Z2480 128),Z3829⟩,⟨(R u32 Z783 32),(R u98 Z1944 98),(R (R Z2750 u119 119) u125 125),Z3932⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),(R u34 Z2128 34),Z3323,Z4036⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1393 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3688⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z1799,(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2005 u111 111) u119 119),Z2912,(R Z3953 u14 14)⟩,⟨(R u82 Z1115 82),Z2175,Z3385,(R Z4057 u29 29)⟩⟩,⟨⟨(R Z323 u5 5),Z1440,Z2364,Z3739⟩,⟨Z614,(R u98 Z1841 98),(R (R Z2641 u119 119) u123 123),Z3884⟩,⟨Z937,Z2033,(R u62 Z2966 62),(R Z3974 u79 79)⟩,⟨(R u32 Z1187 32),(R (R Z2221 u111 111) u123 123),Z3495,Z4103⟩⟩,⟨⟨Z401,(R u34 (R u1 Z1663 1) 34),(R u63 Z2401 63),Z3787⟩,⟨(R Z721 u94 94),(R u69 Z1893 69),Z2682,Z3911⟩,⟨(R u18 Z982 18),Z2077,(R (R Z3094 u59 59) u64 64),Z4011⟩,⟨(R (R Z1260 u26 26) u29 29),Z2245,Z3572,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4150,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R Z1363 u31 31) u59 59),Z2287,Z3642⟩,⟨Z518,Z1764,Z2499,Z3833⟩,⟨(R u32 Z787 32),Z1955,(R u56 Z2756 56),Z3937⟩,⟨Z1053,(R u98 Z2151 98),Z3328,Z4041⟩⟩,⟨⟨(R u69 Z277 69),(R u32 Z1401 32),Z2330,Z3706⟩,⟨Z574,(R u34 Z1810 34),(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨(R u82 Z909 82),(R (R Z2010 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),(R Z3958 u14 14)⟩,⟨Z1135,Z2183,Z3437,(R Z4062 u29 29)⟩⟩,⟨⟨(R u69 Z342 69),Z1490,(R Z2378 u126 126),Z3758⟩,⟨Z631,Z1860,(R (R Z2645 u119 119) u123 123),(R Z3896 u14 14)⟩,⟨Z948,Z2044,Z2994,(R Z3979 u79 79)⟩,⟨(R u56 Z1192 56),Z2226,Z3506,Z4107⟩⟩,⟨⟨Z405,(R u34 Z1714 34),Z2446,Z3794⟩,⟨Z726,(R u34 Z1906 34),Z2700,Z3916⟩,⟨(R u82 Z997 82),Z2089,(R u62 Z3194 62),Z4020⟩,⟨Z1274,Z2252,Z3579,Z4127⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
