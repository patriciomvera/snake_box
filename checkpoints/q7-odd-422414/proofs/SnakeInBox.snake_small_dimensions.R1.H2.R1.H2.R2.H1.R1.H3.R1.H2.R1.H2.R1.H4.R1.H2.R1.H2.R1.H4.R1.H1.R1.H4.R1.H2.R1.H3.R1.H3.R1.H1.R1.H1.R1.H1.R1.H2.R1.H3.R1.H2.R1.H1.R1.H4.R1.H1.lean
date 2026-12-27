import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 126456320278586) (lf 548875) (lf 548875)) (lf 97318323159184) (lf 16443416787) (lf 3318163)) (node (lf 5570256915) (lf 136901614297257) (lf 8389369947) (lf 3195205)) (node (lf 10403111055) (lf 1876173) (lf 1044962122311188646) (lf 3457393)) (node (lf 15637749897) (lf 15906480331) (lf 134706483716275) (lf 126454038577176))) (node (node (node (lf 13490135177) (lf 119860592590926) (lf 13490135177) (lf 13490135177)) (lf 1482805) (lf 12617996332616565440534) (lf 3178773)) (node (lf 1499287) (lf 103916399648939) (lf 995415378645057692) (lf 3490127)) (node (lf 10805813401) (lf 15503794375) (lf 1117020815994978472) (lf 3449251)) (node (lf 129205167055019) (lf 12322848423038629232654) (lf 112434676543674628493180980) (lf 128653330300956))) (node (node (node (lf 1171471) (lf 14630559834) (lf 1171471) (lf 1171471)) (lf 1499191) (lf 5973385241) (lf 3309867)) (node (lf 7969822186296669536392) (lf 4094009373) (lf 1585318752055590944) (lf 3244381)) (node (lf 125356406571176) (lf 14564335817) (lf 1062978719843958954) (lf 3441023)) (node (lf 15906250925) (lf 5436465169) (lf 1693419988130136120) (lf 16912449571))) (node (node (node (lf 82209907429036952849072140) (lf 16913309820) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3825655861) (lf 1794139) (lf 3359035)) (node (lf 85837127663781805736280076) (lf 175925887434800) (lf 958565) (lf 3506535)) (node (lf 15503581351) (lf 129206509478091) (lf 7315529777) (lf 126453501706256)) (node (lf 1450033) (lf 133605092925651) (lf 1711436585663037500) (lf 113261912113206)))) (node (node (node (node (lf 1368201) (lf 138550948364346) (lf 1368201) (lf 1368201)) (lf 63225878454323) (lf 16443482325) (lf 3449251)) (node (lf 117108525703317) (lf 1116994424628740264) (lf 8389369933) (lf 3342661)) (node (lf 10738647182) (lf 47834058006599) (lf 8121032807) (lf 3359091)) (node (lf 58827026571307) (lf 14027432077) (lf 134156727894194) (lf 138548666662936))) (node (node (node (lf 2885804043) (lf 128656685744206) (lf 2885804043) (lf 2885804043)) (lf 4094107701) (lf 118761685926086) (lf 3522845)) (node (lf 31338296188951) (lf 103366643826842) (lf 778331) (lf 3342675)) (node (lf 88521156264080) (lf 15503909063) (lf 59930564976683) (lf 3187075)) (node (lf 1417261) (lf 114363102478534) (lf 139104664576213) (lf 11677319203))) (node (node (node (lf 1187983) (lf 133055537627226) (lf 1187983) (lf 1187983)) (lf 1396146674501828646) (lf 103972048106303450790821912) (lf 3440943)) (node (lf 50031738707987) (lf 103916399665309) (lf 63229100089443) (lf 3408225)) (node (lf 56628540153895) (lf 15638012041) (lf 7315742797) (lf 83572547584016)) (node (lf 26941189349415) (lf 114912858316945) (lf 16712114361) (lf 113261375242286))) (node (node (node (lf 114910844559497) (lf 138553901154406) (lf 114910844559497) (lf 114910844559497)) (lf 31339772715033) (lf 12765570287955624935450) (lf 3506491)) (node (lf 121506572230805) (lf 1441184869865881632) (lf 2007269) (lf 3342697)) (node (lf 3825606697) (lf 128656686547147) (lf 202317387923504) (lf 138548129792016)) (node (lf 401455) (lf 133055269994707) (lf 16980549853) (lf 15369420854)))) (node (node (node (node (lf 1630351) (lf 827459) (lf 1630351) (lf 1630351)) (lf 92487031301390908245950482) (lf 1761367) (lf 3383707)) (node (lf 47832447000599) (lf 33539064487963) (lf 139103053766869) (lf 3162443)) (node (lf 2214830105) (lf 12027664488512367419458) (lf 8121032777) (lf 3539315)) (node (lf 58827026554891) (lf 8707854109071898132620) (lf 68727597867123) (lf 102265050841116))) (node (node (node (lf 5033517067) (lf 119861129461846) (lf 5033517067) (lf 5033517067)) (lf 12685058227) (lf 118211594469526) (lf 3260709)) (node (lf 84628054252200188107210760) (lf 4094124085) (lf 6376087631) (lf 3473751)) (node (lf 811043) (lf 7047028807) (lf 1630362445917274154) (lf 3416479)) (node (lf 4094042157) (lf 113813011087502) (lf 9298276040562678857908) (lf 13825064995))) (node (node (node (lf 13892722831) (lf 15436914790) (lf 13892722831) (lf 13892722831)) (lf 101717107957927) (lf 119311441666201) (lf 3162419)) (node (lf 14698127515) (lf 139100906021021) (lf 133606435250403) (lf 3514795)) (node (lf 10847144912192706764834) (lf 58829174317131) (lf 8389500973) (lf 100065222246416)) (node (lf 1360113478899384334) (lf 50033618231379) (lf 16711884985) (lf 15369355310))) (node (node (node (lf 7674638247921714299016) (lf 136355683172466) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3825541145) (lf 120410684874907) (lf 3375425)) (node (lf 6936696433977169445004) (lf 811075) (lf 1612345848116297798) (lf 3506539)) (node (lf 11879653543) (lf 6241755211) (lf 64329148555315) (lf 100065759117336)) (node (lf 3288670225) (lf 5973385299) (lf 1139544861982818492) (lf 136351656640566)))) (node (node (node (node (lf 891803995751956616) (lf 16241279043) (lf 891803995751956616) (lf 891803995751956616)) (lf 133603213631667) (lf 47834326425623) (lf 3293455)) (node (lf 14429659287) (lf 1414163272303001626) (lf 139103053766813) (lf 3375437)) (node (lf 2214797329) (lf 127007486189767) (lf 136904835915945) (lf 3252619)) (node (lf 90068884532266470469812234) (lf 43435743043599) (lf 68727329415221) (lf 119857237147676))) (node (node (node (lf 42333143965709) (lf 128657222615126) (lf 42333143965709) (lf 42333143965709)) (lf 12416622741) (lf 8120901719) (lf 3309863)) (node (lf 119309428072601) (lf 68723570860085) (lf 6241787937) (lf 3359067)) (node (lf 1876137) (lf 5973286921) (lf 129207851638955) (lf 3539325)) (node (lf 12684992683) (lf 5436465225) (lf 66528305946681) (lf 15435874339))) (node (node (node (lf 13892968591) (lf 16242221170) (lf 13892968591) (lf 13892968591)) (lf 828762948696850582) (lf 1117012018962530504) (lf 3473719)) (node (lf 1286173) (lf 4094107697) (lf 1876069) (lf 3342691)) (node (lf 127005875314855) (lf 99739700883462732043010058) (lf 130307900154029) (lf 117657408552976)) (node (lf 96768768688294) (lf 63227757748243) (lf 68727329366077) (lf 136351119769646))) (node (node (lf 1812127763) (lf 94300641405253634983526424) (lf 120410617757850) (lf 3506497)) (node (lf 8117414157133615890572) (lf 1679561) (lf 128108608643271) (lf 3285391)) (node (lf 11879653513) (lf 7315628109) (lf 1666395641519816754) (lf 117657945423896)) (node (lf 97318524493969) (lf 7852466261) (lf 3162371) (lf 117660227125306))))) (node (node (node (node (node (lf 1161964990027153418) (lf 128655343566906) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 1466419) (lf 14295916693) (lf 3326211)) (node (lf 5570453523) (lf 136901614297241) (lf 6241869853) (lf 3227973)) (node (lf 87971266216078) (lf 1876181) (lf 127558852591782) (lf 3482023)) (node (lf 8560118009301034123400) (lf 13758980237) (lf 134706483585203) (lf 128653061865496))) (node (node (node (lf 110511187435657) (lf 13825253454) (lf 110511187435657) (lf 110511187435657)) (lf 3825639475) (lf 119311441748167) (lf 3424537)) (node (lf 1761431) (lf 103916399648923) (lf 1135028616763703452) (lf 3539279)) (node (lf 10805813393) (lf 127008023109831) (lf 1925227) (lf 3473785)) (node (lf 102266259734699) (lf 114912858300615) (lf 112434676557187076642734132) (lf 133051376877596))) (node (node (node (lf 43433863553039) (lf 15369715802) (lf 43433863553039) (lf 43433863553039)) (lf 31339772796967) (lf 8120901705) (lf 3326251)) (node (lf 7969822190145161576584) (lf 8389107757) (lf 1585318751787155488) (lf 3342685)) (node (lf 1368103) (lf 15638077641) (lf 129207784521898) (lf 3473791)) (node (lf 15906349229) (lf 663629) (lf 1693419987324829752) (lf 100067235512366))) (node (node (node (lf 82209907429036952849072136) (lf 128658296356966) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3825655849) (lf 51133398278219) (lf 3391803)) (node (lf 88521223397525) (lf 175925887434784) (lf 1876195) (lf 3539303)) (node (lf 15503646887) (lf 129207314784459) (lf 7047094321) (lf 128652524994576)) (node (lf 3288719405) (lf 133605361361107) (lf 1711436585662906428) (lf 117659958689846)))) (node (node (node (node (lf 1630345) (lf 13825065027) (lf 1630345) (lf 1630345)) (lf 32439284424723) (lf 14832803989) (lf 3482023)) (node (lf 116560313385109) (lf 1116994424494424216) (lf 6241755165) (lf 3162439)) (node (lf 10335993998) (lf 56630151028807) (lf 7047274569) (lf 3391859)) (node (lf 58827831877675) (lf 15906611405) (lf 134156727763122) (lf 10469269532))) (node (node (node (lf 5033287691) (lf 133054732320846) (lf 5033287691) (lf 5033287691)) (lf 7852204085) (lf 118761685926038) (lf 3178789)) (node (lf 48930482233367) (lf 103366643761306) (lf 778327) (lf 3359063)) (node (lf 319523) (lf 1646665) (lf 58830516477995) (lf 3219847)) (node (lf 3288703019) (lf 936862535504150670) (lf 139104664576181) (lf 12214255651))) (node (node (node (lf 11745239183) (lf 136354072559706) (lf 11745239183) (lf 11745239183)) (lf 1396146674501828630) (lf 136903762043093) (lf 3457327)) (node (lf 50031738707979) (lf 139100906021045) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 7315742765) (lf 85771570872336)) (node (lf 25841409253391) (lf 114912858284177) (lf 136905641107641) (lf 117659421818926))) (node (node (node (lf 114910844690577) (lf 133056611369066) (lf 114910844690577) (lf 114910844690577)) (lf 66524279136281) (lf 12765570287405265141786) (lf 3522875)) (node (lf 121508719730843) (lf 581699) (lf 1892455) (lf 3359083)) (node (lf 7046832169) (lf 128657491853515) (lf 202317119488048) (lf 85772107743256)) (node (lf 3288719377) (lf 133055538430163) (lf 16980549821) (lf 126456051843126)))) (node (node (node (node (lf 1368215) (lf 1876035) (lf 1368215) (lf 1368215)) (lf 102816619602099) (lf 48934106587207) (lf 3211529)) (node (lf 47832446984211) (lf 33539064422427) (lf 121510733455517) (lf 3244363)) (node (lf 2214830097) (lf 12027736546106405347394) (lf 8121032745) (lf 3277173)) (node (lf 58827831861259) (lf 1695823) (lf 66528306159701) (lf 10469531676))) (node (node (node (lf 1155085) (lf 14362124374) (lf 1155085) (lf 1155085)) (lf 12148170901) (lf 1777753) (lf 3309861)) (node (lf 119307817394327) (lf 4094124077) (lf 6376054863) (lf 3490135)) (node (lf 10773348927599370633250) (lf 5973352521) (lf 1630361895557480490) (lf 3441021)) (node (lf 7315267629) (lf 1712209) (lf 2039929) (lf 14362001443))) (node (node (node (lf 113811198713999) (lf 15704342629) (lf 113811198713999) (lf 113811198713999)) (lf 828762948696850582) (lf 136903762043033) (lf 3359031)) (node (lf 120409073885339) (lf 139100905971869) (lf 128658297356515) (lf 3539297)) (node (lf 11745435815) (lf 58829979639883) (lf 110016824868412175078228012) (lf 102264245534736)) (node (lf 1360112928808026126) (lf 63228026200147) (lf 1121530463204868280) (lf 126455514972206))) (node (node (node (lf 7674638256168252850312) (lf 138554706460786) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8120639529) (lf 120960977617098) (lf 3408193)) (node (lf 8117414157133615939732) (lf 630857) (lf 1612345848116297766) (lf 3178861)) (node (lf 12416524455) (lf 7315497035) (lf 64329148424243) (lf 102264782405656)) (node (lf 401449) (lf 6241820755) (lf 3129438) (lf 138550679928886)))) (node (node (node (node (lf 40133852274697) (lf 16643981379) (lf 40133852274697) (lf 40133852274697)) (lf 102266796671155) (lf 12617996333166656897094) (lf 3457297)) (node (lf 12282175639) (lf 1414163272302936090) (lf 139103053717661) (lf 3359055)) (node (lf 2214797329) (lf 13893181639) (lf 1117020816129425608) (lf 3375481)) (node (lf 102816082665643) (lf 12322848423588720623686) (lf 68727597867093) (lf 10469810204))) (node (node (node (lf 112710479126669) (lf 133055269191766) (lf 112710479126669) (lf 112710479126669)) (lf 16443187381) (lf 5973401625) (lf 3326247)) (node (lf 6789122479188201341064) (lf 68723570860061) (lf 5973352481) (lf 3391835)) (node (lf 1482925) (lf 14027399367) (lf 129758144512202) (lf 3359103)) (node (lf 11611234445) (lf 5436465225) (lf 66527500640313) (lf 15704342563))) (node (node (node (lf 13892968591) (lf 16643981413) (lf 13892968591) (lf 13892968591)) (lf 101167352037526) (lf 977398781112287384) (lf 3522871)) (node (lf 33537319477275) (lf 4094107681) (lf 827491) (lf 3359079)) (node (lf 15503532199) (lf 99740291179273090748661770) (lf 1135037413527748780) (lf 119856431841296)) (node (lf 96768768688270) (lf 102157552558725185994768402) (lf 68727329235005) (lf 138550143057966))) (node (node (lf 3422740499) (lf 101717107974297) (lf 1810525) (lf 3522881)) (node (lf 10805797015) (lf 1745097) (lf 127008828350631) (lf 3375473)) (node (lf 15637815465) (lf 100344827939109294114947084) (lf 1666395641519685682) (lf 119856968712216)) (node (lf 97318457409704) (lf 7852499029) (lf 3187075) (lf 119859250413626))))) (node (node (node (node (node (lf 1171593) (lf 133053390143546) (lf 1171593) (lf 1171593)) (lf 32439284441139) (lf 14832836821) (lf 3350935)) (node (lf 10182981059645553156114) (lf 136901614280857) (lf 8389369941) (lf 3260741)) (node (lf 10738679958) (lf 125358554317000) (lf 127008761233574) (lf 3506545)) (node (lf 1400875) (lf 14832771277) (lf 133605898215603) (lf 133051108442136))) (node (node (node (lf 5033271307) (lf 15369617486) (lf 5033271307) (lf 5033271307)) (lf 4094074931) (lf 119311441748119) (lf 3522841)) (node (lf 14429905047) (lf 102816351084699) (lf 1135028616763637916) (lf 3162451)) (node (lf 10805780625) (lf 14430101703) (lf 59930565173323) (lf 3506553)) (node (lf 128654538801323) (lf 114912858300559) (lf 136905641320661) (lf 136349911810076))) (node (node (node (lf 43433863536651) (lf 126458467762266) (lf 43433863536651) (lf 43433863536651)) (lf 31339772698647) (lf 5973286937) (lf 3359023)) (node (lf 1269787) (lf 8389107741) (lf 1585317652275527712) (lf 3318163)) (node (lf 30239724216359) (lf 14027399305) (lf 1941613) (lf 3506559)) (node (lf 15906218125) (lf 663625) (lf 16712114409) (lf 102266258800686))) (node (node (node (lf 82209907429036952849055752) (lf 133056342933606) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3825655833) (lf 12765570287955625001034) (lf 3440955)) (node (lf 121506840682651) (lf 175925887369248) (lf 1908965) (lf 3211625)) (node (lf 3288670247) (lf 129207314800843) (lf 202317388120144) (lf 133050571571216)) (node (lf 3288719401) (lf 133605361377491) (lf 1711436585126035516) (lf 119858981978166)))) (node (node (node (node (lf 1237135) (lf 14362001475) (lf 1237135) (lf 1237135)) (lf 63225878470707) (lf 16443416725) (lf 3514795)) (node (lf 116560313417877) (lf 1531963) (lf 8389369885) (lf 3211591)) (node (lf 1318945) (lf 56630687899719) (lf 7047274537) (lf 3424627)) (node (lf 32438747488267) (lf 14832738445) (lf 133605831098546) (lf 95667980976156))) (node (node (node (lf 2885902347) (lf 136353267253326) (lf 2885902347) (lf 2885902347)) (lf 7852236853) (lf 972895731106496662) (lf 3195173)) (node (lf 48932092911641) (lf 102816283967642) (lf 778319) (lf 3408215)) (node (lf 352291) (lf 5436416071) (lf 1630362445917470794) (lf 3375485)) (node (lf 4094009387) (lf 114363102478478) (lf 9150688575524852891828) (lf 12482723875))) (node (node (node (lf 13892722831) (lf 138553095848026) (lf 13892722831) (lf 13892722831)) (lf 1396146674501730326) (lf 119311441764505) (lf 3506479)) (node (lf 10404224881745549475850) (lf 103916399599773) (lf 106994141352965631956762658) (lf 3473761)) (node (lf 10846928735012546469922) (lf 1663051) (lf 68726792478765) (lf 9663963152)) (node (lf 1360113478899417126) (lf 114912656949392) (lf 16712016089) (lf 119858445107246))) (node (node (node (lf 6493974569610265067656) (lf 136355146301546) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3825639449) (lf 121510733439179) (lf 3277117)) (node (lf 121508719763613) (lf 614467) (lf 57731273482311) (lf 3391851)) (node (lf 7046897705) (lf 1679437) (lf 1990771) (lf 10200834072)) (node (lf 3288702993) (lf 133055538446547) (lf 16980484317) (lf 128655075131446)))) (node (node (node (node (lf 1630359) (lf 15435874371) (lf 1630359) (lf 1630359)) (lf 133602945179827) (lf 48934106587159) (lf 3162383)) (node (lf 1253527) (lf 32439015923739) (lf 139103053766861) (lf 3293515)) (node (lf 2214830097) (lf 12027736550504451858498) (lf 108807751456828358694338600) (lf 3309941)) (node (lf 90067113590792198824411146) (lf 44535523139655) (lf 66528306159669) (lf 113260167282716))) (node (node (node (lf 15944059559947) (lf 15369683030) (lf 15944059559947) (lf 15944059559947)) (lf 16443154611) (lf 5973401685) (lf 3326245)) (node (lf 119309428007061) (lf 4094124061) (lf 6241853521) (lf 3539287)) (node (lf 1417385) (lf 7047094345) (lf 130307900334283) (lf 3473789)) (node (lf 7315365933) (lf 5436465229) (lf 66528306077785) (lf 14630469667))) (node (node (node (lf 1433743) (lf 15705350250) (lf 1433743) (lf 1433743)) (lf 101167352135846) (lf 136903762026649) (lf 3408183)) (node (lf 14698373275) (lf 139100905906333) (lf 133056343867619) (lf 3162467)) (node (lf 127005338443943) (lf 50033081278475) (lf 139104127639757) (lf 9664225296)) (node (lf 97318524510375) (lf 63228026216531) (lf 2072701) (lf 128654538260526))) (node (node (node (lf 7674638256168252833928) (lf 138555109113976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8120639513) (lf 120960977617050) (lf 3440961)) (node (lf 8117414157133615939724) (lf 696393) (lf 1612345848116068390) (lf 3244397)) (node (lf 15637749927) (lf 6241787981) (lf 63228563054643) (lf 10201096216)) (node (lf 401425) (lf 7852433491) (lf 2072825) (lf 12482797626)))) (node (node (node (node (lf 1188989886728896521) (lf 16912449603) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 133053122248883) (lf 12617996333166656897046) (lf 3490065)) (node (lf 14429659287) (lf 11584825526706189451290) (lf 139103053652125) (lf 3440975)) (node (lf 270361) (lf 127008023060679) (lf 1117020816129425576) (lf 3408249)) (node (lf 129204361732267) (lf 12322848423588720623630) (lf 68727597867061) (lf 15369207836))) (node (node (node (lf 112161729937549) (lf 136353804124246) (lf 112161729937549) (lf 112161729937549)) (lf 12685058197) (lf 66526426882073) (lf 3162411)) (node (lf 7969714099905612644488) (lf 4094074909) (lf 1585318752055656528) (lf 3440987)) (node (lf 1876141) (lf 14564270279) (lf 129758144512170) (lf 3383707)) (node (lf 15906218155) (lf 663631) (lf 1693419988130267224) (lf 16241279011))) (node (node (node (lf 1187857) (lf 16644874360) (lf 1187857) (lf 1187857)) (lf 100617260679318) (lf 1117012018962432152) (lf 3211577)) (node (lf 33537319477261) (lf 4094042145) (lf 860261) (lf 3424615)) (node (lf 12282355879) (lf 99740291233316286277107722) (lf 7315726417) (lf 9664503824)) (node (lf 96768768655502) (lf 102158438020455122562727954) (lf 68726792364093) (lf 102266795671606))) (node (node (lf 5570224147) (lf 136901614297269) (lf 6241869909) (lf 3547567)) (node (lf 10805797007) (lf 1876169) (lf 127558852821190) (lf 3408241)) (node (lf 12416524425) (lf 14027432139) (lf 1666395090623021106) (lf 10201374744)) (node (lf 97318457409680) (lf 14564368595) (lf 3195139) (lf 12483076154))))) (node (node (node (node (node (lf 1237129) (lf 136351925076026) (lf 1237129) (lf 1237129)) (lf 63225610018867) (lf 16443449557) (lf 3416479)) (node (lf 99516339658901) (lf 136901614182553) (lf 6241820701) (lf 3293509)) (node (lf 10738679950) (lf 1630279) (lf 1908841) (lf 3539313)) (node (lf 32438747504683) (lf 15906513101) (lf 134156727894226) (lf 136349643374616))) (node (node (node (lf 1812062219) (lf 126457662455886) (lf 1812062219) (lf 1812062219)) (lf 7852171315) (lf 118211661586583) (lf 3326235)) (node (lf 14429905047) (lf 103366643826858) (lf 1135028616360984732) (lf 3277139)) (node (lf 88521223381137) (lf 15503843527) (lf 59930565173291) (lf 3539321)) (node (lf 128655344107691) (lf 113813078204559) (lf 136905641320629) (lf 138548935098396))) (node (node (node (lf 1216014781417381898) (lf 128657491050586) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 30239992635415) (lf 8120901657) (lf 3408175)) (node (lf 50031738724379) (lf 95509714816837451367415836) (lf 1859683) (lf 3375457)) (node (lf 56628003282983) (lf 15638143177) (lf 8389501035) (lf 3539327)) (node (lf 1433647) (lf 663569) (lf 16712114393) (lf 11677491246))) (node (node (node (lf 97317584773257) (lf 136354877866086) (lf 97317584773257) (lf 97317584773257)) (lf 8120639543) (lf 12765570287955625000986) (lf 3473723)) (node (lf 103914386186389) (lf 175925618933792) (lf 1941733) (lf 3309929)) (node (lf 3825541159) (lf 119860593524939) (lf 202317388120112) (lf 136349106503696)) (node (lf 3288719377) (lf 119861130461395) (lf 16980549869) (lf 12214640694)))) (node (node (node (node (lf 1368207) (lf 14630469699) (lf 1368207) (lf 1368207)) (lf 63225610002451) (lf 9003002018649834406036) (lf 3547567)) (node (lf 1237015) (lf 33539064487979) (lf 105181121517887267174711324) (lf 3293511)) (node (lf 2214830105) (lf 56630687948871) (lf 66527500755017) (lf 3473779)) (node (lf 58827831894059) (lf 15906480269) (lf 2007157) (lf 100066027552796))) (node (node (node (lf 5033385995) (lf 138552290541646) (lf 5033385995) (lf 5033385995)) (lf 12416622771) (lf 118761685827734) (lf 3227941)) (node (lf 84628054144109948558278664) (lf 1548349) (lf 6376087639) (lf 3424599)) (node (lf 417827) (lf 5973286983) (lf 1630362445917470762) (lf 3391869)) (node (lf 7315234859) (lf 114363102445710) (lf 9298262528114529304756) (lf 548899))) (node (node (node (lf 11745239183) (lf 15435874405) (lf 11745239183) (lf 11745239183)) (lf 1396146124410372118) (lf 136903762043081) (lf 3522863)) (node (lf 12550643867) (lf 139100906021037) (lf 106994141370980030466244642) (lf 3490145)) (node (lf 10847144907794660253730) (lf 50033081294923) (lf 8389501005) (lf 95667175669776)) (node (lf 1360113478899417102) (lf 1728595) (lf 16712016057) (lf 11677769774))) (node (node (node (lf 7674566190327676371080) (lf 138554169589866) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8120639541) (lf 121510733439131) (lf 3350935)) (node (lf 121506572181645) (lf 680003) (lf 57731273482279) (lf 3457387)) (node (lf 7046766601) (lf 5436448843) (lf 64329148555347) (lf 95667712540696)) (node (lf 401453) (lf 1744981) (lf 139104664395965) (lf 133053121708086)))) (node (node (node (node (lf 1630375) (lf 15704342595) (lf 1630375) (lf 1630375)) (lf 133603213615283) (lf 48934106488855) (lf 3211535)) (node (lf 12282175639) (lf 1414163272303001642) (lf 121510733389981) (lf 3342667)) (node (lf 270365) (lf 118211393167559) (lf 136904835915977) (lf 3342709)) (node (lf 90068884478223274941366282) (lf 44535523139599) (lf 68727329415253) (lf 117658213859356))) (node (node (node (lf 24740957921293) (lf 126458199326806) (lf 24740957921293) (lf 24740957921293)) (lf 12685090997) (lf 5973401673) (lf 3162407)) (node (lf 119307817394313) (lf 8389107771) (lf 6241853473) (lf 3211609)) (node (lf 1482921) (lf 7047159881) (lf 130307900334251) (lf 3506557)) (node (lf 11879686315) (lf 5436465229) (lf 66528306077753) (lf 1876003))) (node (node (node (lf 1695887) (lf 16241279077) (lf 1695887) (lf 1695887)) (lf 101167352135830) (lf 136903761928345) (lf 3424567)) (node (lf 119859250954395) (lf 1135011022027194524) (lf 133056612303075) (lf 3309923)) (node (lf 12282306727) (lf 58829174300683) (lf 139104127639725) (lf 113259361976336)) (node (lf 792729753094504590) (lf 50033618214931) (lf 68727329366109) (lf 133052584837166))) (node (node (lf 3422724115) (lf 66524279021593) (lf 120960977551514) (lf 3473729)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 3342701)) (node (lf 12416589993) (lf 7315529805) (lf 1666395641519816786) (lf 113259898847256)) (node (lf 97318524526737) (lf 6241853525) (lf 2064632) (lf 113262180548666)))) (node (node (node (node (lf 10268844169) (lf 117661569302606) (lf 10268844169) (lf 10268844169)) (lf 133053390684339) (lf 12617996333166656798742) (lf 3522833)) (node (lf 118209782161559) (lf 1414162721943142426) (lf 1135028616763703500) (lf 3457359)) (node (lf 270353) (lf 14430052551) (lf 1049465172316979368) (lf 3424633)) (node (lf 129205167038635) (lf 12322848423588720590862) (lf 112434528969722038816768052) (lf 126454307012636))) (node (node (node (lf 112161730035853) (lf 138552827412566) (lf 112161730035853) (lf 112161730035853)) (lf 16443154581) (lf 8120901717) (lf 3244331)) (node (lf 7969822190145161576596) (lf 8389107765) (lf 1585318752055656480) (lf 3490139)) (node (lf 1876149) (lf 15638012103) (lf 129758144315562) (lf 3408255)) (node (lf 12685025453) (lf 5436465169) (lf 1693419988130267192) (lf 16643981347))) (node (node (node (lf 44532435656719) (lf 16912449637) (lf 44532435656719) (lf 44532435656719)) (lf 1515577) (lf 1117012018828214424) (lf 3326265)) (node (lf 85837127663781805736280084) (lf 3825606689) (lf 893029) (lf 3457383)) (node (lf 127005875364007) (lf 120410416455883) (lf 7315726385) (lf 15369109520)) (node (lf 96218677297294) (lf 120410953392339) (lf 1711436585663037532) (lf 12214362166))) (node (node (lf 3422773267) (lf 101717107875993) (lf 6241869901) (lf 3178821)) (node (lf 10805764239) (lf 1745101) (lf 127558852821158) (lf 3441009)) (node (lf 15637881001) (lf 14832738507) (lf 134706483716307) (lf 15369175064)) (node (lf 97318457376912) (lf 14832804051) (lf 3293443) (lf 15369453626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154a43bc3e50851 0x7a43a7487989be 0x6cc2a9487b83ea 0xe6a43ec5650ad6) (w 0x22061de887f895a 0x21f62b284df10f9 0x220e17582f109e1 0x2216095813109e5)) (q (w 0xd84443c3410609 0xeb2444c3b1075e 0x1d9a445c3b10676 0x21ec2b5488d83ea) (w 0x224639e86da911f 0x1c8432448938ce2 0x13dc0e688958dba 0x219c3f887d90296))) (q (q (w 0x226604c842a912f 0xeb244dc73d0ce1 0x227e029889d8792 0xb9c33dc60f0cf5) (w 0x228e390871e9143 0x1c8437f48a58cea 0x22a62b588a78e3e 0xc94455c0a3085d)) (q (w 0x22be0fa82e6915b 0xc12458c4d109f9 0x1cf432248b388a2 0x13a402b8888916b) (w 0x1c7c39086ca9113 0x170445cc4c3116f 0x22f628485bc9177 0x22262d488891155)))) (q (q (q (w 0x183445fc7450be5 0x184439d85f29183 0x1c6a462c71b1187 0x1cf436348c78e7a) (w 0x1b1c39e873a9193 0x233626188cb8be6 0x1c6a467c84b0952 0x22f427888d19122)) (q (w 0x1cf433048d38a12 0x23561e387608cc3 0x4cc34386c50c65 0x23142e048d785ee) (w 0x236e30586de91b3 0x23763ec81e9112d 0x1f2a444c3251111 0x1f8c10d814b0342))) (q (q (w 0x238646288bc91bf 0xd0c471c00f075d 0x239618c850509fa 0x20f42c788e1106e) (w 0xd9441884a90bea 0x14ec1b083051112 0x239e27485a90bce 0xf9a474c89b0c89)) (q (w 0x222429d83650b52 0x231c32948eb8bce 0x99c12485bf118f 0x237e10187e311be) (w 0x30c476c1210f2d 0x16fc14b825f056a 0x1844303871b0cc6 0x1fe42f9873b0e7e))))) (q (q (q (q (w 0x8446f82190136 0x80c47288370a12 0x111c3bc88eb0b1a 0xc1425488e70866) (w 0xd941b081851062 0x163c274853b0a7a 0x17d441e85ab0b52 0x95a303c5e71112)) (q (w 0x111c12f8779012e 0x237e28488bd0b7e 0x14e4473c00d0761 0x237e46288de91d7) (w 0x16fa477c36508e5 0x1f8a478c267118a 0x20c425488f111be 0x160441b850911de))) (q (q (w 0x20f430384d10afe 0x17a42fa858f1112 0xc1c00783b08c0f 0x142412e814309ea) (w 0x95a444c6db014a 0x1c6c05285bf04be 0x222628488890c22 0xea40ac83430a41)) (q (w 0x218c191850509fa 0x21b42c784e91112 0x5d429048898bea 0x13f41d4834311bf) (w 0x23ce2fa83230a0a 0x163c44488f10fd9 0x218c2fa886d0a12 0x12a4274883911e6)))) (q (q (q (w 0x26422f48898c0e 0x10c4478c3a90682 0x27c3f648f58852 0x111c133842b0f06) (w 0x142445e85bf0866 0x23e6028876291ef 0x21f41d983c7075a 0x133c36a85fb0de6)) (q (w 0x182436d86ff09e2 0x23dc38d871f0c22 0xc1c18b830506da 0x163c444858311ea) (w 0x1eec2d485d50ada 0x21b42848853102e 0x20e447988630bea 0x11ca43ec60709d2))) (q (q (w 0x17a443e884707ca 0xeba43ec6071072 0x10c41a08889801a 0x221a479c3170852) (w 0x23d61d7888786fa 0x23de2148431001a 0x20e42d484e9064a 0xeba47dc87d0c0e)) (q (w 0x23fe1be88fd80ae 0x1cec480c73d0df5 0x14242f9856b1207 0xc9447f836a920b) (w 0x20e443e88fb07ca 0x23dc478487d8c0e 0x15fc19184290862 0x181c41c887d09a6)))))) (q (q (q (q (q (w 0x181e2d485f509d2 0x50c0af81d10fa9 0x99c28387ed0a06 0x22f42e085bd10c6) (w 0x184430486450e3e 0x7d426186c70d96 0xf2c1824645823e 0x1d8c478c3c910fb)) (q (w 0xea402083b30c8a 0x23de2c784e90762 0x18cc0a081a90265 0x1a1c12d860102b2) (w 0x9bc28882f70fda 0x218c0b6825f04ce 0x17042de83d1011e 0x1c7c20d841f117a))) (q (q (w 0x1b2c30886090d56 0x1d8c08f84c30d8e 0xcec182836d0792 0x1eec2c784e90766) (w 0x12ac21c8853102e 0xe441824601860e 0x18443180330632 0x182c38f861b117a)) (q (w 0x130c36586cd0c12 0x163c274811f03ea 0x104255843911f2 0xe441e388f88723) (w 0x211c47b8601075a 0x16a42f485e708e6 0x17d443684390b56 0x218a1c8c6070956)))) (q (q (q (w 0x186e45e8601864e 0x180247cc58f0e36 0x17ec36a84cf11a6 0xf141e182f70cfe) (w 0x205c3dd856d0b1e 0x186a300c30710a6 0x130c36586090e3e 0x1aac20d83d10c02)) (q (w 0x10e42c788f90c22 0x181c25585f510da 0xc6c1824601860e 0x54084461b86be) (w 0x211c300810d11f3 0x16a427483a70c36 0xf1c32243a78722 0x1806020804d0ec6))) (q (q (w 0x99c28181630fd9 0x1c7c45e85c110c6 0x47c26186cb0c12 0xc141e583430ec6) (w 0x18041d783b306fa 0xe9c300c58f09d2 0x21b421c85a90722 0xe4630384ab0bea)) (q (w 0x1c921d3c60111ed 0x218c35988bd0c1a 0xe9c18383270836 0xf3c25584390b1e) (w 0x16a42fa886d0722 0x99c45d43918c0e 0x234c3b087eb023e 0x2321d3c4390956))))) (q (q (q (q (w 0x1e1c06180c10242 0x50446781770876 0x1d9c0ee819d023e 0x23bc12e83a711ba) (w 0x15fc2c083b30792 0x14ec1d68185098e 0xc1422c83610a7e 0x5c00a80110016)) (q (w 0x13a418383270636 0x16a42f485f50b1e 0xe9e2f384110b56 0xec40c28059112d) (w 0xd1400c46018a7e 0xd8418288fd074a 0x16a42f384e90c02 0xd162fa825d03ea))) (q (q (w 0xec41d7836110f9 0x1c6437a43a5809a 0x4cc2a9862f0c03 0x154c30086828c37) (w 0x11fc0da855385ee 0x130c2608569086a 0x19c436386fb05ca 0x1b4430e46018956)) (q (w 0x1802322c7050c3b 0x7d41e3881b1186 0x21f642d84ab023e 0x57444bc1a103bd) (w 0x233e0a581cc9177 0x212c182832b10f9 0x180243ec36506c2 0x212c18681cf116a)))) (q (q (q (w 0x3c47783450fb2 0x15fc2c0804100b2 0xec40c288eb098e 0xf1c43e853f0a76) (w 0x219c3b3811f03ea 0x17d42ea881b10b6 0x181c1d383a50bd2 0x13a42d483910bce)) (q (w 0xf1c45488bc868b 0x95a300c50903ea 0x163c300487d8432 0x235446646018872) (w 0x47c21c84ab0c02 0x22a602c88ba8c03 0x16a41d383a50c01 0x864153460189d2))) (q (q (w 0x12ac21c88e09177 0x163c1a286010ec2 0xe4430383a7074a 0x14821a2c4e90b52) (w 0x13f4282817511ca 0x13a41d3834509a2 0xd1630383910bea 0x1d1a1c8c1e905cd)) (q (w 0x4221d2c5f30c1e 0x46c26143a7812a 0x2742174601878e 0x12a425588308c0f) (w 0x237647a83b091ab 0x564281817f04a9 0x223e284888e91cb 0x23b2475c18f039d))))))) (q (q (q (q (q (q (w 0x111c41887790906 0x43426184c10872 0x23d62dd856a91db 0x1b1c37d82e70986) (w 0x58428148f78ce2 0x18ac394865091f7 0x42a108c1330422 0x99c1244651814a)) (q (w 0x241e15b82e091ff 0x1782484c23b0b61 0x10ba485c59d0572 0x1b6a486c33b0682) (w 0x86a487c5651202 0x19843384911845e 0x1e541b287a09227 0xff444349158f32))) (q (q (w 0x245e0af84fe910f 0x246639787310d91 0x207a48dc0990209 0x414083809900b6) (w 0x247e02d8106923b 0x248604c84510179 0x19e4491c6d10d9d 0x1a7a493c4c1124b)) (q (w 0x1b4435049298e06 0x195a495c64d0d43 0x1cf435c46098c12 0x19a2496c6c70caf) (w 0x1cc4331460d8c1a 0x183630686be8cd3 0x18d417b86050d11 0x24c619183a8925f)))) (q (q (q (w 0x196a499c7410be5 0x113445943a5874a 0x24d6305864a9167 0x1f9249bc4ab0f95) (w 0x210a49cc7e3095e 0x1cf4329493b8952 0x93449fc671127b 0x250e39086ae9283)) (q (w 0x1d0a4a2c73d0d55 0x17cc32589478e06 0x193a4a4c1d10c97 0x99c41e464f8c1e) (w 0x57c12e494b8fc6 0x253e24a8304929b 0x25463f184390fe1 0x1cba4a9c9450d8d))) (q (q (w 0x1cac31649558e62 0x95a4abc1330cba 0x16c0ed49598506 0x257641a814092b7) (w 0x5024afc67f05ed 0x181431a496190c2 0x13a42c446058266 0xb924b1c4e30c6b)) (q (w 0x3540854965924a 0x25a625587f892cf 0x42a4b5c1a10a7d 0x134429e496d80b6) (w 0x25c625584c092df 0x1b1c4b9c73d0d35 0x25de39886ba92eb 0x140a4bcc7210d39))))) (q (q (q (q (w 0x57c0ef497b82be 0xadc15a87a692fb 0xb9444d873a92ff 0x2606162889b8be6) (w 0x260e3d182b51009 0x26163c682c50fb5 0x261e3d082c510dd 0x255e42d895704f1)) (q (w 0x161a4c4c2330119 0x1d124c5c4e309d2 0xdf41e6498d8da2 0xebc1d88341131f) (w 0x264e30587009323 0x10e43ec49958ad6 0xe1c2ad49978f96 0xbfc1e6499989ce))) (q (q (w 0x16442e0499b85f6 0x1bae39e86ea933b 0x267e2b288a70b85 0xb9a4d0c327075d) (w 0xf3c23c49a383ce 0x1c324d3c34d134b 0xdf41b5470d8e42 0x1c2639e87089353)) (q (w 0x4124d5c325075d 0x26be04c89ad8242 0x26c609a813b0511 0x11d423c837f06d1) (w 0x26d619280189367 0x26de3f2814b1089 0x195638587310ca9 0x129a4dcc203054d)))) (q (q (q (w 0x1c6c2e144a7870a 0x8bc11b82a89377 0x26fe4898298937b 0x1ca42fc49c185c6) (w 0x4cc001862b1387 0x271e0c48191138b 0x27263fb80510ea5 0x922385c7310e15)) (q (w 0x1c2438d49cb918e 0x273e133886c939b 0x23a60e788e905c9 0x94a4e8c1e7056e) (w 0x17e400142538406 0x255437e45f98bf6 0x1bf600a83ae8bf7 0x7324e9c5910af5))) (q (q (w 0x231c2e149d5926a 0x6dc0d348c7849a 0x198c398864693af 0x994133878693b3) (w 0x244e489829a93b7 0x63c3ec49dd85c6 0x99c3e149df900e 0x278e256882a93c3)) (q (w 0x20b24f2c4ad0fc1 0x12b441749e7895a 0x27ae06a847493d3 0x27b625484ad1041) (w 0x74a4f7c20d053d 0x183c33549f18296 0x27ce13287788c1f 0x13524fac14b09ed)))))) (q (q (q (q (q (w 0x15c08444d589c6 0x27e6305865893ef 0x15ea4fdc3650761 0x207a32ac2490caa) (w 0x23541b289fd8956 0x99c17349ff895a 0x26ee28489ba9403 0x280e1e381eb0ad5)) (q (w 0x1a6a502c5090b85 0x281e2b589019202 0x2702305c60b0ced 0x6840ed49c1856a) (w 0x5c40bc89b49413 0x182e305870082f3 0x73a505c20d1381 0x8342be4a0d8082))) (q (q (w 0x253e248894e941f 0x12b44fe4a1188e6 0x284e49f824a93fb 0x199c377c7030ddd) (w 0x76a50ac9ef0a66 0x76a0dfc1b9037e 0x27e436f4a1782e2 0xa624fcc4f70492)) (q (w 0x63c2984a19841a 0x1bb639886ec9437 0x279250ec60f052d 0x12b43fb4a1f80ae) (w 0x288e02b89ec9443 0x279a512c4ad104d 0x1ca43524a2784ce 0x1a42514c67f0d4b)))) (q (q (q (w 0xd6433f86918e52 0x151c2f24a2b85ee 0x28be4a286fa945b 0x28c602b80130215) (w 0x15a2519c317085d 0x1c8436e4a358a8e 0x28e619183b0946f 0x4c51dc0170861)) (q (w 0x28fe2028304947b 0x10ba520c05b0759 0xcf42154a43802e 0x291e1bf8474948b) (w 0x10ba524c13b0401 0x132450a4887910e 0x292e1928430942b 0x16442e089cd0af5))) (q (q (w 0x293602b83b0939b 0x7f2527c7310d59 0xab20fec1ff026a 0x16c1d841ff8406) (w 0x184439685e494a3 0xc4e1867e8c23 0x82c4e2467f85ee 0x131c2c449c3840a)) (q (w 0x295610c825c94a7 0x1f2a52bc9d913dd 0x1f3252cc7c90966 0x1e0252dc7cb095e) (w 0x138c2694a5d8296 0x297e256882889a7 0x12fa530c4ad0f91 0xbfc252496592ca))))) (q (q (q (q (w 0xf1c26144a38946 0x2996368870494c7 0x11da533c3e50855 0x181a24ac49506c6) (w 0x10242c34a699166 0x29b61f1847514d7 0x26fe15a89bf05c9 0x10c2537c3650751)) (q (w 0x24fc1734a45948a 0xe34038493f8496 0x291c23c4071870a 0x29c610c858c948f) (w 0x2362539c4fb09a9 0x232c25f4a758b22 0x29e64bb873e94ef 0x120453dc5f308ca))) (q (q (w 0xd5433f4a7d8952 0xcec2814a7f869e 0x13442c34a818686 0x2a1616282e29507) (w 0x16b611a85830b59 0x184623286110d71 0x161c283858f0b79 0x151c2964a8789fa)) (q (w 0x107c4a984c29513 0x17d415b87f29517 0xf5c1e8867e951b 0x13c4286814c951f) (w 0x230435f4a9189ee 0x111c45c85c29183 0xf7c1b348b98a12 0xc8c2184a93860a)))) (q (q (q (w 0x2a5e2408468952b 0x17ca50bca1703bd 0x24b425f4a998e7e 0x19bc38b4a9b88ce) (w 0x9bc0a685a10c76 0x10e445e85c304e6 0x14243e787a907a2 0x1dbc13a85c2953b)) (q (w 0x10c4214809f0866 0x13cc1838a9d0f96 0x1c8438d86dd09e2 0x17cc39d87410e7a) (w 0x131c26887d30a12 0xf3c2b683450b0e 0x12a42fa87d90faa 0x14ea54ec2410fb6))) (q (q (w 0x2a861b08a9f8aaa 0xc1c551c051075d 0x1aac553c41b154b 0xecc1e3873d0e9e) (w 0x4742e188b90e36 0x422554c50904ea 0x2ab60288aab824a 0x223c532ca650d9d)) (q (w 0x1d3c1e3811f14c6 0x2ac604a8aac955f 0x159a559c35f1139 0x4cc2868ab583e6) (w 0xbdc34386c50c66 0x17941fc822d0586 0x2ade37d872d0bbe 0xb8a55cc2190b11)))))))) (q (q (q (q (q (q (q (w 0x2af615f8abb8456 0x26aa55fc0a10215 0x12ac3e589ab80a2 0x130416e85e49583) (w 0xafc55e85e09587 0x142c1e28564957b 0x2b1e0678106958b 0xb9a564c0510246)) (q (w 0x19c40f9856702da 0x2b0425f4acb8df6 0x145417b8485156e 0x1cac36286e50d0e) (w 0xb0c099862d0c66 0x1d3c17382e50452 0xf0c1e383c50f92 0x159c2b483b3077a))) (q (q (w 0x16cc3e787a90f8e 0x1bec36386710bee 0x24ba372c5d51596 0x2b2c25f813307f2) (w 0x1b1c3e787a90f8e 0x2b1a497c3c50786 0x177a563c10d00a2 0x2b0439687db125e)) (q (w 0xef43e483c70e9e 0x144c55a492f8766 0x1a1c36286330266 0x17d43ec843f05ee) (w 0x1f3c3d487c7125e 0x12fc1e283c30df6 0xf1c3a78ac10d8e 0x24be1d983bd0f92)))) (q (q (q (w 0x48c55ac0d1020d 0x1f3402889851583 0x1f6c2548a610bca 0x24bc15f85e49597) (w 0x1b9443d8acb0982 0x1b9639686c70fb6 0x92a497c5a50a41 0x2b2e10183a5874a)) (q (w 0x25d626189750735 0x17ca566c11f0e9d 0x1a7c3818acf8e86 0x2b4e1de856495a3) (w 0x130a56ac1170f19 0x111c25f4ad78772 0x1b1c1de84c295b3 0x2b6e2f9873b0e7a))) (q (q (w 0x2b7636b84cf09e1 0x26362f9898d0d65 0x120c3ed82d10f19 0x1cc454c4adf8902) (w 0x177c571c72f15c3 0x55c13f825a95cb 0x2ba62408a7695cf 0x1cfa575ca650ac9)) (q (w 0xbda576c72f0e62 0x2fc3b746898d12 0x97c577c0a9021a 0x1ab42e084bf083e) (w 0x1cbc398871d0d92 0x10343ed84810bbe 0x1c762c784070b52 0x107a578c58f11c1))))) (q (q (q (q (w 0x177c047872f149e 0x16a43ed84810e3a 0x5c27f471d8b1e 0x4d4497872f89fa) (w 0x13442c385a90ab6 0x4d428f492f85fe 0x251c36f4a4f8ab6 0x251e28484f10be6)) (q (w 0x174a579c09f0edd 0x86c48881370a3e 0x2bd604c876e9223 0x142427888d10b85) (w 0x23243294af78fa6 0x13c2329c24b097e 0x1441e648c9921e 0xa9c15b87c4921f))) (q (q (w 0xef44cf4af9855e 0x47456d499f8a12 0x4745454afb8962 0x4340824afd8122) (w 0x1cb4561856895ff 0x2322561c6c70df6 0x1aca580c509077a 0x2bb42f246b38da2)) (q (w 0x131c5804aed8be6 0x12c4187871d0b0e 0x23c20f471d8a8a 0x43439081090d5e) (w 0x12c42f98adb0e82 0xa7c30787469607 0x19ec542429f8be6 0x4340834b058da6)))) (q (q (q (w 0x196e33e865a960f 0x2c26048826b0749 0x10aa585c10d0211 0x1f22586c429002a) (w 0x1dbc0518a4b15f6 0x2c342198b0d089a 0x2c3e08e8a7695f7 0x441d44b118ede)) (q (w 0xc1c5264b13875a 0x2c5e46584bc962b 0x2c6e5898b198766 0x2c0c08f80490e9d) (w 0x2c6c3e4830f15b6 0x2bec3e58a5b0902 0x1b92581c7d30f9a 0x33c39e878d022e))) (q (q (w 0x70c2f982ab0e76 0x1f44488855b0352 0x12042ea82ff0a8a 0x293c2e94b1d8b4a) (w 0x162c29b8b1d0506 0x10ec2d2876f0b0e 0x175417f87d1132e 0x2c0c2198afb0f96)) (q (w 0x293e3e68afb14b6 0x239e525832511cd 0xc1c3e180a70861 0x1f644cf8b0104d6) (w 0x113422587c90ede 0x267e58688e70866 0x1341d883071191 0x142458983b3079a)))))) (q (q (q (q (q (w 0x232438e87c89193 0x1f2c17f85f50fb2 0x16a42c384c7133e 0x265a38ec5450fa6) (w 0x267c38e88c98bea 0x15142d48587098e 0x1f3452787db0fa6 0x163c2408ae48e3b)) (q (w 0x296c4cfc5a90fb6 0x14d42c38407161a 0x1c762a287cd0e3a 0x1b3c36887370bc9) (w 0x261408b84bf149f 0x12ac3ed878d0a8a 0x2c0e15d829895f7 0x174c14180d51221))) (q (q (w 0x1f442ad81350a3e 0x2bec4cb843b0ede 0x1024586858b0f96 0x11ec2498491080a) (w 0x1c7417f847908e6 0x1f644cb8af09223 0x2c3452c87d30b4a 0x14d41b28587080e)) (q (w 0x12f229ac71d1222 0x42a38ec56514ca 0xa940d14911802a 0x1f44497853495e3) (w 0x24be028874e8a6b 0x1b1c25e8afb878e 0x2c762f9873b0e7a 0x1bec58fcac5156d)))) (q (q (q (w 0x17cc58e873b0e7a 0x1f4c3e787a90f8e 0x2c7c25e4b1d875a 0x1cec39e86c70df6) (w 0x1f3c3d487c70be6 0x2c743e483bd0fa6 0x151424084a9163b 0x1f6c1c3838106da)) (q (w 0x1f4429a83050aaa 0x2c861de8568963f 0x954591c01304ad 0x2c7c23987cc964b) (w 0x14d4182838b0702 0x14643974b1f8fa2 0x8d40a085b1164f 0x2c7c26885870b1a))) (q (q (w 0x14d418285550ab2 0x151458e45358fa2 0xe1c3ed8481163b 0x2c7e254836d0aaa) (w 0x150c2c28af915d9 0x1f6c2ad8481037a 0x15143e88b1f0bea 0x17da57cc4a90a6a)) (q (w 0x2ca657c8b1f8aaa 0xc3c2b28a2f0835 0x23c5774a2f877a 0x170c20e84c304be) (w 0x1c0c39186b10d9a 0xecc577c5650e02 0x265c51787c91626 0xf8420183fd0f96))))) (q (q (q (q (w 0x1f642848b29060a 0xf3c2a287d115f2 0x2be625487d30a6a 0x31406d80f30f19) (w 0x1f6a06dc10d055e 0x14d41e785f514fa 0x2bdc11585a081e7 0x1c5418384cf11a6)) (q (w 0x13436283af0dae 0xf0c17b874f0d0e 0x1f1c1d983c5078e 0x2bbc3e987cf0f52) (w 0x142451787c914fa 0x15b407987d9132e 0x12a41e785450a46 0xff420183ef069a))) (q (q (w 0xe0418283e10f96 0x2be43e985350fa2 0x28be068878c81e7 0x11dc2558b1d091a) (w 0x1f6c1c0836d0716 0xf943e583870aaa 0x3cc3e683e3060a 0x17ca079c7d10a6a)) (q (w 0x1b1438a45559206 0x2bbe28484f09207 0x97257cc17704b5 0x15640a04b1d802a) (w 0x2ca620085a7060a 0x2ca2595c15909fd 0x14d43e88b27964e 0x13f2594c0f309a2)))) (q (q (q (w 0xef438e85070652 0xe041c389310f92 0x15143e8830507ce 0x2cb629a80f309a2) (w 0xc4c2cf89030d1d 0x106c1de83c5045a 0x1cb435684bd0bbe 0x1aec39e87310d8e)) (q (w 0xd3423286110d72 0x156c3e581bd0a86 0x2cb417f83ef07c2 0x1f1c23084a90902) (w 0x15142b687d10f9e 0x13442758535079e 0x1ab62ea85b301e6 0x15642a18af108ed))) (q (q (w 0xf8c18283810716 0x16243e6890389a2 0x3cc2688b290d5a 0x1f4429a85f50fb6) (w 0x1a0e34182f68d5b 0x1f241de88c31585 0xf9c1c083871262 0x11840798545060a)) (q (w 0x17d43ed84810952 0x1e32561c5350fa2 0x130406e810d01f2 0x1a1417b83c306f6) (w 0x8b42cf87130df2 0x1a64363872d0bbe 0x119430886b90e7a 0x71421b8543069a))))))) (q (q (q (q (q (q (w 0x156c3e581bd0386 0xfbc1f0840307fe 0x12a42408ac305fe 0x15142b687cf0f8e) (w 0x16cc07984d1079e 0x14d42fa87db0d5a 0x2c9c2c440dd8fa2 0x1f4406e87cd1206)) (q (w 0x37607984d10a6a 0x3743e88b1f0609 0x184619384fc86f7 0x134430846998a42) (w 0x1ab6283872e8c23 0x5d435cc3270a09 0x134434c84d10c22 0x1c0c358841a8c23))) (q (q (w 0x15942828701060e 0x1cbc283852102ea 0x265c30887c9077a 0x1f441bd83e10f96) (w 0x134429a83cf0a8a 0xdee25480dd01e6 0x184627e88df0a09 0x16242c786ad0b79)) (q (w 0x1cf438d84d11206 0x265c255841b0d56 0xdec3e683e50f96 0xc1c3ec8535079e) (w 0x3cc26880dd0c22 0x2b8433140dd8fa2 0x14121bdc29b01e7 0x12a42f9453591c6)))) (q (q (q (w 0x12f436786d10e8a 0x198e1de84a90902 0x1f6a34cc2b7052d 0xd8447347018bea) (w 0x10cc33187c891bf 0xc1446f8701161a 0x29842f946638fa2 0x12f436786d10e8a)) (q (w 0x298458683bd0866 0x11cc23d88e70f92 0xc1433187cd06c6 0x1b1c4b846638fa2) (w 0x1cec3a7873d023e 0x2c4c2f983b30792 0x1d163e584ab06c2 0x2a3c53f80930841))) (q (q (w 0x220421b843506aa 0x1b1c357869f097a 0x1d0c39e87210e06 0xc3c255873b0e82) (w 0x1f24481c5f3077a 0x1f3c3d487c70e8a 0x1f4c3e8830506da 0x12043e584ab0f86)) (q (w 0x2b8600f806e9587 0x454020876f0e9e 0x25c41cf843b021a 0x1c0c363869f097a) (w 0x12ac39d87430e7a 0x1f2418783bd0be6 0xe341c2878d1626 0xd8c239847b092e))))) (q (q (q (q (w 0xc142558ac30f9a 0x2b0e3e987cb0fa2 0x29fc08280c508d1 0x1c043318ac295e3) (w 0x2842e482569587 0x2c9e4658970963f 0x1b5c31c84cf1521 0x10d417b86870d8a)) (q (w 0x1b1c36e84bd086e 0x1cec3a0873d0e42 0x12ac3e787a90f8e 0x2b72548c3bd061e) (w 0x2a3c2ff850b0d8a 0x106c1aa83d70006 0x1b8434d86ab1102 0x1b3c36386d10e7a))) (q (q (w 0xef418784ab097a 0x1f2454885f28d57 0xdb4291856d0e8a 0x1f2c25582410fa6) (w 0x12ac2f947458902 0x2c4c3e48a910f96 0xd8c239847b070a 0x148c2b687450f9a)) (q (w 0x1f2c3e8830506da 0x2b0c12087d30cc6 0x240c3e146638e02 0x1c063e787a90f8e) (w 0x10a4218809f08bd 0x1f4446f83048e8b 0x1a1e34382f691bf 0x18cc27886c50616)))) (q (q (q (w 0x5a42c38133098e 0x15ac2c7859b0b3a 0x1b8438288bd0b86 0x154436786d10e4a) (w 0xef4284871d097a 0x1b3e1b184728b3b 0x167423d84810f9a 0x1f245308b0d0866)) (q (w 0x1f3c3d487c711be 0x1f44182836d0fa6 0x161a382c6630fb2 0x13c42c788df898e) (w 0x1c8438d86dd117a 0x142439d87410e7a 0x163411a85b09207 0xd8458d45b18b0e))) (q (q (w 0x265c240859d0f92 0xdb43e787a90f8e 0x1f2c25787d30fb2 0x1c143e88663060a) (w 0x29644cb859c9523 0x11ec1c28b130f92 0x2a443e6836308e6 0x1f3c3d487c70e0a)) (q (w 0x1f44182836d0fa6 0x17ca382c6630fb2 0x12a4481c7d31206 0xc1c04c843094b3) (w 0x2c34219845f14b2 0x2842548c6630fb2 0xf245574ac386c6 0x2b763e983611626)))))) (q (q (q (q (q (w 0x1f2452cc30f14b1 0x1f643e9899715ba 0x2b0c52d87cb0f9a 0x1f3454887d10fb6) (w 0xc1438287db1586 0x154a331c6630fa2 0x114c58847058366 0x47c4974a918866)) (q (w 0x2b0e0248108925f 0x47c3a78add8146 0x23c5784b11821a 0x107c1dc83d707a2) (w 0x1aec35784bd0836 0x1cf439887210d8e 0x1cec39f8741021a 0x1ea43e385f314ee))) (q (q (w 0x2bc618784a90f9e 0x28a61ee8a2905ed 0x1afa58dc44b1619 0x2b1c3c646bf8da2) (w 0x130434c81170f8a 0x1cf433e86c70cd6 0x12042f9873b0e8e 0xecc1e685f50fb6)) (q (w 0x1b462308a5b1626 0xc3c440834f0e01 0x1f1410c86d10f92 0x37429f81850d32) (w 0x19f433584810406 0x1d0c381869f0e8e 0x1f6c3e987cb0be6 0x19ae2308a5b0bea)))) (q (q (q (w 0xf0c278855d156d 0x29dc26084370826 0x1b7439d873d0d8e 0x1a662f987410e42) (w 0x1d3c3b78ab106cd 0x119434c811f023a 0x1cc435d866b069a 0x1f6c24085f30e7e)) (q (w 0x1f3c3d487c70bea 0x1f2c2308a5b05fe 0x161c2638b1b0fa6 0x19ae33185a50b16) (w 0x1a66152829f0f89 0x14fc23c8185018a 0x2b4444046bb8406 0xd341b287c9061e))) (q (q (w 0x12ac2d2858b0d76 0x19ac3e68b1b0f96 0x19ae33187d301ba 0x1aae240854f0d55) (w 0x1f4a368c9470fa5 0x153c38e470191c2 0x1cee044840e8e63 0x2bc239fc0f30531)) (q (w 0x1f2c3e98481132e 0x2c4c48783b0928f 0x1d3c556876e921f 0x107c1e380a9011e) (w 0x1b1c35884bd097e 0x1b6c36f873d0e06 0x1f4c2848af709e2 0x1b7e1d98b128db7))))) (q (q (q (q (w 0x48452dc09513ed 0x42a563c76f156f 0x28402b810901ca 0x2bde58284be95e3) (w 0x2b1c048811d0ca5 0x129457887c313c2 0x1f242ea82030f96 0x1e3408b8ae8894b)) (q (w 0x1dbc08e8ae88ca7 0x103c3298089158f 0x251c2408997094a 0x19ac3ec866305fe) (w 0x1f4a252c58b08c2 0x47445c465394b2 0xebc3b783b304ea 0x1b6c0288ab1060e))) (q (q (w 0x251e3e98aaf0f96 0x86c3b78a9d1551 0x1e341198adf0112 0x11ec241840f0be2) (w 0x265c32987c9128e 0x162c26384a50fb6 0x1f4c06e85230b0e 0x1f2c33587d90cc6)) (q (w 0x12961b3853a8113 0x1ea43e386ab0f91 0x178a355c5230f9e 0x1ccc25f8a9701b6) (w 0x36e24086cb0d7a 0x2fc085812101ad 0x29c43b780570142 0x170412f89e104ea)))) (q (q (q (w 0xd3406d87210e3e 0x163c23085810a76 0x12f41a686de817f 0x1af624086cb01b6) (w 0x9d412b80970edd 0x1c7c2e0825f13c2 0x1aac05f86bd0e42 0x10243ed8997133e)) (q (w 0x2242c785a9081a 0x1f6433180dd0ada 0x2263e587d30cd6 0x2abc3298ab10f91) (w 0x1f2c044843308ba 0x2263e9866b0fb2 0x1cc205fcaef0fa5 0x1176284859d077a))) (q (q (w 0x2c3421988b3158d 0x22433182ff0fa2 0x278413a8af28b3b 0x1aae49783ac8ca7) (w 0x22235ec4071619 0x229417146df961a 0xabc13a811d0b86 0x101445985f10ede)) (q (w 0x16a428486df0866 0x1f44044859d0fb6 0x1f6433182ff01ba 0x234a044c7d30cd6) (w 0xc3c22e8b010bae 0x1b6c183890e88bb 0x1f24477836508f6 0x1f3c3d487c708ba))))))))) (q (q (q (q (q (q (q (q (w 0x161c26387d305fe 0x2243e687cb132e 0x117633586630fb2 0xef43c6811712e9) (w 0xd343e480e7061e 0x11cc23a88ef0be2 0x11743ed8491081e 0x1f2c4cb87d301ba)) (q (w 0x19ac33180890f9a 0x143c1da8a2881cf 0x106c278839b00fa 0x1abc36e869f083e) (w 0x1d043a187210e06 0xd34207c5f3061e 0x15b43e787c70d76 0x103a22ec7cd07de))) (q (q (w 0xfbc2b687cf0f8e 0xd3433587d90cc6 0x1a62207c0890fa6 0x163429e8203030a) (w 0x1f244cb840f098e 0x11cc23a88ef018a 0x198c06e80e70812 0x1f2c04487cd0cd6)) (q (w 0x22044bc86dc81cf 0x11743e440bf817e 0x161c2c588ef098e 0x39c2198407080a) (w 0x198c3e980dd0f96 0x2243e6866b0fb2 0xc1c051843081cf 0x1014239834d017e)))) (q (q (q (w 0x19ac3ec87c9161a 0x198c04487cd01ce 0x239a05fc587098e 0x1f3405f840f86ca) (w 0x2c32044c0e70112 0x1af404440bf880a 0x1f32044c66301ce 0x298449b84a9081e)) (q (w 0x232c26040898112 0x17cc53c846681cf 0x1246187839a88bb 0x68a287c30f1101) (w 0x16f2150c2a10372 0x1f6439789970a0e 0x199415b829c8b3b 0x2c342ce871f0e42))) (q (q (w 0x29b406282a50f8a 0x1634101858f030a 0x16a43ed85a5080e 0x198e17f83670b0e) (w 0x1c8438f8327150d 0x161c2c7899701b6 0x10a206dc4a90fb2 0x1f3406d866b8646)) (q (w 0x16943ed866306ca 0x101c2d4840d0812 0x14ec1a6858712de 0x36e04480dd09a2) (w 0x1cf438d83290b39 0x184418388810d36 0x1cba2cec7c90fa2 0x161c2c7859d0b8a))))) (q (q (q (q (w 0x1f4406d830506c2 0x224268853b069a 0x314082408981ba 0x1676183839e81b7) (w 0x16ba331c26505cd 0x13a448445af89d2 0x1476272851c8d33 0x147a28dc4e50a35)) (q (w 0x1394290451f89ca 0x156e273855a8a43 0x65a2d6c4e90b59 0x13842d04197825a) (w 0xc5617583148b43 0xd6a1aec2ed06b9 0xbb41ac435b85da 0x666096819886b3))) (q (q (w 0x168a28ac4dd0a29 0x13842cf45a389c2 0x536095814c8b3f 0xf6a1eec2ef07b9) (w 0x4b40ca43db85de 0x5460958150832b 0xc4a0a7c12b029d 0xbac188431385d6)) (q (w 0x133609884cc8623 0x133a265c1310995 0x26c57344cf8262 0x1a7e2548a968d37) (w 0x255a108c12f0421 0x235447646af8f7e 0x1af609689c68d77 0x29fa36dc4ab1515)))) (q (q (q (w 0x12b44ba46dd85da 0x1c0e2548ae88dbf 0x2a6a38fc2ef151d 0x10ec57e47318952) (w 0x17fe2ff80028e67 0xa301c6030005 0x18ac09940038bfa 0x18ae31681328bfb)) (q (w 0x4ca316c62f0265 0x18cc099462f8c62 0x18c634082f68267 0x17ca17bc68505ed) (w 0x1c8431145f38e8e 0x187e33e861e8c47 0x18a2312c67d0c49 0x1ca436a46298cfa))) (q (q (w 0x19f6394868a8c67 0x18da30ac7290c29 0x1ca431e46378e52 0xe39580028c7b) (w 0x18c2315c72b0c55 0x1c6431646318e56 0x1a0638c86828c5b 0xbda317c6f90c5d)) (q (w 0x1b1430c42f78df2 0x1a0e362868e8c33 0x17fa342c6c50d29 0x1b1434345ff8d8a) (w 0x189e33786268d0f 0x190a31dc66f0c75 0x19bc32f46438cde 0x180e33786028cbf)))))) (q (q (q (q (q (w 0x132a266c2f10999 0xbc426744cb85e2 0x133626d84cc899f 0x133a265c4db0995) (w 0x138c26b44cf89b6 0x16b620085ac89af 0x1242337c3070751 0xad4171449186a6)) (q (w 0xb5e0dc82d68d17 0xaa40dcc1b90349 0x230c338468f855a 0x1b162aa85688d2b) (w 0x29aa36ac35f1625 0x10042c646f987fe 0x7d42b447198b12 0x1ca606481948e43))) (q (q (w 0x1f5454486ef159d 0x190439485f88e57 0x6bc1bc868712be 0x119423580290612) (w 0xe741cd852d0a66 0x22fc49486ef0d7e 0x1ea43e387cf159e 0x33c154472986a6)) (q (w 0x1d0616186048e7b 0x15923a1c3e10cd5 0xf3c46f47478aaa 0x237e34a82e691a7) (w 0x1b62473c4c70b19 0x22942e148ed8c06 0xf3c2c548a585ce 0x243e04781029213)))) (q (q (q (w 0x239e10183cf11cd 0x294a4a3c18b11ad 0x151c57649578406 0x151c36249758faa) (w 0x25e619484308d8b 0xc1c1cd499f8146 0x28a633d82e2938f 0x1b82529cae30bc5)) (q (w 0x1a5417146e18d7e 0x29662b985e28d2b 0xf3c23189c70851 0x29ae0de855a938f) (w 0x1f4a53cc53b0a86 0x24420e4a7f8c22 0x2a3e34386e69517 0x11da54bc36508ed))) (q (q (w 0xf7c5864a9b81aa 0xc1c1878a7e953b 0x11c45894a7f8fa2 0x1a5615a86949553) (w 0x235a557c0a10211 0x412563c5510a9e 0x159256fc0c5011e 0xd342394ae38a8e)) (q (w 0x1a84210839b079e 0x2b9e49988bf1286 0x226a53cc36514f1 0x182c2b54ae9856e) (w 0x442184aed85ce 0x29ee1a98a7a95e3 0x14cc1ce80290e3d 0x1ea43e783530e52))))) (q (q (q (q (w 0x1a8454c86ed077a 0xf3c2144729917e 0x502579c465060e 0x45c4b24afd8fa2) (w 0x1f4c2688a7e9603 0x2241e7841b061e 0x11941ca84bc94ff 0x250c4bb89230836)) (q (w 0xe564998a99117e 0x12f2582c3151101 0xef458b4b1b9246 0xe561ea8394962f) (w 0xc12594c3cf1131 0x1302596c49b093a 0x2cc61de8b2f9622 0x1192599c4c70af9))) (q (q (w 0x13441e7853b069a 0x13b42b24b358112 0x1bec2968b051102 0x22fc46186ed0d42) (w 0x3743ea83531532 0x2c1621c84430a8a 0x18c41cd868d0629 0xb8a59bc443096a)) (q (w 0x5a42df4b39823a 0x265a59dc5130ad6 0xef458b84c11622 0x10740478ac2967b) (w 0x1d3c58887cb07aa 0xb8a59fc4c3023e 0x1654137857b044a 0x23dc0f781f30266)))) (q (q (q (w 0x110c25b89c70d0e 0x11f459f8433132e 0x230c1de8b3d08fe 0x22fc49186b30d42) (w 0x24cc38685f30cf6 0x1f3c3e387a90fb2 0x49c43d88f6938f 0x120c223878d0ede)) (q (w 0x2cf608684c10986 0x271a579caf31101 0x22fc49188c3167a 0x4ca4e3c7d9077a) (w 0xfac2144b3f82ca 0xefc092874e9683 0x13f25a1c10d0982 0xc1c3034b45863a))) (q (q (w 0x22fc4918b30968f 0x12925a4c9971663 0xca43034b4b85f2 0x13445a58b34969b) (w 0x2d2458b4b3588c2 0x2d2e5888a769693 0xd4c5a7c8b10fa9 0x14243e98b37063a)) (q (w 0x1a844c985650a0e 0x10e458288bf159e 0x110c318868d096a 0x11f423f87c70f9e) (w 0x2640814b058a8a 0x2d4e268853a96a3 0x2cdc1a683530faa 0x11fc3e387cf0fa6))))))) (q (q (q (q (q (q (w 0x2d4259bc43908fa 0x104594846b018a 0x6cc43c8353073a 0x2cdc28485650ad6) (w 0x1a844918993167a 0x22fc56788c312ee 0x12d421984811532 0x1a0437a84470ede)) (q (w 0x11fc3e387cf0886 0x265c3eb8b0508fa 0x2c165a487d9138e 0x2cde2e1822b0b41) (w 0x248c59ecb110985 0x2d4658283bd117e 0x2d562d483e10b0d 0x220259bcb370b79))) (q (q (w 0x2d3a5abc41b08c6 0x1f5c3e984cd0e52 0x1f1c3e786870dae 0x1c4c59b8507061e) (w 0x2d5c183830905ee 0x22fc4a188a30d42 0x11fc3e387cf1266 0x2d443e5847d0902)) (q (w 0x2c144e38b490fb2 0x271e04f842e8e53 0x96a2d5c5ab0b11 0x2bf412f865302b2) (w 0xabc16a82d305c6 0x2c162bf87448ca7 0x2d3e1ba83710735 0xe7c1cd802b0c05)))) (q (q (q (w 0x107c03e83dc96a3 0xf645a84b578836 0x1b0c34083090836 0x40a361c48f0d82) (w 0x2d443544b5981a2 0x106c20f807d07ba 0x2d6e1dc830907bb 0xf3c5aec0d108e9)) (q (w 0x4340208b5896bf 0xcac17b4b59811e 0x2d5c1e786a70112 0x1f5c3e387cf0836) (w 0xc141f1808885ef 0x12408346a78fa2 0x15a40d885e096af 0x15e411181330aa2))) (q (q (w 0x144434386d70996 0x164453a8b3b0b7a 0x255449988a30e1a 0x2cee56789931532) (w 0x2d862b285d70b79 0x1f5c17b83071161 0x1f1c3e785231676 0x1f4c49989430f52)) (q (w 0x2d8e16f8a749677 0x6ac099890b0329 0x1334395852f06ae 0x1f542a3856916c6) (w 0x1bb43d487cf1676 0x2b3c4c98a9912aa 0x1a1c31f85090dae 0x141c28985110d02))))) (q (q (q (q (w 0x1f3c244848516c2 0x264c49988a30f8e 0x22fc49184c3159e 0xb7c2b4490b877a) (w 0x45c3618b3b86f2 0xef43d487c70f9e 0x1f3c08b86c296c3 0x140a361c7a90f8e)) (q (w 0x15cc12587c302c6 0xe741838b59083a 0x122c1b88b4f0f1a 0x23642e185070d86) (w 0x17cc32d87cd16c2 0x1a8449988a31286 0x248c2618acf1326 0x1dba5b1c3bd117e))) (q (q (w 0x23c054825f0186 0xd241a3841d0b86 0x2a1c27e83cf0a0e 0xf74268830714fe) (w 0x1ea43e38b630fae 0x1a8449988a31286 0x22fc49184c3021a 0x1f2c4cb890b077a)) (q (w 0x1072054c7290fb2 0xe742968b590ade 0x122c1bc83710f1a 0x1f345b088d90d86) (w 0x2a6437689331286 0x130c56789930d42 0x1b0e1de88bf1246 0x123e34086c1091d)))) (q (q (q (w 0x1f1c3e781171676 0x1f3c08b848e8d83 0xf3c2c34a7f8f8e 0x2d64263841d150f) (w 0xdc43c6839d0a5a 0x163c53f848b06f2 0x1f5c5ad86c111b2 0x1f4c05487d50d86)) (q (w 0x24cc4a187a90f8e 0x264c3508a990dda 0x22fc49184c3159e 0x1f2c4cb890b077a) (w 0x2a639487cd0fb2 0x1b4420d856f07b9 0x2a4275830f117a 0x1ca43ec87a90f8e))) (q (q (w 0x250c1de89970f96 0x22fc35089331146 0x96c0b189e08153 0x2364047825f13c2) (w 0xfcc1fd841d0e02 0x265c49989430152 0xf6a054c7d90f96 0x20e2bc85770106)) (q (w 0xe7c1cd802b06b9 0x11ec1f28b5c87b7 0x2cf2360c48d0f1a 0x22fc49180a9077a) (w 0x242e05389788d87 0x111c3b78b4d0fa5 0x2d1c1ed49798866 0x1a4c25a89790992)))))) (q (q (q (q (q (w 0x10fc3e387cf0d02 0x10cc223876f0886 0x1c3435080830912 0x257c3528933117e) (w 0x1f1c3e784890b22 0x29fe21f84430822 0x2a43ec89790d85 0x15ac1bc870492f3)) (q (w 0x148c59dc5090aca 0x2cf63ec87c70f9e 0x2d661bc83710a59 0x15942b5854b167d) (w 0x20c2ca85b509e6 0x2d64343895f0d4a 0x25e459e87d50992 0x28dc38686ed1326))) (q (q (w 0x29fc4998a99159e 0x10443d487c70f9e 0x10fc22187290152 0x1a963ec86c3096a) (w 0x1f5a4bcc3e51619 0x1b0c21989790d4a 0x2a639487cd0152 0x1a9a352c6050dd1)) (q (w 0xc7421446c386c6 0x246648c84be8e53 0x249425f4a7f8bc6 0x2a60548b48967b) (w 0x3740de82f90ab5 0x2cfe2688b530a86 0x40a190c3210a09 0x58c1904b498092)))) (q (q (q (w 0x162c2f782a896bb 0x2c0615a8b008bdf 0x13445a9837f0949 0x2d8e194842e96c3) (w 0xab415582310439 0x2d9e187841a96cb 0x107a5b4c3cf0835 0x22c43e94b6b861e)) (q (w 0x14ec0cf855a96db 0xc745a04b6f8a86 0xda423b4b7185f6 0x2dae0478b6a86d3) (w 0x40a5b9c21904a9 0x1304020848d145e 0x24a4491808f073e 0xc3c56788bf15ce))) (q (q (w 0x15a40b58514945f 0xf3c2bb85d70aca 0x1b9c51784750996 0x1a1c09080d10c66) (w 0x12243b7878d12be 0x10ec21a8437091a 0x264c49184c30982 0x24cc56788bf0e1a)) (q (w 0x16cc3e387cf077a 0x1f5c3ed85230152 0x10404a8102945f 0x34423b834d073a) (w 0x45c08e878d0ede 0xef45678929021a 0xb8a517ca2f15cf 0xef45934b7584be))))) (q (q (q (q (w 0x125c2498304964f 0x41c006810496ef 0x1e345bdc0d116f3 0x29aa5bec10d022e) (w 0x29ae29d85430716 0x28bc23d8b7d164d 0x18b431f8196945f 0x2c9e0518b628c7f)) (q (w 0x2a4c5bfc31f1155 0x34423a847706c6 0x130c24684330f1a 0xef445f89230982) (w 0x2b9c3ed83930fa2 0x2b9e1de80e69527 0x28bc3e58a9308f6 0x2e0e05181049703))) (q (q (w 0x2c325c2c10d0f96 0x2c5c2198b8508de 0x1f2c549847b1702 0x17d4054446f945e) (w 0xf6c348895e945f 0x10dc18783711527 0x2e061fb83bd0a1e 0x13025c3c31f085d)) (q (w 0x28bc2374b89822e 0x2a3c28a446f8f9a 0xcdc2428489151f 0x15a426084c302d6) (w 0x22fc4c989230aca 0x24042b44b8b959e 0x10443d839d1203 0x414085834d0246)))) (q (q (q (w 0x2e2a5c6c0d108ee 0x13ac1de8b8f8a8e 0x2a42d987c70f9e 0x14b25c8c7db0faa) (w 0x48c5ab4b938bae 0x15da5cbc0d1172b 0x11dc1e7834d1726 0x12343c680d108ea)) (q (w 0x2e661de84c09727 0x1c3437689231726 0x13244998a99117e 0x1f543e68b910fa6) (w 0x293c2604b918fb6 0x41a527c48d0576 0x2e443eb4b9b801a 0x2e5c3c64b9188de))) (q (q (w 0x2e5e1df874f022e 0x2b540688b9b1719 0x1f6c3ea8547021a 0x1041cf4ad5972e) (w 0x2e5e0208106971b 0x264c2a386ad0ac9 0x1f3456a8b909737 0x8bc10f4ad588de)) (q (w 0x58c5c8c25d04b6 0xc3c3e54b9d8142 0x50c00b84f7085e 0x8343e180a104ba) (w 0x17d456a4b9f8406 0x2e6c5674ad58152 0x2e6e3ed83bd0faa 0x1f143c68b9f1605)))))))) (q (q (q (q (q (q (q (w 0x2c0e06280d501a2 0x3445c28b6b0209 0x43425d81170f1a 0x41c1878b8c96d7) (w 0x10cc581810d170a 0x248c5738b6b097a 0x250c51b86691252 0x24cc54c8acf117e)) (q (w 0x1f6c5cd87d30992 0x2e22581c47b0faa 0x2dae1de88bf1246 0x135c56a8a2f1605) (w 0x11be3e687d708de 0x2b56227844b0609 0x14ec2a185590345 0x2c0e28b84fc8ab3))) (q (q (w 0x12f25a2c5171689 0xc125c2c485086a 0x18125c4c45708aa 0x15a4344850d03de) (w 0x1f3c5628abd0aca 0x11ca55ec7a90f8e 0xadc1714b8d87d2 0x2e7e0b58a8e9737)) (q (w 0x2e862b28569066e 0x94a5d1c2b705c9 0xd8c54f425384be 0x2e962838564953f) (w 0x6525d3c5610bc9 0x15da0cac5fd0c7a 0x13f25d4c9330e1a 0x3145bc4bab8a0e)))) (q (q (q (w 0x1b1c35f8b4308ce 0x10ec3b788c3117e 0x12043eb83d5072a 0x1f2a1cac46f0fb6) (w 0x12041ca8b319662 0x10b21cac46f0fb6 0x28bc1ca442d879e 0x11be1a68540872b)) (q (w 0xb4e16982d515f9 0x259257ec11d0e05 0x4742614b43856e 0x26341ea8b66975b) (w 0x2d9e268872e931b 0x2ebe10c819f054d 0x1b0e28b86c3167d 0x13025d8c11d1685))) (q (q (w 0x195c5794bb394ca 0xbd428a4af392e6 0xe0423942f58b3e 0xe141824bb58716) (w 0x1dbc21d8bac976f 0x8641544bad8506 0x1dbc2198afc9773 0x120458b4afd88a6)) (q (w 0x1b045874bbb8866 0x10cc05484530ede 0x2ef61ca8bbb0f9a 0x236c27884c70a75) (w 0x1f4c187841b0d62 0x1a9c1e7836316a6 0x1ac63e6808901ba 0x1bec571c3bd15c5))))) (q (q (q (q (w 0xd1c35887d51186 0xe545dd84330a0e 0xf72358cbbd0f96 0x2c5c35086b3090a) (w 0xf761de830f117e 0x10cc2b687a90f8e 0x1ac45b387d31776 0x1ac65de87cb072a)) (q (w 0x2efe2d382170b15 0x15a42448b5b173d 0x2b8c1ee8b17170a 0x1bec36383bd0a8e) (w 0x22fc35986a11186 0x1f2c35887d516b7 0x1f3c3ed8bbb177a 0x15b42d987a90f8e))) (q (q (w 0x28bc21980a9072a 0x1f542a28b348d63 0x1afc1de8ae30aca 0x141c46188bf0df6) (w 0x28be24083950726 0xef42b582dd0981 0x1f6c2408b30973f 0x10d41a786869663)) (q (w 0xf3c20d8465086e 0x148c26785870dae 0x19fa5ddc4c70ada 0xf5c1dc83b5004e) (w 0x124434f83a107a2 0x1a84240835314f6 0x19fe18788bf0d7e 0x2eec2c78b9f0bc5)))) (q (q (q (w 0xc3c278867f0faa 0x1cb435986bf146e 0x24cc3e986c70df6 0x141c51788c3117e) (w 0xe543d487c70f9e 0x86c484467f8902 0x2de406280cf08ce 0x45c3b7878d050a)) (q (w 0x13045d6843b021a 0xe542e983bd162e 0x230c36386b10152 0x15aa517c8bf0d7e) (w 0x10dc56382dd0a1a 0x2c5c15f84c1170a 0x1f3c59a87d3077a 0xe541c987a90f8e))) (q (q (w 0x22fc35f86fb0d8e 0x163c2ef85450bc6 0x230c396867f145e 0x151c3ea4b358902) (w 0x28bc2c785df166a 0x19fc24088c30e5a 0x2db233fc7db1662 0x1302517c307061e)) (q (w 0x19fc3e683bd16fa 0xf72598c8c30d8e 0x1f5436187d31702 0x1ea43e387cf15c6) (w 0x230c37d87db0ada 0x25e43e588bf0d42 0x19fc3e680a91662 0xf7628386b1072a)))))) (q (q (q (q (q (w 0xbdc34984370d01 0x1f3c2918a2f07b6 0x2af217bc56d0f8e 0x151c5ad8ba1096e) (w 0x1f3c1de82f70faa 0x15b42d987a90f8e 0x230c39686fb0ce2 0x121445f86b30d42)) (q (w 0x25e43e587db0912 0x19fc3e680a91662 0xbde1ee86b1072a 0x45c3c680d3020d) (w 0x17d417b4395821a 0xf9c2c340a98152 0xf762688b4485ef 0x106c33fc34d0cdd))) (q (q (w 0x41a358c3d514fa 0x1192361c0510246 0x251432b841b0cfe 0x29ac17f8b8c8cff) (w 0x2b7c2334a2f94f2 0x43435986bf083a 0xf5438188bf157b 0xd7c3554adf8f96)) (q (w 0x1ac2598c455060a 0x1b1c35984bd0766 0x13f2358c8c3117e 0x2bf456f4b358646) (w 0x1440834adf8866 0x46c3c6874f01a2 0x2cc257ec10d0222 0x1f4457e876f08ae)))) (q (q (q (w 0xecc53b80a90f92 0x1f3446186c7097a 0x10cc3eb87db15be 0x2bf60188a2a95bf) (w 0x2cc63b78433161d 0x2af645f8abd14ed 0x2a443e58b4587aa 0x2e325adc4330fae)) (q (w 0x11544a7830506be 0x1f345488b3108ae 0x2a43e487d116b6 0x6f40d1445795be) (w 0xc94444842e9523 0x2b7e2b182e69113 0xd6a598c3231155 0x41a1adc95f0d22))) (q (q (w 0x2a2a5adc10d125e 0xc1c4554a8b8876 0x22225b6c7cb09e2 0x1b1c2608b7d8766) (w 0x2a43e48b111186 0xd6a5cfc4571703 0x1aac01784c10786 0x10d4363834d08ce)) (q (w 0x230c53e8977086e 0x1f1c3e78a990d62 0xd6e1ea80a90f92 0xd6a358c92f1341) (w 0xd6e2fa87db0a46 0xb0c1a686ab0dc9 0x25d42a388c314fa 0x2a43e4835b0faa))))) (q (q (q (q (w 0xd6e1ea85f50fb6 0x119c26080c516b5 0x2a6446189770d8e 0xec25adc0a90f92) (w 0x2eb64978ba1864e 0xf541ad83b316b5 0x1f5c3e68b9f0f96 0x2e7e1d980e686b7)) (q (w 0x230c3638afb0981 0x2bee05487c9075a 0x2bea517c365145d 0x2a43e48365175a) (w 0x1b94497839495f7 0x230c15b82c30f8a 0x1f243ea89750a8e 0x2bea1cac7db0152))) (q (q (w 0x28bc26a8bad173e 0xd6c5c0839506ca 0x115c05487c90bea 0xe565bb847686b7) (w 0x2d02189c3130835 0x10ba22bc2fb062e 0x1b96219844715ea 0x2c4425f84331111)) (q (w 0x22fc49180a90f92 0x1f141d98b2e8f8b 0x2c4a3e2c8bf1246 0x1ac425f4af586ca) (w 0x1f241ea867f0d8e 0x2aa423b467f8152 0x29fa554c36511de 0x1f6c2c8892f130a)))) (q (q (q (w 0xc64554894f16ee 0x1f341b283a9075a 0x1f243eb87d10cfe 0x106a33fc7cb0152) (w 0xd9447783cf162a 0x19fe58c867e929f 0x2bd41d985090e39 0x1f341b2853b0a8a)) (q (w 0x19fc3e984d5168a 0x1f243e287cb132e 0xd6c3ec87d70152 0x1c7619188e28cff) (w 0x184229ac3230a69 0x2cd429ac5350686 0x29da3e2c7d10646 0x1ac605487c90d62))) (q (q (w 0x1ac24c2c8b7097d 0x1f144cb86b19632 0x135c1ad80a90f92 0x1a3418847c58cfe) (w 0xf0c2c98a7f8c62 0x1f3c3688701078a 0x10c257dc0a90f8e 0x11940518b11879e)) (q (w 0x29a258ac3a9069a 0x1dbc3e883a906be 0x6ac2974b19823a 0x59c099854b0ace) (w 0x16542e184f30d0e 0x14241e283c30b26 0x1ea43e387cf0e02 0x230c38d86fb0992))))))) (q (q (q (q (w 0x2a643768933146e 0x2bec25e47018fa6 0x2db257dc8c30d8e 0x24cc51b87d30a12) (w 0x2bee2088afb0866 0x2bec4cb87010979 0x1f4c26488c30d8e 0x1f6433f87d50f8a)) (q (w 0x12821adc7d706b6 0x7cc302467f85f6 0xd9435547c583de 0x88c10846ab8f9a) (w 0x1341a683ac95f7 0xc5c04483cf14fa 0xc5c0444b15962a 0x1f3458c83e5165f))) (q (q (w 0xd6c45f86bf162a 0x12fc05487c90fb6 0x12f41e3874f0766 0xc6c1d74b199196) (w 0xf3c044892f1683 0x12fc05487c9157a 0x1f2c35584bd0766 0x12f41d984bf1632)) (q (w 0x2a43e4835b1196 0x1ba438b82f48d57 0x15a40b581b10c0a 0x42a17ac22d0aca) (w 0x114c3b746e980ae 0x167a497c11d1112 0x1f2255ec6870e2a 0x2a9a58cc0a9125e)))) (q (q (q (w 0x177c1168abd07ea 0x230c45f872d0d66 0x1f243e387cf12ea 0x1f2c3ea85470152) (w 0xf0c1e2874f1632 0x12fc25e83b3078e 0x15b43ed86ab1196 0x2d4a355c7d906b6)) (q (w 0x2d5406e830506c2 0x37626887d107ba 0xf2c22987430609 0x24bc3a7876f0792) (w 0xf763e8811f023a 0x1aae3ec85f50d55 0x2cfa3a1c37f147d 0xf94207492f86ca))) (q (q (w 0x134429a88b0881f 0x2a5229ac3230fa2 0xc9c3084a3f814a 0x2a9e26887d105f6) (w 0x268258cc5070a05 0x1acc5b44b4580a2 0xebc18388bf1206 0xecc1e3874f00a2)) (w 0x2a43e488cb097a 0x1aac3588b4b0f96 0x6ab86b6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950939722170378),(56,8154384215269987958920),(65,916177787583101432530488442964),(68,8966176081197418266670),(84,95663820496942),(95,121510465020114),(109,10738647067),(110,5132066197314351288388645507416110),(115,51683221176352),(121,2580574),(153,14905419600110310195234),(166,1324087980348211239),(167,1324114368627277863),(168,1324114369164148775),(188,7933032294136094572686),(202,2028384577127457100133599765872650),(203,10994736874783114616842),(204,10994736881380184383498),(220,128655545450667),(223,103915594293390),(254,11879694480),(255,102815746965555),(264,282280554095039643588122443794),(297,824250001340702771),(335,423370803921633306),(336,103915862737067),(361,9334903777295393333294),(363,1135011022027186332),(378,61146921984970995917620141765129904162),(379,9003105606939157643476),(392,1468220762757857351),(393,6937391252185562137352696987500616),(394,1468229559387750471),(400,127008761258150),(418,1139545412208287850),(428,12175256455500821782538),(429,1089966773644263470),(430,12175328519691929477130),(436,8634067138824441004186),(445,423371354281426970),(456,175925618925600),(458,8412701696994047139994),(466,423369154989801494),(467,10738671758),(493,6775141880085588885621298107613254),(494,616567590331025115406955560993),(519,1094503916765896911),(534,972895730300797011),(555,8929206035155875651785),(558,423388948615282714),(567,1062978719843696715),(583,2515266406971510306941989988876316),(584,826976288808761382545797021775),(586,1139539913039519898),(593,138553297944732),(594,8707921672962785788108),(595,1135028616361025692),(613,194620672491619),(614,194621209362531),(615,194621209395299),(617,15705358563),(618,16242229475),(619,16242262243),(647,1504258906229694538),(650,13282196222757367775272),(653,136355080093896),(654,136355080093864),(655,128108541313192),(656,136355079848104),(666,614091710400100369441133805614),(681,2515288693821595292415957181939756),(682,3022942),(684,8670987640872774353070),(685,138554371571884),(718,12323321309246243069966),(719,13724918087124272185396),(720,13724936101522781667380),(721,13724936103172250435636),(725,1139544311555596466),(726,136355885244595),(727,1135041812513849524),(728,76171477315282266889027794),(759,76473524203656097062863002),(761,3539038),(764,1751936541212688394),(765,3121521),(766,14315123789751604543522),(767,1823994135250616330),(768,1585318751786704913),(769,1842008533760098314),(770,15089887040847405711394),(771,118761685827737),(772,3449143),(773,3023169),(774,2842939),(775,3547451),(776,9150625517433353994438),(778,3186959),(780,3318031),(781,2515288693821595256373964144181282),(782,3514641),(783,3547409),(785,3449113),(786,3547417),(787,3350811),(788,3547421),(789,14499591230488700059682),(790,14647165183078376472610),(791,14794739135668052885538),(792,14499591248083033849922),(793,3187043),(794,133606032556210),(795,3186983),(797,3350823),(798,3186987),(799,2150183021712667094620374800023562),(801,3350827),(802,3023121),(805,2482270),(807,3547439),(808,118209782169742),(809,435603471179936920986525930695827493601312),(810,35063091889287158724706342),(811,3383643),(813,3547447),(815,3350841),(816,3383611),(817,1441182120549810201),(820,3416379),(821,1040450275608510671),(823,114363102478407),(829,3547457),(830,3187015),(831,995415378108162204),(832,14647165200672710262850),(833,3318087),(834,3318091),(835,14942313105852063088706),(836,15052993570294320398402),(837,1441184320109936669),(839,1053945129088696474),(840,3187019),(842,423370804324204573),(844,1135043461982617785),(845,12282306713),(847,1558314196654440474),(848,3514703),(850,13318999609771288756258),(851,73450914497703847856029742),(853,783678018383708206),(854,15503999081),(855,614054529363309102598229131288),(857,3514711),(860,127008761307302),(861,12987489730268840796240),(862,264949393987766175309473579026),(863,3514715),(864,73450324183862592932651054),(865,113809990828177),(866,563008783602286640),(871,1058466873409683661),(872,69519654639768265759965230),(874,120410483581133),(877,3247018814125625311254),(878,247615514018881117783834509330),(879,3246987288378746650656),(880,2941275),(882,7932991760086959071278),(884,13892796566),(885,3383659),(886,3416427),(887,3481963),(892,133605831188693),(894,114363102060686),(896,4665385048547804786259861504139310),(897,68725584363552),(898,2515288693821595292415957181939761),(900,3383667),(901,3416435),(902,3449203),(908,133605831123122),(910,1040449725382910119),(911,247615514129579597174357114890),(912,202317387923473),(916,1040450275608510665),(917,70728580477397293444186158),(919,15571149026),(920,3394610785512663023642),(921,3468379743010140119065),(925,73752592536779443454320793),(926,103366643826845),(927,423371354281492506),(928,123617277192007761833295906),(929,1026942225639629000),(930,74961333870937287085834423),(931,59380607991888),(994,1842027226665984034),(1083,1094495120471548102),(1084,13429788191944845393964),(1085,11678122033),(1086,1094477526137757846),(1087,1504246261309063238),(1088,183623744045126),(1089,196819561537603),(1090,196819561537571),(1091,68916704768359992030445718),(1092,118761685909711),(1093,113813011112078),(1094,136349106503729),(1095,13577587343758350671952),(1096,3383655),(1097,2941249),(1098,2941231),(1099,1058448728514674830),(1100,118761685926041),(1101,51681073430560),(1102,932357836364718222),(1103,932357836364963985),(1104,238048025903136),(1105,3449209),(1106,4464580488581228134432),(1107,3088753),(1108,1058459724436398255),(1109,14497276102),(1110,14497276111),(1111,175925618802705),(1112,1094503917638443206),(1113,1026940026482163865),(1114,3383599),(1115,3088737),(1116,36573806496004065898790937),(1117,1094478076094898346),(1118,1693419988130259032),(1119,3506270),(1120,2842718),(1121,3383390),(1122,3088478),(1123,36573843362457421347078166),(1124,1139528365146578990),(1125,2891870),(1126,51682952740896),(1127,11142297321521979711530),(1128,3088743),(1129,134156726853715),(1130,14631485535),(1131,2028448957264014187371642338213922),(1132,544999332895195192),(1133,3481959),(1134,8412692695292820635790),(1135,51680804995104),(1136,544999333499224152),(1137,114363102445735),(1138,1040440377856114857),(1139,133597307232307),(1140,2213825487468602064910),(1141,11142315338119512449038),(1142,1598814153882091530),(1143,1058466873409683663),(1144,1026937277300465809),(1145,118211594543305),(1146,13577348622738778431536),(1147,15200662103973997969440),(1148,13355974798),(1149,127558852591791),(1150,13960339654),(1151,1396182408629731366),(1152,184175446065200),(1154,544992186069549104),(1155,1441220604195176496),(1156,134156727500883),(1157,127008023134391),(1158,118211527385238),(1159,87971266150423),(1160,13355925646),(1161,1445688469694529562),(1162,7490080713748104462364),(1163,1044962122311065775),(1164,1715923141249400864),(1165,118208238665881),(1166,6457081086411386044494),(1167,113811198836890),(1168,7933005263191407755400),(1169,3514721),(1170,2892097),(1171,1445707163607105568),(1172,3481935),(1173,2744623),(1174,2892123),(1175,623995230714383413839350054958),(1176,1040449725382910154),(1177,3440734),(1178,3481903),(1179,117659421892654),(1180,981902378725531702),(1181,15369715807),(1182,3383607),(1183,2066283061725987340310),(1184,1445686270402805782),(1185,3449175),(1186,3383639),(1187,145657470096019569166547312004427082432546),(1188,423364756406321166),(1189,1117010367546572857),(1190,1040432131183337622),(1191,846822019380656262051374235735),(1192,1117010367546597430),(1193,2892119),(1194,3416445),(1195,134156726853683),(1196,1121496924475826326),(1197,113811266068650),(1198,963869287847886934),(1199,14315123807345938333762),(1200,1135006073687965820),(1201,16309330098),(1202,3468402265405652336672),(1203,120409073827982),(1204,117660227199034),(1205,1062978718233223343),(1206,113811198787734),(1207,1094504467595583658),(1208,1585317652208418848),(1209,3383631),(1210,70728580477395094286598190),(1211,3416411),(1212,133605361385687),(1213,1044962120432017583),(1214,1040432130981970062),(1215,138548934582331),(1216,563001633689305117),(1217,1089973374874959933),(1218,1697908742739918880),(1219,1135035759427665981),(1220,116560246309013),(1221,16309330130),(1222,34760417766588171598618703),(1223,114912589840528),(1224,977394931881607310),(1225,3481969),(1226,233653200879664),(1227,1117010367009726510),(1228,138554371612844),(1229,14295900304),(1230,13872514559911175847992),(1231,15503909074),(1232,127007553347726),(1233,1441182670238515217),(1234,120410080493651),(1235,120406858686539),(1236,128657491894475),(1237,118211460325521),(1238,86321998798998),(1239,118208037339289),(1240,136351858475181),(1241,1053962723422486682),(1242,7933032288087505485960),(1243,8486484158686758821927),(1244,103366643761203),(1245,1855549573843058744),(1246,102816753819802),(1247,2176941007069522403354),(1248,2176968029766798254106),(1249,2028404386284037923462673126932490),(1250,247607957051759260403119570954),(1251,972895730301067417),(1252,837748151007264784),(1253,1697887849535651878),(1254,37783396492985340583673906),(1255,1117021357562339383),(1256,37781108790450133814878222),(1257,13651153631026661179442),(1258,1914056233065988134),(1259,128655344148651),(1260,2580783),(1261,136349642858551),(1262,2213875032012305465370),(1263,9150422825756194070571),(1264,819750797813686318),(1265,133054732320863),(1266,113261912252470),(1267,136353267253343),(1268,138552290541663),(1269,120960977617083),(1270,14631419999),(1271,11585073224686030372890),(1272,11142297321521912561678),(1273,963853888912826423),(1274,13208332681418425950255),(1275,13892845718),(1276,31133455732197912253710374),(1277,1058466322848465038),(1278,14362984543),(1279,129206979223647),(1280,1441218404903419936),(1281,202317119217681),(1282,1693419987257720888),(1283,184175177629744),(1284,1058448728581857422),(1285,34758794281953104350126106),(1286,1360165705768886314),(1287,13651108582383788974135),(1288,9335079442422691348680),(1289,1445686270402904086),(1290,284758551601674732553099362330),(1291,96218677321870),(1292,11585073225236054728730),(1293,13355929156954310008879),(1294,1950091627960090666),(1295,100065155473462),(1296,113262180687930),(1297,14630903903),(1298,126457662455903),(1299,1117005963661353015),(1300,238048294404128),(1301,2028463814962558657141726528421898),(1302,1711436585058926652),(1303,76171255918323485374070991),(1304,13892903066),(1305,972895730905194646),(1306,1657393389530382384),(1307,3449191),(1308,1040449725315760270),(1309,118211594215574),(1310,14430126247),(1311,1040449725517127863),(1312,114363102478511),(1313,118761685573782),(1314,118211594494102),(1315,120410617782426),(1316,99517681959056),(1317,118211594543254),(1318,13893189830),(1319,37782916783059432370339869),(1320,113813011087535),(1321,563013731404709948),(1322,1094477526070509718),(1323,11179244855064420237338),(1324,114852565067372739238002739),(1325,13892845721),(1326,8486186851289478258712),(1327,128656685744223),(1328,113261375381550),(1329,1585318751786762257),(1330,3023201),(1331,1094495120471548054),(1332,1026938926232289433),(1333,1135036313882042570),(1334,1094498968963555482),(1335,1058466322915647686),(1336,1094498968359362743),(1337,133056142303399),(1338,4612231017210527285304),(1339,51683221241888),(1340,9298217483321558556876),(1341,3948026620722459328591),(1342,68725584314442),(1343,247614002861602096447494873154),(1344,127007620407462),(1345,1099011915513651410),(1346,1441220603993653277),(1347,134156727894099),(1348,1630371791766306890),(1349,12617996332616565317657),(1350,1121496366867505206),(1351,2434149150677748508063339809095720),(1352,130304611565739),(1353,3724368744495445259213762556098501381221564482),(1354,1040449725517127830),(1355,1058466873409659034),(1356,3407966),(1357,120960977551547),(1358,120411020517589),(1359,1139539913509396685),(1360,1139539913509298381),(1361,114363102445713),(1362,114363102011463),(1363,614091710400100368341622177838),(1364,1058466873409667279),(1365,84122707042446),(1366,113809722359953),(1367,12282232974),(1368,13892788369),(1369,986402131606118542),(1370,120407261945998),(1371,13892821145),(1372,1099011914909311159),(1373,1441216206215749664),(1374,2434178864865468816033824912195636),(1375,12282183822),(1376,120407060521102),(1377,10738647185),(1378,202317388111945),(1379,2535571101611267883558907536539682),(1380,113812004118673),(1381,806196014104371222),(1382,95667175669793),(1383,3473502),(1384,2744414),(1385,202317388120143),(1386,1121521666105204940),(1387,12986931214640310984736),(1388,12987052815129656950809),(1389,51682952732704),(1390,14429716625),(1391,1441209610555293728),(1392,7674566194725924225164),(1393,1657393389530579023),(1394,563013732344250460),(1395,51683221168160),(1396,563001634427633696),(1397,194071050911824),(1398,468418345470132256),(1399,1612355193965133894),(1400,118211594076303),(1401,1022603762376506637685833195594),(1402,129207314809039),(1403,37782400265222567093338141),(1404,824256049930616982),(1405,282280554205729115229634494482),(1406,2028463814962558657141726528421931),(1407,10335993889),(1408,3468402265405585227805),(1409,1121523315976511686),(1410,5030644245775483433262286930231479),(1411,10335928353),(1412,4464535452035131523097),(1413,10067492897),(1414,14497276114),(1415,51683221241881),(1416,118210788769875),(1417,13960339658),(1418,31607682767723549204189013696351035510807688077358),(1419,51683221241935),(1420,127006881923177),(1421,1932095923363184720),(1422,109413689344166),(1423,136905640829106),(1424,202317387915312),(1425,101167352135847),(1426,12349530290),(1427,15503917271),(1428,118761685459027),(1429,1044962122311065769),(1430,1139536064882999453),(1431,601709891417642994494652923950),(1432,127008090284239),(1433,1666456664415027250),(1434,1044962122311327951),(1435,931043344219167655751412547668),(1436,175925887434777),(1437,500916249595990120877827675837286534676546),(1438,1445707163607171104),(1439,76171292811814380431065134),(1440,114363102470286),(1441,37782400265222567294795808),(1442,127007553347729),(1443,118761685459015),(1444,87971266216081),(1446,127008090284185),(1447,12322848430735546228806),(1448,8296332500252484433236495423520786),(1449,1094504467595583690),(1450,1139544311555875029),(1451,10738679953),(1452,1630361895557636173),(1453,52591741555503425496154158),(1454,127008761258167),(1455,120960977182803),(1456,73450951463264434129682638),(1457,127008090284182),(1458,1089973926376063130),(1459,133606435258599),(1461,51683221168157),(1463,9298217483320551882939),(1464,8929264583050610270409),(1465,1094477526137757862),(1466,175934276075552),(1467,1026942225773822109),(1468,1310874),(1469,14698152093),(1470,118761685901393),(1471,14497276105),(1473,14429716634),(1474,12987070829527831322704),(1475,118761685852310),(1476,1121521666105114777),(1477,2535598338710648010057051818967072),(1478,8929215044004330766538),(1479,2535598338408416555153394525290528),(1480,1089973376687325334),(1481,503678055072470576502503163324879822626862),(1482,10537353361),(1483,10738679823),(1484,1585318752055582752),(1485,1441220604195176480),(1486,133056410632375),(1488,127007486197902),(1489,1441220604195110944),(1490,202325776760912),(1491,14020088496555651727409),(1492,522480785271013458),(1493,127008761233513),(1495,8966176069101918019757),(1496,37782400265222567294795801),(1497,1661879945720889376),(1498,130306826453197),(1499,1026942225304133832),(1500,1094478076094898330),(1503,1121529911972421813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd411683c31579 0xf7426042f58bbe 0x29f21eec8890766 0x22c428b8089079e) (w 0x24bc1a687cd064e 0xbd2358c7db167e 0x25d446186fb0e5a 0x1f3c35887d50a8e)) (q (w 0x13ac2b687a90f8e 0xf743e58435086e 0x10cc3ec87db1196 0x2af217ac0a90f92) (w 0x17942ef822d07f2 0x1ac6597842887bb 0x2b343e888f11629 0x1ac41f08b7d0982))) (q (q (w 0x103c3e688bf0d7e 0xd6c05487c90f96 0x103e3ed86ab0866 0xd341b28a7d0f99) (w 0x13c418384130752 0x1a1c2ae86d7099e 0x1f3c1d983c307ba 0x10d421b85230f8e)) (q (w 0x240e1e58b409113 0xf3c5ad492f809a 0x2a43e4892f0112 0x1a9a044c11f0e9e) (w 0x13449783ad0792 0x1d3c04487cd06ca 0x28dc44484c1023e 0x15b446189330e5a)))) (q (q (q (w 0x103c05487c90fa6 0x1aac3ed82f51196 0x6c4317408986b6 0x15942b487130a1a) (w 0xfe411683c30b3e 0x1cb456285df07ba 0x151c46189750df6 0xbd43e980890faa)) (q (w 0x1ea43e387cf0fb6 0x17d4355835b0ada 0xc8c30340898fb2 0x16cc4cb84470ede) (w 0xbd605487c90866 0xc14207c3611139 0x181e3e8892f009a 0x1d3c447811f1765))) (q (q (w 0x1ac41f08b7d0c0e 0x1b42303c0a90f92 0xf3c23285250622 0x1524318868d1132) (w 0x14243e387cf0aca 0x1afc46186fb0fa6 0x42a353c0a9117e 0x3141a683ab084e)) (q (w 0xf3c2338465009a 0xecc1e3874f1132 0x181c3ea84390d4e 0x1afc221843f0fa6) (w 0x265c223876f117e 0x2a43e484330b66 0x265c4bc87cd05ea 0x1aac21980890b66))))) (q (q (q (q (w 0x15fc59a408986b6 0x228436942f58cd6 0x15fe1b5893086b7 0x116617c82ff08b1) (w 0x170a303c43314ed 0x1a1c38a466b918a 0x1aae10185888d4f 0x1594358ca650985)) (q (w 0x1414283871d0766 0x2bf2444c323166a 0x1bb44c9852f158a 0x132454c8acf0e56) (w 0x151c05487c70f9e 0xc94526472b8faa 0x22424087cd06ca 0x1f4a447c0a90f92))) (q (q (w 0x135c39585471112 0x2a43e4888f0faa 0x2242408489090a 0x156453c48898fae) (w 0xec40068b6309aa 0xd9423b80d3064a 0x10bc0098504911f 0x135c39587d30646)) (q (w 0x11ec4448433111e 0x12343c68489090a 0x2243ed84810f9a 0x22263eb80a90f92) (w 0x130c3638945129d 0x22423d8aa90766 0x2e2a447c0a90f92 0x1b1c1e38a630872)))) (q (q (q (w 0x1f3c39585471186 0x14ca395c7d50f8e 0x243c20e489d8326 0x1d3c35980510246) (w 0x2a43e4872b117e 0x22243e587cd01a2 0x11dc1b28475079e 0x1f243e6847b01a2)) (q (w 0x12343c687d70152 0x22424084850912 0x1c2c5c9472b8fb6 0x1f542648a990dda) (w 0x1e34068847706ca 0x12043e6847b091a 0x228605487c90112 0x1cac25a8439171d))) (q (q (w 0x1f5444487cb1142 0x1f5c068847706ca 0x1e3423d87c70f9e 0x1f6c24087cd091a) (w 0x1cae05487c90112 0x1f6c24087cd0d82 0xc9c28146c18112 0x23f2450c1631113)) (q (w 0xecc5af841b060e 0x22fc36386b30986 0x1f2436087cb1186 0x1f34246878d0152) (w 0x22423d87db0902 0x243e1e5887a91fb 0x1bec5d285690696 0xc6c01088c30a8e)))))) (q (q (q (q (q (w 0xd7c1f187d5060a 0x1f4423b847506ca 0x34405487c90fb6 0x10cc25a843b0ede) (w 0x1cac36087cb11fa 0x120424687cd0f1a 0xd2e044847b0fb6 0x1842360c3fd07d5)) (q (w 0x26ac3e4472b8bea 0x1d3c26183b30152 0x1f6e46186c714c6 0x1f2a47ec5f50fb1) (w 0x1b943ec47db8fb6 0x2cea4a7c3230bea 0x1bec47e84b50886 0x148c4a787d31186))) (q (q (w 0x11f42ea87c70f9e 0x2a43e480890f9a 0xc8c5b8872a929f 0x23f2395c4330fa2) (w 0x1f4c264834b0da2 0x23f41978a7e91fb 0x11f423f87c70f9e 0x135c39580a90112)) (q (w 0x1f2c3ed894f0faa 0x1f5c1a580a90f92 0xd1c308472b8f9a 0x17d41a547db89fa) (w 0x257c33e831291fb 0xecc552874e929f 0x1acc2618a630836 0x1f2446188bf0d8e)))) (q (q (q (w 0x1f5c39583d50152 0xf144a749758f9a 0x22fc36386b30986 0x2a43e387cf1186) (w 0x25d447e8996929f 0x2932395c72b0822 0x2a43e4832306ca 0xc141af8a4c91fb)) (q (w 0xc8c3e88a3d07be 0x2cd4282871d0686 0x1cac19188fd09ae 0x2c0a38ec0a90f92) (w 0xecc4d048fd8632 0x1b1c261897580ae 0x232405487c91186 0x1c761a5871d154b))) (q (q (w 0x14ec261854515d5 0x2bae55483650766 0x2bac3ea87011199 0x1f242fa87d90a12) (w 0x1cac044847b0152 0x1c743e984d50696 0xe1c18247018fae 0xc1404c890c95d7)) (q (w 0x11ec3e88aa9153e 0x1b92486c0a90f92 0x1f5426486d1060e 0x111c54e876f121a) (w 0x1f5c2fa87d9132e 0x13543e9834b0e56 0x22438084330e3a 0x37606e85348da3))))) (q (q (q (q (w 0x17c41c383811261 0x1d142c288e505a6 0x1f4417c82ff0c22 0x15a2169c3230bea) (w 0xf842a28305121e 0x264c3298a3f0be2 0x130c36986cd0cf6 0x1f44169857f0766)) (q (w 0x1f34241878d08f6 0x3742fa87d90112 0xd2c05487c90da2 0x14d6582861085a7) (w 0x15fc1a0834305e9 0xb4c2d4853505f2 0x37419185f50fa2 0x2a43e4834b0da2))) (q (q (w 0x130c56f85c281bb 0x230c49188a30ce2 0x2784169c8bf1266 0xd2c2fa87d901ba) (w 0x2a43e483230dca 0x3761a585f50fb2 0x13441a28aa705ed 0x14b217ac5f50a46)) (q (w 0x1c542668b370aba 0xf144af86870c66 0x248c45186ed0986 0x22fc4998a9908c6) (w 0x265c17a87d5129e 0x1f3c27580dd0f96 0x175405487c90f8e 0x11f423f86d10ada)))) (q (q (q (w 0x17d43ec80890f9a 0x231459b40dd8696 0x130c1e286870e2a 0x8b42df42f59196) (w 0x181413782e30a6b 0x19c447b81ef03e6 0x1a2449988c31146 0x11f423f84b50886)) (q (w 0x1f4c28482f50a12 0x11f42fa87d901ba 0x1f1c3e787cd08fe 0x15b42ea80890f52) (w 0x2a5206ec34b0da2 0x23cc22f42f58146 0x22cc17a84d316aa 0x17d423988ef06be))) (q (q (w 0x11ec3e8897907ca 0x3741a586d10112 0xd2a17ac0a90f92 0x15aa2bfc2f5154a) (w 0xf1c531865394ca 0xc12372c74f10f6 0xf8c0268ab31206 0x24bc18247018fa2)) (q (w 0x11cc2c3835f0b52 0x1f6428486e50e02 0x1f4444784d30bea 0xd2c368808908f6) (w 0x1f4c05487c901ba 0x232417a87cb0afe 0x1072044c34b05ea 0x14242b540dd87aa))))))) (q (q (q (q (q (q (w 0x474558876e85eb 0x2b3405487c90112 0x230c4dd40898112 0xd2e18b88768153) (w 0x4222bfc34d0a1d 0x61429745a9812e 0xd1c0bd85208da3 0x1c061c1803c8dcb)) (q (w 0x9de28982770b85 0x1c761e285110ad5 0x232395c0c708cd 0x134430847458806) (w 0x7740b084d28e9f 0x28c3f147a98342 0x42a3e7c4ab0216 0x1f3c46147d18146))) (q (q (w 0x17923e9c2e50ce2 0x2c1c3e947d5891a 0xe9c3b847d3858a 0x1faa3ecc10d021e) (w 0x25445b182f585ea 0x10cc3f985f50fe2 0xefc26084c3091a 0x19dc4c987e113ca)) (q (w 0x298a43bc6791246 0x2d8c3f189510956 0x14243f583271322 0x10ba447c7510fe2) (w 0x1f8c21988c5864a 0x15aa464c971098a 0x12343f985f5111e 0x19dc4c983c71192)))) (q (q (q (w 0x1d4443b86791246 0x1dc243bc2e5024a 0x123425f843b155a 0x223e25586791246) (w 0x131c2b785870fdd 0x106c278858f079e 0x1fc44a88509117a 0x12ac44787f30bea)) (q (w 0xc9c19287eb0fc6 0x22444a283af060e 0x223e33a88a30ce2 0x23262fe863d0331) (w 0x1f0a3ecc7d91199 0x23960f081e903ba 0x141c28485030fd5 0x130c36689930ad6))) (q (q (w 0x1f8c25587f112a2 0xabc15587dc91e7 0x24362408b429207 0x2a343f9848112c9) (w 0xd6c261490f8bea 0x2ca4233492f84ea 0x1dc402483a6929f 0x43408f811d0ea2)) (q (w 0x151c29f87ec874f 0x2e8c48149718a8a 0x6140e7490385ca 0x19ec3278903132f) (w 0x120423b87e49207 0xe74260834d08f6 0x43448186a30da6 0x12cc2f94903820a))))) (q (q (q (q (w 0xb14067878e9377 0x19ec5d182e50fba 0x12cc48183a71376 0x17d41d388f29207) (w 0xefc0f389030fe6 0x443f087c30ea2 0x15c02a8049001e 0x240e2088041001a)) (q (w 0x2bda4ddc2b51135 0x12344b249e1891a 0xe9c4664a3f858a 0x2a962fa8950953b) (w 0x1fc2553c1a10fd9 0x7a44b24aa984ea 0x48c3c782c5091a 0x9cc11481329563))) (q (q (w 0xefc54e4ab3836a 0x1f843a88433153b 0x15c0248011085e 0x240c3f18a1f001a) (w 0x287e2fa87f29207 0x14244ca4acd8fe2 0xca426187eb0d9a 0x265658684310866)) (q (w 0x1b340b0899305e9 0x108c05b84c30032 0x30205bc10d0866 0x80409b81770e8a) (w 0x2c0ef81dd036e 0x265405b842f002e 0x2de4818109021a 0x10cc4b9859d085d)))) (q (q (q (w 0x1f0c0218a9d11ee 0x1fc409481f5016e 0x240c084810d0bea 0x2e8c3ee40b780ba) (w 0xf3c23387e501aa 0x114c2fb42f5818a 0x195c17a842b0252 0x130436986c70cf6)) (q (w 0x240c084810d091a 0x2dc3f9878f00ba 0x13dc185895e85eb 0x15c401c80350bf2) (w 0x165c07080df00ee 0x1fbc15d829d0bc6 0x255406a83e50fba 0x1f94314860f1122))) (q (q (w 0x1cc436986c70d92 0x1fac219848d0986 0x5c0b083cf085e 0x7740c28143147a) (w 0x7840f387c303b6 0x1e3c05b87f305ea 0x3143f387ab0fbe 0xd64818109021a)) (q (w 0xe624089271745 0x17d43f88447125d 0x1dc40fa80390fe6 0x33c09087e50fba) (w 0x424086803501a2 0x4c0ee40359206 0x7840f387c300ef 0x37e2688542816f)))))) (q (q (q (q (q (w 0xdd431886130039 0x12fc19a83f502de 0x170c2e080b10986 0x228c3118923083a) (w 0x19c433a8679128a 0x1f7c3f8827505ce 0x10ec08e84ab0fce 0x2ad43c7401d8fc6)) (q (w 0x1fcc3f28965091a 0x742fa890f151a 0x240c255811d0876 0x28c3f180fb011e) (w 0x1fca0b7c0950ee2 0x120c2fa8965058a 0x43c3f1843b003a 0x3543c787e51272))) (q (q (w 0x23c0b787dd019e 0x7604a87710146 0xd341a983b10fc1 0xec41e4836a821f) (w 0x239214ec3af02df 0x7600e89030026 0xa6c15dc18503b5 0x31430781e90f86)) (q (w 0x1e3c3ee82b503c2 0x240c00e81090246 0x123456642f58ea2 0x108e26184c1088e) (w 0x17d43f985610fa9 0x48c3c787dd056a 0x1d44481801d0212 0x1f822cec2f50e72)))) (q (q (q (w 0xb8c309c3bd111e 0xecc2ce87f104ea 0x43409287710846 0x48c3c787dd056a) (w 0x1d44481801d0212 0xbd606a82f50da6 0x292c19284710761 0x279425587e30b3b)) (q (w 0xbd6481801d05ea 0xc9421783fd11b9 0x28243e146239496 0xa760f0829d03d2) (w 0x240c14e801711c9 0x1ce648188e4853b 0x195c3f6810f08d1 0x108c0ed86c70342))) (q (q (w 0x5c0f483bd0f86 0x31406b829d0fc2 0x7840928771021a 0x1ce4091878f0906) (w 0x42417a87e50952 0x43e3a88903003a 0xef4233892d0845 0x188c21587e1079e)) (q (w 0x1fa4219843b0fc6 0x4340928771018a 0x424091878f0906 0xa763a88903003a) (w 0x1a1c1b783730ad1 0xfd438e82770266 0xba415e82c10b82 0x1f9c3d587df04ea))))) (q (q (q (q (w 0x151c553897084ef 0xb1455885e50f86 0x9dc3f885f50fe6 0x228c3988469069a) (w 0x19ec32b899312aa 0x1b1c36686c90d96 0x35c14e84bf0da6 0x1dc406284610906)) (q (w 0x43c091878f024a 0x74084810d0ea2 0xef43f042779206 0x108c1d98612853b) (w 0xad417286791246 0x9dc3f280d50fba 0x48c3c781250ee2 0x4240868751021e))) (q (q (w 0x1f8a087c903003a 0x9de4f284ab0c46 0x240c3f4801d021e 0x240c3f48276803b) (w 0x9de1e384c0821f 0x1fa431180350fc1 0x1c7a160c01d1206 0x119c07080250a9e)) (q (w 0x2554162869f0bca 0x1b1c36486290cae 0x1f9c3d582770da6 0x1e3c06787dc804b) (w 0x1fcc0fa80250072 0xb043f18aa5086e 0x43c00e80c5078e 0x89c108402581f6)))) (q (q (q (w 0x178c14c81ed03e2 0x22ba070c2b71762 0x1fcc2fa87f104ea 0x1cc41eb83d501c2) (w 0x33c09087dd0ee2 0x19ec00e80c50fce 0x1b244aa86d30c1e 0x3ec0878025097e)) (q (w 0x240c1e387d881c3 0x1f8c070878f003a 0x9601280fb021e 0x188c3f083bf0069) (w 0x7448187e9004a 0x298a012c0fb021e 0x9d40fa803586b6 0x17d43b887f1088e))) (q (q (w 0x12043c787f30242 0x43c00e80250906 0x7d443b402581f6 0x1f743c78129056a) (w 0x943f280d501a2 0x7402e890301f6 0x1e3c58087dc804b 0x42405b8ab501aa)) (q (w 0x4ca070c903003a 0x9b41388085006e 0x188403280b1015e 0x1b742ff85f90036) (w 0xec43f083bf06aa 0x11a41eb83d1069a 0x195c07087e50e62 0x1b4c363861f0c4a)))))))) (q (q (q (q (q (q (q (w 0x1f9c3d587df097e 0x7405b808f018a 0x1f8c21d84ab002a 0x42404a87710146) (w 0xd200dc903004a 0x1fcc2fa87f104ea 0x12ac00e80b70902 0x1dc405187e30876)) (q (w 0x240c0128109012a 0x248c531401b8036 0x1f7415a82e50cf2 0x1f9455a80d50f1e) (w 0x1dc4255843b0036 0x2dc05180950fc6 0x7448180250212 0x46404a87708037))) (q (q (w 0x7400d810d0212 0x232c531401b9206 0x10ec083810d0956 0x28c3f180950ee2) (w 0x76481801b0216 0x541d983af0539 0x96481801b0216 0x1e3c00987390fa5)) (q (w 0x41c00e87510246 0x76481801b0216 0x743f985f511e5 0x41c0868739004a) (w 0x42c05180150026 0x28d200dc9030036 0x111c53b401d8c16 0xb8c11585e2804b)))) (q (q (q (w 0x7942fe4035857e 0x9b4171403783c6 0x79409940658562 0xd8444f408583c6) (w 0xaac11882ac815f 0x2de13986048163 0x161a070c4c71755 0x772087c40707fa)) (q (w 0x68415541e38096 0x43e268810e8423 0x77a118c3fd07cd 0x275c0ef4277802e) (w 0x55427f42c183ba 0xbd602d83ae85d3 0x101e29e838106cd 0x224c27944238a86))) (q (q (w 0x184e3538b368c17 0x1ba30fc7e90281 0x14c0ee406f8016 0x7a428488a48c43) (w 0x170c46884f48c4b 0x85c2d385888c53 0x1a9e008842e8b4f 0x234c544471d8212)) (q (w 0x1ce60aa81d88e63 0x10ba3a2c3190609 0x11d23e1c25b0ba2 0x174a3e9c305080a) (w 0x18b434947d58b1e 0x1f66009842e8d27 0x73a43bc14303bd 0x244c172488f8c9e))))) (q (q (q (q (w 0x7840c282b51127 0x227e08681dd03be 0x229608681e1137d 0x83445282bb13dd) (w 0x2346132893e8577 0x10ba469c94105cd 0xffc5db48e58d82 0xcee19d847908ee)) (q (w 0x4c52889ff0581 0x69a479c0a3002a 0x8d410d4903826a 0xeba487c58d0b0e) (w 0xeba489ca511352 0x292c5288887910e 0x28c0844927864a 0x24e602a89fd125f))) (q (q (w 0xf942c382350b19 0x24fe0d689c4846b 0xf9411a821b0b19 0x80c12f89c0846b) (w 0x1dda4a0c25d04b6 0x924513845304ca 0xaec10686650c12 0x28f421783e513c6)) (q (w 0x24e444f8143002e 0x1e5406a87f7018a 0x207c051810b01a2 0x12b44f680550956) (w 0x291c19e87d28577 0x1f4a4b8c4310856 0x745d147d3948e 0x289c4ce401d83ea)))) (q (q (q (w 0x57444f499593ce 0x34407e87f70f2a 0x27b425680c501aa 0x24e615d89e51272) (w 0x279449c80550ca1 0x12ac256881f0576 0x24e60af825a8577 0x267615d805b157d)) (q (w 0x93429984ef0ad5 0x20dc49e86eb1326 0x22bc54086710cee 0x20e43ac83cd13e6) (w 0xecc0f0806b030a 0x77c1a6836506be 0x1f3c52883af03ba 0x28c00a8013012a))) (q (q (w 0x42c086808f133a 0xaec02d84ab020e 0x163450a883a8f9f 0x6140d3813b0436) (w 0x20ea0d3c8390fc6 0x2294101820d0b1a 0x11c426981a703b6 0x294441b834d06ca)) (q (w 0x57400b81610fc6 0x12ac4b48797113e 0x23cc08480d1018a 0xaec02d87cf01aa) (w 0x292c2388a50834f 0x35447981a7064a 0x69e15d805b0f9e 0x1f3e02d80a3124d)))))) (q (q (q (q (q (w 0x20c244fc26511a5 0xaec0d388430f9e 0x4220d3c4ab0952 0xaee46a80a31446) (w 0x1ec10688ed099d 0x92427b818f031a 0x24f444881cd049a 0x52c1738671116a)) (q (w 0x22be08e877a914b 0x44e15a811305c9 0xc9452583fd085d 0x79c08c88a491a7) (w 0x15c557411984ca 0x2140c685fe914b 0x19ec30782e10536 0x27e4371820b040a))) (q (q (w 0x2792042c14b09ee 0x23b6101820d04ba 0x73a479c9d9052d 0x2a4429d492794ae) (w 0x264c501499d8a86 0x15f4281870f0a0e 0x297c2a184c709aa 0x69c3e48185031e)) (q (w 0x249a4d4c9e3095a 0x2e4400d89a903ce 0x11c41f289e311da 0x443ab8431079e) (w 0x4043fb8049001e 0x10415d80c501aa 0x69c3e484ab103e 0x249e0068105095a)))) (q (q (q (w 0x1e5a4d4c3230a09 0x23a441f82b50932 0xd9441c818f13a2 0x26fe0f3847908ea) (w 0x2892493c057124d 0x131c1838329010a 0x278c1f282350862 0x21615a89e51416)) (q (w 0x27724e0c9270211 0x3544b4818f056a 0x69c3e58107018a 0xec41b288390222) (w 0x249c25589fd0576 0x276625589f293af 0x27644eb8ab50f2d 0xaec04a80150ef2))) (q (q (w 0xeb215dc4ab124e 0x1f8a19dc3b10676 0x270425580a10576 0x73215dc9c10146) (w 0x4344a0492783d2 0x270613a86249283 0xaec07d893b0c45 0x3ee15d80fb0b3a)) (q (w 0x7fa2cec5450a7d 0x18f42fe41ff830a 0x275e1758a7e9277 0x7324ecc70b0af5) (w 0x83412449dd8c9e 0x3ee07d87d093e7 0x138c2728b3510a1 0xaa410188d093f3))))) (q (q (q (q (w 0x198a501c10d01da 0x221c54a466383d2 0x2712443c3231472 0x20924e2c2f109b6) (w 0xcfc2174a0b895a 0x4843ca433f868e 0x198c17282b50eee 0x289250ac1e9021a)) (q (w 0x50c0a580190652 0x288e0d380fb14c2 0xaea51cca270109 0x7a444949419282) (w 0x43452f818f056a 0x291e0d38a610576 0xf9426a81a7133a 0x1fdc4a08163147a))) (q (q (w 0x28f423889ed095a 0x3543fb80c51282 0x42c06884ad0f2a 0x28124a0c0fb13da) (w 0x272e4f38a271396 0x1d5c33381eb13a9 0x68c0db807113de 0xd8c2a08473030a)) (q (w 0x8344e58ad5176a 0x29844f689e309aa 0x10cc3fb8a0b034e 0x2852038c0fb144a) (w 0x131c27b86e30cf6 0x291c5118071046a 0xc1c194800b144a 0x298415d84310856)))) (q (q (q (w 0x1fdc4f28795034e 0x27b406a80d11282 0x3ec256810b018a 0xf9426a899c80e3) (w 0x3140688795148e 0x12b43fb807108e2 0x3ec4f6810b01aa 0x28e2038c4eb034e)) (q (w 0x69c53082bb021a 0x1e543d8880b1046 0x12b43fb80c501a2 0x25044f289ed01aa) (w 0x2124e5c0fb0216 0x27b415d810d04ca 0x1ddc4f281a714c2 0x28945b189cb08a6))) (q (q (w 0x1fdc3ca894100e2 0x12b4411880b0f62 0x42c06280d501a2 0x1dda038c0fb13da) (w 0x28c0384085895a 0x3ee28f85d280e3 0x96c21585d113cd 0x15e40a183cf0b22)) (q (w 0x24d438681d30afa 0x10414b86670cca 0x63c15d807101fe 0x199615b81a714c2) (w 0x3fc332800f11d9 0x289426482bb00e2 0x27c410688f28ccb 0x63c15b866513ca))))))) (q (q (q (q (q (q (w 0x69c53080710082 0x269c2be4665944a 0x191c376870b0a66 0x2d92333c4c913e2) (w 0x1044f28667030a 0x298415d807101fa 0x199e4f689e3034e 0xabc0078b7504b5)) (q (w 0x199c07e810d0556 0x19ec4f486651442 0x2bc41e7857d0e22 0x132403882bb01fe) (w 0xb8a476c9e3144a 0x250612f82bb021a 0x17642e087c313cd 0x10bc12f84331282))) (q (q (w 0x14bc0a1801104b6 0x1c6c476818503a6 0x1c2433d864f0dde 0x199c2be87110e1e) (w 0xf3c0d38a610082 0x1c415d80ff15e2 0x19945108a250992 0x1a3a333c9e913c6)) (q (w 0x199451086670406 0x1c407e81a713c6 0x199629189e90576 0x265422986630109) (w 0x192445a88a30ce2 0x10bc4f2843313e2 0x614007801104ba 0x1040868203055a)))) (q (q (q (w 0x28940d38a6101fa 0x2bc41f289e913c6 0x27b403882bb01fe 0x13d419684c48ccf) (w 0x11ec2f28ac70a16 0xd8c042847704d2 0x165c2cc8ad508a6 0x92409882f109b6)) (q (w 0x248c2be857b132a 0x25544518609146e 0x191c324864d0e16 0xabc4f2814b13e2) (w 0x10408682a904ba 0x282c0d38a6101fa 0x27a44f183cf144a 0x199c1f2866514be))) (q (q (w 0x10bc219800f030a 0x3fc4f68af10022 0x11da134c2bb00e2 0x2b541b184c594d6) (w 0x27c432488a3132a 0x298407e804113ca 0x278c5128a0b034e 0x199452f89e909aa)) (q (w 0xaec07f8af107ca 0x15ee21989ed00e2 0x50414089cd13cd 0x15ec12d821304be) (w 0x44217843304d2 0x282c0c2819f001e 0x297c4f489e3079e 0x3fc57883e50cca))))) (q (q (q (q (w 0x199c4f680710576 0x11dc1c5854084d3 0x70c2ad457b86c6 0xaac2bd853d0387) (w 0x297c26a80fd04d2 0x3fc57883e50cca 0x9a64f680710576 0x297c2bd8ad50d4d)) (q (w 0x3f41f284d50cca 0x3fc4f68af11416 0x19522bdc2bb00e2 0x29840a5820d144e) (w 0x3c5c84655834e 0x279c2c886548ccb 0x61447981d28cab 0x52c10686550af6))) (q (q (w 0x288415b866513ca 0x298402089e904d2 0x278c1e78a25034e 0xaec07f8af107ca) (w 0x9a62fa89ed00e2 0x2e4513825b13c9 0x10bc219845f0c4a 0x43417c800f0022)) (q (w 0xf7c51281a714c2 0x1c415d80ff15e2 0x15ee13489e713da 0x29a421989c10109) (w 0x29840868011085e 0x3fc5128a0b034e 0x9a44f380710576 0x4428240858af6)))) (q (q (q (w 0xf9426b4269801e 0x15ee00882690862 0x10c4215831d0fa5 0x140c2e685f68c4b) (w 0x2145b18011001e 0x195615d807101fe 0x1254281833f0609 0x3c00886550af6)) (q (w 0x282c042862507be 0x1c407f80fd13da 0x79c5d140858576 0x1c402b808481ff) (w 0x1c40d3893680e3 0xcfe2ce8568810b 0x61441c899313fe 0x3fc4e8801d0cee))) (q (q (w 0x7ac03882bb021a 0x3fe1e384ab010a 0x22a112c22511ad 0x17c407b8401047e) (w 0x12642a28033137e 0x14c403080d10242 0xad4376861d0f2e 0x23a4323864d055e)) (q (w 0xd9441c818f039e 0x11da019c10d069a 0x20e2030c0d10932 0x6140c78993067e) (w 0xad408988e90cee 0x20fc01980610f2e 0xaec086896901fe 0x12ac03888d513fa)))))) (q (q (q (q (q (w 0xce1e3808503d6 0x24f40e781ff0495 0x252c1738671116a 0x43405087e30bea) (w 0x23c04281eb0576 0x1c446a80d50216 0x44e00a850481ff 0x50c0a584c7106e)) (q (w 0x193c37581d11512 0x20e451a87070df6 0x129a0ffc34d06ca 0x543bc83ab1406) (w 0x11e423b83ff012a 0x2144fe82bb03fe 0x235406a810b011e 0x1c43f18071107e))) (q (q (w 0x35408580ff0142 0x12ac03888d50066 0x15c1e3808503d6 0x15a2019c07113fa) (w 0xeb407fc5450766 0x264c41c89ff0a7e 0x23a433b8185031e 0xaec08682b505ca)) (q (w 0x2140f4807113fa 0x27f44ff833a83ff 0x235406a8835067f 0x265c156449580e2) (w 0x23443388203116a 0x1f8a253c1e90cc6 0x23c253857b8142 0x7fc3fc80d50216)))) (q (q (q (w 0x49409187790f2e 0x434019875900a2 0x1c446a89fd0576 0x2afa019c4ab010a) (w 0x2543bc41ff81aa 0xaa410184a791a2 0x4340ff87e30372 0x6e606a810b011e)) (q (w 0x354085808f094d 0x6e415682030af6 0x69c06a810b021a 0x10425584950576) (w 0x69e03888d50066 0x27fc29f80ff1625 0xa6c0c2818f1072 0x19c433b86611326))) (q (q (w 0x3443cb82b505ca 0x23544fe810d018a 0x12ac0f481a712d2 0x3fe03882bb010a) (w 0x6e6038833f11a9 0x13bc2838501106d 0x14cc2b58143098e 0x22d43758993039a)) (q (w 0x20f20ffc6710cee 0x4843bc82750bea 0x2e8c15a883f0f2e 0xe8c0ff82e505ce) (w 0x20e40c7810d0766 0xcc02080ff0372 0x7a40d38969106a 0xd3415d80850956))))) (q (q (q (q (w 0x20da0ffc07113fa 0x1de43ac81191342 0xad43cb81210246 0x1f8c183880d0f66) (w 0x152c4e24119957e 0x514013807f040a 0xa6c14b85310a66 0x22d433086eb039a)) (q (w 0x1f8c08c82e50ce2 0xd340ff83af157e 0x23544fe810d0676 0x6e441c818f0f66) (w 0x20d4019804101fe 0x12ac0f481a712d2 0xce03882bb010a 0x96a038c1851419))) (q (q (w 0xffc1f440858142 0x81415c829681ff 0x69e02b89a08233 0x6e60ef82a504b9) (w 0x7fe29e83810a85 0x15aa15dc30f073d 0x192c0e9433f8782 0xe8e019808883a7)) (q (w 0x159a24ac3bd0739 0x35415544a783d2 0x14f40e182aa8af7 0x28742f941c383fe) (w 0x220230ec2b70b3b 0x14f41a685451202 0x502312c3bd0a86 0x1ffc0a0464790b2)))) (q (q (q (w 0x195606a82ac8c97 0x254332c0550211 0x76c00781d88ccf 0x133a384c19b0d4f) (w 0x1c6434c470f8c66 0x2e408446998b12 0xa223e1c8990e23 0x9460b9822f04a2)) (q (w 0x13fa3e9c4d10a09 0x8dc153485989a2 0x23460928ac2846f 0xf9a46ac3070a09) (w 0x67416048ed87fe 0x155c29e48f383be 0x24de02a810a9203 0x25060cd81bf0555))) (q (q (w 0x1e9a11bc22f046d 0x1f0a4b4c4810906 0x111c3b547c3812e 0x111c3bd49958f4a) (w 0xf1c45c49979096 0x172c2c349a78236 0x120c3c845cb8856 0x271636c84cc937f)) (q (w 0x23921cdc3530735 0x24da4e5ca3d002e 0x274606789cd8146 0x21324eac055125d) (w 0x278e4b48799091a 0x1b40398389007d 0xd541a7871e8713 0x108e0d0842293cb))))))))) (q (q (q (q (q (q (q (q (w 0x225a4f3c9291101 0x163c48449e98026 0x27b60b081dc9213 0x54c0f149ef84d2) (w 0x75e02581d693e3 0x1da4fec1f902a6 0x14242b34077801a 0x17f2501c1e913ff)) (q (w 0xcc587467d8cfa 0x282e1a98468940b 0x24323a3c5470e8d 0xcf4458490d8066) (w 0x146427f4a0d868e 0x287649581d0942b 0x237a510c3650759 0x1482511c11d04ca))) (q (q (w 0x10ec3c34a258686 0x111c3bc4a278872 0x21ba51cca27107a 0x10ec40f4a4786a6) (w 0x10ec3c24a578eee 0x298610f825494bf 0x29fe0bd817503b9 0x73a36dc30f0db5)) (q (w 0x2b3c1ae89350062 0x12f44af84810d22 0x153c46582ed170a 0x15542b5856909ba) (w 0x2b441ce839f0612 0x2a3a1aec3bd095a 0x155626e82eb0612 0x116e17c82ff08b5)))) (q (q (q (w 0x372348c4250461 0x25446840dd895e 0x124625884909197 0x16c2468c4ab1709) (w 0x12ac39945b19316 0x2a362708abc8e67 0x28fa4c6c4b11319 0x345784a3f822e)) (q (w 0x15561878554951f 0xe2548c4df158d 0x12ac54540398952 0x113e22784569517) (w 0x2e6222bc4ad0929 0x12b458b4495895a 0x29ee2588a7a952b 0xe7a54ec05b1225))) (q (q (w 0x12ac18783bf0086 0x2a9e0ae8b908957 0x11d2558c0130211 0x6d446b4abd88f6) (w 0x2b3626484f2958f 0x1e52568c923097d 0x13d256fc74b077e 0xc842904af7861e)) (q (w 0x142443a4afd89fe 0x25c0824b0190d2 0x2c160d1853c9607 0x212352c6a50a29) (w 0x16437e4b0782ba 0x14f40ff855a9627 0x21942848870962b 0x218c284886c962f))))) (q (q (q (q (w 0x2cbe42e81409653 0x1b6a59bc3530a65 0x68435346db877e 0x26164c285c2967f) (w 0x1a625a0c09f04ad 0xf542bb4b438432 0x18e32280629697 0x502322c4e30281)) (q (w 0x6b40ca4b5b8426 0x18bc3364b5f8062 0x2da628485be8cdb 0x161a5b6c0591741) (w 0x34c23b4b7187ca 0x28b42fd8a3496eb 0x2df602581de8bf7 0x96a5c0cb5b1649))) (q (q (w 0x2c8c5b94b85802a 0x2d6c12b4b8b8432 0x1a225c7c01302ae 0x3412d4b938f8a) (w 0x70429e4b99801e 0xf3c55e4b9f962a 0x96c0ac8b5a9743 0x24242f14ba584ae)) (q (w 0x230c35f872d08ce 0x2444634909917e 0x24e221ec26b087a 0x83412548c7814a) (w 0x5fc00a8ba49757 0x5660ac84ff0a0a 0x5025d2c2cb0551 0x20940a04bad8efe)))) (q (q (q (w 0x209c0a587e09763 0x225644a84f29767 0x2ede3ee818f0fd9 0x9601980250f09) (w 0x45608a81110e91 0x14c25ddc8510281 0x27742f94bbd869a 0x219a5e1c14b1783)) (q (w 0x25c25e2c7f10296 0xa449f497187ca 0x77a49fc1d1039a 0x182c1704bc780aa) (w 0x13cc2c789568c17 0x182451b85bf11fe 0x85c2d549579146 0x24060cf89009793))) (q (q (w 0x2f2e5a185c91571 0x96a5e6c1e905c9 0x82c1274b8f971e 0xa6401681968417) (w 0xe3c2ad4197852e 0xc3c1a98862871f 0x7ea5e7c39f073a 0x99c46f41fb82ee)) (q (w 0x162e10c858a91bf 0x284e1328a130cc5 0x1fe25e8c0331185 0x2f4e10182190c3a) (w 0x1514292853b1071 0x16225eac34d098e 0xcc2638bd3163e 0x20e258fc5f5107e)))))) (q (q (q (q (q (w 0x131c0c2852b0a86 0x2f0c3f14bd3869a 0x7a40198bd3163e 0x207c36a8a78963f) (w 0x2f025e1c3b3077a 0x1f8c0a5803303d2 0x25c02d810897af 0x2f6e59f87f897b3)) (q (w 0x2ce25eec4850d0d 0xd944184bdf84ea 0x1d0615f874097c3 0x1de45f1c8cb0eb1) (w 0xb945ef8be5823e 0x2fa62ea85f697cf 0x2fae0d08b9f0d4d 0x2fb62ea82b70ff2))) (q (q (w 0x4343bc8bd9103d 0xb945ef83bd1296 0x264c33d856b05c2 0x2f6641e8acf0be6) (w 0x11f423283d3099d 0x1bd441886330d02 0x14ec43c83650de6 0x15145ea81b5103e)) (q (w 0x159c1e283c3077a 0x22fc4c986bf0ad6 0x131c419880d159e 0x199a340c0331072) (w 0xf0c56346f3821a 0x1de25efc56b0ace 0x19c2379c11d0de6 0x47c5f14bef97a2)))) (q (q (q (w 0x20f45f78be697c7 0x2fc60678b7897cf 0x2fa43404bf3821a 0x2fd641e850917ce) (w 0x67c5c0c69b1701 0x28a25fbc8350a7a 0x28a601985f30de6 0x1a241e18b3b0981)) (q (w 0x1a225fcc43f0886 0x23342c983c50786 0x248c4518bf9117a 0x2b3c45f89331326) (w 0x1b642678be90066 0x28a413782df0f8a 0x20f43d98833101a 0x28a65fa81e90f96))) (q (q (w 0x16fc5fc822d0c09 0x264c49188a30b86 0xcc56788bf1266 0x28a416e82d917da) (w 0x131c3d98833101a 0x7bc41e85091072 0x2fd40f487cb03e6 0x10fc22186869453)) (q (w 0x2fe60bb8b0697eb 0x76a5fdcbf10f2d 0x6142984bfd809e 0xeb40c28bbc97ff) (w 0x29da5dec05303b6 0x2f7c21f88bd07f6 0x2f64173822904e6 0x1ecc419880d0de6))))) (q (q (q (q (w 0x24cc45185f30cf6 0x20f4284856b078a 0x170a5eccacf1326 0x300e1738c018976) (w 0x96c602c0970ef1 0x1f8c601825f04ea 0x1f2c0e681430296 0x159c2b5852717b2)) (q (w 0x24d44c9883d0a12 0x228c2f9867b159e 0x149e51480331266 0x1684603c7c50e2d) (w 0x170c2df843f045a 0x15245fa4c0985c6 0x2b3c4c98565119a 0xef45de881e97eb))) (q (q (w 0x4cc5fa83b30ac2 0x1d643798c0904de 0x7d40f781f30f96 0x228c29381e103d2) (w 0x17cc49986ef0cf6 0x1ecc419880d159e 0x20f42848a290992 0x149e2fb80330baa)) (q (w 0x28a6086811717f5 0x2e2c4a54bfb85ce 0x2fec3fc4c0b84be 0x28a41714c0d920e) (w 0xaa406a83e6981f 0x304e01481989823 0x13bc0e88551039a 0x2f9260ac56b0ad2)))) (q (q (q (w 0x305e5d18be5823a 0xf4c5484c19907e 0x1de453e827104da 0x2f0c1e28bf71062) (w 0x159c2b5854517aa 0x131c12f87b3101a 0x20fc46186fb1076 0x9b629380330bea)) (q (w 0x207c1e9c69f17c1 0x150c0e18625018a 0x13bc0e6818517a6 0x2fac3e5883f09da) (w 0x189626385270bea 0x151429e818517ad 0x1afc312856704da 0x1bec2f988bf0c9e))) (q (q (w 0x2fac3e580331186 0x9b626385270bea 0xf3c0c28a7117ad 0x20c42a28a7d0a7a) (w 0x30543128bc30ace 0x22fc37d864f0d7e 0x1f2c58f88c30be6 0x133c36c864317d6)) (q (w 0x30643fc826d0ada 0x2fbc60684c70066 0x20e429385f5107e 0x18965d380e684db) (w 0x2a4258fc8c30e5a 0x614197861d0412 0x15145ea853d1102 0x24a426387b3101a))))))) (q (q (q (q (q (q (w 0x17d441f8033159e 0x13b454942098a4e 0x207c1048565158a 0x20cc406883b145e) (w 0xcc56789291326 0x17d441c88311786 0x65a104c4c70a4e 0x1b6432187c50446)) (q (w 0x2334104856d099e 0x122424288311786 0x17cc3078b1f0902 0x7bc01987b31066) (w 0xb8c5f587f903e6 0x1f2c5f686f317de 0x17d441f826d03d2 0x82626388390a4e))) (q (q (w 0xadc5d184b91459 0x1bec51a872d0ce2 0x7dc0fc895c84db 0xb6c38144ed977a) (w 0x151c2408a2d07ba 0x9841f788d6945f 0x2e2c18d87e3060a 0xebc51788310daa)) (q (w 0x7340e881890082 0x1fe42d384ed0f96 0x143440f875904da 0xf0c1de83c709de) (w 0x159c562825f0766 0x193c3778c0d146a 0x2b3c33886fb0e5a 0x20cc40688c30be6)))) (q (q (q (w 0x16cc26387b3106a 0x17d441f85470066 0x824264883b0a4e 0x12141158a8c8637) (w 0x28b42f082e30912 0x121434444ed8a8e 0xfe454646d58912 0x39c5728a770786)) (q (w 0x13b415f87c50daa 0x19c437d872d158a 0x2ef2276c5471186 0x167a517c81f0766) (w 0x13b25d3c22b180e 0xc6c0f487cb0de6 0x20cc40682090992 0x20fc01985b30f66))) (q (q (w 0x1aaa104c5270bea 0x61458a431b8b1e 0x742293c1a909db 0x2b5a355c1cd1826) (w 0x12245ee4ad78886 0x2f0e5f78c16977b 0x26c12d4bd38ff2 0x1de45ebc16317ab)) (q (w 0x98c13887e317bb 0xb9415f82c30c0a 0x1ecc4198c0d04be 0x2f4c5f78be19452) (w 0x82426586d9106e 0x2fac0f487ca97a7 0x88c07981969827 0x1f143e586f305c6))))) (q (q (q (q (w 0x20cc01981e903de 0x3ce15b86430f66 0x132c36c8bd317de 0x304c3fc4c158412) (w 0x20e42ea84c7182a 0x15b45304bd397a6 0x304e0b086b894c3 0x2f4c60acbd104d9)) (q (w 0x1d1c19b88cc982f 0x8ac3e286d5078a 0x1bcc51685e105c6 0x20345e880330e5a) (w 0x1f2c2a387b31066 0x240c0ec4c1983d2 0x306460b490395fa 0x1fe415b8bef17a6))) (q (q (w 0x28a460c82e4982f 0x2bf409a81589837 0x1dc49c415982be 0x2fbc60d8bd2983b) (w 0x5b43524c1f982e 0x303451a8567078a 0x30862a387b31066 0x28be24a8a2f0981)) (q (w 0x11ec2408b751061 0x614298834d145e 0x7d43e587590d4e 0x1bbc61081e103d2) (w 0x1bec5148547159e 0x16cc5e880330d8e 0xb0c16287970bee 0x2fbc60b8c1f057e)))) (q (q (q (w 0x2f4e5e985d50412 0x30720a8c1510399 0x57c57e817b02fe 0x20dc2638c17922e) (w 0xb9a60fc5f50412 0x307c4a58c2197de 0x2f4c41f86f30bea 0x24f40a788fe9847)) (q (w 0xac410282e30ce2 0x18ec61181f30f8a 0x1ecc41984cb0db2 0x1bcc0e3883d0412) (w 0x17d460f894b0fc6 0x271231dcbd3107e 0xac40a187c513e6 0x19c40f082e31206))) (q (q (w 0x24cc46188df0c12 0x1f8c4a5863b0a46 0x1ecc41986f3183e 0xcc1048837098e) (w 0x2f4c41f85f5107a 0x17d45f3463b8ff2 0x20fc31d87cb03d2 0x144c340490397a6)) (q (w 0x240c15982b10c0a 0x1ecc41984cb0db2 0x1fe42fa883d0412 0x20fc31d87cb03d2) (w 0xc9c40f468197a6 0x13fc283856b077a 0x193c0e681430a0a 0x63c46185f30df6)))))) (q (q (q (q (q (w 0x18ec3e581e90d02 0x82441b84c70ff2 0x2d74182463b8066 0x1a1c40f83ef1542) (w 0xf0c1e283bd1296 0x2f4433888f717f6 0x131c41a8833101a 0x17d441e8033106e)) (q (w 0x2f4c41f863b1452 0x82426586d71072 0x7a459f87ca8d03 0x18ec41c868103c2) (w 0x10fc2c985bc8d03 0x58c27f46d797be 0x9cc41d86d70a0e 0xf14605894b04de))) (q (q (w 0x1c6c47b8bfb05ca 0x20345e886710df6 0x20dc26387b31066 0x17d441e80330412) (w 0x2f4c41f863b1452 0x271631b814e9207 0x8b42b885fd11fe 0x7a40f78c090b7e)) (q (w 0x89447f4b5d83e6 0x23340a18371087e 0x158c27f8a2f0a62 0x2d7428385110abe) (w 0x17cc567865b0dde 0xcc3d98833101a 0x7cc0f786811452 0x61438d86c70fc6)))) (q (q (q (w 0x2f443388c0f0d4e 0x20dc0ac894b107a 0x17d441a84c70412 0x18ec0f081f50eb2) (w 0x20fc48181e90f96 0xac405b415997a6 0x7a417283910566 0x13fc53f8afc816f)) (q (w 0x73429386aa8413 0x149e21f8686844b 0x245c0af85cf0109 0xcc5f6889a8c77) (w 0x1a0637985f5107e 0x122424283bd1455 0x28d456280310902 0x264c544852f145a))) (q (q (w 0x19cc33b86eb12aa 0x151c15b8ba304da 0x1434018819484db 0x2a2429782bf0586) (w 0x1bec37782e50ace 0x151c4618acf0ce2 0x20e431d883704da 0xcc41f86f30d02)) (q (w 0x1ecc419880d0bea 0x20c2018c1c702b2 0xcc5ec419588e6 0xc60188c17106e) (w 0x9b62fa8c15107d 0x14bc131826116bd 0x1bbc60682e51512 0x20cc4618acf0ce2))))) (q (q (q (q (w 0x9b42a381590f66 0x20fc37986811072 0x1f8c0e385f50066 0x18ee01988de84db) (w 0x1f8c136883d0de6 0x15e441d40318062 0x9545b9820304db 0xb940a1825f0bb2)) (q (w 0x1c2c33881cd181a 0x2b3c54c88c3126a 0xcc57487f902b2 0x151429e818517ca) (w 0x110453b42558f96 0x19745de868704f2 0xafc161862b0266 0xb9419a83c302da))) (q (q (w 0x19c42b38569181a 0x203456788c31326 0xcc2d987b31066 0x90412a865d97ca) (w 0x34c34f883084ab 0x150c0e1834d018a 0x9542fb46818baa 0xb9212ac5d50062)) (q (w 0x230c3bc867117c6 0x240e01987e31446 0x25742ec85a704d9 0x1cbc28385190ace) (w 0x52c121819f106e 0x25dc38582250d02 0x5642f98a990c9e 0x1bec01987e30baa)))) (q (q (q (w 0x1f2c41c87f917a2 0x303413185fd0c7a 0x1ecc4198bd10ce2 0xadc16182bf0fc6) (w 0x89648182c50f2e 0x159a136c0d3152d 0x17da2ecc5bf0bb2 0xc441c8255044a)) (q (w 0x19742fb42258baa 0x90411285470baa 0x2b941fc8a7684ab 0xf140998bbd0d0e) (w 0x98c13082c30786 0x28a46068c1b146a 0xcc3fc86710df6 0x20cc4068c1517a2))) (q (q (w 0x894340c5470f66 0x29da112c2550fc6 0x1a24418843f08fa 0x1fe44ce80b706ca) (w 0x1f2c3d98833101a 0x2fdc2ab8b8084ab 0x9d440f877904aa 0xf0c1e283bd04be)) (q (w 0x20d45f288f705ce 0x19c42fa883d0066 0x252c5f2839084ab 0x1f2c5e8867104aa) (w 0x89441f85f50062 0x18dc0a842559072 0xf8c18249038bfa 0x5441fd88bc9457)))))))) (q (q (q (q (q (w 0x193c21f863714ee 0xacc2f986890bfa 0x9bc172818f016e 0x65205bc39104e6) (w 0x11ec1e78463069a 0x1c2c53b85770a5a 0x16ec2db855d0dde 0x20ec36b8acf1532)) (q (w 0x203405b87f91816 0xcc0ac87b31066 0xe44139826f05ca 0xf0c2fa883d17ca) (w 0xcc5f288f7078a 0x1bec33885f5107a 0x2f9417341518e36 0x2f44338815104ce))) (q (q (w 0x20fc2fa883d04aa 0xc601887cb044a 0x14c4be85390759 0x5461d983c70eb2) (w 0x1234418826d0f2d 0x28820cac47b0902 0xf1c40f875900a6 0x207a112c3b3077a)) (q (w 0xf6a0a8c3bd02a2 0x65436a881f065e 0x130c26084810912 0x1a5c41c8833101a) (w 0xaac06283d284ab 0x2e2a136c34d0a72 0x24e21e9c2e704be 0x14c160497d812e)))) (q (q (q (w 0x1d641de881f02be 0x2f0c41f4a21878e 0x29dc1f88ba8952f 0xf1434486d50b2e) (w 0x2f8449482550786 0x20340198acf1452 0x134441d81591066 0x2f4436386710062)) (q (w 0x20e454b87f9107e 0x15a42ee84c084ab 0x9b433784f08b2f 0xf7446d89770aba) (w 0x20cc4068acf1532 0xf141e183b302b2 0x12fc1de881f032a 0x165c1de881f032a))) (q (q (w 0xcc51482e5055e 0x301443e41958b66 0xb8412f894b04ea 0x13542b68195107a) (w 0xc433886c70e5a 0x9b65e886fb106e 0x1c6c13682db0bb1 0x15b40ca883d0a12)) (q (w 0x1b1c37d872d09aa 0x20dc0188bd10ce2 0xb9c1e9894a84db 0x15b40ca826d07a7) (w 0x1fe412a883709aa 0x19c4018883f152e 0x2f4439686fb0d8e 0xfcc53b41959072))))) (q (q (q (q (w 0x16dc2dd86871752 0xacc13986d70266 0xb9c1e183c50452 0x20345f288f705ca) (w 0x19c40ac87b31066 0x186a12ac71b0df6 0x9cc5f282e50566 0x159c1e18c0304de)) (q (w 0x134441b85090ad6 0x1ecc41982551076 0x1c6c37d86710062 0x20f401985d517a2) (w 0x95641c81950bea 0x252c13a8bdd09a9 0x28a45fd83d304be 0x17d441e82550ff2))) (q (q (w 0x2f443388031032a 0x151c340865c832b 0x1f2a12ac5f5107e 0xf144a580b71442) (w 0x23dc17388df0786 0x20cc40687f917ca 0x2f4438d86710f66 0x20f4018852309a6)) (q (w 0x2de019819504aa 0x95405b8c0b17f5 0x148c26b8bd10ce2 0x20ea018c031032a) (w 0x20c05788ef1456 0x15941ed85d7103e 0xcac4668337065e 0x1a2434b86a9044a)))) (q (q (q (w 0x122424280f31062 0x19ec385847b0902 0x2a6458f89931252 0x203415b8acf0be6) (w 0x1d640ac88351066 0x17d441f803303ea 0xc40f487cb0de6 0x6845fe40839072)) (q (w 0x1f2c0f080830ff2 0xc40fa875903d2 0x13c08340839072 0x13ca079c0c5016f) (w 0x17da0a6c509029a 0x188440f41958106 0x2bbc279830b0286 0x17f2112c50902b2))) (q (q (w 0xb8c4f982b1138a 0x9562f9867b0cb6 0x2d3c2c48345103d 0x10fc47f86890406) (w 0x233407383070286 0x14443e284fd09fe 0x302415885070ac6 0x196c49488a305c6)) (q (w 0x17cc56789330cf6 0x20ec2ea883d101a 0x305c3f1894b04aa 0x1f2c37984eb0106) (w 0x7a40f981950066 0x20cc3d9803103de 0x4db 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769950939722170378),(13,1490998),(14,4612167947571941343249),(18,8928908745346887942176),(24,14362001456),(25,95),(26,14020966716625668972576),(27,14315123789751940145186),(28,4612095889977903546400),(48,139102919409821),(49,111526358554691710335696904),(50,1441184319908610073),(55,7674741838959682371724),(56,1360181105307025455),(59,11812593815),(65,136903559823446),(66,12349530278),(68,11677712430),(84,544992186069614648),(87,1058459725644292241),(88,102816485294234),(91,96218006110353),(95,121510465020114),(109,10738647067),(110,12618090910408166268950),(111,1094503917571096746),(112,127006881423459),(115,51683221176352),(121,96218006036507),(125,75264635318065311360942248),(127,133055739773139),(135,1094503917571219669),(137,127008760971415),(138,83572547657757),(140,11585118260682304167978),(153,14905419600110310195234),(166,886453928640649942551138517032),(167,1324114368627277863),(168,581901642305997154438880084049),(172,14362107990),(183,70730204169238078947467406),(188,7933032294136094572686),(202,138552827265110),(203,777516413555760094553181634604),(204,10994736881380184383498),(211,15503851727),(220,56524034363536096271450254),(223,103915594293390),(225,9298217483319410770074),(233,423364206314962958),(235,792729753094504593),(241,96768768655505),(253,101716705263788),(254,11879694480),(255,129207784546474),(260,9150625516330419536014),(261,11437247068317056942099),(264,1058449279075868826),(274,7261632529643305231088728150818889),(280,119861331804371),(282,8966135553749580988598),(283,102816753819818),(296,136351858450599),(297,824250001340702771),(298,1282431700738471213439440152333067372542050336),(308,15503999119),(310,8523413693224456994875),(315,109413152407694),(334,113261912137782),(335,423370803921633306),(336,103915862737067),(349,100949106390486919353589774),(352,1053944579131490446),(361,544987237864374304),(363,1135011022027186332),(372,1044962122311000233),(378,114363102445743),(379,9003105606939157643476),(392,1468220762757857351),(393,6937391252185562137352696987500616),(394,1468229559387750471),(397,133605830336563),(400,127008761258150),(413,8412701699742960402574),(415,1657381842778980369),(418,1139545412208287850),(421,8966104026902922125513),(428,12175256455500821782538),(429,194067560792096),(430,309517049602583669972303994894),(436,8634067138824441004186),(445,423371354281426970),(452,53199082463666751791022216),(455,138554371309709),(456,175925618925600),(458,8412701696994047139994),(461,100949253964441708053258310),(465,1425454),(466,423369154989801494),(467,12214255649),(493,6775141880085588885621298107613254),(494,517249969341432039186687935647780430217282),(515,8670987648019868508330),(519,1058459725644046478),(529,8670987648019868377263),(534,972895730300797011),(542,4464580488031405129753),(551,9187568539678377894089),(555,183623744045070),(556,136354006221005),(557,119311374590104),(558,423388948615282714),(567,1062978719843696715),(583,2515266406971510306941989988876316),(584,100949254004974105169363023),(586,193520221151264),(593,138553297944732),(594,8707921672962785788108),(595,202317388120111),(597,12322888959833657434129),(610,9298217483321558515866),(613,194620672491619),(614,194621209362531),(615,194621209395299),(617,15705358563),(618,16242229475),(619,16242262243),(630,1135036313881641003),(647,1504258906229694538),(650,13282196222757367775272),(653,136355080093896),(654,136355080093864),(655,128108541313192),(656,136355079848104),(659,122408203798455937755840578),(666,13872496536163193389109),(681,2515288693821595292415957181939756),(682,297137346941367964621597106216),(684,8670987640872774353070),(685,138554371571884),(701,120409141239978),(703,1504313882884890703),(709,1099011913835569335),(718,423371354281492522),(719,13724918087124272185396),(720,13724936101522781667380),(721,13724936103172250435636),(723,1121529913046163637),(724,100616052613262),(725,1139544311555596466),(726,136355885244595),(727,1135041812513849524),(728,9298276039463033012434),(741,75264598406562216347639958),(759,76473524203656097062863002),(761,3539038),(764,1751936541212688394),(765,4612167954170420625456),(766,14315123789751604543522),(767,1823994135250616330),(768,1585318751786704913),(769,1842008533760098314),(770,15089887040847405711394),(771,119303320600608),(772,3449143),(773,31435871780645295299624998),(774,2842939),(775,3547451),(776,9150625517433353994438),(777,511805285337479959051515661745160391819330),(778,3186959),(780,3318031),(781,2515288693821595256373964144181282),(782,563001634427650090),(783,819754099772031030),(785,1026938926433222798),(786,114852564972797145519628320),(787,3350811),(788,36573843430029008950460454),(789,14499591230488700059682),(790,14647165183078376472610),(791,14794739135668052885538),(792,14499591248083033849922),(793,3187043),(794,133606032556210),(795,3186983),(797,66524144861216),(798,3186987),(799,2150183021712667094620374800023562),(801,3350827),(802,124806650757288),(803,1089970077414260850),(805,837768498281513018),(807,3547439),(808,118209782169742),(809,194070782279728),(810,120409074057386),(811,3383643),(813,3547447),(815,3350841),(816,3383611),(817,1441182120482701337),(818,11745362070),(819,11745362073),(820,3416379),(821,544992735825428536),(822,11695686131284848214050),(829,3547457),(830,12064621012759039246370),(831,995415378108162204),(833,3318087),(834,3318091),(835,14942313105852063088706),(836,15052993570294320398402),(837,1441184320109936669),(839,1053945129088696474),(840,119861331779735),(841,12212194965348715659298),(842,423370804324204573),(844,9298276039463032791218),(845,12282306713),(847,1558314196654440474),(848,3514703),(850,2434149150677748454006948261855266),(851,11812593834),(853,747805852612901954708832616486),(854,15503999081),(855,614054529363309102598229131288),(856,1661879945452453920),(857,3514711),(860,127008761307302),(861,12987489730268840796240),(862,264949393987766175309473579026),(863,3514715),(864,133055538471123),(865,113809990828177),(866,563008783602286640),(871,1058466873409683661),(872,1630397080600928354),(874,15053106169082238533698),(877,31133086873890274567962641),(878,247615514018881117783834509330),(879,3246987288378746650656),(880,2941275),(882,136355079987377),(884,13892796566),(885,3383659),(886,3416427),(887,3481963),(889,117659488927777),(892,133605831188693),(894,114363102060686),(896,111611974123661),(897,68725584363552),(898,2515288693821595292415957181939761),(900,102816149790893),(901,3416435),(902,3449203),(903,213862662881379),(904,977382834233852046),(908,133605831123122),(910,118761685516438),(911,247615514129579597174357114890),(912,202317387923473),(916,1040450275608510665),(917,104575551798932480008347677),(919,15571149026),(920,109416789780675346681192522),(921,391857152744415257),(924,1040428282691272873),(925,73752592536779443454320793),(926,103366643826845),(927,423371354281492506),(928,15089999657227509891106),(929,1026942225639629000),(930,8523422699330979070151),(931,563008784273490000),(935,74962366992199753001402566),(980,8375664079363223412878),(993,7933045809333962743950),(994,1842027226665984034),(999,125358755668143),(1000,14429667470),(1001,1094503917571063974),(1002,1121523865061097589),(1004,118761685827751),(1005,9150625517433354133702),(1068,1094503917638443174),(1083,96218677100583),(1084,13429788191944845393964),(1085,11678122033),(1087,1504246261309063238),(1088,183623744045126),(1089,196819561537603),(1090,196819561537571),(1091,8523422700980246069390),(1092,127558852665510),(1093,113813011112078),(1094,136349106503729),(1095,1950085030084952078),(1096,3383655),(1097,2213875027614258954266),(1098,1364647868610920486),(1099,1058448728514674830),(1100,118761685926041),(1101,51681073430560),(1102,13355924648406880313355),(1103,2029358041783033077782),(1104,127558852665527),(1105,3449209),(1106,13893034144),(1107,3088753),(1108,1058459724436398255),(1109,14497276102),(1110,14497276111),(1111,119856968712225),(1112,1094503917638443206),(1113,1026940026482163865),(1114,3383599),(1115,3088737),(1116,36573806496004065898790937),(1117,1094478076094898346),(1118,1693419988130259032),(1119,3506270),(1120,2842718),(1121,3383390),(1122,118761685901462),(1123,1040449723772100783),(1124,2150183023526277184971203076702218),(1125,1253521),(1126,51682952740896),(1127,11142297321521979711530),(1128,1585335794150318160),(1129,118211795869846),(1130,127008760971335),(1131,2028448957264014187371642338213922),(1132,544999332895195192),(1133,3481959),(1134,8412692695292820635790),(1135,544987235649716256),(1136,544999333499224152),(1137,114363102445735),(1138,8929206034605851328662),(1139,133597307232307),(1140,2213825487468602064910),(1141,11142315338119512449038),(1142,121510666354899),(1143,1058466873409683663),(1144,1026937277300465809),(1145,837765749569536142),(1146,13577348622738778431536),(1147,15200662103973997969440),(1148,13355974798),(1149,127558852591791),(1150,1121523315976560841),(1151,1396182408629731366),(1152,1139539913509134509),(1153,411078048925814595148352666896638757109794),(1154,544992186069549104),(1155,1441220604195176496),(1156,601692660903777071975251804186),(1157,127008023134391),(1158,4612095894375950057504),(1159,1094498968359354550),(1160,13355925646),(1161,8634058125027579388046),(1162,7490080713748104462364),(1163,1044962122311065775),(1164,1715923141249400864),(1165,118208238665881),(1166,6457081086411386044494),(1167,113811198836890),(1168,7933005263191407755400),(1169,3514721),(1170,2892097),(1171,166029410254886),(1172,3481935),(1173,2744623),(1174,2892123),(1175,14429716622),(1176,1040449725382910154),(1177,3440734),(1178,3481903),(1179,11745312918),(1180,1040432681274695830),(1181,11031603344631304355874),(1182,3383607),(1183,411077715929231053555777641852316439298066),(1184,842269349196808334),(1185,3449175),(1186,3383639),(1187,145657470096019569166547312004427082432546),(1188,423364756406321166),(1189,1117010367546572857),(1190,1040432131183337622),(1191,856719797112531394326944243738),(1192,1117010367546597430),(1193,2892119),(1194,3416445),(1195,1042418959786412277014991396902),(1196,1121496924475826326),(1197,113811266068650),(1198,963869287847886934),(1199,14315123807345938333762),(1200,1135006073687965820),(1201,16309330098),(1202,3468402265405652336672),(1203,120409073827982),(1204,138548934844507),(1205,1062978718233223343),(1206,113811198787734),(1207,1094504467595583658),(1208,8966144560948835467414),(1209,3383631),(1210,15503843409),(1211,3416411),(1212,133605361385687),(1213,1044962120432017583),(1214,1040432681274695833),(1215,138548934582331),(1216,563001633689305117),(1217,1089973374874959933),(1218,36573843389498812535341088),(1219,1135035759427665981),(1220,116560246309013),(1221,16309330130),(1222,4243215057748501389391),(1223,114912589840528),(1224,977394931881607310),(1225,3481969),(1226,1116978479696125980),(1227,1117012564556595289),(1228,138554371612844),(1229,14295900304),(1230,1058470170803519662),(1231,15503909074),(1232,127007553347726),(1233,1441182670238515217),(1234,120410080493651),(1235,4464575988280135458833),(1236,1040455773166624934),(1237,118211460325521),(1238,86321998798998),(1239,118208037339289),(1240,136351858475181),(1241,1053962723422486682),(1242,7933032288087505485960),(1243,8486484158686758821927),(1244,103366643761203),(1245,423370803787333661),(1246,102816753819802),(1247,837755298839748666),(1248,4464575984980996653081),(1249,2028404386284037923462673126932490),(1251,972895730301067417),(1252,837748151007264784),(1253,1089990971020861590),(1254,14429839514),(1255,1117021357562339383),(1256,118210050777245),(1257,13651153631026661179442),(1258,14429839520),(1259,30226318708691662164000839),(1260,1878064824006098994),(1261,136349642858551),(1262,1950085030084952102),(1263,9150422825756194070571),(1264,4612109405174630711325),(1265,138553096110173),(1266,247615514129579598823826194466),(1267,233651523108934),(1268,1058448728514551950),(1269,120960977617083),(1270,127005405601934),(1271,127008761053359),(1272,96768768680081),(1273,11437499272096421175334),(1274,13208332681418425950255),(1275,13892845718),(1276,125908511481958),(1277,1058466322848465038),(1278,96218677321873),(1279,1657391190574424112),(1280,1441218404903419936),(1281,1657391190574424111),(1282,6174736409),(1283,184175177629744),(1284,1058448728581857422),(1285,104576031423286146071388186),(1286,1094503917571219657),(1287,13651108582383788974135),(1288,9335079442422691348680),(1289,2029367053930090143766),(1290,1121523315976249510),(1291,96218677321870),(1292,11585073225236054728730),(1293,13355929156954310008879),(1294,1508732266602610702),(1295,136901412487222),(1297,51680737886233),(1298,136355079921832),(1299,136349643120727),(1302,1711436585058926652),(1303,4036914034067086494634105028790854227839336480),(1304,13892903066),(1305,972895730905194646),(1306,1657393389530382384),(1307,3449191),(1308,136353804386393),(1309,118211594215574),(1310,14430126247),(1311,563001636373790749),(1312,114363102478511),(1313,118761685573782),(1314,118211594494102),(1315,9298212923638247186507),(1316,99517681959056),(1317,118211594543254),(1318,13893189830),(1319,37782916783059432370339869),(1320,113813011087535),(1321,563013731404709948),(1322,1094477526070509718),(1323,963883580156223566),(1324,114852565067372739238002739),(1325,13892845721),(1326,8486186851289478258712),(1327,1089954680358510679),(1328,6863017558368784269427),(1329,1585318751786762257),(1330,3023201),(1331,1094495120471548054),(1332,1026938926232289433),(1333,1135036313882042570),(1334,1094498968963555482),(1335,1058466322915647686),(1336,1094498968359362743),(1337,133056142303399),(1338,4612231017210527285304),(1339,51683221241888),(1340,9298217483321558556876),(1341,481935743771099215),(1342,68725584314442),(1343,128104850071694),(1344,127007620407462),(1345,1099011915513651410),(1346,1441220603993653277),(1347,134156727894099),(1348,1630371791766306890),(1349,1540278906819895321),(1350,297140974714950986839901093940),(1351,14430126223),(1352,309517956149306867213540851746),(1353,3724368744495445259213762556098501381221564482),(1354,6174736463),(1356,3407966),(1357,120960977551547),(1358,1053962173465280687),(1359,1139539913509396685),(1360,1139539913509298381),(1361,114363102445713),(1362,1139528365683449910),(1363,1089973376687399062),(1364,1116992766971658265),(1365,84122707042446),(1366,113809722359953),(1367,12282232974),(1368,11208491150),(1369,122105972384090723415695394),(1370,120407261945998),(1371,13892821145),(1372,1099011914909311159),(1373,1441216206215749664),(1374,120410617364573),(1375,12282183822),(1376,120407060521102),(1377,10738647185),(1378,202317388111945),(1379,18112759891526742782501747786997104674),(1380,113812004118673),(1381,806196014104371222),(1382,13208386729564038815782),(1383,3473502),(1384,1932095923363184672),(1385,202317388120143),(1386,1121521666105204940),(1387,12987052815128784871456),(1388,12987052815129656950809),(1389,51682952732704),(1390,14429716625),(1391,927827294809628700),(1392,7674566194725924225164),(1393,1657393389530579023),(1394,563013732344250460),(1395,51683221168160),(1396,563001634427633696),(1397,1067478470241165512),(1398,468418345470132256),(1399,1612355193965133894),(1400,118211594076303),(1401,1022603762376506637685833195594),(1402,129207314809039),(1403,13208337187767973437478),(1404,824256049930616982),(1405,282280554205729115229634494482),(1406,1117019716348870822),(1407,10335993889),(1408,1135043460975263849),(1409,100616052621465),(1410,8707921672960638042284),(1411,12349530287),(1412,4464535452035131523097),(1413,10067492897),(1414,14497276114),(1415,51683221241881),(1416,118210788769875),(1417,114363102257303),(1418,1135036313881641130),(1419,1117025763930816617),(1420,127006881923177),(1421,1932095923363184720),(1422,109413689344166),(1424,202317387915312),(1425,101167352135847),(1426,12349530290),(1427,15503917271),(1428,1117021365884239977),(1429,1044962122311065769),(1430,1139536064882999453),(1431,1116991675178483832),(1432,127008090284239),(1433,1666456664415027250),(1434,1044962122311327951),(1435,13355924648408021327914),(1436,175925887434777),(1437,500916249595990120877827675837286534676546),(1438,1445707163607171104),(1439,129205167063215),(1440,968375087236792473),(1441,76171477315281164759933111),(1442,127007553347729),(1443,118761685459015),(1444,87971266216081),(1445,13651113095330339184727),(1446,127008090284185),(1447,12322848430735546228806),(1448,8296332500252484433236495423520786),(1449,1094504467595583690),(1450,1139544311555875029),(1451,10738679953),(1452,1630361895557636173),(1453,8412557571359201657000),(1455,2028426669809318655084077496205346),(1456,73450951463264434129682638),(1457,127008090284182),(1458,1089973926376063130),(1459,133606435258599),(1460,1693419988130259000),(1461,51683221168157),(1462,127007486197935),(1463,9298217483320551882939),(1464,1099011914909573335),(1465,1094477526137757862),(1466,990912328102273181),(1467,1026942225773822109),(1468,1310874),(1469,14698152093),(1470,96218677297297),(1471,14497276105),(1473,14429716634),(1474,109413756493990),(1475,118761685852310),(1476,1121521666105114777),(1477,133603213639863),(1478,8929215044004330766538),(1479,8412557571909225906326),(1480,1089973376687325334),(1481,247613398103517356856889974818),(1482,10537353361),(1483,10738679823),(1484,12349530255),(1485,1441220604195176480),(1486,133056410632375),(1487,1135036313881682090),(1488,120406858768467),(1489,1441220604195110944),(1490,1139513522210095258),(1491,297140974715023048830978760738),(1492,522480785271013458),(1493,11437499272096421175318),(1494,810742502202212376),(1495,8966176069101918019757),(1496,927840490828922958),(1497,8486430115490425069607),(1498,130306826453197),(1499,8633913996085943459883),(1500,1094478076094898330),(1501,1035926881885814886),(1502,14942425704639981224002),(1503,1121529911972421813),(1504,423364756406353958),(1506,9150620988537844391975),(1507,11745444006),(1508,1139544311555645621),(1509,9298253512116429856951),(1510,175925887361056),(1511,6774904233074746505169469876854798),(1512,413),(1514,101167352037529),(1515,127005942538393),(1517,8670933581732514545722),(1524,2031741),(1525,1135036313881764015),(1527,321),(1528,12550668445),(1529,12550643745),(1530,8214675503311036631595469521829920),(1532,100617193644201),(1534,96768768688273),(1535,1630397080600928330),(1536,13872496536164535566369),(1539,1679897640080646178),(1540,511837851484241252484368988630790768443424),(1544,7896161342679785365682),(1545,127008761307311),(1547,1117019716348993711),(1548,96721961338642664729837617),(1550,1040432681274704047),(1552,3758489632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc195c3790aa5 0xef45698495119a 0x50c0ee8053103e 0x1bec46d84f3044a) (w 0x20344618acf0d8e 0x7bc0f081591066 0xcc2ea81f50eb2 0x7a43e581950de6)) (q (w 0x20c41e85090062 0x9b61368195906e 0x207c344837108ad 0x104029843f0886) (w 0x1f140ee88cd01ce 0x1f8c158815f02a2 0x20cc406825505c6 0x7cc0f781e10f66))) (q (q (w 0x1f2c37981f50eb2 0x19ec275803103d2 0x20ec56789290be6 0x30744a5415189a2) (w 0x7840a8825584be 0x20f401881e90f96 0xc461de831082a3 0xcc13681510329)) (q (w 0x7845ed88390106 0x20e401881e90f96 0xafc15b8b5e8107 0x1bbc60c8a890a5e) (w 0x151c5e88acf0ce2 0x20cc2fa8033107e 0x7cc0f481590f66 0x2fa40a8c0830062)))) (q (q (q (w 0x1a0c1888bf4832b 0x2bbc112814d0c72 0xcc56786f311b6 0x7840ac8833101a) (w 0x20c0fa875903e6 0x305c41b85090482 0x20f401881e90f96 0xf0c5fa414d82a2)) (q (w 0x164c3e281330d12 0xc4624180e684db 0x7a43e581e113dd 0x165413643d38062) (w 0x228c1128c090b7e 0x2b3c499867b11b6 0x1ecc419880d0be6 0x1d640f981ef03c2))) (q (q (w 0x5344a5808303ea 0x20f41e988370a12 0x654379803302a2 0x53601881e90f96) (w 0x28bc4668b590a4d 0x157c2b185110266 0x20341718c090562 0x7840ac87b31066)) (q (w 0x7d43ac81f303de 0x135c2b68151107a 0x1f2c3798523029a 0x17cc33d803103d2) (w 0x24cc4518acf0dde 0x65401988bf1246 0x1f2c0f082550106 0x134c0a8803103d2))))) (q (q (q (q (w 0x8960418523029a 0x30242af86d10d4d 0x7840ac87b31066 0x135c2b68151107a) (w 0x1f2c3798523029a 0x17cc33d803103d2 0x24cc4518acf0dde 0x5660ca80330106)) (q (w 0x97c4a5815f16e5 0x134c11287f902b2 0x1f2c0a8814d09ae 0x20c291803103d2) (w 0x20e377852e8063 0xb020a6c4810981 0x5740ee415180b2 0x28452a415980b2))) (q (q (w 0x2afc0078a54832b 0x95602a8abe844b 0x2b3a136c1551429 0x25b21e9c5470106) (w 0x48448e4527818a 0x15761d98a408aa7 0x165e0ef80171539 0x1cb22ddc1f5067d)) (q (w 0x151c2f085d797a2 0x163438c83e68bb3 0x5361e3814c8c43 0x1caa31cc3c31725) (w 0xfd42d1465d8906 0x18de31b85fc8b47 0x1cfa337c0330be5 0x1a0e06286818066)))) (q (q (q (w 0x1cfa354cbef05c5 0x198450c46d7841a 0x7a457446f38ce2 0x1ece26784f28eb3) (w 0x16723e5c4430979 0x168c2be459d831e 0x1c5c26585a38af2 0x1f8e2fe86050c66)) (q (w 0x2bfa43ec1870399 0x252e062891d811e 0x112631886b70891 0x18c60db81c10a7d) (w 0x2ba235bc18f052d 0x1fc57d49c58066 0x15f250ac29b052e 0x5fc5954a218992))) (q (q (w 0x9660a182589453 0x1682515c2150b55 0xfe62df85c307f2 0x132454c86ed0a65) (w 0x286e1a98a1a945f 0xab254bc2670f1d 0x77216bc2a905ae 0x1644f64afb80b2)) (q (w 0xb1e33682c6963f 0x27d2336c2c50f29 0x98c3a04b2b861e 0x2d7e0d08b7c96bb) (w 0x1d5a5b9c05903bd 0x140a5bec3c7077a 0x19c44d14b818a32 0x120452949a39186)))))) (q (q (q (q (q (w 0x66c0fb81da94a7 0x276c55487709787 0x2f4e0f4889a9553 0xc824a4c14b1291) (w 0x99c3a84bd982b6 0x7a45904bdb8ece 0x2c8453284949643 0xef4329849494cb)) (q (w 0x1da4240875a97bb 0x1254492839097bf 0x122c243868897c3 0x122e15e82e2890f) (w 0x11a423280810bf1 0xaea1cbc045072e 0x1cfa50ec14b143a 0x31c3ca4be38406))) (q (q (w 0x13742de4be59042 0x97c12d45bd89c2 0x2f9e0e882e70286 0x39c4bb836f08d1) (w 0x27725f4c47f1532 0x2b4432649dd83d2 0x2b463a086d48c9b 0x2ea5f6c7030fe5)) (q (w 0x277c4364087810e 0x2fd619a8a8c93bf 0x2b2a5fbc1e911bd 0x47c3a54acb811e) (w 0xee43e54bfb822e 0x2bde0a58af68f97 0x300e13384390b85 0x20a2602c30f09ed)))) (q (q (q (w 0x2a5c3d24c098a8e 0x1f84133882c952f 0x187c1338b2e9817 0x303621c87968c3f) (w 0x26ea607c2610c09 0x45c3ca4c15822e 0x8341ea857c9833 0x1ed440788d69837)) (q (w 0x120442347b59082 0x32c2ff4c1f90de 0x10cc21640c98192 0x6de0db8140885b) (w 0x201a611c14b1599 0x21b25b4c80116d2 0x28b2612c807031e 0x111c4164c278e5a))) (q (q (w 0x210c0a04c298eee 0x30b622388069857 0x1d2a617c75f0281 0x45608a876b0236) (w 0x46e3c4844710e9 0x20ba616cc2d0ee5 0x20fa618c795091a 0x30a2619c7890876)) (q (w 0x30d625f84c1077a 0x1d6a61bc43b0f01 0x1e7261cc8210086 0x4460a08bad0222) (w 0x30ee4178c090bc9 0x3c407a840b0115 0x3d61fd861281e3 0x96a205c00d14a9))))) (q (q (q (q (w 0x1f6c21746139476 0x30f602686229477 0x28ee19189f91475 0x30fe404818f10dd) (w 0x2bf2512ca25075d 0x13ac51d4c418026 0x2c461838b109477 0x2372621c4e509f9)) (q (w 0x26fc3fd4c458646 0xf0c1e280f4937f 0x233453b88e10e36 0x2d0a07ac5091186) (w 0x28d2623cbaf09a6 0x151c5724c49878e 0x31363ce81409897 0xbfc1b18a6b1719))) (q (q (w 0x313e1e3874a94d7 0x31463b9843b0ff1 0x314e3b5843b0f2d 0x31560508b990211) (w 0x2b0a62bc1630109 0x2940844ac38142 0x10c4164c598092 0x7141c74c5b8ece)) (q (w 0xaee25982ba871f 0x19721cdc4b10735 0x12b456b44b38952 0x536254814c8cbb) (w 0xcaa352c4dd0d49 0x12bc5e7432b89be 0x270e09789c2895f 0x1f2a1cbc4b1072d)))) (q (q (q (w 0x12c450544ad895a 0x12a62548a528963 0xda23e5c11713c1 0x26cc1f483ff05fe) (w 0x29406a89ca86d3 0x2a3c00888e49397 0x6f60de814091cb 0x2c024f0c0c70f4d)) (q (w 0x2112505c66b14ea 0x107c06e8a53861e 0x1fe621c87f895af 0x282e3358a0b162d) (w 0x201a5e7c439107d 0xf1c5ef4985930a 0x28ec0ba8c4098bb 0xc120bacb351352))) (q (q (w 0x27fc42547298e52 0x10e45974a3b908a 0x1fe44034b3592ba 0x317e241884a9883) (w 0xaea630c19b0281 0x4743b94c63877a 0x319e0278aaa98cb 0xabc4744c6996fa)) (q (w 0x1ac42b548e9830a 0x9bc26f8ac68d63 0xf0c441888504e6 0x23dc51b83911406) (w 0x24cc5e986710df6 0x221628481e91186 0x10fc07a859311c1 0x280c441888509be))))))) (q (q (q (q (q (q (w 0x241437d8a37078a 0x14240f488c31266 0x220e1b2899c8b27 0x1daa442cc0707f1) (w 0x2e4a470c117023a 0x1cfc1e283f10446 0x12cc1718a7717d2 0x120c60a80c70622)) (q (w 0x1afc4618671056a 0x120431240c7917e 0x230c3968ae9056e 0x18960908b0287e3) (w 0x95a39fc3d51441 0xad414d4a2184f6 0x47c08e8748958f 0x2c0e37c849e95d3))) (q (q (w 0xcea12cc25f04b1 0xc9c26a4b9386ca 0x301e1b289fb133a 0x2e2a35cc1630d71) (w 0x5dc6304b439686 0x292a635c1dd03be 0x1ada469c8d307d6 0xe045c64c6d92fe)) (q (w 0x310c3ed438185fe 0x235e2a588d68fb7 0x2e361bf838b0a75 0x319a621c0d516f1) (w 0x16ec3fb4c6f8132 0xe1c29d4c718ea6 0x20bc258884c98e7 0x27844264c7590de)))) (q (q (q (w 0x31de516884693c3 0x31e6008800d085d 0x47c3ab4c7b8ca2 0x31fe08f875a98fb) (w 0x2302640c11f0ec5 0x4743c14c838066 0x321e15b8c76990b 0x321c1de8b1b0e6d)) (q (w 0x232c3a947378066 0x321e632811f1637 0x24260198be31211 0x17cc133867b1735) (w 0x2f8e019884b0fca 0x322617c82fb093d 0x1adc29988e708c9 0x195c3308353031e))) (q (q (w 0x199a473c0330dd6 0x13c4974c8b8242 0x32360868b82925f 0x74e019814b03a5) (w 0x2d84268838b1605 0x23064608c749607 0x242261dc2b71875 0x262c3944909856e)) (q (w 0xa6418d85e28e53 0x396072871c8637 0x2a5462585b50e8d 0x40a2f1c033077a) (w 0xfc238ec09918f2 0x119c0628033191a 0x2a644bb8b0d079e 0x3821f8c47b0066))))) (q (q (q (q (w 0xe6c2968ae3060e 0x1cd44b986eb1326 0x28b42a383bd0e5a 0x39463d40e186a6) (w 0xa0c5a040e5814a 0x1cd601980e68a5b 0x31fc4578c7915c1 0xe141c68735021a)) (q (w 0x11ec58683ff093e 0xe161f88821077a 0x1c721f8c03315e5 0x4742338789018a) (w 0x2a640738977021a 0xef41e7803308f6 0xe14417884d161a 0x26406d8908870b))) (q (q (w 0x161412e471d8242 0x262e5478269001e 0x117c251847b0e39 0x1c761c28c89080a) (w 0x262c0248c7f17c5 0x1c7409080990212 0x101464484a308be 0x47448c471d870a)) (q (w 0x246601987771876 0xe2473c8e7184d 0x1e0c1de81e9023a 0x2ce2473c2b711ce) (w 0x12f4369867b04ca 0x6c0708783077a 0x239c04485d1118e 0x114c48c8737056e)))) (q (q (q (w 0x10cc23d8b030e3a 0x36a070c033070a 0x2d2206dc9090242 0x43463f831b018a) (w 0x2a6453b866912aa 0x16c434880db056e 0xcc22f843309a6 0x2ec12e89b081b7)) (q (w 0x154002800f0346 0x4240748af10b0a 0x48429d853f020a 0x117c06d80bb8132) (w 0x3224251828d08f6 0x101424f837f0716 0x29ea06dc0e1070a 0x12a43c1858f150e))) (q (q (w 0x134c15b8033161e 0x36c22980e11232 0x1cdc23d83850866 0x114c219847b1232) (w 0x1502070c38501b6 0x184c12b81850b0a 0x6cc3f08a15014a 0x179412f826504e2)) (q (w 0x19ec30789551672 0x12fc4b286d30d92 0x208c3bb82b7023a 0x2a52074c0330ada) (w 0x114c074843308f6 0x36c070847b0866 0x101424f838b06fe 0xef441040db870a)))))) (q (q (q (q (q (w 0x3a61a98a8881c3 0x26408280c51181 0x117c05d80330242 0x1d0c251828d08f6) (w 0x127c1c588611912 0x2ee06d8385080a 0x2ec2298b0f0f11 0xe1406d843308f6)) (q (w 0x1cac3d040bb8066 0x243a06dc03314f6 0x36a18dc42b014a 0x36e0198a9912ee) (w 0x1e543bb82750d29 0x29a21c2c033105a 0x35c63d45b1863e 0x21b456c87828d23))) (q (q (w 0xcc45f8a7b1246 0x1b2658787768d2b 0x11ec34a471d9852 0x1dec4cb8b0e8d2b) (w 0x29ec64247378066 0x1a5623d87370d2a 0x29ec42a831f1659 0x45c063474388f6)) (q (w 0x202c3d888210f2a 0x30d2460c0331046 0x2302463c8bf1246 0x2202473c03315ce) (w 0x1a841e78429060e 0xcc1a988bf01b6 0xf3c44c8c849213 0x1e6206dc0db1212)))) (q (q (q (w 0x239c06d8899822e 0x12cc3ca40db9182 0x11ec06d48c19042 0xc74534871c81b7) (w 0x127423d8825165a 0x29a4642471d8066 0x21545968495063a 0x11ec45f8a7b1246)) (q (w 0x1ca41e78033093a 0x126e38e849d0936 0x2cb418e8a690e6d 0x127423d849b1086) (w 0x22224dc0bb01b6 0x20b42c98c350aa6 0x16c43bb45538066 0x119c0628553023a))) (q (q (w 0x2a6445f89771246 0x10444128827165a 0xcc24e85d508f6 0x2643a1842e8aa7) (w 0x36c05d85530d2a 0x126c269831b079e 0x16c4596431b851a 0x127418d88430e6e)) (q (w 0x36e05d847b01b6 0xe1218dc5ed16c1 0xe160198be5129e 0x13441c58b550941) (w 0x12541c2449b96c2 0x2a6445f89771246 0x19fa1c2c03308f6 0x248c24a455385f2))))) (q (q (q (q (w 0x99c17186790b27 0x212c3cc87e5056a 0x11ec34883851042 0x86c2c44385851a) (w 0x2cb409f84e309d2 0x7ec03a40e581ca 0x24bc06180ef1362 0x2640118c591242)) (q (w 0x248c61a8b7d0242 0x11ec07388bf0766 0xe1414680e50066 0x29c5c340238176) (w 0x2b4c382856a80eb 0xef454a8509087e 0x1e6c3c9879f095a 0x1afc39588c10f4a))) (q (q (w 0x230c45f86c70df6 0x12841b688990066 0x126c58683cf07fe 0x8c29185d508f6) (w 0xb82011c0bb01b6 0x2dfc07240db83d2 0x17d405d8023051a 0x28143bb40238176)) (q (w 0x29dc54a8c1881cb 0x8c219847b0066 0x10cc54a86c881df 0x2a5441241fb8066) (w 0x11ec21981fb1166 0x2ec077849d0046 0x2ee4bd80888047 0x226a077caa905cd)))) (q (q (q (w 0x19b441741fb8066 0x1bb42c78730870b 0xd4c54c8c4b14f6 0x17b65218a54895b) (w 0x1dea256c0330959 0x52c3a8466d84ca 0x85c630467f8ec2 0x1a5603b8b628d23)) (q (w 0xaa2364cc2901c9 0x78a348c2ab0d22 0x29c52a470582c2 0x181c586471d82c6) (w 0x33c4d74607879e 0x125416e8a348e53 0x1bc437589230df6 0xca447d46f1877a))) (q (q (w 0x1cc659385cd0e57 0x141239bc1551701 0x17da3a1c32902c2 0x1bc42fd47318e62) (w 0x22407481e9077a 0xcc3fb88031012 0x47459e866281d3 0x1bc601987e10eee)) (q (w 0x3a44cf85850e79 0x8c2518731098e 0x2a3c083473d88f6 0x3ac076868f0b0a) (w 0x11ec26380e90e7a 0x3a639884a30046 0x1bec632845307e1 0xef42a38a3514ca)))))))) (q (q (q (q (q (q (q (w 0x2024044835303d2 0x3ae01987f71006 0x73a39ec1e917b9 0x42c0c280410c9a) (w 0x43405182ab03d2 0x22406780f10066 0x10cc2d3838d08f6 0x1402078c03308a6)) (q (w 0xca40a0851902b6 0x169c59380f1059a 0x1be424f830101d6 0x11ec2fb873101d2) (w 0x212a074c4a30046 0x211c426847b0bc6 0x1cdc067869081d7 0x1b42078c8430652))) (q (q (w 0x9b437581d9098e 0x30ac39681e102aa 0xb241668c770bf6 0x211c2a380f1055e) (w 0x1ca445740f1877a 0x3ac07887cd14ca 0x21343fd88470a8e 0x8c23d80e91042)) (q (w 0x33c3e840e98946 0x200c23d84ac81d7 0x392078c8090fee 0x1bec56283dd0e52) (w 0x209c54c88c312aa 0x208c405882f1812 0x32142c940e58066 0xf3c0198a7b117e)))) (q (q (q (w 0x161a1c6cb0d02ab 0x1ca41c685c702aa 0x15b423d80e509a6 0x128c2fb80f10b66) (w 0x1be424f836d0046 0xf72072c0e909a6 0x2a543a389550a16 0x151c420880f1532)) (q (w 0x127c1b68033077a 0x16cc37c856d08f6 0x211c42688451042 0x3a426985f701ca) (w 0x3a6263899c81cb 0x237c078c1e10d4d 0xdfc4b541558066 0xffc05f438d8716))) (q (q (w 0x12b61338956817f 0x162a280c4c71129 0x12521ffc3ff0812 0x1fdc46186c7190e) (w 0x1026019802308f6 0x33c15580ed1705 0x1040f481ce81db 0x224076818501d6)) (q (w 0x3ae01985f30c9e 0x3b608e826517c1 0x128c204838d01d5 0x39607280bf093e) (w 0x392075c15d04b5 0xcc499431b8636 0x26463487c8893f 0x1b2460c8bf701ce))))) (q (q (q (q (w 0x2f82073c033105a 0x61459b44a384ce 0x161c37784c702aa 0xcc53d83cf159e) (w 0x7d4382876282ab 0x1b4c33d82e703c2 0x2242f48155092a 0xcc133847b0946)) (q (w 0x17bc565810482ab 0x2a644bb84b1018a 0xcc23d8a7b079e 0x164e08b87a08b17) (w 0x99c0aa810d0b16 0xcc5b587a482ab 0x7d4382875a8b8f 0x1f3433d82e703c2))) (q (q (w 0x45c2608be10da6 0x99c0aa8799077a 0xcc072847b0b8e 0x171e04c8b1082ab) (w 0x102423d815501cd 0x178e5b5878e82ab 0xcc23d81550fc2 0xcc3038a7a82ab)) (q (w 0x26457881088bdf 0x29ec2c583cf13b6 0x162e086859308f6 0x1d8a073c0e70fc1) (w 0x22e40fa878318de 0x128c1de8bdd0112 0x21b4431850904ce 0x1ed22c9c0330bde)))) (q (q (q (w 0x170c15e8443087e 0x7cc33d88a305c6 0x2f7436986cb03de 0x21142848267092a) (w 0xaf62c987991096 0xdb415e858b1131 0x3942698b550942 0x11ec204815501ce)) (q (w 0xcc23d80e70bc6 0x11942e3845e81cf 0x25cc32b83f10736 0xd4c1de84950d8e) (w 0x126c07241558066 0xe442568674857b 0x209c28487e11766 0x162e48d877e86db))) (q (q (w 0xdb64168c0b06d9 0x10462d80991555 0x276c369864f03a2 0x128c5e28be1092a) (w 0x128e1b6847b03d2 0x1fc43f585090e79 0xb9a1b6c36d0946 0x11ec1b640f181e2)) (q (w 0x128e465876a86db 0x3b42c9c11717f6 0x11ec1b68c190036 0x2fc250838d0112) (w 0xcc20480e7057a 0xcc23d88c6817f 0x2fcc20480bf0e52 0x231a05fc0bf0812)))))) (q (q (q (q (q (w 0xcc22e40e78066 0x2d545c684a081db 0x2fc2fa80e4857b 0x1b1c20283f0817f) (w 0x154c08b849502aa 0x1fdc1a9847b0f22 0x55601188030ff6 0x22e45f080bb1001)) (q (w 0xd1c19e877304ea 0x321c1de807508a2 0x1fdc4038155165a 0x394011847b0ffe) (w 0x134a05dc033017e 0x2ec2f48ab90e3a 0x78a05dc0bf01ca 0x13cc63880890286))) (q (q (w 0x22444c981e103d2 0x142436386cd17ba 0x131c08b8801092a 0x11ec3c882bd0936) (w 0x201c3fb80bb01ca 0x2612044c0330046 0x1dcc63282750a12 0x200403a85b10866)) (q (w 0x22424e8b2d0636 0x2ec05f80e508f6 0xcc01188070ffe 0x3c388845e8047) (w 0x29452a85ed04ae 0xb3c5d740758432 0xffc2a980748113 0x2ee203ac0bf0046)))) (q (q (q (w 0x8c03a82d1019e 0x3942fa80e5017e 0x1d6019841a8047 0x12fa05dc0330985) (w 0xcc30040bf8066 0x556019846881cb 0x11920f1c03308cd 0xcc26042bd8066)) (q (w 0xd1e01984bc8637 0x10821b6c033083d 0xcc20e438d8066 0xffe019846a87e3) (w 0xe72202c03311ed 0xcc1cf439d8066 0xe8601983a0873f 0x29da204c0331301))) (q (q (w 0xcc4b2441b8066 0x107e0198a62883b 0xe92210c03314e9 0xcc58443a58066) (w 0x117601988d888a3 0x22fa22fc0331531 0xcc56744658066 0xf6e01983da88cf)) (q (w 0xa7a234c03316a1 0xcc5a7429f8066 0x126e0198a4e88d7 0xc4a24ec0331525) (w 0xcc46643138066 0x12fe019861c897b 0x1d1a260c033147d 0xcc5d444c38066))))) (q (q (q (q (w 0x16c601989a68aa7 0x26ea2e3c0331445 0xcc57245e38066 0xf4e01983d28bd3) (w 0x1b122cec0330b39 0xcc3ac45ed8066 0xc4601983108bdf 0x2f022f9c033145d)) (q (w 0xcc4a445fb8066 0x181e0198a1c8c03 0x2fa230ec0330f95 0xcc1bd464d8066) (w 0x1b160198c1486f7 0x2f4a364c03317ed 0xcc36b46d18066 0x3d601980f48daf))) (q (q (w 0x2a2375c0331415 0xcc62540a98066 0x1c460198ad68df3 0x1ac2335c0330cd5) (w 0xcc4d146b18066 0x1cc60198ada8e3b 0x2412169c03305a5 0xcc063473d8066)) (q (w 0x31e06283fe8067 0xdb23a3c1db0745 0x5c5c247598d66 0xe8a3e4c3af0f6b) (w 0x12bc41c47cb83ba 0x6d435244af86a6 0x24c23e6c56b0ad2 0x3447247d186be)))) (q (q (q (w 0x11042228688912b 0x78460e83a28883 0xb945e682e304be 0xc6c1bc8568888b) (w 0x226e1e186c70df6 0xc6a457c0a71189 0x73245cc3b508fe 0x48c082416782ce)) (q (w 0x2e8c43c48bf819e 0x5b43524879831e 0x17742fa88729187 0x59e0b38902918b) (w 0x231e33d864f17cd 0xb82466c6d30175 0x17fc09982610562 0x73c0a28187031a))) (q (q (w 0x236633d864f03a2 0x1d9246fcbd10d8d 0x4743c2811f1196 0x239e1c3853e91cb) (w 0x1fba47bcbef05c1 0x9ec323490584ce 0x24260c7829e8c8f 0xca487c2c51799)) (q (w 0xcf45374033822e 0x24b40aa433d8682 0x246624082bc8683 0x141248dcb8b1395) (w 0x246c12d492182be 0xf54076491b8146 0x24c61ea83fe925f 0x5021b3c37f06cd))))))) (q (q (q (q (q (q (w 0x78a143c287050a 0xf541c6437f87aa 0x252612f8c209267 0x2e424a7c9250635) (w 0x1c3424f49578142 0x15ac5e886fa92cb 0x25ee13a877692d7 0x3c24c0c1e915d9)) (q (w 0x1acc23240f18342 0x30844c988f4930b 0x25942be48f588ce 0x50c26384fe9317) (w 0x2676359838c932f 0xe724cfc1e91841 0x276422f44af895e 0x269e49484669347))) (q (q (w 0x119a4ddc1e703f5 0x236c23349cb8dde 0x282e1328c2093b3 0xeb41d7835f0e89) (w 0xf1c18d474591e2 0x28761de80ba942b 0x3122511c16116e5 0xabc0fd4a2f83ea)) (q (w 0x293e1d984bc947f 0x1fb41ea835307fd 0x1792531c7e50fc2 0x4340fd4a658bae) (w 0xdbe1b7835894df 0x29d621a84370d11 0x1a22248c9a70921 0x3721dbc3bb076e)))) (q (q (q (w 0xeee21d80bb12a6 0xd0624183410635 0x7ea4a9c48d0e69 0x1d642324a7783ea) (w 0x2992543c30f0eb3 0x1c7c03a4a65856e 0x2a6602a8c6a9527 0x201a4e5c9cb0a65)) (q (w 0x63c4e54aab84ce 0x2b3e106829e9597 0x29942f083fb0b3d 0x167e5e8872d056e) (w 0x222a56bc0210181 0x5c444b4ad986ca 0x1f2a56dc1a103b6 0x17c2570c1e103d2))) (q (q (w 0x20ba572c4e909ce 0xef42f64ae788ae 0x209c39f881e95e7 0x2c0e410882b1052) (w 0xfc2584c43b0e91 0x127c4a1841b1742 0x2c460f48a34961f 0xfa499c30f1265)) (q (w 0xdf4473403f8706 0x239e2fa8c328707 0x14f2388c7111041 0x8545104b2d8342) (w 0x2cf61de8a569443 0xdb25a0c3351185 0x2afa5a4c43b0122 0xdf41d74b4f80ae))))) (q (q (q (q (w 0x5c471437d8762 0x2d4602983ae91c7 0x2b0a5aac3cf00e9 0x296c3a44b61821a) (w 0x43408f811d16c2 0x5c00a8a5496d7 0x11c42f58bb896ff 0x134c53885891796)) (q (w 0x29c65c5821906d6 0x27dc086894f0721 0x191404482cd13c6 0x97c29c88bb046e) (w 0x5741d181571716 0x86412e800f13f6 0xd145e54b8196fe 0xecc2918b810b12))) (q (q (w 0x238c1be83b114e2 0x28412e800f02c6 0xd165bf8b8b0432 0x249a205c00f0815) (w 0x8ec0c28ab90a02 0x131c3054237846e 0x2246238bcb055e 0x20b428482371762)) (q (w 0x2260f4882704be 0x18745d782cd0f29 0x2ec43ec882f14ae 0x9f42e882830bea) (w 0x2e2c12f8b7f0112 0x5741d181570286 0x2261a2819502c6 0x16fc0c289dd0e4d)))) (q (q (q (w 0x17ac41688bb0a12 0x16245e5858f0b92 0xe8c413808909a6 0x6540a1815d02c6) (w 0x8645c5825f068a 0x65632286348113 0x8de1418b8915ad 0x300a11dc4391179)) (q (w 0x10e405f45019146 0x95606a82548b93 0xa060ab82810109 0x5020dec4e70379) (w 0xe2c1c04195832a 0xe2e54f8a6a8703 0x21e2305c12d0c7d 0x26c11b461d835e))) (q (q (w 0x18d62d986ea846f 0x60a31fc45312f1 0x25449b4007800e 0x1bae06889ac8307) (w 0x191243cc08f07e1 0x2892165c2cf0596 0x23ec58f817b00b2 0x38c04642cf864e)) (q (w 0x2c9c19487da81c7 0xc8c62287d89177 0xeb245ec9a904d2 0x20c2445c88b15d6) (w 0x12be257839f14a6 0x126e1de85470935 0x12f4619895318a5 0x30cc240877a91f7)))))) (q (q (q (q (q (w 0x104405d831b0876 0x26b613286a8926f 0x201a4eec55b0949 0x1ce2512c77304ea) (w 0x1d6a174c2e902f6 0x1ce63a987690072 0x2132529c17115f1 0x291e4178ae7148e)) (q (w 0x1f72535c1f511e9 0x1cc44164a719556 0x2aae1338b9a953f 0x270239ccb7d0e71) (w 0x209c3bb882d1852 0x2b5e240882e9573 0x2022573c5c70eed 0x25fe4bf8791058a))) (q (q (w 0x1d256bcad71041 0x48c5614aeb861e 0x11dc07f847895f3 0x11de02081d281ff) (w 0x6f629d81bd0a85 0xf9a23cc017112d 0x2cc48f4b819336 0x2443c040b392da)) (q (w 0x8407180c29707 0x8611b809b0506 0x21fc1b882ed0939 0x8de0908ab481c7) (w 0x182a5c2c87b03f5 0xa6414b802d0356 0x97c05282568357 0x2e3604783a4970f)))) (q (q (q (w 0x286206ec98501b9 0x281c15d4ba98c1a 0x7ac3034a078a12 0x280443641eb8086) (w 0x8e405e4a018fda 0xad43ca40bd8186 0x2ee60c788288473 0x1c825e0c18f06f5)) (q (w 0x7a42b44bcb8782 0x275e4eb84f097a7 0x1d9a5eec11f0ecd 0x1daa5f1c7a50246) (w 0x21f42fe4be784ea 0xde1308263006e 0x74e0c6804503a5 0x15aa105c0930415))) (q (q (w 0x1f3419b833900c6 0xce65148afc80c7 0x11361f0844d0855 0xc7450687d90641) (w 0x276c59c432189a2 0x90c483487d8f0e 0x2f442ce85fb0ce2 0x1daa514c2b7031e)) (q (w 0x13244004be9822e 0x10e425e4bf39006 0x165e02d859697ef 0x2a3a60ac18f119d) (w 0x2ad45fd4c2787ca 0x98c0314c29821a 0x1b2425e86fb0452 0xe8c5e88b851842))))) (q (q (q (q (w 0xa0c5ea4063823e 0x43c506830497ab 0x283606a8b4e821f 0xdcc0da869306b1) (w 0x84c145435989be 0x97412d801f02fa 0x10342e9417d8032 0x26c00f82830182)) (q (w 0x21a4162879e8517 0xecc0f4896a86e7 0x22a41d181a70a0e 0x22445086b909ae) (w 0x173c28e440d8726 0x147a28ec40d02fe 0x20ca140c51b0502 0x136c42088571696))) (q (q (w 0x10e403a451b89c2 0x213420487988b9f 0xd0c14046939262 0x14745cc87b5075e) (w 0x16bc2e94281881a 0x2c944c8899b0426 0xebc1c980890bea 0xa042fb8b990f6a)) (q (w 0xf3417e8b5a8687 0x135459283431202 0xebc1c98089081a 0xec4506837d06d6) (w 0x2e3a17ecb990f6a 0x4d409c8157000e 0x22a414081fd05fa 0xec4506837d06d6)))) (q (q (q (w 0x2c72003cb990f6a 0x22a463589130426 0x30820fec05902ba 0x802109c1e916d6) (w 0x7f40ee819b0272 0x7f602c815d16e6 0x7f4109c2130745 0x1e506800704be)) (q (w 0x1e920fec87b1841 0x2704425848315f2 0xa06506841b000e 0xb4c1e286871565) (w 0x1dd423e86d11406 0xa043bd87870eda 0x1bec25e841b06ea 0x117c385851b17a2))) (q (q (w 0xa0651c8b6b141a 0x219c3c0827505a5 0xe8c5b58a390502 0xa0600388cb068a) (w 0x58c19380a102f9 0x5f6003804d0502 0x3084140c25f160d 0x5740ee81e116d6)) (q (w 0x1c026817d05fb 0x23c45c4828a82fb 0xa2e02688e306fa 0x49c4c482fb0a3d) (w 0x1a093c0c30182 0x248c49b43439196 0x238c5b583b308ca 0x283404280310bea))))))))) (q (q (q (q (q (q (q (q (w 0xe8a1a1c34302fa 0x97c1094345933e 0x1c02682fd0686 0x25844868c2a800f) (w 0xc0421d85f514f2 0x5045d6864b0c8a 0x1c16088f30062 0x1640ae81dd03c2)) (q (w 0xe3c29d421396d6 0x2fe410942fd8e02 0x84e02c815d03ba 0x2f54109827d160d) (w 0xadc2ce421382ba 0x14f4430820310aa 0x1ffc0d185f5164a 0x9f6271813d09ce))) (q (q (w 0xa0c04d81270515 0x2400b815702c6 0x26240108624824f 0x8cc093899b079a) (w 0x2e2406088e3164a 0xdf400383a304fa 0x241098017001e 0x86141809b17aa)) (q (w 0xd12093c0d112fd 0x1ed4551415784be 0x12f407283b30ea6 0x248c010877318a2) (w 0x12f2072c00708ca 0xa641d982b711ce 0x95c06283af0406 0x15c0508b4f0f6a)))) (q (q (q (w 0x86337860f0042 0x8ce25e83b30f91 0x84c0ab802101c9 0x3960868c208043) (w 0x26420abc00d0df9 0x84457832500ae 0x842e888ae8427 0x840538c3c84fb)) (q (w 0x174c21982328043 0x9f402684e909ca 0x2dac10980210426 0x21e13d80868043) (w 0xb5407c81c50be1 0x7160f486b081f3 0x1882109c0a71495 0x290c12d42338432))) (q (q (w 0x1c2213ec09f04f7 0xb9c4bf83a303c2 0x42a145c2e30722 0x24bc3cb42d5801e) (w 0x35448d879913c6 0x28404282d5018a 0x2c8c2fa82190f46 0x15845324085810a)) (q (w 0x2fea16ac9c50e6a 0xe8a1a1c10d1586 0xd0c5e6838f82ba 0x80c14c86610ce2) (w 0x1e444bf825704b6 0x28406285f5010a 0x2145cc8abe810b 0x17d44e287a6810b))))) (q (q (q (q (w 0x42c062837a8687 0x13c0ed818500ee 0x7a40fa83a30e96 0x17d43d382b703c2) (w 0x14761d78794881b 0x2fa21a1c40d0685 0x4742c9440d9196 0x18e21a1c3430a3f)) (q (w 0x1aa424283c5057e 0x47420d84bd0b8e 0x10cc229876b04ca 0x1e9c3c9878b0f36) (w 0x164e042878f0bea 0xef462789ab0f29 0x8fc07d45d18766 0x3ee201808d026e))) (q (q (w 0x3ec06085c70ed5 0x5418f800b15c2 0x2143c788ab002e 0x164c593859318f2) (w 0x1e4402a889681f7 0x2d143ca431f82c2 0x164e1d983bd189e 0x29f428384c31229)) (q (w 0x1006200834d0ba6 0x2d1402688f10762 0xf3c2fa87a70f3a 0x1f4a325c7950b26) (w 0xf9c1f489fb001e 0xfa44cd81a687d3 0x1d2c0fa85ed0f42 0x17d43d387950c96)))) (q (q (q (w 0x18a1f4c59301f6 0x1e8418f83a30086 0x1e2c3a581f50bda 0x994251406389d6) (w 0x7a4042878f1842 0x103608e840c8c97 0x12c57085ed0f41 0x192c1d18161063e)) (q (w 0x164c1f48063081a 0xd0c3c785f50f4e 0x1ccc2514063810a 0x2143c783bd061e) (w 0xfb218fc0fb0f2e 0x3545cf82a70b0a 0x1e841088b3f0342 0x7ac2f682af0746))) (q (q (w 0x2fec3a581f514ee 0x17d43d383bd063e 0x2141a187910f1e 0x2e0218fc0fb0f2e) (w 0x1e8402b83af13f6 0x1d2c62781f50bda 0x1e5407d85f50f4e 0xfa6031879f063e)) (q (w 0xec41d9840111e1 0x1e541f4804d075e 0x1e74031879f063e 0x18e1e785f50f4e) (w 0x98c03a874114e9 0x30840fd83c30d66 0xe8a18fc5ed08ca 0xc7c3d08b5f0c96)))))) (q (q (q (q (q (w 0x1e4c3c5879b081a 0x1e443c785f50f4e 0x1e5c1e780850686 0x5c570830701f6) (w 0x30421f4c0630022 0x100c0468989047a 0x313c399876b0182 0xc1c00a800b07d2)) (q (w 0x1e44042878f00c6 0x18e07d87970686 0x1e841d98af50f29 0x1b1c18f80bb143a) (w 0x4403a8ae1128a 0x1e2c3cd8307002e 0x1e3c2fa87a70f26 0x1e5c1e7851f010a))) (q (q (w 0x3ec03182310866 0x1e5402688dc847b 0xc7e3ce83bd189e 0xe8c020835d0f29) (w 0x42c37481f5145e 0x232c06a874b0306 0x2a2c1f8876b011e 0x1b1c36689451326)) (q (w 0x8c411e831f0176 0x1e5c031843307fa 0x17d43d383cf01f6 0x2141a187910f1e) (w 0x27ac4f140638a3e 0x17d439a80fb88f6 0x18c28f83430f22 0x1e442fa80fa8463)))) (q (q (q (w 0x29d2031c0630686 0x106c0fd8c2116ba 0xebc031801715c2 0x17443ca8797009a) (w 0xecc1de8c4f0786 0x1e2c3cd851f0462 0x1e3c2fa87a70f26 0x7a43a34063810a)) (q (w 0x15743ca408583c2 0x19e449184950636 0x18c12f85f50516 0x2fec02a8bc281f7) (w 0x5cc54c40fb81f6 0x8c6031879d189a 0x281432687c50881 0x1dac28f87991842))) (q (q (w 0x26f414280c501aa 0x1e6c07d82310442 0x18c12f87930f16 0x97c28f8c2081f7) (w 0x3ec1d181e900c6 0x14c0e783a281f7 0x14fc1d681850082 0x1e541d98c4f0ac2)) (q (w 0x125418d87a10a8a 0x25544918a2d0bca 0x19c43398679116a 0x18c12f87a705c6) (w 0x147c2fa80fb12fe 0x2a6c4bf86a881f7 0x278c28f806304be 0x3ee07d847b0bea))))) (q (q (q (q (w 0x8f63cc8c830d3d 0x24540288a2f0e95 0xd3402084570f2a 0x284125878e850b) (w 0x80c142810b011e 0x1a7c3cc80d505ae 0x24f44b986571326 0x17d43d386710cee)) (q (w 0x3ec1a6806304be 0xa2c11883a2850b 0x97c2fa82850722 0x35411e428580c6) (w 0x17d43d38285137a 0x3ee07d834d00c6 0x26f411880551281 0x18c28f80fb018a))) (q (q (w 0x147c031825f068a 0x18c12f86a881f7 0x147c07d85f512fe 0x3ee09b8a4880c7) (w 0x8c60f488f50979 0x13ca11ec1e90e79 0x17f431984cf13b2 0xe8c626859d0352)) (q (w 0x5742848203042a 0x1e443cf82570286 0x2f5c04d869b04b6 0x9bc1398a971716) (w 0x1e2c3cd825f17ce 0xa162b680630f4a 0xe22089c0130225 0x2143a5806d0376)))) (q (q (q (w 0xb8408681e103ea 0x3c0048bef05c6 0x12c3c6406d850a 0x2b840fa81e90e96) (w 0xa140368bef05c2 0x102c5158c6a80db 0x6ee0ae8b431716 0x1d2c5f385b10ed5)) (q (w 0x77c0db81f90d36 0x18c3d2879d03ba 0x7d4576428582ba 0xb5e3a58c4f0517) (w 0xa145cc804b04be 0x6ec4bf8a2b0a3e 0x1e7460b879f0a12 0x6ee03680630f4a))) (q (q (w 0x1d2c62785090515 0x1e94134804b0f3e 0x1e5a142c51f00c6 0xb9c2e886750a02) (w 0x147c54b878f15da 0xc7e03187a50a12 0x50c1a1c4ad093d 0x1e94284831f15c2)) (q (w 0x6ec54b82850f1e 0x584104431f80c6 0xa1418f879f0413 0x6ee03181bb152e) (w 0xd0a104c2690411 0x25fc5a1878f0296 0x14240dd83a300da 0x3032036c0630f4a))))))) (q (q (q (q (q (q (w 0x147c11880f50ba2 0x1e4c3cd806d0baa 0xe8c2b680630f4a 0xce412d406d8376) (w 0x5fc57e428582c6 0x16ac34c417f89fe 0x5fc0ad82510512 0x262411f858882b7)) (q (w 0x10f43b580c1011a 0xbec5b185070f2e 0x5c30887db09fa 0x1e943ce81430012) (w 0x44c142815b0f1e 0x236031806d0f3e 0x16ec08683890e95 0x1c8c33d89930722))) (q (q (w 0x1e543cb8c030e4e 0xca4283813502f6 0x13fc57e800b064e 0x1e3c54b808d0a0a) (w 0x1e7c1348113050a 0x1e940dd83a300da 0xef428e400b80c6 0x604290406d8766)) (q (w 0x96c54b408d8692 0x2a2060c06304be 0xfdc2ef41358872 0x1d04344859b08ba) (w 0x2f44396867105c2 0x2f9c5eb8a9682b7 0x60603187a504be 0x1bec2b3851102b5)))) (q (q (q (w 0x31e4018415b97a2 0x18c3d284330872 0xb5c02687948377 0x1c94491851f143a) (w 0x1e9428481bb0b86 0x12c3a541bb80c6 0x8c4202878d03ea 0x18c3d285930a3e)) (q (w 0x6ec3cf423f97a2 0x5c57041bb847e 0x274576842f047f 0x265401885d10a3e) (w 0x18c3d284330872 0x1b4570856a84a3 0x2bbc27983070286 0x1c6c39188911326))) (q (q (w 0x1e9428482510b86 0x6ec00584c700c6 0x18c16987a48017 0x2d3401841bb8a3e) (w 0x6ec2198439132a 0x1e7a0ddc0630f4a 0x1e32005c1bb0016 0x1b4060815d047a)) (q (w 0x1ed404d879f1732 0x97c5f38a970302 0x2e03187a50016 0x1e340ee81e115d9) (w 0x14241de80c11302 0x1e5404e80630f4a 0x2d8c00b83250f3e 0xc404e842f18f2))))) (q (q (q (q (w 0x18c3d28439132a 0x42a036c51f0866 0x60602a815d0372 0x231c46641b98142) (w 0x1e540868041077e 0x1b43748b790216 0x3920ddc1e70142 0x39612f874b03ce)) (q (w 0x26343358b190f3d 0x225400787950f2e 0x39408488a50022 0x18c3d287a304be) (w 0x6ec06a879900da 0x1e3405088cb0e96 0x1e52072c00b0372 0x1e5c0be879f131a))) (q (q (w 0x1e64072891b18ae 0x232c3a581bb01aa 0x1e8c03181b90f1a 0x2872072c06d0016) (w 0x147c0ddc391124a 0x2834469423d80da 0x2c11e8795000e 0x1e940728be70142)) (q (w 0x6043c640e580c6 0x2a9a072c0a101ca 0x2e00580e50142 0x4344cf825f1731) (w 0x8f6050810b020a 0x27ec5fd8adf0979 0x232c00787b50f42 0x95c10180d71212)))) (q (q (q (w 0x1e9412f8be70182 0x1e44050806d00c6 0x2c3c6823d018a 0x147c4cf40c181ca) (w 0x2e005878d0182 0x1b43d2851f05a5 0x2e031800b152e 0x188a031c8c70cdd)) (q (w 0x1b64d4800f0026 0x2c32060c37d0609 0x3112072c44b07c2 0x1da211ec4e300ae) (w 0x27e4060425183ea 0x24b415e40c18646 0x540c08b9c8513 0x8bc0db42d79242))) (q (q (w 0x754583825d14a6 0xc7e329831a85f7 0x15c4191c7170b3d 0x46429784bf0f8a) (w 0x183c23386ef0a8e 0xc9615b85d90cde 0x159a191c7c50645 0x12fc192857117ea)) (q (w 0x1bbc4c981190a5e 0xfec337860f08ce 0x29941ba82b70bb2 0xcd44a341198a8e) (w 0x159c13183750232 0x119c4c989070bda 0x17641fd866f0cf6 0x4662a38a65056e)))))) (q (q (q (q (q (w 0x1d441681750061 0x1a84295856f10fe 0x2042ff43358d66 0x142c43383350afa) (w 0x1efc3448331066e 0x1c2c232885b1036 0xadc2ec83fb08be 0x201c0c9854714ca)) (q (w 0x2d6426486a48103 0x1bbc2b1808105e6 0xc8c3e28a6508ce 0x7bc09988070a8e) (w 0x20642d81f30f7e 0x130c1db895b1059 0x83450c84d70102 0xc8c1d181850ada))) (q (q (w 0x7840f483250f8a 0x216c40d87bf0232 0x17641fd866f0c1e 0x21b42a38a65056e) (w 0x252c3404081900e 0x9841028b9b0496 0x19bc32d867b0102 0x2ff2040c807056e)) (q (w 0x29bc05b4193830a 0x3143b3819303c2 0x64e4ef88070526 0x1a9c0f0811f03f5) (w 0xa4c4ef81850326 0x5845e34193900e 0x1354149c1a1040b 0x4744cf87d685e7)))) (q (q (q (w 0x2e52192c78504ea 0x84415433581a6 0x171c1de87ef0673 0x4743eb81e90e6a) (w 0xd0e19288710f0a 0x264c4628b210671 0x171c3f787d708ce 0x4743eb81e90da2)) (q (w 0xd0c19288710f0a 0x11f41dc8688864b 0x22e4220841b097a 0x308219cc4651246) (w 0x21c2138c1e504e2 0x5b446b43438bea 0x264c4b58bd3066e 0x232c192434588ce))) (q (q (w 0x1e8c0908bf08693 0xc9415b82c5100a 0xd244dd8764864b 0xc941aec8e50fae) (w 0x17d42218870864b 0x20640da832b06eb 0xfdc1ae832510e6 0x107c1fb8344864b)) (q (w 0x79c1e3889b142a 0x8a45e886c70e3a 0x20643de886b0e3a 0xd7447287d710ae) (w 0x2f4a1a2c3490eca 0x1cd425e86fb064a 0xd1429183c717a2 0x1f5c47283490eca))))) (q (q (q (q (w 0x12f45358342864b 0xd163b288e5078e 0xc941a2809518cd 0x1fbc0f08a0a8693) (w 0x13c08480a100ee 0x1fba1aec8e5064a 0x7d405083899416 0x239419286650eca)) (q (w 0xd761a4878506ba 0xd164c181230689 0x77c0f0815d0711 0x1e14472832503b6) (w 0x68410880fd0692 0xd741578325068a 0x1ef416c888481fb 0xddc30d434590ae))) (q (q (w 0xd7664583248693 0x20aa1c4c05513d1 0x293c0ab43b78e62 0x28c41d8a5f076e) (w 0x7ea1dbc09511ca 0x26c3c243e18bba 0xfa613382750fde 0x97c1338c1d0fdd)) (q (w 0xc944e286a903c2 0xff64028873056e 0x15aa200c3bd12a5 0x118c43f4403962e) (w 0x10f613f8646881b 0xef4220c417073d 0x8bc4a644a38e62 0x140608b8310845f)))) (q (q (q (w 0xd743c284470685 0x1e8c2408873097a 0xd0e47287350906 0xd762928b4709e1) (w 0x2b4c1ae8b471101 0x127c51b8865162e 0x119c4948bd10df6 0x1e1421c883b0866)) (q (w 0x239425e8871088e 0x21ac21983250d2a 0x17d443884391076 0x122a1aec8e5097a) (w 0x1a1c247813304de 0x15940f781f30a92 0x20ac0ba8403162e 0x10e4221883b06ba))) (q (q (w 0x20643de85f510e2 0x2f4437d867110ae 0x239425e873507ee 0x175443584d70686) (w 0x176411586a886bb 0x1b54201c7c50e82 0x206439a84bd066e 0x1bec51a84c302d6)) (q (w 0x21ac1ae887317a2 0xd763de885711ca 0x2cfc09982b91009 0x5ac2af85e10362) (w 0x5ae19288570f7a 0x1bec47283e10ad1 0x2a320d8c87317a2 0x5ac2da85db1576)))))))) (q (q (q (q (q (q (q (w 0x2f4439686710362 0x12241ae84bd07ee 0x239439a8819177a 0x20120b5c87310ae) (w 0x1aa41118197167e 0x117c33488e5038e 0x65e3e283250a46 0x15942b585dd0366)) (q (w 0x2ef436a864102d6 0x1bec42b88190f7a 0xd74472873517a2 0x2c7c432416b90e6) (w 0x133c1ed84f11056 0x6c619286d90d2e 0x6cc0d88643032d 0xcdc2b2856b0bba))) (q (q (w 0x21cc244816b065e 0x127c51b88570f7a 0x119c4948bd10df6 0x148c4728735097a) (w 0x24120b5c34306ba 0x219407e86a9088a 0x20642fa88711676 0x1bec33888e510ae)) (q (w 0xdd42ea852317a2 0x239425e873507ee 0x201207ec35d02d6 0x239419280f11736) (w 0x1fbc12f827c82d7 0x784219863b1842 0x1e1421c883b01fa 0x21c447284bd088e)))) (q (q (q (w 0x21cc2ee8568832f 0x7840cb81fb0bea 0x1bec472873501fa 0xbcc5f540fd97a2) (w 0x226c1ee854710d6 0x1cb419288571032 0x19c44398ba3100a 0x12d419988e517a2)) (q (w 0x1fba0cbc5b301fa 0x10e431d883b04f6 0x97c219819710e2 0x65e47283b71842) (w 0x8441558bff10d5 0x17745ba80d3069a 0x1c0c20d884908f6 0x2e8c3d18805032e))) (q (q (w 0x19c41928873058a 0xabc23386ef17a2 0x1fba0cbc8e503f6 0x17d4438863b01d6) (w 0x2394610825f064a 0x20ea0cbc3b7032e 0x23940128439013e 0xb4a012c0fd096a)) (q (w 0x10f43c2809f888e 0x10bc3da825f0e12 0x65c0f088e5064a 0xb4a0d8c3b710e2) (w 0x84647281b38872 0x20ec0d8843305a5 0xedc075825f0422 0x6c643888e5064a))))) (q (q (q (q (w 0xc94553802505a5 0xfa4075402591ca 0xc940d8802504be 0x158c1a2402590e2) (w 0x99c17185630a6a 0x228c47280250fde 0x3f45e88671093e 0x9643885d5032e)) (q (w 0xf1c4158b510ec9 0x3ae1d98325077a 0xc8a012c5f50049 0x1fbc130880507fa) (w 0x21ac0af816b17d6 0x61427a853110ca 0x76c1a6814314e6 0xc1c02983ad03ba))) (q (q (w 0x158c075882b0eca 0x21cc1de83c70ac2 0x1ef40cb81e1004a 0x28dc472832510ae) (w 0x1bbc5e88671093e 0x9607e83b308ce 0x3ae0bd81710a05 0x17ea07ec9a70735)) (q (w 0x119c46d8acd0abe 0x5c62c885d882d7 0x21fa0cbc7d30049 0xe3421b84bb13ca) (w 0x1acc350830f150e 0x10540f141b188ca 0x1fc2be41db896e 0x189c31980cd0996)))) (q (q (q (w 0xd3c1aa8a7512be 0x10d425b8a7b057a 0x1fe1ea8117086e 0x10d425b86dd0579) (w 0x1e40ed41e3886e 0xc3c57581e3071a 0x76c20a81b083b7 0x76e23286b30d7e)) (q (w 0xe820f1c40d068d 0x12e44af839713ca 0x248c0f183b9076a 0xc3c1e884650d7e) (w 0x42404781b08423 0x2ba43be876d009e 0x1a8410841b1821a 0x1db40d8876f08ca))) (q (q (w 0x2b720d8c77d0eea 0x2ba40d88779021a 0x76c56e87788363 0x2ba43be876d0362) (w 0x2b7457441b1821a 0xb741bd41db821a 0x1140c680cb11b2 0x11fc1da83468197)) (q (w 0x32c5f88c648423 0x4343be87750eda 0x4c3e982c08197 0x2dc02780cf0212) (w 0x84438f80cb0ede 0x1db418383090826 0x941eb810d0efa 0x9c0aa40cb87aa)))))) (q (q (q (q (q (w 0xd5443f83a10972 0xed425d8a928423 0x1e22111c87f0772 0x15142c785e70bd2) (w 0x118c3c18b531506 0x844111834d06a6 0x1a8435986bf0196 0x19bc5e884650d8e)) (q (w 0x2fa43be876d0ee2 0x6c43c083cf15d2 0x76c3bc83d5004a 0x6c60868b568197) (w 0x2b7408488790ef1 0x119407686b3096e 0x6c40628049021a 0x4345748ac30196))) (q (q (w 0xdf401d806e8197 0x17d43c3403b8792 0xdb43c0830d1676 0x9425b87890fa6) (w 0x24c40aa869f0a46 0x23c41a6836b07de 0xec0ab83b10766 0x4343bf877d0eea)) (q (w 0x4c00a808f08c2 0x2b7408480c50ef2 0x1bec35986bf0d86 0x1ddc0288bd108ca) (w 0x4345748be90196 0x27cc0e482968077 0x2dec3bd406f841a 0x32e5f4810d0076)))) (q (q (q (w 0x42a0aac6a3073d 0x2cdc61541b195e2 0x163401241c99762 0x8464e1829683b7) (w 0xf3c263857503b5 0x88e38687e283b7 0x285a13dc85d0f9d 0x1640df427d80b6)) (q (w 0x9f405882ab165e 0xecc0868340837f 0xebc42589f7069a 0x4c00b87a50762) (w 0x16c06780d503be 0x29620dfc1bf018a 0x2f4434080ed0e5a 0xae608e80ca84fb))) (q (q (w 0x20244018af30fed 0xb26164864485e7 0x5a410682610355 0x19fc0218bb282d3) (w 0xc364b780248613 0x87a192c3e50049 0x854012421f8ada 0x85e10b8024842b)) (q (w 0x92199c5890049 0x134401243418b0e 0xd162b685ae8687 0x921aec56d09ad) (w 0x161401243758b02 0x8762b6821c872f 0x921d0c56d07d5 0x15b41f643b787c6))))) (q (q (q (q (w 0xf262c180248773 0x9210cc2190049 0x15b426a43d18b4a 0xf86536802487af) (w 0x921f1ca550049 0x1c6401243e59162 0xfae5a9802487d3 0x921f6c56d1739)) (q (w 0x1d3c01242f785ee 0xd2e1a5802487df 0x921fec56d089d 0x15b45c84235846a) (w 0x10562d38024881b 0x9221ec5cb0049 0x25e4012444f96ce 0x122e5b8802488c7))) (q (q (w 0x9225bcb8b0049 0x2ebc01244bb977e 0x13464b880248987 0x9226acbc90049) (w 0x37c01244d78c42 0x13c62b6863481bf 0xe2a281ca830049 0x15b41c0438b8ada)) (q (w 0x14762b688948703 0x301a290c56d11a5 0x8c01245258ada 0x14ae34880248047) (w 0x255a256c4ad0049 0x15b41b445358ada 0x157642c802486d3 0x2c0a044c0890049)))) (q (q (q (w 0x65401245638ada 0x8961128024832b 0x1b022b2c56d16c9 0x18fc012456f8ada) (w 0x102e20580248ae3 0x922bac9630049 0x15b407f458196fe 0xc86190802481ff)) (q (w 0x146a087c10f0049 0x15b4553451b8ada 0xb5e2b682d68b07 0x922b6ca670049) (w 0x394012444d889a 0x8ce119802481cb 0x922c2cc270049 0x6bc46740259442))) (q (q (w 0x1a1c37381330a2a 0x2f4c2b58379066e 0x206c3df8993126a 0x3b20d7c1e910b6) (w 0x10cc070842b079e 0x6021bcc41b0e6a 0x26d41bc41818146 0x19e086820100ce)) (q (w 0x66c033817906f1 0x43406281df03ba 0x27444f180a30212 0x273406a80550bea) (w 0x10cc086841a80cf 0x19c00b87d902f3 0x3544e885f513c6 0x1540518109139a))))))) (q (q (q (q (q (w 0xa9426a819480cf 0x282435384d30336 0xb2c2f58332832b 0x5e40844379854e) (w 0x5c3ec80550146 0x5040e085f082f3 0xa8c10b85ad15ca 0x278c0ca81d506f2)) (q (w 0x28f42b7817908f6 0x58400b81530fb2 0x1544e680d513a2 0x18ec62f415380ce) (w 0x12c441641798016 0x1afc425827b10da 0x5e406284650c76 0x54c0ee889703c2))) (q (q (w 0x3544e8801b00ce 0x28c084810d139a 0x26ca033c18100aa 0x10cc2e94153864a) (w 0x6065548c2082f3 0x20e23384c90105 0x17ea0cac4391095 0x142456641d58286)) (q (w 0x15a45a0856684f7 0x200461187dc8547 0xf1431c43799006 0xee08e803a8b0f) (w 0x168a2c4c9bf0835 0xef436f458d8e26 0x166e39887f68b27 0x2ea2cfc20d1211)))) (q (q (q (w 0x61404245a38d8e 0xadc4e2837b0b4b 0x16ae1a18bea8b4f 0x2b422d6c4810e69) (w 0x64c14b45af82da 0x16c608b87a48327 0x1e422dac0410c01 0x305443345bb822e)) (q (w 0x8341d245cb900e 0x201c3fc85888ba3 0x2fdc62f87a48b13 0x53c12445db8e6a) (w 0x177e08b879e829f 0x33c2f3c8cb17f5 0x5022f4c10d020a 0x21dc12445eb94fe))) (q (q (w 0x286456782db030a 0x117c334849f0c12 0x2cf420d4611841a 0x1cc43f046218e6a) (w 0x25dc03f4635874e 0x127c22f892f0e1a 0x12041de8a950b5a 0x18e60d0835c80ff)) (q (w 0xd7231fc3b3126d 0xacc3f14647912e 0x193600f80c28c97 0x166a259cba90965) (w 0x10c463465398a2 0x194e63286528ce7 0x2a2a310c9e30c41 0xd74104469187aa))))) (q (q (q (w 0x1a561d185f50526 0x119234cc26705c5 0x18e4609469f933a 0x2542f446399446) (w 0x78447b81fb1552 0x23543ac45e993da 0xd7401880951472 0xd4c42546a58526)) (q (w 0x280431d8693070a 0x354067810d14c6 0x25dc0858109018a 0x1a4e337867b08be) (w 0xc4349808f0d49 0x5840ee81e10526 0x1a5402a86390bd2 0x238406a86208bd3))) (q (w 0x5463388bf0216 0x18e40ee85050402 0xa4c0b0835d04da 0xa4e02a86950bd2) (w 0xa4c0af864705ad 0x149c3a300aa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1769950939722170378),(3,117661637238967),(5,1277980),(13,1490998),(14,4612167947571941343249),(16,16711803063),(17,995415378846400626),(18,824258247879999602),(24,1753174),(25,3689758678595844456477),(26,14020966716625668972576),(27,7870322672225898957079418149060642),(28,4612095889977903546400),(29,10201292833),(31,111611974221965),(48,139102919409821),(49,6752183897313234911246),(50,1441184319908610073),(51,14429937839),(54,1040456873416515791),(55,6369444173129812637842476311650351),(56,1360181105307025455),(58,1540279456911474758),(59,11812593815),(63,2535585957496792599319819223318586),(64,9150639005135713271863),(65,517973337956999210),(66,11409670193),(67,55315034689386229911437448),(68,102816619053134),(70,16644907145),(79,66524211839001),(84,66527366414392),(87,1058459725644292241),(88,102816485294234),(89,977394930338185369),(91,96218006110353),(93,193519952724000),(94,7969808679346279465096),(95,193520221224992),(96,69823399137573463825432678),(99,1558330689328922698),(100,14942272563558670942235),(101,10200817688),(109,175925887434799),(110,517963990832963606),(111,1058472919582457970),(112,119860592590929),(113,55497419007054343473973257905663180870),(114,136903627808882),(115,1117005967486844960),(116,1058456975590146147),(117,127006882013353),(118,50583642456090),(119,11807033199947459985440),(120,11806974655902626807840),(121,96218006036507),(122,307045703955139225256402108448),(124,76473561092620302077370516),(125,12148154512),(126,481935193277063238),(127,986405979695562867),(135,8671010171516301705330),(136,6641602578040793268257),(137,15503999127),(138,85772108693537),(140,20771621588241142702370563892550434850),(141,1135043455740772441),(147,1135027515104124989),(153,14905419600110310195234),(154,66527366406200),(166,1585335794418319377),(167,767611684168065468537604784168),(168,1053956124741853350),(169,8634062633025789968498),(170,1945599024791339022),(171,13960339607),(172,113811735838895),(173,20771641873126626801578155610669908002),(179,411078048925822023393198867443441444667426),(180,52174531574135881641439197620817240110),(181,34760639186070445586989094),(183,70730204169238078947467406),(184,563016481593188412),(186,1117019716349255887),(188,1121530463204606041),(190,1117010369225121975),(191,1117019716349010086),(192,1116992773346951200),(193,11745312921),(201,6369290704535133238451958136061979),(202,1117012560395837527),(203,1058472919313989746),(204,10994736881380184383498),(211,15503851727),(213,52174349017582079009859655311515041832),(215,578521232267584156467003282005768632918056),(216,118211594109078),(217,66526292410400),(219,1026919682966642856),(220,12550856879),(221,396360201676382240),(222,1058470170803470504),(223,9150517408498885935224),(225,9298217483319410770074),(226,468422745127247904),(228,7342772080645354432000200985559082),(233,3800385095994014294027),(234,91812442529834),(235,792729753094504593),(237,97863179329587),(241,871610736320549318882520326214),(245,31133049948876931300974609),(253,4026925088),(254,95667175751712),(255,129207784546474),(258,15503581354),(260,136354945843375),(261,11437373171306787553299),(264,52174227238944534428444760434744295434),(265,118211594543287),(266,100617462112370),(267,102816485367922),(268,102816619585650),(270,100067639189619),(271,102266662445171),(273,4694475664285441633123424192337446827991564322),(274,842273745968218226),(279,8523229028602338467990),(280,66525822574624),(281,8338910223695779127410),(282,8338914727845095194738),(283,120407060586638),(284,927827290380279867),(285,1693419988130259031),(286,8523418198480667705551),(287,13355827249),(296,138548129792049),(297,824250001340702771),(298,120409074098351),(300,824256598410469415),(308,15503999119),(310,1121523315976298665),(312,25841274978329),(315,109413152407694),(317,13208413755560050876454),(318,37783175028475312430604314),(320,12282355769),(322,1117019716348993686),(323,1121521663957368985),(324,1589821252104241226),(325,468418345470001169),(329,8523359635189950996526),(334,113261912137782),(335,32438948806682),(336,103915862737067),(337,7464223872398003729398358012690466),(348,1245217),(349,12322888959833724805134),(350,1558296054712647754),(352,1053944579131490446),(355,2515266397298923014271456770277404),(356,8375673092609590755485),(357,1139535512979595432),(359,136354945687727),(361,66526359519264),(362,68725651234848),(363,1040455771018879091),(372,1040455770481967273),(377,9298212968724599095344),(378,114363102445743),(379,9003029041347177382002),(381,8412539553661888848022),(382,9298217483318403924109),(388,69520835506133846053937167),(390,1062978720179241074),(392,50033148035101),(393,846849518089030855946956030024),(394,1468229559387750471),(397,193520221159456),(399,468424944150511648),(400,1058472920455127154),(401,2535598340524258100388636762972194),(402,120410953375858),(405,307042076882487431396084695084),(409,134155586650226),(410,120409073885329),(412,123314123359377918959812633),(413,8412701699742960402574),(414,1058466323519627465),(415,1657381842778980369),(416,134155586912370),(417,129208120270962),(418,1135041810500321395),(419,193520221225040),(420,2515288693821595278891962281033762),(421,8080646800015688802418),(428,2211005499581924213504224828604426),(429,194067560792096),(430,15705333875),(435,121510666289355),(436,8634062632476034154611),(438,1540279456911376406),(439,12175256457150223441930),(441,1135033560404377661),(442,134705409581170),(444,7261682063565781206096727329161263),(445,32989308600346),(446,113813212414094),(447,12765664863547799822362),(448,1067473522573025395),(449,129206643695786),(450,1135020366264647741),(452,129205167054999),(453,8670987648570161209459),(454,1540278906820018198),(455,12282290222),(456,175925618925600),(458,8412701696994047139994),(459,124808731189362),(461,12322906976431257542726),(462,1504246261309063182),(463,1504246261309030414),(464,119860996235379),(465,1425454),(466,30790016974870),(467,12214255649),(475,120410819158130),(476,119861130453107),(477,34759975013199154105229334),(484,134704335839346),(488,136905641074802),(489,68726658187306),(491,15436898419),(493,827043686533867342118183862342),(494,517249969341432039186687935647780430217282),(496,1017933926604423282),(497,842273746773524594),(498,1058473471284658290),(500,124259109585010),(501,1062978720179503218),(502,127006076756083),(503,74962071826278523992588402),(504,1540279456911474710),(508,931043344219167655751412285492),(510,9187460451637516640371),(511,1558295504352788506),(512,68724778598429),(513,1012672735015357640706493792288),(514,1855549572299227168),(515,8670987648019868508330),(516,68722698223645),(517,102816619290738),(518,837770147146154099),(519,1058459725644046478),(522,1121520564580032626),(525,6174736416),(526,414379548256632864),(527,193519952330769),(528,563016481593032760),(529,8670987648019868377263),(534,968382781602865235),(542,75263971167721363864731762),(544,100948589850123809736286222),(546,1441278886632980512),(548,2434136767347830231678982132613144),(550,968391028141899890),(551,129208187412594),(552,544983387359035417),(555,183623744045070),(556,136354006221005),(557,119311374590104),(558,66528238829624),(559,416),(561,120411020517490),(562,428),(563,424),(564,1012735900393213761054998544402),(565,1504253408134668358),(567,1062978719843696715),(571,644071375254183978),(572,1058455326389821582),(579,15052993575241854238749),(581,1099002568590942322),(583,2515266406971510306941989988876316),(584,3948067152569081397327),(586,193520221151264),(589,4612167947022185529373),(590,454634856505781752285016908601761049657410),(591,420),(593,12322816897838418681870),(594,8707921672962785788108),(595,202317388120111),(596,68727262109756),(597,12322888959833657434129),(598,127243907139973097386860582),(599,827014676889565655717609332750),(600,12765628834750780792858),(601,284753715123569972545816076314),(603,102816686727282),(605,1121511768487010418),(606,5906235424),(607,68723436568618),(608,68725382709277),(609,8670816494190054449266),(610,9298217483321558515866),(613,194620672491619),(614,194621209362531),(615,194621209395299),(616,8412701704137785655410),(617,15705358563),(618,1139534963089514610),(619,1017933376915914866),(630,1135036313881641003),(632,9298194907592080949304),(640,6107562013),(641,1099007517198532722),(647,1504258906229694538),(650,13282196222757367775272),(653,1666451723256750181),(654,119861197004915),(655,1277985),(656,981902930159517811),(658,71032472508611137922777203),(659,113811198754843),(661,68915708536074926610923634),(662,1121514516997619865),(666,102266863665267),(681,63779392733266),(682,297137346941367964621597106216),(684,8670987640872774353070),(685,138554371571884),(686,1058473471284396146),(689,7505070978810781986970028349177906),(690,842273197286178931),(694,986407080079573106),(695,119861331779699),(696,1121516718168154226),(698,15369388146),(701,120409141239978),(703,1504313882884890703),(704,109413957820530),(705,837770147750133875),(706,120410952818802),(707,30226244908197969763115042),(708,74961444560395731504414752),(709,1031442522906509336),(710,990463861641951598581708652594),(713,396360202884530208),(715,1053962173465092266),(717,927843783725760544),(718,481918149437308975),(719,4243233054552609906714),(720,13724936101522781667380),(721,226505301557280),(722,9529860139),(723,639579870523031578),(724,100616052613262),(725,9298217486068189880434),(726,68725584298016),(727,2535561198091285641910035719594018),(728,136349911810081),(730,644071375254192175),(733,102265050841121),(734,206716307021912),(739,3691380761),(740,1585333595462623264),(741,6125901788082387373775800200724527),(743,1540297598853333062),(744,517946396499173398),(747,381),(748,68727262240828),(749,9150566931046450462752),(751,126454307012641),(753,32438814507037),(755,10470236193),(756,614088082847680097930114392110),(757,8597209658031483486350),(758,68726658039856),(759,68723436544032),(761,517972787932512298),(764,1751936541212688394),(765,26391433527334),(766,14315123789751604543522),(767,1823994135250616330),(768,463901001410535438),(769,1842008533760098314),(770,15089887040847405711394),(771,255041945181199821217651351566),(772,3449143),(773,262473513392659557448776220682),(774,2842939),(775,3547451),(776,52895744001403356337938458),(777,968389380955103382),(778,3186959),(780,3318031),(781,2515288693821595256373964144181282),(782,7383589410300383433029353218596896),(783,9150404814659709632569),(785,1026938926433222798),(786,100615851294873),(787,3350811),(788,36573843430029008950460454),(789,14499591230488700059682),(790,14647165183078376472610),(791,14794739135668052885538),(792,129206173704365),(793,3187043),(794,113261912195126),(795,10884029392041627942946),(797,66524144861216),(798,3186987),(799,106394770267000144921288736),(801,3350827),(802,124806650757288),(805,33798608172834084806772845579677294219875745857570),(806,7969822190145161576593),(807,3547439),(808,118209782169742),(809,963883582438441018),(810,120409074057386),(811,3383643),(813,3547447),(814,1585333594590093344),(815,3350841),(816,3383611),(817,1441182120482701337),(818,11745362070),(819,11745362073),(820,3416379),(821,66527433523256),(822,981868287690743863),(823,432),(825,1072111387911765720222245584913),(829,3547457),(830,12064621012759039246370),(831,8486322008206566809616),(832,32989308665882),(833,85216178167858),(834,3318091),(835,14942313105852063088706),(836,15052993570294320398402),(837,1441184320109936669),(839,1053945129088696474),(840,12618090910408098897945),(844,1441218405239021600),(845,12282306713),(847,47834259308566),(848,3514703),(851,11812593834),(852,4026990624),(853,747805852612901954708832616486),(854,15503999081),(855,614054529363309102598229131288),(857,3514711),(859,11585037196439035723823),(860,127008761307319),(861,12987489730268840796240),(862,264949393987766175309473579026),(863,3514715),(865,113809990828177),(866,3959816221),(868,66524144853024),(871,1058466873409683661),(872,4026916896),(874,15053106169082238533698),(875,517946946456313882),(877,31133086873890274567962641),(879,3246987288378746650656),(880,2941275),(882,136355079987377),(884,13892796566),(885,120407060586646),(886,3416427),(887,3481963),(888,62266395009593959575568431),(889,11843327642267988451354),(892,68727262240860),(896,111611974123661),(897,68725584363552),(898,127005405601937),(902,3449203),(903,213862662881379),(904,6937153602761000305435512970862614),(912,202317387923473),(916,118210050629785),(917,127558852731055),(919,15571149026),(920,5906227232),(922,6174670880),(923,1121523314097250473),(924,623987673857896962906264961040),(925,73752592536779443454320793),(926,66527366348848),(927,111829881547431942942285874),(928,15089999657227509891106),(929,127008761372847),(930,69823878784447326914224270),(931,96768432914478),(980,8375664079363223412878),(985,108211921663782136115421222),(986,13356171447),(993,7933045809333962743950),(994,1842027226665984034),(997,96768164479022),(998,61146921947822517541241761887934545954),(999,125358755668143),(1000,8523382168583667310797),(1002,1121523865061097589),(1009,4125806661722910743014263376384913609589063714),(1020,963872582959571002),(1086,11807033183452638183479),(1087,1504246261309063238),(1088,183623744045126),(1089,8670987648569691291822),(1091,8523422700980246069390),(1092,127558852665510),(1093,8744783628215493673102),(1094,136349106503729),(1095,1950085030084952078),(1096,3383655),(1097,2213875027614258954266),(1099,1058448728514674830),(1100,119857237147681),(1101,226504563097632),(1102,13355924648406880313355),(1103,2029358041783033077782),(1105,3449209),(1106,13893034144),(1107,3088753),(1109,14497276102),(1110,14497276111),(1111,118761685901495),(1113,1026940026482163865),(1114,3383599),(1115,3088737),(1116,1585317101915709472),(1117,136354945843415),(1118,8523422707028097401039),(1120,104580127104908851625443387),(1121,297137347494716231541116469282),(1123,130872972157180921396854798),(1124,2150183023526277184971203076702218),(1125,1253521),(1127,11142297321521979711530),(1128,1585335794150318160),(1132,71946493676244855658828510660783128590),(1133,3481959),(1135,353),(1136,10470228001),(1140,6973639401789924311054),(1141,11142315338119512449038),(1142,121510666354899),(1143,1058466873409683663),(1144,1026937277300465809),(1147,4026990640),(1148,13355974798),(1149,9298122869241979469856),(1150,1121523315976560841),(1151,1396182408629731366),(1152,1139539913509134509),(1153,411078048925814595148352666896638757109794),(1155,1441220604195176496),(1156,481917599077490714),(1157,127008023134391),(1159,1441220603389673501),(1160,13355925646),(1161,8634058125027579388046),(1163,1044962122311065775),(1164,1558314196654506058),(1165,968376736571383963),(1166,10335035415),(1167,113811198836890),(1169,3514721),(1171,166029410254886),(1172,3481935),(1173,2744623),(1175,517964540790104090),(1176,12765664862997775466522),(1177,103367400792108542871592982),(1178,3481903),(1179,106394770266968804477763616),(1180,1040432681274695830),(1181,11031603344631304355874),(1182,3383607),(1183,411077715929231053555777641852316439298066),(1184,842269349196808334),(1185,3449175),(1186,3383639),(1188,12415533088),(1189,2214813719),(1190,1040432131183337622),(1191,176477790928928),(1192,1117010367546597430),(1193,68724845707293),(1196,1121496924475826326),(1197,113811266068650),(1198,963869287847886934),(1199,14315123807345938333762),(1200,1135006073687965820),(1202,371),(1203,120409073827982),(1204,138548934844507),(1205,6979977264),(1206,113811198787734),(1209,3383631),(1210,15503843409),(1213,927825094242844729),(1214,1040432681274695833),(1215,138550948626493),(1218,343),(1219,1135035759427665981),(1221,63228495937586),(1222,4243215057748501389391),(1223,114912589840528),(1225,3481969),(1226,1116978479696125980),(1227,127558851780647),(1228,138554371612844),(1229,14295900304),(1231,3758481440),(1232,127007553347726),(1233,63779392602162),(1234,120410080493651),(1235,335),(1238,32989040082969),(1239,118208037339289),(1240,136351858475181),(1241,1053962723422486682),(1243,8486484158686758821927),(1244,103366643761203),(1247,981886983817895994),(1249,247607957310063223078939590666),(1250,68723436552224),(1251,972895730301067417),(1252,837748151007264784),(1253,58830449360938),(1255,1117021357562339383),(1257,13651153631026661179442),(1258,14429839520),(1259,59485062437019639940397353020015870024),(1260,359),(1261,136349642858551),(1262,76170997623369657875005612),(1264,9298140883638609731611),(1265,138553096110173),(1267,233651523108934),(1269,120960977617083),(1271,127008761053359),(1272,96768768680081),(1273,11437499272096421175334),(1274,13208332681418425950255),(1275,13892845718),(1276,125908511481958),(1277,1058466322848465038),(1278,96218677321873),(1279,1657391190574424112),(1280,96723216208173269390852128),(1282,6174736409),(1283,36573806464478870050832398),(1285,30239791251481),(1287,13651108582383788974135),(1288,9335079442422691348680),(1289,2029367053930090143766),(1290,193520220766225),(1292,11585073225236054728730),(1293,109411771653779054783848495),(1294,193519952715808),(1295,136901412487222),(1297,127007485976746),(1298,1116994972370288697),(1299,136349643120727),(1300,4612167936026800947247),(1302,1711436585058926652),(1303,202318528995345),(1304,13892903066),(1305,972895730905194646),(1306,1657393389530382384),(1307,3449191),(1308,136353804386393),(1309,111230326025554212321706032),(1310,14430126247),(1311,12683968544),(1312,114363102478511),(1314,118211594494102),(1315,100954604150796859099545614),(1318,13893189830),(1320,113813011087535),(1323,963883580156223566),(1325,13892845721),(1326,8486186851289478258712),(1328,6863017558368784269427),(1332,1026938926232289433),(1333,544984488548237329),(1336,1116994974383554617),(1338,15052993573043837698114),(1339,4026794001),(1340,9298217483321558556876),(1342,68725584314442),(1344,127007620407462),(1346,1441220603993653277),(1347,463919145969901590),(1348,1630371791766306890),(1349,1540278906819895321),(1350,297140974714950986839901093940),(1351,14430126223),(1352,309517956149306867213540851746),(1354,6174736463),(1355,1116992773615460380),(1357,120960977551547),(1358,1053962173465280687),(1359,1117005965339328544),(1360,1139539913509298381),(1362,1139528365683449910),(1364,136351656902713),(1365,11806479223651947700256),(1366,113809722359953),(1367,12282232974),(1368,11208491150),(1370,120407261945998),(1371,13892821145),(1372,74961887246206006582435872),(1374,120410617364573),(1376,120407060521102),(1378,202317388111945),(1379,1414162721406165018),(1380,113812004118673),(1381,481939041164943407),(1383,517946396431958042),(1384,309515236398254127625273671714),(1385,202317388120143),(1386,1121521666105204940),(1387,1135026966689980494),(1388,1058466322848489614),(1389,1058448728514699406),(1390,14429716625),(1393,1657393389530579023),(1395,927825091356975152),(1396,10201727009),(1397,12618036865563303231567),(1399,1612355193965133894),(1401,68726658031664),(1402,129207314809039),(1403,108202698242195238399959087),(1404,12282208401),(1405,113811266068646),(1406,1117019716348870822),(1407,10335993889),(1408,1135043460975263849),(1410,8707921672960638042284),(1411,12349530287),(1412,684626314170916880),(1413,10067492897),(1415,8080367507011749019670),(1416,1657393389530382383),(1417,114363102257303),(1418,1135036313881641130),(1421,102264849514512),(1424,202317387915311),(1427,15503917271),(1428,1117021365884239977),(1429,108202661326189092844003375),(1430,1062978719843836079),(1432,127008090284239),(1433,1666456664415027250),(1434,9150548929847785488473),(1435,13355924648408021327914),(1436,175925887434777),(1437,500916249595990120877827675837286534676546),(1438,963883580156223569),(1442,127007553347729),(1444,1540278906014588953),(1450,1540347076943732806),(1452,1630361895557636173),(1456,12282109985),(1457,127008090284182),(1460,113648177664765879021682744),(1461,13893034017),(1462,127007486197935),(1463,9298217483320551882939),(1465,113811198918822),(1467,1026942225773822109),(1468,1310874),(1469,14698152093),(1470,13825605713),(1473,8486186877130685997079),(1474,95667175784480),(1475,118209782366265),(1476,1121521666105114777),(1478,83016886444082),(1481,8670996655768945770638),(1483,10738679823),(1485,1441220604195176480),(1488,120406858768467),(1489,1441220604195110944),(1490,1139513522210095258),(1491,297140974715023048830978760738),(1493,11437499272096421175318),(1498,130306826453197),(1499,8633913996085943459883),(1500,8634004010904221769771),(1501,1035926881885814886),(1502,14942425704639981224002),(1504,481918149437284378),(1506,9150620988537844391975),(1509,202317387915281),(1510,175925887361056),(1511,1135024762164027481),(1512,413),(1513,202317387923503),(1516,127008761258153),(1517,1116992772810154000),(1518,136349106503713),(1519,1135026962529230864),(1520,414374600185864224),(1521,1116981226327212048),(1522,8043708243427744768027),(1526,9297978718315480530976),(1528,12550668445),(1529,8634112156672665083962),(1531,66526292607008),(1533,10470162465),(1536,13872496536164535566369),(1537,1693419987324821559),(1538,13208332681419566997542),(1540,1053955570891857998),(1541,1117005969499996217),(1543,123616354661145993307029538),(1545,127008761307311),(1546,91277847448039477437923375),(1548,113260167282721),(1549,111829881506892948957519927),(1551,1135035763588415581),(1552,3758489632),(1554,9150639005135377129515),(1556,120406188081185),(1558,1116994972370542650),(1559,810742502202146832),(1560,1135020366264770638),(1561,1135024764043100249),(1563,1035911484024758359),(1564,8043708236831480209423),(1567,9298212957725321977899),(1568,1117010367815032890),(1569,14698373280),(1576,963872585039945786),(1578,12349530272),(1579,15503655095),(1580,118209782218897),(1581,9150512881256066572303),(1582,1135026962529230929),(1583,1117012562409136157),(1585,1504258906229694478),(1586,102264782405665),(1587,96217536315537),(1590,94909974701381909530165295),(1591,118209245290641),(1593,1058470171273437386),(1596,14497276047),(1598,113259361976353),(1599,119856431841313),(1600,128652524994593),(1602,128653061865505),(1603,12482723873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21522ebc5d71459 0x138c41284a50922 0x188642184e70602 0x17c231cc5470105) (w 0x2cb41d1464788f6 0x1e7234ac8550d27 0x15d2352c77f0e52 0x1dfa10dc13f0436)) (q (w 0x31408e87e90c4a 0x2f040fd879d041a 0x18961d186c50b3a 0x139427181d509fd) (w 0x32442141d583d2 0x51c2f884990266 0xabc15882b30f3a 0x167436289090bf6))) (q (q (w 0x21540c781d51776 0x136427484e3160a 0x1ffc40987b709ce 0xe8c0f485750406) (w 0x75609e813f0272 0x22bc63c84a50581 0x96c12f80a90866 0x13a417b815d014e)) (q (w 0x2eec27383030602 0x86c27184e5122e 0x217409f8139027a 0x25741408134894b) (w 0x17d442e84a50916 0x86c0ea89171776 0x13a409c84e3027e 0x29820eac4e5027a)))) (q (q (q (w 0x21740ae813504be 0x4fc48b8bbb0bea 0x139409e813909c6 0x99c0d9415d83aa) (w 0x30bc06880b68367 0x43408b811f0f3a 0xa0609e813f0272 0xa040ae81b30fd1)) (q (w 0x160a252c5f510ba 0x12643ce4583814e 0x1aa415782b50be2 0x129441a85830c3e) (w 0x139c27485f50502 0x1ffc09e813f0272 0x161c39a44a583aa 0x17c423d863b0d63))) (q (q (w 0x1aa421f82af0562 0x139c26c84e905a6 0x187c42e88130f6e 0x4f41208139027e) (w 0xec6378c2e8d83 0x4f409f8139023e 0x1b062fa86c08dbb 0x1b7436085830fd1)) (q (w 0x210c0ea87ff106a 0x17d442e46c1894a 0x199c01d46dd8366 0x5743f486dd021a) (w 0x57636084a51086 0x210c39f8291125d 0x13fc23d84991776 0xabc38681430be2))))) (q (q (q (q (w 0x189424f85fb0f3a 0x139427484e30d8a 0x4fc09c81e909ce 0xa461d1818f027a) (w 0x1fa4053c0a70a41 0x17ec376814b0392 0x4e40f484c908be 0xe8c0c7813d027e)) (q (w 0x24ac1cd41c9906a 0x50c18383bd124e 0x27e427f84fd104a 0x138c42181c910a2) (w 0x20d41d1818f09ca 0x12642f841c98522 0x1b14312879d055e 0x2c140f488550392))) (q (q (w 0x13a4271815d0746 0x7543ff813d09ce 0x1e744d7803a82bb 0x9f401982d5018a) (w 0x204c3db84d90902 0x1ffc0ae8961056e 0x72609f8139027a 0x756086811d0b15)) (q (w 0x95c3bf82650fd1 0x174c2128453043e 0x2e6c23d825f08ea 0x139427481d505aa) (w 0x4fc09e813912c2 0x17dc3ff8bd10ce2 0x40412b41d582ba 0x47459c85a704be)))) (q (q (q (w 0x1fa4101852d0efe 0x75406286d70d02 0x5744b082b70bee 0x19c409e813f0272) (w 0x72442187ff17a2 0x100c56286d48203 0x204c3db84d90a8e 0x15fc41241c983e6)) (q (w 0x72442a8a79037a 0xb545d184811086 0x1a843ff830109c6 0x4e40ae896108ca) (w 0x9f20dec13f027a 0x8dc421848101e6 0x5744b082b7009e 0x1e7408e877f021a))) (q (q (w 0x6f408f8c2f022e 0x19c437d810112ba 0x4e45dd87ff17a2 0x2c12079c13f027a) (w 0x406273813d09c6 0xe8c0f4862510aa 0x5744b082b701e6 0x1ffc09e813f0272)) (q (w 0x72627684be81e7 0x4e40ae89610ffe 0x834271813f027a 0x138c08089170fd2) (w 0x40607987ff09ca 0x161c12f81790175 0x83408c82490502 0x245c27f87e90286)))))) (q (q (q (q (q (w 0x139426c84e909c6 0x248c07988130f6e 0x12140b8885d08ca 0x19bc32d85d90b32) (w 0x21542eb84811086 0x25843ff82b70202 0x4fc09e813902ba 0xe8c0f4862481e7)) (q (w 0xadc080885501e6 0x4fc09c815d12c2 0x2ad2079c7ff027a 0x2eec0de810d00aa) (w 0x80c2ce83a3122e 0x122c10d857512ba 0x19c437d88430f3a 0x175c5e88481091a))) (q (q (w 0xadc27284e909c6 0x4fc09c815d12c2 0x40607987ff027a 0x21542ba82030391) (w 0x258427180f30202 0x4f409f813902ba 0x45c35240f38ffe 0x3ca080c0f3023a)) (q (w 0x22bc30f411980ce 0x125421988250ba6 0x97c27284e90836 0x4f409f8139133e) (w 0xe8c5e886c70202 0xf142d7415d8232 0x13642ee8bd30ace 0x1b440f488130f6e)))) (q (q (q (w 0x2f4437d8101133e 0x5c60ae81190746 0x11ec0b885f110c1 0xe8c36882af02ba) (w 0x139c27481010232 0x1fa40be88248203 0x2cd408b81b30e62 0xb442fa879d10ba)) (q (w 0x3cc27384e90be2 0x4fc09e810112ba 0x29d425e41198272 0x7ec11585870f8a) (w 0x204c3db84d90d52 0x1224242810112ba 0x4fc09e813912c2 0x1764140847b0232))) (q (q (w 0x139c2718b2d10aa 0x2584240884301e6 0x4f409c847b0232 0x4345bd415d827e) (w 0x210c0ae83a30da2 0x2584246879d0902 0x4f409c847b0232 0x22c07b415d827e)) (q (w 0x310c19a8121007a 0xc0c180813d027e 0xf1c390403d81a6 0x574157803c81a7) (w 0x120424688430f3a 0x3cc23d811912c2 0xf609c813f027a 0xd42e985871291))))) (q (q (q (q (w 0x1cb42198b35086a 0x2f4420d87350ce2 0x1edc27284d909d2 0x4f4080895d1026) (w 0xd601e8139027e 0x4e409f85f51669 0x106c0aec101027a 0xd601e803510c2)) (q (w 0x43408b8b7b0f39 0x188403f4035806a 0x2a540ae896105ee 0x13a42718825077a) (w 0xa3440984d90606 0x4f4080895d01e6 0x210c01e8139027e 0x1b4434a407f806a))) (q (q (w 0x4644b082c50bae 0x138c3ce84a1022e 0x4e427383030602 0xf4079813d027e) (w 0xf1c39a4035806a 0xd4564875f023e 0xd6079803d00fe 0xc6a01ec98507e1)) (q (w 0xedc182407f8512 0x55c1be835d1502 0xd4006850513f6 0x4065e7887481e7) (w 0x1fa08ccbdf0635 0x55c1d883b3069a 0x36240800d002a 0x1c0203fc9450b45)))) (q (q (q (w 0x1a7a01fc03f0d86 0x4f61e78139811e 0x1fa09fc46d11d9 0x28e40ab83f10766) (w 0x1fe1e7808f0062 0x4c1be80f306d5 0x227a0abc01500ae 0x1fcc43487890296)) (q (w 0x1fb4505878282bb 0x17d40f4815d0bda 0x28fc07b415d8766 0xfc4cd81290116) (w 0x25040f0806b01f6 0xe8c0a8891f15f6 0x23c1d7807f02ba 0x5402b8013027e))) (q (q (w 0x28c1b5847102ae 0xd7c1f3403f8142 0x343bd413f85fe 0x25141f88a8b1866) (w 0x17d449b801b0d8e 0xd941d783b300fe 0x15c00a813f007e 0xf3c04780a30062)) (q (w 0x120c50a400d8142 0xfe3a887e50f1e 0xc2006c0950019 0x23c1838427071a) (w 0xc1c09e407f879e 0x293209ec4270062 0xdaa006c13d001a 0x3cc28283b90686))))))) (q (q (q (q (q (q (w 0xdf41d880a30026 0x2112079c057002a 0x2b43bd413d8076 0x18241f883ff049a) (w 0x119424f86b30d7e 0x41c062813d0296 0x27ec0ef83a3021a 0xd341e784d30a72)) (q (w 0x2b45c6413d8762 0xe9c1f480cb0406 0xf404a80a1001a 0xee401883cf011e) (w 0x41a01ec0a307ce 0x3cc09e803d08e2 0x28c04a83b10062 0x23c0098057002a))) (q (q (w 0x28400683a7021a 0xf61d08022801b 0x16fc2e185910201 0xbfc24b803c815b) (w 0x19bc184888e807b 0xd418240f38bf6 0x4fe01a88b2827b 0x5020a8c03514d1)) (q (w 0xd456a4141806a 0x57601a8b7682af 0xfba0b8c0351711 0xd43e74179806a) (w 0x6f601a862282fb 0xcea0e4c035110d 0xd450841d5806a 0x87e01a84d08437)))) (q (q (q (w 0x14aa115c0350729 0xd41434237806a 0x6de01a81b684fb 0x22f2140c03511e1) (w 0xd44454287806a 0xa4601a87448513 0x43a168c0351725 0xd4036410f806a)) (q (w 0xbde01a82fa80db 0x2e9a01ac0350bd5 0x175c35481fb07f6 0x2b2c1d142fb8bb2) (w 0xc063fa82f105da 0x203a181c1571661 0x2e8a182c81d14fa 0xc2615b8b9b02d2))) (q (q (w 0x259417782f1141d 0xbbc1768918866b 0x1d64c280748677 0xbbc176852707fd) (w 0xdae4ec84f686bf 0x205417882eb0296 0xbc417589f486fb 0xe6e4dc88fe872b)) (q (w 0x15ec5bc80c7101d 0x23dc15782ef05da 0x206c3648267021a 0x614544881d0bea) (w 0x11944e586ef0d7e 0x7a417882ed08ce 0x1dd452d880a818f 0xbb417585c71102))))) (q (q (q (q (w 0x119c3648929021a 0xb421d0c81b03d2 0x202c06a865500e2 0x207419d8881101e) (w 0x1afc2be82030bea 0x1194386864f1252 0xbac24f866f08ce 0xe8417782f105da)) (q (w 0x1f1c063881703d2 0xcee0d688c880e3 0x233c15781850735 0x19ec327865b01b6) (w 0xbac0a58aef0dc6 0xe8613381e905e2 0x8b42b388a70b7d 0x5142ae85fd0a0e))) (q (q (w 0xee63d788110286 0x19644c986ad0acd 0x15141a181e90736 0x1f1c1d08815061a) (w 0x6642a2863d0772 0x40c281ad061a 0x205413381e9051a 0xabc3e388170742)) (q (w 0x163c35685be8003 0xd0c12482030666 0x15aa1cdc6091146 0x50c2ae85071802) (w 0x22d445186fb0736 0x2ac3ba43b98c92 0x1fc10180c30496 0x163c21985030666)))) (q (q (q (w 0x18244a185bf0b86 0x1fe08683431146 0xecc02f80730ea9 0x5ec03f86ff0ad6) (w 0x2bf40bf8507011a 0x50c02081970aba 0x41dc81cd039e 0x20541a1826703d2)) (q (w 0x205c3e3881b0742 0x23403f4001821a 0x65c2ae817f0a0e 0xb8433a839b0286) (w 0xd0c13381e90002 0x1f1c40d83a1102a 0x1f1c2d986c9102e 0xc340cf81408003))) (q (q (w 0x141c28c85670a8a 0x206c3978343082a 0x7a45e886fb0002 0xdf440b83430f8e) (w 0x63e380c700e2 0xbb417589e708cd 0x1c619a87f480bf 0xbac2e7407f8002)) (q (w 0x220c18240ab85de 0xe5440a83430bea 0xbbc176849f146e 0x1fc02f880b0f8e) (w 0x31e0008301102e 0x86a0bdc3431175 0x5ec1be41cd95b2 0x31c40d80ab101a)))))) (q (q (q (q (q (w 0xc0403f8985102e 0xd2a000c0010f8e 0xc941b2821b067a 0x31e0be800080ff) (w 0x1a7c35f808f06bd 0x203c17782eb08ca 0x5ee00080c7101a 0xbbc175813912d9)) (q (w 0x4e600080c7101a 0x424122810d0d15 0x28dc33d808f09ee 0x1fd424f866f0d3e) (w 0x4e406880d50f26 0xbc4175805b02f6 0x2034000881505de 0x17c40540c7818e))) (q (q (w 0xba40a040c7818e 0x16ac0d084d51202 0x288c40541398686 0x684511417b9102) (w 0x272c0c28a22848b 0xbc41768245102e 0x262a122c001018e 0x91403842e18406)) (q (w 0x916440880a80e3 0x1a8417682eb00e2 0x304c000407188ca 0x91406380710686) (w 0x119435082ed05d6 0x272c0c2817a80e3 0x11943508071102e 0xbc417682eb018e)))) (q (q (q (w 0x4e411a40018002 0xbac03a40718686 0x8440d407585de 0x1f7c24f89430156) (w 0x2ae02f880b0002 0xc9448540c7901a 0x1dd408e85928273 0xbac23185710866)) (q (w 0x20520bdc0c705da 0x5ec40d8aef1216 0xbac440869d146e 0x43ef82f105da) (w 0x202a0bdc0c7064a 0x31c192817b0426 0x1baa0bdc0010fbe 0x843ef4213812e))) (q (q (w 0x202a122c80b0002 0x1b8457742e980ae 0x724062881507fe 0xbb417580a50ca2) (w 0x43ef82ef05e2 0x31c405817b101e 0x17c17482451036 0x1b7c2198c7880bf)) (q (w 0x4340918755077e 0xbb41758651020a 0x31e00087df014a 0x28f400b856f085d) (w 0x17c06880cf081a 0x5ee00087df014a 0x79c03140c7818e 0x31c405805b0f8e))))) (q (q (q (q (w 0x1d5408686510082 0x2940bd81050246 0x2032031c0010fbe 0x256203ac06300ea) (w 0x206c3ba809705c2 0xbc403a84390876 0x203400087df05de 0x262a031c05f00c6)) (q (w 0x80c02f82ef05e2 0xbc4175836a80bf 0x25344cf87c680eb 0x97c0a18075102a) (w 0x29402f825704ba 0x1e4c08b80ab101a 0x600087df00c6 0xd0c1f5838716dd))) (q (q (w 0x18e164823680bf 0x75a03acad70de1 0x31cc57a40ab83ee 0x42a063ca7906ca) (w 0x726051817b8092 0x2b6c4a080b10281 0x15c0de40b18342 0x75e0918c58837b)) (q (w 0x1b1c05d8c5d0835 0xf1c584424597a2 0x2f443638245126e 0x47c1ad8a14848b) (w 0x416e86b08593 0x7bc0f982c70906 0xf942e6817885c3 0x5e65b183290642)))) (q (q (q (w 0x106c25e848301c1 0xbae605899e85d3 0x1fc43f583bd0e79 0xfdc0d742ed83d2) (w 0x98c54f83bd092a 0x267c11482ed0d92 0x1b44232892308ce 0x1142fc41af85d6)) (q (w 0x30143dc42ed8002 0x20da177c12b0262 0x10e405d42f1986e 0xc165fb882c8603) (w 0x65a190c43b0175 0xca60bc80130652 0x2da028c05105a1 0xf3c59943358246))) (q (q (w 0xd2e00086bc867b 0x180a1adc0010bfd 0x459d435f8002 0xdf6000848e86d7) (w 0x257a1cac0010d0d 0x4344439b8002 0xee600085f88743 0x11a2001c0010005)) (q (w 0x41ee43e58002 0xf9e0008a8c87bb 0x2a421f4c0010939 0x45de43eb8002) (w 0xffe000893e87df 0x270a206c0010da9 0x419544258002 0x109e00084868657)))))))) (q (q (q (q (q (q (q (w 0x3d2064c0010191 0x401940f58002 0x11a600088d88067 0x29d2224c0010891) (w 0x42c3446d8002 0xce6000833888e3 0x2b420adc00102b5 0x410844878002)) (q (w 0xe8c0f081dc8003 0x122e03383a28423 0x2f6a033c0670bd1 0x19ec0fd82e303ea) (w 0x743a8448f8cde 0x763f687dd0fe6 0x1fb44018aab10d9 0xecc39a449790de))) (q (q (w 0x79c02181ce8933 0x127615786a883cf 0x24441f8c330db5 0xe8a250c83f0f12) (w 0xefc0f584a58cce 0x2132268c4a1107e 0xefc09087a70a02 0x136606a818289ab)) (q (w 0x7b40f88c0f08d9 0x178c1a886a9097a 0xefc3e0885f10de 0xdc439a41ed9012) (w 0x217c21b843507d2 0x12f441f830f10fe 0x13644bf81ed0a46 0xc3c43f84d508c2)))) (q (q (q (w 0x7ac1d181210f4e 0x20fc1df84a109a2 0xa0c58341eb934e 0x2fdc25e88751866) (w 0x269c25583a3107e 0xefc41f81eb0fe6 0xf94235846c83d7 0x92a0f6c093082e)) (q (w 0x7c613385c10ae6 0x1da202ac0550745 0x94c14c4371942a 0xd5c44e425385c6) (w 0xa5c016829885c7 0xefe37982e486af 0x248c1f88ba1017d 0xfa63388679128a))) (q (q (w 0x1d5a20bc3b90bf9 0xa5a027c04f00b6 0x18243078bab05b6 0x11ae106849f0cde) (w 0xa6e14d860d06fd 0x20a250c08f049d 0x1734372408382d6 0x12ae19b88c282d7)) (q (w 0xb941738a1d0452 0x15e2268c6710d8e 0x8bc49c44d589de 0x15a40da84d0845f) (w 0xb3c1d144d98ad6 0xee427085fc859f 0x8340c3818d0af2 0x63421244e3825a))))) (q (q (q (q (w 0x183c14c837b030e 0x50c12742998cde 0xc7618e813c89cb 0x1da21f7c3ef0265) (w 0xf2407c44e7823e 0x31e205ac0b50282 0x19f418a40f988a6 0x23dc198822d035a)) (q (w 0x4ac0a2866b08ba 0x16f40e881cf04ce 0x1a8438d864f073e 0x18042328bd10cde) (w 0x2d412d43158082 0xe9c34d808704ba 0x4340f48b7d062a 0x2fec63e800f000a))) (q (q (w 0x17da002c43317ba 0x1bac28e800501f2 0x5445478bfb007a 0xe8c05184111156) (w 0x44024810d0cce 0x10c2002c0f900ae 0x1d82007c42f0ade 0x14084403d823e)) (q (w 0x2ba2002c0a3021a 0x28c0028b0b0092 0x1260c28540800b 0x6da043c2c10745) (w 0x2d60ee81df02ee 0x4f207cc97f0dad 0x20443a4151948a 0x1b5c16d85d08103)))) (q (q (q (w 0x7760068428836f 0x2b7218ac0530745 0xc9c0b743318246 0x90c14b416f968a) (w 0xbb42fe8037030e 0x98c13082db08d2 0x32021cfc64f05be 0x4221e4cc851196)) (q (w 0x2ea218c05b001a 0x1034236836d065a 0x196c12540bb8912 0x168411383a48497) (w 0x272a196c3950e2a 0x2132016c02d005e 0xe8a017c7990982 0xc3c178419b8336))) (q (q (w 0x13a656d83a28983 0x26b2276c7370745 0x80c0ed44ef856e 0x76e0a58b2b049e) (w 0x1f843f2898d0fd5 0x13fe159816689fb 0xe8a280c2b305c9 0x2c41d142098412)) (q (w 0x18c16682368163 0x250c0f883f080c7 0x11120f8c8a30c12 0x3c41d142cd856e) (w 0x250c06e871081e3 0x37627e849f0122 0x15dc10683d50ff5 0xb640b443f18af2)))))) (q (q (q (q (q (w 0x1116398882682d3 0x20b443683530a1d 0x12f20cac439032a 0x19c41844353878a) (w 0xc2622f866917a2 0x254431a44fd8bde 0x1476620859a8a07 0x1fc2293c0b51271)) (q (w 0x14ae3f587e701ea 0x1242296c2b705f5 0x212c433886d077a 0xc3c0f14491905a) (w 0x212c43383bd15d6 0xa0c4be41e3905a 0x30844e787ec8a83 0x126c3f6456f9396))) (q (q (w 0x126e3f087dd0f1e 0x15ce24a85c91059 0x1b620a7c637029d 0x7421afc4cf06be) (w 0x16f442d457583d2 0x57c11785268aef 0x8be1a186b882bf 0x10160fa83c70809)) (q (w 0x149e2198b311881 0x10cc21c8b310061 0x201c53882d28aff 0x15aa2c5c5270b0f) (w 0xe8a268c3bd09a2 0x137c2b3415f82be 0x122418d456789ba 0xd6c32043b5876a)))) (q (q (q (w 0x134637d84d086b7 0xacc15881f3029d 0x19c428084d08b27 0x1406062889289a3) (w 0xc6618c83cb0751 0x168e26e84df15a5 0x249a2c9c5930d31 0x17bc41745a78256)) (q (w 0x16be02982908b57 0xb822dec2670101 0x1a645b4843f0b2a 0x1f7453885870c76) (w 0x10fc221836a85c3 0x7d416445cd8df6 0x197421f836a8593 0x168c1de8731092a))) (q (q (w 0x201c17087fa86d7 0x1c6c33887fd0f5a 0x1b242c942e197a2 0x1fac106863b04ce) (w 0x2f44338884f0f72 0x1da22c9c49f0c12 0x153429745cf83d6 0x271c08d418b8316)) (q (w 0x62080c4330202 0x1e24026801f0136 0x170c3988275105e 0x7e58088750202) (w 0xb4c056808f0859 0x83413383a50afa 0x50c183801f0fe6 0x101413d8aef0ed2))))) (q (q (q (q (w 0x21d443784c91602 0x28dc5e8871b10d2 0xd2200fc49f0e1a 0xb644ff856b036a) (w 0x26e284826f04e6 0x9d43be876d0f02 0x1b4404d899e815b 0x46e1e3828a8203)) (q (w 0x9be302871707f1 0x9d650e843308c5 0xa2e18083b315e9 0xe8a025c04b0745) (w 0x137c2f0415982b2 0x28cc09e434989c2 0x173439a43f9827e 0x212a216cbd10e62))) (q (q (w 0x3a2231c8671266 0xeb41838aef00a6 0x7cc17340538752 0x1fec2d6880881d3) (w 0x15361de87f6875b 0x2022074c26301d1 0x1fec2a685ad0bea 0x214c184886e8b9b)) (q (w 0x176625f88688ba3 0x2f4437d84d903f5 0x1eec1e987c089b3 0xc721e9c12d0262) (w 0xc76215842f07be 0x13ac598844b0181 0x43e22c810e8183 0xec21efc8eb0791)))) (q (q (q (w 0xd342f9427784ee 0x4c6098835e8897 0x86a1a9c44306a5 0x14c14083cb076e) (w 0xd9414586c71122 0x81c1a5808280a7 0xde4127850d041e 0x1f7440087fd0296)) (q (w 0x127c51b86091006 0x4fc0ee83f88107 0x170a09fc13d062e 0xc30b41dd84d6) (w 0x9c03c8003808e 0x10c402d81cc80f3 0x2ac416041cd86ca 0xf5453e420780b6))) (q (q (w 0x19fc0a6886884d7 0x18fc58942818296 0xb0602d81090cce 0x1fec3a9814d1011) (w 0x1cd46378b7c829b 0x168c07140e781ce 0x10d41de8495061e 0x30b42cd40e3886e)) (q (w 0xd7e2a683ac862f 0x11fc23e835313ad 0x208441684c90a12 0x127c51b88271046) (w 0x9d40718030875b 0x148c1888c5f0797 0xef45e886fb0d42 0xc462328923092a))))))) (q (q (q (q (q (q (w 0x2cac0e9820b0261 0x19bc32d85230296 0x4220e9c49f146e 0x2df21fcc11304d2) (w 0x278c24a44319196 0xf32221c4651246 0x16e02d8a4115b2 0x14ec53c83871481)) (q (w 0x16a1c3c3651106 0xff4060405b86ca 0xff652083a28183 0x1d4c3c883c712a5) (w 0x132c2be44599012 0x1dcc0ee880688ff 0x1e24348884c83bb 0x27cc26a85be8b87))) (q (q (w 0x247a26ac20d0b22 0x1514237459181ae 0x6760ce83a288df 0xe8a0d0c1a10745) (w 0x5841d1405980b2 0x7660ec83a282c3 0x6920d1c1c70345 0x77c1d141a5838e)) (q (w 0x7e60fc83a283bf 0xe8a0fbc1f70745 0x71c15045bf94a2 0x15660e385588543) (w 0xe8a057c0af0745 0x5f41d145dd8f52 0x178654e83a282fb 0xe8a2f4c9fd0745)))) (q (q (q (w 0x108c1d145eb8d4e 0x17e644b83a28847 0xe8a2ffc96d0745 0x1dc1d14603960e) (w 0xbd617a83a280ef 0x2c12306cb130745 0x2dcc1d14617838e 0x18860e388828c3f)) (q (w 0xe8a292c1c70a49 0x9b41d14237846e 0x188e0e3868e84db 0xe8a312c7430745) (w 0x1cac1d146378e0a 0x2de05b83a28c7b 0xe8a31fc9130745 0x247c1d1464192b6))) (q (q (w 0x195663783a28c93 0xe8a12ac2550745 0x60c1d1465998ce 0x2ce05983a28307) (w 0xe8a32ec1c71709 0x11e41d1466793e2 0x71e0e381fc88f3 0xe8a0fec9ef0745)) (q (w 0xbdc1d145978b2e 0xb5e16b83a285ef 0xe8a0dcc1b90745 0xe241d1466995f6) (w 0x6fe0df83a28713 0xe8a308c6110745 0x304c1d14035806a 0x81610283a28cfb))))) (q (q (q (q (w 0xe8a033c0670745 0x18c1d1407180e2 0x2ae05583a280c7 0xe8a19ac3350745) (w 0x2d41d145418a82 0x199633283a2816b 0xe8a027c04f0745 0x27541d145838b06)) (q (w 0x7360e683a28cff 0xe8a073c0e70745 0x2db41d14207840e 0x9de13b83a28d0f) (w 0xe8a160c2c10745 0x16bc1d1405b80b6 0xe8e2c883a28b5f 0x289a2c8c0050061))) (q (q (w 0x4240478a87012a 0x164408682bb0082 0x42404a87728577 0x318c18780411692) (w 0x452344c8010fee 0x23ba08ac10d094a 0x57219ec621067a 0x57619e83650632)) (q (w 0xa18cc10d16f1 0x306c1a1433d8056 0x138c14b468f898e 0x1a46049841689c7) (w 0x10b609a85910859 0x73403580170cd1 0x188402d83fd0b7e 0x16e1eb8aa106ca)))) (q (q (q (w 0x23fc0a1814b0cd1 0x18ec2c9865b03c2 0xb8410682410cde 0x4d440042e18482) (w 0xd344988a3a8d2b 0xb7429e85430a8a 0x3145678a19030a 0x1afc307808f15fe)) (q (w 0x119433783a50df6 0x164413383d717a2 0x164434a8543841a 0x16c2ea826705c2) (w 0x30840a1821085c3 0x846337865b13e6 0x1641088ab713b5 0x11c2a280d28d37))) (q (q (w 0xa40c286150a7a 0x52c30088cf006e 0xe4c34d81e90722 0x193c5e886fb0ce2) (w 0xa4001453d8cde 0x52c30088cf0416 0x14f455b803a8d3b 0x212c43380330f4a)) (q (w 0xb8440387bf10b6 0x1fda02dc3d700b6 0x1ff4400854d085a 0x15410842e184ce) (w 0x10b61338241035e 0x2bfa29ec10d0cc9 0x14f40a585df01a2 0x99c1d2808f085a)))))) (q (q (q (q (q (w 0x834337865b11fe 0x14f42a1842c8a7b 0x16c2ea852305c2 0x7d4025876685c3) (w 0xcaa216cc210422 0x25ac2b482b30a16 0x10b429ec16903f6 0x6bc54f873507ee)) (q (w 0x219c42d85230482 0x2f4437d882d077a 0xf922a1c66f0c1e 0x118c1a7846d0126) (w 0xd34030884b03c6 0x16442d8850f061e 0x1b1c35086b30a86 0x219c5e883bd08ca))) (q (q (w 0x201c3df885b105a 0x16e2ea805b05c2 0x1b240f1c6550ea5 0x16440188405185a) (w 0x200434a8bd10152 0x2a61208a71100e 0x14e03f80530061 0x30b40ee88b7017d)) (q (w 0x1fe1988655137e 0x1f2c091800900e5 0xc040f089bf0766 0x19ec49182e7017e) (w 0x1fe460187270e4a 0x1d4c029807f0062 0x904538805b0236 0x16440088070a12)))) (q (q (q (w 0x43452d8c648013 0x12b433a40098012 0x14241208a710722 0x15aa029c14b100e) (w 0xc1c4c983af0766 0x300c4e486290e46 0x142c8811f0ff2 0x240a581e900a6)) (q (w 0x20044038a710a12 0x261c9805b0482 0x6cc21988ad0061 0x2d52029c26705a6) (w 0x1b1c10d8307128a 0xd941458ad913f6 0xac413740738872 0x1aa438d81f303de))) (q (q (w 0x1fe1338bd10c76 0x2fe08684a50571 0xfd4189411b80a6 0x18ac389868d0b42) (w 0xacc15881dd8c5e 0x144428980db0f72 0x4d626e8439026a 0x19ac22e86b30ce2)) (q (w 0x10e41c9846517a2 0x14c13385d50b22 0x46e004805b0236 0x7d45f180770211) (w 0x164610868b03c2 0x73203bcbd10ce2 0xcc247884b024a 0x276c55b87a5056a))))) (q (q (q (q (w 0x216c3df824100ee 0x47446580ca80ef 0x46c004807717ba 0x1874069804680ef) (w 0xdc31686150dea 0x226c32782b3031a 0x98c13086710df6 0x19bc36886010bf6)) (q (w 0xe4c0f4899f17a2 0x32a069c85b0f7e 0x34c086811d14b6 0x46c4338077178a) (w 0x8fa004c2410012 0x10cc051842f00aa 0x6cc31d82d30062 0x1a8415d407784ce))) (q (q (w 0x129406540d388ca 0x1de05f80768237 0xcc408480951471 0x1e943b38be30096) (w 0x142c0da832a839b 0x7d419f8bcb091e 0xc441fb81cd00ba 0x2f4454f87350df6)) (q (w 0x175441683bd0a46 0x24433824100b6 0x219c1de80d300ee 0x1760048077105a) (w 0x2403bc241035d 0xfec19540d380ba 0x4d41598b21152a 0x1bec21c851101b6)))) (q (q (q (w 0x19ac22e86b30ce2 0x99c054846517a2 0x16442ea81cd8872 0x148c02d805d01a6) (w 0x82c0988b2a81a7 0x19bc24f865b146e 0x1dc2c88607008a 0x219c5e283bd03d2)) (q (w 0x1740698807105a 0x16c29182410012 0x20bc1b588688013 0x2f4415b86c70df6) (w 0x14c13380a90d52 0x241a029c0090a46 0x344028405b83d2 0x129402d81cc80a3))) (q (q (w 0x47421c80cb09e2 0x99c2c8810d0a46 0x19c4054800900a6 0x232c247405397a2) (w 0x16e43a82b70482 0x52c06d820b073d 0x1e9455b882d094a 0x16c0868591022e)) (q (w 0x19c432d860f10fa 0x219c5e8866f056e 0x201c3df885b10ea 0x4fa004c00900a6) (w 0xb42029c361089a 0x40a02dc05901a2 0xa64062829508ee 0x1de09084a480bb))))))))) (q (q (q (q (q (q (q (q (w 0x92404781e500b9 0x19bc32d824d11ee 0x34e0c6800280bb 0x1dca098c5f50011) (w 0x93404780910cb2 0x7d43e587530286 0x19bc32d8c2103c2 0x6360b484d0827f)) (q (w 0x233c105812d07fd 0xa419d41cd8296 0x1eb44008601119e 0x7343dc87e283cb) (w 0x8a40f2820d0566 0x7a436880e9133e 0x196c3278bd10ce2 0x86e24f870d0cde))) (q (q (w 0x8fe27084db0af1 0x6b40cc807b06b5 0x9241268029025a 0x52c30088cf13e6) (w 0xac40a287e28333 0x1ee410682b313e6 0x7a406d81991002 0x7a40cc80da84df)) (q (w 0x82c08f80028333 0x233c3fb87b10052 0x193c0a58b2b0c02 0x127c51b866f0cb6) (w 0x12c3a9428b8b22 0x4fe610813f03ea 0x1b44074826103c9 0x19c43fe899f03d2)))) (q (q (q (w 0x796337864f17a2 0x17f40a5820b0771 0xa5c09681870fc6 0xb6c131826106ae) (w 0x83411f859104de 0x268c28387d4852b 0x10ac18383cf09ea 0x196c127808f085e)) (q (w 0xa6624f8a370cde 0xc40fa83310ea5 0x2a1409f8c210f22 0xe8a15dcbd10ce2) (w 0xe1c22c82d3824a 0x4843c842e1956e 0xb843fb8401094a 0x202415d82650ee6))) (q (q (w 0x25fa170c3d70262 0x1e240fd82e7956e 0x844184816904ca 0x4c4291831180b2) (w 0x1c3411f866f0c1e 0xc4e170820d093e 0x8440fa804b0ed1 0x12541fb853d1842)) (q (w 0x21a441783bd0e62 0x1c3411f83130612 0x127c36386fb0c1e 0x4c42918bd10cde) (w 0xa62170c2e1041a 0x52c14cc03108a6 0x97c434821b0f12 0x16cc4cf85ef0cc6))))) (q (q (q (q (w 0x1c3411f8bd10ce2 0x794189c20d093e 0x4c4004852305c2 0xcae1e7847285c3) (w 0xcee08684a518c9 0x192419fc0c50c21 0x12921adc10d00b2 0x1540834387821a)) (q (w 0xebe05f82e08747 0x103c0b880950c99 0x234428583ea87cb 0x1fdc2a68af71642) (w 0x984300804107ca 0x7a43a9825f04c6 0x2024632811f0332 0x4c429187ad1002))) (q (q (w 0x19c41708591021a 0x193c5e886fb0d8e 0x127c51b866f0cb6 0xa521fbc009075e) (w 0x196c3278bd10ce2 0x127c386866f0c1e 0x1b641ec847e881f 0x116630285fd0772)) (q (w 0x93c13182610296 0x61c062891d074a 0x12fc36b8357025a 0x83411f840f056e) (w 0x196c307870d07ee 0x16441d7866f093e 0x242d9852305c2 0x82c1ab83b885c3)))) (q (q (q (w 0xf2c39843af806e 0x148c434882f0773 0x1a845e886fb0d8e 0x2ea1e5c46108ca) (w 0x5c3e540bb8f8a 0x27ec4bf81fb03c2 0x1fda02dc05900b6 0x1b1c29188010772)) (q (w 0x11943508bd10df6 0x232c3c043b988c2 0x1b6426784f30ec2 0x7d419187c50abe) (w 0xd2424f8a370a46 0x90c5e8872d056e 0x98c13081ab025e 0x13bc4e28b9b0692))) (q (q (w 0x16c1e583b9056e 0xb8409885b30a46 0x183c5e8872d0ce2 0xb4a02dc0090cde) (w 0x5341328773156e 0x1b1c09888090576 0x912169c05b17a2 0x2c1608ab70246)) (q (w 0x21340be80330062 0x2f4436387c110be 0xdec0628a308583 0x78432087cb030a) (w 0xb4c16082b7138a 0xb0602d813100b2 0xcc42e381f517bd 0x278c03b8c330f12)))))) (q (q (q (q (q (w 0x1b1c41784950e62 0x16b442242d397a2 0x157c36c84cf09e6 0x28dc19187c50ac2) (w 0xadc1a489c5093e 0x4bc1218bd10e5a 0xd2413182610356 0xb4c15b89c51736)) (q (w 0x183c02d82c10b9a 0x2f4433786710e5a 0x2409885b30a46 0x1041d8405b85c2) (w 0x7a44fa8601060e 0x4be24f8a3710d2 0x18841b284c70bde 0x148c02d81e50262))) (q (q (w 0x6ac2f783ca8357 0x16c0f282e10262 0x14c09741ab8a46 0x93c2678031011e) (w 0x1e241478633039a 0x1b44074803704c2 0x52c493899f0cc6 0x1f0442f886903d2)) (q (w 0x193c5e886710a46 0x14e2f7866f0cb6 0x10c018833117bd 0x18040e984950f4e) (w 0x7a4417884d0066 0x1b1c3e0885f10d2 0x6ac02985ef17a2 0x4c4291805b03ca)))) (q (q (q (w 0x12c55a405385c2 0x4342528ae911c2 0x21341c3803a80b7 0x6ae05f80528077) (w 0x13dc183804d0761 0x1d4c3108365098e 0x14c400811f0296 0x1360d5849f146e)) (q (w 0xc1c16f85b50761 0x4340a589f500ba 0x177a0e6c49f146e 0xd240e6803d00a2) (w 0x131c097804d056e 0x14c098862106ca 0x1360d58bd10e5a 0x1acc350810d0d11))) (q (q (w 0x14c2c8804d08ca 0x21a40e9882e80a3 0xdc387828a825f 0x74c02e87b105be) (w 0x193c08685230296 0x4bc15b83490cde 0x16440d5804d00a2 0x1cb409882e100a6)) (q (w 0xcdc1b6403797a2 0xe7c1f585550126 0x15ac2a7826304c2 0xef459080db11a2) (w 0xdc3dc882703d2 0x14409782b70692 0xb8409885b3009a 0x1b1c33880530b22))))) (q (q (q (q (w 0x183c5e8872d0df6 0x2423286b30cde 0x1ec12640378356 0x97c001c0030492) (w 0x249c0e8802907ca 0x52c0f487531392 0x1eb44008c65023e 0x19bc32d864f021a)) (q (w 0x14c1c981ab0012 0x7a408f869c8053 0x193c2c887c110d2 0x1361c9866f0cb6) (w 0x233c300812d01a5 0x52c105805d05be 0x196c3278591021a 0x232c01e40518cde))) (q (q (w 0x47c08e80cb00a2 0x13415b83490726 0x4c40148bd10e5a 0x122014c1ab00a6) (w 0x249c2a2834d098e 0x52c590850f1656 0x2f4437d88010fee 0x1194350866f0c9e)) (q (w 0x1644014849f146e 0x142024c1ab00a6 0xf9a026c59103a6 0xd1c2a78261086e) (w 0x36c24084a911a2 0x211441383bd1642 0x16442d9811f009a 0xd2437d86c70ce2)))) (q (q (q (w 0x4bc5e8872d056e 0x6ac01b80290092 0x164417081310012 0x183c188400980a6) (w 0x1c34106823f0cde 0x2441254029893e 0x170c3c486b504ca 0x1e9c4f084b2806f)) (q (w 0xf5401b8ab712fe 0xde404820d109a 0x126404826b0ff5 0x1c3411f8309105d) (w 0x1812026c20d093e 0x1944f982b30292 0x19c419c8265135a 0x8fc337865b17a2))) (q (q (w 0x146106849f0e1a 0x14e4e285c70f11 0x1a1a02ec97f1359 0x1b1454b407b86ca) (w 0x146c34d821102d2 0x19bc24f860f0e1a 0x34e02c82410a46 0x34a097c1b31095)) (q (w 0x904004858b00f6 0x29ac0f140d382fa 0x201c2c383170a3a 0x5ac3e541318a9a) (w 0x2c9c0b080550c7a 0x12f42198b268293 0x5260a4800882d7 0x10b20d5c1210cfd))))))) (q (q (q (q (q (q (w 0xc145fb87bf031a 0x183c5e884eb0a46 0x127c386823f0cde 0x9040698131041a) (w 0x34c5be818d8012 0x12d41338a9e839b 0x12c2b98211031a 0x4c45e881cd0d8e)) (q (w 0x52401880d30482 0x594095814e81a7 0x30844f982b30562 0x8fc337865b0d52) (w 0x526106849f0e1a 0x164408684510235 0xcfc05b411b841a 0x43408d8bdd0096))) (q (q (w 0x201a069c0d30676 0x53e069811b8d92 0x88a0b2c6c901a5 0x127c13182610566) (w 0x216c4cf85ef0da2 0x13ac29181650f7e 0x53c10680d30012 0x57449787fa829f)) (q (w 0x73c3fb84b900f2 0x6b41238b2117a6 0x24c16383ff036a 0x1c340f8822d0a26) (w 0x117433586fb0c9e 0x19bc24f88f70ea6 0x108408f811717a2 0x1ff462085bb03d2)))) (q (q (q (w 0x1406980090f5a 0x1e6133814f0b22 0x2b3c16e81cb08d1 0x4ac57f80c50d02) (w 0x23c04989f3047e 0x127c1d2865b0e1a 0x57610685910cde 0x99c0a780d300f2)) (q (w 0x183c037890680f3 0x1be15b867b0cb6 0xd5c0b2c18708b1 0x984307870d052e) (w 0x19bc24f82db04c6 0x1efc42d820d02ba 0x53c2c88079100e 0x34c00484eb0a46))) (q (q (w 0x34e068822a80f3 0x8220a7c0570a49 0x61e03c80090686 0x267c0c3418d8d92) (w 0xacc30d82a2836b 0x1b4437d889b0397 0x7a442d87bf17a2 0x201c0da826304c2)) (q (w 0x17542758523031a 0x37a0c3c009030e 0x6ec3fb40df880e 0x61e0c385f6831b) (w 0x2361a1808d0e5d 0x2f44d881730281 0x2f612080950186 0x2f40bf80950185))))) (q (q (q (q (w 0x4341a1811d0196 0x61c002810f011a 0xfc203cc00900f2 0x1e2046c49f0e1a) (w 0x1f1423640bd8bea 0x1fdc2a684d9076a 0x1eb43fe88090b36 0x7f2061cbd10d8e)) (q (w 0x3144bf83350402 0x30c1068acf052e 0x61406385b309d6 0x2c5413681410442) (w 0x183c01880bd0012 0x189402d80790cde 0x2405e855b0c2e 0xe2c2ac8624821f))) (q (q (w 0x43e004810f06c6 0x2b3c2be80c51349 0x5ce24f870d041a 0x20243b982650575) (w 0x61429c809d02e6 0x27600284c7017a 0xf3c2e984f90851 0x15e42be825f0b1e)) (q (w 0x196c263820d1756 0x5fe24f870d0cde 0x153426c80550109 0x2740bf87ad0fee) (w 0x1408785b309d6 0x55c18e808f0606 0x136204ec00900f2 0x1fdc2a6818783d2)))) (q (q (q (w 0x2740bf81b58f5a 0xc0c0ab831d011e 0x1e42d984eb000a 0x2204ec10f0012) (w 0x14e40b9407b80f6 0x4fa0b9c4c7030a 0x2427580c304c2 0x30e05e80790b66)) (q (w 0x16c06181730409 0x14fa03dc00900f6 0x7361b280c38346 0x232c26c80411851) (w 0x1fdc2a681e908ae 0x119435087ad0ca6 0x22042098a1c83a3 0x1a845e886c70b56))) (q (q (w 0x1c34106857d08ca 0x98c27141d3893e 0x183c0ae82db04c2 0x83424f870d0cde) (w 0x8342be83d903a6 0x68c29f834d03a2 0x127c386807b039a 0x131c05e85b309d6)) (q (w 0xc40048079021e 0x2f42ad809d00f7 0x2741b18686813b 0x34c3c841a38012) (w 0x5cc40487f70802 0x68c03d8005017a 0xd8c17c810f0a7e 0x814004407b813a)))))) (q (q (q (q (q (w 0x1ee087807b0a6e 0x1ec04e83630185 0x83459087f68187 0x127c37d870d0afa) (w 0x2ed43e883cf17a2 0x30c2a283811332 0x131c05e800900f6 0xa203dc09d021e)) (q (w 0xa61ad80bd0a46 0xea41d883150799 0x163c2e9851709f2 0x131c0b8827d011a) (w 0xd34545853b0ee6 0xa43fd804907aa 0x156c03d84650d66 0x241818031017a))) (q (q (w 0x23c215402980f2 0x15f41e7815702fe 0x127c386820d098e 0xf54184884c811b) (w 0x131c2be808d0062 0x8fc05e80090a46 0x1e4106849f0e1a 0x1ec1af80bd13ba)) (q (w 0xa605f8029017a 0x19ec3b982e705c9 0xb240fa86d304ca 0x1fec3a98481029a) (w 0xa6c017408d9012 0x2adc062897f13c6 0x174c219845b0166 0x80407d8177068a)))) (q (q (q (w 0x13e427d87cb03c2 0x2bc1c1853b030a 0xa2406083fd0b7e 0xc41b082ff00b2) (w 0x1e404680590182 0xa4057807b017a 0x2adc5fd402f8012 0xa4057802f15d2)) (q (w 0x5a43e084d0805f 0x183c386823f0612 0x19bc24f804d0292 0xd7c026c20d17a2) (w 0x16cc00484eb0a46 0xcd204ec0bd00f2 0x226415b8c7f0d06 0x6140ff40af909a))) (q (q (w 0x2bc347803b097e 0x8342c8849f0e1a 0xa4017809d0676 0xa603d80bd0012) (w 0x20243fd89750b59 0x192a017c0bd0012 0x267c36880e904c2 0x17bc106823f0f82)) (q (w 0x127c338870d0167 0x16cc275852317a2 0x2f403c8009005e 0x23c183869e805f) (w 0x3141a681030762 0xf544e4892f0092 0x20243fd811f0902 0x30e2c8810d0726))))) (q (q (q (q (w 0xa5c1ab812d02c9 0x57416d826104c6 0x127c307870d047e 0x34e10685910cde) (w 0x13ac291802f0186 0xd7a017c0bd0012 0x2427585230166 0x2f4433880bd0b66)) (q (w 0x1e4017849f0e1a 0x1aac0a285148167 0x11b41ca86430dce 0x25ac1a78551086e) (w 0x120459088d1068e 0x1fdc2a6804903d2 0x146c06988090ff6 0x1c3405980050b22))) (q (q (w 0x127c36386fb0c9e 0xa40178bd10cde 0x16cc00484eb0a46 0xa603d80bd00f2) (w 0x6741b286310c81 0x7dc320407b8052 0xa40ce80bd011a 0x164060408d80f6)) (q (w 0x30603d80790012 0x31449e84a10bfd 0x50c5d183bf0ce2 0x19040ef82b703c2) (w 0x3040188059006e 0x67403d808d041a 0xba03dc029017a 0x1d4a03dc07b029e)))) (q (q (q (w 0x7a40fa80d1066a 0x153420084d90f22 0x2363d688090fee 0x1a5c1d0832f07b5) (w 0xef40c3804c8183 0x132061c7c1105e 0x17bc2d984eb0a46 0x16cc04685230186)) (q (w 0x1e405e807b09d6 0x2cc04e404d8012 0x1162026c07b009a 0xd5c11f8297025a) (w 0x1c3416d826104c6 0x19bc24f815d0c1e 0x8342c8852300b6 0xa40d484eb190e))) (q (q (w 0xcea03dc009009a 0x1ec017804d06b6 0xaf4347846e805f 0xadc24083d50bca) (w 0x2bc39686bf0e1a 0x2f44232849f0076 0x67419d820d0b22 0x13401480bd0012)) (q (w 0x83c2be402980f6 0x1cbc31384c7019a 0xd541bf850708da 0xf541a3856b069e) (w 0x1240f481170902 0x20243fd87f70a9a 0x1afc38680d30a36 0x119424f86c70df6)))))))) (q (q (q (q (q (q (w 0x13ac291802917a2 0x164400280bd0012 0xa6017807b009a 0xa8a017c3430cf9) (w 0xf1437d843507d6 0x1c0c15f82c304c6 0x1b444cf85ad17a2 0x1eb440487fb03d2)) (q (w 0x1e42fa85b309d6 0xac40e5403b8012 0x1b444cf80e91136 0x19c43e0885f03d2) (w 0x1262f78bd10df6 0xbc19480310076 0x16cc2758523018e 0x2403c83430bea))) (q (q (w 0x7b405d402f8052 0x98436386a10d66 0x119439884d90e6a 0x16cc27582bb17a2) (w 0x17d440487fd0f5a 0xc201dc00900f2 0x1fdc2a6803b0652 0xee0048029005e)) (q (w 0x13661988cb0ed1 0x20bc2688a1d03ea 0x7f203dc6c70f82 0x1ec046c9c503c2) (w 0xd0c2d984eb00e2 0x1c65e882410bea 0xd0c038808d05a5 0x2403c803b0bea)))) (q (q (q (w 0x6d201dc02f0052 0x148c017803b0092 0x1e42fa85b309d6 0xd0c1fc402f8012) (w 0x43401480090077 0x2b141f74009805e 0xbe2fa80a88053 0x12c13b808505e5)) (q (w 0x2a243a98185069a 0xbc4048a2f0c72 0x1bec4008bf31006 0x2422f86ed17a2) (w 0x1b5c15a800a805f 0x17fc024c0c501a2 0x21c0a1824f011e 0x834004866f0cb6))) (q (q (w 0x542ff407180b2 0x61431f8acf018a 0x16403880798b2e 0xdac43140718012) (w 0x1bec363886d1052 0x12423a407b97a2 0x39c2b980308093 0x15f41e78048810b)) (q (w 0x126106849f0e1a 0x212046c59310cd 0x234264804908f6 0x2f44363824100f6) (w 0x2401780710baa 0xac420b40498bea 0x1aa4095807d03de 0x196c4f98bab1842))))) (q (q (q (q (w 0x1c34106823f0cde 0x2f4433880e9093e 0x112418580fc80fb 0x1f42dc82651096) (w 0xeb450e83bd05c6 0xfd411f8bd10d8e 0x127c38685790afa 0x117c3768b59041a)) (q (w 0x1f6120808d0992 0x21403e81b30921 0x17d403d8bd10d8e 0x242ea80710092) (w 0x34407c4049805e 0x23c2724071818a 0x2402c85ff010e 0x23426a808080f7))) (q (q (w 0x1c6c12085bd003e 0x1c34337865b17a2 0x125200fc009093e 0xf3c5e886c7157a) (w 0x127c38684c90afa 0x1664014407d841a 0x20bc0c5854705aa 0x1bec264857900fa)) (q (w 0x83411f845f0dda 0x19c4074849f0e1a 0x7bc255402997a2 0x21a4268826115c6) (w 0xa40a48445104e 0x17445e886fb07a6 0x196c03d801f0b66 0x12410680710cde)))) (q (q (q (w 0x1e200fc02f0012 0x7c017800900b2 0x14403b87888053 0x21a4417884d0886) (w 0x278c062833480a3 0xadc16a8bdf0dae 0x1bec1e98051145e 0x7c01485d117a2)) (q (w 0x7e01780090092 0xa6062808f036d 0x43402a83690212 0xa4083402f800a) (w 0x12ba014c10d0212 0xa4020804b16fa 0x1c3423286a10ac6 0xbc1068005093e))) (q (q (w 0x7c086833b040e 0x9943c0401f8012 0x196c038807a805f 0x1b5a024c20d0cde) (w 0x2f4433886990326 0x834004866f0c1e 0x18bc107858c80a3 0x98449381ad0696)) (q (w 0x52c284850d179a 0x2fcc1bc8803133e 0x9043d687fd1002 0x19bc3278bd10ce2) (w 0x2424f870d146e 0x97c14c4071803e 0x9bc3c1821b0296 0x196c5e8867110c6)))))) (q (q (q (w 0x1c4386820d047e 0x19bc327849f003e 0x198c43685b30012 0x7c5e886710d92) (w 0xb644f940798012 0x8342ce814b182a 0x1ec2fa808c80f7 0x193c120807100f2)) (q (w 0x175400f866f0cb6 0x15f4113855280e3 0x24c49384190696 0x20c0a589f50a1a) (w 0x20045f983791006 0x19bc32782410ffa 0x2424f870d146e 0x99c0cc4079803e))) (q (q (w 0x2f443388863052a 0x19bc307865b0c9e 0x7c004849f0e1a 0x1c42c880790baa) (w 0x167c4a5846a80fb 0x164403c807d031e 0x1fda038c01f00e2 0xe641d980410756)) (q (w 0x2c442ba8307069a 0x20240a589f51512 0x1bec4008bf31006 0x28dc337864f17a2) (w 0x2422f86ed093e 0x3cc071003e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6368924221690545846916723656425482),(1,6287740112705137138354927270223882),(2,1761313),(3,117661637238967),(4,15772106807),(5,1277980),(6,14161666199),(7,981902929555538035),(13,1490998),(14,623992508823287644078219903008),(15,1035930176594567214),(16,16711803063),(17,995415378846400626),(18,824258247879999602),(20,639574372965081121),(22,58830448975883),(23,1035911484024496183),(24,1753174),(25,450409994475814941),(26,1049437680767713326),(27,623987673894790440063064530999),(28,4612095889977903546400),(29,129208119722098),(30,126453501706273),(31,106393515726244408491163680),(36,623987976126245338768797524014),(37,9731956782),(38,1135024762163765264),(39,78620316254224),(40,74960263522849375241297952),(41,9297843592732258730016),(42,1171502),(44,13892706350),(45,14697218081),(46,9297996768445903142937),(47,76170997645882707940958322),(48,139102919409821),(49,68613440102104832433602606),(50,1441184319908610073),(51,9150625494890412138542),(54,127008761372879),(55,130870832177248432049020975),(56,1139537162045120567),(57,626468692350911006044066603040),(58,623987673857878952908486721583),(59,10537345070),(60,1035930176594591799),(61,767614102499549753682281553967),(63,2515318406800537426772649834725408),(66,12987624833854984273952),(67,1053944578527313966),(68,102816619053134),(77,7464233779847474707332663710523426),(79,66524211839001),(83,981902930159788147),(84,1117019163907801143),(85,779216205164716078),(86,911193387757036434792366186553),(88,1058448727105191982),(90,833264898251276334),(91,87971266175022),(95,376865),(96,67797402372311843970821542283622080588),(99,1135036313882026191),(100,1824007880823816219),(101,10200817688),(109,175925887434799),(110,569518312129322200471960215577),(111,71032915316054894205812850),(112,119860592590929),(113,61151628041262602118852817595830755360),(114,136903627808882),(115,9150553447735694311456),(116,175925551767584),(117,127006882013353),(118,50583642456090),(119,11807033199947459985440),(120,11806974655894640771104),(121,69520835506133846121111594),(122,37481165033586331208056864),(125,12148154512),(126,481935193277063238),(127,986405979695562867),(128,7464233779847474707332662770810912),(136,6641602578040793268257),(137,15503999127),(138,85771571019809),(140,106394770266964405961097232),(141,9150422761980157091872),(147,1135027515104124989),(151,9150566894762566541344),(152,74961001712434967308779552),(153,14905419600110310195234),(154,31243165930260197831965736065873788540054395093039),(156,1040451924875731058),(158,14228750536),(159,56218260606788650490249248),(160,12081004712),(164,34760380715454793553133600),(166,106394770266987500000460832),(168,968390482211733654),(169,8634062633025789968498),(170,1945599024791339022),(172,113811735838766),(173,2535600814590652685734022853492770),(175,1040432129304018990),(176,15503515694),(179,411078048925822023393198867443441444667426),(181,127008022069280),(183,8634116677870652891278),(186,1117019716349255887),(188,1058472920454709362),(189,10335994001),(190,14430101550),(192,1116992773346951200),(193,10336018478),(198,62266542295297479254859808),(202,827018908277508255112894292055),(203,1058472919313989746),(205,102815948431406),(208,129205167022126),(210,128654404575279),(211,15503851727),(213,118208037330990),(215,9150621001736144674848),(216,118211594109078),(217,66526292402208),(220,12550856750),(221,396360201676382240),(222,14430101654),(223,9150517408498549981230),(225,9298217483319410770074),(226,468422745127247904),(227,79168595681312),(228,14429667473),(234,986402131404865678),(235,118209782194321),(236,96768433111086),(237,7261870192064704909931283600498710),(238,255926110645628518909796914346370866223997352501641250),(239,93469629595694),(241,7932937705342330322960),(243,1360130521329647633),(245,76170222400688169639215121),(246,55497297295264351977437296352259489815),(248,127243907144467899847467030),(252,97318121644078),(253,4026925088),(258,15503540270),(259,1053956124741730350),(260,136354945843246),(265,120408805449881),(266,100617462112370),(267,102816485367922),(268,102816619585650),(270,100067639189619),(271,986406526230118514),(274,842273745968218226),(279,1058472919918108786),(280,66525822574624),(281,8338910223695779127410),(282,8338914727845095194738),(283,6936818037214422122542),(284,927827290380279867),(285,1693419988130259031),(286,8523418198480667705551),(287,203417369485362),(290,9298140881440928882720),(296,138548129792049),(297,6491148554827686996450446789574682),(298,120409074098222),(300,824256598410469415),(308,15503999119),(312,25841274978329),(314,12987494234415069519904),(317,13208413755560050876454),(320,58491143551263848137853888474871291936),(322,1117019716348993686),(323,1040455773166665935),(328,8523382166934332252302),(329,8523359635189950996526),(334,113261912137782),(335,32438948806682),(336,103915862712367),(337,7464223872398003729398358012690466),(348,1245217),(349,56219662559338252416172064),(355,2515266397298923014271456770277404),(357,1139535512979595432),(358,11806956639301738651680),(359,136354945687598),(360,1058466322848104590),(362,68725651234848),(363,1040455771018387502),(372,981897974370271261),(373,9150512902143968927776),(374,14351922699557398528015),(375,1612415116274950179),(376,1035945572240769113),(377,9298212968724599095344),(378,114363102445614),(379,824256050064703534),(381,309521281802273096545536852000),(382,9298217483318403924109),(384,1585333595127021600),(385,1121523315238363340),(386,9150512849917301080096),(390,1062978720179241074),(393,41875732756724796627521042927604588576),(396,1261601),(397,193520221159456),(399,468424944150511648),(400,1585314902959194137),(401,2535598340524258100388636762972194),(402,120410953375858),(404,129208120172658),(405,120960977551443),(406,20605407258870378477400997210175758358),(408,14429692049),(409,134155586650226),(410,86321998733358),(413,102258474074145),(414,2878029864163648602127),(416,134155586912370),(417,129208120270962),(420,208915598712892),(421,32342455257719094366240786),(425,8120770592),(427,1414163272303001611),(428,2211005499581924213504224828604426),(430,15705333875),(435,121510666289355),(436,8634062632476034154611),(439,12175256457150223441930),(440,12987642814170781155360),(441,1135033560404377661),(442,134705409581170),(446,307039356319764441765379637276),(450,1135020366264647741),(452,129205166858286),(454,1540278906820018198),(455,12282290222),(456,175925618925600),(459,124808731189362),(461,1747451636638908488),(462,1504246261309063182),(464,1837523629186318408),(465,10738679854),(466,30790016974870),(467,12214255649),(471,28685426659202458371493434346725726504663029956642),(475,120410819158130),(477,34759975013199154105229334),(484,15704342561),(488,136905641074802),(489,16913350691),(491,15436898419),(494,63140865398124028221031242144504447048),(495,91282532722869768208785422),(496,1017933926604423282),(497,842273746773524594),(500,97024377391581003019190294),(502,127006076756083),(510,114363102478382),(512,68724778598429),(513,1012672735015357640706493792288),(514,226507515756561),(516,68722698223645),(517,102816619290738),(518,1837537374155546696),(522,1121520564580032626),(523,30225064149929771279728650),(525,6174736416),(526,414379548256632864),(527,193519952330769),(529,8670987648019868377134),(530,30225322453892447099748362),(531,1837523629790265373),(536,13825679441),(542,75263971167721363864731762),(544,100948589850123809736286222),(545,1135026963334422560),(546,1035941170838700064),(548,297135835857889432578000748568),(549,914293953456300074),(550,968391028141899890),(551,129208187412594),(555,183623744045070),(558,66528238829624),(559,416),(562,428),(563,424),(565,4243016879570600337430),(566,1837523629521952844),(568,3689727161644320432162),(572,1058455326389551150),(579,37782621630646255477915682),(581,14429937710),(583,1116992772810178592),(584,74962034928281279789989975),(586,193520221151264),(587,792357796619918102712984354848),(588,14026506272),(589,579418204928276658377718153248),(590,12684034080),(591,420),(593,12322816897838418681870),(594,10738671662),(595,202317388120111),(600,12765628834750780792858),(603,102816686727282),(605,1121511768487010418),(606,5906235424),(607,68723436568618),(608,69521130518900802700566599),(609,8670816494190054449266),(610,9298217483321558515866),(613,194620672491619),(614,194621209362531),(616,1020098863909233393238244868128),(617,15705358563),(619,1017933376915914866),(620,36271538084561316110155808),(627,138548129792033),(628,1058448728111824942),(630,1121523314097201198),(631,562982392705581081),(638,37783175091530654948974624),(639,3367551376800415157656411500290138221190660130),(640,5718760911266417819680),(641,1117010369157972022),(647,1504258906229694538),(655,1277985),(656,981902930159517811),(659,9150625505885796638778),(661,614087779435349809389650755616),(662,309521281802273096545469743136),(666,102266863665267),(672,1121523313090437166),(678,113262180573242),(686,1058473471284396146),(690,842273197286178931),(691,24696889392),(694,986407080079573106),(695,614088988361052308435596820512),(696,1121516718168154226),(699,206724829847640),(701,120409141239978),(703,127007485534297),(704,109413957820530),(705,968376186747904046),(706,120410952818802),(707,9150422830152092696608),(708,74961444560395731504414752),(712,704545),(715,1053962173465051182),(718,481918149437308975),(719,4243233054552609906714),(721,24696889423),(722,9529860139),(723,166029410254883),(724,100616052613262),(725,9298086797557765627936),(726,68725584298016),(727,8523382166934332252206),(728,136349911810081),(739,3691380761),(740,1585333595462623264),(741,6125901788082387373775800200724527),(743,76170222490771708669714464),(747,68726658138172),(748,9298194897142962077738),(749,9150566931046450462752),(750,8375664079362954739758),(751,126454307012641),(752,1053962173465280558),(753,32438814507037),(755,10470236193),(756,93469830946862),(757,11812552750),(758,68726658039856),(759,68723436544032),(761,517972787932512298),(764,1058448727910498350),(765,26391433527334),(766,14315123789751604543522),(767,113809789468718),(768,463901001410535438),(769,12349530158),(770,15089887040847405711394),(771,255041945181199821217651351566),(772,3449143),(773,262473513392659557448776220682),(774,114363102060590),(775,3547451),(777,968389380955103382),(778,3186959),(780,3318031),(782,7383589410300383433029353218596896),(783,113810863341614),(785,1053945129088532527),(786,127008761372718),(792,129206173704365),(793,3187043),(794,113261912195126),(795,127005405356078),(797,66524144861216),(800,113811266027566),(802,124806650757288),(803,1139544861982556253),(804,113810192154670),(807,3547439),(808,118209782169742),(810,118207768829998),(811,3383643),(812,84122707042350),(813,3547447),(814,79168864116768),(815,3350841),(816,3383611),(817,1441182120482701337),(818,10738647086),(819,96768365830190),(820,113811265994798),(821,66527433523256),(822,981868287690743863),(823,432),(825,1072111387911765720222245584913),(829,3547457),(834,3318091),(837,1441184320109936669),(840,2028456378556651377827750640541706),(841,1062978719843835950),(847,47834259308566),(848,3514703),(852,4026990624),(853,747805852612901954708832616486),(855,614054529363309102598229131288),(857,3514711),(859,11585037196439035723823),(861,12987489730268840796240),(863,3514715),(865,113809990828177),(868,66524144853024),(871,1058466873409683661),(872,4026916896),(884,13892796566),(886,3416427),(892,68727262240860),(897,68725584363552),(902,3449203),(916,118210050629785),(920,5906227232),(922,6174670880),(924,623987673857896962906264961040),(925,73752592536779443454320793),(928,15089999657227509891106),(931,96768432914478),(985,108211921663782136115421222),(986,13356171447),(993,7933045809333962743950),(994,1842027226665984034),(997,96768164479022),(998,61146921947822517541241761887934545954),(1020,963872582959571002),(1086,11807033183452638183479),(1092,127558852665510),(1094,136349106503729),(1097,2213875027614258954266),(1100,119857237147681),(1101,226504563097632),(1103,2029358041783033077782),(1106,13893034144),(1114,3383599),(1116,1585317101915709472),(1120,104580127104908851625443387),(1123,130872972157180921396854798),(1125,1253521),(1133,3481959),(1135,353),(1136,10470228001),(1140,6973639401789924311054),(1141,11142315338119512449038),(1147,4026990640),(1148,13355974798),(1149,9298122869241979469856),(1150,1121523315976560841),(1153,411078048925814595148352666896638757109794),(1156,481917599077490714),(1159,1441220603389673501),(1160,13355925646),(1165,968376736571383963),(1169,3514721),(1171,166029410254886),(1172,3481935),(1175,517964540790104090),(1177,103367400792108542871592982),(1178,3481903),(1179,106394770266968804477763616),(1181,11031603344631304355874),(1185,3449175),(1188,12415533088),(1191,176477790928928),(1193,68724845707293),(1203,120409073827982),(1204,138548934844507),(1205,6979977264),(1209,3383631),(1210,15503843409),(1213,927825094242844729),(1215,138550948626493),(1219,1135035759427665981),(1222,4243215057748501389391),(1223,114912589840528),(1225,3481969),(1226,1116978479696125980),(1227,127558851780647),(1231,3758481440),(1232,127007553347726),(1241,1053962723422486682),(1243,8486484158686758821927),(1250,68723436552224),(1251,972895730301067417),(1257,13651153631026661179442),(1261,136349642858551),(1265,138553096110173),(1269,120960977617083),(1275,13892845718),(1277,1058466322848465038),(1280,96723216208173269390852128),(1282,6174736409),(1283,36573806464478870050832398),(1289,2029367053930090143766),(1293,109411771653779054783848495),(1294,193519952715808),(1295,136901412487222),(1298,1116994972370288697),(1299,136349643120727),(1300,4612167936026800947247),(1303,202318528995345),(1304,13892903066),(1306,1657393389530382384),(1307,3449191),(1308,136353804386393),(1315,100954604150796859099545614),(1323,963883580156223566),(1325,13892845721),(1326,8486186851289478258712),(1336,1116994974383554617),(1339,4026794001),(1349,1540278906819895321),(1354,6174736463),(1355,1116992773615460380),(1357,120960977551547),(1359,1117005965339328544),(1362,1139528365683449910),(1364,136351656902713),(1366,113809722359953),(1367,12282232974),(1370,120407261945998),(1371,13892821145),(1372,74961887246206006582435872),(1376,120407060521102),(1379,1414162721406165018),(1387,1135026966689980494),(1395,927825091356975152),(1396,10201727009),(1401,68726658031664),(1404,12282208401),(1415,8080367507011749019670),(1416,1657393389530382383),(1421,102264849514512),(1424,202317387915311),(1428,1117021365884239977),(1432,127008090284239),(1435,13355924648408021327914),(1438,963883580156223569),(1456,12282109985),(1461,13893034017),(1468,1310874),(1470,13825605713),(1473,8486186877130685997079),(1475,118209782366265),(1478,83016886444082),(1483,10738679823),(1485,1441220604195176480),(1490,1139513522210095258),(1499,8633913996085943459883),(1500,8634004010904221769771),(1509,202317387915281),(1510,175925887361056),(1512,413),(1516,127008761258153),(1517,1116992772810154000),(1518,136349106503713),(1520,414374600185864224),(1521,1116981226327212048),(1522,8043708243427744768027),(1526,9297978718315480530976),(1528,12550668445),(1531,66526292607008),(1533,10470162465),(1537,1693419987324821559),(1540,1053955570891857998),(1546,91277847448039477437923375),(1548,113260167282721),(1551,1135035763588415581),(1552,3758489632),(1554,9150639005135377129515),(1558,1116994972370542650),(1560,1135020366264770638),(1561,1135024764043100249),(1563,1035911484024758359),(1564,8043708236831480209423),(1567,9298212957725321977899),(1568,1117010367815032890),(1569,14698373280),(1576,963872585039945786),(1578,12349530272),(1579,15503655095),(1581,9150512881256066572303),(1583,1117012562409136157),(1590,94909974701381909530165295),(1598,113259361976353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x19c41208313092d 0x1c400f800917a2 0x1ec2ec407d80f2 0x164203dc20d031e) (w 0x1bc15b814b075e 0x1eec437886300fa 0x1e4106823f00f6 0x183c386801f00e2)) (q (w 0x19bc24f864f0cb6 0x5d4098401f8012 0x904538813f0062 0x17d400f800906ba) (w 0xad403b87a480df 0x524133805113b6 0x7c03785f509d6 0xcec02a802880a3))) (q (q (w 0x1dca028c0510053 0x28bc13287531196 0x1be5e886fb0576 0x14440480091006) (w 0x134432a825080e3 0x189203cc82f0f12 0x169425f407b86ba 0x1640248037138a)) (q (w 0x109c3d34037841a 0x134403b84370f8a 0x20bc3c48a1d092a 0x128c12740498d8e) (w 0x1d1c0a18041009e 0x7840fa818503b2 0xdc02489c5097e 0x19bc32d8bd107a6)))) (q (q (q (w 0x83411f84650d42 0x99c004849f0e1a 0xc40a4826504c2 0x14400f84eb00f6) (w 0xa601480710012 0x29c201bc12d0b4d 0x2f4433883910bea 0x151c16182a2809f)) (q (w 0x984027880900a3 0x7a41c886d10d92 0x13ac12087ad1006 0x2f4437d8671003e) (w 0x2802027c0090052 0x484083407183d2 0x3bc54b804100f7 0x19c40f4839111d6))) (q (q (w 0xad4337864f17a2 0x167c06282410da2 0x2f44338824100e2 0x13c00480290bea) (w 0x8fc27e886e80fb 0x20624f870d041a 0x183c636807b00a5 0x23ac020859f018a)) (q (w 0x1f4040820d03d2 0x24337864f009e 0x2c8419e404f8052 0xd2c2a581cf0a62) (w 0x144c2ca8093058e 0x300c06d85c103e2 0x9044038a711882 0x1c6c37d8671093e))))) (q (q (q (q (w 0x1bb4337864f17a2 0x2440187fd08be 0x45c08f85f503d2 0x13c2ea8591000a) (w 0xa4337864f006e 0x24c0a2841680f7 0x11ac49382b10566 0x63c2cf859d004e)) (q (w 0x8fc32783c907be 0x19bc106849f0e1a 0x1f60f485910012 0x19bc327803700f6) (w 0xbca03dc04f0052 0x2c441d9801f034e 0x200c03d880903d2 0x240148bd10df6))) (q (q (w 0xdc03e804e803f 0x7c014866f0c9e 0x31040f18c2c803f 0x2f444038587080a) (w 0x2022014c2410bea 0x24401802900de 0x2cc2027c11b0053 0x17d4027406f847a)) (q (w 0xb0c37d82a2809f 0x267c3688bd104c2 0x106a03dc6c903d2 0x98c396848707ba) (w 0x1b445e883c50786 0x1b240f485ed133e 0x8f4143407d8a8e 0x2061818b3105fe)))) (q (q (q (w 0x7c027807d1011 0x2440187fd0f5a 0x13e19d80298052 0x12e42eb82db0005) (w 0x30fc0c88b1115e6 0x2a430085fb0bea 0x7a43d688010296 0x2f4437d811f009e)) (q (w 0x24401866f0cb6 0x265c29740038052 0xb1c0c4854b124e 0xf0c0ad40838baa) (w 0x20c40485470bda 0x11742838513045a 0x29c46208c0311ee 0x1ff43d68241100e))) (q (q (w 0x45c02781e9000a 0x19bc3278bd10e36 0x24401845f0dda 0xa600180290b22) (w 0x202417989750bd9 0x200c00180290bea 0xe02781e90012 0x10c1e085290739)) (q (w 0x1fa014c1e71796 0x1fc436404f8a12 0x1fe42987bb1652 0x1d843ae874d009d) (w 0x3d2027c63b03ea 0xcc43cf89950f36 0x99c345804f0caa 0x171a027cbd10ce2)))))) (q (q (q (q (q (w 0xc2c3b3844903ea 0x11f43d280fd0662 0x39c01983bd1172 0x1efc54f884b105a) (w 0x5f4027885b10ce 0x2f443638031046a 0x175412084d300fe 0xce004801f0006)) (q (w 0x2adc5f181f501dd 0x49443e404f81b2 0x13c3d282b5091e 0x19c412082070366) (w 0x13e001800917a2 0x7b41a6832b0d3d 0xef4187850f08f6 0x2a7c4168195010a))) (q (q (w 0x6cc42d88670f7e 0x2f443638033009e 0xce00484650d42 0x1b2403f81e90b95) (w 0x193c2ea8003003e 0xce01980090cde 0x2ad42c7823b0bbd 0xe9410184d70666)) (q (w 0x1c6c269801f04ce 0x242c8800517a2 0x43402a8109011e 0x16c455a8490809f) (w 0x2402a8207009e 0x13e0198591021a 0x2c8454a85450c8d 0x36c2c78135055e)))) (q (q (q (w 0x300c21c826708ba 0x175400f81e90b96 0x2f4438d86fb0ce2 0x1194359866f0c9e) (w 0xf24001804f0b22 0x1d22019c0090066 0x13e0d58331013e 0x2c02781b30061)) (q (w 0x99c31d868b03ea 0x3ba027cbd10ce2 0x1fe0d58331111a 0xad4247865510f9) (w 0x19c4120807f0f4a 0x1dc51c407f97a2 0x123a041c2cf153e 0x178c15a81e10c6e))) (q (q (w 0x13c03f80830f4a 0x13e01980030482 0x15bc01680c906b1 0x1b6412184cd1212) (w 0x134449382a30266 0x309413082b30c0a 0x1b4403880e910b6 0xdc0f486c9133e)) (q (w 0x19bc33886fb0c9e 0x24120804f17a2 0xcc2758003003e 0x1540b08086805b) (w 0xdf2027c0090066 0x63c50d853106a2 0x23ac04982ec80e3 0x15242af832d0736))))) (q (q (q (q (w 0x117428883fb00e2 0x1bb4337864f0cd6 0x14440ee407188be 0x10e4601857708ba) (w 0x11943598bd10e36 0x63c493814504ce 0xacc158866f0c9e 0x2f44338826701b6)) (q (w 0x168c0388a9480ff 0x1fc5e886fb0872 0xdc13380db056a 0x19c42c884eb0baa) (w 0xf24337864f17a2 0x11c59b884a80e3 0x14cc1a6802b00c2 0x17f436c8615099a))) (q (q (w 0x216c15882b30c0a 0x90c35b407f8f7e 0x23ac0a2807f01b6 0x16c40f48927023e) (w 0x1bb4027818f00e2 0x117c338864f0c1e 0x13ac0018bd10cde 0xb41e4801f0066)) (q (w 0x2cc2016c5f50012 0xb42fb403388a6 0x11541db873a809f 0x16bc038c3d10926) (w 0x14b4305800080ff 0x19bc30783d303de 0x1cb415b8349138a 0x19c45cd826304c2)))) (q (q (q (w 0x7d4172408397a2 0x484092897f0ed2 0xc841f98470810b 0x30cc50280651516) (w 0xc404280530f12 0x19c4001820702fa 0x11943598bd10d8e 0xb442f87c10012)) (q (w 0xcc4128805280cb 0x90411a844300ee 0x242698003003e 0x2160168065105e) (w 0x1cc404281eb0099 0xb44348065105e 0x218c12187b2809b 0x14b41ab855f0db2))) (q (q (w 0xf4c04183230f8a 0x127c51b866f0c1e 0x1cb415b8349138a 0x2f443388b9b04c2) (w 0xb4001801f009a 0x13602785b30012 0x1f0403c833100b9 0x984126405d97a2)) (q (w 0xc421d804903da 0x12c3e5814300ba 0x12540f081f50ed2 0x20bc39883bd09a2) (w 0x1b1c32d86a100ca 0x217c5e8866f08ca 0x16cc01680030f82 0x12602684eb009e))))))) (q (q (q (q (q (q (w 0x12f403f80c11811 0x307c3d087830ec6 0x121424084890ac2 0xc8c3e2852d091a) (w 0x16cc1e982d514ee 0xd2423286a1138a 0x98415b8bd10e5a 0xb400f84ef0d52)) (q (w 0xadc026804f0012 0x21a2024c0030092 0x7a42f7886f182a 0xb4001866f0c9e) (w 0x12f2026c0090092 0x14cc01380c906de 0xc4266829f08da 0xcc34286330486))) (q (q (w 0x4cc2fe8605124e 0x217c61f88eb105e 0xac4159826310de 0x226c32786ed09a2) (w 0x1b444cf85ef00a6 0x2f44337845f07a6 0x16cc0168003003e 0x1342758009009e)) (q (w 0xa42013c04903d2 0xce020816f00e2 0xb6c15886910749 0x1142a58001084a) (w 0x21a4019882f1642 0x249c1ef8c15028a 0x217c0f484e70f4e 0x2f4437d83c9031e)))) (q (q (q (w 0x19bc32780370c1e 0xb402780bf0b22 0x45c004801f0006 0x6013811d0196) (w 0xf2400081e91451 0x9c0048003017e 0xe157865c8003 0x2643780290ed1)) (q (w 0x162200fc1611111 0x9e018880700e6 0xe3c0ac82f70c3d 0x400d802d8142) (w 0x116000801a8067 0x1264238a2f0eb5 0x43a883c70039 0x43402a8aae803b))) (q (q (w 0x2f4437d809a809b 0x1fac2f786d1133e 0x1eac3f383a70fe2 0x148c01980010fba) (w 0x14e2f78100809f 0x9c00b82b504a5 0x18403989fb0f4a 0x1ba4062803106ca)) (q (w 0x19bc3078bd10ce2 0x13c05081bd0bee 0x12f41e38be2804f 0x71c32e8a39015a) (w 0x35c06c8af90242 0x4242fb85d5004e 0x6f45e886fb0dd2 0x13c01985230142))))) (q (q (q (q (w 0x9e0278b6b00ae 0x10fc01585f30a55 0xd4c20283a1008e 0x4cc47585490c32) (w 0x1bec32784a70c0a 0x14240a382b10566 0x7a42fd8bd10cde 0x1fac3f686d10bde)) (q (w 0x1f9c1d38bb70fe2 0xe4c00087dd0f56 0x218a015c0270066 0x1bec429880300a6) (w 0x19bc327803717a2 0x267c12c8926808f 0x13e0c789090406 0x2892023c04710d9))) (q (q (w 0x201c4cf84051636 0x19bc327804f17a2 0x1ba406280a1008e 0xac01380330142) (w 0xe9a013c02b16d6 0x1872015c10d114a 0x16dc253896b06ee 0x1b6437b84cb0af2)) (q (w 0x1c344818605051e 0x9cc33886fb0c9e 0x19bc24f82b10566 0x7a4368899f17a2) (w 0x193c15884fe808f 0x7a433786d1133e 0x25c5568752809f 0x267c25e8a25078e)))) (q (q (q (w 0x14e01380330a4e 0x9c1f6822f004d 0x25d425e405d808a 0x13a030c0270afe) (w 0x18442d87bf184a 0x13ac019800100a6 0xac022805d004e 0x17bc3f940278002)) (q (w 0x146114805080a7 0x14e00080530fb9 0x43ee85ef143d 0x9a019c0270066) (w 0xaa013c0330042 0x1dc2013c0270002 0x101422387510caa 0x1fc42818bd10c6a))) (q (q (w 0x14d2015c0270002 0x1f92015c02b071e 0x126a019c7f30b5a 0x43f9801d0662) (w 0x160c022401d804e 0x2b5c1098c3080bb 0x19643b4406194ae 0x21a43c481eb012e)) (q (w 0x1e7c03b8c3680cb 0x1942d6895301c6 0x12f439a832100c2 0x1a845e886fb0d8e) (w 0x2b04618407188ca 0x20bc16a804b15ae 0x9c1de854d16fa 0x30cc1668c5080e7)))))) (q (q (q (q (q (w 0x1cc25e80710a82 0xc40138bd10ce2 0xac29185f500ba 0x17d40304077808a) (w 0x18601384bd0e6a 0x11403085f500e5 0x100a030c02b00ba 0x194579840d03e6)) (q (w 0xc8421b85f500e2 0xbbc39884950b46 0x1bec51b8061077a 0xb5c5e8849f0d8e) (w 0x1dc1ae805d0062 0xae022802b004e 0x11144e9827b0135 0xf3c2178433153e))) (q (q (w 0x28dc3688613002e 0x2e1c101849f0e1a 0x7a45e886fb0ace 0x50c337864f006e) (w 0x2944cf825f04b6 0x9c4cf825f18ae 0x3a02ec02b008a 0x29400b85f5024e)) (q (w 0x97c020825b0ca2 0x7a44cf86d1118e 0x114052802b0cde 0x2ee43fb400f80ba) (w 0x8e44494017804e 0x9c3fb8be5002e 0x186463815480bb 0x12541e788c10fed)))) (q (q (q (w 0x10cc32b89230856 0x2f3420e86710cf2 0x7a401389e312fe 0xc142188ab880cb) (w 0xc4013802b00e3 0xacc3574073801e 0x5b41148c410876 0x1b44398823112d6)) (q (w 0x403983bd133e 0xac0f4800f0062 0x13c0c7804680e7 0x1fdc41687b11046) (w 0x1362023c0270002 0xef40f482310f7e 0x1cc275804700ef 0x17d42d540478056))) (q (q (w 0xac039c0270fee 0x143432f827880f3 0x25ac19084d908da 0x8a444d83bd0e62) (w 0x1bec2b3899f0da2 0x1e403fc1e917a2 0x19bc491864f006e 0xc402385b308ca)) (q (w 0x3e0158001001e 0xae02081e9118d 0x75c0a64047814a 0x125413a85f513c6) (w 0x2f44363800f0fee 0x1540af4079804e 0x97410a80b48107 0xe3c05080550c06))))) (q (q (q (q (w 0x25ea042c00f008a 0x21e6108a9f0e62 0x10cc12f81bb1571 0x15b42c286130f86) (w 0x21a046c0a5064a 0x35c21781210866 0x97c32881090f6a 0x9c337899f008e)) (q (w 0x23404281e9014a 0x9c042800f008a 0x25fc23d841c808f 0x10cc06884d30d9e) (w 0x87c309843d02a2 0x2942fa83250ada 0x19cc2d5408781ca 0x75c39c80790cde))) (q (q (w 0x9c2fa80a500ca 0x3c0228047010e 0x14a022c08503d2 0x414e84bd154a) (w 0x11e0228085004e 0x10e451c88cb18b5 0x2841878061097a 0x1c403b83bd03d2)) (q (w 0x1140188027010a 0xdc03f4047808e 0x119433789230c9e 0x14e2d980730002) (w 0x2140228031008e 0xa7411887f0808b 0x87a023c0270002 0x75c02e82390a02)))) (q (q (q (w 0x20b400b823116fa 0x5e40f480270fee 0x3c0428047014a 0x13ac0428077008a) (w 0x17d400e405d808a 0x3c022805d0652 0x53401c8048803b 0x1a8c3698707148e)) (q (w 0x75c39c8043118e 0x1cc1de85f500ca 0x74052813902f2 0x9c042805d03d2) (w 0x21200ec00f008a 0x5c0274039808e 0x208c3d887f70002 0x2841424017804e))) (q (q (w 0x13ac00780170686 0x4240928752802f 0x1b4c46380410086 0x1fe40c68a250602) (w 0x7a40188027100e 0x7401c8017077a 0x2b1a023c085008a 0x4240858be3018a)) (q (w 0x198447581e70082 0x309443684d1116a 0xef40f48bf70f7e 0x1241a182848093) (w 0xc4275800f008e 0x11400e8039002e 0x2fdc4364047810a 0x59c0c2818f061a)))))))) (q (q (q (q (q (q (q (w 0x2c8411482b30a8a 0x193c4c98bcd006e 0x1b4c36684dd0cf6 0x6ec50e81c5144a) (w 0xef40238097144e 0x3c0008039002e 0x74018804509d6 0xc4029808503d2)) (q (w 0x1f2a007c085003a 0xa4401401780aa 0x7601387f70ea6 0x40078b61074d) (w 0x1540f48a068073 0xf45be85a90082 0x9c63e8ae917ba 0x3c1d38591021a))) (q (q (w 0x72013c0390002 0x264c49a892907be 0x440f48467032e 0x20c02083ed02c6) (w 0x43457480970b52 0x9c000800f074e 0xa0c62a40118072 0xe9c0868b6115d2)) (q (w 0x600780110002 0x23c007c0550215 0x24cc3c04011961e 0x21a200ec7770ef6) (w 0xa3400040278b9e 0x1162b280008073 0x2023c2170001 0x6840004049833e)))) (q (q (q (w 0x14e06a8000809f 0x202ec2a50001 0xa9c0004061819e 0x1c6155800080cb) (w 0x2039c2a90001 0x8640004079855a 0x20e0cd800080ff 0x2042c3e30001)) (q (w 0x70c00040878bba 0x24e20a8000811b 0x204dc57b0001 0x17e4000409d8846) (w 0xe601c86aa813f 0x2052c4bb0001 0x130c00040a9974a 0x2be11b8000815b))) (q (q (w 0x2059cbf10001 0x188c00040b58e52 0x2f64f580008177 0x2060ca9b0001) (w 0x310c00040c39236 0x32e34980008193 0x2066c4e90001 0x22400040cf81e2)) (q (w 0x34616580008113 0x2069c2550001 0x102c00040d5844a 0x3662c0800081af) (w 0x206dc4790001 0x8cc00040e38372 0x1e003800081cf 0x2078c3890001))))) (q (q (q (q (w 0x122c00040f5837e 0x19e033800081f3 0x207ec2930001 0x18c000405f80be) (w 0x4064b3800080c7 0x2058c0b10001 0x10044144001896e 0x199a081c86f0f42)) (q (w 0x17cc436410f83f2 0x9e013882e822f 0x1e52019c29d0065 0xf7208dc2e90e62) (w 0x1f9c3f683c30a8e 0x49e1eb809c823f 0x19bc133867b019d 0x4ae3f98875019f))) (q (q (w 0x112067c0cf1095 0x219a096c053009e 0x7c43654117822e 0x61408b84390b92) (w 0xd3423a847b008a 0x754047800d0036 0x14c01880590bfe 0x14c1b480f9025a)) (q (w 0xda208bc0f9025a 0x4b408b810d0c92 0x42208bc0f900a6 0xbd4078820100d6) (w 0x1640e080db019a 0x13c06581270c82 0x120c497406b87ae 0x6c018812f0197)))) (q (q (q (w 0x17fc030800b018a 0x45c03585e1002a 0x6cc281412781f2 0x3e403580310922) (w 0x1782093c117024e 0x2632096c05911f2 0x177c60c88990872 0xc408680b30922)) (q (w 0x1ac093810d025a 0x2c2035c11701f2 0x60c51c411780aa 0xc4008805301f2) (w 0xe8a008c05301f2 0x14c0088127821a 0x3e446f86ba8023 0x3c44fb80f50022))) (q (q (w 0x36c17a83b3009e 0xd9c2f840f580b2 0xdd432285570c62 0x1960688065008e) (w 0x104c46d84f710cd 0x1c0c07684670872 0x1944f180cf0256 0x15404f80cd0286)) (q (w 0x17ac07a809d098e 0x13c08b80c500c2 0x1ac07c80310036 0x17426b404f8022) (w 0x3e400a85ff09a6 0x4402785970bc2 0x1274039406580d6 0x42c5548b8d0406)))))) (q (q (q (q (q (w 0x140a035c0550306 0x194035809d81f2 0x33624184b080d7 0x212c436882d0f4a) (w 0x1ac06280610366 0xc423286bf013a 0x13c032801101f2 0x13e078812c8023)) (q (w 0x422008c0bf0021 0x42027c059009e 0x284007406581a6 0x207c0668796801f) (w 0x1e52035c8391062 0x176c1de88210196 0x27c23286bf00d6 0x28402a838f010a))) (q (q (w 0x3e400780c500c2 0x1340088065005a 0x1264306400f8022 0x17fc006847508f6) (w 0x14c08b401180a6 0x1962fa800e805b 0x1a7c58784c114ad 0xf3c047806b8062)) (q (w 0x1540c189b30202 0x14c07c8011005a 0x2c400a85e08023 0x372016c0590bfe) (w 0x25a200ec01d0876 0x2df4070841b066a 0x60c2fa8937167a 0x3c0168bd10d8e)))) (q (q (q (w 0xb600880f90062 0xecc2fa89e30e69 0x27602c80db05ea 0x2114423844b07f9) (w 0xc439a892f0766 0x135c2cb818501f2 0x165c02e806513c6 0x3c07c809d09a6)) (q (w 0xb403080c50022 0x23c04a801c80cb 0x2df44658b3c803b 0x17d44f187350836) (w 0x18400880f9001e 0x16c008c065005a 0x1acc00e8664805b 0x13c07c803108ca))) (q (q (w 0x49c008401d821a 0x4c0558110809f 0x135c02e85e9094a 0x42407884d30126) (w 0x43407c81150096 0x3c008802d003a 0x42007c04f00c2 0x2a2007c00f009a)) (q (w 0x43c0a04011808e 0x61403840138106 0x4c0ef401d855e 0xb600781610096) (w 0x3400c806901f5 0xc9c02c86691342 0x54075401982c2 0x154104810b010e))))) (q (q (q (q (w 0x12e00780830282 0x13608680b717f5 0x12e007804b0409 0x12c03380110bed) (w 0x20c1024011801e 0x2df42ed404b801e 0x3ac00a8665021a 0x14c0188141005a)) (q (w 0x82402a808700c2 0x440258205059e 0x3ba008c0f9001e 0x2f4433881e1017e) (w 0x15404380fb1196 0x3c00882050412 0x3e402580fc8023 0x1544884015801e))) (q (q (w 0x3c008814109da 0x58400b402d8106 0x7ea00bc00f03c2 0x18c1578017009a) (w 0xb409b8093015e 0x3c10280150022 0x7c5be8734802f 0x12c009803517f6)) (q (w 0x17d4030805313c6 0x5c02a800f0022 0x3b407088fa8027 0xf3c00c88cb11c2) (w 0x21c00980a501f6 0x3e402e84d700aa 0x5402989e3018a 0x442fa801700c2)))) (q (q (q (w 0x38c0078205001e 0x4614089b6801f 0x4e0d6893b0071 0x249a00ac01d0bf5) (w 0x1b441c882630026 0x5e0a5801383d2 0x73a00cc14b0bf5 0xe3200ec467126a)) (q (w 0x10400e401f83b6 0x1b4437d8050803b 0x20a4016cbd1133e 0x137426f84a6806b) (w 0x87400180728073 0x760c2801c8007 0x12e022818501e5 0x2132026c1c90061))) (q (q (w 0x24433183e90776 0x20bc3c48c33077a 0x2c20881e90812 0x6c5bc88cb0246) (w 0x13602685f5001e 0x912027c13b0349 0x254089853901fe 0xc4022801d0216)) (q (w 0x3c0f485f502d6 0xa00ec04d16fa 0x13400e8045009e 0x7a40254003801e) (w 0xe0078003009a 0x248c36884950709 0x18400ec9e308ca 0xc026c0530097))))))) (q (q (q (q (q (q (w 0x42a001c5f5001e 0x3c33780a10056 0x17d402680030057 0x14e40224003801e) (w 0x15c1d8850506ba 0x13600183271462 0x9943c4890f0ed5 0x64017404f8722)) (q (w 0x13c09181e9038e 0x19ec02281850036 0x25408385f50cde 0x3c02686e900ae) (w 0x28c29040198006 0x21341628798805f 0x17d44f1892f0da2 0x314001802f0062))) (q (q (w 0x3c00c805300c2 0xc64001c0030042 0x86030851e8033 0x62017cb6115d1) (w 0xbaa001c0030042 0x660d784eb00ee 0x1360018045801e 0x1ba404a8aa9133d)) (q (w 0x136001800f009a 0x2a5c18d823118bd 0x1462328923133e 0x232c02ac3c717b5) (w 0x1440f4899f0302 0x3c026805300c2 0x61404d404d8006 0x193c5e681cf055e)))) (q (q (q (w 0xac02640598cf6 0x16e4a480c28057 0x2df411885db1079 0x16c08d8a391196) (w 0x184026800f03d2 0xe001802b00a6 0x14c00180a7000d 0xc62001c04d0056)) (q (w 0x1dc2001c0030042 0x295c178843b03b6 0x196c018806b161e 0x1e24f8a370cde) (w 0x20ba00fc30f003d 0x7c3c040098012 0x250c304800f04ca 0xc194401f946e))) (q (q (w 0xae23d80c08043 0x13602980a3043d 0x1cc03c804111d1 0x3da02dc00f0216) (w 0x124150812905fa 0x11c045808d02f6 0x4140d8805b072e 0x7a42fa80e5000a)) (q (w 0xc0268023001e 0x1400780a30096 0x8e001804d0bea 0x12409e8bd90281) (w 0x23404983e106c6 0x11e0018343098a 0x1e0298007001d 0x16e04780530632))))) (q (q (q (q (w 0xef400384411439 0x16436986a30062 0x104007810d03d2 0x16c02981050202) (w 0x4741f48662800f 0x1ddc3f08a570122 0x3c0298047000e 0x16e01185f50062)) (q (w 0x1240a08519089d 0xd0c06f83430126 0x19ec00f83908093 0xcc49b866f0d96) (w 0x7e15c83bd001e 0xef401986071705 0x414085810d0082 0x3c0f4801f011e))) (q (q (w 0x10652b8074803f 0x7c03088e10039 0x17d402d80490082 0x3c00180230062) (w 0x1401081ae803b 0x37a010c01d001e 0x40408584d700ba 0xc1a182690226)) (q (w 0xae40d7800e8047 0x76010801d0046 0x248c19880290231 0x278c45a89731326) (w 0x19c433b8679183e 0xef4002839117c2 0x8e02981528043 0x99433685ad0f11)))) (q (q (q (w 0x2b9c00283bd0042 0x7a42fa801b0046 0x16001801d001e 0x264c3f68a350fe5) (w 0xc840dd86cd04ca 0x861de81e90876 0xef4010876d09b1 0xd4417402183d2)) (q (w 0x860f480210f62 0x13ac003804b003d 0x16cc15c85f50042 0x14018800f003a) (w 0x20bc03e8828800b 0x6c00288230f62 0x3c00182b90bea 0xae44cf4005803a))) (q (q (w 0x1600780051552 0x2003c99f001d 0x14007899f04be 0x6002802f0006) (w 0x1572002c343018d 0x80c0a183330b8a 0x3c0f48a13113e 0x7604880030686)) (q (w 0x153c131874108d9 0x1ec4cf86d10e06 0x1df43b687890ef6 0x13ac0078005003a) (w 0x1600180310bea 0x760078265133d 0x1e243c181e90059 0x13ac002801d0eda)))))) (q (q (q (q (q (w 0x3c04085f50b66 0x41c980890036 0x2aa400340058006 0xe4c0448005000f) (w 0xb42002c0030002 0x4a00ec05300ae 0x1b0c0e3801104c2 0x13c01c803700c2)) (q (w 0x19c436386fb0c9e 0x6c2918bd10cde 0x3c00183930112 0x17d4000801d000a) (w 0x99452e824e8027 0x1fcc37c87ec803f 0x19bc4cf865b003e 0xd0405e858f08f6))) (q (q (w 0x1ba4101808f001a 0xe4c04480530176 0x17d400184d3001e 0x3600080050026) (w 0x440f480150cb9 0x22402780610d86 0x1b1c33880030726 0x42fa800d17a2)) (q (w 0x47a008c005001e 0x1d045f6850b081a 0x151c17d8b11094e 0x1f943f987ed04e2) (w 0xdc00887710fd6 0x1bec396864f0072 0xe4c0448bd10cde 0x34001800f0b66)))) (q (q (q (w 0x4c00080050bea 0x41c98089000e 0x243a000c2b90006 0x2002c48d129e) (w 0x11a003c0030ae2 0xea006c5f500a6 0xd3401540118006 0x1a8c36984570636)) (q (w 0xf1c02181e900b2 0x5604a86e88027 0x2f4416286c706e1 0x263c02f401f8da2) (w 0x12409288fd034e 0x17d41a1800d0022 0x22006c0010006 0x1bec49a89290bda))) (q (q (w 0x7a45e884670206 0x4940908b7d0013 0x5400780010192 0x342fa800100a6) (w 0x8646580008023 0x2df400780b30011 0x296c00685f50042 0x7c00540098002)) (q (w 0x494090800b93c6 0x44000800f0012 0x48405940098bea 0x64037806c801b) (w 0xc0078099089a 0x1f32008c0090002 0x2f6c1e3841f086e 0x267c36480e904c2))))) (q (q (q (q (w 0x1bec363867103d2 0xdc00d802117a2 0xc423386d1126a 0x3c00484eb0022) (w 0x402980148013 0x560868a5a8023 0x2408680b30bcd 0x3400040098002)) (q (w 0x8e2fa80448033 0x440e3805500a1 0x17d400c80210046 0x5c00d4023801e) (w 0xb9401b83730452 0x137433d864f0722 0x3c18d831f0da6 0x1344f18001016a))) (q (q (w 0xc2918001016a 0x3c004802303d2 0x1e54009874a802f 0x3c0028001001a) (w 0x30e43038820800b 0x16b40028033108a 0x7a400b8031004e 0x8c0108b7d001e)) (q (w 0x64005400d8012 0x8c00e800f0042 0x1c005400d801a 0x1e000800f016a) (w 0x17b42d68005108d 0x245be8007004e 0x840f4800d0046 0x1f43d34005801e)))) (q (q (q (w 0x278c4c3803f003e 0x2f44363865d0006 0x3c23389930072 0x119c49a80370032) (w 0x3c010800d0046 0x4400281ae800f 0x16004800f000e 0x2df43038061172d)) (q (w 0xf40f48bfb18fa 0x16441d380150042 0x40078005021a 0x127405640058012) (w 0x2e44e380e709a6 0x232c0b185a917f6 0x9fc0a080d701b2 0x94029806104be))) (w 0x25c04280d504ae 0x4001800500fe 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h61 h67 h69 h79 h95 h96 h97 h111 h112 h119 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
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
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4059,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1234 u96 96) u120 120),(R u98 Z2151 98),Z3326⟩,⟨(R u1 Z424 1),Z1429,(R u48 Z2332 48),Z3633⟩,⟨(R u79 Z761 79),(R u98 Z1740 98),(R Z2644 u123 123),Z3829⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),Z2947,Z3934⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4104,(R u67 Z176 67),(R u67 Z176 67)⟩,Z1288,(R Z2196 u59 59),Z3412⟩,⟨(R u79 (R u67 Z555 67) 79),Z1478,(R Z2377 u112 112),Z3686⟩,⟨(R u79 Z804 79),(R u67 Z1782 67),(R Z2699 u120 120),Z3861⟩,⟨Z1064,(R Z1984 u55 55),Z2990,Z3956⟩⟩,⟨⟨⟨Z300,Z4125,Z300,Z300⟩,Z1341,(R u48 Z2236 48),Z3524⟩,⟨Z615,(R u32 Z1514 32),(R (R u48 Z2459 48) u64 64),Z3745⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1836 98),(R Z2751 u125 125),Z3883⟩,⟨(R u82 Z1115 82),(R u56 Z2021 56),(R (R Z3094 u59 59) u64 64),Z4015⟩⟩,⟨⟨⟨Z377,Z4152,Z377,Z377⟩,(R u32 Z1395 32),Z2276,Z3589⟩,⟨Z695,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3791⟩,⟨(R u67 Z962 67),Z1881,(R u56 Z2875 56),Z3912⟩,⟨Z1182,Z2093,(R (R Z3199 u61 61) u64 64),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4064,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1242,(R u98 Z2160 98),Z3333⟩,⟨Z498,(R Z1442 u96 96),(R u48 Z2343 48),Z3641⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1751,(R u56 Z2652 56),Z3833⟩,⟨Z1027,(R u98 Z1944 98),(R (R Z2960 u123 123) u125 125),Z3939⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4109,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3458⟩,⟨Z571,(R (R Z1496 u95 95) u125 125),(R u63 (R u48 Z2385 48) 63),Z3706⟩,⟨(R (R Z829 u96 96) u112 112),(R u67 Z1792 67),Z2710,Z3866⟩,⟨Z1076,(R (R Z2005 u111 111) u119 119),Z2997,Z3981⟩⟩,⟨⟨⟨(R u79 (R u67 Z331 67) 79),Z4130,(R u79 (R u67 Z331 67) 79),(R u79 (R u67 Z331 67) 79)⟩,(R (R Z1363 u31 31) u59 59),Z2247,Z3539⟩,⟨Z637,Z1532,Z2499,Z3759⟩,⟨Z926,(R u98 Z1841 98),(R u56 Z2756 56),Z3895⟩,⟨Z1130,Z2041,(R u128 Z3110 128),Z4022⟩⟩,⟨⟨⟨Z398,Z4157,Z398,Z398⟩,Z1402,(R Z2300 u61 61),Z3595⟩,⟨Z704,(R (R u32 Z1632 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3800⟩,⟨(R u18 Z981 18),(R (R Z1901 u69 69) u97 97),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3917⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z2114 u73 73) u97 97),(R u128 Z3215 128),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4087,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1259,Z2170,Z3341⟩,⟨Z522,Z1453,Z2361,Z3661⟩,⟨(R u48 Z790 48),(R Z1768 u3 3),(R u56 Z2664 56),Z3841⟩,⟨Z1039,Z1955,Z2966,Z3945⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4114,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨Z590,(R u32 Z1501 32),(R u63 Z2396 63),Z3721⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3875⟩,⟨(R u18 Z1087 18),(R (R Z2010 u111 111) u119 119),Z3017,Z3993⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4142,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1369,Z2258,Z3553⟩,⟨(R u79 Z648 79),Z1536,Z2525,Z3763⟩,⟨(R Z941 u3 3),Z1855,(R u56 Z2768 56),Z3901⟩,⟨(R (R Z1154 u31 31) u55 55),Z2065,(R u128 Z3116 128),Z4027⟩⟩,⟨⟨⟨Z402,Z4165,Z402,Z402⟩,(R u32 Z1411 32),Z2320,Z3614⟩,⟨Z718,(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3808⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z2921,Z3923⟩,⟨(R u32 Z1199 32),(R u34 Z2119 34),(R Z3228 u125 125),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4097,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1274,Z2185,Z3388⟩,⟨(R u79 Z545 79),(R (R Z1470 u31 31) u61 61),Z2365,Z3671⟩,⟨(R u32 Z794 32),Z1778,Z2682,Z3854⟩,⟨Z1048,Z1971,Z2972,Z3951⟩⟩,⟨⟨⟨Z262,Z4119,Z262,Z262⟩,(R u82 Z1328 82),(R u48 Z2229 48),Z3505⟩,⟨Z610,Z1507,(R u48 Z2450 48),Z3733⟩,⟨(R u82 Z909 82),(R u34 Z1814 34),Z2745,Z3879⟩,⟨(R u82 Z1107 82),(R u48 Z2016 48),Z3087,Z4005⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4148,(R u67 Z345 67),(R u67 Z345 67)⟩,(R Z1391 u123 123),(R Z2270 u112 112),Z3577⟩,⟨Z671,(R u32 Z1617 32),Z2541,Z3774⟩,⟨Z952,Z1874,Z2789,Z3907⟩,⟨(R (R Z1177 u95 95) u119 119),Z2080,Z3195,Z4032⟩⟩,⟨⟨(R u1 Z417 1),Z1418,(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨Z723,(R u98 Z1735 98),Z2623,Z3823⟩,⟨(R u82 Z1008 82),(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),Z3929⟩,⟨Z1214,(R u34 Z2131 34),Z3317,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4060,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1235,(R u98 Z2152 98),Z3327⟩,⟨(R u1 Z426 1),Z1430,(R u48 Z2333 48),Z3635⟩,⟨(R (R u79 Z772 79) u111 111),(R u98 Z1742 98),(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨Z1021,(R u98 Z1938 98),Z2948,Z3935⟩⟩,⟨⟨⟨Z185,Z4106,Z185,Z185⟩,(R u18 Z1290 18),Z2198,Z3434⟩,⟨(R u79 (R u67 Z556 67) 79),Z1479,(R Z2378 u112 112),Z3688⟩,⟨(R u79 Z805 79),Z1789,Z2700,Z3862⟩,⟨(R (R Z1070 u69 69) u81 81),Z1985,Z2991,Z3958⟩⟩,⟨⟨⟨Z310,Z4126,Z310,Z310⟩,Z1343,(R u48 Z2240 48),Z3525⟩,⟨Z616,(R u32 Z1515 32),(R (R u48 Z2460 48) u64 64),Z3749⟩,⟨Z917,(R u98 Z1837 98),(R (R Z2752 u119 119) u125 125),Z3884⟩,⟨(R u82 Z1120 82),(R u56 (R u48 Z2025 48) 56),(R (R Z3096 u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨Z378,Z4153,Z378,Z378⟩,(R u32 Z1399 32),Z2281,Z3591⟩,⟨Z698,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3792⟩,⟨(R u67 Z963 67),Z1886,(R u56 Z2878 56),Z3913⟩,⟨(R u32 Z1184 32),Z2096,(R (R Z3200 u61 61) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4079,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1247,(R u98 Z2161 98),Z3335⟩,⟨(R (R Z509 u66 66) u73 73),(R Z1446 u96 96),(R u48 Z2344 48),Z3642⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1752,(R u56 Z2653 56),Z3835⟩,⟨Z1032,(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125),Z3941⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4111,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨Z572,(R (R Z1497 u95 95) u125 125),(R u63 (R u48 Z2388 48) 63),Z3716⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2719,Z3868⟩,⟨(R u18 Z1077 18),(R Z2006 u111 111),Z2998,Z3983⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4131,(R u67 Z332 67),(R u67 Z332 67)⟩,(R (R Z1364 u31 31) u59 59),Z2252,Z3540⟩,⟨Z638,Z1533,Z2511,Z3760⟩,⟨Z935,Z1850,(R u56 Z2757 56),Z3896⟩,⟨Z1141,Z2044,Z3113,Z4023⟩⟩,⟨⟨⟨Z399,Z4159,Z399,Z399⟩,Z1404,(R Z2302 u61 61),Z3596⟩,⟨Z707,(R u34 (R u1 Z1663 1) 34),Z2594,Z3801⟩,⟨(R u18 Z983 18),(R (R Z1903 u69 69) u97 97),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3918⟩,⟨(R u56 Z1192 56),(R (R Z2115 u73 73) u97 97),(R u128 Z3216 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4088,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1262,Z2172,Z3352⟩,⟨Z528,Z1455,Z2362,Z3665⟩,⟨(R u32 Z791 32),(R Z1769 u3 3),(R u56 Z2665 56),Z3847⟩,⟨Z1043,Z1958,Z2968,Z3947⟩⟩,⟨⟨⟨Z247,Z4116,Z247,Z247⟩,(R u82 Z1322 82),Z2223,Z3495⟩,⟨Z598,(R u32 Z1502 32),(R u63 Z2399 63),Z3722⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),(R (R Z2726 u55 55) u61 61),Z3876⟩,⟨(R u18 Z1089 18),Z2011,Z3071,Z3995⟩⟩,⟨⟨⟨Z336,Z4143,Z336,Z336⟩,(R Z1388 u95 95),Z2259,Z3572⟩,⟨Z654,Z1545,(R (R Z2537 u81 81) u97 97),Z3764⟩,⟨(R u67 Z949 67),Z1866,Z2778,Z3902⟩,⟨(R (R Z1155 u31 31) u55 55),Z2070,(R Z3121 u123 123),Z4028⟩⟩,⟨⟨⟨Z404,Z4166,Z404,Z404⟩,(R u32 Z1412 32),(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨Z720,(R u34 Z1719 34),(R (R Z2616 u55 55) u59 59),Z3810⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),Z2922,Z3924⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u34 Z2122 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4049⟩⟩⟩,⟨⟨⟨⟨Z159,Z4099,Z159,Z159⟩,(R (R Z1282 u73 73) u81 81),(R Z2191 u59 59),Z3395⟩,⟨(R u67 Z546 67),(R (R Z1471 u31 31) u61 61),Z2374,Z3680⟩,⟨(R u48 Z795 48),(R u67 Z1779 67),(R Z2694 u120 120),Z3858⟩,⟨Z1051,(R Z1979 u55 55),Z2977,Z3953⟩⟩,⟨⟨⟨Z288,Z4121,Z288,Z288⟩,(R u82 Z1329 82),(R u48 Z2230 48),Z3506⟩,⟨Z612,Z1510,(R u48 Z2453 48),Z3735⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z3880⟩,⟨(R u82 Z1108 82),(R u56 Z2017 56),Z3091,Z4007⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4149,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1392 u95 95) u123 123),(R Z2271 u112 112),Z3579⟩,⟨Z674,(R u32 Z1618 32),(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨(R u67 Z953 67),Z1875,(R Z2805 u120 120),Z3908⟩,⟨(R (R Z1179 u95 95) u119 119),Z2086,Z3196,Z4033⟩⟩,⟨⟨(R u1 Z420 1),Z1423,Z2329,Z3619⟩,⟨(R u79 Z751 79),(R u98 Z1736 98),Z2636,Z3826⟩,⟨(R u82 Z1009 82),Z1929,(R (R Z2935 u59 59) u61 61),Z3930⟩,⟨(R (R Z1230 u96 96) u120 120),(R u34 Z2134 34),Z3318,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4062,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1236,(R u98 Z2154 98),Z3328⟩,⟨(R Z484 u2 2),Z1436,(R u48 Z2341 48),Z3637⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2646 u119 119) u123 123),Z3831⟩,⟨Z1023,(R u98 Z1942 98),Z2958,Z3937⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4107,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1293 18),Z2200,Z3439⟩,⟨(R u79 Z557 79),Z1490,(R Z2379 u112 112),Z3697⟩,⟨(R u79 Z808 79),(R u67 Z1790 67),Z2706,Z3863⟩,⟨(R (R Z1072 u69 69) u81 81),Z1988,Z2994,Z3959⟩⟩,⟨⟨⟨Z316,Z4127,Z316,Z316⟩,Z1349,(R u48 Z2241 48),Z3536⟩,⟨Z618,(R u32 Z1516 32),(R (R u48 Z2461 48) u64 64),Z3756⟩,⟨Z922,(R u98 Z1838 98),Z2753,Z3885⟩,⟨(R u82 Z1121 82),(R u56 (R u48 Z2028 48) 56),(R u128 Z3108 128),Z4018⟩⟩,⟨⟨⟨Z379,Z4155,Z379,Z379⟩,(R u32 Z1400 32),(R Z2297 u61 61),Z3593⟩,⟨Z701,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3794⟩,⟨(R u18 Z971 18),Z1892,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3915⟩,⟨(R u32 Z1187 32),Z2102,(R (R Z3201 u61 61) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4081,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1248,(R u98 Z2163 98),Z3337⟩,⟨(R (R Z510 u66 66) u73 73),Z1447,(R u48 Z2345 48),Z3644⟩,⟨Z777,Z1754,(R u56 Z2654 56),Z3837⟩,⟨Z1037,(R u98 Z1949 98),(R (R Z2964 u123 123) u125 125),Z3943⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4112,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1306 18),(R Z2220 u123 123),Z3489⟩,⟨Z584,(R (R Z1499 u95 95) u125 125),(R u63 (R u48 Z2390 48) 63),Z3718⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),(R (R Z2721 u55 55) u61 61),Z3873⟩,⟨(R u18 Z1081 18),(R (R Z2008 u111 111) u119 119),Z3015,Z3985⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4132,(R u67 Z333 67),(R u67 Z333 67)⟩,(R (R Z1366 u31 31) u59 59),Z2253,Z3542⟩,⟨(R Z639 u15 15),Z1534,Z2512,Z3761⟩,⟨(R Z938 u3 3),Z1852,Z2762,Z3898⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2063 u112 112) u120 120),(R u128 Z3114 128),Z4024⟩⟩,⟨⟨⟨Z400,Z4160,Z400,Z400⟩,(R u32 Z1406 32),Z2307,Z3602⟩,⟨Z713,(R u34 (R u1 Z1666 1) 34),Z2597,Z3803⟩,⟨(R u18 Z985 18),Z1905,Z2912,Z3920⟩,⟨(R u32 Z1196 32),(R (R Z2116 u73 73) u97 97),(R u128 Z3217 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4091,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1265,Z2174,Z3382⟩,⟨(R u79 (R u67 Z543 67) 79),Z1464,Z2363,Z3668⟩,⟨(R u48 Z792 48),(R Z1770 u3 3),Z2671,Z3848⟩,⟨Z1044,Z1959,Z2969,Z3949⟩⟩,⟨⟨⟨Z249,Z4117,Z249,Z249⟩,(R u82 Z1323 82),(R u48 Z2224 48),Z3496⟩,⟨Z607,(R u32 Z1503 32),(R u48 Z2446 48),Z3724⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),Z2732,Z3877⟩,⟨(R u18 Z1094 18),(R u48 Z2013 48),Z3085,Z3997⟩⟩,⟨⟨⟨(R u79 (R u67 Z343 67) 79),Z4144,(R u79 (R u67 Z343 67) 79),(R u79 (R u67 Z343 67) 79)⟩,(R (R Z1389 u95 95) u123 123),Z2265,Z3574⟩,⟨(R u79 Z660 79),Z1546,(R (R Z2538 u81 81) u97 97),Z3765⟩,⟨Z950,Z1867,Z2787,Z3904⟩,⟨Z1156,Z2076,Z3177,Z4029⟩⟩,⟨⟨⟨Z405,Z4167,Z405,Z405⟩,(R u32 Z1413 32),(R (R Z2325 u111 111) u125 125),Z3616⟩,⟨Z721,(R u34 Z1720 34),(R (R Z2619 u55 55) u59 59),Z3813⟩,⟨(R u82 Z1000 82),(R u34 Z1916 34),Z2932,Z3926⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u34 Z2125 34),(R u128 (R u127 Z3291 127) 128),Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4101,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R (R Z1285 u73 73) u81 81),(R Z2193 u59 59),Z3397⟩,⟨(R u67 Z547 67),(R Z1472 u61 61),Z2375,Z3683⟩,⟨(R u48 (R u32 Z796 32) 48),Z1780,(R Z2695 u120 120),Z3859⟩,⟨Z1053,(R Z1982 u55 55),Z2978,Z3954⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4122,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u82 Z1331 82),Z2233,Z3517⟩,⟨Z613,(R u32 Z1512 32),(R (R u48 Z2456 48) u64 64),Z3737⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z3881⟩,⟨(R u82 Z1109 82),(R u56 (R u48 Z2019 48) 56),(R (R Z3092 u59 59) u64 64),Z4011⟩⟩,⟨⟨⟨Z353,Z4150,Z353,Z353⟩,(R (R Z1393 u95 95) u123 123),(R Z2274 u112 112),Z3582⟩,⟨Z685,(R u32 Z1620 32),(R u34 (R u18 Z2557 18) 34),Z3787⟩,⟨(R u67 Z960 67),Z1877,(R u56 Z2871 56),Z3910⟩,⟨(R (R Z1180 u95 95) u119 119),Z2089,Z3197,Z4034⟩⟩,⟨⟨(R u1 Z421 1),Z1424,(R u48 Z2330 48),Z3620⟩,⟨(R u79 Z752 79),(R u98 Z1737 98),(R (R Z2641 u119 119) u123 123),Z3827⟩,⟨(R u82 Z1010 82),(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),Z3932⟩,⟨(R (R Z1232 u96 96) u120 120),(R u98 Z2145 98),Z3319,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4063,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1239,(R u98 Z2157 98),Z3331⟩,⟨Z497,Z1440,(R u48 Z2342 48),Z3639⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1746,Z2647,Z3832⟩,⟨Z1025,(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125),Z3938⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4108,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1297 18),Z2211,Z3449⟩,⟨(R u67 Z558 67),(R (R Z1495 u95 95) u125 125),(R Z2381 u112 112),Z3703⟩,⟨Z814,(R u67 Z1791 67),Z2707,Z3864⟩,⟨(R (R Z1074 u69 69) u81 81),Z1997,Z2995,Z3960⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u15 15),Z4128,(R (R Z322 u3 3) u15 15),(R (R Z322 u3 3) u15 15)⟩,Z1355,(R u48 Z2242 48),Z3538⟩,⟨Z628,Z1525,Z2488,Z3758⟩,⟨Z924,(R u98 Z1839 98),(R u56 Z2755 56),Z3886⟩,⟨Z1129,(R u56 (R u48 Z2031 48) 56),(R u128 Z3109 128),Z4020⟩⟩,⟨⟨⟨Z396,Z4156,Z396,Z396⟩,(R u32 Z1401 32),(R Z2299 u61 61),Z3594⟩,⟨Z703,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3799⟩,⟨(R u18 Z972 18),(R (R Z1900 u69 69) u97 97),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3916⟩,⟨(R u32 Z1190 32),(R (R Z2112 u73 73) u97 97),(R u128 Z3214 128),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4083,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1251,Z2166,Z3339⟩,⟨Z512,Z1452,Z2354,Z3649⟩,⟨(R u32 Z789 32),Z1763,Z2655,Z3839⟩,⟨Z1038,(R u98 Z1950 98),Z2965,Z3944⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4113,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1316 82),(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨Z587,Z1500,(R u63 Z2394 63),Z3719⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),(R (R Z2722 u55 55) u61 61),Z3874⟩,⟨(R u18 Z1083 18),(R (R Z2009 u111 111) u119 119),Z3016,Z3989⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4141,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1367 u31 31) u59 59),Z2257,Z3543⟩,⟨(R u79 Z647 79),Z1535,Z2513,Z3762⟩,⟨(R Z940 u3 3),Z1854,(R u56 Z2767 56),Z3900⟩,⟨(R (R Z1153 u31 31) u55 55),Z2064,(R u128 Z3115 128),Z4026⟩⟩,⟨⟨⟨Z401,Z4161,Z401,Z401⟩,(R u32 Z1407 32),Z2309,Z3613⟩,⟨Z715,(R u34 (R u1 Z1668 1) 34),Z2598,Z3806⟩,⟨(R u18 Z986 18),(R u34 Z1906 34),Z2920,Z3922⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2117,Z3222,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4093,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1268,Z2179,Z3384⟩,⟨(R u79 Z544 79),(R (R Z1469 u31 31) u61 61),Z2364,Z3670⟩,⟨(R u48 (R u32 Z793 32) 48),Z1777,Z2681,Z3849⟩,⟨Z1046,Z1962,Z2971,Z3950⟩⟩,⟨⟨⟨Z261,Z4118,Z261,Z261⟩,(R u82 Z1325 82),(R u48 Z2228 48),Z3498⟩,⟨Z609,(R u32 Z1504 32),(R u48 Z2448 48),Z3726⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2733,Z3878⟩,⟨(R u82 Z1103 82),(R u56 Z2014 56),Z3086,Z4002⟩⟩,⟨⟨⟨(R u79 (R u67 Z344 67) 79),Z4147,(R u79 (R u67 Z344 67) 79),(R u79 (R u67 Z344 67) 79)⟩,(R (R Z1390 u95 95) u123 123),Z2269,Z3575⟩,⟨(R (R Z669 u69 69) u73 73),(R Z1552 u96 96),(R (R Z2539 u81 81) u97 97),Z3773⟩,⟨(R u67 Z951 67),Z1868,Z2788,Z3906⟩,⟨(R Z1176 u95 95),Z2077,Z3194,Z4031⟩⟩,⟨⟨(R u1 Z414 1),Z1414,(R (R Z2326 u111 111) u125 125),Z3617⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),Z3817⟩,⟨(R u82 Z1007 82),(R u34 Z1917 34),(R (R Z2933 u59 59) u61 61),Z3928⟩,⟨Z1211,(R u34 Z2128 34),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4103,(R u67 Z172 67),(R u67 Z172 67)⟩,(R (R Z1286 u73 73) u81 81),(R Z2195 u59 59),Z3399⟩,⟨Z548,(R (R Z1473 u31 31) u61 61),(R Z2376 u112 112),Z3684⟩,⟨(R u48 (R u32 Z797 32) 48),(R u67 Z1781 67),(R Z2696 u120 120),Z3860⟩,⟨Z1058,(R Z1983 u55 55),Z2989,Z3955⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4123,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1334 82),(R u48 Z2235 48),Z3521⟩,⟨Z614,(R u32 Z1513 32),(R (R u48 Z2458 48) u64 64),Z3739⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z3882⟩,⟨(R u82 Z1113 82),(R u48 Z2020 48),(R (R Z3093 u59 59) u64 64),Z4013⟩⟩,⟨⟨⟨Z362,Z4151,Z362,Z362⟩,Z1394,(R Z2275 u112 112),Z3587⟩,⟨Z694,(R u32 Z1623 32),(R u34 (R u18 Z2560 18) 34),Z3789⟩,⟨Z961,Z1880,(R u56 Z2872 56),Z3911⟩,⟨(R (R Z1181 u95 95) u119 119),Z2091,(R (R Z3198 u61 61) u64 64),Z4036⟩⟩,⟨⟨(R u1 Z423 1),Z1428,(R u48 Z2331 48),Z3632⟩,⟨(R u79 Z755 79),(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3828⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),Z2946,Z3933⟩,⟨(R (R Z1233 u96 96) u120 120),(R u98 Z2148 98),Z3325,Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
