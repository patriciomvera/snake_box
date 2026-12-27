import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 113259361976336) (lf 90119) (lf 90119)) (lf 3825606697) (lf 5436448843) (lf 893005)) (node (node (lf 918828892453732493) (lf 16241680498) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288719401) (lf 132506252353737) (lf 1990875)) (node (node (lf 117108525703317) (lf 136353804124246) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501828630) (lf 15101239449) (lf 3244337)) (node (lf 8117288054694580748428) (lf 696393) (lf 193520556802128) (lf 3490145))) (node (node (node (lf 4764917767) (lf 10201096216) (lf 4764917767) (lf 4764917767)) (lf 3154485291) (lf 1695823) (lf 132506789224625)) (node (node (lf 96216999387271) (lf 102266795671606) (lf 96216999387271) (lf 96216999387271)) (lf 132503030800529) (lf 102158438002440724053245970) (lf 3293443)) (node (node (lf 84023517546404981246148614) (lf 16107044965) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8120639543) (lf 12765570287955625000986) (lf 3350935)) (node (lf 123705863905425) (lf 56630151012359) (lf 1941733) (lf 3391851))) (node (node (node (lf 900812294652502150) (lf 10469531676) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315267629) (lf 113813011087502) (lf 16443662563)) (node (node (lf 7674638247921714299016) (lf 123157785346106) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 92487031319405306755432466) (lf 6241820755) (lf 3375385)) (node (lf 10268893321) (lf 833265998702641304) (lf 53332555767837) (lf 3342663)) (node (lf 1417379) (lf 1646665) (lf 66528037642343) (lf 3342709))) (node (node (node (lf 13624369291) (lf 548899) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417126) (lf 62127843385361) (lf 112434528969722038816768052)) (node (node (lf 14161191059) (lf 117661569302606) (lf 14161191059) (lf 14161191059)) (lf 12685058227) (lf 12617996332616565440534) (lf 3309861)) (node (lf 6107127819) (lf 12550758555) (lf 995415378645057692) (lf 3359063)) (node (lf 88859811084653856798556166) (lf 1663051) (lf 9150666052579048063144) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 9664503824) (lf 1335431) (lf 1335431)) (lf 12416524455) (lf 7315529805) (lf 131957302001836)) (node (node (lf 43431850270727) (lf 102266258800686) (lf 43431850270727) (lf 43431850270727)) (lf 3288702993) (lf 8855446076609906966728) (lf 7852630109)) (node (node (lf 1237015) (lf 126458467762266) (lf 1237015) (lf 1237015)) (lf 101717107957911) (lf 16711950489) (lf 3326259)) (node (lf 8117414157133615890572) (lf 1745097) (lf 1859683) (lf 3309923))) (node (node (node (lf 10134610055) (lf 123155503644696) (lf 10134610055) (lf 10134610055)) (lf 3959775243) (lf 43435743043599) (lf 132506990543024)) (node (node (lf 113811198697607) (lf 119858981978166) (lf 113811198697607) (lf 113811198697607)) (lf 1080961229026295952) (lf 118211795902611) (lf 3482023)) (node (node (lf 118207768879239) (lf 16643981413) (lf 118207768879239) (lf 118207768879239)) (lf 3825541145) (lf 14698569931) (lf 3473729)) (node (lf 1335331) (lf 98531217821732469624815622) (lf 1612345848116297798) (lf 3285391))) (node (node (node (lf 2885804043) (lf 123155772080156) (lf 2885804043) (lf 2885804043)) (lf 15906218155) (lf 44535523155985) (lf 16309313715)) (node (node (lf 1204243) (lf 131953878499386) (lf 1204243) (lf 1204243)) (lf 102816485367955) (lf 7852433429) (lf 3293467)) (node (lf 10805780617) (lf 1116994424494424216) (lf 6241820701) (lf 3244363)) (node (lf 1876137) (lf 5436416009) (lf 66527500754985) (lf 3424633))) (node (node (node (lf 86321394720907) (lf 14362001443) (lf 86321394720907) (lf 86321394720907)) (lf 97318524510375) (lf 123709085573325) (lf 1117027414004498644)) (node (node (lf 12013756563) (lf 15369617486) (lf 12013756563) (lf 12013756563)) (lf 12416622741) (lf 118211661586583) (lf 3309863)) (node (lf 120407060603027) (lf 103916332548268) (lf 794719) (lf 3539287)) (node (lf 100616656707719) (lf 50033081278475) (lf 7315677259) (lf 3441023)))) (node (node (node (node (lf 89070240874630) (lf 133050571571216) (lf 89070240874630) (lf 89070240874630)) (lf 11879653513) (lf 15906480331) (lf 62129722499121)) (node (node (lf 3154239499) (lf 119858445107246) (lf 3154239499) (lf 3154239499)) (lf 7583703057) (lf 50033618231379) (lf 25502253148)) (node (node (lf 5838675991) (lf 15033213024) (lf 5838675991) (lf 5838675991)) (lf 101167352135830) (lf 1117010369560772760) (lf 3522871)) (node (lf 157231907782670) (lf 1876181) (lf 133056209641634) (lf 3424615))) (node (node (node (lf 13355901063) (lf 131951596797976) (lf 13355901063) (lf 13355901063)) (lf 102815948431499) (lf 12322848423038629232654) (lf 64329148555347)) (node (node (lf 1187857) (lf 126456051843126) (lf 1187857) (lf 1187857)) (lf 63225610018867) (lf 120410953375891) (lf 3178761)) (node (node (lf 819738705199775878) (lf 136354877866086) (lf 819738705199775878) (lf 819738705199775878)) (lf 94300641405253634983526424) (lf 53332555817045) (lf 3178821)) (node (lf 811043) (lf 127008023060679) (lf 128108608413863) (lf 3482023))) (node (node (node (lf 5033517067) (lf 133051376877596) (lf 5033517067) (lf 5033517067)) (lf 12684992653) (lf 62128917192783) (lf 2007157)) (node (node (lf 3422740499) (lf 14362001475) (lf 3422740499) (lf 3422740499)) (lf 8929061901273753084066) (lf 1810645) (lf 3440927)) (node (lf 1946378259) (lf 172627285393450) (lf 123709890977949) (lf 3490127)) (node (lf 1026919682631073954) (lf 1646791) (lf 136905372803303) (lf 3539321))) (node (node (node (lf 112710479093899) (lf 15033172003) (lf 112710479093899) (lf 112710479093899)) (lf 792729753094504590) (lf 132505178595529) (lf 206716307144808)) (node (node (lf 10182981059645284720658) (lf 136353267253326) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443154581) (lf 14430150809) (lf 3326251)) (node (lf 120409073868947) (lf 2621488) (lf 6376054863) (lf 3539291)) (node (lf 127005338427527) (lf 120410416455883) (lf 199018853187658) (lf 83572547584016)))) (node (node (node (node (lf 1543626759) (lf 10939990040) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 14027432077) (lf 1657386792527724592)) (node (node (lf 5301985295) (lf 126455514972206) (lf 5301985295) (lf 5301985295)) (lf 97318524493969) (lf 50033618214931) (lf 3187075)) (node (node (lf 3691175943) (lf 133055940280416) (lf 3691175943) (lf 3691175943)) (lf 1515577) (lf 51133398278171) (lf 3440955)) (node (lf 1288081172219478030) (lf 56630151028807) (lf 893029) (lf 3211625))) (node (node (node (lf 84122371432583) (lf 10940022812) (lf 84122371432583) (lf 84122371432583)) (lf 837764100167843978) (lf 114363102478534) (lf 1666395641519816786)) (node (node (lf 97317584773263) (lf 12482797626) (lf 97317584773263) (lf 97317584773263)) (lf 63225610002451) (lf 1089988771796639890) (lf 3178773)) (node (lf 1253401) (lf 136901614297257) (lf 6241869909) (lf 3293509)) (node (lf 1859747) (lf 127008023044231) (lf 1044962122311188646) (lf 3391859))) (node (node (node (lf 10403045515) (lf 12214255651) (lf 10403045515) (lf 10403045515)) (lf 1433647) (lf 53331750395921) (lf 7852679253)) (node (node (lf 5570453523) (lf 15435874371) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 47834326425623) (lf 3178789)) (node (lf 50031738724379) (lf 12685107379) (lf 123709890863261) (lf 3162451)) (node (lf 56628540203047) (lf 15638077641) (lf 136904835915945) (lf 3391869))) (node (node (node (lf 112711552868493) (lf 15436374118) (lf 112711552868493) (lf 112711552868493)) (lf 96768768655502) (lf 132505178595473) (lf 16712114409)) (node (node (lf 99516339626131) (lf 15369683030) (lf 99516339626131) (lf 99516339626131)) (lf 31339772796951) (lf 16711868617) (lf 3506479)) (node (lf 1279072873654468628) (lf 680003) (lf 1585320401457348688) (lf 3318163)) (node (lf 8486322021408760414342) (lf 113263389532298) (lf 1941613) (lf 95667175669776))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117657408552976) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046832169) (lf 6241755211) (lf 892973)) (node (node (lf 1171471) (lf 16643981347) (lf 1171471) (lf 1171471)) (lf 3288719377) (lf 123709085524113) (lf 1990843)) (node (node (lf 954848893111279762) (lf 123159932829786) (lf 954848893111279762) (lf 954848893111279762)) (lf 1396146674501730326) (lf 16711852185) (lf 3162419)) (node (lf 8117414157133615939732) (lf 827477) (lf 15101305041) (lf 3514795))) (node (node (node (lf 4765048839) (lf 113259898847256) (lf 4765048839) (lf 4765048839)) (lf 3959791659) (lf 44535523139655) (lf 132506990739664)) (node (node (lf 113809185431687) (lf 12214362166) (lf 113809185431687) (lf 113809185431687)) (lf 797232803100295312) (lf 102158438020455122562727954) (lf 3326211)) (node (node (lf 100615582834835) (lf 16108003440) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136281) (lf 12765570287955624935450) (lf 3375425)) (node (lf 88521156264080) (lf 56630687883271) (lf 2007269) (lf 3441003))) (node (node (node (lf 1138699) (lf 113260167282716) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 1712209) (lf 16443662515)) (node (node (lf 7674638256168252850316) (lf 12483076154) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 102816619602099) (lf 7852433491) (lf 3490073)) (node (lf 10805780629) (lf 1116994424628740264) (lf 6510321741) (lf 3424585)) (node (lf 1482915) (lf 5436416071) (lf 62129454243913) (lf 3252619))) (node (node (node (lf 13624500363) (lf 1335363) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417102) (lf 62128917192721) (lf 136905641320661)) (node (node (lf 10403111059) (lf 119860592590926) (lf 10403111059) (lf 10403111059)) (lf 12148170901) (lf 14430134471) (lf 3326245)) (node (lf 6107389979) (lf 846779546229620890) (lf 6510338139) (lf 3408215)) (node (lf 88859811120682653817520134) (lf 50033081294923) (lf 8855486620552901755048) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 15369109520) (lf 1204363) (lf 1204363)) (lf 11342766217) (lf 7315628109) (lf 130307430383788)) (node (node (lf 3154255887) (lf 11677491246) (lf 3154255887) (lf 3154255887)) (lf 7583703085) (lf 8265082710607389065360) (lf 208914994790492)) (node (node (lf 1677910035) (lf 131956025983066) (lf 1677910035) (lf 1677910035)) (lf 100617327796375) (lf 16711753881) (lf 3359031)) (node (lf 1812127759) (lf 1876169) (lf 7718363235) (lf 3342691))) (node (node (node (lf 11208351879) (lf 10201374744) (lf 11208351879) (lf 11208351879)) (lf 90067113590792198824411146) (lf 12322848423588720623686) (lf 132506722107568)) (node (node (lf 783705509597364358) (lf 123157516910646) (lf 783705509597364358) (lf 783705509597364358)) (lf 1080961228892078224) (lf 120410819158163) (lf 3514795)) (node (node (lf 118209782161559) (lf 16644874360) (lf 118209782161559) (lf 118209782161559)) (lf 8120639529) (lf 14698504347) (lf 3506497)) (node (lf 319523) (lf 118211393167559) (lf 1612345848116297766) (lf 3375473))) (node (node (node (lf 5033287691) (lf 15369207836) (lf 5033287691) (lf 5033287691)) (lf 12685025453) (lf 53331750412361) (lf 16309182643)) (node (node (lf 1812111379) (lf 133053390143546) (lf 1812111379) (lf 1812111379)) (lf 102816619585683) (lf 1745107) (lf 3375389)) (node (lf 12416458905) (lf 1531963) (lf 105180088500219139439820828) (lf 3342667)) (node (lf 1482925) (lf 7047028745) (lf 108807456308923179341512744) (lf 3449251))) (node (node (node (lf 95117487743115) (lf 14362632278) (lf 95117487743115) (lf 95117487743115)) (lf 97318524510351) (lf 132505178595533) (lf 1103514964915290292)) (node (node (lf 14161240211) (lf 126457662455886) (lf 14161240211) (lf 14161240211)) (lf 16443187381) (lf 118211594469526) (lf 3162411)) (node (lf 102814874558603) (lf 103915929829532) (lf 6376087639) (lf 3359067)) (node (lf 127005875314855) (lf 5302214667) (lf 7315677227) (lf 3473791)))) (node (node (node (node (lf 1105927) (lf 136349106503696) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 13758980237) (lf 62129454063665)) (node (node (lf 5301723147) (lf 123156980039726) (lf 5301723147) (lf 5301723147)) (lf 91882494582086001678942224) (lf 63227757764691) (lf 208914994790492)) (node (node (lf 47832447000599) (lf 15369764960) (lf 47832447000599) (lf 47832447000599)) (lf 828762948696850582) (lf 1117015867118911640) (lf 3211577)) (node (lf 157236471218198) (lf 125358554317000) (lf 1876069) (lf 3457383))) (node (node (node (lf 13356032135) (lf 133051108442136) (lf 13356032135) (lf 13356032135)) (lf 102816082649227) (lf 114912858300615) (lf 64329148555315)) (node (node (lf 26939175854093) (lf 131953610063926) (lf 26939175854093) (lf 26939175854093)) (lf 63225878454323) (lf 133605092909203) (lf 3244301)) (node (node (lf 963853893275631750) (lf 133057014022256) (lf 963853893275631750) (lf 963853893275631750)) (lf 101717107974297) (lf 53332555817037) (lf 3195205)) (node (lf 1368227) (lf 127008023109831) (lf 127558852821190) (lf 3506545))) (node (node (node (lf 9597722763) (lf 136349911810076) (lf 9597722763) (lf 9597722763)) (lf 15906349229) (lf 53331750412305) (lf 8121131123)) (node (node (lf 5570224147) (lf 14630469699) (lf 5570224147) (lf 5570224147)) (lf 8929043885775664726162) (lf 2007253) (lf 3473695)) (node (lf 1946378251) (lf 172627285393434) (lf 121510733455517) (lf 3539279)) (node (lf 1368103) (lf 15638012103) (lf 132506789404873) (lf 3187075))) (node (node (node (lf 112711552835723) (lf 15033720928) (lf 112711552835723) (lf 112711552835723)) (lf 96768768688294) (lf 114912858284177) (lf 1693419988130267192)) (node (node (lf 10182981059645553156114) (lf 119861129461846) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 9002857885867424759956) (lf 15101255881) (lf 3359023)) (node (lf 120409073868939) (lf 21475295280) (lf 778327) (lf 3244381)) (node (lf 127005875298439) (lf 113813212455051) (lf 199018853187626) (lf 85771570872336)))) (node (node (node (node (lf 2617368583) (lf 95667712540696) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123400) (lf 15906611405) (lf 1657386792259289136)) (node (node (lf 81605370723237347941498886) (lf 131953073193006) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030849705) (lf 63227757748243) (lf 3195139)) (node (node (lf 5838659591) (lf 136354475212896) (lf 5838659591) (lf 5838659591)) (lf 3825655861) (lf 51133398212635) (lf 3473723)) (node (lf 88521223381137) (lf 56630687899719) (lf 958565) (lf 3309929))) (node (node (node (lf 92919001325703) (lf 95667980976156) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 936862535504150670) (lf 1666395641519816754)) (node (node (lf 114910844559497) (lf 113262180548666) (lf 114910844559497) (lf 114910844559497)) (lf 63225878437907) (lf 1089990970819895442) (lf 3227925)) (node (lf 1261038683667218452) (lf 136901614297241) (lf 6241869901) (lf 3342661)) (node (lf 434217) (lf 963883583378350214) (lf 127558852591782) (lf 3424627))) (node (node (node (lf 11476787339) (lf 12215148598) (lf 11476787339) (lf 11476787339)) (lf 26941189349415) (lf 62127843418129) (lf 7852679221)) (node (node (lf 10134659219) (lf 16107044931) (lf 10134659219) (lf 10134659219)) (lf 7852171315) (lf 1540282755446358086) (lf 3195173)) (node (lf 3959644179) (lf 12685107371) (lf 1008927827197329612) (lf 3277139)) (node (lf 56628003266567) (lf 1908937) (lf 136905372803273) (lf 3416479))) (node (node (node (lf 112711552966797) (lf 16107044899) (lf 112711552966797) (lf 112711552966797)) (lf 96218677297294) (lf 132506252353741) (lf 16712114361)) (node (node (lf 117108525670547) (lf 126458199326806) (lf 117108525670547) (lf 117108525670547)) (lf 31339772698647) (lf 14430052505) (lf 3522863)) (node (lf 1279072873654468620) (lf 811075) (lf 193520556818524) (lf 3375457)) (node (lf 3288670247) (lf 119860459298954) (lf 925805) (lf 100065222246416))))) (node (node (node (node (node (lf 1138823) (lf 119856431841296) (lf 1138823) (lf 1138823)) (lf 7046897705) (lf 7315497035) (lf 7584194637)) (node (node (lf 1140973579) (lf 16644333688) (lf 1140973579) (lf 1140973579)) (lf 7583703087) (lf 132505178546321) (lf 1794235)) (node (node (lf 954862087250813074) (lf 14630559834) (lf 954862087250813074) (lf 954862087250813074)) (lf 1396146124410372118) (lf 16711950537) (lf 3277107)) (node (lf 8117414157133615939724) (lf 11953940565911115726914) (lf 15101206689) (lf 3539297))) (node (node (node (lf 11208302727) (lf 117657945423896) (lf 11208302727) (lf 11208302727)) (lf 3959808043) (lf 44535523139599) (lf 132506990739632)) (node (node (lf 113811198713999) (lf 113261912113206) (lf 113811198713999) (lf 113811198713999)) (lf 1080961229026328744) (lf 120410953392339) (lf 3350935)) (node (node (lf 118207768879251) (lf 16241279077) (lf 118207768879251) (lf 118207768879251)) (lf 3825639449) (lf 12765570287405265141786) (lf 3408193)) (node (lf 123156108116120) (lf 98530627489893313900199942) (lf 1892455) (lf 3457387))) (node (node (node (lf 1006739467) (lf 117658213859356) (lf 1006739467) (lf 1006739467)) (lf 12684992683) (lf 53331750412365) (lf 134706483585203)) (node (node (lf 7674638256168252850312) (lf 15369453626) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 100617462112403) (lf 7852499029) (lf 3522841)) (node (lf 10268876937) (lf 1116994424628740248) (lf 53332555702301) (lf 3162443)) (node (lf 1417385) (lf 7047028807) (lf 62129454243881) (lf 3375481))) (node (node (node (lf 7453250302387237781643) (lf 13825064995) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899384334) (lf 101553310987325458780586000) (lf 136905641320629)) (node (node (lf 12013723795) (lf 123159127523406) (lf 12013723795) (lf 12013723795)) (lf 16443154611) (lf 14430134423) (lf 3162407)) (node (lf 85232590957988797898440714) (lf 103916399665309) (lf 6510338135) (lf 3424599)) (node (lf 100617059377319) (lf 5302231115) (lf 9150634525732254580904) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 126453501706256) (lf 1335435) (lf 1335435)) (lf 15637749927) (lf 14027432139) (lf 1974385)) (node (node (lf 5301739535) (lf 113261375242286) (lf 5301739535) (lf 5301739535)) (lf 3288670225) (lf 8855446076609772716176) (lf 25502318700)) (node (node (lf 1677910023) (lf 133055537627226) (lf 1677910023) (lf 1677910023)) (lf 828762948696850582) (lf 1117015867253227720) (lf 3424567)) (node (lf 6375563287) (lf 1745101) (lf 106994141352965631956762658) (lf 3359079))) (node (node (node (lf 13355835527) (lf 15369175064) (lf 13355835527) (lf 13355835527)) (lf 102816082665643) (lf 12322848423588720623630) (lf 1085497268139327664)) (node (node (lf 927820697673220230) (lf 12214640694) (lf 927820697673220230) (lf 927820697673220230)) (lf 1466419) (lf 133604958691475) (lf 3547567)) (node (node (lf 118209782145171) (lf 131956831289446) (lf 118209782145171) (lf 118209782145171)) (lf 8120639513) (lf 990912328639266970) (lf 3522881)) (node (lf 352291) (lf 127007486189767) (lf 1612345848116068390) (lf 3441009))) (node (node (node (lf 2885902347) (lf 126454307012636) (lf 2885902347) (lf 2885902347)) (lf 11879686285) (lf 62127843434569) (lf 133605898215603)) (node (node (lf 3422724115) (lf 136351925076026) (lf 3422724115) (lf 3422724115)) (lf 133603213631667) (lf 14832804051) (lf 3359007)) (node (lf 6789122479188201341064) (lf 32439015923739) (lf 123709890978005) (lf 3359055)) (node (lf 1876141) (lf 12101532530700077023240) (lf 108807751456828358694338600) (lf 3473785))) (node (node (node (lf 112709673787531) (lf 14630469667) (lf 112709673787531) (lf 112709673787531)) (lf 97318524477583) (lf 114912858316945) (lf 1117027413064843444)) (node (node (lf 14161436819) (lf 131955220676686) (lf 14161436819) (lf 14161436819)) (lf 12685058197) (lf 15101255893) (lf 3244331)) (node (lf 120407060603019) (lf 21475295280) (lf 6376087631) (lf 3391835)) (node (lf 100617059360903) (lf 6107521035) (lf 7315480619) (lf 3506559)))) (node (node (node (node (lf 1006706695) (lf 85772107743256) (lf 1006706695) (lf 1006706695)) (lf 12416524425) (lf 14832771277) (lf 1657386792527921232)) (node (node (lf 3154239495) (lf 11677769774) (lf 3154239495) (lf 3154239495)) (lf 97318524526737) (lf 63228026200147) (lf 3129438)) (node (node (lf 3691175955) (lf 126458870415456) (lf 3691175955) (lf 3691175955)) (lf 101167352037526) (lf 1794139) (lf 3359035)) (node (lf 157236471218190) (lf 1630279) (lf 827491) (lf 3539303))) (node (node (node (lf 7305658333200028598407) (lf 136349643374616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 837765199746654370) (lf 114912858267791) (lf 64329148424243)) (node (node (lf 79724190736521) (lf 133053121708086) (lf 79724190736521) (lf 79724190736521)) (lf 32439284424723) (lf 1089990970954121427) (lf 3162383)) (node (node (lf 963870386017198226) (lf 136355548954736) (lf 963870386017198226) (lf 963870386017198226)) (lf 136901614297269) (lf 6510321755) (lf 3227973)) (node (lf 1400995) (lf 118211393151111) (lf 127558852821158) (lf 3539313))) (node (node (node (lf 11476770955) (lf 11677319203) (lf 11476770955) (lf 11476770955)) (lf 15906218125) (lf 62127843434513) (lf 66528306159701)) (node (node (lf 3422773267) (lf 15033172035) (lf 3422773267) (lf 3422773267)) (lf 8929061900174174208146) (lf 1745045) (lf 3490079)) (node (lf 3959660571) (lf 172627285327898) (lf 121510733389981) (lf 3244369)) (node (lf 56628003282983) (lf 13490512009) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 1876003) (lf 95118293082253) (lf 95118293082253)) (lf 792729753094504590) (lf 132506252353743) (lf 206716307144760)) (node (node (lf 86321931657363) (lf 123159664394326) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 16711950551) (lf 3408175)) (node (lf 981886983751221386) (lf 581699) (lf 778319) (lf 3293533)) (node (lf 6715398561535624495238) (lf 120410282221707) (lf 199018852991018) (lf 9663963152)))) (node (node (node (node (lf 4764852231) (lf 100065759117336) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 15906480269) (lf 132507057856689)) (node (node (lf 96216999387275) (lf 133052584837166) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849681) (lf 63228026183699) (lf 3227907)) (node (node (lf 5838921751) (lf 15435874405) (lf 5838921751) (lf 5838921751)) (lf 3825655849) (lf 50033349713947) (lf 3506491)) (node (lf 123705863938201) (lf 56630687948871) (lf 1876195) (lf 3342697))) (node (node (node (lf 110511187435657) (lf 100066027552796) (lf 110511187435657) (lf 110511187435657)) (lf 3288703019) (lf 114363102478478) (lf 1666395641519685682)) (node (node (lf 6493974569610265067656) (lf 117660227125306) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92484965266054652776169490) (lf 1089990970954113170) (lf 3277077)) (node (lf 1261038683667218440) (lf 136901614280857) (lf 6241869853) (lf 3162439)) (node (lf 10773348927599370633250) (lf 1035941177416278150) (lf 127008761233574) (lf 3506547))) (node (node (node (lf 13624270987) (lf 12482723875) (lf 13624270987) (lf 13624270987)) (lf 26941189349391) (lf 62128917192777) (lf 8121131093)) (node (node (lf 10403094675) (lf 16241279043) (lf 10403094675) (lf 10403094675)) (lf 7852204085) (lf 1540282755446358038) (lf 3227941)) (node (lf 6107127827) (lf 12550824107) (lf 1008927827197329564) (lf 3293523)) (node (lf 56628540137479) (lf 1646729) (lf 136905372803241) (lf 3441021))) (node (node (node (lf 918828891648401546) (lf 16107462768) (lf 918828891648401546) (lf 918828891648401546)) (lf 1450033) (lf 123709085556881) (lf 16712016057)) (node (node (lf 117110136283283) (lf 131955757547606) (lf 117110136283283) (lf 117110136283283)) (lf 30239992635415) (lf 16711868569) (lf 3178801)) (node (lf 88521223397517) (lf 598083) (lf 1585320401457348688) (lf 3408225)) (node (lf 3825541159) (lf 119860593516682) (lf 7584194637) (lf 102264245534736))))) (node (node (node (node (node (lf 1204359) (lf 123154966773776) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 6241787981) (lf 132507057627309)) (node (node (lf 1140973575) (lf 100067235512366) (lf 1140973575) (lf 1140973575)) (lf 62125695688721) (lf 132506252353681) (lf 16242131130)) (node (node (lf 954862087519273109) (lf 15369715802) (lf 954862087519273109) (lf 954862087519273109)) (lf 101717107957927) (lf 15101141145) (lf 3309875)) (node (lf 8117414155484147122316) (lf 1679561) (lf 123709823778976) (lf 3162467))) (node (node (node (lf 13355786375) (lf 119856968712216) (lf 13355786375) (lf 13355786375)) (lf 3154468875) (lf 44535523106831) (lf 1085497268139327664)) (node (node (lf 113811198697611) (lf 117659958689846) (lf 113811198697611) (lf 113811198697611)) (lf 1080961229026328720) (lf 133605092925651) (lf 3449251)) (node (node (lf 100615582834823) (lf 16242221170) (lf 100615582834823) (lf 100615582834823)) (lf 8120639541) (lf 14832853195) (lf 3440961)) (node (lf 123156108083344) (lf 98531217785703672605851654) (lf 57731273252903) (lf 3539307))) (node (node (node (lf 1812062219) (lf 119857237147676) (lf 1812062219) (lf 1812062219)) (lf 11611234445) (lf 62127843434573) (lf 16309313747)) (node (node (lf 7674638256168252833928) (lf 126456320278586) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133602945179827) (lf 6241820693) (lf 3244315)) (node (lf 12416393365) (lf 1116994424628641944) (lf 6510321693) (lf 3195211)) (node (lf 1482921) (lf 7047094345) (lf 66527500755017) (lf 3408249))) (node (node (node (lf 9887797121270329483274) (lf 13825761358) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1360112928808026126) (lf 101553901283135817486237712) (lf 136905641074869)) (node (node (lf 14161207443) (lf 13825253454) (lf 14161207443) (lf 14161207443)) (lf 12685090997) (lf 14430036119) (lf 3211559)) (node (lf 102814874558611) (lf 103916399599773) (lf 6510338127) (lf 3490135)) (node (lf 127005338443943) (lf 6107553867) (lf 9150666052578913616040) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 131951059927056) (lf 1335443) (lf 1335443)) (lf 12416589993) (lf 14832738507) (lf 62129722695729)) (node (node (lf 43433863553039) (lf 117659421818926) (lf 43433863553039) (lf 43433863553039)) (lf 7583703081) (lf 1728595) (lf 25502318684)) (node (node (lf 3691192343) (lf 136354072559706) (lf 3691192343) (lf 3691192343)) (lf 101167352135846) (lf 1008923978503880856) (lf 3506487)) (node (lf 6375563279) (lf 1876173) (lf 126459139874978) (lf 3408231))) (node (node (node (lf 11208417415) (lf 126454038577176) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 12322848423588720590862) (lf 1990771)) (node (node (lf 927837190347636870) (lf 15369420854) (lf 927837190347636870) (lf 927837190347636870)) (lf 32439284441139) (lf 133605361377491) (lf 3383707)) (node (node (lf 118209782145159) (lf 133056342933606) (lf 118209782145159) (lf 118209782145159)) (lf 66524279021593) (lf 1810525) (lf 3547567)) (node (lf 417827) (lf 113812943986823) (lf 1612345298024710182) (lf 3457393))) (node (node (node (lf 5033385995) (lf 131951865233436) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 44535523123217) (lf 1099011914909499570)) (node (node (lf 1812127763) (lf 13825065027) (lf 1812127763) (lf 1812127763)) (lf 133602945163411) (lf 14295916693) (lf 3408159)) (node (lf 1269787) (lf 1414162721943142426) (lf 123709890977997) (lf 3457359)) (node (lf 1876149) (lf 14027399367) (lf 108807751488355205353373736) (lf 3506553))) (node (node (node (lf 95118293049483) (lf 14631067738) (lf 95118293049483) (lf 95118293049483)) (lf 96218744414351) (lf 123709085573321) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 133054732320846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443220149) (lf 16711868629) (lf 3309867)) (node (lf 120409073885339) (lf 2621496) (lf 778331) (lf 3490139)) (node (lf 127005875364007) (lf 99739700883462732043010058) (lf 6644391979) (lf 3539327)))) (node (node (node (node (lf 2617319431) (lf 10200834072) (lf 2617319431) (lf 2617319431)) (lf 15637881001) (lf 15906513101) (lf 1657386792527921200)) (node (node (lf 5301723143) (lf 15369355310) (lf 5301723143) (lf 5301723143)) (lf 132503030849709) (lf 63228026216531) (lf 3162371)) (node (node (lf 5838659603) (lf 131956428636256) (lf 5838659603) (lf 5838659603)) (lf 100617260679318) (lf 51133398278219) (lf 3391803)) (node (lf 157236471185422) (lf 47834058006599) (lf 860261) (lf 3178857))) (node (node (node (lf 9740061028098951421958) (lf 10469269532) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 783720904639398026) (lf 113813078204559) (lf 63228563054643)) (node (node (lf 88520417992845) (lf 136351656640566) (lf 88520417992845) (lf 88520417992845)) (lf 63225878470707) (lf 981902380739747986) (lf 3244303)) (node (node (lf 963870386017198214) (lf 136355683172466) (lf 963870386017198214) (lf 963870386017198214)) (lf 101717107875993) (lf 53332555816989) (lf 3260741)) (node (lf 1466531) (lf 127007486173319) (lf 1044962122311188646) (lf 3359091))) (node (node (node (lf 13624254603) (lf 11678277678) (lf 13624254603) (lf 13624254603)) (lf 8707709976289488486540) (lf 62128917192781) (lf 66528306159669)) (node (node (lf 5570256915) (lf 1876035) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 1761367) (lf 3522847)) (node (lf 6107144219) (lf 1414162721943142426) (lf 123709890928797) (lf 3260753)) (node (lf 56628540153895) (lf 1712329) (lf 136904835915977) (lf 3375485))) (node (node (node (lf 112710479126669) (lf 15435874339) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688270) (lf 123709085573265) (lf 206716307046456)) (node (node (lf 99516071190675) (lf 14362124374) (lf 99516071190675) (lf 99516071190675)) (lf 31339772796967) (lf 15101255833) (lf 3457327)) (node (lf 1286173) (lf 614467) (lf 1843297) (lf 3342685)) (node (lf 8486285992611741450374) (lf 120410416439435) (lf 199018181902378) (lf 10939924496)))) (node (node (node (node (lf 2617434119) (lf 102264782405656) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 8707854109071898132620) (lf 132507057660081)) (node (node (lf 113809185431691) (lf 136351119769646) (lf 113809185431691) (lf 113809185431691)) (lf 132503030833297) (lf 102157552558725185994768402) (lf 3260675)) (node (node (lf 47832446984199) (lf 15436914790) (lf 47832446984199) (lf 47832446984199)) (lf 3825655833) (lf 12765570287955625001034) (lf 3522875)) (node (lf 123705863938193) (lf 47834057990151) (lf 1908965) (lf 3359083))) (node (node (node (lf 900812294115631238) (lf 102265050841116) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315234859) (lf 114363102445710) (lf 1666395090623021106)) (node (node (lf 7674566190327676371080) (lf 119859250413626) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 92487031301390908245950482) (lf 1744981) (lf 3211543)) (node (lf 10805780631) (lf 136901614182553) (lf 6510321749) (lf 3211591)) (node (lf 1384611) (lf 1035945575462789254) (lf 1908841) (lf 3309941))) (node (node (node (lf 11476885643) (lf 12483584058) (lf 11476885643) (lf 11476885643)) (lf 26941189316623) (lf 53331750363153) (lf 8121131061)) (node (node (lf 12013707411) (lf 16643981379) (lf 12013707411) (lf 12013707411)) (lf 12416622771) (lf 1540282755446259734) (lf 3260709)) (node (lf 3959644171) (lf 12550824091) (lf 1008927827197264028) (lf 3342675)) (node (lf 88858040197222780681601030) (lf 15638012041) (lf 9150666052579048063176) (lf 3473789))) (node (node (node (lf 918828892453707914) (lf 16241279011) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288719405) (lf 132505178579089) (lf 136905574121656)) (node (node (lf 99516339658901) (lf 133055269191766) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828646) (lf 16711950549) (lf 3211569)) (node (lf 6936696433977169445004) (lf 630857) (lf 193520556818512) (lf 3440993)) (node (lf 7046766631) (lf 1679437) (lf 7584194605) (lf 9664225296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24e640382871125 0x24ee14882850ff1 0x24f622885670855 0x24fe1ba837b0b51) (w 0x25060d581b10b55 0x10f24a1c3d70725 0x16a24a2c441079e 0x22c1314947872a)) (q (w 0x252e3f2878c9293 0x1c8c4a6c7e50d99 0x246a4a8c193129f 0x1c8a4a9c9150b82) (w 0x253c1b849558fca 0x25660b1819292af 0x256e48788cd0ac6 0x2576052846d0879))) (q (q (w 0xdcc396c6ad0e59 0xdcc355872a92bf 0x1f2c3e449618daa 0x1eb24b2c72712c7) (w 0xdca4b3c7c90f96 0x58c46049698522 0x19d435687d092d7 0x13ec1c9496d8dae)) (q (w 0x25be3f286f289f7 0x19c24b8c5690afd 0x25343bd49738b82 0x25de3f6869492eb) (w 0x25ee36a89798d56 0x1f8c34a497d832e 0x26063e2897f8d5e 0x19d24c1c7e50f89)))) (q (q (q (w 0x1dea4c2c6a70f92 0x1f943f149878fca 0x15fc4c4c6950ef6 0x26364a587c49317) (w 0x263e2e089730b52 0x1b8238ac7e50e29 0xe140de87390ef2 0x264e4c086749323)) (q (w 0x16bc3c9c6a90f25 0xc424cbc7cd132b 0x26044b949998412 0x1bce4aa86f29337) (w 0xc424c1c9830e15 0x8342f3499d8632 0x26862068942933f 0x1f943d549a3887e))) (q (q (w 0x186c4d3c7e3134b 0xfea4d4c5c10d2a 0x11cc1c949ab870e 0xb3c188447388da) (w 0x1ab436b49ad8246 0x1fbc0b181950daf 0x76413049af8d2a 0x26ce14283729363)) (q (w 0x26d634a86ad0fdd 0x26de37b87b10da5 0xc5a4dcc1090621 0x15fa4ddc5af03a6) (w 0x58c0ca49bd88c6 0x268e4d18440937f 0x27062b4856f1205 0x15fa4e1c22504c5))))) (q (q (q (q (w 0xecc48449c58ef6 0x11dc21f49c791e6 0x1c0e3e987029393 0x272e0de82bf0db2) (w 0x17924e6c32105fd 0x10e24e7c3d30b62 0xbac33649d187e6 0x18ac20b862485d7)) (q (w 0x9601280408cdb 0x1e3630a89a50f19 0x170433b89670c2d 0x11ac1c949a58bf6) (w 0x27564db819493a7 0x1c8a4ebc10f032d 0x1f0c35d49d98e2a 0x132c4d046b38d66))) (q (q (w 0x276e3e187348d77 0x1dce2a583850ee6 0x424eec1ef0b69 0x1abc3eb49df90d6) (w 0x278e19b814c93c3 0x1cac4f2c7830f01 0x27a63d8874e93cf 0x1c323a8c7830ea1)) (q (w 0x2784366470d8d4e 0x1f643ed87248d9b 0x424f5c37113c3 0x1daa4f6c16902da) (w 0x27c63bd89ef8fca 0x1c5a4f9c6ab0e39 0x27de36789f58fb6 0x22fa4f9c9f30edd)))) (q (q (q (w 0x424f6c85f13da 0x59c0b5886f90de 0x1f5a4f6c9ed02de 0x21cc00849f993de) (w 0x217e42f801093f7 0x10e24fec46f0725 0x153c4fe49ff8766 0x1fa63f4869493fb)) (q (w 0x13ea4dac9b50e21 0x15c447944fb89e2 0x1aa437b4a018ada 0x281639482651407) (w 0x2382503c4690725 0x1c2a504c5750ae6 0x259433a470b8fca 0x283638587229417))) (q (q (w 0x25b40c84a0f8606 0x2846355870e92db 0x1b443b2c7cb0ec9 0x1d8250ac4df1427) (w 0x1c3436847618fca 0x186c35687b4942f 0x216e42d80109433 0x1a5437b87b10fd5)) (q (w 0x1bea50dc2650def 0xc844804a1d8d5a 0x7bc18b4a1f914e 0x288e3b0877a9443) (w 0x1b52512c7db0fb1 0xc8448d46ab8d56 0x1f5436d46d59156 0xc42389c1bd0e26)))))) (q (q (q (q (q (w 0x21ac0e84a278676 0x1cc41c2486b91f2 0x6f435286e29453 0x1b8e4f383708d4b) (w 0x28ae0d981b7062d 0x1d32502ca0506e1 0x28b63bd874d8fca 0x1d8c517c7db0ed9)) (q (w 0x642518c5210ec7 0x1b5c0c84a33942e 0x28de4f486d2946b 0x28e647e85d111f5) (w 0x2aa51dc573111d 0x28f621f843900ba 0xe4a51fc57311f1 0x29062c38439081e))) (q (q (w 0x290e4478a15032d 0x2232520c4691481 0x15bc4794a458aea 0x7bc2dd4a478ae6) (w 0x292e0f7827a9493 0x10fc21e83bf00c6 0x25543f14a4d814e 0x9ca527c69506e2)) (q (w 0x11d414b86290492 0x294e2b7890e94a3 0x23c252ac5c10b59 0x15cc4804a578aea) (w 0x296e4b0819694b3 0xcc649487130661 0x42389c8570021 0x219c00848579456)))) (q (q (q (w 0x15cc2b488f490cf 0x29762b489149457 0x297e2b4858b1231 0x21ca530c5691225) (w 0x15540c048738ad2 0x21240ab890294c7 0x299e119827694cb 0x6cc0fb4a69814e)) (q (w 0x18941ec85e483ef 0x190c16a4a6b8c52 0x554426464385ca 0x1e0c3f64a6d918e) (w 0x167c2d1867e8fdb 0xf5c1ed862a94df 0xf5c206848c94e3 0x1eba539c43f0882))) (q (q (w 0x14f44814a758d52 0xe342464a779092 0x1f943cf4a798712 0x10fa53ec7c514f7) (w 0x8941aa4a7f876e 0xd1c0e383449503 0xd1e1418372868b 0xfea3ddc7cb0f75)) (q (w 0x10fc2208a83881a 0x1ede3f287b6950b 0xdba3f2c9550f3d 0x2a263478a8793c2) (w 0x1f72545c7c50ced 0x1a9e3e4868f0d4e 0x182a3e4c443087d 0x1c8c1b74a8d8b42))))) (q (q (q (q (w 0xdbc4ec8352951f 0x2a4e3e986969523 0x2a560de80030db2 0x19d254bc221044e) (w 0x1f6c3dc4a998caa 0x2a6e3db87c48f73 0x99a54ec27d0c51 0xf7401f4a9f844a)) (q (w 0x2a861f085f0807f 0x1bce13186f306e1 0x1a5c0014aa38506 0xf3c1df46978d32) (w 0x26164c287dc8d33 0x17d2552c9f50f1d 0x10fa357c6af0f3e 0x1944346479f8062))) (q (q (w 0x2aa6329863c954f 0x2aae18189830ced 0x1a6622086990879 0x1bd2556c2430471) (w 0x2abe38b86f58fb6 0x2ac618f83211069 0x227a559c9d906a9 0xe4a55ac8cd044a)) (q (w 0xadc1ab4ab788e2 0x1ab6356871e9573 0x1a3a38fc5f90d21 0xc8c33a4abb8ca6) (w 0x2afe0ec85ae957b 0x2a2a560c32106e5 0x170433b4a8b8b82 0x1aa635487289587)))) (q (q (q (w 0x2b162b4857511c9 0x20a2354c6a90f5d 0x15a445547af8ad2 0x21ce4398010958f) (w 0x2b261b78a0d0601 0xc8c0878a330601 0x1d643e986d89597 0x15a44494acd837a)) (q (w 0x1e963d887a4959f 0x92c13b4ad18e36 0x81c13b4245848a 0x16bc5528ab895a7) (w 0x2a962c581d9044a 0x1e8255cc2b706a5 0x2b442f94ad58fb6 0x11c421f4ad186aa))) (q (q (w 0x2b66356835095af 0x17dc13186f50f41 0x1e862fc86228deb 0x1d6256dc27d0c55) (w 0x2b7639887598fa6 0x1cc43a2c7d30e89 0x27f256fc38507de 0xa0c40749fd8a9a)) (q (w 0x9641428ae19136 0x2b8649d8ae095c7 0xe4a572c5fb0d21 0x2b9e27583ab09da) (w 0xef627583d10779 0x1862574c02b087d 0x1f2c3c84aeb8bf6 0x26664cc81f68f23))))))) (q (q (q (q (q (q (w 0x10f2576c3b30881 0x153c1c94aef80b2 0xbc01984ea95e3 0x2bd6268839295e7) (w 0x2bde01580330875 0xaaa57cc3ab0871 0x84c2f24afb8396 0xe4a57ec6230c52)) (q (w 0x13aa57fc4ed09e6 0x11d43144b01876a 0x2c1628283929607 0x2a72583ca9b0ce9) (w 0xab418b4a9d8bf2 0x2c2e0e283489613 0x2bc2586c4cd0725 0x7141534af18a9a))) (q (q (w 0xfc421d42a78552 0x2c3e3d285f48553 0x10e2503c46f140d 0x286437d4b1188ea) (w 0x26664cc83168df7 0x1cc240cc8190021 0x1cc61c280031526 0xad615782b51529)) (q (w 0xe4a0dfc1bf0021 0x89456844818902 0x2a4e16683169433 0x2804471856b11c1) (w 0x2c4e1eb85869403 0x2c56447856b1121 0xeea2c7c59d0b1d 0x1b8c2bd4b1787a2)))) (q (q (q (w 0x15741c6855e9633 0x157e3c187b28abb 0x64a3d9c08b0ff5 0x1b3a58dc5730222) (w 0x194c4c94b1d8fb6 0x26264c4857a963f 0x147c590ca2f0fcd 0xfa43984b238d2a)) (q (w 0x27dc1aa43e387c6 0x2c960aa8b1b07d3 0x2c9e1808a17032d 0x182a505ca0b06dd) (w 0x28b42bc460b8836 0x17c2594c451085a 0xf540204b2b8bf6 0x17443154027804e))) (q (q (w 0x137c511857e87ab 0x1db658e876c9447 0x2c760b1852312b2 0x11941c289db0ea9) (w 0x1264248873088cb 0x141c280839293b7 0x9f42df862a965b 0x2cbe19683730cee)) (q (w 0x1202582c4ff1609 0x55c291448188f6 0x93c3054b3187ce 0xe4a599c62b0c46) (w 0x2cd653886250c0e 0x64a59bc9750afd 0xecc2754b3982aa 0x2cf629a85229677))))) (q (q (q (q (w 0x28f2569cad304f5 0x2bba59fc43f0056 0x1f9c34a4aef80c2 0x14844f8857a9683) (w 0x18e43c187bc93e3 0x25e43b74b438ede 0x157e2af878092f3 0x1e062e1845d0c29)) (q (w 0x1d9a4dac9b50601 0x1fac34a4a119422 0x1d3e3a787b10fd7 0x25ec0c947b18862) (w 0x2d1e50b8300968b 0x65a5a4c08d12f9 0x64a5a5c4dd1426 0x114430a4b37966e))) (q (q (w 0x47450a8192969b 0x2d3e0348064942b 0x2d460f585d50b69 0x1d9a5a9c44b0afd) (w 0x137c3f6c6950fda 0x2d5e4bd895896ab 0x2d025acc5471311 0x2d763ec8b5b8fb6)) (q (w 0x14d44c44b5f8d16 0x1f643ed87e696c3 0x1cee39d83848fb3 0x16a23edc9e10d21) (w 0x261c2bc478d8f1a 0x1e0c3b347e38fc6 0x1f9e08e8b548ecf 0x1f6634a87d90d21)))) (q (q (q (w 0x1a541ab86ad0fdd 0x25cc4b38614930f 0x2d56396836e93c3 0x1cbc3884b638f0a) (w 0x44c19189b48e23 0x2d960d080aa936b 0x2d9e21e802d0871 0x2c041da80290881)) (q (w 0x2dae23a8b6696d3 0xefa5b6c7110609 0x18625b7c43916ce 0xbc0fb4b7188a2) (w 0x64a5b9c30f0622 0x269c34a4b75823a 0xcb40d0881a934f 0x1f1430b86771276))) (q (q (w 0x17042d44b778f56 0x2dee073831096f3 0x17645bec1eb0b69 0x1cd639a838496ff) (w 0x16cc2da80330775 0x16f25c1c5bf1703 0x267c2de4b85876e 0x2d6c38b499f8b66)) (q (w 0x2dba5adc3550e2f 0x178a5c3c44307c2 0x44440d4b89841a 0x148a5c5c50909be) (w 0x1ce41c24b8d82c6 0x16a43bc83990e73 0x2e462b78694971f 0x18a25c9c32d06dd)))))) (q (q (q (q (q (w 0x7fc2e74b9588fe 0x1a520ffc5a90b5e 0x2b741c24b978fc6 0x1dbe3c1876e95bb) (w 0xc023b5c9550ed5 0x266c44d4955823a 0x1c5c1a94b999132 0x2d8e5b1857a8e2f)) (q (w 0x2e425cdc96506dd 0x14823f1c5350fc6 0x161a590c6951642 0xe742154b9189a2) (w 0x2e7e2df8670973b 0x16aa5d0c5d10c45 0xc444434ba383a6 0x2e9e0468194974b))) (q (q (w 0x163a012c20b0049 0x6dc16a420b8372 0x7d60d981f485ab 0x19aa2c7c5a30cd1) (w 0x6e42c846698b46 0xb4e0db82d28b23 0x8e211ac1b50469 0x6d411b4239836a)) (q (w 0x7e60d981f8846f 0xb42335c59f139d 0x168c17542d1836e 0x17862cf85e085d7) (w 0x178a2efc59f0bbd 0x167c2f345e38b3e 0x18262d086088bcf 0x190a2f2c59f0bc9)))) (q (q (q (w 0x6d45564643836e 0x172e2cb85ca939f 0xfba1d4c3750751 0x165c2e643ef86ee) (w 0x173e2cb85ce8b9b 0xb02330c59b0cc1 0x6bc15f42c1835e 0xaf60d782bc857f)) (q (w 0x128a0efc1ab03bd 0xde424f44a386f2 0x12861bc84a0893f 0x78a115c1ad0455) (w 0x6ac0f041e38356 0xe9e1ba83a683c3 0x16321d2c3750749 0x15a44eb458d8362))) (q (q (w 0x25662b7895893af 0x272a556c5631679 0x220c19849cb835e 0x2a5e0d68a968663) (w 0xf8a2b2c5651445 0x158c5b043e386ee 0x276e1bc89da9447 0x27c259bc569166d)) (q (w 0xe1c52049f18ac6 0x1f8e2b487e29483 0x290a59ec5731715 0x1a840014a439476) (w 0x1a8e35180028d43 0xa34dc69b0005 0x1a7c001469d8d3a 0x1a7e36c81bc8007))))) (q (q (q (q (w 0x6f236cc6db0379 0x1b7c0de46db8dba 0x6f637081bc8dbb 0xe1236fc7330709) (w 0x1d0c1e643858e6e 0x1a563f78694879b 0x1b0a1e6c7cb0799 0x1cbc36246c38f06)) (q (w 0x1b863e987868d8b 0x1ad2397c7d30e79 0x1f4c37246b58fa6 0x1bae3e986ea8dcb) (w 0x1a6a399c7d50e8d 0x1f5436c469b8faa 0x1b7e3ea86de8db3 0x1b6a34ec7c30d39))) (q (q (w 0x1f0c39a46db8f86 0x1cde3d487568e6b 0x1b72001c7a90005 0x1ea41c246dd8f52) (w 0x1b263bc86c8870b 0x1dd239ec7790eb9 0x1de435047438ef2 0x1ce63bc87388d43)) (q (w 0x1c22378c7210de1 0x1c8435147098e42 0x6ce0d980108d47 0x420e1c1c30021) (w 0x6a400841b98372 0x6d60da80108353 0x420dbc1b70021 0x218c00841c18382)))) (q (q (q (w 0x1d1e43c80108e43 0x423abc8810021 0x20e4008475d90fa 0x1de644280108eeb) (w 0x742008c7f70021 0x340e840098012 0x3e00781d0801b 0x7462ca837b0b19)) (q (w 0x19aa2c6c59d0b21 0x15cc5ba4591841a 0x1e0e2b38b288cd7 0x29323c3c56f1639) (w 0x15cc3f347a9800a 0x1f2e1c78a408f87 0x10c23e9c3950871 0x27a429284e10316))) (q (q (w 0x1fa43f58a2f0eca 0xf9c5ce47d59682 0x18523f7c88d0fcf 0x20e62e087f78bf6) (w 0x155c41d81590e2d 0x2ddc2c34863855a 0x20e42e085fb0886 0x110c23a87ee90f3)) (q (w 0x7142f2862a90fb 0x2bf4440ca8d049e 0x21e444d887d110b 0x1fac4bf89e914ea) (w 0x225c1c9889f10c6 0x223c58a88891122 0x5641a948639132 0xe4c27f886290f3)))))))) (q (q (q (q (q (q (q (w 0x225c1c984ed112e 0x134c10586830c9e 0xe4c26588970726 0x6da431c681112e) (w 0x2c6a43ec00d0012 0x29060ce881b02c6 0x110c23d88391135 0x2904526c5871073)) (q (w 0x27d443c883b0ab2 0x25dc5a08a750d56 0x22444478b150fd6 0x20ec2ac8a4c963b) (w 0x2d0453a89f510f2 0x2936156856f0fd6 0x67c5978ae106e1 0x1cb43e288791076))) (q (q (w 0x2d0434a897f13ea 0x206c52685850ade 0xab44448b1d09ee 0x218c105864f0d06) (w 0x2232526c8991122 0x20c1f083e70876 0x2c760b181950a4a 0x2ca644784db072a)) (q (w 0x20e459484e31639 0x29d435587670ede 0x123c44f87eb12ee 0x293434188890ade) (w 0x22444318899113e 0x110c23487ee9073 0x156452085870fdf 0x1aac4fa88791076)))) (q (q (q (w 0x1fac4bb8b4113d2 0x222427a888f162a 0x22643278683055a 0x20e444888630416) (w 0x44c4cc888690f3 0x3b44bb876709ba 0x12dc40d800701ce 0x13d4284888f162a)) (q (w 0xe3441c8879091e 0x106c314483990c6 0x2e642b6888c90f3 0x2e62526c47b08d2) (w 0x264258ec8910ade 0x1a32594c5c70b92 0x15bc5a08b75944a 0x293458e8afd0bf2))) (q (q (w 0x22444318897113e 0x1a3a58ec8390ca2 0x14f43474b778a5e 0x1fbc2c38a411076) (w 0x1f5c4f486ab16ee 0x2c544bf87eb12ee 0x1a0c44484f5111e 0x22444318899163a)) (q (w 0x26623f7c8390ca2 0x1c8a41cc00701ce 0x1cb41b8486392fe 0x2e2e3548618963b) (w 0xd5429185ed0d25 0x1a4e4fa8a2f144a 0x1c1a5cec76d0329 0xfc45b74ba98d42))))) (q (q (q (q (w 0x1fbe34087ee9757 0xfea5d6ca370329 0x10fc21c8baf80ba 0x18ac1278a8c9763) (w 0x1e943f54bb38c46 0x1a8a5dac89b1656 0x65c5dbc11b022e 0x2eee4bc85229773)) (q (w 0x56434889f90a45 0xe5c3984bbd8a7a 0x16145974bbf873e 0x226c2fd87d89783) (w 0x2f1613e83709787 0xdc2366c6cd0d21 0x1c8c5c94bc78d52 0x206c44f8bc992fe))) (q (q (w 0xe4c2808b051797 0x13b458a4bcd912e 0x225c1c98681179a 0x269e4d38614962b) (w 0x267a598c53d1661 0x17c45e6c3950b12 0x1eac3a68a7b0856 0x110c23e893b0c32)) (q (w 0x1f6629787d88e9b 0xdc25e7c86306e5 0x16245c147db8fb6 0x2f4607384b69707) (w 0x161a3a7c74f0859 0x156423e8bd3833e 0x2e2e5c5837097ab 0xf841f389ff1119)))) (q (q (q (w 0x25c22689da97af 0xb6c15f49db8126 0x1a841a987070d26 0x46c28e85171112) (w 0x137c26d8683022e 0x25dc3e189f50ece 0x18bc42a888b1682 0x223421c839507da)) (q (w 0x147644783e107ce 0x16fc1b989650ced 0x1a4e314862304fa 0x259625086a30ebd) (w 0x2f662df81d30b75 0xf9c3a8808d0859 0x11a43fc888d12ee 0x10b25edc44308fa))) (q (q (w 0x2eb60468455175a 0x2c6a5eec2231321 0x17b41aa4bdf82ae 0x5645a087d913ea) (w 0x14bc5dd85591076 0x2c542ac883b02b2 0x1d323ecc6831112 0x226c44685fb07ce)) (q (w 0x1fbc44b847b08d2 0x2f5c28e474d962a 0x2c7228ec74d0fde 0x2f863b88bbb84fa) (w 0x148c5f1c5f90c52 0x58c29e8bbd1786 0x2f0e288819d1076 0x1fe400180870329)))))) (q (q (q (q (q (w 0x20ec2508bd50eb6 0x8a429c853d01b2 0xd541a985230a4a 0x27bc0b188551116) (w 0xdbc391894d0e2a 0x135c27b881b065a 0x1d342c3851d1786 0xe34317889f0fb2)) (q (w 0x14763418889162a 0x1b323a6cbdb1629 0x1b3659281950bda 0x1b323ecc5d11665) (w 0xf9c446843d0106 0x226c2fd8bbd02b2 0x206c447883b0fb2 0x13d4297840f0ab2))) (q (q (w 0x1b3644b85870a12 0x290a4cec2ad1339 0x206c041888f0222 0x17e413e87da964b) (w 0x2f0e2e886230c56 0x10e41ca85091649 0xf9c5eb888d087a 0x17ec44d4b2587c2)) (q (w 0x2f5e29e8bbd1786 0xc7c19283291395 0x14941b782230932 0x28bc391835506a6) (w 0x1b3c4a6816313ea 0x206c5eb883b1482 0x2c9427a8509111e 0x222428e874d0d9a)))) (q (q (q (w 0x1fbc31788950d06 0x92c151451d962a 0x1d3602883ee8d9b 0x14743f7c6811121) (w 0x290625984ea8a3b 0x13aa58ac56f1121 0x1a0458a4b258772 0xe84217451d8a3a)) (q (w 0x12741f140898112 0x2f5e4fc8520962b 0xdba5aecb5d0d1d 0x17e43144bdb90c6) (w 0x5645eb868e97cb 0x2f9e2fd868a97af 0x147c31c85e90d15 0x1f1c4f787b7144a))) (q (q (w 0x10fa2f4c6530f8a 0xfec02e8005077e 0x2fae31a868e97d3 0x1aac0ca842909b5) (w 0x28bc29289770ece 0x27ac3474bed9682 0x206a4f5c6530a7a 0x6843968bef9726)) (q (w 0x27ac347893b0fc2 0x22624f5c6530a7a 0x6ca5f8c5bf1702 0xab44dc4bf38056) (w 0x2fd61968b1e9373 0x194c29e86a70ce9 0xe7c1cb83e28d4f 0x2fde0888b4a87c7))))) (q (q (q (q (w 0x2e0e31c8b830ce1 0x67441d815717d9 0x2fe608884dc97db 0x2fee36c87990b95) (w 0x162c4b98a7d1655 0x2345fb4a7d8ca6 0x258c3918b2e97ef 0x20ea5fec6d1129a)) (q (w 0x2fdc3fc49eb93d6 0xcb4353883b033e 0x2e9a353cbed1036 0x1ddc149854b02aa) (w 0x180436c86a50dfe 0x80412083270bf6 0xdc41b7868f0d1a 0x1a5439187d70dae))) (q (q (w 0x15dc42a889512fe 0x14f45eb4bed8ca6 0x1816302899097af 0x22725ffc2ad0c75) (w 0x206c44f851d17ea 0x300644b83930a02 0x28ea601c32d1415 0x225c1c98c0109da)) (q (w 0x3006088897c9477 0x28ea602c5d11701 0x28ee44b839309fe 0x301e0ab853d0a41) (w 0x206a41cc0ed1071 0x67c0ce87f917ee 0x2d0e5a1851e8ff3 0x6240c280dd0209)))) (q (q (q (w 0x19c42c58bf081bb 0x16341f385e91686 0x194c446888f092e 0xe5427545e9913a) (w 0x2fc601684ea9687 0x206a5fbc5bf0c45 0x302627b8bf597ea 0x293444784971705)) (q (w 0x28ec3f489630f76 0x2c8a526c51d113a 0x14bc2f44b2387ce 0x22743298a4d0b0e) (w 0x227444f8c090a3a 0x12822f4c8910a3a 0x108c2bc4a4d95ba 0x28bc4f284db0a3e))) (q (q (w 0x1fa45a089770eca 0x2e0e0e985b495bb 0x172a605c451172d 0x264c3388c0d840a) (w 0x303e2c585f09327 0x14d45f3c65317cd 0x304644f8b41144a 0xec4609c5d30b65)) (q (w 0x1a2c2df87a0982b 0x1fa44b186530ce2 0x15e42218b41144a 0x226c44f897713ca) (w 0x162431d47a19822 0x1e8629a87a09823 0x16ca60bc58d0b65 0xf3c31143b18762))))))) (q (q (q (q (q (q (w 0x9f41b94c1987a6 0x17e4261868a9837 0x35c2258445149a 0x28944f285230af2) (w 0x2c8c5a08977145e 0x135c445889507ce 0x307e5fb8670983b 0x112c2228a4d0986)) (q (w 0x148c2bc80d70886 0x25dc4b18a2f13ca 0xf9c59187e91682 0x222c44a84d7183a) (w 0x302c44d87a1113e 0x137c00c8430949b 0xe740e84c0b873e 0x11c02684310bee))) (q (q (w 0x28a43c48c0b0d2e 0x15e422584450e72 0x2b543a889e50a46 0x2d044bb8765145e) (w 0x126424883e70fd2 0x2254526888f15ba 0x14d43d088551116 0x101c201842a8933)) (q (w 0x1e261ca85b28af3 0x136c26f80d30945 0x293620883f88f43 0x1e643f489631325) (w 0x303433a49938dbe 0xbe415e4add8ce2 0x30361568c109817 0x304636f879915b9)))) (q (q (q (w 0x226c60ec4511315 0xab417c8ba49843 0x2e9618c81090c7a 0x18ec31c80d9093d) (w 0x30960b687129847 0x6f4346824106e1 0x1ce442a8895064e 0x194c33885c90b8e)) (q (w 0x1cb44458895163e 0x28943f489630d2a 0x264c29f85431682 0x222c44a844b08a2) (w 0x15fc329853f0a86 0x224444f8681113a 0x264e4bb89e50932 0x17c2592c12f1649))) (q (q (w 0x1372613c40b0806 0x1a943ce4ba5974a 0x30ae3298b5c9853 0x22444c98681113a) (w 0x16d224cc89f0932 0x16a24c9c5bd07a6 0x1c8c1b94bf797ee 0x227c2838bf4985b)) (q (w 0x161a5fac4991126 0x14bc5ae4c2f8902 0x124c5d28a989863 0x227c329888f17da) (w 0x1fa44b187bb0eca 0x2e9624c88930a2a 0x22725f6c3db1765 0x30c45894ba5974a))))) (q (q (q (q (w 0x2f5c41d87f90bd2 0x194c5d28891092e 0x224c44f8421113a 0x2e96444888f0932) (w 0x2f5e147832b06d9 0x224c44f850717dd 0x224c5d2851d0932 0x2e9634a872d0932)) (q (w 0x1a345f7c5f90c59 0x19c42df8a4f04fa 0x28ec23d889f0ca6 0x2d0451287e912c6) (w 0x30c644e84991126 0x2fd66188bf51139 0x126444986a7113d 0x2e92353c88f092e))) (q (q (w 0x17a25facbf50d06 0x108434288910d4e 0x22745d284991126 0x227c3fc89ea8bd3) (w 0x223c24b84991126 0x2c4c2978be68d4f 0x17a434288910d4e 0x28945d284991126)) (q (w 0x22745fa889b1682 0x24ec52745e9913e 0x1a0c2f446a78342 0x13b461745e9974a) (w 0x224c60485e88ff3 0x27ae44f889d0932 0x14725d2c5bf17dd 0x224c2f489eb09e6)))) (q (q (q (w 0x174c5d944998932 0xb3418745e9870e 0x2fbe049819893d7 0x2fd62aa85530725) (w 0x1a3c18c86510cfd 0x1df43968a2506de 0x2f0c221857d0f0a 0x1a242f8477d8ba2)) (q (w 0x30c6271852c9787 0x188c5d98b810822 0x16342e885b30bd2 0x16cc01981f49867) (w 0xb7c16a4c358b6a 0xdca61bc317062a 0xc6433f4c398632 0x126c08b84e09877))) (q (q (w 0x30fe2ed8392987b 0x310627c84ef0725 0xec2621c5d70b65 0xf445c043b18bae) (w 0x140c1c94c458b66 0xb94334450b8a16 0x221c19d867f0622 0x424088811d1036)) (q (w 0x134420a8942988f 0x20ec0b48c249287 0x15ec22185471866 0x19b413e86e30afe) (w 0x31142d98c410772 0x126421088970ba2 0x18ea371cc210b1a 0x1a94115865b0566)))))) (q (q (q (q (q (w 0x1bc642a88950de2 0x1cec29f86590d15 0x186411e85c50de2 0xf943c085f30c2a) (w 0x2ed422885fb07d6 0x162c44588951136 0x1eec4bf87d70f56 0x1bc65a08ad50fd2)) (q (w 0xe742118bc31845 0x1e6c3ac8bc383fe 0x111429f87391452 0x162c2bf89890896) (w 0x1eec3c8897f0ef6 0x18345a08ad50fd2 0x225437188990de2 0x227424c866f1116))) (q (q (w 0x2622371c8931122 0x1b8e44986e30a5e 0x8aa378c6a30e95 0x18e2610c69f0dd6) (w 0x2fba612c7e90f76 0x126c514869702be 0x13741cf83970926 0x1a144448111167a)) (q (w 0xffc42a888b112a 0x1d9c35585091036 0x224444b8b0512ee 0x1b8c24c84f5111e) (w 0xb2c18b46e3913a 0x30ce2df85ac97df 0x31261c4838d1475 0x2c525e3cbc70c35)))) (q (q (q (w 0x288c3714b15892a 0x1d9c5fc4c4b9126 0x125c284881b12ee 0x126462584f5111e) (w 0x18a2371c6e3113a 0xf5c2f44bf98886 0x313608484ea9897 0x1b8c3f78a231125)) (q (w 0x313e03a80bc8fdf 0x1fbc37185050a39 0x176c5d944998932 0x1fbe1f087d28dc7) (w 0x1d844f784db0a3e 0x314e1d985b298a3 0x224a56fc05115bd 0xf445b74c559312))) (q (q (w 0x20c0ca4c578872 0x316e0b18aac98b3 0x1bfa62ec58b0b51 0x1c4a37fc2930db2) (w 0x7da62fc0a3013e 0x1a92630c5dd0ba2 0x841d34c63851e 0x10f2632c4dd09b6)) (q (w 0x194c3384c6780b6 0x12940968b3a98d3 0xac1c9871303ea 0x10fc1ed83f107ee) (w 0x8341d9889713fe 0x31ae24784ea8e27 0x318a36fc6df0e7d 0x75c2d54c638516))))) (q (q (q (q (w 0xbdc3394c6d8b92 0x31c608e819698df 0x10f2639c2d91395 0xac0fa4c7587c2) (w 0x1ce43df866098ef 0xe9e00e83a68f7f 0x19da63cc40f15e9 0x20c21e4bd997b2)) (q (w 0x31f61e9843898f7 0x27fc63fc4110c45 0x10e2640c46b0ba2 0x11ac55b4c8389c6) (w 0xe4c23886e2956f 0x2be62388af88dc7 0xecc4ff8baf087d 0x2f665ec8302975f))) (q (q (w 0x32161c3838d0a19 0x1432643c11d12b1 0xeac5d84c8987b6 0x10444404c8b870e) (w 0x31fe63f8bb29103 0x2dbc440c88115f9 0x2ec41e98bb2991b 0x323e23883870d02)) (q (w 0x19da586c40f1619 0x1c1415e49819302 0x18542af857e9923 0x16f42df87130886) (w 0x2b7a389c3b318a6 0x2b5453a85f30f02 0x162c5a087eb176a 0x17ec24c888b112a)))) (q (q (q (w 0x1c4c4494adf9136 0x25f2389c499111a 0x1fa43b284df074e 0x17d40258194874f) (w 0xe9a5dac22902be 0x1cec514872f176e 0x262c2a1853f08ba 0x1a5456a86d7176a)) (q (w 0x2264389888f1682 0x225444d85fb15be 0x14fc24c88551116 0x224434288890a86) (w 0xe9e4498c550a6a 0x2eca389c5d118a5 0xe541f885a90b7e 0x14b256fc43f087a))) (q (q (w 0x324e2758bb7886e 0x18fc344834d0be5 0x53c649848f0c72 0x20c4be81950212) (w 0x1c4c44c858b15be 0x1b5c3bd857f0886 0x25fc56a87b90f22 0x14bc5a087e90d2a)) (q (w 0x16341d386851112 0x224c62a85351122 0x325624c888d113a 0x162c5da83ef0be1) (w 0x28a460885f90e8a 0x16fc1e384430c46 0x1b5c3bd86710afe 0x1a544bf8ad512c6))))))))) (q (q (q (q (q (q (q (q (w 0x194c3068b410fd2 0x225464a8bb5913e 0x22242a1853f1116 0x22442c683a70d0a) (w 0x22744498c550a6a 0x137a64ac88f0932 0x16cc1c68395188e 0x311e2c685d11766)) (q (w 0xf0c64bc3c70b51 0x45c0af86a30e76 0x20c4be81950236 0x311c44c858b15be) (w 0x1b5c3bd857f0886 0x1a544bf87650f22 0x215444588950fd2 0x2ed444e8499111a))) (q (q (w 0x150c29f888b112a 0xe9c34288890932 0x315429a88910b1a 0xe9e44e8c951126) (w 0xe9a42ac2070545 0x315429a88910d02 0x7cc5c243a79126 0x7cc1db85ba9113)) (q (w 0x225626584ba9127 0x226607580e31675 0x2ed62d983db133d 0x310a3dec7670f79) (w 0x53c62c4c43875a 0x315610381f4988f 0x31662ec83390cfd 0xdca64ac4110871)))) (q (q (q (w 0x1c8c2bf86770c26 0x1fa44bf89e512c6 0x25ec6234c9992ee 0x311e24b84dc92f7) (w 0x223a64dc49709b5 0x194c5cc4c019802 0x10fc0418c00993b 0x2cb457f83d11036)) (q (w 0x194c5054c9f9476 0xecc3498b989943 0x227c288832d0ca6 0x104428e889d1036) (w 0x10f421f83d11476 0x225c1d38c49140e 0x2cf2651c499111a 0x328c27a888f0fda))) (q (q (w 0x3124503843f072a 0x225c24c888d074e 0x44424b8b4a967b 0x13d4604889e9697) (w 0x2d2e1d38b4b111e 0x227428e84f31801 0x2cf40418b4b1803 0x2d2e40d83a71122)) (q (w 0x10e408883951485 0x2c1427a83f1111e 0xcb46504a43912e 0x206c521889f1813) (w 0x31245038587033a 0x2cf40418c01112e 0x161c0ce881b1696 0x22341d38c49140e))))) (q (q (q (q (w 0x2a2a59ec8970932 0x156464f4a8b92fe 0xe9c6248a07167a 0x2cf644b8499111a) (w 0x1d8e28f876309c1 0x267a3f6c7ed1935 0x327e1c38c018b1a 0xecc44f8afd1939)) (q (w 0xe9c6248a0709ea 0x327644b8499111a 0xe5464e87ed111d 0x15841c387cb0836) (w 0xe9c6248a070b0e 0x224444b8499111a 0xecc64f4561967a 0x225c24c888d1732))) (q (q (w 0x2e459f47ed913e 0x163431485bd193f 0x10fc21c84111102 0x32742fc8b5e9947) (w 0x227c32987ed1946 0x281c27a84f315fe 0x126444683a71892 0x224429e862f112e)) (q (w 0x15862b08b3d1076 0x194c44f85091695 0x125c62887d70d1e 0x31245038561111e) (w 0x225c24c888d074e 0x2cf441d88910a7a 0x1fb64f983548ac3 0x10f4271897b0a59)))) (q (q (q (w 0x2bfc2a783f10872 0x22341d38c49140e 0x10e241dc8970932 0x28ec1e888918a4e) (w 0xe9c6248a070a9e 0x158444b8499111a 0x10f40418a4292f7 0x2c1428483f11036)) (q (w 0x22341d38c49140e 0x144240dc8970932 0xe9c62483870d4e 0xf4460b46a79136) (w 0x2e643538a3b07b6 0x161c40d889f0ca6 0xe9c6248a0712f6 0x18bc44b8499111a))) (q (q (w 0x28ea353c5611076 0x225c6248a0717da 0x181c05c88549037 0x1744311862b0b6a) (w 0xfc421e854f0b0e 0x2bbc25c852c90ab 0x14440d080ab0016 0x2d9c21e858d10aa)) (q (w 0x153c1f88bab0b0e 0x20ec353881b070e 0x22341d38c49140e 0x158431788970932) (w 0x14142838bca8933 0xe9c24c889d0a3a 0xaf4384873a874f 0x15860878b268933)))))) (q (q (q (q (q (w 0x16ca353cb9d1661 0x11a4582481b8ba2 0x19a626986689077 0x151c5b148558cfe) (w 0x225e2a38b18911b 0xfea44dc32d116d 0x9da4bdc44108da 0x132c4d149f3843a)) (q (w 0x2baa521cb01076a 0x9043484b3d8d52 0x2d8e053843c9697 0x2e660ad815f0d45) (w 0x1a3a5cec32706dd 0x1a7a5e5c36f05ba 0xdc260bc27f0502 0x5843504ab39566))) (q (q (w 0x155c1c94c4982ba 0xc941b745578ab2 0x9fc14081bc98a3 0x3c006885a993b) (w 0x194c31c4ca3915e 0xac1368c54994b 0x328e0048ca298ab 0x9da653c0a104f1)) (q (w 0x1a042c64ca9852e 0x32b605384409957 0x32be56981f904f5 0x28c664d84971461) (w 0x9ea658c0d91395 0x273c13d4cb38066 0x79c2da49cf84f2 0x2f462658bd0996b)))) (q (q (q (w 0x161a651c8af1945 0x2f545964cb788ee 0x32ee0b381829973 0x32ea65ec0a504f1) (w 0xa144d24cbb81f2 0x19dc4c685ac997f 0x330610681f8931b 0x1f2661c1e704e5)) (q (w 0x33160c0818304a2 0x2612663c27d15d5 0x15bc0ca49858632 0xeb41c94cc982ae) (w 0x333627e88289997 0x642667c31f0daa 0xd4c38e86ab18f6 0x2c245634c7b958a))) (q (q (w 0x1edc132863f03b2 0x2c263da87ab143a 0x334629680e310e5 0x334e1da80a30875) (w 0x1c6c2fc879317ed 0x1a0452f8a811432 0x28c21f4bf79382 0x4bc4394cd5876a)) (q (w 0x220266bca2b025a 0x2da46684cd997da 0x2da64e08ac51456 0x11044a180590a59) (w 0x2da2668c3f70872 0x19644c84b699286 0x2a44394cdb8cb6 0x11c421c4cdd814e))))) (q (q (q (q (w 0x1d2636d874899bf 0x17f42ff83ef05b6 0x17dc31c863f03aa 0x29ec3db82610be6) (w 0x17fe3da87ab143a 0x2aaa3dac58d0b79 0x16cc2de85bf03a6 0x246c1918cab1557)) (q (w 0x42427884ef0f5e 0xecc6688cd7158e 0x2cec53089c10ad2 0x2702670cac51456) (w 0x2da44ff4ce38d02 0x16cc1ed839307e2 0x33446708ce30b1a 0x28ac53083b31676))) (q (q (w 0x10e2670c9c1158a 0x28ac66884eb16d2 0x2da65308ac51382 0xc0415b86851181) (w 0x310448d83230212 0x13ac6688cd7158e 0x2da41f884fb0f5e 0x15a453089c1158a)) (q (w 0x194c33a4ce59456 0xc8c672870b0f8a 0x335c5638c411236 0x13ec3d784eb19a2) (w 0x15a448c8b6907e2 0x29845158ac51382 0x2a8a5b4c9c10d02 0x11e44038ce58116)))) (q (q (q (w 0x894562814f17ee 0x15a44e086851182 0x10ce219888099cf 0x2a3430f824904ed) (w 0x71414b8a6a8c3f 0xc4418c8a0a99d3 0x187c6748239195e 0x339c5678885086a)) (q (w 0x245c219852d01d2 0x134448d8653131e 0xeac1ca8a611882 0x338c52f838d1232) (w 0xed44398ce114ba 0x1a145158ac516d2 0x2da427385691382 0x188413b44339456))) (q (q (w 0x14b42a988488c3f 0x9da2a9c14f02aa 0x1f7c5678a75198e 0x282e2fd868d1432) (w 0x28aa663c22519c9 0x17245664ce589de 0x16a461182230566 0x252c3db835506a6)) (q (w 0x2ddc3f087d70d5a 0x24444e085150ae6 0x194c25f856910e2 0x2b3c0e9827a8b93) (w 0x1ab44a58a810b5e 0x1bd2566c7e10fae 0x2b3c1f782250116 0x28a413d827d0e8a))))))) (q (q (q (q (q (q (w 0x16fc2e381d30c4a 0x2b1421085a90b5e 0x244446a89c10a2a 0x2f1413b4b778ad2) (w 0x1ab45408acf19cf 0x17e45bb87950e5a 0x2b34347868d0816 0x282c48b8479100e)) (q (w 0x16402f8aef0886 0x246c32985c90a5a 0x1a14460855319ca 0x297c219804307ee) (w 0xe546708a5d1382 0x338c48c8ac516d2 0x25a2219c4bf0ad2 0xc642d787950e5a))) (q (q (w 0x154e18b831103a6 0x1c5429787d715c9 0xab407483530a5a 0x13f44a985a88b93) (w 0x43c38d88290f26 0x2b1c15b8c7b06a6 0x29c43985c90aa6 0x24641da8395087a)) (q (w 0x338452e8ce314be 0x257440386851182 0xeac219839307e2 0x27045308a2b16d2) (w 0x336a2a9c569158a 0x1e3450585c50b86 0x88c2a98443086a 0x244446a8ad1043a)))) (q (q (q (w 0xffc48c839510e2 0x1a144608a5d14be 0xeac21983930bf6 0x15a45308a2b16d2) (w 0x2b144e08ce119c6 0x5b40b488728aa7 0xfc41da8bf50a5a 0x2da41d584330726)) (q (w 0x27045628a611456 0x2b3c27385528b93 0x297c48b85fb1432 0x5546708a5d19c6) (w 0x1a1446085c91092 0x15a44e08a2b16d2 0x2b1c15b8c7a8aa7 0x246a3c6c10919ae))) (q (q (w 0x1eec27e863b0ca6 0xd4c08787191052 0x15a451582b718f6 0xc5c074852c92a7) (w 0x16bc2df81d31666 0x19f42f249698b52 0xc440f2826d0cda 0x1ab41a982ad062e)) (q (w 0x254c56389690f2a 0x2b3c05388730f1a 0x154c235843d17ee 0x23042e4884902aa) (w 0xe4c1f88a5f0d0a 0xeac67189190866 0x29845b48395076a 0x15a44e08ac51456))))) (q (q (q (q (w 0x18e2219cce114ba 0x17ca2a9c9731536 0x1e9430b85ab04b6 0x9922e4ca750f26) (w 0x1bee12c89390df6 0x110c37d80a7159d 0x21cc1f8843908da 0x16fc0e9802b1882)) (q (w 0x20c2d985bd176a 0x15a45628a611346 0x138c4e084a50962 0x1bee30684331456) (w 0x2b145308cdd1345 0x138c4e084a50962 0x17fa3c6c4331456 0x110c4608aeb044a))) (q (q (w 0x27c21c89390d0a 0x2b14210804307ee 0x123c43889110a2a 0x1e3456784e31232) (w 0x163437d8a5d14be 0x270421984af0ad2 0x2c2457545ff9456 0x2b3c2728919091e)) (q (w 0x163437d8a5d14be 0x28ac4e08433095e 0x254e2b4878d1272 0x1cec352832f197d) (w 0x246c2a986550cae 0x13ec62082210f5e 0x10e41f083f10dea 0x254c221845b08c2)))) (q (q (q (w 0xac05188071272 0x2b1453085ff10e6 0x123c438891111aa 0x2b3c27189190962) (w 0x1bec52e8a5f0f1a 0x10cc25785690b1a 0x268c0418a2b1382 0x27042528ac514c2)) (q (w 0xcbe2198a2b09c6 0x154e21985291381 0x154c21c8af913a5 0x2984271832f122e) (w 0x10cc2528569158a 0x1f7a197c9c11456 0xc7c56444338b92 0x17fe50783728aa7))) (q (q (w 0x6da37ac8951601 0x2a0c21f46fb81ca 0x1aee35d843e8f1b 0xef23d7c6030d19) (w 0x2cf41b847df8962 0xc5249cc29110e7 0x6cc13d495383de 0x18c6574969836a)) (q (w 0x270621f843d0766 0x7d22ffc31f0bfd 0x274e2d985bd041a 0x22aa505caaf06a9) (w 0x132c5804a0f999e 0x245c23c88069433 0x16f2515c2850506 0xecc4e94a5d8766)))))) (q (q (q (q (q (w 0x82416a831094bf 0x298661b81f7038e 0x2a52541c89509d5 0x16020eac1db03aa) (w 0x18e22c0caeb0abe 0xa1c3fe4aaf8b16 0x2b1e537892a958b 0x1b7e1ba86df0749)) (q (w 0x18f2566c4150919 0x2874130463d8f72 0x2c2615b82fe959f 0x16742cf8c53123d) (w 0x2bb435d8b3a967b 0x138c4d146bb8766 0xfcc21e4b698996 0xdec2ca8a9496ef))) (q (q (w 0x1bc637883ee97ef 0x30da63dc3e10bed 0x16f2667ca610056 0x19ca66bc02b005a) (w 0xa0c1b84cdb8ca6 0x3386221861899bb 0x2b5a63ac44318e9 0xf4c21f4ad7875e)) (q (w 0x16d2671c4711766 0xabc1a84ce58ba2 0x33b620783fa99d7 0x32677c3d3077d) (w 0x17ec3464cf184ae 0x33d61e883be99e7 0x188a67bc58b0c75 0x22c4004cf98bb6)))) (q (q (q (w 0x29141d34cfb8132 0x33fe1ce842e99fb 0x25f2680c6f704cd 0x5544214d038132) (w 0x5544274d059176 0x151c2bd4d079192 0x342e228842c9a13 0x1a52686c2850c2d)) (q (w 0x1a843774ad995b2 0x243ab46ef8456 0x217a687c927001a 0x3446462800d0012) (w 0x240da81b304e5 0x1645f94d13801a 0x34425f9c27704e6 0x1a0c1694d11801e))) (q (q (w 0x3c6894d1586c6 0x345e20b8a8c9a27 0xeea68cc6250c56 0x8241394d1b9326) (w 0x118c4764d1d841e 0x7b413d4d1f88a6 0x348e1ed85e49a43 0x742692c4810c55)) (q (w 0x10aa693c6a50f16 0xf9c2164d2987ce 0x34b625983bc9a57 0x314a697c1ed062d) (w 0xd7418b4d318cfa 0x14d42a388469a67 0x34de32988ee9a6b 0x2a0a69cc6531219))))) (q (q (q (q (w 0x39468a4a838d06 0x162c4584d3b86c6 0x29de69a8a769a7b 0x34d666b81f104f1) (w 0x34fe341858d0b69 0x350623e84830725 0x350e014802f04f1 0x351633f83db1711)) (q (w 0xe342454d478cd2 0x3526134830e8917 0x8e26a5c4510af9 0x71468e827900b6) (w 0x185a68ec20f0412 0x353e1428d4d8b82 0x302e16c80d11815 0x35461c484810bd1))) (q (q (w 0x1d3a6a9c5d10c49 0x9da3a7c56d07ce 0xcbc4c44d558106 0x2b542f94d578aee) (w 0x356e1128d599682 0xe4a6aec3e70a45 0x9f44af4d5f890a 0x29c05486fa92bf)) (q (w 0x358613c830f062a 0x179a4d3c5fb134d 0x19f410b8d6387b6 0x78c0dd82be9acb) (w 0x35435086e90e0e 0x98c1a883550036 0x1c8c4b7871504c2 0xd520ddc22506da)))) (q (q (q (w 0x25bc38a8263008e 0x8941b681bb0e46 0x359e11285f28377 0x12da6b4c5d90b69) (w 0x10f26b5c3bb000e 0x1faa6b6c477014a 0x179a4cac58b132a 0x94c5354d6f87b2)) (q (w 0x3b416a4d71839a 0x9ea322c2e50c8a 0x187c2f14d738616 0xb94187461f87b2) (w 0x35de02d82729aeb 0xc5418780e505a9 0x270605389c081cb 0x2cb26bbcd7704f1))) (q (q (w 0x121c67d4d79870e 0xd641874d7b88ea 0x1ef431f4d7d81ca 0x9e23dec497188e) (w 0x10fa6bfc213041a 0x338a30fccef0c3e 0xfec4a24ce3870e 0x177468c4d81870e)) (q (w 0xe2c1c8850e9b07 0x22cc22888a49b0b 0x1fe02b807e9b0f 0x2bc26c4c0991149) (w 0xe342874d8b89e6 0x135c5234d8d870e 0x13962728bd09b1f 0x2e22305c5a10c15)))))))) (q (q (q (q (q (q (q (w 0x29462f4b898b3e 0x2e362b78b8c97a3 0x21f262fc3651975 0x11c467c487d801e) (w 0x311e2b58c4688e3 0x1f9a65dc12f1a5d 0x15bc60347e78ada 0x2e9e2ba8ba6980f)) (q (w 0x26fa598c56d1661 0x15cc61e49bf8ade 0x31c62b98c70987b 0x2fda67cc56912ed) (w 0xe343e54bf78362 0x1efe2cd87be8f97 0x1bba4e0c0051381 0x29bc6a246ef835a))) (q (q (w 0x35160e28d829a5f 0x2eaa59ac1cd1669 0x15d45d64bab870e 0x1d8e2b58762975b) (w 0x2ca20eac1ab03a9 0x15cc5dc4b298b2e 0x1f562ba87d49773 0x4d609a8007026d)) (q (w 0x342a09bc56b1935 0x1a145414c9b8ace 0x342e2b38d4a9507 0x2c8a674c1cd19d1) (w 0x15ac5184b238ada 0x187e569861e9463 0x352e34e86b70135 0x2fc2688c8c51a21)))) (q (q (q (w 0x7b461b4bf18052 0x364614e8d249b07 0x33026c9c58b0b55 0x77a6cac0330b62) (w 0x114c42141df8046 0x92411c4d978fe6 0x2a326ccc2731aee 0x16fc68c4d9b870e)) (q (w 0x167c2d086249b3b 0x368621a85bc9b3f 0x368e0f781e514d5 0x34ba6cdcd9b0bc9) (w 0x36041df4da583de 0x36a66d283149b4f 0x179a5f9c05f17e5 0x17326d5c5b51326))) (q (q (w 0x29dc51845cd9852 0x30a6177867e9463 0x36b6403845511c9 0x36be33f82e50621) (w 0x36c649785c1126d 0x1de26d9c00f12d1 0x24ac004800d001e 0x346e68d85bc9b6b)) (q (w 0x24644818c4711e9 0x36e632988fe9b6f 0x2eca6ddc3e70bed 0x2b26dec623083a) (w 0x36fe13c8d770052 0x370660389f90d1d 0xc426e1c3df0081 0x125c31c4dc58256))))) (q (q (q (q (w 0x37262ac8afe9b8f 0x372e4958653124d 0x3c3bc86531a1d 0x37366e58009001a) (w 0x24006800f0371 0xb0c43e4dcf8b3a 0x374e00781b29ba3 0xbca6eac6531265)) (q (w 0x194c45b41038206 0x37660888c469baf 0x31f62f183d918f9 0x19ca6edc58518ad) (w 0x5443514ddd8b82 0x434351415182a6 0x378614e82769bbf 0x378e1b282c306c5))) (q (q (w 0xc426f2c0310629 0x379e16689eb005e 0xbc0f48dd10621 0x37ae09c83489bd3) (w 0xc526f6cc630e75 0x18a26f7c02b0052 0x13fc2408df18c0e 0x5ac6f14df3960a)) (q (w 0xd8c07183109bc7 0x366c68c4df58596 0x37de09683109b37 0x1a326fcc1ef061d) (w 0x17ec32985c10866 0x37ee15b83008867 0x37f619a83391b9d 0x15bc4128d8b104d)))) (q (q (q (w 0x37fe197882d0ae6 0x208a700c56f104d 0x3c40c4e038aea 0x20b4004882d001a) (w 0x381e0f283149c0b 0x6d24d7c08d135d 0x2292704c00f0012 0xc3a705c8eb03b2)) (q (w 0x5544234e0d858a 0x38460ca89bf1c1f 0x242261ac5d11869 0xf9c4814e138b16) (w 0x58c7074e1591ca 0x1e1e1f387869c1f 0x385e08e810f1049 0x27ea70cc2251141))) (q (q (w 0x386e006800f0012 0x22f270ec157107d 0x229a70fc81f0222 0x388670b881d0222) (w 0x42695cd2b1149 0x244c70d4e23801a 0x3c00487469c37 0x343a712c91f001a)) (q (w 0x2b3c34a4d0f801e 0x389e23c862a959f 0xbaa714c11d0605 0xa141b84e2b89a6) (w 0x38be18f836e9c5b 0x166c0fe82dd0379 0x38ce04c88e49c63 0x163a71ac76d180d)))))) (q (q (q (q (q (w 0x1d9c6db4e3789a6 0x198438487c09b6f 0x33c215fc2db057e 0xa92678c05b00a6) (w 0x38e606180bf0422 0x37025e7c321179d 0x72c5854dc18a7a 0x1fb63f685229617)) (q (w 0x38ee12a824f0185 0x38f60b1808b0329 0x23844df80831289 0x1c741f083e70d56) (w 0x25fa71fc3550fda 0x14fc39c4e41865e 0x39166f789de9c87 0x1f02123c2470471))) (q (q (w 0x14fc39d4e4798c6 0x391c3304e498a86 0x150c7214e4785ba 0x392e09383149c87) (w 0x349a726c62f01c9 0x197e34686530cbe 0x19c25c2c1f11709 0x35fc6d54d27878e)) (q (w 0x28c53f4e4f8b6a 0x31ee10e8c7a9ca3 0x17045bc81df0b55 0x77e34f894b0dca) (w 0x17ca729c09d14cd 0x14d42be4e558f4a 0x396605382769caf 0x9e25bacb750e49)))) (q (q (q (w 0x262272dc0a903da 0x2e745a986a51c92 0x25fc391897f0ef6 0x27c1fb843c9cbb) (w 0x39860af86969cbf 0x18a2731c5d10cfd 0x2c1428285e308f6 0x15a45ed4e658cfe)) (q (w 0x35a60f38d688ad3 0x2a763488a9d06e1 0x399e6a982491a31 0x18a26acc5fb1ab1) (w 0x39ae4018e69890e 0x39b614d829710d5 0x25fc6fd818d06a5 0x23fc15b870b0e2a))) (q (q (w 0x1d6c24f418d951e 0x18ec31f86dd0cb2 0x1ee4111815b02c6 0x39be5a08ad90e2e) (w 0x229a738cca111fd 0x6c4be418d831a 0x56c5fb8119060a 0x39bc38882290446)) (q (w 0xcbc34a8ad90e2e 0x39ce15b886911ee 0x2f6c38b82f91689 0x1a044798a4702c6) (w 0x14247394e75914e 0xc7418d831f104a 0x39d447f818d143e 0xc120c6c8bd114e))))) (q (q (q (q (w 0x17b42914e7383a6 0x13fc2404e758d22 0xd5404189f29cef 0x20c13c49f3832a) (w 0x39ee2348baa9cf3 0x27ca73ece430379 0x9c273fc6d70d5a 0x118c72b4e8183a6)) (q (w 0x3a0e08c86969caf 0x1a5a742c21d04e9 0x3a1e0ad815f012e 0x27ca744c4691659) (w 0x15a2745c94d0e2a 0x115c6f64e8d8632 0x3a4673f86949d1f 0x293a660c02b1981))) (q (q (w 0x3a5613e8e93865e 0x30ba692c5db1a49 0x39043914e9789fe 0x161c2808d409c83) (w 0x3a6e15b87169d33 0x2b364a28acd0879 0x398c68c84d31669 0x2cd647d88fd1472)) (q (w 0x2a9a74ec285149d 0xf142e74aa78bf2 0xe4a74fc5ab0b5e 0x3a863148a710836) (w 0x389a751cb91185e 0x3982752c8fd1472 0x3a9e34f8e6182b6 0x1f5c34685f9183d)))) (q (q (q (w 0xd4438c871512c6 0x2c0c47e471988ea 0x3a0a581c5f90bf6 0x89456c4c1f822a) (w 0x3aa62ac8b049d07 0x2443504eab8b0e 0x121c5e94ead812a 0x3a862688ea097a7)) (q (w 0x23d2757c4750c55 0x1a044794eb18ad2 0xcbc4c485351d67 0x349c4c54eb591ea) (w 0x1a3412086a51c92 0x25fc52787c50fae 0x21a447b88d11856 0x23fc48088f5065e))) (q (q (w 0xcac1938eb51b72 0xd52758c9011d62 0x1c544f78a251cea 0x2e1a75ac7230e4a) (w 0x39d45c6857d1c7e 0x1dc43c287e103de 0xc6413e8e7f1ac2 0x58c75a836f06e2)) (q (w 0xcbc34088f30a6a 0x2e1e0c688f5117a 0x38fe0b185351d69 0x39fc3b883e71719) (w 0x9f475bc8bd02c6 0xcbc29a8e3f06e2 0x2e1c47088f5117a 0x2241494b879d66))))))) (q (q (q (q (q (q (w 0x6f436d86a10e02 0x1c063488bcb0c06 0xf843eb89ef1719 0x176c2fc8b6f0d22) (w 0x200c23c8e270c52 0x1df41b88cdd04fa 0x23d419785351c7e 0x223c75888bd1d66)) (q (w 0x3a7447e4e3f970e 0x2e1c447832f1c7e 0x130c06c82be9c7f 0x28941a985210d1e) (w 0x26fc36789f5145e 0x30fa75cc53502c6 0x30fe314862b0c0e 0x30fc6afc47f1abd))) (q (q (w 0x19fc553862c9d77 0x26475c8eb2954f 0x2e1c4478e3f11c2 0x22f447a832f05ea) (w 0x18bc0c68eb10cde 0x38fe1128350970f 0xd541a880d518e5 0xf14721879a98e7)) (q (w 0x162c4ca85ab1d3e 0x35dc7068e449d67 0x3acc0e9827901ca 0x2cd43f487911312) (w 0xdbc1b883190402 0x23dc4688e951c82 0x3ac433788f5065e 0x6344478b8711fe)))) (q (q (q (w 0xc645ed4e418c1a 0x350c37d4e45865e 0x7bc4a9830f1aee 0x1a3432d8e6e9d2b) (w 0x3a443eb8e6f869a 0x23ec2c5897f1ab2 0x21a447b8e8d1d2a 0x23fc45e88f5065e)) (q (w 0x17ec5c3818d111e 0x23f4749828f04fa 0xab45b94b879c82 0x351459a85a51d06) (w 0x23f47228e9304fa 0x9640c68eb1065e 0xcbc74e8b87117a 0xb946a34b87970e))) (q (q (w 0x26e41a94e419a5e 0x1c8c4a6871512b2 0x18fa722c16306e2 0x8e41394e8d8b16) (w 0x85c5be4e939aee 0x3ac60e985ac96fb 0x31ca759cc7306dd 0x6ec391832b0e2a)) (q (w 0x17da0ddc22506e2 0x3ae62c58b4115aa 0x1a9475ec79d1d3d 0x23cc0b189f29d7f) (w 0x2e3a4f9c8bd0d02 0x130447081bd1652 0x309c31c8b030c06 0x36e4615858b0d1a))))) (q (q (q (q (w 0xdbc19589f311fe 0x2b543dc8791173a 0x1c8c3eb86ab13ea 0x25dc5a087e904fa) (w 0x234447d8a4f12fe 0x24045c3886911ee 0x9f418c8e9493e7 0x218c5c7c37106de)) (q (w 0x32324f9c18d13e6 0x1a045008475191e 0x2ca43384a0191f2 0x13041598c270c06) (w 0x2abc67b8abb0d1a 0x29ec3db8a2512c6 0x162c39187250e4e 0x23e473d8b2c991b))) (q (q (w 0xcb44128a471412 0x23fc6dc8c8d06de 0x2e1c43488d11402 0x23ec4f98901117a) (w 0x1f5c14581de991f 0x1a345ce837117ae 0x23fc6dc858b191a 0x23f42fd8a470d02)) (q (w 0x23dc46888fb191e 0x240445e82f510d2 0x77e44789f3031a 0x36e42c68b9f13b9) (w 0x1c9c4b18a470d02 0x223c4f981df171e 0x31ca0efc901031a 0x17e43468653044a)))) (q (q (q (w 0x23f440184870c52 0xa0c140827f06de 0x1f5c356827d050a 0x25fc34a8a4f0e46) (w 0x2e1c0c682f511ee 0x23ca4f9c901117a 0x2f5e45e868102c6 0x6ec13e82831cd5)) (q (w 0x23dc46885f90c06 0x2e1c0c682f510d2 0x197c6b341bb917a 0xa0413f87a50fae) (w 0xd54559871b0e2a 0x6ee0dd8bd7044a 0x353a32fc9f303bd 0xa142fd83710d52))) (q (q (w 0x2e1c47d8a0111fa 0x1aa632f81df1202 0x18bc43488f70375 0x2f5c55941bb917a) (w 0x16940dd88fd050a 0x240445e82250d52 0x68475141bb83be 0xcb424388250d53)) (q (w 0xdbc47e827d1006 0x3234219837119ba 0x21a447c88d10b16 0x27c55188028867) (w 0x277c1fb843d0106 0xc4441281f30246 0xc6419682ad061e 0x2e1c23a8e710e32)))))) (q (q (q (q (q (w 0x1a1c504818d117a 0x36e421988fb044a 0x77c32f81bb11fe 0x10ce45e8b871202) (w 0xa142fd8b7506e1 0x6ec6dc843311fa 0x26fa0ddc90103be 0x67c75541df8132)) (q (w 0x200c470843388ee 0x58c0ca8e3d0132 0x17ec47e465f91f2 0xafc19a868d1cda) (w 0xd4c13e80d11c8a 0x3a2c512853912b2 0x1c9475a894d0e2a 0x63433782f50e46))) (q (q (w 0x2dba15fc8bd02c6 0x2c14282883b0822 0x1a340f286511cca 0x1c6647c8b031ac2) (w 0xd4c11182d91961 0x34c4b2471b86aa 0x26fc4ac8093012e 0x14e438d871d0d56)) (q (w 0x23841f38eb70a4a 0x39fc3eb87710e32 0x9f418c82011d16 0xafc1b8836f171e) (w 0x21a447b88d102c6 0x6ec45e8b8705ea 0x23cc343862f031a 0x18a429e871e857f)))) (q (q (q (w 0x200c32f8487108a 0xa0c35587d711fa 0x1c7438a827d050a 0x8940b183551566) (w 0x22f447982bf111e 0x2e8a15fc1bb170e 0x18a45538d990b7e 0x2341cc842e8cbf)) (q (w 0x12fc4018c270ee6 0x110c24084870e02 0x23dc468860d0cbe 0x2e1c2bb886911f2) (w 0x80418c827d0376 0x25dc3a8837106de 0x1fa43c88b4115aa 0x6344478b8f11f6))) (q (q (w 0x17ec7378d588cbf 0x1c64470865f11fa 0x23ec2c5897f0fae 0x2e3c13e83190402) (w 0x554431837106de 0x21a447b815b02be 0x14540dd88bd170e 0xafc447868111fe)) (q (w 0x9f4748465f831a 0x197c4bf872306e2 0x356a32fc88f117a 0x2cd4314858b0bf2) (w 0x200c18c88fd090e 0x33741b7827d050a 0x2e1c47f886306e2 0x197c34081bb117a))))) (q (q (q (q (w 0x39ec58242bf857e 0x3a52380c8f90cbf 0x17ec30b827d1aca 0x27742df8a390ba2) (w 0x1ca453a87010b4a 0x634340858d170e 0x1c645c787008e33 0xafc5c38a09148e)) (q (w 0x200a38cc18d0376 0x2a8c13e82851d4a 0x1c040c785a51386 0x1c8c4b7871506aa) (w 0x63e5048225148e 0x37cc2d28e7b1519 0x23f42438ea50c52 0x337413e82851006))) (q (q (w 0x23e4504818f06e2 0xafc38c888f148e 0x63e5c388bd0376 0x3920ddcead1939) (w 0x11f458242bf83ca 0x1c660d08e988e03 0x1c6e1128a0b1385 0x20f238fc65310a1)) (q (w 0x125c55448638642 0x22f65d482c0911f 0x328a4b2c535121d 0x16ea4efc36506ce) (w 0x2f9449a49f3872a 0x1a7436381649403 0x65c4db82668d3b 0xdd41bc84e08d8f)))) (q (q (q (w 0x97c13c83a6936f 0x282e13e808303a6 0x22f60d780d51179 0xc7451cc28d06e5) (w 0x4745a3866a9547 0x2c0e29a868e954f 0x1a7259ac31b0d3d 0x354a5a3c093012e)) (q (w 0x15925bac2530496 0x9ea2b2c3970896 0x1c347394b878152 0x17444594b8f8da2) (w 0x11444074ba39162 0xbca5d4cd1f1002 0x17642dd4bd78286 0x25fc391834697cb))) (q (q (w 0x323622988e2868f 0x15fe2bd857f0a6a 0x18aa5aec53516b9 0x323e23c85dd0542) (w 0x32c6116829504ed 0x226e558889b1039 0x1a724f9c1d313e5 0x2640cb4d1f90da)) (q (w 0x9e26f9c1111ab7 0x382271ec29903ca 0x76450d4e09801a 0x399629b89889437) (w 0x39ae14f82a110f9 0x2d143b3851909b9 0x343a736c9771312 0x23c3794d0f924e)))))))))) (q (q (q (q (w 0xc843fd408f8506 0x18c5264e6f9026 0x2dc61428b70949b 0x342a738c1b3061d) (w 0x20125b8cb710abe 0x55c4854e738a6a 0x114c3f14e7b909e 0x15142a0873a9cff)) (q (w 0x151636b8cc88a83 0x3a2e47181591085 0x1e82748c1eb01c9 0x9744df4e998786) (w 0x25dc5278b5b0d56 0x165c3384ea382c6 0x81c3124ea58b36 0x74c18c83149d57))) (q (q (w 0x22a275ac26506e6 0x1cc275bc8f3023a 0x1aac6644ec182ba 0x28bc20085229d87) (w 0x3b162998b41172e 0x388e004800f1c45 0x5d6002800702e9 0x532763c1631141)) (q (w 0x5a44334ec981fe 0x6dc7384ecb82da 0x1cd43aa84669ce3 0x2d865b0890e9d9b) (w 0x1efa090c6bf0241 0xa145e746bf878e 0x305c37281e28f7f 0x148c58a85209d9f)))) (q (q (q (w 0x3b461ce85ae962b 0x23b2769c0490d41 0x218c4294ed58bf6 0x229419088f090c7) (w 0x328c1908db49daf 0x2400787749947 0x3c3ae4ed9801a 0x264276dc00d0012)) (q (w 0x3b76482886d11a6 0x21ec49088db1321 0x18941298d189323 0xda412881809dbf) (w 0x142c03680bc84a3 0x124c39840bd8282 0x5841f685248283 0x3b861218e0887db))) (q (q (w 0x1dc2771c1d91b25 0x55c5d645458a8a 0x554540477187ce 0x2322540c8cd10a6) (w 0x15145984bad844a 0x3b9604c88ba8a8b 0x2002562cac51191 0x39b2773c8ed050e)) (w 0x244374e6d8222 0x3b6a774c00f001a 0xe744964edb9246 0x3ba64838ee89dd7)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(18,109962371203209),(19,109412682498185),(31,92368641532038),(63,918845935957803149),(68,100949106390483070995275783),(71,43433863757841),(94,5050884545165819779249256161984651),(110,544757697290793403921059741836),(114,8929061902373466046630),(129,4949432886693967323635782427803794),(144,118477903405421912725274630),(154,117659959230615),(155,1540294300586926150),(160,156546505898354161178027518096747805097990),(168,15089733908563463725062),(186,119859250946183),(198,117660227911766),(199,14362820694),(212,80273610948643),(217,91819019944070),(218,94018043199622),(219,98416089710726),(220,124804368777350),(221,247607957051781782249547120655),(222,14905419600110310195234),(223,92918531571846),(224,95117554827398),(225,99515601338502),(232,194621209362531),(234,2089335797133173826439968242941962),(239,1288079526509109295),(240,10847144907794660253702),(241,10847144912192706764806),(250,819750800968704134),(251,1035923583082487942),(252,1035927981128999046),(255,7302553858654636807934968194465862),(261,1884387),(277,10994520702001000833034),(282,102266259734699),(283,95669055742090),(284,102266125508746),(290,103915594293390),(291,102266058154122),(296,544750745893543643508466991252),(339,131953275027600),(340,8080610766820489085070),(346,16616688732438838669006218255830958086),(350,11289668611578937106450),(351,73146875104243433854066857),(352,11289920815357093109778),(360,1089973376620331187),(361,1089971177462849682),(362,1089973376486105234),(373,136355885252793),(407,1835103),(408,614054529363309102598229131288),(418,136351858475160),(419,51680804986897),(450,14794739153262386675778),(466,12027664488512367419398),(467,11677712430),(468,12027736550504451858438),(472,1121523315976626377),(478,8486470663288824971398),(486,15532626928410053623816),(490,1121528813870252208),(497,2028466291749552967052931537059858),(500,157783878352922),(502,1558297154224275467),(503,12175256455500821782538),(537,9187505493131348123793),(562,2028478670243140771177216585777168),(568,1121528814205788361),(569,1026937277300465809),(576,1085492869623087313),(581,8265100726655300206736),(588,16617053857906804222975521130776256530),(591,12470404365078758055954),(592,12470512451469814947858),(593,12470512453668838203410),(626,14631461015),(637,125358755643545),(645,136904500150425),(654,1094498417932353582),(672,123314123386407213708361757),(674,50033080901646),(681,30239925411862),(683,1026944424931295389),(686,123160135155868),(687,3023201),(688,3468240117676453863438),(690,436896997912944662),(692,794680),(700,12322848430735546228806),(703,12987489725866499096593),(704,508960090381484080),(710,1982691),(711,136355885498580),(712,136355079839911),(740,128452537784660949444870191),(741,13282160193960348811304),(742,2434149150677748454006948261855266),(743,13282196226605859799080),(751,1117024664621465800),(752,1117024664621465768),(753,1080992019110232232),(754,1117020816129196200),(755,1117024664621220008),(756,132506654998729),(767,247724370334785558),(770,18777556470722132692758859949181042722),(772,16108069036),(773,15906611372),(783,576949579437753854169768378502),(798,1878064824006098994),(801,134702658117778),(802,134704335896755),(815,75264118800228997316395215),(816,13724918087124272185396),(820,16443654324),(821,157236001693722),(822,132506722082992),(841,1085497266528002104),(842,3539038),(843,14351864145614343323654),(844,8486466158039661658246),(845,14499438098204019736582),(846,1825580289944514897476308764278790),(847,14315123789751604543522),(848,14942159955973048975366),(849,15089733908562725388294),(850,15089887040847405711394),(851,3468397756856142086158),(852,72846193360503296511647889),(853,3514655),(854,3547451),(855,227056399499306),(857,2269453),(858,3186959),(861,8523422700980246069390),(863,2434178864865653283477311055216692),(865,3514649),(866,3547417),(867,3468199578132176617486),(868,3318043),(870,851277648030400656),(874,1117015865104793657),(875,3547423),(876,14499591230488700059682),(877,14647165183078376472610),(878,14794739135668052885538),(879,247614002861602096447494873094),(880,3187043),(881,9187564041576107335884),(882,3186983),(885,3186987),(887,163425616307353245215308726278),(888,1825610005947136739023415943446534),(889,26391433527310),(890,73148055835488931839885447),(891,2482270),(893,98416425255046),(895,2271877479334687806636249575604240),(896,1121521666642026641),(897,3186995),(900,3350835),(901,3383607),(902,3449143),(904,3547447),(905,9187564043226314367183),(906,3383611),(907,51681006338074),(908,1026944424863801489),(909,265738769448255502),(911,1089956879851757596),(912,80273610948675),(918,3547457),(919,3187015),(920,2028448957264014187361744988487686),(921,3219787),(922,14647165200672710262850),(923,3285329),(924,14942313105852063088706),(925,15052993570294320398402),(926,3318099),(929,3318109),(930,3187019),(931,1035908187906162790),(932,12212194965348715659298),(934,12175256455500821782571),(935,50033148420110),(936,3514703),(939,1089951383434608754),(940,3187027),(942,1080944184179867760),(944,3383639),(945,27808651550416138681237526),(946,3449175),(947,3514711),(949,2842945),(950,2842911),(951,3514715),(952,508956790973767697),(953,2028478672963555933725056765018140),(954,702641815480746012),(956,1116972981198831736),(958,9187564043217656332380),(960,13577312604388663763017),(961,4169401060405050687502),(963,414381198799233046),(964,127558852821063),(966,8043712772873949134986),(968,3449191),(969,3481959),(975,936862532081139847),(976,846853145309238580850876645446),(978,3481963),(980,64685206127272410331078795),(983,25502318637),(984,423381800648753166),(985,819734300642893839),(986,133056410730662),(987,3383667),(988,3416435),(989,3449203),(990,34760233299147434435690518),(991,544997683627483183),(993,5839044663),(996,113812742193233),(997,1013423729370775712),(1001,114363102478407),(1002,3357699279667998572614),(1004,9187564043226448634064),(1005,7248511024),(1007,69521315270132641979064454),(1009,6510305360),(1010,2974017),(1011,12322888962033217830991),(1012,3440734),(1013,3473502),(1014,28413151371721600143802394),(1015,114363101438023),(1019,202317723664464),(1020,8892357587952868188320),(1036,684627416971264024),(1037,1121528813870399686),(1052,1035943925054292115),(1053,1121521666642026703),(1066,1121529363692978356),(1067,824241204979908742),(1069,819735405792378934),(1071,837749804301860922),(1073,1116992773615460380),(1075,927821796849270862),(1077,963869287847886934),(1079,981864992377716826),(1081,7583957040),(1084,1085489020191482032),(1086,1026919683100868776),(1088,74962293182703809416749256),(1090,74962293182703809416757448),(1092,1040455772629557383),(1094,53332622639133),(1095,13651135613328006242354),(1096,995415928132460742),(1097,1044962121035997319),(1098,133055538421906),(1099,53332622573597),(1100,1040449725315375251),(1101,136351656902713),(1118,282270278373146871828672757766),(1180,7583957009),(1181,95667176218673),(1182,12322934001327489499206),(1183,196819561537603),(1184,196819561537571),(1185,15302631633),(1186,113813011112078),(1187,1612398074985767010),(1188,1360113478899417105),(1189,3383655),(1190,3383583),(1191,2629919),(1192,176477924704278),(1193,1040432681274695830),(1194,1396163716999209010),(1195,2351152),(1196,157236270161942),(1197,86447346669393527331102742),(1198,932357836364963985),(1199,29059588152),(1200,19260702768),(1201,3449209),(1202,1117012562409168989),(1203,3088753),(1204,788210208669253766),(1205,1008908577555570715),(1206,4464634514182557057038),(1207,3383599),(1208,23623114832),(1209,1693419988130340967),(1210,2892063),(1211,3506270),(1212,2842718),(1213,65894168840374084862853258),(1214,6308413454),(1215,3383390),(1216,66527433572408),(1217,3088695),(1218,209469381222516),(1219,423370803921633306),(1220,6510329948),(1221,6510329936),(1222,4464580496828504932390),(1223,4464634545523806453830),(1224,594245071879327059109264850984),(1225,127008761258150),(1226,517970588305244198),(1227,1697913690944749606),(1228,8486326530506415587462),(1229,544999334170386526),(1230,100615380738099),(1231,74962256293719262832951494),(1232,125358554357963),(1233,1026937277166174350),(1234,544997684231471152),(1235,62129387061328),(1236,4464621029226762076208),(1237,119860392173706),(1238,1094475876802961555),(1239,423388398053974033),(1240,11142297321521979711530),(1241,175929444204591),(1242,4464535452035131523097),(1243,1540282755446235158),(1244,101167351095319),(1245,108205613165563492789141574),(1246,1585329197751713809),(1247,157236270161934),(1248,7933036814229268979851),(1249,1360119526280519694),(1250,226505905651792),(1251,8043712770668483002454),(1252,1013423728900579470),(1253,282280554095039643588122443794),(1254,1396182408629731366),(1255,837765749099577482),(1256,936862535705477259),(1257,8523413684433464967302),(1258,166582320054286),(1259,1288082823433101326),(1260,2629947),(1261,18777373906753686220848848909191364623),(1262,1044962122311065775),(1263,6973711533059362496566),(1264,36574286196933771651768400),(1265,55314591967526261657600136),(1266,3514721),(1267,2892097),(1268,3481935),(1269,1094477526137757862),(1270,707150362641645626),(1271,3383643),(1272,436899747497394202),(1273,127558851551271),(1274,3416379),(1275,2580767),(1276,3121499),(1277,1008886590141939808),(1278,8412728729038447321295),(1279,1040449725382910154),(1280,9150521906047507890285),(1281,3481903),(1282,26391433494542),(1283,1026944424327389391),(1284,14362984543),(1285,51680335159311),(1286,2629943),(1287,1008924526245576761),(1288,2810167),(1289,2810143),(1290,423386198426705946),(1291,2547999),(1292,968391031765778567),(1293,3800452647788931833870),(1294,3547439),(1295,1117010367546572857),(1296,1040432131183337622),(1297,794715),(1298,3416445),(1299,1121496924475826326),(1300,14315123807345938333762),(1301,8265082711149895884847),(1302,2892111),(1303,3416411),(1304,554663029812921475432974958618),(1305,170975803129870),(1306,238046012424206),(1307,2744607),(1308,175925618876433),(1309,1013422079767593006),(1310,7674777888649368436870),(1311,15369683039),(1312,1094492920239800467),(1313,8412683685340961161351),(1314,113261375381550),(1315,14631485535),(1316,1044962120432017583),(1317,1040432130981970062),(1318,130305953980587),(1319,770096),(1320,8892344067255361183910),(1321,136354072559711),(1322,13208413754460270542886),(1323,136353267253343),(1324,136353804124255),(1325,423369154519810062),(1326,1040455773166624934),(1327,69823804979453883109982342),(1328,599232499111764944048062873734),(1329,66196252509633430609363084),(1330,1008926173768187931),(1331,842269899086741643),(1332,932347939015483531),(1333,74962293209726508034556072),(1334,1035930179346415643),(1335,16711983288),(1336,16174882992),(1337,8855446075509857976462),(1338,3481969),(1339,123159933321309),(1340,1080987070167130256),(1341,3383659),(1342,544998784414572618),(1343,1040445877024571527),(1344,11585672273262237646895),(1345,968382784086392978),(1346,981898531508961418),(1347,3121208),(1348,7785381944),(1349,544997684231782456),(1350,15906472108),(1351,3375160),(1352,32439351525402),(1353,1094477526070509718),(1354,2028404384168011861222355525255174),(1355,247607957051772772851671777286),(1356,1693419988063002680),(1357,3088755),(1358,1711543796436172892),(1359,1360119526213337102),(1360,199025228611682),(1361,175925551767569),(1362,34760417658484186140762138),(1363,391843957598208026),(1364,1666398390298755122),(1365,69823804902845401987997718),(1366,1558298803491651610),(1367,1666395641519857746),(1368,136349642858551),(1369,32438814588954),(1370,1116994973847191595),(1371,1085492868750647503),(1372,1414193508872806426),(1373,208915330392156),(1374,1693419988129865753),(1375,13208332681418425950255),(1376,175929981067312),(1377,1693419987928932408),(1378,8855274904080005603375),(1379,15369437304),(1380,30790016974870),(1381,4464359791306752598030),(1382,72543814313632103021019278),(1383,423364756406353958),(1384,486442639785541658),(1385,96218677321870),(1386,3416427),(1387,1085481323139809415),(1388,51681006338090),(1389,132506722107441),(1390,113652309244507547402813512),(1391,886437913989574825051809439842),(1392,131953073455153),(1393,131951059410991),(1394,25502294108),(1395,68917073721256414755258518),(1396,936862535235461255),(1397,202317723467824),(1398,1040449725315760270),(1399,114363102093451),(1400,1026944424931451080),(1401,118211594215559),(1402,125359158296776),(1403,936862535503896711),(1404,1085485721589465289),(1405,1080963428250878096),(1406,74962293209726508034818248),(1407,125359426822348),(1408,968389382498336903),(1409,208914994700379),(1410,136904500322508),(1411,203967528075320),(1412,11437499272096421175334),(1413,136351858401432),(1414,1026942225236975816),(1415,233653469265962),(1416,1085491219147604166),(1417,123709823721632),(1418,470969905499491962500187657180306317983750),(1419,117661570228358),(1420,53332622934064),(1421,157236001456153),(1422,3547184),(1423,66528171769912),(1424,423388948615282714),(1425,50583642456143),(1426,1040449725516931207),(1427,3468240117676453838862),(1428,2454431560583041301546289728946210),(1429,199019188731978),(1430,125359426732185),(1431,13873392827815452155929),(1432,190221619159069),(1433,1085495068847743184),(1434,117269494108169190139822114),(1435,53331682869270),(1436,1288081174434127894),(1437,1040449725517127830),(1438,125908511481958),(1439,7674777888649368625296),(1440,3407966),(1441,118211594076231),(1442,6308446230),(1443,1825612478804273427330400673480719),(1444,51682348285969),(1445,208913383694381),(1446,13577312604388730871887),(1447,61057026490673648194666635),(1448,1085494518957400233),(1449,1585320401457242185),(1450,3547192),(1451,51683153895446),(1452,6510329885),(1453,51681006272538),(1454,63778184740955),(1455,63778922938460),(1456,1117012562409168990),(1457,936862535503962251),(1458,68008497545424204245057670),(1459,114363102478471),(1460,1026938926702125198),(1461,1085491219147604103),(1462,1950088878576943126),(1463,8486466158589753508040),(1464,4169450602750603288623),(1465,8486331036855090659496),(1466,1121528813870096557),(1467,936862535705018507),(1468,13208413754460270772294),(1469,950360688727310483),(1470,1040455771153162409),(1471,1121523315976364201),(1472,8560329705974331457736),(1473,127558852821031),(1474,1040455772629491847),(1475,932341341542989959),(1476,1080992019110232231),(1477,62129655382064),(1478,1558296054712582203),(1479,1292624905967648790),(1480,123709354016928),(1481,21475827737),(1482,1085497266327126161),(1483,53332622934096),(1484,15089733922307694616582),(1485,3088440),(1486,21475827765),(1487,206723823378548),(1488,1121528814205984976),(1489,9187527987483609186358),(1490,1085481871217631337),(1491,157235464585233),(1492,1080977169931051089),(1493,8486488679886492393677),(1494,1080966172666880043),(1495,8523377664984039940300),(1496,981899081869263046),(1497,132506722107596),(1498,9150666051479402201286),(1499,66499000698578623949652111),(1500,123623216985055448723996682),(1501,3547313),(1502,3984920108318981578781),(1503,16617114724944771795730637837180223498),(1504,113650834045473532595347481),(1505,152227352245898735853383168925775362174209943909848952161568415816),(1506,2621617),(1507,62129386946608),(1508,8120942617),(1509,208928684867637),(1510,74962256293719261087293511),(1511,66526762164272),(1512,932325396946477102),(1513,1085491220019650705),(1514,123708816728209),(1515,73751411801025943633666201),(1516,931024609816913641789425377302),(1517,770104),(1518,16617053857906804222980023630287929378),(1519,1288079527045734425),(1520,2842801),(1521,190781442359405),(1522,1121523314097201318),(1523,1711434386572714076),(1524,569518312424587249826945130696),(1525,1711431086494081075),(1526,132505111462089),(1527,842273746773524627),(1528,118211594018951),(1529,792729752087707787),(1530,1026942225773822109),(1531,29922832695026112912244742),(1532,132506990280785),(1533,2271889873848535090615370251567138),(1534,1292665598166114329),(1535,1666430276203339874),(1536,74962330121229603719151814),(1537,8121122841),(1538,75264524642109967228846280),(1539,190221619183645),(1540,8121114649),(1541,1378133375638200343),(1542,1666456668710273139),(1543,1630366294275317834),(1544,62476170260689030679343860028145205314),(1545,1085494518957547718),(1546,1085494518957662409),(1547,14315123789751940145186),(1548,132506990485703),(1549,21476286520),(1550,62128917299279),(1551,14351864157160289263626),(1552,2028384577127457100133599765872650),(1553,916177787583101432530488442964),(1554,522480785271013458),(1555,199018182058061),(1556,1121523863249158325),(1557,66528171769948),(1558,27649310768),(1559,8892357587952868163744),(1560,8117553798961654456474),(1561,1612416766616059942),(1562,75264524642109965081100456),(1563,8929061901822569136274),(1564,21476352048),(1565,136905574121529),(1566,1540294300318351379),(1567,75264524628591471362441389),(1568,136904500240588),(1569,1121523315976560841),(1570,1044962122311319758),(1571,1540294300586926102),(1572,14942272563556993163270),(1573,16175128777),(1574,118211594469399),(1575,53199119357155448965939336),(1576,21475270681),(1577,1044962122311327951),(1578,100067437764751),(1579,1035945575999725770),(1580,1121530463137489065),(1581,1558298803491651643),(1582,1612351895497400390),(1583,8117409665079062012051),(1584,9187564044322335940742),(1585,15089945614031377539106),(1586,846849518089057877544720253000),(1587,936862535503929483),(1588,206716307136616),(1589,118210788769875),(1590,13208413748962376736809),(1591,113643491678315715204898855),(1592,157236001693710),(1593,6368958896100904042723409526079528),(1594,113808983597131),(1595,819750800968704143),(1596,125359158288584),(1597,199025229127778),(1598,8855486620551492485288),(1599,132506722107595),(1600,9187564043225576104141),(1601,968389932321726666),(1602,136354475983053),(1603,1288079527045980215),(1604,1117020815726657748),(1605,981902930227093705),(1606,8043708210992957235217),(1607,1121528812259319953),(1608,14757656497436332810258),(1609,544759813907237043329574289551),(1610,1067467474789310662),(1611,13208332681419164295238),(1612,544997683829129272),(1613,12322934001327489499150),(1614,14905419600110645796898),(1615,515045625559591137409573855375),(1616,8121114680),(1617,9150404814659709632569),(1618,1666398390298886226),(1619,792729752825897095),(1620,1085463729074946190),(1621,1859803),(1622,932356186829086859),(1623,8486322025257252274310),(1624,842269349196734606),(1625,896312544523829383),(1626,1044962122311000233),(1627,1013430876330262673),(1628,1026944420635943057),(1629,968374537145409671),(1630,932341891634348177),(1631,544997684231471151),(1632,1049465169229701263),(1633,1040428282691272873),(1634,544755278406032920444406988938),(1635,3959808017),(1636,157236269916174),(1637,8523422699330979070151),(1638,1121519466946756632),(1639,599232499111764944048062873743),(1640,8412701701392563749003),(1641,7933036814230610911367),(1642,968388282986668167),(1643,127008760782983),(1644,74962293182703809416757451),(1645,1693419988063158328),(1646,21475221521),(1647,1085481323207401670),(1648,1657439569421631536),(1649,132505044328590),(1650,1121528813870399654),(1651,175933605888142),(1652,9150670557827942441133),(1653,1414162722278776874),(1654,121510666264714),(1655,1049465171377447046),(1656,584376614251204040031361687691),(1657,25502318705),(1658,126458200121478),(1659,1666395641519857714),(1660,3506273),(1661,113259361722383),(1662,13825851438),(1663,100949106390486919353589774),(1664,423364206314962958),(1665,51682348490774),(1666,927843788289327131),(1667,1080966175620202523),(1668,193520556818461),(1669,1585329197751697487),(1670,1657386792527921199),(1671,1089970077414260850),(1672,837768498281513018),(1673,8412526042313250930856),(1674,56826413423925238221193362),(1675,15906513068),(1676,132506721845420),(1677,8523413693231168536710),(1678,102266997956777),(1679,4421788142752551492939548494741510),(1680,824254950485901447),(1681,136355080093864),(1682,75264524628598618456662192),(1683,1693419988130078793),(1684,12322848429636101726278),(1685,827006212637382408263510179854),(1686,73450730012249808406995078),(1687,9187577558973266985127),(1688,9187519004480523329721),(1689,842273747109200022),(1690,1040455770549117063),(1691,1089984367642452046),(1692,1089990964712218714),(1693,56826413423925238221193367),(1694,1035927977571672118),(1695,127558852501670),(1696,1026944424327389329),(1697,96768768532615),(1698,136905372336297),(1699,616567288431679170616388649127),(1700,6789226075725338370219),(1701,1582191371073917348503010435743750),(1702,13577348635934797389872),(1703,13577348635934797389871),(1704,1085494519091962057),(1705,1121528814205984944),(1706,96768768688143),(1707,794716),(1708,62128984408106),(1709,1288081175776452630),(1710,12765570287955624976410),(1711,1085492868750647441),(1712,7637780809464317075622),(1713,136355549880488),(1714,16108036281),(1715,1630362445313171503),(1716,1121523315976298665),(1717,65894353330339971014918343),(1718,1013423729169260689),(1719,1117024664621293736),(1720,74962293182682366792278184),(1721,6752314571529672384654),(1722,1103483076057931942),(1723,96768768655499),(1724,125359426707609),(1725,1085491219280551951),(1726,8929075413172348158118),(1727,128104850071694),(1728,981898531710288010),(1729,73146875099735434166681735),(1730,125909115519128),(1731,8855364996965891448886),(1732,927841582420713487),(1733,1026944424931451095),(1734,123159665287320),(1735,14630510679),(1736,72846340947976033335107729),(1737,1612351895497400358),(1738,128106460790951),(1739,7600761199081552486428),(1740,1067455378080784550),(1741,74962293214230104172232872),(1742,132502963716201),(1743,16175112368),(1744,8523413690482456576143),(1745,614091105974070521880817033383),(1746,75264635363083714307678375),(1747,569518312424582741825109966982),(1748,75264635363083714307678358),(1749,9150666051479267508390),(1750,8265069165717538734161),(1751,9187523484988258820246),(1752,9150675058121249792105),(1753,564555066033151200969620537478),(1754,1116991675178483832),(1755,129666223386726832070721558),(1756,1089988765688963158),(1757,1630356947285434410),(1758,132506722107533),(1759,7600851288121161212048),(1760,63777781989405),(1761,1049431082355728518),(1762,968375087236792473),(1763,13651113095330339184727),(1764,1026944424931418269),(1765,136355684065397),(1766,9150675030637351862389),(1767,124806650757288),(1768,8412557571359201657000),(1769,68915413320611904489603206),(1770,1090003059340124272),(1771,1116992770998689846),(1772,1540294300586926105),(1773,8486515701484189466785),(1774,13872496542763753201720),(1775,123615100178949695544115210),(1776,1085463728873414798),(1777,6899906541816393212043),(1778,896317493198766215),(1779,1094477526137757831),(1780,68915671629080378624761991),(1781,1116994424494424089),(1782,2292159898610742275262896285294626),(1783,101167351849095),(1784,1085481873164337325),(1785,10551960996360894144537),(1786,6936818046012461760659),(1787,968375087236792467),(1788,1040432681274720431),(1789,11437499272096421175318),(1790,1121521114201645228),(1791,121506236194840),(1792,119856968753176),(1793,113259898986520),(1794,810742502202212376),(1795,828762948495548566),(1796,1026919682631098536),(1797,8486430115490425069607),(1798,828762948898177171),(1799,119857236893723),(1800,10552519480648845975566),(1801,1035947768780972122),(1802,1008926177123631179),(1803,117657945169943),(1804,837769589873303595),(1805,1008905284121591904),(1806,837755298705260571),(1807,963872585039691799),(1808,117659959230487),(1809,8412526040113757683728),(1810,1035926881885814886),(1811,1085495067438088337),(1812,1396163716999208998),(1813,16645005497),(1814,21475762223),(1815,21475287065),(1816,14905496164052754554914),(1817,1008919572671488015),(1818,157786026164253),(1819,16645005554),(1820,594274089419844137426158207116),(1821,8744693534779314937998),(1822,824254950418817166),(1823,172627285393455),(1824,616567288431679170616388640935),(1825,14942313113000029519938),(1826,828762942857502768),(1827,2434178864865948503441732438204450),(1828,15052993577442286829634),(1829,828762947891437703),(1830,6863017558368784269427),(1831,74962256293718159898493070),(1832,1040445877024596103),(1833,842269899086766219),(1834,233653469462570),(1835,12987016787982040129553),(1836,932341891634380939),(1837,932345739992227975),(1838,2454419179369628666713869511884834),(1839,986402681496150155),(1840,14351864159359312551942),(1841,1121530463808970936),(1842,53332622925853),(1843,9187564043776405405867),(1844,1085497267669303441),(1845,8892357563211104788625),(1846,436900847009062937),(1847,1116992772810154000),(1848,828762946549137542),(1849,981863890114289680),(1850,114860718433677727221768218),(1851,1121528813669064913),(1852,96768768655375),(1853,1080983767806246939),(1854,2028481148842970340620963707944994),(1855,53332421500945),(1856,792729753094307879),(1857,51681006338095),(1858,792729752825872427),(1859,117570950840356346630725647),(1860,1026944424126046361),(1861,8043708243427744768027),(1862,1666395090958565426),(1863,18777373921608059924081185396179214370),(1864,73148535320217816925634729),(1865,837766299459616934),(1866,1040432681274704047),(1867,9187564041576979857568),(1868,6937420966373282454330381479583817),(1869,517965638153986074),(1870,7584071727),(1871,891425031574052344718489354278),(1872,1085492869354619056),(1873,51683153895471),(1874,25233924197),(1875,2028404386283927211470834052063238),(1876,1121521666642124957),(1877,1085497268139008167),(1878,14942159963120948363279),(1879,1085495068646301872),(1880,1612380482799722566),(1881,6491148533971281228049498232930344),(1882,96725208226832052948164622),(1883,981902378725490711),(1884,517970588305276970),(1885,75264524628591469214933137),(1886,1010267275345448851108805279782),(1887,487304290122605574901487157182466651111458),(1888,16617195854582279560451134473835200518),(1889,235851351302158),(1890,436900847008981018),(1891,837769592356388891),(1892,55617266144289887205113992),(1893,8080601732130087682126),(1894,2271877489007275099306782794203152),(1895,16949685320931284633034605010952142854),(1896,13208332681419566997542),(1897,122406174399872410482499590),(1898,131955220652110),(1899,1117005969499996217),(1900,8412526040113757782044),(1901,1080962878159519856),(1902,539769061058762446553242501160),(1903,132506721951920),(1904,1026919682966642856),(1905,13208386727914703872047),(1906,927843781712404495),(1907,8855364976073895190575),(1908,981883686357368922),(1909,8855473044873370263623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c6a711c80b1c45 0x213a776c8231a0a 0x3b543484eef8a8e 0x311c50989589de3) (w 0x15ec2bf8e729de7 0x3bde0458e729deb 0x22c40281630ff9 0x144a77cc1970326)) (q (w 0x4bc0dc4efb871a 0x5b42964efd825a 0x23bc22988109dff 0x3c0e58f89329e03) (w 0x16941d98b3d1769 0x3a460e38e909e0b 0x24d2783c59f0b65 0x244cc4f039e06))) (q (q (w 0x246e94f0990fa 0xecc4d14dd3801a 0x3c362ea8d189e17 0x27fc31484111761) (w 0x2cfc52e4f0f8766 0xc42738b169e23 0x3c4e04189a2962f 0x3c5641f8157117d)) (q (w 0x3965378d4701c9 0x33da78bc03303ed 0x33ca78cc9331baa 0x24b44978cf38ca6) (w 0x3c762318aea9e37 0x3c7e59c8959108d 0x3c860f582130b69 0x3b624eac9d504c5)))) (q (q (q (w 0x151c6cb4ed99096 0x242a791c9891316 0x8646e14f2595ca 0x38c60d58e309b87) (w 0x33fa6a8c38b1aa1 0x15b46944cff8ae2 0xfb62b783ec9a53 0x2d4a6d7c3351b5d)) (q (w 0x158c72b45678ace 0x29ae6cf8a6a96a7 0x30822e6c5970b99 0xe246924c21835a) (w 0x15c62b88df29a4b 0x347a50ac5731429 0x6bc15a4d1f91a6 0x30fe0e68c3e856b))) (q (q (w 0x340a6f9c1cd1d75 0x29bc6a34d038aea 0x1ec62b687b09a8f 0x35e2720ca6f1c81) (w 0x15b46ae4d798716 0x15ae2b587bc9abb 0x37ca3decd9f1d41 0x158c5ae4df3853e)) (q (w 0x2f609f80bc8ac7 0x26ba09fc56d1629 0xe24245456d8ada 0x24d478c892c8917) (w 0x2c562fd8616935f 0x2d7649a8dd50ce9 0x38225f8c89517e1 0x44459c4e578492))))) (q (q (q (q (w 0x2e465c885109d43 0x3aee45f853d107d 0x30ba793c4cb0a59 0xe7448445018a02) (w 0x3cae26f8c471e53 0x3cb64bb86ab1c21 0x2342797c5fb1a99 0x259c4b94f31936e)) (q (w 0xb2c0db49679a9a 0x3cd60f78daa9e67 0x36c2648c0031921 0x29aa58fc981163e) (w 0x33bc3154d9b9b36 0x1a3429e871e9e6f 0x1c7e3468d390d22 0x213258fcb1f1e05))) (q (q (w 0x23ec463882f1d42 0x23045ac883e9a73 0x3cee23087389e73 0x3a4a6b8cd711b35) (w 0x34646cd8f3d841a 0x16ac01186de9e7f 0x3d063a083a48dbf 0x152632e85490d15)) (q (w 0x116e0de845b1e75 0xafa75dcebb1575 0x5541a942bf838e 0xecc23a8f109e77) (w 0x1ff40458cc89e23 0x107a7a1c8bf107e 0x74c4e74f4580e6 0x3d261658df69e8f)))) (q (q (q (w 0x26fa7a5c22d1c11 0x35da7a6cb5312ea 0xb3c6fb4f4f83ca 0x3d4e1968cbe9ea3) (w 0x31406080690349 0x3d561428260834b 0x3d5e165812d1331 0x293a7acc6851215)) (q (w 0x3d6e4c48e43193a 0x3d76534827d149d 0x35327afc12b10ad 0x18443464ded9bda) (w 0x3d864978a4f0ca6 0x131439d8c63149d 0x170449f89411336 0x115c22e8ea51ec2))) (q (q (w 0x1f143eb8791064e 0x1fa458f898b1312 0x904527445792fe 0x14fc338868d1652) (w 0x1f143eb83270a86 0x21ec4bf8b1f1856 0x24cc6ea892d11b6 0x3b461b445788ae)) (q (w 0x1a0476e4941862e 0x1174147828b173a 0x293c39185430a7e 0x25fc4c4898b1446) (w 0x1a04485499b88ae 0x1a40614f619446 0x3d827b1c19b013a 0x2b9222bc4571336)))))) (q (q (q (q (q (w 0x192c18b499b8a6a 0x22ec5ab88e29ec3 0x3d9e3178a609ecb 0x3da607a819b0299) (w 0x117404d86b51451 0x3dae0968bee8d6b 0x37aa7afcf5f1031 0x3d7c73881bf0386)) (q (w 0x37ae13e8d76837f 0x3b4a01fc03f0299 0x24d2769c1bd0032 0x3d7e22b889f1d3a) (w 0x2e5c2288f5d11e1 0x3d7c22b89350a6e 0x2b4c6588db49ebb 0x8cc5a98813013a))) (q (q (w 0x214c6f1897f0ef6 0x8cc22b89351eba 0x1a144874f5d9ebe 0x3d7622b8f5d1edb) (w 0x123c480812d01dd 0x24dc07c851f092e 0x10f43418db507c2 0x23c40528cb11c7a)) (q (w 0x2e5c68588130886 0x3994429853516a6 0x1dec3bc82cb126a 0x3db44bb876f12fe) (w 0x147e7af84571eba 0x8bc36d82d71b69 0x26c71e82770d6e 0x96449488830842)))) (q (q (q (w 0x26e409809d0086 0x26c35bcc1d11e1 0xa3c4ad89bf0032 0x293c13e82910516) (w 0x25dc3558f5f121e 0x115c49a851f119a 0x10f4221898a8137 0x26c7af80a707ee)) (q (w 0x26e22b89350d6e 0x24da35ac4630d69 0x123c24b80ef059e 0x3d434c83e10a4a) (w 0x26fc08488350106 0x1de44ad8e6d02c6 0x1dbc35589010136 0x243c732885312ee))) (q (q (w 0x1adc22b851f119a 0x24da36dc457126a 0xe540e989950d02 0x204c052843f139e) (w 0x3d7c4c5844308c6 0x24d4498851f0136 0x24d435b86db08ae 0x1245ad46db88ae)) (q (w 0x2624298898b0d6a 0x3b1435589bf0032 0x24a446f897716ae 0x51c1a446b582c6) (w 0xc5c07781e505d2 0x4b416784b31ea2 0xf843088c0e828f 0x262c297852d149e))))) (q (q (q (q (w 0x1ad448784b11312 0x51c49b82590842 0x1adc49a8b4115aa 0x233404d87790db6) (w 0x24d44988f5f0a3e 0x3994487409b88ae 0x5ac0b9814790a6 0x267228fc09b08ae)) (q (w 0x2d142b487170212 0x115c28f86b5919a 0x51a28fc09b029e 0x147c3bc816702e2) (w 0x193a0a3c09b08ae 0x51c35a451f9c56 0x26e04d814f08ae 0x18e42e380d90931))) (q (q (w 0x14fc32986710c76 0x1eec56a8c27173a 0x2d044c487230f8a 0xbd44bf858b0fd2) (w 0x242448288d30696 0x51e3418a23121a 0x319a040c46b0101 0x2746f0445780c6)) (q (w 0x1ad644a83bc8933 0x3a3235bca771855 0x171c7ad46db892e 0x258c3298b9d0ce2) (w 0x256e4bf87230fd2 0x3d3a51cc32b1471 0x104457e4c0f8536 0x2ec421c8387071e)))) (q (q (q (w 0x1a341208b2898cf 0x194c5278b9d0ce2 0x1f5c3e287230a7e 0x262c4c4840712fe) (w 0xa6c0f282729c57 0x21b44698e2a9ccb 0x3a36511890d1212 0x32747ad873d1d31)) (q (w 0x2624527853f173a 0x1d9c4bf87231316 0x21b448288d312ee 0xf0c2d6473d8c5e) (w 0x21b44698b291dba 0xa247b188049d33 0x110c6bb81d31d32 0x26b44374ec584fa))) (q (q (w 0xc6419588271d8a 0x14fc5ce836f1726 0x1c8c3c88a770a86 0x1fa44c4898b149e) (w 0xe9c762c57712fe 0x1cf6484818f0e7a 0xa04639825b1d31 0x2e7429f836f04fe)) (q (w 0x25fc3918905149e 0x1a5435687e90f22 0xbd44c4898b080e 0x22fc1d389090c5e) (w 0x24247468ec51d33 0x23fa0a3c1471446 0x3cc447d886912b6 0x21fc72e486989ba))))))) (q (q (q (q (q (q (w 0x39763298d3711ba 0x3a3646e887f1eb5 0x2e963388ba50d19 0x256a762c685028d) (w 0x20bc4198821102e 0x1f14752812b1792 0x2984084886912fe 0xe9c296848f1072)) (q (w 0x1f1475289770ece 0x21a64c4852f12fe 0x220432983c11d19 0x31fc2df859f0ce2) (w 0x3a942218869173a 0x1f14391809b1316 0x3b141d3814712fe 0x256e2fc868c90d3))) (q (q (w 0x36642c884391cb9 0x18a43158ba50476 0xdbc13e832b1e7e 0x110c3eb8723149e) (w 0x25fc3e28ea51316 0x17d411186a48b23 0x232c46e887f1c92 0xcac34486530782)) (q (w 0x167c4c086711102 0x16441f08c7f0b7e 0x2b542218b9d1d4a 0x26244c587230f8a) (w 0x2dea2c8c97f1682 0x16444344b7b81da 0x29822c8c09b1d8a 0x1a042c848399072)))) (q (q (q (w 0xa8c6cf4147828e 0x10e22c8c1c9039a 0x27b435b4869956e 0xd2c2bb8a23121a) (w 0x30aa35bc687028e 0x5cc3ba87570a8e 0x2d6a0b7c16f02e2 0x1dd62bb8f39044a)) (q (w 0x262c791844315dd 0x5b43ba83a70932 0x38aa3bac14f00be 0x1d5c39087470352) (w 0x272c3298ba48e43 0xb6413e8201047a 0x1c5c5278b5b06de 0x1f143eb84431d4a))) (q (q (w 0x25fc79c898b0e46 0x1c8406481690aee 0x5bc0a782f50eea 0x5be0a3809b0d6e) (w 0x1e1235bcc8d1009 0x16434c472192be 0x1a0c0b7477580c2 0x5bc511873c92bf)) (q (w 0x288c74c473d92be 0x15fa4afc16f12be 0x1dec2218e7315de 0x12644bf898b1312) (w 0x1cf40a381bf00be 0x37da0dfc09b12be 0x3a4075851f8a3e 0x5bc0a3873d037e))))) (q (q (q (q (w 0x51e0b786810416 0x36ea0b7c3f10a59 0x11e421f41bf8b16 0x50624d81408aff) (w 0x2d8239ec4791cbd 0x26741a9495f828e 0x2676395871d06de 0x1a1461b8029139d)) (q (w 0x7b400380050d02 0x27b61f88b049397 0x29863428573031d 0x291c5b0c32f09ea) (w 0x15bc2ba88e2974b 0xcbc27a8ba49793 0x323610782aa974b 0x38ae1f88ccf0875))) (q (q (w 0x162c2fd85c90f99 0x248c6e585c112e6 0x28ec495891f124e 0x38aa2e4c32f15fe) (w 0x2e9400385c908d2 0xed419784f30d02 0x273a2e4ca61025e 0x17243e6c1ed0152)) (q (w 0x15d447445c9800a 0x38ae57f832e9477 0x34dc2fd828512cd 0x23aa4b3c57511da) (w 0x259c5224e5d8aea 0x360c72e8ba514ae 0x298409780070b92 0x15d447645c98d02)))) (q (q (q (w 0x9ec1078f4a92cf 0x1a142e44e5f84f2 0x33542c88e2a8b93 0x2dac23a89cb07e2) (w 0x2ca22c8c32f14c2 0x1974329821f11ba 0x19d433b81ad1dca 0x25bc4b1826104ca)) (q (w 0xcb41b987230e4e 0x9f43038f0905ae 0x7a4691866d15fa 0x295c0038c3703a6) (w 0x11ec1ff83871cba 0x13dc7018ba50d02 0xcbc51d812f1c56 0x17242c88a4514c2))) (q (q (w 0x1ed210fc9cb0d0a 0x7cc59283b9095e 0x291c10fca61043e 0x16462b7890884c3) (w 0x9840978f611601 0x17240158b688b93 0x12ec130812f1602 0x2f2450c80071602)) (q (w 0x986130812f043e 0x98425dc56f120d 0x2694485421f843e 0x172600386f484c3) (w 0xc4a336c00717e1 0x297432685bb1aca 0x363c341818e8deb 0x29162b7886e9397)))))) (q (q (q (q (q (w 0x10e25d2c56f1215 0xcbc27684e7140e 0x139c4e88afe97e3 0x4b452284bb065e) (w 0x2bfa691cbc9043e 0x12ec6918d8f88d2 0x1a044e5832f1792 0x281c2538ae69a47)) (q (w 0x13b41754e2b88d2 0x12cc7a8864f09ea 0x2d8a175c32f059e 0x192c1c9899907e6) (w 0x15bc130464b894e 0x29c04f893b065a 0xfcc5298e01087a 0x192c57384f509ee))) (q (q (w 0x38ac10582eb148a 0x87c2c88ba50976 0x272c1978d2309e6 0x9863408bc90d02) (w 0x17043ee89630ce1 0x192e2b7890c85d7 0x1f765d2859114fa 0x372c49582eb17cd)) (q (w 0x24ee48f8923124e 0x2aba4e5c57511dd 0x74c4c64aaf891e 0x3a418883170632) (w 0x138c296805910ae 0x10f45f88439072a 0x87c1978aff07e2 0x1fbe3f7898e931b)))) (q (q (q (w 0x249c6e5858b14fa 0x26362e0898d14fb 0x17046e585fb13c1 0x26342218a0713c3) (w 0x1bc24c6c32f09da 0x2b540c88b2b021a 0x8a43ca878f0dae 0xc5c0e98ad10b5e)) (q (w 0x1643bc80c901d2 0xe54271852d029e 0x10f45f884390106 0x2bfc2c583ff07e2) (w 0x20d446685fb140e 0x24ac44188df126e 0x1a1428a821f131a 0xcbc27684f70842))) (q (q (w 0x2bc453e892a8de3 0xcbc27986f10b06 0x74c4cb86748de3 0x3a418883170632) (w 0x138c649805910ae 0x10f421c8bf1072a 0x87c1978aff07e2 0x24cc2c58af1140e)) (q (w 0x1bc449189351baa 0x1bc619784f309da 0x3a478d89850621 0x138c649805910ae) (w 0xfc421e843917e2 0x247c10f832f15fe 0x281c130892f0ca6 0x1bc4498891f15e2))))) (q (q (q (q (w 0x98419784ed09e6 0xbac34646f194c2 0x1e3e32982eb8bf6 0x39744b389cb14ae) (w 0x1bc65b082610de2 0x2744275812d1489 0x1e565e48a47043e 0x1e541ca858b131d)) (q (w 0x19c43e287b7155e 0x13b457f8a070ca6 0x12ec5e48a47065e 0x9842c885c10c96) (w 0x294a130c6f1174a 0x1bc4523826109ea 0x33646ed4261865e 0x11d45d58a3f160a))) (q (q (w 0x2bc2378ca47065e 0x2eac51f858717da 0x1bc4523832f08ea 0x167c63f46f184c2) (w 0x167c44247959102 0x2bf420d88819766 0x3cfa442cc670756 0x3a44cc831704da)) (q (w 0x181c649805910ae 0x10f45f88afd09c6 0x1e541c7854f1622 0x87c27a84f31102) (w 0x1bc4130832f08ea 0x61c0d149678d0a 0x414577809f130b 0xb3c1638a4506d2)))) (q (q (q (w 0xcbc2c3821f0d06 0x265e5838cf6931b 0xab44c6864b0ca6 0x366a4c6ce01065a) (w 0x266418b81e504da 0x107421e8bf1131a 0x2bf4303841b0822 0x13b42798aff14a6)) (q (w 0xcbc23a84f509ee 0x12ec2c886f104c2 0x188a130c967043e 0x2822378c59f0b42) (w 0x4b43ef496784c2 0x295c60489ca8fbf 0x1a0419784f71c06 0x259c1308bc9131b))) (q (q (w 0x9864b3832f09ea 0x14b24b3ca3b15fd 0x291a4e8c3f715de 0x3c1c5da4a6194c2) (w 0x6e477e8a40955f 0x2e47884a418b1a 0x1fe452e81ef1e1e 0x31e41f88a41133e)) (q (w 0x17427a84f315fe 0x2cf44ff83b3087e 0x9842d2821f065e 0x1c6c45d4a4194c2) (w 0x33ec2ba8d051dce 0x2b4619689b28e37 0x2b9e25784e31801 0x13d4520898d14c1)))))))) (q (q (q (q (q (q (q (w 0x29045e48a61065e 0x28ec57f8a08931b 0x2634197847508f6 0x2c1e1428bc69483) (w 0x2d8619785851319 0x2f2438d85751d95 0x27746b289528aeb 0x139c296857519fa)) (q (w 0x2b9c55789a11a82 0x2d8458984f509da 0x98419786850b1a 0x28ec5048a41131a) (w 0x2f24340821f1792 0x87e4c6832f0b06 0x9842d28b3d15fd 0xcbc4c6821f08d2))) (q (q (w 0x273c02f852c843f 0x87e10f8a6084c3 0x380a2bacb7d1d21 0x295c27b86531806) (w 0x272c504832f09ea 0x2636543868c8e37 0x20724d0c3f115fd 0x272e329821f1806)) (q (w 0x265a504cacb105d 0x272c15b8a091562 0x265e0a780830ca6 0x2ac40878a331bf5) (w 0x87c4cb88b7106a 0x2ca24cbc14f0106 0xd542a486770446 0x1b444fa8a2512c6)))) (q (q (q (w 0x64415788510d9e 0xc8c0878acb02d2 0x21fc45a89370eae 0x265c497883311ba) (w 0x6460a78083043e 0x2ac4329810f12d9 0x228446588cd103e 0x20c342821f0322)) (q (w 0x2dac4e8852d029e 0x138c38d843d065e 0x2bf444085f907fe 0x1bc44d089ff0872) (w 0x13cc27b84f50e36 0xc8440e4191865e 0x87c2fc8c03131a 0x5f405b81a28a93))) (q (q (w 0x10f42968aff083e 0xcbc27b85871342 0x247c53e8922816f 0x13dc3298549016e) (w 0x163438d81911e0a 0x227a0bec32f09ea 0x93c55281f91b32 0x18241ca814f038a)) (q (w 0x2dc5b384390a5a 0x22dc49589311342 0x3c14342821f02fa 0x13d42c6871b0322) (w 0x53c51a40b7865e 0x10f429687d10106 0x2684191810f0cee 0x20cc6d888b5126e))))) (q (q (q (q (w 0x1c6c10f8933124e 0x5f619784f709ea 0x194c21c8395131d 0x233446489a10b16) (w 0x1a1405b88c5118e 0x163438d8f0502fa 0x2de197819109ea 0x1c6c05b85291905)) (q (w 0x5f62b9818c816f 0x2de342821f016e 0x24aa0c8ca07065d 0x64448f892313c2) (w 0x163427a84ed1e0a 0x5f419784750886 0x1a1438d821f016e 0x87c2b988a6816f))) (q (q (w 0x64610e86ae82fb 0x18a22a4c5731b71 0x3c2c5d7841118aa 0x22a22b9c9ff14ba) (w 0x2bf2357c21f0ade 0x1f1c512857312b6 0x13cc70083230cea 0x87c19784f709da)) (q (w 0x1abc25d8bc9148e 0x2dc3258a530ca6 0x1fbc3ee45738b1a 0x162c5d286531792) (w 0x15cc782864b0b22 0x2dc5298bc9148e 0x31bc67b45738b1a 0x252c3db89630b56)))) (q (q (q (w 0x162c30a87ab0f5a 0x3c142fd85910b82 0x15cc2218475174a 0x2f24523832f0b1a) (w 0x192c52986530d5e 0x9f41394573816e 0x15be2b788be8c97 0x291c19784f50ae5)) (q (w 0xc840be40b7816e 0x15ce34080b682fb 0x27fc349c4110d25 0xc8c25d8aff1792) (w 0x13d452984f71c02 0xcbc2b986af148e 0xab408785528e37 0x138c60186510c9e))) (q (q (w 0x2f2438d820b18ce 0x13d452984f71c02 0x2dc19786af148e 0x258c5ec45538ae6) (w 0x1e9c3d181090e22 0x16243238b2b1676 0x27fc1d98aaf07c2 0x9cc123841e8c8f)) (q (w 0x76428e89c11b32 0x10e41ca8a5503a6 0xc0a10fc21f065e 0x29140e984b3189a) (w 0x9dc0548273086e 0x17d410e82250a3a 0x29ec10f83e107e6 0x1f1413e87111296)))))) (q (q (q (q (q (w 0x164456189a50fa2 0x154c5d285fb0c8e 0x2dc5e486830ade 0xc8c25d8aff09e6) (w 0x13d452984f71c02 0x15cc3578a47065e 0x12ec5e4832f1b1e 0x259a05bc573148e)) (q (w 0x87e05b832f0a9e 0x3c12123c6f11b15 0x24ec57f451d8b1a 0x13d405b854f0a5e) (w 0x13d4123851d065e 0x1a0405b821f065e 0xcbc2c180b6843f 0x5f4544421f843e))) (q (q (w 0x87c05b85490a5e 0x5f45828a5882fb 0xcbc05b8a3f0a9e 0x2eba0bec681043e) (w 0x221410fc9ff081e 0x291c05b832f08ea 0x91e0be84bb1792 0x2b0c3e38a2515c9)) (q (w 0x37fc4ff83230b22 0x2f2429784f718f2 0x2e945238a530d5e 0xcbc05b84bb048e) (w 0x2f245238c8b02fa 0x2dc197858302fa 0xcbc0be8a4709ea 0x5f615889cc816f)))) (q (q (q (w 0x73c0e4834114dd 0xc8e2e88c44848f 0x1b8a197c5fb0be9 0x2b94464440f8de2) (w 0x14761038d448977 0x152661a85d10b6a 0x11022a9c233195d 0x248c1c9456f87f6)) (q (w 0x164607081048ae7 0xa144648bad16b5 0x2dc13e8277074e 0x1abe05b897e8c8f) (w 0x2a3a38dc24d0555 0x3c923d1c3550e2a 0x2dc5128a2f0a42 0x1eb66cc86288f4f))) (q (q (w 0x1b723dbc0b7149d 0x8f42cd875b0402 0x130c25083711796 0x3640d7836f0d1e) (w 0x1e9c391835306aa 0x1b3c4a689f5144a 0x2aca3d3ce0f1c22 0x2dc3d347c7844a)) (q (w 0x1b3c5128a9c8f4f 0x23a23e8c94d0e46 0x20123c3c9070f0e 0x2dc5ab897d011a) (w 0x22bc087882c8fbb 0x2dc3ee8f648fdf 0x2dc0b185208fbb 0x2e344fc8ae4910b))))) (q (q (q (q (w 0x227e48b89031c2a 0x39d249dc76f1339 0x1c8c39289ef144a 0xcb474587a306de) (w 0x13cc47888230aae 0x23a447184f509ee 0x252e05b852f11ca 0x256e0b18be11ab9)) (q (w 0x2e9c1d3829d1009 0x9f470787d10f8e 0x1ef42ab895b016e 0x14bc2c184f30de2) (w 0x2e345f087bc8b07 0x156c4818e15082a 0x252c268852f0b06 0xcb454386908ab7))) (q (q (w 0x242c48788270bf6 0x87432387b68b07 0x58c3d387ed0106 0x1fba323c0b707ce) (w 0x58c5c681091276 0x14bc32385570f0e 0x13cc297858307ce 0x18bc26b84f509ee)) (q (w 0x252c2ad889f0d06 0x2dc4bc455b8a5e 0x1fb2323cd5d0b07 0x1e1e1f380b702b2) (w 0x156c3d3c52f1aad 0x2cc43b583728ab7 0x233440f883f065a 0x231427a84f70aae)))) (q (q (q (w 0x1f1c4c488c08f8f 0x2ccc3de83db04fa 0x22fc46289430a5e 0x2dc341855b1176) (w 0x12ec4fc8b308f8f 0x64413b44bb907e 0xe9c041877b04fa 0x2dc43c18d0b0b02)) (q (w 0x12ec6e488c108a2 0x14bc3e388c90bf6 0x22ec45f83e7118a 0x64605b86830ab6) (w 0x254225dc2250f0d 0x156e05b8e2f021e 0x34022c0c27d0f6d 0x77a3c1c0b703b2))) (q (q (w 0x21e23e3c723129a 0x17ec48b4415882a 0x1fb618f8c728fa3 0x21e647184511215) (w 0x9e244fc3e71655 0xc9c34f493b853a 0x25460b183529297 0x2f6a4adc589113d)) (q (w 0xcb44134967816e 0x20fc71a8f4292db 0x301c4214979917e 0x2dc73d86a692ff) (w 0x20340ec87fa8d4f 0x26360e28f0c9313 0x329a37bc0b70ded 0x79c5f2498f83e2))))))) (q (q (q (q (q (q (w 0xee40f885bc932f 0x2dc1f38430933b 0x270611981b4934b 0x272e49681d91165) (w 0x1fa24e6c08d0ff9 0x2dc5e747e9816e 0x278605b8b2093a3 0x212448b8771100d)) (q (w 0x139418847719206 0x27e669b88f089cb 0xc5c65d812d0369 0xc641568a909413) (w 0x28ce0f78953062e 0x65a0c9c0b70325 0x2dc26d4197816e 0x15ee05b857a89b7))) (q (q (w 0x6620cac0b70329 0x2dc4de4199816e 0x148e05b8522937b 0x15f2290c0b70a41) (w 0x2dc26f457d816e 0x138605b84e089bf 0x149226ec0b709b9 0x2dc4e24525816e)) (q (w 0x10b605b842c938b 0x10aa217c0b7085d 0x2dc218442b816e 0x25f605b897c8863) (w 0x2c9a51ac0b714b5 0x2dc58c4a3b816e 0x290605b8b38947f 0x1a524dac0b71369)))) (q (q (q (w 0x2dc5a04695816e 0x25de05b8976948b 0x261a3f5c0b70fd5 0x2dc3d04987816e) (w 0x291e05b8b448f43 0x222527c0b71779 0x2dc2bc4089816e 0x1df605b877c8af3)) (q (w 0x31921d3c0b7074d 0x2dc4c54a53816e 0x295e05b8ad89317 0x269a44bc0b7112d) (w 0x2dc4ca49a7816e 0x296605b8c24932b 0x34aa52dc0b7172d 0x2dc5af4a61816e))) (q (q (w 0x29f605b8e1094f7 0x1c5a543c0b71855 0x2dc6ac4717816e 0x2a7605b8e749523) (w 0x3a72552c0b71d05 0x2dc75c4acb816e 0x2b3e05b8ace95b3 0x223250dc0b71435)) (q (w 0x2dc505488d816e 0x2b9e05b8b5a9417 0x2d224dbc0b7136d 0x2dc7514b13816e) (w 0x2c8605b8e6c9633 0x15823dfc0b70f7d 0x2dc74d4561816e 0x275605b89d4964f))))) (q (q (q (q (w 0x2a2a58fc0b7163d 0x2dc7814a8b816e 0x1b1e05b86c69673 0x3caa5a0c0b71e59) (w 0x2dc78f4b45816e 0x2d6e05b8ef89693 0x3a825afc0b71a71 0x2dc6844b61816e)) (q (w 0x2dc605b8ef496c7 0x2d624c0c0b71301 0x2dc7984b59816e 0x51e05b814696fb) (w 0x26a1a3c0b7068d 0x2dc60e409b816e 0x2e5e05b8c98971b 0x2d5a4d4c0b71351))) (q (q (w 0x2dc6ad4b57816e 0x2de05b895e974b 0x34824afc6691cc5 0x3b0c4bb4bb58052) (w 0x2f1e2c18b30977b 0x18a45b7841117d1 0x9dc1d34bc988ea 0x2f663b384de979f)) (q (w 0x11d462b86f113d9 0x139432749ed89ea 0x2f6e0198de489cb 0x6dc6f78be1887e) (w 0xe9a5f2c4e5059e 0x284c2704be984f2 0x2fb601581f89427 0x14863678a2f0a41)))) (q (q (q (w 0x2fc61398cc104ed 0x2384471849712fd 0x64c4ac8e1c92ff 0x300e04588029803) (w 0x65a604c1d31d3d 0x22c0cb4c1d811a 0x30ae1f889fe984b 0x15f261ac22d04ad)) (q (w 0x147469f497592ea 0x253c1b7451d8ba2 0xe9a632c9bf189b 0xc6413e8c6f9d2a) (w 0x320e1b88e2d06de 0x263c645c58d1a35 0x2ed46454c99852a 0x7bc4a98e950486))) (q (q (w 0x7cc1db87b49917 0x33065858e92994f 0x33661b8894f0329 0x27c21f4cfd82aa) (w 0x341634288ca9a03 0xb146fb4d09921a 0x348e04c842e9a43 0x15f2695c6071e89)) (q (w 0x30d269bc4450a66 0x122261ac36700ea 0x5540ca4489881a 0x350610782be9a73) (w 0x398a6acc9e512e1 0x4ca6adc3351aea 0x27126bac0050016 0x35c3984d8b929a)))))) (q (q (q (q (q (w 0x32c3984d8f8982 0x12c459d40cb898e 0x7c02686a2898f 0x6541328263019e) (w 0x2644a6896f174a 0x2e8412783d49b73 0x1cb450e8eb49bb7 0x37fe357877a9bcb)) (q (w 0x1a52700c43911dd 0x6660cc8e038dae 0x2fca708ca251489 0x1c447144bf38016) (w 0x6040a280c69c3b 0x2b9a72ec0771c6b 0xf740204e6d843a 0x3a0e511890c9ceb))) (q (q (w 0x261a745c7770a95 0x28b42174987844a 0x2c6a516c45112e2 0x1c347144bfd97fa) (w 0x2b2c44e4e8d8da2 0xa1e14389489d23 0x25265c380a7036d 0x19274cc26f1509)) (q (w 0x6ca040c43d0102 0xc5418881ed0596 0x3a760f785bc9d37 0x376a750c0331509) (w 0x41c0774ea388ea 0x7446dd4107896a 0x3ae624b89e09d6b 0x1492761c767026d)))) (q (q (q (w 0x1db42924ec5892e 0x3b2e3c98c5c8edb 0x36ce00680091b65 0x382276ec3f300c9) (w 0xe9a773c33f067a 0xadc4644ef584e6 0x254c33e89dc9df3 0x188a781c92d1166)) (q (w 0x28dc5d34f078902 0x176c3154a37885a 0x58c3b689be9e13 0x30b63578c2c9e17) (w 0x2282786c08b0329 0x3c464e188c71436 0x138278dc083139d 0x53c5234f1f892e))) (q (q (w 0x3c9618c8c2c9e47 0x22fa795c08312f9 0x156a5a4cb491802 0x3006455882914ca) (w 0x318401980050add 0x3cb63dd87e88adf 0x1eaa2ffc10f0bfd 0x28347144f318d5e)) (q (w 0x2e041e785b2941b 0x3ce608884dc879f 0x18fa79fc76712ed 0xadc5644f439e5a) (w 0x3d2e3b384e09e8b 0x291a7a7ce110d19 0xa146164f5b823a 0x3d7e1f3842c9ebb))))) (q (q (q (q (w 0x3b0231ec63d1489 0x14ec29c852507da 0x2c8c1cf8397145e 0xe7e1f387d5148a) (w 0xfb62cd859514b1 0x3b060d681b10bed 0x1f541f68375073d 0x291456a8ec1092e)) (q (w 0x27a43f5439f87ce 0x1f5623c862887db 0x3127b0c31912cd 0x1faa7b1c0a10072) (w 0x155c2804b0f961e 0x49c4f145019af2 0x14d42bd403b8076 0x35e60848a4693c7))) (q (q (w 0x18aa7b2c9e513c5 0xb9c6144f6d8baa 0x3dbe3d287ea9853 0x9ca7b8c5fb1e9d) (w 0x1faa5f6c27717da 0x1a144794f738f26 0x10fc1f88cca9eeb 0xb4a665c473087a)) (q (w 0x118c2be4f7781da 0x3dee22889709ef3 0x142447a89e31ee9 0xc7c4128a1f031a) (w 0x636357877b114e 0x2e1a453c3951329 0x6344b34a1f83e2 0x3c761488f1c831b)))) (q (q (q (w 0x9e431584350b6d 0x2fee1018bfa8b6f 0x3dd663f8c550879 0x14025cdcb9b0ce5) (w 0xc844b34501833a 0x3dfe221898a9efb 0x2c3a62acc55087d 0x4640a84b0f87ce)) (q (w 0x6527c0c195032e 0xd946894f839c06 0xf9c2924f8586ce 0x22a445284971f0f) (w 0x3e2e70886909f13 0x99413382251589 0x641118a94958b 0x291c0ca83550092))) (q (q (w 0x29144fa89770d56 0x28de0468a36952b 0x2b0e45b8ac31161 0x2cba3f3c3ed0fcd) (w 0x1cea597c7230f8a 0x29127c6c44d088e 0x151c52d4f8f93ea 0x2b0e44d8ac29f23)) (q (w 0x25da7c9c2910f6d 0x3e561ce8bd997b2 0x252a7cbc65314f5 0xdc41b78289051a) (w 0x116422f8a289f33 0x10fc1e88c789f37 0xc5c45943d1887a 0x3e7e2c58a589f3b))))))))) (q (q (q (q (q (q (q (q (w 0xdbc18c83590621 0x2ce27d0c6950e5a 0x3b6c18883350632 0x26ba7d1c9231ba2) (w 0xab41838e411e5a 0x1a0c7d1822d06c6 0x3cb67d081ef03ca 0x27841ca8c6b11f9)) (q (w 0x1d72635c9951d72 0x31aa75cc16702d6 0x74c0b8890b0a7a 0x3ae4427814f125a) (w 0x7bc49981ed1e5a 0x160413b4fa18d06 0x3e843ae8059045a 0x24ca7d0c1ed1e5a))) (q (q (w 0x242c341853d18d6 0x31ae0a7892d02e6 0x1a0c49a8dd51511 0x14f474d8319066a) (w 0x31ac3ae81711216 0x7bc0e98fa11db6 0x3cb475c884f03ca 0x31ae18a8a8983da)) (q (w 0x9cc796c27d1859 0x8cc6358fa18632 0x2a247d04fa39512 0x1eec78c4fa198d6) (w 0x163466b87e9125a 0xb0c15689231cbe 0x31ac7d182cb0eba 0x397e5448a93126a)))) (q (q (q (w 0xce476d822d1f41 0x31ae1618c6b1cbe 0x397e19983371db5 0x2a265448c6b062d) (w 0x20c635c10912f9 0xd8a7d0ca891e33 0x42413d830b1e46 0x2c4c4074f239512)) (q (w 0x3e8e053809d11da 0x4246fa875d1e46 0x3c8e5448bb51ec2 0x3e147d2ce7b148d) (w 0x3e9e54481091246 0xd94427853d150d 0x7947d3824b1db6 0x242c7918359061e))) (q (q (w 0x3d8434186851266 0xcb44b34fa7926a 0x49c7d5c8311f53 0x8cc49a830f0df6) (w 0x3eb67d38a891ec2 0x7b43ae81231f55 0x2a2411989351f5a 0xe7c4854fa79f4e)) (q (w 0xb0c6bf88549f57 0xa4116830f1ba2 0x2a244918bb5005e 0x3d625dacfa71ec2) (w 0x19442c58a59092e 0xc3c0f78da5125a 0x3d845448bb50df6 0x2ed634189331f4e))))) (q (q (q (q (w 0x3d66096812f0eb9 0x2a247ac8bb511f9 0x3eb61778da4976b 0x4241198fa304f5) (w 0x2ed2544cbb51512 0x3b6a533cfa114ce 0x3d84533824b1f5a 0x3c8c54481e51f4e)) (q (w 0x17da533cbb50466 0x3adc26f4a899ede 0xc844664bb5826e 0x3e8663888b49e47) (w 0x3e8e48581631191 0x2a225b6cb6d0d29 0x12c34b4fa7844a 0x3ebe4fb8f3a9f5b))) (q (q (w 0x12327d8c29b1985 0xdec2f84fb387ae 0x13143304fb586ee 0x1f5c7c5868d0cc3) (w 0x380c4df4fb78d5e 0x9fc1408eb29c07 0x1abc39182251386 0x3ace34a86ad143a)) (q (w 0x2cd27dcc18b06a5 0x3ee45238ac91cc2 0xad634a86ad056a 0xdba59ac72306e1) (w 0x43c5ab4fb98402 0xc7c0878a349f77 0x275604589d49f7b 0x2bd27dfc31f0ac1)))) (q (q (q (w 0x10c21eec14d07ba 0x250c3de4af58132 0x13d428481329f83 0x21541098d769f87) (w 0xc2c18482c3059a 0x186c5d48dac9f8b 0x16fc0cb86d314ea 0x257c13e8a671a7e)) (q (w 0x29c04181091d2a 0xf6c2f146d3813a 0xf6e16182cd10aa 0x29bc43e4fc78612) (w 0x1b4c7e38273052e 0xc2416182cd1f8a 0x21f2369c2330616 0x39941398fc7852e))) (q (q (w 0x13d46454fc98586 0xb0c166887d07b6 0x8cc1848a6f1f92 0x29c3698fc50616) (w 0x322e22888728da7 0x242a7e2c35d04f5 0x1b6c47046a78d4e 0x3f2e47188ef11d6)) (q (w 0x240a7e6c58b1229 0x15ae48c88f50ad6 0x3f2a7e7c28515d5 0x340c3f487bb150a) (w 0x424156858d0b7a 0xc40978def0616 0xc2479982cd0d0a 0x3f447e283a69fa3)))))) (q (q (q (q (q (w 0x3ccc1848def0616 0x3f4e5ea8b049fa3 0x1fa78fc39d1e3d 0x8cc7e4407f8826) (w 0x310428581329fab 0x25f41f98cfa9faf 0x37cc12b86211a56 0xe3403986070aba)) (q (w 0x4241658fd71f86 0x177443e8231000a 0x29bc7ea83a710aa 0xb346be86851fa2) (w 0x1ce161830b0612 0x25f40418edd19f5 0x4247eb838d1be6 0x1cc0378a6f000a))) (q (q (w 0x21f411883a706be 0xb2c16688550bba 0xc245378fd50586 0x15aa037c30b1fa2) (w 0x238a039c9191f9a 0x3a444994231968a 0x3f441198d7284af 0xe9c2b5cfd10da6)) (q (w 0x340c6ab88e48da7 0x1b4c084852f168b 0x50c26a81049ae7 0xb0c1658187030a) (w 0x1a467d897c9afb 0x1b4c084816b1afa 0x2d126b9cfd11ae6 0x4246b9868514ee)))) (q (q (q (w 0xb2c7e146d38da6 0xd643698fd1000a 0x2ea46d689168da7 0x12261ec8488968b) (w 0x29725d4ce1115c9 0x11b40d24d738b1a 0x4ac0028fc31fae 0x2f4099446d94de)) (q (w 0x2f6537800508da 0x25f40458b15101d 0x1abc3d580bd15c6 0xb2c1ed82130432) (w 0x21542df8fd10212 0xb341d382c30612 0x3c64037856b0da6 0x204424b880480df))) (q (q (w 0x1d9c60184e10116 0x3f5a05ec97712fa 0x2f4035806507e6 0x21f41ae835f072a) (w 0x17646b986850b7a 0xb2c2c68f1900de 0x3f44002830b0212 0xb3442a8a6f0da6)) (q (w 0x15ac1d382c30612 0x29bc19d8d8480d7 0x2f64b187e880df 0x240c47284bb1091) (w 0xe4a099ca771182 0xb36241847711d2 0x23b442780990d4d 0x398c28183408613))))) (q (q (q (q (w 0x7140e58df30cc6 0x73473b8dda8683 0x11b632583a687b7 0x398a241cfcf15d6) (w 0x139225dc3350cca 0x139619a82c70cca 0x134c53884810a1d 0x15ae6cf8e6307aa)) (q (w 0x6f42eccead12f9 0xe9c142856b1242 0x6bc13e813909ae 0x44416c82010632) (w 0x25f47438a468c97 0x10fc1ca84de8d4f 0x3dfc21f46d388ee 0x1b4c45584df072a))) (q (q (w 0x1fec35388a5014a 0x1c1445982bd0522 0x22b436e869f0ad6 0x4e426b864b1d2a) (w 0x80418c81af04fa 0x44418f89b705b2 0x6f42ec83a68c97 0x192c45b89291d2a)) (q (w 0x80418c81af04fa 0xcb408889b705b2 0x15ac45945d9863e 0x9fc1d38e95116e) (w 0xcb418f85d90516 0xc6413e813909ae 0xf0c1e286148ad7 0x185608984de8bb3)))) (q (q (q (w 0x1dd2325caf70629 0x33d2353c05f1496 0x79474946d389ce 0x103421f47759a26) (w 0x3ebc520440d8882 0x2e244d58c7c95ef 0x7dc78b8ae89713 0x1b3c4fa835295d3)) (q (w 0x2752601ce0f14fa 0x18d458149d582aa 0x26e438b4885910a 0x1ac18a49b9948e) (w 0x31f624784da80d7 0x12cc6bec12d09d5 0x29c41c94d858766 0xed41f884409b5b))) (q (q (w 0x1ac1874e118152 0x39de2ee862a80d7 0x7a60f4833900d5 0x28f272bc5a11cad) (w 0xa145d64e879a02 0xb3623e82cc9dbb 0x3d5a1c5c38b1a49 0x1c3ef447d800e)) (q (w 0x1e1e29e87868fbf 0x2cca692cd9f1f81 0x1bc457e4b338de2 0x2fee2cb8bfa95fb) (w 0x3a1a353c0590d4d 0xde46c74e87800a 0x39760cd8e5c9b1f 0x5025dac4d71769))))))) (q (q (q (q (q (q (w 0x1bd459d414186f2 0x255e4ab81968deb 0x51a369c0310da5 0x72c4af41478cde) (w 0x1a9e00286a692bf 0x2c7a37ac3b30de9 0xa0c66c4b1f8cde 0x11c6384cd98116)) (q (w 0x2641d34f178d3a 0x3ebe1d783929eaf 0x354c1ea83411a2d 0x345e20883fa8683) (w 0x39e27e0c27f17f5 0x11cc66a4e7984fa 0x214c598890e9f87 0x7346f88afe9fa3))) (q (q (w 0x10bc79488f29be3 0x4444134f299ebe 0x19163228d2e9fab 0x240c70a8163146d) (w 0x259a51bc8070842 0x43c4544fd7863e 0x1d40c34fd9904e 0x94612881829fb7)) (q (w 0x3f7640f832d1199 0x7d60fa82071319 0x3aae2ea8eab0b69 0x32d665a82131985) (w 0x330e47181631175 0x6527c3c1631f0d 0x230253eca7d1e2a 0x2b251bc8e5146e)))) (q (q (q (w 0x2c3a7efc0070016 0x3f8648188e50fa2 0x24d2791cf231141 0x2b9a7f1c8b30642) (w 0xc841b74fe582c6 0x6527f4c90f1fcf 0x2644764d8b9b16 0x3fb604189d69fd7)) (q (w 0x238a7f7c12501dd 0xa6c7e34ff18a6a 0x3fce1ce84da9f8f 0x3b524a4c94904f5) (w 0x3fd630d861708a2 0x9a7fbc72f0f2d 0x3fe606180c10336 0x13827fdc4f315f9))) (q (q (w 0x23b2508c3051422 0x20c2184eeb9dd6 0x3ffe22888c89ffb 0x3ac273bc29b1ced) (w 0x2b843db4eb18b7e 0x25c42258e48a003 0x2d2c14950038af6 0x2d2e22584511c92)) (q (w 0x2bfa802c53d1751 0x3cfc6234bd597aa 0x3d4433d864ea00f 0x3614105851f059e) (w 0x2a7228fc2cf0966 0x29147f287d7145e 0x181254ec1630d5e 0x17142e1888311be))))) (q (q (q (q (w 0x186c30c85970b82 0xe742c58b788b8b 0x18667078f148c0b 0x291a290c5210325) (w 0x894573461b8222 0x3d461ff83849e2b 0x3ca27f2c31f104d 0x3b1c4544f2987da)) (q (w 0x40265718b1c9d8f 0x7ac4f582170b75 0xdbc7168fe293d7 0x40363d285f0a017) (w 0x403e6648c711079 0x24cc48586db1259 0x1814484501191fa 0xa9a302c90f11e6))) (q (q (w 0x16a2153c24d017e 0x1dec2bd46df8dbe 0x1c6965013929a 0x365c29b86b69a5b) (w 0x17c229bcd571316 0x16aa200c4010812 0xf5235bc20503fa 0x3c226cbcd53082e)) (q (w 0x231a784c393156e 0xf2406550158b16 0x173e3ce85cea02f 0x34e280cc7510861) (w 0x2bc280dc6950dae 0x74c5b6501d8a0e 0x1341d0873096db 0xf0c24e84951b76)))) (q (q (q (w 0x162c6ae84310802 0x27a41f38f5f1646 0x25dc3b787eb0f4a 0x392e19d8e4a8803) (w 0x262a6d1cda304f1 0x16fc4a34f5f88a6 0x407e0b18524928f 0xd22810c2831639)) (q (w 0xc5401c82150586 0x245a10ac035062e 0x3f3459550239316 0xc43255025922e) (w 0xc645ed50278876 0x40ae329863aa053 0x2ec2653c683194d 0xf661c383af07b2))) (q (q (w 0x26ac5b545e38bc6 0x1433e85e10bca 0x178610b8ca70d0a 0xe1c1d783fb19bd) (w 0x181c1fd43af800a 0x337e0028b670c52 0x30b44f289711455 0xe9a816c44312ee)) (q (w 0x337c816902f9cb6 0x179419a80091e5a 0xc642cf8685075e 0x178c2f08ca7042e) (w 0x2665382170d0a 0x140f48b8900d5 0xebc1ec85de875f 0xcc206856e875f)))))) (q (q (q (q (q (w 0xf660358def03da 0x1cc6128e730af5 0xc541878109055a 0x24946e388f680e7) (w 0x15be2cd8595120a 0x25dc35589e500e5 0x8346bf8bc9074e 0x1a0c6c085e50426)) (q (w 0x1465383af07b2 0x246f786850012 0x201444788128013 0xc645718c2c80e7) (w 0x9e41168c8c875f 0xe9c05481ed170e 0x3cbc49b43af875e 0x2f6c54243d9925e))) (q (q (w 0xebc34280050152 0x409c014864a875f 0xebe1d790008bbf 0x36da2f0c08b101d) (w 0x201a2f1c9771316 0x1a54221898b2042 0x188a325c3af08ea 0xe9c3258b671a2e)) (q (w 0xebc0048685000a 0xc47e283168013 0x2405481ed150a 0x3742004c685000a) (w 0x167c18a8317042e 0xc645708c2c875f 0x246c65f89168c97 0x246c7a98828911f)))) (q (q (q (w 0x11dc4c59023122a 0xe9c004844308f2 0x20a4196888e91ef 0x2c84487488f9236) (w 0x2e263428fa91202 0x223c5c48acb1061 0x20bc1968b96911f 0x223c498892d122a)) (q (w 0x24b4568882e911f 0x3d4c5ae4ad19262 0x2b4435787c5065a 0x20d25aec6950e5a) (w 0x240449b890f1bb2 0x102432a84649713 0x26a46a789730736 0x20cc4188137050a))) (q (q (w 0x2d7441388251042 0x25dc3b380b11712 0x15bc35787c50f56 0x223c2bb8a450f72) (w 0x1a543968ad10012 0x1a0c1d384210d0a 0x67c0ab88148813 0x2b5c1f08b911d8a)) (q (w 0x209c00480a316d6 0x3b32232c8250d0a 0x355c1cd84070a62 0x119441481371316) (w 0x20cc4bb87670ede 0x2094415882f1042 0x240588421104e 0x2cba232c60d0d0a))))) (q (q (q (q (w 0x2bf2447c4650d5e 0x145b58ad71a2e 0x25ce00480a30d0a 0x24044878b211235) (w 0x10242328973111e 0x1026341868511ee 0x11e421f902912cd 0x3e5a232c0090146)) (q (w 0x1604062488f8a6a 0x3eba47bc4770342 0xec01a8c8509aa 0xa9c15281c9040e) (w 0xe447b8127018a 0x2f6c20642a78146 0xc642ef800507f6 0x1a54396827d06e6))) (q (q (w 0x25ce00480a30d0a 0x2d9a03fc07f16cd 0x30403f807907f6 0x14153819b12e6) (w 0x28c01c84650d0a 0x408a03fc4090012 0x23dc03f84431596 0x28c204803908ca)) (q (w 0x178a03fc3a70012 0x11e423b8d6f13d6 0x42444986850886 0xedc05181f3042a) (w 0x1fc53f800900fe 0x381203fc0090146 0xc3c5c482c3065a 0x9f46588c2d0632)))) (q (q (q (w 0x38f44bb876704f2 0x24051807f03da 0xc3210ac6830d0a 0xa9e7708dd10666) (w 0x23e44938137120d 0x2a4c01a8395054e 0x1d9c10a81270072 0x38f413c8cb112ee)) (q (w 0x1a1403f81ed170e 0x268a03fc0090146 0x2f6c00480a30a06 0xcec537807f0676) (w 0x39ac66f421580fe 0x37a41618e4108f2 0x1a146f3806b16e6 0x3d8403f81e90012))) (q (q (w 0x1026341858c854f 0x3762153cca7054d 0x1a0c68789770ece 0x73447c8907105a) (w 0x7a434282a7039e 0x3c9210ac21500fe 0x9e403582a784fa 0x28c03f821503da)) (q (w 0x7b44e780098012 0x1a5203fc0a9000a 0x1bc2854215a042 0x392c019802b081a) (w 0x1196565891680df 0x305c47bce611635 0x21ec464897398a2 0xa1441888db1242)))))))) (q (q (q (q (q (q (q (w 0x1a5461686ab0e5a 0x26a61d3801312ee 0x2f8228cc51909b9 0x27ae6f7898b0886) (w 0x236c490887b12e5 0x1cb456587b71062 0x27ac23249738d2a 0x26a24f5c07f074e)) (q (w 0x1bc0c789eb0632 0x224a4f5c00900fe 0x32ac4444a938ba2 0x3bf437a85c895a3) (w 0x1bd644481f3000a 0x2ec424680a30881 0x1bc287838d07f6 0x224c2eb83b7000a))) (q (q (w 0x1be5498ad10dea 0x2a4c6b28da92001 0x1bc41d8e510cf2 0x29fc01488930b3e) (w 0x224c2cf806f1076 0x123658c890a80df 0x2f82321c0070c85 0xac18946f5940e)) (q (w 0x168c32186f50052 0x26a2321c67b0cc6 0x273c18c867b98fe 0x2d9c0198bdb0cfa) (w 0x63c0028509087e 0x19f433d4033940e 0x82c5b38be50632 0x63c002850900de)))) (q (q (q (w 0xcc0548a070c86 0x253c4ac403389fe 0x44418c864386de 0x23144168a6f120e) (w 0xce0c785090066 0x241c49381111de5 0x360a33dc8c5105a 0x3f4c5ad46f5800e)) (q (w 0x25dc52386ab0c32 0x1f3600287cc9077 0x25cc13e838b1791 0x25dc355801306e2) (w 0x63c03786950e5a 0xe2e3e683a70a12 0x19ec1c58e1f1075 0x1f341d38509031e))) (q (q (w 0xdba019c4f50066 0x197c537838b8632 0xcc32fc6950e5a 0xce27a800900de) (w 0x2ba418a80290f3d 0x1bc5b38c7f0bba 0x2422014cf6100fe 0x300c4bc467b9632)) (q (w 0x4141898181055a 0x1a0c272867d02ea 0xe9c44a820b0c46 0x69c1f884110826) (w 0x2c3404180a90056 0x310427e84f9091e 0x28645218cd516ce 0x1bc4014812f1602))))) (q (q (q (q (w 0xa6019806f000e 0x367c4b883190e41 0xcc620891314de 0x5d6014846b0886) (w 0xe9c4c58a2b0f6d 0xa4221817500fe 0x3bdc13240298066 0x355c18a8a1d03a6)) (q (w 0x2c0457084af0d2a 0x96401989eb025e 0x118c40541758052 0x17241f883930ae6) (w 0x286422185df02ea 0xcc4f584f9025e 0x964325898b0052 0xaa42b941758052))) (q (q (w 0x30b44c582850886 0xed450c85c909f2 0x5d40518029025e 0xaa6014803313d6) (w 0x104e014803313d5 0x334c39584431ab1 0xe3c49183fb1366 0x28642578fc3000a)) (q (w 0xaa4209812f1602 0x5d60ba80290632 0x2c0418a86450621 0x1be014806f025e) (w 0x4bc54142a993d6 0xaa4003800917b6 0x5d6014803302ea 0x29cc01a80bb087d)))) (q (q (q (w 0x9e403f812f076a 0xa401980a903da 0xdbc3f285f480ff 0x23043e88319044a) (w 0xfc444a868300de 0x1c2398cd307c2 0x4bc50c8b010052 0xe9c0ba89131882)) (q (w 0x201a037c03300fe 0xcc0ba806f042a 0xcc4f5807f074e 0xccc76440298052) (w 0x1be55b8c668067 0x1fe00280a70aa5 0x7b4116829704e5 0x1b422b80648177))) (q (q (w 0x1b604f8aef07e6 0x1edc52d86111f15 0xaa61488c2c82eb 0x393a209c1c715f5) (w 0x36aa257ccd703e2 0x179a10bc5b5042e 0x1da210cc3df0432 0x1f5c67943df96aa)) (q (w 0x177e42985538d5e 0x2a522f3ce890b0d 0x34417c88ad1146 0x291c14682d9035a) (w 0x1edc4b38ae70e2e 0x367c6cb8c408c8b 0x374c6e78ce48c97 0x29743108c548de3)))))) (q (q (q (q (q (w 0x290a390c3b318a6 0x297452f8c77005e 0x2cf42068392805f 0x34cc61b479f8766) (w 0x1ed468d80070062 0x6c46dd47b58b1a 0xecc74c47e5835a 0x191c472497394ba)) (q (w 0x26a63e08fb692f3 0x17cc52b8c630c66 0x1fac3d285fb19d6 0x26ce7b886950d5a) (w 0xdba4d4cc631351 0x27ae34a872d0636 0x117479d81630a95 0x1ddc39d82b71572))) (q (q (w 0x1a543568c631352 0x1dde4f58f8b080e 0x26cc31986bf0c2d 0x29d467585f314ae) (w 0x1a5435687eb0f4a 0x3e2c2038f71098a 0xf1c5ee46bf8bf6 0x185c18e84070d7e)) (q (w 0x1fac53a836d10e6 0x3dc426286950e5a 0x63a35fc5fb1f16 0x10ac26d88f11e0a) (w 0x1d9c3a885ef0c62 0x10bc00c84de9433 0x35c1f7849f0d42 0x286431f8b2b0a2e)))) (q (q (q (w 0x1cec1e285c31262 0x1d4449488df1106 0x1fac3d289770ece 0x13143068a450f72) (w 0x8a42fd8f8b1ee2 0x145e3af874b119a 0xdfc613858b0b99 0x1fac3d286130a2e)) (q (w 0x17ec4d48c631f16 0xa3c441828b037a 0x1ddc4d3437f9252 0xadc55c858d06fe) (w 0x1afc4d989a90c5e 0x1ab449488df1106 0x3e2c7b884c50d2a 0xdfe4f588cd0bf6))) (q (q (w 0x65c0c980871cc1 0x6b40d885f2810f 0x39242b383ee8a2f 0x17363a585350a86) (w 0x2c8a3bbc4431271 0x14624d4c5390922 0xcb45fe811107be 0xf54787893711fe)) (q (w 0x2cbc49b43df8a2a 0xf7c5e486af09ea 0xf7e28a847514e2 0xf7c477808d0e9d) (w 0x314475343df84fa 0x58422787308a33 0x243429d853907be 0x43428c88cb0d0a))))) (q (q (q (q (w 0xa241468ba7019e 0x21fc0cf88111626 0x25dc355892511ba 0x3e521efc6950e5a) (w 0x23fc49787318222 0x68c24384f507aa 0xdbc19689371066 0x1cb413e893307be)) (q (w 0x2c121efc8330d2a 0xdba2a7ce970a9e 0x1edc13f82810fda 0x1ab43968925044a) (w 0x20cc682889d0d2a 0x112c39d47ed9d06 0x34dc6ab898b0a62 0x161a4d9c97713ca))) (q (q (w 0xc944b347bd8f7a 0x21440a98697182e 0x42c08688ff17aa 0x340c2b88b1d032a) (w 0x204436b89270132 0x21fc46e89252042 0x20cc3f689190d2a 0x42441d4153913a)) (q (w 0x31844f6831500d6 0x24dc014862b07aa 0xc6419688b504fa 0xdbc71782570f6e) (w 0x23bc23b872d124e 0x1a54810881102a6 0x1fb448c889d1066 0x204424386a882a7)))) (q (q (q (w 0x9f414282831266 0x1edc0a9889d124e 0x1aa62c08d2484af 0x34c29247ed8e32) (w 0x25dc3b7815d148e 0x2447598d049077 0x2434251875b0006 0x227449288dd10fe)) (q (w 0x45c08d84c10a6a 0x1d9c3e184df09b6 0x24642bd843f072a 0x27ae12b897713ca) (w 0x286612b85351231 0x24341f884f10725 0x27ac47f83ab1432 0x279448c89270af6))) (q (q (w 0x95c21f843d12ee 0x3a44499847902a6 0x95c5b18918921b 0x15a418c8f6893d7) (w 0x66c07a8181016a 0x15ec29789eb10a2 0x6543ab8109029e 0x20c051809f12fa)) (q (w 0x95c48c8153121a 0x2d64bb89e50d56 0xcdc10d81011911 0xcc03a8d0f0076) (w 0x95c01c802b018e 0x38d2015c1530336 0xac06240338336 0x66c07a81450eae))))))) (q (q (q (q (q (w 0x12fc1c9402b82a6 0x53464e803d0e72 0xac2b48319064e 0x24dc7d0803300d2) (w 0x397427d850b11fe 0x9f46818109124e 0x21fc34a88dd163a 0x2640ca814f124a)) (q (w 0x54c0cd86ab113a 0x262c22584450886 0x15ec29780b511de 0x95c4bb89e51232) (w 0x55c69c8d088057 0x2640ca802b10a2 0x25dc35580b511de 0x854408402b913a))) (q (q (w 0x339a015c89d0056 0x1abc4be87230106 0x79c14d85b68067 0x9a468c40398baa) (w 0x1d63428e828077 0xc641908e951169 0xac3db896704fa 0x3160848196816b)) (q (w 0x31e79d89f71a71 0x5540158e6d04ed 0x4062c088cb10a2 0x214408080832035) (w 0x20c0ca41019196 0x54e0e28f3c828b 0x2a1210dc2df1441 0x259a12bc44100c6)))) (q (q (q (w 0x16de6318f7105ba 0x232a428c5d11ccd 0x108c700407580ea 0x108e1f08443072a) (w 0x117c0de8e431aad 0xb5c408889d8512 0x9cc13c8e57014a 0x237443f81d303f6)) (q (w 0xac3148e77124a 0x262c22187b704fa 0x1cec5cc80749197 0x8440884bf08b2) (w 0x3cac0a280a51e12 0xf0c21c843f0822 0x21fc46585ad072a 0x1e44493892511ba))) (q (q (w 0x18a44bb86ab0fd2 0x18ac2df83d5125e 0x9f44c584430056 0x12c474140758f6e) (w 0x1d5c4be810909d6 0x516015809d0142 0x9dc465c21d0be9 0xe7421388ff028a)) (q (w 0x1fac3d283950846 0x18a42fc83d5125e 0x110c3db827d0056 0x262c03a8f0111de) (w 0x1a8c37e8b4a828b 0x25f4027801f0d2e 0x2843ab80c9032a 0x282c6bb82790862))))) (q (q (q (w 0x5142d681d303f6 0x1d44778f0108a6 0xf54315892f0b7e 0x96449288dd10fe) (w 0x1abc3eb87e90f22 0x25dc35587eb13d2 0x1edc13e898b0886 0x2d40a340758056)) (q (w 0xac0508fe7116a 0x1d449b86af0e46 0x2e7451c889c816b 0x51a0a2c6af0e46) (w 0x22d2211c1ed03de 0x2d413c84231fce 0x1abc391802b04fa 0x1d449b81451022))) (q (w 0x2374492898b0f6e 0xf84465407590fe 0x2044052843d04ee 0x1144231861111de) (w 0x1edc13e80751266 0x110c3f587a50056 0x759316 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,963884132261617799),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(18,109962371203209),(19,109412682498185),(20,136903090692231),(21,16241770610),(23,571997215260460429914624344232),(25,11745443862),(28,8892371099300633370793),(29,8892375574860365389991),(31,455612715245090992391564951686),(53,1121499123901980838),(54,936862535705043083),(55,614091105752709612240172081350),(57,916150590515426508145647042576),(58,16241279073),(63,8486434621845811880075),(64,40047192331988312521137636160897663115),(67,117578587792402862385053713),(68,12322888955985366491143),(71,43433863757841),(77,9150666050926625734753),(91,9150621008333282263137),(93,8892172917275381571719),(94,377),(98,19194372110),(99,32438948700174),(101,16617236399593237087901235419493253126),(110,544757697290793403921059741836),(114,616567288431679147526644490420),(128,133053390487666),(129,4949432886693967323635782427803794),(131,329429556983314167756427346892381201023123),(144,118477903405421912725274630),(153,67707889606679159437525039),(154,117659959230615),(155,1540294300586926150),(159,57491443542417847953778846112267059206),(160,2332724718724998253256490438705158),(162,299611716231585570411598069777),(163,1035928528602734689),(168,15089733908563463725062),(169,1049440979571302569),(183,8117553796213210980506),(186,7584096348),(190,11437526324480443850790),(198,14362787926),(199,14362820694),(200,1094496220117393614),(201,19193348118),(202,19193348110),(203,19193315342),(204,1745010702),(210,554660008236408864685138469000),(212,80273610948643),(217,91819019944070),(218,94018043199622),(219,98416089710726),(220,124804368777350),(221,247607957051781782249547120655),(222,14905419600110310195234),(223,13355960679953819361322),(224,95117554827398),(225,99515601338502),(232,194621209362531),(234,2089335797133173826439968242941962),(239,1288079526509109295),(240,10847144907794660253702),(241,10847144912192706764806),(244,1121499123834757255),(250,8892371075109162901638),(251,1035923583082487942),(252,1035927981128999046),(255,7302553858654636807934968194465862),(261,1884387),(266,385041),(267,9150666051479267647654),(268,136355549880457),(269,8523229028602338467990),(271,8523391177432659263695),(277,10994520702001000833034),(280,846820508149536170097108508694),(282,102266259734699),(283,95669055742090),(284,102266125508746),(290,103915594293390),(291,136904567079064),(296,66497783078335928956305556),(299,981898531509198990),(304,4462672394016633341968360865579150),(323,1360149213027319825),(339,1515697),(340,7583760401),(346,16616688732438838410733783525577801734),(350,11289668611578937106450),(351,8929061902373466005673),(352,11289920815357093109778),(358,1013426478417846350),(360,1089973376620331187),(361,1089971177462849682),(362,1089973376486105234),(373,66528239034471),(388,8855419053359519105071),(401,9187564043226314358990),(407,199019188535338),(408,614054529363309102598229131288),(416,75264598474125004972097681),(418,136351858475160),(419,3758481425),(447,1116994970223255607),(450,14794739153262386675778),(453,2621625),(463,63228026216527),(466,12027664488512367419398),(467,1425454),(468,12027736550504451858438),(471,8597025012095827361942),(472,1121523315976626377),(478,8486470663288824971398),(486,15532626928410053623816),(487,8560329705974331482318),(488,1026942225035681934),(490,1121528813870252208),(492,111230326079604005322760240),(493,1121528813870391469),(494,564567458592767445992035500180),(495,4908900245766255226878107815895089),(497,2028466291749552967052931537059858),(500,157783878352922),(502,335),(503,12175256455500821782538),(512,2332732150294574988236856272109582),(516,1859771),(518,113813212414094),(519,9187564032779745878220),(521,131953543487632),(522,132505983885488),(529,824254950284402785),(533,1504246261309063238),(534,1504246261309063182),(535,1504246261309030414),(536,1504245711217672206),(537,9187505493131348123793),(555,114363102224523),(557,18777373889420711654804180977653661713),(562,131956428505135),(566,93469628833838),(568,1121528814205788361),(569,1026937277300465809),(574,8486470650642897944723),(576,1085492869623087313),(577,1657418132501700688),(580,8855486617253091852491),(581,1008923428546789520),(582,1080983764853022767),(588,1085463728873414795),(591,12470404365078758055954),(592,12470512451469814947858),(593,12470512453668838203410),(599,9150666051479267565703),(605,9187573055923462529205),(611,8523382168583599734931),(621,188022327492678),(622,188022327492630),(623,188022327394326),(624,1540278906820018198),(626,9187573047676252905653),(637,125358755643545),(640,1085492869622636697),(645,136904500150425),(651,24294293539),(652,53171148235782918548197830368398876678),(654,1121528813870080169),(655,1094492920844050579),(656,414381199000289302),(657,1558296054712582170),(658,1558295504352788506),(667,981897978934591585),(672,123314123386407213708361757),(674,50033080901646),(676,9187564043226314096814),(679,9187564041576979849376),(681,8121114737),(683,1026944424931295389),(685,3691200537),(686,123160135155868),(687,3023201),(688,252231819058159630),(689,7785422939),(690,436896997912944662),(691,193520556695625),(692,794680),(693,846820805547273054910897397778),(694,50033081147409),(695,1666464917665529957),(696,1288077327485755417),(697,1080980472493310064),(698,8929264587446643253417),(700,1504253408134668358),(701,23623114844),(702,193520556802128),(703,1085481322938507406),(704,177),(705,347),(710,1982691),(711,136355885498580),(712,954879131560116373),(731,1842034376712790050),(738,7464540786559255076367749446238252),(740,8929206034605582499975),(741,13282160193960348811304),(742,1010265461218782106723149168650),(743,15053083657681976754216),(748,1657386792527667271),(751,1116978477213294620),(752,1080943082922696719),(753,8929233057853083353110),(754,1117020816129196200),(755,8412728728487885799577),(756,132506654998729),(767,30239791300633),(770,7261716725888061932480330596040783),(772,16108069036),(773,15906611372),(778,1540278906014588953),(780,119859250954267),(781,5838684185),(783,576949579437753854169768378502),(798,63779392602162),(801,50031738945558),(802,100059517763601),(803,50583642431514),(805,1121528813870309552),(815,9187514500331408638159),(816,13724918087124272259124),(820,16443654324),(821,157236001693722),(822,1089990971020664967),(829,1035947767908229167),(841,8892267504964062879800),(842,432),(843,14351864145614343323654),(844,8486466158039661658246),(845,14499438098204019736582),(846,1825580289944514897476308764278790),(847,14315123789751604543522),(848,14942159955973048975366),(849,15089733908562725388294),(850,15089887040847405711394),(851,7896138809287613046923),(852,1974493),(853,3514655),(854,3547451),(855,413),(857,2269453),(858,599232500292500697545736077446),(859,1612345298024603689),(861,8523422700980246069390),(863,2434168957112659673141874459541538),(865,3514649),(866,3547417),(867,211692274780913678),(868,3318043),(870,851277648030400656),(873,15436669079),(874,1117015865104793657),(875,3547423),(876,14499591230488700059682),(877,13651108585133172252722),(878,14794739135668052885538),(879,59485062437019639940397353020015870024),(880,3187043),(881,9187564041576107335884),(882,3186983),(885,3186987),(887,163425616307353245215308726278),(888,75264524642111064458494120),(889,26391433527310),(890,8929061901823173116039),(891,303),(893,98416425255046),(895,2271877479334687806636249575604240),(896,1121521666642026641),(897,3186995),(900,3350835),(901,3383607),(902,3449143),(904,3547447),(905,9187564043226314367183),(906,3383611),(907,3959832602),(908,1026944424863801489),(909,1080961228623446157),(911,14020615486986320289900),(912,72846304045475188767637681),(918,3547457),(919,3187015),(920,56630687948825),(921,3219787),(922,14647165200672710262850),(923,3285329),(924,14942313105852063088706),(925,15052993570294320398402),(926,1085487920612253835),(929,3318109),(930,3187019),(931,1035908187906162790),(932,12212194965348715659298),(934,12175256455500821782571),(935,50033148420110),(936,3514703),(940,3187027),(942,1080944184179867760),(944,3383639),(945,27808651550416138681237526),(946,3449175),(947,3514711),(949,2842945),(950,1292583126337929242),(951,3514715),(952,72543814300093262699692111),(953,2028478672963555933725056765018140),(954,68915634731086982579347628),(955,14026678289),(956,1116972981198831736),(958,1121528813869342812),(960,13577312604388663763017),(961,463901001343385614),(963,409871000759779357),(964,127558852821063),(966,8043712772873949134986),(967,66528171925607),(968,3449191),(969,3481959),(970,9150670554527931392200),(975,69823399137573463825432678),(976,103375628089504463476916294),(977,32439351459866),(978,3481963),(979,1810529),(980,64685206127272410331078795),(982,8892267494516890919078),(983,25502318637),(984,409871001766641678),(985,819734300642893839),(986,73148535446330701119840422),(987,48),(988,3416435),(989,3449203),(990,1085491219214500000),(991,66528037232687),(993,5839044663),(995,1445705513467076655),(996,113812742193233),(997,1013423729370775712),(998,932347389729431687),(1000,131956428611680),(1001,114363102478407),(1002,1085497266461343889),(1004,9187564043226448634064),(1005,7248511024),(1006,8043708259924848369686),(1007,8486488680436113793171),(1009,6510305360),(1010,199017712181283),(1011,463920795237351503),(1012,420),(1013,424),(1014,1085492869622603921),(1015,125906296438807),(1019,202317723664464),(1020,8892357587952868188320),(1036,684627416971264024),(1037,1121528813870399686),(1052,599232500034115663481835536518),(1053,6107512851),(1064,1121528813869990059),(1066,1121529363692978356),(1067,824241204979908742),(1069,819735405792378934),(1071,837749804301860922),(1073,1116992773615460380),(1075,927821796849270862),(1076,8892357580805170086086),(1077,963869287847886934),(1079,981864992377716826),(1081,7583957040),(1084,8855419053355559501905),(1086,1026919683100868776),(1088,9150670554527931400392),(1090,940939006183473711047640571955),(1092,1040455772629557383),(1094,6510018589),(1095,544998784078979163),(1096,995415928132460742),(1097,1044962121035997319),(1098,133055538421906),(1099,6509953053),(1100,1040449725315375251),(1101,136351656902713),(1103,1630365194092503119),(1107,109409125326886),(1118,282270278373146871828672757766),(1147,963203791970159038696253497350),(1180,7583957009),(1181,1085463728604979342),(1182,12322934001327489499206),(1183,196819561537603),(1184,8929174493463661822102),(1185,15302631633),(1186,113813011112078),(1187,1612416773058781282),(1188,7637758287067730985106),(1189,117270269065076169429549090),(1190,3383583),(1191,2629919),(1192,172629432950834),(1193,1040432681274695830),(1194,1396163716999209010),(1195,3221405710),(1196,157236270161942),(1197,1630427867261919311),(1198,932357836364963985),(1199,9187568552323835166893),(1200,19260702768),(1201,3449209),(1202,1117012562409168989),(1203,56),(1204,788210208669253766),(1205,1008908577555570715),(1206,981868289771388985),(1207,3383599),(1208,23623114832),(1209,571996610502402717420214378634),(1210,157786428899408),(1211,428),(1212,8265069139327850340378),(1213,65894168840374084862853258),(1214,180238),(1215,104580127140965141401460814),(1216,8121024568),(1217,3088695),(1218,544750442739634438176733528204),(1219,32438948847642),(1220,8486322008206566809616),(1221,794704),(1222,132506654736553),(1223,1040428282691068039),(1224,594245071879327059109264850984),(1225,127008761258150),(1226,63228831383590),(1227,1121523314097250473),(1228,8486326530506415587462),(1229,208914793373787),(1230,1040455773166362759),(1231,74962256293719262832951494),(1232,8412728727938667241675),(1233,1026937277166174350),(1234,1504252308622983182),(1235,7584153680),(1236,50033618231375),(1237,119860392173706),(1238,1094475876802961555),(1239,111834788989416825252872242),(1240,11142297321521979711530),(1241,15052993577442152669250),(1242,544983387359035417),(1243,188022327369750),(1244,101167351160858),(1245,108205613165563492789141574),(1246,193521630584849),(1247,157236270161934),(1248,842269349062525062),(1249,1360119526280519694),(1250,27649646672),(1251,8043712770668483002454),(1252,1013423728900579470),(1253,8855473083357954695207),(1254,837748700830187535),(1255,837765749099577482),(1256,8120623152),(1257,8523413684433464967302),(1258,2176931999321182937105),(1259,1288082823433101326),(1260,2629947),(1261,18777373906753686220848848909191364623),(1262,1044962122311065775),(1263,6973711533059362496566),(1264,50583642456090),(1265,23623114843),(1266,3514721),(1267,2892097),(1268,3481935),(1270,9187564042676491477199),(1271,3383643),(1272,436899747497394202),(1273,127558851551271),(1274,3416379),(1276,1117025762320228430),(1277,1008886590141939808),(1278,8412728729038447321295),(1279,1040449725382910154),(1280,9150521906047507890285),(1281,3481903),(1282,26391433494542),(1283,1026944424327389391),(1284,64986515114354248252702858),(1285,3288653839),(1286,1445703312900284454),(1287,1008924526245576761),(1288,26297162157928486757777430),(1289,1292580927314640918),(1290,47833453879322),(1291,2547999),(1293,463901001410535438),(1294,3547439),(1295,1040445325121503367),(1296,1040432131183337622),(1297,794715),(1298,3416445),(1299,1121496924475826326),(1300,14315123807345938333762),(1302,508960089508986894),(1303,3416411),(1304,554663029812921475432974958618),(1305,8523220017002955890714),(1306,30789546983438),(1307,67707889606679158632218704),(1309,252231819058135054),(1310,7674777888649368436870),(1311,6510313520),(1312,157234122432534),(1313,8412683685340961161351),(1314,416),(1315,213014),(1316,1044962120432017583),(1317,1040432130981970062),(1318,130305953980587),(1319,486438792501616669),(1320,8892344067255361183910),(1321,103375185313601849316196424),(1322,13208413754460270542886),(1323,3959832618),(1324,63779392733266),(1325,6510313552),(1326,1040455773166624934),(1327,69823804979453883109982342),(1328,100952906816085069752877070),(1329,66196252509633430609363084),(1330,1008926173768187931),(1331,1080966727188471920),(1332,932347939015483531),(1333,9150670557827942449320),(1334,1035930179346415643),(1335,16711983288),(1336,16174882992),(1337,8855446075509857976462),(1338,3481969),(1339,123159933321309),(1340,1080987070167130256),(1341,7785513052),(1342,1288149352678916110),(1344,11585672273262237646895),(1345,968382784086392978),(1346,981898531508961418),(1347,8121114716),(1348,6577274922),(1349,66528037625912),(1350,15906472108),(1351,3375160),(1352,7584104490),(1354,247607957310049706232072323090),(1355,247607957051772772851671777286),(1356,1693419988063002680),(1357,3088755),(1358,6174761019),(1359,1360119526213337102),(1360,199025228611682),(1361,175925551767569),(1362,3959832623),(1363,391843957598208026),(1364,1666398390298755122),(1365,69823804902845401987997718),(1366,1558298803491651610),(1367,1117024664487215302),(1368,136349642858551),(1369,32438814588954),(1370,1116994973847191595),(1371,1085492868750647503),(1372,1414193508872806426),(1373,208915330392156),(1374,1693419988129865753),(1375,13208332681418425950255),(1376,175929981067312),(1377,113648177664763682414796854),(1378,91282754655808581957632014),(1379,15369437304),(1380,30790016974870),(1381,925743),(1382,72543814313632103021019278),(1383,26391433527334),(1385,96218677321870),(1386,3416427),(1388,63228831416362),(1389,132506722107441),(1390,113652309244507547402813512),(1391,886437913989574825051809439842),(1393,131951059410991),(1394,25502294108),(1395,3959767066),(1397,202317723467824),(1398,1040449725315760270),(1400,1026944424931451080),(1401,118211594215559),(1402,1504245711217672239),(1403,32438948700182),(1404,1085485721589465289),(1406,9150670557827942711496),(1407,125359426822348),(1409,208914994700379),(1410,136904500322508),(1411,62129386946607),(1412,11437499272096421175334),(1413,136351858401432),(1415,59379735453738),(1416,1085491219147604166),(1417,5301780497),(1418,202317723664432),(1419,13826056343),(1420,6107389999),(1421,157236001456153),(1422,3547184),(1423,1090003066655023160),(1425,50583642456143),(1426,1040449725516931207),(1427,63225878470682),(1428,2454431560583041301546289728946210),(1429,199019188731978),(1430,125359426732185),(1431,1855615551587426329),(1432,190221619159069),(1433,132506722214096),(1434,3375152),(1435,53331682869270),(1436,1117025764601888824),(1437,1040449725517127830),(1439,7674777888649368625296),(1440,119857236893710),(1441,118211594076231),(1442,1080987069696835665),(1443,1825612478804273427330400673480719),(1444,1288149352678916118),(1446,13577312604388730871887),(1447,61057026490673648194666635),(1448,1085494518957400233),(1449,1585329197751689233),(1450,3547192),(1451,6107389974),(1452,794653),(1455,86446682568592477694132326),(1456,1288077326143430681),(1458,68008497545424204245057670),(1459,114363102478471),(1460,1026938926702125198),(1462,91812912316438),(1463,8486466158589753508040),(1464,1585386929427447905),(1466,1121528813870096557),(1467,936862535705018507),(1468,13208413754460270772294),(1469,116010826260627),(1470,188030850195478),(1471,1121523315976364201),(1472,8560329705974331457736),(1473,127558852821031),(1474,1040455772629491847),(1475,932341341542989959),(1477,62129655382064),(1478,7584096335),(1479,1292624905967648790),(1481,21475827737),(1482,1085497266327126161),(1483,66528037576760),(1484,15089733922307694616582),(1485,66528238960696),(1486,21475827765),(1487,206723823378548),(1488,1121528814205984976),(1489,9187527987483609186358),(1490,157235464757270),(1491,157235464585233),(1492,925788),(1493,8486488679886492393677),(1494,1080966172666880043),(1495,8523377664984039940300),(1496,981899081869263046),(1497,132506722107596),(1498,12618554831199376433222),(1499,66499000698578623949652111),(1500,123623216985055448723996682),(1501,3547313),(1502,6107144206),(1503,16617114724944771795730637837180223498),(1504,113650834045473532595347481),(1505,152227352245898735853383168925775362174209943909848952161568415816),(1506,2621617),(1507,6107553821),(1508,596756620472197869228625821872),(1509,208928684867637),(1510,74962256293719261087293511),(1511,96768432914478),(1512,932325396946477102),(1513,1085491220019650705),(1514,1026944424528289937),(1515,73751411801025943633666201),(1516,5839044630),(1517,109413756493959),(1519,1288079527045734425),(1521,190781442359405),(1523,1711434386572714076),(1524,96768164479022),(1525,1711431086494081075),(1526,8486322025807343861928),(1527,842273746773524627),(1528,8597218666330316988586),(1529,96768768565387),(1530,1026942225773822109),(1531,29922832695026112912244742),(1532,132506990280785),(1533,277330306866150144393750085666),(1535,1666430276203339874),(1536,8265123229806674247776),(1538,75264524642109967228846280),(1539,190221619183645),(1540,891425033308082321392344514600),(1541,1378133375638200343),(1542,1666456668710273139),(1543,1085468127255666827),(1544,62476170260689030679343860028145205314),(1545,1085494518957547718),(1546,1085494518957662409),(1547,14315123789751940145186),(1548,132506990485703),(1549,21476286520),(1550,157235464552465),(1551,14351864157160289263626),(1552,247605539200129040543652315146),(1553,916177787583101432530488442964),(1554,157233317068817),(1555,199018182058061),(1556,136904768463029),(1557,8523382168583667310797),(1558,458800),(1559,8892357587952868163744),(1560,8117553798961654456474),(1561,1612416766616059942),(1562,71333523232276441975726225),(1563,8929061901822569136274),(1564,21476352048),(1565,136905574121529),(1566,1540294300318351379),(1567,9187564032779745624237),(1568,136904500240588),(1569,1121523315976560841),(1570,1044962122311319758),(1571,1540294300586926102),(1572,14942272563556993163270),(1573,16175128777),(1574,2351160),(1575,53199119357155448965939336),(1576,21475270681),(1577,1044962122311327951),(1579,1035945575999725770),(1580,1121530463137489065),(1581,1558298803491651643),(1582,1612351895497400390),(1583,8117409665079062012051),(1584,9187564044322335940742),(1585,15089945614031377539106),(1586,50031738945550),(1587,74962293182698311858643142),(1588,206716307136616),(1589,1237006),(1590,13208413748962376736809),(1591,1040432681274703918),(1592,157236001693710),(1593,6368958896100904042723409526079528),(1594,113808983597131),(1596,125359158288584),(1597,199025229127778),(1598,188030649032774),(1599,132506722107595),(1600,9187564043225576104141),(1601,175937364090993),(1602,136354475983053),(1603,1288079527045980215),(1605,62128917176368),(1607,1121528812259319953),(1608,1338782651207984607975840436797446),(1609,544759813907237043329574289551),(1610,1067467474789310662),(1611,13208332681419164295238),(1612,599232802376341099175820443793),(1613,12322934001327489499150),(1614,14905419600110645796898),(1615,515045625559591137409573855375),(1616,8121114680),(1617,9150404814659709632569),(1618,1666398390298886226),(1620,1085463729074946190),(1622,932356186829086859),(1623,8486322025257252274310),(1624,842269349196734606),(1625,896312544523829383),(1626,1040455770481967273),(1627,1013430876330262673),(1628,1026944420635943057),(1629,968374537145409671),(1630,932341891634348177),(1632,74960263838165128617181336),(1633,981897980947316763),(1634,544755278406032920444406988938),(1635,3959808017),(1636,157236269916174),(1637,69823878784447326914224270),(1638,1121519466946756632),(1639,599232499111764944048062873743),(1640,8412701701392563749003),(1642,968388282986668167),(1643,127008760782983),(1644,3154329617),(1645,1693419988063158328),(1646,21475221521),(1648,1657439569421631536),(1649,132505044328590),(1650,1121528813870399654),(1652,9150670557827942441133),(1654,121510666264714),(1655,1049465171377447046),(1656,584376614251204040031361687691),(1658,126458200121478),(1659,1666395641519857714),(1660,3506273),(1661,113259361722383),(1662,32438814482446),(1663,12322888959833724805134),(1664,936862535235281035),(1665,5301985302),(1667,1080966175620202523),(1669,1585329197751697487),(1670,1657386792527921199),(1672,837768498281513018),(1673,8412526042313250930856),(1674,56826413423925238221193362),(1676,132506721845420),(1677,8523413693231168536710),(1678,102266997956777),(1679,539769060099315557196938428422),(1680,968375087236817043),(1681,1504246261309030447),(1682,16175046832),(1683,1693419988130078793),(1684,1504252308690165830),(1685,72845898136035275971076235),(1686,8966153565948462940307),(1687,9187577558973266985127),(1688,9187519004480523329721),(1690,1040455770549117063),(1691,1585320401255915597),(1692,157234122432526),(1693,56826413423925238221193367),(1694,1035927977571672118),(1695,127558852501670),(1696,8929061901823307538601),(1697,96768768532615),(1698,136905372336297),(1699,75264561576132708304060583),(1700,6789226075725338370219),(1701,1582191371073917348503010435743750),(1702,13577348635934797389872),(1703,13577348635934797389871),(1704,132506655137993),(1705,1121528814205984944),(1706,96768768688143),(1707,794716),(1709,9187564043223428407462),(1710,1558296054712623130),(1711,1085492868750647441),(1712,7637780809464317075622),(1713,136355549880488),(1714,16108036281),(1715,1630362445313171503),(1716,1121523315976298665),(1717,65894353330339971014918343),(1718,1013423729169260689),(1719,1117024664621293736),(1720,9150670554526656102568),(1721,1089998117846769830),(1722,117657945956491),(1723,96768768655499),(1724,1237018),(1725,1085491219280551951),(1726,968389381894627475),(1728,981898531710288010),(1730,8966158069548157690003),(1731,8855364996965891448886),(1732,927841582420713487),(1733,53331682869262),(1734,123159665287320),(1735,2028471242300489109506482273075206),(1736,72846340947976033335107729),(1737,1612351895497400358),(1738,128106460790951),(1739,1121528813870227632),(1740,1067455378080784550),(1741,9150670554525783654568),(1742,132502963716201),(1743,16175112368),(1744,8523413690482456576143),(1745,614091105974070521880817033358),(1746,75264635363083714307678375),(1747,569518312424582741825109966982),(1748,75264635363083714307678358),(1750,1085492868750606512),(1751,1121523862846480534),(1752,9150675058121249792105),(1753,8412526041763293757582),(1754,1116991675178483832),(1756,124836680667683414369230882),(1757,1630356947285434410),(1758,132506722107533),(1759,7600851288121161212048),(1760,63777781989405),(1761,128103306305670),(1762,968375087236792473),(1764,1026944424931418269),(1765,136355684065397),(1766,9150675030637351862389),(1768,8412557571359201657000),(1769,1026919682631073959),(1770,1090003059340124272),(1771,1116992770998689846),(1773,1121528813870252205),(1774,13872496542763753201720),(1775,123615100178949695544115210),(1776,1085463728873414798),(1777,6899906541816393212043),(1778,15975704609030874193934),(1780,68915671629080378624761991),(1781,96218408640561),(1782,4103501831972760588003893858323376422833782818),(1784,8892344071655622312109),(1785,1121528812594897041),(1786,6936818046012461760659),(1787,968375087236792467),(1788,1040432681274720431),(1789,11437499272096421175318),(1790,1121521114201645228),(1791,353),(1793,6107389966),(1795,828762948495548566),(1796,1026919682631098536),(1797,8486430115490425069607),(1798,828762948898177171),(1799,119857236893723),(1800,8080642292017880490119),(1801,1035947768780972122),(1802,1008926177123631179),(1803,117657945169943),(1804,837769589873303595),(1805,1008905284121591904),(1806,1950106471165780006),(1807,963872585039691799),(1808,117659959230487),(1809,810742502202146832),(1810,1035926881885814886),(1811,1085495067438088337),(1812,1396163716999208998),(1813,73450656270314461604733078),(1814,21475762223),(1815,21475287065),(1816,1819518574713471015),(1817,1008919572671488015),(1819,16645005554),(1820,594274089419844137426158207116),(1821,8744693534779314937998),(1823,172627285393455),(1824,75264561576132708304052391),(1825,14942313113000029519938),(1826,828762942857502768),(1827,2434178864865948503441732438204450),(1828,15052993577442286829634),(1830,6863017558368784269427),(1831,74962256293718159898493070),(1832,1040445877024596103),(1833,842269899086766219),(1834,233653469462570),(1835,130304208887976),(1836,932341891634380939),(1837,932345739992227975),(1838,544756488992145071750031548561),(1839,8855270421928506237040),(1840,14351864159359312551942),(1841,1121530463808970936),(1842,1085468127255675049),(1844,1085497267669303441),(1847,1116992772810154000),(1848,828762946549137542),(1849,981863890114289680),(1850,92369178402950),(1851,1121528812326477993),(1852,96218407903247),(1853,1080983767806246939),(1854,2028481148842970340620963707944994),(1855,53332421500945),(1856,792729753094307879),(1858,792729752825872427),(1859,936862535235518603),(1861,123313975794438577060413468),(1862,1292580925569687590),(1863,18777373921608059924081185396179214370),(1865,837766299459616934),(1866,1040432681274704047),(1867,9187564041576979857568),(1869,6899911046515867697290),(1870,1040455772025577647),(1871,891425031574052344718489354278),(1872,8043712753078981705863),(1873,9187564043226247192749),(1874,25233924197),(1876,1121521666642124957),(1877,1085497268072366249),(1878,14942159963120948363279),(1879,1085495068646301872),(1880,1612416770911297606),(1882,109420847483394565394260010),(1883,981902378725490711),(1884,8855279414832968810608),(1885,114855996481561209680584762),(1886,1010267275345448851108805279782),(1887,487304290122605574901487157182466651111458),(1888,24294015011),(1889,1932107468168159302),(1890,12765664862997775466522),(1891,981886985562406939),(1893,1914093070531223622),(1895,16949685320931284633034605010952142854),(1896,13208332681419566997542),(1897,16616688715104353277841031299877453839),(1898,131955220652110),(1899,1117005969499996217),(1900,810742502202245148),(1901,1080962878159519856),(1902,1080966168439021611),(1903,132506721951920),(1904,1026919682966642856),(1905,13208386727914703872047),(1906,927843781712404495),(1907,9187505471138766872729),(1908,981883686357368922),(1909,8855473096552094556231),(1910,86445796998759657125896270),(1911,1080949679992873053),(1912,1711499813621301326),(1914,96768433111086),(1916,8855274888140710928435),(1917,1117015866649149592),(1918,1022435325195247754),(1919,8117553796212875042955),(1921,616566683452012788372642512950),(1922,9150666051479267893455),(1923,8892393620598714802388),(1925,409872651033993230),(1926,157233317101585),(1927,72846304009446391815987376),(1928,91282385720947998554710030),(1929,1026937277166174223),(1930,3959808026),(1931,389297983337239243640005395209081923452934),(1932,1237135),(1933,837765749099544591),(1934,202317723607057),(1935,103367400792108542871592982),(1936,1040455771018895529),(1937,1116994974383554617),(1938,1515568),(1939,990912328840593562),(1940,8486484176278274039822),(1942,1450040),(1944,369),(1945,842273747645841542),(1946,74962256293718160435437736),(1947,72846267097939996992471174),(1948,188022327492633),(1949,172627285393437),(1951,343),(1952,15052930516600733884422),(1953,63228495937586),(1954,517946396499173398),(1955,837765747488931879),(1956,968376736571383955),(1957,1932092074401251350),(1958,4169401059853952229390),(1959,950380),(1960,14795212040019890470978),(1962,1360149213027319846),(1963,11677589519),(1964,8855405529915917942896),(1965,5838921754),(1966,7583760431),(1967,6510206993),(1968,185),(1969,62870636662092568835793031),(1970,28790497371),(1971,569508639874179046496250413171),(1972,55616380669045303061651592),(1973,968376736504135827),(1974,1085494517749383337),(1975,363),(1976,950385),(1977,359),(1978,72846340857894143169798311),(1979,1089987120515678387),(1980,1585329197751697425),(1981,193521630584911),(1982,991287),(1983,1712225),(1984,123623216890473809235386382),(1985,213006),(1986,68915745429563624255717533),(1987,1558295504352829499),(1988,856720401243530424248489656346),(1989,884828),(1990,123314603015258981840576578),(1991,315),(1992,6510215197),(1993,925713),(1994,56630687948822),(1995,66528171884636),(1996,14316114619606535258129),(1997,117269494288329120636485649),(1998,8855238887383789076534),(1999,63779392774226),(2001,1080983769819512859),(2002,1080983767806246934),(2003,53881036300335),(2005,8855419003328787046479),(2006,117570803266390011985125382),(2008,1085494515534741673),(2009,1080987069898653840),(2010,24294293571),(2012,21475237929),(2013,50031738937369),(2014,30239791194126),(2015,30239925411854),(2016,277330306866150144393750110242),(2019,8892357563211104788655),(2020,596756014607177867081553363110),(2021,916148777569752264777151397938),(2022,1035951067315855456),(2023,202317723467823),(2024,12766263911571834994767),(2025,1121521666641600657),(2026,981868287690989591),(2027,450585),(2028,981884784526180375),(2029,66497856833785376934101137),(2030,1116994972370288697),(2031,113259563843727),(2032,8855446081557708406826),(2033,1117024661197946937),(2034,981868287690743863),(2035,21475827767),(2036,1441288234830872631),(2037,1080977167783157775),(2038,1288108115019358233),(2039,64987511238522682488291475),(2040,981897974974750798),(2041,1540287703248683087),(2042,111230030769504917283151920),(2043,2957639),(2044,515043206896254627164032450700),(2045,74962293209726507833549008),(2046,1504280895925338182),(2047,8855274878243026100282),(2048,16107552912),(2049,15054128486197920129090),(2050,7584047133),(2051,63228026216470),(2052,238060374720559),(2053,1441288236308021295),(2054,233653469462602),(2055,10552357351062059540494),(2056,916148777938741191646431281202),(2057,19261038684),(2058,1035930176594927674),(2059,136128400686889749762659555718424179056646),(2060,1932087675817869326),(2062,1026944424931451033),(2063,1558295504352788539),(2064,29058523153),(2066,109416642148230388211515466),(2069,1666398390298886194),(2071,932345739991900206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d613c8d95087d 0x16b61b8876b1559 0x16ca05ac0b50c55 0x18461ea85d1086a) (w 0x30723abc08312ad 0x234632476b8212 0x84c10385ba913b 0x84e1f68d28840f)) (q (w 0x22d22ddc4f51ac5 0x142449b48cb9fae 0x1abc391836f0642 0x246445a88cb1066) (w 0x3d8474a48b580ea 0xae2c0802b116a 0xa446d887011021 0x246449388730fee))) (q (q (w 0x1c06221802b00ea 0x249c5968b2f1065 0x20ca3fbc0751232 0xa4419688110e32) (w 0x249c49b83d9163e 0x1abc3d580751232 0x3dc21ecc02b1266 0x16dc3e08ae50cc2)) (q (w 0x1abc3eb892510fe 0xdbc33783250f6e 0x1c8c1ec85091066 0x1d448c89330d5e) (w 0x315c1ef88ee87b3 0x18a42fc84110d22 0x1424306802b04fa 0x2c1427a86af0fae)))) (q (q (q (w 0x24642c383d9124e 0x1c7a1efc7b700ea 0x6742fc81010d0a 0x2cbc1c3883315fa) (w 0xf6401587d70fee 0x24dc03a89190b0e 0x1aa4080c6af07be 0xf645d4893287b3)) (q (w 0x1c02080c1010a5e 0x40449986af0f56 0x23fc398883287b3 0x11ec3fc88ef165a) (w 0x16144a183d908ea 0x1d448c89270202 0xeea015c02b125e 0x263c52481ef197a))) (q (q (w 0x3a541638fc680eb 0x2dd41b441019bf2 0xf6678b819286d3 0x147c1d387cd1031) (w 0x295444d825b0d06 0x8f40de87390786 0x17d416e865d0402 0xbac54589a70c2e)) (q (w 0x208440b85c10bf6 0x1abc3d583ff1056 0x20d43f587a50f26 0x208c1f983e109ea) (w 0x20c21efc82d15fe 0x13d420883df15fa 0x208c5038aff09e6 0xf7e41784ed105a))))) (q (q (q (q (w 0x1a0c41389bf103d 0x281c21e80830d02 0x1b5c276882d1046 0x2de21efc3df0d2a) (w 0x281c3f587930fa6 0x20d4276882d1046 0x194c7a7461789ea 0x20d457e85f90cc3)) (q (w 0x9f412d8ef48d53 0x8fc0e983c30b8a 0x16ac5bc85f1043a 0x1e4c3d286df1512) (w 0x195c32a83e10f56 0xbac30b86af0fd6 0x162c35488310b82 0x20ac41783df0056))) (q (q (w 0x13d441a84f309ae 0x208c5038aff07fe 0x3c3a1efc4ed105a 0xf7c4ff83f10b02) (w 0x2bfc41184ed140e 0x162459545c5905a 0x1e942e28831155e 0xf841d984f50fd6)) (q (w 0x13b450383df13fe 0x19c21efc82d1046 0x226a2e2c653017a 0xe5457a83a713ba) (w 0x27a433885bf0b66 0xf9c35787eb0f8a 0x163441386531942 0x20d434186850056)))) (q (q (q (w 0x3c1a30bc3df09ea 0x1a342df88310bf2 0x195e41686711ee2 0x194c354c6810055) (w 0x13d441a84ed0cae 0x195e35787d70f8a 0x1fac1ca89e91a51 0x1b7e3068455133e)) (q (w 0x2054380cbd50fe1 0x20b41128787011e 0x2f8c291408f87be 0x56629e8a4f02b2) (w 0x191444e83190201 0x56440a870102c6 0x207c343808f074e 0x195c41383e70c2e))) (q (q (w 0x20b4276848107be 0x1b7c3d2895a82b3 0x20545ea87f10fd6 0x56441885fb149e) (w 0x207c32b882707ce 0x13d4279882d0c2e 0x19746f6415987be 0xbac22687ab05ba)) (q (w 0x17ec4d386af1302 0xffc4158821102e 0x17041ef882d15fe 0x56441784f5106a) (w 0x130434742eb9062 0x1ebc31d82b31652 0x1f143eb87bb0ce2 0x194c35787e914b2)))))) (q (q (q (q (q (w 0x208440b802b0b16 0x113641a882f07fe 0x37c46cd81530c55 0xdc4047827d074e) (w 0x1a543968681104e 0x13b4240881f089a 0x20b457f815905d6 0xf9c806408f89ea)) (q (w 0x209c3f585f90b16 0x1a0c3428afd0056 0x5641ef84f3105e 0x20b427682eb0902) (w 0xaa047c4f5011e 0xa0c3f841538d06 0xbae1568df882b3 0x389a1efc58b113d))) (q (q (w 0x14cc514444d853a 0xadc52b46178a62 0x1fec04688a48caf 0x204c04688f08cbb) (w 0x20c408988b28d03 0x228411289d48227 0x1b7e1d3883d0ff6 0x3a7a380c10f011d)) (q (w 0x10fc67d47318f2e 0x11d421e47878106 0xe241e9806e8f83 0xacc1a9406f8bca) (w 0x1f4e08e818c8bcb 0x632380c7011c2d 0x32b23fbc4f5188e 0x22641d9877900c2)))) (q (q (q (w 0x9ec11987789023 0x3ac5a148199ed6 0x20ce11981b5132a 0x21ce13e8f251e91) (w 0x1de403088a71959 0x74c419827710e6 0x24c4341802b1032 0x2a146c083bf1022)) (q (w 0x1aac0ca8083195e 0x2c003814f12ee 0x1862d2817101c6 0x28844808f5b116d) (w 0x3a403089311132 0x2e1a030c14f01c6 0x1a52071c0a91d42 0x160413940e98e22))) (q (q (w 0xf843bb843884e7 0x1fac1ca87a51656 0x346449a858b132a 0x79c136820d1262) (w 0x1a0c015827303a6 0x71456980a51026 0x2a8c22d848283cf 0x204c32c865b0476)) (q (w 0x29431d8db5126a 0x7e415682c91f8e 0xd8c45b8bed195e 0x220c49488df1bea) (w 0x169400381e71256 0x184341802b0b16 0x1fa43dd86950e5a 0x3e1211dc6af0f56))))) (q (q (q (q (w 0x332442987b704fa 0x1a14487892b0106 0xefa139c6950dae 0x2a146c08db51a42) (w 0x8ec1398245195e 0x2c00381e70b4a 0x474019423b8d0a 0xecc22dc9010067)) (q (w 0x22dc1398685150a 0x2c0f383591bf2 0x116a241c23b1262 0x22dc37d80ed1676) (w 0x24c42418df506c6 0x18400580070476 0xb2c16483428477 0x36d413982448687))) (q (q (w 0x8ec1a1836305ce 0x1de2030c06103ce 0x2cac49a40e381c6 0x32b421f847507c2) (w 0x1fac1ca891b0f4a 0x1fc2c58995016e 0x8ee05380051262 0x16cc21f86211add)) (q (w 0x7bc01988b684e7 0x396413983b31202 0x74c11d81e70b1a 0x18407180a704f6) (w 0xce34286830056 0x2962030c74f121d 0x1e942f88b230d12 0x84a071c3e70fd6)))) (q (q (q (w 0x1bb41d08735192e 0xf9c544822b0dde 0x3fea0f3c7e90f22 0x2ab4030891b0886) (w 0x24040f3804d0092 0x38c24e8497092a 0x24d42fc86010c06 0x1dbc3d283df0be2)) (q (w 0xf9c4bb87eb1512 0xac342858b121e 0x24a446f89310d06 0xcc47882590696) (w 0x110c22a8a0081c7 0x79e4878061161e 0x8ee050809d0ef1 0x9ce49585010e01))) (q (q (w 0x2c8c49884c51f3d 0xac2c684951d3a 0x28a413988b70d06 0x8442981610d2e) (w 0x10c46648ba7072a 0x27a435589351236 0x115422784530892 0x1fac4bb8b131076)) (q (w 0x220c49488df00c2 0x23c4041890f07ce 0x34b401542738d0a 0xea42d284010687) (w 0x237c59184d91202 0x8408488831252 0xf9c3f589e90862 0x14e451443a991e2))))))) (q (q (q (q (q (q (w 0x1a8c3a083a9080e 0xf0c01081610d2e 0x27a43558431032a 0x1843f5897712fa) (w 0xf9c441892911be 0x8ec06488f1121e 0x20c34282731026 0xcdc1998e0880c3)) (q (w 0x22dc41a82cb061a 0x424495811d0222 0x1cec7c088528477 0x24d407785c301ea) (w 0x18ec316848f0986 0x16a417e85bf0c7e 0x20c1ca84350b5e 0x1de4441892911be))) (q (q (w 0x20d408480a70152 0x11ac27d4273821e 0x9cc21c85fb126a 0x20d41b0826b1256) (w 0x1e447b588b7021e 0x25dc35587e90f76 0x17cc20285f907c2 0x162c54487eb0f4a)) (q (w 0x240452e89310056 0x29c05487790476 0x1a0c2c6826f045a 0xd740308033043a) (w 0x20c4be80610066 0x52c71b82f28477 0x27843eb8bea84e7 0x19a17ec6af0e2e)))) (q (q (q (w 0x11405980f10d66 0x1a445e584910482 0x301c3db817b02f2 0x1f5c36587230a7a) (w 0x33245228a2f0d5e 0x45c4bb86ab17be 0x3e0a022c157148e 0x2c6445d40678132)) (q (w 0x242a059c06711c6 0x3702078c8051f26 0x194c52c4179892e 0x10b2186c49702f7) (w 0x25d460e433787c6 0x2745a743a988a6 0xfdc5fa8efe87bf 0xb5631782d487c7))) (q (q (w 0xaa163c2c70055 0x193c01544018cca 0x116e317858e880b 0xaa241c62f0b19) (w 0x192401544d98c9a 0x163e320802a8b1b 0xaa169c62f05a5 0x12b401544a7894e)) (q (w 0x12d631784b4895b 0x12f225cc62f0971 0x12cc01544bd8c5e 0x190631786868967) (w 0xaa168c62f05a1 0xb3c01546498cc6 0x19363178c36859f 0x351a327c62f199d))))) (q (q (q (q (w 0x18bc6e546638c5e 0x1a0e3178dd48ccb 0x19a2343c62f1b99 0x18bc72046698c5e) (w 0x1ace4d6802a8d13 0x392365c62f1671 0x18bc38f40e58c5e 0x1c7e31789ae8ddb)) (q (w 0x20e215fc62f057d 0x18bc336474f8c5e 0x1dde31789408cdb 0xaa2e4c62f0b91) (w 0x18bc35a48119c56 0x15d631785748d6b 0x27e20c8c1910055 0x18bc4af48198c5e))) (q (q (w 0x20e63178d409067 0x41a439c62f1931 0x12ec01541078c5e 0xd061a0802a8977) (w 0x3f2a42ac62f10a9 0x18bc44a487f8c5e 0x22663178d72912b 0xaa272c4e50055)) (q (w 0x18bc80848a79b0a 0x147e28f802a916b 0x1bd22b7c62f0add 0x18bc7bb46f58c5e) (w 0x1ed631787b49197 0xaa2f1c62f0bc5 0x18bc139402b8202 0x9ce80e87188203)))) (q (q (q (w 0x1a7c1a7823d06e1 0x1cb418e831b05f2 0x66c531434f8d5a 0x191e29e86468c5f) (w 0x3238ccd9d0ce5 0x30b246ec299052a 0x2c3c45248ef9136 0x1ed60f787b491ff)) (q (w 0x24363f5858b1ca9 0x384c2f9491991d6 0x24963f587a5161e 0x1a32493c21d0bf2) (w 0x17cc80a8a570c66 0x1abc3f587d70f4a 0x8742fc89270d0a 0x18ce2fc821d1232))) (q (q (w 0x2a34296838d0971 0x17c00582490c16 0x3a74273864c924f 0x8d4005848303de) (w 0x28243da492f8492 0x3e40c347b583de 0x339413488509267 0x233432b88b6926f)) (q (w 0xee01d85b49283 0x24bc49b86611281 0x17e43208609124e 0x18cc2418a4d043a) (w 0x16d2330c249046a 0x33ea493cd990c3a 0x29dc7c5492f9ff2 0x13dc1a281029283)))))) (q (q (q (q (q (w 0x204a081c45b1282 0x226c4c088f103ce 0x61c07f8ff9125e 0x395c1d386850206) (w 0x346c2df85d50c3a 0x15240fa89d30b6a 0x18cc241821d0bf2 0x15402f800b000a)) (q (w 0x8cc1ae835b00b6 0x2a3420b838d0c16 0x40e12486610c12 0x187469f81d3159d) (w 0x68c1d380c104fa 0x8cc02d8055043a 0x105c73a85a1185e 0x120c0818b510c16))) (q (q (w 0xe3400286090c66 0x79e1248661151a 0x79c28481430201 0xd741ad85a1185e) (w 0x395c546838d0c16 0x18cc241810316a2 0x50e12486610c12 0x50c34285f91281)) (q (w 0x16c43c341438cc2 0x287468c80c104ce 0x74c567869504fa 0xba4020830f074e) (w 0x395c0a1818701fe 0xe1c20b810316a2 0x8cc3058a8d0c12 0x16c330835b06ba)))) (q (q (q (w 0x874002805f00aa 0x15631984830492 0x2dc40d18c2f1c29 0x19dc030405b8182) (w 0x1a14020889b00b6 0xd841ad89331a6a 0x3e5c7e8881880b7 0x25dc3b78a7714f6)) (q (w 0x1840808c2e80c3 0x1e942fa805b01ee 0x1fa43f589e512c6 0x8742fc85a112ee) (w 0xe3420b83870d0a 0x16fc1ae87b5126e 0x187469a81b51266 0x8dc01d85d51cae))) (q (q (w 0x107430486330906 0xd841ad860b151a 0x15612480550472 0x395c6cd82c71a91) (w 0x8e42d08c0f0056 0x9243048153046a 0x1f142df867680b7 0x18460d8d1880c3)) (q (w 0x1abc12486090e46 0x17e419088fe80c3 0x18418c805b043a 0xc8445440ff80aa) (w 0x18418c805b01fe 0x243a02dc0550d52 0x17e402d88f1161e 0x16e02a86a9043a))))) (q (q (q (q (w 0x18625d820b09c9 0x100442882a71cc5 0x105c11a8e771cae 0x924304805b151a) (w 0xdb207fc05502a6 0x1cb413e861d1876 0x3fc0fc86951b32 0x1842008239000a)) (q (w 0x54c11a8e771cae 0x182402d8a8d082e 0x15602a86a90492 0xe544e38ecb0fd5) (w 0x3174664884c80b7 0x1a543f586d70f26 0x406512869081ff 0x39dc72b893301fd))) (q (q (w 0x20c1ca841d0c16 0x16c1ad8361036a 0xe1c5b383bf09ae 0x10f41358d190b7e) (w 0x8e43428153046e 0x1044434846b08ae 0x92454685a1071a 0x226c4c0410380aa)) (q (w 0x3fc0c380f50287 0x282402d81030476 0xe1c30583bf09ae 0xe344348395083a) (w 0x6d413780830b42 0x54c342836116ce 0x16fc11c835d06b6 0x104421e826b1a32)))) (q (q (q (w 0x2a342358457046e 0x403a02dc24900aa 0x65c42281091442 0x14f434540ff9992) (w 0x1d9409b88450ca6 0x3fc36786d1144a 0x288475b40ff82a6 0x1d9426f41038212)) (q (w 0x271c08181970da2 0x8ec72b893301fe 0x16944b98937131a 0xd6c1ae848300b6) (w 0x6d41b0868502a6 0x8dc1ca808304d6 0x21a421e8b670472 0x11ac208841d08ae))) (q (q (w 0x16843058a8d071a 0x16e02a82490bf2 0x231a07fc9951099 0x16c30441b5932a) (w 0x17046c9405b8492 0x31047a8875a83cf 0x1f220fac18f093e 0x3b8c45042358106)) (q (w 0x11747474237918e 0x23045c688ba8493 0xc7c7a244179192 0x261a305c8311166) (w 0x226c650461d856e 0x226c27b88aa8c67 0x22dc41e8ca116b2 0x1a2e5ac883c8cc3)))))))) (q (q (q (q (q (q (q (w 0x1a2c45584f50cc1 0x1e1e1c38efa8cc3 0x22823dacb8d1165 0x1aac41e86851482) (w 0x25dc3b38c471152 0x22aa3e4c661031a 0x3882422c83d16b2 0x19843e488450a12)) (q (w 0x22cc23d862c8cc3 0x1a3413e860f0bf2 0x11ee59685bf0f6e 0x1984319c633116d) (w 0x19c434588ab08f6 0x1f5c33088b71bae 0x11ee45786af0f8a 0x22bc2808f711165))) (q (q (w 0x328444d865308f6 0x5bc45246618cde 0x1fec58d8c1d029e 0x1374454848f1fa6) (w 0x25dc3558767188e 0x6347108559103a 0x22dc27a8b050a12 0x5be23d88af0cc2)) (q (w 0x5bc330ca231155 0x6540258ec48d17 0xf0c30b869702c2 0x45c08d898b1aae) (w 0x25dc3b786ab200e 0x1a1434588a88f93 0x22cc30983708d17 0x22da309c6af0e46)))) (q (q (q (w 0x211635787c518d2 0x16fc3098adb06e1 0x1dec4b88443108a 0x5bc45586af0e46) (w 0x211603b8b2c8c27 0x2b0a428c1531141 0x227a47fc6af0f8a 0x22a2109c213179a)) (q (w 0x23fc109892f8d52 0x5bc45787eb0f4a 0x121c23b88a51166 0x3f4c65c844307ae) (w 0x38845ab4213915e 0x84c2c385511152 0x67c4578cb917aa 0x24ba109c16f10a2))) (q (q (w 0x84c3fd864502c6 0x5bc0a988a102de 0x214660c8c128427 0x2b3a47fc22f1cb1) (w 0x8b45f6494183b2 0x1b541b7495b838a 0x25ce1908b9a92bf 0x221a094c12913f5)) (q (w 0x27fc64249759596 0x216a4c3c46b0a92 0x138c1f1852d02d2 0x2d9c24189871756) (w 0x15541f8846b10d2 0x11ec4578387071a 0x13ec319498782de 0x3862319c8af1882))))) (q (q (q (q (w 0x315c1f08ad90d0a 0x9644c388b10c66 0x261e3cd8adc8c67 0x258c33883c71821) (w 0x1fa44c584070a7e 0x152445b8dd71aae 0x22ac45188ad0b4a 0x263e24188b302de)) (q (w 0x22cc4c78f7f0c65 0x18ce12c816f1156 0x269e0b78f7f1155 0xf8459586311ee1) (w 0x294c42d81690a5a 0x1d9c4d385a51ca2 0x1fec5228ad512ee 0x1174514872f08c6))) (q (q (w 0x22b44c584070a7e 0xf8c620818d1146 0x11ec45783930996 0x5bc4558d570a5e) (w 0x8a41f746318842 0x22c469e890d0be2 0x145434288a10c62 0x1d145228ad50bf6)) (q (w 0x101c29f845d1452 0x22ac210898b1aae 0x18c645188ad02de 0x34f4486874d0be1) (w 0x22cc3a285fb1162 0xf04621840f1452 0x229445188ad0712 0x23dc51443c18906)))) (q (q (q (w 0x34f42d4839b0746 0x2ecc2df85d11746 0x18c445986851142 0x216445688a50782) (w 0x262c20389a71146 0x291456a87e90f22 0x31040c689770d56 0x14fc457850b103a)) (q (w 0x22ac51188a91aae 0x34f40ff43c182de 0xf52207c8b1073a 0x103c3578723178a) (w 0x112c45987390f36 0x22b429f83c108a2 0x355c20389a71146 0x1e440b788ab1316))) (q (q (w 0x31040c6866f0fd2 0x131452c43c1915e 0x125c529440f8926 0x390c6eb89868927) (w 0x18c645b88a3115a 0x34f21e0c3c10c25 0x22c23a2c975131e 0x184c337898f1786)) (q (w 0x2b543f487bb0f22 0x390c3cd8745148a 0x229422583850eb6 0x22a444389750c66) (w 0x14fc456898b1446 0xffc0b788ab1aae 0x365a319c8a30782 0x114c45987fb053a)))))) (q (q (q (q (q (w 0x216a3a2c8a508a2 0x3d8c3a6c16902da 0x1fec14e819b1cba 0x14bc5c684531166) (w 0x216e4c584431aae 0x65439d811b1731 0x20c29f845f09be 0x10e421e87fb072a)) (q (w 0x216c45283f112ba 0x11ec4518859115a 0x1a2c450863307fe 0xf041c683870a1e) (w 0x1aac3f487651aae 0x6344c5844312ee 0x3b12287c16f1156 0x8408b8a291f5a))) (q (q (w 0x380c29881630786 0x143c4548bb5200e 0x29144c58765145e 0x22b40c68d570fd2) (w 0x5bc45588a310b2 0x1a2c45083c107fe 0x149431b8a888a1f 0x58c024804b06ae)) (q (w 0x380c5228a2f13ea 0x26cc7cd8d4a86af 0x42c1ab86a30d2e 0x380c5ab8531021a) (w 0x21644568d571316 0x9640b788ab1146 0x207434588a10c66 0x1d121abc50f09fa)))) (q (q (q (w 0x400a3a2c4431856 0x42c45280930d46 0x6540c980131c22 0x2164456814f0e9a) (w 0x18cc1e0847b1146 0x22a428784fd103a 0x1dec0b788ab06ae 0x1d364bb86ab0d5e)) (q (w 0x8e413a80250181 0x1dc050829d1be6 0x3d7c5c687fb1166 0xe1c0028e11114a) (w 0x964c58443071a 0x39dc14e81f90f59 0x22941f8895c84eb 0x9d613a88b3171a))) (q (q (w 0x22941f88c310871 0x9413a87fb08a6 0x262c22187450e9a 0x13f41ab88a90aaa) (w 0x5bc455847b0a1e 0x184c34586330782 0x9d626584b4804b 0x22aa1abc2e105a1)) (q (w 0x12d21e0c8a50f6a 0x365c1c9447b899a 0xf545a244cd8a1a 0x4246f2450d8886) (w 0x184e4b2891a8a1f 0x116a319cf4b12ed 0xf9c487468b871a 0x3f9c4f3857a8e8b))))) (q (q (q (q (w 0x1ed62fd890c8e9b 0xa0c31684871c45 0x7340e481cf04fa 0xa1449185a10b3e) (w 0x311c0a988c490b7 0x2a3c4a6876112b2 0x20b418c886b0222 0x241c2848a6f09ea)) (q (w 0x221e0e781cd0392 0x54c47bc58b0619 0x3894443892b120e 0x7240e781cd10d6) (w 0x21ac47b8e2492eb 0x23de0e481cf039a 0x212c297819d04a1 0x38460389e101d6))) (q (q (w 0x1014416848f096e 0x28bc35582ad1636 0x29144bb871711ee 0x21ac4ba88c502c6) (w 0x241c1c885a30b3a 0x7240e688871256 0xcb441640eb839e 0x24ac2e084f70cee)) (q (w 0x1fa44b180eb110e 0x73c0e481cd1c4a 0x212e13e8d9e8b83 0xdcc19684f71059) (w 0x1cb42e089231096 0x221c49580eb0d2a 0x367c24382a281d7 0x167c0e681c90c46)))) (q (q (q (w 0x85440545a18b42 0x9944f98d228b83 0x110c2e082cd0132 0x27741d3885b0722) (w 0x992166c59d0b3e 0x167c2ce80991706 0x3040d080268723 0x7340e482a51c72)) (q (w 0x9c02b83fa804f 0x20c045843d1c46 0x16d42d981d304ca 0x27a4166839111d2) (w 0x216c2d087eb1406 0x167407589dd074e 0x73c0e4859f071e 0x13dc3f74027839a))) (q (q (w 0x13d4651830300af 0x22bc0e681cf0392 0xc645378ca281d7 0xa960e681c9039e) (w 0x2742123c509048d 0x91c49588af1096 0x38a407588f8859b 0x9c45782a501d2)) (q (w 0x169c332867281d3 0x13841ca85b91c4a 0x7242ce81cf092e 0x74c495859f039a) (w 0x2312075c76512c6 0x241c0758153190e 0x73c0e6886b023a 0x1a5436b87e90392))))))) (q (q (q (q (q (q (w 0x9c4578247054a 0x15e013805701d2 0x58c1b68a0b0331 0x241c02b8153118a) (w 0x1abc39180e9054a 0x16d448f4057804e 0x167402b86871bba 0x73c0e482a50b3e)) (q (w 0x258c07481d3039a 0x248c123892b0fd2 0x26e2013c027059a 0xa944b340578632) (w 0x1a1401340e985ea 0x74c0f38ac681d7 0x1e444258e4d1246 0x259c3f487b70632))) (q (q (w 0x167c2ce89dd1c4a 0x73c0e680e9115e 0x1eda074c0eb0392 0x1aa407483a710b6) (w 0x16046cf4027804e 0x3ae18c8e4c81d3 0x1bd20ccc321172d 0x4bc2e44247825e)) (q (w 0x16dc3c08e48854b 0x235c43a85930bf6 0x3a449180271226 0x9c489817506e2) (w 0x1c8c3d580e91246 0x7340e48e250d5e 0x2b2c1d342cd839e 0xe3e074892306db)))) (q (q (q (w 0xbfc18c867f1945 0x7242d186950e22 0x16d40e981cf039a 0xadc457859d0b3e) (w 0x16741c789dd115e 0x72616688c50b3e 0x2ea429a86a9120d 0x3a449180271226)) (q (w 0x1a1448340e98392 0x3a401389130a6a 0x9c6ab891281d3 0x1a1425e402781d2) (w 0x58c3b640e982a6 0x132c78941c992b2 0x736013810912fa 0xe540e7c48f0c65))) (q (q (w 0x39c08480e9031e 0x15f2074c1cd09d2 0x65a0e6c8071ce6 0x2a12166c1090106) (w 0x12e4354438f8106 0xc3a25bc4b70723 0x157c5a944bd8632 0x268a2afc46315d6)) (q (w 0x164e01384e709e2 0xa1a202c20b0809 0x366a143c9cb04b6 0xe4a2ceca6b0c0e) (w 0x9c27d4393804e 0x167e0138a0689f7 0x267a2d0c02715fd 0x9c24045a3804e))))) (q (q (q (q (w 0x169e01389a28903 0x2cb22dcc0271609 0x9c3ec45c1804e 0x3e013800e8b93) (w 0x1b8a006c0270019 0x9c6204665804e 0x1b8e01387f88d0f 0x250a3b6c027185d)) (q (w 0x9c5fa47d9804e 0x142e013850a8fdf 0x290a3fcc02719a1 0x9c35d480b804e) (w 0x20b6013887c8d77 0x27f2425c02716d1 0x9c55b485b804e 0x21d60138c7890d7))) (q (q (w 0x374243ec0271a25 0x9c6f44887804e 0x23160138cf0915f 0x32e246bc0271d51) (w 0x9c70448e9804e 0x21a6013886891ef 0x2682408c0271021 0x9c6c848f9804e)) (q (w 0x244e0138af0920f 0x155a48fc0271b91 0x9c7734557804e 0x24ae0138d5e9247) (w 0x3e124a1c0271b65 0x9c2804975804e 0x263e0138ee08a03 0x11ca1eec02707b9)))) (q (q (q (w 0x9c2194473804e 0x267e0138fd28867 0x374a3bac0270ee9 0x9c7e449a1804e) (w 0x269e0138fc69347 0x2f524d6c0271995 0x9c1e849af804e 0xbe013802e87a3)) (q (w 0x368a378c0270de1 0x9c3f649b3804e 0x179e01385e68fdb 0x3a5a2a7c0270a9d) (w 0x9c13949c7804e 0x27560138dac84e7 0xaa037c02700dd 0x9c1f1402b804e))) (q (q (w 0x237601388dc87c7 0x21120fac02703e9 0x9c2664845804e 0x133614a8c34804f) (w 0x259c3db84c51c8d 0x4f2262cf711752 0x2786203813b202e 0x1aa19bc337085d)) (q (w 0x22be0e58335115e 0x26f24f5c4e319e9 0xbec61649f39bfe 0x27e67b78b2a93ef) (w 0x32924fec37b06ee 0xe9a500c37906f6 0x22e41bd83771f4e 0x18a420884fa940f)))))) (q (q (q (q (q (w 0x35542184a1993fe 0x25dc5448751043a 0x28ae1bd837706ea 0x17e44e88ba111bd) (w 0x2b542158fb50886 0xdd44bb8a450ea2 0x28ae515827d06ee 0xdd44bb875115e9)) (q (w 0x290e1d38a3986ee 0x1a1a515c8cf1456 0x38bc4104a4d9902 0x1cb442088d50a02) (w 0x1d8c3b4853d0a6a 0xddc1ba811d136e 0x293e34288d306f2 0xc845008a9b0ced))) (q (q (w 0x314c38985bf11be 0x120c5158a4f11a2 0x2f140134a0182a6 0x142473184d31896) (w 0xdbc18c832111be 0x1da43968e2f1042 0x9e26b811d136e 0x30ac0418f0b11a5)) (q (w 0xddc27d846b081a 0x237a269c3b306f2 0x192c5fd89630cee 0xabc13e82890da2) (w 0x3efc7de89d70ffe 0xdf44308083014a 0xc7c50385a50c1a 0x9c46884d31042)))) (q (q (q (w 0xabe5158a011172 0x53c0aa8cc51081 0x110c23c8b37034e 0x10fc3fc84d109aa) (w 0xabc42585a7081a 0x72446983b311aa 0x20841bc8377021e 0x22e401388d109a6)) (q (w 0x2c42157ca2b1402 0x72446982af11f2 0xddc2698821021e 0xecc50088b906f2) (w 0x9e515802711a2 0x7263f781690305 0xabe1bc8377203d 0x5ea269ca39119d))) (q (q (w 0x18ca0bdc37906f6 0xaba368c37906ea 0x13f45be42af8b06 0x1fa43c885af05f6) (w 0xc8418f88df1042 0x9c46c837b06ea 0x1a54396876506e6 0x16a42df862504fa)) (q (w 0x17e41ba87e90f22 0xdec3f587a50be2 0x9e1bb802711b2 0x136e1bc837509b5) (w 0x9e01389fd11b5 0x22e22c1c52f0af9 0x1aa44698153055e 0xde41bd8f42855f))))) (q (q (q (q (w 0x1fe61568625855e 0x1fa415687911375 0x9e444548418c4a 0x74c3db827d04be) (w 0x25f43c880830b5e 0x23641bd83750fd2 0xdd446c88410212 0x210601388a306f6)) (q (w 0x237a45cc7d913fd 0x27f446d871302f6 0x1c4e15784831082 0x136e4bb876709b5) (w 0x134c38988d391a2 0xdcc73c819689a7 0x28d2389c72d0dae 0x24ec3ff48f98106))) (q (q (w 0x24f4229808311b6 0xddc1ba842b0862 0x228c0f788d507da 0x2104269888b004e) (w 0x222c3fc8a2087db 0x9c451884109a6 0x1b4444c88d08ff3 0xfb446787f90212)) (q (w 0xabc269888b03de 0xfb642080271146 0x134e1d984ed0b4d 0x3d744c082db1f81) (w 0xcb43128a59185a 0x13d427b88df1042 0x21841bd84db11a2 0xfb4157837d06f2)))) (q (q (q (w 0x5ec15743798b4a 0xde61bc888a82f7 0x11d431185f91f69 0x13d446f437d87da) (w 0x16fc1be88db16f2 0x1fa456a8791127e 0xfb41bd8375148a 0x233a1bcc37911b2)) (q (w 0xde646983791486 0x236a0bdc17b11bd 0xddc2418ce513f2 0xde40f782af06f6) (w 0xabe0bd80271146 0xc5c08484f516f9 0xab43c885af03a6 0x25dc31287e90ece))) (q (q (w 0xdec1ba82af11b2 0x9c451817b07da 0x22bc0f488f6804f 0x7a62718d6a82f7) (w 0xabe04981610329 0xdd6013810b1bbd 0x64a1bbc92b0c51 0x2c6c4704379989a)) (q (w 0x25840ca437b9046 0xfb653388c886fb 0x136e13f82810d49 0x3d5a311c24b0555) (w 0x1896041886712d2 0x64a368c47919a9 0x363c26e47f987d2 0x201c7c989168fff))))))))) (q (q (q (q (q (q (q (q (w 0xecc3e1818c9043 0x4b42634841872a 0x22cc7f3893490c3 0x1abc391900a9117) (w 0x19c0268c1e9133 0x42435d48a3804e 0x233e08e9006915f 0x171c33848d191fa)) (q (w 0x234e3bb852c8b8f 0x21da46ac297187d 0x23660d581b11da2 0x55402bc05712cd) (w 0x237e0138bbe91b7 0x63a49ece0d1c99 0xe8e1ca83a31afa 0x1a5c3cc8f991d3d))) (q (q (w 0x74c2d783a30d36 0x9c0648b7b127a 0xc0450b81928747 0x27c2d08fb2927f) (w 0x2bb24b0c4410872 0x13f4782478d8f1a 0x8046288a949303 0x1a5439687b706de)) (q (w 0x9c464892110f6 0x1aac12e8d38936f 0x23244bb87b715ce 0x3b4c69c49bb909e) (w 0x1aac159823d0402 0x1c5c57389670f6e 0x248443d8977148e 0x27e6013884f1192)))) (q (q (q (w 0x5c40a780c90d52 0x80463949fd82d2 0x1cb4356837106de 0x9c0438f9a9403) (w 0x2f64213898a940f 0x20c4088842792fa 0x1c5a50bc91711fa 0x26a515c8c91a0e)) (q (w 0xcec72f891710e6 0x15541ee8551060e 0x37c354819b04a2 0xb14003800b0df6) (w 0x6745a2487393fa 0x1d4418c8cff007e 0x23b4496897712ce 0x28e40f789ce9473))) (q (q (w 0x2c37d80df038a 0x397c70341c5800e 0x3f7c04681c51db6 0xab45158873101e) (w 0x23b4003800b0df6 0x24d20e2c2c511fa 0x15541ee8a870676 0x213c0cd82510a5e)) (q (w 0x1a544fa90091e76 0x27f40e283a7148a 0x2c37d80df055a 0xb1435488c9000e) (w 0x213c04680c6838b 0x31e40788ed1192 0xea4144828d1cf9 0x47404689570aca))))) (q (q (q (q (w 0xfc063819d122e 0x248443d8007101e 0xfe01388b311da 0x66c063caf7109d) (w 0xf40e480c6851b 0x37c156828d029a 0x536003800b0df6 0x37c156803f023a)) (q (w 0x2324003800b0df6 0xb5c0e383571166 0x71435482d105be 0x44c305403f91fa) (w 0xfc47e86a91192 0xc1c78d84308227 0x18042f68da911be 0x2aec3488659126a))) (q (q (w 0x248443d80c90d1e 0x8a4003800b0df6 0x3d846d441c59192 0xe1c1c685110393) (w 0x714297852d07f2 0x25dc3eb875114ae 0x1bec15689fd0d5e 0x232407680070016)) (q (w 0xfc47e88ed0d52 0x1aac2b841138226 0x20c408983a712ee 0xfe47688fd007e) (w 0x2eb41d38f031e69 0x1694241857514ae 0xab435482f50fbe 0x1c00586fb1192)))) (q (q (q (w 0x7167f186ca8227 0x71427e8e2f1061 0x1abc39186a91166 0x14b201fc03f0226) (w 0x16a41f883c70b06 0x7d41ca8687122e 0x324275871f09ea 0x1dec26b85151242)) (q (w 0x130c3f587930d5e 0x24b42c5863b0c7e 0x29143dc82ad098e 0x1bec07689fd007e) (w 0x9c35480070016 0x38c40ee86a08227 0x9c08e8955060a 0xa3668389f883eb))) (q (q (w 0xea635482c58192 0x175c4e787ef176d 0x27740f78e9d1e6a 0xf76241800b0aea) (w 0x29143dc81c90e3d 0xe9c1d486a907ba 0x1bec15688c9154a 0x27f401f80070016)) (q (w 0x2e3c74941c981da 0x20c052841318e2 0x20c22aac1cb023a 0x9f415585ff029a) (w 0x15544e7827703a6 0x71c0e582df0472 0x22cc1ab82d1023a 0x1aa455283a70392)))))) (q (q (q (q (q (w 0xfc464800b055a 0x273a01fc11311fa 0x44e74e81ef086e 0xe544e781d31421) (w 0xadc08e84410d0a 0x1a1451088c91166 0x1c04185290d32 0x3b424786a90016)) (q (w 0x53607384b111fa 0x24d20e4c6ab0329 0x4444188a270d06 0x24b42c58a5912fa) (w 0x3b424786a91442 0x53407384b111fa 0x4740a6897c86af 0x12c447e83571166))) (q (q (w 0x5342f083a6829b 0x155637b89c286af 0x5341d38ae3074e 0xd5e1ab86851192) (w 0x13840e9811d1f39 0x10e40418395153e 0x13862478529087a 0x280c54f81bb159d)) (q (w 0x13820ddc0270fd6 0x25dc3f587671406 0x12c447e80ed01ce 0x1a14464814d074e) (w 0x39e255835708e6 0x248443d80c90375 0x3b63548a570566 0x3b40e9838b061d)))) (q (q (q (w 0x2eb44648a57055a 0x3b63578723074e 0x2eb407686571165 0x3b646486a9074e) (w 0x1c34182801b12f9 0xc6c34f8e610fd2 0x2324490887b063a 0x88c15b8f45004e)) (q (w 0x3e3c1a983511192 0x232435482b70212 0xd5e0878f44829b 0x1aa401f82e505a1) (w 0xd5e18f835685a3 0x53407780f51062 0xbd416888c90d52 0x156a0a6c9fd01ce))) (q (q (w 0x53414642d19a0e 0x11020a6c6a90192 0xe54052827718f6 0x74c1d18995101e) (w 0xc644dc8d6102be 0x1edc4b3827d0402 0x1c8c2c5892110f6 0x1e4c49688c90d5e)) (q (w 0xea41ee87eb0f4a 0x39c076814d1166 0x39e34286a913fa 0x1a1401f82e50cd1) (w 0x3e54496403f8d52 0x120c68d40ed91da 0x39c076414d83de 0x53441888fd0222))))) (q (q (q (q (w 0x20c40888d03074e 0x1aa407388ed000e 0xb9c5bd40ed91fa 0x1544077818304a2) (w 0x32414680f5033a 0xfc34286a913fa 0x161a076c0ed0246 0x6044228cc50832)) (q (w 0x2c07a819d0aa2 0x1a1446489fd018e 0x30744cf880e818f 0x25dc4da86ab126a) (w 0x22cc15b88ed023a 0x474063883105a2 0x39c07688b3056e 0x23f435486851192))) (q (q (w 0x3b650b88ec818f 0x31c48b842711d9 0x53647e811d01ce 0x3da413e8c4f1cbd) (w 0x402458e819b007a 0x2c00383a7015e 0x289c04d403d8246 0x1dc31740af9442)) (q (w 0xe9c01e83932012 0x3d407780af0956 0x22cc0918695051a 0x31c48b80ed029a) (w 0x39c4fe80c9000e 0xf601f86a90d0a 0xf401f838b1bed 0x182a03bc6af0e46)))) (q (q (q (w 0x2be4598831021e 0x2bc7f780f50519 0x23244fe80c900ee 0x12c401f86a90d0a) (w 0x141c2ab403d807a 0x25dc3a88336807f 0x8a43708eb480ef 0x1dc22488df1452)) (q (w 0x13747ca83970922 0x248443d8c4709be 0x1e944bb876711da 0x1de013890b0fd6) (w 0x242c0a98fbb1191 0x23f2063c03d015f 0x3ae446440ed89ee 0x1064046818100ee))) (q (q (w 0x15642f3858711da 0x324003880f0b82 0x3b408e80f5007a 0x20c447480c71062) (w 0x253c6384077818e 0x211406140c79fce 0x179a091c4770b02 0x186c47e403f807e)) (q (w 0x3e8c2c384690b42 0xde20a6c03d02a6 0x24d447e832d0222 0x3e8c0a688d7123e) (w 0x2d5a0a6c03d02a6 0x66e4d788fd0222 0x66c114c56d101d 0x53447681531192))))))) (q (q (q (q (q (q (w 0x536418803d1216 0x3194046803f11d9 0x54c47488c9101e 0xc640a6803d1216) (w 0x53403b88b30d66 0x44428f88fc80ef 0x242c44e837911da 0x54c4648fa3007a)) (q (w 0x203c0ce8831007a 0x53618c8077033e 0x534057c0af1165 0x1dc0ce8831007a) (w 0x3e8c6bc8310829b 0x54c167814d007a 0x1dc0ce8831015e 0x3e8c02b4077807a))) (q (q (w 0xfa057c8c9007a 0x401c485403f833a 0x53603b803d0212 0x2114077847b0301) (w 0x67c79c883101ea 0x25dc10a8767101e 0x242c26b8497029a 0x59c1658a67074e)) (q (w 0x53603b803d015e 0x67472f83670305 0xd2207ac16701ea 0x203a0c1cc5f09ea) (w 0x3d40c1819f068e 0x3d240f5891f0632 0x23f47ac8f6b1332 0xb2c53383a7029a)))) (q (q (q (w 0x2be0058007015e 0xf448584f711a1 0x3d603b80af1166 0x401a07dc0fb1989) (w 0x3d405788b30e02 0x3d601e890b00ee 0x23247d182b7127d 0x2bc27a81c4829b)) (q (w 0x3d447e407780ee 0xf47d2807780ee 0x1c0408e80ec815f 0x34c478240af815e) (w 0xe9c23e84830612 0xb1401e8a671e92 0x3d603b80af1166 0x1a0c41885091269))) (q (q (w 0x125c2908dc10222 0x242c29e80f511fa 0x1dc01e8e7b109e 0x17041ff804481eb) (w 0x1dc076884f1216 0x54c4db4045807a 0x39ec02288310192 0x11603b80f5007a)) (q (w 0x1de4a6877b13c5 0x64a076c8b30cd6 0x214233407780ee 0x1cd460f8755055e) (w 0x3d601385310c2e 0xa0c1c027152d 0x9c3504003804e 0x9de01386a28337))))) (q (q (q (q (w 0xe12162c0271771 0x9c39c42d1804e 0xc260138a2885cf 0x1a5a19bc0270e75) (w 0x9c34d4347804e 0xe5e0138772870b 0x2e621d1c0271891 0x9c37743a9804e)) (q (w 0x75601381d487bb 0x390a0a8c02702a1 0x9c7244419804e 0x11a60138eac8893) (w 0x398223dc027183d 0x9c2a04491804e 0x1386013869c8957 0x2d1a283c0271179))) (q (q (w 0x9c0654521804e 0x14a60138db88197 0xad2298c0271529 0x9c7c642b5804e) (w 0x15660138d4a8a83 0x400a124c0270491 0x9c35f455b804e 0x146601385188adb)) (q (w 0x32422c1c0270b99 0x9c04345cd804e 0x5160138144810f 0x185a1ecc02707b1) (w 0x9c3e445e7804e 0x9e01389e08bff 0x1d740538899074d 0x12ce35d8b3b0966)))) (q (q (q (w 0x1f72305c0a70eb9 0x225459d46178696 0x3c540c58a9e8c37 0x19340e981ef074e) (w 0x18be46487eb1406 0x11041d3809f2011 0x18bc5ec8395195a 0x23f434a80e707ee)) (q (w 0x28c804462f8d0a 0xa410c83a7006a 0x7cc1db88930dea 0x1a54073862f0eba) (w 0x7cc32640358d0a 0xf8c6838a468147 0x3094407809f128a 0x1a5436b868507ee))) (q (q (w 0xd601a80e90212 0xe9a10cc3ad1d0d 0x188421e462f842a 0x7bc05389dd1aee) (w 0x1cf431787fc8caf 0xfdc35484830cae 0x195c66383a68c5f 0x18bc354848307ee)) (q (w 0x63c0e783e28cd3 0x264c3f98023003e 0x74c0aa819b14ba 0x20c4e18a9f193a) (w 0x1cf440487f50086 0x201a011c695143a 0x8c3e0843d1efe 0x2a9478a82b30576)))))) (q (q (q (q (q (w 0x195c1d3873d0cd2 0x18bc1fb86a90906 0x3c647b340238d0a 0x1426b8699014e) (w 0x73e35483f70016 0x1aac0cb81090c9d 0x20c05389770c5f 0x193e01186a90016)) (q (w 0x25c448d8b931051 0x2794396868709e2 0x21ac23589770d2a 0x63c3e0843d0886) (w 0x193c1fb8023039e 0x16045f940238d0a 0x8c56589ba839f 0x193e0e783a7029e))) (q (q (w 0x2b2c4648cfd109d 0x27c05383a715c6 0x35da32bc0230106 0x393c5bf822f0556) (w 0xaaa334ca4b03de 0x139c6d746919072 0x6d40aa8ae689cf 0x1a446bb81d301fe)) (q (w 0x3fe1ca821d045e 0x194569871b1cb1 0xfdc656866901fe 0x8c80086a90906) (w 0xd2032c64f0cae 0x1aa41fb8aed1596 0xd632b8023074e 0x3fe1fb80050d31)))) (q (q (q (w 0x19a625284d10a59 0xd407f843d08e6 0x194327865707ee 0xfdc33480fe806b) (w 0x16046bb46698726 0x25744a2866903de 0x193c32b8065006a 0x7bc4f5403587ee)) (q (w 0x25141f180e90eee 0xfdc00280a7195a 0x2582032c0350d52 0xfdc1f183870756) (w 0xeac074874e8757 0x18ba327c6a9000a 0x193c07f89770106 0x16ca07fc6a90016))) (q (q (w 0xeb462184391ade 0x20c04f8ac48c5f 0x12e626584b88c9f 0x120c2ba862f07c6) (w 0x3fc35483f70016 0x18be011803500ca 0xc440c282e105a9 0x314c4c08d65034e)) (q (w 0x132c2cf80e90906 0x27fc1d5809f00a6 0x3fc3178aed1172 0x2c01a816d00ca) (w 0x1a1401186a907ee 0x1402f8cae8047 0x8c05383f715da 0x167c252852c806b))))) (q (q (q (q (w 0x29c21e89451226 0x296c4af405f87ee 0x110c252852d0a5e 0x71c1048663087a) (w 0x346434a872d03f2 0x8bc6568d771b2a 0x17c2c08005195e 0xfdc57680350d52)) (q (w 0x39ba01ac023014e 0x17e3db836f0522 0x1cb444586950e5a 0x198c01a84730d2a) (w 0x365410481c71a32 0x8bc2c08d7703f2 0x32b400286a9195e 0x29c1fb8aed087a))) (q (q (w 0x24e43fd40358046 0x284c33540659166 0x47431940e9823a 0x2b3425b852c81ff) (w 0x7e621e800b14f2 0x73c01a83f7014e 0x35dc6ca8d188413 0x20426583e285ab)) (q (w 0x32b416a86210076 0x21ac35484830046 0x251401a8699087a 0xfdc0e7873d000a) (w 0xa5c47f403b814e 0x1f64793403b8076 0xb8621e84730103 0xeae05383f7039e)))) (q (q (q (w 0x14b424780ff00c9 0xec1d582091226 0x110c01a818d039e 0x32b44a2843d072a) (w 0xd601183f7014e 0xee1fb854d1e4d 0xfdc01d859f0879 0x135c1fb81f88077)) (q (w 0x212c29640658076 0xfdc032818d159a 0x21aa01dc03b0046 0xfdc01d843d0102) (w 0xec1fb82e08077 0x2c1c883e28077 0x244c42d821880cb 0x2b8c78840ff806a))) (q (q (w 0x274c34a8a1d039f 0x8c002843508ea 0x27c0418035074e 0x1aa424186850076) (w 0x3a1c27184b883f3 0x2c29686a903f2 0x73a0fcc03507ee 0x1a541e98a1d1666)) (q (w 0xd41d386851122 0x216c489809f0106 0xec0fc80ff0046 0x1d2c1f785f481ff) (w 0x6ac12d801f04ee 0x25f40ca80cf153e 0x1e444bb86ab046e 0x3c445228ad50fd2)))))))) (q (q (q (q (q (q (w 0x26220e7c695143a 0x7e604f864f050e 0x17e42df83ff039d 0x2be4314862b0726) (w 0x3c4413e81f910d6 0x120c52f8695143a 0x145421084a50d0a 0xe9c0118043000a)) (q (w 0x1aa401d8083006a 0x34940fc41cf87ee 0x1a5450e8f1104fa 0x73c342852d1172) (w 0xd41d3802307ee 0x3cda0e7c03b0106 0x2044344209886a 0x9f40fc82090872))) (q (q (w 0x8c34a8a1d1e22 0x1a1401a83a70106 0xfdc002803b039e 0x1aac63886de8103) (w 0x1b340c341f992ee 0x1fbc1f18065099e 0xec029809f006a 0x18a413e81f9039e)) (q (w 0x1a1404f80831d56 0x10d41d681cf031a 0x1401a808113a6 0xec35484830046) (w 0x1fec4f988b280a7 0x25dc3558c711156 0x3e5a032c09f0106 0x22dc16285f50b06)))) (q (q (q (w 0x216445688ab1c32 0x25dc4f286ab18e2 0x14c2fc8a4515aa 0x120c04080650a92) (w 0xe9c02186850d52 0x3fc01d8083006a 0xee01181cf031a 0x2032029c11d12f9)) (q (w 0x1aac7868989132a 0x11041ca86a912ee 0x53c01183f70e7a 0xd41d3803b00b2) (w 0x1d2c2fe83ee80cb 0x228413b8d671512 0x216469e88b31c32 0x291456a811d022e))) (q (q (w 0x38641aa88a08103 0x5cc34a86ad029e 0xd41d380230076 0x170c7a0899481ff) (w 0x217411b81d904ee 0x45430e88c9118e 0x65400c808101fe 0x1fa452386ab0f22)) (q (w 0x145421086a912ee 0xd41d3814f0086 0x8c01d817300ca 0x20615c830480cb) (w 0xe9c70c8ae71141 0x5cc0a780351eb6 0xfdc0328aed031a 0x8e011803b00b2))))) (q (q (q (q (w 0x2a6415c83470611 0x8fc1ee40358602 0xee1f38dbb0be2 0x19610584d91649) (w 0x364a07fc1ef1ab5 0x101c6c741cf9ee6 0x18d418041f98786 0x161a104c3210cea)) (q (w 0x29449d421987a2 0x15c440f423783de 0x28449d423f9176 0xa1e08887f08143) (w 0x22ec4638e1f1e3d 0x30f429042e1917e 0x202a1c8cf1f073a 0x341c4dd43ab825e))) (q (q (w 0xd44026835287a3 0x1c5c17c8a4686a7 0xf8e35d818e87a7 0x53455383f78212) (w 0x5367d188c9056e 0xf2400a85330195 0x4f409d857b12e2 0x11c38786c313ca)) (q (w 0x43c2b08301127e 0x540b080268197 0x64c4eb857b12e2 0x1b0c35589e5027a) (w 0x18d44f84015821e 0xb4416081610a66 0x1ae435e8703068e 0x5c06684c901e6)))) (q (q (q (w 0xb6c09e813b0796 0xf1c01a8506802f 0x25c40b0801b0a66 0x1e140c989d70af6) (w 0x5c36086c5129a 0x2af433b830305b6 0x32c00a87cf0e1e 0xd1c34f4015821e)) (q (w 0x9e0e98994802f 0xd61ce901912ed 0x3dea065cef91165 0x20cc68c40cd8ef6) (w 0x86c4a940f38ba2 0x2ae44ec8fe68277 0x10b42018a5a827b 0x64e4bb8751088a))) (q (q (w 0x25f45ab80970b99 0x86e4bb86ab055e 0x4fa150c2a11ed9 0x31ba09fc195012e) (w 0x66a160c27d193a 0x29241d342db8216 0x25c1d084308793 0x269443c842e8797)) (q (w 0x65407a813e87ff 0xe1409040f5948e 0x26fc4ac80970243 0x114407a413f855e) (w 0x1dbc35584450896 0x19c1d340f592ee 0x7cc1dc85bc8807 0x49609281288773)))))) (q (q (q (q (w 0x20a2094ca771aad 0xe1439f442d811e 0x12de2ef884e885f 0x107a25cc5930d75) (w 0x13aa21bc437086a 0x273c1d344c9912a 0x9ec107898e899f 0x844020420f84f2)) (q (w 0x2c9a05fc0bf0186 0x2bc3ae40c39c1e 0x8463248404815f 0xcda13cc0a5074d) (w 0x12641d344058d4a 0x14ce14e83a689b3 0x4140608059030d 0x166002800b0082))) (q (q (w 0x25ea2a6c84b09d5 0x15860028e51076e 0x112426f83c312e1 0x20c7a383048b07) (w 0x164e34a897d0e22 0xb9e173879b0b95 0x26522cfc15d148d 0x2a222efc01b003a)) (q (w 0xc122fec04d009e 0xadc182461d823a 0x211c44b89028c5f 0x193e1d18c9c8c6b) (w 0xe9a32bc297074d 0x2ec1d3422d845a 0x19a64cb83a68177 0xe9a34bcf951211)))) (q (q (q (w 0x279c64144af895e 0x1de0b180768d37 0x1a76487839f11e1 0x1c343b2820909b9) (w 0x17fc761420992c6 0x17f40ca45ff99f2 0x11c20387fe8d43 0x355c3b383c3003a)) (q (w 0x25dc5ec8a4712fa 0x21b448285e31206 0x21940fc45e3a00e 0x109c6ab898b11ce) (w 0x291c4be8047003a 0x11e4bb876709ba 0x3e543b388e509be 0x109c48a41f992ee))) (q (w 0x179a0fcc1f911d6 0x4dc1e184930e5e 0x25dc6ab898b0ece 0x124e3ac8308826f) (w 0x15e429f844b0f42 0x355c4c5876513d2 0x26ec7e90fd6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,963884132261617799),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,20106601917395090568547027024315908121),(11,247603725516224686323537100806),(17,14698537099),(18,12214755382),(19,91816939282502),(20,136903090692231),(21,8892371076209278574706),(23,69823804979453883109982376),(25,9150517408498885935224),(26,463918595677175822),(28,8892371099300633370793),(29,7342474940275581871033313390575622),(30,131956093378672),(31,123708950945945),(34,131956496031856),(35,927794855391322134),(41,5838921742),(42,15906488491),(43,12281405466),(44,20098011675439123163007810833927713608538002653323),(45,1941675),(47,1441288232415395953),(48,9187564036076602826866),(50,8375790184001348624498),(51,5301985306),(53,1121499123901980838),(54,936862535705043083),(55,74962293196215708481609896),(57,916150590515426508145647042576),(58,574474001590606476478321647761),(59,53332421337110),(63,8486434621845811880075),(64,11437499269896189689875),(67,14352854951277334020113),(68,12322888955985366491143),(71,123709487775768),(77,9150666050926625734753),(80,1085463728604979335),(81,69822329095781459772366963),(87,8855450541172038959159),(89,981897980947062810),(90,72845455409661261185933454),(91,9150621008333282263137),(93,8892172917275247042606),(94,377),(95,515043508537341656271311437958),(97,981870488391737399),(98,19194372110),(99,66526292402190),(101,8855274924974552252467),(102,226506979418191),(110,544757697290793403921059741836),(113,9150620991290315456632),(114,616566683599636299254683041907),(115,1080984320984899696),(116,391858252256043034),(117,6863013053118949515321),(118,72542264296177071446220826),(120,131956026245210),(121,9187564043223495475315),(122,2332724721747607972720090565328922),(125,4462657536921223530864991035064458),(127,9187564043223428407471),(128,27985281116),(129,69823509827029160740732951),(131,296761785104262134830914751935056557793395),(137,571996610096520293058740609162),(144,212942008510136900825406062598),(145,68009715026031669142495374),(146,8265109703064537874528),(148,123159933321313),(153,67707889606679159437525039),(154,117659959230615),(155,34760380900124920679948366),(157,1040432131384664214),(158,544998780790300698),(159,5800994477726347653479185984454674),(160,2332724718724998253256490438705158),(161,1116992773347549288),(162,36573695829050971809660945),(163,1035928528602734689),(166,39881525649970345625401370335741673527),(168,1841990941238583302),(169,1532018),(172,684626311486234648),(183,123707272880182),(186,7584096348),(188,522480784801194013),(189,9187320822454533054599),(190,11437526324480443850790),(193,30225064163442219831934982),(198,14362787926),(199,14362820694),(200,995415378846400626),(201,53331616178190),(202,19193348110),(203,19193315342),(204,66528037576759),(205,1823976541990764550),(210,554660008236408864685138469000),(212,80273610948643),(217,91819019944070),(218,8486340006663701348390),(219,98416089710726),(220,124804368777350),(221,247605841431588446700726140946),(222,14905419600110310195234),(223,13355960679953819361322),(224,95117554827398),(225,99515601338502),(226,1117024661197971568),(228,28789915662),(230,12987516754064487088144),(231,63228898762790),(232,194621209362531),(234,255045873156951779398740230154),(239,1288079526509109295),(240,10847144907794660253702),(241,10847144912192706764806),(243,13208413755560453529638),(244,8043735295270669844679),(250,51509958133631061579194132508990128138),(251,1035923583082487942),(252,1035951073422663702),(255,7302553858654636807934968194465862),(259,127006882013353),(260,15532703508846111809558),(261,1884387),(263,833264898855452814),(264,9187514493733734596722),(265,123707273224246),(266,385041),(267,9150666051479267647654),(268,1013424279260496014),(269,225328965427359174138924285970),(271,8523391177432659263695),(276,8855085735305684836411),(277,10994520702001000833034),(278,102815948431406),(280,846820508149536170097108508694),(282,113812741693455),(283,8892371088853662294161),(284,102266125508746),(285,1116995523670302840),(287,86445796998757453740326959),(290,103915594293390),(291,7932937721842857205875),(292,279804675603033005058632851490),(296,66497783078335928956305556),(299,981898531509198990),(304,4462672394016633341968360865579150),(313,123709756219537),(314,119861130453107),(315,1841990940500246534),(316,113809185431598),(323,684626314036174864),(326,8855274910680901091346),(336,1085494517749325969),(338,8043748803868984664179),(339,1515697),(340,7583760401),(343,157236270325771),(346,2028387053914156230609478617219078),(350,11289668611578937106450),(351,6863017558368448749683),(352,1000325373997896039789326901282),(354,15090724729618878808074),(355,100617462112370),(358,19194372239),(359,100617327632498),(360,1805998431794724936),(361,819754100241612915),(362,72845123255674645127725195),(365,14942015835837506338822),(368,56829162313820535711506753681273577530),(371,277330306866276262777314672680),(373,1040432681274695731),(382,517964540789874714),(388,1747451636638908488),(390,544998783407841367),(401,9187564043226314358990),(407,199019188535338),(408,614054529363309102598229131288),(411,1837523629186318408),(416,75264524642085775422398578),(417,8486470661086043594866),(418,136351858475160),(419,1751918947952836614),(423,8783244030076981211564326233784343),(425,172627285393419),(427,63225878470681),(436,9187564043223831101620),(438,1425521),(442,1841990940970115082),(443,1085497266796888209),(444,3758309398),(445,10552501493742019657754),(446,30789547016206),(447,1116994970223255607),(450,1769933346462318598),(453,2621625),(455,981898531508928527),(456,465525387689586840804952077866808587239439),(457,14228750536),(459,247617025508246573941046968348),(463,63228026216527),(465,1824007879146037254),(466,12027664488512367419398),(467,1425454),(468,1842004685469474822),(469,968387731620216967),(471,8597025012095827361942),(472,1121523315976626377),(476,1040455773166428295),(478,8486470663288824971398),(480,1080987069697146934),(484,1044962120432017454),(485,1504258905692782599),(486,15532626928410053623816),(487,8560329705974331482318),(488,1080966175620202543),(489,32439418675226),(490,1121528813870252208),(492,47521726481594169395984823503139520518),(493,1121528813870391469),(494,17531121683048928624328710),(495,61057211016662830317445259),(497,8523328109441327415382),(500,157783878352922),(502,1080964527627829306),(503,12175256455500821782538),(507,8523328109440790085655),(511,827016489835519112375316299790),(512,136905640812658),(513,11677589530),(514,247613398103517349159771635746),(516,1859771),(518,113813212414094),(519,517967839459205205),(521,131953543487632),(522,132505983885488),(523,1080987069697179706),(524,1824012831176761416),(529,824254950284402785),(531,53332153065494),(533,1504246261309063238),(534,118207701319704),(535,1472695771055865862),(536,1504245711217672206),(537,1121520016166199441),(539,71334740857013389673750668),(548,1837523630058872904),(550,1085495067438080145),(555,114363102224523),(557,136355885252723),(562,131956428505135),(564,1823983689890152463),(566,93469628833838),(568,1121528814205788361),(569,116562259992721),(573,1751930493898776586),(574,8486470650642897944723),(576,132506252378321),(577,1859699),(580,8855486617253091852491),(581,1008923428546789520),(582,1080983764853022767),(584,1751932692922064902),(585,1526775254897754184),(588,1085463728873414795),(591,12470404365078758055954),(592,12470512451469814947858),(593,12470512453668838203410),(595,118211795902578),(597,15052993577442286829597),(598,117112149532786),(599,9150666051479267237934),(601,41210936219630554011341523650836578416),(602,981902380739747955),(603,1117024659453141020),(604,1040449725315358862),(605,9187564043223428407410),(606,100617260679225),(610,540494635031363618),(611,8523382168583599734931),(612,8043748798918967836787),(614,8707705472140105195665),(615,837760799686606894),(617,1040455223410811022),(620,1085460978416574510),(621,15089887040847741313058),(622,34458075644730321106755654),(623,188022327394326),(624,222846737750257574251306500102),(626,9187496482082192269426),(627,9187523502031762809013),(637,14430077081),(640,132506251927705),(643,34456525915544701768908806),(645,16711778457),(646,75264155675692297979297873),(647,15975704552955713871886),(651,24294293539),(652,6490618679009670944675045608464390),(654,1121528813870080169),(655,968387731620257906),(656,222853085496281288740656267279),(657,1558296054712582170),(658,1558295504352788506),(660,15238852620565615075362),(664,30225322440375600232480786),(665,132503030603822),(667,981897978934591585),(672,15053052125886106181711),(674,50033080901646),(676,9187564043226314096814),(678,968387732626915470),(679,1121528813467689120),(681,8121114737),(682,32438814629902),(683,123709890822301),(684,193132550029904561722414415878),(685,1837662168725332047),(686,123160135155868),(687,508960090314113041),(688,8523377660581765038215),(689,7785422939),(690,436896997912944662),(691,193520556695625),(692,794680),(693,846820805547273054910897397778),(694,297139765272509936609960263714),(695,1666451723256750181),(696,1288077327485755417),(697,1080980472493310064),(698,8523413677836462268531),(700,1504253408134668358),(701,23623114844),(702,193520556802128),(703,1085481322938507406),(704,177),(705,1010265470147019751397685649430),(710,15235178610),(711,16443531378),(712,954879131560116373),(713,6862977001224736751638),(718,9150670554527729844392),(719,6107086867),(720,15101255884),(721,9150666051479267770566),(723,116562125701262),(726,436899196600451098),(731,1842034376712790050),(732,16711950540),(733,1080992018774810792),(736,15101165721),(738,8121114728),(739,1693419988130259017),(740,1121528813870358736),(741,13282160193960348811304),(742,143617366974359995321851920390),(743,15053083657681976754216),(748,1657386792527667271),(751,63228830932999),(752,1080943082922696719),(753,8265123247396108296214),(754,1414193508872790042),(755,14315123814493904920648),(756,132506654998729),(766,6576889867),(767,4243201550248355487778),(770,7261716725888061932480330596040783),(772,16108069036),(773,72543186917134474973069424),(776,75264524642109966758838415),(777,1117015867520909405),(778,1540278906014588953),(779,981897978128588822),(780,119859250954267),(781,69823509831548701609443443),(782,1396163716932059174),(783,576949579437753854169768378502),(785,1080967826297389200),(786,927821796849270799),(791,11437499272096353927190),(792,62478746290117686690466504409036161078),(793,47834259308566),(794,1008926173768138800),(798,63779392602162),(800,14631256179),(801,50031738945558),(802,100059517763601),(803,50033080901658),(804,136905641074802),(805,1121528813870309552),(806,6863013045421294633075),(807,247615512838154373681889107974),(811,132503030833198),(814,927841588460568591),(815,9187514500331408638159),(816,123157516869686),(817,75264487744095128156168307),(818,1121528812595175628),(820,1121523314097201198),(821,157236001693722),(822,981902925864427635),(829,1035947767908229167),(832,1117005966950203407),(833,1080930438875078768),(835,16711868620),(836,75264487744095128089059443),(837,136355885195379),(840,594267440659900176538755268723),(841,8892267504964062879800),(842,432),(843,8486484108109022879766),(844,8486466158039661658246),(845,194079305949297),(846,9150566958536456036439),(847,14315123789751604543522),(848,157236739555339),(850,15089887040847405711394),(851,7896138809287613046923),(852,1794162),(853,3514655),(854,3547451),(855,413),(857,828762947018973298),(858,569518312461471699435135221875),(859,1612345298024603689),(861,1040449725315334286),(867,211692274780913678),(868,3318043),(869,1117024656701653048),(872,1085485721588998279),(873,15436669079),(874,1117015865104793657),(875,3547423),(876,14499591230488700059682),(877,13651108585133172252722),(878,14794739135668052885538),(881,1085491220020125856),(882,3186983),(885,3186987),(886,14020507366508054077548),(888,9187564043223227007144),(889,26391433527310),(893,98416425255046),(895,2271877479334687806636249575604240),(896,123705259122711),(897,3186995),(900,3350835),(901,3383607),(902,3449143),(904,3547447),(905,1950154857059385366),(906,3383611),(907,3959832602),(908,113647919167146770964578360),(911,111834788980404120722473010),(912,72846304045475188767637681),(918,3547457),(919,3187015),(920,960749673774033640112840310822),(921,3219787),(923,3285329),(929,3318109),(930,1117012562409021515),(931,1035908187906162790),(932,12212194965348715659298),(934,66526963793975),(936,3514703),(939,9596960790),(940,3187027),(942,1080944184179867760),(944,3383639),(945,27808651550416138681237526),(946,3449175),(947,3514711),(949,157240296857617),(950,1085491220020101280),(951,3514715),(952,72543814300093262699692111),(954,6863013053119621095596),(955,7785363769252576936051),(956,1116972981198831736),(958,1121528813869342812),(960,13577312604388663763017),(961,463901001343385614),(963,136354475909272),(964,127558852821063),(966,69823509831548704830636170),(967,66528171925607),(968,3449191),(969,3481959),(970,9150670554527931392200),(975,69823399137573463825432678),(976,103375628089504463476916294),(977,32439351459866),(978,3481963),(979,1810529),(980,64685206127272410331078795),(982,8892267494516890919078),(983,25502318637),(984,409871001766641678),(985,819734300642893839),(986,63229502742570),(987,48),(988,3416435),(989,3449203),(990,1085491219214500000),(991,66528037232687),(992,1085491219147604110),(993,5839044663),(995,1445705513467076655),(997,1013423729370775712),(998,932347389729431687),(1000,131956428611680),(1001,117659958435863),(1002,1085497266461343889),(1005,7248511024),(1007,8486488680436113793171),(1009,6510305360),(1010,199017712181283),(1011,463920795237351503),(1012,420),(1013,424),(1014,132506251894929),(1015,121510733349021),(1019,103372345069009481228836886),(1020,32438411804694),(1032,8302003222002040750194),(1036,1117005965138223182),(1037,1121528813870399686),(1040,131956428898400),(1046,98968060395688),(1053,6107512851),(1056,1040445326732214327),(1061,118211661652110),(1064,1085497268072366281),(1066,1121523862913581171),(1067,824241204979908742),(1071,837749804301860922),(1072,8523382168583600005267),(1073,1116992773615460380),(1075,927821796849270862),(1076,1085484072322023622),(1077,132505379938511),(1079,981864992377716826),(1082,14832722120),(1084,8855419053355559501905),(1086,810744701695393960),(1087,916145150349553544317935140914),(1088,9150670554527931400392),(1090,940939006183473711047640571955),(1091,842273747646120104),(1092,1040455772629557383),(1093,1441288236308021360),(1094,6510018589),(1095,544998784078979163),(1098,119860928594035),(1100,136355549462575),(1101,136351656902713),(1103,1630365194092503119),(1105,117570950790810154263920663),(1107,8523364149785433104498),(1111,1040449725315268631),(1114,916148173106842457456457416754),(1122,71333560143779537324466315),(1125,950359589014364275),(1127,63228026216503),(1129,4462672391598191393412995985096819),(1130,9187564032779745616045),(1132,1612415116274950179),(1133,12281405469),(1134,810745251450986635),(1143,136351656902704),(1147,98967590625448),(1148,78618839875606),(1151,932341891634405515),(1155,8892375602350840471697),(1158,63229167198250),(1161,123709890977992),(1164,8486430078658799058986),(1167,123709890945181),(1169,1121498023584948377),(1170,8486484121854327513130),(1171,72846525428928117323718822),(1173,132505379938449),(1175,100063209275446),(1177,66497856869814173953056908),(1179,9187564043226314039467),(1181,1085463728604979342),(1182,6863017558367844589683),(1184,463901001410535466),(1185,810744151738220686),(1187,1612416773058781282),(1188,7637758287067730985106),(1189,117270269065076169429549090),(1190,3383583),(1192,172629432950834),(1193,1040432681274695830),(1194,1396163716999209010),(1195,3221405710),(1196,157236270161942),(1197,8486344547104082747565),(1198,932357836364963985),(1199,1441288235234279520),(1201,3449209),(1202,1117012562409168989),(1203,56),(1204,788210208669253766),(1205,1008908577555570715),(1206,981868289771388985),(1207,3383599),(1208,23623114832),(1209,66528238960695),(1210,6973711529761297465501),(1211,428),(1212,8265069139327850340378),(1214,180238),(1215,104580127140965141401460814),(1216,8855477611153751400601),(1217,3088695),(1218,544750442739634438176733528204),(1219,122115380277620310331408456),(1221,794704),(1222,132506654736553),(1224,594245071879327059109264850984),(1225,127008761258150),(1226,63228831383590),(1228,8486326530506415587462),(1229,208914793373787),(1230,1040455773166362759),(1231,136904298438801),(1232,98967590600871),(1233,72844680538322124993282214),(1234,1504252308622983182),(1235,1085466478256726191),(1236,50033618231375),(1237,119860392173706),(1238,8523382166934332252302),(1239,123709487816849),(1240,11142297321521979711530),(1241,74962293209700666021634190),(1246,193521630584849),(1247,157236270161934),(1248,842269349062525062),(1249,1360119526280519694),(1250,27649646672),(1251,1121528813467697312),(1252,1013423728900579470),(1253,8855473083357954695207),(1254,837748700830187535),(1255,837765749099577482),(1256,8120623152),(1257,8523413684433464967302),(1258,132505379897520),(1259,1288082823433101326),(1261,18777373906753686220848848909191364623),(1262,1044962122311065775),(1263,6973711533059362496566),(1265,23623114843),(1266,3514721),(1268,3481935),(1270,9187564042676491477199),(1271,3383643),(1274,3416379),(1275,30239791308823),(1277,1008886590141939808),(1279,1040449725382910154),(1280,130870426281324815894020138),(1281,3481903),(1282,26391433494542),(1283,5801016763971785360787042075852817),(1284,64986515114354248252702858),(1285,3288653839),(1286,1445703312900284454),(1287,1008924526245576761),(1290,47833453879322),(1292,72846303995931744575815833),(1293,463901001410535438),(1294,3547439),(1295,1040445325121503367),(1296,1040432131183337622),(1297,794715),(1298,3416445),(1299,1121496924475826326),(1302,508960089508986894),(1303,3416411),(1304,554663029812921475432974958618),(1305,8523220017002955890714),(1306,30789546983438),(1307,67707889606679158632218704),(1309,252231819058135054),(1310,7674777888649368436870),(1311,6510313520),(1312,157234122432534),(1314,416),(1315,213014),(1317,1040432130981970062),(1318,1121528813870309583),(1320,8892344067255361183910),(1321,103375185313601849316196424),(1322,13208413754460270542886),(1323,3959832618),(1324,63779392733266),(1325,6510313552),(1326,1040455773166624934),(1327,69823804979453883109982342),(1328,100952906816085069752877070),(1330,1008926173768187931),(1331,1080966727188471920),(1332,932347939015483531),(1334,1035930179346415643),(1336,16174882992),(1337,8855446075509857976462),(1338,3481969),(1339,123159933321309),(1342,1288149352678916110),(1344,11585672273262237646895),(1345,968382784086392978),(1346,981898531508961418),(1347,8121114716),(1348,6577274922),(1352,7584104490),(1358,6174761019),(1359,1360119526213337102),(1360,199025228611682),(1361,175925551767569),(1362,3959832623),(1364,1666398390298755122),(1365,69823804902845401987997718),(1368,136349642858551),(1369,32438814588954),(1370,1116994973847191595),(1372,1414193508872806426),(1375,13208332681418425950255),(1376,175929981067312),(1380,30790016974870),(1381,925743),(1382,72543814313632103021019278),(1386,3416427),(1388,63228831416362),(1390,113652309244507547402813512),(1391,886437913989574825051809439842),(1393,131951059410991),(1394,25502294108),(1395,3959767066),(1401,118211594215559),(1402,1504245711217672239),(1406,9150670557827942711496),(1409,208914994700379),(1411,62129386946607),(1412,11437499272096421175334),(1413,136351858401432),(1415,59379735453738),(1416,1085491219147604166),(1418,202317723664432),(1419,13826056343),(1420,6107389999),(1421,157236001456153),(1422,3547184),(1425,50583642456143),(1427,63225878470682),(1429,199019188731978),(1431,1855615551587426329),(1432,190221619159069),(1433,132506722214096),(1434,3375152),(1437,1040449725517127830),(1439,7674777888649368625296),(1440,119857236893710),(1444,1288149352678916118),(1446,13577312604388730871887),(1448,1085494518957400233),(1449,1585329197751689233),(1450,3547192),(1451,6107389974),(1455,86446682568592477694132326),(1456,1288077326143430681),(1458,68008497545424204245057670),(1462,91812912316438),(1463,8486466158589753508040),(1466,1121528813870096557),(1467,936862535705018507),(1468,13208413754460270772294),(1471,1121523315976364201),(1472,8560329705974331457736),(1474,1040455772629491847),(1477,62129655382064),(1478,7584096335),(1482,1085497266327126161),(1483,66528037576760),(1486,21475827765),(1487,206723823378548),(1488,1121528814205984976),(1490,157235464757270),(1491,157235464585233),(1492,925788),(1493,8486488679886492393677),(1494,1080966172666880043),(1495,8523377664984039940300),(1496,981899081869263046),(1497,132506722107596),(1498,12618554831199376433222),(1501,3547313),(1502,6107144206),(1504,113650834045473532595347481),(1506,2621617),(1507,6107553821),(1508,596756620472197869228625821872),(1511,96768432914478),(1512,932325396946477102),(1513,1085491220019650705),(1515,73751411801025943633666201),(1516,5839044630),(1517,109413756493959),(1523,1711434386572714076),(1524,96768164479022),(1526,8486322025807343861928),(1527,842273746773524627),(1528,8597218666330316988586),(1531,29922832695026112912244742),(1532,132506990280785),(1535,1666430276203339874),(1536,8265123229806674247776),(1538,75264524642109967228846280),(1539,190221619183645),(1540,891425033308082321392344514600),(1541,1378133375638200343),(1542,1666456668710273139),(1543,1085468127255666827),(1546,1085494518957662409),(1547,14315123789751940145186),(1549,21476286520),(1550,157235464552465),(1552,247605539200129040543652315146),(1553,916177787583101432530488442964),(1555,199018182058061),(1556,136904768463029),(1558,458800),(1561,1612416766616059942),(1564,21476352048),(1566,1540294300318351379),(1567,9187564032779745624237),(1569,1121523315976560841),(1570,1044962122311319758),(1573,16175128777),(1576,21475270681),(1577,1044962122311327951),(1579,1035945575999725770),(1580,1121530463137489065),(1581,1558298803491651643),(1584,9187564044322335940742),(1585,15089945614031377539106),(1586,50031738945550),(1587,74962293182698311858643142),(1588,206716307136616),(1589,1237006),(1590,13208413748962376736809),(1591,1040432681274703918),(1592,157236001693710),(1594,113808983597131),(1598,188030649032774),(1599,132506722107595),(1601,175937364090993),(1602,136354475983053),(1603,1288079527045980215),(1605,62128917176368),(1607,1121528812259319953),(1609,544759813907237043329574289551),(1610,1067467474789310662),(1613,12322934001327489499150),(1614,14905419600110645796898),(1615,515045625559591137409573855375),(1616,8121114680),(1620,1085463729074946190),(1623,8486322025257252274310),(1624,842269349196734606),(1625,896312544523829383),(1626,1040455770481967273),(1627,1013430876330262673),(1629,968374537145409671),(1632,74960263838165128617181336),(1633,981897980947316763),(1638,1121519466946756632),(1643,127008760782983),(1644,3154329617),(1645,1693419988063158328),(1646,21475221521),(1648,1657439569421631536),(1649,132505044328590),(1650,1121528813870399654),(1652,9150670557827942441133),(1654,121510666264714),(1655,1049465171377447046),(1658,126458200121478),(1659,1666395641519857714),(1660,3506273),(1661,113259361722383),(1663,12322888959833724805134),(1664,936862535235281035),(1665,5301985302),(1667,1080966175620202523),(1669,1585329197751697487),(1670,1657386792527921199),(1672,837768498281513018),(1674,56826413423925238221193362),(1676,132506721845420),(1677,8523413693231168536710),(1678,102266997956777),(1679,539769060099315557196938428422),(1680,968375087236817043),(1681,1504246261309030447),(1682,16175046832),(1683,1693419988130078793),(1684,1504252308690165830),(1685,72845898136035275971076235),(1687,9187577558973266985127),(1690,1040455770549117063),(1691,1585320401255915597),(1692,157234122432526),(1693,56826413423925238221193367),(1694,1035927977571672118),(1695,127558852501670),(1697,96768768532615),(1698,136905372336297),(1702,13577348635934797389872),(1703,13577348635934797389871),(1704,132506655137993),(1705,1121528814205984944),(1707,794716),(1710,1558296054712623130),(1714,16108036281),(1716,1121523315976298665),(1718,1013423729169260689),(1720,9150670554526656102568),(1722,117657945956491),(1723,96768768655499),(1725,1085491219280551951),(1731,8855364996965891448886),(1732,927841582420713487),(1733,53331682869262),(1734,123159665287320),(1735,2028471242300489109506482273075206),(1737,1612351895497400358),(1739,1121528813870227632),(1741,9150670554525783654568),(1742,132502963716201),(1744,8523413690482456576143),(1746,75264635363083714307678375),(1747,569518312424582741825109966982),(1751,1121523862846480534),(1758,132506722107533),(1759,7600851288121161212048),(1761,128103306305670),(1762,968375087236792473),(1771,1116992770998689846),(1773,1121528813870252205),(1776,1085463728873414798),(1777,6899906541816393212043),(1778,15975704609030874193934),(1781,96218408640561),(1785,1121528812594897041),(1787,968375087236792467),(1788,1040432681274720431),(1789,11437499272096421175318),(1790,1121521114201645228),(1793,6107389966),(1797,8486430115490425069607),(1799,119857236893723),(1800,8080642292017880490119),(1802,1008926177123631179),(1804,837769589873303595),(1805,1008905284121591904),(1806,1950106471165780006),(1807,963872585039691799),(1808,117659959230487),(1809,810742502202146832),(1810,1035926881885814886),(1811,1085495067438088337),(1812,1396163716999208998),(1814,21475762223),(1817,1008919572671488015),(1821,8744693534779314937998),(1823,172627285393455),(1826,828762942857502768),(1832,1040445877024596103),(1833,842269899086766219),(1835,130304208887976),(1837,932345739992227975),(1841,1121530463808970936),(1842,1085468127255675049),(1844,1085497267669303441),(1848,828762946549137542),(1849,981863890114289680),(1851,1121528812326477993),(1853,1080983767806246939),(1855,53332421500945),(1856,792729753094307879),(1858,792729752825872427),(1859,936862535235518603),(1861,123313975794438577060413468),(1862,1292580925569687590),(1865,837766299459616934),(1866,1040432681274704047),(1869,6899911046515867697290),(1870,1040455772025577647),(1871,891425031574052344718489354278),(1873,9187564043226247192749),(1874,25233924197),(1879,1085495068646301872),(1880,1612416770911297606),(1883,981902378725490711),(1885,114855996481561209680584762),(1886,1010267275345448851108805279782),(1887,487304290122605574901487157182466651111458),(1888,24294015011),(1891,981886985562406939),(1895,16949685320931284633034605010952142854),(1898,131955220652110),(1899,1117005969499996217),(1900,810742502202245148),(1901,1080962878159519856),(1902,1080966168439021611),(1903,132506721951920),(1905,13208386727914703872047),(1906,927843781712404495),(1908,981883686357368922),(1909,8855473096552094556231),(1910,86445796998759657125896270),(1911,1080949679992873053),(1912,1711499813621301326),(1914,96768433111086),(1918,1022435325195247754),(1922,9150666051479267893455),(1925,409872651033993230),(1926,157233317101585),(1927,72846304009446391815987376),(1930,3959808026),(1934,202317723607057),(1935,103367400792108542871592982),(1936,1040455771018895529),(1937,1116994974383554617),(1938,1515568),(1940,8486484176278274039822),(1942,1450040),(1944,369),(1945,842273747645841542),(1946,74962256293718160435437736),(1949,172627285393437),(1951,343),(1954,517946396499173398),(1956,968376736571383955),(1958,4169401059853952229390),(1962,1360149213027319846),(1964,8855405529915917942896),(1966,7583760431),(1967,6510206993),(1968,185),(1970,28790497371),(1976,950385),(1978,72846340857894143169798311),(1980,1585329197751697425),(1982,991287),(1983,1712225),(1987,1558295504352829499),(1988,856720401243530424248489656346),(1989,884828),(1992,6510215197),(1993,925713),(1994,56630687948822),(1995,66528171884636),(2001,1080983769819512859),(2005,8855419003328787046479),(2008,1085494515534741673),(2012,21475237929),(2022,1035951067315855456),(2023,202317723467823),(2026,981868287690989591),(2027,450585),(2028,981884784526180375),(2029,66497856833785376934101137),(2030,1116994972370288697),(2031,113259563843727),(2032,8855446081557708406826),(2033,1117024661197946937),(2034,981868287690743863),(2035,21475827767),(2036,1441288234830872631),(2037,1080977167783157775),(2038,1288108115019358233),(2040,981897974974750798),(2041,1540287703248683087),(2042,111230030769504917283151920),(2043,2957639),(2046,1504280895925338182),(2047,8855274878243026100282),(2048,16107552912),(2050,7584047133),(2051,63228026216470),(2052,238060374720559),(2057,19261038684),(2058,1035930176594927674),(2064,29058523153),(2066,109416642148230388211515466),(2069,1666398390298886194),(2071,932345739991900206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9a118d0070461 0x39dc1d346a39952 0x65402780348d73 0x112c7f981410126) (w 0x1b5c3b289e90af2 0x1fac6ab898b0236 0xe747ca86950fd2 0x15e60cd86e88897)) (q (w 0x25ac48141e183c2 0x15d62ba8f348d7b 0x16fc33b89831611 0x11362e8844c8d7f) (w 0x1d72317c11d0c5d 0x288c45f46c1807a 0x1b1608e8b568d87 0x47442c844b1149))) (q (q (w 0x256a366c11d115a 0x2e344964297852e 0x7e2370c8eb0dbf 0x32c45a41f98d9a) (w 0x1e5a065ca450f72 0x8a41f646cd868e 0x3e4c40242299216 0x1ba60cd8c9c87db)) (q (w 0x99a377c39f1151 0x20f237ac1ad0356 0x4dc45546f78426 0x29143dc856f119e) (w 0x157c3fd470f831a 0x1cd63358f888e37 0x245a39cc20f12a5 0x1cee4388911098a)))) (q (q (q (w 0x11e08e80470f85 0x22b442c84c51165 0x1cfe7468c708e7b 0x1a543a5c27f1401) (w 0x305a3a7c7b7044a 0x3b741324755973a 0x3a94494476584ce 0x7bc09d87388ee7)) (q (w 0x296c21285228e73 0x20c49d8680884b 0x42404187388a47 0x25dc3558a47032a) (w 0x65429a84248d03 0x22aa212c9770d56 0x25cc0f147c99fce 0xcdc37385cb0caa))) (q (q (w 0x7c13b83850f3a 0x195654f85cb8502 0x257a3e7c9e30d79 0x28bc3e78681084a) (w 0x1cb44bb89e5148a 0x1f3c03347d98d2a 0x25dc4f287d9074e 0x22a420c82c08f9f)) (q (w 0x355c2b38b9d0632 0x279439685691fce 0x243c4bb86950f6e 0x1f3c43689051206) (w 0x23347ee8ca08f9f 0x1f642808eba8fb3 0x1f3c4668a45144a 0x255c6f587788fb3))))) (q (q (q (q (w 0x148c084812f025a 0x22da3eec1ef1466 0x140438047ff9572 0xcb4090480b8426) (w 0x259c0d782bb0dde 0x2d5c40589510186 0x27d470180970126 0xe9c39c87ff148a)) (q (w 0x19c084808313ea 0x58c5ab8e03148a 0x28ca061c7cf0fb2 0x330401547d98212) (w 0x25c283480b83de 0x1c044be8a471592 0x30b413e880b1142 0x2e7441f85011fba))) (q (q (w 0x1cb45228a2f1662 0x25dc35582af0d2a 0x26bc70f480b919a 0x85453e87fd0a02) (w 0x202c1d380991a06 0x1f3c06189770d56 0x47459886f69017 0x1304001875b0942)) (q (w 0xf9c7c38d5d1076 0x20c04b83a70e72 0x2d5c70181df0212 0x1f94157880b02c6) (w 0x25dc5178ad50d56 0x30e3e780c3148a 0x1cb40efcfe71151 0x25b41b7480b8d2a)))) (q (q (q (w 0x1cb434086190a02 0x67c3de48338d2a 0x2d04402827d090e 0xe9c04c8215163a) (w 0x20ce34a88bf1066 0x202a41cc501104d 0x1f645a448339066 0x20cc48748458c32)) (q (w 0x1932061c7cf0186 0xc6417547cf9fbe 0x1b3c4fa864312a2 0xbae0b187d912b2) (w 0x3c3a3ecc083115d 0x134c52e83b3193e 0x87c3b6483388ea 0x87e23a84ed1066))) (q (q (w 0x13b64788fe71149 0x20ce4668f231941 0x1f665ab87d91c05 0x2c6442dc2eb074d) (w 0x321c04183f690e7 0x1c7435589bf12b2 0xfde0b188b70ffe 0x22ec4398ed712cd)) (q (w 0x95c52548918186 0x1f3442f8893814e 0x1b44680885e912f 0x2c2c151489d88f2) (w 0x3bf40328313040e 0x3c3c7438a3d167e 0x230423a821f09ee 0x1ff4810878513c6)))))) (q (q (q (q (q (w 0x229c44b83a7113a 0x19632088910766 0x28846bb82cf036d 0x1c4c1b9810904fa) (w 0x2302103c1ef0e5a 0x23e44e7421f93c6 0xc4e3d687a904fa 0x34441998e1f08ea)) (q (w 0x1e1410f8d5114a2 0xac18c8d1d040e 0x207a199c1ef0f9a 0x11e43f68897965e) (w 0x8543bd87fd043e 0x19419983a70d5e 0x1963208891119a 0x1f3474e88930371))) (q (q (w 0x4ee084813a8373 0x189a032c87300c9 0x16fc43588690822 0x19dc27884fb04fa) (w 0x1cb44b1881f06e6 0x22343c2877f002a 0x5642e88c313c6 0x11d42d086931621)) (q (w 0x228479180151182 0x316c0924015919a 0x123c3678b3b145e 0xf840418f0b137e) (w 0x27fc21f878707e6 0x190a092c3b3175e 0x129c44d8b3b0212 0x494235886b09f6)))) (q (q (q (w 0x226c13e837c824b 0x134c27b8f0f0106 0x540b1812508ea 0x19444886410766) (w 0x230429a874c802b 0x1a4c5d84125919a 0xde2199c4751622 0x1d8430a437d8c32)) (q (w 0xdf4280881f165e 0x49423a8333072a 0x23344508f23023a 0x496032818f1122) (w 0x190a199ca231235 0xccc3308321023a 0x20f429e8a9c8667 0x63c19986c50426))) (q (q (w 0x5600a812500ca 0x10fc0e98083153d 0x229c0dc40658b7a 0x128c52941258766) (w 0x281c3978759022e 0x116422f853f0612 0x21b448189710af6 0x3f5418941b9920a)) (q (w 0x6e423a8d510a02 0x25344228125031e 0xdbc3b487850e46 0x1f344028319040e) (w 0x169411b81ef0056 0x6e64718641117e 0x19040dc874f074d 0x22fc061890505ea))))) (q (q (q (q (w 0x74c35f40c3802a 0x202a0dcca5d18a6 0x5600a890f0186 0x30e0b182eb0805) (w 0xdb2103c681074d 0x8de06188ed05d6 0x240a199c067040d 0xdf6471890b171a)) (q (w 0x100e4768ff102e9 0x5420b823706f9 0x116622887e2846f 0x117e45d88c11192) (w 0x1092251c47b0d3d 0x10960b189770ede 0x1094478813d1149 0x5411b845f02c6))) (q (q (w 0x22ac09e891a894f 0x5422f8163094e 0x4f600a837d046e 0xe9c31d85890ae9) (w 0x57417a8d030436 0x3034510415d8666 0x42456583a70aea 0x1ee43298b9d02ba)) (q (w 0x232434a8a450e5a 0x5442e88bb119a 0x2c9c0b7415d90e6 0x4f40ae883302c6) (w 0x1cb4641890a827b 0x1cb40ef815d8d2a 0x5409e890f0d2a 0x86e23189c4827b)))) (q (q (q (w 0x8de34a872d1905 0x32da1bec0151192 0x21cc1be445f833e 0x380a1bec01502ba) (w 0x3f8c0a684a78106 0x4f400a88b31192 0x2e5c460414d86fa 0x1f64278c8cd1e46)) (q (w 0x4f421085a50e1e 0x22a229ec14d06fa 0x243c48589030332 0x14f61be80150a7a) (w 0x117a1fbc3f71199 0x3a43b186190a5e 0xe540c78497023a 0x35b421f84d307c2))) (q (q (w 0xaa43fe8477014a 0x228479187bf074e 0xdf429e814d07ee 0x321c0b740e9827a) (w 0x1b5c04184d3031e 0x4f407486951c06 0x242a074c53d06fa 0x3adc7a2414d8552)) (q (w 0x53440280a509a6 0x22a419087bf074e 0x3a445f890f1216 0x5409e837d0a7a) (w 0x380c04184b881d3 0x1a54396888a827b 0x544768fa30666 0xfde39c83a6829b))))))) (q (q (q (q (q (q (w 0x30e47880c31199 0x7443c58c630f6d 0x230c1f38b2b173a 0x169419987e502c6) (w 0x22ea22fc6950e5a 0x30c56a845f10e6 0x574074814d148a 0x3f9c45040c3802a)) (q (w 0x1a5439688cd02bb 0x1e2c0e8889e88bf 0x25c1f3883b04ee 0xabc3f2845f1c06) (w 0x291456a86950dae 0x1cb40ef890e83a3 0x14f606181df8d2a 0x1cb429e81d109d9))) (q (q (w 0x16940a680c30d2a 0x2c09840c381d2 0x158435d84b90f1a 0x13c4464414d814a) (w 0x12e65cb88aa83a3 0x12ca278c37d08bd 0x1dc53981090152 0xe9c48b83b3029a)) (q (w 0x3b40c740779132 0x3a400a891700ee 0x13c40b1837d0186 0x42408e83e2802b) (w 0x22dc7018b570106 0x3a609e889a80ef 0xe9c0a682a9100d 0xecc0748f5d172e)))) (q (q (q (w 0x2d5c08b853081d3 0xc9c19588ad10b2 0x12e2076c1630642 0x3a40c780ed0d8a) (w 0xdf4061801500ee 0x2a4305401589e2 0x4f625384d281d3 0x4f40c780ed12cd)) (q (w 0x30c278801500ee 0x561be81df06fa 0x1de0f787cf0e71 0x30e22285430af9) (w 0x3b619286a50ab5 0xc940f18c9d1409 0x27942ad413d8652 0x1b9c09e836f0e56))) (q (q (w 0x4341ba83850336 0xacc0768330827b 0x20fc2a38a86829b 0xa741c58e948553) (w 0x12443aa87b68653 0x26404a88e710ca 0xe1623d808686fb 0x1360f1804d04cd)) (q (w 0x1bd42b484911295 0x9fc3e28a1d0ee6 0x1abc34a811b0502 0x26421380670aaa) (w 0x24c04b82b487c7 0x1edc4be828b051e 0x10641e187a0888b 0x14fc60b8c9d0eb2))))) (q (q (q (q (w 0x1edc6ab83270ece 0xf0e4c5856919f2 0x822253c11d1e89 0x218c2534209823a) (w 0xae429044b3907a 0x129e36a84a689e3 0xaa646682a91181 0x3a541d38a871501)) (q (w 0x259c356827d0632 0x14bc290c6950f6e 0x55454387fe8a7b 0x1a544b386ad10c6) (w 0xaa629e852f0552 0x2a7a29ec57b1181 0x287429e857b1c66 0xe9c35786950ef6))) (q (q (w 0x174c4c989dd03a6 0x474213453d8906 0x162645b891b0afb 0x13b42c4857b0f91) (w 0x63c35787230ef6 0x14f62418c150a7a 0x245a2c4ce9d074d 0x1f5c2bd891b17ce)) (q (w 0x1fbc29e86af0ef6 0xaa629780150552 0x261a29ecd571181 0x230c2d2853d0832) (w 0x1abc3e286531182 0x33e44f28567119a 0x14f630688bb1182 0x1dda305c01f0241)))) (q (q (q (w 0x42403b44e989d2 0x1cb436b8329032e 0x14b41f084310ea6 0x53c1ca852309d2) (w 0xca63ee8e9d03de 0x1c8c3bd80ed06dd 0x2a7c09e860a8863 0xca41d380991a06)) (q (w 0x246c199815f02b6 0x1694494888311e2 0x1a5450e82f50906 0x18c4e7432989ae) (w 0xa745ca40639496 0x18c02e80ad07f2 0x53c274852d124e 0xee43408e9d0846))) (q (q (w 0x15e40f143b98906 0x270c37a81fb003e 0x340c54f815f02b6 0xbd42d283330132) (w 0x25f20fdc695143a 0x12440dd83f9803e 0x2b9c60b82bb06fa 0x8943db8b9d14ae)) (q (w 0x1c8c0fd88e710ca 0x3ff403141fb8d5e 0x13a4472852d07c2 0x7bc1dc814f072a) (w 0x7ec1d386811d3a 0x5415484830652 0x156a154c9770ea2 0x109c0af818b058a)))))) (q (q (q (q (q (w 0x220c478891b0666 0x1aac357877b1252 0x2f6c1dd42bb92ee 0x336c1d383191d3a) (w 0x2e042df82bb03f6 0x1abc3e282a9031e 0x17a20fdc53d0906 0x7ec60a85d3079e)) (q (w 0xadc79d41fb8906 0xaa646688b710a6 0xc6c1118f5f0dfd 0xdbc5528a570402) (w 0x22dc48d82b70f6e 0x18344948883119a 0x7ec357872309da 0x216419586fe8577))) (q (q (w 0xdbc5ce87af115a 0x308a194c6531fce 0x1d6c2cd85950706 0x57c0ad80030b96) (w 0x19c37a8193003e 0xca404c8d03153e 0x1dec39185671ebe 0x1fa43dd86af0fae)) (q (w 0x1edc26b8695143a 0x13b415d88330f92 0x183400a85150b4a 0xe0fd86af0e46) (w 0xf8c4c584530651 0x1edc35787d70e46 0x13b415d88330f92 0x1abc3918003031e)))) (q (q (q (w 0x98a001c60d03f6 0x26414280cd12de 0x23c448d8935156a 0x248432a40cd874e) (w 0x64c0af815b050a 0x340c2b385550dea 0x28742d280990666 0x7ee357877b0d2a)) (q (w 0x7ec131cacb11d9 0xe9c066841708ca 0x33600184830aea 0x7ee45b837f1269) (w 0x1c8c15dcfe71165 0x16645a643298d5e 0x2e3419443838b2e 0xca476b85688653))) (q (q (w 0x1abc39181fb0f92 0x2902001c003019a 0x151c51990130212 0x15ac19840cd82aa) (w 0xe9c552827f0566 0x9f418c82011d2a 0x1c8c3b387b706de 0x21840c786af12ee)) (q (w 0xbd444487790192 0x233400a80230906 0x42426387788653 0x74c0178305170a) (w 0x8c6298a5d0baa 0x88c1a843b9916e 0x57c00d831d056a 0x18bc3358c7112aa))))) (q (q (q (q (w 0x1c3435683b9031e 0x1fa434a82b70d56 0x233419488b712ee 0x120c00a89291106) (w 0xcac1e382e68653 0x194c650853f0ce2 0x23046ab898b080e 0x1f1430685a51186)) (q (w 0x21840d942e78d5e 0xee6444802314ba 0xe540a78c7d0a59 0x8c74e86810226) (w 0x6ea089c9770ece 0xcac19387b71d9e 0x6bc52b43bb844a 0x2f6408d836f0776))) (q (q (w 0x1941128395187a 0x110c2978113074e 0x16944c5857b0ee6 0x1dec34a8a1d0e5a) (w 0x25dc3b386af0f8a 0x63c19482e705ea 0x5424180030772 0x152c1c08adc80cb)) (q (w 0x14c43a1879902aa 0xcac20581bd0db2 0x2e7454387af0d1a 0x27ec064865306de) (w 0xb9c03288711222 0x120c28a85a51112 0x1cb430680150046 0x1abc3eb87c50d2a)))) (q (q (q (w 0x6e2032c0030652 0x18c2089c0250642 0x15ec10486531a4e 0x1fa430685a51316) (w 0x63c35787c50ef6 0x22aa0dcc4830226 0x44c0c781b9094e 0x1a54396806502ba)) (q (w 0x19600184830652 0x8c4448acb0d81 0xe9c0018113802a 0x57624180650aea) (w 0x26b425f824906e1 0x1abc3e287730e46 0x2941b641b99316 0x86c19387fb0372))) (q (q (w 0x82442c88b30972 0x25520dcc6af0fd2 0x6e445586d5056e 0x1c340ae81d103f6) (w 0x194782818f0fd2 0xe0018483002a 0x1960f7893d1ce1 0x1c8c0aa83d306dd)) (q (w 0xc354415d8d5e 0x4640cb4003802a 0x9fc1128a008373 0x6ac7aa887a83a3) (w 0x66c0868d0283f7 0xc6474a82c1074e 0x31443db836f04fa 0x56c4298501106a)))))))) (q (q (q (q (q (q (q (w 0x23c4199815502be 0x1c8c4948883119a 0x154429042098d5e 0x92600a80030a5e) (w 0x13dc0478bc10dc5 0xb0635787c50e46 0x20c6bd89b3074d 0x2e042df85c485cf)) (q (w 0x8246a882490582 0x24d2104c0030906 0x2b2c46442499596 0xe062488c168583) (w 0x1c8c0cb837d148d 0xdf64bb86ab0d5e 0x2a7a1e3cacb1fd5 0x24841b783bb003e))) (q (q (w 0xdc437a815b050a 0xb041be83c7032a 0x8242ba83a70492 0x1a5439186ab143a) (w 0xbd42d286af12ee 0x82600a86a90906 0x52c1a4813b0625 0x8c0f780650632)) (q (w 0x120c1dc8b511112 0x546a889130b0e 0x4ee104800308ea 0x1f145d985bf18d1) (w 0x14445b287c08493 0xc4e011838d07e2 0xc4c35782490651 0x244c23a85870276)))) (q (q (q (w 0x120c4448d510772 0x4ee00a80030412 0x120c2ba8113074d 0x54354813b0412) (w 0x9cc0ae865c8227 0x3c8c44d88631a72 0x544bb89670d56 0x22ea09dc1130006)) (q (w 0x25f4523885d09e2 0x5de0bb8f451592 0x5bc280889b0e02 0xc00a85150276) (w 0x154c154413b8226 0x1c0427b818e8413 0xdfc1908177023a 0x1ab4445820902de))) (q (q (w 0x4ec35786950e46 0x44c00180150a2a 0x14c209dc0150d52 0x21640bbc2d901a2) (w 0x57479d8a41115a 0x1edc431820102aa 0x1ab44bb86ab12ce 0x44c41942098d2a)) (q (w 0x226c3808ac88493 0xe540aa8a148553 0xfc40c784390966 0x11d415485c109ee) (w 0x540b78249056e 0x4ee08980030276 0x140444d87011e89 0xc0b782490276))))) (q (q (q (q (w 0x84c104413b8226 0xe08980031142 0x259c7f1832106fd 0x1aa4089813b0006) (w 0x25e44814003802a 0x44e4928918802b 0xe9a09dce85074d 0x241434f416f9d02)) (q (w 0xc52124c1630922 0x29540e98a0b1e4a 0x1fa43c8854d072a 0x20ec2ac43138106) (w 0x2a14220804307c2 0xca6041842104b2 0x1abc3918fe71161 0x25940b182fc86fb))) (q (q (w 0x124434f42fd921e 0x2894442895086ff 0x1c8c392871513de 0x23243c788c68777) (w 0x51423343cf919a 0x1edc7cb8a5b0c02 0x1c2439b84190ab6 0x20ca0a2c7050e0e)) (q (w 0x3640a282bd05ea 0x1eec5ce85c70c76 0x183439689e50f8a 0x25dc52c86af0fd2) (w 0x40541e786950ca6 0x230c42e88cd118e 0x1ebc0a6863a828b 0x17ca0a6c8831252)))) (q (q (q (w 0xcc21e7c2230c06 0x24a40a680ed0cb6 0x4442c1414d9106 0x37dc19886a5031e) (w 0x18ec34782ad0566 0xbd418c88831252 0x1244086808687c7 0xcc434f86ff0a62)) (q (w 0x1de406483e30cb6 0x220c49482591cb6 0x80413e87e90f76 0x7540dd43e385ea) (w 0x2a940af815b0566 0x24a41d38ab51e2a 0x8c1f144399106 0x1eec17a814d11e2))) (q (q (w 0x1edc4b382010fd2 0x1a7c1c286fe829b 0x22dc3ff831b02be 0xf3c21c8259029a) (w 0x1f5c3568ad50402 0x259c355876713ca 0x1a5452287b705fa 0x24c44bb86af0b16)) (q (w 0x51430689291106 0x33a4749414d8006 0x6bc00b42fd8846 0x3c54552815f02b6) (w 0x166412082fd074e 0xc9c195868d0bf2 0x1edc4b387d704fa 0xbf60a380130d5e)))))) (q (q (q (q (q (w 0x22b442c85c70809 0xc9c19587af1162 0x1f5c2a1853f0642 0x1abc6ab89670f8a) (w 0x53432982fd0ca6 0x11220a2c003028a 0x16dc2fd814d8f02 0x24c449a8ae505fb)) (q (w 0x1f5c3d589291106 0x171c4c843858d5e 0x14fc1208553125a 0x2e746ab868d0a86) (w 0xdbc10083850ca6 0x1c8c3e287d70f6e 0x51600181450d5e 0x80461384c10809))) (q (q (w 0x2a1c5ce85c70f5e 0x1f143eb8ad512ce 0x29143db8a590e46 0x246c48a86530d5e) (w 0x5147e688711222 0x9042f941458006 0x140441742238446 0x2140ca4385909a)) (q (w 0x43408585190336 0x6f434f86ff010e 0x73c12d890c810f 0x3abc3ea85bf0bf2) (w 0xc94043425b84fa 0x179419840878402 0x82442982f502aa 0x96404388350a02)))) (q (q (q (w 0x1ab456a82230872 0x259c10086ab0e46 0x1abc2c58695148a 0x24c446687b712ee) (w 0x51400189291106 0x180c36e42238c1a 0xcac15e87050d1a 0x328442e88c30642)) (q (w 0x1eec5ce863b01b2 0x1fa452c87230fae 0xcae32990150d5e 0x63c2e3840f066d) (w 0x20bc047858b0d4a 0xcc635787c5102e 0x4821f1cb9f0c59 0x1fcc0af8cff0112))) (q (q (w 0x33c1c288371086 0xb9c4be8d39032a 0x1d4435580030412 0x121c23a844312ee) (w 0x90419883e30a02 0x1a342fc85990816 0x8041908327065a 0x2a1c3e287d704fa)) (q (w 0x194c35787b712ce 0xc0a282230656 0x170c2ec85a88113 0x16dc6138659066e) (w 0x17ec2c58ba91ee2 0x1edc53a87930f4a 0x220c49889350fd6 0x13044c841219252))))) (q (q (q (q (w 0x24b42c58a590b8e 0x1a3420582410bf6 0x1f143eb8201064e 0x1abc3db8967150e) (w 0xc04481210ca6 0x48608682da8113 0x1c5c06882b30a61 0x9f409d4145948e)) (q (w 0x88e13d83a68277 0xc52120c86b087d 0x4bc0a3427b8846 0xa3c14582b485b7) (w 0x26aa173c7b70126 0x156434c83bf0086 0x108412c87cd0652 0x9dc3af432b8106))) (q (q (w 0x1f341d343318942 0xf8e04486a8870b 0x51c2ad801304ed 0x14042c28896880b) (w 0x11d444b44398dc6 0xf0c81744678a02 0xf0e3db827d028e 0x2b2c1f68bd10245)) (q (w 0x14040ce8fa30d66 0x141a0cec3c30d7a 0x38a44aa816103ba 0x22fc4508f230cd6) (w 0x7760448003118e 0x1ff21e1c6af0871 0x17ec6a68291135e 0x1af448f83c31f46)))) (q (q (q (w 0x231c46686191446 0xf0e35787ab117e 0x20ec29285390661 0x1dbc04983e71aba) (w 0x25dc35581950032 0x1e543e04331948e 0x10e418988c88873 0x288c46084f31022)) (q (w 0x42404183311176 0x1aac1e18a47032a 0x233446388bf12ee 0x135c044800310ba) (w 0x4c37483a68627 0x13dc35e814704f6 0xc9c19688270256 0x24143db89670632))) (q (q (w 0x57c0ad890f10da 0xc189805702c6 0x150428088c884f7 0xd40c58f948627) (w 0xf846b6433187ce 0xa4461087fd0bea 0x35341d3828b051e 0x119c7d185fb1a9e)) (q (w 0x18640b083311986 0x2e7445f88c30f56 0x5863578723119a 0x26a441f82770625) (w 0x230c3f38647055e 0xc4e58d881f10ba 0xcc623a8ce30871 0x35341d382910655))))))) (q (q (q (q (q (q (w 0xcc446485fb1a9e 0x46c04183131176 0x5845238195022e 0x233446388bf043e) (w 0x1eac3bd818f10ba 0x5864bb86ab0d5e 0x924280828b1f45 0x3e54202811b0d7a)) (q (w 0x18643db82010ef6 0x21b4484815b02be 0xcb44138b9d120a 0x58c357872306de) (w 0x87c0ce8cc2843f 0x21b4482832d104e 0xc6430c8163121e 0x15c357872306de))) (q (q (w 0x63c5228ad502c2 0x226044800304f6 0x58c7f4416188be 0x4fc454419d9d8e) (w 0x34402480190ab2 0x65478a83d3035e 0x1914523871715ce 0xdbc44d8139033a)) (q (w 0x25dc35584d702c2 0x4e604486af0e46 0x4fe4668b9d03b9 0x19ac45482130cc1) (w 0x63c09f8209033a 0x1c8c355870d0272 0x22435789770fd2 0x11a464e87b68113)))) (q (q (q (w 0x4e63578723173a 0x1a32044c3e30111 0x65209fc59b0b32 0x276c2154161a026) (w 0x6761ce8525006a 0x77653b8a3f0265 0x6243928a770201 0x19fc18c82e906e6)) (q (w 0xe9a080c4011852 0x1bc406e8e7703ba 0x376c0d3810106d2 0xf5413e8dbd0b92) (w 0x2ecc1c68ba10bf2 0xcf433f40dd8ba2 0x163c60241018802 0x404378833f1cc6))) (q (q (w 0x376c2f480dd09fa 0x365a06ec0890ba2 0x25c41c987851776 0x110c2458a371896) (w 0x376044864101ba 0x1bc42008f250cfd 0x376c1ea82a104fa 0x37404486410ba2)) (q (w 0x29dc3be81328203 0x61c0a780b28267 0x1d412a83a70266 0xd046a98d191dbe) (w 0x134426a867f054e 0x24ac242864909de 0x174432080dd0202 0x248407a40758112))))) (q (q (q (q (w 0x21e47d188ed10f6 0x380c00c82e68167 0x240c48b88ab088a 0x2304438891111ca) (w 0x37679883828033 0x22ec7f883bb1905 0x1f1c1d3410191da 0x240c48b82eb1906)) (q (w 0xdca099c8c111ca 0x4044714189851e 0x1c8c6418fa28203 0x4cc08086af0666) (w 0x22ec15b89508203 0x2cc34a84510d5a 0x22ca059cd8710f2 0x4ce7d188c9164e))) (q (q (w 0x920eec7e3117d 0x922104c163164e 0xa3c14581190636 0x2c9c3db844512ce) (w 0x374104886d1152 0x82447140dd83ba 0x2cc09981dd01ba 0x6603a81010032)) (q (w 0x100a059cfff1175 0x37643c80b3084a 0x6e2080c31d0311 0x3743f14189812e) (w 0x22433784c481bb 0x242c482886d0373 0x1cec03a801901ba 0x22433780750032)))) (q (q (q (w 0x1d619a8d208033 0xa7473b8df310f9 0x39dc46a8e2281bb 0x1c7206ec06101ba) (w 0x752104c3551eca 0x37210fc15f02b6 0x372124c44308a6 0xd0a06ec8051256)) (q (w 0x94430c427b825a 0x69c0828d8b029e 0x92406e80b1011a 0x376044806109fa) (w 0x3b4124c4fd104d 0x156a128c90510da 0x2a7c0ed82a18752 0x1c8c4a6896f032a))) (q (q (w 0x28043c2825106de 0x894379828104fe 0x9ec06e83a70132 0x242417a819109de) (w 0x22fc471890510da 0x288c04480190c82 0x63c1ce84dc81bb 0x2414471864101ba)) (q (w 0x37600c8a231212 0x262a059c0b31315 0x3740c8ca2310f2 0x1af402b88c081bb) (w 0x16c31440dd81ba 0x9ee75b869684a3 0x63a124cfd70491 0x238c454824904f6)))))) (q (q (q (q (q (w 0x37400c80891446 0x11ec1a7836e8033 0x2d5c70187230126 0x1af445586af0d2a) (w 0x21c448888e51206 0x6606e80191182 0x348c3a98bbb0c95 0x139c4d08ddb0886)) (q (w 0x27741d38b7f19ca 0x174424185b3072a 0x22445d84830646 0x14bc29640dd8d52) (w 0x6406e80b284f7 0xa9e241832281bb 0xdbc13e831901e5 0xbae357872306e2))) (q (q (w 0x341c0b043138112 0x14bc34d8d0a8657 0x14b40418062867b 0x9f40b687ef12ae) (w 0x3346bb8109109e 0x175c01e875d0c9a 0x18c13040cd83de 0xcf451680831496)) (q (w 0x3a741ca84e9019a 0x22424181ef048e 0x14bc3f7832a80c7 0x341c7778160819b) (w 0x1b047ac80a284c3 0x72c02c40a3807a 0x15cc20f860904a6 0x30402e852d094a)))) (q (q (q (w 0x14020806902da 0x16627485bc800b 0x1b1c02ec10b0279 0x1224296805903a6) (w 0x5b427e8831000a 0x33413080a30086 0x2eb4379827d15c6 0x169417a887b1242)) (q (w 0x2242eb848316fe 0xc4c03183a70132 0x2c1a002c01901ba 0x18c1d3800508a2) (w 0xc4c06e80190b7e 0x2e944a68430800b 0x1bcc02e828104fe 0x2eb405188310086))) (q (q (w 0x169417a887b1242 0x1e2469140598132 0x11441428b1d0ea6 0x27741d384fd00b2) (w 0x6404480050906 0x46c15040058626 0x320c43d8921084e 0xccc357877b0e46)) (q (w 0xc4c06e8005031e 0x1411b88ec800b 0x1600c86a90626 0x346402cc5bf039d) (w 0x12646bb822f03a6 0x176123829d10be 0x207c0e983751d79 0x40542fe84fd0c9a))))) (q (q (q (q (w 0x340c58e81090502 0x1ff402e83a700ce 0x183433787df1ebe 0x1fa43c8869510ba) (w 0x112c0c7405d918e 0x230c42e88c700ba 0x29b40b0405d8112 0xa7402d837680c7)) (q (w 0x28e40687470932 0x6140c082ed0b21 0xfd40b680710a5a 0x18c2a3884c819b) (w 0x2c40d380cc80c7 0x1d1c27780a30726 0x28c0468062819b 0x18e04484ef019a))) (q (q (w 0x34ac00680591b5d 0x7941fa898b0886 0x424326885703a6 0x692051c24712fa) (w 0x3b2066c92b053a 0x1edc1b783cf0402 0x20243fa87f10b16 0x18946078041019a)) (q (w 0x3d7c56a80a30106 0x1abc391877b148a 0x91c27e87a700c6 0x13bc1c987df00ba) (w 0x22400c800509f2 0x18e1f481948083 0x42432681d3153d 0x26434a8d03143a)))) (q (q (q (w 0x1743ef8041074e 0x156a020c019000a 0x74c46940a3923a 0xe7401a899507c2) (w 0xea46ab852f0146 0x654084811b029e 0x1aac357877b12fa 0x1fa43c888d912ee)) (q (w 0x109c0c58056806b 0x174020818f006a 0xafa01ac0050032 0xb744c840418672) (w 0xf3c31c83990406 0x73c3db836f0a7e 0x1abc391858b132a 0x355c5c687e90f76))) (q (q (w 0xef4326848f03a6 0x1f7c0c9897d0212 0x124437e405d848e 0xf3c02b82010526) (w 0x21ec2c587b706de 0x2e34051c6af0e46 0x96402e80971ebe 0x2cc3708a4515aa)) (q (w 0x17600c8005006a 0x2484418810d0a31 0x1554142828104fe 0x2640338d030dea) (w 0x287402e83a709fa 0x22435786950e46 0x112a02ec0350166 0x236436f8b8d1242))))))))) (q (q (q (q (q (q (q (q (w 0x1740c787e90f22 0x21a01ac005006a 0x1edc1b7858b079e 0x96427e882300bb) (w 0x1abc391886511ce 0x18344bb86ab1176 0x2a7c159821e8167 0x65413f8aa5019b)) (q (w 0x25dc35588bb0aaa 0x2cc1d38695143a 0x239c4758a4515aa 0xacc1c040dd8112) (w 0x1edc12e8a5715ce 0x2cc1d380dd012a 0x219445d88e711d6 0x2ce0448a4515aa))) (q (q (w 0x4243ce8c090629 0x25dc355897d058a 0x1cc206ec7e90f22 0x3742ef8a0b0922) (w 0x15c18c86b702be 0x21943db836f0b16 0x1fa43c886af0e46 0x2cc0c7813d8c1a)) (q (w 0x22ec47580890cde 0xab47b083108167 0x4241de848f0c7e 0x5863f487bb12fa) (w 0x3e4c02b815b0ab1 0x10c2c581610bbe 0x23ac12c824710ce 0x1f7c47688651176)))) (q (q (q (w 0x2cc476801906da 0x170c22e83cc82db 0xa3c22480370736 0x1ac43db8f9302ea) (w 0x46c08884910752 0x239c475897d032a 0x1aac3f488651176 0x156201bc8ed12ee)) (q (w 0x15c0af815b0bbe 0x219412c80371f26 0x2cc47688bb11d6 0x1401a816d031e) (w 0xd405988ed06da 0x1600c86a9000a 0x1c8c1758c83122d 0xd600280890d5e))) (q (q (w 0x230412c80871999 0xde306891110e2 0xe9c71980cd1c7d 0x3f340a283cf006e) (w 0x21c43db836f0402 0x230435787231222 0x1ab450e89770d56 0x9c201bc9150d2a)) (q (w 0xc6410e86511b4a 0xdbc3da868d04fa 0x58404187d10f6e 0x2b2c1d382471f9a) (w 0x1f5c3918037122e 0x24545228ad50d5e 0xde0448005006a 0x57c4ca8a0b01b9))))) (q (q (q (q (w 0x21c433780571f9a 0xc64100860d122a 0x1abc39187b706de 0x23940c7839d1182) (w 0x170c1cb4087922a 0x2b942d483e5081e 0x15c0aa8fcd204a 0x63c1ce8087122e)) (q (w 0x29143c88ad5006e 0x245435787d70fd2 0x22400c8515006a 0x1447289111182) (w 0x192a002c0190d52 0xd604482a70b02 0x1eda01bc1f9118d 0x75c6108087847a))) (q (q (w 0x24342f881cf07d6 0x34442fc85bf05ae 0x39dc1bb8df30c56 0x24ac4618259053a) (w 0xa0445187308167 0x7643c187b71a06 0x405405983a71dca 0x22ec4508f5f0ffa)) (q (w 0x1834337885d118e 0x2ce27787e90f22 0x804066c31b0dfd 0x1edc1b7858b079e) (w 0x1c8c40688090fea 0x8f4066416d8d5e 0xdbc52b813f0402 0xddc2fc85170f6e)))) (q (q (q (w 0x9415b816d053a 0x1abc3eb87230c1a 0xadc55240cd84b2 0x3341d3802502db) (w 0x33627780b31ebe 0x6061ab84fd1045 0x2ce05980cd114a 0x3362be81f91161)) (q (w 0x20c0e98e0b0275 0x31c431787b714ae 0xdc06688a5056e 0x1c3456a80b3031e) (w 0x25dc3f48a450d56 0xd60028089006a 0x62417383a90329 0x9201bc9770d56))) (q (q (w 0xd420b40b3800a 0x8f40ad8016819b 0x2c9c1a9831d0636 0x24843db836f14ae) (w 0x1ab4357872310f6 0x25dc35581890d2a 0x6c4548413b856e 0x2e3409d4185835a)) (q (w 0xd405980cd819a 0x64c0c088ba8327 0xf02059c0890166 0x14059818f008e) (w 0x3340124047806a 0x3362db814c8167 0x6060ba82fd0f6d 0x23ac473886511da)))))) (q (q (q (q (q (w 0x2ce35787ab0166 0x11c0c9c6a90031 0x7f40d581e0834b 0xadc6fd815b060a) (w 0x25f411a898a83af 0x13bc3cf41e19082 0x286428941f98b4a 0x29c459d84cb10d6)) (q (w 0x1f5464a8bb083fb 0x123c13d421f88f2 0xd341f0863f15ca 0x22c469e87b51656) (w 0x32cc6574235829e 0x150c24942618882 0x130c0fa8ae5093e 0x162c67b863f079e))) (q (q (w 0x1eec38687d7056e 0x57c5228ad50fd2 0x58c482886d02b6 0x1abc3d585fb0f02) (w 0x9c6511890882b7 0x29623c80a50169 0x12aa05ac2b31549 0x6d46c98f79078a)) (q (w 0x74c2ac827709c2 0x8c2c989cf0572 0x1dec42e88c30a2a 0x9643f487910d5e) (w 0x177c04190150bfa 0x6d621088c712fa 0x46408a842f0749 0x1aa4361427b823a)))) (q (q (q (w 0x6540278c9a8527 0x3c7c45d404f8126 0x2322049c8c7117e 0xa7645f87fd16a6) (w 0xe9a0f2c1e5074d 0x2a41d341ed83da 0x7c60f883a68153 0xe9a055c2590155)) (q (w 0x964151429b8536 0x8ce11983a68543 0xe9a0f7c1ef074d 0x9b41d3426f84de) (w 0x29e05383a684db 0xe9a135c26b074d 0xa641d3409d813a 0xa5614a83a68533))) (q (q (w 0xe9a134c269074d 0x29a41d3422f845e 0x7de12c81f68547 0xe9a153c7a9074d) (w 0x25741d34245848a 0xb7665783a6857f 0xe9a173c2591331 0x9644e942fd92d2)) (q (w 0xcf612c8a5e8657 0xe9a19fccbb074d 0x35b41d3434190fa 0xd3612c8c608687) (w 0xe9a1a7cde1074d 0x292c1d343559a86 0xda630f83a686af 0xe9a1b6c9dd074d))))) (q (q (q (q (w 0x3cd41d343779962 0xe5e12c847c8703 0xe9a1ccce65074d 0x9642a443a9981e) (w 0xef63d683a68777 0xe9a1e0c907074d 0x26741d343c39ad2 0xf8e50483a6879b)) (q (w 0xe9a1f4cbf1074d 0x250c1d343eb9d36 0x10064ba83a687eb 0xe9a201ca21074d) (w 0x2fb41d3440594ce 0x105e7d883a6881f 0xe9a212ca1f074d 0x1dd41d344278d4e))) (q (q (w 0x10be6fc83a68857 0xe9a218c9a3074d 0x394c1d344399c22 0x114e4a483a688a3) (w 0xe9a22ec9a7074d 0x964017445f996a 0xe601c83a6805f 0xe9a233cd35074d)) (q (w 0x38c1d3407f80fe 0xf7e1ef83a681c7 0xe9a11dc23b074d 0xac1d340338066) (w 0x108e21183a68057 0xe9a23ec9c1074d 0x2e141d341038206 0x122646e83a6890b)))) (q (q (q (w 0xe9a14bc297074d 0x24dc1d3448b91fe 0x124e26683a6891f 0xe9a24cc713074d) (w 0xb541d3449f8d22 0x3fe07f83a685ab 0x4002226c44d074d 0x83c1d3425984b2)) (q (w 0x8a611483a6841f 0xe9a250c593074d 0x6d41d340a18142 0x29605283a6836b) (w 0xe9a03bc077074d 0x1041d340e981d2 0xca619483a68083 0xe9a252cdbf074d))) (q (q (w 0x9841d3406580ca 0x49609283a684c3 0x88a123c247074d 0x165431d43a783a6) (w 0x6ac1bf44a78b36 0x31c4317866b0036 0x1236565848c8357 0x2302052c5330149)) (q (w 0x11c4604035806a 0x12ce1ca86328957 0x19aa25cc5350ef9 0x2324460811d036a) (w 0x6d60c686950dae 0xb7221cc4390d0d 0x3c7410e87fd04f2 0x231c46488c10f6a))))))) (q (q (q (q (q (q (w 0x10e435787ab05ea 0x1d740d4818085bb 0x1abc3d589fb0e8e 0x20bc06688288303) (w 0x17ec7eb87b71f16 0xadc25386af0f56 0x13f40c287e90f76 0xadc253818101ce)) (q (w 0x1fa43dd843905ba 0x6d4066c0230112 0x162c1e740e785ea 0x19ac0af81d7056a) (w 0x1c4436b811d18e2 0x129c5228ad50d2a 0x6063f487bb056e 0x1abc39181850202))) (q (q (w 0x1edc7dc81808353 0x1abc39181a910f6 0x60408f84a08303 0x3340c680e7056e) (w 0x3a2a066c2f50046 0xdc31f83e50982 0x23947e690251f16 0x57443887d1122e)) (q (w 0x291456a82f50166 0x1eec15b84a70a2a 0xde06684ab0fd2 0x774595827918e9) (w 0x405446488c1053a 0x291456a86af0ef6 0x56c59340b3806e 0x254448140cd84e2)))) (q (q (q (w 0x1ab417a8133019a 0x2cc15b80370d2a 0x24c200cc0370032 0xa2c610403786fa) (w 0x1444b387b70636 0x232408087b51656 0x1c8c46188c7202a 0x2ce5228ad50d5e)) (q (w 0x2132066c58b1259 0xc7c0ae882f007e 0x6ac0c640e792ce 0xf3c32d808f023f) (w 0x1c4436b82f51fae 0x129c5228ad50d2a 0xadc3f487bb0c76 0x13f4145811e8267))) (q (q (w 0x259c02f87b70636 0x1c4436b82f504e6 0x1eec15b84a70d2a 0x1abc39181010fd2) (w 0x1abc39181010266 0xdfc593405f8b16 0xf3c32d82010026 0x21ec3db80af06de)) (q (w 0x39c2c5863b00be 0x291456a86af0e46 0x1eec15b84a70032 0x17e05980230fd2) (w 0xdc22284f50fa5 0x6c4066858b11d6 0x1eec15b84a705ea 0x142409940378fd2))))) (q (q (q (q (w 0xdc35787230202 0xdc09d88ec806f 0x17c05980190112 0x17e7c9880c806f) (w 0x2be36d84f50319 0xfb40ae8433108d 0x39c04480af1216 0xdc15b87e90f76)) (q (w 0x2be05982f50032 0x21fc08e88d90889 0x129c3c882f5031a 0x39e3f487bb056e) (w 0x6b443681bf10c9 0x47e27a80888203 0xdc057801901ce 0x13d444540af8166))) (q (q (w 0xbd401b80af0196 0x6600c86af0e46 0x110c041843b1175 0x1d941ca83e10852) (w 0x76455f8b2b1f9e 0x1eac46390151192 0x1e4434a8a1d0d5e 0x645228ad50fd2)) (q (w 0x75a00cc01902da 0x31c4335815f0036 0x207a00dc62f023a 0x12ac4c081f91fda) (w 0x1a5436b80190906 0x26f43f840379182 0x7e4507883104f2 0x782057c3b11302)))) (q (q (q (w 0x310c01b818d023a 0x120c17a88c10956 0x207a01bc0190112 0x2244b3831f0a12) (w 0x128a01bc0370167 0x15b4222828b06a6 0x694438891711ca 0xadc25386950d5a)) (q (w 0xc6c19087e90f76 0x6c0c640cb863a 0xbd406580af0037 0x1b5c357877b0906) (w 0x259c18f86950e22 0x6401b80030b4a 0xc7c284808e815f 0xc057801b12ce))) (q (q (w 0x642d282f5006e 0xe34a87110dae 0xda00cc1ad03f5 0x6e4001c00302da) (w 0x6e464885d1186 0xde1d9840d0d0d 0x1f5c09f81850989 0x1aa47d1408f8d5e)) (q (w 0xc1b783d3011e 0x1c8c044866f0036 0xeb41c940038d5e 0x23e3918c1a8037) (w 0x2be110827f1361 0x1a5436b80850d41 0x7d414487b6810b 0x18fc27e818d0936)))))) (q (q (q (q (q (w 0x1a5438882f50c76 0x32e04287e90f76 0x65c74f85df0d99 0x32c15c82f905ee) (w 0x2144b3831f103e 0xd405287fd1546 0x1abc391860d05ea 0x1fa43c886950dae)) (q (w 0x217400180890cde 0x103a01ac8c7202a 0x295c13e821d1a8a 0xd415b80e78f6e) (w 0xd6044800305ea 0xc6c099c31d1d7d 0x231c0ec80af12ce 0x183442e88c3202a))) (q (q (w 0x1e4434a8a1d0006 0x19bc01a816d0fd2 0x22201ac0b30112 0xadc00182f501ce) (w 0x5b401a40e7806a 0x39e149803581ce 0x230209dc657187d 0x31fa059c0b301ce)) (q (w 0x90421e83951866 0x13f45b740e790d6 0xe1c23586290822 0x1aa47f2415b8a16) (w 0xd4001819302b6 0xf4c0b187b704fa 0x2cc357872306de 0xd4354415b8112)))) (q (q (q (w 0xd441c8846806b 0x3f5c1b783d302c6 0x1abc391800302ba 0x199201ac15b0166) (w 0x1ef2059c86b1756 0x10f20adc4870a66 0xbac001415d87e2 0x365a0b6c089006a)) (q (w 0x312c32483930b02 0x2244b383191cc6 0xe0b680350006 0xd62e88f7507a9) (w 0x5b624184f50645 0x22a40c0c53502e9 0x69600188b31156 0x20c13c8e0301e1))) (q (q (w 0x6a635b814481e3 0x21640d28967046a 0x1f5c69e88b3115a 0xc45088b10d5e) (w 0x2b543f487bb0f22 0x9f467041a5948a 0x1ff413c8bcf087a 0x2cac78e821d07c2)) (q (w 0x230480a85fb0f6a 0x1abc3d588c9118e 0x20820d5ca4515aa 0xfc415f843d1efe) (w 0x6d632080890d0e 0x75e25887a71925 0x4240a7885701e2 0x29c4be81951042))))) (q (q (q (q (w 0xa40da808304f2 0x6940d586950dae 0x72c07241b58112 0x9f418c8bcf0472) (w 0x1abc39187b706de 0x2240d286410046 0x5d409f814c81cb 0x614162805f0bf6)) (q (w 0x57c35787d70f56 0x53634a86d7032a 0x20840a686c11215 0x20c13c80a71c06) (w 0xa40da818f01ca 0x39604481a50356 0x2240a6c66f0e79 0x69600180e502eb))) (q (q (w 0x1ff20d5c6c31181 0x6d613e84890abe 0x22fa0eec48b0855 0x6d646488c1036a) (w 0x266c0f0cf1d1009 0x1c943948a2514ea 0x17b43ed41f586e2 0x3e8c29a85ad1566)) (q (w 0x10b20fac1f51216 0x14e419b837906ea 0x118418c833b080e 0x201c7228b8b0fb6) (w 0x244448187d10d7a 0x6d40fa891710e2 0x10c0ee827d0912 0x1aa4272851f05fa)))) (q (q (q (w 0x224072820b0052 0x4fc26241b5834a 0x2b5476086af0fae 0x288c48541f5948a) (w 0x1a641f0873b03ea 0xa433786a9036a 0x69604480e5034a 0x21bc4fd8f4d0021)) (q (w 0x29c13c808301d2 0x1aa407881aa81d3 0x92072c0e5034a 0x140c23941a58006) (w 0x8bc22b8d75093e 0xfdc1ab84cf17d2 0x6d60f7848314ba 0x6d40538f6100c9))) (q (q (w 0x394032c1a50052 0x2240a681b58112 0x16341e1414d8006 0xcec21782c7105a) (w 0xd5c267822f1aea 0x7bc354812507ee 0x2240da80e5029a 0x42424c8694824b)) (q (w 0xb3c21784030632 0xa40d5812501d2 0x2240f781b50d52 0x16a2072c0e5029a) (w 0xf841ca85f10c1e 0x1fec1a182791392 0x1edc3c88ad50522 0x22c42c587e9148a)))))))) (q (q (q (q (q (q (w 0xc07288b302ea 0x190427a865e81d3 0x392092c0e50112 0x369c542414d823e) (w 0x5d41f985b882eb 0x1aa41c2814d0d32 0x3a4092808901ca 0x6cc25e8c64829b)) (q (w 0x147c437885f036e 0x29c04186a9070a 0x29f401f8e1e836b 0x3c434a86d712fa) (w 0x1aa40a68083036a 0x3a607280e9024a 0x22843db828f0289 0x1cf400188ad10b2))) (q (q (w 0x22cc04481550cde 0x22840728213107a 0x26fc7ea40f18006 0x1940444125832e) (w 0x1314464406581d2 0x35d20a2c85d1186 0x7bc1fb84cf0a12 0xa440818956829b)) (q (w 0x242c4378805059e 0x20c13c80a710b6 0x1943548145029a 0x394044866f09ea) (w 0x196078838501d2 0x18041f782b30e91 0xf3c48685f706a2 0x39410e840e81cb)))) (q (q (q (w 0x80413e81631a8a 0x1ab456a83710c8a 0x2914042872312ce 0x228469e86af0d2a) (w 0xc45888ad10b2 0x1aa476340858112 0x2943fd80850c8a 0xc45080650842)) (q (w 0x39625c892e810b 0x2240d2808500ca 0x14240d140e98006 0x84c27f85c90eda) (w 0x113407488ab08ea 0x21400180650112 0x3a64c588c0810b 0x3ec4c588db1091))) (q (q (w 0x11e428581a701d2 0x149c295843f0886 0x19943438699077e 0x190401182fd19c6) (w 0x2141c280650112 0x3a4235815c81d3 0x1932074c0650c82 0x8c1c281b318d6)) (q (w 0x3c604180850c82 0xe240b487ef01f5 0x40e70f897c81f7 0x4440a2cd391029) (w 0x40c4bb897d0d56 0x1a1c0d3818f01f6 0x3ee01186650a16 0x2cc09d8075001d))))) (q (q (q (q (w 0x3c407d838d08d6 0x104074808304f2 0x21403280890c82 0x194044864113da) (w 0x3432b81dc8083 0xbf2059c0650752 0x842074c1750a3e 0x1ae400740f1895a)) (q (w 0xb3c078886b0276 0x21ba078c6a900c2 0x20c078885f1c06 0x1aa403080b301d2) (w 0x19402080890052 0x120c6724041810a 0x1040f780650112 0x10d46ed40b3810a))) (q (q (w 0x33946fe83c9041e 0xac04485d101fe 0x21402081ef0166 0x11d410c402b80ca) (w 0x19656588b28083 0x10fa042c02b0006 0x1f52059c5a308de 0x8543fd87b704fa)) (q (w 0x3a6458890d0bf2 0x1aa44548ec70411 0xac70c88a101d2 0x120c1dd40e98006) (w 0xc01580e901ca 0xc9400b40e58112 0xa0404a80910216 0x18c3fc87a304fe)))) (q (q (q (w 0x1fb440e8e191566 0x20f40aa8cd90ff6 0x21407288ab0426 0xc4508859115a) (w 0x2b2c01540638056 0x18c04480290d82 0x123416040858046 0x1b02042c0850056)) (q (w 0x1b400d40e58046 0x2dba00dc473087e 0x75c2ed85f91542 0x9f40a78e270faa) (w 0x25f458e81950212 0x1ff423c8adf0106 0x230480a885f042a 0x2140318029118e))) (q (q (w 0x291456a86950046 0x1fa43c889770d56 0x1a62036c02b0112 0x11e423580ab0d0e) (w 0x337400840ab8052 0x2b6466e880c8023 0x89423c80ab07c2 0x3a62fc87d48157)) (q (w 0x443db890d04fa 0x89435787230e8e 0x18a413e85548023 0x243456f85f90106) (w 0x8943f487910b16 0x11a41fc849081e3 0x32740dd8c171e2a 0x21dc48e80b50f6e)))))) (w 0x2ac00880c901e2 0x1abc391806d044a 0x22404280630052 0x8c0230056))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1523767),(2,123159128260791),(4,963884132261617799),(6,98967590600843),(7,98967590600851),(8,8486511200633341034611),(10,8265123242996786757658),(11,247603725516224686323537100806),(12,166042362306595),(13,8523350638984000815243),(17,14698537099),(18,12214755382),(19,91816939282502),(20,136903090692231),(21,13893058606),(23,69823804979453883109933103),(25,9150517408498549981230),(26,75264524642100071154237607),(27,1121523315238363278),(28,8892371099300633321518),(29,7342474940275581871033313390575622),(30,131956093378672),(31,123708950945945),(32,1085491219147260046),(34,131956496031856),(35,1008919578711842913),(38,50184320121860138040179832348880232454),(39,12323713132860325617675),(41,5838921742),(42,15906488491),(43,12281405466),(44,128100822999078),(45,1941675),(46,492782042222404198437019391436954727104537),(47,126453501796454),(48,9187564036076602826866),(49,13893058742),(50,131953609588783),(51,5301985306),(53,1121499123901980838),(55,74962293196215708481609896),(57,916150590515426508145647042576),(58,1121514516997644435),(59,571990564692568877030691463214),(63,8486434621845811585070),(64,11437499269896189689875),(66,16107823290),(67,368683),(68,2031802),(71,27650302008),(73,6937153602761000625204830342168598),(77,9150666050926625734753),(78,79724190720046),(80,1085458779393286190),(81,60152435040693134778096693731085385734),(82,1085481321864765486),(83,113809051181102),(84,113809051148334),(87,1360143716006092845),(89,614090803558139193378997846158),(91,9150621008333282263137),(93,8892172917275247042606),(94,377),(95,515043508537341656271311437958),(97,193520556695629),(98,19194372110),(99,66526292402190),(101,5050698835721705046509761050460177),(102,1080990362124550243),(110,250478230578380771200092570461841291067402),(113,9150620991289979502638),(114,1080984320984793200),(115,108207753141029769126404134),(116,1085481321462112365),(117,6863013053118949515321),(118,7139655797812611033232186573864985),(121,9187564043223495475315),(122,2332724721747607972720090565328922),(128,13356424607341898162211),(129,963872585039691790),(131,296761785104262134830914751935056557793395),(137,8486484171882576576554),(143,15101255866),(144,1823976542460633098),(145,68009715026031669142495374),(146,10552519478449352957966),(148,123159933321313),(153,3991996744684384869592982976155753736374108194),(154,117659959230615),(155,34760380900124920679948366),(156,4464562451641253642255),(157,9187564032779745599534),(158,4888570801089022132762108869853243),(159,3113061),(160,2332724718724998253256490438705158),(161,1116992773347549288),(162,10552240255270576652302),(163,1035928528602734689),(168,1841990941238583302),(169,1532018),(172,684626311486234648),(173,1085491215993020462),(176,569517405434962003546879049742),(182,9187564043226247184499),(183,792727002435403815),(186,69521278372141444151459974),(187,247605841616073900736551010327),(188,522480784801194013),(189,9187320822454533054599),(190,11437526324480443850790),(192,7584096347),(193,30225064163442219831934982),(194,925731),(196,157235464822791),(198,14362787926),(199,14362820694),(200,131956026753121),(201,123159128260722),(202,19193348110),(203,19193315342),(204,66528037576759),(205,1823976541990764550),(206,3858483555365438953539493286025219452189294618),(210,12483739763),(212,7261387395449863294512988818784282),(213,123159933567034),(217,91819019944070),(219,98416089710726),(220,837732210437816354),(222,14905419600110310195234),(223,13355960679953819361322),(224,95117554827398),(225,99515601338502),(226,1117024661197971568),(228,28789915662),(230,12987516754064487088144),(231,63228898762790),(232,130870426281324815894061103),(234,255045873156951779398740230154),(239,136354073067610),(240,13577785502141418053722),(241,10847144912192706764806),(242,100616656707630),(243,13208413755560453529638),(244,8043735295270669844679),(246,100616522227758),(247,127005875298350),(248,127004801294382),(251,1035920284480225327),(254,614091105789585084339478462614),(255,7302553858654636807934968194465862),(259,127005874307098),(265,123707273224246),(266,385041),(267,9150666051479267647654),(268,1013424279260496014),(269,226506979418129),(271,8892312542059513118865),(273,93469629595694),(276,72543592781531792009715758),(277,10994520702001000833034),(278,102815948431406),(280,103371644061222677013782550),(281,102815813951534),(283,15503646833),(285,1116995521522630702),(287,86445796998757453740326959),(290,103915459821614),(291,7932937721840172687406),(292,1121516168411824183),(296,132505111232683),(299,981898531509198990),(300,16107307055),(301,596755108650511747083009400879),(304,69520872489714884996612142),(305,131955220398127),(308,97318256042030),(309,97318255845422),(310,97317987409966),(311,94019452526638),(312,126458467762273),(313,123709756219537),(314,119861130453107),(315,1841990940500246534),(316,113809185431598),(317,23576710133417695477161994),(323,684626314036174864),(326,8855274910680901091346),(329,102262232588346),(330,97318390079534),(331,8892366574258851520558),(332,97318121644078),(333,132503030800430),(336,797231703320035375),(337,932347939015188526),(338,8043748803868984664179),(339,64685206127272410330783790),(340,9150598470541855088690),(343,157236270325771),(349,1441283834368696432),(350,11289668611578937106450),(352,131953878057007),(354,15090724729618878808074),(358,19194372239),(360,1805998431794724936),(361,819754100241612915),(362,72845123255674644926128174),(365,8486470648441726771297),(368,56829162313820535711506753681273577530),(371,8486326530504804843567),(388,1747451636638908488),(390,544998783407841367),(393,132506654818419),(401,9187564043226314358990),(404,4422077860617513885384143934709766),(405,8523413684433464639535),(407,199019188535338),(408,9150670554529072275598),(409,127005874577434),(411,1837523629186318408),(414,69823804979453883109654575),(415,968374537145081902),(416,810744701494034478),(418,136351858475160),(419,1751918947952836614),(422,9187564044321865908271),(423,1085460978416599086),(426,96767157788718),(427,1040432130646196270),(436,576949579437753851419110195246),(438,1044962122311065646),(442,1841990940970115082),(443,842268247806033966),(445,10552501493742019657754),(448,74962256293718160435380270),(449,1657386792058101839),(453,2621625),(455,981898531508928527),(456,465525387689586840804952077866808587239439),(457,14228750536),(459,8486470650642897723439),(460,1085468126920122414),(463,63228026216527),(465,1824007879146037254),(466,12027664488512367419398),(467,93468018196519),(469,968387731620216967),(471,8597025012095827361942),(476,8523413695980551921847),(477,9187564043226314096687),(478,8892267494516890845230),(480,8892375602350840225838),(481,1121523315976249390),(483,131955220144143),(485,1504258905692782599),(486,1040455773166034990),(488,1080966175620202543),(490,1121528813870252208),(492,47521726481594169395984823503139520518),(493,1121528813870391469),(494,17531121683048928624328710),(495,61057026490673648194641966),(497,64986515114352048893673518),(500,8597218666330316947502),(501,6899911046514189877294),(502,119856432029786),(503,12175256455500821782538),(506,810742502202130478),(511,827016489835519112375316299790),(512,6973711529760827613230),(513,1040432131183132718),(514,1080966727187955758),(516,1859771),(521,131953543487632),(522,132505983885488),(523,1085494515199189038),(524,1824012831176761416),(529,824250549150687278),(530,1040445324785672238),(531,7896138809286270738478),(534,118207701319704),(535,1040432681274720302),(536,72844680538322124657705006),(539,71334740857013389673750668),(548,1837523630058872904),(549,34760417793613067830550562),(552,842269897073451054),(553,7637758284318683316270),(556,62128917274703),(557,136355885252723),(558,1085466478256726062),(559,1040455770146414638),(562,131956428505135),(563,1040455770548789294),(564,1823983689890152463),(566,93469628833838),(568,1121528814205788361),(573,1751930493898776586),(574,842267148361449518),(576,132506252378321),(577,1859699),(578,1040455772629164078),(583,9187564043226314006574),(585,8707705471039519727662),(588,1950149901875003414),(594,7600851283172352196654),(595,203417369485362),(599,9150666051479267237934),(601,109407246106646),(602,981902380739747955),(603,1117024659453141020),(605,9187564043223428407410),(610,540494635031363618),(612,8043748798918967836787),(617,1040455223410811022),(620,1085460978416574510),(621,15089887040847741313058),(623,188022327394326),(627,9187523502031762809013),(637,14430077081),(640,132506251927705),(645,16711778457),(646,75264155675692297979297873),(647,15975704552955713871886),(654,1121528813870080169),(660,15238852620565615075362),(665,132503030603822),(667,981897978934591585),(674,50033080901646),(679,1121528813467689120),(681,8121114737),(682,32438814629902),(683,123709890822301),(685,1837662168725332047),(686,123160135155868),(688,8523377660581765038215),(689,7785422939),(690,436896997912944662),(691,193520556695625),(695,1666451723256750181),(696,1288077327485755417),(701,23623114844),(703,1085481322938507406),(704,177),(708,1040455772025577518),(711,16443531378),(718,9150670554527729844392),(719,6107086867),(720,15101255884),(723,116562125701262),(732,16711950540),(733,1080992018774810792),(738,8121114728),(739,1693419988130259017),(742,143617366974359995321851920390),(743,15053083657681976754216),(751,63228830932999),(752,1080943082922696719),(753,8265123247396108296214),(755,14315123814493904920648),(766,6576889867),(767,4243201550248355487778),(770,7261716725888061932480330596040783),(776,75264524642109966758838415),(777,1117015867520909405),(779,981897978128588822),(780,119859250954267),(781,69823509831548701609443443),(782,1396163716932059174),(785,1080967826297389200),(793,47834259308566),(794,1008926173768138800),(798,63779392602162),(803,50033080901658),(805,1121528813870309552),(806,6863013045421294633075),(807,247615512838154373681889107974),(811,132503030833198),(816,123157516869686),(817,75264487744095128156168307),(820,1121523314097201198),(821,157236001693722),(822,981902925864427635),(829,1035947767908229167),(833,1080930438875078768),(835,16711868620),(836,75264487744095128089059443),(837,136355885195379),(842,432),(846,9150566958536456036439),(849,1085462629361762350),(850,15089887040847405711394),(852,1794162),(853,3514655),(855,413),(858,569518312461471699435135221875),(859,1612345298024603689),(860,1121528812326428718),(861,1040449725315334286),(868,3318043),(869,1117024656701653048),(872,1085485721588998279),(873,15436669079),(874,1117015865104793657),(875,3547423),(876,14499591230488700059682),(877,13651108585133172252722),(880,1080990368231374945),(882,3186983),(885,3186987),(886,14020507366508054077548),(887,8043600134497303650358),(888,9187564043223227007144),(889,26391433527310),(890,166029410197518),(891,123707272380444),(893,98416425255046),(897,3186995),(901,3383607),(902,3449143),(904,3547447),(907,3959832602),(908,113647919167146770964578360),(909,55011437963718946114158640),(911,111834788980404120722473010),(912,72846304045475188767637681),(918,3547457),(921,3219787),(922,856740953425293853940064641050),(927,391843957598109710),(930,1117012562409021515),(931,1035908187906162790),(933,1072090532096612891804148555818),(936,3514703),(939,9596960790),(942,1080944184179867760),(944,3383639),(947,3514711),(949,157240296857617),(950,1085491220020101280),(951,3514715),(952,72543814300093262699692111),(956,1116972981198831736),(960,13577312604388663763017),(961,463901001343385614),(968,3449191),(969,3481959),(978,3481963),(984,409871001766641678),(985,819734300642893839),(986,63229502742570),(987,48),(989,3449203),(990,1085491219214500000),(992,1085491219147604110),(993,5839044663),(997,1013423729370775712),(1000,131956428611680),(1009,6510305360),(1010,199017712181283),(1011,463920795237351503),(1012,420),(1013,424),(1014,132506251894929),(1019,103372345069009481228836886),(1036,1117005965138223182),(1037,1121528813870399686),(1046,98968060395688),(1053,6107512851),(1061,118211661652110),(1064,1085497268072366281),(1066,1121523862913581171),(1067,824241204979908742),(1079,981864992377716826),(1082,14832722120),(1087,916145150349553544317935140914),(1088,9150670554527931400392),(1091,842273747646120104),(1095,544998784078979163),(1098,119860928594035),(1100,136355549462575),(1101,136351656902713),(1122,71333560143779537324466315),(1125,950359589014364275),(1132,1612415116274950179),(1143,136351656902704),(1147,98967590625448),(1158,63229167198250),(1164,8486430078658799058986),(1169,1121498023584948377),(1170,8486484121854327513130),(1177,66497856869814173953056908),(1184,463901001410535466),(1187,1612416773058781282),(1201,3449209),(1202,1117012562409168989),(1203,56),(1208,23623114832),(1211,428),(1212,8265069139327850340378),(1214,180238),(1215,104580127140965141401460814),(1216,8855477611153751400601),(1218,544750442739634438176733528204),(1222,132506654736553),(1226,63228831383590),(1231,136904298438801),(1232,98967590600871),(1234,1504252308622983182),(1239,123709487816849),(1251,1121528813467697312),(1252,1013423728900579470),(1253,8855473083357954695207),(1254,837748700830187535),(1256,8120623152),(1258,132505379897520),(1259,1288082823433101326),(1263,6973711533059362496566),(1265,23623114843),(1266,3514721),(1268,3481935),(1270,9187564042676491477199),(1275,30239791308823),(1277,1008886590141939808),(1281,3481903),(1286,1445703312900284454),(1287,1008924526245576761),(1293,463901001410535438),(1294,3547439),(1297,794715),(1298,3416445),(1299,1121496924475826326),(1304,554663029812921475432974958618),(1306,30789546983438),(1309,252231819058135054),(1314,416),(1315,213014),(1318,1121528813870309583),(1324,63779392733266),(1325,6510313552),(1326,1040455773166624934),(1328,100952906816085069752877070),(1330,1008926173768187931),(1339,123159933321309),(1345,968382784086392978),(1346,981898531508961418),(1347,8121114716),(1348,6577274922),(1361,175925551767569),(1364,1666398390298755122),(1365,69823804902845401987997718),(1368,136349642858551),(1375,13208332681418425950255),(1376,175929981067312),(1381,925743),(1382,72543814313632103021019278),(1386,3416427),(1388,63228831416362),(1393,131951059410991),(1394,25502294108),(1401,118211594215559),(1402,1504245711217672239),(1406,9150670557827942711496),(1409,208914994700379),(1415,59379735453738),(1418,202317723664432),(1419,13826056343),(1420,6107389999),(1422,3547184),(1425,50583642456143),(1429,199019188731978),(1432,190221619159069),(1433,132506722214096),(1434,3375152),(1437,1040449725517127830),(1444,1288149352678916118),(1448,1085494518957400233),(1450,3547192),(1455,86446682568592477694132326),(1456,1288077326143430681),(1462,91812912316438),(1463,8486466158589753508040),(1466,1121528813870096557),(1467,936862535705018507),(1468,13208413754460270772294),(1472,8560329705974331457736),(1478,7584096335),(1486,21475827765),(1488,1121528814205984976),(1491,157235464585233),(1498,12618554831199376433222),(1501,3547313),(1502,6107144206),(1506,2621617),(1507,6107553821),(1508,596756620472197869228625821872),(1511,96768432914478),(1513,1085491220019650705),(1515,73751411801025943633666201),(1523,1711434386572714076),(1524,96768164479022),(1527,842273746773524627),(1531,29922832695026112912244742),(1532,132506990280785),(1535,1666430276203339874),(1536,8265123229806674247776),(1538,75264524642109967228846280),(1539,190221619183645),(1541,1378133375638200343),(1547,14315123789751940145186),(1550,157235464552465),(1556,136904768463029),(1558,458800),(1564,21476352048),(1566,1540294300318351379),(1569,1121523315976560841),(1570,1044962122311319758),(1577,1044962122311327951),(1579,1035945575999725770),(1580,1121530463137489065),(1587,74962293182698311858643142),(1590,13208413748962376736809),(1591,1040432681274703918),(1592,157236001693710),(1594,113808983597131),(1599,132506722107595),(1602,136354475983053),(1605,62128917176368),(1607,1121528812259319953),(1614,14905419600110645796898),(1633,981897980947316763),(1643,127008760782983),(1645,1693419988063158328),(1646,21475221521),(1649,132505044328590),(1650,1121528813870399654),(1654,121510666264714),(1655,1049465171377447046),(1658,126458200121478),(1661,113259361722383),(1663,12322888959833724805134),(1665,5301985302),(1667,1080966175620202523),(1669,1585329197751697487),(1670,1657386792527921199),(1672,837768498281513018),(1674,56826413423925238221193362),(1676,132506721845420),(1677,8523413693231168536710),(1679,539769060099315557196938428422),(1682,16175046832),(1684,1504252308690165830),(1687,9187577558973266985127),(1691,1585320401255915597),(1693,56826413423925238221193367),(1694,1035927977571672118),(1695,127558852501670),(1698,136905372336297),(1704,132506655137993),(1707,794716),(1714,16108036281),(1720,9150670554526656102568),(1725,1085491219280551951),(1731,8855364996965891448886),(1732,927841582420713487),(1734,123159665287320),(1735,2028471242300489109506482273075206),(1737,1612351895497400358),(1741,9150670554525783654568),(1742,132502963716201),(1744,8523413690482456576143),(1761,128103306305670),(1762,968375087236792473),(1771,1116992770998689846),(1773,1121528813870252205),(1777,6899906541816393212043),(1778,15975704609030874193934),(1785,1121528812594897041),(1799,119857236893723),(1802,1008926177123631179),(1805,1008905284121591904),(1806,1950106471165780006),(1807,963872585039691799),(1808,117659959230487),(1810,1035926881885814886),(1811,1085495067438088337),(1812,1396163716999208998),(1814,21475762223),(1821,8744693534779314937998),(1832,1040445877024596103),(1835,130304208887976),(1841,1121530463808970936),(1844,1085497267669303441),(1848,828762946549137542),(1849,981863890114289680),(1853,1080983767806246939),(1855,53332421500945),(1871,891425031574052344718489354278),(1873,9187564043226247192749),(1880,1612416770911297606),(1883,981902378725490711),(1886,1010267275345448851108805279782),(1891,981886985562406939),(1898,131955220652110),(1899,1117005969499996217),(1900,810742502202245148),(1901,1080962878159519856),(1903,132506721951920),(1905,13208386727914703872047),(1908,981883686357368922),(1909,8855473096552094556231),(1910,86445796998759657125896270),(1912,1711499813621301326),(1914,96768433111086),(1922,9150666051479267893455),(1926,157233317101585),(1927,72846304009446391815987376),(1934,202317723607057),(1936,1040455771018895529),(1940,8486484176278274039822),(1942,1450040),(1945,842273747645841542),(1951,343),(1956,968376736571383955),(1966,7583760431),(1967,6510206993),(1968,185),(1982,991287),(1992,6510215197),(1993,925713),(1994,56630687948822),(1995,66528171884636),(2001,1080983769819512859),(2005,8855419003328787046479),(2022,1035951067315855456),(2028,981884784526180375),(2029,66497856833785376934101137),(2031,113259563843727),(2032,8855446081557708406826),(2034,981868287690743863),(2036,1441288234830872631),(2037,1080977167783157775),(2042,111230030769504917283151920),(2043,2957639),(2050,7584047133),(2052,238060374720559),(2066,109416642148230388211515466),(2069,1666398390298886194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2523580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243413e80e91009 0x19ec3db8b1919ba 0x1abc39181ab044a 0x460158011010a) (w 0x8543fe8bbb1c4d 0x42036c02b0d2a 0x2302008c0850626 0x1d2a055c0110526)) (q (w 0x289411287b7027e 0x440018a450d2a 0x10f2008c0ab0056 0x2e415040ab98fe) (w 0x120c79087c1016b 0x174475183d518fe 0x3a623a854f13da 0x8543fe825b0f6d))) (q (q (w 0xac0428011118e 0x337412d880481e3 0x1c8c33d8b190f6e 0x21400880e90d5e) (w 0x3c4015808900c6 0x1f0405a89c681d3 0x31fc59984831e42 0x3a42e88ea307aa)) (q (w 0x11d4044802b00c6 0x37ca05ac0850022 0x17743fe8d1109fe 0x18c030806d042a) (w 0x2d4008808913da 0x742030c0850056 0x1a5458c87b7120a 0x27b4030802b0006)))) (q (q (q (w 0x2d404280110112 0x2d442c78c588057 0xac75184bb0de2 0x440448063016a) (w 0x11c45b74011810a 0x243456c85f907c2 0xc02388aa8057 0x4400240478022)) (q (w 0x440c94005808e 0x1f8c4544005800a 0x1e4c2c581a8808f 0x1fac391815506de) (w 0x84c45886af107a 0xc4508859115a 0x18e08f800480c3 0x3bb2036c4f50009))) (q (q (w 0xc52042c01104e6 0x4247ca40b59ec2 0x26540e980b501d3 0x1b5c4cf8085073a) (w 0x2002042c0610d2a 0xe2c18a40b59f26 0x2d41ce899503a6 0x3a434a872d0022)) (q (w 0x63c0428011016a 0x14044806100c6 0x267c1398b5e810b 0x14042805f016b) (w 0x22403186950dae 0x289c344831480bf 0x24c0848e1f0676 0x444bb8767031e))))) (q (q (q (q (w 0x267c7078056810b 0x140308093800a 0x15a074c05f0112 0x21407483ed02c6) (w 0x224031800500c2 0x234051405f80be 0x23241238161012e 0x1fac3d2892d11da)) (q (w 0xc45980cd0022 0x1dac407406180be 0xa340e9899f0c9a 0x63c7758c3d132a) (w 0x23b4002804500c2 0x1b5c00188b3125a 0x17c4bb87670d2a 0x1aa402fc0890022))) (q (q (w 0x3b1c323883c80c3 0xc10988a51152 0x2160308011000a 0x1f9c30c84470339) (w 0x22ec45f899f07ce 0x27a4008885d1186 0x28e4bb876f0fd6 0x24e04280610125)) (q (w 0x224036818f0146 0x1312036c00500c2 0x1b40c28f931012 0x1b602f80890cde) (w 0x232447680930451 0x184008808900da 0x24740dc4061810a 0x17c030892d10ee)))) (q (q (q (w 0x33ec2aa82c080bf 0x17c002899f15c6 0xf42030c0110112 0x17e02f80611596) (w 0x5da030c32d1061 0x291c38b8967051e 0x84c41e81550f6e 0x228442c88ad1166)) (q (w 0x30b2036c0050006 0x129413e841301d6 0x1b40f7801100ee 0x8dc036407780be) (w 0x267c03b408580be 0x81c7d18d070d52 0x224036800500be 0x267c804405f810a))) (q (q (w 0x224042869507a2 0x51202fc00500be 0xc52036c5710132 0x28203bc12703da) (w 0x106464e40858846 0x21604281468127 0x28604485090009 0x84c41e8b611039)) (q (w 0x23aa051c0031142 0x17c00888bb027a 0x273408140e9831e 0x2034404805c81d7) (w 0x1b5c35787230fe2 0x113c0ff405d8d2a 0x33fc1ce879d0b16 0x44441782c51056)))))) (q (q (q (q (q (w 0x2345d38c1d02be 0x17c30680eb00ba 0x291456a86950dae 0x1fac3c988d913d2) (w 0x3ac41de405d831e 0x2d4243862b073a 0x1fac3c9805d0a66 0x1a5436b80a301d2)) (q (w 0x176337805f031e 0x2d60c7801105c1 0x39a2078c2870c2d 0x3c41a7853300aa) (w 0x2d40928083011a 0x19bc00880e900ba 0x1b5c05189770ece 0x17602f818f0d2a))) (q (q (w 0x2d60088cc306f5 0x387c075899f1691 0x1862074c0a10112 0x23402b80f1133e) (w 0x1aa405a80e9024a 0x1a5436b80a300ba 0x1405080890022 0x56202bc063031e)) (q (w 0x1b42b88555133e 0x1764bb86ab0132 0x3bb410a899f1001 0x25dc355823f00ba) (w 0x63c008c0890022 0x15c002805d80c6 0x120c1b640578142 0x18e02f85d1034a)))) (q (q (q (w 0x224031850900b9 0x84a02ec00500ae 0x1ae40d186f10976 0xf6c2e880030782) (w 0x2e8420d89c70a12 0x17c27f84810b72 0x14240c780110112 0x224002805d09ea)) (q (w 0x51c4fd400380ae 0x25dc3b38230800b 0x15e1a580028023 0x24c202ec6850005) (w 0x243202fc9350f6a 0xa031c9150fa2 0xb24001406d8586 0x2861b280028113))) (q (q (w 0xa051c35f0005 0x5c400140b582e6 0x3ae0b5800281d3 0xa078c3610005) (w 0xd8c00140fb82ce 0x40e02b82bc81ff 0x592085c0570455 0x54c001411f80ae)) (q (w 0x49e1ad8002824b 0xa09ec22d0005 0xd7400141458466 0x54e1658002829b) (w 0xa0aac3590005 0xa8c001415986ce 0x57e02b83dc82bb 0xa0b0cbef0005))))) (q (q (q (q (w 0x34ec00141639506 0x59e68a800282cb 0xa0b4c0571815 0x221c001416b9a7e) (w 0x5ce204800282e3 0x347a0bbcde30005 0xddc001418580ae 0x64e1cb8002831f)) (q (w 0xa0cecf490005 0x147400141a387d6 0x6a62008002834b 0xa0d5c9df0005) (w 0x1ac00141b5880a 0x6e6218800280d7 0xa0ddc4510005 0x1fc00141d1875e))) (q (q (w 0x75e02b85cc80ff 0xa004c0090005 0x15c1ec40bb8176 0x38e071800283bb) (w 0xa0fac23b0005 0x11f400140338066 0x7ee14b800283f3 0xa100c4930005)) (q (w 0x5ec00142079e66 0xee02b803a8007 0x1fea02bc0570721 0x18fa0bdc8b31f26) (w 0x45406880d31a7a 0x21e043815e8413 0x31c4182808302dd 0x57e38886d7023a)))) (q (q (q (w 0x2a600480a90755 0x5be19c81e500d5 0x18e2105c6d512cd 0x24c2107cd3d1bae) (w 0x143bc42118b16 0x2fa444a8af2800b 0xaea112c0070cda 0x39cc5f342298aa6)) (q (w 0x24242fd888e8457 0x9e45f481d303ce 0x79e3eb821b0456 0x9f44e887b51161) (w 0x1abc02f81c503ce 0x18c02e87eb0f26 0x17ec49241e7843a 0x44c2fd81c48437))) (q (q (w 0x71602e821d03ce 0x38c34a872d0451 0x239a0e2c1c503cf 0x361c023422b8706) (w 0xcbc3a288f0808f 0x8be10e8fe0845b 0x23b20e2c1c50249 0x8c6496890b037e)) (q (w 0x8ce47186051215 0x5ee4be811d02f5 0x4642318f910309 0x6544be8805019e) (w 0xf84130808304f2 0x1ed4595821d00a2 0x22a448589090b16 0x1fac3d286950dae))))))) (q (q (q (q (q (q (w 0x1e5c0ff40519446 0x1420c2c47b04f6 0xea028c12500ba 0x1bac08542359076) (w 0x14fc3c0823d0612 0x13c3da85fb1916 0x242c48480c31a16 0x1a5436b88e3120a)) (q (w 0x1d4435787ab0ef6 0x3b5448c40c392ee 0x17402881908217 0x2b9428d819480a3) (w 0x8741f082610106 0x49448b8063204a 0x1abc3eb86d71206 0x17434a87eb0f4a))) (q (q (w 0x3f34262406380a2 0xabc0c4883b0076 0x1e9403188e51c2a 0x19bc34a87eb0dae) (w 0x244448b88ab038a 0x174028890310e2 0x1a543968fe880a3 0x34642df8cda80c7)) (q (w 0xc844e8827d0323 0x7160fd86af0f8a 0x8743f18c751511 0x7140fa80330422) (w 0xfa468c406380c6 0x18c028423783f6 0x288c454406380ba 0x49402e80630473)))) (q (q (q (w 0x8ee1ca838e80c7 0xbdc17c899512fa 0x162c4b38fe50196 0x2944368909100a) (w 0x18c02e8a2300fe 0x49402e823900a2 0x9f40c8812480c7 0x7ec48d86d513a2)) (q (w 0x64635787c51156 0x25f43cd801d0745 0xbe474f85af148e 0xc7c41480cb05ee) (w 0x19bc0928fcd12ce 0x1cb43c98aa30322 0x240c40386950fd6 0x18c455891510e2))) (q (q (w 0x144052860d00ba 0xabc24e803a803b 0x23c41088b230312 0x1a5436b81c512ca) (w 0x18e0ef87eb0f4a 0x77c0318dd70ac5 0x49400e805d00a2 0x5443ce40638416)) (q (w 0x159402b81ff014b 0x31c40c4839d0b16 0x238c43689091d6e 0x1fac3c987671152) (w 0x1cd43f487bb0ade 0x1dbc34a86d7031a 0x1834454824912ee 0x15e51181250cde))))) (q (q (q (q (w 0x8d2065c4951645 0x3f3415781891c2a 0x15c455890311ca 0x1a543f586d70f4a) (w 0x14402e8063024a 0xe54013401d803a 0x14605480b6804f 0xb4429d86011f2d)) (q (w 0x125424e81030e0a 0x2e7452c863b0b8e 0x1a5439682f50ca6 0x1fa43dd86af0f8a) (w 0x3f344818911122a 0x7402e80511236 0x6d45c688e280a3 0x18e16d84c880af))) (q (q (w 0x21a0a8c5ff11c1 0xf9c0df804f1076 0x2de41ca806302a2 0x1a5436b858b0202) (w 0x1e943c989770ea2 0x1eac0da822b0fd6 0x26c00980070d5e 0x13c11a40638dc2)) (q (w 0x18c478821107ce 0x25dc3a886950dae 0x4c0da87eb0f4a 0x2012027c0570136) (w 0x54202bc8e31ebe 0x179c065406390ca 0x20ec13b8347066e 0x1f9469b82af0ace)))) (q (q (q (w 0x15bc02b806307ce 0x1abc3bd86950dae 0x1fa43dd87eb0f4a 0x89414d817080af) (w 0x15c031c0bb067e 0x4e0a380850026 0x15e07580fb0385 0x23c40df821d01c5)) (q (w 0x1fac3d28931121e 0x7402e804f0026 0xe843d8401380a2 0x20ec157803b012e) (w 0x240c7e68e1511ca 0x1b5c3d28013122a 0x17402886950fd6 0x9c1114013824a))) (q (q (w 0x9e41f0821d0882 0x162c0f08b2b0f6a 0x20dc19440279212 0x291c1ca85df02ae) (w 0x4240bb899512fa 0xc4473881f903a6 0x5c419a807500d6 0x2c413c818f07ea)) (q (w 0x30a2027c02902de 0x51421380ff06d2 0x63c1fa817502e2 0x146014816f04f2) (w 0x1fac3d28181004d 0x9e0da86af0f56 0x4ea042c279031d 0x2dda043c38d08d6)))))) (q (q (q (q (q (w 0x25e053868708d6 0x9bc47b833500d5 0x10fa058c16f027a 0x21ba05dc0ab128e) (w 0x3ba2065c029012e 0x32c03a8687010e 0x162c05d40cb82de 0x9c51180ca8177)) (q (w 0x3ae22189708197 0x4240888a27104d 0x20c053897d040e 0xa447980eb0176) (w 0x1fac3c986af0ef6 0x9b402c8ede81d7 0x53c18b80ff03a6 0x1b5c4be81950212))) (q (q (w 0x81c02cc0830d2a 0xac05d821d014e 0xa407587e30886 0x32c3f58793004e) (w 0x17400e801304e2 0xae0278050804f 0x27ea027cf930369 0x386a04bc029012e)) (q (w 0x25c03a8687010e 0x195c70d408782de 0x27ec0fc815d02ee 0x5d40588058812f) (w 0x301c42480970016 0x23d436d8497055a 0xac403804f010e 0x25dc3f4876f0f76)))) (q (q (q (w 0xa401389151206 0x74009805d02de 0x4f400181f8804f 0x17451180c28007) (w 0x105420f402b804e 0x3c23f860700f2 0xff443780750d0e 0x3d7c40285330376)) (q (w 0x288c031816f11c6 0x162c1e5803a809f 0x112c479403b87ce 0x15bc471886d1212) (w 0x13c51187e90f76 0x74009805d0056 0xabc01d4013804e 0x1aac3a887a5003b))) (q (q (w 0x23944bb883b0fd6 0x4c48a89031c2a 0x4e092805d004e 0x17a013c7b51211) (w 0x87435787230452 0xee0418bbc8057 0x11d4198826b04a1 0x44a015c0130056)) (q (w 0xac10e80450bf6 0x13e0fc805d0026 0x34646cd820d17d1 0x56c0d0814280b3) (w 0x1642df81f51fbe 0x13c2c080131a32 0x13e015813d03f2 0x8c2013c0271215))))) (q (q (q (q (w 0x1e9410e81130bf6 0x474530405f8fd6 0x18a40c68eb70886 0xb40cb805502c6) (w 0x9f402c83550106 0x13c003805f0f6e 0xac4bb86ab0ea2 0x79c015c05d027a)) (q (w 0x9f44e88024805b 0xac071802d046e 0x3adc0ab86f68057 0x6344be819518e2) (w 0x2292016c9770d56 0x22a4109883d1662 0xae0158124809f 0x15645b85531165))) (q (q (w 0x1dbc355866b009d 0x42a02fc18d12ee 0x4a03cc027073e 0x25e015808789ea) (w 0x634016823b0f85 0x4c02e802500fe 0x62c008407f812e 0x13d40c6802d00be)) (q (w 0x1fc009802b00ba 0x3f941b74011824a 0x794103830e8057 0xc6413e834102ba) (w 0x2840ac89670f6e 0x3e4077405f8152 0x79413783491096 0xfc1f1819d025a)))) (q (q (q (w 0x2a40fc81450026 0x4240b0407f8022 0x5d4041826f032e 0x5140a681f900fe) (w 0x2a44bb86ab00ba 0x1b6c417407f8022 0xcb42168825104e 0x81c0ae827d06e6)) (q (w 0x1fc01980ff055a 0x4c2bb805f007e 0x1a54396805d0152 0x4409287e90f76) (w 0x3bc17488f680bf 0xf8c0ce884b03ca 0x20c52381750212 0x7e40138bbd02ae))) (q (q (w 0x87409e8145029a 0x17c25b805d0152 0x10b202fc011024a 0x259c18c832d1b8a) (w 0xc441668bce80ff 0x259c3db831904fa 0x57204bc9770d56 0x17c04b82070b02)) (q (w 0x5d202fc0110152 0x4c0a280b109ea 0xaaa058c0110152 0x41a061c1a902b2) (w 0x68c0d9833509fe 0x65c0848a27062e 0x1aac05481750106 0x3fc061812512ee)))))))) (q (q (q (q (q (q (q (w 0x4c27a80510162 0x4402f816f00ba 0x30c311815c8187 0x144058816f01fe) (w 0x17c02e801309ea 0xc1c34440518022 0x2c4028815308a6 0x174008812500be)) (q (w 0xf8c137833080a3 0x2a40a282070026 0x9ac315405f8022 0x51402f817519de) (w 0x11d463380110152 0x1b4c18b405f8026 0x195c0b8833104da 0x17c1cc806f0c56))) (q (q (w 0x11d4008805d18ce 0x19f4035405f8026 0x315c5e48c7f04da 0x11d405481750a0a) (w 0x1be008801313da 0x1bc0538ce3054d 0x14423a805f010e 0x200a028c0110026)) (q (w 0x1154794405f80e6 0x86c092406f811a 0xc64084849880e7 0x42a043c30f062e) (w 0x17410e812500e6 0x1ce0088051036a 0x10b403b812b0d69 0x1ad203bc319065a)))) (q (q (q (w 0x9f477a81ed0616 0x1fc0a98077185a 0x12da03bc12501c6 0x9f40d48bcf0076) (w 0x3fc04387b703ca 0x5c201dc1250d2a 0x81a03fc299052a 0x1fc0dd8ef503da)) (q (w 0xab443f806f00be 0x1eec03b82330076 0x4943f587e90f26 0x4c2bb805d00e6) (w 0xee00881b500a2 0x1e4013801d11f5 0x17435587510f4a 0x1d408589770fd6))) (q (q (w 0xc47b80c9024a 0x440b7821d027a 0x34bc1778662803b 0x1a544b380870632) (w 0x1aa013c12501fe 0x11b4616405f8d12 0x9c02f8319060e 0x4401d801d024a)) (q (w 0x9a46cd401d80a2 0x1a52013c13d03ca 0x17e4089403b810e 0x21fc79484430c52) (w 0x81c02c80630106 0xec156806d08ba 0x4f40a2805d004e 0x4943f487bb043a))))) (q (q (q (q (w 0x9e0288011003a 0xee3db827d1ae1 0x110c440838913a9 0x1ad4041887f1e52) (w 0x7b4185859d179e 0x1b40a981b908ba 0x17401d80ff055a 0x1fa43dd80270732)) (q (w 0x4400e812500a2 0xbcc3338480804f 0xc4413480db0c52 0x534093833500d6) (w 0x4f400188f700b6 0xe008816f0026 0x9c00180970021 0x181c2dc403b803a))) (q (q (w 0x7b45e781c1118a 0x6e422e817102aa 0xc01d806d02a6 0x4c00e802702de) (w 0x9f461c40038022 0x7607880028027 0x20c1888013179d 0x53c52381950212)) (q (w 0x25dc355801d0006 0x4600886950e5a 0x4e07480b50e8d 0xe00180a30021) (w 0x25dc3b38bb50319 0x95c13785bc8023 0x120c7828011072a 0x76092800300ba)))) (q (q (q (w 0x120c00184af03f1 0x62413b855a804f 0x248448588ed055e 0x2794355819910f6) (w 0x243a01dc05d12ee 0xec49a88f108b2 0x7402e822f008e 0x8b201dc0270192)) (q (w 0x11402e804f1efa 0x25dc3b7821d0076 0x9c00e87eb0f4a 0x7d45e7401d824a) (w 0x259c3db832104fa 0x56405089a0804f 0x49401380548077 0xe54008401d803a))) (q (q (w 0x116506836e804f 0xecc52e826f04ad 0x2fa42d88256809f 0x1441378da080a3) (w 0x14609e8d190c52 0x864288814b17ad 0xfec1c6845b190a 0x9a40b58621087a)) (q (w 0x2144027805104d6 0x51402e805b024e 0x120c09e803911ee 0x7e40448003003a) (w 0xc01c88f7090a 0xe6241813d003a 0x229202ac29b1319 0x1a2c03e40598dde)))))) (q (q (q (q (q (w 0x155c1a2893305e6 0x17e07c89af0a02 0x18e7be86611151 0x1abc2c087c50e31) (w 0x741908653027a 0x16045fc87e280df 0x1d645488ab00e7 0x1bc48d8073121d)) (q (w 0x23dc0a2805f00ea 0x49c02e813d00aa 0x7e400e805b10a2 0x1562418003079a) (w 0x22944548bc71079 0x243c5e3885280bf 0x17c037807391e2 0x15602e803900aa))) (q (q (w 0x16419080bd19b5 0x2e042df869d031a 0x16c4288055031a 0x120c00e800300ba) (w 0x2aaa01cc14d0072 0x7f427d81091136 0x3c3c012847508d6 0x120c01983b30e42)) (q (w 0x2b411140558006 0xec05089af001a 0x3df402f400d82b2 0xc1e68063001a) (w 0x16045e7400d8906 0x15400681f500c7 0x88a006c003082e 0xec08e827d0eae)))) (q (q (q (w 0xe9a01dc1ab0352 0xc8406380450106 0x20f46eb8178808b 0x11602e80451152) (w 0xec02280330d39 0x3fc02e800d031a 0xe4001801d082e 0x11d437d81fc801b)) (q (w 0xf343908f0f02ba 0x34947ed40558006 0x2c06f86a3015a 0x105c169882d08ba) (w 0x42451d406f8006 0x2f3c16a808302c6 0x1fea03ac3211e5a 0x229445488ab1cfe))) (q (q (w 0x84a03ac4d900ea 0x246a03bc5010552 0x243c47888131cfe 0x70c26c807700ea) (w 0xab403781cb0112 0x17402a83cd02aa 0x120c00680030072 0x74c77a406f803a)) (q (w 0x2744388827d05fe 0x17c03983210d2a 0xab4241805500de 0x7401c800d00ba) (w 0x1be190873e80ab 0x22a4039c5ff1155 0x6340378859115a 0x84c44d873e80df))))) (q (q (q (q (w 0x20c0e9806f0a02 0x20b422e86a31dea 0xcc0c68003082e 0x1c2c3918ac080df) (w 0x63203ac11d060a 0x84c456885900e6 0x74c13e80751152 0x2240e1845302ba)) (q (w 0x10940c682ad00de 0x2f3a037c0330006 0xc04041870b011e 0x1ce08e83211476) (w 0x634019806f0089 0x1a7403980588067 0x17402a818d0066 0xe400e800d055a))) (q (q (w 0x76078800d824a 0x53c0ca808300c5 0x25dc355801d001a 0x85c7908c6e801b) (w 0x340b981ef0702 0x336c480401d8006 0x1c9c3b0896309be 0x14413e83730e46)) (q (w 0x346c18c805d00b6 0xc421783e30212 0x5c42df81d1072a 0x120c5a885b50b12) (w 0x740f7813d028a 0x28d2018c003001a 0x100c21781090632 0x3bd40dc808304fa)))) (q (q (q (w 0x740f7803106ae 0x360928003001a 0x2a1200ecf3f1769 0x1740278145004e) (w 0x12d2013c4830006 0x22417980ef0cce 0x388449180f70063 0x9c041897d0212)) (q (w 0x23dc093805d009e 0x4f400184830786 0x3841794027801a 0xce04484eb0cf2) (w 0x1cb46c687f70055 0xe4c02f8e210ece 0x3e407b89770d2a 0x175c019803101fa))) (q (q (w 0x120c1e188f70b66 0x34093805d027a 0x138c077402b8006 0x16c433f82f1188a) (w 0xf0c47b80890056 0x4f4001800d0906 0x120c33c85b28057 0xbcc58b800d0006)) (q (w 0x49c044802b01b6 0xc24183c311ee 0xae013800d027a 0xc634a8e1d00b1) (w 0x7a4019cd650b65 0xe627c80ef0952 0x63401c8b170065 0xac18c82e90062))))))) (q (q (q (q (q (q (w 0x23dc02e808903a6 0x4f400184830786 0x208a015c027001a 0x11c4eb8fd9134a) (w 0x8bc4be86ab0ea2 0x20c27e85bb12ee 0x16f45f48d1b072a 0x174013802b0b6a)) (q (w 0x3424183c303f2 0x17400840278006 0x120c13485bd072a 0x9c135800d006e) (w 0xc74180402b8006 0x2c8c31b81bd0316 0xffc07a85350746 0x2c3c69486030312))) (q (q (w 0x23b448583e71512 0x11c7fa887b1242 0x1aac3a887110f56 0x25dc34a86af045e) (w 0x17427a827d043a 0x16fc1ca802b1a36 0x9c13485b50b7a 0x120c1e188f705ae)) (q (w 0x9e09e8003001a 0x18cc24b8b151215 0x1abc3d58059023a 0x63413e85bf072a) (w 0x119c2da85bd00ba 0xc0f88485079a 0x9e07880270906 0xae30d89810261)))) (q (q (q (w 0xc612280a70381 0x3b6c77490051db1 0x117c0b3803b0062 0x9c0b9802b031a) (w 0x632018c00300ba 0x16e471080338bc6 0xaac00d838d0a16 0x72c0e1815d014e)) (q (w 0x5cc22f802b0062 0x1740138003001a 0x5944658b3a8037 0x19a4007815901fe) (w 0x3c743fd402b8766 0x57c3d588b31156 0x22aa018c6950d5e 0x47475b88b30e36))) (q (q (w 0x33b4566808312fa 0xc413e824d030e 0xec07f82ad010a 0xc60c6848308be) (w 0x61c1268b6d1de9 0xfc10985571c42 0x3fc15680df0062 0x117c621800f0076)) (q (w 0x34015818d0906 0x2c02e80270006 0x355c600402b8036 0x3427a84fd14ee) (w 0x2f3c041817a8063 0x2a141ca801c8073 0xe4c2818e20803b 0x9b42de843712fa))))) (q (q (q (q (w 0x934127801d0106 0x214621800b0072 0x117c0078031031a 0x342ae80270906) (w 0x20c01640398006 0x7201dcbcf005b 0xc40c68039005a 0x6c005805d0056)) (q (w 0x20c13c817a8017 0x140c00883950b4e 0x63413a80ef026a 0x3fc05082ed0062) (w 0x3400d800b0112 0x6a2005c05d004e 0x69a008c1670b02 0x5fc0c3841b0402))) (q (q (w 0x13f434384f500f6 0x16200dc159001a 0x1a54388801d8c3a 0x6c0c68d1b03a6) (w 0x56407f82ad01be 0x120c22f8011001e 0x2c02e80270006 0x143452d87708023)) (q (w 0x7041258245013a 0x1abc3eb8ef106d6 0x6e001800d14ee 0x6545328b8d1cf5) (w 0x6c00782450106 0x1f5c4bb86ab1de2 0x52007ca770d5e 0x4453b857b14ca)))) (q (q (q (w 0x174005897713ca 0xea00ac00d09ea 0x268407f800f0496 0x17400880151a36) (w 0xc241845f0016 0xab400e400f804e 0x63468d81d3001e 0x120c34a80150e22)) (q (w 0x3e005805d0006 0x21d477a83df0555 0x1c40b181870b62 0x6dc27e86870262) (w 0x3433f85d701fe 0x74c00e40118006 0x1c44008818d1a36 0xb8c17282df0d2a))) (q (q (w 0x28407f82ad0112 0x72c0e3805d0006 0x2c013800f02e6 0x13d40948a0e801f) (w 0x44638818c8023 0xdbc13e8bcf0106 0x25dc355805f0f6e 0x2c00786950e5a)) (q (w 0x2e013800d00ba 0x6540418bc5179d 0x1a5439689770d56 0x2e013800b029e) (w 0x7c4111817319ad 0x49400180270016 0x18443258c048017 0x376c32b86a307ae)))))) (q (q (q (q (q (w 0x120c24781a50de2 0x398a007c003024a 0x18d2008c2e505be 0xd423a818d1462) (w 0x14dc4bc4015949a 0x540b6863514ee 0x4407f814f00ae 0x30a468c827d0a66)) (q (w 0xe540f8800f0396 0x17440d816b091e 0x2c09285d10906 0xdb2005c003001a) (w 0x1ac09284830cfa 0x2c001800d03de 0xbfa005c8990007 0x259a006c2b10636))) (q (q (w 0x3e06680af0266 0x280c3c9870d001a 0x24b44e587eb0fd2 0x2b2c43d89211166) (w 0x2e005866f0006 0x4641784fd0319 0x274460b847b0605 0x3b5c4738865001a)) (q (w 0x24404c87e90e1a 0xc843e28674801b 0x31b42cb81bc802b 0x8842c58ee30336) (w 0x1e0c1048119044e 0x1e4c501897d0dea 0x7640be87bb0fd6 0x3af200dc7e90e1a)))) (q (q (q (w 0x464101822704ee 0x25f450d87830412 0x7642d587e90f76 0x19ca00ec7eb0f26) (w 0x82419081390b2e 0x1fa43dd86af0f8a 0xbfc0d7801b0ca6 0x1fa438683210606)) (q (w 0x15fc478401b83b2 0x204c1ca80830132 0x84410a8abf003a 0x1e4c306801b1106) (w 0x194c00a401b8fd6 0x1abc00d8931002b 0x3b7c07f40278006 0x180c02580168057))) (q (q (w 0x1e0c4868a890bbe 0x1a342058d8e802f 0x844ca402d950e 0x6542fe802d03b6) (w 0x1f5c4bb86ab12fa 0xb635787c50b8e 0x9dc4558449150d 0x2540488d890662)) (q (w 0x171c06c802d0106 0x34f445b8dd70c76 0x216445688b1041e 0x1fa43e287bb004e) (w 0xc600580030d5e 0xc1408e86870319 0xc3f4870d03b2 0xe941028e28806b))))) (q (q (q (q (w 0x2afc2d58e9f078a 0x11e40e6403983b2 0x4201dc4431af6 0x1aac4be8c71021e) (w 0x323c406401192ee 0xfe04c808b11d6 0x280c37a858b0039 0x162c01c401d8fd6)) (q (w 0x9dc3cd87410073 0xd40d782b908d2 0x19bc30680e7071a 0x1fa438687eb0f26) (w 0x26404a808303b2 0x5a01ac0030122 0x35416c86b70306 0x6145238303060a))) (q (q (w 0x162c7718995078a 0x24401a88e710ca 0x76400e80950132 0x1fac3c9866f0c1a) (w 0x5e00187e90e1a 0x5246e140358022 0x38ec0b380c1000e 0x18a41298e5704aa)) (q (w 0x389423c829f0156 0x22c01f88eb101a 0x5c01a80830132 0x2e00580310006) (w 0xf1410182770b9d 0x26540e782650042 0xd623c80ba8063 0xfe0418d890f66)))) (q (q (q (w 0x9ea005c00b0049 0x24840074045878a 0x22643378acb10f6 0x1e4c50182d703b2) (w 0x2b2c496400f8fd6 0x2c0018065001e 0x11e08a8080801f 0x3274008825f08d2)) (q (w 0x2c16b80270f6e 0xc3f4870d001e 0xe2008c91d10ee 0x26413b87410f3a) (w 0x7643068047012a 0x286c02481ad0cde 0x1c343f587931282 0x9c00180110fd2))) (q (q (w 0x36742d54039801e 0x244140827f17ee 0x72c023801d012a 0x1fac3c9860d05ae) (w 0x9f40ec87e90e1a 0x2c013866f0072 0x460018011001e 0x89c110820903a9)) (q (w 0x280c379826512fa 0x763f487bb0fd6 0x9e3f58793007d 0x19bc018827f03a9) (w 0x22b442c860d05ae 0x83c6eb802c8073 0x8242fe8039116e 0x9c4be8195003a))))))))) (q (q (q (q (q (q (q (w 0x280c4bb86ab05ae 0x21643f487bb0fd6 0x4469e88b1115a 0x2e0058003001e) (w 0x1fd440481391025 0x38b4496400f8116 0x2afc02285aa8023 0x1fac3c9887b019a)) (q (w 0x9c448a401d83b2 0x20bc36887ed0026 0x1c8c4758011101a 0xc78680670d5e) (w 0x291c08789770d56 0x5c00d4011829e 0x1aac335818d0022 0x2c001814f12ee))) (q (q (w 0x4c565801c8027 0x19ac048818d0022 0x53c0338a47032a 0xc4bb86ab0016) (w 0x1e4401a80648023 0x229404188b10fd2 0x3c3403381950ff6 0x53c34a86d70022)) (q (w 0x98a005c0030016 0x19ac084818d0d76 0x1b5c04c8083148e 0xdc78240118d2a) (w 0x3412f89d08027 0xc0a006c09911e2 0x335c19e401784be 0x992009c0030026)))) (q (q (q (w 0x14c0c6401b93ee 0x23bc3888016803b 0x24d200bcab10d2a 0x1abc3db8285002a) (w 0xa1427e8830804f 0x31c40c6810f0036 0x28744be89770d56 0xc1e380030d2a)) (q (w 0xd40138002806b 0xd60c18266804f 0x24a44b3831b05f6 0x6c1408119022a) (w 0xc34a8a1d12fa 0x246a00ac6af002a 0x5200dc6131aae 0x3424180030776))) (q (q (w 0x120c00580270776 0x4c00e400d8006 0x2b2c00140158906 0x3e4402381dc803b) (w 0x272422181d3122e 0x1d741db8e510b7a 0x1aac28a8023007a 0x8e34a871112ee)) (q (w 0x242c19584970965 0x742f080230ac2 0x63450e818b0032 0x120c00986950022) (w 0xc00a8083012a 0xba008c00b001a 0x4e52e8c53041a 0x560c6811d0065))))) (q (q (q (q (w 0x684402859f001d 0x17400a8041002e 0xeec4be80830116 0x4c0c6811d0022) (w 0xc005800d0906 0x7ac035400b804a 0x143c681400d8672 0x193a007c0990d2a)) (q (w 0x46c49a890b173a 0x3c68183331596 0x1a5450e80190e5a 0x2e7426d855a8023) (w 0x245c490855a8027 0x196c581890a802b 0x1f8400a86a500ba 0x245c43d89210f0a))) (q (q (w 0x2d54001828104fe 0x4840cb401791da 0x3b464e87850dae 0x10c27e8831064a) (w 0x1ac0ce81f30eba 0x9fc14080170632 0x23b443d89210006 0x14a459a4017922e)) (q (w 0x5c58e8785002a 0x56476887b0006 0x23b447e805d1f55 0x17f41ba855a802f) (w 0x25f4033883113ca 0x5406684fd12ee 0x23b443d89210006 0x27940094015922e)))) (q (q (q (w 0x1a544bb87b70e5a 0x245c00b8015126a 0x248443d8feb11da 0x4e001800b003a) (w 0x5636b80c51bc9 0x5e4cf805d1cf5 0x23b4001825900ce 0x13dc03086ca8047)) (q (w 0x1740084025926a 0xc011802511fa 0x2962008c8ed1242 0x24d43418023805a) (w 0x24b412c8067002e 0x3fac4768011019a 0x4c00e892110f6 0x1be2008c0030016))) (q (q (w 0x3fc132814f0392 0x9f414f824319f6 0x21545ba83070c96 0xc8c0e984e70de2) (w 0x1744672800d1036 0xc008800b0906 0x27940768966801b 0x174484401392ee)) (q (w 0x13f447d839f004b 0x247448a8013105e 0x1bd4007828104fe 0x4e04c8695143a) (w 0x17f403581d30061 0x9e4b3858b0632 0x19c68180cf0cde 0x26434a8a1d0dea)))))) (q (q (q (q (q (w 0xd2009c60d0026 0xa0460b86e503c6 0xf147fb83a4805b 0x97c4ca8d931d3e) (w 0x2ffa017c58b012a 0x74c0ea83170cb6 0x42406785fd0062 0xa04017897d032a)) (q (w 0x25dc355858b04fe 0x1eec3c88695143a 0xcec06e402f8fd2 0x65408885fd1046) (w 0x1aac432866f12fa 0x1ccc3cc403392ee 0x2a2474f860107de 0x24412e825f121a))) (q (q (w 0xa040178a230066 0x1fa42c587910f6e 0x23ac473886511ca 0x4e337860d0026) (w 0x267c42685450049 0x960018099101a 0x74c01acf6100d5 0x1bd401380248073)) (q (w 0x3c50e80cf0506 0x19bc34a8d0300ce 0x96001860d0132 0x9cc74f80a506f5) (w 0xcc4bf809504be 0xa04017884309ae 0x1e4440087b7133e 0x8542c586ab0ede)))) (q (q (q (w 0x239c43289770fd2 0x34009802511d6 0x183400580030cde 0x1b94026400d8022) (w 0xa0464e8c170336 0x17400d40138dea 0x2a1c09f80928037 0x1f5c4bb89e50ace)) (q (w 0x1a543968b9d0d5e 0x99c2f7863a804b 0x8400f810315ea 0x8660b802d0e06) (w 0x2e7432980251222 0x1d442d282f50036 0x1fa43dd872d12ee 0x1bd46818067019e))) (q (q (w 0x3c04c8695143a 0x6e005800d0006 0x9629a8547023d 0x24045de89af10a5) (w 0x3434e890f1026 0x25dc3a88020804f 0x287437a87e90f76 0x4fc010c0990d2a)) (q (w 0xa0c0138b9d0ca6 0x3c39687d7019e 0x1a543578d0300ce 0xc04c85a505ea) (w 0x3e005801b00ba 0x4e406b80d51551 0x1fa43dd8a4712fa 0x99c2f58f968037))))) (q (q (q (q (w 0x400f863b004a 0x62c067802d0206 0x327436487e90f76 0x18f2000cc170e06) (w 0x65200fc0d101a6 0x7c64e800108d2 0x2e74000c7b70036 0x1a543968a1d0dae)) (q (w 0x239c2d282f50006 0x34478865310ca 0x1bb2012c00b001e 0x39a43de85f9033e) (w 0x20043eb8581090e 0x239402e82150d5e 0xc00788f1004a 0x259a007c00d0022))) (q (q (w 0x196c383863b02d2 0xc40ed81d50336 0x84458e85fd04fe 0x1fa43dd89291262) (w 0x1a5450e80990dea 0x966818067019e 0x1a5448e80211639 0x866818067019e)) (q (w 0x287437a858b0045 0x75a011c6530d2a 0x129c6c985fd03b6 0x8401185970b2a) (w 0x33c0128653173a 0x26468180670dea 0x1e4434a8a1d0e5a 0x4e2010c7e90f76)))) (q (q (q (w 0x8c012c01b003e 0x239c43288f11032 0x34007802111d6 0x183400582f50006) (w 0xe474f400d8022 0x19bc32d86d90f32 0xa0413f87e90f22 0x4dc485400f8f6e)) (q (w 0x34344904011922e 0x242a010c5970b32 0x5c48b8a2301ca 0xa40ca8acb2012) (w 0xc34a89770d56 0x267c603884e802f 0x23f44858011092e 0xdc02e801d101e))) (q (q (w 0x8410a80170106 0x25dc3b784210006 0x5e2d286af0f56 0x87407983070055) (w 0x54133814f04fa 0x74c2e88a1d032a 0x2aa013c48319ca 0x9c041808b0076)) (q (w 0xc00b85d100ba 0x25dc4f286ab0d2a 0x2ffa00bc00b001a 0x24b406682e7001e) (w 0x1eec4be8acb0212 0x1a5450e80190fd2 0x9e35787ab0042 0x1ac0fb81c70cc5))))))) (q (q (q (q (q (w 0xae0018f5d0632 0x24341cd86010281 0x9740178a59132a 0x3343db800f04be) (w 0x24404a802b125a 0xc00c8021004e 0x2874014866f0842 0x3e35787ab0d2a)) (q (w 0x9f46a281f70069 0x5634a8003002a 0x97431485f90be9 0x1ac18c8c2d04fa) (w 0x2ac21e834d07c2 0x54041808b0076 0x2b5400b800f00ba 0xc4bb8a4513ca))) (q (q (w 0x3e005800d0052 0xe8c0de832712cd 0x242c13f82810236 0x2b2c3db893511fa) (w 0x25f40ca805d0ade 0x1fa43dd89770d56 0xc34a8a1d0032 0x24043298024802b)) (q (w 0x10845658010802f 0x1eec02e856f002e 0x642d280150fd2 0x120c7828695143a) (w 0x4e449a40118006 0x2cc1ca8c3d003a 0x1742b780170022 0x1eec00c80150106)))) (q (q (q (w 0x1a543f48767143a 0xc2418f0512ee 0x2fa008c00f001a 0x11dc0cf80690246) (w 0xb9c156871e802b 0x5473d8a470212 0x74407875d013e 0x64c10a846509e6)) (q (w 0x26c00187e90f76 0x334186401580ba 0x7449a88fd1216 0x3c008805d002a) (w 0x58a008c00b001a 0x240978007076a 0x1e005800d0022 0x4648d89e3121d))) (q (q (w 0x4e40ca80130f6d 0x1aac00d81170236 0x1cb45ce8a1d12ee 0x2e43e540138d2a) (w 0x134c2d08813043e 0x16fc2e28011042a 0xc1d983b918a6 0x464bb89e50906)) (q (w 0x5648781371235 0x546a8855717a5 0x125c4098c0710a6 0xc480890f042a) (w 0x15bc4bb876f0b4a 0x23d200ac7e90f76 0x25dc35580130002 0x1a543968b9d143a))))) (q (q (q (q (w 0x6c481540018ca6 0x15bc0004019835e 0x63f487bb0032 0x1fb4016810d1049) (w 0x5c401801f0f6e 0x2e7432980130036 0x5400c82150002 0x1eec008805d0ade)) (q (w 0x1a543f4872d143a 0x169421082f50006 0x34003800f0016 0x4605b891a8003) (w 0x25400f81d70c75 0x8c5ce86530036 0x21c47e689151222 0x140218011028e))) (q (q (w 0x1eec34a872d05ea 0x2612002c1930fd2 0x1b40aa809f020a 0x13dc0a782e710ae) (w 0x10740ca876d0da6 0x2bf4041838d0836 0xcc4279888118ce 0x174152800508ea)) (q (w 0x1aac00380030326 0x34007800112ee 0xc3447a40038016 0x440a38fcd1206) (w 0x33d463340058012 0x2402e800508ea 0x2c00380010006 0x92800f001a)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h16 h30 h31 h32 h53 h55 h59 h61 h62 h79 h95 h96 h97 h108 h117 h123 h125 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3906,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z981 18),(R u34 Z1906 34),(R u62 (R u53 Z2761 53) 62)⟩,⟨⟨(R Z299 u66 66),Z4012,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1187 32),Z2054,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z498,Z4122,Z498,Z498⟩,(R (R Z1364 u31 31) u59 59),(R u108 Z2262 108),Z3547⟩,⟨Z719,(R u34 Z1720 34),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3762⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3926,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u53 Z1027 53),Z1958,Z2904⟩,⟨⟨Z332,Z4034,Z332,Z332⟩,Z1227,Z2088,Z3325⟩,⟨⟨Z536,Z4145,Z536,Z536⟩,(R u32 Z1401 32),(R Z2299 u61 61),Z3613⟩,⟨Z821,Z1765,(R u98 (R u82 Z2586 82) 98),Z3803⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3947,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),(R u125 Z2943 125)⟩,⟨⟨Z402,Z4056,Z402,Z402⟩,Z1260,(R u34 Z2122 34),Z3432⟩,⟨(R u108 Z600 108),(R Z1441 u96 96),Z2342,Z3651⟩,⟨(R u82 Z902 82),Z1799,Z2652,Z3849⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3989,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1151 u31 31) u55 55),Z2030,Z2989⟩,⟨⟨(R u65 Z441 65),Z4103,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1319 82),(R Z2196 u59 59),Z3495⟩,⟨(R u15 Z633 15),(R u125 Z1493 125),(R Z2380 u126 126),Z3716⟩,⟨Z940,Z1852,Z2695,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3910,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z998 82),(R u34 Z1917 34),(R (R Z2801 u117 117) u126 126)⟩,⟨⟨Z307,Z4018,Z307,Z307⟩,(R u32 Z1196 32),Z2058,(R u62 Z3194 62)⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,Z1370,(R u108 Z2268 108),Z3561⟩,⟨Z723,(R u98 Z1736 98),Z2488,Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3931,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u53 Z1043 53),Z1971,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z345,Z4040,Z345,Z345⟩,(R Z1233 u96 96),Z2094,Z3335⟩,⟨⟨Z547,Z4149,Z547,Z547⟩,(R u32 Z1411 32),(R u125 Z2319 125),Z3617⟩,⟨Z830,Z1770,(R (R Z2615 u55 55) u59 59),Z3823⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3952,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1109 82),Z2015,(R u125 Z2956 125)⟩,⟨⟨Z406,Z4061,Z406,Z406⟩,Z1267,(R u34 Z2137 34),Z3447⟩,⟨(R u108 Z609 108),(R Z1446 u96 96),(R u62 Z2348 62),Z3665⟩,⟨(R u82 Z909 82),(R u34 Z1812 34),Z2656,Z3860⟩⟩,⟨⟨⟨Z275,Z3995,Z275,Z275⟩,Z1156,Z2039,(R Z3012 u126 126)⟩,⟨⟨(R u65 Z449 65),Z4107,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1328 82),Z2211,Z3505⟩,⟨Z651,(R (R Z1548 u96 96) u126 126),(R u63 (R u15 Z2392 15) 63),Z3724⟩,⟨Z951,Z1867,(R u53 Z2706 53),Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3915,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1008 82),(R u98 Z1937 98),Z2875⟩,⟨⟨(R u15 Z314 15),Z4024,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u32 Z1202 32),Z2065,(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u15 Z519 15),Z4133,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1390 u95 95) u123 123),(R u108 Z2273 108),Z3579⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u98 Z1742 98),(R (R Z2539 u97 97) u117 117),Z3787⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3936,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1057,(R Z1984 u55 55),Z2920⟩,⟨⟨Z353,Z4044,Z353,Z353⟩,Z1239,Z2103,Z3351⟩,⟨⟨(R Z559 u79 79),Z4156,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1418,Z2330,Z3632⟩,⟨(R u18 (R u1 Z840 1) 18),Z1780,Z2630,Z3830⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3958,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1119 82),Z2019,Z2965⟩,⟨⟨(R u1 Z420 1),Z4081,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1283,(R u108 (R u98 Z2154 98) 108),Z3463⟩,⟨(R u15 Z619 15),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2359,Z3686⟩,⟨(R u82 (R Z916 u66 66) 82),(R u108 (R u98 Z1827 98) 108),Z2678,Z3864⟩⟩,⟨⟨⟨Z282,Z3999,Z282,Z282⟩,(R Z1176 u95 95),Z2043,(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨⟨(R Z483 u2 2),Z4112,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1334 82),(R u108 Z2253 108),Z3525⟩,⟨Z663,(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R u63 Z2399 63),Z3741⟩,⟨Z962,Z1880,(R (R (R u53 Z2721 53) u55 55) u61 61),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3921,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),(R u98 Z1944 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u15 Z320 15),Z4028,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1214,Z2077,Z3318⟩,⟨⟨(R u15 Z529 15),Z4138,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1394,Z2283,Z3593⟩,⟨(R (R u15 Z750 15) u31 31),Z1752,(R u34 (R u18 Z2560 18) 34),Z3794⟩⟩,⟨⟨⟨Z172,Z3942,Z172,Z172⟩,(R Z1074 u117 117),(R (R Z2005 u111 111) u119 119),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z387,Z4051,Z387,Z387⟩,Z1251,(R Z2114 u97 97),Z3412⟩,⟨Z565,Z1429,(R u62 Z2335 62),Z3639⟩,⟨(R u82 (R u65 Z866 65) 82),Z1792,(R Z2644 u123 123),Z3835⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3983,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1129,Z2026,(R u62 Z2971 62)⟩,⟨⟨(R u1 Z426 1),Z4091,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),Z2185,Z3488⟩,⟨Z628,(R u125 Z1480 125),Z2370,Z3697⟩,⟨Z935,(R u98 Z1837 98),Z2682,Z3874⟩⟩,⟨⟨⟨Z289,Z4006,Z289,Z289⟩,(R (R Z1180 u95 95) u119 119),Z2047,(R u108 Z3111 108)⟩,⟨⟨Z491,Z4117,Z491,Z491⟩,Z1344,(R u108 Z2257 108),Z3542⟩,⟨(R (R Z694 u16 16) u30 30),(R u34 (R u1 Z1668 1) 34),(R (R Z2456 u44 44) u64 64),Z3756⟩,⟨Z967,(R (R Z1901 u97 97) u117 117),Z2753,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3907,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z983 18),(R u34 Z1910 34),(R u62 (R u53 Z2762 53) 62)⟩,⟨⟨Z300,Z4013,Z300,Z300⟩,(R u32 Z1190 32),Z2055,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R Z507 u66 66),Z4124,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1366 u31 31) u59 59),(R u108 Z2265 108),Z3553⟩,⟨Z720,(R u34 Z1726 34),(R u108 Z2472 108),Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3928,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u53 Z1032 53),Z1959,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z333,Z4036,Z333,Z333⟩,(R Z1229 u96 96),Z2089,Z3327⟩,⟨⟨Z541,Z4146,Z541,Z541⟩,Z1404,(R Z2300 u61 61),Z3614⟩,⟨(R (R Z824 u79 79) u96 96),Z1766,(R u98 (R u82 Z2587 82) 98),Z3805⟩⟩,⟨⟨⟨Z194,Z3949,Z194,Z194⟩,(R u82 Z1103 82),Z2011,(R u125 Z2945 125)⟩,⟨⟨Z403,Z4057,Z403,Z403⟩,Z1262,(R u34 Z2125 34),Z3437⟩,⟨(R u108 Z604 108),(R Z1442 u96 96),(R u62 Z2343 62),Z3654⟩,⟨(R u82 Z903 82),(R u34 Z1800 34),Z2653,Z3854⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3991,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1153 u31 31) u55 55),Z2031,Z2994⟩,⟨⟨(R u65 Z443 65),Z4104,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1322 82),(R u108 Z2198 108),Z3496⟩,⟨(R u15 Z634 15),(R Z1494 u95 95),(R u63 Z2385 63),Z3718⟩,⟨Z941,Z1854,Z2696,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3911,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z999 82),(R u34 Z1922 34),(R (R Z2804 u117 117) u126 126)⟩,⟨⟨(R u15 Z308 15),Z4020,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u32 Z1197 32),Z2059,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R u15 Z513 15),Z4129,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1381,(R u108 Z2269 108),Z3572⟩,⟨(R u15 Z735 15),(R u98 Z1737 98),(R u53 Z2499 53),Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3932,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1044,(R Z1979 u55 55),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z347 u79 79),Z4041,(R Z347 u79 79),(R Z347 u79 79)⟩,(R Z1234 u96 96),Z2097,Z3337⟩,⟨⟨Z548,Z4150,Z548,Z548⟩,(R u32 Z1412 32),(R u125 Z2322 125),Z3618⟩,⟨(R u18 (R u1 Z833 1) 18),Z1777,(R (R Z2616 u55 55) u59 59),Z3826⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3954,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1113 82),Z2016,(R u125 Z2957 125)⟩,⟨⟨(R u1 Z411 1),Z4062,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1273,(R u108 (R u98 Z2145 98) 108),Z3451⟩,⟨(R u108 Z610 108),Z1447,Z2351,Z3670⟩,⟨(R u82 Z910 82),(R u34 Z1815 34),Z2670,Z3861⟩⟩,⟨⟨⟨Z276,Z3996,Z276,Z276⟩,Z1158,Z2040,(R Z3016 u126 126)⟩,⟨⟨(R u65 Z450 65),Z4108,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1329 82),(R (R Z2222 u111 111) u123 123),Z3517⟩,⟨Z652,(R (R Z1552 u96 96) u126 126),(R u63 Z2394 63),Z3733⟩,⟨Z952,(R u53 Z1868 53),(R u53 Z2707 53),Z3884⟩⟩⟩,⟨⟨⟨⟨Z88,Z3916,Z88,Z88⟩,(R u82 Z1009 82),(R u98 Z1938 98),Z2878⟩,⟨⟨(R u15 Z315 15),Z4025,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1205,Z2067,(R u62 (R (R Z3202 u30 30) u61 61) 62)⟩,⟨⟨Z522,Z4134,Z522,Z522⟩,(R Z1391 u123 123),(R u108 Z2275 108),Z3582⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2541,Z3789⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3937,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1063,Z1985,Z2921⟩,⟨⟨Z356,Z4046,Z356,Z356⟩,Z1242,Z2106,Z3375⟩,⟨⟨(R Z560 u79 79),Z4162,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1423,Z2331,Z3633⟩,⟨(R u82 (R u65 Z859 65) 82),Z1789,(R (R Z2641 u119 119) u123 123),Z3831⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3959,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1120 82),Z2020,(R u62 Z2966 62)⟩,⟨⟨(R u1 Z421 1),Z4083,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1285,(R u108 (R u98 Z2157 98) 108),Z3464⟩,⟨(R u15 Z620 15),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2362,Z3688⟩,⟨Z917,(R u98 Z1828 98),Z2679,Z3866⟩⟩,⟨⟨⟨Z283,Z4000,Z283,Z283⟩,(R (R Z1177 u95 95) u119 119),Z2044,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z484 u2 2),Z4114,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1337,(R u108 Z2254 108),Z3536⟩,⟨Z664,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R u63 (R u15 Z2401 15) 63),Z3745⟩,⟨Z963,Z1882,(R (R (R u53 Z2722 53) u55 55) u61 61),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3922,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1021,(R u98 Z1948 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z323,Z4030,Z323,Z323⟩,Z1215,Z2080,Z3319⟩,⟨⟨(R u15 Z530 15),Z4139,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u32 Z1395 32),Z2285,Z3594⟩,⟨Z814,Z1754,(R u34 (R u18 Z2561 18) 34),Z3799⟩⟩,⟨⟨⟨Z175,Z3943,Z175,Z175⟩,Z1076,(R Z2006 u111 111),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z398,Z4053,Z398,Z398⟩,Z1254,(R Z2115 u97 97),Z3415⟩,⟨(R (R Z588 u16 16) u44 44),Z1430,(R u62 Z2337 62),Z3641⟩,⟨(R u18 Z891 18),(R Z1794 u97 97),(R (R Z2645 u119 119) u123 123),Z3837⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3984,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1130,Z2027,(R u62 Z2972 62)⟩,⟨⟨(R u65 Z434 65),Z4095,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1297 18),(R (R Z2191 u44 44) u59 59),Z3489⟩,⟨(R u15 Z630 15),(R u125 Z1482 125),(R Z2376 u126 126),Z3703⟩,⟨Z936,(R u108 (R u98 Z1839 98) 108),Z2690,Z3875⟩⟩,⟨⟨⟨Z293,Z4009,Z293,Z293⟩,(R (R Z1181 u95 95) u119 119),Z2051,(R u108 Z3113 108)⟩,⟨⟨Z492,Z4118,Z492,Z492⟩,Z1349,(R u108 Z2258 108),Z3543⟩,⟨(R (R Z695 u16 16) u30 30),(R u34 (R u1 Z1669 1) 34),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3758⟩,⟨(R u18 Z971 18),(R (R Z1903 u97 97) u117 117),(R u62 (R u53 Z2755 53) 62),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3908,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z985 18),(R u34 Z1911 34),(R u62 Z2767 62)⟩,⟨⟨(R u15 Z302 15),Z4014,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u32 Z1191 32),Z2056,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R Z509 u66 66),Z4125,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1367 u31 31) u59 59),(R u108 Z2266 108),Z3559⟩,⟨Z721,(R u34 (R Z1729 u2 2) 34),(R u108 Z2479 108),Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3929,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u53 Z1038 53),Z1962,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z336,Z4038,Z336,Z336⟩,(R Z1230 u96 96),Z2091,Z3328⟩,⟨⟨Z542,Z4147,Z542,Z542⟩,(R u32 Z1406 32),(R Z2302 u61 61),Z3615⟩,⟨(R (R Z826 u79 79) u96 96),Z1768,Z2594,Z3806⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3950,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1107 82),Z2013,Z2948⟩,⟨⟨Z404,Z4058,Z404,Z404⟩,Z1264,(R u34 Z2134 34),Z3439⟩,⟨(R u108 Z606 108),(R Z1443 u96 96),Z2344,Z3661⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),Z2654,Z3858⟩⟩,⟨⟨⟨Z244,Z3993,Z244,Z244⟩,(R (R Z1154 u31 31) u55 55),Z2033,Z2995⟩,⟨⟨(R u65 Z446 65),Z4105,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1323 82),(R u108 Z2200 108),Z3498⟩,⟨Z643,Z1532,(R u63 Z2388 63),Z3719⟩,⟨Z948,(R u53 Z1855 53),Z2697,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3912,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1000 82),(R u98 Z1932 98),Z2859⟩,⟨⟨(R u15 Z309 15),Z4022,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u32 Z1199 32),Z2063,(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u15 Z517 15),Z4130,(R u15 Z517 15),(R u15 Z517 15)⟩,(R Z1388 u95 95),(R u108 Z2270 108),Z3575⟩,⟨(R u15 Z737 15),(R u98 Z1739 98),Z2512,Z3784⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3933,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1051,(R Z1982 u55 55),(R Z2911 u128 128)⟩,⟨⟨(R Z348 u79 79),Z4042,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1235,Z2100,Z3339⟩,⟨⟨Z554,Z4154,Z554,Z554⟩,(R u32 Z1413 32),(R Z2324 u111 111),Z3619⟩,⟨(R u18 (R u1 Z836 1) 18),Z1778,(R (R Z2619 u55 55) u59 59),Z3828⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3955,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1114 82),Z2017,Z2958⟩,⟨⟨(R u1 Z414 1),Z4063,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1274,(R u98 Z2148 98),Z3460⟩,⟨Z612,Z1464,Z2356,Z3680⟩,⟨(R u82 Z912 82),(R Z1824 u44 44),Z2671,Z3862⟩⟩,⟨⟨⟨Z277,Z3997,Z277,Z277⟩,Z1161,Z2041,(R Z3017 u126 126)⟩,⟨⟨(R u65 Z452 65),Z4110,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1331 82),(R u108 Z2250 108),Z3521⟩,⟨Z653,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R u63 Z2396 63),Z3735⟩,⟨Z960,(R u53 Z1872 53),(R u53 Z2710 53),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3918,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1010 82),(R u98 Z1942 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u15 Z317 15),Z4026,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1211,Z2070,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u15 Z524 15),Z4135,(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1392 u95 95) u123 123),Z2276,Z3589⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z1746,(R u34 (R u18 Z2551 18) 34),Z3792⟩⟩,⟨⟨⟨Z139,Z3938,Z139,Z139⟩,(R Z1071 u117 117),Z1991,Z2922⟩,⟨⟨Z380,Z4047,Z380,Z380⟩,Z1247,(R Z2111 u97 97),Z3382⟩,⟨⟨(R Z561 u79 79),Z4163,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1424,(R u62 Z2332 62),Z3635⟩,⟨(R u82 (R u65 Z862 65) 82),Z1790,(R (R Z2642 u119 119) u123 123),Z3832⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3981,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1121 82),Z2021,Z2968⟩,⟨⟨(R u1 Z423 1),Z4085,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1286,(R u108 (R u98 Z2158 98) 108),Z3465⟩,⟨(R u15 Z621 15),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2364,Z3691⟩,⟨Z924,(R u98 Z1829 98),Z2680,Z3868⟩⟩,⟨⟨⟨Z287,Z4002,Z287,Z287⟩,(R Z1178 u119 119),Z2045,(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨⟨Z486,Z4115,Z486,Z486⟩,Z1341,(R u108 Z2255 108),Z3538⟩,⟨(R Z670 u79 79),(R u34 (R u1 Z1663 1) 34),(R u63 (R u15 Z2402 15) 63),Z3747⟩,⟨Z964,Z1887,(R (R (R u53 Z2724 53) u55 55) u61 61),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3923,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R u98 Z1950 98),Z2898⟩,⟨⟨Z329,Z4031,Z329,Z329⟩,Z1218,Z2083,Z3321⟩,⟨⟨(R u15 Z531 15),Z4141,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u32 Z1399 32),Z2294,Z3595⟩,⟨Z816,Z1763,(R u98 (R u82 Z2577 82) 98),Z3800⟩⟩,⟨⟨⟨Z185,Z3944,Z185,Z185⟩,(R u18 Z1077 18),(R (R Z2008 u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z400,Z4054,Z400,Z400⟩,Z1256,(R Z2116 u97 97),Z3417⟩,⟨(R (R Z590 u16 16) u44 44),Z1436,(R u62 Z2339 62),Z3642⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1795 u97 97),(R (R Z2646 u119 119) u123 123),Z3840⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3985,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1132,Z2028,(R u62 Z2977 62)⟩,⟨⟨(R u65 Z437 65),Z4097,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1303 18),(R (R Z2193 u44 44) u59 59),Z3491⟩,⟨(R u15 Z631 15),(R u125 Z1491 125),(R Z2378 u126 126),Z3704⟩,⟨Z937,(R u108 (R u98 Z1840 98) 108),Z2691,Z3876⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4010,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1182,Z2052,(R u108 Z3117 108)⟩,⟨⟨Z495,Z4120,Z495,Z495⟩,Z1355,(R u108 Z2259 108),Z3545⟩,⟨Z699,(R u34 Z1714 34),(R (R Z2459 u16 16) u64 64),Z3759⟩,⟨(R u18 Z972 18),(R (R Z1904 u97 97) u117 117),(R u53 Z2756 53),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z997 82),(R u34 Z1916 34),Z2795⟩,⟨⟨(R u15 Z305 15),Z4017,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1192,Z2057,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨⟨(R Z511 u66 66),Z4126,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1369,(R u108 Z2267 108),Z3560⟩,⟨Z722,(R u98 Z1735 98),(R (R Z2485 u111 111) u128 128),Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3930,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u53 Z1039 53),Z1965,(R Z2908 u119 119)⟩,⟨⟨Z342,Z4039,Z342,Z342⟩,(R Z1232 u96 96),Z2093,Z3333⟩,⟨⟨Z546,Z4148,Z546,Z546⟩,(R u32 Z1407 32),(R u125 Z2310 125),Z3616⟩,⟨(R (R Z828 u79 79) u96 96),Z1769,Z2604,Z3809⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3951,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1108 82),Z2014,(R u125 Z2955 125)⟩,⟨⟨Z405,Z4059,Z405,Z405⟩,Z1265,(R u34 Z2135 34),Z3445⟩,⟨(R u108 Z607 108),(R Z1445 u96 96),(R u62 Z2345 62),Z3663⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),Z2655,Z3859⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3994,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1155 u31 31) u55 55),Z2034,Z3007⟩,⟨⟨(R u65 Z447 65),Z4106,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1325 82),(R u108 Z2205 108),Z3500⟩,⟨Z650,Z1534,(R u63 Z2390 63),Z3722⟩,⟨Z950,(R u53 Z1866 53),Z2699,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3914,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1007 82),(R u98 Z1936 98),Z2872⟩,⟨⟨Z310,Z4023,Z310,Z310⟩,(R u32 Z1200 32),Z2064,(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u15 Z518 15),Z4131,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1389 u95 95) u123 123),(R u108 Z2271 108),Z3578⟩,⟨(R u15 Z739 15),(R u98 Z1740 98),(R (R Z2537 u97 97) u117 117),Z3786⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3934,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,(R Z1983 u55 55),Z2912⟩,⟨⟨(R Z352 u79 79),Z4043,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1236,Z2102,Z3341⟩,⟨⟨Z558,Z4155,Z558,Z558⟩,Z1414,Z2329,Z3620⟩,⟨(R u18 (R u1 Z838 1) 18),Z1779,(R (R Z2620 u55 55) u59 59),Z3829⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3957,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),Z2018,(R Z2962 u123 123)⟩,⟨⟨(R u1 Z417 1),Z4079,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1277,(R u98 Z2152 98),Z3462⟩,⟨Z618,(R (R Z1468 u30 30) u31 31),Z2357,Z3684⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),Z2673,Z3863⟩⟩,⟨⟨⟨Z281,Z3998,Z281,Z281⟩,Z1167,Z2042,Z3071⟩,⟨⟨Z455,Z4111,Z455,Z455⟩,(R u82 Z1332 82),(R u108 Z2252 108),Z3524⟩,⟨Z654,(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R u63 (R u15 Z2398 15) 63),Z3739⟩,⟨Z961,Z1874,(R u53 Z2719 53),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3920,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1011 82),(R u98 Z1943 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u15 Z318 15),Z4027,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1212,Z2076,Z3317⟩,⟨⟨(R u15 Z525 15),Z4137,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1393 u95 95) u123 123),Z2281,Z3591⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z1751,(R u34 (R u18 Z2557 18) 34),Z3793⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3941,(R Z162 u2 2),(R Z162 u2 2)⟩,(R Z1072 u117 117),Z1997,Z2932⟩,⟨⟨Z381,Z4048,Z381,Z381⟩,Z1248,(R Z2112 u97 97),Z3385⟩,⟨⟨(R Z563 u79 79),Z4165,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1428,Z2333,Z3637⟩,⟨(R u82 (R u65 Z864 65) 82),Z1791,(R Z2643 u119 119),Z3833⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3982,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1126,Z2025,Z2969⟩,⟨⟨(R u1 Z424 1),Z4088,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,Z2170,Z3467⟩,⟨(R u15 Z622 15),(R (R Z1473 u31 31) u61 61),Z2368,Z3692⟩,⟨Z926,(R u108 (R u98 Z1836 98) 108),Z2681,Z3873⟩⟩,⟨⟨⟨Z288,Z4005,Z288,Z288⟩,(R (R Z1179 u95 95) u119 119),Z2046,(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨⟨Z488,Z4116,Z488,Z488⟩,Z1343,(R u108 Z2256 108),Z3540⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),Z2435,Z3749⟩,⟨Z966,Z1893,(R (R (R u53 Z2726 53) u55 55) u61 61),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3924,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,Z1955,Z2901⟩,⟨⟨Z330,Z4032,Z330,Z330⟩,Z1224,Z2086,Z3323⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,(R u32 Z1400 32),(R Z2297 u61 61),Z3596⟩,⟨Z818,Z1764,(R u98 (R u82 Z2583 82) 98),Z3801⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3945,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1083 18),(R (R Z2009 u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z401,Z4055,Z401,Z401⟩,Z1259,Z2117,Z3424⟩,⟨(R u108 Z598 108),Z1440,(R u62 Z2341 62),Z3644⟩,⟨(R u82 Z901 82),(R Z1796 u97 97),Z2647,Z3848⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3986,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1135,Z2029,(R u62 Z2978 62)⟩,⟨⟨(R u65 Z440 65),Z4099,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1316 82),(R (R Z2195 u44 44) u59 59),Z3493⟩,⟨(R u15 Z632 15),(R u125 Z1492 125),(R Z2379 u126 126),Z3706⟩,⟨Z938,(R u98 Z1841 98),Z2694,Z3877⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4011,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1184 32),Z2053,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z497,Z4121,Z497,Z497⟩,(R (R Z1363 u31 31) u59 59),(R u108 Z2261 108),Z3546⟩,⟨Z718,(R u34 Z1719 34),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3760⟩,⟨(R u18 Z974 18),Z1905,(R u53 Z2757 53),Z3904⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
