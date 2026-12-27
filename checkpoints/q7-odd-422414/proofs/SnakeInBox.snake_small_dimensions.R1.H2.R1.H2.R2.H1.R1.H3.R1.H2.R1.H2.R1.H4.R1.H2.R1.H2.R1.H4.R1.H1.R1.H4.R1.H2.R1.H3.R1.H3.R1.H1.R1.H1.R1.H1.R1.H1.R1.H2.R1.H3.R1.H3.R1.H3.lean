import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2563694 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 63225878470707) (lf 66526426882073) (lf 3391835)) (node (lf 116560313417877) (lf 1116994424494424216) (lf 133606435250403) (lf 113259898847256)) (node (lf 2214830097) (lf 15503909063) (lf 16175177905) (lf 16107651130)) (node (lf 102816082665643) (lf 123709085573321) (lf 3211543) (lf 102816082665643))) (node (node (lf 13490135177) (lf 4094107701) (lf 1794139) (lf 3457387)) (node (lf 84628054252200188107210772) (lf 1548349) (lf 1612345848116297766) (lf 128653330300956)) (node (lf 1482925) (lf 50033081278475) (lf 133605831098546) (lf 14362124374)) (node (lf 11611234445) (lf 50033618214931) (lf 3326245) (lf 11611234445))) (node (node (lf 43432789811215) (lf 30239992635415) (lf 6241869853) (lf 3375485)) (node (lf 85232590957988797898440714) (lf 4094042145) (lf 9150666052579048063176) (lf 16241279006)) (node (lf 12282355879) (lf 7315497035) (lf 16712114361) (lf 15436914790)) (node (lf 1360113478899384334) (lf 7852433491) (lf 3424567) (lf 1360113478899384334))) (node (node (lf 6493974569610265067656) (lf 3825655833) (lf 6376087583) (lf 9664225296)) (node (lf 8117414157133615890572) (lf 125358554317000) (lf 129758144512170) (lf 12214362166)) (node (lf 11879653513) (lf 43435743043599) (lf 3162371) (lf 136355683172466)) (node (lf 132503030849709) (lf 12617996333166656897094) (lf 3293509) (lf 132503030849709)))) (node (node (node (lf 1630345) (lf 92487031319405306755432466) (lf 123709622509769) (lf 3514795)) (node (lf 47830836387863) (lf 33539064422427) (lf 827491) (lf 10201374744)) (node (lf 123705863938193) (lf 7047159881) (lf 1085497268139327664) (lf 15704342595)) (node (lf 102266259734699) (lf 123709085573265) (lf 3244315) (lf 102266259734699))) (node (node (lf 2885804043) (lf 12685058227) (lf 12765570287955624935450) (lf 3482023)) (node (lf 7969714099905612644488) (lf 4094124077) (lf 127558852821158) (lf 12214255646)) (node (lf 30239724216359) (lf 99740291233316286277107722) (lf 7852679221) (lf 14630559834)) (node (lf 15906250925) (lf 102158438020455122562727954) (lf 3162411) (lf 15906250925))) (node (node (lf 43433863536651) (lf 1396146124410372118) (lf 123709890977949) (lf 3383707)) (node (lf 14631256219) (lf 175925887369248) (lf 9150666052578913616040) (lf 13825064995)) (node (lf 1384489) (lf 7315628109) (lf 1121530463204868280) (lf 1966309)) (node (lf 96768768688294) (lf 16443416787) (lf 3391803) (lf 96768768688294))) (node (node (lf 7674638256168252850312) (lf 8120639541) (lf 15101305049) (lf 15033565200)) (node (lf 17044242358287) (lf 56630687948871) (lf 1941613) (lf 15033876534)) (node (lf 15637749897) (lf 12322848423038629232654) (lf 3260675) (lf 15637749897)) (node (lf 132503030833297) (lf 119311441748167) (lf 3244363) (lf 132503030833297)))) (node (node (node (lf 1368215) (lf 133603213631667) (lf 119311441666201) (lf 3342691)) (node (lf 47832447049751) (lf 1414162721943142426) (lf 1876195) (lf 136349643374616)) (node (lf 319523) (lf 14564335817) (lf 1666395641519816754) (lf 15034073166)) (node (lf 3288703019) (lf 123709085524113) (lf 3473695) (lf 3288703019))) (node (node (lf 5033517067) (lf 12416622741) (lf 120410684874907) (lf 3506547)) (node (lf 1269787) (lf 499757) (lf 66527500755017) (lf 14362001438)) (node (lf 10847144907794660253730) (lf 129207314800843) (lf 1103514964915290292) (lf 1835109)) (node (lf 8707709976289488486540) (lf 133605361377491) (lf 3457327) (lf 8707709976289488486540))) (node (node (lf 13892722831) (lf 101167352135830) (lf 123709890863261) (lf 3506559)) (node (lf 103914386186381) (lf 680003) (lf 1630362445917470794) (lf 15704342563)) (node (lf 3288670217) (lf 13758980237) (lf 208914994790460) (lf 16644874360)) (node (lf 1450033) (lf 14564368533) (lf 3408193) (lf 1450033))) (node (node (lf 3422740499) (lf 101717107974297) (lf 15101272273) (lf 128652524994576)) (node (lf 10551960965571011592206) (lf 127007486189767) (lf 132507057873101) (lf 16107618358)) (node (lf 58827026571307) (lf 114363102478478) (lf 3350935) (lf 58827026571307)) (node (lf 1080961229026328720) (lf 118761685926086) (lf 3211601) (lf 1080961229026328720)))) (node (node (node (lf 10268844169) (lf 1482805) (lf 123709622395033) (lf 3309929)) (node (lf 118209782161559) (lf 103366643826858) (lf 1892455) (lf 113260167282716)) (node (lf 10773348927599370633250) (lf 8560262142083443769480) (lf 133605898215603) (lf 16107814990)) (node (lf 7315267629) (lf 1728595) (lf 3195173) (lf 7315267629))) (node (node (lf 112161730035853) (lf 9002857885867424759956) (lf 120410617757850) (lf 3424633)) (node (lf 50029859659795) (lf 103916332548268) (lf 132506789404873) (lf 1875998)) (node (lf 127005338443943) (lf 128657491869899) (lf 1693419988130267224) (lf 1966304)) (node (lf 26941189316623) (lf 133055538446547) (lf 3162419) (lf 26941189316623))) (node (node (lf 82209907429036952849055752) (lf 1515577) (lf 995415378645057692) (lf 9663922192)) (node (lf 121508719730837) (lf 1679561) (lf 130307900334283) (lf 15033810990)) (node (lf 11879653543) (lf 14832738445) (lf 2040049) (lf 16108044394)) (node (lf 3288702993) (lf 1761367) (lf 3547567) (lf 3288702993))) (node (node (lf 5570453523) (lf 136901614297241) (lf 63229100089443) (lf 85772107743256)) (node (lf 18144022437905) (lf 15503794375) (lf 1080994218402152620) (lf 15033909306)) (node (lf 58827026554891) (lf 1513254010118275088) (lf 3547567) (lf 58827026554891)) (node (lf 32439284441139) (lf 118211594469526) (lf 3359063) (lf 32439284441139))))) (node (node (node (node (lf 1171593) (lf 63225610002451) (lf 123709622509781) (lf 3490139)) (node (lf 1237015) (lf 1531963) (lf 128658297356515) (lf 117657945423896)) (node (lf 2214797329) (lf 5973286983) (lf 16175145169) (lf 136351925076026)) (node (lf 129204361732267) (lf 132505178595529) (lf 3375385) (lf 129204361732267))) (node (node (lf 92919001391241) (lf 7852204085) (lf 51133398278219) (lf 3244397)) (node (lf 84628054252200188107210760) (lf 4094124085) (lf 1612345848116068390) (lf 16107405340)) (node (lf 1876149) (lf 58829174300683) (lf 2007157) (lf 16107880534)) (node (lf 15906218155) (lf 63227757748243) (lf 3162407) (lf 15906218155))) (node (node (lf 43433863553039) (lf 1396146674501828646) (lf 12839352759550854397980) (lf 3391869)) (node (lf 120409073885339) (lf 3825606689) (lf 9150666052579048063144) (lf 16643981342)) (node (lf 127005875364007) (lf 5167996941) (lf 16712016089) (lf 15704342629)) (node (lf 1360112928808026126) (lf 6241853525) (lf 3506487) (lf 1360112928808026126))) (node (node (lf 7674566190327676371080) (lf 8120639543) (lf 6376054863) (lf 113259361976336)) (node (lf 18144022454295) (lf 1630279) (lf 129758144315562) (lf 113261912113206)) (node (lf 15637815465) (lf 12322848423588720623686) (lf 3187075) (lf 15637815465)) (node (lf 97318524493969) (lf 12617996333166656897046) (lf 3342661) (lf 97318524493969)))) (node (node (node (lf 1237135) (lf 102816619602099) (lf 136904298930391) (lf 3162467)) (node (lf 47832447000599) (lf 1414163272303001642) (lf 860261) (lf 126454038577176)) (node (lf 123705863905425) (lf 14027399367) (lf 1990771) (lf 1966147)) (node (lf 128654538801323) (lf 132505178595473) (lf 3359007) (lf 128654538801323))) (node (node (lf 5033287691) (lf 12148170901) (lf 12765570287405265141786) (lf 3359091)) (node (lf 7969822190145161576596) (lf 4094074909) (lf 127558852591782) (lf 12482723870)) (node (lf 56628003282983) (lf 120410416455883) (lf 8121131093) (lf 126458467762266)) (node (lf 12684992653) (lf 120410953392339) (lf 3244331) (lf 12684992653))) (node (node (lf 43433863667727) (lf 100617327796375) (lf 121510733455517) (lf 3408255)) (node (lf 1286173) (lf 175925618933792) (lf 1925227) (lf 14630469667)) (node (lf 3288670247) (lf 14027432139) (lf 7852630109) (lf 16241279077)) (node (lf 96768768688270) (lf 14295916693) (lf 3522875) (lf 96768768688270))) (node (node (lf 7674638256168252833928) (lf 3825541145) (lf 123709890961569) (lf 9664503824)) (node (lf 10551960966121102983190) (lf 12027664488512367419458) (lf 7315742797) (lf 12214640694)) (node (lf 8560118009301034123400) (lf 114912858300615) (lf 3285391) (lf 8560118009301034123400)) (node (lf 132503030800529) (lf 119311441748119) (lf 3342667) (lf 132503030800529)))) (node (node (node (lf 1630359) (lf 102266796671155) (lf 136903762043033) (lf 3424615)) (node (lf 10256777044238889312274) (lf 103916399648939) (lf 1908965) (lf 10469228572)) (node (lf 352291) (lf 15638077641) (lf 1666395641519685682) (lf 13825253454)) (node (lf 4094009387) (lf 132505178546321) (lf 3490079) (lf 4094009387))) (node (node (lf 95118293082253) (lf 16443187381) (lf 120960977617098) (lf 3539315)) (node (lf 32437673631771) (lf 499741) (lf 66527500754985) (lf 14630469662)) (node (lf 10847144912192706764834) (lf 119860593524939) (lf 1117027413064843444) (lf 1876192)) (node (lf 1433647) (lf 119861130461395) (lf 3506479) (lf 1433647))) (node (node (lf 113811198713999) (lf 828762948696850582) (lf 1008927827197329612) (lf 3539327)) (node (lf 121508719730843) (lf 811075) (lf 1630362445917470762) (lf 1966115)) (node (lf 7046832169) (lf 14832771277) (lf 208914994659388) (lf 128658296356966)) (node (lf 3288719405) (lf 16443482325) (lf 3440961) (lf 3288719405))) (node (node (lf 5570224147) (lf 136901614297269) (lf 15101206689) (lf 16107307024)) (node (lf 1318945) (lf 13893181639) (lf 132507057873069) (lf 136351656640566)) (node (lf 58827831877675) (lf 114363102445710) (lf 3449251) (lf 58827831877675)) (node (lf 1080961229026295952) (lf 118761685926038) (lf 3342673) (lf 1080961229026295952)))) (node (node (node (lf 11342585993) (lf 3825639475) (lf 136903761928345) (lf 3342697)) (node (lf 14429905047) (lf 103366643826842) (lf 57731273482279) (lf 119857237147676)) (node (lf 1417385) (lf 1663051) (lf 134156727894226) (lf 133054732320846)) (node (lf 7315365933) (lf 50033618231379) (lf 3227941) (lf 7315365933))) (node (node (lf 1171471) (lf 1499191) (lf 1810525) (lf 3449251)) (node (lf 32437673615371) (lf 103915929829532) (lf 132506789404841) (lf 15435874334)) (node (lf 12282306727) (lf 1679437) (lf 1693419988130267192) (lf 16242180210)) (node (lf 25841409253391) (lf 1744981) (lf 3277107) (lf 25841409253391))) (node (node (lf 114908697043081) (lf 3825655861) (lf 1008927826794610844) (lf 9663963152)) (node (lf 8117288054694580748428) (lf 1745097) (lf 130307900137643) (lf 16107552814)) (node (lf 12416524455) (lf 15906480269) (lf 2040033) (lf 136355146301546)) (node (lf 3288670225) (lf 48934106587207) (lf 3178821) (lf 3288670225))) (node (node (lf 99516339658901) (lf 136901614280857) (lf 106993846205060452603936802) (lf 10200793112)) (node (lf 2214846489) (lf 127008023109831) (lf 1080994217999302828) (lf 12483076154)) (node (lf 90067113590792198824411146) (lf 123709085573325) (lf 3383707) (lf 90067113590792198824411146)) (node (lf 63225610018867) (lf 1777753) (lf 3424599) (lf 63225610018867))))) (node (node (node (node (lf 1237129) (lf 92484965266054652776169490) (lf 136903762043093) (lf 3244381)) (node (lf 17044108140563) (lf 33539064487979) (lf 133056343867619) (lf 119856968712216)) (node (lf 88521223381137) (lf 7047028807) (lf 16175145137) (lf 14630469699)) (node (lf 129205167038635) (lf 114912858284177) (lf 3490073) (lf 129205167038635))) (node (node (lf 110511187435657) (lf 4094074901) (lf 12765570287955625001034) (lf 3309933)) (node (lf 101715631349911) (lf 4094124077) (lf 1612345298024710182) (lf 136349911810076)) (node (lf 125356406571176) (lf 58829979607051) (lf 8121131123) (lf 136353804124246)) (node (lf 12685025453) (lf 102157552558725185994768402) (lf 3211559) (lf 12685025453))) (node (node (lf 25840603750411) (lf 1396146674501828630) (lf 123709890978005) (lf 3416479)) (node (lf 12483526811) (lf 175925887434800) (lf 8855486620552901755048) (lf 12214255651)) (node (lf 15503581351) (lf 6241787981) (lf 16712016057) (lf 15705350250)) (node (lf 97318524510351) (lf 14564368595) (lf 3522871) (lf 97318524510351))) (node (node (lf 7674638247921714299016) (lf 66524279136297) (lf 6376054815) (lf 117657408552976)) (node (lf 18144022454287) (lf 47834058006599) (lf 1062978719843958954) (lf 117659958689846)) (node (lf 12416524425) (lf 12322848423588720623630) (lf 3195139) (lf 12416524425)) (node (lf 132503030849705) (lf 12617996333166656798742) (lf 3162439) (lf 132503030849705)))) (node (node (node (lf 1368207) (lf 133602945179827) (lf 123709622509721) (lf 3228003)) (node (lf 30238650327059) (lf 1414163272303001626) (lf 893029) (lf 128653061865496)) (node (lf 123156108116120) (lf 14564270279) (lf 64329148424243) (lf 16241279043)) (node (lf 128655344107691) (lf 123709085556881) (lf 3408159) (lf 128655344107691))) (node (node (lf 2885902347) (lf 16443154611) (lf 121510733439179) (lf 3391859)) (node (lf 7969822190145161576584) (lf 499765) (lf 127008761233574) (lf 548894)) (node (lf 56628540153895) (lf 129206509478091) (lf 8121131061) (lf 16107913306)) (node (lf 15906349229) (lf 133605092925651) (lf 3309867) (lf 15906349229))) (node (node (lf 9961593105863934074890) (lf 828762948696850582) (lf 121510733389981) (lf 3441023)) (node (lf 103914654638235) (lf 581699) (lf 59930564976683) (lf 1835043)) (node (lf 3825541159) (lf 14832738507) (lf 7852630077) (lf 16242221170)) (node (lf 96768768655502) (lf 14832836821) (lf 3350935) (lf 96768768655502))) (node (node (lf 1812111379) (lf 8120639529) (lf 15101305041) (lf 15369109520)) (node (lf 10551960966121102983182) (lf 12027736546106405347394) (lf 7315742765) (lf 126456051843126)) (node (lf 1400875) (lf 114363102478534) (lf 3293443) (lf 1400875)) (node (lf 797232803100295312) (lf 119311441649815) (lf 3457359) (lf 797232803100295312)))) (node (node (node (lf 1630375) (lf 133053122248883) (lf 123709622493337) (lf 3457383)) (node (lf 12282175639) (lf 103916399583387) (lf 1941733) (lf 100066027552796)) (node (lf 417827) (lf 15638143177) (lf 1666395090623021106) (lf 126457662455886)) (node (lf 7315234859) (lf 132506252353681) (lf 3522847) (lf 7315234859))) (node (node (lf 112710479126669) (lf 12685058197) (lf 120960977617050) (lf 3252619)) (node (lf 50029859676187) (lf 103916399665309) (lf 13282128667113555558440) (lf 1835038)) (node (lf 100617059377319) (lf 128656686547147) (lf 2039929) (lf 15436873830)) (node (lf 26941189349415) (lf 133055269994707) (lf 3522863) (lf 26941189349415))) (node (node (lf 13892968591) (lf 101167352037526) (lf 1008927827197329564) (lf 83572547584016)) (node (lf 121508719763613) (lf 696397) (lf 1630362445917274154) (lf 16241279011)) (node (lf 3825541129) (lf 15906513101) (lf 208914457788476) (lf 16108011622)) (node (lf 3288719401) (lf 14832803989) (lf 3506497) (lf 3288719401))) (node (node (lf 3422773267) (lf 101717107875993) (lf 1013430876934635680) (lf 133050571571216)) (node (lf 18144022470681) (lf 127008023060679) (lf 130307900154029) (lf 113262180548666)) (node (lf 32438747488267) (lf 113813011087502) (lf 3482023) (lf 32438747488267)) (node (lf 1080961228892078224) (lf 972895731106496662) (lf 3293523) (lf 1080961228892078224)))) (node (node (node (lf 13490069641) (lf 4094074931) (lf 9150593986187843240136) (lf 3391851)) (node (lf 117659959230615) (lf 103366643761306) (lf 56631493189671) (lf 15033663516)) (node (lf 1482921) (lf 50033081294923) (lf 134156727894194) (lf 136353267253326)) (node (lf 11879686315) (lf 63227757764691) (lf 3260709) (lf 11879686315))) (node (node (lf 17043571204107) (lf 31339772796951) (lf 6241869909) (lf 3187075)) (node (lf 50029859659787) (lf 4094107697) (lf 136904835915977) (lf 15704342558)) (node (lf 127005875314855) (lf 5436448843) (lf 1693419988130136120) (lf 16644833400)) (node (lf 1360113478899417126) (lf 5973385299) (lf 3309875) (lf 1360113478899417126))) (node (node (lf 114910844559501) (lf 66524279136309) (lf 6376087639) (lf 100065222246416)) (node (lf 8117414157133615939732) (lf 1876169) (lf 129207851638955) (lf 136351119769646)) (node (lf 15637749927) (lf 8707854109071898132620) (lf 1974497) (lf 16242311282)) (node (lf 11215841098488869093392) (lf 48934106587159) (lf 3195205) (lf 11215841098488869093392))) (node (node (lf 117108525703317) (lf 136901614182553) (lf 106994141352965631956762658) (lf 100065759117336)) (node (lf 2214846481) (lf 14430101703) (lf 132507057856689) (lf 126456320278586)) (node (lf 90068884478223274941366282) (lf 132505178595533) (lf 3244303) (lf 90068884478223274941366282)) (node (lf 63225878454323) (lf 66526426882133) (lf 3490135) (lf 63225878454323))))) (node (node (node (node (lf 1368201) (lf 92487031301390908245950482) (lf 119311441764505) (lf 3318163)) (node (lf 30238650343447) (lf 33539064487963) (lf 133056612303075) (lf 15033630744)) (node (lf 123705863938201) (lf 7047094345) (lf 16174948529) (lf 1835075)) (node (lf 129205167055019) (lf 132506252353743) (lf 3522841) (lf 129205167055019))) (node (node (lf 1812062219) (lf 12416622771) (lf 12765570287955625000986) (lf 3285391)) (node (lf 6789122479188201341064) (lf 499771) (lf 127558852821190) (lf 286750)) (node (lf 1368103) (lf 99739700883462732043010058) (lf 7852679253) (lf 15034171482)) (node (lf 11879686285) (lf 102158438002440724053245970) (lf 3309863) (lf 11879686285))) (node (node (lf 43432789794827) (lf 1396146674501730326) (lf 123709890977997) (lf 3359103)) (node (lf 14631010459) (lf 175925887434784) (lf 9150634525732254580904) (lf 12482723875)) (node (lf 15503646887) (lf 7315529805) (lf 136904835801273) (lf 1966181)) (node (lf 792729753094504590) (lf 14832804051) (lf 3359035) (lf 792729753094504590))) (node (node (lf 7674638256168252850316) (lf 66524279136281) (lf 6375989279) (lf 119856431841296)) (node (lf 18144022421519) (lf 56630687899719) (lf 129207784521898) (lf 119858981978166)) (node (lf 15637881001) (lf 12322848423588720590862) (lf 3227907) (lf 15637881001)) (node (lf 132503030849681) (lf 12617996332616565440534) (lf 3211591) (lf 132503030849681)))) (node (node (node (lf 1630351) (lf 133603213615283) (lf 136903762043081) (lf 3309923)) (node (lf 47830836371475) (lf 1414163272302936090) (lf 958565) (lf 16107372568)) (node (lf 123156108083344) (lf 15638012103) (lf 1666395641519816786) (lf 119860592590926)) (node (lf 1417261) (lf 132505178579089) (lf 3440927) (lf 1417261))) (node (node (lf 5033385995) (lf 12685090997) (lf 121510733373595) (lf 3424627)) (node (lf 7969822190145161560200) (lf 4094009373) (lf 1908841) (lf 13825064990)) (node (lf 56628540203047) (lf 129207314784459) (lf 134706483601589) (lf 136354072559706)) (node (lf 15906218125) (lf 133605361361107) (lf 3440943) (lf 15906218125))) (node (node (lf 11745239183) (lf 101167352135846) (lf 123709890928797) (lf 3473791)) (node (lf 103914386186389) (lf 614467) (lf 58830516477995) (lf 15435874339)) (node (lf 3825606697) (lf 15906480331) (lf 208914994790492) (lf 16643981413)) (node (lf 96218677297294) (lf 16443449557) (lf 3375425) (lf 96218677297294))) (node (node (lf 1812127763) (lf 8120639513) (lf 15101304993) (lf 126453501706256)) (node (lf 10551960966121102950414) (lf 118211393167559) (lf 13429720636300764741676) (lf 128655075131446)) (node (lf 32438747504683) (lf 936862535504150670) (lf 3326211) (lf 32438747504683)) (node (lf 1080961229026328744) (lf 118211661586583) (lf 3490127) (lf 1080961229026328744)))) (node (node (node (lf 891803995751956616) (lf 133053390684339) (lf 136903762026649) (lf 3211625)) (node (lf 14429659287) (lf 102816351084699) (lf 2007269) (lf 102265050841116)) (node (lf 811043) (lf 15638012041) (lf 134706483716307) (lf 128656685744206)) (node (lf 4094042157) (lf 8855446076609772716176) (lf 3178789) (lf 4094042157))) (node (node (lf 112161729937549) (lf 16443220149) (lf 120960977551514) (lf 3375481)) (node (lf 32437673615379) (lf 103916399599773) (lf 13282196222757233557544) (lf 827422)) (node (lf 11745435815) (lf 128657491853515) (lf 66528305946681) (lf 15705309290)) (node (lf 26941189349391) (lf 133055538430163) (lf 3211569) (lf 26941189349391))) (node (node (lf 113261375783055) (lf 100617260679318) (lf 1008927827197264028) (lf 85771570872336)) (node (lf 121506572181645) (lf 11953940565911115726914) (lf 1630361895557480490) (lf 16643981347)) (node (lf 7046897705) (lf 15906611405) (lf 3129438) (lf 136354877866086)) (node (lf 3288719377) (lf 16443416725) (lf 3522881) (lf 3288719377))) (node (node (lf 5570256915) (lf 136901614297257) (lf 1859683) (lf 136349106503696)) (node (lf 2214846493) (lf 14430052551) (lf 1080994218402152652) (lf 119859250413626)) (node (lf 58827831894059) (lf 1712209) (lf 3514795) (lf 58827831894059)) (node (lf 1466419) (lf 118761685827734) (lf 3342675) (lf 1466419)))) (node (node (node (lf 11342651529) (lf 7852171315) (lf 9150593986187708924056) (lf 3441003)) (node (lf 1253401) (lf 102816283967642) (lf 1612345848116297798) (lf 126454307012636)) (node (lf 1876137) (lf 58829979639883) (lf 134156727763122) (lf 15034138710)) (node (lf 12684992683) (lf 63228026216531) (lf 3309861) (lf 12684992683))) (node (node (lf 25840603766799) (lf 31339772698647) (lf 6241869901) (lf 3219847)) (node (lf 50031738740763) (lf 4094107681) (lf 136904835915945) (lf 1966110)) (node (lf 15503532199) (lf 6241755211) (lf 1693419987324829752) (lf 15435874405)) (node (lf 1360113478899417102) (lf 6241820755) (lf 3359031) (lf 1360113478899417102))) (node (node (lf 114910844690577) (lf 3825655849) (lf 6376087631) (lf 102264245534736)) (node (lf 8117414157133615939724) (lf 1745101) (lf 129758144512202) (lf 102266795671606)) (node (lf 12416589993) (lf 1695823) (lf 16644964576) (lf 16644964472)) (node (lf 97318524526737) (lf 47834326425623) (lf 3227973) (lf 97318524526737))) (node (node (lf 116560313385109) (lf 1116994424628740264) (lf 106994141370980030466244642) (lf 102264782405656)) (node (lf 2214830105) (lf 15503843527) (lf 16175177937) (lf 128655343566906)) (node (lf 90068884532266470469812234) (lf 114912858316945) (lf 3490065) (lf 90068884532266470469812234)) (node (lf 32439284424723) (lf 66526426882121) (lf 3539287) (lf 32439284424723))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb823b1c3b107e1 0xc2c1b847658622 0x19242c5476786ea 0x16ba3b4c5cf0b17) (w 0x19242e745af8c76 0x1db63b482c88ed7 0xdc23b7c0bf01d5 0x15e42eb477186fe)) (q (w 0x184c31d858e8baf 0xb2c2bb85d48ee7 0x2c414d45d58b26 0x18e631d86388eeb) (w 0x2fc37c45d38ba6 0x1de624084a68eef 0x1bf23bdc41105c1 0x155a3bec72b017e))) (q (q (w 0x1e062bb877f8ca2 0x1e1607787838b26 0x15ee2bd86470aad 0x192431b47878c6e) (w 0x171e32485c68f13 0x4642f086070b3d 0x1e1c29e478b85ae 0x18562ba86148f1b)) (q (w 0x1e242df478f894a 0x1e4619884328f13 0x10ca3c9c15d0991 0x2c1b947958762) (w 0x1e661a587648f2f 0xe14170479b86e6 0x15e42ca479d86fe 0x15fe304857e8b2b)))) (q (q (q (w 0x6f23cfc187039d 0x84414c47a1825e 0x155c2bc86528f47 0x16c431485908f4b) (w 0x1ea617183728f4f 0x155a3d5c08304a1 0x25c1fb464d8c9a 0x1ebe05f80ec8f5b)) (q (w 0x93a3cdc79b06e9 0x1ec609e84ab02ce 0x1ece39384610d69 0x19a23dac177037d) (w 0x51425547b781fa 0x1eee1c483728f73 0x165c2dcc63d0b71 0x90a3dec119040e))) (q (q (w 0xa9c16247bf84c6 0x8ce11985328f83 0x1f0e185831107ed 0x3b23e2c37d05c1) (w 0xa843ba47c78f4e 0x171e2e385ce8eeb 0x177a3e4c3c50f31 0x110c16b86050c6a)) (q (w 0x177e0a184a88887 0x17b2302c275014d 0x18242f747cb8c52 0x17022d9c5b30bdf) (w 0x19142e845738ae6 0x19142e447cd8c86 0x1f461c082e08f9f 0x1f423e9c2fb06d9))))) (q (q (q (q (w 0x1e942e247d1888e 0x1dee203877a8f4b 0xb822bac5750b61 0x19242df47d586f6) (w 0x1f5e2e9853c8b7f 0x13423ecc5bf0b9d 0x170a3edc489091a 0x164c12385c38aee)) (q (w 0x17ee31d85fa8fbb 0x1f861f287df8b1e 0x193a2fcc6490bf1 0x16c62ab85b10c52) (w 0x15e42da47e38382 0x1f960a182568b6b 0x164a3f3c6450c85 0x98c39e45778aee))) (q (q (w 0x9e412845938dd2 0x8242b585ba8fd3 0x176c16b456b8b3a 0x4642b885a08b3b) (w 0x168623286b48ae3 0x138a3f5c4970a39 0x120427047ed830e 0x1fc632286008fdf)) (q (w 0x1fce09c84bb0955 0x2022d7c5af0b81 0x36611a83d501b2 0x73a1eac7e101dd) (w 0xe7c39545c18286 0xb243b586468fc3 0x1dae15986478aae 0x1c7a3fac5d501dd)))) (q (q (q (w 0x11e435e45a18b42 0x1fe623c87368fef 0x113406d47fb8e76 0x1a7405a87268ffb) (w 0x124424b851a8fff 0x7043d380ee9003 0x194630486509007 0xdd4188834b072d)) (q (w 0x12e418c480586e6 0xb6c16f8396900f 0x202e17f83729013 0x18ba406c1d70595) (w 0xd2c19b462f8c76 0x20461b98375101f 0x9fa315c6490c55 0xcd2324c11b0242))) (q (q (w 0x204e21a8439069a 0xb1a0f6c15f03d9 0xc623e6c5530f9a 0x8bc14d481582ce) (w 0x171c1464817844e 0x16bc0e14819858e 0x206e31e85608b5f 0x207608c80010b2e)) (q (w 0x1b0a40fc17102f2 0x191431648218a4a 0x208e0bb81c28c5b 0x2412c2630eb5) (w 0xdca2b0c5630ac2 0x149428945638026 0x91c3c4853e904f 0x20ae0ce818c9053)))))) (q (q (q (q (q (w 0x20b613082630d21 0x1b7638181770db9 0x172a417c38305c1 0x14942a945798af2) (w 0x20c609784a48b97 0xdd2242c4910909 0x119c35a48338662 0x1ecc19888358e22)) (q (w 0x18863148620906f 0x20e60cf81a50395 0xa3241dc1590395 0x191430e483d8402) (w 0x20fe1e483b48c3b 0xa2a420c38306e5 0x11143e848438af2 0x211619884388fa3))) (q (q (w 0x19ca423c4af0a7d 0x212e36d884983ae 0xb82426c47306e5 0xfe41f982ef0806) (w 0x214617783f6909f 0xec421c48538812 0x184e31d861290ab 0x10da31dc2fb06e9)) (q (w 0x111c1704857888e 0x216e223843290b3 0x4442ec01507f1 0x2186177836c90bf) (w 0x10d2431c01507ed 0x4840fa4865869a 0x21a620183f690cf 0xb823e4c7c907ed)))) (q (q (q (w 0xfe2435c4030812 0xf1c170486d85fa 0x21c6222885890df 0x7c2439c4010a79) (w 0xfc20f8c1f30236 0xe043ea41f386d6 0x1f562ba81be86d7 0xb5c000881b0bb5)) (q (w 0x7e40ff881c8bb7 0x206e23b851c83ff 0xa7a43ac21104ad 0x124424148778422) (w 0x115416f84568907 0x115e1d883f288ab 0x146a43cc77b0f59 0xebc21a887b87a6))) (q (q (w 0x21fe198836c90fb 0x462440c03f0cb9 0x219421c456b8ad6 0x119404480ea90cb) (w 0x2216322858c9107 0x192a443c5250f19 0x155c21288898fe2 0xc7419085da9117)) (q (w 0xc4c18584aa911b 0x2246240851a911f 0xb1a449c3350865 0x1f5c16348958566) (w 0x180644286008faf 0x22161d0839b0bb5 0x18a4327c64f0aad 0x106420a82e08c53))))) (q (q (q (q (w 0xc7c05a8428882b 0x1e063c086028833 0x19a44bc0b301d5 0xfe244cc06b0006) (w 0x20ec0e7489b85f6 0x192e32585569077 0x14723c3c7870a7d 0x1e94122489d8422)) (q (w 0x170e2e185fc8f4b 0x17b61b486290bd9 0xa72314c78301d5 0x1043c2489f8542) (w 0x1916322864a9143 0x19442fe46438c86 0x228e1f286518aae 0x153a452c7830edd))) (q (q (w 0x9d412a454f8c86 0x178c16b48a78276 0x22a600c80a68bc7 0x129c455c0150951) (w 0x22be2ae86da915b 0x17f2458c559072d 0x24445145fd8c12 0xa442bc86529147)) (q (w 0x17642e242918aae 0xfc400983f28b8b 0xdc4007836c9167 0x22de0858474916b) (w 0xbf445cc00b06e9 0xe1c45a48bb90da 0x22fe2e28248917b 0x2306127801104a1)))) (q (q (q (w 0x952461c09101d5 0x4c12b48c582be 0x232609e84a8918f 0x12b2465c2ff0959) (w 0x17223c9c4a70f26 0x191614785c98c8a 0xdca466c2370535 0x6403148cf801a)) (q (w 0x216e197885a91a3 0x10ca2f0c5e105ad 0x8b429948d3865e 0x180a46ac51b0a42) (w 0x24412246038c12 0x17262e4828c91af 0x137a46cc4031165 0x174c16348db8666))) (q (q (w 0x23761e688b28ba7 0x22262ab8889084d 0xfc246fc4450f21 0x10407648e185f6) (w 0x14c624b853091c7 0x14ca119c4970465 0x124c2614497892e 0x130624984c08987)) (q (w 0x1322262c4930989 0x125427d44c98926 0x13de24a84f689f7 0x131a27cc49509f1) (w 0x44c0be44c78926 0x12d624584b482fb 0xc9a194c2cf0651 0x44c0bf4327859e))))))) (q (q (q (q (q (q (w 0x12de24584b682ff 0x81a104c1150411 0x4541024207822a 0x13be24684ee840b) (w 0xe921d4c2d10751 0xb441d343a585a2 0x5ee089817a874f 0x4c2099c1110265)) (q (w 0xb3417641318222 0xbae16682ea85db 0x11ea23ec11708f9 0x45c23f447b822e) (w 0x14ce230876e88ff 0x1ef23b7c095114d 0x44c40f47bd822a 0x2236167888c903f))) (q (q (w 0x2442c2d11109 0x15bc000456d8ada 0x15962b280008adf 0x22b3c5670001) (w 0x165c08c40018ad2 0x165e2cc81188ad3 0x4622ccc59b0231 0x177416b41198b3e)) (q (w 0x155e329855685af 0x161a2c2c6090b09 0x18f430545878bb2 0x167e31e85e48b37) (w 0x16a22d1c63d0b45 0x18fc2b245a98c7a 0x165e31f85968acb 0x183216bc63f05ad)))) (q (q (q (w 0x18d42b345d98c6a 0x166631a85988acf 0x17d2000c6270001 0x181c2b645dd8c0e) (w 0x178630385e08adb 0x11f22b7c5cd0add 0xb4c23d447d85a6 0x11fe169847e88f7)) (q (w 0x11ea23ec48908f9 0x122423f447b8912 0x121e248848688ff 0x228a2e6c4651185) (w 0x3a41b445e588ca 0x17ec3e5842b07ce 0x192c326864f0fe2 0x181e18083b28beb))) (q (q (w 0x1e2a304c00d04ad 0x62a305c4b10966 0x183614f829b033e 0x16f2313c57b0b9d) (w 0xcac45a46358ada 0x18fe1e3887a8c7b 0x194e28e83c90a41 0x15c243dc33706d9)) (q (w 0xb942ed48a38562 0x10662208418914f 0x1322461c6270595 0x15bc2fb48e582ce) (w 0x23a61cc851e91cf 0x236a40dc1f71035 0x189c16348eb89d2 0x23b60d184fa8c4f))))) (q (q (q (q (w 0x23c626f88ef89ce 0x22323d5c1f70f55 0x178431248f385ca 0x185c25a45e189de) (w 0x1e0c47146178b2e 0x1e0e19888f08c4b 0x109a47ac2a70c8d 0x382220c0b50882)) (q (w 0x3c1fc48f780fe 0x222e18f888a91f3 0x13ba47dc3b707e1 0x12e425348fd8c46) (w 0xc043d648ff85ea 0x240624088d48f5b 0xd8a481c48109bd 0x812482c345067e))) (q (q (w 0xcbc26f4907847a 0xd44031490989e2 0x243615385509217 0x243e1a4833f09a1) (w 0x186a488c3b11165 0xbd41f849138ae2 0x245e011816a922b 0x2466256830f0951)) (q (w 0x125a48dc2331181 0x7440344237846e 0x240c1a688da923b 0xc041fb491f8902) (w 0xa7411482149243 0x7dc1224923853e 0x249e2e782ca924b 0x24a616f83b510b5)))) (q (q (q (w 0x10da495c2e907c1 0x112c170492d866a 0xd5c476444b889a 0x5f2476c4df09ce) (w 0xfda0bec5990b56 0x152c268492f85ee 0x95411382168a97 0x23c1f3493184ae)) (q (w 0x13c426f49338746 0x103c20282e0926b 0x139c27a8188881f 0x12f4253493789be) (w 0x24e604d8920897b 0x106e20d841705c1 0x1d961e683530ec9 0xb1a49dc3b50865))) (q (q (w 0x1694098493d854e 0x24fe10a82988263 0x2506326862f0a1d 0x24aa011c0230159) (w 0xa62328c651073e 0x3aa495c211030a 0xd3c2194943810e 0xd4c170494586ae)) (q (w 0x2526108829a928f 0x23024a5c03300c1 0x166c2b4494d8422 0x254617d84a6929f) (w 0x24ea4a9c3c50f21 0x68c0c449558656 0x7742cb85b68347 0xbf43cb83f683bb)))))) (q (q (q (q (q (w 0xf4c1e487908b6f 0xf4e22584368793 0x1e5e29481fb0a21 0xdb24a9c3cd12a5) (w 0xcb449a495785e2 0x256619888b4926b 0x12ce259812d0941 0x1ef24adc09101dd)) (q (w 0xcb43b8495d8436 0x257e196836c8ee3 0x2182417c37d105d 0xcdc3e948618706) (w 0xb6416f841c92c3 0x4c60a5813092c7 0x21ba4b2c2ef10f5 0x16ec102486f869a))) (q (q (w 0x25a60b684d692cf 0xdd24b5c1f70a29 0xbfc255496d85fe 0xf141db496f828e) (w 0x129c18a879292e3 0x18c62fe863092e7 0xdca25ec2f10979 0xe7c1f1497585e6)) (q (w 0x25e61cf83e092ef 0x1f5a4bdc8af0db1 0x7dc12747d78a4a 0x25fe2e2824692fb) (w 0x260618a81630991 0x120a4c1c4810f25 0x26160c381cd028a 0xfda4c3c2fd07ed)))) (q (q (q (w 0x9bc3794989881a 0x26360c3829e9317 0xdfe1ba837f066d 0xbf41fb83c50f35) (w 0xab4163498f90da 0x88c2a9499184d2 0x15a2111c2ad058e 0x15b24c9c1d303aa)) (q (w 0xb824cac0b9017a 0x4624cbc451089e 0xa7a4ccc1d303aa 0x143a4cdc29d0452) (w 0xf1428d499d8a4a 0x13c0e6499f879e 0x268e15385ca9343 0x267a4d2c1870539))) (q (q (w 0x7840e549a78902 0x26ae1e283b29353 0x21624d6c015039d 0x20ac0e74859879a) (w 0x2241ea482b839a 0x26be15387d687ab 0x139c270834f0665 0x240c24088ee9363)) (q (w 0x22b418a82e091df 0x722481c481134e 0x6ac01b49a78272 0xdba4d9c0db01ba) (w 0xdca1b7c2fd00a2 0x12b24dac2fd00a2 0xf3421a49b7824e 0x26c2d049b985c2))))) (q (q (q (q (w 0x20d445d85a09377 0x26f61c1836c9177 0x1e4443f876507e1 0x27062cc85e8937f) (w 0x1e6a4e1c01107ed 0x49c41449c58016 0x20a625384ad095e 0x16fc2558637108d)) (q (w 0x147c0fb824510be 0x1cf41338829090e 0x101c1e784050d0e 0x1ba41fd8083137e) (w 0x1ecc17d88e11376 0x20d42d0889b0e66 0x1ccc17d88e1138a 0x20a641a85a11136))) (q (q (w 0xdcc0e685070e71 0x91c09786d90016 0x99c04188290e6a 0x26ec374840f0e7a) (w 0xcac3bd868707f2 0x1ccc3d988351176 0x14f2423c5a107e2 0x16fe2df86370a4a)) (q (w 0x49c42349c787f6 0x99c04189c7048e 0x26ec374840f0e7a 0xcac3bd868707f2) (w 0x1ecc39d83f11176 0x211e39985a1106a 0x120c423899f1389 0x1ccc4df83f107f2)))) (q (q (q (w 0x20a43d988350b42 0x20a62d0883505fa 0x6fa423c5590e71 0x1543cd48bb8b6a) (w 0x1ecc1d588350e66 0x26ee41485a107d2 0xa7412a81a503d9 0x5b40bb85090df2)) (q (w 0x7b626884d709d2 0xe6430f862f1339 0x1fec207873d0e76 0xcac17088ff0e6a) (w 0x1ce439983ab106a 0x1ecc41483b1090e 0x91a30fc8370b42 0x4bc13380870b7e))) (q (q (w 0x1fec30f81ed0dd2 0xc5439e800d0e6a 0x103c4da868711fe 0x1cdc243877b05c2) (w 0x20dc19584310f32 0xfec1d8873b0636 0x1e6c4dd86d907d6 0x1ccc3d983ab0e72)) (q (w 0x16841f486b5106a 0x21843e241ed9052 0xfa439c81ed06da 0x20a41d588350e66) (w 0xfda0f6c7b30b42 0xdf439c45bf9172 0x20a41d582e1106a 0x16dc39987b30b42)))))))) (q (q (q (q (q (q (q (w 0x187e0f685a1106a 0x20d430f82ef0b7d 0x1ce22dfc1ed0b42 0xeac19582e10706) (w 0x1ecc41488350e66 0x7b42db85bf0b42 0xaea0f6c5a1106a 0x25c41fb42298452)) (q (w 0x10dc1e389468b43 0x187e18585bf8872 0x148428d822d0425 0x1e6640783728db3) (w 0x15423d9c7c906e5 0xec429047c589da 0x146c11685208f93 0x64c40e422d8762))) (q (q (w 0x8b410985208327 0xc344dc42138762 0x8b61fc83f310ca 0xfda3fdc14304a9) (w 0x203e17e886d078a 0x1ce4414c38b0cd1 0x68c26f483583ae 0xc5425541a389ce)) (q (w 0x218617d84ac906f 0x187e1ba861f06e1 0x14524a3c2f505c1 0x4ac40e499d8732) (w 0xc6c27484e28257 0x26ee2d485689373 0x6f24dfc62d0a25 0x80412149c58b6a)))) (q (q (q (w 0x124c4a88740938f 0x1ecc44d49c98922 0x1e6a3d9c2fb0c76 0x20724e5c3c507d2) (w 0x13ea4e6c2d30912 0x3c25641ad835a 0x7dc41349cf801a 0xb643e1896493a3)) (q (w 0x259600984ac8f87 0xed24e9c01504a9 0x4bc39a49d5878e 0x2106179884093af) (w 0x95a4ecc2f1106d 0x11e428849db852e 0x13841a784e693bb 0x10c0258658869f))) (q (q (w 0x1abc01f86628087 0xba41b349df8086 0x278e2d881c293c3 0x1ba24f2c04b0f09) (w 0x2441f149d793ae 0x27a6159869c93cf 0x1a8a42bc32f10ad 0x27ae38086bf0166)) (q (w 0x1a4a4f6c4f309c1 0x6b414e49ef912a 0x155a0d6c34f09c2 0x27c615388439086) (w 0x5ee0bd856d0b59 0x27ce0e5800d0391 0x8ca4fac6b90249 0x5a119c51d0ca6))))) (q (q (q (q (w 0x120425649f785fe 0x27ee117829893f3 0x27f60af815b0391 0xeca4ffc2e30959) (w 0x840544a01878e 0x73c0c1882a8043 0x60441c829c9407 0x27ee11389fa9073)) (q (w 0x11f2502c22704ad 0xda2503c5710c22 0x50412b4a0985c6 0x205c10a829a9417) (w 0x1c6e292871a941b 0x1b8a507c5250ce9 0x11e43764a1185d2 0x26c60c389b09427))) (q (q (w 0x732474c52311d1 0x4dc4d04a15828a 0x4dc02781c6942f 0xe441704a1983c6) (w 0x440e6438d871a 0x6344fe4a1b8016 0x1c4483418d8236 0xc7c21449078436)) (q (w 0xe4e1c982e0943b 0x132250fc0c30869 0x151e2a38167062a 0x702510c17709a5) (w 0x157435a45b38b66 0x28962a282549447 0xdc2513ca230d7d 0x14c1b84a298662)))) (q (q (q (w 0x1e3c3274a2b8712 0x100433e478f88f2 0xc4c2644a2d8de6 0x1cf42008686945f) (w 0x85c1274a318e3e 0x7c04b80ac9467 0xe1c1ca89de946b 0x25dc3188514946f)) (q (w 0x5740e64631873e 0xcdc3b34a3982c6 0x3d44a1476785b2 0x1ede3db86b481eb) (w 0x1b8a4a1c07b015d 0x1ec20f4a3b8096 0x102442c43d187a2 0x216623289e68813))) (q (q (w 0x282a4bbc45d12ed 0x118422049e78136 0x238e23388e28883 0x1eba20cc45f0831) (w 0x119449947af88c2 0x256e232895a9267 0x23524e6c1171399 0x117c32848d59002)) (q (w 0x5ee089817a8ca3 0x182a095c1110255 0x11941ea460b8916 0x17d623385f487ab) (w 0x222a4bcc45d12f1 0x15f4026488b88be 0x125c28e404d8ace 0x2c47c457d8ca6)))))) (q (q (q (q (q (w 0x282e0a0893091f3 0x22aa51ec0130955 0x1282455c7790902 0x125446d4a3f88f2) (w 0x12a448c84c8892b 0x6260c484e09483 0x13ea521c0550ac5 0x492522c4e1069e)) (q (w 0x25dc38f47518ea2 0x135a523c73b0e4e 0xd6c01c4a49863e 0x292e04c825086b7) (w 0x143a119c2110465 0x11444354a4d873e 0x29462488124949f 0x1d72529c20b0249))) (q (q (w 0x14943794a558a4a 0x2966044897694af 0x25b2516ca2d0dc9 0x30c21b496d80aa) (w 0x294c15b829c94b7 0x297e0f381ca94bb 0x73a52eca5d053d 0x4c12a4a61809e)) (q (w 0x4ec529825094c7 0xc042554a658022 0x34005825494cf 0x29ae0a081ce94d3) (w 0x291652281a909c1 0x93a536c31b0871 0x4f45294a6f8286 0x172a538c25104aa)))) (q (q (q (w 0x23a42a946438c86 0x180c32088e9884e 0x1aba539c77f0af6 0x8041224a7585d2) (w 0x27ec4fe8a5094ef 0x9cc13b8a5094f3 0x2336466889c84e7 0xdb253dc55d03d9)) (q (w 0x1b8a53ec3f1085a 0x1c9a53fc715025e 0x1a0a540c711063e 0x1a5a341c091010e) (w 0x2243724a83816a 0x19a2341c6830cfa 0x1ccc09246e581f2 0x2a1e3a08124950b))) (q (q (w 0x1d5a4e2c9c50aad 0x8b2544c6f3025e 0xc543b1422d8762 0x244123430f861e) (w 0x6f401481929517 0x148c40d4a8d8382 0x184c29d87bf0942 0x227240dc6390ae6)) (q (w 0x29122a0c2330a82 0x952270c4e10a02 0x12c388450194ca 0x2a3e0258802948b) (w 0x291a548c3090969 0x4bc3a94a478bfa 0x2a4e0e087b50dde 0x19c031816103dd))))) (q (q (q (q (w 0x1a2c07d86ba952b 0x230e13188c2952f 0x2a660d781a900cd 0x1ac254dc1370399) (w 0x228a332c665007e 0x13844f948a3855a 0xa40bf44e1830e 0x253254ec1bd0382)) (q (w 0x25412a42338466 0x50c4b287fa953f 0x14942968a0692cb 0x2a860a288ca940f) (w 0x6f2551ca1b0ff5 0x28e45204aa58266 0x3c51c4aa78952 0x177c0a184ad1482))) (q (q (w 0x15a42d18aa48bbf 0x2aa6028880a954b 0x298a555c62109a5 0x12a452084ad02ce) (w 0x2abe02a882a955b 0x2ac602a81410399 0x1c7e391855d0e3d 0x23f2559c0bb0ac1)) (q (w 0x12bc25445998b32 0x13c419784e291fb 0x148432983b289e3 0x1f9c3f888e88ca7) (w 0x2ad601d81cc91d3 0x255255bc37b0c79 0x10524aac2df088e 0x8042e44ab986f6)))) (q (q (q (w 0x129418284b69577 0x2dc5594abd8942 0x2afe04685609567 0x5bc0ba812903fd) (w 0x5d60bb884282df 0x15b2421c59b08f5 0x1a0c3584ac1808a 0x6740d484e29587)) (q (w 0xe3e1c783928353 0xa3c145807512b9 0x25760b685c08727 0x2322562c4790a29) (w 0x49c12948c982ce 0x192c30e84d6958f 0x186c55e4ac988f2 0x2662566c5711597))) (q (q (w 0x9c44a14acf9582 0x2b461cf88269287 0x46231ac6350411 0x16240604ad3932a) (w 0x1e9c0e140c18ace 0x15b44cc458981de 0x11063c084408f4f 0x25ea56ac0550399)) (q (w 0xec09381b9039a 0x1d431a4ad783a2 0x15450a4635822a 0x22ee45d8556942b) (w 0x138a56cc1db0595 0xba441844f589ea 0x2b7612d856895b7 0xa7a56fc0470181))))))) (q (q (q (q (q (q (w 0x8a60c3829d0452 0x70a530c18714c1 0x61427a4ae1805a 0x2b8e02a81ce89eb) (w 0x2b962bd85cf1019 0x2b9e0c081df0395 0x19f251dca3b0d51 0x3024c5c82d1316)) (q (w 0x22c33d4ae98d96 0x27b2575c3d90d06 0x12c07749ed830a 0x78c09a81cc95db) (w 0x1f8e09787e295df 0x2bc60f481eb0249 0x2bce33b82630cb9 0x2bd616482c703ae))) (q (q (w 0x1a8a57bc2630c4d 0x28241fa4af98566 0x1aa457b86c29413 0x4bc2d989e095ef) (w 0x2bee0fb85c88b67 0x1eba519c13d1465 0x23d43228577036e 0x2bf605f82a70efe)) (q (w 0x2bfe093825904a9 0xb2a144c289037d 0x176a57fc1c115fe 0x51c4fb4b018172) (w 0x27de00c809500a2 0x6c2581caf9058d 0x2fc36f4b058542 0x2c2601a80da960f)))) (q (q (q (w 0x1d6a585c07b014d 0x9d401146dd8dba 0x24e2c080928047 0x160608981110385) (w 0x292e138820d1495 0x2c364c985a30265 0x27fa2d7c5af0491 0x13cc0d849ff88ee)) (q (w 0x1292587c033030a 0xad44fa4b1185d2 0x98c38e49f5856e 0x1f40554b138dc6) (w 0x1c2c3c540ab882e 0x19a20bc6d30e8e 0x6ac06d478b8076 0x4fc2564b158572))) (q (q (w 0xe761ce85da827f 0xc9605e83250855 0x28fa58bc19d0249 0x440544b19825e) (w 0x1c040bb87589637 0x24960488924963b 0x1d5258fc7490249 0xfc32f4b2185d2)) (q (w 0x3b43008a1c9647 0x2c9e19881a2964b 0x952594c00b10e9 0x25cc1fb485d90ba) (w 0x199c05f865e9657 0x2cb607780eb007e 0x2caa597c2df083d 0xdca595c2fb1392))))) (q (q (q (q (w 0x12645954b31945e 0x28ce08e8a329657 0xfda599c493094d 0xbec3cd4b3585f6) (w 0x1d6452a89dc966f 0x14cc34d49dd8eba 0x1f1c0df469b912e 0x13dc1aa8a988f8f)) (q (w 0x6bc1ad44f789f2 0xd6e11d8aea835f 0xc92231c46313c1 0x119c547432588c2) (w 0x233610588cc89f3 0x17824f0c1e9161d 0x45c50345e1891a 0x16662468598940f))) (q (q (w 0x2ba20b7c11502dd 0x4540ff47058e0a 0x279623389e483ff 0x18922f6c45f0bd9) (w 0xadc4f0462588ce 0x117e22f8a1c93c3 0x18c2503c48f140d 0x27743aa445d88ba)) (q (w 0xb7c49646318ebe 0x24b640983b5078e 0x1d7c3918a5510e5 0x3c2d048738d1e) (w 0x6740c545a191f2 0x29d653a86ba943b 0x2a3e33b84010ca9 0xf944bb82e90e55)))) (q (q (q (w 0x2ba60a18a409533 0xdc24b3c00112cd 0x2c447141c5838a 0x245648a82e095d7) (w 0x4542cb85a50265 0x1aec44b869e8b2f 0x225e0c081248b4b 0x1452587c2110ca5)) (q (w 0x2b1259cc115022e 0x9b456c4ac5873e 0x1abc44586bc95b3 0x79409a81c89677) (w 0x2cfe1388250967b 0x1ef25a0c82f06d9 0x11e45244b438322 0x2d1e31f8452968b))) (q (q (w 0xdca5a4c05314bd 0xe8c1ce4b4b8716 0x2d36117824c873b 0x1afa5a7c3310c3d) (w 0x2d4638f846514f6 0xed2465c1471195 0x119435f4b53878a 0x1d2443544658e3e)) (q (w 0x5045574b5583da 0x1afc233871896af 0x2d6607d868088cf 0x7340e7815f112d) (w 0x2d76159869696b7 0xb125afc32f126d 0x29c410b4b618542 0x151c08e811b04a6)))))) (q (q (q (q (q (w 0x1cb22a3c4930992 0x21b2230c6bf08c2 0xdb25b1c80f076e 0xeb442743e987d2) (w 0x10ca427c37b06d6 0x1d2417041f383e6 0x2d9e1e580a896cb 0x119a4b9cb3312e5)) (q (w 0xeac1b5446794f6 0x118653d84609667 0x21aa519c8c91465 0x7b43a48b698656) (w 0x2dac1f4843296d7 0x119a1f4c46714f6 0xfa65a883e90b6e 0x7cc1d5874906d5))) (q (q (w 0xfa41bd838716aa 0x11920f9c1ed08ce 0x119c0f683e9070e 0x7220f9c46103e6) (w 0xd6c56143e983a2 0x29f41778b6486b7 0x1114223855d08d2 0x11960f9846703da)) (q (w 0x11940f6846d03e5 0x23b20f6c46116a2 0x7ce31f88d510de 0x224a230c12f0f7d) (w 0x1d52232c2df075e 0xe2230c6f108c2 0x119e0318069034e 0x1d8a236c4610db5)))) (q (q (q (w 0x8c404046db928e 0x137a040c0a9015a 0x7b42bd435586aa 0x224e0f68af68ec7) (w 0x23b6007800b07ed 0x251e07e80f70cad 0x1ad253dcb3b0d65 0x1f8a372c6870dca)) (q (w 0x7b447a4a7d8096 0x1e060f6878091eb 0x3ec33c4ac388be 0x7b457d8a728cf3) (w 0x125257bc2a714e7 0xb6c22944958922 0x2fc57b4afb85b2 0x29ce05f8a7295ef))) (q (q (w 0x278e0f6812f13c5 0x247c2408357168d 0xa9c53986b4923f 0x1574393855d0876) (w 0x245259dc6bf14e7 0x86424b48019002 0x10ec57b8b3a922b 0x15f2539ca730e5a)) (q (w 0x91a57bc1230922 0x2342132c265025a 0x3dc33c48d191da 0x1abc07e86628cf3) (w 0x2cee17b88788cc7 0x22b25a3c88b0e6d 0x1ad2248c4910926 0x7325a8c69d01ee))))) (q (q (q (q (w 0x9a42b44b5583ce 0x24be04d892e96cb 0x120417a89c31231 0x2db64c582ca96d7) (w 0x246a5b7c1ed0c8d 0x115248dc89d0422 0x7b43134b718aba 0x7b44c5862696e7)) (q (w 0x19ec07f86928c4f 0x222c35040ff8cf2 0x1fc421380b50d32 0xe640f68a7b0c96) (w 0x189e57c86268cf3 0x11542348b711272 0x120c11986268d33 0x29cc5b887010d32))) (q (q (w 0x19e4459462781fe 0x10ec22a8627081a 0x1a8c07b86be8c4f 0xe6422086aa8cf3) (w 0x1a5c22a846b1166 0x3b2220c1ed14e6 0x16540e8865f0f16 0x2d42ab86470c4a)) (q (w 0x1a5c15986f50d56 0x3dc35542b383da 0x11641a983590566 0x2362159ca730d2e) (w 0x1104159446b878e 0x21d2159c45508d6 0x11bc22a444190c6 0x277c42488ba88df)))) (q (q (q (w 0x13d40b688ed152a 0xd641a9855d09c6 0xacc3f6846f115e 0x11ac22c8357069a) (w 0x11a40f6862708aa 0x2dc439642b388aa 0x157439642b38566 0x11ae02589e288b3)) (q (w 0x11be337812f0cb9 0xace22a855b0565 0x248222ac20f112d 0x7b42d846259436) (w 0x189e2ae86f88b63 0x20c504464794e6 0x193c45083990f96 0x19a418f80411116))) (q (q (w 0x7b438887370d6a 0x14b4569845e8d2f 0x1e340ec81db0fe2 0x1a5c461864b07f6) (w 0x1ad433486e90b26 0x1c1c36687110e6e 0x1a5e0f6873d0e62 0x115614e84550535)) (q (w 0x1a5e2ae843b0d2d 0x191c34b821113cd 0x5144d046978ab2 0x1a5c350c1e70d33) (w 0x1a5c35087b68d2f 0x1a5e2ae87270aba 0x1e9a3c5c1ed1649 0x173c03b80bd0446))))))))) (q (q (q (q (q (q (q (q (w 0x15ec445878b0fce 0x1ba402588c30c96 0x1c4439b873d0d6a 0x7b439887070d9a) (w 0x10ec34b855d12f6 0x51c04d88748f17 0x1564323878b0f4f 0x218e2ae87268f17)) (q (w 0xf3448a478b8f16 0x7dc1f8851f0c6a 0x2f41b487a505c6 0x117c35a804b01c6) (w 0x222c3f887cb0732 0x164c18f864b0c9e 0x1c1c38887370dd2 0x25ec2ae850b0876))) (q (q (w 0x1a5c3c58a7303da 0x29cc2ae86f90f4e 0x1a5e2ae85590e4e 0xe642ae8b470e21) (w 0x1a5c241863f11aa 0x29f435a46978876 0x1e2e0f687350dd2 0x1a5e43185590d2d)) (q (w 0x10ec38c888b0eb1 0x11a440088978732 0x1a5c2af8451089e 0xc043dc44698566) (w 0xc040a284ac9003 0x22ee2ad8738915f 0x2bb2234c69708d2 0x1bc435f868f010e)))) (q (q (q (w 0x11a439648d983da 0x225c46a44698d2e 0x1a5c23484830c7e 0x1ce42ad86970e5a) (w 0x191c38044698d2e 0x1574380463f94e6 0x1a5e0e889f28c8f 0xa6445985191361)) (q (w 0x14644594897830e 0x225c06981ad053e 0x11442ae849510d6 0x6b623481870566) (w 0x12561ab834d0fd9 0x114c3f6c3c711b9 0x18fc23481ad092a 0x7cc5278b6a835b))) (q (q (w 0xa620f9c4810922 0x70c0b6829f01a6 0x1184097804b03ee 0x1c643aa86f10d7e) (w 0x19342b9897b0c7e 0x15740f9864f0aea 0x7b41598469035a 0x206a069c55d0ebe)) (q (w 0x24bc4cb41f384c6 0x34c1088af7149e 0x1eda069c63f0566 0xb1416381d100ce) (w 0x96451a898a88c3 0xad406a8a5108c2 0x2c4476829b0542 0x22cc1cc8519084e))))) (q (q (q (q (w 0x173c32587f10876 0x29fa06ac1ed0af6 0x14240e889c50f16 0x7b41318787095e) (w 0x3541fd86e90e7a 0x13d427184df02da 0xd4c1ab8359069a 0x18fc15987ed08a6)) (q (w 0x34c48f81ad12f6 0x356069855f08d2 0x107c09d8a4b14a1 0x13d404d844110ea) (w 0x1fb4229891b069a 0x34c06a846915f6 0x3562ad80d38c7e 0x34c53985590e01))) (q (q (w 0x1d5409786f0835b 0x1bc423586be8567 0x5b44bd87190eaa 0x6b424a855909c6) (w 0x114c1a6835701a6 0x354234891f0fda 0x13d4139894c86b3 0xd5c1a684df035a)) (q (w 0x35406987ed08a6 0x1164069c35908d2 0x1932069c0d30e4e 0x1f7457640d583da) (w 0x7b446141ad83da 0x1a4c080865886af 0x1a5c1654101928e 0x109e2ec862286b3)))) (q (q (q (w 0x1c72220c1ed1111 0x7dc40c44538e36 0x50c3fd825704b2 0x3ae0f680ea88c3) (w 0xf82077c1ed01dd 0x7b407643e183da 0x3c60f680f081db 0x1092214c1ed0851)) (q (w 0x7b41f2442583da 0xf9e0f683e687cb 0x10aa1f1c1ed07c5 0x7b41b2442b83da) (w 0xd9e0f6836686cb 0xda21b1c1ed06c5 0x7b43c2436983da 0x11ae0f6880288d3))) (q (q (w 0x1daa248c1ed0fe9 0x7b4443449583da 0x13d60f687a489bf 0x155a2bdc1ed0f19) (w 0x7b4325455783da 0x188e0f6877e8bb3 0xa4231fc1ed0c9d 0x7b4314429183da)) (q (w 0x192e0f689048c53 0x1e3a326c1ed13e1 0x7b44a0464f83da 0x3d60f680f48d2f) (w 0x190a2a7c1ed0a9d 0x7b42e4464383da 0x5d60f681748b93 0x2b2238dc1ed11d1)))))) (q (q (q (q (q (w 0x7b44e2476b83da 0x1e160f687e28eff 0x19122d9c1ed0b65 0x7b4450464583da) (w 0x1e360f68afc8f17 0x1f1a3c7c1ed1575 0x7b42c447a583da 0x1f1e0f68a988b13)) (q (w 0x2cb234dc1ed0d35 0x7b43c347dd83da 0x1f8e0f68ae48f0f 0x2bb23fac1ed1149) (w 0x7b42d2480383da 0x92c00581ce83db 0x16960058a6a8497 0xf9220cc7810831))) (q (q (w 0xd6c35447818bfa 0x54531435b8d06 0x20663ef83e68d07 0x206e07585331505) (w 0x3ba443c04101dd 0xcac3e94889807e 0x168600585a0912f 0x22863d787691279)) (q (w 0x9640e88aa312f5 0x1a660ef8698914b 0x2972461c09b130d 0x1dc2ed48dd8186) (w 0x5340de48e9877e 0xb40a68192837b 0x3b40e081bf00de 0x8842ca85b501de)))) (q (q (q (w 0x12ec13a89168327 0x6f45524905827a 0xb2c0c982c8837b 0x1b407541938bae) (w 0x2bfa036c0850142 0x382042c5d70b6a 0x16542ab405d80ba 0x1d7248bc0f1122b)) (q (w 0x173a48dc73b0aba 0x2506162891f8ec6 0x21fa4a3c1d116dd 0x1e7a188c311061a) (w 0x17e41f149878282 0x26863f8842a8bf3 0x12b24e2c14104a9 0xe7c22049f18286))) (q (q (w 0xd8e1bb83629413 0x1d6a51ac39f0855 0x7944bd4a4b88f2 0x1806300842a94bb) (w 0xf56171803b07a9 0x62a0d7c1af00c9 0x7160ce8337038a 0x298e13e827b0249)) (q (w 0x25ea535c2990e01 0x1f7c1f14a73839e 0x29f61ab867694f7 0x2a0e0cd8195051d) (w 0x2a6605f86010f5d 0x249a0c6c18d12f5 0xfc07649278ec6 0x1bf43c286de954b))))) (q (q (q (q (w 0xe7c1f34a939526 0x2b2605886289577 0x1a6e34d881b0ded 0xd6240dc2a116e5) (w 0xb9c24f4359830e 0x2b4e2fe862285cf 0x244572c20109e9 0x220e07d888295db)) (q (w 0x155a57bcad307cd 0x2443144af98b8a 0x3c41ef836895f7 0x26fc2ec43df8bde) (w 0x10ac1928b00937f 0xb943f8843f087a 0xc7c2fa85d91116 0x123c2448696864b))) (q (q (w 0x44c08b84d695fb 0x2bf4166832495ff 0x187457f839f0bea 0x3c2166c31f0bb2) (w 0xd841f343258096 0x3d22fac42b01e2 0x1f2c31f40b5816a 0x14ec30d8a9081eb)) (q (w 0x25ea548c8a309be 0x2036406835986b2 0x2bf6027801900d1 0x1812228c4511611) (w 0x7ba00fc01f012a 0x18fa302c11d0242 0x185431f4b018c42 0x2c96038856a9613)))) (q (q (q (w 0x185a2b5c21d0ad5 0x98c5b9461782a6 0x247e48f8894965b 0x296a5a3c91501d9) (w 0xc7c2154b6b865e 0x1bbc5bac39f16e3 0x1b025bbc6e70dc6 0x1abc35986bd16ea)) (q (w 0x2de619e832696eb 0xa3c01481731039 0x1f3c311857701da 0x1e043114b7b8bb2) (w 0x20725bec2e90f03 0x2840a88197044a 0x1b605182cb00da 0x2d92050c5250a9d))) (q (q (w 0xb2416381d903b6 0x7240e889268147 0x1afc07e825902a3 0x5045ad804f0ce6) (w 0x7663a489c50416 0x3543aa862f13b9 0x7640c38487139e 0x82c0fb874916b6)) (q (w 0x50443a875f138a 0x19cc57586be83b3 0x71c150804f053a 0x1c6449381d1058e) (w 0x175c311857715c6 0x3ec35f41c78aae 0x1a3c12c81c7044b 0x9dc58f818104f2))))))) (q (q (q (q (q (q (w 0x50410589c503b2 0xb1a0e3c14104ae 0x15dc2e7806d80da 0x1d8c31480270b0a) (w 0x1afc07d84690c46 0x9bc3a386d30e16 0x26c34787230802 0x71c3af8083012a)) (q (w 0x766166872c838f 0x12520e3c8bb038d 0x241b9427781ee 0x161658084d68a9f) (w 0x1c0a40ec41508e9 0x2403149c584c6 0xd44028838906e6 0x265c01c4351882a))) (q (q (w 0xdcc03182f3034e 0xd341c480510032 0xe61c4835108ea 0xe601c83891169) (w 0x1c021a6c0f70d49 0x25ea1a8c72d017e 0xd242cc498d931a 0x155a575c55113bb)) (q (w 0x149428848bf917e 0xa4610082909603 0x1f6653b87d91279 0xf941f383bd0751) (w 0x2c7e048846894ef 0x1eba5b2c2a30231 0xa8c2b447af922a 0xa8e0748abf051a)))) (q (q (q (w 0x18a427a8ab315b9 0x155c2bc81ff0546 0xa8e0cc89dc83ff 0x1e7a485c34b1215) (w 0x72e0c381cb02b2 0xda202ec05f00b9 0x3f4444405f8096 0x9c410582509113)) (q (w 0x24440c895a93bb 0x2dfe0f0812495bb 0x2e061058b3d0392 0x2e0e34380fb0d69) (w 0x1c423fcc7f90e69 0xba455d4b8593ca 0x1940d0818a9577 0x2e1e2ad884680cb))) (q (q (w 0xed259fc20d167d 0x205c0924b898796 0x15643784b8b82b6 0x22c1f24b8d8de6) (w 0xdd41a58372971f 0x233e00a88ce9723 0x2a3e01f8a8f0cc9 0x1eae31487ab0b91)) (q (w 0x1c425c9c39907c1 0x140c4054b958aba 0xbfc43a84ab0016 0x4c43a4b97828e) (w 0x173c5b04b99802a 0x20d426e87630f46 0x34467897b06ea 0x120c4a682590282))))) (q (q (q (q (w 0x1f8c33448359732 0x3ec1c5897b119f 0x1a1c35a83730f3e 0x20d443a80950016) (w 0x9645cb84831732 0x15645ca894d0466 0x151426448358aba 0x2d863d884ab111e)) (q (w 0x2e5e4a684830a81 0x31c15b82730abd 0x194c26e87a3053e 0xdd45b08b971066) (w 0x4404d800b06e6 0x9ce5cc894d0422 0x2e6e52882b7018d 0x13743d1829f13f6))) (q (q (w 0x34419813b129a 0x15045cc821104ae 0x340a38375172e 0x2534108827304ae) (w 0x4ec5cd42739732 0x25025cdc21104ae 0x2e6c2d2897b1092 0x1e8c14f89fb0542)) (q (w 0x2e64108883309ba 0x2d825cdc94d04b2 0x1eec5cd8b97028e 0x2e64108837306ea) (w 0x9ce4a682730a82 0x1c62594c00d1651 0x9ce41a8b2904e6 0x1faa41acb590d5d)))) (q (q (q (w 0x21dc0cf8b8b14a2 0x2524117815b0422 0x67e108825104ae 0x2e4a3f5c29513e5) (w 0x144420494985d2 0x17e62fc85ce96b3 0x1142482c1eb1209 0xb6459d44518212)) (q (w 0xe608580389677 0x185a0bec11302f9 0xa5c12546178916 0x23a616888e88497) (w 0x2cea168c2d10739 0xc542a342dd85ba 0xe762068910862b 0xfc0eb876d01d9))) (q (q (w 0xba40208adc8a8f 0x2a6e02a8a9a8edb 0x28540b180551661 0x1aa256ec2ff0f72) (w 0x2b5c5454b3184c6 0x2ad60e88ab49677 0x273c17d8b371385 0xaa43e24b3790c2)) (q (w 0xd8e18d83628553 0x2dca3e2c08308d1 0xa9c5ae4b6184c2 0x2c5658a80dc96bb) (w 0x2e2e33f826f0e05 0x1abc38780bf0de9 0x2dc605f8b709727 0x23125cbc18313e5)))))) (q (q (q (q (q (w 0x86c31a48c582b2 0x2e762f783649737 0x1b7a5cfcb310d85 0x98c3af49c5938a) (w 0xf3c24b4ba18de2 0x2e8e131893c879f 0x291435a4ba58e5e 0x29f653e865c948b)) (q (w 0x2e9e35f804b0e31 0xf825bfc1e516fd 0xd406f4ba985d2 0x10dc4ea84389757) (w 0x275659087188873 0x2c8637680910d75 0x1f7e1f187df0d35 0xf8442c8a111641))) (q (q (w 0xf861f08a7507c6 0x15a2508c84b16dd 0x53c2aa82230332 0x5f2111c2c9058e) (w 0x9bc361417d8322 0x62c3d14a758cf6 0x2eb62ae86be9643 0x281c2694baf9706)) (q (w 0x2ec61a48442940f 0x79c57e83950d69 0x2bf65d780f30d7e 0x25da5d7c0191295) (w 0x1f2c1b44bb395a6 0xc7c1b24bb58c7e 0x2b411880a8976f 0x2ee60bb87168463)))) (q (q (q (w 0x19721efc57707bd 0x2442bb86e311c6 0x19125ddc6290c46 0x11ec34b4bbd82ee) (w 0x2c1e58386e6977f 0x26825e0cba1058d 0xc7c2ec862307be 0x18c0f849a18096)) (q (w 0x100433d4bc3834e 0x6843d14bc58d86 0xd1c26841a18356 0x53425041ab867a) (w 0x2324520415782ae 0xeb420383f2868f 0x284e50986ee9193 0xc464a9831105c1))) (q (q (w 0x12da5e3c37d12bd 0x184c56d4bc98c36 0xda44f180d5099e 0x5fa56dc2e901ea) (w 0x2c45a34bcb8b5a 0x2f3e1d888f8979b 0x2f461c483871091 0x5be2e4816f0c89)) (q (w 0x21ec26c84dd0361 0x12b406c844901ae 0x5c02b836d08ea 0x192404a81470152) (w 0x19cc07e86be80af 0x6c613c8a9e81b3 0x25ca26ccae312f5 0x2c6a4b9c4a70a86))))) (q (q (q (q (w 0x8d406f4a9f8032 0x261e02a8986846b 0x249a58dc35f04e5 0x2d6c40b80c30202) (w 0x2f4e0e681d104b2 0xc6c39a876b0e6d 0x4c5218375070e 0x47410581f5049a)) (q (w 0x734571818102da 0x261c24388cb00aa 0x290e0a0835f04e6 0xdd414b80130499) (w 0x1541af82730872 0x71a5eac14115c6 0x604521812503ca 0x50402a81cd15c6))) (q (q (w 0x1540a08bd31236 0x2f52521c35f04e6 0x3f418d892704b2 0x1d043a286b90ed6) (w 0x2b8c0b6866d0e9a 0x1540a081cd03a2 0x9cc4c384871196 0xc9a35cca4306be)) (q (w 0x12341a0819b1382 0x6f4157869e8337 0x66c269848908f2 0x1dfc0158111029a) (w 0x18842ab85b5037e 0x1620a6c2210c7e 0x2de4193866f0686 0x207c2f5815702aa)))) (q (q (q (w 0x145424783a30ade 0x5e414c81f70a22 0x534089816d099e 0x1764316863f0c2a) (w 0x2dbc15089270442 0xfc0c94059859e 0x5563608675029b 0xb3c02c874b0daa)) (q (w 0x55202cc1010aae 0xe8c4b541558e1a 0x55c0b6881f0532 0x18fc30a84790ed6) (w 0x1aea0cdc5d90c5a 0x8842ab819b029a 0x2bfc5b782a1124e 0x1ab2167c63f0c42))) (q (q (w 0x19ba167c2cf154a 0x55416786610336 0x249c110871f0aae 0x188457f8b6f0542) (w 0x40402c87db0c7e 0x108405880c30e3e 0x55202cc63f0c42 0x123416981bd0336)) (q (w 0x13542c2818f0cca 0xa740b6818b037e 0x249c5b782210542 0x155c2da897b0476) (w 0x55631f862115fe 0x112421a8b891365 0x55407987b70202 0x16421c831b0656)))))))) (q (q (q (q (q (q (q (w 0x188c2bb857f0476 0x1ae44bd84871196 0x19a202cc35f04e6 0x26443054155917a) (w 0x19dc1dd87b709d6 0x15742848559105e 0x6d427484a1095e 0x55418d876b09a2)) (q (w 0x196c33a866f08f2 0x75c0e9866d0cc2 0x175c02c81d11092 0x18fc31086150aae) (w 0x1ae44bd84871196 0x53202cc35f04e6 0x1af407e814d83ae 0x1c243a186d10ce2))) (q (q (w 0x1ae44bd855700b2 0xaac0958a9c80b3 0x212415785ad0cde 0x195c2b682ff1422) (w 0x19ac330865b02aa 0xec01f80451066 0x16d438f80ed011e 0x188c2ab86290aee)) (q (w 0x2c4265897b0506 0xcc421c80c30202 0x29a451288e482ab 0x223c41985030016) (w 0x22d40a382ff12de 0x75c24a419b8662 0x4040aa86590d26 0x16419884390186)))) (q (q (q (w 0xd7c13986b912f6 0x4c4ed84e680b3 0x20cc21c8485002a 0xd7c13983310336) (w 0xf14054415580a2 0xe2c1c487388337 0x11d45a98434837b 0x7ac39c41bf8892)) (q (w 0x1a40b688dd0443 0x1cdc39a80190ed6 0xc6c0df8b830e66 0x232c02880c30872) (w 0x246c0798155090e 0x119a155c35f04e6 0x2d4407f89550032 0x9cc02880f30556))) (q (q (w 0xaae02c81bd06be 0x192157c0510a9d 0x274c3dd4065943a 0x7dc31842cf80a2) (w 0x18b40088b87049e 0x9cc24388cb0bb2 0x2c0c12c82cf06be 0x6fa167c5570bae)) (q (w 0x157416780c30212 0x6f41af827302aa 0xa72167c2ab00b2 0x74415081cd00ca) (w 0x95412c892716e6 0xdcc00a80090026 0x6f40aa80c300a2 0x1422032c2ab00b2))))) (q (q (q (q (w 0x131c49381d1035e 0x43412a876f04b2 0xdcc23380150026 0x1445ac85590c7a) (w 0x9cc15784871196 0x964341410d86be 0x16402881bd06e6 0x155c2eb8b02835f)) (q (w 0xaac1678065021a 0x1640aa81bd035e 0x20c200845c80b3 0x7dc3ae872d0ebe) (w 0x1dbc3d88a710d1e 0x140c517811b02ce 0x14ea032cb870926 0x175c31b880d141e))) (q (q (w 0x1cf458086330c56 0x402086c7b70e76 0x212449380f300ae 0x4342ae841503e2) (w 0x27ec0fb8a530502 0x137412b825902ce 0x257c001800b14d2 0x2e1c032880b116a)) (q (w 0x121c4c3897b0e3e 0x232c257849308ee 0x9cc0a382ff12de 0x294a02bc05906be) (w 0x2c304887b13da 0x140c16c884105e6 0x12142a284c3098e 0x59c249835f04e6)))) (q (q (q (w 0x1302032c05700b2 0x2934390410d970e 0x123c24487290e96 0x199c568867682ab) (w 0x140c08641af8cea 0x29a434183730626 0x1522032c05700ca 0x2014404820b0a62)) (q (w 0xd7c139855b1182 0x436534868306e6 0x1b4c06c814d0d7d 0x25ec38f81af0e16) (w 0x176431681550aae 0x194086835f04e6 0xcdc4c388c103ee 0x1a0c1ba80591722))) (q (q (w 0x5ac529410d94d2 0x14045328005049e 0x157428389ed0e66 0xdcc1ba8337021a) (w 0x16453486831722 0xd7c1398057090a 0x82c463405780ca 0x5044c38b5b1022)) (q (w 0x1edc467406580aa 0x1574399806512f6 0x364493410d84b2 0x47c0fa416b9092) (w 0x2b8c03281cd0302 0x25ea032c0550282 0x964086806502d6 0x1af202bc05900ae)))))) (q (q (q (q (q (w 0x19635d86b3158a 0x436339803f0d7d 0x294a0b5ca470c45 0x124c12a825702ce) (w 0x6f60de8056835f 0x1d8c31b826f10e5 0x1a4452c86c283e3 0x82e39287610e5e)) (q (w 0x17f410581f10d1d 0x1c8a0f8c0590c46 0x7c43af868f0802 0x1a4407d86c283e3) (w 0xaae112868e8417 0x25e20f8cb1b03e1 0x1c7c39d8ad30f52 0x15c0288a310e4e))) (q (q (w 0x6f40f8855d00b2 0x41448e41bd9636 0x3a43ff80e30326 0x1ad41cf8a3507ce) (w 0x55438386cd0e76 0x17642fe86030c5a 0xb8c18d86230aae 0x22d400c838b06e6)) (q (w 0x16402b80510716 0x25ec38f80590e4e 0x7c62ae81bd1636 0xe45e1811f03dd) (w 0x1ce41c4810b00d2 0x1440de801903e2 0x242c0e2411f80ae 0x7161c4810b1456)))) (q (q (q (w 0x2c5c52982710499 0x7c40918a8483e3 0x6f404a8019038a 0x298457781cd15ce) (w 0x16408f814115c6 0x15e5c3805700a2 0x1a3a02cc14d0aad 0x47e35f83511106)) (q (w 0x48e49e87690a65 0x2c120a6c00b0ac5 0x6f616582c703a2 0x21e43ce890b06dd) (w 0x1ccc00c805105fa 0x71604a880f01e6 0x1720f8c2711615 0x1e7403e80a9079a))) (q (q (w 0x252c01981a500c6 0x1f4179841c80bb 0x4ec00f8023002e 0x1ccc0f8805d024a) (w 0x14400c81c516a2 0x2545c380f30f6e 0x8e1e5819a803f 0x2e0a02ec09b10d9)) (q (w 0x7840e4401f803e 0x1a209dc1410302 0xe2402880190072 0x7162ae86a28337) (w 0x13d2157c04f12f5 0x286c4bd42cf83ee 0xbce0488af685a7 0x2e72193cb5d16e5))))) (q (q (q (q (w 0xd0623a862306ee 0x12a21a1c11d10cd 0x273c0e6836f8a0a 0x51455343a3828a) (w 0xd1c12a43bb939e 0x5a42644347828e 0x3d41b34169862e 0x7160e2869c81eb)) (q (w 0xc5e25584af0f0d 0x17141658b3b12b5 0x5321e6c5d70b2a 0x98c46b441d8716) (w 0x1bac3708b7a88bb 0x86c0898071047a 0x19142e4862903b6 0x76e15388f516e6))) (q (q (w 0x21840068011131d 0x27245c882e088cf 0x149c5df449385f6 0xc7c2b6888d0c1e) (w 0x83432944c18642 0x45c52486d08987 0x2b0c38844d58226 0xe6c44544e78e6e)) (q (w 0x9ac493439b887a 0x1cc215426b83aa 0x188c30180b90c52 0x44005879e8a03) (w 0x14c613382468a4f 0x17d22a7c401171d 0x1f921d0c3a1011e 0x541b94227844e)))) (q (q (q (w 0xbc44de4563839a 0x16b602088a08aff 0x5660b181590955 0x13d20b1c37b12bd) (w 0xdee3148b73050e 0x221a2fac5f714ed 0x10043c040f981f2 0x18ae0e4897a8803)) (q (w 0x1a3a316c82b12f5 0x7dc53746318aba 0x195e1db88b28c67 0x198624089091205) (w 0x1dfa332c9f91235 0x246a333c6450582 0x104371466d8f92 0x2cc59140418cba))) (q (q (w 0x702338c62908d2 0x15cc0948a8b029e 0x163e2c885750b1e 0x246a2c8c0870c61) (w 0xc3c43845218a42 0x26a43af430f81a6 0xfa409b800d0ea2 0x266c14e82a116de)) (q (w 0x19dc50c8750826f 0x4dc1a680fd056e 0x4de361829d1336 0x157439e434d830e) (w 0x2ba33ac75f07d3 0x1a7e0b484c902ce 0x19e2356c0f70389 0x2d1a33ccb510aba))))))) (q (q (q (q (q (q (w 0x1e3437a46b98096 0x19ba360c6b90e1e 0x1f0435546d181fa 0x1afc0ec87588dab) (w 0x69c0d288f68dc3 0x16b62d68672834f 0x195632c80fb0ca9 0x195408180fd0cf5)) (q (w 0x19564f8897a8207 0x44c08a81110b5d 0x19662a684d08b5f 0x1a5a384c04b01e9) (w 0xa32386c39f0a4a 0x10aa390c0bf054e 0xe82190c0bd0642 0x23cc1b243a18172))) (q (q (w 0x240429788908e53 0x8040dd88be8a5f 0x1fbc48d41bb8522 0xec61d8891a8e77) (w 0x246a10bc50b042d 0x83c48d420d841a 0x147628e891a841f 0x246a28dc51b1235)) (q (w 0x120448d451f8a3e 0x121e28584868903 0x246a28cc5191235 0x142c10a45178a2e) (w 0xede28583b6842b 0x246a1d6c3ad1235 0x142c1da43af875e 0xee628583b8876b)))) (q (q (q (w 0x246a108c2111235 0x142c41f474190aa 0x121628584848e8b 0x246a3a5c87d1235) (w 0x21d448d474d91aa 0x1d86480891a8ebb 0x246a3c0c50b11f5 0x142c49d47798ef2)) (q (w 0x1ec64a6891a8f53 0x246a3e4c50b1251 0x267c48d47db9306 0x84e109891a8fdf) (w 0x246a3ffc50b1261 0x240c48d480591de 0x203e2858a0c901b 0x246a41fc50b141d))) (q (q (w 0x22ac48d457d8afa 0x2156488891a9083 0x246a433c50b14a9 0x1e8c48d486d913a) (w 0x1b6636c891a8f47 0x246a439c8cd1235 0x115c48d48759256 0x8b6116891a88af)) (q (w 0x246a2a0c5411235 0x1c6c48d46538ca6 0x21e6285893e8e37 0x2d8a2d0c50b0b41) (w 0x213c48d487b8a16 0xc562858314909f 0x28ca119c2331235 0x34c48d487d8a16))))) (q (q (q (q (w 0x1e9e3d3891a81a7 0x246a232c4651235 0x115448d47958f2a 0x1b6e36d891a88ab) (w 0x114a0f9c1f31235 0x21dc48d44538a16 0x220e285892c90ef 0x246a443c50b16e9)) (q (w 0x67c48d427384e6 0x22462858922833f 0x246a44ec50b12e1 0x2e6448d48a19652) (w 0x10e628584389157 0x246a45ecb211235 0x130c48d41a18342 0x55628581548987))) (q (q (w 0x6fa45fc50b1415 0xe7448d41bf8a16 0x2306464891a873b 0x5aa463cb0f1235) (w 0x2f3c48d416b8a16 0x142e28586569193 0x246a32bc6611235 0x2cfc48d430f861e)) (q (w 0x14be297891a8cc3 0x2602466c1050ff9 0xec440948cf8a0a 0x2396292853a91ab) (w 0x2aaa477c98b124d 0x1b7a47dc63f08f2 0x240637f86fd1632 0x1bc2481c2d9165d)))) (q (q (q (w 0x2ec42a849118aba 0xed22e5c5250b96 0x2444374491b878a 0x8be117827e923b) (w 0x265c01a805b1039 0x7dc28f405b804a 0x14c1c58562903b 0x158e01d878480a7)) (q (w 0x14ea491c1d51599 0x1aa2e9c2630ba6 0x20da0f4c1e90066 0x6ec48b430d861a) (w 0x20de53d80ee8377 0x1fbc1d8840b0e99 0x2076291881c9253 0xb9a495c2591279))) (q (q (w 0x28e409242e7860e 0x3741158214860f 0x20c042422b8536 0x24b613182c6810b) (w 0x109e23d842709dd 0x1d22277c3ff0c2d 0x2b5c48b46178aba 0x9643d547498f82)) (q (w 0x24c62248a1e8f57 0x1cca49dc37708e9 0x26c43d46178c2e 0x2545c38bc48e67) (w 0x25361c386be927f 0x24fc4aacad307c5 0x24fe35883990106 0x24fc4afc3eb1185)))))) (q (q (q (q (q (w 0x25ae07d8468927f 0x25c607980db0201 0x180629980bf0c01 0xf8c54783891461) (w 0x25ec23480d50bf6 0x53438f883316ae 0x20c5c380570016 0x2544af893f0732)) (q (w 0x1f743dd8a309307 0x188c2fd857707c6 0x1f764bd871f01aa 0x43c51880db0fbd) (w 0x2d745b7410f8e3e 0x43c42680db0fbf 0x28c42fc40db806e 0x137412c8a2b0596))) (q (q (w 0x49410684c3049e 0x280c0e880db15de 0x1f740e68b570b4a 0x15c00580c90e3e) (w 0x24fc1cc8083170e 0xf2c16f8a010022 0x257c4c183b90766 0xb8206dc0950c2e)) (q (w 0x2e44243888f075e 0x2c2568833029a 0x2c3dd410f8c2e 0x36c04a8b830206) (w 0x1c9c30086f881b7 0x16961cc8af68987 0xfbc041871f05c6 0xe2445b40db81b6)))) (q (q (q (w 0x2f4401f8a7c8bf3 0x2b544bd46018712 0xd0c40b86710fbb 0x494407818c8ce3) (w 0x3bc33882bb0c02 0x26cc3248101038a 0x188c2bb8473015e 0xe1c21883cb075e)) (q (w 0x1f4455c838906d6 0x20c0a683751722 0x20cc0028011013a 0x185c06d800b0026) (w 0x6344a6814c831b 0xb6c458418d8ab6 0x2e440c6814d076a 0x1312300c0130016))) (q (q (w 0x9ec5ad46719472 0x185c3388549155e 0x62c09082148ce3 0x2c0a0c5c8910c1a) (w 0x29413d8b1516a2 0x28fa052c54904b2 0x4140f687590566 0x240413e80af01e6)) (q (w 0x62c05284af098a 0x175c309867112f6 0x188c2ab80d50aee 0xb6c1e586010716) (w 0x4404183b50e8a 0x5340c68833000a 0x106c1ba842d0862 0x4c0058b91013a))))) (q (q (q (q (w 0x1ce2052c61701b6 0x2941d7818b905e 0x29630b814d031a 0x5341d7882f0abd) (w 0x7b630b818d014a 0x25ec3b185cf15e9 0x5342838a1a84f7 0x11e432c869684fb)) (q (w 0x9ec2ec861d0e6a 0x7b41da880904fa 0xdd418d814d0732 0x29406d800b0026) (w 0x20cc39b818d0f6e 0x2960c6800b0026 0x145410088910df1 0x1cd43b5847902da))) (q (q (w 0x35431786e90e6e 0xe64052879d075e 0xc6c0a6818d1066 0x2c00983750862) (w 0x44087861701b6 0xf1c4d940a58026 0x41c34d410f85be 0xdc0af8971015e)) (q (w 0x149c0ce81f50192 0x440418a1b15c6 0x2bcc12340af800a 0x25ec444865d08de) (w 0x15dc2e2855b015e 0x1afc1e586230aae 0xb7c19b80110cca 0xecc009800b06ea)))) (q (q (q (w 0x2944d58a010772 0x2be04180db013a 0xb6c05783970299 0x2be05283b305be) (w 0x1edc234803f0cd1 0x1574041827d12f6 0x2bc2ae86b5015e 0x17e420e8738815f)) (q (w 0x29405789ab1402 0x62a04ec0db013a 0x2741f585b7075a 0x9843ec40a58c2e) (w 0x130c354867b0d56 0x1b941cc80830a4e 0x98424840af8636 0x19a4343803f03ae))) (q (q (w 0x2bc4bd86b50dd2 0x20c372800b06ea 0x2741f780a501b6 0x1ce2052c09d012e) (w 0x27405289b50716 0x2940058832814b 0x532052c09d07de 0x2741d58739105e)) (q (w 0xc6c1ba40af8c2e 0x62e131837a829b 0x1e0416f83371171 0x27405783eb07de) (w 0x25c372418d814a 0x11a401d8810833b 0x2bc1f78083033a 0x29604e86b5014a)))))))))) (q (q (q (q (q (q (w 0x2943ce83ef06e5 0x185c04e818d075a 0x2ccc1b940a58016 0xfbc0058811015f) (w 0x63630b80a5013a 0x1f7a057c617015d 0x2b544b8810f03a2 0x73c0c1803708e6)) (q (w 0xf2c1c0886f0712 0x32430b879f06d6 0x2e441ba88330f3e 0x40c5b6403786e6) (w 0x1d8c2e7838917a2 0x25c01b897b0ab6 0x440c6800b06e6 0x29404e83ef01b6))) (q (q (w 0xfb4203879a806f 0xedc069409d8c2e 0xb82052c2df089a 0x185c3bd40db8c2e) (w 0x63630b836a821f 0x1e4a0cec61710d5 0x185c3cd41ed8c2e 0x9ee30b841483eb)) (q (w 0x49213ec6170ec1 0x185c20741258c2e 0xcde30b876485c3 0x1f6a1b5c6170895) (w 0x185c4c743978c2e 0xee630b87b2876f 0x187a1e3c6170b7d 0x185c40643ed8c2e)))) (q (q (q (w 0x103e30b89ca87df 0x1f421c6c6170719 0x185c41744158c2e 0x107630b8a528837) (w 0xf4a116c6170459 0x185c5a043d38c2e 0x112e30b884e885b 0x1152237c61716d1)) (q (w 0x185c57844558c2e 0x130e30b86da88e7 0x293a262c61710e1 0x185c4cb45bf8c2e) (w 0x187e30b8a628c03 0x23721c7c617071d 0x185c01c46598c2e 0x19c630b8b168073))) (q (q (w 0x2cda34dc6171701 0x185c5bf46ab8c2e 0x1b9630b8b4e8db7 0x66a233c61708cd) (w 0x185c188419b8c2e 0xc3e30b830e8623 0x195a297c6170a5d 0x185c02d46578c2e)) (q (w 0x102630b840880b7 0x14c2183c617060d 0x239c1d4408b8116 0x2df457b83bd00ee) (w 0x11a4314802705d2 0xafc492829a8753 0x164c46b43bd8542 0xd9e39483668a63))))) (q (q (q (q (w 0x2cd230bc23f124d 0x1c1a394c8e1006e 0xb8439447078aba 0x2854283880a85c3) (w 0x24d41f7450780aa 0x254c21647458902 0x10b6198872905f6 0x120439487ef0d55)) (q (w 0x58e0b1819c8d57 0x732383c7070e15 0x2ad407741e583ca 0xb2e2eb85950596) (w 0xbec394840303e9 0xb6c1d9827c8e17 0x156c4b983971386 0x1d8633284810aba))) (q (q (w 0x13ec08d80151481 0x1cec2ae84fb8902 0x156c2408761069e 0x156c303827c8e77) (w 0xbfc46d427d8ec2 0x1d84240827d05be 0xb7c2ae88048c0f 0x9f439d860709b6)) (q (w 0x47425f849684fb 0x11c05e80ec89b7 0x4e609c81e48c0f 0x28e418382b508a9) (w 0x22640d281ee83cb 0x262c0e88940860f 0x168400188a100d6 0x46c15c8a950186)))) (q (q (q (w 0x6cc1508307023a 0x1574084840b006a 0x23dc30288988573 0x6cc084855d0572) (w 0x492084c03505be 0x40c5b942b984e2 0x9d40af816500c2 0x22843d8812504b2)) (q (w 0x33406882b5056e 0x3b2030c7a30542 0x71c38040cd8baa 0xb24125889e81a3) (w 0x9642e7824f04aa 0x74407680cd0b16 0x61c3cf81c90076 0x2d3414c41658286))) (q (q (w 0x93e22484748497 0x1e0c198835512b1 0xeac3f6843485bf 0xd561c68474860f) (w 0x492062c0c5086d 0x61c0e588391336 0x175619887408397 0x2e6a39dc38b1369)) (q (w 0x256c1248a8b004e 0x1c1c2ca85c50b9a 0xbec2f2871e8e83 0x216c0ce476185c6) (w 0x1cf23b2c3b110aa 0x1de425785930f0e 0x51c1d8854304fa 0xfec3bc866507f2)))))) (q (q (q (q (q (w 0x1c023bdc9210602 0x1e06378875f1746 0xc044b9851907f1 0x173c5e047839242) (w 0x1bac0c947938ec6 0x12c0e081110c2e 0x18fc2ba855713ca 0x1242b0479b8e0e)) (q (w 0xa1453540498e0e 0x264c02481c302da 0xd5c0fb8071043a 0x1d7c5d082470486) (w 0x1d1c36986f10566 0x15d406a85730e32 0x1263c982a10c7e 0x2b040e1802d01d9))) (q (q (w 0x264c4cc86bf157e 0x11b41238071043a 0xd5c2b985750aee 0x35431f86230f26) (w 0x1b4c3a381b30566 0x1c1c5d0875f0de2 0x1c7c02883b8850b 0x1bc4234895b0106)) (q (w 0x15a2236c6230aee 0x91c1218abf043a 0x75423681b9008a 0xd5c2b981d31092) (w 0x1b4c3a380d50f26 0xa145d0875f0de2 0x20c1dc446d8e0e 0x1d023d1c71f0f3b)))) (q (q (q (w 0x11a42ab89270372 0xc0c29c47418122 0x176a24fc4b1093e 0x109421580270c96) (w 0xffc1fe888d0bda 0x1b3a258c707073e 0x176e08881171622 0x229a2f6c7ab16e5)) (q (w 0xc0433247ab8e0e 0x18ea3d9c77b0022 0x3ec46c463b8f32 0x1e6638c86bf0d1e) (w 0x79405880fb01d5 0x12ac3cc897b15ce 0x3e405a86730d46 0x1a3c3d386f10602))) (q (q (w 0x18ec48a87190d7e 0x20c00580970022 0x2d63d983010e5a 0x18fc44586210a95) (w 0x102c5d0875f0af6 0xc7c4b984770e72 0x1ecc3ac87a70e5a 0xfe41cc892107f6)) (q (w 0x1e1a07cc301016a 0x10343af868f04ce 0x1ce41fd86f10816 0xee400684ab095e) (w 0x2d449080f90e32 0x21e205ac7a70602 0xe4a07cc2b7030a 0x15e416482c7029e))))) (q (q (q (q (w 0x175c3c041e58bae 0x12d630d84b48727 0x1afa2a5c09109e9 0x16c43da461b810e) (w 0x208c567877e8b63 0x18ee383863f0aea 0xd9a3c0c4790eb1 0x1e661bb86230bde)) (q (w 0x155a3d3c12f0115 0xd443a447d1879a 0x1d263b185cf0e02 0x1da6496876912b5) (w 0xe4034805b00cd 0x1c1c40f40398712 0x19e383856680b7 0x15b2000c7070001))) (q (q (w 0x1c1c2b740698e0e 0x15b6383859c8acf 0xb5a2b7c7070bc5 0x1c1c2b042d78e0e) (w 0x159638385648ac3 0x2652221c7070885 0x1c1c0bd459d8e0e 0x4ae383812a82f7)) (q (w 0x17822f1c7070c15 0x1c1c54645e18e0e 0x1f6e3838ac08c17 0x2aca3efc707157d) (w 0x1c1c06047ed8e0e 0x18d638386348183 0x64a3f7c70715bd 0x1c1c0ff41938e0e)))) (q (q (w 0x1b6383806c83ff 0x162026c7070099 0x1c1c0b740598e0e 0x130638384c082df) (w 0x172a402c70712cd 0x1c1c1d445cb8e0e 0xacc4bf85568753 0x21da383c6f112f6)) (q (w 0x102442a406180c2 0xec439c8809886a 0x24c435180f71592 0x1afc04183b10e72) (w 0x1017 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220454363217930),(15,123159195344929),(16,7969898751338826875028),(17,7859263322892843270280),(27,14161666199),(28,68009715026031669142495374),(32,7600878292668978028559),(33,79170139185167),(36,74962256289203565623631904),(38,23575750736072334194630666),(41,1085481321462358161),(43,117661637238967),(44,3689560502618242146321),(45,32342455257719094366240786),(46,118211594543287),(47,12322780866295170981919),(48,842273747042017394),(50,916146359718112981084990226462),(51,218255339962378),(52,222653386473482),(54,3568508561317665567574710873074544053856681994),(64,65289816399338940839149704),(66,130872971697813208642543630),(69,11437526309087280939033),(73,14462634693044667080722),(78,8006855315719552426126),(80,66528171884636),(81,960738189015586722443776229393),(82,8154429270511809306781),(85,75263491412736369298186390),(87,68010157995617108115374222),(90,8855477606755704725618),(96,27202970916779489044348938),(98,990912328102264988),(102,2066251526631850197006),(104,131953677688890),(105,995415378846400626),(106,420),(108,16107307041),(109,14228750536),(117,1288047087694594070),(118,1288047087694594062),(119,1288047087694561294),(120,1288046537603203086),(122,43985767284750),(124,71031291804397131225342067),(127,10470228001),(128,10470162465),(129,10201727009),(132,306290688400543963384553689078811103207471),(134,131951059394575),(135,119311441690777),(140,14905419600110310195234),(143,10552618593931683364951),(145,3357573164581626568726),(146,12081004712),(149,255045873156951779398740230154),(152,1765467132310962215),(153,1324114369164148775),(155,9150427329908933083256),(156,1085494515534733454),(157,1085470326815842477),(159,127008761233577),(166,113812742193227),(168,788223404418727968),(170,1666451723256750181),(171,1612345298024603689),(172,127006882013353),(177,8670983143871089336518),(178,581901640830118012546023940122),(180,136355549880457),(181,8265123247396108304406),(183,30225359365397192252907546),(186,481918149437308975),(189,2140029502325308669962),(190,262473513392673069347169959946),(191,10994736881380184383498),(196,8707921672960638042284),(197,4464377808454443851798),(198,123709286916303),(201,1072086298937728802744458010638),(205,1013423726350508177),(206,123709622509772),(207,842273745968218226),(208,842273747243212914),(209,1058470170803519662),(211,544757696995631995089851752600),(212,129206173704365),(213,1630361895557537869),(214,195611453197918226425913270294),(215,8597025012095827361942),(216,136901479940249),(221,34758794277445106609111062),(222,96722773211589328304013344),(223,557139214263188324893569794163),(226,1277980),(227,131953946189999),(229,1058448728514576526),(236,72543592475266674705686559),(237,55010072661427373574668305),(238,247603725700719154157431570448),(242,8782565638935489725668479102959648),(244,72845455256526777952116872),(246,9150666051479267770566),(248,55315034689386229911437448),(249,127243907139973097386860582),(250,977397681265098894),(255,16616546745664767841152858179516882954),(258,11289668611578937106450),(259,11289920813158069854226),(260,11289920815357093109778),(261,136349643374625),(262,100617462112370),(263,102816485367922),(264,102816619585650),(265,8338914727845095194738),(266,100067639189619),(267,102266662445171),(272,123157181964433),(273,960756330244685100811729256480),(274,16106397721),(275,8523229028602338467990),(276,8670811983992618975386),(277,544750443698991235197847158899),(278,986406526230118514),(279,1116996623853338792),(280,7969808679346279465096),(281,1117016964952678514),(282,66497598520821549844570252),(283,136355885252797),(293,56524034390564292112203926),(295,8302021240248908120221),(306,11437526317883373985814),(309,25841274978329),(313,102816619053134),(315,3221479453),(317,123709622419609),(318,1058472921126355058),(322,9150666050926557913120),(324,91276150149420264703877134),(328,517946396431958042),(337,32947139713105627372126242),(340,1711431637256331309),(341,16107372577),(343,9731956782),(345,1080990366620311591),(348,833266547921584281),(357,130872677081337733121826838),(358,4243233072146943696927),(359,98410049232918),(360,284756435391235138336973930506),(361,11812397102),(363,1769969634775760968),(366,14430052505),(367,1080993118353580239),(368,1121523315238363340),(371,13208332681419567013961),(373,1468220762757857351),(374,1468229558850879559),(377,391858252256043039),(387,120410953392282),(390,127008157278374),(391,8597196169775274377330),(392,1058466323519627468),(394,5030631863352923613366808732680307),(395,8523287566047618203704),(400,12765556771658379026443),(402,10551893420373029634070),(403,102265050824736),(404,12175328519691929477130),(411,14832836817),(416,68010194893580809024389134),(417,131953543487632),(419,9150666051479267631254),(422,9150643509288452178040),(423,129207784546474),(424,1080983769818849307),(426,8302025743848803926161),(427,66524144861216),(428,11806974655894640771104),(429,117659959230487),(433,1504317188130594886),(434,1504246261309063182),(435,55497297290311987246705503494408912910),(436,1504245711217672206),(437,121510733349021),(439,1085494518957351078),(445,2176968032515577339926),(447,70730204169238078947467406),(454,123709286916241),(455,132505379938449),(457,15975997392493938655264),(459,74962256311735308865028210),(461,481935193746874447),(462,1013430327111262322),(464,856757880895007686586643243027),(465,132506655146159),(466,12470404365078758055954),(467,12470512451469814947858),(468,2312449737668424247267662166745110),(470,118211795902578),(471,120410819158130),(472,120410953375858),(474,117661972979827),(475,118211392749710),(476,1040449725315334286),(477,1117024664487215279),(478,767579347320991775760293568543),(483,986403230916870298),(484,1103511116020621519),(486,15975272211790069760031),(487,136355885293748),(488,74961665934843113161072789),(489,986399382491603098),(490,60149335690997480485543961),(495,1062178850905948235338357096462),(496,103371644007166285533864018),(497,1540279456911474710),(498,1540279456911376406),(499,1540278906820018198),(500,16644972664),(502,986402131404865678),(503,1058472920589369458),(512,544983388365463574),(516,1013431426891849943),(519,977399330801049742),(522,1013431426891784399),(523,72538648572195291275821096),(524,481935193209561117),(525,132505379938511),(526,842273747646120104),(530,1558296054712647754),(531,4021867645710920941612),(532,1558296054712582170),(533,1558295504352788506),(534,8892389116448727556303),(540,986405979695562867),(544,50583642456090),(545,30226576990133590396829724),(549,8302003222002040750194),(552,8301958157414907936913),(553,1117005965138223182),(554,6936818041063652671602),(555,986407080079573106),(556,15101280346),(558,11437526309087281037343),(559,12765628834750780792858),(560,571983612963129055019895357466),(561,12322888959833724805134),(562,8634067138824910782578),(563,127008761372879),(564,17594266599438),(565,14508844000472858901004302),(566,74962256185607570994757663),(567,8302021240799134081227),(569,132503232192657),(573,194620672491619),(574,194621209362531),(575,194621209395299),(576,129208120270962),(577,15705358563),(578,15436898419),(579,15705333875),(584,2066251526631850164238),(585,69823399137573463825432678),(586,3221487645),(587,136355885252788),(591,113652235457531251960594505),(600,3858483556694910338239653052797120620341248018),(601,13208413748962376736809),(602,1837526379173314600),(603,1621361843598065704),(606,1121523315976560841),(608,19109721492803252088469610600157429778),(609,69823546729544850863652978),(610,123709890977992),(611,1117020816129196200),(612,1117024664621220008),(618,1630431714076123171),(620,113810863341614),(621,1103510017314291881),(623,66528171720760),(624,129207784399023),(627,8634085146068473569306),(631,2454431560280994363615268649140258),(632,1085496717511073962),(634,30790016974870),(635,8855504637145870639246),(636,23878056036510077672480790),(637,614090803779540657958492364914),(640,409868250168680467),(643,132506654990511),(645,981903480452710515),(651,134705409843314),(652,124808731189362),(653,134155586912370),(654,134155586650226),(655,134154512908402),(656,124258908258418),(659,129205167054999),(663,9150643533480057020530),(664,767597786022712925432796561439),(665,10551947470165694996502),(672,1017916332539568242),(675,2213820975621899239441),(677,391843957598208031),(679,12618117929805699014681),(683,432),(688,213857293451274),(689,644071375254192175),(690,216056316706826),(691,224852409729034),(692,14315123789751604543522),(693,2312442301262406305528384630046738),(694,1747451636638908488),(695,1837523629186318408),(696,15089887040847405711394),(697,3449143),(698,3481903),(699,3514655),(700,3547451),(701,66528238829624),(702,1117016964482875506),(703,1085494517682487497),(704,166029410197518),(706,58830449360938),(707,3547417),(708,14206428078128464511811598),(709,3383583),(711,86743637538542289527496718),(712,1013393482733314071),(713,136354475720761),(714,3547423),(715,252569993152190516990543462439),(716,32947139636544433371283490),(717,3187043),(718,1824007879146070043),(719,3187015),(720,119861197004915),(721,3186983),(722,116004315774998),(724,3186987),(726,594254743544151896826921091103),(727,247723820377620494),(728,481917598943272974),(729,255041945181199821217651351566),(730,3547439),(731,118761685909711),(732,3186995),(735,1013431426757615773),(736,1040432130981970062),(737,2810167),(738,3547447),(739,2629947),(740,32989308665882),(741,7707615265637448891231962543915036),(742,10551929453568162258970),(745,4464634540573118095392),(746,8670956121173276180594),(747,3547457),(748,416),(749,1612415116274950179),(750,3318099),(751,9150666051479267631279),(752,4021867635813772754988),(753,299613227610234533879222730786),(754,396364600662482975),(758,6751778579393078878234),(759,3514703),(762,1010262439420710375717817466898),(764,8302025743848468324497),(765,3449175),(766,3514711),(768,123709890822301),(769,3514715),(770,131953543487662),(771,10551947481160811274251),(772,100617260548239),(773,50180385232885341968731617219062284306),(774,1053945129088696474),(777,3449191),(778,3481959),(779,247724370401951767),(781,131945086525463),(782,3416427),(783,136901614207129),(784,3481963),(785,428),(786,1040450275608232111),(787,16174759994),(788,17594266632214),(789,96768433111086),(790,1053944578527313966),(791,3449203),(792,15100739608),(793,1040432681274695731),(794,4206118886174890352650),(796,3449209),(797,17780452830676257372643791779796344850),(798,120410483581133),(799,424),(801,66528171753532),(802,32989308600346),(803,15101018170),(804,136351858475181),(805,1504253408134668358),(806,3959832618),(807,517972787932479526),(808,4243215057748501389391),(809,1017933376915914866),(810,1040455772025577518),(811,8892389116448727572594),(812,8080516178031825715357),(816,824258247879999602),(817,113259361976353),(818,1058472919313989746),(819,2176927492972508094490),(822,1017933926738837618),(824,98967926169768),(826,2031736),(828,1277985),(833,13356171447),(843,63779392733266),(844,127005338476689),(845,72844680538322124993282214),(847,614090803631881119930512515220),(848,132506654728337),(853,1058472920455176306),(854,10469253151),(860,355810211233259546),(864,65894058065251029718655002),(872,1035907085977788447),(874,1441254139098431518),(876,1017928976990388338),(877,132503232192687),(878,9150639005139001606187),(880,8855491117547875131471),(882,1058466322848104590),(898,65889777844154731103141898),(899,8855473083362115518486),(900,360331405596942367),(901,1040455223410811022),(902,544998783407841367),(909,126037084249176273226006554),(911,1753174),(912,1414180314733232159),(916,127008090284239),(921,981902930159788147),(925,132505581248657),(928,282276625233717865230715060255),(930,8892389116448593272946),(932,72543592794994207480864790),(933,1017933926604423282),(934,1117016966630621298),(936,1116991675178483832),(942,842273746773524594),(944,8523328116583991533599),(945,413),(946,1058469622188793970),(947,1053962173465305230),(948,36573216047057574356574222),(949,517972787932512298),(950,255041945254986797511415685137),(951,12282306713),(952,1058459725644046478),(953,2941215),(954,102816283074587),(955,1008908577219534875),(956,1058473471284658290),(957,1058472920454709362),(958,8486484160886587252763),(959,26391433527334),(960,1080992561147732067),(961,8855477605104021061746),(962,463901001410535438),(963,66527433523256),(964,3088695),(965,355801964828868625),(966,409860004838113311),(967,517946946456313882),(968,1058466873409683663),(969,1117024661197520928),(970,990912328974811250),(971,1666395090622799925),(972,4239271222677328702707396220436494),(973,6714970653592272502815),(974,1040449725315268631),(975,1058448728514674830),(976,11142297321521979711530),(977,1040445322906222615),(978,14508844018487257410519054),(979,93696215596118192817561625),(980,8117553798412569755763),(981,2028456387322359838346022978994186),(982,127008090284185),(983,409860003831472142),(984,102816686727282),(985,129208120172658),(986,11142315338119512449038),(987,15033565217),(988,127558852591791),(989,1013423728900579470),(990,282280554095039643588122443794),(991,1396182408629731366),(992,175925820325936),(993,8634058129426230091926),(994,83015275634702),(995,846820508149126327687409426454),(996,8670983144970533838963),(997,3481935),(998,522468138336845856),(999,3416379),(1000,391843957598060575),(1001,1040449725382910154),(1002,1914056233065988110),(1003,4464630028177397710880),(1004,4243016880121228558358),(1005,14942074387581001416719),(1006,113811265994798),(1007,14351814606019314769930),(1008,8486484121853924925523),(1009,30789479956497),(1010,1040432131183337622),(1011,3416445),(1012,1121496924475826326),(1013,851283145722814619),(1014,1751932692922097691),(1015,1825612476385536330874805383479311),(1016,3416411),(1017,1085494517078286505),(1018,409860003831472150),(1019,1053905541636317214),(1020,1053968771675218019),(1021,1040432681274695830),(1022,66196252509633430609363084),(1023,837770147146154099),(1024,127558852731055),(1025,10551893420373096783894),(1026,17531416866987304116437002),(1027,72846304000435343800713352),(1028,8302021239699286474866),(1029,8855423561909029494898),(1032,1053962173465280654),(1033,1053962723422486682),(1034,65289669010057027776749704),(1035,102816753819802),(1036,1292580927314640918),(1037,12684034080),(1038,115456573587507),(1040,136347294523422),(1041,11142315338119445266446),(1042,1117021357562339383),(1043,1666398390298755122),(1044,1085490669526048784),(1045,1053944579131490446),(1046,136349642858551),(1048,13208332681418425950255),(1050,113259898847265),(1051,26599578134303431016497166),(1052,842269349196808334),(1053,96218677321870),(1054,11585073225236054728730),(1055,648584874647511056),(1056,129208187412594),(1057,213862125977699),(1058,1058466323049865370),(1059,2040032),(1060,131951059410991),(1061,131953073455153),(1064,972895730905194646),(1065,1013428127551529110),(1066,120411020517490),(1067,1058469622188712090),(1068,12617969311018801094687),(1070,968389380955103382),(1071,14430126247),(1072,1040455773166624934),(1073,16175022170),(1074,120410617782426),(1075,131949516464243),(1076,1013428127954157718),(1078,1099002566443196530),(1081,8338770595064497520754),(1082,8670816494190054449266),(1083,842273747041992818),(1085,981902930159517811),(1086,8523413677836462268531),(1087,1058466322915647686),(1088,6715263390866586460175),(1089,8634062632476034154611),(1090,247615514129579597174357114890),(1091,856725237389638826925274415130),(1094,247615514018881117783834509330),(1096,842273197286178931),(1097,1116992767172804638),(1098,175925618802717),(1099,8523382168583667310797),(1100,936845490254913676),(1101,1040449725517127830),(1102,119861331779699),(1104,102816619290738),(1105,1842027227269890082),(1106,1040432123062132782),(1108,6789122479188201341073),(1109,109413957820530),(1110,15571149026),(1111,127008761372847),(1113,14497276114),(1114,13960339658),(1117,2040048),(1118,70729097265501268822294642),(1119,837770147750133875),(1120,968391028141899890),(1121,118761685901495),(1122,100617193595030),(1123,8338910223695779127410),(1124,120410952818802),(1125,127008761307319),(1126,542279700448223087761007190156),(1127,136355079987377),(1128,65289927295978364233457804),(1129,1058466873409683661),(1130,8634062633025789968498),(1131,11437373169657520209951),(1135,8670983144970466771151),(1137,10551893412126692425745),(1138,1693419988063158328),(1140,247616118444883924500303011850),(1141,8670987648019868516461),(1142,14497276047),(1143,1116992773346951200),(1144,1080993118353457354),(1145,2028466291749552967052931537059858),(1146,3959816224),(1148,14430126223),(1149,517973337956999210),(1150,127008760971369),(1151,1085494518957662409),(1153,1117015867454496920),(1154,8892371075658583056529),(1155,1378133375638200343),(1156,1085496717980950733),(1157,7564079388915934544008),(1158,208914994790459),(1159,1630361895557636173),(1160,15100985398),(1161,13318999609771288756258),(1162,287),(1163,17044175241230),(1164,127008761258150),(1165,119311374639219),(1166,1490998),(1167,3758358557),(1169,487304289940056460222226387314046782455842),(1171,3758489632),(1172,8338941751643963318386),(1173,175934276067360),(1174,1441218405239021600),(1175,118761685852343),(1176,1013430326775996573),(1177,12618090908207934595091),(1178,1085496717980852429),(1179,8670987640872774353070),(1180,127008090284215),(1181,1013430876934242385),(1182,175925820325920),(1184,4026990640),(1185,65288746582760457151651976),(1186,130306826453197),(1187,11878760480),(1188,12618523262569463603279),(1189,53199119357155448965939336),(1191,13097638680886774136866),(1192,1044962122311327951),(1194,48384350765078),(1195,1040445877025063113),(1196,129207314809039),(1197,10551929453568162258958),(1198,1040432130981740587),(1200,70730683825120790760251596),(1201,1117015867454570701),(1202,1040455771086053551),(1204,1630397080533745738),(1205,17044108132366),(1206,127007486197935),(1207,127558852665527),(1210,114363102470286),(1211,12618090910408166268950),(1212,12618090910408166268998),(1213,1425454),(1214,101167352037427),(1216,1117024664621359281),(1218,8375664079363223412878),(1220,1013428126947156118),(1221,136351656902713),(1222,1058448728715903022),(1224,175929981050912),(1225,14315123789751940145186),(1228,14905419600110645796898),(1229,102816485294234),(1230,1666447868322136114),(1232,32342123373969347006685210),(1233,1711434386572542011),(1234,1058449279075868826),(1235,1040428282691272873),(1238,109413152407694),(1239,4464630028177330602016),(1240,8670987648019868377263),(1242,118211460325521),(1243,127008761233447),(1244,129204025663563),(1245,11031603344631304355874),(1247,63779392602162),(1249,118761685827751),(1250,1116994974383554617),(1251,11437499272096421175334),(1254,3652689537967054798858),(1255,15503999119),(1256,1666430276538884178),(1258,1080990368231252039),(1259,1035951071811723303),(1260,1040450824827379878),(1262,842273747780182166),(1263,113259361722383),(1264,8892389092256384262289),(1265,463901001343385614),(1266,355810211233259542),(1267,118209782366383),(1268,15033663549),(1269,131953878859803),(1270,1085496717980688557),(1271,1441237646423883806),(1273,11812593834),(1274,851283145185796126),(1275,1040445325658235025),(1277,102816753819818),(1278,101716571013289),(1279,127004733890631),(1281,837765749569536142),(1282,833266548525547670),(1283,7342531893376476957884493351698472),(1284,517964540790104090),(1289,8634112154473641828406),(1291,96768768680081),(1294,128654740144299),(1295,990912328639144093),(1296,13355929156955920621615),(1297,1974302),(1299,30),(1300,1058466322915647630),(1301,1013423729169260689),(1302,9150548930945954291766),(1303,1117024664621293736),(1304,1117015867252736089),(1306,12765664862997775466522),(1307,1085491219280551951),(1309,927841582420713487),(1310,127558852329623),(1311,13208386729564038815782),(1312,9150666051479267508390),(1314,123159127121935),(1316,13355924648408021327914),(1317,9150638968851158327395),(1320,124806650757288),(1323,1116992770998689846),(1325,990912328102273181),(1326,132503030800430),(1327,1085463728873414798),(1331,127558852731046),(1332,12349530255),(1334,120410617364555),(1335,1040432681274720431),(1337,93469629595694),(1338,136349642858526),(1340,8375664084311025746090),(1343,8486430115490425069607),(1344,1008926177123721291),(1345,1414190210337841178),(1346,123157383315624),(1347,1035926881885814886),(1348,9150620988537844391975),(1349,11437373169657520111647),(1352,62476170260689937373708558354300076066),(1353,747786514375157185341655736334),(1355,126454038577185),(1356,27506087995559712257204238),(1357,113811266068649),(1358,747805852612901954708832616486),(1359,7969745628951496261777),(1360,127008761307311),(1361,1040432681274704047),(1362,10551749296938616569873),(1364,127007553347729),(1366,9150666051479267631270),(1368,113811735838895),(1371,123709756661965),(1373,103367400792108542871592982),(1374,108816532174561988472799270),(1379,828762948696719399),(1381,123323642009937538569273382),(1382,59485386955573298366970991795922845730),(1388,1441218403963764753),(1389,32342566095827116572925966),(1390,1117024664487059631),(1392,11142045110595588571147),(1394,517946396499173398),(1396,74962256293718160435437736),(1397,7707602883516714553753683089489954),(1398,4243142982560129671199),(1401,1116992772810154000),(1403,47834259308566),(1404,311),(1405,391843406298734618),(1406,96216998486046),(1407,199018785882147),(1409,1441283832623333408),(1411,8043618185727237677083),(1412,359),(1414,2069053383902744706180982057000994),(1417,1117005969499996217),(1420,108203104088588605979025455),(1422,1080992565912002603),(1423,391843406298734606),(1426,2312442300355490579888528234397719),(1427,8670987648569691291822),(1429,74962256293718162583183510),(1430,66524480462880),(1432,100063678767134),(1436,203417369329699),(1438,1085468127255675049),(1441,2312442299146564760276648040136722),(1442,109412029908202684592807978),(1444,1085481321395208337),(1445,1085481322938507406),(1448,15033663521),(1450,1085463728604979342),(1451,1053956124741918895),(1452,132505044328593),(1454,12483526717),(1455,8670987648569557074094),(1456,32989040082969),(1458,122105197404644304371384354),(1459,65289853522512868277403784),(1461,8670960626971792859293),(1463,4026925088),(1464,104576031409769848825667615),(1465,4026990624),(1467,7018293144695921571928420030791706),(1470,463919145969901590),(1473,15033630753),(1474,8265069112385788436502),(1475,249),(1477,1116994972370288697),(1478,12214796342),(1481,981897980947316763),(1482,16174923854),(1483,129204428857517),(1487,136351656124446),(1488,136355549462585),(1489,1441218405171912736),(1490,96723216136065094663987232),(1491,131955220144143),(1492,12618036865563303231567),(1493,66498484090639526938230929),(1494,1843230),(1495,53199119357155449502834830),(1497,517963990832963606),(1498,43435675926542),(1499,12322906976431257542670),(1500,8634004010904221769771),(1501,62266394973562410019053594),(1502,481918149437284378),(1506,1116976276444995614),(1507,1085496716705767622),(1508,1837534625711849512),(1509,14905446625006609326090),(1510,85214298890254),(1512,1013424829015400495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563694,get4 s2563694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc04406c7650905 0x202c22b83f91252 0x912405c3b10e72 0x147437881f70c36) (w 0x15ec2b9852310da 0x9bc1fd848301aa 0x14ac15885e28c37 0x1e1c2bd8b730a5a)) (q (w 0xfec369877b0eaa 0x1d7c137819d0676 0x1034155868f0816 0x2d430d875e8677) (w 0x1034347840b1016 0x7440e6433b8676 0x1d7c024835712f6 0xbf400a86f10ab6))) (q (q (w 0x202c05a88ed1156 0x362295c33b07ee 0x3cc296c475071a 0x214c30086788bc7) (w 0xeb429585e301a6 0x1ce4405833b07e6 0x14ae236897a8677 0x98438385271021)) (q (w 0x4c00580b50d1e 0xcec041880b012e 0x2d61af82730de2 0x178e2bd881d09e9) (w 0xfae04183fb07d6 0x34c079852d0e71 0x2dca069c80b016a 0xeb406980eb0eea)))) (q (q (q (w 0x15dc069c1f71166 0x2e841f5862309ea 0x1bc419d80830ebe 0x34c27a43eb8d7e) (w 0x15dc35f833b0106 0x25c19d40d38c46 0x14b4130868e8a5b 0x1ce2069c6f101a6)) (q (w 0x34e1f580d30816 0x1a3c35f8ba712d5 0x34c0e3809912f6 0x26619d8083016a) (w 0x3e205ac121034d 0x51c3ff40d38242 0x59c10b825281f3 0xb22090ca2f023a))) (q (q (w 0x16d407681678512 0x188c2ab85770bae 0x85e2ae87b6834f 0x94e33485470d69) (w 0xa2604888190b99 0x1bbc37f8ba30eb5 0xcee5ae86428593 0x9221f5c0910de1)) (q (w 0xec421a440b8406 0x186e00c890a8a5b 0x2924268819502f5 0x2c2451f4195863e) (w 0x1bfe0c9855689a3 0x912383c16d0c89 0x1436131853d0a1a 0x1c0435f85ad0e59))))) (q (q (q (q (w 0x15a23bac0d90b5b 0x2dbc49382b104da 0x1dee3b185cf1322 0xcca405c04f16a9) (w 0x156c0d484c905b2 0x12ac2ae88c5035e 0x61c45081c9090a 0x2c00781411362)) (q (w 0x1dd4331433380aa 0x1dd42d687188eeb 0xccc2ae8a6904b2 0x342199c055009e) (w 0xa044fe816d0c9a 0x5460c1815081a3 0x544092876f01a1 0x3460fb82590282))) (q (q (w 0xc6c197827b0681 0x4940c181c90352 0x198c080876f0892 0x83406880f30206) (w 0x156c2ae8a6904ae 0x13c005803b0282 0x22fa068c33300aa 0x492068c0d10016)) (q (w 0x4ec59e869b0496 0x59435f413b8282 0x138414e84850162 0x49432c81a50202) (w 0x4ec1a188a113fa 0x724027800b0666 0x29a40a080d1030e 0x9540af812481a3)))) (q (q (q (w 0x5045018a05039a 0x504068879f04aa 0x23d42ad8b8a8277 0x2540e681d1124e) (w 0x504068879f0276 0x193412c897c82a3 0x173c07d867f0f82 0x29d436a41658ec6)) (q (w 0x156c3b185cf02ca 0x7440e7816d02a2 0x1e7c09d8095039a 0xeda068c14101a2) (w 0x42c0cd413b8136 0x172411e862882a3 0x60e2b0856882cb 0x1c6a0d4c4810db1))) (q (q (w 0x10ec504423d83ee 0xb5c2f883788497 0xb5e1748bb48503 0xcce34789d50a9d) (w 0x1fea1a0c5431301 0x171c4964227844e 0x159404943b7907a 0x150e30385330127)) (q (w 0x16b60a383010959 0x171e04b80190461 0x137a2f8cadd12f5 0x179a36ac70304ce) (w 0x25c45445e78aca 0x2045b383f28db3 0xee404e87288103 0x104404b8020813b)))))) (q (q (q (q (q (w 0xbd617a80da8043 0x16c639b85b10df1 0x43a38dc10f08ad 0x1dd622b83b1128a) (w 0x1d9408181090c59 0x232442a840d033a 0x19e450f852d10be 0x186c087462d8762)) (q (w 0x1e543168b830f6e 0x186e464885501e6 0x16fc1b584111705 0x104633c88550c36) (w 0x2e0c5a882dd06d5 0xbdc04b89888c37 0x186c22484c501fe 0x1fc08487fc8c37))) (q (q (w 0x1ac027860512f6 0xd4201855d00c6 0x103407f8103033a 0x18b6079861b08ea) (w 0x8d601a823508a1 0x1ffc48e82910da9 0x8d405880c3000a 0x7bc09281cf02da)) (q (w 0x1c0018899016a 0x40c01a862d0036 0x18c4201819d01fe 0x156c23a83fb081a) (w 0x186c20880f30aba 0x2a4c24289368523 0x23e43ff84ab0862 0x25ec007800d0076)))) (q (q (q (w 0x10442ab85b5012e 0x18c0e8804f0186 0x2d44087803500d6 0x1edc5c1801901e6) (w 0x13f44c044118522 0x23e4218835d0822 0x18c03584130c36 0x3cc5a8810f006a)) (q (w 0xa443db8b830032 0x69411081248823 0x104446680df00f6 0x3cc087803500d6) (w 0x1edc00c8b510c36 0x492110c2911706 0x1ac06f815f034a 0x49417b881481bf))) (q (q (w 0xce01a803301b6 0xcc208c8ed00c5 0x171c05480ad00fa 0x1edc04b80190442) (w 0x3cc1488b8316a2 0xa4607988d08443 0x1edc23a82dd0c01 0x1042148c0f30522)) (q (w 0x40c23a8601003a 0xa4607982911706 0xc642db850b061d 0x113c30082f7003a) (w 0x3cc5c1810308ea 0x35c010401d8442 0xca010c4750c02 0x171c05680a900fa))))) (q (q (q (q (w 0x25c01087b70032 0x760798291003a 0x40404b80190101 0x76079801d01fe) (w 0x74401d87850e69 0x863db804f12f6 0x7c436c822f01c1 0x7a40f5812500f6)) (q (w 0x640358413012e 0x2d44087803501e6 0xce00e840d0f6e 0x228412a80c901bd) (w 0x233c2558021123a 0x3c0068413012e 0xcc30282210b42 0x1ac02888f9014a))) (q (q (w 0x3cc00c8063009e 0x1edc5a8810f006a 0x1142010c01d081a 0x25ec302810900fe) (w 0x100c031806b009e 0x157408180350b7e 0x3cc5c1801d033a 0xd72019c02101fe)) (q (w 0x3243cf833909ee 0x2d40f78125046a 0x6c00380031132 0xd42ae89b50066) (w 0x40c201819d0b7e 0x740108b8301fe 0x1eda00dc0f30442 0x1400481031312)))) (q (q (q (w 0x2e0c434838c803b 0x24002801d0032 0xe5411240058036 0x2600d81030c62) (w 0x7340e7815f0ce1 0x25ec4ef80f4803b 0x23b41718015003a 0x8c405683771312)) (q (w 0x1f41c6818d0cc6 0x3cc20680970152 0x204004801b000a 0x3cc0048097081a) (w 0xe3c39c4009800a 0x6c07980a900fa 0x25c3db8b51000a 0x157a002c0091706))) (q (q (w 0x1edc203838f0826 0x6c0048b83000a 0x2601b83f0800b 0x11d4300885305de) (w 0x1cdc1538bbc8037 0xce292890c8043 0x190a01ac5710add 0xe2406c40638876)) (q (w 0x2e7a03dc47500d7 0xfe203fcaf301fa 0x2d5a052c3f7081e 0x8c1d940b580ae) (w 0xdfa064c00501e6 0xca206bcaa905fe 0xbb206fc0670bd2 0x18a2070c56d0b3e))))))) (q (q (q (q (q (q (w 0xbc2c240f58172 0x16744cc4109805a 0x73e0f0897a82bf 0x25ea0c0c18112f5) (w 0xa9c2f641e19072 0x7ae4bb872e83d3 0x25ea0f7c3bb12f5 0xb3438e41cb8396)) (q (w 0x7c6397875b0d86 0x15cc2fd850d07c5 0x1a42d342218c72 0x8be3bb8726844b) (w 0x7ae2fd822103d5 0x271a11ac87d15d1 0xa46257853f0f12 0xbde37782cd0dcd))) (q (q (w 0xfec071824b08e9 0x17f4079897915ee 0x1732125c39f0c46 0x188c2bb86e9045e) (w 0x17345bb430f8e3e 0x7600e87fa8633 0x24720efc1df172d 0x74c0f243398122)) (q (w 0xdfe4c8899286bb 0x2a2a1cacb1d0385 0x89c00e43b38586 0x3b4041803b0286) (w 0x7631185770c52 0x2e8c3744227845e 0x155c2eb86f90e7a 0x109a1fcc22707e3)))) (q (q (q (w 0xc74019870d1506 0xe7c05f8b710856 0x1c7c39386f90e7a 0x1f3c24c83f9000a) (w 0xce2ec87e70fe2 0xc764bd822f0d71 0x11ec38644038066 0x2dc419085670c22)) (q (w 0x1be439e839f0742 0x126420180050e3e 0x17f42bb85d90fe2 0x25ec02585810c46) (w 0x1c9c2ab85b50066 0x100e24083a28067 0x91a18ec3f90639 0x159415389410262))) (q (q (w 0x245c02386cd0b26 0x171405f891d0122 0x17643f883a10aae 0x1c7c31185fd0aee) (w 0xa9c3834131800a 0x79c09881430392 0x2fc10b84990366 0x1c840fb86528263)) (q (w 0x25ec4d087370902 0x2fc2ec87cf0262 0xc74002871f0df2 0x5f2019c7270066) (w 0x20c23041318dd6 0xce2ae803282fb 0x48c39082590c65 0x726299858d0f9e))))) (q (q (q (q (w 0xae218ec2a7076d 0x79c4828aa30d32 0xa9c0be81c88573 0xec3ce417d817e) (w 0xc6c41483708393 0xfc1dc871f146a 0x1ebc3f880830076 0xede05f85d90fea)) (q (w 0x2e4c00e86c112f5 0xedc37c43f98066 0x15741fc822712f6 0x1c745d186e2844f) (w 0x271426f43b78dea 0x7243d743f98e06 0x1ca41fd83f90fea 0x7242ae830e8393))) (q (q (w 0x89c2ab85d7076e 0xa945b241c98066 0x158403480a315b2 0x1e340be897a8147) (w 0x5f45898b7282fb 0x89e01986f5054e 0x226a187c17d0c4d 0xec54c8399012e)) (q (w 0x1f4c1b989030636 0xfe617d872912c2 0x262c44d80830245 0xdf420d810f075a) (w 0x1574394874507f2 0xc3c11381c90c4e 0x98c04881228393 0x1c7c2ae873d0dd2)))) (q (q (q (w 0x48e0e48627061e 0x218a0e4c7ed1325 0x49c14841238246 0x1ca4430895107f6) (w 0xa461c58aa8844f 0xcc5ca830f842e 0x844bd40338246 0x14e0f380528043)) (q (w 0x48e35c801d12f5 0x1c021bec0330e71 0x5f60be83f98066 0x2fc153878f1221) (w 0xcc1be817d0e02 0x1702203c0330e5a 0x26c1dc440f89ba 0xcc0be872c8773))) (q (q (w 0x1ca417d816282fb 0x15441a788ea82c7 0x1914320847702da 0xa9c1a7c7630e1a) (w 0x1cb43af88670dc2 0xcc38c870106a2 0x104620380050e3e 0xc940e08083158d)) (q (w 0x7dc537897b148a 0x96415f82c30b92 0xafe2ab85950b6a 0x382213c3770495) (w 0x2bdc5d9830307fa 0xcfc2ab8595064a 0xe7c31186030856 0x98c57240e19412)))))) (q (q (q (q (q (w 0x3644fb868e867f 0x3640cd868e8863 0x101c07d803301e6 0x1c7a203c37d0822) (w 0x1fd401d80910e16 0xe4c2ab44118f5e 0x1c641a881230727 0x12042ef444f8066)) (q (w 0xdf4208891088a3 0x1cb40be844f07f2 0x9f439c417d8066 0xec4ae864486fb) (w 0x2dc44bd83df054e 0x1c643ac831f1342 0x180c05f80050e3e 0x50c41543df8c46))) (q (q (w 0xfe41be83de8823 0x1cb40be84070066 0x1d24545437d8066 0x1c7c48e80911742) (w 0xf7e00285570b8a 0xdf6019817d06fa 0x5f407d80330861 0xcc0be83df06fa)) (q (w 0x5f60a187fe8067 0x73428286830f71 0x11a4165803b04b2 0x155c0a1817d0106) (w 0x69c0eb866882fb 0x1be40be897b13be 0x79c4958aa282fb 0x6dc32241cd8bae)))) (q (q (q (w 0x1fb41bf88f483cf 0xb2e02587130d92 0x14944c88aeb0c85 0x59c0ea81d3054e) (w 0x16d42eb82cb0b02 0xb2e3b186410aae 0x3b415381e711e9 0x1cf40e6897b0596)) (q (w 0x5f42ab85950df2 0x1f9c2e5417d8996 0x7362e883c30612 0x7320f3c2cb0d71) (w 0x1f5c2e987cd0166 0xa9c292831d1746 0x1cc439e86e90b26 0xcc210817d0df2))) (q (q (w 0x25ec207823482fb 0x157a0e6c03b0096 0x4cc570417d82fa 0xc7605881228597) (w 0x2dcc3f682691325 0xdf602586b9034e 0x25ea1bfc59316e5 0x5f4153837d0806)) (q (w 0x1cf439886cd0df2 0x10e20bec7110e72 0xcc433b85470162 0xf5434843df92f6) (w 0x27dc514836d1462 0xcc428383df0716 0x1c0c153842d0e3e 0xa9c03180c487ab))))) (q (q (q (q (w 0xe2c12940638df2 0x18c1e989590162 0x1be4153850712f6 0xcc19883d50afe) (w 0x1f62031c73902fa 0x164c216871f0122 0xcc0be86f90dd2 0x24411040c580c6)) (q (w 0xcc44b6852a8443 0xcc0be8063018a 0x12045508b2680c7 0x18e019817d00c6) (w 0x18c062c55d0ebd 0x10ec224833a82fb 0x94c18e843684a7 0x9bc4d742538dea))) (q (q (w 0x24e41fd840d0c62 0xcc031817d04a6 0xcbc0ce893882fb 0x5f6019806302fa) (w 0x48a18ec55d00c5 0x112438c81c50166 0x1ae438c433b8066 0x10dc05880d112f6)) (q (w 0xc743af82530676 0x1c02129c03300c6 0xddc0df433b863a 0x1a8c3478365020a) (w 0x2cc044884b0bde 0x27940d386230162 0x734068897b0d72 0xc740be871f00c6)))) (q (q (q (w 0xcec01982530636 0x2622068c31d0e32 0x2b9404185910602 0xcec031891104c6) (w 0x5f6068831d0ebe 0x13d406582030fdd 0x244193862908d2 0x1b1c37a86df138a)) (q (w 0x2440c541bf8842 0x2444048833e839b 0x1d7c0be871f037e 0x18c01980d1063a) (w 0x13ec08d818881a3 0xcbc0a386651482 0x46e22884810346 0x5f60688033063a))) (q (q (w 0x24420c4c3af0351 0x1574380875f0316 0x1204109871f0672 0x18c01980d102fa) (w 0x131420a895681a3 0x25642ae812082fb 0x51c4b78791006e 0x6ea090c33102fa)) (q (w 0x33448889c50122 0xe5c4bd803b0242 0xe1c4b6884b06ea 0xe041c482ff0162) (w 0x1c7c0be8959086e 0x18c068833102c6 0x10ec4d140638066 0xf8c1fe87aa819b)))))))) (q (q (q (q (q (q (q (w 0x2dc21a839915ee 0x15dc19280b10176 0x13ba068c6230bfa 0x137c162853b03fa) (w 0x38c15f828d1506 0x190c2a8834901a2 0x15e406682a70a4a 0x155c2e786370c82)) (q (w 0x126415c897b0ec6 0x1be45c1871f0066 0x1b3400287b70e7a 0x1ce403187110e62) (w 0x24742c98aec819b 0x1be438f80cd0243 0xdb2066c063000a 0x8a0b1c2f1070a))) (q (q (w 0x1ea4011c0370032 0xcc40b1836b0f22 0x140798033019a 0x18c3db8b511706) (w 0x2a14239894a806f 0x273c00c89051286 0xbe440340cd8902 0x3340c480db071e)) (q (w 0x6424086571212 0x2e0c07980330abe 0xdc03187b716a2 0x33604a80f8806f) (w 0xdc2ae80fb0d1d 0x197a066c0cd00c6 0x3e648e807f15ca 0x2b920bec647006d)))) (q (q (q (w 0x28f4054418b9316 0x1f434f8019153e 0x9ec23a8391071a 0x3e40be818b0892) (w 0x3cc066891d0122 0x7142ae80fd0e3e 0x18c00287c901ee 0x2a2a03ec0370066)) (q (w 0x2bdc2b982e3136e 0x2474240807f01aa 0xe64002871f0672 0xdc2ae811b0352) (w 0x2a603e803300c6 0x11d41f783bb16bd 0x46c0c480a9071a 0x714224855d01e6))) (q (q (w 0xcc03180f7006e 0x4ca01bc07d0902 0x1ed42c0814b044a 0x12c41180bb016e) (w 0x8ec24c81e70246 0x1912031c5570b6a 0xa9c47a89910392 0x1c4c364871702ee)) (q (w 0x18e3b185cf00c6 0x23944bd825912c9 0x22b4257873d00c6 0x1be424387630c6e) (w 0x2392031c3f1006e 0x208c161812711fa 0xae44bd804b0b62 0x16d43b18637090e))))) (q (q (q (q (w 0x48438f407d8aae 0x33600286f90153 0x1c44066807d0e71 0x1be439e87b70e6e) (w 0x18e01b80631706 0xdc03ec4871195 0xa940b9828a81f3 0x235c05d825f03fe)) (q (w 0x119c38f85cd12b6 0x8042bb85730af2 0x1bcc31180d50aae 0x1b5c381875b01f2) (w 0x3e601b84870e9e 0x1f6c30585a70265 0x18ea08dc1a716de 0x9b4134811b161a))) (q (q (w 0x1f4031411b82ee 0x98c1134121806e 0x48437c80a9123a 0x18c01b848701f2) (w 0x18c14887b68153 0x25ea031c7390152 0xdf445240a98d42 0x173c15388f5127a)) (q (w 0x1b3439887110ec6 0x110a07cc6f90e7a 0x15f42a98477121e 0x87c2bd83fd07fe) (w 0x5d40fb85970432 0xb0416181d503a6 0x25ec52285b11046 0x1c7c11d84990d42)))) (q (q (q (w 0x16d43b186410e62 0x1042090c0050aae 0x48439c404f809e 0x1cdc07b85d90c3a) (w 0x108407c86f90f6e 0x1cf40198063006e 0x486116871e81f3 0x14720bac0f907e1)) (q (w 0x13b429184d308ee 0x5ba0b9c1730552 0x5cc0ee85690fda 0x3f415387c10296) (w 0x19042e787310d9a 0x7dc2ec861d0ec6 0x2a2c04884f503f2 0x1c7c37c80d50ae6))) (q (q (w 0x1cdc2c9891d000a 0xdc07c81750297 0x5dc0f240f980c6 0xa9c47a897b03a6) (w 0x1cdc11d855716ae 0x3e439886f9006e 0x5be07c801f00c6 0x98c44d80830bc5)) (q (w 0x1ca448e83b107f6 0x5cc0e6871e82e7 0x5bc07c86f90dd2 0x52c01980630e7a) (w 0x18e031803702de 0x16040e440f98aba 0x24f20a5c0ed02ce 0x2dc3a387590236)))))) (q (q (q (q (q (w 0x1c045d380ed0b02 0x3e411a897b0ebe 0x155c2e785770b6a 0x8ec24c87630c46) (w 0x130a08dc037090e 0x59e22284470812 0x112438c89eb0245 0xec3e287e482df)) (q (w 0x2c421a882b0a32 0x760a1801d0bbe 0x1d1c58e82a703c9 0x1c045d381a703a6) (w 0x15740b7801d12f6 0x8ec03180370aae 0x199a08dc0330236 0xe54072804b1772))) (q (q (w 0x5be2ab85b50e02 0x342027c04f01b1 0xa9c14784eb01c6 0x1d1c3ac8b1d1442) (w 0x444002871f0e32 0x155c2bc875f02de 0x25ec38085d90c3a 0x19e4224855d009e)) (q (w 0xdc08d80630066 0x34423b8aac81a3 0x13c4bd816f024e 0xdc031811b0aba) (w 0x34601b807d009f 0x188c2bb89eb01d9 0x131417883730076 0x13c0318449082a)))) (q (q (q (w 0xd72088c0f90066 0x1d1c58e88f5054e 0x744bd85570e02 0x34401b81110476) (w 0x10c200ec0f90066 0x13c00e855d01f6 0x3e41c9401d80c6 0x11bc3ca404f803a)) (q (w 0x1c02068c72902ce 0x24448e8ba115ca 0x7448e80050e3e 0x3e6031804f0aba) (w 0x12ac28f84db0991 0x179442c82e30732 0xe3412783fb061a 0x7dc545812701b2))) (q (q (w 0x35427a85fd0ae6 0x2e8404884650c46 0x3e433c84490aba 0x3cc002871f123a) (w 0x740198063009e 0x157403d4037806e 0x18c07986790892 0xce0198037009e)) (q (w 0x132428f811d079d 0x1d8442c84ab0732 0x7dc545812713b2 0x35427a85fd0ae6) (w 0xcc1fd80910c46 0x3e42ae8ba1006e 0x13c002871f123a 0x1c9a00ec063003a))))) (q (q (q (q (w 0x9b4151403389ce 0x23d44c885530aa2 0x1cf429282a7127a 0x173c32086f90d9a) (w 0xd201bc4cb0ec6 0xaa40a7890f077e 0x2dcc3218991093e 0x18dc32086130c3a)) (q (w 0xa9c47a86970b9e 0x14943b180d50bb2 0x1b34398873d0e6a 0xdc3fc87370df2) (w 0x166201ac55d003a 0x2dcc134814f0da6 0x15440cc86430692 0x149415387630c82))) (q (q (w 0x105a01bc8f50ebe 0x11e434b849f077e 0xd240cc80370eaa 0x184c0a782690aa2) (w 0x2dcc32186370c82 0x14943b180d511ea 0xd43af8701054e 0xefc2e54035803a)) (q (w 0x2fc05982870c86 0x13e09687be806f 0xdea031c55d0e69 0x1ee2c986e90122) (w 0x3e616b80e90751 0x482088c09b0459 0x28a08dc0830122 0x159c2fb403d807a)))) (q (q (q (w 0x15741a840a3874e 0x1be2096c22f0243 0x4b40f481678c8e 0x1914136813082df) (w 0xa9c47a893d1746 0x132c35c804702ce 0x3b43b185cf1322 0x188c2bb8675025a)) (q (w 0x112c37c413182de 0x230406d832d06e2 0xbbc36f80870cfe 0x24a0bac083014a) (w 0x9bc36280710052 0x24f45d185c90c8a 0x4c41db8175054e 0x4b431480ed0076))) (q (q (w 0x1d8c31185cf0aee 0x19d401a83d902de 0x4b61588b6e8127 0x18d2098cab112f5) (w 0x27142e688d7017a 0x5d601a86f70dbe 0x1724322808f1685 0x9b458386eb0c52)) (q (w 0xa9c47a893d1746 0x15cc4c8816f02ea 0x188c06a85cf0aee 0x19d4049871f0ec6) (w 0x10f40514093806a 0xc7c22f85010856 0x15dc0768603008e 0x15ac12240a38c46))))))) (q (q (q (q (q (q (w 0x13c2b4417784ca 0x2e40bb87df0c6a 0x112c00d404f817a 0x19fc37c840d020e) (w 0x28c0418087076e 0x2d74158804f0c52 0x1b7c4e28991125a 0x1b1c38186fd0dee)) (q (w 0xb2406a85730df6 0x24c00e87630b9e 0x6e01a83d902de 0x41e58380bf1749) (w 0xa402685430dcd 0x2ef40b2811500e2 0x18a42e4864501da 0x262c04f810703b6))) (q (q (w 0xf6400d82a7127a 0x173c16486230aee 0x6e0b780930ec6 0xa6381899102e9) (w 0xa408385cd1239 0x15dc2b9801b0e3e 0x1d8c31180d50b9e 0x26643bd401b82de)) (q (w 0x264402287db0ac2 0x37a014c7630b9e 0x118c1b4833d005e 0x27e05881108127) (w 0x2d44bd86dd06b9 0xc6c07c871d0662 0x1a9439e8449086e 0x10843a786d70eae)))) (q (q (q (w 0x23d438f80b10476 0xa9c059809f0aae 0x644398811881bf 0x1a42dd82070c9a) (w 0x23d40a785db0002 0x2dcc13480d50c26 0x3e611d8711054e 0x1cc421d87ed0445)) (q (w 0x3e419884370d9a 0x2dc05d80b1054e 0x41e3b186410b9e 0x1cc401e80290099) (w 0x1d8c2e784690d9a 0x52c05a897a807b 0xd7c01e80e90e62 0x2dc05d810701f2))) (q (q (w 0x15dc3b185cf0e3e 0x9a42ab85b50c46 0xa9c04f8b7301be 0x123c2468550807b) (w 0x10841d48754809b 0x2d606a86130bb6 0x8342b4818f0249 0x95412887ed026a)) (q (w 0x25ec2ae80b50106 0x23d40a785db06fa 0x9a412c80d50c26 0x1d8c320804d16e6) (w 0x157438c40b5854e 0x154c1a48442816f 0xc0c1fe85370aa2 0x1d341cc8af707c6))))) (q (q (q (q (w 0xec37284830e96 0x188c2fe842108d2 0x2ee3b18641009a 0x2ec074814b0261) (w 0xf402680b5016e 0x15dc2da80df04d2 0x2dcc0e885cf0c82 0x23d43b186230aae)) (q (w 0x2c4059809f0e3e 0xa9c00d8035003a 0x2034336403d82ce 0x27e3e7828d03ee) (w 0x3ac12c808310b9 0x27c2e8858d127a 0x27e1d882a70e7a 0x2ce0c8804d0f79))) (q (q (w 0x53c320826900e2 0x2dcc31485c90c8a 0x8ec04f88f50ec6 0x86c059409f854e) (w 0x19140a78641011e 0x1d8c5b986290b92 0xf404f871f11ea 0x7411d8167054e)) (q (w 0x1fba01ec01b006a 0x32c27a846900ea 0x20c36f86c708b6 0x175418386470dea) (w 0x8b429688650906 0x108400e83b10426 0xf44e280350036 0x9942b5409f8162)))) (q (q (q (w 0x13d42b982b100ea 0x244059c0d516e6 0x1bec01a809f0e3e 0x7437e87030d8e) (w 0x27e01e89c50dbe 0x103437c40b58c52 0x20c04384570cfe 0x1b7c00d8035016a)) (q (w 0x2bec38f40b5807a 0xf436f809f016a 0x2c404b822c813f 0xa9c5b9891d02ca) (w 0x2e842ae807a816b 0x2dcc4c580b50e3e 0x6c01e809f054e 0x15409d401b806a))) (q (q (w 0x43c42880da806b 0xba41d084b0807b 0x17f42f785770ca2 0x1c4203dc6230c06) (w 0x1cd4066807b003e 0x1cc4366873d003a 0x1c9c00d80050e3e 0x1d5c55d872e813f)) (q (w 0x1bdc15385ca816b 0xffc1fe877d1576 0x38c5c987c7016a 0x1d8c32080f70e3e) (w 0x18bc0aa86230bfa 0x1e6205bc00501aa 0x194412583c301ce 0xba45048abb0742)))))) (q (q (q (q (q (w 0x1b5c3ab872f0e3a 0x180c2fe85770e3e 0x35431781550c46 0x14941a740bb800a) (w 0x1f845b88753054e 0x180c38f86fd0e56 0x2dc05d80050c46 0x33600e801b013e)) (q (w 0x176c066807b08b1 0x18bc0aa86130e3e 0x2dc05d800501aa 0x2de00e801b013e) (w 0x2de05b8b950e31 0x22d2066c121013d 0x28d418d855d00d6 0x188c30180050e3e))) (q (q (w 0x6c05b80cd08b2 0x26e42aa406b813e 0xffc442409f8852 0xb5c073804716fa) (w 0x2de002871f0856 0x108c5d483ff1119 0xe8421f843d016e 0x188c30185770bfa)) (q (w 0xca066c0050e3e 0x19140b680cd013e 0x1cc43668727054e 0x188c30187630c82) (w 0x192c05b40338e22 0x1c7c174845f063e 0x2a0c2f040b7800a 0x148c23b8551093e)))) (q (q (q (w 0x18dc1cc851f0a42 0x155c2bc80d50c26 0x27c21e843f0996 0x188c301864502da) (w 0x22d204fc7630c82 0x180c04f842b0636 0x2d24010409f8c46 0x19140fb816d013e)) (q (w 0x1c9c1c582a70e42 0xcc2ab85790f6e 0x1ac39c87350e7a 0x6c11786f9003a) (w 0x742ae87548067 0xca06fc033013f 0x2fc0b340c5818a 0xa9c11e8720817f))) (q (q (w 0x1c043698747019a 0x155c2bc85d90e32 0x37c06280bf0aba 0x1ae00d806b0066) (w 0x3cc08f819b01b1 0x157403580050e3e 0x6c31185770066 0xa02019c03308b2)) (q (w 0xb5c1ff83fd067a 0x1438f8b7d08c6 0xda035c6230bde 0x1fe434b8511093e) (w 0x190431b852512b2 0x35431786130ec6 0x1ac38887b70716 0x1cd439880e301ca))))) (q (q (q (q (w 0x120c28d403781fa 0x2d6406d40bf908a 0x2fa062c7b7075e 0x1d8c32085530a46) (w 0x31421a843b054e 0x1edc1c5863d006e 0x39403587110162 0x1cd439e873101c6)) (q (w 0xb4201bc73901fa 0x2df41f3804707fe 0x1cda035c2e901e2 0xb5c18d84cd09ca) (w 0xd24274806b01ce 0x121429286430aa2 0x1d8c32080050e3e 0x1cd431185fd0aee))) (q (q (w 0x159c2fa406b82da 0x3c41f3804700f2 0xb9a05fc5fd0aee 0x17cc1948379099e) (w 0xcf401885670bd6 0x39c047846305ae 0x1c7c174806b017e 0x188c2f780fd000a)) (q (w 0x1b3439a80d50c26 0xa9c32285c90e62 0x28a452f80208063 0x1edc02887b70716) (w 0x5b401887110e72 0x1cf401b82a70c8a 0x6c01984210df2 0x8604f801d803a)))) (q (q (q (w 0xf8c1c683fb049d 0x38c21a8399075e 0x1438f80f30162 0xd8c21940318892) (w 0xf9c1fd8399049e 0x252201bc44907ca 0xc6c127843307f6 0x39c23182d706ee)) (q (w 0x1c7c07982e9006e 0x188c2fe85ef000a 0x157401087190892 0x6c00e80f7038a) (w 0x9ec34740218066 0x3641c4824f0c7a 0x740e2855d0042 0x6c07d80f701e6))) (q (q (w 0x16040c9401b8066 0x51c533401d8b6a 0xce423801a8043 0xfcc1fb83ab05e9) (w 0x1ca42028492806f 0x49c18b406b8932 0x27e0878036811f 0x2b205fc96307dd)) (q (w 0x1c00680ab03ea 0xdd2055c4ad0022 0xf041d240c5935a 0x1daa066c5150a22) (w 0x179c17540df8636 0x18d2078c091011a 0x4bc12482470436 0x1a45e54027804e))))))))) (q (q (q (q (q (q (q (q (w 0x278c3c2802d0322 0xf207cc08d01d2 0x36c177810f0012 0x3ac01380ee8013) (w 0x1c6a013c5950b8a 0xd4c3ca403d89e2 0x1612077c8970656 0x18bc28a839914da)) (q (w 0x1e9c34740fd81aa 0x4460c3897a820f 0x25ea08fc14112f5 0x5144bd405580aa) (w 0x4c63dc897a8243 0x25ea09ac14312f5 0x20ec4bd414183c6 0x5163f9897a8287))) (q (q (w 0x25ea0a5c98512f5 0x27cc4bd414f934e 0x59e4d8897a82cb 0x25ea0b7c79f12f5) (w 0x28ac4bd417593ce 0x61e52f897a82fb 0x25ea0c4ca7912f5 0x11544bd418b967a)) (q (w 0x6660d9860c831f 0x25ea0d1c8af12f5 0x20044bd41a78c4a 0x6ee4d2897a8353) (w 0x28720dfc1c712f5 0x1fac4bd41c78366 0x736537897a8393 0x25ea0edc69b12f5)))) (q (q (q (w 0x2bf44bd41dd9536 0x6ce0d988bc83c7 0x25ea0f2c6db12f5 0x13844bd41e7942e) (w 0x7d6114897a83d3 0x25ea0fcc3a312f5 0xd344bd41fd8a4e 0x4de09b897a83ff)) (q (w 0x25ea100caa112f5 0x4e44bd42078a0e 0x836405897a8273 0x25ea062c0c512f5) (w 0xd44bd41df83be 0x14e029897a806b 0x23a109c0050e3d 0x6c35a408f85c6))) (q (q (w 0x41c2e183328437 0x230400441078eaa 0x6c5d6821a8013 0x86e0938a728037) (w 0x87e24784890a21 0x6c2ad80330d7d 0xcc2ac801a8067 0xce0ad81248037)) (q (w 0x56e05682310c92 0x2bda10dc21b0491 0x1e043aa422385c6 0x23e047854e844b) (w 0x1e82113c913096d 0x248a114c17103a6 0x173c1638927055a 0x8be06a86130ec6))))) (q (q (q (q (w 0x2c92118c25f1599 0x90c12382ad03aa 0x1d8c2e782c7124e 0x22a11ac5570b8a) (w 0x155c2e28267011e 0x12d2045c6230bfa 0xb64035408f9146 0xe041b9406b85c2)) (q (w 0xa0c00d423d83da 0xcc402a80c484a7 0x7a2062c01b0222 0x6a132c01b090a) (w 0x37c21c42679122 0x83c00d40df8eaa 0x9a615a801a841f 0x6a0c2c1850035))) (q (q (w 0x30c00d41118222 0x9b614b801a8187 0x6a137c2990035 0xa6c00d4281853a) (w 0xa1e14f801a8507 0x8220bfc25302fd 0x94c102420984a6 0x846108801a840b)) (q (w 0x6a0c0c1810035 0xadc00d428b8526 0xa3e14a801a851b 0x6a149c75d0035) (w 0x52c00d42958f62 0x5ee129817a8297 0x241a0b3c1670035 0x5bc00d429784a6)))) (q (q (q (w 0x7860f0801a82df 0x6a14cca1f0035 0x27ec00d429b902e 0xa7e20e801a853b) (w 0x2a72151c86d0035 0x21cc00d42a584a6 0xaa643a801a854f 0x6a15ac5410035)) (q (w 0x94c38241898312 0x30612980c0856f 0x6a15cc9e10035 0x8cc00d42bf93ea) (w 0x63e0c7801a8467 0x6a0ccc1990035 0x21dc00d42c194b6 0x6ee0dd801a858f))) (q (q (w 0x6a164c98d0035 0x6fc00d42d18cb2 0xb661ac801a837f 0x6a139c2730035) (w 0x76c00d41c98392 0x67e0cf801a83b7 0x6a170c9ed0035 0x22ac00d42e793ba)) (q (w 0x6ce0d9801a85d7 0x6a0d0c1a10035 0x94c40241af835e 0x7a60f4801a85df) (w 0x6a0fac1f50035 0x15c00d42f1918e 0x7f60fe801a80af 0x6a0ffc1ff0035)))))) (q (q (q (q (q (w 0x266c00d4137826e 0x8ae115801a85eb 0x6a17cc9310035 0xef400d430d96d6) (w 0x186030801a862f 0x1d020e5c1cb0035 0x34c00d431d84a6 0x6e04c801a81a7)) (q (w 0x2ca04cc2530329 0x94c0bb40b384a6 0x3e612980f882ef 0x15aa027c253009d) (w 0x94c013419584a6 0x8d61298234804f 0x14520a1c1430249 0x23403880731426))) (q (q (w 0xbd40f0814284a7 0x173404880b28287 0x1d1c3aa875f1742 0x155c2ca86f10da6) (w 0x19b413688d48167 0x79e0a081e683c3 0x50a193c9d515ed 0x98c27a432980aa)) (q (w 0xd601a8056865b 0x165401d80ed0d7d 0x29740ee432f8aae 0x284c52b850e83bb) (w 0xa0c150837e8667 0x30c4f4837e8673 0x3f219cc3390677 0x1d5a07ec7370ff2)))) (q (q (q (w 0x5b407e433d9496 0xce413681f70222 0x1c443b6866881fb 0x1c7c37486b50e6a) (w 0x77440981e10732 0xa2c07e818f03ce 0x444241833904da 0x251c0e440fd8e72)) (q (w 0x72613782870542 0x77607e833b04cd 0x72410781e502c9 0x3f639c80fd03ba) (w 0x61e3db82af030d 0x16920e4c7390222 0x14c388881305d2 0x1cd406181e30122))) (q (q (w 0x24740e48b510f6e 0x211c39c80fd0426 0x7f408f824c81fb 0xa7c13782bb053a) (w 0x62c1688165039e 0xd407e418b8222 0x7dc41386748393 0x156406a862f02ea)) (q (w 0x220c0c588130732 0xa9c2be41dd8316 0x120c0ee85590422 0x3f439c81c90316) (w 0x47c16982568317 0x3f40c5816504da 0x1ad413b869c81fb 0x62c06180fd03a2))))) (q (q (q (q (w 0x47e00a881081fb 0x217a0c5c0550fba 0x72600a89c3113a 0xa020eec92d0de1) (w 0x173438f41e18542 0x93635f86f10036 0x47e26c8055023d 0x1d543968b450e31)) (q (w 0xec0e48a7284ef 0x165418c80ed0e3e 0x72631186030aae 0x1cb214ec3570d51) (w 0xfac23442a7873e 0x9de13b87588577 0xb6218cc48502cd 0x15642c985570bae))) (q (q (w 0x1ce408881870e72 0xd5c0e8818a830f 0xce60fb828285b3 0x156437482d90e79) (w 0x1edc39c818701fa 0x28a029c73900a6 0x5dc04882ad009e 0x181c0cb817b168a)) (q (w 0x16542e2862106ae 0x155c31f85930a02 0x1cdc39e837f1502 0x1cc436687270e22) (w 0x3f437486b50e6a 0x1ce42ac818700a6 0x1cc405b873c809f 0x185407285db0ab2)))) (q (q (q (w 0x18fc16b85ef0c06 0x1c440f1831f0c46 0x1cdc39a87270f6e 0x61c029804f0426) (w 0xd4027c0fd0e72 0x3f42428167006b 0xb1c03080c680a7 0x13c07e811100a6)) (q (w 0x1404303809880a7 0x2a04388807b0426 0x1c9c39b873d0ff2 0x1ad439a87310d9a) (w 0x155c31f85950c42 0xd607e8053006a 0xd4108817505e1 0x13c07e80530906))) (q (q (w 0xd42ac81be806b 0xa340924035809e 0x105421a404f84d2 0x14e17e8373015e) (w 0x157402980df0eb1 0x31402a826702da 0x27441414053806a 0x173c3af81dd0542)) (q (w 0x157406a862f0ec6 0x99c08888130732 0x36a029c03500a6 0x10d204cc18d12ea) (w 0x26205bc445075e 0xd405b8ab700aa 0xd41d888088133 0x7a428c82f8818b))))))) (q (q (q (q (q (q (w 0x3431581a503ea 0x4440e582c90376 0x17f41f0400d806a 0x147207ec62307f6) (w 0x2cc35f4175846e 0x14c062871f0aba 0xd5c4884053806a 0x9940c581d10ebe)) (q (w 0xd42ae803500a6 0x18840b68276818b 0x1aca0bbc2650c7e 0x1aec35e86af168a) (w 0x3142ae817682f7 0x772029c03500a6 0x173c062c13703c2 0xd42ae80530ec6))) (q (q (w 0x5de15d871e80a7 0x5d20c3c29d0d85 0x14c00d41758516 0x65c059871e832f) (w 0xd42ae86bf00a6 0xbf405783f480a7 0x17342c8871f081a 0x188c2bb86290106)) (q (w 0x15437886bf015f 0x2ce02980b1006a 0xec38f82fd1021 0x15dc05880ed0b9a) (w 0x1afc08886f10c46 0xd42ae80530166 0x6408580808167 0x20c2c8840d0ce6)))) (q (q (q (w 0x188c2bb862911c6 0x1c6435f85cd0e3e 0x6631185770de2 0x2c401a80c30aba) (w 0x9da040c0b300a6 0x2042ae863f0c42 0xd40b681110166 0xec05786f08103)) (q (w 0x1afc311857701da 0x14c05880350aba 0x2c400c8034815f 0x157402980c3015e) (w 0x545394019806a 0x9942ae832f1022 0x20402980b1006a 0xc640e440af8032))) (q (q (w 0x2bc04080530162 0xd42ae86bf0032 0x77c0a081248033 0xc003816e8103) (w 0x1b0c59889ee815f 0x18a404889108167 0x2cc448f86928217 0x42c38f416f8d86)) (q (w 0xd42ae824c8217 0x2c431185770032 0x30c33c401980a6 0x64132800d00a7) (w 0x7dc196891c801b 0x65c04886be832f 0xd40ff82c90aba 0x65e00c891d0426))))) (q (q (q (q (w 0x1eec238815b0205 0x1364057801506e6 0x3cc01a81fd00aa 0x40a00ac1110032) (w 0x62452880a70282 0x3cc13480cf051a 0x2040f280d8814f 0x594053826f041e)) (q (w 0x59c33c81fd015e 0x341328197002a 0x37a006c0190222 0x5b41334015800a) (w 0x562ae8759002a 0xf9c17180551021 0x188c048839f0bfa 0x247410986bf0e5a))) (q (q (w 0x3400a80818aba 0x192053c0350032 0x10bc2fc406588ba 0x3fc080827b02fa) (w 0x20401a8ab70186 0xd400c800d014e 0x146c1eb874c8103 0x180408180c901ba)) (q (w 0x1d9c0b081410026 0x1540c581251022 0x19e4329820f0516 0x3cc19480990302) (w 0x640068483000a 0x47a02ac081006a 0x19e4061865304da 0x64002808100aa)))) (q (q (q (w 0xd202ac00d0906 0x560068019002a 0x15743ac81d90e31 0x64109803502f6) (w 0x3402a863f0c42 0x7dc0324081802a 0x2040b68137050e 0x6448e8213002a)) (q (w 0x35431785570b8a 0x3dc0f14015801a 0x19606181c50202 0x221c1538091064d) (w 0x54058855d00ca 0x84c01a86230c06 0x3402a8019123a 0xd2c07e8474802b))) (q (q (w 0xbe41608399066a 0x84c07980350892 0x6400680550cf2 0x6040f3812480ab) (w 0x194131813680cb 0x7dc10788d700fe 0x155c2e286bf0ca6 0x1401a855d00aa)) (q (w 0x120c00c891d0426 0x86a02ac015001a 0xec32981f704da 0x171435f8091122e) (w 0x19e42ae80c30aae 0x120c00a80550162 0x14109891d001a 0xd42ad80350032)))))) (q (q (q (q (q (w 0x3601a855d037e 0x1c9c374839f05e5 0x7bc00640158e3e 0xa843c94019890e) (w 0x19406c40358506 0xa0c01a867904d2 0x14c43744035850e 0x66088801880ab)) (q (w 0x1e0c180815905a5 0x1bc42c983cc8103 0x26638f86bf0aae 0x235c38c878b15e5) (w 0x5dc2e2804101d2 0x26435f810b0aae 0x1fc2a540418e3e 0x1c7c020891d0d7e))) (q (q (w 0x63c2f880650102 0x341458019041e 0x99c020c03503ee 0x175c02080c48103) (w 0x3c0ac40998aae 0x19e41468125029e 0x83c14081430132 0x3401a80410102)) (q (w 0x121c100800c806b 0xbdc37140418222 0x1b9c20c86948103 0x26635486ef0dc6) (w 0x3401a848703f1 0x2a43db40a78222 0x29c13340a98aba 0xd4103800c814f)))) (q (q (q (w 0x14141118130815f 0x2443b4803b0296 0xa84449855d0dd2 0x512062c71f0506) (w 0x1cf2064c139001e 0xe641d78175018a 0x342ae881311aa 0xa0c08880af006a)) (q (w 0x32409240c5814e 0x264596873c819f 0x26413480ce8133 0x157414182a1018a) (w 0x6040888035001a 0x3240c74099815e 0x192057c00d0516 0x26433c87b704d2))) (q (q (w 0x29c2ae80af0506 0x4843154065806a 0xd403282f503ca 0x68c0064035801a) (w 0x5ba032c111090e 0x804106871f1776 0x3406181210346 0x44424380350162)) (q (w 0x2bec04040998032 0x19438f855d0d6a 0xd405880990082 0x6405480190222) (w 0x17c40064019801a 0x19600682070083 0x20c076803b002d 0x1afc31186290aee))))) (q (q (q (q (w 0x4840d4830102d2 0x5e00680350162 0x5c35f810b0abd 0x52a00bc0350162) (w 0x7e446481a90a0a 0x1c7c5dd86b48103 0x2c4090820d0102 0x5c2ae8065006a)) (q (w 0x1e1a040c00d0032 0x23e428b823904b2 0x52c1fd83d10cea 0x12bc25c8505034e) (w 0x7e406481a9024a 0xd4136828f0302 0x3400c80170aba 0x2060408035018e))) (q (q (w 0x4841068bbb144d 0x5c03280350162 0x196040871f001a 0x20652484770ca5) (w 0x91416282ad0411 0x292400088250b76 0x11c39683a109aa 0x52c23b81d10e32)) (q (w 0x15dc002816d0ca6 0x175c31186030bfa 0x18fc31085570b8a 0x84c04889170076) (w 0x1afc058811104da 0xd4029891d0082 0x1eda000c01900ca 0x484000855d041a)))) (q (q (q (w 0x4c2000c00d00ca 0x29cc00780198a0a 0x9fc1a080ac806b 0x40c1a181590956) (w 0xabc005800f0006 0x3cc0b2812114e6 0xe000800d002e 0x34090803502c9)) (q (w 0x6fc000c0010006 0x195400981ae8007 0x4440c084870952 0x2e0068001026a) (w 0x73c0e6818906dd 0x4d4005862b03b6 0x2e00680010006 0xa4c175801905a5))) (q (q (w 0x409a80030016 0x156445d8001801a 0x2e8454540018002 0x2474001c6bf0566) (w 0x15cc14282130017 0x3b2006c00101aa 0xa92007c46901f2 0x167408c40139376)) (q (w 0x96c12140178e56 0xac4152401983f6 0x1f6c2d5899916de 0x23c418d850100ce) (w 0x11416f87710e5a 0x132c007803b174e 0x1afc36980590ce6 0xd631f85750e8e)))))))) (q (q (q (q (q (q (w 0x1d641148231045d 0x156c39b4041844a 0x3645d800c808f 0x188c2bb8581001d) (w 0xa2007c63f0aea 0x128c252848b022e 0x20c04680a505c6 0xec097863f0c2a)) (q (w 0x132c0078263048e 0x406a8573025e 0x264c3ef824680a7 0x1c4c364801906ae) (w 0x12c06a85731626 0x98c5454065808a 0x15cc03280530e3e 0x132c007812f01aa))) (q (q (w 0x266409640538002 0x140425287db139a 0xdc41b9831b05c6 0x524372838b0e5e) (w 0x1d4438e86770032 0xfc029874f0dae 0x3c01d804b008a 0xb842658001025e)) (q (w 0x18fc30a800d090a 0x23a029c0d50ae6 0x52454840678612 0x2a1c2928263125a) (w 0x14c367873f0eae 0xb843b185cf0c6e 0x14f2029c485001a 0x18dc496853b00ce)))) (q (q (q (w 0x1efa033c2630b9e 0x35415085730672 0x1b0c598812f16e6 0x14e00080530d76) (w 0x1b9c02f88451625 0x12742ce802f0a76 0x1bac362812b0936 0xb40bf402f8de6)) (q (w 0x14441cc802f0386 0x16a42dc8205137e 0x1bc0e989991326 0x132c23480ed003a) (w 0x15dc2ab86eb0d8a 0x1d8c31b86230bde 0x354317863f0aea 0xdc418d8500803b))) (q (q (w 0xa4372838b0dce 0x264400e803b1476 0x1d8c02c85cf0cba 0x1bb435486f314ae) (w 0x402986c50dd6 0x974121401d801a 0x122c08c402f83f6 0x11e458c80690966)) (q (w 0x3c129817902e2 0x15d4234858113c6 0xbc317863f0c2a 0x14e06a8573025e) (w 0x54c0bc85671595 0x11a43c289e304a6 0x4bc25080d50c5e 0x14ea04cc63f0c2a))))) (q (q (q (q (w 0x98c01480a58916 0x18bc3b1863704a6 0x454029852501aa 0x15cc13182470486) (w 0x1c72029c12f01aa 0xb8c01d804b1696 0x16441880990cee 0x1d3c36b833d0eb6)) (q (w 0x14e31f861500a6 0x14941ab81d500cd 0x14c367873f0eae 0x60a04cc0010ec6) (w 0x23ec2c284ed0056 0xbc101805b13c6 0x1fdc09784b30a22 0x1aec41086c30d7a))) (q (q (w 0x185404c86a70d6e 0x35431785730c7e 0xd24474402b8002 0xbbc10e86430aa2) (w 0x15dc076810900f2 0x18bc28886410c46 0x18fc30a849f01aa 0x1ba2017c7630c6e)) (q (w 0x7401580798aba 0x28dc414401d801a 0xec000809986e6 0x54c0b88226814f) (w 0x2f22054c78513c6 0x70418281530ace 0x72057c64f09a2 0x1e1200ec00d0ab2)))) (q (q (q (w 0xb8c00a40c58586 0xe2c2ae86e506e6 0x31401d804b172a 0x15cc1238005042e) (w 0x4bc109809101aa 0x3400e891d0002 0x2af2063c00d00c6 0x209423c826302ae)) (q (w 0x3143ed86190ab2 0x91c12481150406 0x84c48e8091025e 0x3542b9863f0c2a) (w 0x3406380630002 0x360068a23003a 0xd200ec16d05e9 0x1d543118577025e))) (q (q (w 0x40068219090a 0xc1407840358de2 0x1b4c3a38040818b 0x86409782850a6a) (w 0x1d5431f86150aea 0x3400080350de2 0x106097877e806b 0x5a063c7d50c7d)) (q (w 0xac438a80eb0dca 0x15dc09486170076 0x1dfc0638b6f0f36 0x3410c80010c46) (w 0x5e35d873f0d9e 0x234120859d0199 0x6e4234895b01da 0x18bc31185770bba)))))) (q (q (q (q (w 0x1f7c20540c981aa 0x3240e180450fb6 0x18fc06a85750ae6 0x26644c9859b08f6) (w 0x3410c8001002e 0x1aec39f86cf0996 0xd200bc00d003a 0x1d3c00940c98ab2)) (q (w 0x2dbc1ab825f0562 0x4bc0208113124e 0x4265863f0aea 0x336046840a8027) (w 0xb8c05380650e39 0x74c06689cd094a 0xfc064801303aa 0x864007804b008a))) (q (q (w 0x4bc2658035001a 0x3542b9863f0c2a 0x102009c001002e 0x9a419c401d803a) (w 0x32436180b30f7e 0x173c097800d0026 0x5c06a85730ec6 0xaa009c91d0002)) (q (w 0x5e00980350ab2 0x5e40b882530255 0x15d406381c108d2 0xae06a862f0c7e) (w 0xdc418d896905e9 0xec51d88810716 0x1bbc354863f0c42 0x2bc0e9812a8083)))) (q (q (w 0x1bac36282190a6a 0xccc52b802e8167 0x94c08480b30de6 0x10423480ed0056) (w 0x15d431185770432 0x1b1406a862f0c7e 0x284c35486ed0dd6 0xd400980170dde)) (w 0x9c00d0002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46),(1,767597786613224960802565840943),(2,1761313),(4,7933032308978427805810),(5,93700901686184687597969455),(6,1035927981934198899),(7,32040334496790677473714190),(9,1035927980189048864),(10,67707889642705754681557023),(12,1396179110094872614),(13,16107888754),(14,6678414965654012952623),(15,123159195344929),(16,127558852731063),(17,7859263348731836309649),(19,1072090532207275337998464704534),(20,299611714386699475165250732047),(23,11053899732084137392468698867753224788430960189454),(24,6937141223661031260738377006440475),(25,101716906573991),(27,8523382169133892862102),(28,68009715026031669142495374),(30,596758131408097923638817374322),(33,79170139185167),(35,16712024170),(36,74962256289203565623631904),(38,25502195772),(39,12684951709),(41,337600155725597331029268999393697398521887),(42,93700901614100698905329695),(43,14362992823),(44,3689560502618242146321),(45,32342455257719094366240786),(46,118211594543287),(47,12322780866295170981919),(48,100616723734642),(49,16175120486),(50,337594339298160581452152630247813785313295),(51,8356652373256607631698277924356128),(52,222653386473482),(53,1121523315238363278),(54,3568508561317665567574710873074544053856681994),(60,16174727222),(61,2454456319384417372527687511588895),(62,1053969320290738291),(63,1116992772810154017),(64,7342772083063132023010849930731562),(66,130872971697813208642543630),(69,8522940745993075220505),(71,31738066351074601834184738),(73,454634856566628982002629350540937854599182),(76,72845418475618718229594127),(78,1040449725315358862),(79,8523382168583398432918),(80,66528171884636),(81,2312459641490933091725371234312218),(82,1693419988130242616),(83,1085481322937450511),(84,163353316676402139969540152076684100911118),(85,5050891987919362433336825118695577),(87,411081039993172492321773273191351207444490),(90,6937198172229634782358807857717270),(91,1013430326977052786),(93,41210733380680143680404701278867021850),(95,74962071826276326110314610),(96,3320567071050024763402),(97,14698127515),(98,259990984923097718137762799626),(99,26391433527310),(104,8523409192380924551282),(105,1058445979601313907),(106,420),(107,8634116677870652891278),(108,16107307041),(109,14228750536),(112,20106906165921267037176037952750567446),(118,1288047087694594062),(119,8523382168583600185458),(122,409845160357314579),(129,10201727009),(131,594280739692353545167113216047),(132,58830448975883),(134,131951059394575),(135,119311441690777),(141,8080367521303252688919),(145,8523219964218478682138),(146,12081004712),(149,255045873156951779398740230154),(153,1324114369164148775),(157,118211393020046),(159,127008761233577),(166,113812742193227),(168,123708950913169),(170,1666451723256750181),(173,614083548195174838264646516872),(175,247615512838154373681889140763),(177,1040445326933696657),(181,8265123247396108304406),(185,69823546725036851175825522),(191,1342130966025822218),(194,15772000427),(195,1116992766367498270),(198,123709286916303),(201,1072086298937728802744458010638),(202,282280554353289553171869614098),(204,128654807089199),(205,1013423726350508177),(206,123709622509772),(207,100615649935474),(208,100616924930162),(213,1630361895557537869),(214,195611453197918226425913270294),(216,136901479940249),(217,8633923003842873409583),(222,96722773211589328304013344),(226,1277980),(227,128654740119599),(245,1042420474522404676952757035030),(246,9150666051479267770566),(248,74962034874231481420374103),(249,127243907139973097386860582),(258,1378131176279400466),(261,136349643374625),(263,12148170866),(264,12282388594),(265,704545),(266,100067639189619),(267,16174415905),(271,203417369485362),(272,127243907144467899847467039),(274,1080992568865349731),(277,66497856874319423049252979),(278,986406526230118514),(281,136354609946738),(282,2312442299751138332531257260654624),(286,614090803558139193378997846158),(293,557135886064202096774431907871),(295,8302021240248908120221),(297,916146359717950851494646571027),(308,12685058205),(309,25841274978329),(310,12013887643),(313,12281856078),(317,123709622419609),(318,1058472921126355058),(321,12617924762),(323,11946770586),(324,26297162157928485549760538),(328,132506654990481),(329,100616455241842),(330,12349530226),(331,168229104672791),(332,120960977617053),(333,12416622746),(334,819721655856398366),(335,100617327837352),(337,134155586691186),(340,1058449278807416946),(341,16107372577),(345,1080990366620311591),(346,124257230577778),(347,8043185755498802724874),(348,1085496714423672977),(351,103915124400158),(352,120960977551517),(357,6126015639875505131857889691025419),(358,4243233072146943696927),(359,98410049232918),(360,986388935117963421),(363,463918595677175822),(366,14430052505),(367,1080993118353580239),(368,132506923581613),(371,100617461899414),(374,1468229558850879559),(375,1992482575181083197450),(380,123709756686493),(387,120410953392282),(390,1058466873409642653),(391,132506654990369),(392,1058466323519627468),(394,5030631863352923613366808732680307),(395,93697433009155169958764575),(398,34457595844717575797997599),(400,12765556771658379026443),(402,10551893420373029634070),(411,14832836817),(414,9150639029324633497699),(419,9150666051479267631254),(426,8302025743848803926161),(427,66524144861216),(429,117659959230487),(434,1504246261309063182),(435,55497297290311987246705503494408912910),(436,1504245711217672206),(437,121510733349021),(454,123709286916241),(461,481935193746874447),(462,1013430327111262322),(464,856757880895007686586643243027),(466,12470404365078758055954),(470,118211795902578),(471,120410819158130),(472,120410953375858),(473,93694961001327506592374815),(474,117661972979827),(476,1040449725315604622),(483,986403230916870298),(484,1103511116020621519),(489,986399382491603098),(497,1540279456911474710),(499,1540278906820018198),(500,16644972664),(502,986402131404865678),(503,1058472920589369458),(512,544983388365463574),(525,132505379938511),(530,1558296054712647754),(531,557107777653434323411017146399),(533,1558295504352788506),(534,8892389116448727556303),(540,986405979695562867),(544,50583642456090),(553,1117005965138223182),(563,127008761372879),(564,17594266599438),(565,14508844000472858901004302),(566,74962256185607570994757663),(573,194620672491619),(574,194621209362531),(575,194621209395299),(576,129208120270962),(577,15705358563),(578,15436898419),(579,15705333875),(584,2066251526631850164238),(586,3221487645),(587,136355885252788),(601,13208413748962376736809),(606,1121523315976560841),(608,19109721492803252088469610600157429778),(611,1117020816129196200),(623,66528171720760),(632,1085496717511073962),(634,30790016974870),(636,23878056036510077672480790),(655,134154512908402),(663,9150643533480057020530),(683,432),(688,213857293451274),(689,644071375254192175),(697,3449143),(698,3481903),(699,3514655),(701,66528238829624),(704,166029410197518),(707,3547417),(708,14206428078128464511811598),(709,3383583),(711,86743637538542289527496718),(712,1013393482733314071),(713,136354475720761),(714,3547423),(716,32947139636544433371283490),(718,1824007879146070043),(721,3186983),(724,3186987),(726,127008761372855),(727,247723820377620494),(729,255041945181199821217651351566),(730,3547439),(732,3186995),(738,3547447),(741,7707615265637448891231962543915036),(742,10551929453568162258970),(747,3547457),(748,416),(750,3318099),(755,179772432990218),(759,3514703),(765,3449175),(766,3514711),(769,3514715),(771,10551947481160811274251),(772,100617260548239),(778,3481959),(779,247724370401951767),(782,3416427),(783,136901614207129),(784,3481963),(785,428),(788,17594266632214),(791,3449203),(799,424),(807,517972787932479526),(808,4243215057748501389391),(809,1017933376915914866),(816,824258247879999602),(817,113259361976353),(818,1058472919313989746),(828,1277985),(843,63779392733266),(853,1058472920455176306),(854,10469253151),(860,355810211233259546),(872,1035907085977788447),(882,1058466322848104590),(895,30224916589484681816432654),(900,360331405596942367),(911,1753174),(916,127008090284239),(921,981902930159788147),(925,132505581248657),(933,1017933926604423282),(945,413),(951,12282306713),(953,2941215),(954,8744743097464490475634),(956,1058473471284658290),(962,463901001410535438),(963,66527433523256),(971,1666395090622799925),(973,6714970653592272502815),(977,1040445322906222615),(978,14508844018487257410519054),(979,93696215596118192817561625),(981,2028456387322359838346022978994186),(982,127008090284185),(985,129208120172658),(987,15033565217),(991,1396182408629731366),(993,8634058129426230091926),(997,3481935),(1000,391843957598060575),(1007,14351814606019314769930),(1008,8486484121853924925523),(1009,30789479956497),(1012,1121496924475826326),(1016,3416411),(1019,1053905541636317214),(1025,10551893420373096783894),(1033,1053962723422486682),(1037,12684034080),(1043,1666398390298755122),(1046,136349642858551),(1048,13208332681418425950255),(1050,113259898847265),(1051,26599578134303431016497166),(1055,648584874647511056),(1056,129208187412594),(1057,213862125977699),(1059,2040032),(1060,131951059410991),(1067,1058469622188712090),(1068,12617969311018801094687),(1073,16175022170),(1074,120410617782426),(1075,131949516464243),(1085,981902930159517811),(1087,1058466322915647686),(1089,8634062632476034154611),(1097,1116992767172804638),(1098,175925618802717),(1101,1040449725517127830),(1113,14497276114),(1114,13960339658),(1117,2040048),(1120,968391028141899890),(1121,118761685901495),(1129,1058466873409683661),(1135,8670983144970466771151),(1138,1693419988063158328),(1143,1116992773346951200),(1145,2028466291749552967052931537059858),(1151,1085494518957662409),(1154,8892371075658583056529),(1156,1085496717980950733),(1160,15100985398),(1162,287),(1163,17044175241230),(1164,127008761258150),(1165,119311374639219),(1166,1490998),(1171,3758489632),(1174,1441218405239021600),(1175,118761685852343),(1177,12618090908207934595091),(1178,1085496717980852429),(1180,127008090284215),(1181,1013430876934242385),(1184,4026990640),(1191,13097638680886774136866),(1194,48384350765078),(1196,129207314809039),(1197,10551929453568162258958),(1207,127558852665527),(1221,136351656902713),(1224,175929981050912),(1225,14315123789751940145186),(1228,14905419600110645796898),(1230,1666447868322136114),(1232,32342123373969347006685210),(1247,63779392602162),(1255,15503999119),(1258,1080990368231252039),(1259,1035951071811723303),(1263,113259361722383),(1265,463901001343385614),(1266,355810211233259542),(1279,127004733890631),(1283,7342531893376476957884493351698472),(1297,1974302),(1299,30),(1300,1058466322915647630),(1302,9150548930945954291766),(1304,1117015867252736089),(1314,123159127121935),(1320,124806650757288),(1332,12349530255),(1338,136349642858526),(1343,8486430115490425069607),(1344,1008926177123721291),(1348,9150620988537844391975),(1349,11437373169657520111647),(1355,126454038577185),(1362,10551749296938616569873),(1364,127007553347729),(1373,103367400792108542871592982),(1389,32342566095827116572925966),(1403,47834259308566),(1404,311),(1407,199018785882147),(1409,1441283832623333408),(1417,1117005969499996217),(1420,108203104088588605979025455),(1423,391843406298734606),(1429,74962256293718162583183510),(1436,203417369329699),(1448,15033663521),(1452,132505044328593),(1456,32989040082969),(1465,4026990624),(1473,15033630753),(1474,8265069112385788436502),(1475,249),(1478,12214796342),(1482,16174923854),(1487,136351656124446),(1488,136355549462585),(1491,131955220144143),(1493,66498484090639526938230929),(1494,1843230),(1495,53199119357155449502834830),(1497,517963990832963606),(1499,12322906976431257542670),(1506,1116976276444995614),(1507,1085496716705767622),(1510,85214298890254),(1512,1013424829015400495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2474000801d00c5 0x15cc1d9400d801a 0x18c09780d5002f 0x4c48e82130002) (w 0xa006c00d1446 0x84c06a88bb0ae6 0x40068013123a 0xa22009cbcd0007)) (q (w 0x1cec38f401d8fc2 0x28a41b982e3003a 0xec01f866f0716 0x435c87150026) (w 0x19a009c0030162 0xa433b401d8a4a 0xae01f865b0cd6 0x1b2401485590e39))) (q (q (w 0x15742c940358e26 0x12243ef8993124e 0xdcc1718831022e 0x156400c802b0716) (w 0x3c022803b025e 0x15cc31f86150996 0x4314808d01aa 0x3c314808d006a)) (q (w 0x2c400086b90026 0x1e451184cb0006 0x20c16f887a8027 0x15dc2e6871f0c52) (w 0x3b45d380b10c46 0x15dc00180b1090a 0x1afc00080130c46 0x4e00986f10026)))) (q (q (q (w 0x89441880c50941 0x4bc31f86150da6 0x1d5439d866e8033 0x455286b90e2a) (w 0xae05886230aee 0x1c7c015855900a5 0x2c431185770b9a 0x6400180010026)) (q (w 0x1734022871f0056 0x2c435c862901da 0x4c31185770006 0x80c02d40198002) (w 0x2a429284b30a22 0x354317879713c6 0x2c64097864f060a 0x1ad2015c63f0c2a))) (q (q (w 0x1a9c0154035870e 0xd41b9402b8d6e 0x6dc2ac8186806b 0xd4357836109ae) (w 0x1fdc310802b0076 0x1af432782e30c7e 0x6435f86bb025e 0x2e3200cc0010026)) (q (w 0x94c37586c50052 0x64354862901da 0x155c06a85950c5e 0x400180130162) (w 0x18a42e687a28027 0xd5a00cc5570b2a 0x12c38e80650372 0xd60dc82468057))))) (q (q (q (q (w 0x1c7a020c6170381 0x171401a4053963e 0x20b42ab88ef00cb 0x2a64f2800080f3) (w 0x21c34784130f59 0x11ec3cb40b388d2 0x3162ce860f1332 0x2ce58f80b30e3d)) (q (w 0x1b4c3a3801d0ebd 0x1c643b1879b03aa 0x126400080b30193 0x1452059c6bf0026) (w 0x5b41cc81c30482 0x2424278886508ee 0x35431785570b6a 0x20b426f8690819b))) (q (q (w 0x33401b809f07f6 0x1cba01bc0830002 0x72062c74f018a 0x2961318525014a) (w 0xdc0ea8637018a 0x3b402085810162 0x21c2bb85b50c5e 0x188c2ab876301aa)) (q (w 0x132c24c800108d2 0x7201bc55900a6 0xdc009401d83aa 0x156405940378166) (w 0x1a9c00e818680a7 0x7636187630d6e 0x1264000803700a6 0x15645d340378026)))) (q (q (q (w 0xac029c001006e 0x7201bc0370002 0x1264000803700a6 0x96c44a40378026) (w 0x1f7c06080539326 0xb8c02f8323063e 0x1d64347841307ee 0x20c2c080410e8e)) (q (w 0x175c2f78087011a 0x15dc4ad871f01da 0x155c2da84690c46 0x2e9c38c8001006e) (w 0x126406440b38002 0x2ce00980b30002 0x1a94082836b1755 0x175c5b988950542))) (q (q (w 0x16c0e140c58aae 0x32612d823f00b7 0x167439780c5013d 0x3245b982ad1332) (w 0x1d6c3a786910cee 0x21c04680830b02 0x188c2bb80ed0162 0x11a402081d503ae)) (q (w 0x29400085570b6a 0x18dc24c804103aa 0x42c084690ec6 0x23fc2ac85570b6a) (w 0x188c2bb895b0e3e 0x2cc2ac802b090e 0xae01b80010026 0x156400e40378d7e)))))) (q (q (q (q (q (w 0x4c24c8037003b 0x1e2015c02b0002 0xac000806b013a 0x11b201bc03b0026) (w 0x10601580011176 0x3d41768b390bcd 0x54393830307b6 0x1c7c06a862f02d6)) (q (w 0x1c7c216887a802b 0x10423480830122 0x1252035c0130056 0x1b2c15b856100a6) (w 0x1c7c49983e7073e 0x1b9401b82e302aa 0x18bc05880e9014e 0x35400c85fd0bae))) (q (q (w 0xac02086230aae 0xfc022803b0026 0x19da01bc00100d6 0x80c01440538522) (w 0x2bfc029873100aa 0x2c41f6831b0e6e 0x176400c85c50c3a 0x11a401f803b0aae)) (q (w 0x121c233871f0122 0x662ae85590002 0x1c7c048835f0029 0x11a400c855d008a) (w 0x1c7c04880410932 0xac01b848708ce 0x1afc00ac0010026 0x12640008015003a)))) (q (q (q (w 0x82009c91d0026 0x51c04d8939062a 0x155c04289e4802b 0x156c00a40198096) (w 0x13741688b02802b 0x1a3c21c825904ea 0x2240588255068e 0x11a409185d70106)) (q (w 0x2e9c38c8557028e 0x156c00080150e3e 0x49200ec0130e72 0xa1c14d813d030a) (w 0x1ce2010c25104ae 0x57a00ac013002a 0x1d7c396802b9322 0x1b4c2eb80190246))) (q (q (w 0x55438c80378aae 0x7400a80d50c5e 0x4c00087390ab6 0x24bc06d40158d7e) (w 0x2c442b8307033a 0x188c2bb8ba701da 0x7600080130e72 0x1cb4076802b0dfd)) (q (w 0x743a38ba70ebe 0x155c2bb85d70da6 0x439c855b0c46 0x1ec4ea8092803b) (w 0x1d1c3af87230eaa 0x12c4f286b900de 0x1b4c38c86230bde 0x132c000801d1176))))) (q (q (q (q (w 0xda00ac6bf002a 0x81441383991026 0x1bc4c889930b72 0x1ae42eb862f0162) (w 0x155c06a86ff08d2 0x411d855b0ebe 0x7638c86d30e8e 0x219c017c02f0d2d)) (q (w 0x8943aa855b0ebe 0x1b4c5d38759003a 0x4c11d87390e8e 0x5635f80150002) (w 0x4cc02d401d8ab2 0xde0ea89930b46 0x14944c988430a21 0x7dc10f873d1322))) (q (q (w 0x20c05885810042 0x642eb85b50c5e 0x155c06a89e50d72 0x106265804b0932) (w 0x264c03485a30595 0x16e2c081d51332 0x16b2020c0410001 0x7c2035c041090e)) (q (w 0x1e605887251106 0x264439880370e6d 0x160400c806b00f2 0x1ae42eb85b500de) (w 0x8ec020855713ca 0x12c0098499003a 0x5fc0e140418002 0x16e037805a80d7)))) (q (q (q (w 0x10600a855d0081 0x155c2da8581006d 0x1d441340378096 0x18a4234802900ee) (w 0x26fa03bc0d50c5e 0x2e52038c07100e6 0x16a020c0150082 0x1cfc3ab81931322)) (q (w 0x16e2da85810bae 0x1ce03782e90125 0xb541df85990141 0x16e41028827074a) (w 0x7544cc89930bba 0x16d42c0819303a6 0x6203cc5d71322 0x122c026853b057a))) (q (q (w 0x17bc11d807300f2 0x1d8c32086370c46 0x12c2c080d50c5e 0x1ae403785570b6a) (w 0x1aa00cc52513ca 0x74c4c9812b0b52 0x1362da85810326 0x181c02682ef043d)) (q (w 0x16c1f489910032 0x279435c858100de 0x188c2bb823b0096 0x18bc2ab85b50bae) (w 0x66265800101aa 0x14441ee849b0a71 0x1e40e18205104e 0x264c05e802d0b72))))))) (q (q (q (q (q (q (w 0x15dc0768193009a 0x1d8c31b85b50c46 0x175c4c880d50c5e 0xb603b80710aae) (w 0x114c03b80710052 0x1c5438986c90e3a 0x411d84cb0032 0x144414b8b728033)) (q (w 0x1a429482ad0b7a 0x4240e980af0256 0x1d6c3ab833d0326 0x160406a862f0e9e) (w 0x1bc2ab85b50096 0x64a026c9e50d72 0x160439f8753006e 0x1bc2ab85b50096))) (q (q (w 0xba01bc9e50d72 0x16d42c0802d08f2 0xbba016c5250aae 0x12243a1821f0212) (w 0x1344c88037005a 0x279435c858100de 0x155c2da85d70096 0xa2017c0d50c5e)) (q (w 0x114c016807700e2 0x1c5438986c90e3a 0x740208019005e 0x54009823b0002) (w 0x6451180148033 0x11dc0fb899c802b 0x15c59580211136 0x18bc04180ed0162)))) (q (q (q (w 0x188c06a84690aee 0x6600a8013170e 0x6401d83b900ad 0x5403e80150026) (w 0xb7c39940198026 0x1a5a00ec48500ae 0xe643af822510ce 0x6400e805700ba)) (q (w 0x665c38013002a 0x15c399850310fd 0x4c03e82ff12de 0x1cca00ec0150032) (w 0x24d402b88c30622 0x4c00a801d090a 0x20fc19e40218032 0x96428a85130fc6))) (q (q (w 0xe643048a6903ee 0x1cec02e809b0276 0x35431780190002 0x4c00a8b87003a) (w 0x5400980570042 0x4c51186bf0027 0x1c3c070871c8027 0x137409f8124802b)) (q (w 0x9a41718215050e 0xb041158af701a6 0x157c17c84490732 0x24407981c50186) (w 0x3dc45d8213123a 0x10ec49d40198026 0xc0c260842506ca 0x1cb41cf83a115ee))))) (q (q (q (q (w 0x17bc2bb80f30096 0x1b4c31186030bfa 0x7ac1fd80010e8e 0x1c64109809101aa) (w 0x22ec00c801d8abe 0x6624c8013123a 0x140e280c31105 0x8600980f70032)) (q (w 0x156c38882cd0e4d 0x740098213008e 0x4c48e80190042 0x23c2e540198932) (w 0x2a2c1fe83ff0252 0x1cf42c9822111ca 0x3dc24c87310ab2 0x84c48e80910b5e))) (q (q (w 0x19042ae8b950096 0x1d8c06a85c50c6e 0x6400984210aae 0xd14212401d8002) (w 0x863d588f306ce 0x156401083fd07d1 0x2e405e8af702aa 0x2ecc2f786030c5e)) (q (w 0x188c06a8917073e 0x12c2d7801d10c6 0x140008019172a 0x4c109891d0122) (w 0x7606181c48033 0x29fc545855b1625 0x245c2e2804b148a 0x84c48e80910aae)))) (q (q (q (w 0xc05880010026 0x11dc0f640198032 0x198c22983910a1e 0xb602583648053) (w 0xfec12783770052 0x3cc57b83e305c6 0xb0418d82f90732 0x188c2fe85ef0892)) (q (w 0xa610980d50c5e 0xd941bb891b08e9 0x1c6418d800501e6 0x188c2f7802901ce) (w 0x156c17c84490582 0x4c07b8739038a 0x1ab400940298002 0x13041e18424805f))) (q (q (w 0x2ecc57b83030042 0xe7c31186030bde 0xb9421383668043 0x10ac22084c1087a) (w 0xe84190802101c6 0x15dc24c872d073e 0x188c30185fd0bde 0x35431781550da6)) (q (w 0xa439c80050426 0x5201bc7190026 0xdc02580e701ca 0x35431781551176) (w 0x84c00280010052 0x220a00ac4990026 0xb44141829f030a 0x2e0c0618905009e)))))) (q (q (q (q (q (w 0xa6002855d16a2 0x20c15c82e70249 0x241416680210e6e 0xc8424c8b511706) (w 0x2e542bb83a1073e 0x188c2fe860310c6 0x84c06a862f02aa 0x157400282170052)) (q (w 0x12c2ab85b50b02 0x4c0008015172a 0xc6c21c40158032 0x1c44061804b05ae) (w 0x84c002873516a2 0x1dbc01688348043 0x93c06e8377009e 0xed418d83c50796))) (q (q (w 0x30c17c84490872 0x8431185ef005e 0x64009800501e6 0x2b2010c001002a) (w 0xfec13c81b1000e 0x2aec328873d0106 0x1c445c1872700f6 0x188c2fe80f30e6a)) (q (w 0x84c06a862f02aa 0x38c05d4007800a 0x84c31185fd016a 0xa403d87548053) (w 0x18bc0aa855b0e5a 0x1b4c003800501aa 0x6400a80210426 0x1a014c7190026)))) (q (q (q (w 0x16d41bb85810496 0x8443185570e12 0x18c5ca82e90096 0x400c80150052) (w 0xf4a003c0130426 0xa6200ac0c302c6 0x3cc1b580db0046 0x665c18b510f6e)) (q (w 0x121c00c84bd0abd 0x1c00a83310656 0x860098b510f6e 0x30c010801f0005) (w 0x86003801316a2 0xed416d82ff03d9 0x11241608331090e 0x14017855b05f2))) (q (q (w 0x8601080070026 0xbc06180570005 0x1c00980050042 0x152425f8a508007) (w 0x7dc141861f04d2 0x11dc28785150a46 0x2ac2a284a68043 0x18bc07980d30042)) (q (w 0xe7c57b82e301aa 0xec0a640218426 0x188c30189170856 0xa602880d68047) (w 0xb8c01180b10042 0x24442c8af707f6 0x2d443db8007123a 0x17f4393839f1706))))) (q (q (q (q (w 0xc00982130c46 0x157c0098007003e 0x31c5e8836c8043 0x7dc143816d09ba) (w 0x35431784770a2a 0xbe4e7823c805b 0x394017802d090d 0x2bdc17180230162)) (q (w 0x244000872d073e 0x156c0018213123a 0xe0108013000e 0x4c0028057000d) (w 0xb8c01140038006 0x1714005402195ee 0x84c00080030aae 0xe39c80130ab6))) (q (q (w 0x1c001800500ad 0xc3c00340038026 0x82005c0130006 0x2c40618863073e) (w 0x84c48e800d0122 0x4c0058b51000e 0x4c003801f0006 0x1afc001c0030aba)) (q (w 0xe00186b4800f 0xe001855d000d 0x3b404180b1033d 0xc13980011006) (w 0xc13980010096 0x1b8a005c915000f 0x2102006c68104c2 0xb8429781250976)))) (q (q (q (w 0x1b434040138902 0x16542c387130d92 0x17fc022804b0bae 0x4c1cc83e3106e) (w 0x211c4c58a310e72 0x1c7c51380011706 0x4e00187b306b6 0x7e51380a90e31)) (q (w 0xc343a583ef06a9 0x19e408180c30892 0xc13e848101e6 0x842ae801e8043) (w 0xc3d9835b0026 0x86001801a8027 0x8e33d82610d51 0xb637489d70359))) (q (q (w 0x4043800f0d15 0x4016804b0dd2 0x9c2ab400f8996 0x1b8c38a8087005f) (w 0x4001800f0d02 0x15644c5400f8d6a 0x4c5c18021001e 0xb418e86e2801f)) (q (w 0xb635a80010006 0xb400680a90045 0x2e0c007871f06b6 0x1574159400f8026) (w 0x2442016c911035a 0x401680378b22 0x1c542c8802e805b 0x4001802d0dc6)))))))) (q (q (q (q (q (q (q (w 0x8d2016c013001e 0x4bc493804183a6 0x1a9c35b86a90d76 0x4c0008003005a) (w 0x3401b80a8805b 0xb4011800f005a 0x82c2ae81068047 0x8c109891d0ab6)) (q (w 0x3e0008013001e 0x1ad2009c0030529 0x3c5c180238016 0xde0058bac805b) (w 0x1574155800f005a 0x3418e400f805a 0x2006c0a90dc6 0x1a1a016c7110f36))) (q (q (w 0x44f286e9010e 0x8d40dc8468808f 0x1b2434086e3010e 0x15644c580470e26) (w 0xc01681d30036 0x32016cb830002 0x1c7c1ad80010006 0xb65c1802d001b)) (q (w 0x11e5b082b10469 0x6a016c02d0d69 0xb4026c0030aba 0x11f40d5400d801a) (w 0xda4027c60f0f56 0xc7c2ce8bb7017a 0x1d401886850736 0x13d42f785fd0c3a)))) (q (q (q (w 0x188c2ec8adb122e 0x16bc07d86890d1a 0xd6c2ad804b1316 0x19e448e8103106a) (w 0xc00680050426 0x2eb40168001001e 0x2e0c011800d805a 0x2016c04d0047)) (q (w 0xc600182110332 0xc13986b90001 0x1a344d0868480a3 0x84c07d80f7003a) (w 0xc139800100a2 0x3c00680310162 0x8e2ad8022803b 0xf8c04181470525))) (q (q (w 0x147c15183990906 0x15ec31185230bfa 0x8c3618a75178a 0x844016801d0d62) (w 0x36001800f001a 0x1ba44eb8261008d 0x436687310d0e 0x5cc39e400f8006)) (q (w 0xc2ac835f04e6 0x8e24082de803b 0x400182610639 0x1c7c35f86f10d1e) (w 0x341af82730042 0x82016c5590006 0xc00680d1003a 0x2dcc182808e803b))))) (q (q (q (q (w 0x28b43c3826b0802 0x1b14375867d0de6 0x7438f835b0fa2 0x9cc016898b0002) (w 0x1264001800d06be 0xc601d8098803b 0x1f0c1d6855d083d 0xc423480831136)) (q (w 0x1ca417d87e30036 0x6e00180010d56 0x1994107815d0249 0xc617f86530ef2) (w 0x160c2ca804500d9 0x1bac33e8a2d0b9e 0x1d8c2ab84690d8a 0x6c38f835b063a))) (q (q (w 0xb44c58001003a 0xc006835f04e6 0x194234401b944e 0x760008557124e) (w 0x4236855d001d 0x6c001835f04e6 0xa72007c00d005a 0x435b86a70082)) (q (w 0x4bc020c6a90006 0x1aa4022c6bb0d86 0xb44c5801b001e 0x341af82730002) (w 0xe24554400f8006 0x3c0068b830206 0xb657c8a8a8037 0x400d8a97025e)))) (q (q (q (w 0x156c4c5891d0426 0xd7c139800f1706 0x1e9a00dc003001a 0x2f140458a9715f2) (w 0x156c105801b0cf6 0x3c1098b83123a 0x341af82730002 0x9c38a400d8006)) (q (w 0x4001855713ca 0xc0178000801f 0x9e00187b28037 0x1d544ad87731061) (w 0xbe35f8ba713aa 0x11fc0c8825b129d 0x163c2c484f9035a 0x1d1c017809112b6))) (q (q (w 0x2e9c36987190566 0xbe00080030d7e 0x3a023c44d0619 0x112028c71f0122) (w 0x6c39a4045973e 0x2445c2401b8122 0x1c7c513800100af 0x1e9202dc6e9004e)) (q (w 0x131c28481d1148a 0x147c19b8497023a 0x2c40b6826d11a6 0x23043ba803d021e) (w 0x25c45982dd045a 0x156400680030762 0x144374403d8002 0xf639c805b007a)))))) (q (q (q (q (q (w 0x16c01e80450d51 0xf639c85590002 0xf24271826d0a3d 0x106c27f83c7075e) (w 0xf419888b50706 0x1fa201ec0030e72 0xc108800d012a 0x206c15440458abe)) (q (w 0x8cc12c827114a2 0x1142ac82950ede 0xf60068003007a 0x1c7a00fc091003d) (w 0x1c7a022cba1063a 0x1ba4000802700ae 0x144233803080a3 0xf4001848105c2))) (q (q (w 0x4540ca40318e72 0x4bc0f987bf0916 0x74c0ea8735007b 0xd5c5b98573011a) (w 0x1cf413180d5001e 0xc437480030002 0xbf45e3400f908e 0x98c00e80830012)) (q (w 0x1ba4001800d0e7a 0x2600788470e72 0x2438f801b0dd1 0x6f2004ca270062) (w 0x29440d0818509e6 0x96413a8271056a 0x1c2c585cf0026 0x2439c8003001a)))) (q (q (q (w 0x262ad80078d6a 0x1574011801f0de1 0x1c00180270e3e 0x4e1d788de801f) (w 0x6e00680030739 0x76488855d005d 0x74009818d12b1 0xc007801b0e3e)) (q (w 0x122007c0070996 0x3c13e80010aba 0x4e00480070006 0x124423582631511) (w 0x7602680068037 0x6a00fc1510019 0x400f8849021a 0x3c009800304fa))) (q (q (w 0x1c7c04880070012 0x2444003855d003a 0x1c01b8a27000e 0x94008815a800f) (w 0x11c3a580db1232 0x19e4079800d0186 0x1405f84810f6e 0x194a004c003000e)) (q (w 0x2416780030902 0x2440028b870b26 0x26003891d0426 0x275c42385930059) (w 0x84c48e80010012 0x32004c6b5000e 0x1984019400f812a 0x614007829304a2))))) (q (q (q (q (w 0x34001821100c2 0x21242d986d08023 0xe343bc86630086 0x93c189830b06ee) (w 0x2dc13d833101b6 0x112406180470582 0x247410980f30002 0x3400880090aba)) (q (w 0x4e00180070cf2 0x4c00dc27d0ea9 0x19e400880090aba 0x1e1200ec0070006) (w 0x84c02580d5002e 0x400e8719025e 0x4448e80090aba 0x6a00bc0070cf2))) (q (q (w 0xe200dc0030aba 0x2a2c03f82c30ac6 0x6c09780d50ae6 0x24740008013002e) (w 0x3cc00880090426 0x2e1c00680070cf2 0x44004855d0d7e 0x112003c0070cf2)) (q (w 0x2600180010042 0xd5a008c6f1108e 0x11a438e8b13006a 0x4e06a857313ca) (w 0x46c05886b90e21 0x442380030026 0x1ca4077810e802f 0x5e0068003002e)))) (q (q (q (w 0xc72009c0130001 0xfc009805304c6 0x5c38f809108d2 0x4442380030002) (w 0xac05140138dd2 0x1b3439b87270e22 0x173c39e83570e62 0xc42380010ec6)) (q (w 0x4e1ec80070026 0x1cc436680590cd1 0x4400080130e76 0x1c7c2c9831c8023) (w 0x211c00180010022 0xd423440118dd2 0xc01e80008027 0x4c04687350ae6))) (q (q (w 0xd5c49681d303aa 0x1d8c2e7873d04c6 0x4400080d50ae6 0x281a008c6e9108e) (w 0x74c30e80670a9a 0x1d8c094812f036a 0x10414e88930bb2 0x1aa400086b70d4e)) (q (w 0x1c35e86c3173e 0x2c42380110027 0x27fc02f40118d6a 0x1d406083230212) (w 0x5e31f87cb064a 0x541958b590031 0x275c39c80170e22 0x1b3402a8a8b024e))))))) (q (q (q (q (w 0x1edc39b842104c6 0x211c39e86790196 0x15dc06a85730122 0x247400380010c46) (w 0x13a00ac0110426 0x2edc02f80bd0b3a 0x2a044d0839b0742 0x84c0018711148a)) (q (w 0x176430e87f10e6e 0x18fc3e580d50bf6 0x1c00086230aee 0x1b3439880110e4e) (w 0x2a2c09789d70052 0x3542b9801504c6 0x247400380010f6e 0x44423873d0426))) (q (q (w 0x3c14940158d6a 0xc00081c3024e 0x3e31f857502da 0x40d981c7175d) (w 0x5e0018061001a 0x6600a876f0019 0xec02582bf002d 0x9cc0308019001e)) (q (w 0x3cc33c87b7002a 0x1c00180010022 0x442ae80088023 0x260088911170e) (w 0x44004855b0025 0x277c1b286628013 0x93c1bb818d071a 0x18fc4aa87cb07f6)))) (q (q (q (w 0xb041cc83af0636 0x3cc109844905f2 0x4400180090cf2 0x6d404040138002) (w 0x13d4545894103ee 0x145d087590e32 0x3542b985d90c3a 0x4c00380010aba)) (q (w 0x84c48e8091170e 0x1cb400180110012 0x15cc48b80b1062e 0x84c048801301aa) (w 0x44004855d123a 0x4008855d174e 0x3400480f30336 0x442ae80d90022))) (q (w 0x442ae86bf0012 0x12003c00b000b 0x1c33c8061001e 0xc13980010096) (w 0xa27000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h61 h62 h67 h79 h95 h96 h97 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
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
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563694 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1248,Z2233,Z3735⟩,⟨(R (R Z510 u66 66) u73 73),(R Z1446 u96 96),Z2525,Z3928⟩,⟨(R u32 Z791 32),(R u67 Z1792 67),(R u128 Z2900 128),(R Z4061 u56 56)⟩,⟨Z1051,Z2042,Z3424,Z1051⟩⟩,⟨⟨(R u67 Z176 67),(R u18 Z1299 18),Z2276,Z3806⟩,⟨Z588,Z1500,(R (R Z2616 u55 55) u59 59),Z3956⟩,⟨(R u82 Z910 82),Z1867,(R (R Z2964 u123 123) u125 125),Z4116⟩,⟨(R u82 Z1108 82),Z2077,Z3496,(R u82 Z1108 82)⟩⟩,⟨⟨Z309,Z1355,(R u62 Z2339 62),Z3873⟩,⟨Z643,(R u32 Z1620 32),Z2694,(R Z3978 u79 79)⟩,⟨(R u67 Z960 67),(R u34 Z1911 34),(R u128 Z3110 128),Z4142⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3575,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z400,(R u32 Z1400 32),(R u63 Z2398 63),Z3904⟩,⟨Z723,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2748 u119 119) u125 125),Z4036⟩,⟨(R u82 Z1008 82),Z1971,Z3317,Z4165⟩,⟨Z1212,(R Z2191 u59 59),Z3639,Z1212⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1260,Z2254,Z3763⟩,⟨Z519,Z1455,(R u34 (R u18 Z2551 18) 34),Z3932⟩,⟨Z818,(R u34 Z1813 34),(R Z2908 u119 119),Z4093⟩,⟨(R (R Z1070 u69 69) u81 81),Z2046,Z3445,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1319 82),(R Z2300 u61 61),Z3830⟩,⟨Z613,(R u62 Z1509 62),(R (R Z2642 u119 119) u123 123),(R Z3964 u79 79)⟩,⟨Z922,Z1877,(R u62 Z2972 62),Z4125⟩,⟨(R u82 Z1115 82),Z2089,Z3517,(R u82 Z1115 82)⟩⟩,⟨⟨Z316,(R (R Z1367 u31 31) u59 59),Z2359,Z3881⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2699,Z3993⟩,⟨Z970,(R u34 Z1922 34),(R Z3121 u123 123),(R Z4146 u56 56)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3591,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z404,(R u32 Z1407 32),(R u128 Z2473 128),(R Z3909 u48 48)⟩,⟨Z735,Z1763,Z2753,(R Z4041 u48 48)⟩,⟨(R u82 Z1012 82),(R Z1984 u55 55),Z3323,(R u82 Z1012 82)⟩,⟨Z1224,Z2198,Z3665,Z1224⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1274,Z2258,Z3774⟩,⟨Z531,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3938⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61),(R Z4105 u48 48)⟩,⟨(R u18 Z1077 18),Z2055,Z3464,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1328 82),Z2320,Z3840⟩,⟨Z618,(R u62 (R u32 Z1515 32) 62),Z2655,(R Z3970 u79 79)⟩,⟨(R Z940 u3 3),Z1892,(R Z3016 u126 126),(R Z4133 u48 48)⟩,⟨Z1126,Z2102,Z3540,Z1126⟩⟩,⟨⟨(R u67 Z333 67),(R (R Z1390 u95 95) u123 123),Z2370,Z3885⟩,⟨Z705,(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z4007⟩,⟨(R u18 Z982 18),(R u98 Z1938 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4150⟩,⟨Z1182,(R u98 Z2158 98),Z3615,Z1182⟩⟩,⟨⟨(R u1 Z420 1),Z1423,(R u128 Z2478 128),Z3913⟩,⟨(R Z750 u31 31),Z1778,Z2782,(R Z4046 u56 56)⟩,⟨Z1027,(R (R Z2008 u111 111) u119 119),Z3328,Z1027⟩,⟨(R Z1232 u96 96),(R (R Z2217 u111 111) u123 123),Z3690,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1288,Z2267,Z3799⟩,⟨Z548,(R (R Z1495 u95 95) u125 125),Z2594,Z3949⟩,⟨(R u18 (R Z900 u2 2) 18),Z1850,Z2958,(R Z4110 u56 56)⟩,⟨(R u18 Z1089 18),Z2064,Z3489,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1337,(R (R Z2328 u111 111) u125 125),Z3860⟩,⟨Z631,(R (R Z1548 u96 96) u126 126),Z2679,(R Z3974 u79 79)⟩,⟨Z950,(R (R Z1904 u69 69) u97 97),(R (R Z3092 u59 59) u64 64),(R (R Z4137 u48 48) u56 56)⟩,⟨Z1135,(R (R Z2116 u73 73) u97 97),Z3553,Z1135⟩⟩,⟨⟨Z379,Z1394,(R Z2380 u126 126),(R Z3897 u79 79)⟩,⟨Z716,(R u98 Z1735 98),Z2732,(R Z4025 u48 48)⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),(R u128 (R u127 Z3295 127) 128),(R Z4158 u56 56)⟩,⟨(R u32 Z1196 32),Z2170,Z3620,(R u32 Z1196 32)⟩⟩,⟨⟨(R u1 Z426 1),Z1430,Z2499,Z3918⟩,⟨Z782,(R u67 Z1782 67),(R Z2801 u126 126),(R Z4056 u48 48)⟩,⟨Z1039,(R (R Z2037 u48 48) u56 56),Z3339,Z1039⟩,⟨Z1236,(R (R Z2222 u111 111) u123 123),Z3716,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1251,Z2250,Z3739⟩,⟨Z512,Z1447,(R (R Z2537 u81 81) u97 97),Z3929⟩,⟨(R u32 Z794 32),(R u34 Z1801 34),(R u128 Z2902 128),Z4063⟩,⟨Z1053,Z2043,Z3432,Z1053⟩⟩,⟨⟨Z184,(R u18 Z1303 18),Z2281,Z3813⟩,⟨Z590,(R u32 Z1501 32),(R (R Z2619 u55 55) u59 59),(R Z3957 u56 56)⟩,⟨(R u82 Z914 82),Z1868,Z2965,(R Z4120 u56 56)⟩,⟨(R u82 Z1109 82),Z2080,Z3498,(R u82 Z1109 82)⟩⟩,⟨⟨Z310,(R (R Z1363 u31 31) u59 59),(R Z2351 u48 48),Z3874⟩,⟨Z654,(R u32 Z1623 32),Z2695,(R Z3979 u79 79)⟩,⟨Z961,(R u34 Z1912 34),(R u128 Z3114 128),Z4143⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2128 34),Z3578,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z401,(R u32 Z1401 32),(R u63 Z2399 63),Z3906⟩,⟨Z725,Z1746,(R (R Z2750 u119 119) u125 125),Z4038⟩,⟨(R u82 Z1009 82),(R Z1979 u55 55),Z3318,(R u82 Z1009 82)⟩,⟨Z1214,(R Z2193 u59 59),Z3641,Z1214⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1262,Z2255,Z3765⟩,⟨Z522,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3934⟩,⟨Z821,(R u98 Z1826 98),Z2912,(R Z4095 u56 56)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2047,Z3460,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1322 82),(R Z2302 u61 61),Z3833⟩,⟨Z614,(R u32 Z1512 32),(R (R Z2645 u119 119) u123 123),(R Z3965 u79 79)⟩,⟨Z924,Z1880,(R u62 Z2977 62),Z4127⟩,⟨(R u82 Z1119 82),Z2091,Z3521,(R u82 Z1119 82)⟩⟩,⟨⟨Z320,Z1381,Z2362,Z3882⟩,⟨Z671,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2700,Z3997⟩,⟨(R u18 Z971 18),(R u98 Z1932 98),(R u62 Z3194 62),Z4147⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2152 98),Z3596,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z405,(R u32 Z1411 32),Z2474,Z3910⟩,⟨(R Z747 u31 31),(R Z1768 u3 3),(R u62 Z2761 62),Z4042⟩,⟨Z1021,Z1985,Z3324,Z1021⟩,⟨Z1227,Z2200,Z3670,Z1227⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z1282 u73 73) u81 81),Z2259,Z3787⟩,⟨(R Z536 u3 3),Z1478,(R u98 (R u82 Z2583 82) 98),(R Z3940 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61),Z4106⟩,⟨(R u18 Z1081 18),Z2056,Z3465,(R u18 Z1081 18)⟩⟩,⟨⟨Z287,(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3841⟩,⟨Z621,(R u62 (R u32 Z1516 32) 62),Z2656,(R Z3971 u79 79)⟩,⟨(R Z941 u3 3),(R (R Z1900 u69 69) u97 97),(R Z3017 u126 126),(R Z4134 u48 48)⟩,⟨Z1129,(R (R Z2112 u73 73) u97 97),Z3542,Z1129⟩⟩,⟨⟨Z336,(R Z1391 u123 123),(R Z2376 u126 126),Z3886⟩,⟨Z707,(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),(R Z4009 u56 56)⟩,⟨(R u18 Z983 18),(R u98 Z1942 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4153⟩,⟨(R u32 Z1184 32),(R u98 Z2160 98),Z3616,(R u32 Z1184 32)⟩⟩,⟨⟨(R u1 Z421 1),Z1424,(R u128 Z2481 128),(R Z3914 u56 56)⟩,⟨Z777,(R u67 Z1779 67),Z2783,Z4048⟩,⟨Z1032,(R (R Z2009 u111 111) u119 119),Z3333,Z1032⟩,⟨(R Z1233 u96 96),(R (R Z2219 u111 111) u123 123),Z3696,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),(R u18 Z1290 18),Z2269,Z3800⟩,⟨(R u67 Z558 67),(R (R Z1496 u95 95) u125 125),Z2598,Z3951⟩,⟨(R u82 Z906 82),Z1852,(R (R Z2959 u123 123) u125 125),Z4111⟩,⟨(R u18 Z1094 18),Z2065,Z3491,(R u18 Z1094 18)⟩⟩,⟨⟨Z300,Z1341,Z2329,Z3861⟩,⟨Z632,(R (R Z1552 u96 96) u126 126),Z2680,(R Z3975 u79 79)⟩,⟨(R u67 Z951 67),Z1905,(R (R Z3093 u59 59) u64 64),(R Z4138 u48 48)⟩,⟨Z1141,Z2117,Z3559,Z1141⟩⟩,⟨⟨Z392,(R u32 Z1395 32),(R Z2381 u126 126),Z3898⟩,⟨Z719,(R u98 Z1736 98),Z2736,(R Z4030 u56 56)⟩,⟨(R u82 Z998 82),(R u98 Z1950 98),(R u128 (R u127 Z3296 127) 128),Z4160⟩,⟨(R u32 Z1199 32),Z2172,Z3632,(R u32 Z1199 32)⟩⟩,⟨⟨Z497,Z1436,Z2511,(R Z3919 u79 79)⟩,⟨(R u32 Z783 32),Z1789,(R Z2805 u126 126),Z4057⟩,⟨Z1044,Z2039,Z3341,Z1044⟩,⟨Z1239,Z2223,Z3719,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1256,Z2252,Z3745⟩,⟨Z513,Z1452,(R (R Z2538 u81 81) u97 97),Z3930⟩,⟨Z814,(R u34 Z1802 34),(R u128 Z2903 128),Z4083⟩,⟨Z1058,Z2044,Z3437,Z1058⟩⟩,⟨⟨Z185,(R u18 Z1305 18),(R Z2297 u61 61),Z3816⟩,⟨Z597,(R u32 Z1502 32),(R (R Z2620 u55 55) u59 59),Z3959⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1872,(R u62 Z2966 62),Z4122⟩,⟨(R u82 Z1113 82),Z2086,Z3500,(R u82 Z1113 82)⟩⟩,⟨⟨Z314,(R (R Z1364 u31 31) u59 59),Z2356,Z3875⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2696,Z3983⟩,⟨(R u67 Z962 67),(R u34 Z1916 34),(R u128 Z3115 128),Z4144⟩,⟨Z1158,(R u98 Z2145 98),Z3579,Z1158⟩⟩,⟨⟨Z402,Z1403,(R u63 Z2401 63),Z3907⟩,⟨Z726,Z1751,(R Z2751 u125 125),Z4039⟩,⟨(R u82 Z1010 82),(R Z1982 u55 55),Z3319,(R u82 Z1010 82)⟩,⟨Z1215,(R Z2195 u59 59),Z3642,Z1215⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1265,Z2256,Z3769⟩,⟨Z524,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3935⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1827 98),Z2922,Z4097⟩,⟨(R (R Z1074 u69 69) u81 81),Z2052,Z3462,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1323 82),Z2307,Z3835⟩,⟨Z616,(R u62 (R u32 Z1513 32) 62),(R (R Z2646 u119 119) u123 123),(R Z3967 u79 79)⟩,⟨Z926,Z1881,(R u62 Z2978 62),(R Z4129 u56 56)⟩,⟨(R u82 Z1120 82),Z2093,Z3524,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z323 u3 3),(R Z1388 u95 95),Z2364,Z3883⟩,⟨Z700,(R u34 (R u1 Z1663 1) 34),Z2710,(R Z3999 u48 48)⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),(R u62 Z3195 62),Z4148⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3613,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z411 1),(R u32 Z1412 32),(R u128 Z2475 128),Z3911⟩,⟨(R Z748 u31 31),(R Z1769 u3 3),(R u62 Z2762 62),Z4044⟩,⟨Z1023,(R (R Z2005 u111 111) u119 119),Z3325,Z1023⟩,⟨(R Z1229 u96 96),Z2205,Z3684,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z1285 u73 73) u81 81),Z2262,Z3789⟩,⟨(R u67 Z546 67),Z1481,(R u98 (R u82 Z2586 82) 98),Z3944⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61),Z4108⟩,⟨(R u18 Z1083 18),Z2057,Z3467,(R u18 Z1083 18)⟩⟩,⟨⟨Z288,(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3854⟩,⟨Z622,Z1532,(R Z2670 u56 56),(R (R Z3972 u48 48) u79 79)⟩,⟨Z948,(R (R Z1901 u69 69) u97 97),Z3071,(R Z4135 u48 48)⟩,⟨Z1130,(R (R Z2114 u73 73) u97 97),Z3543,Z1130⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1392 u95 95) u123 123),(R Z2378 u126 126),Z3895⟩,⟨Z713,(R u34 Z1723 34),(R (R Z2724 u55 55) u61 61),Z4011⟩,⟨(R u18 Z984 18),(R u98 Z1943 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4154 u56 56)⟩,⟨(R u32 Z1187 32),(R u98 Z2161 98),Z3618,(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z423 1),Z1428,(R Z2483 u111 111),Z3915⟩,⟨Z778,Z1780,Z2789,Z4053⟩,⟨Z1037,(R (R Z2010 u111 111) u119 119),Z3335,Z1037⟩,⟨(R Z1234 u96 96),(R Z2220 u123 123),Z3704,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),(R u18 Z1293 18),Z2270,Z3803⟩,⟨(R (R Z561 u73 73) u79 79),(R (R Z1497 u95 95) u125 125),Z2610,(R Z3952 u48 48)⟩,⟨(R u82 Z907 82),Z1854,(R (R Z2960 u123 123) u125 125),Z4112⟩,⟨(R u82 Z1103 82),Z2067,Z3493,(R u82 Z1103 82)⟩⟩,⟨⟨Z302,Z1344,(R u62 Z2335 62),Z3866⟩,⟨Z633,(R u32 Z1617 32),Z2681,(R Z3976 u79 79)⟩,⟨Z952,(R u34 Z1906 34),(R (R Z3094 u59 59) u64 64),(R Z4139 u48 48)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3560,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z395,Z1398,(R u63 Z2394 63),Z3901⟩,⟨Z720,(R u98 Z1737 98),Z2745,Z4032⟩,⟨(R u82 Z1000 82),Z1955,(R u128 (R u127 Z3298 127) 128),(R Z4162 u56 56)⟩,⟨(R Z1205 u56 56),Z2174,Z3633,(R Z1205 u56 56)⟩⟩,⟨⟨Z498,Z1440,Z2512,Z3923⟩,⟨(R u32 Z785 32),(R u67 Z1790 67),Z2898,Z4059⟩,⟨Z1046,Z2040,Z3385,Z1046⟩,⟨Z1242,Z2226,Z3722,Z1242⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1259,Z2253,Z3756⟩,⟨Z518,Z1453,(R (R Z2539 u81 81) u97 97),(R Z3931 u48 48)⟩,⟨Z816,(R u34 Z1811 34),(R u128 Z2905 128),(R Z4085 u48 48)⟩,⟨Z1064,Z2045,Z3439,Z1064⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1316 82),(R Z2299 u61 61),Z3823⟩,⟨Z612,(R u62 (R u32 Z1504 32) 62),(R (R Z2641 u119 119) u123 123),(R Z3961 u79 79)⟩,⟨Z917,Z1874,(R u62 Z2971 62),(R Z4124 u48 48)⟩,⟨(R u82 Z1114 82),Z2088,Z3505,(R u82 Z1114 82)⟩⟩,⟨⟨Z315,(R (R Z1366 u31 31) u59 59),Z2357,Z3880⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2697,Z3985⟩,⟨(R u67 Z963 67),(R u34 Z1917 34),Z3117,(R Z4145 u56 56)⟩,⟨(R Z1176 u95 95),(R u98 Z2148 98),Z3589,(R Z1176 u95 95)⟩⟩,⟨⟨Z403,Z1404,(R u63 Z2402 63),Z3908⟩,⟨Z729,Z1754,(R (R Z2752 u119 119) u125 125),Z4040⟩,⟨(R u82 Z1011 82),(R Z1983 u55 55),Z3321,(R u82 Z1011 82)⟩,⟨Z1218,(R Z2196 u59 59),Z3644,Z1218⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1268,Z2257,Z3773⟩,⟨Z525,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),(R Z3936 u56 56)⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),Z4104⟩,⟨Z1076,Z2053,Z3463,Z1076⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1325 82),Z2311,Z3837⟩,⟨Z617,(R u32 Z1514 32),Z2647,(R Z3969 u79 79)⟩,⟨Z935,Z1886,Z3001,Z4131⟩,⟨(R u82 Z1121 82),Z2096,Z3539,(R u82 Z1121 82)⟩⟩,⟨⟨(R u67 Z332 67),(R (R Z1389 u95 95) u123 123),Z2368,Z3884⟩,⟨Z703,(R u34 (R u1 Z1666 1) 34),Z2719,Z4005⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4149⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3614,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1413 32),(R u128 Z2477 128),Z3912⟩,⟨(R Z749 u31 31),Z1777,(R Z2776 u56 56),Z4045⟩,⟨Z1025,(R Z2006 u111 111),Z3327,Z1025⟩,⟨(R Z1230 u96 96),Z2211,Z3686,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z1286 u73 73) u81 81),Z2265,Z3794⟩,⟨(R u67 Z547 67),Z1490,(R u98 (R u82 Z2587 82) 98),Z3945⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),Z2946,Z4109⟩,⟨(R u18 Z1087 18),Z2063,Z3488,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3858⟩,⟨Z630,Z1534,(R Z2673 u56 56),(R Z3973 u79 79)⟩,⟨(R u67 Z949 67),(R (R Z1903 u69 69) u97 97),Z3087,(R Z4136 u48 48)⟩,⟨Z1132,(R (R Z2115 u73 73) u97 97),Z3546,Z1132⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R (R Z1393 u95 95) u123 123),(R Z2379 u126 126),Z3896⟩,⟨Z715,(R u34 (R Z1729 u2 2) 34),(R (R Z2726 u55 55) u61 61),Z4013⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4156⟩,⟨(R u32 Z1190 32),(R u98 Z2163 98),Z3619,(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z424 1),Z1429,Z2488,Z3916⟩,⟨(R u32 Z780 32),(R u67 Z1781 67),(R Z2800 u126 126),Z4055⟩,⟨Z1038,Z2011,Z3337,Z1038⟩,⟨Z1235,(R (R Z2221 u111 111) u123 123),Z3706,Z1235⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u18 Z1297 18),Z2275,Z3805⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3955⟩,⟨(R u82 Z909 82),Z1866,(R (R Z2961 u123 123) u125 125),(R Z4115 u48 48)⟩,⟨(R u82 Z1107 82),Z2076,Z3495,(R u82 Z1107 82)⟩⟩,⟨⟨Z308,Z1349,(R u62 Z2337 62),Z3868⟩,⟨Z634,(R u32 Z1618 32),Z2682,(R (R Z3977 u56 56) u79 79)⟩,⟨(R u67 Z953 67),(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64),Z4141⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3572,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z399,(R u32 Z1399 32),(R u63 Z2396 63),Z3902⟩,⟨Z721,(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z4034⟩,⟨(R u82 Z1007 82),Z1958,(R u128 (R (R Z3316 u96 96) u126 126) 128),(R Z4163 u56 56)⟩,⟨Z1211,Z2185,Z3635,Z1211⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z1442 u96 96),Z2513,Z3924⟩,⟨(R u32 Z789 32),(R u67 Z1791 67),(R u128 Z2899 128),Z4060⟩,⟨Z1048,Z2041,Z3397,Z1048⟩,⟨Z1247,Z2231,Z3724,Z1247⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
