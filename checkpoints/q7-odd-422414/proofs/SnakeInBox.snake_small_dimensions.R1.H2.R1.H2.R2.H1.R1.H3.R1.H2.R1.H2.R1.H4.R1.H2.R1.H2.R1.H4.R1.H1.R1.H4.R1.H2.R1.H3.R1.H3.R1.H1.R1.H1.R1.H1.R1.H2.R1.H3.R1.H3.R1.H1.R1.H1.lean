import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 548871) (lf 1360113478899417126) (lf 1794139) (lf 3539287)) (node (lf 11745222795) (lf 30239992635415) (lf 1630362445917470762) (lf 95667175669776)) (node (lf 828746454143238280) (lf 851282596235411612) (lf 66528306159669) (lf 15704809578)) (node (lf 56628540137479) (lf 52232104501263) (lf 3277079) (lf 14362124374))) (node (node (lf 9597689991) (lf 3288670225) (lf 68725718605853) (lf 3211625)) (node (lf 5570256915) (lf 8120639543) (lf 68727060930605) (lf 10939990040)) (node (lf 12550627467) (lf 581699) (lf 1135041812513849524) (lf 126455514972206)) (node (lf 3825606697) (lf 131955221430416) (lf 3408175) (lf 16107044965))) (node (node (lf 1138699) (lf 63225878437907) (lf 860261) (lf 3457393)) (node (lf 86321931657363) (lf 32439015923739) (lf 1925327) (lf 10940022812)) (node (lf 1261718) (lf 56630687883271) (lf 14020102025498824769596) (lf 136351656640566)) (node (lf 32438747488267) (lf 133605092909203) (lf 3473723) (lf 136355683172466))) (node (node (lf 95118293049483) (lf 4094107701) (lf 62129454243881) (lf 3187075)) (node (lf 14429659287) (lf 4094124085) (lf 63228563054643) (lf 11678277678)) (node (lf 1859747) (lf 129207314784459) (lf 3162371) (lf 827459)) (node (lf 3288703019) (lf 1540282755446358086) (lf 3342661) (lf 3288703019)))) (node (node (node (lf 1204359) (lf 96218744414351) (lf 12765570287955625001034) (lf 3473755)) (node (lf 13892706439) (lf 1396146124410372118) (lf 15906726091) (lf 113259361976336)) (node (lf 50031738707987) (lf 1135011022027194524) (lf 68727597867093) (lf 16241680498)) (node (lf 100617059377319) (lf 1504253957890424846) (lf 3293473) (lf 133055269191766))) (node (node (lf 11208351879) (lf 97318524493969) (lf 6376087631) (lf 3441003)) (node (lf 12013707411) (lf 3825541145) (lf 139104396091627) (lf 10201096216)) (node (lf 120409073868939) (lf 598083) (lf 1693423836756607080) (lf 136351119769646)) (node (lf 12416524455) (lf 63228026200147) (lf 3522863) (lf 128658296356966))) (node (node (lf 2885902347) (lf 133602945179827) (lf 57731273482279) (lf 3391859)) (node (lf 30238247673875) (lf 1414162721943142426) (lf 1695919) (lf 10469531676)) (node (lf 18143888220177) (lf 127008023044231) (lf 16980541628) (lf 117660227125306)) (node (lf 90067113590792198824411146) (lf 1089990970819895442) (lf 3350935) (lf 90067113590792198824411146))) (node (node (lf 918828891648401546) (lf 12685058227) (lf 66528037642281) (lf 3416479)) (node (lf 118209782145171) (lf 68723570860085) (lf 1666395090623021106) (lf 12483584058)) (node (lf 1482915) (lf 1053955576194228362) (lf 3293443) (lf 16643981379)) (node (lf 7315267629) (lf 14430134423) (lf 3359055) (lf 7315267629)))) (node (node (node (lf 1335443) (lf 1450033) (lf 120410684874907) (lf 3162467)) (node (lf 10035244966473436872712) (lf 101167352135846) (lf 15772246187) (lf 126453501706256)) (node (lf 12550643867) (lf 3825606689) (lf 112434676557187076642734132) (lf 16912769148)) (node (lf 100617059360903) (lf 13893165199) (lf 3260709) (lf 126458467762266))) (node (node (lf 13356032135) (lf 1466419) (lf 106993846205060452603936802) (lf 3178861)) (node (lf 14161207443) (lf 136901614297269) (lf 1135039063399416012) (lf 10201374744)) (node (lf 51129505521691) (lf 11953940565911115726914) (lf 16712114361) (lf 113261912113206)) (node (lf 15637815465) (lf 63228026183699) (lf 3359031) (lf 138553901154406))) (node (node (lf 10403029131) (lf 133602945163411) (lf 1612345848116068390) (lf 3342709)) (node (lf 47832447000599) (lf 102816351084699) (lf 1657395039200706664) (lf 10469810204)) (node (lf 1297054836503805968) (lf 1663051) (lf 1056863) (lf 128655343566906)) (node (lf 102815948431499) (lf 1745107) (lf 3473729) (lf 102815948431499))) (node (node (lf 43433863553039) (lf 16443187381) (lf 136904835915945) (lf 3441023)) (node (lf 118209782145159) (lf 8389107757) (lf 133605898215603) (lf 13825761358)) (node (lf 98967590600866) (lf 7315628109) (lf 3482023) (lf 13825253454)) (node (lf 12684992653) (lf 14430150809) (lf 3490127) (lf 12684992653)))) (node (node (node (lf 2617368583) (lf 7583703087) (lf 14698496154) (lf 3424615)) (node (lf 1812127763) (lf 1515577) (lf 62129722712109) (lf 136349106503696)) (node (lf 102814874558603) (lf 1441222253529727008) (lf 139104664576181) (lf 113261375242286)) (node (lf 8486322021408760414342) (lf 1974477) (lf 3162411) (lf 136354072559706))) (node (node (lf 40133852274697) (lf 63225475784723) (lf 128658297348258) (lf 3285391)) (node (lf 15944596496403) (lf 1116994424494424216) (lf 1974503) (lf 133051108442136)) (node (lf 103364630364308) (lf 47834058006599) (lf 68727329235005) (lf 126456051843126)) (node (lf 32438747504683) (lf 133605361361107) (lf 3522871) (lf 138554169589866))) (node (node (lf 11476885643) (lf 8929061900174174208146) (lf 1044962122311188646) (lf 3424633)) (node (lf 10268893331) (lf 103366643761306) (lf 1974509) (lf 133051376877596)) (node (lf 811043) (lf 58829174300683) (lf 1056893) (lf 138550948364346)) (node (lf 129205167022219) (lf 1761367) (lf 3178821) (lf 129205167022219))) (node (node (lf 96216999387275) (lf 1499191) (lf 1925227) (lf 83572547584016)) (node (lf 10330428900450345598984) (lf 103916399599773) (lf 1099011914909499570) (lf 14631067738)) (node (lf 56628540153895) (lf 1941709) (lf 3211529) (lf 133054732320846)) (node (lf 1433647) (lf 2040021) (lf 3408215) (lf 1433647))))) (node (node (node (node (lf 548875) (lf 1360113478899417102) (lf 51133398278219) (lf 3359067)) (node (lf 13892706443) (lf 1396146674501828646) (lf 1630362445917274154) (lf 100065222246416)) (node (lf 1269787) (lf 1135011022429913260) (lf 68727329415253) (lf 16107044899)) (node (lf 88858040197222780681601030) (lf 1504253957890457670) (lf 3424537) (lf 126458199326806))) (node (node (lf 10134560903) (lf 7583703081) (lf 68725718556701) (lf 3342697)) (node (lf 5570453523) (lf 66524279136281) (lf 62129722466349) (lf 95667712540696)) (node (lf 14698111115) (lf 614467) (lf 1135043461982617780) (lf 128654538260526)) (node (lf 7046832169) (lf 1728595) (lf 3440943) (lf 16241279077))) (node (node (lf 1812062219) (lf 92487031301390908245950482) (lf 893029) (lf 3482023)) (node (lf 954862087250813074) (lf 1414163272303001642) (lf 1925295) (lf 95667980976156)) (node (lf 1261710) (lf 98530627489893313900199942) (lf 14020102025498287898684) (lf 138550679928886)) (node (lf 58827831894059) (lf 133605361344659) (lf 3506491) (lf 138554706460786))) (node (node (lf 95118293082253) (lf 7852204085) (lf 66527500754985) (lf 3219847)) (node (lf 100615582834823) (lf 4094124077) (lf 1666395641519816786) (lf 12214255651)) (node (lf 10773348927599370633250) (lf 120410282221707) (lf 3187075) (lf 15435874371)) (node (lf 4094009387) (lf 1540282755446358038) (lf 3342663) (lf 4094009387)))) (node (node (node (lf 1335431) (lf 11745452175) (lf 12765570287955625000986) (lf 3490139)) (node (lf 13892968591) (lf 101717107957911) (lf 130307900334283) (lf 117657408552976)) (node (lf 50031738707979) (lf 4094107697) (lf 68727597867061) (lf 16643981347)) (node (lf 96218610196615) (lf 12322848423038629232654) (lf 3178789) (lf 136353804124246))) (node (node (lf 13355835527) (lf 132503030800529) (lf 6376054863) (lf 3457387)) (node (lf 14161191059) (lf 8120639529) (lf 139104127639757) (lf 113259898847256)) (node (lf 8043618171440365453450) (lf 630851) (lf 13872528070710125199416) (lf 138550143057966)) (node (lf 11342766217) (lf 63227623530515) (lf 3162419) (lf 131956831289446))) (node (node (lf 5033385995) (lf 133603213615283) (lf 57731273252903) (lf 3424627)) (node (lf 47830433718291) (lf 103916399648939) (lf 1080992568866095278) (lf 113260167282716)) (node (lf 2214830105) (lf 117661570228358) (lf 16980476092) (lf 119859250413626)) (node (lf 90068884478223274941366282) (lf 1744981) (lf 3375425) (lf 90068884478223274941366282))) (node (node (lf 1171471) (lf 12148170901) (lf 108807751456828358694338600) (lf 3359103)) (node (lf 12282159239) (lf 68723570860061) (lf 134706483716307) (lf 548899)) (node (lf 1417385) (lf 1679437) (lf 3326211) (lf 16912449603)) (node (lf 7315365933) (lf 14430036119) (lf 3408207) (lf 7315365933)))) (node (node (node (lf 89070240874630) (lf 3288719405) (lf 14698561738) (lf 3309923)) (node (lf 9731956877) (lf 101167352135830) (lf 1062978719843958954) (lf 128652524994576)) (node (lf 14698127515) (lf 8657444897) (lf 139104933028083) (lf 100067235512366)) (node (lf 127005875364007) (lf 1695949) (lf 3309861) (lf 128657491050586))) (node (node (lf 7305658333200028598407) (lf 32439284441139) (lf 106994141352965631956762658) (lf 3195245)) (node (lf 12013756563) (lf 101717107875993) (lf 1080994218401956012) (lf 126454038577176)) (node (lf 51129237069845) (lf 1745101) (lf 16712016057) (lf 117659958689846)) (node (lf 15637881001) (lf 102157552558725185994768402) (lf 3408183) (lf 131957099724906))) (node (node (lf 10403045515) (lf 133603213598867) (lf 1612345298024710182) (lf 3252619)) (node (lf 47832446984211) (lf 846779546229620890) (lf 13577380161132188991536) (lf 126454307012636)) (node (lf 319523) (lf 50033081294923) (lf 25636634718) (lf 131953878499386)) (node (lf 129205167038635) (lf 16443416787) (lf 3506497) (lf 129205167038635))) (node (node (lf 43433863536651) (lf 12685058197) (lf 136905372803241) (lf 3473791)) (node (lf 7896026202252887867526) (lf 8389107741) (lf 134156727894226) (lf 14362001443)) (node (lf 1368103) (lf 7315496973) (lf 3514795) (lf 126457662455886)) (node (lf 15906349229) (lf 2040023) (lf 3539279) (lf 15906349229)))) (node (node (node (lf 4764852231) (lf 62125695688721) (lf 120410617757850) (lf 3457383)) (node (lf 3422740499) (lf 3825655861) (lf 68726792478765) (lf 138548129792016)) (node (lf 120409073885339) (lf 1441222253529661472) (lf 139104933028053) (lf 117659421818926)) (node (lf 3288670247) (lf 1679505) (lf 3244331) (lf 138553095848026))) (node (node (lf 9740205152083657170950) (lf 32439284424723) (lf 133056343859362) (lf 3375473)) (node (lf 29139004497941) (lf 1531963) (lf 1974479) (lf 136349643374616)) (node (lf 103364630364300) (lf 56630687948871) (lf 68726792364093) (lf 128655075131446)) (node (lf 58827026571307) (lf 120410819158163) (lf 3359035) (lf 133057014022256))) (node (node (lf 13624369291) (lf 3825639475) (lf 1908841) (lf 3449251)) (node (lf 118207768879251) (lf 846779546229620890) (lf 1990771) (lf 136349911810076)) (node (lf 1368227) (lf 99739700883462732043010058) (lf 8658034801) (lf 13825065027)) (node (lf 6862972516324592599178) (lf 52232641470487) (lf 3227973) (lf 6862972516324592599178))) (node (node (lf 9731956871) (lf 31339772796967) (lf 59930564976683) (lf 85771570872336)) (node (lf 10268893333) (lf 139100906021037) (lf 133605831098546) (lf 15435874339)) (node (lf 30239724199943) (lf 1679501) (lf 3227913) (lf 136353267253326)) (node (lf 26941189349415) (lf 1745049) (lf 3424599) (lf 26941189349415))))) (node (node (node (node (lf 9518817198302440800262) (lf 1360113478899384334) (lf 52232909905947) (lf 3391835)) (node (lf 113811198697611) (lf 1396146674501828630) (lf 1630361895557480490) (lf 102264245534736)) (node (lf 50029725442059) (lf 1135011022429913244) (lf 68727329415221) (lf 16107462768)) (node (lf 88859811084653856798556166) (lf 1504245711217672206) (lf 3490073) (lf 128657222615126))) (node (node (lf 11208302727) (lf 7583703057) (lf 68725718491165) (lf 3359083)) (node (lf 10134659219) (lf 3825639449) (lf 110016824868412175078228012) (lf 100065759117336)) (node (lf 14698373275) (lf 680003) (lf 2039929) (lf 131953073193006)) (node (lf 7046897705) (lf 50033618231379) (lf 3457327) (lf 16643981413))) (node (node (lf 2885804043) (lf 92487031319405306755432466) (lf 958565) (lf 3539313)) (node (lf 954862087519248530) (lf 1414163272303001626) (lf 1892559) (lf 100066027552796)) (node (lf 1228942) (lf 127008023109831) (lf 16980541676) (lf 12482797626)) (node (lf 58827026554891) (lf 981902380739747986) (lf 3522875) (lf 138555109113976))) (node (node (lf 112710479126669) (lf 93091568025198314593337364) (lf 57731273269289) (lf 3375485)) (node (lf 12282159251) (lf 4094124061) (lf 1666395641519816754) (lf 12215148598)) (node (lf 1384611) (lf 120410416439435) (lf 3227907) (lf 15704342595)) (node (lf 7315234859) (lf 1540282755446259734) (lf 3244363) (lf 7315234859)))) (node (node (node (lf 1204363) (lf 11745419407) (lf 12765570287955624935450) (lf 3318163)) (node (lf 7600842263877932630150) (lf 100617327796375) (lf 15772442827) (lf 119856431841296)) (node (lf 10537361555) (lf 4094107681) (lf 68727329169461) (lf 16644333688)) (node (lf 100616656707719) (lf 1695947) (lf 3195173) (lf 138552827412566))) (node (node (lf 11208417415) (lf 1080961229026328720) (lf 1859683) (lf 3506539)) (node (lf 10403111059) (lf 8120639513) (lf 139104396091597) (lf 117657945423896)) (node (lf 1286173) (lf 696387) (lf 1693423836756607032) (lf 102266795671606)) (node (lf 15637749927) (lf 63228026216531) (lf 3277107) (lf 133056342933606))) (node (node (lf 5033517067) (lf 102816619585683) (lf 1612345848116297798) (lf 3506547)) (node (lf 30238247673863) (lf 103916399648923) (lf 1974385) (lf 117658213859356)) (node (lf 2214830097) (lf 126457663250566) (lf 139104597409980) (lf 12483076154)) (node (lf 90068884532266470469812234) (lf 7852433491) (lf 3408193) (lf 90068884532266470469812234))) (node (node (lf 43431850270731) (lf 16443154611) (lf 108807751488355205353373736) (lf 3383707)) (node (lf 14429642887) (lf 4094074909) (lf 134706483716275) (lf 1335363)) (node (lf 1482921) (lf 6241755211) (lf 3350935) (lf 117661569302606)) (node (lf 12684992683) (lf 118211594469526) (lf 3440975) (lf 12684992683)))) (node (node (node (lf 1105927) (lf 3288719401) (lf 120410617757850) (lf 3342691)) (node (lf 792713258540826760) (lf 101167352037526) (lf 1941613) (lf 131951059927056)) (node (lf 102814874558611) (lf 1441184869865881632) (lf 136905641320629) (lf 102266258800686)) (node (lf 127005875298439) (lf 1974479) (lf 3326245) (lf 131956025983066))) (node (node (lf 13745036271623) (lf 63225610018867) (lf 106994141370980030466244642) (lf 3244397)) (node (lf 14161240211) (lf 136901614297257) (lf 1135039063399170220) (lf 128653061865496)) (node (lf 51131384602653) (lf 1736908) (lf 136905574121656) (lf 119858981978166)) (node (lf 8560118009301034123400) (lf 120410953392339) (lf 3424567) (lf 133056611369066))) (node (node (lf 11476787339) (lf 6863008549520194945170) (lf 15504007335) (lf 3375481)) (node (lf 47832446984199) (lf 103366643826858) (lf 1657395039200706608) (lf 128653330300956)) (node (lf 352291) (lf 58829979639883) (lf 8658067577) (lf 133053390143546)) (node (lf 102816082649227) (lf 2007253) (lf 3522881) (lf 102816082649227))) (node (node (lf 43433863536647) (lf 16443220149) (lf 131957033582760) (lf 3506559)) (node (lf 1253401) (lf 95509714816837451367415836) (lf 134156727894194) (lf 14362632278)) (node (lf 30239724216359) (lf 1679563) (lf 3547567) (lf 128656685744206)) (node (lf 15906218125) (lf 1761433) (lf 3342675) (lf 15906218125)))) (node (node (node (lf 2617434119) (lf 3288702993) (lf 68725718605909) (lf 3506535)) (node (lf 5570224147) (lf 3825655849) (lf 59930564993069) (lf 85772107743256)) (node (lf 12550627475) (lf 1441222253261226016) (lf 139104933028021) (lf 119858445107246)) (node (lf 3825541159) (lf 16174915729) (lf 3309867) (lf 15435874405))) (node (node (lf 83572548509830) (lf 63225878470707) (lf 133056612294818) (lf 3408241)) (node (lf 46731190542357) (lf 33539064487979) (lf 1974447) (lf 138548666662936)) (node (lf 103364630315148) (lf 47834057990151) (lf 14020102025498824900700) (lf 131953610063926)) (node (lf 32438613270539) (lf 133605361377491) (lf 3391803) (lf 136355548954736))) (node (node (lf 13624500363) (lf 4094074931) (lf 66528037642343) (lf 3473785)) (node (lf 10268893319) (lf 102816283967642) (lf 64329148555315) (lf 138548935098396)) (node (lf 1400995) (lf 99740291233316286277107722) (lf 1056889) (lf 14362001475)) (node (lf 8633859947400709554314) (lf 47834326425623) (lf 3260741) (lf 8633859947400709554314))) (node (node (lf 11745239183) (lf 31339772796951) (lf 58830516477995) (lf 9663963152)) (node (lf 10268893321) (lf 139100906021021) (lf 2007157) (lf 15436374118)) (node (lf 56628540203047) (lf 1695823) (lf 3457297) (lf 138552290541646)) (node (lf 26941189349391) (lf 2039961) (lf 3473751) (lf 26941189349391))))) (node (node (node (node (lf 1138823) (lf 1360112928808026126) (lf 52232909840411) (lf 3440987)) (node (lf 11745222791) (lf 1396146674501730326) (lf 15906726115) (lf 9664225296)) (node (lf 50031738724379) (lf 1135011022429847708) (lf 64329148440629) (lf 16241279011)) (node (lf 88859811120682653817520134) (lf 1504253957890457614) (lf 3522841) (lf 131955757547606))) (node (node (lf 10134610055) (lf 97318524526737) (lf 6376087639) (lf 3391851)) (node (lf 10403094675) (lf 8120639541) (lf 110016824881924623227781164) (lf 102264782405656)) (node (lf 120409073868947) (lf 811075) (lf 66528306077753) (lf 133052584837166)) (node (lf 11879653543) (lf 63227757764691) (lf 3506479) (lf 16912449637))) (node (node (lf 5033287691) (lf 102816619602099) (lf 1892455) (lf 3359091)) (node (lf 1237015) (lf 1414163272302936090) (lf 1892527) (lf 102265050841116)) (node (lf 10335993998) (lf 118211393151111) (lf 139104597409980) (lf 113262180548666)) (node (lf 58827831861259) (lf 1089988771796639890) (lf 3277117) (lf 58827831861259))) (node (node (lf 918820095555379338) (lf 12416622771) (lf 66528037642313) (lf 3391869)) (node (lf 14429642899) (lf 8389107771) (lf 1666395641519685682) (lf 12482723875)) (node (lf 1417379) (lf 129207314768011) (lf 3285391) (lf 16107044931)) (node (lf 4094042157) (lf 12617996332616565440534) (lf 3342667) (lf 4094042157)))) (node (node (node (lf 1335435) (lf 792729753094504590) (lf 12765570287405265141786) (lf 3514795)) (node (lf 10035244966473436872716) (lf 828762948696850582) (lf 15772442795) (lf 9664503824)) (node (lf 10537361547) (lf 4094042145) (lf 112434528969722038816768052) (lf 16912449571)) (node (lf 127005875314855) (lf 13893197967) (lf 3227941) (lf 14630559834))) (node (node (lf 13355901063) (lf 1080961229026295952) (lf 63229100089443) (lf 3539307)) (node (lf 12013723795) (lf 101717107974297) (lf 139104127393965) (lf 119856968712216)) (node (lf 33537319477275) (lf 630857) (lf 1693423836756508728) (lf 12214362166)) (node (lf 12416589993) (lf 50033618214931) (lf 3424565) (lf 136354877866086))) (node (node (lf 9597722763) (lf 133603213631667) (lf 1612345848116297766) (lf 3277173)) (node (lf 47830433718279) (lf 103916399583387) (lf 62129722695729) (lf 119857237147676)) (node (lf 2214797329) (lf 7047028807) (lf 139104597409980) (lf 126456320278586)) (node (lf 102816082665643) (lf 7852499029) (lf 3440961) (lf 102816082665643))) (node (node (lf 43431850270727) (lf 12685090997) (lf 136905372803303) (lf 3408255)) (node (lf 14429905047) (lf 8389107765) (lf 134706483585203) (lf 13825064995)) (node (lf 1482925) (lf 7315497035) (lf 3449251) (lf 119860592590926)) (node (lf 15906218155) (lf 1761493) (lf 3457359) (lf 15906218155)))) (node (node (node (lf 1543626759) (lf 3288719377) (lf 14698561690) (lf 3359079)) (node (lf 1204243) (lf 100617260679318) (lf 68727060930667) (lf 133050571571216)) (node (lf 120407060603027) (lf 1441222253529727024) (lf 139104664576213) (lf 11677491246)) (node (lf 8486285992611741450374) (lf 1695889) (lf 3162407) (lf 133055537627226))) (node (node (lf 22541666230281) (lf 32439150206995) (lf 133606435250403) (lf 3342701)) (node (lf 14161436819) (lf 136901614297241) (lf 1974507) (lf 131951596797976)) (node (lf 86321998758028) (lf 1630279) (lf 2072701) (lf 12214640694)) (node (lf 1400875) (lf 133605092925651) (lf 3473719) (lf 136355146301546))) (node (node (lf 13624270987) (lf 8929043885775664726162) (lf 127008828350631) (lf 3408249)) (node (lf 10256632912558071889926) (lf 103366643826842) (lf 1657395039200673840) (lf 131951865233436)) (node (lf 417827) (lf 50033081278475) (lf 8658067569) (lf 136351925076026)) (node (lf 129205167055019) (lf 1745045) (lf 3547567) (lf 129205167055019))) (node (node (lf 9731956875) (lf 16443154581) (lf 136355549880488) (lf 3539327)) (node (lf 10330428900450345598996) (lf 139100906021045) (lf 134156727763122) (lf 14630469667)) (node (lf 56628003282983) (lf 15906480331) (lf 3383707) (lf 131955220676686)) (node (lf 8707709976289488486540) (lf 16711868569) (lf 3359063) (lf 8707709976289488486540)))) (node (node (node (lf 4764917767) (lf 7583703085) (lf 51133398294557) (lf 3539303)) (node (lf 3422773267) (lf 3825655833) (lf 68727060930637) (lf 10200834072)) (node (lf 14698111123) (lf 11806492700915523780640) (lf 1117027414004367540) (lf 11677769774)) (node (lf 2751782921) (lf 1974417) (lf 3359023) (lf 15704342629))) (node (node (lf 92369178402950) (lf 63225610002451) (lf 827491) (lf 3441009)) (node (lf 46732801155093) (lf 33539064422427) (lf 1925351) (lf 10469269532)) (node (lf 10335993998) (lf 56630151012359) (lf 14020102025498824900668) (lf 133053121708086)) (node (lf 58827831877675) (lf 120410953375891) (lf 3440955) (lf 138554572243056))) (node (node (lf 86321394720907) (lf 7852171315) (lf 62129454243913) (lf 3539321)) (node (lf 12282175639) (lf 1548349) (lf 64329148424243) (lf 11677319203)) (node (lf 1466531) (lf 120410416455883) (lf 1056881) (lf 14630469699)) (node (lf 8633913990596238000266) (lf 52232641372183) (lf 3293509) (lf 8633913990596238000266))) (node (node (lf 13892722831) (lf 31339772698647) (lf 1630362445917470794) (lf 10939924496)) (node (lf 12416393365) (lf 139100905906333) (lf 68727597867123) (lf 15704342563)) (node (lf 56628003266567) (lf 52232104534031) (lf 3490065) (lf 119861129461846)) (node (lf 25841409253391) (lf 136353804877976) (lf 3490135) (lf 25841409253391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a02252c4430949 0x135c3e3c2250432 0x185e33686168f93 0x196c2d147cb8b96) (w 0x1f3e33685ca8f9b 0x17523e8c0ad05ad 0x196c32c45d58aea 0xc723eac5cf0fa7)) (q (w 0x19b42cf47d7844a 0x1f6e22e85288fb3 0x15cc3eec6750aa5 0x15dc33585528ae7) (w 0x19523f0c6550fbf 0x185c32a47e38cda 0x1f9e33685ba8fcb 0x58c2ef860d0b25))) (q (q (w 0x1f8429645df8662 0x1fae2b8861a8fd3 0x6a414947ed88a6 0x1fc63f087da8fdf) (w 0x16c22cfc7cf0b3d 0x37c14947e38fc6 0xa6414947f38d5a 0x1fde1de84128feb)) (q (w 0x18ea3fcc3750669 0x1ff633587fb8cda 0x11743ffc55309ae 0x13ec22b82969003) (w 0x48c20c445784a2 0x15fa402c3651007 0x5f4100457f8c1e 0x202612782d4900f)))) (q (q (q (w 0x19da405c2190639 0x1b6a406c5530aea 0xb9436b480f85ca 0x1f2622e87c89023) (w 0x4a409c1c30405 0x16aa40ac15f04a6 0x58c121858b0cc2 0x16ae07781468487)) (q (w 0xc5a40bc2a10505 0x9c4291481985ce 0x8042cf88189037 0xba429f481d8432) (w 0xfa40fc5550a16 0x1f9c2e54821804a 0x105c1e887f89047 0x144c27b48258832))) (q (q (w 0x20a60708144904f 0x1cca415c0e10281 0x20b60a080df01c2 0x4a417c08b0285) (w 0x20ce04088318dea 0x17c241ac6430bdd 0x169e2d385f18c1e 0x17322b7c56f0b69)) (q (w 0x180a41bc6670cd2 0x19a42de46038cda 0x1be637c80129073 0x4a301c6030cc9) (w 0x1ba400947118e22 0x20ee086810f0dd3 0xcd241ec6710aa5 0x21061fd883f8726))))) (q (q (q (q (w 0xcd2406c80d0b71 0x10ac3bf43f187e2 0x21043b648438852 0x211e2138429108b) (w 0x212637c80830edd 0x814425c5710b49 0x109c39a484d8ba2 0x48c009484f8e66)) (q (w 0x10ac37a877f023e 0x19b42d848518852 0x214e3ea852c8b63 0xa1c42ac5b10b95) (w 0x216611882c490af 0x17ea42dc7f90825 0x19b42fb485d8cb6 0x1b9637280128bef))) (q (q (w 0x169442fc6430ce5 0x218610285a58aa6 0x17b22d4c5750b51 0xa843c5486390ba) (w 0x19a433348658e66 0x21a615b829290cf 0x484435c0830285 0x21be420873090db)) (q (w 0x16b2438c1210025 0x9162c882450ace 0x16522b3c6f502e1 0x50a2b6c1630ada) (w 0x3640a045958102 0x21c2439c11d0b5b 0x16416a46f58dea 0x15416e487185ae)))) (q (q (q (w 0x21de092814690eb 0x21e60ad815f052d 0x494090811d0df1 0x21f6040814690f7) (w 0x16ca43fc08b028d 0x220616285b39072 0xc6a441c51309e9 0x47c0a04885909a)) (q (w 0x222633685e8910f 0x17e4302c6690c09 0x1df41ca87be9117 0x16d63e685b4911b) (w 0x1e421b2c3650825 0x223e3d687cd875a 0x224617382e50db9 0x154c18d87cf0cd5))) (q (q (w 0x1b4a449c2f30f9f 0x1d5244ac74f05ca 0x1caa44bc6d905ca 0x1ee244cc6c305e6) (w 0x114244dc6d505e6 0x1b84009489d88ba 0x21e643c80128dc3 0x312378c6f10025)) (q (w 0x56c0cb40c584d6 0x9ae3078674832f 0x189233ac5710c81 0x16ec16346258cda) (w 0x85c18e45bb8aee 0x192e32d864a913f 0x19b432348a18b7e 0x1e42452c5cb1147)))))) (q (q (q (q (q (w 0x14ba453c73502fa 0x9bc16b48a98caa 0x4940a148ab84ce 0x22be41182c4915b) (w 0x19842b048b18632 0x58c002858b1167 0x22de0dd81c5116b 0x14b2324c6690c91)) (q (w 0x154432385770caa 0xa143f1852c8aef 0x15442bb84e707b6 0x15de15087b687b7) (w 0x191e101859f0635 0x15862b185610009 0x139a2b1c8670c79 0x19a42d0463d89fe))) (q (q (w 0xa8435d47e38b7a 0x208c16348b9853e 0x154417383191047 0x1d5c0e187289177) (w 0x22fe0928416917b 0x15022bac5750b89 0x31c0a345c589fe 0x230e0be84529183)) (q (w 0x51221dc1610875 0x15c42db48c58112 0x232624a853e918f 0x232e11e84ff07b5) (w 0x22a2466c2a10639 0x117429748a988ba 0x17a63fd85e8919f 0x15c42e847fb89ae)))) (q (q (q (w 0x234627e85448ae3 0x22c62a882e51161 0xc742b8c5710c81 0x13f416f85488c83) (w 0x2356254854491a7 0x13a246bc23d1161 0x2c40a048d9847a 0x23761ea851e91b7)) (q (w 0xc6442ac8550509 0x234624a88d091bf 0x13f42a448e189c6 0x16ce2d982c291c7) (w 0x186a315c6430c55 0x9d428f48c7918e 0xb12472c54b0a8a 0x70c24148e7847a))) (q (q (w 0x189e334862691d3 0x1212475c3d3078d 0x12542a548ed885e 0x23c62ba82c291df) (w 0x1b82479c4ff0ef9 0x1f5a47ac0890116 0x49c1e347d78aa2 0x1a5247bc4190826)) (q (w 0x86447cc725042e 0x1f1c47c48fb83f2 0x23f62a888ce91f3 0x18ea47fc4970a85) (w 0xfbc19a45f78bee 0x240e1a683ec9203 0x1862482c49709a9 0x1fbc0cb49078cb6))))) (q (q (q (q (w 0x24261ea83348fdf 0x8021a3c34707d9 0x5ac15c45b58b6a 0x124c25f843a9217) (w 0x24361c989008877 0x14b2487c2690601 0x5ac116491189fe 0x238423f422d845e)) (q (w 0x23862d8863a845f 0x231e22888c7050d 0x20c2224c44909a5 0xa5a489c6f9084e) (w 0x50405989158fde 0x1a84009491781ca 0x246631d84d48d43 0xcc400288b30bb1))) (q (q (w 0x2e401c80350bb3 0x52407b80f9017a 0x131c26184389167 0x8cc11d88b49237) (w 0x1dec2148798923b 0x5960b28012923f 0x248637c84290de1 0x1cc2491c0770285)) (q (w 0x1aba492c7350852 0x13d2493c6ab0852 0x93c14b4929885a 0x24b619983fe9257) (w 0x210c3b784270ed9 0x1bc42158830925f 0x24ce0a080271263 0x151249ac24f05b9)))) (q (q (q (w 0x136419a893787aa 0x10ac3c249398732 0x10ac344493b8eea 0x10ac38d493d8d16) (w 0x10ac3bb493f8e32 0x109c3a549418f0e 0x41c36649438e92 0x85c49f49458efe)) (q (w 0x251e47c84bb127a 0x12ec34482170e31 0x109c3c8494991f2 0x109c38e494b8f06) (w 0x109c357494d8e36 0x109c3ca494f8d5a 0x2c407949518f0e 0x2556041814492a7))) (q (q (w 0x105a4abc3610831 0x22bc18d49598772 0x9161228162915f 0x1fa24adc24f09f5) (w 0x1814337495d89fe 0xd4c1ab85d892bf 0x258e21b84f292c3 0x105c209805b06d1)) (q (w 0x1564179831892cb 0x9b4277851e92cf 0x1574429831889df 0x25a609282d690a7) (w 0x13a24b5c55f0aa5 0x11fa4b6c4850582 0xe942ec496f892e 0xfec19a43af875e))))))) (q (q (q (q (q (q (w 0x25c61fc83348bb3 0xb524b9c3990669 0xfb213ac26d04ea 0x19bc2a94975868a) (w 0x15ce2b9860a8cdf 0x13d24bbc2ad0a5d 0x4440a14979849e 0x25f6089814292f7)) (q (w 0x154a406c80d0509 0x17bc321897f8ce6 0x154c13585fe9303 0x19a6334866e84d7) (w 0x14f629e86678cce 0x260e0c682b30529 0x4f22f0c5e10661 0x217c30d41f583ea))) (q (q (w 0x14ba30dc44d0aa6 0x1c9422e844d0fca 0x183c2ff485f8e42 0xf5424384f28bff) (w 0xb242ba8676930b 0x175c2dc49878aa6 0x262602b81428b73 0x262e06882a31019)) (q (w 0xcd24c6c2eb0589 0x65a4c2c98506f2 0x263e1488293005a 0xf824c8c1130d85) (w 0x19c44b5499384d6 0xa8c29786590cb6 0x19544bb46598e26 0x25ae2a9866b0cda)))) (q (q (q (w 0xcd23fec7fd0aa5 0x25de4c2837907a2 0xa4a4c2c45d0899 0x92427a49958162) (w 0x176c19849978a2a 0x16f633485bc8bb7 0x22cc3404669858e 0x266e28985449333)) (q (w 0x5124cec5570e56 0x26861f2899f818e 0x1c744d1c3610825 0x6b60d68474934b) (w 0x19c432d85fb1341 0x190c2f7838900d6 0x1c842a9833b0ce6 0x24fc4bb8725133a))) (q (q (w 0xfcc38d84c10e32 0x13f421684f28bdf 0x195430c87db089a 0x19ac338866d0cb6) (w 0x148a2fdc45d0ab6 0x186627984fb04da 0x1ca42ad82ad10bd 0x14dc30c842d0e4a)) (q (w 0xfb407786588cd7 0x156c214866b066e 0x1c84392872908ba 0x1c641fa86a3134a) (w 0x19662f783350982 0x130438c833b0c35 0x1ca422e855b084e 0x186421687210e4a))))) (q (q (q (q (w 0x196438d85ef0a6e 0x14a230dc335134a 0x130438c84290fc2 0x156c4bb854509fa) (w 0x1c942f7872908ba 0x17be30d872b0e42 0x1c722fdc5fb0aa5 0x12dc19a89a30bde)) (q (w 0x182e307860a8bdf 0x186e2f7833312e1 0x196639087f10e49 0x17ea335c3ef0bdd) (w 0x12dc38c87250676 0x19ac38d87210982 0xb122fdc61b0e52 0xfbc49f45bd8b7a))) (q (q (w 0x19b60a588b08cd7 0x17bc2fd84c10cd5 0x19ae28b85448bf7 0x1ca42fd85550e56) (w 0x17be4bb85ef0c36 0x17ee2a9895f0815 0x17ba30dc33b0705 0x19c61e885ef897e)) (q (w 0x512339c1030281 0x1a8a42fc14100a6 0x2340a3495f87fa 0x3405880b50736) (w 0x19c419a83c50012 0x1a8a338c4c10bde 0x1ca422e83f512d6 0x10a4392872107e6)))) (q (q (q (w 0xa7c18e496b8e3a 0x12dc4b586709343 0x264a338c4c10e32 0xef438d893f0676) (w 0x1c842f783a30ce2 0x1ca22f7c4c10e32 0x1c942f7899d0ab6 0x20822f7c977096e)) (q (w 0x2a406246718356 0x3160b084388153 0x10f212cc15f04b1 0x57c12b443982c2) (w 0x76e0ae81da84af 0x7720efc15d03bd 0x56c0cc41dd82ba 0x9560af82548333))) (q (q (w 0x246a21ec08311e9 0x5540e5482182c2 0x1f6e2ad87da8397 0xd6a1aec32306b9) (w 0x5540e6435b8646 0x11ae220846a839b 0x1442236c44108d9 0x11142874511888a)) (q (w 0x60e0a981828a1f 0xeca253c443094d 0x5540e443b3864a 0x61e0a981868393) (w 0xd0a0c2c1530309 0x56421943438642 0x10c60ac84308867 0x260a21ac1590869)))))) (q (q (q (q (q (w 0x55c12148f581c6 0x20762af881c8487 0x258245bc155116d 0xc941d7491b8646) (w 0x224e2ac8892875f 0x122b4c5690009 0x1594002456b8ad6 0x15962c58162800b)) (q (w 0x58a2c5c58d02c5 0x16440b1458d8b1e 0x58e2c981628b1f 0xcc2132c5af04c9) (w 0x19dc2a943318bba 0x160e32d85828aa7 0x15f2132c65b04c9 0x183c2c2457d8c86))) (q (q (w 0x161e2eb85868b0b 0x165a2c8c6610c21 0x19842cc45938cc2 0x166633186328b2f) (w 0x15ea2c5c6630b15 0x194c002457b8ca6 0x1636329858c800b 0x163a2d7c6530bb5)) (q (w 0x18e4198458f8c72 0x162630685888663 0x15aa2b4c60d0ad1 0x56c009456b8b92) (w 0x5a60b4801282b7 0x4a0b0c1610025 0x57c009415d82ba 0x59e0b3801282bf)))) (q (q (q (w 0x4a2e4c6ed0025 0x1c2400945d78dfa 0x177638280128bb7 0x4a306c6c10025) (w 0x1c04009460f8e1a 0x4e33f80128c23 0x5c2005c00b02e1 0x440b8400f801e)) (q (w 0x5c619384328023 0x10d2218c3270861 0x10fc0b84433864e 0x10c621f843082e3) (w 0x13ba219c43f0865 0x156440c443587a6 0xe6c2ad87c889df 0x17be25f85ee8c67))) (q (q (w 0x1c6430dc3550c35 0x190e1ea84f28c73 0xcd41e885ef018a 0x17ae30285ea8ca7) (w 0x263231cc3950c71 0xc2c295465b820e 0x219c32a84d30a7e 0x25fc33787df0cea)) (q (w 0x9601281968cc3 0x57a331c029052d 0xc6233bc00f0016 0x12b42a2467f85ca) (w 0xf1405b84f48d83 0xe641c984ca8ddb 0x196421487188dfb 0x3ca32cc3990726))))) (q (q (q (q (w 0x2c448a4701804e 0x7b418447058012 0xb5c0f681dc8e13 0x3405a870d85ba) (w 0x20663ef85ca8f93 0x13524b0c7fd09a9 0xb9c4b5c31b0ae2 0x260e1b1841892ef)) (q (w 0x194e32985ef0df9 0x13ea37ec8630715 0x103a431c4f507a6 0x40c0a1498d9116) (w 0x13524cec06b1327 0x12e439249a5844a 0x1c624d4c96f134f 0x26a439549ab898a))) (q (q (w 0x18ac23f84950a8a 0xf541aa842d12fe 0x1c8c1be89650e3a 0x26a62f78653066a) (w 0x1c944b7862b12fd 0x26a44d549ad8e46 0xf4419a86430ca6 0x7cc2594643866a)) (q (w 0x26be2a285491353 0x10a41db89650e39 0x190c2628719127e 0xede19a86530bde) (w 0x190e1cb87c709a9 0x41c2a186030819 0x4da301c2eb0842 0x26c60878143009e)))) (q (q (q (w 0x26ce07580e502c1 0x26d617385710635 0xc723fec7fd09a1 0x161c4cc49b79032) (w 0x1b8431782a31246 0x3bc073896f0e26 0x5042168027018e 0x40c08286190286)) (q (w 0x1c7c204840d0746 0xdac19986df0e2e 0x30a082c7290a6e 0x4dc09d80a504e6) (w 0x21c40ee42738282 0x26662b5861490e3 0x7724c0c981070d 0xf1430c49b980aa))) (q (q (w 0xffc4d68873085a 0x17bc20083b70666 0x52c4b546198a6e 0x125c1cd87c705e6) (w 0xedc30c895f0e46 0x1c9424b86030e2a 0x412301c5ef0e46 0xfcc1fa86a30ae6)) (q (w 0xd5439284210c06 0x4162f783b70e46 0x18540df81a30ad9 0x120c40f84d509a2) (w 0x189c433863b02e2 0x19bc3ef89ad0e2a 0x1b7c38f87290c32 0x125c329844709b6)))))))) (q (q (q (q (q (q (q (w 0x15ce2f787230e4a 0x1c543e3814f12ed 0xff435182730222 0x103a301c6810e4a) (w 0x1ac1d183870bd6 0xd24076814507da 0x40c087810d0dc2 0x180c2b983f504e6)) (q (w 0x414361839b06f6 0x125c1db83330ca6 0x17bc39183550e4a 0x14ba082c6531356) (w 0x180e18e85738faa 0x41608284b90ca5 0xeba30cc3a309ed 0x40c460481f8672))) (q (q (w 0xce41d7840f07c6 0xe0c035801b00da 0x18142f885ff070e 0x1c6433787dd06aa) (w 0x1c7c1cd83930d02 0x2306391836b0dbe 0x25de38d83b70bde 0x1fa24d6c3791335)) (q (w 0x1ac0a249bb8546 0x22240778387137b 0x1f1c0a7831b0b96 0xfd435189bb0e26) (w 0x1c6427e82df06aa 0x1a042a2854b0e4a 0xe6c1bc83990726 0x25dc39485ef0e46)))) (q (q (q (w 0x26b41db81050e56 0x4161db81050e56 0xa4a494c2311251 0x1fd24bbc25101ca) (w 0x11a412147f58462 0x14a413e809b04b6 0x1f7c32a83e30fd2 0xb7c16287dd0bfe)) (q (w 0x1cac2a2854b09fa 0x18ec26a84970932 0x1c5433787df1072 0x136c38f87c7024a) (w 0x41438e85ef0e46 0x125c4b0427d8206 0xef413e871a92c3 0x104c20c87250746))) (q (q (w 0xe6c1ba83790732 0x1ca41db81050e3a 0x13f416f885284fb 0xb9c08d87149377) (w 0x46e4b383190d86 0x46c4c8c14b1321 0x69c148411b855a 0xc6c0898898834f)) (q (w 0x19142ea895f029e 0x1c9447c849709aa 0xdd41cc86810832 0x226639587230736) (w 0x257e08183a3082d 0x22624dfc3750825 0x41438e827d135a 0x26aa082c3b70bde))))) (q (q (q (q (w 0x24fa13ec71d0852 0xd241f645ef898a 0x47c37080ed1133 0xef420b841306c6) (w 0xedc082827d0bde 0x194c4d3855f0ca6 0x138c32585ec820b 0x1bc19f838884fb)) (q (w 0x17b640c8318876f 0x150432d84df0815 0x194e16f87ce8bdf 0x103a32dc2ad12b9) (w 0x246c2b083870086 0x1c6406580cf0aca 0xf8c10f822308ce 0x140418b84d10c86))) (q (q (w 0x18ec30285f10bfe 0x19bc3ee87e90b96 0x1b7c38b871f0fbe 0xb7c24a82ad075a) (w 0x196c39585490a8a 0x1a8c1ea87250796 0xcd41f7871b07f6 0x140639481050e4e)) (q (w 0xcf4321c3391235 0x10bc27f827c867b 0x1c8c390872b0c72 0xeb425b84b91272) (w 0xfbc08287270e36 0x9f62808729066a 0x17f2280c9990861 0x10bc1f0847f0c56)))) (q (q (q (w 0x18e61d683550676 0x106236fc07b0289 0x206408d471f824a 0xb7c4c885ec8237) (w 0xab408d872b0a92 0xfec1ea86a3082e 0xcd413e871d07a2 0x3ac0a2411b8e52)) (q (w 0xab446b871304fb 0x1c9c1cb86810292 0x1b0c49f8729020a 0x44c3708715087a) (w 0x1a8c0818125023e 0x253449f841706ca 0x46c1f783d107f6 0x1ac4cf411b866a))) (q (q (w 0x128424f85de887b 0xab41738852893f 0xcd41fc811a8d03 0x1b8628d89ae8d87) (w 0x26461a881030831 0x17ba4ccc2e70f9d 0x135a2f7c421020e 0x1c124d3c31d0ae2)) (q (w 0x3ec09b4705816e 0x19d431949ab8282 0x4ec05380c29383 0xac1f649c3827a) (w 0xfd432d86a2938b 0x1c6c25f88c08cb7 0x13fc32d86c30cb2 0x196639481050e4e)))))) (q (q (q (q (q (w 0xccc47283790d85 0x196439586c3020a 0x1ac09f46598e3a 0x15b431b48c18206) (w 0x272649b88e4938f 0x10c228cc51909e9 0x3c444c49cb8c26 0x2736173853e9133)) (q (w 0xdb61b8836d08fd 0x5021b8c56d0c45 0xbec0ee49cf824a 0x9a412b49d185ba) (w 0xb744eac2d913a7 0x27662e5831c93af 0x276e20c80b5078d 0x277619983611346))) (q (q (w 0x25ca4efc6590236 0x273208dc11b0666 0x13fc08d8725092e 0x19bc43387290e4e) (w 0x1c5439589df0e46 0x13dc08188588237 0xaac2774715882e 0x41408d48598446)) (q (w 0x273619d83e08237 0x1b0c199837511ed 0x1f2208dc11b0cb2 0x41408d4659816e) (w 0x1f2619d83e48237 0x25ca47bc4bf0e41 0x196c08d49df87de 0x414394872b0e4e)))) (q (q (q (w 0x196e1d184e68237 0x2392394c3510831 0x1b0c4f0c3790666 0xda420c411b8236) (w 0xf1c00680b513c7 0x41408d49e592ca 0x279e12782908237 0x27a63f488d30631)) (q (w 0x72a4f5c4fd0a69 0x8ba2cdc58d0b36 0x105c20c83a306a2 0xa541338258845f) (w 0x3ac0ca89ed852e 0x27c614c853493df 0x104a0edc05903b5 0xb9c18c49db93b6))) (q (q (w 0x45e08b841693e7 0x14d24fac2e70635 0x15224fbc51d0562 0x124a4fcc51d05ee) (w 0x255c255854b059e 0x2cc12b42cf86c2 0x7224fdc2d505b2 0x138a4fec5650b2e)) (q (w 0x276a4ffc83d0c96 0x1c741fc8a018ff2 0xa5a501c11b07e6 0xccc3614a05849a) (w 0x26d64da84d68d87 0x2732503c02f0695 0x9ae13589cd875a 0x280c1f9871b11ee))))) (q (q (q (q (w 0x19ca47bc11b0e4e 0xf8c2078a09818e 0xd543ee85ff0c16 0x1c6c1d688f70e46) (w 0x46c3938a0307e6 0x93c0e982d48237 0x280e1e184fa91ef 0xb5a505c1f30a91)) (q (w 0x1bb42794a0d849e 0x46e082811a8ddb 0x50a2f7c2eb0bdd 0xd7c4ed4a0f80fe) (w 0x13a412f851086bf 0x1b8419a44e389c6 0xd7e199835e8dc3 0x284619a84ab11c9))) (q (q (w 0x284e10f82230ad9 0x5e62318179089d 0xb7212dc25b0485 0x1f842974a1584a6) (w 0xeee1dd84168fc3 0x45a50bc1c70909 0xf441e441178786 0x2d405689749433)) (q (w 0x19362ff864c92eb 0x239619984ad11c9 0x15242a283791351 0x286e19984b29353) (w 0x4fa50ec3ad07c5 0xeb41f04a1f821a 0x288e27f88529443 0x22a2512c0e50281)))) (q (q (q (w 0xfcc4ed48a98fbe 0x1c64361883e944f 0x8c4148411b8236 0x28a62ac811a8d87) (w 0x46c49c855f0e49 0x25c208dca290e56 0xf5429047258726 0x512395c5350a43)) (q (w 0x142424f4a2981be 0x165c0e645098a16 0x75416c4a2b8aca 0x28be08686e4945b) (w 0x1d02518c2e50f9d 0x75c16e4a33855a 0x28d640c84ee83af 0x127a51bc2eb0a85))) (q (q (w 0x28ba51cc46708d2 0x5343624a2f821e 0x28f60ec82dc9477 0x159251fc5711209) (w 0x27d2520c213042a 0xc62411c2e71046 0x58a521c2e1054a 0x106a522c213042a)) (q (w 0x9a416e441b824a 0xf442794a4785b2 0x292e21b8a4987aa 0x1522526c3d10789) (w 0x28c1214a4f84d2 0xcec37e89cc94a3 0xeb44c689cc8dfb 0x103c44583e0931b))))))) (q (q (q (q (q (q (w 0x48408e86e49117 0x295612982d694a7 0x180e10c845d0c05 0x1f9629787e508a1) (w 0x29e09d80a70279 0x92e125851509e9 0x4dc09c81f100d1 0x2bc013815e8a2b)) (q (w 0x29662d4820294af 0xb942a8829f11bd 0x296e42b831c91bf 0x95252ec0af02bd) (w 0x297e27d84f304da 0xb9414f88570631 0x39c44348578aa2 0xefe1df8902910f))) (q (q (w 0xa12530c211041d 0x9b427d4a63853e 0x22d2532c3bd09e6 0x95427d4a6783c6) (w 0x275a532c3bd14ca 0x28fc4fa4a6983aa 0xa7c52d4a3f844a 0x1f8e3f182c694b7)) (q (w 0xc6a42bc14b10ad 0x1f5a535c2e5029a 0x22413e4a6d829e 0x29be073814084fb) (w 0x29c635680e70d41 0x13a2539c1230285 0x9641494a758746 0x27b40cb816d0352)))) (q (q (q (w 0x29de10c8200832f 0x5de0bf81771169 0x1a12450c8a109cd 0x192427348b58436) (w 0x29ee2d4820094f3 0x268253ec23d0505 0x167c10049a18432 0x172c2d8828294ff)) (q (w 0xfb4015834c9503 0x65c01489ec869b 0x2a1610b89f49507 0x2a1e08f80b1028d) (w 0x20c2544c1130831 0xb5a545c0eb01ca 0x3407949d193a2 0x5cc3614a8d800e))) (q (q (w 0x16a42ba82010586 0xa440758a5c8d87 0xba41614a8f852a 0x34452d42e98466) (w 0x1be2548c14f0aa2 0x812549c0d901ba 0x13043c94a95937a 0x13144a54a978386)) (q (w 0x2cc0a0494b82fa 0x152a54cc0e50526 0x3944894a9b895e 0x13fc3cd491381d6) (w 0x172c5354a9d8f2e 0x1ac2a882050fb2 0x21ec4a1807f0d1a 0xa5c0b9810d0d9e))))) (q (q (q (q (w 0x210c42481410166 0x244c0a28089084e 0x1fc3468217125e 0x109c4978913028a) (w 0x53454b8646953f 0x4344a186cf05ca 0x1ac044884910f6 0x210c2a881450282)) (q (w 0x2a42421c217125e 0x210c549894f1296 0x213c213892f042e 0xe5c3464843953e) (w 0x109c49788431093 0x252e11e88de9087 0x1592548c4c5125d 0x2e426a85610946))) (q (q (w 0x3e407b80350176 0x14fa05cc5511166 0x174c3eb44a3892e 0x1bdc3c780b90b0a) (w 0x20c4cf80410ebe 0x524213892f1086 0x17543eb40b98436 0x2e60a480b90c8a)) (q (w 0x1e623c7c725125d 0x109c05c878f055a 0x173c2c180f88173 0x267c2a88a6b0552) (w 0x1c0a1887b1286 0x2e401b821b0292 0x210c04184bb12a2 0x109c424892f084e)))) (q (q (q (w 0x210449740b9925e 0x2e621380b90d5e 0x1b3c0a4c10f0285 0x24bc42180830172) (w 0x1f5447e40b9884e 0x1e3e2a882ad063a 0x24bc05c84c91299 0x210e21784e48173)) (q (w 0x1512424c51312f1 0x144c19a88fd8956 0xcec1c449439492 0x16962d28206929b) (w 0x2a4e4b8812512ad 0x1efa54bc1110281 0x155c2684a9f8abe 0x1eac19d838a89a3))) (q (q (w 0x49416c4aa18eee 0x23c647885529547 0x15a42ce4aa585ce 0x49416e41c98392) (w 0x2aa60438144954f 0x47c2d64aab81ba 0x83c2638198955b 0x17ae2f583868333)) (q (w 0x206a557c12105b1 0x51a40dc4f510c6 0x5a2558c0d9023a 0xa5a559c081010e) (w 0x9bc16a4ab58166 0x2ae617d89fa956f 0x7bc25984bd03b9 0x151255dc3330a96)))))) (q (q (q (q (q (w 0x21c0a34a0b9416 0x116425f8438957b 0x2ade1338ab6957f 0x6be0d781a9041d) (w 0x512560c8990699 0x574561c2970052 0x37c02c811d05a2 0x2b1641084f485a3)) (q (w 0xe0a563c4c71205 0xd541c34ac986aa 0x2b360868a6e9597 0x240a567c37b0279) (w 0x4745374ad18782 0x2af60768abc94df 0xb72569c0ef10f1 0xddc4804ad5816e))) (q (q (w 0x1dc03d887895af 0x228c2734ad981de 0x2b76479877895b7 0x4840a1805505b1) (w 0x12dc25c80c495bf 0x50c52b82d695c3 0x2b8e289854694af 0x295a572c42f0e71)) (q (w 0xbdc16a4a5795be 0x186627e861895bf 0x105a573c20b05b9 0x2a0418b4ae991b6) (w 0x2bae1cd83349503 0x14840d6c1ad0a69 0x2bbe22e84d295db 0xd544c04af18432)))) (q (q (q (w 0xd5420649818852 0x155c24b87fc95e7 0x14cc0d984768ffb 0x80c02182c68367) (w 0x2bd60e187d90fce 0x81257bc1c30901 0xdc2ef4af98b4e 0x5bc18340378072)) (q (w 0x1fb44bf4039860a 0x6440194305885e 0x2892019c08701d6 0x1fb60728307956a) (w 0x1ee255ac3330741 0xd8c20a4afb86aa 0x2bf606284fa86c7 0xa5414880af04b1))) (q (q (w 0xccc259854e95ff 0x287432684e89603 0x47443c464d875a 0x2c0e07785ab0242) (w 0xb5c16c81d514b9 0x2c1e47784d4960b 0x2a2a05cc3d90171 0x15644fa4a8b81de)) (q (w 0x24162ab890493eb 0x171233bc0110ced 0x155c47f45c58aaa 0x28762138a1c91ff) (w 0x186a584c0dd0dbd 0x10a44e6461b8852 0x2bc62ad8af0939b 0x9aa4f7c00913dd))))) (q (q (q (q (w 0x157c51f426b8852 0x7260aa81c8947f 0x237a4a5c14b1295 0x9c56048df8296) (w 0x2ba608f8ae89583 0x25723f8c55b0fe1 0x155c4da495d8aaa 0x127e221849e936b)) (q (w 0x222a4c6c4291319 0x110451c488b884e 0x142622185089473 0x289a0bbc15302ed) (w 0x15543304a2787f2 0x28862138a208cc3 0x208a563c4c9158d 0x156454248238ab2))) (q (q (w 0x29a60068a68950b 0x1bf24d0c55f1341 0x15644cc46fd8856 0x2a962ac8aa49333) (w 0x180a31cc42b0c71 0x7bc25946038abe 0x1ce43e487309617 0x13d23e4c4c70992)) (q (w 0x2712291c8630a46 0x6444f649c5804e 0x2c3e217844e961b 0x10ca588c33b08a1) (w 0x2cc12c4b138c2a 0x1df419d87b084b3 0x2c5e0868a24962b 0xa5a58cc0b509f5)))) (q (q (q (w 0x96258dc0e504a2 0x9660a3829304da 0x51442f80870bb9 0x1ec422e87c4963b) (w 0x2c8606f8140963f 0x11aa037c06f0121 0x56c547446b86e2 0x2a3c0c8815a9647)) (q (w 0x2c9e03e8144964b 0x2ca63d6845d0f81 0x206a595c3550909 0x440b04b2d849e) (w 0x19da597c00b001e 0x440ad4b31848e 0x1efc27f87ba9667 0x2cde0f189fc966b))) (q (q (w 0x1d022e3c58f0b8d 0x131c0624b3989fe 0x14aa59ec4f91677 0x158c4824b3f88ba) (w 0x19d4482456391fe 0x2d0e1a8843a9683 0x93c4f3802d0525 0x6345988292968b)) (q (w 0xb7c16a4b47805a 0x152c50d851e9693 0x9c14a451f8a92 0x2b416e4a1b8052) (w 0xb4c05682929697 0x63c59842d3849a 0x17125a6c293052a 0x1502333c5550cce))))))))) (q (q (q (q (q (q (q (q (w 0x14a22a0c40b0c32 0xa1230cc5551472 0xad45974b4f847a 0xbdc16b4b518562) (w 0xf640768a7096a7 0x2d56426831694e3 0x2c00780110d41 0xe8c45082c896af)) (q (w 0xb2620c84130206 0x167e101859f062d 0x2286008800b02b9 0x44007800b0de1) (w 0x1dcc0be873096b3 0x27ae22d89ea96b7 0x25ca5aec5130a69 0x1de25afc5450a36))) (q (q (w 0x5f44634b6180e2 0x1cec5658730918f 0x80c2d383869597 0x2d8e1a884828b4f) (w 0x1eba53dca7b0aa5 0x105a5b2c74102fa 0x155c4bf4b67877a 0x8040228a6696d3)) (q (w 0x19045784a67840a 0x29fc18b46418432 0x113c27e892896d7 0x15bc483852b102e) (w 0x9c0a049298fa6 0xc6a5b7c14316db 0x8ec1444b718432 0xcec1aa87a896e7)))) (q (q (q (w 0x1ea25bac389070e 0x814409873b02fa 0x2de627787b896ef 0x1ef251ac5591469) (w 0x26da5bdc55f0aba 0x130c0ed49b78542 0xffa0edc493059e 0x123c0ee42cf87aa)) (q (w 0x5bc4854b7d9042 0x25862ab89609217 0x20c25bfca8b0281 0x2e0e5558b81821e) (w 0x5025c0cb810285 0x2e160888a5794ae 0x98c2878a130ca1 0xa1c0638b2684c7))) (q (q (w 0x80c00c8186970f 0x1f44bd4b898402 0x7600e81849717 0x20c20c2c1890acd) (w 0x149c29f4b8d822a 0x4342d6452789a6 0x15942c98b88971f 0x2e4603e81429713)) (q (w 0x248a5c9c62b0901 0x26442424b95821e 0x26463f38625058e 0x14d25cbc0871061) (w 0x2e4c5b4446f88de 0xe6c2ec4b99892e 0x2e76081887e9737 0x1f9c5a782c5018e))))) (q (q (q (q (w 0x135a5cfc23d0b62 0x2e3c3664ba1844a 0x20c40a7814d0d5a 0x1f404380810d16) (w 0x1e1c27e84a29747 0x173425e8ac510ce 0x1d2417385590632 0x1ab2251c4c30f0a)) (q (w 0x1b34418814b1556 0x218c1e2897d0246 0x5140a180ad09f6 0x130c06284a31746) (w 0xa7c1fe86ac8947 0x128c5d3c865174b 0x36450f44a38e66 0x13ec43183c4943f))) (q (q (w 0x128e26384a2878b 0x1e1420b842f14e9 0xb1449781030986 0x1f9c45187df173e) (w 0xb9c2ac83190b96 0x1e0c3998789047a 0x29d63a48733174e 0x15bc356829f169d)) (q (w 0xb1442885bf1556 0x50c06381030b7a 0x13245d1876d028a 0x8f4173855914ea) (w 0x29d63a487330f12 0x29d2440c881169d 0x1f7a251c4a3098e 0x11ec2064a75925e)))) (q (q (q (w 0x2e0c366440d8a86 0x2b40a7814d0d5a 0x2e0e5d181450286 0x150643386050a81) (w 0x2ea60358173041d 0x5040a1808114b9 0x84418d4bab9556 0x2acc02c85cb0332)) (q (w 0x95441887e702da 0x2aac08180b3058a 0x156425182311756 0x3ca0ccc74905ce) (w 0x5040a180af010e 0x172c3f382c50206 0x664356829f0632 0x156425182310e66))) (q (q (w 0x16f20ccc74905ce 0x297409184c9125e 0x50c08181451556 0x298c3564ab38462) (w 0xb142df856f1566 0x50c0a28103018e 0x8c439981991746 0x1d2417385590946)) (q (w 0x14ac46884d28333 0xde42ec44a388ba 0xf361e685108b7f 0x1e0a288c5930ac9) (w 0x243a468c42f098e 0x13f432d490f83e6 0x2b1232dc549082e 0x15c4184a638a26)))))) (q (q (q (q (q (w 0x2a24556897d1556 0x1dfc42385529567 0x298c4324bab9566 0x1e345d585d50632) (w 0x8f43c482310332 0x1e1a5d5c7490e66 0xf4422e8b3d11aa 0x1e2c1ff852f0a2e)) (q (w 0x1f4c2638a630f06 0x1ab414f83190b9e 0x8c411e87891756 0x6643c687330e92) (w 0x50c06c8832967b 0x158400a88338282 0xa7414d81e10aca 0x42c08483190586))) (q (q (w 0x16f42ea85750206 0x1dfc42385530f9e 0x1bcc3c0875d1566 0x2ace59e87330e92) (w 0xa1406386730589 0x16c43f387330e92 0x1ab414f83190b96 0x2ace3998b3d1566)) (q (w 0x1e1c59ec3f912e5 0x2eae2ae855f0f16 0x287e50f8aab1701 0xe7c28b84c3135d) (w 0x2e0c345839b066a 0x6643c68bab1566 0x264c06388809703 0x287c356829f164e)))) (q (q (q (w 0x1f45c08789047a 0x1d245598b830d16 0x20c2440cbab0e66 0x287c4198081021a) (w 0x24b419a4a1f9556 0x1e342a485130a2e 0x4345cb4ab38332 0x4e25c0c141028a)) (q (w 0x20c45c0810d014a 0x2032052c0870102 0x51406384c9125e 0x1e2411e80a512fa) (w 0x287c356829f1566 0x220416f8bab0e66 0xf5c09e40a58e92 0x105c0138952827b))) (q (q (w 0x2514440c1410286 0x12f43c349458206 0x298c487899a92a7 0x11742b98318921f) (w 0x1e1c487878b10ca 0x1e342638783097a 0x29436682e50332 0x214442245738e92)) (q (w 0x2aac41981030b7a 0xa7c46b85bc9067 0x8f441986ad128a 0xb9439985730f12) (w 0x15ce3a480a50d9a 0x144c3c5886510a5 0x6643c6854909fa 0x1d2405286cd05ca))))) (q (q (q (q (w 0x40c32d48458ae6 0x1f7c5cf88e7125e 0xc642e587e71146 0x20cc356465b847a) (w 0x1e2411e865b053e 0x1e343998573108a 0x29436682e50332 0x144c2a441998e92)) (q (w 0x196e2af89528ae7 0x1a2c419cb9b0d59 0x6645c1814b108b 0x29605286cd0cb6) (w 0x239a0ccc23d0b79 0x266232dc5cb0fce 0x12fc3c2490f8432 0xd3c23649458f06))) (q (q (w 0x13ba531c44f08a6 0x10cc0bc4ab38432 0x15842b485650c26 0xa1c0e081b9002e) (w 0x1f642d886170402 0x172c11e82330476 0x15642778a8116aa 0x1e1a5c0c17d05ce)) (q (w 0x2e7e10c8b97896e 0x2e045d5c4bf0f05 0x1d743c086f3173e 0x1e343c5886508f2) (w 0x1d2439980a50e36 0x2eb653f84ee9703 0x85c5d7c39f0d15 0x5f440e8787175a)))) (q (q (q (w 0x20763c281c30f1a 0x184c24d817115ed 0x8ec2b085690aca 0x2bd416182e9047a) (w 0x5ec0ba87e70c4a 0xb9c2778bad0b96 0x12e43c3449b8386 0x1e0c24d8bb18432)) (q (w 0x21945c08785103a 0x1ccc37987810eba 0x1d24052878d0e36 0xd0e1c08342903b) (w 0x10cc227845308ca 0x15ac2b286130bc6 0xa1c00b85610ad2 0x8cc11d85b10c2e))) (q (q (w 0x172c0e081b9047a 0x13bc5d68a8116aa 0x5f41738559146a 0x1bcc3c0875d174a) (w 0x2eac5cf84790f1a 0x2e945d643818e66 0x85c5d78786946b 0x2e9424d4b818432)) (q (w 0x70c5c08a3502fa 0x1d7440e83810f0a 0x1c6c39986f30f02 0xe063a4878d014a) (w 0x1e1224dc5b30505 0x5d448e45b38386 0x20760dc81c102f6 0x812478c1c311e1))))))) (q (q (q (q (q (q (w 0x2c4c0bc4a3580d6 0x2c4e11d891d0ad6 0x1e140e18bb10401 0xf342744bad886e) (w 0x194421883cd89ca 0x2ece2b2856d0b22 0x205a4a1c4371285 0x23860be8af111c2)) (q (w 0x120a2dac5b5102d 0x2e5a5dac04b11de 0x2e5e00f845108ba 0x8025dbc3330dc1) (w 0x2dc12a4bb98372 0x2eee28b854884ab 0x185c5898b97050d 0x172c0e081b90b62))) (q (q (w 0x1e145cf831716d6 0x157437987810eba 0x31c0a04b1382fa 0x70c5c08b6a972f) (w 0x2c4e0be855d1626 0x2a0424d8b9f0b65 0x126c11e8b128937 0x1e1a24dc17d0aba)) (q (w 0x2c4e10c85b392e6 0x1f4c31d84a30b65 0x2c4c10085a30fb2 0xaf43c485490a2e) (w 0xb7c0be855d047a 0x23843c344a38936 0x16ce2a584950952 0x1e140e18b810401)))) (q (q (q (w 0x205c2db884b0b66 0x5f424d82df0946 0x70c5d88b6a8937 0x1e0c2ae84bf0f0a) (w 0xe043c588650936 0x1d2439980a50e36 0x101c1bf835a8947 0x5c457b8485093a)) (q (w 0x15a42b586130bce 0x2bd43ef82c7123a 0x167c2e587e70c4a 0xdfe11d823d062e) (w 0x207425f87851762 0x1d74251817b02ea 0x1e0c2ae86f30f02 0xe043c588650936))) (q (q (w 0x1d2439980a50e36 0x127624d8944880f 0x1f9c2e58bb1062d 0x101c24e81c30586) (w 0x219424d87830aba 0x29438d83810f16 0x2eaa203c7490e66 0x1c6c3c588650936)) (q (w 0xe043a48733014a 0x167e3e9852c8947 0x157458982010b46 0x167e2cf86288b47) (w 0x16440b885b395ee 0x1e142d181750aca 0x125427e85170946 0xaf43c4854b0a92))))) (q (q (q (q (w 0x15743798781047a 0x1c6c3c588650936 0xb8c16f8733014a 0xe043a4840705c2) (w 0x168e5c085b48947 0x189c04c8bb50ad1 0x1d74337880d130e 0x13f42d945b58de6)) (q (w 0x5c42a58549092a 0x24ba2d9c55d09b6 0x167c24145b7872a 0x13f424a82c906a2) (w 0x1e1c2db85490a96 0xf5c0fa84b28593 0x152c1bc85d907fe 0x16cc3c482c9099a))) (q (q (w 0x70c23c849b0aba 0x16442da87330f16 0x5ec0ba81630aca 0x128c24e81c30b46) (w 0xb8c17282e10d9a 0x21942ae840705be 0x1ccc3a486f30f02 0x1e2c1c080a50e36)) (q (w 0xb262df89c883eb 0x1cca203c2df0ae5 0x250c3c24483974e 0x5d43c1837f0937) (w 0x1d745b5817d02f6 0xdfe39986f30f02 0x114c23285e30685 0x1e0c48e856b089e)))) (q (q (q (w 0x2d541438bad019a 0xdfc0e081b9103a 0x8c411d8883085a 0x1ccc37987810eba) (w 0x1f7c30b85b10fb2 0x1e0a066c3170b96 0xd0e0be81c30936 0x1ccc0668a810586)) (q (w 0x33618b85cb0fce 0x220a1bfc14f175d 0x11963c3823115c2 0x119416183430505) (w 0xc542e585b10fce 0x3342af878706fe 0x101c24183fd0d5a 0x2e041c087330e92))) (q (q (w 0x336052871b03ea 0x13a428384050765 0x184c2fa843109ca 0x6e42b4856b1766) (w 0xb0c04c81c30382 0x228c3ef8b4f11ce 0x5ec0ba85b10fce 0xc5c54085cb02fa)) (q (w 0x14740614343847a 0xdec1bc80a70a9e 0x25c41fe83f9159e 0x29e16f82e50d9a) (w 0xb0c0be81c31289 0x172c2d887e714fa 0xff4356837f062a 0x1d741a1855f0f0e)))))) (q (q (q (q (q (w 0x149429b86f30f02 0x1ccc11e871b1702 0x3343c48ba5014e 0xe0405287330e92) (w 0x206c14940a583ea 0xac415a8566819b 0xd0e487878683eb 0x96a1bfc1c30585)) (q (w 0x96e16382c3013e 0xe060d6826d15d9 0x2bfa202c42f09d1 0x11d44fb4185830a) (w 0x126e124851888cb 0x129a24ec25b0631 0xdbc25344a3938e 0x159e10c87ce8a0f))) (q (q (w 0x15b412086510799 0x8040ce804702ee 0x212c18e84851026 0x25fc2e586270c92) (w 0x1e2421787df0cde 0x70c37987810eba 0x1f3c17182e10ae6 0x86429285370f06)) (q (w 0x1522120c7850f0e 0x14c418459f8a3a 0x2c5c41681451612 0x12122d1c0df04f2) (w 0x16c6217866f0c4e 0x1c435685a30d15 0x1d2418e8813055a 0x188c53145a3814a)))) (q (q (q (w 0x9bc14845b38ada 0x15c457845b584d2 0x16de10c849713ea 0x40c4c9808116fd) (w 0x2c3441845bf814a 0x29408f81231516 0x12a425583a08bc7 0x1ab42a588411736)) (q (w 0xc6c18e82df055a 0x287c35644a98aba 0x8c43f946298d9a 0xc641628299055a) (w 0x1fce2ae80a50e92 0x20665cf88190951 0x276a432cb9f0951 0x152c28d849516c6))) (q (q (w 0x12b44b848e18a92 0x23a61aa88e89287 0x25162898bb70dd9 0x6124e3c18915fd) (w 0x153a0c2c0a503ea 0x27de16f83ff07aa 0x1ac2e589930b75 0x70c2a886470636)) (q (w 0x15c62b88aee8b77 0x190415688410d59 0x287e1af89708c83 0xd0c38d4a819336) (w 0x12721a1c4c90976 0x84c2ba862711da 0x172c0e18355042a 0x1e144cc85530cde))))) (q (q (q (q (w 0x12dc38d878314ea 0x9e43c084bd0972 0x1dfc1738559014a 0x23b63a483430eda) (w 0x156426385670e35 0x1fca576c74905ce 0x172c38d85750b7e 0x1e1c53a890f0aa6)) (q (w 0xb9c2ac834311da 0x16ea1a1c78b0e92 0x1c6c3c387850432 0x132425d85bf8982) (w 0x1d241738343125e 0x40c39485b08687 0x172c2ba849d058e 0x154c0e182150426))) (q (q (w 0x1e0c3c289990fbe 0x12f425c84b70e36 0x156405282790f02 0x1e1224ec74905ce) (w 0x243c38d84c30ffa 0x1e1c576878308ba 0xd0c3c58749093a 0x208c4ce86468687)) (q (w 0x251a24ec2e70ab2 0x70c24e8729873e 0x12f425b871b0f0a 0x16dc3c247f38f1a) (w 0x1314260871b0f06 0x15c44fa45b78992 0x3ac42845718ab2 0x1f459381431047)))) (q (q (q (w 0x125c2b882250d16 0x131c26187830f0a 0x1d242db876d014a 0x1e0c22e89b48ae3) (w 0x12740e18785097e 0x1e1c2b8871b0432 0x1d243c583430fe6 0x2e0424e43438f1a)) (q (w 0x12dc38d87850386 0xe6c4b84571897a 0x894428c68b0b6f 0x15c43c3899911db) (w 0x26d61a187490f1a 0x24bc2b884c90b7d 0x24143c2457185ce 0x8dc13245bf8986))) (q (q (w 0xec152850d017e 0x15ec2c685af000a 0xdcc1c2835d0bca 0x117c230817f0896) (w 0x814048808f09aa 0xb9c2ac80711742 0x172c44487d90b9e 0x27d42e8857d0cea)) (q (w 0x12740e081b910a2 0x130425f876d0f06 0x1bcc3c0875d0f0a 0x19d42df871b0802) (w 0x162b889f50ba2 0x1c6c00281c30939 0x27d42e886750b7e 0x26d43f9878711da)))))))) (q (q (q (q (q (q (q (w 0x163a4878d0686 0x28c42d485a30d99 0x29d43c285530b96 0x12ec25b871b0eda) (w 0x1e2c2ae8749097a 0x2fe16f88ee811f 0x11743e7863b09a6 0x13243c18a7502ff)) (q (w 0x8de3c5855d098e 0x13044328a750b95 0x1f3a132c78b0aba 0x13143c18641017e) (w 0x168a1a1c78b0aba 0x18bc2ea835d8b52 0x1b342a5849511d2 0x1db42b382df05ca))) (q (q (w 0x1c6c13287850686 0x15740478787046e 0x1d243bf80050f16 0xb7c477847e811f) (w 0x234433787cf0c4e 0x1e142af878906aa 0x130c3c389450eda 0x1dfc25e88210992)) (q (w 0x29c4c982c6846f 0x16a42ba881300d6 0x1e2421784850c5e 0x1e144cd83550386) (w 0x12dc4a1876d0f06 0x1dfc00284bb0972 0x157c3e742658e92 0x9021c2c0a706e7)))) (q (q (q (w 0x9063c3855f0ca6 0x1c6c13283850f0d 0x143a4808f046e 0xc641568832811f) (w 0x157404782250d16 0xc2c471852a846f 0x172c32a823705be 0x1e1c3c18a7508ba)) (q (w 0x1425e84c70992 0x8de3c5855d011e 0x8dc132cb810e35 0x2ea42274237811e) (w 0x6dc23f84cf070e 0x16c42f88627120e 0x23443ee866f107a 0x1e142af878906aa))) (q (q (w 0x1e1c4a287830eda 0x208426384c90986 0x994108877f097a 0x23e002808f046e) (w 0x1e1c3c187df02fd 0x1e2c2ae84bd098e 0x154c2e5835c82ff 0x28c43ef86cd046f)) (q (w 0x12ec25b876d0f0a 0xd763c5855d0e92 0x1c6c3c5855d1031 0x1f7c11b438582fe) (w 0x159c17286cd0aba 0xe143c283430eda 0x5fc38d835d0f0e 0x1e2c2ae80050e92))))) (q (q (q (q (w 0xc64469852a82ff 0x19545cd86ad055a 0x11743ef868b0b96 0x131c3c38783044a) (w 0x9943c5855d097a 0x12120bfc00502fe 0x14c41a886c30c5e 0x1e2428d842f13b6)) (q (w 0x266c2a281c305be 0x1c6c3c187850a96 0x12f425c84b71286 0x61211bc0a50e92) (w 0x146c28e89e5095e 0xb7c20385490a96 0x1e1c26484c306e6 0x14047817f046e))) (q (q (w 0x146c24489da830b 0xb7c20385490a96 0x5fc11b878706e6 0x2142132c005011e) (w 0x189c470434380e2 0x191c2d082df080e 0x13143b683431026 0x9943c282410386)) (q (w 0x1e1c2af81850e36 0x23c0028749046e 0x250c5af408f82fe 0x6144768786830b) (w 0x23e002817f011e 0x191c16f84d90a95 0x70c1cf868b00e2 0x12dc38d876d0f0a)))) (q (q (q (w 0x5fe2a884bd0976 0x27dc3c584950c81 0x1e0c3c285bb014e 0x132426284c10e36) (w 0x15443bf892f108e 0x135a0c2c17f0f0e 0x1e0c2e8845d0cea 0x1e1c2a884bf0952)) (q (w 0xb94314423782fe 0x175418e831b055a 0x1e0c22e84d70c8a 0x2092120c551098e) (w 0x172c3f382c70206 0x44c41242658636 0x99417286cd06bb 0x1e14120871b0386))) (q (q (w 0x5fc3c38551046e 0x143a4808f030a 0x19d42248200846f 0x172c2e887d91322) (w 0x287a120c1c30636 0x1e1424a8241080e 0x1304540871b0f06 0x8ba120c4c9098a)) (q (w 0x8be3c485e311a2 0x144c5ae8a0b03e9 0x130c117878483eb 0x9964ee8970845f) (w 0x1c6c1a188130f0a 0x135c22d81f5045e 0x1f6431288a30cea 0x29c18d85cb0ba2)))))) (q (q (q (q (q (w 0x8dc3c582410eda 0x1d240bf8787030a 0x23c2a88005014a 0x29e25e8728800b) (w 0x24bc59388231049 0x1a2c38d84c90eda 0x29c3c382250432 0x16052808f000a)) (q (w 0xfec047c14f0d59 0x29e1cf89730d16 0x5fe0e187e31025 0x1ab4087814b0d99) (w 0x5140a18b9b1516 0x6165c18ba30d16 0x16dc1fe808f0d15 0x8be5a085d083eb))) (q (q (w 0x53449781130d99 0x20b42ec868b0726 0x44c0a042379736 0x26c41cb8a8b125e) (w 0x52c1eb868b0d9a 0x8dc35683ff029e 0x1b3211bc27903ea 0xb7c2de4241829a)) (q (w 0xa5c07f8231159e 0x23436680291436 0x5140818393029a 0x20b42ec868b10be) (w 0x9e43a48b9b01be 0x61405381f516f6 0x20c2053c0a5000a 0x26c458b8a8b0dbe)))) (q (q (q (w 0x52c1eb868b0d9a 0x29c35683ff029e 0x8dc00280a503ea 0x80a002c0a5000a) (w 0xa8436240a780e2 0x61610b88cc81ff 0x7d616b870905b9 0x8de190832507cd)) (q (w 0x1b2a17ac5c705e9 0xcec461434385e6 0x1f7c2e5889e86e7 0x1a0c14f8678870b) (w 0x22e451986a4880f 0x122600788a08893 0x218224ec5130dd9 0x21c416a44a982fa))) (q (q (w 0x85c0388646895f 0x1a6415086828a1b 0xc6c18c82170a37 0x1b5c17987be8a3b) (w 0x5f457c894c8ae3 0x1dbc08386ca8af7 0x5cc14c82948b1b 0xf122d0c205063a)) (q (w 0x4645c645a382c2 0xc6440585708b63 0x3c5988b528b77 0x171e45e87b68b7f) (w 0x178e2ae8219136d 0x5822b3c55f0acd 0x2c422f2c0c5032a 0xcec229462582fa))))) (q (q (q (q (w 0x1dd424b87768c53 0x3fe07f86da8c83 0x194e39882a10ef5 0x3c00580110bb9) (w 0x8f41d684e88ddb 0x960d580248de7 0x426084810b0ad1 0x1d5a085c17d161d)) (q (w 0x6ae3a78753167e 0x1c263ab81c30f6d 0x1eca394c6770789 0x1d4a3a4c7530386) (w 0x86c3444781916a 0x2cbc39447e38eee 0xcec3d540118022 0x1dbc038868c8e53))) (q (q (w 0x1fcc10d82048fe7 0x24aa3f9c7950d1a 0xc44814819804e 0x1ee2411c29507da) (w 0x2cca416c7590386 0x6b2423c00f0016 0xfac1a541ad8a26 0x86c3ff43eb805e)) (q (w 0x1ecc59a88428fff 0x125c29e48518f76 0x2196087886a90c3 0x2a3a435c07714e5) (w 0x1b7a438cb23032a 0x3bc0a248a181d6 0x2d9a45acad91147 0x13c422c48bd8246)))) (q (q (q (w 0x2344ba887891a3 0x47c51248d380a6 0xfe01f809491c3 0x175c30788a90bb9) (w 0x504469814491c7 0x1c43bd48d381de 0x2d8434b48ed8d32 0x250e0708a7091df)) (q (w 0x2b224a2c42b1299 0x157c5d0494d8852 0x1f4605787d092eb 0x2bba405c55f1015) (w 0x12f458e49918ab6 0x11ae220846a9327 0x2cda4dac15513f9 0x55c40e49f782aa))) (q (q (w 0x128e22184a2903b 0x24724fec42716e9 0x10a4579491d82ae 0x28c628b89ae943f) (w 0x19320c2c55d0309 0x15744db4427884e 0x76e25581da8c9b 0x5724dbc0570831)) (q (w 0x1eaa519c0eb01ca 0x278a428c7bd10a2 0x278e20b83c70666 0x21e2538ca191389) (w 0x5140298a991436 0x1a4a53ac0ef0282 0x2a060e187490436 0x109a564ca9910e1))))))) (q (q (q (q (q (q (w 0x24b41d04aed885e 0x2bc61e8841495df 0x48c0a180570829 0x2bd61fd897295e7) (w 0x287457cc33b0f21 0x25143bd4aff87ca 0x1d72588c7af11da 0x41c3c84237846e)) (q (w 0x9340af4b138da6 0x1e603c820e963b 0xdb41e785050bbd 0x14161758a370a7e) (w 0x24022efc1c30d85 0x28de1de86c39346 0x4aa4e3c16d138d 0x2402095c14110be))) (q (q (w 0x234414b4b338736 0x69c4c748d18366 0x2cd61568602834f 0x2cde2eb85dd0d42) (w 0x2cfe12787ef1255 0x2d0614b80b713d9 0x1fbe12687ef1409 0x281616c82fb0b7d)) (q (w 0x16fe50281d10b7d 0x572502c2fd1709 0x2d4e16c82d7049a 0x18325aac24f0789) (w 0x2d76090811d0222 0xc6a5afc705082d 0x4742ee4a7f94fe 0x136c0cb4b618242)))) (q (q (q (w 0x47c545887896c7 0x57c0ae82dc96d7 0x21fe072887e96eb 0x183a501c2511405) (w 0x1de25bfc11d0242 0x5642744b818676 0xeb4202415782ae 0xf945c087ac880b)) (q (w 0x28644814b81943a 0x2e3615782929707 0x27a63ef85cb13d1 0x2d4c5cfc05d0831) (w 0x28b45a94ba19546 0x27460af89d0945b 0x293a4cac0b71329 0x48c5b5426d84da))) (q (q (w 0x2cc58c43d987b2 0x2c662178b2a949f 0x170c18c87f50589 0xfcc54845c38ba6) (w 0x1d1c33686aa8ba7 0x14118842b0d96 0x44c14c82b7052e 0x494262887101d6)) (q (w 0x1c0ca83f30ba6 0x22ba2e9c1030012 0x15cc448466d8aa2 0x1522457c66d05be) (w 0x144c548ca0b0602 0x2d4e54181449657 0x3ac2e98b6b8012 0x13f446484929747))))) (q (q (q (q (w 0x154427d84f50822 0x19c1b588b29193 0x121c22981f707be 0x12dc11688c9085a) (w 0x70401c877d1276 0x1aac59581b70386 0xadc15882c716b2 0x219c0b9818d0532)) (q (w 0xa5c14987e70c2e 0x8c42e585cd0b0a 0x5344578a6b0b86 0x1bbc17286891292) (w 0x1d6c3b986cb0e8e 0x2e8c002842b0ee2 0x40c0038551127e 0x228408980eb0ba6))) (q (q (w 0x4940758aa904fa 0x244c462403987e6 0xe4033c92f000e 0x3ac0a0403987e6) (w 0x8c41bf40398072 0x5cc2e582970fce 0x70c2a88a7f0636 0x19b41188ac283ef)) (q (w 0x228407584c3128e 0xdfe55484ca845b 0x12f449f894703ed 0x534116893b06fe) (w 0x10ac365874705ca 0x228449e80eb000a 0x1d1c0a688b083ef 0x8c4002842b0d96)))) (q (q (q (w 0x65443882970532 0x1c081811303ee 0x228449e80eb0012 0xf1a0fbc0eb0282) (w 0x273c0fb422d87a2 0x7de07588c501d6 0x216a1efcb2d1689 0x170e0fb83bd07de)) (q (w 0x7dc2e9c0f11189 0x27b409285aa8c2f 0x3c40048191010e 0x7dc30b84cb115f) (w 0x22c436e46178b86 0x3c45b548b18eb2 0x7dc30b84bd0b86 0x170e0fb80f1139e))) (q (q (w 0x116425c81b30529 0x22641a483bd0872 0x7dc07885c3032a 0x170e448866c8367) (w 0x24044ab812516a5 0x6cc51b8009115e 0x6cc25f81f701e2 0x174c033c0670367)) (q (w 0x19c078814483ef 0x1e4421487728ba7 0x3c40fb837e8c2f 0x2453841f780ce) (w 0x1e54214877686ff 0x52c567867a8cdb 0x30c3018303029e 0x924493890b11fa)))))) (q (q (q (q (q (w 0x24ac14b83f5086a 0x286c01489c50532 0xccc00481050ba6 0x19b44508039123e) (w 0x19c07889010982 0x21c2e940398366 0x6cc26086170072 0xdfc0a2403983ee)) (q (w 0x19c07881b30072 0x7de214868c8073 0xe601c89df00cd 0xc0e56e84291539) (w 0x21c221ac8a50c79 0x654078800711a2 0x6cc1f783c90692 0x19c01c88990012))) (q (q (w 0x20fa01cc0390972 0x57a033c0c510c6 0x280c01c8067100a 0x10ac3784067818a) (w 0xb720d9c0391516 0x48c2ca43c983aa 0x280c26581b30ba7 0x132a44cc067018a)) (q (w 0x48c43e48a580ce 0x19c44c88a51262 0x19e01c80c51406 0xd9c40148998982) (w 0x6ce07281b31007 0xe412884c31229 0x24c40918140914b 0x19c44c81b3114a)))) (q (q (q (w 0xd940af40678072 0xef427d8a030072 0x6cc07789028367 0x3120d9c3bd0072) (w 0x19c1de81b30d86 0x3945aa800480cf 0x2e449784c1018a 0x132459f80048367)) (q (w 0x2e449781b30072 0xd9603380ef0367 0x1b0e12883c109f5 0xe4361895510f1) (w 0x1b0e03381b306ca 0x1b0e36184c10189 0x240c1e0885f10f1 0x1b0c01c83650366))) (q (q (w 0x13240cb406780ce 0x6ce2648704832f 0x276a1b2c11f0775 0x1aaa1ddc33306ee) (w 0x10ac3bd46c38f1e 0x37c15c48998f16 0x56c0af8b23052e 0x2d7a452c16902ca)) (q (w 0xe4452811f10fe 0xf640a048af900a 0x1b0c3bd48c981de 0x24c2361c42b0ee6) (w 0x22bc01c88e114e6 0x23844988123136e 0xe446488af0072 0x25c2468c725115f))))) (q (q (q (q (w 0x24c4091822d06c6 0x22bc033803911c2 0x22be45783f311a2 0x20c00281210285) (w 0x1fba468c8af0172 0x20c4002811d10fe 0x2e44688a8b0072 0x2cc2d547ef915e)) (q (w 0x13241f689150722 0x21e407780390366 0x6ce3f780ef0072 0x340418b03032d) (w 0xe43f780ef0366 0x8342d5419780ce 0x2dc38280b5052e 0x24bc07789031706))) (q (q (w 0xe403388af032e 0x260a0cbc4bb00cf 0xbcc42941b38246 0x23845798930841b) (w 0x25cc497803907a2 0xefa1c8c19700ce 0xe446443bf81d2 0x1df2429c3910fdf)) (q (w 0x248243fc79b0852 0x19c25e870510be 0xe4401c80ef1206 0x2132033c853032e) (w 0x10620cbc80b0432 0x213609183919312 0x24bc01c88e11262 0x7de0fb868890a7)))) (q (q (q (w 0x2c0c127812110e9 0x1b2c21486ce90eb 0xfcc4f08900915f 0x64c3f689209193) (w 0x5040a288d300a6 0x3bc01c83ef15d6 0x214c48687ef00ce 0x2b6a01cc067098a)) (q (w 0x14b44d186550746 0x2592033c5511202 0x10d427747ed937e 0x10d611282a1047a) (w 0xe541c98a31107d 0x21fc181820c8fdf 0x214e0928a56841b 0xb7c44882f30eb2))) (q (q (w 0x234e0a6867891a3 0x83236fc0ed0dbd 0x434139420d8296 0x22bc5ca80651242) (w 0x29b40fb86df041a 0xc0c296865f0baa 0xfd449383ef0aa2 0x10a43c940659202)) (q (w 0xee44b2420d8eea 0x10ac3be43038666 0x52c0a7867a8853 0x22be469869c8cbf) (w 0x234e34a814f0d6d 0x297a489c0dd1189 0xe41dc8959024a 0x158e11285629243)))))))))) (q (q (q (w 0x1e323c7c2250f1d 0x10ac36544298852 0x10ac3bc49478d9a 0x1b0c3c149498f12) (w 0x24ce49981428d87 0xda4aac0f30281 0xde07b80f90176 0xe4399842b0e61)) (q (w 0x1aac21586ac8177 0x260e4ba869292b3 0x10ac068894b0e8d 0x252e05d8039014a) (w 0x29b24c4c9df125d 0x7da117c225045e 0xa8c497822f1666 0x19b448f8039124a))) (q (w 0x249a106c20d1312 0x24bc106898987ea 0x53c4dd420d90fe 0xde40fb854b0a8a) (w 0x24bc1f7890115d6 0x247c01c89250546 0xfcc4978989041a 0x20d925e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14362820694),(5,98967590600839),(7,98967590600843),(8,8966099522201434030248),(9,657604719695413264),(14,10847144907794660253719),(18,126455515504777),(25,891813343278465159),(27,25577393804898231889894538207783788586574031274001),(28,1499231),(31,53198934853679317580349574),(50,5111766448993625267644794904764472),(51,4766908539579576985020950789947442),(55,82209870535548805429919751),(60,6494042137350181625995),(71,963853888912629777),(82,117660227911766),(83,11142189231282564972561),(84,116560246309013),(92,14630510679),(93,117661569376310),(95,16979435581),(98,15705358563),(102,76171477315281164491440278),(127,1116992773615460380),(130,16308879406),(132,122407096840672632358789126),(133,108203104088588605979025455),(139,133605360902291),(141,11677712430),(149,981886983818363026),(158,117110606110860),(164,10537255051),(171,203417369329699),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,95117554827398),(180,99515601338502),(184,194621209362531),(187,2089335797133173826439968242941962),(188,13208413748962376736809),(191,32340979549718945017839630),(193,10846928735012546469894),(194,11806461172968749006865),(195,10847144912192706764806),(203,4169216388078565064718),(204,38689869402176441069002778),(211,8486331036855090684078),(213,7626800101776549144912080545464376),(214,76473745663680668939780263),(215,833262149740863630),(217,14698520715),(228,163425616307353245215308726278),(229,10994736874783114616842),(230,10994736881380184383498),(235,1058448728716075162),(237,626468692609219500911581560987),(238,1053937981860438154),(239,1053944578930204810),(250,9298001285247925452954),(251,981897978128883728),(262,128657491869791),(278,133055269986450),(279,37783101309055210757496849),(283,1540348726613663766),(288,963856087935885329),(289,282280554095039643588122443794),(290,2312442300355490579888528234397714),(293,1121529913046163637),(298,950361788171845811),(299,1089971177462849682),(300,74055635513298410416554126),(301,52174511276858908223245567086349860904),(305,2434178864865948503441732438204450),(306,1121529363894591702),(309,4722884453457749270607),(310,16980025523),(313,954849443001335948),(314,134702725243050),(318,13893034119),(356,139104865894553),(359,136355885269144),(360,842273747109109913),(361,6936818046012461760659),(372,11585118260682304167978),(378,2515266397298923014271456770277404),(385,1094503367010066638),(386,38689869460746878073749542),(387,100616455241875),(408,14794739153262386675778),(414,2028466291749552967052931537059858),(417,927827293534535741),(419,968389382498336903),(422,8486470663288824971407),(429,12175256455500821782538),(430,1794205),(431,1089991520709894349),(433,986403780873633931),(434,14698586259),(438,1630361895557636173),(440,13318999609771288756258),(441,108202661326189092844003375),(447,1089990971020664967),(448,623997044361407791257462661287),(450,4722789852024097996817),(456,14698102923),(471,2028466291749516060052333485178886),(473,12470404365078758055954),(475,12322888963681947885575),(477,1090001416650145997),(479,69521315270132644193656966),(482,8966135553199758000274),(484,842270998598467723),(486,921139219441970303187357696050),(492,986406528176316550),(493,299616552599009877521965965362),(495,76171477315281164759916679),(501,13826056343),(504,14430077081),(514,111829881547431942942285874),(515,819738704729284624),(518,517286689427102108695301729244003095109658),(525,120410617757883),(531,4243192539750297124886),(532,1135024767666978911),(536,194620672491619),(537,194621209395299),(538,309521584070648500052342267921),(540,16242262243),(541,1090000867967975594),(542,188431),(548,136351656902713),(555,73450766883216111613165715),(562,76473745650164369345388712),(565,297137347494716228791800496162),(566,13282196226605859799080),(567,1121530463808970936),(577,117659958689849),(580,98967590625448),(589,1139544311555612853),(590,76473745663672971553325268),(591,2535581007851665260734022372622370),(593,307042983687456028022492430370),(594,13429788191944845393964),(595,13429788193594314162220),(596,38689426680315922522431502),(599,8633923006042299809964),(616,1657393389933265000),(625,921139219441970303187357958226),(631,1441220604195176496),(640,262474119589653374185372729350),(642,19084608424911073897227272737965378333444705984738815713230877),(643,13429788193594314154028),(644,2535600817311215543840439949131810),(646,38688541083473598684069905),(647,13724918087124272185396),(648,10884029392041627942946),(650,7526978731887322857610),(652,1139544311555596466),(653,1116992772810154000),(654,792356585258722914493660520480),(655,626472622208523650349258932396),(656,138554908754100),(657,9298276039463032750258),(659,63145794043468081231188187460934246448),(670,4722929496601989464156),(672,69290938346567771454956415572857290778),(681,28992077918),(688,14351864145614343323654),(689,4612194984015327363089),(690,14315123789751604543522),(691,508958438966288416),(692,14942159955973048975366),(693,15089733908562725388294),(694,15089887040847405711394),(695,3449143),(696,1135039057962598461),(697,139104933011644),(698,3547451),(699,1117021357562339383),(701,255044061059638563850640809998),(702,3481873),(703,3514641),(705,3449113),(706,3514649),(707,3547417),(708,3318049),(709,14499591230488700059682),(710,8043708243427744768027),(711,14794739135668052885538),(712,3187043),(713,3186983),(714,11745312907),(715,3186987),(716,3219821),(717,2150183021712667094620374800023562),(719,139104932561077),(720,6491118844266153752427700827717646),(721,73450287285873046319087750),(722,4722789847075960176654),(723,28412671679800195573694478),(724,3547439),(725,118209782169742),(726,10336018579),(727,14647165200672710262850),(728,7896048723000072126550),(729,487304290122605574901487157182466651111458),(730,103916131229862),(731,2039953),(732,3547447),(733,792357796324418884868403224608),(734,4722789854223926706202),(735,9334894775043940892811),(737,623968931411943742960813998106),(738,14020088512500852293692),(739,9150639005139001606187),(740,80273610948675),(745,14698274955),(746,3547457),(747,1035908187906162790),(748,1671321),(749,1089951383434608754),(750,1080944184179867760),(751,1072111691360831840131811246127),(752,15052993570294320398402),(753,4464621024276342235168),(754,8634098644228005576842),(756,3023183),(757,1562800753046274062),(758,576512433376919584),(759,63145348290971402350547985950191345693),(760,3514703),(763,3023191),(765,4722789871818260496410),(767,3514711),(769,4464621029224211669024),(770,3416411),(773,3514715),(774,702641815480746012),(775,1116972981198831736),(776,1053922586415644778),(779,1035947774887903327),(780,62476251402708055010567875212901515298),(781,12322906983029065572431),(786,108202698242195238399959087),(787,3416427),(788,13208332681419566997542),(789,3481963),(793,13577726971839473655911),(796,34760602292582301121044559),(798,13651153631026661179442),(800,8855491110951476633678),(801,16617195862012337906097615151594356742),(803,38687840053155602192662542),(804,3416435),(805,3449203),(806,544987235649716256),(809,1117005969499996217),(812,1053958323832209555),(813,11843327642267988451354),(815,85771570913305),(816,37783396497502685851615326),(817,824256598411174023),(819,4612231017210527318076),(820,4722789854223926640666),(821,139104530301141),(822,1080983771161690207),(823,27918336094),(824,11208425609),(825,1228827),(826,3481969),(827,98968060395688),(831,11806492700365767835677),(832,4612231017757933830169),(848,684627416971264024),(864,139104597450957),(865,41210733353441834046387599042874310688),(879,14429593735),(880,1139547611030438092),(882,819735405792378934),(884,837749804301860922),(886,1080962878159519856),(888,927821796849270862),(889,111829881506892948957519927),(890,7896048721899956518998),(892,981864992377716826),(894,34760417753075173089165326),(896,7896026202252887867535),(898,1035943925054292115),(900,9150639005135377129515),(902,8633918497494601515146),(904,1134987379708313724),(906,94909679945351480543248443),(911,14698496187),(914,2040015),(916,8855473044873370263623),(917,9298280542513306992820),(932,8855491099955487432747),(960,8855274904080005603375),(967,36574175471426181462695953),(995,95667176218673),(996,103369872980075242389422102),(997,2941249),(998,8486484121853924925523),(999,576512433376854048),(1000,103366643605651),(1001,3449209),(1002,3088705),(1003,11806425166162566578193),(1004,3383599),(1005,1693419988130340967),(1006,28723642462),(1007,27717009502),(1008,576527279736995896),(1009,8855364976073895190575),(1010,38690090808164962095530022),(1011,3383611),(1012,576527280542302264),(1013,3481959),(1014,128657559011534),(1015,139104530284751),(1016,544999334170386526),(1017,747788327321254800621033611302),(1018,100615380738099),(1019,133605361377482),(1020,1736907),(1021,1508776251497447472),(1022,563012083009781854),(1023,4722875446808451342353),(1024,4722911480553876996144),(1025,15772377227),(1026,14698537099),(1027,11142297321521979711530),(1028,1094478076094898346),(1029,1441214006924009504),(1030,4722789852024635015190),(1031,1116978477548412987),(1032,1080949679992578107),(1033,11142315338119512449038),(1034,1094477525801844870),(1035,1396182408629731366),(1036,8965959893569615552647),(1037,9298276039463032791218),(1038,247607957310063223079140941863),(1039,16617195862012035674647215093927985158),(1040,1859759),(1041,69521167673662056447795350),(1042,1794202),(1043,1139547611231568050),(1044,14429659278),(1045,14429667481),(1046,9298212957725321977899),(1047,13892968602),(1048,963850593868234838),(1049,117657475661848),(1050,3481935),(1051,3121473),(1052,3416379),(1053,837755852756664378),(1054,28186771550),(1055,1736911),(1056,1695897),(1057,13651113095330943262770),(1058,117653515730960),(1059,98967590600871),(1060,9335174031210079281335),(1061,3481903),(1062,1794187),(1063,981902378725531702),(1064,7505115550093248009750285254524978),(1065,14698381499),(1066,1445686270402904086),(1067,28714165179367012799029270),(1068,11806479223655571611689),(1069,14698578130),(1070,3449175),(1071,1228939),(1072,38690238436166247341867100),(1073,133605831123122),(1074,13892821131),(1075,3416445),(1076,1121496924475826326),(1077,14698029195),(1078,13893066891),(1079,100065826422838),(1080,1040432681274458250),(1081,12550611091),(1082,8966085996559346000006),(1083,120409073827982),(1084,824241204979908742),(1085,102814740168794),(1086,96217603424395),(1088,986405978353385624),(1089,1139547611231699122),(1090,38687840053155601924227086),(1091,14698602643),(1092,3383631),(1093,3357699279667662995482),(1094,138546787516494),(1095,8929260079443331440723),(1096,138548934582331),(1097,563001633689305117),(1098,1035930179346415677),(1099,1089973374874959933),(1100,1117010369157464159),(1101,1135035759427665981),(1102,13208413754460270542886),(1103,11806492698715896414225),(1104,12282110087),(1105,14429905038),(1106,1116993322700849286),(1107,8486484158686758821927),(1108,4722911480553876996152),(1109,102816753819802),(1110,14698373262),(1111,702645114417455128),(1112,5111627780967517293670541862109210),(1113,381132867843024945416319464148066944294922),(1114,118209782104209),(1115,2170465435547780508135207559380998),(1116,136349642858551),(1117,37782437010074333683646490),(1118,133605361377419),(1119,14698561723),(1120,10066550799),(1121,13208332681418425950255),(1122,13892763783),(1123,31435871654542306642878486),(1124,16980525271),(1125,309521584070567438007828676663),(1126,11806492734450561318944),(1127,13872528070709923864632),(1128,1135027513090088989),(1129,1080947483117223969),(1130,139104597450987),(1131,284754923200821343185275166746),(1132,13651108582383788974135),(1133,14161232019),(1134,136355885498548),(1135,28714165179373609868795926),(1136,14698340499),(1137,5030631862443092946351995080130616),(1138,1139547061408899277),(1139,11585073225236054728730),(1140,109411771653779054783848495),(1141,1103514963975757970),(1142,9150512881256066572303),(1143,8929151952371149299727),(1144,38689574254271261716135983),(1145,9298086821201158496334),(1146,100616656593031),(1147,8966176069101918019757),(1148,131953073455153),(1149,131951059410991),(1150,139104597401805),(1151,14020088508102268911676),(1152,1761484),(1153,8486470663288824971398),(1154,1657393389933256752),(1155,3449191),(1156,2007244),(1157,136351858401432),(1158,1761487),(1159,4612194976866287083552),(1160,13872528072909484089400),(1161,13892788359),(1162,8486326530506415587462),(1163,1035928531287302278),(1164,1855553422805008432),(1165,2028466290842674116885172300431366),(1166,2028404386284037923462673126735878),(1167,1117012568180719711),(1168,8966135553749446443103),(1169,10335953035),(1170,981897980679020598),(1171,981897978665754648),(1172,8539496120686536751460354921783334),(1173,1094477526070509718),(1174,136353804820632),(1175,119861130412127),(1176,7896134285344537362527),(1177,7896134289743120777311),(1178,1094477526070542490),(1179,16980476117),(1180,2072817),(1181,1053959974374162527),(1182,963883579619401744),(1183,963883581632667694),(1184,1080981572138434655),(1185,118207634554904),(1186,1504258906229694478),(1187,963883580424708124),(1188,1089988771393192031),(1189,64685132245673788167135257),(1190,1504261105521385542),(1191,981902376712265752),(1192,1080983771698561119),(1193,117659489140822),(1194,7896026203352466604166),(1195,129207314784410),(1196,963883580156272664),(1197,1094498968359362743),(1198,563016481593081912),(1199,14697521179),(1200,563012083009699888),(1201,1099011915513651410),(1202,1053962723422486732),(1203,1441220603993653277),(1204,120409141239986),(1205,4722875449005192904736),(1206,7505387856700126030729720984199195),(1207,13356005721448725102666),(1208,2040012),(1209,1974484),(1210,202317723664401),(1211,133603012305043),(1212,1099011914909311159),(1213,12550643854),(1214,14698127502),(1215,28455207006),(1216,576519582283063310),(1217,13577857559735456055400),(1218,13208413754460270772294),(1219,4722789853673566847002),(1221,38690090763120168722120729),(1222,34760417753075173089165338),(1223,8486331036855090659496),(1224,13577348635934797389872),(1225,96217334956144),(1226,116010826260627),(1227,1121529913046130869),(1228,563001634427633696),(1229,139104933011692),(1230,221199),(1231,1163287),(1232,11806425144171730042905),(1233,129207314825421),(1234,1657395039200706577),(1235,4722875446805901213728),(1236,139104597442794),(1237,86321998798988),(1238,139104933011661),(1239,1139544862251368652),(1240,10537304203),(1241,124806851911818),(1242,247605539200129040543652315146),(1243,120406859178123),(1244,1053937981860438159),(1246,1228815),(1248,15680655796242362540135),(1249,7822266262949379375244),(1250,118211594018951),(1251,8929061902373466005673),(1252,139104865894636),(1253,222108463186019),(1254,12618090917005437362255),(1255,14698373270),(1256,626468388938715869480406302854),(1257,1089975025887764626),(1258,73146911988722182323912850),(1259,8929066404872709161106),(1260,1855553418979311648),(1261,1089991520709935306),(1262,1090000317138518221),(1263,1974487),(1265,599233709255209296722970951818),(1266,73148646149317541506957516),(1267,1094477526137757862),(1268,9334629028576098713632),(1269,136901546647657),(1270,8929061901822569136274),(1271,1089998115900416135),(1272,136905574121529),(1273,11806492736649853075488),(1274,1441220604195110944),(1275,247606446115881703097323814922),(1276,139104932552885),(1277,8929070911221921120426),(1278,100953940049925980071518222),(1279,4722888963654916227154),(1280,133055605555412),(1281,1094498968963309715),(1282,16980074653),(1283,117661570228375),(1284,221207),(1285,16980541613),(1286,1094478076094898330),(1287,13892796561),(1288,1139547061408850132),(1289,15089945614031377539106),(1290,1094477525197996179),(1291,13355924648406880313355),(1292,133055538421906),(1293,101167351849095),(1294,1540294300586926102),(1295,12765628834750780792858),(1296,1540294300586926150),(1297,4612231017208245321760),(1298,12282183827),(1299,136905439797450),(1300,12282175630),(1301,2150183023526277184971203076702218),(1302,6936818045462168944774),(1303,819741454247182390),(1304,9335147007963584700620),(1305,100616790794378),(1306,1360165705768886310),(1307,133606435152087),(1308,2535600816102142132265419658395682),(1309,819740897712545809),(1310,1058448728715903115),(1311,4612194984013112541201),(1312,14315123789751940145186),(1313,11806492700365566509081),(1314,14905419600110645796898),(1315,102816485294234),(1316,16309305557),(1317,133606435250389),(1318,119861130453138),(1319,133605830647955),(1320,282280555164959807612756787240),(1321,842273196279382070),(1322,1094478076094660755),(1323,12617998490),(1324,1950085030084952078),(1325,38687655585709916623675414),(1326,98416425255046),(1327,8966135548799832473746),(1328,788223404419432497),(1329,891425031574052344718489354278),(1330,73450582456316567458594962),(1331,3367548648892260790728930442054176270729756678),(1332,8929066404873044705419),(1335,14429937811),(1337,14698004619),(1338,14429913271),(1339,1360149213027319846),(1340,1878064824006098994),(1341,4722789847626051567654),(1342,11437499272096421175334),(1343,38687840053155602192711712),(1344,594281947880267333963476230187),(1345,599232499111764944048062873743),(1346,11806479189566281744401),(1347,120410684416142),(1348,14698496157),(1349,100615448510550),(1350,963870386017198219),(1351,101167352037514),(1352,1139544858627047580),(1353,136904970035387),(1354,1360169554059583526),(1355,12550643862),(1356,12349530259),(1357,139101979771053),(1359,138554572284028),(1360,6774919088359350094984720541106190),(1361,120409141239978),(1362,563001634427650090),(1363,120409074057386),(1364,11745280135),(1365,11745304711),(1366,14698094739),(1367,103366643761291),(1368,102814606057614),(1369,11806479219253901197359),(1370,131955691208848),(1371,102816753819818),(1372,76473487157030168680571050),(1373,9335106460720444039306),(1374,118209245298823),(1375,1089998668676251814),(1376,7933045820878834753671),(1378,134156727500975),(1379,968389380350853254),(1380,127005942538378),(1381,827014676003959744623005843470),(1382,14429692051),(1383,112712559599764),(1384,73450730012249808406995078),(1385,968374534997622918),(1386,950362337122140307),(1387,15906562251),(1388,968374534997680271),(1390,9298248997517256466510),(1391,1139513522210095274),(1392,1974499),(1393,1139547611231781052),(1394,8486321992267675230262),(1395,842270998598467727),(1396,1794195),(1397,1736849),(1398,34760565381073157853954070),(1399,9150666042132076363920),(1400,120410819084442),(1402,1974425),(1403,13355929156955920621615),(1404,8486484108109022879815),(1405,9298212923638247186507),(1406,1094503367748239538),(1407,846820508149126330985944309782),(1408,76473561182725833286451372),(1410,6936818041062713122950),(1411,13577943152318638596144),(1412,10268844167),(1413,1080994218401956011),(1414,73146875099735434166681735),(1415,13208386729564038815782),(1416,827018908129880225243969806383),(1417,8486484144393913065499),(1418,9298194954321929101383),(1419,12282208403),(1420,109412029908202684592807978),(1421,133602945056915),(1422,842273747645841542),(1423,9298276032309361516649),(1424,12282183833),(1425,828762946549137542),(1426,828762948495360138),(1427,11745280145),(1428,9150675058121249792105),(1429,9335174031207394869404),(1431,124806650757288),(1432,842273747646120104),(1433,1761425),(1434,4464621029223607566361),(1435,4868347803239040392869649710440480),(1436,9150404784419448447030),(1437,15705333935),(1438,2040049),(1439,73450729886136376067539078),(1440,8929174493463661822102),(1441,1090000867967713355),(1442,1094477526137757831),(1443,6899911046515666509959),(1444,102816283967549),(1445,842270998262898835),(1446,8523238036351483216022),(1447,11437499272096421175318),(1448,1121521114201645228),(1451,810742502202212376),(1453,8486430115490425069607),(1454,102814740168732),(1456,1080966725309087856),(1457,569508639874179046496250413171),(1458,9150620988537844391975),(1459,133605361377434),(1460,233104854622302),(1462,10335936647),(1463,1261703),(1464,11806492730052850343968),(1465,11437247068317056942099),(1466,842257802512646278),(1467,747786514375139103323181146126),(1468,96723363782084074471358512),(1469,16644964481),(1470,124806113878154),(1471,1116995522328051832),(1472,846824135369716860208856883222),(1473,599232500292500697545736077446),(1474,12617998493),(1475,11437769535353063399462),(1476,411078048925814595148352666896638757109794),(1477,102816082534545),(1478,824258249557745814),(1479,10537345171),(1480,11745312913),(1481,1914089222441812010),(1482,10537279627),(1483,1261591),(1484,4612194984015730294826),(1485,1253521),(1486,113811198754843),(1487,120408000118923),(1488,8080520683831348641926),(1491,963870381587243063),(1497,4125806661722910743014263376384913609589063714),(1499,1139547611030438101),(1500,11142099159290017587238),(1501,139104530112700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8bc3db878f0f51 0x154411289a7163e 0x53c01c80f50892 0x2626486820c90ff) (w 0x253e11785d9129d 0x253c3c683d5135d 0xe442783930542 0x1a2c1ca89510f0a)) (q (w 0x2e4106883f072e 0x2e605c89890f16 0xc6c14f82f30d39 0x241432285d50fae) (w 0x2e23ebc2250aa2 0x1fb205cc20d0e4a 0x4ea106c0b9077a 0x288c16f85710226))) (q (q (w 0x2404575837b11a6 0x1eec15083f507de 0xe44ef873d0f7a 0x1efa427c0b9041a) (w 0x1ae2427c84f13be 0x253e34b87b5045e 0x241417382250d09 0x197443386750a7e)) (q (w 0x154427f852d0cae 0x8bc35d4657892e 0xe422486570d32 0xa841fa894e92a3) (w 0x262601c873f0f82 0x1cec34984350ea1 0xfd422444358072 0x10d24dfc0391377)))) (q (q (q (w 0xda221ac9bf0cae 0x2e420c884d06ea 0x195e0a68a3e86d3 0x1edc34c87570db6) (w 0xda40928113086a 0xe8c1da8aeb1312 0x213c10680b90fda 0x534575869a886b)) (q (w 0x40c08986dd1162 0x8f43f68369076a 0xa843e180b90eb2 0x10d43e280390e86) (w 0x4941b4420d841a 0x2322106c0b9041a 0x2e410687ed077a 0x158a106c3f3121a))) (q (q (w 0x232c3a343b585e6 0x25cc1e887ec886b 0x195c49e45638172 0x232c4a4830315d6) (w 0x24ec05d80b90542 0x251c2158747041a 0xda40928113014a 0x250444c80b90072)) (q (w 0xc7a32bc20d0ac6 0x1f9c150814d0b96 0xb7c10d81c3058e 0x2aac2a58747127e) (w 0x24c449e83790856 0x2bac19a80a5128e 0x49408f81130246 0x20941e883ff0206))))) (q (q (q (q (w 0x250432b84290fda 0x2ec49d88990ac6 0x83405c80390aa2 0x70c2648104863f) (w 0x12142168920820b 0x41416385c10c56 0x44c3a986d705d6 0x105c1a88103024a)) (q (w 0xd943d983b90826 0xe4c19a837d111a 0xd4618f83950172 0xe41ca82a10e79) (w 0x232c45687528ac7 0x2241a887bb0ac6 0x223440283650bba 0x8343c3837d0172))) (q (q (w 0xcd401c873d0f7a 0xd4618f8393072a 0x105c11e81250ea5 0x1eec27e83d307b6) (w 0xd443f789af0ac6 0x1e1c3de873d066a 0xe4c10680b90072 0x1d421a8c31f072a)) (q (w 0xe5c4a789511196 0x8340528351063e 0x1f5a1edc2a10072 0x158e33c869d029a) (w 0x197c34281051175 0x40c0898563045e 0xcd41cb83b9082e 0x131443f41058726)))) (q (q (q (w 0x41434986b50ac7 0xc7c1a883970542 0x8bc35241058172 0x1124082873b0d06) (w 0xd4418f83970072 0x58406e8144820b 0xee42098a5f071e 0x201401c883f06ca)) (q (w 0xc7c05c8105071f 0x1aec45c822e820b 0x1edc34c838f0b83 0x2e401c81050e82) (w 0x4161a8831f072e 0xf6c4a789510e75 0xc7c1cb80390892 0xe4c2ec810506a2))) (q (q (w 0x17041a84105863e 0x1a643db80390e82 0x244c18f8397020a 0x41441f83650c1e) (w 0x41605c831f100a 0xe5c34d856306a1 0x41435e8105063e 0x20fc1b287111226)) (q (w 0x2e418f8805020a 0x4941c68418820b 0x41618f80b9020a 0x4144d783d5107d) (w 0x41618f8393072a 0xc7e05c830312e5 0x8bc49e830315d5 0x24ec05c831f1282)))))) (q (q (q (q (q (w 0x8be10680bb053e 0x252c365811306d1 0x2564214822f1292 0x834052842b0172) (w 0x1c94082422f8072 0xe4440422f845e 0x8bc05c8125041a 0x25c44d68a26841b)) (q (w 0x4143f688250822 0x1b8205cc0b9041a 0x2e40828393072a 0xff408240b9841a) (w 0x1e3c30b40b98172 0x4160fb84bf029e 0x7de4a3894b1291 0x252421582a30869))) (q (q (w 0x2ec21480a51132 0x2bac082420d8072 0x19b449780b907de 0x249c48f892f13be) (w 0x8be49783f3020b 0x13e218fca370171 0xcd41dc8413091a 0x8c427e80b9125a)) (q (w 0x3440a588df0d02 0x24ca1a8c8990176 0x44c08b841906ce 0xd444a341178172) (w 0x10ac3a38429022e 0xe4117831f014a 0xd46117831f12b2 0x1b1c3aa88d11445)))) (q (q (q (w 0x1f0a1b2c8bb0eae 0x1d0c36e875911ae 0x10ec32f81b706ca 0x24043fc8aeb06f2) (w 0x2094081811307de 0xd44106822f0172 0x19a106c0390892 0x1aec27f80b90892)) (q (w 0x1ae401c86a5047a 0x8344ac86bd0d4e 0xda033c22f06a2 0x2f449e88b3037a) (w 0x3dc575836b1176 0x20941fc89710206 0x52c4b385cf0b06 0x1dc405d80d1053e))) (q (q (w 0x251c21586ef0eb6 0x1d1c4ac83f3022e 0xfcc21480a50856 0xde033822f0072) (w 0xdc05c83f304c9 0x248a01bc22f00ce 0x1e3c36140678242 0x24f40a78225097e)) (q (w 0xee44b98aeb1282 0xc7c20b89591132 0x2e401b8105024a 0x25cc032866c817b) (w 0x247c151892f07de 0x2f401c8927124a 0xb740ec815c80cb 0x2c405c803913a6))))) (q (q (q (q (w 0x105c429814116de 0xdc05e8065024a 0x1941f9892e80cb 0x2e401b80651526) (w 0x1960448146806f 0xdc044c4c10171 0x2f61fa892e806f 0xfd401b4105806e)) (q (w 0x83625b80b8837b 0xc7e08288030171 0x170c323881d1109 0x40c0898947029a) (w 0x5140a0893f00d6 0x37455587c7127a 0x2ec01b85511612 0x10a4173875b0ee2))) (q (q (w 0xe4052842b0e8e 0x4140de820d1282 0x83418f86f0841b 0xe40de80a50856) (w 0x6f60828037155a 0x6f409289570bb1 0x130401b80b9020a 0xc9c28040378172)) (q (w 0x6f64648036820b 0x28dc05ec0bd045d 0x145c4b9420d8172 0x8be01b80b911aa) (w 0x130c49f8b5b10ad 0x1d1c05d80b90072 0x494052842b01a2 0x256408b8947104a)))) (q (q (q (w 0xe425f820d0176 0x6f401cc0b9017a 0x49408981f68177 0x2ec4ac80bd104a) (w 0x7b424940bb8072 0x152c27581db022f 0x216c3fc837911fa 0x2e6c4128ab50742)) (q (w 0x2e405e822f0072 0x9941644039806e 0x2f401c80bb07ea 0xde04480b9006e) (w 0x1b1a01cc65f115d 0x1f7a044c6a70296 0x53434e40b9806e 0x15542ab87bc8177))) (q (q (w 0x6f601b8998817b 0x1b3a0fbc103143d 0x1692106c6af0296 0x1a4a117c03702fa) (w 0x125c4744265844a 0xd4622e8974863f 0xc5a1b2c14d0d19 0x112418e43678432)) (q (w 0xe3601b87ce86d3 0xe3e2ac855d0f89 0x17b21edc0370bd9 0x19e2214c0370892) (w 0x52c0a686a100ce 0x484491865e80cf 0x19e033869d0c1a 0x3b40a2807b0071))))))) (q (q (q (q (q (q (w 0x1df2033ca6f00ce 0xa7c35743438686 0x10d641b8b708857 0x1236348817d0d05) (w 0x582280c8150e19 0x23fa08ac119022a 0x156454f4119886a 0x145e0ea815c886b)) (q (w 0x1cf22a8c2a11251 0x20f22b1c7ab02fa 0xdc3264583806e 0x3841a681448b4b) (w 0x170e01b85fa8b83 0xdc1aa85eb0811 0x283402c88088b9f 0x17b617d88f68bd7))) (q (q (w 0xf822fdcadd0ef5 0xdc20543e1806e 0x102601b84088817 0xf9a1f2c03707c9) (w 0xdc1f143e7806e 0x103e01b840e87c7 0xe221c3c037070d 0xdc1c14389806e)) (q (w 0xe2e01b838a8707 0x257230bc0371125 0xdc4064647806e 0x195e01b898a8c9b) (w 0x198232fc0370fd1 0xdc2a94661806e 0x19b601b866e8aa7 0x25fa337c0370fb9)))) (q (q (q (w 0xdc4c34681806e 0x17be01b85ee8d87 0x46a1dbc037076d 0xdc550411b806e) (w 0x1e3e01b8aa48dc3 0xc123e7c0370ff9 0xdc4ff4305806e 0x1f2601b87c88faf)) (q (w 0x2b2a3eec0370fe1 0xdc2d347df806e 0x14f601b853c8b4f 0x16f2333c0370ccd) (w 0xdc4b045bd806e 0x1fa601b8b688fcf 0x10323f6c0371731 0xdc478440d806e))) (q (q (w 0x1ff601b890e8fe3 0x29ea2a0c0370a81 0xdc254480d806e 0x15ee01b857a8953) (w 0x178a334c0370cd1 0xdc2b345e3806e 0x66601b81988acf 0x218240ec0371151)) (q (w 0xdc3ff4837806e 0x20f601b8afe8fff 0x1f82426c03711c5 0xdc11b47e1806e) (w 0xe1601b8384846f 0x2002427c0371701 0xdc4f44801806e 0x215e081840e806f))))) (q (q (q (q (w 0x46a430c5ff07c9 0xcec1f3487f897a 0xd544fe87849103 0x13540f5846a910b) (w 0x131c08d488d89ae 0xd540e185a69127 0x11c41a584589133 0x22a60ce82008697)) (q (w 0x1c1600487051205 0x1682454c8a91711 0xc5a2d0c5d50b52 0x15a40b1829b05c2) (w 0x5d40bd81b90382 0x17542d482050406 0x37406c85da915b 0x112c25f87ac915f))) (q (q (w 0x23bc10284d70712 0x22c63bc86970436 0x10ea459c1211479 0x2e42e548bb86f2) (w 0x219c33648cb862e 0x235616f88ca91a3 0x53436c837b1355 0x235e2ec8b9b0d2e)) (q (w 0x20d440988b10f69 0x2e4340863b1096 0xe4c2ae87bb11de 0xff42ec87c10732) (w 0x1c9c10b81110eaa 0x43408785db1556 0x1a5c0a686d911ae 0x6dc33443939736)))) (q (q (q (w 0x40c2ed802d041e 0x2e2c5c880ad0eaa 0x53c34b807d164e 0xe4c35c814b0db2) (w 0xb618783130422 0x1c9c10c839f0f75 0x1ae40a78697005a 0x2e448c402d8726)) (q (w 0x25c44e4855f092a 0x1a5c1cd839f0f76 0xc4e1c986b9029e 0x135c3da84bf1651) (w 0xe7c3dd89710fce 0x1ae40a786970736 0x2e431d85590726 0xb418987c30ab2))) (q (q (w 0x17c0878136805b 0x1b6457583d7005a 0x1ae40a7814b0d2e 0x70c361402d8726) (w 0xde2ae803680bf 0x2452189c2f316e1 0x9345a543938cc6 0x49c05884168cc7)) (q (w 0x17a62f483869163 0x170a46bc2b50525 0xeb420745c3875a 0x10d459e838e91bf) (w 0x10d654383c6871f 0x1eea471c2050235 0x23c624e88e98abe 0x1d4a47bc55f0dd9)))))) (q (q (q (q (q (w 0x8f43a9490f85aa 0x12ec3928b7a9233 0x24862af8752923f 0x1e52492c55f0dad) (w 0x157c35b49278abe 0x24be2af87869253 0x24c64cd83ad11d1 0xe3a499c1250e19)) (q (w 0x169434c493b9272 0xde449885ce927b 0xfe419a83f3125e 0x173e1c7893b16f6) (w 0x173c038855f0d29 0x2dec1fc83350736 0x131c3d545cf9276 0x21744e689318abe))) (q (q (w 0x23a41d684090c0e 0x24ec5bd83f3125e 0x24fe59d849c8c0f 0xfcc2e7811b0c0e) (w 0xe3c49d8b7b07f2 0x173e1aa840108f2 0x2dec1fc83f3127d 0x100423c838f1276)) (q (w 0x24fe2af87aa8c0f 0x79400c809f0391 0x10c213848512da 0x10bc19d863908a6) (w 0x20d43b387ab0dc2 0x19242fe862b0fd6 0xf8c2fc8605081e 0x131c2af8355075a)))) (q (q (q (w 0x181c47481f9123e 0x24ec5bd83f3125e 0x1bf4460898c884f 0x23a421380c71262) (w 0x2dec1f9892f0c0e 0x2d32213c3551276 0xb7417d8b31056a 0x14cc22c460785b2)) (q (w 0x222c0ca8871066e 0x40c5b0811d0242 0xeb40db87490c0e 0x169a19bc4db0872) (w 0x2dec1fc8aeb11f6 0x1a5419b80711276 0x344575855f0e7a 0xfe41fe8929018e))) (q (q (w 0x46c1aa8479071e 0x2dec1f9892f084e 0x27c407b43379276 0x13f40a5813308e2) (w 0xbec273892511ee 0xb7416c823105fa 0x18042c383fd1252 0x24bc1f185f90c92)) (q (w 0x2dec4fc810307e6 0x70c490838f1276 0x109c08d85cf036e 0xf8c2fc8605081e) (w 0xfcc49783ad066e 0x3de1aa893b16f6 0x2bac47d80a70d29 0x18042d480f70abe))))) (q (q (q (q (w 0x24bc1d6833707c6 0x24ec5bd83f907e6 0xe3a07bc4270236 0x2dec1fc8335135a) (w 0x24ec07b88e91276 0x1c437e88f081ef 0x24fc2af8aeb0d2a 0x109c08d80f7018a)) (q (w 0xfcc497840106aa 0xe3c49d8b7b07f2 0xb7c0bf40f788f2 0x10642b989210206) (w 0x23ec1f989db0e3e 0x2dec1fc838f15d6 0x249c03883751276 0xcd4575869501ee))) (q (q (w 0x4ce49d8b7b07f2 0xf1c21a80b715cd 0x22fc09283771336 0xfe43fc417f8e3e) (w 0x2b1219bc93b16f6 0x2a242898b2b04da 0x46c0bf833713b6 0xfe419a83f30266)) (q (w 0x24ec07b892716f6 0x1dda07bc55f071e 0x46a099c91f0abe 0xa4439e417f8986) (w 0x139c14f81730462 0x16a43248315040a 0x157c30085f90baa 0x273425f893e84db)))) (q (q (q (w 0x234c34a807104da 0x130c575811b11f2 0x14c416f8927075a 0x152c47489dd09fa) (w 0x1ecc255899b0a8a 0x24a41f9892f0abe 0x2dec1fc833507fa 0x24ec09980f7071e)) (q (w 0x4ce25b896481ef 0x51a136c4d90a89 0x2404689150166 0x276218ac0e5001a) (w 0x4842df43378172 0x1d3c254872c871f 0xeb4205440196ee 0x109e1d683e68817))) (q (q (w 0x27b221ac0f70171 0xe12238c00901d6 0x2e431d44d9829e 0xab4355453389ae) (w 0x16fe11285a48b0f 0x19b22e7c0f70d85 0x181e302860181ee 0x13a431cc6490c01)) (q (w 0x1bf607b866e8dc3 0x8f438fc0f70c99 0x150621085409117 0x14fa460c5ff07cd) (w 0x3dc3eb48e991a2 0x23de2ff86fc91e3 0xe1a48fc219066d 0x29e43364885910a)))))))) (q (q (q (q (q (q (q (w 0x249607b838c9243 0xa52493c8350d01 0x2e2c3664929940e 0x24c60a58832925f) (w 0x20c43e8844911a9 0x1ec54589710432 0x248c54b839b0e36 0x1e1c5c58b9b12f6)) (q (w 0x1b3400280f7073e 0x1b3400281111262 0x44400248d59262 0x1a2c12080dd0282) (w 0x2354345808f11aa 0x90655a8272811f 0x50441880fb1361 0x1ab436685b110e6))) (q (q (w 0x23c002814f029a 0x4da047c8d50d16 0x30409b40fb8126 0x16c631586808183) (w 0x23a246ac08f0acd 0x1c6a474c4970aae 0x235616f84c711aa 0x1e32498c2190fcd)) (q (w 0x12fc3c289310ae6 0x235626388d50e36 0x23c26385e30e35 0x235646a878b0e66) (w 0x2ac458486f50285 0x1ab414f84d88deb 0x1a2c038876d1082 0x31c52d44d981ee)))) (q (q (q (w 0x23c37a81450d5a 0x1ac07b821909b2 0x1c6c399817d014a 0x3dc10c84a889b3) (w 0x136626c871b0e66 0x1e12254c0f70951 0x1a2c10d87e70982 0x6dc5a146f5872e)) (q (w 0x80c1c384950f0a 0x86c03884d50fce 0x20d433a85530b52 0x2684419493b8d02) (w 0x1bd43b6893b0d16 0x154c2ea8733011e 0x1c6c26c878311aa 0x49441244d981ee))) (q (q (w 0x23c16f85668deb 0x235410c8b0691ab 0x13643c686810cea 0x95a26cc71b01ee) (w 0x157c48f48d5816e 0x24fe04d82449277 0x2e1a4a0c4c309b1 0x89434585830ade)) (q (w 0x120c04785cb063a 0x2e439984d901ee 0x894422448381ee 0xb7c18c831b053e) (w 0x3dc2e58733011e 0xa7c4b3892e908b 0x294399808f0d5a 0x1e342e58b9b09b2))))) (q (q (q (q (w 0x1a2c1128904814b 0x29631d878d014a 0x23c1128ba70639 0x24be07b85cb0e66) (w 0x20ce399829f1065 0x83c5468abb15d5 0x5cc26c807d164e 0xcdc5cd82110906)) (q (w 0x294497868b1066 0x11e407b808f108a 0x2492052c0f70172 0x25043c2448385be) (w 0x13664a980a5814a 0x11ba419c27b14c5 0xe7c3c3446f8a42 0x85c1024521814a))) (q (q (w 0x16a4290868b00e2 0x1e0c3b6817d0aa6 0x1e1c39984b90976 0x3dc26c871b014a) (w 0x136607b8552814b 0x1cec1d68355081d 0x150a290c7350e62 0x2a043c0454391a2)) (q (w 0x1ce2399c205040e 0x21163a0855b119e 0x19a230dc9270c35 0x2112467c10705ca) (w 0x8941c648d18892 0xb94492492f81ee 0x19ba4a3c14d1283 0x6f24a4c33b10c2)))) (q (q (q (w 0x3dc2c1494b844a 0x150e1738542929f 0xf8229ec4ff0a79 0x2d8451643af875e) (w 0xbec37649518322 0x6244a8895385ee 0x1bb4137829292a3 0x2d82137c1891662)) (q (w 0xe0442846ed8322 0xc6414c82930462 0x160c2a9864b0baa 0x2c9c34a485185be) (w 0x130c42886d7029a 0xbe407b86ed126a 0x25440c9826f03da 0x9bc0c88a2c84df))) (q (q (w 0x264a137c19116c2 0x9be1378297049a 0x3ac2ee8b610791 0xa2c1e4c26f01ca) (w 0x165454746ed84de 0xb34137828d0dda 0x2abc59243c98792 0x1bb413786630792)) (q (w 0x9bc0ea8a328793 0x108436a426f8792 0x16c424243c98f72 0x1bb615087568b63) (w 0x2752428c0f7066d 0x16c24a8c8b303b2 0x25660e1895781ee 0x1b0a4aec0f70fe1)))))) (q (q (q (q (q (w 0x67c07c46c3847a 0x1d9207cc187033a 0x61e191832708fe 0x20320cec3a3081d) (w 0xf3c287419f81ee 0x199417385430a7e 0x17a426a450f8172 0x49c32c84168bd3)) (q (w 0x19661fd8a10824f 0x231a4b0c1d9155d 0x11d439548c788ba 0x12f42638247049e) (w 0x29642a944758516 0x1dcc202876c92db 0x25fe3b787790eea 0x24124c3c0f71291))) (q (q (w 0xcec21349898432 0x262e17d8a9a884f 0x2c7245dc3751175 0xe7401e498d81d6) (w 0xf60da80fd1212 0x48417c80610275 0x1cac2398677131a 0x186123828b049e)) (q (w 0x1c8c3908aed0e39 0x1a2a07ec7270e36 0xf8a0dac6911292 0x185a1cec949111e) (w 0x1e34366808f042e 0x192c4bf81b5073a 0x12ec07e858310ba 0x3dc19a892306c6)))) (q (q (q (w 0x31c118806107f2 0x12f4126822d0242 0x11bc4c684b701de 0x186127828b048e) (w 0x25fc1ce808f0635 0x2e442e864b0b96 0x12dc45f80f70b06 0xb7c25d83eb157e)) (q (w 0x8b607780c705b2 0x25fa0dac0710369 0x16a410181b50976 0x3f42c185530c96) (w 0xb2c0ec84b91742 0x844115822d036e 0x3dc29a803d11d6 0x484030838f08e6))) (q (q (w 0x93c11884bd01de 0xa3414580c7049a 0x263201ec98d000e 0x218437e406190da) (w 0x6d62fb897481fb 0x1eb43c88691143a 0x113421786928457 0x17f433a87eb12ea)) (q (w 0x1dd2116c83d0676 0x8b6116876f15da 0x1e5c34b81b5109d 0x1dba0dac22b045a) (w 0x1654265422d907a 0x9360908929157e 0x11d2115c22b0f55 0x75410781b1071e))))) (q (q (q (q (w 0x6d20d8c98d051a 0xa34077824d08b6 0x1844c681211246 0x93c063828b007a) (w 0x25243bb41b58462 0x116c11580f7036a 0x248c14680ef049a 0xf4030898d0242)) (q (w 0x6d612780c70516 0x1f1c115c0f70a65 0xd8e47c838c8597 0xb2c1cec0f711a6) (w 0x19dc0e882d905be 0x1c0da834b098e 0x116c09089230872 0x3bc06f8061049a))) (q (q (w 0xa2c146898d007a 0x1c6a0dac24f048e 0xe1c03580710362 0xd544ba863b1112) (w 0x1e1c3b6877f0d16 0x93422d81b50f0a 0xa2c12780611246 0x484077803d051a)) (q (w 0x27ac2734061931a 0x17e433a864909ae 0x1c8419d83e70bfa 0xeb407b87c7097e) (w 0x1c7426089230e32 0x6c609087270e36 0x15c21d849509a9 0x86405c863b0286)))) (q (q (q (w 0x6c407b81d90242 0x6c4491839c8363 0x130c4b082df0242 0x31c127823100c2) (w 0x37c077803d0516 0x26340908391131a 0x186179867a807b 0x2e320d8c7d30b05)) (q (w 0x20fc39841b58492 0x6a4455848883a3 0x93601e82948493 0x93c570886312e5) (w 0xf0407483ec8517 0x3dc4654295868a 0xd1601488188597 0xd2e33181ed0fa1))) (q (q (w 0xb7c1c8c0f707b5 0x24d40f68248873b 0xd2c5be895a8493 0xd2e00686630162) (w 0xa4c14b82491419 0x115459f4249849e 0xa5c1248a4f1042 0xd2e12780090696)) (q (w 0x1b2c2a081250edd 0x17b417c85cd0efa 0x86416f8b2f062e 0x123c3bb8809156e) (w 0x115408d80c50982 0xa6414580f71042 0x93c14b82930352 0xf7a145c2490206))))))) (q (q (q (q (q (q (w 0x9c400582fb0a62 0xa5c14981a909ea 0xb4415c43df849e 0x9241ef88090a62) (w 0x13d413882970352 0x56a168c24f0526 0x9241a582d10242 0xa2e127828b052e)) (q (w 0x57449a80550285 0x4942d142d1926a 0x3ac07782d10242 0xa2e145834b049e) (w 0x2ae2168c91f0f75 0x2c2c25983df82de 0x936126829087d7 0x49404380eb028d))) (q (q (w 0x63415a824c8873 0xf544648a0088df 0x11ce3e8814687ab 0x13ca23ac2190e91) (w 0xccc51844b38a26 0xefe00483be89cf 0x2dc2299c55913e5 0x1c43a45418abe)) (q (w 0xc4e2af83128b07 0x76a2d1c5551221 0x2448b41db86c2 0x4662ab81188b9b) (w 0x19622cdc1550b35 0xfac25845f787fa 0x12c62ab883687d7 0x20022abc55f134d)))) (q (q (q (w 0x344a845f98ab6 0x15462ae85508bfb 0x20722aec0f70635 0x155429e46598ab6) (w 0x150e2ac85428a7b 0x1c12094c129136d 0x62c10740e981d2 0x132408d418b810e)) (q (w 0xbec17b8b2e8ab3 0x272456b84188cc7 0xe641e881328cef 0x2be43bf413392e6) (w 0x4ea382c8850712 0x5cc126413b809e 0x1c6e03886948e33 0xf6a38ec9271289))) (q (q (w 0xab43ab4721853e 0xa8c32f47238d4e 0xf0412984fa8edb 0x1f4657d879a8f2f) (w 0x1ef2376c6ed0e59 0x266a400c73d0542 0x14ca40cc57303e6 0xbcc3ac481d8542)) (q (w 0x1f1241bc8910d8e 0xcec1f0484f8b4a 0x21d607b86c290c3 0x1aca394c7290eed) (w 0x21841f1873901a2 0x1240f0859a910b 0xa4a0f0c2c50586 0x20222cdc29901de))))) (q (q (q (q (w 0x2cfa447c5eb03ba 0x31c3264891968a 0x22ae47b8a1c8c9b 0x9441e0829515f9) (w 0x11743fd8944852b 0x1c410d857a8ff7 0x153e298854e8af7 0x232639d88cd0f6d)) (q (w 0x1a022e1c0f70b85 0x23363f588cb81ee 0x2612475c355070d 0x1342488c33b085e) (w 0xb9436544d1892e 0x24a60e18774922f 0x19a24a8c217128d 0x10c43eb498d8386))) (q (q (w 0x266649387049327 0x1a5a4d3c9110bad 0x20024d5c7bb12ea 0x26b607b83190a82) (w 0x1eaa4dbc98b12e1 0x1eec3ca87b3080a 0x86426a49bf8f0e 0x5bc4db88dc939b)) (q (w 0x24443c848dd9416 0x1dfe3cc87930efe 0xd1448580e30289 0x7bc0ae8ae3168a) (w 0x237440485eb0696 0x2e6c34c40e385f6 0x7be0a5814d0d76 0x1a7246ec00915a1)))) (q (q (q (w 0x2ee42b249b7855a 0x274e14d829d1482 0x27560e08073045d 0x293a4ecc0d316e5) (w 0x9ec27749e1886e 0x2e43f8880d0b96 0xc023f8c2e70386 0x126c40c85731092)) (q (w 0x1d44217874e8603 0x27a6572873a9033 0x249a4f5c1c3100d 0x2db44be49f181ee) (w 0x101434949f38226 0xcda4fec68d0d22 0x3ac14b48f991f2 0x28062ff83e293ff))) (q (q (w 0x251a503c0091619 0x3c41a34a23844a 0x2d40588248868f 0x256e127895b078a) (w 0xfb2513c33b1139 0x14fa1e0c3c108ae 0xfc222bc317099e 0xe9c36786cd1346)) (q (w 0x10c43eb83a30752 0x128451c856d0c2a 0x1b44333853d04c2 0x1b542ad86c90d7e) (w 0x6944db84ff0962 0x1f742ad852d0a52 0x1b6c2ad81b109fe 0x2e6c4d2867a8363)))))) (q (q (q (q (q (w 0x156c05c863b0a76 0x1b3c20e8a388753 0x191c29489dd054e 0x14fc36a85d907ea) (w 0x1b2435f83a911d2 0x2e4332865509b6 0x1b6c27f81b10ab6 0x6c44db86468363)) (q (w 0x26dc2d141b18db6 0x43c086860e8753 0x10c603888ea87e3 0x246c30985031325) (w 0xd5e1ab83550ad2 0x143a01ac03500dd 0x284c26e806f8ca2 0x125c17484810f1e))) (q (q (w 0x154c2ba87e90c56 0x1ba250c2e711d2 0x13143bd406f9426 0x12c62f8847d0706) (w 0x15a41c4801707c9 0x100c050835b0766 0x1ebc25884e912de 0x1c2c2f0834f08be)) (q (w 0x17fc2f887a50ed2 0x19243f4862b0cde 0xf3c26680bd0cda 0x125c2a182e711d2) (w 0x17d42f38757038e 0xdb4217846a838f 0x1fa431581c7065e 0x125c0378a130a86)))) (q (q (q (w 0x58c3ab84cd017a 0x1e94111870b043e 0x1bc11e88e70f9e 0x1e9438587e70942) (w 0x133405e85530aea 0x1d5c3db849705ce 0xa1450485bc838f 0x16e40e3829b0466)) (q (w 0xb9c26680bd0aa6 0x2e4434c40bd8eae 0x1aea0e3c5c70206 0xe340a0814f01b2) (w 0x50c04380810c1e 0x89425e87bc865f 0x171c07b81c7065e 0x71e3ab82bf0206))) (q (q (w 0x25b215fc1210bb5 0x18c580432f91de 0xe6c5758909027a 0x4f625e87ba80c7) (w 0x96a15fc2bf0285 0x1c64100435b8616 0x1c9c17181e30eaa 0x212c3938213071a)) (q (w 0xcda1b6c0f70d02 0xe121d9c2150552 0x100e393838581ee 0x3e2235c14f0709) (w 0x3bc2c98789128a 0x159401a8205018e 0x16142f8884b0b42 0x1a042a9836d0afe))))) (q (q (q (q (w 0xa9439f87c10cde 0xa6414f82a9055a 0x13043bc88ef0806 0x85c07b87a30e0e) (w 0x1ae434b814f0e4e 0x1c9c25b82d0806b 0x1f0207cc02d01ee 0xd407c82ad0b6e)) (q (w 0x16dc19740358d72 0x1e8c3aa81c306b6 0x3dc1d985530aea 0x1f0414f873f06da) (w 0x1c9c01a87b5055a 0xd635c802d0532 0x6dc16988a1057d 0x80416f806b11de))) (q (q (w 0x16a4016838d040a 0x5cc39380f70aa6 0x1cfc14c8035049a 0x1ae415687c1053e) (w 0x1eec1cf8696806b 0xd410c821701f3 0x247c07c40358e4e 0xb41be8035113e)) (q (w 0x3dc39385530baa 0x247c25d87ba806b 0x3e639380f7005a 0x3e415687250f81) (w 0xd635c80350ef2 0x1c9c44f8b9b0d2d 0x3dc05c85cb006a 0x2bd401a40f9805a)))) (q (q (q (w 0x26ac5648b288403 0x2e6c5908a2900a6 0x1cfc10087bb006a 0x1a0433a87c10542) (w 0xff407c829901ee 0x3e62618035806a 0x26aa100c10f0b29 0xe3431d821100f2)) (q (w 0xb7c07b8b290172 0xb643dd803d051a 0x12f42638a6905ba 0xb4090803503aa) (w 0x1ae4390873e80f3 0xb7c01688af01ca 0x2b407b8035160a 0x1de203cc0790bb6))) (q (q (w 0x132405187ad1102 0x9740f38245098e 0xa1c14283db0336 0x1e8c383829f066e) (w 0x19bc2ff80c7006a 0x1e2407b85530b72 0xcc07686b90e7e 0x1c15d8035115e)) (q (w 0xb403c8023005e 0xbe15182868047 0x19a2019c4c70069 0x1334031407981ee) (w 0x73c07183de8147 0x225c0118b268553 0xcdc11286970146 0xb7c2af803501f2))))))))) (q (q (q (q (q (q (q (q (w 0x28e4f8894c8047 0x2ca407cc5b70d2d 0xcc3f384d1044a 0xe3405f84d4857f) (w 0x3dc05c863b005a 0x2fc11280f8817f 0xab401183da817f 0x2ca44d58b9b0d72)) (q (w 0xb426680bf0f82 0xcc07b80b90c76 0xda011c035027a 0x130c3da40bf855a) (w 0x1eec05c863b057e 0x8c3e180f7006a 0x1d5454b86d8806b 0x31c2e5853312ce))) (q (q (w 0x1ae44a480b9055a 0x1de42ec87890f82 0xe541cc89df167a 0xcc3d6802d006a) (w 0x8e01187c301ee 0x50a016c0f70fc1 0x23ec40940338276 0x8e41d584e8806b)) (q (w 0x18c431a85610b5e 0x68c26784a70946 0xd3c023801b03d2 0x16a45878207101a) (w 0x192434087eb0aa6 0x10bc2d8836f0cda 0x4c409785c481f3 0x4c626086aa825f)))) (q (q (q (w 0x134c26482190235 0x18ec2a28495027b 0x156c3ee80b909fa 0x1aac25d86b708ba) (w 0x8e635983f30d76 0x4f215fc4bb0d55 0xafc35b845d092e 0x1af42aa80b90c76)) (q (w 0x1acc35a86ab0472 0x1aac26283f30d76 0x18fc31941318262 0x1174352817d0aa2) (w 0x270432e413d8d76 0x8e622e855b0a5e 0x4f411c829914e9 0x1aec48084c30236))) (q (q (w 0x1f7209ec6b307e6 0x8c50886bd09fe 0x1acc1f7813d0d76 0x12dc35b413d87e6) (w 0xc6a09ec4bf027a 0x175416f82fd0176 0xe1c24a85f30a96 0x2ee10c80710bd2)) (q (w 0xd5405d8aeb0cf1 0x2d9c33b40bb8ab6 0x2ec35781250473 0x1a8c35a86bb07de) (w 0x4f426384b90d6e 0x1af205dc3f30262 0x1a8c35b80bb1262 0x4f435a84c70972))))) (q (q (q (q (w 0xafe1de87148177 0x23a4168c4b90d6d 0x13fc15f802285a7 0xfcc35d82d309fa) (w 0x2ec2a985750d4e 0x1a9c173813d0d6a 0xfcc11c42bf8176 0xb4e4c688928473)) (q (w 0x2ccc35b89a50cf1 0xb7c2a58495095a 0x240405c863b05a6 0x4f405d86a70d6a) (w 0xafc35e82390206 0x1c433c423981ee 0x70c10c8aeb0b4e 0x1a9c1f784c70d46))) (q (q (w 0x8e435783550176 0xb4409e86b50262 0x4c627f88e88177 0x18ec4ba839b0cf1) (w 0x11742ad89010172 0x1acc1f986bb0d6e 0x19e205dc9df0176 0x249c4a6413d842e)) (q (w 0xafe07781408473 0x10a2168c2250cf1 0x16fc33c42d381ee 0xc6e3038a1e85fb) (w 0x1a82197c9bd0715 0x7ec1614337821a 0x24820fdc23d14fa 0xd6e11e86c312be)))) (q (q (q (w 0xdb635b80d10e79 0x8a099c4bb0265 0xc0c011436f89f6 0x10b4270836e8607) (w 0x209c011438d8746 0xfcc50e80a4872b 0x1edc4c087988733 0xcfc11c43ab81ee)) (q (w 0x3dc1aa85b10392 0x8e60438b7e8393 0xeac20b80b7154d 0x1dec11c806b0416) (w 0x21c30784c30116 0x2854011408b8102 0x8e646e8022816f 0x119c26b83110fc1))) (q (q (w 0x2e607b80b90c76 0xa9c155849f0a4d 0x178450980f7062e 0xcfe07b83668557) (w 0x78219ec33d070d 0x7860d0823d0536 0x2d6a1b3c0f70c99 0x1dda1d5c48d00e2)) (q (w 0xef401143b38e36 0xf6e27a8022877b 0x8a1efc4f30045 0x13e4011440389ee) (w 0x10de21b80228853 0x8a24fc8150045 0x13c401144a189da 0x129e27580228947)))))) (q (q (q (q (q (w 0xc5a18ec0f70639 0x136c12b431781ee 0x12b6289802284af 0x14ba258c0f70a59) (w 0x3dc29444d181ee 0x138607b852a89bb 0xf1a1dcc3b90045 0xf0c01143c789b6)) (q (w 0x135607b84d48787 0x14fa269c0f709a5 0x93c01144eb81ee 0x94e1298022849f) (w 0xc62128c2510045 0x3dc26b431981ee 0x13b64cd802289af 0x195a278c92b0045))) (q (q (w 0x19ac01144f381ee 0x139e273802289eb 0x8a27bc0f70cbd 0x218c01144f992ee) (w 0x140e07b85ee89f7 0x27ba287c4db13c9 0x136c4ed451389b6 0x14a626d89dc8a4f)) (q (w 0x2722135c0f704d5 0x2924011452b89b6 0x14be52580228a5b 0x8a29dc0f71485) (w 0x136c4f6453d94ca 0x150e42480228a7f 0x29a2125c24b0045 0x136c541455189b6)))) (q (q (q (w 0xc1607b83048aa7 0x8a2aaca550045 0x220c011455b9036 0x148e29180228abf) (w 0x8a2bfcb450045 0x2024011458592f2 0x169e4f380228b47 0x8a12cc4db04b1)) (q (w 0x136c28f45198a32 0x16be52f80228a3f 0x8a2d8c0f70b79 0x136c21d45bd96ce) (w 0xb2626d82c88877 0x8a206c0f70819 0x15cc01145bf932e 0x126e24d80228ae7))) (q (q (w 0xe021e2c3c50045 0x334011438189b6 0x171e07b889e819b 0x27ea286c0f70a19) (w 0x3dc0d545db89b6 0x179e07b87e48357 0x14120ccc0f70331 0x3dc3ff450581ee)) (q (w 0x17be4b180228bd3 0x8a2f9c0f71099 0x6b401145f5946e 0x184e45e8022835b) (w 0x8a318c4db138d 0x3dc53f46339406 0xeee26d83ba8c6b 0xdfa31fc4db11c9))))) (q (q (q (q (w 0x136c5a0437f89b6 0x195e26d8b828c9b 0x8a2c1c5830045 0x3dc117465d949e) (w 0xda607b8368845f 0x8a32fc7f70045 0x17b401145eb8bd6 0x140628080228bdb)) (q (w 0x11c22fdc4db0bf5 0x3dc446447189b6 0x19a626d8abe8ccf 0x278a335c9350045) (w 0x44011466d89b6 0x168607b85a08023 0x1002337c0f71159 0x1274011440181ee))) (q (q (w 0x12ce2598022893b 0x147233bc0f70cfd 0x2834011451d81ee 0x17f626d85fc8cff) (w 0x186a1afc4db06bd 0x136c1f5461b81ee 0xa2e145802287d7 0x25fa340c4db0e55)) (q (w 0x924011469789b6 0x1a8e26d88ba8493 0x286235cc4db13ad 0x136c1ea46bf89b6) (w 0x17de26d85f687ab 0x24821a5c34b0045 0x3dc38e46c381ee 0x16ee07b85ba8d9b)))) (q (q (q (w 0x26fa1a2c3450045 0x3dc4cc46d189b6 0x1c1e44780228db3 0x233a1b1c0f706c5) (w 0x3dc3fd471581ee 0x1c6e07b896a8e33 0x17a38ec0f71349 0x3dc3b6405f81ee)) (q (w 0xa5614a80228e43 0x8a393c7970045 0x3dc464472b9122 0x1d5607b89d48e7f) (w 0x26323b6cbbb0045 0x2784011477981ee 0xf061e080228f13 0x281a3cbc0f711f1))) (q (q (w 0x3dc22b47a389b6 0x1eb607b89cc88af 0x23521abc0f706ad 0x1fbc01147b589b6) (w 0x1f0607b87f08f77 0x1ba180c3010045 0x256c011406f81ee 0x1f3e58d80228f87)) (q (w 0x3e2154c4db0551 0x3dc1ad40f981ee 0x8e0da802281ef 0x1d4a0dac7c711c5) (w 0xb941c8435b9022 0x21c076814489b7 0xc6e210831a8f8f 0xdbc1d18607081d))))))) (q (q (q (q (q (q (w 0x21ec37883550206 0x58426484c30c22 0x47409087c702be 0xa7c0a583908c0f) (w 0x195c077894314a6 0x181c09284c916ba 0x1f1c08e812105be 0x145c0af82d5098e)) (q (w 0x181e09087c7023a 0xe423ebc7c716ea 0x2b5456347e1853e 0x1f5c07381470416) (w 0x181c2ca87c70c0e 0xbac20682c68c0f 0x3a163c1070842 0x56a007c229044e))) (q (q (w 0x2142113cabd10fa 0x10bc5c942298892 0x16a426c42eb9196 0x1d44182874e881b) (w 0x11960b684648f8f 0x1d443a7810b0e59 0x1f9632783cc8faf 0x1adc39e829f1115)) (q (w 0x1fc611e805e8fdf 0x170a3fbc4fd09ed 0x26ec32347fb820e 0xdc3a147ff8e82) (w 0x2ec0a584490ffe 0xfcc3a086c507ea 0x20265cd86828fff 0x20360a5814d0d4a)))) (q (q (q (w 0x14ac39e84950e39 0x17645cd86830c7e 0x204621a863b07fa 0x89410b887f0e79) (w 0x205621a85cb06d2 0x1b044f484fd11e1 0x1352360c4b9096e 0xb7c40dc54b092a)) (q (w 0x1b0439e8225124a 0x18ec1d6881512e2 0x2044362880d086a 0x1b063ff80a50e6a) (w 0xb942b3839f0e79 0x50403d8a52902b 0x46c40a872d028a 0x31c3608683164e))) (q (q (w 0x1bf42ff8a1d101a 0x1b143ff8735014a 0x104c1e885268d83 0xeec2ec86a4901b) (w 0x1ffc3a0852b017e 0x104441248158d82 0x10463ff86c1101a 0x1b0420883f910b5)) (q (w 0x1b140a588148823 0x14ac1dd85d90d4a 0xeee20886c10ffe 0x1cf44a0853b1425) (w 0x178445f84b90e5a 0x1cc44c383390e72 0x1cbc371873706be 0xe8c07e84350b96))))) (q (q (q (q (w 0x52c1b583e3074e 0x1cd44b883fd0d4a 0x29437e85ff143a 0x298a1afc6c50ffe) (w 0x188439c89e90306 0x15942c584b90b26 0x85c10e82a50e7a 0x185c4b382250442)) (q (w 0x14a4575814b0d06 0x172c36286e30e6e 0x14944a78907086a 0x108433985c2843b) (w 0x1a94067821d0e6a 0x31c4b883f907fa 0xeec3a186c506be 0x1cf2067c7ff014a))) (q (q (w 0x13ac21189730c32 0xfec17982a70b8a 0x1b1439786e30892 0x2ce421a86550cca) (w 0x1d0c06787410c8e 0x107419840cf8776 0x35c1ab85810812 0x288431e801f0136)) (q (w 0x1b8c39b83ad143a 0xfd405280f50e5e 0x182c2ff85d906d6 0x1cc44a7864b0dfa) (w 0x137423387dd1082 0x195440887431672 0x1d0457a873d086a 0x2ac1e340d787fa)))) (q (q (q (w 0x1cd40898415026e 0xfec1ba837b01ae 0x2ae06783f50bb2 0x35e19a837b04e5) (w 0xf5c54680fb0a29 0x50406b833307de 0x1a210ec1130286 0x4fc0f8804f0126)) (q (w 0x1cc2034c1370272 0x28bc46f8643118a 0x31c06580690206 0x182c1f083e3003e) (w 0x29437e83ad0bfe 0xccc1e583ef07ae 0x1cd435286e30e6e 0x1a606780ab043a))) (q (q (w 0x31c07688ab0149 0x1ce422d86688197 0xdfc052826b0456 0xa4015811b0436) (w 0x2bac3418145010e 0x20fc39889730e7a 0x1cd451780cb00d2 0x35c06780ab043a)) (q (w 0x1a605580cf00d2 0x1ce2055c14d1011 0x30437240cb8cb2 0x24c03b807b145e) (w 0x2c2451740938286 0x2ac36240938126 0x17bc06540938126 0x11241e884e70e7a)))))) (q (q (q (q (q (w 0xe7c48480690e82 0x24c1cd85b715d6 0x1c4c03887de8157 0x17c439c84c7097e) (w 0x1cd411586fd08ba 0x1cf43a08a89044a 0x2bd41fe83fb0ff2 0x1a94065c84110de)) (q (w 0x28ec0558683029e 0x1ce2055c0ab0d06 0x1cec22e80cf897e 0x8943a087e70456) (w 0x1d0c57a873d07fa 0x24e04986830156 0x4de3a087190e71 0x224a09cc2310805))) (q (q (w 0x11a439c85090f5a 0xb432c84f70c76 0x1b8c22480b9086a 0x24c05587430e5e) (w 0x16dc3a0839f0e7a 0x2ac0a786828157 0xf7a049c0930d4a 0x44407d40ab8746)) (q (w 0x3ee57583d712f6 0x7c621a865511a1 0x1cd210dc31f1125 0x12fc39d821b0606) (w 0x1d0c3f4862b03e2 0x1cb4398873d00d2 0xc643ea884483e3 0x139c16f852f0892)))) (q (q (q (w 0x1cf407d81f10eda 0x24c1cf8aeb072e 0x3ee03485b71736 0x24c26483850e25) (w 0x7c607d84490d06 0x1c4c04984490709 0x86e07d86830986 0x86c37e85f10fbd)) (q (w 0x86e10e81f10e6a 0x1bf405285ff0f91 0x50c0638a2f01da 0x1ac0388713028a) (w 0x1cc407d86830436 0x1b3406741f183e2 0x32c0f840cf8fbe 0xf92065c0fb0d06))) (q (q (w 0x51406383e3103e 0x17fc067806b00da 0x1b8c39b86fd0be2 0x9cc0528a2f002a) (w 0x1c941b5837b03a2 0xff41f9897107f2 0x1cd406580fb0d06 0xde42a5401586ba)) (q (w 0x32e0e382c280db 0x1b6a067c0710951 0x27ac3d740fb83de 0x233422741c78eae) (w 0x1b2c26d874683a3 0x19dc172865a83df 0x1e4c36a8751020e 0x188c41983cc83e3))))) (q (q (q (q (w 0xa742c7856d0c9e 0x8542d9421b8536 0xa1400e8282843b 0x88618781fa803b) (w 0xc0e34c814d0db5 0xc7e29e865d0b79 0xcc618f83bd117d 0xfb41a485f50189)) (q (w 0xcc60768331077a 0x16c198811f0dc9 0x16e1de865f082e 0x154209cc4fd0271) (w 0xb8c5d943318242 0xd7e156838486af 0x237c30883550de1 0xe6e150831886d7))) (q (q (w 0x1ba21d3c8c10df9 0x102a1ddc11f0246 0x14e436143c78842 0x8f41d681990b86) (w 0x23fc43386008797 0xfe624b82ea87bf 0x16aa204c2990595 0x3c43d144118206)) (q (w 0x105649d875281e3 0xa4220ec60b081d 0xeac52c44238532 0xba1d5c19f09b2) (w 0xf3c131402f81a2 0x23a41ef8391124a 0xf8c1d1839484c7 0x1bf438f85ff0462)))) (q (q (q (w 0xcf41c4439581a2 0xac45a3824c867b 0x256408d444f82de 0x1d14234c3270646) (w 0x14cc0f089f489bb 0xc9c46c41e185ce 0x103a284c639064a 0x14561928323173a)) (q (w 0x14a60be88cd08a5 0xc9c19084bd0e2e 0x14a2297c4b90ec6 0x8da294c3270642) (w 0x230a29cc829133e 0xb2a29dc3270642 0x193c16f858f053a 0x1d8429284e30a8e))) (q (q (w 0x13f410c832d0dd6 0x192c274823511e2 0xc9c2978767129e 0xb2a196c76b064a) (w 0xcb43b482a11692 0x11fc4b78231092a 0x18ac0db81bb09d2 0x253c46589570c96)) (q (w 0x138e0f18a2a865b 0x1aa4364814b1341 0x814035853912f6 0x18742ea85a90bfe) (w 0x1d8c0be853b0c3e 0x1d9c38b8219097e 0x139c57545398a5e 0x1c43b586870a7b)))))))) (q (q (q (q (q (q (q (w 0x20d4315838b12de 0x1d8c262875b1196 0xc9c19183210a52 0xcb43b2852f0ece) (w 0xc9c19185390eca 0x1d9c38b8219064a 0x2674207432d8a5e 0x1bf441a860b0716)) (q (w 0xc8c190875f1196 0x17c41c14529864a 0x1d8c29d861d0a5f 0xc84294831f086e) (w 0x1d9438b82790646 0x1d14284832d09ba 0x31c197431f865a 0xc8446583a7106a))) (q (q (w 0xc7c3ae83250646 0xcbe260875a863f 0xcb426e8765063e 0x13742608764863f) (w 0xc7e264831e865b 0xe9c30580c70a29 0x142619283210dfa 0xc8446588350705)) (q (w 0xc7c28ac75b0646 0x17433584dc863f 0xc7c39781230832 0x24ca294c4bf0eca) (w 0x1cbc2348745049e 0x14a425f8765063e 0xe0c3ad4469898e 0x261430e85f10992)))) (q (q (q (w 0x1d9c19383230642 0x12540c34383897a 0xc8c4b7876b09da 0x18b20c3c765064e) (w 0x13243ad81870a5e 0xc8c19083830ed2 0x11a43b184bd0ece 0x130428a41878986)) (q (w 0x255c0db8aa68707 0xc9c19184dd049e 0x1d940c3831f0e5e 0x17fc1d741878706) (w 0x1d8419583210dfa 0xca400180010dd6 0x277c0c3875f0eba 0xe27d89728003))) (q (q (w 0x103c16f81030cfd 0x18b42ea860b067e 0x38c3b5896f0c5e 0x1c5c2d3829916a2) (w 0x1f0c062882108aa 0xc9c191876507e6 0x1d9c0c3875f064a 0xca618f872f0002)) (q (w 0xc22195c2df0811 0x5b40b581ad022a 0xcac4c782910afe 0x1f0c24785a30cd6) (w 0x86425f824f030e 0x1cbc19484c30e2e 0xfcc0008767063e 0x181442b8248822b))))) (q (q (q (q (w 0xc841d38601018e 0xc7c39783250646 0x1d920b5c1870ebe 0x26144b78763086e) (w 0x103c30487eb0c56 0xc8412480cd0206 0x1d9c19283270646 0xc7c397824f0002)) (q (w 0x1d7c3b581150ed2 0x5ac3ae80ef030e 0x1cba066c31f0e5e 0x1d720b5c31f01de) (w 0xc94190816b074e 0xf042f2416b818e 0x6a421b86630bd6 0x5b6278824f0526))) (q (q (w 0x172442382fb0bd5 0x6540b687270936 0x93c14981a9019a 0xc7c397816b09e2) (w 0x1d8c22e85e682db 0x4543b4832102da 0xa4c14c84f102e6 0xc7c397824f02d6)) (q (w 0x2df2000c0010ece 0x198c2d185eb01c6 0x3340c380010f86 0x13c412782930352) (w 0x618f872f02d6 0x1d7c00085090659 0x3363ad875d030e 0x103a08ac0830eb5)))) (q (q (q (w 0x454316860b0822 0xa540e185c9090a 0xc9c191832f0eca 0x1d7c0008745064a) (w 0x1cbc13e80cd030e 0x332000c75b063e 0x45618f872f1146 0x4520b5c4c30529)) (q (w 0x1c5c0b585c9010a 0xc7c397827d0002 0x1cba000c0cd0eb6 0x51a042c31f1146) (w 0x1804063860510ae 0xc84042875d074e 0x61c3af83250646 0x1ac4f8838a810b))) (q (q (w 0xc8c1908001010a 0xc9419386e08003 0x17fc1f040018002 0x21619283210dfa) (w 0xa5c0a281731469 0x277c3b380ef0432 0x8c42d4831f0e5e 0x1d72066c00109b2)) (q (w 0x21638b80cd010a 0x1d9c1f089df0eb9 0x253c2ff8907130a 0xc9419383210dfa) (w 0x212066c7690ec6 0x131c0664115898e 0xfcc11b4085810a 0x114c0b98297018e)))))) (q (q (q (q (q (w 0x253c2ff8231120e 0x4543b186fd0002 0x1cbc04283270642 0x11bc2444001863e) (w 0x11bc0054085889e 0x4560a58676819b 0x1d4a0b5c14f0b8d 0x1efc39e87bd103a)) (q (w 0x10d42e589ac82db 0x1ddc329893a830f 0x16942fc8738835b 0x232c425820516ca) (w 0x2e6c22442378432 0x8dc038851b052b 0x158211bc1ad1276 0x1ce000807500e6))) (q (q (w 0x81c0db82bd121d 0x26c12e8a4100e6 0xa1c14185a50462 0x1cf42b187bd1002) (w 0x6b411b87a10e06 0x232c425894f0ade 0x100a03ac18705be 0x113c06642378746)) (q (w 0x97622e84d0819b 0x1bea18fc4e70939 0xc860a981590c52 0xc8e0058b3115bd) (w 0x96a192c35b0721 0x15d42ae83190342 0x47c20b425b8baa 0x29740a043278786)))) (q (q (q (w 0x1ecc20688128653 0x47c46d88be8657 0xcb621787b2823f 0x1e1a110c3110441) (w 0x23843f7836d110e 0xc9c08f8753155a 0x1ddc47587b2823f 0x1bf42f8833c864f)) (q (w 0xfd43c389bd065f 0x25c20f88410eee 0x3643ca87a10e06 0x16b408686d7023e) (w 0x1eac4de8944867b 0x182c50f87b30f12 0x1e1c3fd86fd0be2 0x3643ca877707ea))) (q (q (w 0x245b087530206 0x16b408686d7023e 0x5aa19ec841067a 0x1fd42d8416b853e) (w 0xd6c08381150707 0x10d42e582bb0dae 0xcf435b8b170577 0x4521c5c11f0f2a)) (q (w 0xcf435b86d7053e 0x1cf41d1c4350b96 0x4340a0438b8716 0x5ac2ac438b8716) (w 0xcf435b8a0f0d2a 0x1cf421a85cb015a 0xcba056c38b01ca 0x1e8438183e3074a))))) (q (q (q (q (w 0x1e5437e85ff0eee 0x1e1c1b6814300d6 0x47c19e8097159a 0x2b613c810d015a) (w 0xcbe2af85190571 0x2b60568b170e79 0xcf435b80e50575 0xaee08f8795015a)) (q (w 0xaec39e80ad0745 0xbe0be802e815b 0xab407288d70f79 0x254c3f083910e7a) (w 0xcf435b82d705be 0xaee0568753023a 0x15c43f08a250e79 0x47419e86b70576))) (q (q (w 0x2419480ad0ea6 0x2b43a9811d001a 0x1b5c19e86b70296 0x31c45587948577) (w 0xaec54b80e70f0e 0x39e08f80ad0ea6 0x46c28084bf0ac5 0x1f8414388d31722)) (q (w 0x39c2aa82df053e 0x39439e84d90b72 0x47415d8a97018e 0xcf435b80ad0ea6) (w 0x22da056c00d0012 0x42b440e78002 0xaee000856a823f 0x5da194c0010ac1)))) (q (q (q (w 0x453341778002 0xe2e000891c867b 0x1412084c0010211 0x433743a38002) (w 0x3e600080f8874b 0xaaa0e4c0010391 0x16e414340018002 0x1cf408d856309b2)) (q (w 0x52c54b86d68557 0x2bac3cb43af8d6e 0x1ef415683ef0c0e 0xfcc1fa83af0d6e) (w 0xf0621a85ca875f 0x46a1e1c14d0dad 0x4e438f43e18c0e 0x200406383e909ee))) (q (q (w 0x1cf41d783f30f7a 0x2b0209cc3af01de 0x26dc36d4347868e 0xc64112851a875f) (w 0xfa626c85d5124a 0x1cec3a8881d0f6d 0x85c05343ef8f72 0x10264668b0e814f)) (q (w 0x199a206c2990721 0x249431d81a505c2 0x104621a822b10a2 0x1c7c37e84df1401) (w 0x107e15180d10e42 0xa8425884df0509 0x4840878836886f 0x16bc305819c88a7))))))) (q (q (q (q (w 0x1d643a181990dfa 0xa3418283c4833b 0x2984492428d82e6 0x1e340a58b15051a) (w 0x67451480ef0d7a 0x1df43dc87b10fa2 0x13242618821098e 0x114c02c8103001a)) (q (w 0x1b7409081230f36 0x6760408145021e 0x1f12146c5330d35 0x2aa234c6bd055a) (w 0x2ae3ed886109fa 0x17721acc359142d 0x1adc415810f1556 0x25c06980c9000a))) (q (q (w 0xd6c17085650652 0x32638187a10ea6 0x11be16180490589 0xb8c3f5864b0435) (w 0x232c4a78851085e 0x1ecc2d281bd124a 0x1592242c7030f42 0xc34161449b8652)) (q (w 0x13642b78575169e 0xbaa24ec23d129e 0x246439e40f981f2 0x12f614c885085d7) (w 0x99e13882670805 0xe2a138c2a30cb1 0xb1403c81b90382 0x1b5a151c4d90aea)))) (q (q (q (w 0x148a0d8c6dd0362 0x1fca201c16102be 0x1afc1f644c3914e 0xb40a78698898f) (w 0x2ec1f9845b0892 0x51403d80290cd2 0x1326076834907ea 0x50414b82cd10a5)) (q (w 0x131c26481950a26 0x13261a480ed0012 0x3b40a0811100cd 0x2264349406787ea) (w 0x53c34286890d1a 0x2ec4ef811b11f6 0x23140a2806b010e 0x19c1fa80ed0dbe))) (q (q (w 0xfb41de84bf09bb 0xd2626480ed0692 0x23ec10181b70d45 0x1ac26c85a913be) (w 0x19341a343ed9202 0xa403580ed0802 0x23ec4e780870236 0x13642d480ed13be)) (q (w 0x1ec043811b07da 0x3b40a2837f0692 0xa0c15e8684868f 0x7fc0a7829f062e) (w 0x6ff 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34714767659307675242682296609783011436340995063842),(1,132506319208562),(2,14362820694),(5,98967590600839),(7,810745251450986635),(8,8043744285425212391538),(9,657604719695413264),(10,12215099446),(14,767611684168065468537604784168),(17,824258247879999602),(18,126455515504777),(22,8121024568),(23,93696215596118192817561625),(25,103364630364299),(26,91282754466637057448337422),(27,139096341544992),(28,85772108693537),(30,1121499123834839191),(31,53198934853679317580349574),(45,986406528108871734),(47,481917599077490714),(48,702640715096104976),(49,9335133493863080239249),(50,113809789468807),(51,118210050449441),(52,12214755382),(54,16980222140),(55,20771621605576233810990787261303758882),(57,14351922699557398528015),(58,74962256289203565623631904),(60,32989308600346),(66,9187320822454533054599),(68,837755302798901281),(69,1116995523670302840),(71,14362001441),(73,12214255649),(81,58829979639878),(82,14362787926),(83,1360130521329647633),(84,116560246309013),(85,7627032830268672713277070407032911),(86,16107331696),(91,842266599142613106),(92,66528037380129),(93,14429650968),(94,74962034730071763123576887),(95,139096341348377),(96,707149814161367180),(98,15705358563),(100,326701980344701921864874975172573725278214),(101,6369290704535133238451958136061979),(102,1121499123834781831),(103,3800385093794521276433),(107,116558769897624),(113,139100771770541),(115,264949393471234821048244518918),(116,8486470661088258408595),(120,7932937721842857205875),(123,8080196385067437056042),(124,20605366676720917908702815054700265506),(125,136349911810081),(126,5839044630),(127,1116992773615460380),(130,32040297801453765893636102),(132,14942272559708702466054),(133,108203104088588605979025455),(138,1441184320109912089),(139,8707921672961711906989),(140,37783101309053561758670880),(141,1425454),(143,1823976541990764550),(147,1053962721878720659),(148,120409073770635),(149,981886983818363026),(151,114852565094406978030247963),(152,4612231017211802509372),(153,1974491),(155,5030607089133979688548259638673422),(156,1080982120619196528),(157,846763051944370315),(158,684626311486234648),(164,10537255051),(171,203417369329699),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,95117554827398),(180,99515601338502),(181,1441182120482643985),(182,792357796619945124310748626976),(184,194621209362531),(187,255045873156951779398740230154),(188,13208413748962376736809),(191,1925166),(193,10846928735012546469894),(194,11806461172968749006865),(195,9150666024530091565088),(197,792729753094529159),(203,4169216388078565064718),(204,517946946456313882),(206,1135003323767808124),(207,26391433527334),(211,8486331036855090684078),(213,931005871798895159290219675704),(214,74962256181103973447884832),(215,833262149740863630),(216,9298276037809067155484),(217,14698520715),(218,11142617126028152455182),(222,68723436552224),(227,6125901788082387373775800200724527),(228,17780513774476179599319650408302002186),(229,10994736874783114616842),(230,10994736881380184383498),(232,57181517660198),(235,1058448728716075162),(237,76473229078273864857125019),(238,1053937981860438154),(239,1053944578930204810),(240,53175488817531951890484527190117826592),(247,7600896313666168094752),(248,4746623645332425819207001845456928),(250,9298001285247925452954),(251,12765845015779298992207),(253,6369444173129812637842476311650351),(256,11745337483),(262,981870490875019297),(269,33801217365467661710479232388333880489371964375074),(270,3991996744684384869592982791661288652735299618),(272,777520040665255825968759955489),(275,7932888173449453944978),(276,1116992773346951200),(277,7584153648),(278,846820508149536170097108508694),(279,463901001343385614),(283,134152364900435),(284,8486470661086043594866),(288,72543149942585932911870092),(289,282280554095039643588122443794),(290,2312442300355490579888528234397714),(292,842273745968218226),(293,1121520564580032626),(294,1121499123901980838),(295,102816619585650),(296,100617327632498),(297,102816350888050),(298,950361788171845811),(299,819754100241612915),(300,74053569468954403721560179),(301,8782565638935489725668479102959648),(302,1693419987928932408),(305,2535598340524442599377111775199264),(306,1053921485226065969),(307,115461137539186),(309,517970588104056911),(310,16980541681),(311,1080966727188471920),(312,544997684231462937),(313,954849443001335948),(314,134702725243050),(318,13893034119),(325,102816619053134),(326,96723363376734269283237904),(330,136351656845369),(337,247606143921333798935885725702),(340,1139513521807401075),(341,72544035498902454085812246),(349,1841990940500246534),(351,14429905050),(355,940939013525403961419945697309),(356,139104865165427),(357,4026990640),(359,136355885269144),(360,684626315781218328),(361,1116992773347049504),(372,11585118260682304167978),(373,8855274924974552252467),(378,2515266397298923014271456770277404),(382,45944494352646817999749144),(384,9335174021861344510066),(385,1116978479159509025),(386,517972787932479526),(387,100616455241875),(393,11806479219253095694365),(394,8486430116046624153744),(395,175925887434800),(396,175925887434784),(397,4612167953620597448730),(398,175925618933792),(399,626472924366164551717917212786),(400,1612415116274950179),(401,76471457997162163891142791),(402,8855274910680699306016),(403,100954161428932486692036622),(404,1751918947952836614),(405,72544182757539843632652302),(406,8855491060922825105507),(407,76472896852210410891444338),(408,842273197621600371),(411,5792975780659187466264),(414,411077715827796721407849408258558233034758),(415,1441214007192518703),(417,1135020366264647741),(418,842273745229897842),(419,118206560624673),(420,127008022519841),(421,102816619323506),(422,8486470663288824971407),(424,1657391190909968401),(427,33798608172834084806772845579677294219875745857570),(428,13355924648407215857675),(429,1080966175620202557),(430,1794205),(431,544961395582771217),(433,1080959577744703520),(434,981863889644036125),(435,83016886444082),(436,11807033199947459985440),(437,57493857411620293063866376159171895322),(438,8855256894083166822423),(439,124258908258418),(440,13318999609771288756258),(441,108202661326189092844003375),(447,435612941016522628358220527234660331364367),(448,623997044287575753677247668339),(449,6752183903911110189082),(450,30789479956497),(451,183623744045070),(452,183623744012302),(453,247605841542286926641138581510),(454,97863179329587),(455,1139513522344231051),(456,4026990624),(457,8486326530506415587471),(458,76473745082632192691462169),(460,12618694442787824951318),(461,1441218405239021600),(462,12684034080),(465,284382826427598206187929266003379983757773406944378909),(466,8782530964222715566986650928168974),(467,47834259308566),(468,113644783112542010760650780),(469,69520835506133846121111594),(471,1116978479695863836),(473,8855364976076176875535),(474,4612194984015327109137),(475,1504258905692315655),(476,120410819158130),(477,986390583378493498),(478,120410953375858),(479,8486488680436113793171),(480,321),(481,1080949679992348689),(482,8338910223695174844530),(483,104576695600647841765367834),(484,9298212941231439978587),(485,37783175023969513712836634),(486,921139219441970303187357696050),(490,139104664379507),(492,986406528176316550),(493,134155586650226),(495,563012083009683516),(496,14429937710),(497,188022327492630),(498,188022327394326),(499,1540278906820018198),(500,9150404794864540024864),(501,72544293987523164351414387),(503,792357796619918102712984354848),(504,1116979029653635192),(508,4612203994514123972650),(512,747786514375157185341655736334),(513,76171477031510404481728626),(514,111829881547431942942285874),(515,819738704729284624),(516,517972787999858726),(517,12765664863547799822362),(518,12415631392),(519,1558295504352788506),(520,297139765346355461898708992032),(522,8855274856800871374880),(525,120410617757883),(526,1932094273424539674),(527,544998782669348889),(529,100617260679225),(531,103367400792108542871592982),(532,1099002567986659442),(533,981868287690743863),(536,12322906976431190171665),(537,194621209395299),(538,413),(539,113650464570099624745295894),(540,986391135013691527),(541,1062978718233084019),(542,188431),(548,136351656902713),(551,1121499123834855559),(553,138548868112445),(555,940931148534666677370927677496),(562,9335174029561080242357),(564,1135043455740772409),(565,30789479899153),(566,13282196226605859799080),(567,1414163272303001611),(568,837770147146031219),(569,846779544618819726),(570,8855491099951259574315),(577,12683968544),(578,4868357695575536308212293714706464),(580,98967590625448),(582,8486322008206566809616),(589,247603725516224686323537100806),(590,4243016879570600337430),(591,842271545871089778),(592,134705409581170),(593,124808731189362),(594,13429788191944845393964),(595,134705409843314),(596,463901001410535438),(598,139104933027954),(599,8633923006042299809964),(600,206716307144760),(601,1139547610090717298),(606,12415533088),(609,6125881981042939786662924838977583),(611,8043748798918967836787),(616,206716307046456),(617,1657386792527921200),(618,202317723697200),(619,202317723664432),(620,432),(621,32439351377949),(622,1053962174001635361),(624,1693419988130267192),(625,2150183024433192946639856491315210),(627,1139542662825287794),(629,1711436585663037500),(631,1441220604195176496),(632,842273746773524594),(633,544983387359035417),(634,139104060350578),(635,8121122872),(636,101167351881842),(637,124259109585010),(640,70729060313450380912541810),(641,940939013525403965817992208413),(643,13429788193594314154028),(646,2914855805465093472273),(647,70730241085246973819846771),(648,10884029392041627942946),(649,1040433780785995891),(651,842269349062525062),(653,1116992772810154000),(654,96723215973965194959642656),(655,626472622134709627167352127603),(656,7018293144695921571928420030791706),(659,986405980367044723),(661,139104865845363),(662,15168348274),(665,1441220604195176480),(670,1139542662824730738),(671,6863013045421294633075),(672,1441214007192444960),(673,9335174021861613166706),(679,1139547610761625785),(681,569508639874179046496250486899),(683,508963936256000032),(684,1695790),(685,9298276030114432434290),(686,175925887369248),(687,1139547610090455154),(689,8855473083357954695207),(690,14315123789751604543522),(691,62126433886240),(694,15089887040847405711394),(695,3449143),(696,1135039057962598461),(697,139104932561010),(698,3547451),(699,1117021357562339383),(701,34155954825249060334985233),(702,3481873),(705,968376736503914610),(706,1099002566443196530),(707,927825094242844729),(708,3318049),(710,8043708243427744768027),(711,14794739135668052885538),(712,3187043),(714,11745312907),(715,3186987),(716,3219821),(717,118209782366265),(719,139104932561077),(720,130872972157180921396854798),(721,846779546565165170),(722,66524144861216),(723,842274297670320242),(724,3547439),(725,118209782169742),(727,8338874179505261527154),(728,32989308665882),(729,487304290122605574901487157182466651111458),(730,103916131229862),(731,2039953),(732,3547447),(733,96723363809133159824875552),(734,120410952908914),(735,1121520564311597170),(736,1035946125889749145),(737,517964540790104090),(739,1441182670238515217),(742,126456119541907),(743,32438948806682),(745,14698274955),(746,3547457),(747,1035908187906162790),(748,1671321),(749,6936818044912748806259),(750,1080944184179867760),(751,1072111691360831840131811246127),(753,544997681010171936),(754,8634098644228005576842),(756,62129386676241),(758,9335110950026084720754),(760,3514703),(761,74962256289170577322721336),(762,129207314866290),(763,139103992750195),(765,9298276019114752237646),(766,8670811987839701573747),(767,3514711),(768,416),(769,4464621029224211669024),(773,3514715),(774,702641815480746012),(775,1116972981198831736),(776,1053922586415644778),(777,120410952786034),(779,68722698223645),(781,481941791085092943),(786,108202698242195238399959087),(787,3416427),(789,3481963),(792,6863017558368448749683),(793,1017933924591100018),(794,2213825487468602114080),(799,1139547061341495411),(800,8855491110951476633678),(803,68727597850680),(804,3416435),(805,3449203),(809,1117005969499996217),(811,569518312461471699435135221875),(812,66528037625912),(814,124255217016946),(815,120410953302130),(816,4612231017761558331496),(821,842273747041992818),(822,579422134970316159343226077299),(824,11208425609),(826,3481969),(827,1441184320109936669),(831,846779546565034098),(832,9298280537012527595635),(843,7505070978810781986970028349177906),(848,684627416971264024),(849,129206374973555),(860,6899902032168378056819),(865,63779392602162),(870,56630687948814),(872,7505085835300621971024521898885170),(876,8634112174271494742030),(879,14429593735),(884,837749804301860922),(886,1116994974383554617),(888,927821796849270862),(889,111829881506892948957519927),(890,1794235),(892,981864992377716826),(894,428),(896,7896026202252887867535),(898,100953940049995807582707726),(899,70729097265501268822294642),(900,9150639005135377129515),(902,8633918497494601515146),(904,1134987379708313724),(906,50031738830877),(909,508966135547691040),(910,202317723697169),(911,30790016974870),(913,1116994972370288697),(914,2040015),(916,8855473096552094556231),(917,69520134538887693346193522),(921,747788327911460538984306098190),(927,96723216208173269390852128),(932,8855491099955487432747),(938,3800385095994014294027),(950,139102516641906),(956,481918149437284378),(959,59487983428382150590640564383324520527),(960,8855274904080005603375),(967,68723436568618),(971,1080959577744670752),(982,202317723697199),(986,950359589014364275),(989,139103926083698),(992,4612167936026800947247),(993,8338910223695779127410),(995,70730646787462470421659686),(997,2941249),(998,8486484121853924925523),(999,100616455217266),(1001,3449209),(1003,7261682063565781206096727329161263),(1004,3383599),(1006,66528239034471),(1008,32989040082969),(1009,8855364976073895190575),(1010,990463861641951598581708652594),(1011,68727060914224),(1013,3481959),(1014,563012083009732650),(1016,4243233054552609906714),(1019,16442662968),(1022,563012079788089376),(1024,1117024661197946937),(1025,15772377227),(1026,14698537099),(1027,11142297321521979711530),(1029,1441214006924009504),(1031,1116978477548412987),(1033,11142315338119512449038),(1035,1396182408629731366),(1036,8634112156672665083962),(1037,1657463763710648368),(1038,11806479223651947700256),(1040,1859759),(1041,69521167673662056447795350),(1042,1794202),(1045,14429667481),(1046,9298212957725321977899),(1047,13892968602),(1048,963850593868234838),(1050,3481935),(1051,138550948626493),(1052,3416379),(1053,837755852756664378),(1054,103371644061172647355605014),(1055,1736911),(1056,1695897),(1057,13651113095330943262770),(1058,113648177664763679797084214),(1061,3481903),(1063,9298275974030614200352),(1064,3758489632),(1066,1445686270402904086),(1068,11806479223655571611689),(1070,3449175),(1071,1228939),(1074,13892821131),(1075,3416445),(1076,1121496924475826326),(1077,14698029195),(1078,13893066891),(1079,100065826422838),(1080,1040432681274458250),(1081,12550611091),(1082,517946396431958042),(1083,120409073827982),(1084,824241204979908742),(1085,102814740168794),(1086,96217603424395),(1087,1974318),(1090,103371643899063401735405647),(1092,3383631),(1093,517946396499173398),(1097,1892398),(1098,1035930179346415677),(1101,1135035759427665981),(1102,13208413754460270542886),(1104,12282110087),(1106,1116993322700849286),(1108,411078048925822023393198867443441444667426),(1109,63228026216470),(1112,120409073836179),(1113,129205167079563),(1114,118209782104209),(1116,136349642858551),(1121,13208332681418425950255),(1123,299615645461810701747874029590),(1125,424),(1126,359),(1129,1080947483117223969),(1133,14161232019),(1135,12765664862997775466522),(1136,14698340499),(1140,563013732679901244),(1142,9150512881256066572303),(1144,63779392733266),(1145,9298086821201158496334),(1146,100616656593031),(1147,343),(1149,131951059410991),(1150,139104597401805),(1152,1761484),(1153,8486470663288824971398),(1154,1657393389933256752),(1155,3449191),(1157,136351858401432),(1158,1761487),(1160,886401642377635721902182555727),(1161,13892788359),(1162,8486326530506415587462),(1163,927827290380279867),(1169,10335953035),(1170,4026925088),(1172,8634004010904221769771),(1174,136353804820632),(1175,62126433763345),(1179,16980476117),(1180,2072817),(1181,62126165450784),(1182,9150233609146070204432),(1183,2312442300355490579888528234397719),(1184,32438814507037),(1186,1504258906229694478),(1187,32438814482449),(1189,563012079787966481),(1191,420),(1192,32438747373585),(1194,7896026203352466604166),(1195,58830449360938),(1198,481918149437308975),(1200,129205234262155),(1202,1053962723422486732),(1203,1441220603993653277),(1204,120409141239986),(1207,13356005721448725102666),(1208,2040012),(1209,1974484),(1210,202317723664401),(1213,12550643854),(1214,14698127502),(1217,13577857559735456055400),(1219,56630687948822),(1220,1657393389933256751),(1221,139101979762861),(1224,13577348635934797389872),(1226,116010826260627),(1232,11806425144171730042905),(1233,129207314825421),(1235,487322567697236210098364656279447784841295),(1236,139104597442794),(1239,1139544862251368652),(1240,10537304203),(1241,124806851911818),(1242,247605539200129040543652315146),(1244,1053937981860438159),(1246,1228815),(1249,7822266262949379375244),(1250,118211594018951),(1253,222108463186019),(1256,626468388938715869480406302854),(1257,7870322672225898957079418149060642),(1260,11437373171306787553299),(1263,1974487),(1269,91277847448039477437923375),(1273,14698127495),(1275,247606446115881703097323814922),(1276,139104932552885),(1278,7505070978810781671668024774901776),(1279,100617260679303),(1282,16980074653),(1284,221207),(1285,16980541613),(1287,13892796561),(1293,101167351849095),(1294,1540294300586926102),(1296,1540294300586926150),(1297,62126366629905),(1298,12282183827),(1299,108203325476538537428508710),(1300,12282175630),(1305,100616790794378),(1312,14315123789751940145186),(1314,14905419600110645796898),(1315,102816485294234),(1318,119861130453138),(1320,282280555164959807612756787240),(1321,842273196279382070),(1323,12617998490),(1326,98416425255046),(1335,14429937811),(1337,14698004619),(1338,14429913271),(1339,1360149213027319846),(1342,11437499272096421175334),(1346,11806479189566281744401),(1347,120410684416142),(1349,100615448510550),(1350,963870386017198219),(1352,1139544858627047580),(1354,1360169554059583526),(1355,12550643862),(1356,12349530259),(1361,120409141239978),(1363,120409074057386),(1364,11745280135),(1365,11745304711),(1366,14698094739),(1369,11806479219253901197359),(1370,131955691208848),(1380,127005942538378),(1382,14429692051),(1383,112712559599764),(1385,968374534997622918),(1388,968374534997680271),(1392,1974499),(1396,1794195),(1397,1736849),(1399,9150666042132076363920),(1400,120410819084442),(1402,1974425),(1403,13355929156955920621615),(1412,10268844167),(1416,827018908129880225243969806383),(1417,8486484144393913065499),(1418,9298194954321929101383),(1419,12282208403),(1420,109412029908202684592807978),(1422,842273747645841542),(1423,9298276032309361516649),(1424,12282183833),(1425,828762946549137542),(1426,828762948495360138),(1427,11745280145),(1432,842273747646120104),(1433,1761425),(1434,4464621029223607566361),(1435,4868347803239040392869649710440480),(1438,2040049),(1447,11437499272096421175318),(1448,1121521114201645228),(1451,810742502202212376),(1453,8486430115490425069607),(1454,102814740168732),(1456,1080966725309087856),(1457,569508639874179046496250413171),(1458,9150620988537844391975),(1468,96723363782084074471358512),(1471,1116995522328051832),(1474,12617998493),(1479,10537345171),(1480,11745312913),(1482,10537279627),(1483,1261591),(1485,1253521),(1487,120408000118923),(1497,4125806661722910743014263376384913609589063714),(1499,1139547611030438101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdfc102814f0919 0x10d42e580930756 0xdfe26c85b90b52 0x128c26e81b70925) (w 0xe4c03589c50406 0x13642d4837f028a 0x197c03383790692 0x23ec05d83a106ea)) (q (w 0x3b448689df0236 0x2aa436f83f5068e 0x20dc0cc406781da 0x30608680c081db) (w 0xe2086c14f0d09 0xfd405d434787ea 0x2b340338013029e 0x20ac4ef824080cf))) (q (q (w 0x43c4328149009e 0x19e599834700ce 0x177205ec0bd0f89 0xc344454241815a) (w 0x83c08d43478332 0x8e21a4c211041f 0x115c27040db81b6 0xfb60b484028473)) (q (w 0xb0a20ec3550839 0x15944e981b904f6 0xa6c18683a500e6 0x9ee2d48311053a) (w 0x115e00c801b0609 0x126024804b12ad 0x1f82025c1cf0235 0x8c41c641cf85ce)))) (q (q (q (w 0xe360be83730512 0x22a2249ca1d0f31 0x10dc1f144a385c6 0x10de3e9856f10ba) (w 0x261a1cac29f0729 0x22ac11644c981a2 0x217421b8492845b 0x192417586d0886f)) (q (w 0x172c0f042eb8c02 0x7863008839086a 0x4bc1e344938ffa 0x5462c48150825f) (w 0x1cf4131c2e704c5 0x1cdc371872d0e76 0x76288801c878f 0x185212dc21304b5))) (q (q (w 0x81215dc4330576 0x452103c20708ea 0x2bd435e4475855a 0x138625f806289bb) (w 0x1106220844309a5 0x1672269c4db0d89 0x88c00e44db823e 0xe42276c2e305c2)) (q (w 0x1cf417283e9052a 0x13b41cd42958d8a 0xf6e21683da89db 0x10b60a98a770e05) (w 0x4ce09983d51351 0x1d240de82e704b5 0x13643a987a10f7e 0x200415080bc84b7))))) (q (q (q (q (w 0xa842f184ec87ab 0x1bec39c823d0b4a 0x10d42e587ab0f3a 0x255a276c94f0ade) (w 0xf3415e84810a0e 0xb8c2b686370ca2 0x14164a7864b05c2 0x7a60df81e90901)) (q (w 0x14140d1819b0811 0x1206217839110a2 0x135a282caf50d65 0x1acc283c45d0616) (w 0x1f72284c2ad0d6e 0x264424a854d09fa 0x1d4a28ac6b70d66 0x146627f874f0fba))) (q (q (w 0x148e2b385071275 0xc921bbc377135d 0x13aa294c6b7055a 0x8e2221c4450886) (w 0x1a9a11cc2a70a16 0x135a275c6851736 0x135e22e86590622 0x268c47e84a703b5)) (q (w 0xa74111831c83b7 0x14be15a8630863b 0x10bc24081e90435 0x1e7c0f087b88903) (w 0x14e63c787b083c3 0x1c3a240c4810909 0x5540ac86ff0fda 0x15360e186d48a77)))) (q (q (q (w 0x1a9a2a8c4fd0d85 0x56415d4555883e 0xaee1fc80f882b3 0x8d415d834101cd) (w 0xa243e38461047e 0x1b9c3a6817d0fae 0x15bc3a8872d0e9e 0x97215dc94f120e)) (q (w 0x1ddc3b9877b1172 0x1d2c213874684bb 0x1a122b0c8f70e9e 0x15a63a787470af6) (w 0x1d4c35382710ead 0x41437942718e9e 0x4244e5410581aa 0x23cc42141098de6))) (q (q (w 0x17022b5c7730ef6 0xe341d3457f877a 0x1d544ec815901aa 0x11e40be833b06e6) (w 0x253c48384d90b72 0x1efc16386d68b03 0x157c12a84b28b13 0xea61d486da84ab)) (q (w 0x1a6c33d82c70d19 0x1d4c5cd8568858f 0x1d1c22e86248967 0x15a63a9874f0eae) (w 0x1f8c0ac81c10755 0x227431281d10682 0x27644a7890708ba 0x56626c85b902fa)))))) (q (q (q (q (q (w 0x7463bb83b31289 0x5643bd857b0d31 0x56637e85f103a2 0x1d1c3428781019d) (w 0xd062aa875683a3 0x62408d4555800a 0x6460c8811a8313 0x232043c0870235)) (q (w 0x7e40ee408d83f2 0x7560ea811a83bb 0x46a0c9c1930235 0x1f408d40818102) (w 0x82e105811a80fb 0x132a104c2090235 0x208408d44cb83f2 0x164e0fc8b628b17))) (q (q (w 0x154a2cec1f91229 0x2aac08d455383f2 0x6be0d7811a8b5b 0x46a2e0cb250235) (w 0x7e44dc45c5964e 0x69e0fc81a68b93 0x46a2e6c1f90b99 0x21f408d45958b2a)) (q (w 0x179e0fc89d08bc3 0x1c32012c1f90049 0x7e428045eb83f2 0xe4e0fc83928a03) (w 0x46a074c1f901d1 0x7e418a41d783ae 0x17be417811a862b 0x46a257c1f9095d)))) (q (q (q (w 0x7e4093426f84de 0x62e0c5811a824f 0x1c1a21cc4390235 0x7e41b145f983f2) (w 0x18160fc872a86c7 0x46a303c1f90f2d 0x2e4408d42018402 0xaa6154811a8c13)) (q (w 0x6d2045c08b0235 0x145c08d41b583f2 0x89e113811a8a2f 0x46a007c00f0235) (w 0x67408d43318662 0x7e60fc82aa833b 0x46a064c0c90235 0x14bc08d42ab9552))) (q (q (w 0x3c6078811a8a5f 0x23a08dc5d30235 0x1c040a1408f80ce 0xf8a2e9c0670282) (w 0x34411884fd046e 0x195405284f30962 0x1ad437e85ff086a 0x13ce150802c846f)) (q (w 0x8ba13dc9d904f5 0x40c160813f00d6 0xbc410982ca827f 0x205c143809b048a) (w 0x13dc2dc84630a16 0x5f426c802d0c8e 0xa84373874d0e9e 0x4fe09f82a2805b))))) (q (q (q (q (w 0x205c14380c701aa 0x85426c85b902fa 0x4fa122c2a10596 0xa0c06380d5042a) (w 0x13642dc82870596 0xa8e1508036827f 0x5b2160c5e302fd 0x10d42e582c1096e)) (q (w 0x155a160c2a304f2 0x1d4c342845d044a 0x16b42ee42f18e9e 0x1554420856888c7) (w 0x155e4a78907047a 0x210430cc6590d6d 0x5645cd86188c3b 0x241c13c861d0ad2))) (q (q (w 0x13642dc802f129e 0x11e40be82830aae 0x16e4160808f00ce 0xbe0bf82a109b2) (w 0xb0616f87f70a91 0xa8401787ab067e 0x12dc0bf84350b96 0x152c25381168aaf)) (q (w 0x12ac4d1836103b6 0x122c214411791fa 0x1524548841304d2 0xcd416783d109ea) (w 0xd7441281170bb2 0x1d6427f81aa822f 0x1eac55987b08357 0x172c150802f0e9e)))) (q (q (q (w 0x12dc0bf8557086a 0x1db45758698805f 0xe4442882df044a 0x1d4420836883b7) (w 0x20fc575815886c3 0x1eb424a89370a56 0x5fc10c8361011e 0x1ebc3ab847904f2)) (q (w 0x10d431d85cb0f7a 0x8f42194159805e 0x35400d82891186 0x274c4ec85910652) (w 0xcfc10281c1011e 0x2d9410c8a770ffa 0x5643e282e702fe 0x172c2d485b9120e))) (q (q (w 0x9e421a84d9129e 0x1e94385875708f2 0x12dc01787bd0f5e 0x55406a833c8037) (w 0x5f4403828913b2 0x138a0acc2bd005f 0x1d3c2548807008a 0x1bec5d941c18dce)) (q (w 0x70411e82e3005e 0x159c18e893b04c2 0x16a421a85cb0432 0x253c32584d90b72) (w 0x111421f84e4805f 0x73404d84da857b 0x11400b815503c6 0x201c53e8283050e))))))) (q (q (q (q (q (q (w 0x2eca04dc17d0952 0xb8c53e82e102ea 0x26c3a786fb047a 0xcfa0e6c219067e) (w 0x29f204dc2190136 0x9ee2b1877704f6 0x159c18e829b0381 0x1d343a984150432)) (q (w 0x13642d484350b96 0xd861f980a48383 0xaf42928279005e 0x1ada209c94f0c96) (w 0x10ce14f842987fa 0x8f4209856314fa 0x14dc23c82790382 0x6c0bf84d90b72))) (q (q (w 0x1c942db81d08827 0x74600d817f0e9e 0x276414480170651 0x2ecc2b2817d0952) (w 0x11bc16181550372 0x734186829d0536 0x8f415e808f0432 0x5c381827a802f)) (q (w 0x74411e82bd0e4a 0x11e413c8413011e 0x10d42e585370a4a 0x13642ba85b90b52) (w 0x6c0bf894f0c96 0x12b447e89708373 0x6e600d81b9039b 0x1af413dc3f70149)))) (q (q (q (w 0x9e43fe89a1005e 0xaf421a85cb0a4a 0x104e11e894f0c96 0x10d42e580170f7d) (w 0x13642ba85b90b52 0xca221fc94f0c96 0xa244ec80d508de 0xb9c299844593a6)) (q (w 0x1efc3818563014a 0x172c13c841307e6 0x15d42dc85a9086a 0x70411e82bd09b2) (w 0x6e423c894f0c96 0x1a9a245c01b02fe 0x1d4c04d829f07fa 0x16a421a85cb0e9e))) (q (q (w 0x1aca253c4d90b72 0xa7c0be84ab87fa 0x40c5cb871f0512 0x8f421f82e70332) (w 0x13642dc848b094e 0x6c292847902fe 0x2e6c35b443f8372 0x1df42c083608917)) (q (w 0xd860bf82790f62 0x2a140e7848b0d29 0x172c39283610ffa 0x11e40bf81c1086a) (w 0x6e621f801b0372 0xff435585810d65 0x7442db88fb06fe 0x23c13c84c102fe))))) (q (q (q (q (w 0x6e00d843f0372 0x201c130829d02b1 0x16e42d4892510a2 0x12dc00d415989b2) (w 0x16b45c785d68037 0x1d3c1b987468373 0x7461c2828c8383 0x6a146c22510a1)) (q (w 0x54c00e401b897e 0x29f417182e10336 0x13642dc839110a2 0x8f44a7864b057a) (w 0x66e0818608803b 0x8042d68b8f0e21 0x504155833686c3 0xcde10080c701a2))) (q (q (w 0xdce36e814d0d35 0xe921b2c3650d9d 0x16c443a830f03fe 0xaf40a981410206) (w 0x192c06380d314fa 0x13644a7871f0b72 0x13ba1bfc23d011e 0x17542dc857503f6)) (q (w 0x5ec14441fb85ce 0xa6c1ab43a581aa 0xd5e49d8567063a 0x126a21fc4ed0f5d) (w 0x60404e821f05c2 0x2d3c428839102a6 0xaf426c85b914fa 0xc744a7864b047a)))) (q (q (q (w 0xd6404ec4350b96 0x1c0c24087aa82a7 0xaf43008627120e 0x12064a7864b047a) (w 0x3b6081811301d9 0x50c08180c7068d 0x6c099448b828a 0x136e17789f6894f)) (q (w 0x249414d821f1369 0x25bc02684db0722 0xc74253875907f2 0x1d3c40c87510ea6) (w 0x189c21a85cb0e9a 0x1eaa1fcc01b0c02 0x252c348432d865a 0xf540a944db8f62))) (q (q (w 0x180431382790ad6 0x253c325842f09d2 0x2720a9c23d0036 0x1df435e8359053e) (w 0x10bc27486010c4e 0x138e11e894f0c96 0x138c0e782d10379 0x78426d815307fa)) (q (w 0x129c2ac80ed0c12 0x10a2271c3f90036 0x138c3df816d039e 0x172c13c83f9094e) (w 0x1141c343f9886a 0x13a41d881c9008b 0x253c32586fd0be2 0xd5423f84991632)))))) (q (q (q (q (q (w 0x26d20e4c6010c4e 0x12640e48235008a 0x1d1c58c835508fe 0x189c37e85f10ab2) (w 0x20643a7874d0c02 0xc741fc874b0ea2 0x6c21a85cb0ea6 0x99416f8062808b)) (q (w 0x15dc39f839103e2 0x6c21a85cb04f2 0xfcc13580a48393 0x1dd43d487930392) (w 0x19620e4c01b04f2 0x193c1e681f18542 0x172c18e82bd0b1e 0x253c325842f086a))) (q (q (w 0xec617182e1047a 0x55437b8b190ddd 0xe6c0658198879b 0x13642ba84350b96) (w 0xf341d8823d0036 0x18043138279087e 0x2741fe842a8197 0x29434b840506b2)) (q (w 0x9e421784e907e6 0x1804313894f0c96 0xa7c255409d847a 0x724065809d003a) (w 0xfe402285590a6e 0x604064401d8036 0xe6c40b8359169e 0xcb40f481790542)))) (q (q (q (w 0x1ecc24287770902 0x172c29b801d0f56 0x241c26c85b9086a 0x6c3008627129e) (w 0x762ac8045047a 0x32613c8153087d 0x1e4426d819b0795 0xfcc04e80a50f62)) (q (w 0x15640f082790192 0x11400d801d07f2 0xbac1f9816c808b 0x9e41fc801d008a) (w 0x7600d84350b96 0x23c39288410681 0x101414087c6808b 0x1d2c2b087470676))) (q (q (w 0x27600d874f0ea2 0x1a5c245806b0e09 0x156404e823d0193 0x192c37e85f10266) (w 0x23c033801b129e 0x1bb40d5409d803a 0x16dc34240cb8eae 0x125c06581538e3a)) (q (w 0x9e43a887530eb2 0x6c21a86550c76 0x1ea20bcc09d0197 0x1df20c0c7750d9a) (w 0x6043f387b10d9a 0x31c1208b4f0622 0x122c0a0806b010e 0x13642dc811b01da))))) (q (q (q (q (w 0x23c04e81790ab2 0x1564064801b003a 0x740338179047a 0x253c32586fd0be2) (w 0x8fc3f2401d8036 0x115c04ec0e70b1e 0xa6c1038a7703c6 0x5f422e84610a82)) (q (w 0x1f5c3a88753082a 0x1b9c3a6874f1032 0x16a421a85cb04f2 0x253c325890709b2) (w 0x9ea064c01d0036 0x9e43d986b5005e 0x324325823d057a 0x149400d894f003a))) (q (q (w 0x1ecc2f189a10f6e 0x6c00e84350b96 0x27ac1858a7c805f 0x3b611e895d02fa) (w 0x3b43d582191035 0x8f4017895d05be 0x16a421a863b0192 0x14dc00e84d90b72)) (q (w 0x13a412f88f0805f 0x34c53b83dd01ce 0x5f4461846101aa 0x1f5c3a887530576) (w 0x9e43a6874f1032 0x192c48384d90b52 0x32600e801b129e 0x1ea400b82a10135)))) (q (q (q (w 0x16a421a85cb0f66 0x192c26c85750b72 0x14dc00e801b129e 0x5e017808f0192) (w 0x26e3f88a090939 0x32400b80e78386 0x5e00e802f011e 0x1d443a989890eb1)) (q (w 0x32a017c4350c76 0x104c1f740c9802e 0x10d42e582790f66 0x32400b801d0036) (w 0x70c07685388197 0x11140474179847a 0x32c0fd82e702fa 0x5e437f87b90f52))) (q (q (w 0x5c064823d057a 0x16e42ba864b003a 0x6c26c894f0b52 0x34c23e8104802f) (w 0x21d41a388df009a 0x55c37986fd0c16 0x253c325808f075a 0x1364498016803b)) (q (w 0x10b2064c4fd01ed 0xff437640cb82aa 0x172c3a9880b01ef 0x1d4c4d086a7086a) (w 0x13421a85cb04f2 0x3260648548820b 0x5563d982190e7d 0x10d42e583570f65)))))))) (q (q (q (q (q (q (q (w 0x253c325823d057a 0x55e26c85a90196 0xca405085510a8d 0x13540bd8043092a) (w 0xc7453b88130aca 0x10d431d85cb0432 0x32c4a7864b057a 0x1fc40e184d90b52)) (q (w 0x257417182e105be 0x23ec2d240a1847a 0x28436b87bd00c6 0x61c0aa82df05ca) (w 0x66e21a85cb04f2 0x18c3ca83b3064d 0xb9436b80c90e4a 0x70c4ae80a105be))) (q (q (w 0x14dc0cd852502ae 0x1bf42f88017088e 0x41411e801b009a 0x1ecc24987b880c7) (w 0x253c325823d057a 0xf541fe86bc8143 0x1e3c3df880b1342 0x8f403180a10386)) (q (w 0x10d42e58279020a 0x1552031c01b009a 0x13ac5cd80d10732 0x1d2c3a384310d0a) (w 0x9e43a88133008a 0x19c37e85ff0be2 0x13400d8063011e 0x34c0ba849a808b)))) (q (q (q (w 0x127453b82e105c6 0x42400e40438086 0x23c4a7864b0f26 0x25740218812803b) (w 0x4cc00e81c30fe2 0x192c15e85a90432 0x16e411e83a5129e 0x76047801b09b2)) (q (w 0x743d987490135 0x5c22380cb008a 0x6c02684d90b52 0x6c017801780c6) (w 0xff435a401d809a 0x9e45bc83d5053e 0x5c00d84350b96 0x7403180e7003a))) (q (q (w 0x18c00e8221009a 0x13426c85b90aea 0x954134859e802f 0x5c13c801d8abe) (w 0x1d3a021c58b005f 0x1d5c37688930cb2 0xe54353404584f2 0x1361f983fd014a)) (q (w 0x1d4c00b8279008a 0x2ccc52685ae808b 0x18242c5865d0226 0xe6c11288370d0a) (w 0x10d42e587570b4a 0x10d431d815304f2 0x1143ac8497002e 0x18e00d87510ea6))))) (q (q (q (q (w 0x9e42f1804d0ead 0x1360318753002e 0x1d6410c87e70ea1 0x1d4c031804d0036) (w 0x18e0638986809b 0x1d1c38e86850b8a 0x1d6424b874f0ab2 0x10d431d87510ea6)) (q (w 0x134047801b008a 0x210425940459126 0x114047802f04e2 0x26e00d80c5009a) (w 0x26c050c7e70eb1 0x11410c801b0ea2 0x11ec1c3409b8ea6 0x326053871d00e2))) (q (q (w 0x1a145cd84e10111 0xb7c26287470192 0x8643a886ed0596 0x18ec04d8753008a) (w 0x17c426c85a9086a 0x6c02682790dfa 0x2bac0648684809b 0x17c402687250e8e)) (q (w 0x136437e863b0b52 0x1d4400b84e7086a 0x28402287530036 0x1d443a980450432) (w 0x7c434840458036 0x118a026c5a5044a 0x13ca04dc0ad0402 0xf5405e8533163e)))) (q (q (q (w 0x9e421a85cb02da 0x24ea050c0450036 0x10d42e5816d07aa 0x4260bd8286820b) (w 0x15fc07080db0255 0x1774511860c81b7 0x2e6c556811b0026 0x183a070c5ad06ba)) (q (w 0x1341bd80c18182 0x26c1008b9b0bb2 0xfa20a9c5ad1126 0x13613c804d101e) (w 0x2e6c02688010649 0x9e4022889302a6 0xdc0ed87bc809b 0x9e400b804d0892))) (q (q (w 0xbc44980c4806f 0x282017c01b006e 0x98a01bc02f1126 0x110c35a86b70d3e) (w 0x1a6a026c2e7039e 0x1af42db829f051a 0x199402640a18f7e 0x1141fe80a1086a)) (q (w 0x149400d802f009b 0x24f2017c017006e 0x2e6c0d688fb014e 0x13642d482791082) (w 0xda457588fa806f 0x172c0aa81c3006e 0x5c13c84e7086a 0x41400d802f008a)))))) (q (q (q (q (q (w 0xde00d802f04f2 0x2bac050c2df06c5 0x5c082c4e70ae6 0xbe00d802f006e) (w 0xdc00b85250099 0x1a6a017c02f0036 0x30201bc7b90192 0xe840dc837b09ae)) (q (w 0x1b52026c5ad0402 0x1a22060c693029a 0x1b4a0a9c6910c36 0x54c0a686cb0c36) (w 0x1341b280c1011e 0x10d431d80e1009b 0x19c57741539126 0x1ddc39480a282af))) (q (q (w 0x3840a987b30f2a 0x139c0228aeb02ae 0x224c2ac808f0086 0x10e017801b002e) (w 0x184403c80410395 0x18242cb80d90206 0x99411c85650b8a 0x2de41738859043e)) (q (w 0x172c29d879f0f72 0x10621a86650caa 0x87c112815102c5 0x110c27788590472) (w 0x172c096836105ce 0x36607a86650caa 0x19ec05c84250001 0xb2c22183cf044a)))) (q (q (q (w 0xdcc1ef88e90472 0x1045cd80d9106e 0x14ec13c83d50b5a 0x18ec2e580bd008a) (w 0xbc21a86650caa 0x8da000c01b0086 0x13ec575404184f2 0x31c38f82310b16)) (q (w 0x1af205cc0170b8a 0x2bba05ec69b029e 0x19c00080b90ab2 0x10c017827907aa) (w 0x26c1e140018036 0x2e404dc8d30d2a 0x6c13c83d50002 0x16dc000c043005e))) (q (q (w 0x3861328b7881b3 0x1ba096c36106e5 0x13bc38f84970466 0x110c29d85cb01c2) (w 0x1be21a866505ce 0xc4414f89050d69 0xe405e833700de 0x149402280d907fa)) (q (w 0x10d431d80170002 0x6c021802f011e 0x26c21980b88087 0x6000802f0086) (w 0x10416f806d0bb1 0x19c2bb87b7067e 0xe82020c4350b96 0x1b616f804380da))))) (q (q (q (q (w 0x204c47682a1067e 0x14f402087bb0432 0x10d42e58017008a 0x6c01784d90b52) (w 0x12542a240418002 0x5c02084ad0f5a 0x10600084350c76 0x1be35b814b0dad)) (q (w 0x234c19588410765 0x139c0208aeb11f6 0xbc02280170036 0x2642e740418002) (w 0x11c1c583290e3e 0x159430a817112ae 0x29dc00c81750ada 0x1e9c41689eb1026))) (q (q (w 0x13bc5bc82e105c6 0x11400b8219067e 0x16a406584350b96 0x400d804109b2) (w 0xe2c06a81088033 0x29042c881710092 0x9143bc8213042a 0xb9c3e082e90f1e)) (q (w 0x1efc3d987490f7a 0x9e41ea80190f42 0x15d42dc8045002e 0x10426c85a90196) (w 0x400d802f011e 0x2f43e086b4802f 0x6414f85b707fa 0xbc02080450432)))) (q (q (q (w 0x6600b80010036 0x1ecc3e085b711f5 0x10400b80190f7e 0x600d80450002) (w 0x200bc63f1201 0x8c41ed401990fe 0xb7c24a895d15ee 0x1a62017c5490a8a)) (q (w 0x16a40e38217073e 0x6c00c87b709b2 0x415184b90002 0x13dc27e826c8083) (w 0x1a9a022c0010542 0x2bd41cf8047821a 0x2bd4167802e8093 0x11431387b701ce))) (q (q (w 0x10403380490c02 0xbe000801b0032 0x11b2020c23505e9 0x854020404586e2) (w 0xe44428828303ce 0x201a020c4d90b72 0x87204cc1bb0426 0xe44428804105da)) (q (w 0x426688190436 0x1d3437385250a6e 0x253c325890702fa 0xbc26c85a90132) (w 0x10600d87510e9e 0x11ba05cc2010371 0x27640ac83290616 0x274c1fb80a501aa))))))) (q (q (q (q (q (q (w 0x3b414486ff0d6a 0x16e42d4827902fa 0x8f415e84d90aea 0x36614f894f0c96) (w 0x1a42020c0410031 0x171c0be80e1873e 0x172c0008a7d0032 0x10426c85b9086a)) (q (w 0x6406c850481cf 0x6c02080e7053e 0x31400e802f0002 0x12e4017801b04f2) (w 0xdfc43f40418002 0x39e02080010092 0xa2400c81ff0801 0x6641618103172e))) (q (q (w 0x8f40738311061a 0x16a42dc85750092 0x400d827909b2 0x9e4062801d0082) (w 0x425c802f0036 0x2144177821c805f 0x241c21a85cb0632 0xa742d94041929e)) (q (w 0x5f404c80410536 0x1d4440c874f0eb2 0x426686e70e9a 0x253c48384d90b52) (w 0x7ea020c01b005e 0x2f2024c7a901b2 0xb402040d9825a 0x10600c802f0eb2)))) (q (q (q (w 0x5e43dc804907dd 0x10d42e582790082 0xbc26c85b90b52 0x702020c0190036) (w 0x241c00088190976 0x23c00c801b129e 0x276419440498082 0xb9c0be89d308de)) (q (w 0x1bfc3dc87a903f6 0x8f415e83a502f2 0x64020808f0092 0x16a42dc85750c96) (w 0x6c01784d9129e 0xbbc10a893e8083 0xc644288283050e 0x13642dc84350b96))) (q (q (w 0xa7c07b86a68093 0x640be80990092 0x1d343a8874f0eb2 0x16a402082790dce) (w 0x10600d802f09b2 0x1260008af50d75 0x12ec52080730ef9 0xe6c40b82e10476)) (q (w 0x1f144f5817d045e 0x70c38787a70f62 0x20740e7804880e7 0x413c83ef00e6) (w 0x16e42d484350b96 0x10400d802f09b2 0x2cf400040418032 0xdba020c0410093))))) (q (q (q (q (w 0x1ce03383c511b6 0x5f41878311027d 0x23c3d387b113d6 0x1d6401687568133) (w 0x912016c019005e 0x1e7c3dc87b705ce 0xc44221813e81cf 0x39c04c89eb05ce)) (q (w 0x38204cc08f02fa 0x1ea43d887c1042e 0x16a421a86650132 0xbc000802d09b2) (w 0x12400c80410036 0x6425c80008033 0x1a4c0a786b48003 0x1ee413281bc8033))) (q (q (w 0x1a14391828c8037 0x2cc2c9402d8ea6 0xbe07785ab0b3a 0x1122020c09702ed) (w 0x24c39e893b1082 0x1ea2024c5590002 0x10d431d87b30a46 0x2663918414812f)) (q (w 0xb7c15685150d79 0x8642b3893b0ffa 0x1e52059c4350c76 0x201404c80b3143a) (w 0x31c07280df166e 0x1437e85ff028a 0xbe2ac8049005e 0x250436d83f10285)))) (q (q (q (w 0xbc3ab87bd0432 0x104374402f8ab2 0x204c0e2874d0e9e 0xd8c04b826103c6) (w 0x23ec10187090c0e 0x1ac03f80830e66 0x13642d484c1005e 0x5cc238402f8ab2)) (q (w 0xbc13e80488083 0x40c118805e805f 0xd204cc1470b3a 0x1eda01ac06b00fe) (w 0x37c3914097812e 0x3863a9893b028a 0x405987bb04b5 0x25c070809901be))) (q (q (w 0x1242ac802f0982 0x98c3dd87c48133 0x38404c87a50f7a 0x32c2608097005e) (w 0x156402484d90b52 0x26606f85a0805f 0x1fc01a88fb005a 0x13642d4802f00d6)) (q (w 0x15642608049012e 0x62017c04904fa 0x184204bca29072e 0x1fc04180c1162e) (w 0x20ec0444097812e 0x3860a485f28167 0x384073c3970071 0x40c0598779061a)))))) (q (q (q (q (q (w 0x514514814301ca 0x1240178559012e 0x2c5c36340e18982 0xd434286e9029a) (w 0x25c070807f0106 0x12401784d90b52 0x12413e85590982 0xe1433d402f8976)) (q (w 0x10d42e582ad08ea 0x1a6410b8202806b 0xb8425140498e12 0x13642b3893b0b52) (w 0x1314017407f8432 0x1b141728566805f 0x1c940174083802a 0x1cb4041873c805f))) (q (q (w 0x153403f40838002 0x3ac29f409785ca 0x89a070c0090322 0x3b607783bf07b2) (w 0x195a07bc0df0b89 0x3bc29f819301da 0x1d1a076c02f01e2 0x1682084c02f1252)) (q (w 0x3bc0358ad911f6 0xae40ef81ae821b 0x42403f412d9216 0x1dc437787470002) (w 0x4034407f805e 0xbc1df80ec827f 0x1d641648722829f 0x5463ab851905e2)))) (q (q (q (w 0x25020a9c9470db5 0x56634c86db044a 0x17ec3be86410cc1 0x232c3f5845d1222) (w 0x1a644a587c482c7 0x4cc26d801b02c6 0x14017815102fe 0x1bc20a8c13f029e)) (q (w 0x39409185d7130e 0x171430480c701d6 0xbc0a7800502a2 0x89433d4151827e) (w 0x2ec0168851022a 0x2d458b82991642 0x240c2e28657132a 0x175409f80f101de))) (q (q (w 0xb6017815109b2 0x1d5c3a783510d09 0xbc4ba8688816b 0x3c6465845d0cea) (w 0x5fc07889111305 0x232c3f5867508ba 0x4564de86cc81e3 0x171401780f10ef6)) (q (w 0x225405c86b281e3 0x8944288925055a 0x171407887af0d22 0x2e4063822c8173) (w 0x1bf42ff802d000a 0x14fa016c02f02a2 0x5cc03180b9815a 0x1ca40bf87b3060a))))) (q (q (q (q (w 0x1ddc09f814f000a 0x18e01687ab005e 0x56c078c0810289 0x109c06380b90322) (w 0x18c3ca80ed000a 0x1ddc3d586fd0bfe 0xbc09f802d015a 0x1442031c3f3005b)) (q (w 0x24940c181eb054a 0x8941db871d10a2 0xff430486a70d0a 0x113423884610776) (w 0x5fc3e3881902e6 0x1d3439687470676 0x19d401780010dce 0x53e46587eb106a))) (q (q (w 0x16c447484df074d 0x184441b87110676 0x44c09181330de2 0x31c07580e50206) (w 0x54601785c50c12 0x8940de81330ef9 0x35a0b1c02f0d12 0x44c1d08b210666)) (q (w 0x149c1ba850e81af 0x5b6017817f176e 0x1a6c22f84cf0745 0x894226868f0cf6) (w 0x24942178223043e 0x35c0b688370036 0x5440b183210676 0x140a7813f02fe)))) (q (q (q (w 0x1994465862b0fd6 0xbc0168063086a 0x39409185d680c7 0x53e2e2860901d6) (w 0x54611288951249 0x1ce40a7869101ae 0x18e017800100c6 0x53e37c84270de1)) (q (w 0x3c0de84650339 0x53c028803f0422 0x39407780050ac2 0x1f407b80c701d6) (w 0x1bf42ff85c50c12 0x3e016852f005e 0xbc3a3826b0e95 0x1bc40638114807f))) (q (q (w 0x1f658b8201029e 0xbc3448917125d 0x41c1c18676822b 0x58e346867b05ca) (w 0x116c14c82590a69 0x1b344ba885100d6 0x18ec2e58163044a 0x5b601f8115086a)) (q (w 0x109c3678a230d19 0x1f408a816d018e 0xfcc002803f01c2 0x1bf42ff813f001e) (w 0x3e031802d005e 0x2c5c2e2815102c5 0x439c80ed01de 0xfe26c85d50e9e))))))))) (q (q (q (q (q (q (q (q (w 0x17fc2e280c707c5 0xce4051407d8dfa 0x8940bf84110f52 0x143e6807d0d22) (w 0x1bec3a78525007e 0x3c3c8802f0ee6 0x1e52007c02d00c6 0x2e4063842714e6)) (q (w 0x2043d9830502e6 0x17fc2ee817f0e52 0x3b437e80e1000a 0x1cf405687770f56) (w 0x3e0178001001e 0x17d430982670259 0x3bc1fa8823069a 0xbc000805b077a))) (q (q (w 0x1cb400a8294805b 0x48c452403f8002 0x16e2e2860901d6 0x1c8c2ec81b30b81) (w 0x16c3ab82f10532 0xfc0bf80c50c66 0x2ac0ac4063801e 0x1bf408a86550bfe)) (q (w 0x229203ec0c5086a 0x18a051c11b13e6 0x28c02d800500fa 0xfc0bf80c50c66) (w 0x1a42016c00f005a 0x16c051802d02a2 0xfc0bf80c50c66 0x37c2f0402d801e)))) (q (q (q (w 0xab42e086b70246 0x1ef405183250532 0x4016873d015a 0xf1c00e8742805b) (w 0x1a6a00ec5250002 0x1a1433e868f04c6 0x1704091860904ca 0x24941c882250532)) (q (w 0x14941ae8301106e 0x16e2c5863302fe 0xa642e081b312e1 0x18cc02d835d064a) (w 0xb40bf858b003a 0x3ac155401d801e 0x2c5c10088a5005b 0x3dc39184d080b7))) (q (q (w 0x1d5c3a780b508ba 0x28e11883c480c7 0x40c29e88370b62 0x171430480e501de) (w 0x1b6a055c05b02fe 0x8944288947055a 0x3bc06d81630176 0x195403184d90baa)) (q (w 0x744658675086a 0x2e601f800f005e 0x8c444a8b130b61 0x2e400283c500fa) (w 0x10d432a8063018a 0x3c0bf88cb0cea 0xb1a03ec03f003a 0x20dc00d855d044a))))) (q (q (q (q (w 0x199426c85750baa 0x6e37e860b086a 0x19740d48b21065d 0x1f427c87cf04a2) (w 0x16c06280ab0036 0x19d421a865500c6 0x74007817f1196 0x6fc528407d807e)) (q (w 0x1c54153840f0b62 0x15740d08355020e 0x1ddc3ca87bd0f66 0x1b5c19287a10ea6) (w 0x402d807d06b6 0x1bf430584d90baa 0x7401f802f02fe 0x8c42af403f801e))) (q (q (w 0x14941e385b10e86 0x1cb400a86c505ca 0x1b1406281070002 0x1cb400a817f0e6a) (w 0xfc00e800f0002 0xb7c567897080fb 0xa6415b83910186 0x16dc10085c1156a)) (q (w 0xc02055c02f162e 0x83a05cc17f018a 0x14402c80950ce2 0x166040860901ee) (w 0x6e112801b0d09 0x1d4c3ca85890f65 0x13e42e080590036 0x24941c882110532)))) (q (q (q (w 0x16fc05580b9106e 0x74007817f018a 0x199426c857500fa 0xfc37e860b086a) (w 0x175c30d8004801f 0x184456986f90de2 0xbc58b8201005a 0x76041800e8037)) (q (w 0x229201fc10d0289 0x238443580599142 0x1c8c038809880fb 0x2d417886850c8a) (w 0xbc3a987570e8e 0x20600788fb003a 0x27cc20c80570119 0x180a055c11312fa))) (q (q (w 0x2e63ab874f0e46 0x159c49d82e5075d 0x1ef205cc0b901b7 0x2e5451480b90a52) (w 0x22842e688a500ee 0x14fa05cc00f003a 0x3a426386570062 0x136a018c02f01de)) (q (w 0x38646586750a0e 0xc54077803f09b1 0x7600e800f005e 0xb7c588804301c1) (w 0x232c2b3893b106a 0x140078081005e 0x1b43df401d803a 0x743a981bd06c6)))))) (q (q (q (q (q (w 0x3c01780b911f6 0x17a201fc5b7003b 0x112c102406d8896 0x1a144ba80710712) (w 0x20601787470e9e 0xdec4e182770a69 0x8ac19a845b159e 0x225205cc3fd156a)) (q (w 0x1c41c4820500da 0xb9405c867b022a 0xa6447d86750102 0x20d41b182df0c0e) (w 0x7401f88cb1096 0x1efa00ec02f001e 0x743a981bd0086 0xfc47d836305be))) (q (q (w 0x224c007c00f005e 0x1d4411287e6803b 0x7201fc6850eb2 0x14c564406d8106) (w 0x4ea040cb211452 0x2c5c438814900a6 0xa64040872301b6 0x3c2b3893b05be)) (q (w 0x1ada041c01d00da 0x1dc36b8a2908ea 0x12fc19540db972a 0x3c070c8fb0766) (w 0x1772076c753005e 0x172c07688a101b6 0x1ef40568753086a 0x1b6036801d0106)))) (q (q (q (w 0x86422080970acd 0x1d42041c8cb0cea 0x1fc04186850192 0xa642db80b9097e) (w 0x32c2b3893b05be 0x3c22380010432 0x212c33a86fd0be2 0xbc00e806d1196)) (q (w 0x3c2db80ec801f 0xf92007c01d00da 0x23c2e68593018e 0x8b200ec0010126) (w 0x672036c08f0266 0x18c0d8820d0a06 0x1f4c41c886700da 0x180433a85ff0c16))) (q (q (w 0xbc46586fd129e 0x229402d80c701ee 0x5fc03e80e51142 0x3c04985c50c12) (w 0x28c16240638002 0x2cc41c853d106e 0x16c03e80630c02 0x394081817f018a)) (q (w 0x19c2e2860901ee 0x400780931142 0x14ac24a87ac80c7 0x14c2e688a480db) (w 0x1fe4508b211452 0xea42b085030419 0x229458a80c7172a 0x173403e801d0b26))))) (q (q (q (q (w 0x20e4433806d00fe 0x19d42ff860b0fa6 0x232c37e894f0c02 0x24c450802f011e) (w 0x760318001001e 0x2baa036c52d15d5 0x1b6036848709ea 0x69c14880250129)) (q (w 0xcfc2d882990462 0x10d42e5806d08a6 0x14451481030166 0x173445280771246) (w 0x3c04988a1003a 0x2de200ec0630002 0x963db86b5055a 0xbc031801d0995))) (q (q (w 0x1462fb8156803b 0x19d4099804d02ad 0xfc4181404d9196 0x28a403581810262) (w 0x183a031c08f1642 0xe40988b170402 0x36417380630032 0x232c33a80b5009a)) (q (w 0x3c049802d005e 0x1974452404d8002 0xe406f8b2110be 0x5fc062804d00b6) (w 0x3c0008093005a 0x104046404d803a 0x28a40358053036a 0x3c049802f1642)))) (q (q (q (w 0x11742f440418002 0x18e15686b30cf2 0x2c4402080bd09de 0x212c41a85cb016a) (w 0x14446584350cea 0x23ec007802f011e 0x42020c04d003a 0x57c02188f505fe)) (q (w 0x8c1c9812b10be 0x45c0ab80df1452 0x24c2e68067005e 0x1a6a021c001001e) (w 0x2d42778b1f0bd2 0x232c21a86750b96 0x100c50d829900db 0x2c84514802300a6))) (q (q (w 0x404985cd01be 0x20d40318b108047 0x10c01188cb00da 0x3c017808f0082) (w 0x132c026801d11f6 0x229200ec02f009a 0x72011cb17172a 0xb3c4d74041897e)) (q (w 0x1c52021c067125a 0x10c01281b10386 0x8645cd8089041a 0x228401184350b96) (w 0x7403e80411126 0x10e000800f0126 0x172c14c85df0049 0x9621a84d90596))))))) (q (q (q (q (q (q (w 0x864044853d106e 0x224c02080431736 0x24c00e88a10046 0x282a020c001001e) (w 0x10e23b84590942 0xfc173805f0f71 0x12fc11880430596 0x654015800b052e)) (q (w 0xa6415982af0a26 0x2040818053011a 0xbc06f8b211452 0x24c00e889311f6) (w 0x55c020800f0002 0x2e007802f0082 0x22842ee83c101b5 0x24c05687bd0ea6))) (q (q (w 0xe2200ec001001e 0x26c1d988cb106a 0x1ddc0478729003a 0x1ada00ec00f005e) (w 0x1dc36b8a290296 0x2b445085dd0046 0xac070809a8057 0xbc0058753003a)) (q (w 0x2e000800f0126 0x286c0a2401d8b6e 0x9cc0878b2301d6 0x2c5c1fe83a106f6) (w 0x5fc00d402b956a 0xe8200dc0010126 0x23ec18b82df159e 0xac15880c30532)))) (q (q (q (w 0x404983fd162e 0x10d42e5801d156a 0x6c017800b001e 0x4049801d01ae) (w 0x2f200dc02f001e 0xb2c27782df0a9e 0x172c31d84d5092a 0x234c44988fb086a)) (q (w 0xac14c83fd008e 0x4049800b003a 0xe400d802f001e 0x3c005801d07fa) (w 0x1ad2007c87f0017 0x6e3a886d508ea 0x7634989510da9 0xfe34489510d95))) (q (q (w 0x10601788ed0091 0x10e355835f0d11 0x4242c6891700f1 0x22840114049805e) (w 0x1361cf800a8047 0x1cb400a844909a5 0x15c578405f8002 0x25f44b989f3114a)) (q (w 0x2592031c113162e 0x2c01784b70c7e 0x18e031800a80db 0x19e416f81c30a19) (w 0xf4c05f85490d4e 0x1b400d80170a1e 0x17c031863f096e 0x2c57a804d0086))))) (q (q (q (q (w 0x10d42e5802f001e 0x2494156813c802f 0x13400b88370722 0x2bd402f800f00c6) (w 0x85c0a940178016 0x1d5c34c800f00c6 0x2bd4026805f002e 0x161c0f740178016)) (q (w 0x1c8c2e3405f805e 0x172c0e8406d8d0a 0x2a1433c4077886a 0x172c03b82ad09ba) (w 0x10f441e4077886a 0x2bd402184b70db2 0x17fc026800b005e 0x4fc01880050dfa))) (q (q (w 0x19e2002c017001e 0xf5c4d84031814e 0x2c5c452804392e6 0x4fc00285130016) (w 0x1c410b809880f3 0xbc3a3868500da 0x1a3438a867a80ff 0x20626c85a9014e)) (q (w 0x2040e184bf0039 0x1403c807f007e 0xbc21a84d90b96 0x5c09f800f009a) (w 0x16a425b8040800b 0x14026800b09b2 0x154c0a24005801e 0x1bf42ff822d018e)))) (q (q (q (w 0x18c0178b17011e 0x3c00080050126 0x2294021800a802f 0x24c58b80170a26) (w 0x23200bc001000a 0x2c845148053073e 0x14049800b005e 0xe201fc00f0002)) (q (w 0x5c002803f009a 0x10e57a8038807f 0x4049800b1142 0x160028017007e) (w 0x1aac35784270d65 0x1bf42ff822c802f 0x1459e800a807f 0x14e063803e800b))) (q (q (w 0xbe01780490e8d 0xb940058af505a5 0x439680150d8a 0xd40e180308093) (w 0x104036805f0036 0x10d426c85cb0b52 0x21fc57a807d06ba 0x6e0058049096e)) (q (w 0x104036893900ed 0x172c57a805b0046 0x12dc26c85a9086a 0x202018c0490016) (w 0x136403f801d0386 0xe7c01784350b96 0x12dc00d8031001e 0x10a00dc00b0092)))))) (q (q (q (q (q (w 0x24c005835d00fa 0x12c200ec0010036 0x85410982430a16 0x1de4012809f0622) (w 0x16a4020878f0886 0x10d426c86550cca 0x640e180010126 0x24e402380bd05ce)) (q (w 0x12dc57a805b0046 0x14000801b0126 0x37c01c40058016 0x12e42e6804d0256) (w 0x6c0498005001e 0x2cf400e800b0002 0x1ed420b40018016 0x160008a4705ba))) (q (q (w 0x2005c2470001 0x74c000400f85ee 0x6e0ec80008033 0x200ec49f0001) (w 0x4840004023824a 0xbe1668000804b 0x2018c1110001 0xb540004035823a)) (q (w 0x10e16c80008083 0x2023c2db0001 0xb74000404985ae 0x16e1278000809b) (w 0x2025c04b0001 0x94c000405f83aa 0x1b617d800080c7 0x203bc2f90001)))) (q (q (q (w 0x21cc000407990f6 0x1fe278800080fb 0x2040c2750001 0x294c000408393f2) (w 0x2564bd80008113 0x204bc0b70001 0x92c00040998a86 0x27e55180008137)) (q (w 0x2053ca570001 0x2cc400040b394de 0x2de2c28000816b 0x205cc5a30001) (w 0x4a400040bd8b4e 0x35e2f380008187 0x206ccb7f0001 0x2e1400040db96ba))) (q (q (w 0x3b60fa800081c3 0x207bcb610001 0x140400041078bd6 0x43633580008213) (w 0x2087c5db0001 0x75c00041119166 0x45645880008227 0x208bc38f0001)) (q (w 0x12bc000411d8dea 0x48e13780008243 0x2092c67f0001 0x17f40004127824e) (w 0x4ae1f580008253 0x2096c98b0001 0x106c000413192c2 0x4ee14580008267))))) (q (q (q (q (w 0x209ec4390001 0xf4000413f849a 0x5262398000807b 0x20a8c2490001) (w 0x25a400041538d72 0x58e1a5800082b3 0x20b6c3450001 0x17e400040e381c6)) (q (w 0x5de302800082e3 0x20bcc7c30001 0x160c00041818552 0x22e04580008307) (w 0x20c9c5ed0001 0x2a9c0004195940a 0x66e28b80008333 0x20cec3e10001))) (q (q (w 0x21b400041a18662 0x6ae54b8000834f 0x20d7c44f0001 0x21400041b3963a) (w 0x3360668000810b 0x20dac8770001 0x4e400041b98646 0x1cf449786828003)) (q (w 0x1b603681b88273 0x62615a8189027d 0x1ce439a8b190e61 0x1dbc3bf8794837b) (w 0x7061188048837f 0x82424482b1027d 0x66a0c4c1890096 0x1bc2025c04b010a)))) (q (q (q (w 0x40c06d80790636 0x51a042c035004a 0x175a0e1c0eb010e 0x28cc0da414f829e) (w 0x6ca0c4c05f0312 0x6240cc803d01e2 0x2a642e0413d827a 0x6d61dc84168313)) (q (w 0x71e2a283770831 0x15720e4c6170e85 0x54362874305e6 0x6f60de873a8397) (w 0x20608780810a91 0x702087c3c10395 0x82c54341c185be 0x156400284170cda))) (q (q (w 0x5fc0d08023033a 0x686442825c800b 0x73e30889a70de1 0x51403e85ad0116) (w 0x31c39480f10342 0xeb403484371442 0x17fc32a87eb037e 0x1bf421a88cb129e)) (q (w 0x140bf8559014a 0x175a002c87f033a 0x1ac04386f10d9a 0x8c08d814315d2) (w 0x34417e86ba80d3 0x2941b6884506da 0x1a2045c4350caa 0x1a60ce80a50ab2)))))))) (q (q (q (q (q (q (w 0x5040a1808701e5 0x1ac36640f1833a 0x16540a186f10bae 0x1cf208dc07d0b5a) (w 0xb7c18c41a1908a 0x68414282310092 0x195408d84490116 0x136421a85d50b72)) (q (w 0x1564304819d014a 0x594008408b90fe 0x16b4008c16702d2 0x59601a8025033a) (w 0x6fe35084c90bad 0xaac051c0a306cd 0x10d432a84490342 0x68412e81bf033a))) (q (q (w 0x10d432a81650892 0x1a4002819d014a 0x942ac817f018a 0x1bc2002c08b006a) (w 0x21fc002408b837e 0x67408d80a4800b 0x8b403941a18bde 0x17fc0d085d3022a)) (q (w 0x297408980c50dfa 0x5040a180c7010e 0x67405285ef0b2a 0xeb420e4073800a) (w 0x1e430886f10dfa 0x67405281650b5a 0x9401a817f0206 0x44e03980230ab2)))) (q (q (q (w 0x8b406284490145 0x24c04582ab018e 0xd40bf86fd0bfe 0x8c0028559004a) (w 0x674052811300e6 0x15743f082d0800b 0x1f840e0836680e7 0x51c0638017053e)) (q (w 0x6dc0cd81bd010e 0x1bf42ff80a502a6 0x67403488cb0c56 0x4e2045c17f0ab2) (w 0x31c16f80170fc2 0x1bf42ff81470292 0xb7c03981bc802f 0x17540268049036e))) (q (q (w 0x126465862b09b2 0x12411887050d2d 0x22c056801700d6 0x192c37e85f10c12) (w 0x5fc034811b129e 0x5e0ce80a50ab2 0x1aac359861b0d69 0x1261b3842b053e)) (q (w 0x2942ac811b01e1 0x82c04a4073833a 0x1cc031809701da 0x67400b809b063e) (w 0x140bf80c500d2 0x18e1848042802f 0x1aaa00bc87f002d 0x512039c3430fc2))))) (q (q (q (q (w 0x5c2ac802300a6 0x62a029c19d014a 0x15745ab86a10422 0x20416f800f0fc2) (w 0x14a007c4d90baa 0x604007819b010e 0x182c2908035004a 0xff401181030dfa)) (q (w 0x1400b817f0ab2 0xf22007c19d014a 0x14e2e188df06aa 0x1e6c367842b12cd) (w 0x1bf4305807300a6 0x3c039c4d90baa 0x40c052852107fa 0x156437e860b0062))) (q (q (w 0x140bf80170046 0x124155400f833a 0x15640b280a50093 0x6741e2801d0462) (w 0xd4011817f018a 0x20600b8025001e 0x1b14398831b0e85 0xc7c04087350e76)) (q (w 0xc42ac800f10fe 0x67400b81030046 0x3e0bf80c5000a 0xdbc063803f0149) (w 0x5042e980af0162 0x1564007819d0342 0x5e0bf80c500d2 0xe42e280c70731)))) (q (q (q (w 0x20601883fd041a 0xf1411880490039 0x9401a808102ca 0x3c04980a5002e) (w 0x31403486fd0bfe 0x6740bf8559000a 0x1a6432c8690800b 0x5e0c8815a801f)) (q (w 0x147a024c381027d 0xc1a017c00b005e 0x28cc0cd81470412 0x13400281c300be) (w 0x17c2ca81b280bf 0x20c202fc0050386 0xd401280d9039e 0x232c3f58559005a))) (q (q (w 0xb6091819d02fe 0xb402d89ff1149 0x17c0128035002e 0x20c2016c87f000a) (w 0x2a2a034c07906d6 0x20606380eb029e 0x6cc42880870691 0x2042e282970072)) (q (w 0xa6415b86fd0bfe 0x15640c4804b002e 0x17c0188025006a 0x4f40bf80c502f2) (w 0x224c002819d005a 0x8d414d8282800b 0x142db848c802f 0x68c0dd8044805b)))))) (q (q (q (w 0x80a022c4a9045e 0xf9a025c8cb1096 0x1ac025405f871a 0x21e07c83048103) (w 0x169442881a50139 0x42c325845703fa 0x21c0dd894f120e 0x13642dc817d002e)) (q (w 0x8fc00f811e8117 0x1141508817050e 0x22c1028219148a 0x13642dc85a9002e) (w 0x42c1a78087038a 0x5f4182894f120e 0x864220833c802f 0x18ec2e58567063a))) (q (q (w 0x7e26c85a9086a 0x11615a818f027d 0x38c090800b0a3d 0x21e0ae81528017) (w 0x50c0a080270119 0x3dc4d086a08117 0x26e01a80250112 0x10c0a481b70101)) (w 0xbcc08c408185be 0x95c0b781dc813b 0x51c10702a6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131955824672880),(1,132506319208562),(2,46),(5,626472622134709627167552987183),(7,9150620967646653775888),(8,8043744266731232739442),(9,657604719695413264),(10,12215099446),(11,20605366676720917908824416643021291552),(12,15772000427),(13,15771984011),(14,98415552807026),(15,2292048474334729969824865953398790),(17,1794203),(18,1269899),(21,75264487636008737300521104),(22,1121522763266580496),(23,5132063720527541243236400736985203),(24,1286299),(25,103364630364299),(26,1269907),(27,61151262878705704500226943851619278895),(28,85772108693537),(30,136901480046743),(31,8486484171882576404502),(32,12617924778),(33,12617859226),(34,136904701305001),(35,103366039781530),(36,623997044287575753677516202099),(37,26391433527310),(38,11946770586),(40,626472622134714140660167761953),(41,7018337715371194147915092969775130),(44,1116993322700906634),(45,12282388594),(47,59489890163013391590610494728813535254),(48,702640715096104976),(49,9297969755651950477466),(50,113809789468807),(51,1761313),(52,57493857431445468206970034344101306394),(54,9334903782243329966215),(55,1080949682677350433),(57,343043510197258052006329062872229888655386),(58,74962256289203565623631904),(59,12684992669),(60,10402971738),(62,1253523),(63,100616455241842),(64,693635160813731887),(65,16980582581),(66,927826744383086699),(67,6715308477446502793331),(68,100065961099318),(69,927826195298467887),(70,7600707155339020124207),(71,704545),(73,12214255649),(74,1286286),(75,93468824330354),(76,1139547610090496114),(77,792354167407133238030317772832),(78,37783101309053560886132765),(79,14698381482),(80,1080967824081805344),(81,70728875755933253222948911),(82,14362787926),(83,1540250),(84,116560246309013),(85,986401578629070895),(86,16107331696),(89,1761427),(90,100617327837352),(91,134155586691186),(92,103366375325810),(93,14429650968),(94,101167352037490),(95,139096341348377),(96,1053928084376207393),(97,14698012811),(100,911224825362320089969479507985),(101,166042362306595),(102,136901479989383),(103,3800385093794521276433),(107,76473191860486407596326959),(108,136349844815992),(109,10402971676),(112,1540253),(113,16980041901),(115,113809923702817),(116,8486470661088258187311),(123,131951798304880),(125,136349911810081),(126,5839044630),(127,1116992773615460380),(130,76473745650166563737034784),(131,1053940179675463727),(132,8633769856713981050927),(134,100616723710066),(135,1135007165279764512),(136,15772041355),(139,139100503212171),(142,219),(144,1053945678844493871),(146,103366375194738),(147,128657558495279),(148,1058445978326098035),(149,8855504637148823732339),(150,16980222125),(151,7708172341678216737237175869120541),(152,15772123275),(153,14698561738),(155,5030607089133979688548259638673422),(157,12281856078),(159,136901547188390),(168,100615649935474),(169,819748601005752435),(170,792356587398950580700332810272),(171,9150666037730405908513),(172,14698381490),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,12282126450),(179,95117554827398),(180,99515601338502),(181,1441182120482643985),(182,100614911615090),(184,8633923003842873409583),(187,8486331036853211119663),(188,1017933376915955826),(193,118209782046834),(194,11806461172968749006865),(195,9150666024530091565088),(201,1139539910623338610),(202,2072733),(203,4169216388078565064718),(204,14698299562),(207,26391433527334),(211,1695883),(213,1286294),(214,74962256181103973447884832),(215,136901480063111),(216,9298276037809067155484),(217,100617327558790),(218,120410818691186),(220,9334876754598251790471),(222,7342811701981568587536459180195882),(227,9335151511563212120218),(228,9297978697971830882333),(229,11807051214339392798752),(230,139104932946034),(238,1053936882281431087),(251,12765845015779298992207),(252,72544035498868365467181078),(262,981870490875019297),(276,1116992773346951200),(278,103371644061222677013782550),(288,131950657454192),(299,819754100241612915),(313,954849443001335948),(318,13893034119),(351,14429905050),(352,139096341585976),(357,4026990640),(385,1116978479159509025),(393,11806479219253095694365),(395,175925887434800),(407,76472896852210410891444338),(415,1441214007192518703),(417,1135020366264647741),(430,1794205),(431,544961395582771217),(433,1080943079433035808),(434,981870490338148385),(436,11807033199947459985440),(438,8855256894083166822423),(441,1134992877669023777),(450,30789479956497),(451,183623744045070),(456,4026990624),(457,8486326530504804917295),(462,12684034080),(468,113648177331480815503040540),(469,69520835506133846121111594),(474,4612194984015327109137),(502,9298275986130812846194),(515,819738704729284624),(516,517972787999858726),(517,12765664863547799822362),(518,12415631392),(527,544998782669348889),(529,100617260679225),(538,413),(541,1062978718233084019),(542,188431),(548,136351656902713),(564,1135043455740772409),(565,30789479899153),(577,12683968544),(582,8486322008206566809616),(594,13429788191944845393964),(598,139104933027954),(606,12415533088),(609,6125881981042939786662924838977583),(613,1080992568866095151),(620,432),(627,1139542662825287794),(644,111230030877612749957341241),(647,70730241085246973819846771),(653,1116992772810154000),(654,96723215973965194959642656),(656,7018293144695921571928420030791706),(661,139104865845363),(672,1441214007192444960),(685,9298276030114432434290),(689,8855473083357954695207),(695,3449143),(696,1135039057962598461),(697,139104932561010),(699,1117021357562339383),(701,34155954825249060334985233),(702,3481873),(716,3219821),(717,118209782366265),(724,3547439),(725,118209782169742),(730,103916131229862),(731,2039953),(732,3547447),(733,96723363809133159824875552),(734,120410952908914),(740,1053936882281472047),(742,126456119320623),(745,819739804778512417),(746,3547457),(748,1671321),(753,544997681010171936),(754,8634098644228005576842),(760,3514703),(763,139103992750195),(767,3514711),(768,416),(771,1080943079164600352),(773,3514715),(776,1053922586415644778),(779,68722698223645),(786,108202698242195238399959087),(787,3416427),(794,2213825487468602114080),(799,1139547061341495411),(803,68727597850680),(805,3449203),(809,1117005969499996217),(811,569518312461471699435135221875),(822,579422134970316159343226077299),(826,3481969),(832,9298280537012527595635),(843,7505070978810781986970028349177906),(848,684627416971264024),(849,129206374973555),(879,14429593735),(894,428),(898,100953940049995807582707726),(904,1134987379708313724),(909,508966135547691040),(910,202317723697169),(914,2040015),(997,2941249),(1004,3383599),(1011,68727060914224),(1024,1117024661197946937),(1025,15772377227),(1029,1441214006924009504),(1050,3481935),(1056,1695897),(1061,3481903),(1063,9298275974030614200352),(1064,3758489632),(1066,1445686270402904086),(1070,3449175),(1076,1121496924475826326),(1079,100065826422838),(1080,1040432681274458250),(1084,824241204979908742),(1092,3383631),(1101,1135035759427665981),(1104,12282110087),(1106,1116993322700849286),(1109,63228026216470),(1114,118209782104209),(1123,299615645461810701747874029590),(1125,424),(1126,359),(1129,1080947483117223969),(1133,14161232019),(1149,131951059410991),(1152,1761484),(1155,3449191),(1161,13892788359),(1169,10335953035),(1170,4026925088),(1174,136353804820632),(1180,2072817),(1181,62126165450784),(1191,420),(1194,7896026203352466604166),(1208,2040012),(1210,202317723664401),(1220,1657393389933256751),(1241,124806851911818),(1278,7505070978810781671668024774901776),(1287,13892796561),(1298,12282183827),(1299,108203325476538537428508710),(1300,12282175630),(1305,100616790794378),(1326,98416425255046),(1338,14429913271),(1339,1360149213027319846),(1350,963870386017198219),(1354,1360169554059583526),(1388,968374534997680271),(1392,1974499),(1397,1736849),(1402,1974425),(1412,10268844167),(1416,827018908129880225243969806383),(1418,9298194954321929101383),(1424,12282183833),(1433,1761425),(1434,4464621029223607566361),(1438,2040049),(1448,1121521114201645228),(1453,8486430115490425069607),(1458,9150620988537844391975),(1485,1253521),(1487,120408000118923)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1a72040c0811249 0xa7c35e86b70626 0x57c02340b18b76 0x178c07b40c582ba) (w 0x27a044c0d90112 0x150410182df036e 0x29d204fc5d50b52 0x4a404340d9897a)) (q (w 0x3b60778656810f 0x41a078ca5d020d 0x85c24140af815e 0x1400980c501f3) (w 0x42e10b89fc818b 0x5a02fc33b00bd 0x1ad4359869f085e 0x30c33640178d62))) (q (q (w 0x1540a940c3824e 0x45603d81428227 0x21a089c1130145 0x124402641198166) (w 0x236c099814114ba 0x50208dc803010e 0x47e0d9804d1466 0x46208dc8030236)) (q (w 0x12fc01f4119857e 0x4640a080c7014a 0x12dc47d403f8236 0x248c08f41198756) (w 0x47e0ae804c8237 0x12dc1b141238366 0x14091813105be 0x2340a341238236)))) (q (q (q (w 0x46c091800d01ca 0x20201fc005007e 0x130401f408191f6 0x3962468286807f) (w 0x23ec25c81bd02d6 0x17542dc86270452 0xfcc22484d90c02 0x6dc02e80c70832)) (q (w 0x2ccc0898153028e 0x2ec002803f01ae 0x5740b4806280bb 0x2c2031c92302ce) (w 0x23ec26c810f0baa 0x276210809c81af 0xe141c880610d35 0x18208dc29900c3))) (q (q (w 0x1403183f30892 0x44c04a405d80ba 0x176002803f00ba 0x18e47d80b10395) (w 0x1740798113028d 0x50202ec005007e 0x174002800d015e 0x12e41b1405d807e)) (q (w 0x106402180ed05be 0x21e402b805515b2 0x2be2d580b301de 0x56c211839d008d) (w 0x2ce02e81b302ba 0x140228b3d0995 0x2e050800a808b 0x28620b83d10a1d))))) (q (q (q (q (w 0x1e2c345835f0d59 0x8c4085892481db 0x154021804d05be 0x3b411680c7028e) (w 0x2c31f84b90142 0x1bf44a785ff0c96 0x248c0028117008a 0x51c01e80468017)) (q (w 0x8140cf806b036e 0xb7c14c813f02e6 0x13641b188510b52 0x10e0028b3d11f6) (w 0xb7c30b80330361 0x1df401b87be8067 0x23ec1b18033006f 0x16a437e85f11246))) (q (q (w 0xce21a863b09b2 0x85c33c82ad0d31 0x19541d480610c2e 0x2c5407e40a1886a) (w 0x2ac0a380a1018e 0x11a2079c0ed0186 0x6ac050c0610142 0x12e4079822d018e)) (q (w 0x1bf42ff803301da 0x2cc491800b0086 0x1401f805d015e 0x312005c05d144a) (w 0xce0058a0f034e 0x1450784bb0101 0x12005c0330016 0x6dc25f81150232)))) (q (q (q (w 0x1304005800902a6 0x2400380050146 0x1c04540098016 0x240758065022a) (w 0x44a003c0050016 0x1f40a080dd010e 0x1c0028b210286 0x260648800800f)) (q (w 0x1cd4357841f0f31 0x90410c804a8017 0x1402681b7096e 0x9c4918a5d00d6) (w 0x297408381410286 0x50c01380051246 0xccc13940338282 0x7cc0288039096a))) (q (q (w 0x2c8421d803d096e 0x6c088804f00ae 0x9c002808d0252 0x29c01981410286) (w 0xaa00dc4c1000e 0x234c01c833f0532 0x11c16f84d90baa 0x1540338a8d007a)) (q (w 0x140a08027011a 0x2cf400381430066 0x8b425c81568057 0x19c06180c70056) (w 0x17fc0a180330282 0x23c00d80050dfa 0x2c840894007800e 0x14046800d000e)))))) (q (q (q (q (q (w 0xcc0a08143004e 0x69c07840078036 0x50c013801b000e 0x102003c0050282) (w 0x59c0ae81690612 0xd4018802502be 0x2294044400d800e 0xd40128005096e)) (q (w 0x22ac005401b800e 0x1b7c05280070046 0x1ec0a280c71142 0x9e2b881868017) (w 0x6e2db800b0035 0x9406d814b0d41 0x6c005802b806a 0x102005c0070b6e))) (q (q (w 0x57c0ae801301f2 0x1c01a8025000a 0xce35189708037 0x6dc00c80cd0231) (w 0x6625f80050066 0x6a019c03900c5 0x1c01880390032 0x175401940198016)) (q (w 0x124149401b89b2 0x1425b86068067 0x2c00380310072 0x181a01ec0190892) (w 0xfe22480310072 0x3642848b1101d9 0x17c431d83630c0e 0x12dc47d86fd086a)))) (q (q (q (w 0xe4002803d097e 0x6400580070062 0x1b7c29080a48017 0x182c2ea809b0162) (w 0x8c01886fd09b2 0x10843be40198206 0x834029840b0d96 0xe7c00c403d811e)) (q (w 0x40c37e860b007a 0x1c4200cc0310046 0x25c201ec611010a 0xd8c16f8121025a) (w 0xe401a808304ae 0x2c00380310b6e 0x3440724043800a 0x148400b816b053e))) (q (q (w 0x10c25c83f3014a 0xc42db80390a6e 0x182c26c85b90baa 0x40c011800b0dfa) (w 0x29200bc005000e 0x43c039816b0176 0x5c0308407042e 0x8c08184d90baa)) (q (w 0x16dc01c80050016 0x11aa00bc0070062 0x56c35080130846 0x11407180b5019a) (w 0x2c0038035004a 0x10e00b85b7000a 0x1c4407b84210769 0x1e406d86110026))))) (q (q (q (q (w 0xca022c035004a 0x1c01a802510e2 0xc402280eb0236 0xf2019c005000e) (w 0x10c01ec035004a 0x1e0a022c00b000e 0x1e42023c7850812 0x11c02987930812)) (q (w 0x5cc118845b0d2e 0x4fc53a82930d02 0x184305864b0532 0x6bc07586fd129e) (w 0x12e401880230206 0x5c0218033008a 0x1c01885b70072 0x14aa00bc0050016))) (q (q (w 0xce496839f0256 0x182c01988a100d1 0x940818b330dfa 0x5c0058007006a) (w 0x10c02c80188087 0x1c01a8025000a 0xfa00cc0170016 0x6400b80051272)) (q (w 0x108c1c2403f800e 0x140af815b0026 0xc401c8035004a 0xbc14b4013800e) (w 0x2fc34c402f81c6 0x1c438240438cf2 0xa6414782310d2e 0x192c4808043070a)))) (q (q (q (w 0x18fc37e894f0be2 0x6e40c6802f0972 0x38c0ee801301d6 0x2c0118025007e) (w 0x6401c8017000a 0x282005c0070062 0x6400580310072 0x2e0038005002e)) (q (w 0x17dc005401787fa 0xbcc427810e8033 0x18428e80ff0616 0x191a017c4d90baa) (w 0x24c18183730542 0xfec054403f805e 0x6c2021c101051e 0xdcc1b2812f096e))) (q (q (w 0xa64030808f0606 0x10d430586650086 0x84014803f0dfa 0x3406e8b09028a) (w 0xc400280170032 0x3600580070046 0x6b442880090a35 0x1bf42f888fb02aa)) (q (w 0x18ec26c85a90baa 0x18fc2ec4009886a 0x14ac1bc83a08033 0x2c00b80191736) (w 0x4bc02986ca8033 0x23c181837306ca 0xf4584802f007f 0x1bf421a860b0cca))))))) (q (q (q (q (q (q (w 0xbe01180310206 0xfa022cb090079 0x10d4030860b0cca 0xa402182990dfa) (w 0x28a4022808d0042 0x6400b802f01be 0x40c002800b001a 0x1c0118031004a)) (q (w 0x2a006c4c10017 0x1c9400540178976 0x3459980328033 0xe447d8368801b) (w 0x1426c85d5001a 0x3600380190062 0x4e1cb827d0025 0x360058017001a))) (q (q (w 0x4c01883970035 0x340058007000a 0x2c420800b0976 0x1aac14f8730800f) (w 0xa7c02f86b28017 0x241c42e856f000a 0x3405d86ac801b 0x2b84001400d853e)) (q (w 0x16f2001c00700b6 0x26cc0bb40138046 0x64c04c84bf16a2 0x1c02d8111000a) (w 0x6645198150802f 0x66003805b0046 0x73200dc0750009 0xdb40fc4021800e)))) (q (q (q (w 0x9fc00f40299276 0x32c1b680d301aa 0x16a4005800d0536 0x29426c894f0052) (w 0x1425b84bf07e6 0x11ac0168286803f 0x16e4047800501a2 0x16dc33c402d89b2)) (q (w 0x1aac35b86b30af6 0xb60478005005a 0x34063827f1529 0x16a401683110016) (w 0x12fc00f84d9129e 0x43a006c005096e 0x24c39e82190042 0x3600284b7001a))) (q (q (w 0x1d200fc11512a9 0x3425b8005097e 0x1b2c19d88c68043 0x23c0a580d10da6) (w 0xa1c16f8b6501c2 0x7e42e585b9067e 0x23c068843509b2 0x241c312402d800a)) (q (w 0x1adc359894f08ba 0x112401686ab0d76 0x12fc25b8005011e 0x1cf2010c00d0042) (w 0x2cd4002402d896e 0xb43a086a50126 0x3401084bf0e72 0x1c25681c6801b))))) (q (q (q (q (w 0x49c2e980d70043 0x16dc0118005001a 0x85c067402d86ba 0x2c14f84070d66) (w 0xb425c893900c2 0x1400681270ba6 0x2e1ae85b70046 0x8432289890e85)) (q (w 0x1cec011873d013e 0x16dc3418071042e 0x722010c0050e62 0x1a0c10b80211272) (w 0x16dc1ae800b0d8a 0x1400681270ba6 0x24ec000400b8046 0x6d400983fe8043))) (q (q (w 0x2e00580070046 0x4e00381050009 0x16dc016ca8d0115 0x172c05880310356) (w 0x3400983f3086a 0x7dc0534013800a 0xbe16f83431136 0xe4018802d0355)) (q (w 0x1400980670b6e 0x125416f871a8027 0x1c25685450ae6 0x1439e82190126) (w 0xb404e8742805b 0x54362873d0e6a 0x3400980930e76 0x4e59e800b000a)))) (q (q (q (w 0x5600280070041 0x142738aeb0011 0x86009800d000e 0x240138031003d) (w 0x8449d80ad0002 0x11240068007000a 0x2bac0ab401f8026 0x7c006800709ce)) (q (w 0x1f9c36e40218026 0x83444d802f026a 0x86419f82df01c2 0x1bf430584350b96) (w 0xc42e94027800a 0x9c016c0ad00de 0x2c006801f0042 0x24e4005c0130892))) (q (q (w 0x3841cf8060803f 0x1400f839105be 0x4e009800b0892 0x25a00fc39f0071) (w 0x38403b85d30b92 0x4c00f8031012a 0x1c002800d0016 0x3620680bc8017)) (q (w 0x6e43ec81b714ed 0x202c0b9818d0b96 0x3a4000887900fe 0x44400280ef0b36) (w 0x12fc003819300b6 0x17940d4832e8027 0x41c03f8293006a 0x16c002818301de)))))) (q (q (q (q (q (w 0x3200fc0070016 0x2e7c0cc400d88aa 0x156a010c0230032 0xd42f280b70a62) (w 0x3bc083807f0526 0x1c02d80050306 0x2e40c6806c804f 0x5e4075848f00fe)) (q (w 0x5c0098019114a 0x1c0b1805b0222 0x1c02d80208027 0x5c0068178802f) (w 0x7c265817105be 0x1c00580e30026 0xfcc007400d800a 0x5cc14c819700e2))) (q (q (w 0x3a403f8293116a 0x16c00280ef0002 0x512000c0070276 0x40bc89b30726) (w 0x16c08884bf0032 0x16d2000c007000a 0x23ec184863502e6 0x6dc0f682df0156)) (q (w 0x640cc81591246 0x14003805b0046 0xb7c4918362801f 0x1c02d8125020e) (w 0x179403f4013800a 0x4c01280351366 0x4013800f02f2 0x60058007001a)))) (q (q (q (w 0x512001c0030015 0x5844d9800d82da 0x12fc00c85cd02f2 0x1c02d80050222) (w 0x50c0f685c8801f 0x1c002810d024a 0xac45080388027 0x19c00780130062)) (q (w 0x600580030002 0x2001c0290149 0x1c94000400b898a 0x1400a8002801f) (w 0x4ec005800f0892 0x12ec003800106fa 0x38407340038002 0xb2005c0010006))) (q (q (w 0x2c16f833f0976 0x3c22484350b96 0x41be813b0006 0xff4000c007000a) (w 0xf449181088007 0x400380051612 0x9401180108017 0x7408f400f800e)) (q (w 0x4e1fa80008023 0x202c19d87cb08a1 0x1234344869108ba 0x5634c86950a36) (w 0x1ebc3de857b0ef5 0x50c06e800e802f 0x66000807d028a 0xec25285990af1))))) (q (q (q (q (w 0x7941c3809106a6 0x5d44ba871d08ce 0x80c2b18b5b02f6 0x19d42be84c3040a) (w 0x172c2e887d91112 0x3d40028017030a 0x4dc39e401f8002 0x23ec00a801f10de)) (q (w 0xc0028b9b0a6e 0x1ac05284bf08f2 0x210408e80130032 0x22009c4b70002) (w 0x2e6c00980050972 0x4e00088410006 0xc0098af500e9 0x4e00080051082))) (q (q (w 0x12dc25f80030035 0xfb40448922802b 0x1f400380051612 0x1400480130002) (w 0x457a8003002a 0x10401883088013 0x5740b38169009a 0x2448981a7003a)) (q (w 0x403e80070026 0xa8416082ca8013 0x24c00284b911f6 0x4e0008b9b0012) (w 0x8c40638855062d 0x4c4088814105be 0x56002808d001e 0x12343448a270d21)))) (q (q (q (w 0x15ec365401b8d2a 0x23c0a686d70da6 0x231c21e8204803b 0x6c19d861f0b52) (w 0x1a5424686890d22 0x2e6c04788fb003a 0x1400982a10002 0xc0ca80fb0126)) (q (w 0x4e0008af50012 0xd0c17980c90cf5 0x30415082cb0ae2 0x20d442580370606) (w 0x15da00fc8cb0cea 0x2004329851b0192 0x7c07082df0596 0x232c33a884b106a))) (q (q (w 0x12fc00588fb0006 0x1400980090126 0x3c49180108017 0x403e80071612) (w 0x233400d400f80ce 0x24c0478303003a 0x146c15080168023 0x440d580dd002a)) (q (w 0x19c03e80190006 0x2c0008093011e 0x14004800f11f6 0x2bd4002800b0996) (w 0xe00088410002 0x9401a800d1149 0x16c06f815110d2 0x80070006)))))))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h32 h55 h59 h61 h79 h80 h95 h96 h97 h110 h111 h112 h114 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u108 := (R (R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112) u128 128)
  have u104 := (R (R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u100 := (R u108 (R u104 (R u98 Z1836 98) 104) 108)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1151 u31 31) u55 55),Z2276,Z3724⟩,⟨(R u79 Z340 79),Z1355,(R (R Z2722 u55 55) u61 61),Z3900⟩,⟨(R Z612 u80 80),(R Z1547 u96 96),Z2969,Z4008⟩,⟨Z937,Z1976,Z3427,Z4116⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1199 32),Z2339,Z3794⟩,⟨(R u1 Z424 1),(R u32 Z1401 32),Z2768,Z3921⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1663 1) 34),(R Z3016 u114 114),Z4028⟩,⟨(R u18 Z981 18),(R u104 (R Z2060 u100 100) 104),Z3538,Z4145⟩⟩,⟨⟨Z194,Z1254,(R u34 (R u18 Z2557 18) 34),Z3829⟩,⟨Z486,Z1464,(R u127 (R u119 Z2846 119) 127),Z3942⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1766,(R Z3200 u61 61),Z4048⟩,⟨Z1037,Z2106,Z3594,Z4165⟩⟩,⟨⟨Z281,(R u18 Z1299 18),Z2654,Z3866⟩,⟨(R u79 Z545 79),(R u32 Z1501 32),Z2932,Z3982⟩,⟨(R u82 (R u65 Z866 65) 82),Z1886,Z3317,Z4087⟩,⟨(R u18 Z1077 18),(R (R Z2191 u44 44) u59 59),Z3641,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1167,(R Z2297 u61 61),Z3738⟩,⟨(R u79 Z344 79),(R (R Z1367 u31 31) u59 59),(R u119 Z2729 119),Z3906⟩,⟨Z637,(R Z1552 u96 96),Z2977,Z4012⟩,⟨Z948,(R (R Z1983 u40 40) u55 55),Z3473,Z4121⟩⟩,⟨⟨(R u65 Z126 65),Z1214,(R u63 Z2396 63),Z3805⟩,⟨(R u65 Z440 65),(R u32 Z1411 32),Z2781,Z3926⟩,⟨Z664,(R u34 Z1714 34),(R (R Z3092 u44 44) u59 59),Z4032⟩,⟨(R u82 Z998 82),Z2070,Z3543,Z4153⟩⟩,⟨⟨(R u1 Z211 1),Z1265,Z2598,Z3835⟩,⟨Z515,(R (R Z1473 u31 31) u61 61),(R u127 (R u119 Z2852 119) 127),Z3947⟩,⟨Z788,Z1792,(R (R (R Z3226 u110 110) u125 125) u128 128),Z4054⟩,⟨Z1044,(R Z2115 u97 97),Z3613,Z1044⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1319 82),Z2665,Z3875⟩,⟨Z554,Z1507,(R (R Z2938 u59 59) u61 61),Z3986⟩,⟨(R u82 Z903 82),(R Z1901 u97 97),Z3325,Z4099⟩,⟨(R u18 Z1089 18),(R u108 Z2200 108),Z3680,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,Z2320,Z3765⟩,⟨(R Z378 u40 40),(R (R Z1389 u95 95) u123 123),(R u119 Z2742 119),Z3912⟩,⟨(R u79 Z647 79),(R u32 Z1623 32),Z2991,Z4016⟩,⟨Z960,(R u119 Z2003 119),Z3493,Z4127⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2511,Z3810⟩,⟨(R u65 Z447 65),Z1424,(R Z2800 u114 114),Z3932⟩,⟨Z675,(R u34 (R Z1729 u2 2) 34),(R u108 Z3113 108),Z4038⟩,⟨(R u82 Z1009 82),Z2083,Z3572,Z4157⟩⟩,⟨⟨(R u65 Z225 65),Z1277,(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨Z522,Z1490,(R (R Z2880 u40 40) u55 55),Z3953⟩,⟨(R (R Z799 u15 15) u48 48),Z1852,(R u63 Z3235 63),Z4060⟩,⟨Z1057,(R u108 (R u98 Z2145 98) 108),Z3617,Z1057⟩⟩,⟨⟨Z310,(R u82 Z1329 82),Z2682,Z3883⟩,⟨Z558,(R u32 Z1515 32),Z2958,Z3994⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1922 34),Z3335,Z4106⟩,⟨(R u82 Z1119 82),(R u108 Z2253 108),Z3686,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1191 32),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3787⟩,⟨(R u1 Z417 1),Z1394,Z2757,Z3916⟩,⟨Z652,(R u32 (R Z1629 u31 31) 32),Z2998,Z4022⟩,⟨Z967,(R u112 (R u104 Z2051 104) 112),Z3517,Z4131⟩⟩,⟨⟨Z159,Z1245,(R (R Z2537 u97 97) u114 114),Z3823⟩,⟨Z460,(R Z1446 u96 96),(R u127 (R u119 Z2837 119) 127),Z3937⟩,⟨(R (R Z720 u80 80) u110 110),Z1751,Z3196,Z4044⟩,⟨Z1025,Z2096,Z3579,Z4161⟩⟩,⟨⟨(R u65 Z237 65),Z1286,(R Z2644 u123 123),Z3860⟩,⟨(R u79 Z539 79),(R (R Z1497 u95 95) u125 125),(R u119 (R u104 Z2888 104) 119),Z3958⟩,⟨(R u18 (R u1 Z840 1) 18),Z1868,(R u63 (R u32 Z3268 32) 63),Z4064⟩,⟨Z1069,Z2170,Z3632,Z1069⟩⟩,⟨⟨Z329,Z1341,Z2700,Z3895⟩,⟨(R Z590 u44 44),Z1534,(R Z2963 u125 125),Z3998⟩,⟨Z926,(R u104 (R u98 Z1943 98) 104),Z3352,Z4111⟩,⟨Z1129,(R u112 (R u108 Z2261 108) 112),Z3718,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1153 u31 31) u55 55),Z2281,Z3733⟩,⟨(R u79 Z341 79),(R (R Z1363 u31 31) u59 59),(R (R Z2724 u55 55) u61 61),Z3901⟩,⟨Z618,(R Z1548 u96 96),Z2971,Z4009⟩,⟨Z938,(R (R Z1979 u40 40) u55 55),Z3434,Z4118⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1200 32),Z2348,Z3800⟩,⟨(R u1 Z426 1),Z1404,Z2769,Z3922⟩,⟨(R u79 Z659 79),(R u34 (R u1 Z1666 1) 34),(R Z3017 u114 114),Z4029⟩,⟨(R u18 Z983 18),Z2064,Z3539,Z4147⟩⟩,⟨⟨(R u1 Z205 1),Z1259,(R u34 (R u18 Z2560 18) 34),Z3830⟩,⟨(R Z509 u66 66),(R (R Z1469 u31 31) u61 61),(R u127 (R u119 Z2847 119) 127),Z3943⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1768,(R Z3201 u61 61),Z4049⟩,⟨Z1038,Z2109,Z3595,Z4166⟩⟩,⟨⟨Z287,(R u18 Z1303 18),Z2656,Z3868⟩,⟨Z546,(R u32 Z1502 32),(R (R Z2933 u59 59) u61 61),Z3983⟩,⟨(R u18 (R Z900 u2 2) 18),Z1887,Z3318,Z4091⟩,⟨(R u18 Z1081 18),(R (R Z2193 u44 44) u59 59),Z3651,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u119 Z1171 119),(R Z2299 u61 61),Z3739⟩,⟨(R u79 Z346 79),Z1370,Z2732,Z3907⟩,⟨Z638,(R u32 Z1617 32),Z2978,Z4013⟩,⟨Z949,(R Z1984 u55 55),Z3488,Z4122⟩⟩,⟨⟨(R u65 Z127 65),Z1227,(R u63 Z2399 63),Z3806⟩,⟨(R u65 Z441 65),(R u32 Z1412 32),Z2787,Z3928⟩,⟨Z669,(R u34 Z1715 34),(R Z3093 u59 59),Z4033⟩,⟨(R u82 Z999 82),Z2074,Z3553,Z4154⟩⟩,⟨⟨(R u1 Z212 1),Z1268,Z2604,Z3837⟩,⟨Z516,Z1478,(R u119 Z2855 119),Z3949⟩,⟨(R u32 Z789 32),(R (R Z1794 u97 97) u100 100),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4055⟩,⟨Z1046,Z2117,Z3614,Z1046⟩⟩,⟨⟨Z300,(R u82 Z1322 82),Z2671,Z3880⟩,⟨(R u79 Z555 79),Z1510,Z2946,Z3989⟩,⟨(R u82 Z906 82),Z1905,Z3327,Z4101⟩,⟨(R u18 Z1094 18),(R u108 Z2205 108),Z3682,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1184 32),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3773⟩,⟨(R u104 Z383 104),(R (R Z1390 u95 95) u123 123),(R Z2751 u125 125),Z3913⟩,⟨(R u79 Z648 79),(R u32 Z1626 32),Z2992,Z4017⟩,⟨Z961,(R u112 (R u104 Z2039 104) 112),Z3495,Z4128⟩⟩,⟨⟨Z139,Z1236,Z2512,Z3811⟩,⟨(R u65 Z449 65),Z1428,(R Z2802 u114 114),Z3934⟩,⟨Z678,(R u98 Z1739 98),(R u108 Z3117 108),Z4039⟩,⟨(R u82 Z1011 82),Z2086,Z3574,Z4158⟩⟩,⟨⟨(R u65 Z231 65),Z1280,(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨Z528,(R Z1494 u95 95),(R Z2881 u55 55),Z3955⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4061⟩,⟨Z1058,(R u98 Z2151 98),Z3618,Z1058⟩⟩,⟨⟨Z316,(R u82 Z1331 82),Z2691,Z3884⟩,⟨Z562,(R u32 Z1516 32),(R (R Z2959 u123 123) u125 125),Z3995⟩,⟨Z917,(R u34 Z1924 34),Z3337,Z4108⟩,⟨(R u82 Z1120 82),(R u112 (R u108 Z2255 108) 112),Z3688,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1192,(R (R Z2328 u111 111) u125 125),Z3789⟩,⟨(R u1 Z420 1),(R u32 Z1395 32),Z2762,Z3917⟩,⟨Z654,(R u32 (R Z1630 u31 31) 32),Z3003,Z4023⟩,⟨(R u18 Z971 18),(R u112 (R u104 Z2052 104) 112),Z3521,Z4132⟩⟩,⟨⟨(R Z165 u2 2),Z1247,(R (R Z2538 u97 97) u114 114),Z3826⟩,⟨Z471,Z1447,(R u127 (R u119 Z2840 119) 127),Z3938⟩,⟨(R (R Z721 u80 80) u110 110),Z1763,Z3197,Z4045⟩,⟨Z1027,Z2097,Z3589,Z4162⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1290 18),Z2647,Z3861⟩,⟨Z542,(R Z1498 u125 125),Z2912,Z3959⟩,⟨(R u82 (R u65 Z859 65) 82),Z1874,(R u63 Z3269 63),Z4079⟩,⟨Z1070,Z2183,Z3635,Z1070⟩⟩,⟨⟨(R u79 Z331 79),Z1343,Z2710,Z3896⟩,⟨(R u108 Z595 108),Z1535,(R (R Z2964 u123 123) u125 125),Z4005⟩,⟨Z934,(R u104 (R u98 Z1944 98) 104),Z3353,Z4112⟩,⟨Z1130,(R u112 (R u108 Z2262 108) 112),Z3719,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1154 u31 31) u55 55),Z2289,Z3735⟩,⟨Z342,(R (R Z1364 u31 31) u59 59),(R (R Z2726 u55 55) u61 61),Z3902⟩,⟨Z627,(R Z1549 u96 96),Z2972,Z4010⟩,⟨Z940,(R (R Z1981 u40 40) u55 55),Z3437,Z4119⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1202 32),Z2349,Z3801⟩,⟨(R u65 Z434 65),(R u32 Z1406 32),Z2778,Z3923⟩,⟨(R u79 Z660 79),(R u34 (R u1 Z1668 1) 34),Z3071,Z4030⟩,⟨(R u18 Z985 18),Z2065,Z3540,Z4149⟩⟩,⟨⟨(R u1 Z206 1),Z1260,(R u34 (R u18 Z2561 18) 34),Z3832⟩,⟨(R Z510 u66 66),(R (R Z1470 u31 31) u61 61),(R u127 (R u119 Z2849 119) 127),Z3944⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1789,(R (R (R Z3224 u110 110) u125 125) u128 128),Z4051⟩,⟨Z1039,(R Z2112 u97 97),Z3596,Z4167⟩⟩,⟨⟨Z288,Z1311,Z2657,Z3873⟩,⟨(R u79 Z550 79),(R u32 Z1503 32),(R (R Z2934 u59 59) u61 61),Z3984⟩,⟨(R u82 Z901 82),Z1893,Z3321,Z4093⟩,⟨(R u18 Z1083 18),(R (R Z2195 u44 44) u59 59),Z3665,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u119 Z1174 119),(R Z2300 u61 61),Z3756⟩,⟨Z349,Z1381,(R u119 Z2738 119),Z3908⟩,⟨(R u79 Z645 79),(R u32 Z1618 32),Z2984,Z4014⟩,⟨Z951,(R u119 (R u104 Z1987 104) 119),Z3489,Z4123⟩⟩,⟨⟨(R u65 Z128 65),(R Z1232 u96 96),Z2488,Z3808⟩,⟨(R u65 Z443 65),(R u32 Z1413 32),Z2793,Z3929⟩,⟨Z671,(R u34 Z1716 34),(R (R Z3094 u44 44) u59 59),Z4034⟩,⟨(R u82 Z1000 82),Z2076,Z3559,Z4155⟩⟩,⟨⟨(R u1 Z213 1),Z1273,(R (R Z2615 u55 55) u59 59),Z3840⟩,⟨Z520,Z1479,Z2859,Z3950⟩,⟨(R u32 Z791 32),(R (R Z1795 u97 97) u100 100),(R (R Z3228 u110 110) u125 125),Z4057⟩,⟨Z1048,(R u34 Z2125 34),Z3615,Z1048⟩⟩,⟨⟨Z304,(R u82 Z1323 82),Z2673,Z3881⟩,⟨(R u79 Z556 79),(R u32 Z1512 32),Z2947,Z3991⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),Z3328,Z4103⟩,⟨(R u82 Z1107 82),(R (R Z2222 u111 111) u123 123),Z3683,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1187 32),(R (R Z2324 u110 110) u111 111),Z3774⟩,⟨(R Z400 u80 80),(R (R Z1392 u95 95) u123 123),Z2753,Z3914⟩,⟨Z650,(R u32 (R Z1627 u31 31) 32),Z2995,Z4018⟩,⟨Z963,(R u112 (R u104 Z2045 104) 112),Z3496,Z4129⟩⟩,⟨⟨Z146,Z1239,Z2513,Z3813⟩,⟨(R u65 Z450 65),Z1429,(R Z2805 u114 114),Z3935⟩,⟨Z687,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),(R (R Z3119 u123 123) u128 128),Z4040⟩,⟨Z1021,Z2091,Z3575,Z4159⟩⟩,⟨⟨(R u65 Z232 65),Z1282,(R u119 Z2633 119),Z3858⟩,⟨Z532,(R (R Z1495 u95 95) u125 125),(R (R Z2883 u40 40) u55 55),Z3956⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,(R u63 Z3265 63),Z4062⟩,⟨Z1063,(R u108 (R u98 Z2157 98) 108),Z3619,Z1063⟩⟩,⟨⟨Z319,(R u82 Z1332 82),(R (R Z2696 u100 100) u114 114),Z3885⟩,⟨Z565,Z1525,(R (R Z2960 u123 123) u125 125),Z3996⟩,⟨Z922,(R u104 (R u98 Z1932 98) 104),Z3339,Z4109⟩,⟨(R u82 Z1121 82),(R u112 (R u108 Z2256 108) 112),Z3706,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1196 32),Z2335,Z3791⟩,⟨(R u1 Z421 1),(R u32 Z1399 32),Z2763,Z3918⟩,⟨(R u79 Z656 79),(R u32 (R Z1631 u31 31) 32),Z3004,Z4024⟩,⟨(R u18 Z972 18),(R u104 Z2053 104),Z3524,Z4141⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),Z1248,(R (R Z2539 u97 97) u114 114),Z3827⟩,⟨Z472,Z1452,(R u127 (R u119 Z2841 119) 127),Z3939⟩,⟨(R (R Z723 u80 80) u110 110),Z1764,(R Z3198 u61 61),Z4046⟩,⟨Z1031,Z2102,Z3591,Z4163⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1293 18),Z2652,Z3862⟩,⟨(R u79 Z543 79),(R (R Z1499 u95 95) u125 125),Z2921,Z3960⟩,⟨(R u82 (R u65 Z862 65) 82),Z1877,(R u63 (R u32 Z3271 32) 63),Z4081⟩,⟨Z1072,Z2185,Z3637,Z1072⟩⟩,⟨⟨(R u79 Z334 79),Z1344,Z2719,Z3898⟩,⟨(R u108 Z600 108),Z1536,Z2965,Z4006⟩,⟨Z935,Z1958,Z3395,Z4113⟩,⟨Z1132,(R u112 (R u108 Z2268 108) 112),Z3721,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1155 u31 31) u55 55),Z2291,Z3737⟩,⟨(R u79 Z343 79),(R (R Z1366 u31 31) u59 59),(R u119 Z2727 119),Z3904⟩,⟨Z628,(R Z1550 u96 96),Z2975,Z4011⟩,⟨Z941,(R (R Z1982 u40 40) u55 55),Z3439,Z4120⟩⟩,⟨⟨(R u65 Z125 65),Z1211,(R u63 Z2394 63),Z3803⟩,⟨(R u65 Z437 65),(R u32 Z1407 32),Z2779,Z3924⟩,⟨Z663,(R u34 (R u1 Z1669 1) 34),Z3086,Z4031⟩,⟨(R u82 Z997 82),Z2067,Z3542,Z4151⟩⟩,⟨⟨(R u1 Z207 1),Z1262,Z2594,Z3833⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),(R u127 (R u119 Z2850 119) 127),Z3945⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1790,(R (R Z3225 u125 125) u128 128),Z4053⟩,⟨Z1043,(R Z2114 u97 97),Z3602,Z1043⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1316 82),Z2664,Z3874⟩,⟨(R u79 Z551 79),(R u32 Z1504 32),(R (R Z2935 u59 59) u61 61),Z3985⟩,⟨(R u82 Z902 82),Z1898,Z3324,Z4095⟩,⟨(R u18 Z1087 18),(R Z2196 u59 59),Z3670,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1176 u95 95),(R Z2302 u61 61),Z3763⟩,⟨(R Z377 u40 40),(R Z1388 u95 95),(R u119 Z2739 119),Z3910⟩,⟨(R u79 Z646 79),(R u32 Z1620 32),Z2989,Z4015⟩,⟨Z952,(R u104 Z1988 104),Z3491,Z4125⟩⟩,⟨⟨(R u65 Z129 65),(R Z1233 u96 96),Z2499,Z3809⟩,⟨(R u65 Z446 65),Z1423,Z2799,Z3930⟩,⟨Z674,(R u34 Z1719 34),(R (R Z3096 u44 44) u59 59),Z4036⟩,⟨(R u82 Z1007 82),Z2077,Z3566,Z4156⟩⟩,⟨⟨(R u65 Z221 65),Z1274,(R (R Z2616 u55 55) u59 59),Z3847⟩,⟨Z521,Z1481,Z2872,Z3951⟩,⟨(R u32 Z794 32),(R u34 Z1802 34),(R (R Z3229 u110 110) u128 128),Z4059⟩,⟨Z1051,(R u34 Z2134 34),Z3616,Z1051⟩⟩,⟨⟨Z307,(R u82 Z1325 82),Z2678,Z3882⟩,⟨(R u79 Z557 79),(R u32 Z1513 32),Z2948,Z3993⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),Z3333,Z4104⟩,⟨(R u82 Z1109 82),(R u112 (R u108 Z2250 108) 112),Z3684,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1190 32),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3784⟩,⟨Z406,(R (R Z1393 u95 95) u123 123),Z2755,Z3915⟩,⟨Z651,(R u32 (R Z1628 u31 31) 32),Z2997,Z4020⟩,⟨Z966,(R u112 (R u104 Z2046 104) 112),Z3498,Z4130⟩⟩,⟨⟨Z158,Z1241,Z2525,Z3817⟩,⟨(R u65 Z452 65),Z1430,(R u127 (R u119 Z2834 119) 127),Z3936⟩,⟨(R (R Z719 u80 80) u110 110),Z1746,Z3177,Z4042⟩,⟨Z1023,Z2093,Z3577,Z4160⟩⟩,⟨⟨(R u65 Z233 65),Z1285,Z2636,Z3859⟩,⟨(R Z533 u15 15),(R (R Z1496 u95 95) u125 125),(R (R Z2884 u40 40) u55 55),Z3957⟩,⟨(R u18 (R u1 Z838 1) 18),Z1867,(R u63 Z3266 63),Z4063⟩,⟨Z1064,(R u108 (R u98 Z2158 98) 108),Z3620,Z1064⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1334 82),(R (R Z2699 u100 100) u114 114),Z3886⟩,⟨(R Z588 u44 44),Z1533,(R (R Z2961 u123 123) u125 125),Z3997⟩,⟨Z924,(R u98 Z1937 98),Z3341,Z4110⟩,⟨Z1126,(R u108 Z2259 108),Z3716,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1197 32),Z2336,Z3792⟩,⟨(R u1 Z423 1),(R u32 Z1400 32),Z2767,Z3920⟩,⟨(R u79 Z657 79),(R u32 Z1632 32),(R Z3015 u114 114),Z4026⟩,⟨(R u18 Z973 18),(R u112 (R u104 Z2057 104) 112),Z3536,Z4143⟩⟩,⟨⟨(R (R Z191 u66 66) u100 100),Z1251,(R u34 (R u18 Z2551 18) 34),Z3828⟩,⟨Z475,Z1455,(R u127 (R u119 Z2843 119) 127),Z3941⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1765,(R Z3199 u61 61),Z4047⟩,⟨Z1032,Z2103,Z3593,Z4164⟩⟩,⟨⟨Z275,(R u18 Z1297 18),Z2653,Z3864⟩,⟨(R u79 Z544 79),Z1500,Z2922,Z3981⟩,⟨(R u82 (R u65 Z864 65) 82),Z1880,(R u63 (R u32 Z3273 32) 63),Z4083⟩,⟨Z1074,Z2188,Z3639,Z1074⟩⟩,⟨⟨(R u79 Z335 79),Z1349,(R (R Z2721 u55 55) u61 61),Z3899⟩,⟨(R u108 Z607 108),Z1546,Z2966,Z4007⟩,⟨Z936,Z1973,Z3397,Z4114⟩,⟨Z1141,(R u108 (R Z2273 u100 100) 108),Z3722,Z1141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
