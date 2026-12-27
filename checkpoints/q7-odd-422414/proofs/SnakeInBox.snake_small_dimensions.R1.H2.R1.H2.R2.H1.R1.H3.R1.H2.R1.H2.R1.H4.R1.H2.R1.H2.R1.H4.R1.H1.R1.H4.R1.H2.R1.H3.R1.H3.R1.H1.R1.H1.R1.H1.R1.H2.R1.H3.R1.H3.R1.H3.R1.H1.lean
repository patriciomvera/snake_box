import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s2538128 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1875996) (lf 90119) (lf 90119)) (lf 96218744414351) (lf 1728595) (lf 66527500640313)) (node (node (lf 43433863536651) (lf 117660227125306) (lf 43433863536651) (lf 43433863536651)) (lf 30239992635415) (lf 14564384969) (lf 3178789)) (node (node (lf 50029725442067) (lf 138553901154406) (lf 50029725442067) (lf 50029725442067)) (lf 139100906021045) (lf 1941733) (lf 3539279)) (node (lf 1384489) (lf 8560262142083443769480) (lf 110016824881924623227781164) (lf 3473785))) (node (node (node (lf 2617434119) (lf 13825761358) (lf 2617434119) (lf 2617434119)) (lf 7583703057) (lf 133605361344659) (lf 14020102025498824900668)) (node (node (lf 10035389090457605734408) (lf 15704342595) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 31339772813337) (lf 121510733439131) (lf 3359023)) (node (lf 10478164998020038606868) (lf 811075) (lf 15503777959) (lf 3244383)) (node (lf 12416524425) (lf 129207314768011) (lf 62129722499121) (lf 3539327))) (node (node (node (lf 9740205152083657170950) (lf 16644333688) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 102816619602099) (lf 14564368533) (lf 1056893)) (node (node (lf 46732801122323) (lf 14362124374) (lf 46732801122323) (lf 46732801122323)) (lf 136351858475176) (lf 14832853197) (lf 3506487)) (node (lf 10773348927599370633250) (lf 47834057990151) (lf 1117020816129425608) (lf 3342697)) (node (lf 129205167038635) (lf 15906480331) (lf 134706483585203) (lf 917520))) (node (node (node (lf 13624270987) (lf 138550143057966) (lf 13624270987) (lf 13624270987)) (lf 7852171315) (lf 119311441649815) (lf 3514795)) (node (node (lf 12282159239) (lf 15435874405) (lf 12282159239) (lf 12282159239)) (lf 103366643826842) (lf 1859683) (lf 3178821)) (node (lf 56628540203047) (lf 1035941177416278150) (lf 15772442827) (lf 3482023)) (node (lf 90673421238059478307651596) (lf 14027448523) (lf 112434528969722038816768052) (lf 15435874328)))) (node (node (node (node (lf 9518817198302440800262) (lf 16241279004) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 792729753094504590) (lf 50033618214931) (lf 13872528070709319761976)) (node (node (lf 11745222795) (lf 126456320278586) (lf 11745222795) (lf 11745222795)) (lf 1396146124410372118) (lf 16711885001) (lf 3309861)) (node (node (lf 50031738707987) (lf 138554169589866) (lf 50031738707987) (lf 50031738707987)) (lf 138551150198956) (lf 57731273252903) (lf 3359063)) (node (lf 7046766631) (lf 58829979639883) (lf 1135037413930598604) (lf 3375485))) (node (node (node (lf 11208302727) (lf 14631067738) (lf 11208302727) (lf 11208302727)) (lf 1466419) (lf 1089990970819895442) (lf 139104664395965)) (node (node (lf 5570224147) (lf 16912449603) (lf 5570224147) (lf 5570224147)) (lf 8120639543) (lf 990912328639266970) (lf 3506479)) (node (lf 1269903) (lf 1679561) (lf 62129454243913) (lf 3309923)) (node (lf 32438747504683) (lf 1053962173263995018) (lf 13577380161132188794928) (lf 1335312))) (node (node (node (lf 1138699) (lf 102266258800686) (lf 1138699) (lf 1138699)) (lf 133603213615283) (lf 52232775721031) (lf 3162371)) (node (node (lf 14228553877) (lf 14362214486) (lf 14228553877) (lf 14228553877)) (lf 33539064487963) (lf 16980353237) (lf 3440955)) (node (lf 1417385) (lf 98531217821732469624815622) (lf 1925227) (lf 3457387)) (node (lf 6862972516324592599178) (lf 14832738445) (lf 134156727763122) (lf 229400))) (node (node (node (lf 7453250302387237781643) (lf 117659958689846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852171285) (lf 118761685827734) (lf 3162383)) (node (node (lf 963870385950048390) (lf 917605) (lf 963870385950048390) (lf 963870385950048390)) (lf 1548349) (lf 106994141370980030466244642) (lf 3342661)) (node (lf 88859811084653856798556166) (lf 5973286983) (lf 1062978719843958954) (lf 3424627)) (node (lf 12685025453) (lf 13893165199) (lf 136905641320661) (lf 16643981336)))) (node (node (node (node (lf 1204363) (lf 11678277678) (lf 1204363) (lf 1204363)) (lf 62125695688745) (lf 120410953392339) (lf 136905574121688)) (node (node (lf 13892968591) (lf 136351925076026) (lf 13892968591) (lf 13892968591)) (lf 100617327796375) (lf 51133398278219) (lf 3309863)) (node (node (lf 12550627467) (lf 136355683172466) (lf 12550627467) (lf 12550627467)) (lf 1441222253529727024) (lf 1612345848116068390) (lf 3490135)) (node (lf 7046766601) (lf 99739700883462732043010058) (lf 1925327) (lf 3473789))) (node (node (node (lf 13355835527) (lf 15436374118) (lf 13355835527) (lf 13355835527)) (lf 63225878454323) (lf 7852466261) (lf 139104597278908)) (node (node (lf 10403111059) (lf 15369617486) (lf 10403111059) (lf 10403111059)) (lf 8120639541) (lf 1810525) (lf 3277107)) (node (lf 352291) (lf 1876173) (lf 66528037642313) (lf 3424615)) (node (lf 58827831894059) (lf 6241755211) (lf 64329148555315) (lf 548880))) (node (node (node (lf 2885902347) (lf 119858445107246) (lf 2885902347) (lf 2885902347)) (lf 133602945163411) (lf 52232641372183) (lf 3260675)) (node (node (lf 30238247673863) (lf 14630559834) (lf 30238247673863) (lf 30238247673863)) (lf 1414163272303001626) (lf 6376087631) (lf 3350935)) (node (lf 1876141) (lf 127008023060679) (lf 1630362445917470794) (lf 3244397)) (node (lf 1417261) (lf 52232104534031) (lf 66528306159701) (lf 12214255640))) (node (node (node (lf 11543879818) (lf 126456051843126) (lf 11543879818) (lf 11543879818)) (lf 16443154611) (lf 48934106603545) (lf 3490065)) (node (node (lf 48932092846103) (lf 16643981413) (lf 48932092846103) (lf 48932092846103)) (lf 8389107771) (lf 1089999767986790562) (lf 3244363)) (node (lf 100616656707719) (lf 7047159881) (lf 62129722712109) (lf 3277173)) (node (lf 1433647) (lf 62127843434569) (lf 139104933028053) (lf 11677319196)))) (node (node (node (node (lf 1105927) (lf 12483584058) (lf 1105927) (lf 1105927)) (lf 3288702993) (lf 120410819158163) (lf 2072701)) (node (node (lf 44531361882121) (lf 14630469699) (lf 44531361882121) (lf 44531361882121)) (lf 101167352037526) (lf 12765570287955624935450) (lf 3195179)) (node (lf 120409073868939) (lf 1441222253529727024) (lf 15638257863) (lf 3440987)) (node (lf 15637749927) (lf 129207314784459) (lf 1695919) (lf 3408255))) (node (node (node (lf 7305658333200028598407) (lf 1335408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225878437907) (lf 14832804051) (lf 1056863)) (node (node (lf 14161240211) (lf 133054732320846) (lf 14161240211) (lf 14161240211)) (lf 136901614297269) (lf 68725718605853) (lf 3359031)) (node (lf 1400995) (lf 47834058006599) (lf 108807751488355205353373736) (lf 3178857)) (node (lf 90068884478223274941366282) (lf 7315628109) (lf 1666395641519685682) (lf 827408))) (node (node (node (lf 10403029131) (lf 128654538260526) (lf 10403029131) (lf 10403029131)) (lf 8929061900174174208146) (lf 12617996333166656798742) (lf 3350935)) (node (node (lf 47832446984199) (lf 14630649946) (lf 47832446984199) (lf 47832446984199)) (lf 103916399648923) (lf 1810649) (lf 3473729)) (node (lf 30239724216359) (lf 118211393151111) (lf 15906726115) (lf 3375473)) (node (lf 4094042157) (lf 12322848423588720623630) (lf 68727597867093) (lf 14362001432))) (node (node (node (lf 43431850270731) (lf 136351656640566) (lf 43431850270731) (lf 43431850270731)) (lf 16443220149) (lf 66526426865689) (lf 3522841)) (node (node (lf 10330573028832560988168) (lf 128658296356966) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 8389107765) (lf 893029) (lf 3408207)) (node (lf 127005875298439) (lf 14564335817) (lf 68727060930605) (lf 3375481)) (node (lf 1360113478899417102) (lf 62127843385361) (lf 9298276040562678857908) (lf 13825064988))))) (node (node (node (node (node (lf 548871) (lf 15435874332) (lf 548871) (lf 548871)) (lf 11745452199) (lf 50033618231379) (lf 13872528070710125199448)) (node (node (lf 43433863536647) (lf 119859250413626) (lf 43433863536647) (lf 43433863536647)) (lf 1396146674501828646) (lf 16711885015) (lf 3195173)) (node (node (lf 32437539397643) (lf 15704391786) (lf 32437539397643) (lf 32437539397643)) (lf 139100906021037) (lf 2007269) (lf 3162451)) (node (lf 3288670247) (lf 1663051) (lf 139104127639757) (lf 3539321))) (node (node (node (lf 4764917767) (lf 14362001443) (lf 4764917767) (lf 4764917767)) (lf 11879694508) (lf 1089990970954121427) (lf 14020102025498824769596)) (node (node (lf 1204243) (lf 917571) (lf 1204243) (lf 1204243)) (lf 66524279136309) (lf 121510733373595) (lf 3408175)) (node (lf 10478164998020038606860) (lf 598083) (lf 1044962122311188646) (lf 3318163)) (node (lf 15637881001) (lf 1053962173398221003) (lf 62129454063665) (lf 196624))) (node (node (node (lf 11275411590) (lf 16912449571) (lf 11275411590) (lf 11275411590)) (lf 100617462112403) (lf 16443482325) (lf 8658034801)) (node (node (lf 29139004497941) (lf 15369683030) (lf 29139004497941) (lf 29139004497941)) (lf 136351858458792) (lf 16980353243) (lf 3522871)) (node (lf 1384611) (lf 56630151012359) (lf 1117020816129425576) (lf 3359083)) (node (lf 102816082649227) (lf 14832771277) (lf 133605898215603) (lf 16241278992))) (node (node (node (lf 11476885643) (lf 102266795671606) (lf 11476885643) (lf 11476885643)) (lf 4094107701) (lf 118211661586583) (lf 3547567)) (node (node (lf 14429642887) (lf 15436914790) (lf 14429642887) (lf 14429642887)) (lf 103366643761306) (lf 63229100089443) (lf 3195205)) (node (lf 56628003266567) (lf 1035945575462789254) (lf 15772442795) (lf 3539313)) (node (lf 11879686315) (lf 14027448519) (lf 112434676543674628493180980) (lf 15704342552)))) (node (node (node (node (lf 1138823) (lf 16643981340) (lf 1138823) (lf 1138823)) (lf 1450033) (lf 63227757748243) (lf 136905641238713)) (node (node (lf 13892706443) (lf 128655343566906) (lf 13892706443) (lf 13892706443)) (lf 101717107957927) (lf 1117012018962530504) (lf 3326245)) (node (node (lf 50031738707979) (lf 16241279088) (lf 50031738707979) (lf 50031738707979)) (lf 138551150149804) (lf 56631493189671) (lf 3408215)) (node (lf 3825606697) (lf 50033081278475) (lf 1135037413930598572) (lf 3391869))) (node (node (node (lf 13355786375) (lf 1876003) (lf 13355786375) (lf 13355786375)) (lf 32439284441139) (lf 1089990970954113170) (lf 139104127525053)) (node (node (lf 3422773267) (lf 117661569302606) (lf 3422773267) (lf 3422773267)) (lf 66524279136297) (lf 120960977617050) (lf 3522863)) (node (lf 1237135) (lf 1745097) (lf 62129454243881) (lf 3342691)) (node (lf 58827026571307) (lf 1053962173398212746) (lf 13577380161131920359472) (lf 11677319184))) (node (node (node (lf 1812062219) (lf 11677491246) (lf 1812062219) (lf 1812062219)) (lf 133602810945683) (lf 52232775720983) (lf 3187075)) (node (node (lf 1237015) (lf 133055269191766) (lf 1237015) (lf 1237015)) (lf 33539064422427) (lf 16980353229) (lf 3473723)) (node (lf 1482921) (lf 118211393167559) (lf 59930565173291) (lf 3506539)) (node (lf 8633859947400709554314) (lf 8707854109071898132620) (lf 133605831098546) (lf 286744))) (node (node (node (lf 15944059559947) (lf 119858981978166) (lf 15944059559947) (lf 15944059559947)) (lf 93091568025198314593337364) (lf 118211594469526) (lf 3293455)) (node (node (lf 31337759301653) (lf 1876080) (lf 31337759301653) (lf 31337759301653)) (lf 4094124085) (lf 133606435250403) (lf 3162439)) (node (lf 88859811120682653817520134) (lf 7047028807) (lf 1941613) (lf 3473779)) (node (lf 15906250925) (lf 936862535504150670) (lf 136905641320629) (lf 16912449560)))) (node (node (node (node (lf 1335435) (lf 12214255651) (lf 1335435) (lf 1335435)) (lf 3288719377) (lf 133605092925651) (lf 136905574121656)) (node (node (lf 927837190347636870) (lf 138550948364346) (lf 927837190347636870) (lf 927837190347636870)) (lf 101167352135846) (lf 52232909840411) (lf 3424553)) (node (node (lf 14698111115) (lf 138554706460786) (lf 14698111115) (lf 14698111115)) (lf 175930450870328) (lf 1612345298024710182) (lf 3539287)) (node (lf 89464347826477860678582280) (lf 99740291233316286277107722) (lf 1925295) (lf 3539325))) (node (node (node (lf 11208417415) (lf 15704342563) (lf 11208417415) (lf 11208417415)) (lf 32439284424723) (lf 7852499029) (lf 139104060407996)) (node (node (lf 12013723795) (lf 126457662455886) (lf 12013723795) (lf 12013723795)) (lf 3825541145) (lf 68725718605909) (lf 3309875)) (node (lf 417827) (lf 1876181) (lf 66528037642281) (lf 3457383)) (node (lf 58827026554891) (lf 7315497035) (lf 63228563054643) (lf 13825064976))) (node (node (node (lf 5033385995) (lf 11677769774) (lf 5033385995) (lf 5033385995)) (lf 133603213598867) (lf 12617996333166656897094) (lf 3285391)) (node (node (lf 47830433718279) (lf 15369715802) (lf 47830433718279) (lf 47830433718279)) (lf 1414163272302936090) (lf 6376054863) (lf 3375425)) (node (lf 1876149) (lf 118210990497927) (lf 1630362445917470762) (lf 3309933)) (node (lf 3288703019) (lf 52232104501263) (lf 66528306159669) (lf 12482723864))) (node (node (node (lf 13691363466) (lf 128655075131446) (lf 13691363466) (lf 13691363466)) (lf 12685090997) (lf 66526426882121) (lf 3522833)) (node (node (lf 48932092846089) (lf 16644874360) (lf 48932092846089) (lf 48932092846089)) (lf 68723570860085) (lf 1876069) (lf 3293515)) (node (lf 127005875314855) (lf 14027399367) (lf 68726792478765) (lf 3309941)) (node (lf 26941189349415) (lf 44535523123217) (lf 139104933028021) (lf 12214255644)))) (node (node (node (node (lf 1543626759) (lf 548899) (lf 1543626759) (lf 1543626759)) (lf 7583703085) (lf 133605361377491) (lf 68727329366109)) (node (node (lf 10035244958226898321416) (lf 827459) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 100617260679318) (lf 12765561280206010400794) (lf 3244331)) (node (lf 981886983751221386) (lf 581699) (lf 15504007367) (lf 3473755)) (node (lf 12416589993) (lf 120410282221707) (lf 128658297176238) (lf 3441023))) (node (node (node (lf 13745036271623) (lf 16241279011) (lf 13745036271623) (lf 13745036271623)) (lf 92484965266054652776169490) (lf 16443416787) (lf 25636634718)) (node (node (lf 14161436819) (lf 136353267253326) (lf 14161436819) (lf 14161436819)) (lf 136901614297257) (lf 68725718556701) (lf 3408183)) (node (lf 1466531) (lf 56630151028807) (lf 136904835915977) (lf 3211625)) (node (lf 90068884532266470469812234) (lf 7315496973) (lf 1666395090623021106) (lf 1875984))) (node (node (node (lf 13624254603) (lf 11677859886) (lf 13624254603) (lf 13624254603)) (lf 3825639475) (lf 12617996332616565440534) (lf 3416479)) (node (node (lf 12282159251) (lf 133055537627226) (lf 12282159251) (lf 12282159251)) (lf 103916399583387) (lf 1810641) (lf 3506497)) (node (lf 56628003282983) (lf 127008023044231) (lf 15906726091) (lf 3408241)) (node (lf 7315267629) (lf 12322848423588720590862) (lf 68727597867061) (lf 14630469656))) (node (node (node (lf 25839664226311) (lf 138550679928886) (lf 25839664226311) (lf 25839664226311)) (lf 1499191) (lf 66526426767385) (lf 3375389)) (node (node (lf 10330573028832560971784) (lf 15435956326) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 4094009373) (lf 958565) (lf 3440975)) (node (lf 6715398561535624495238) (lf 15638077641) (lf 62129722466349) (lf 3408249)) (node (lf 1360113478899384334) (lf 14027448525) (lf 2039929) (lf 14362001436))))) (node (node (node (node (node (lf 548875) (lf 15704342556) (lf 548875) (lf 548875)) (lf 11745452175) (lf 63228026200147) (lf 13872528070710125199416)) (node (node (lf 9961448974183116652550) (lf 12483076154) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1396146674501828630) (lf 136903762043081) (lf 3227941)) (node (node (lf 50029725442059) (lf 133056611369066) (lf 50029725442059) (lf 50029725442059)) (lf 103916332548268) (lf 1892455) (lf 3342675)) (node (lf 3825541159) (lf 50033081294923) (lf 139104127639725) (lf 3187075))) (node (node (node (lf 9597689991) (lf 14362632278) (lf 9597689991) (lf 9597689991)) (lf 11879694504) (lf 981902380739747986) (lf 14020102025498287898684)) (node (node (lf 1812127763) (lf 16241279043) (lf 1812127763) (lf 1812127763)) (lf 3825655849) (lf 120410684874907) (lf 3440943)) (node (lf 10478164998020038557708) (lf 630857) (lf 1908841) (lf 3514795)) (node (lf 8560118009301034123400) (lf 981897982156300426) (lf 13577380161132188991568) (lf 229392))) (node (node (node (lf 13422895238) (lf 16912769148) (lf 13422895238) (lf 13422895238)) (lf 133602945179827) (lf 1761367) (lf 1056889)) (node (node (lf 46731190542357) (lf 126458199326806) (lf 46731190542357) (lf 46731190542357)) (lf 1531963) (lf 139103053766869) (lf 3359035)) (node (lf 1417379) (lf 56630687883271) (lf 1049465172316979368) (lf 3391851)) (node (lf 129205167055019) (lf 15906513101) (lf 134156727894226) (lf 16643981328))) (node (node (node (lf 13624369291) (lf 12214362166) (lf 13624369291) (lf 13624369291)) (lf 7852204085) (lf 118761685926086) (lf 3383707)) (node (node (lf 14429905047) (lf 15704342629) (lf 14429905047) (lf 14429905047)) (lf 846779546229620890) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 56628540137479) (lf 1035945575865442438) (lf 15772246187) (lf 3359091)) (node (lf 12684992683) (lf 113813078204559) (lf 112434676557187076642734132) (lf 917528)))) (node (node (node (node (lf 1204359) (lf 16912449564) (lf 1204359) (lf 1204359)) (lf 3288719405) (lf 63228026183699) (lf 136905641107641)) (node (node (lf 11745222791) (lf 12483166266) (lf 11745222791) (lf 11745222791)) (lf 101717107957911) (lf 1794139) (lf 3162407)) (node (node (lf 12550627475) (lf 16643981424) (lf 12550627475) (lf 12550627475)) (lf 4094107697) (lf 1612345848116297798) (lf 3424599)) (node (lf 7046832169) (lf 58829174300683) (lf 1067481769849749676) (lf 3416479))) (node (node (node (lf 10134610055) (lf 1876131) (lf 10134610055) (lf 10134610055)) (lf 63225610018867) (lf 6241820755) (lf 139104597410012)) (node (node (lf 5570256915) (lf 119860592590926) (lf 5570256915) (lf 5570256915)) (lf 66524279136281) (lf 120960977551514) (lf 3162419)) (node (lf 10335993998) (lf 1876169) (lf 66527500754985) (lf 3359079)) (node (lf 58827831877675) (lf 1679437) (lf 1990771) (lf 12214255632))) (node (node (node (lf 2885804043) (lf 113261375242286) (lf 2885804043) (lf 2885804043)) (lf 102816619585683) (lf 52232641470535) (lf 3195139)) (node (node (lf 30238247673875) (lf 136353804124246) (lf 30238247673875) (lf 30238247673875)) (lf 32439015923739) (lf 1135028616763703500) (lf 3506491)) (node (lf 1876137) (lf 127007486189767) (lf 59930564976683) (lf 3539307)) (node (lf 8633913990596238000266) (lf 1695823) (lf 2007157) (lf 1335320))) (node (node (node (lf 24740957921293) (lf 12214640694) (lf 24740957921293) (lf 24740957921293)) (lf 12416622771) (lf 1777753) (lf 3375377)) (node (node (lf 31337759301641) (lf 16241279077) (lf 31337759301641) (lf 31337759301641)) (lf 4094124077) (lf 1053968771944571042) (lf 3211591)) (node (lf 100617059377319) (lf 5973352521) (lf 68727060930667) (lf 3506547)) (node (lf 15906349229) (lf 1712209) (lf 139104664576213) (lf 286748)))) (node (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (lf 7583703087) (lf 118211795902611) (lf 136905573990584)) (node (node (lf 9346855575561) (lf 13825065027) (lf 9346855575561) (lf 9346855575561)) (lf 101167352135830) (lf 12765570287955625001034) (lf 3457321)) (node (node (lf 14698373275) (lf 138555109113976) (lf 14698373275) (lf 14698373275)) (lf 175930450870320) (lf 15638257891) (lf 3359067)) (node (lf 12416524455) (lf 120410416455883) (lf 1892559) (lf 3359103))) (node (node (node (lf 13355901063) (lf 15704809578) (lf 13355901063) (lf 13355901063)) (lf 63225878470707) (lf 102762974726248130400632852) (lf 1139544861982818492)) (node (node (lf 14161207443) (lf 128656685744206) (lf 14161207443) (lf 14161207443)) (lf 8120639529) (lf 51133398294557) (lf 3391797)) (node (lf 811043) (lf 125358554317000) (lf 108807456308923179341512744) (lf 3506535)) (node (lf 58827831861259) (lf 6241787981) (lf 1666395641519816786) (lf 14362001424))) (node (node (node (lf 5033517067) (lf 15369355310) (lf 5033517067) (lf 5033517067)) (lf 6863008549520194945170) (lf 12617996333166656897046) (lf 3293443)) (node (node (lf 47832447000599) (lf 126458467762266) (lf 47832447000599) (lf 47832447000599)) (lf 1414162721943142426) (lf 1576312102422495310) (lf 3408193)) (node (lf 1026919682631073954) (lf 127007083520135) (lf 1630362445917274154) (lf 3342701)) (node (lf 4094009387) (lf 12322848423588720623686) (lf 68727329415253) (lf 548888))) (node (node (node (lf 1171471) (lf 12214730806) (lf 1171471) (lf 1171471)) (lf 16443187381) (lf 48934106505241) (lf 3424537)) (node (node (lf 10330428896601853558792) (lf 16912449637) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 68723570860061) (lf 827491) (lf 3342667)) (node (lf 100617059360903) (lf 14564270279) (lf 59930564993069) (lf 3342709)) (node (lf 25841409253391) (lf 62127843434513) (lf 9150688575524852891828) (lf 12482723868)))) (node (node (node (node (lf 2617368583) (lf 1335363) (lf 2617368583) (lf 2617368583)) (lf 3288670225) (lf 120410953375891) (lf 68727329366077)) (node (node (lf 10035389090457605750796) (lf 1876035) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1515577) (lf 12765570287405265141786) (lf 3309867)) (node (lf 51129237069845) (lf 614467) (lf 15504007335) (lf 3490139)) (node (lf 11879653513) (lf 129207314800843) (lf 62129722695761) (lf 3473791))) (node (node (node (lf 22541666230281) (lf 16241680498) (lf 22541666230281) (lf 22541666230281)) (lf 92487031301390908245950482) (lf 14832836821) (lf 8658067577)) (node (node (lf 7748434236364146507923) (lf 138552290541646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717040857256) (lf 68725718491165) (lf 3424567)) (node (lf 1859747) (lf 56630687899719) (lf 136904835915945) (lf 3228009)) (node (lf 102816082665643) (lf 14027432139) (lf 134706483716307) (lf 15435874320))) (node (node (node (lf 10403045515) (lf 133052584837166) (lf 10403045515) (lf 10403045515)) (lf 4094074931) (lf 119311441748167) (lf 3449251)) (node (node (lf 14429642899) (lf 136354072559706) (lf 14429642899) (lf 14429642899)) (lf 102816351084699) (lf 1777873) (lf 3522881)) (node (lf 56628540153895) (lf 1035945575865450695) (lf 15906726059) (lf 3441009)) (node (lf 7315365933) (lf 12322848423038629232654) (lf 66528305913909) (lf 827416))) (node (node (node (lf 43431850270727) (lf 12482797626) (lf 43431850270727) (lf 43431850270727)) (lf 31339772796967) (lf 14564384981) (lf 3391773)) (node (node (lf 1269787) (lf 133056342933606) (lf 1269787) (lf 1269787)) (lf 8389107757) (lf 1876195) (lf 3457359)) (node (lf 8486285992611741450374) (lf 14027399305) (lf 110016382146554406048989228) (lf 3424633)) (node (lf 1360112928808026126) (lf 14027448521) (lf 66528306077785) (lf 14630469660))))) (node (node (node (node (node (lf 548883) (lf 917532) (lf 548883) (lf 548883)) (lf 11745419407) (lf 63228026216531) (lf 13872528070710125068344)) (node (node (lf 9961593089371192508422) (lf 15369453626) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1396146674501730326) (lf 16711885013) (lf 3260709)) (node (node (lf 50031738724379) (lf 136355146301546) (lf 50031738724379) (lf 50031738724379)) (lf 138551150198964) (lf 57731273482279) (lf 3391829)) (node (lf 2751782921) (lf 58829979623499) (lf 139104127393965) (lf 3219847))) (node (node (node (lf 10134560903) (lf 14630469667) (lf 10134560903) (lf 10134560903)) (lf 11879678120) (lf 1089988771796639890) (lf 139104664527069)) (node (node (lf 3422740499) (lf 16643981379) (lf 3422740499) (lf 3422740499)) (lf 3825655833) (lf 120960977617098) (lf 3457327)) (node (lf 1269911) (lf 11953940565911115726914) (lf 66528037642343) (lf 3162467)) (node (lf 1400875) (lf 1053955576194228362) (lf 13577380161132188991536) (lf 286736))) (node (node (node (lf 13423149193) (lf 100067235512366) (lf 13423149193) (lf 13423149193)) (lf 102816485367955) (lf 52232775721043) (lf 1056881)) (node (node (lf 46732801155093) (lf 128657222615126) (lf 46732801155093) (lf 46732801155093)) (lf 33539064487979) (lf 139103053766861) (lf 3391803)) (node (lf 1482915) (lf 98530627489893313900199942) (lf 1117020815994978472) (lf 3441003)) (node (lf 129205167022219) (lf 15906611405) (lf 134156727894194) (lf 16912449552))) (node (node (node (lf 13624500363) (lf 113261912113206) (lf 13624500363) (lf 13624500363)) (lf 7852236853) (lf 118761685926038) (lf 3227913)) (node (node (lf 118209782145159) (lf 15705350250) (lf 118209782145159) (lf 118209782145159)) (lf 102816283967642) (lf 106994141352965631956762658) (lf 3293509)) (node (lf 88858040197222780681601030) (lf 1646665) (lf 129207851638955) (lf 3391859)) (node (lf 15906218155) (lf 13893197967) (lf 139104933028083) (lf 16241279000)))) (node (node (node (node (lf 1335431) (lf 11677319203) (lf 1335431) (lf 1335431)) (lf 3288719401) (lf 102157552558725185994768402) (lf 136904835801273)) (node (node (lf 13892706439) (lf 133053390143546) (lf 13892706439) (lf 13892706439)) (lf 101717107859607) (lf 52233044189259) (lf 3211559)) (node (node (lf 14698111123) (lf 16912449648) (lf 14698111123) (lf 14698111123)) (lf 175925887434800) (lf 1612345848116297766) (lf 3473751)) (node (lf 7046897705) (lf 58829979607051) (lf 1925351) (lf 3441021))) (node (node (node (lf 11208351879) (lf 15435874339) (lf 11208351879) (lf 11208351879)) (lf 32439150206995) (lf 7852433491) (lf 139104597409980)) (node (node (lf 5570453523) (lf 13825253454) (lf 5570453523) (lf 5570453523)) (lf 3825639449) (lf 120410617757850) (lf 3195187)) (node (lf 319523) (lf 1745101) (lf 57731273269289) (lf 3408231)) (node (lf 32438747488267) (lf 5436448843) (lf 64329148555347) (lf 12482723856))) (node (node (node (lf 5033287691) (lf 117659421818926) (lf 5033287691) (lf 5033287691)) (lf 133603213631667) (lf 52232641470487) (lf 3227907)) (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 1414163272303001642) (lf 6376087639) (lf 3522875)) (node (lf 1482925) (lf 113812943986823) (lf 58830516477995) (lf 3178861)) (node (lf 8633913991695749628042) (lf 43435743043599) (lf 68727597867123) (lf 11677319192))) (node (node (node (lf 42333143965709) (lf 15369420854) (lf 42333143965709) (lf 42333143965709)) (lf 12685058227) (lf 66526426882133) (lf 3457297)) (node (node (lf 48929945346057) (lf 16242221170) (lf 48929945346057) (lf 48929945346057)) (lf 4094124061) (lf 1089997568963535010) (lf 3342663)) (node (lf 96218610196615) (lf 7047094345) (lf 62129722712141) (lf 3539315)) (node (lf 8707709976289488486540) (lf 62127843434573) (lf 139104664576181) (lf 1335324)))) (node (node (node (node (lf 89070240874630) (lf 12482723875) (lf 89070240874630) (lf 89070240874630)) (lf 62125695688721) (lf 133605361361107) (lf 136904768684216)) (node (node (lf 44531361898509) (lf 14362001475) (lf 44531361898509) (lf 44531361898509)) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3162411)) (node (lf 120409073868947) (lf 175930450837552) (lf 128108608643271) (lf 3391835)) (node (lf 11342766217) (lf 113813212455051) (lf 1892527) (lf 3383707))) (node (node (node (lf 13356032135) (lf 917539) (lf 13356032135) (lf 13356032135)) (lf 63225610002451) (lf 14564368595) (lf 1139544861982818492)) (node (node (lf 12013756563) (lf 13825343566) (lf 12013756563) (lf 12013756563)) (lf 8120639513) (lf 51133398229021) (lf 3424565)) (node (lf 1368227) (lf 1630279) (lf 108807751456828358694338600) (lf 3539303)) (node (lf 90067113590792198824411146) (lf 7315529805) (lf 1666395641519816754) (lf 14630469648))) (node (node (node (lf 9597722763) (lf 126455514972206) (lf 9597722763) (lf 9597722763)) (lf 8929043885775664726162) (lf 12617969311018801217558) (lf 3326211)) (node (node (lf 47832446984211) (lf 128657491050586) (lf 47832446984211) (lf 47832446984211)) (lf 103916399648939) (lf 14832836817) (lf 3440961)) (node (lf 1368103) (lf 127008023109831) (lf 1630361895557480490) (lf 3285391)) (node (lf 7315234859) (lf 12322785372643846045710) (lf 68727329415221) (lf 13825064984))) (node (node (node (lf 25839664226315) (lf 133053121708086) (lf 25839664226315) (lf 25839664226315)) (lf 12685058197) (lf 66526426882073) (lf 3490073)) (node (node (lf 10330573028832560988180) (lf 16913309820) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 4094074909) (lf 860261) (lf 3359055)) (node (lf 127005875364007) (lf 15638012103) (lf 68727060930637) (lf 3252619)) (node (lf 1360113478899417126) (lf 62127843418129) (lf 9298262528114529304756) (lf 548892)))) (node (node (node (node (lf 4764852231) (lf 13825064995) (lf 4764852231) (lf 4764852231)) (lf 7583703081) (lf 133605092909203) (lf 14020102025498824900700)) (node (node (lf 10035389090457605750792) (lf 15435874371) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3825655861) (lf 121510733439179) (lf 3391789)) (node (lf 10478020865789331144716) (lf 680003) (lf 127008828350631) (lf 3539291)) (node (lf 15637815465) (lf 120410416439435) (lf 62129722695729) (lf 3506559))) (node (node (node (lf 40133852274697) (lf 16643981347) (lf 40133852274697) (lf 40133852274697)) (lf 92487031319405306755432466) (lf 16443449557) (lf 8658067569)) (node (node (lf 15944596496403) (lf 119861129461846) (lf 15944596496403) (lf 15944596496403)) (lf 136351858475188) (lf 14832853205) (lf 3473719)) (node (lf 434217) (lf 56630687948871) (lf 136904835670185) (lf 3309929)) (node (lf 102815948431499) (lf 14832738507) (lf 134706483716275) (lf 15704342544))) (node (node (node (lf 11476787339) (lf 136351119769646) (lf 11476787339) (lf 11476787339)) (lf 3557187605) (lf 119311441748119) (lf 3482023)) (node (node (lf 118209782145171) (lf 138553095848026) (lf 118209782145171) (lf 118209782145171)) (lf 103366643826858) (lf 14765719760) (lf 3547567)) (node (lf 30239724199943) (lf 963883583378350214) (lf 130307900334251) (lf 3457393)) (node (lf 7315234829) (lf 114912858300615) (lf 68727329169461) (lf 1875992))) (node (node (node (lf 43433863553039) (lf 113262180548666) (lf 43433863553039) (lf 43433863553039)) (lf 31339772698647) (lf 136903762043093) (lf 3522845)) (node (node (lf 32437539397651) (lf 136354877866086) (lf 32437539397651) (lf 32437539397651)) (lf 8389107741) (lf 1908965) (lf 3490127)) (node (lf 8486322021408760414342) (lf 15638143177) (lf 110016824868412175078228012) (lf 3449251)) (node (lf 11879702695) (lf 114912791199944) (lf 66528306077753) (lf 827420))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eaa48bc41b08c9 0x143248cc221042a 0x143a48dc31b0642 0x1f1248ec12f026a) (w 0x24642d5491f8442 0x248e3cb872c9243 0x1e5c36949258da6 0x24a605882e0924f)) (q (w 0x1df236ec6630db9 0x24b636b892b8efe 0x24be3be877f0eb9 0x1a82498c221062d) (w 0x149c30149338f2e 0x24de0718468926b 0x198449cc79f0c75 0x19943ca863a9277))) (q (q (w 0x1de249fc779127b 0x248c3bc49418f2e 0x25163cb86c49287 0x50437387230d11) (w 0x24fc3034947864e 0x252e32f87329293 0x43400b494d8a26 0x25460ca8294929f)) (q (w 0x1a824a9c93f1269 0x250435c46a1924e 0x25561ce84a69283 0x129a4abc29d0529) (w 0x1e5c3ac49598836 0x16ac4aec79512b7 0xa6a4afc5270c76 0x147e12885cb0a3e)))) (q (q (q (w 0x25861cf81130959 0x15fc34287770ea1 0x1c94338457f8282 0x258e0b081f68ce3) (w 0x259607e81a705c5 0xb7a4b3c9330eb1 0x85418b4969849e 0x18ec33187a092d7)) (q (w 0x25be177880692db 0x24824b8c1570535 0x6c40fc49738a4e 0x4ec129801692eb) (w 0x22fc1ab88d492ef 0x1a043c286ac92f3 0x4b2356c141047a 0xaa4141497b81ca))) (q (q (w 0x25fe178831092fb 0x169a4c0c2750bf1 0x11a2108c2110a66 0x1cb24c1c37306f2) (w 0x24bc2d3498592b6 0x15b429389878c12 0x148423449898c7a 0x262e13682548a43)) (q (w 0x26360f281e70c5d 0x17224c7c9450da5 0x209400b49918bce 0x26563b086fc9327) (w 0x1aa437fc7250dfd 0x266632e86bc932f 0x266e3c5878d0da9 0x1e5c38a499d862a))))) (q (q (q (q (w 0x198633086cc933f 0x1c724d0c78d0d8d 0x20a400b46618cc2 0x237c26788ce9053) (w 0x269642280169347 0xcd240cc819002d 0x18ea4d3c4c107fa 0x25b436149a98f36)) (q (w 0x132c264833492db 0x131c1ca84ac9357 0x134426988be935b 0x20a404588ac935f) (w 0x26ce32f86a69363 0x18ba4dac6d903f6 0x54c2808503060a 0xfec19a49b782a2))) (q (q (w 0x21a4267886a9373 0x230c26788d29377 0x20b64168016937b 0x26fe0878113002d) (w 0x181a4e0c7970d71 0x270436949c3925a 0xb424e3c287138b 0x140c31649c98452)) (q (w 0x1dfc38649cb8a02 0x273e3cb8708939b 0x5a4e8c6630e25 0x1d843ce4815902a) (w 0x1a9e31d86a713a7 0x198c35549d583f6 0x275e4e686fa8d57 0x276643482a91199)))) (q (q (q (w 0x1e2a4edc4c70669 0x6640aa49dd8f1a 0x1c26493870893bf 0x1a1c11f86530d61) (w 0x230c41281548ca7 0x27863708326904b 0x278e28085030c5d 0x211647b884502a9)) (q (w 0x19660a086590d15 0x277a345c5e70c29 0x185430b85030bd6 0x140c2e349df826e) (w 0xb8403182de93cb 0x27a602f82e693cf 0x119a4f5c1150259 0x4ec14d49ed883a))) (q (q (w 0x43441449ef826e 0x4b24f8c1150222 0x27d608889f38112 0x4b24a7c111129d) (w 0x268435d49f78122 0x27ee2f385c693f3 0x1bda4fec9b50629 0x1e3438b49ff8f2e)) (q (w 0x1842501c70b1403 0x274422c4a058bce 0xe7c25349d18d86 0x23f420388d4940f) (w 0xbc4177880c9413 0xc5449387949417 0x283e17f8a0d8c76 0x284644482ef1005)))))) (q (q (q (q (q (w 0x284e40482ef111d 0x28563f882ff10c1 0x285e40282ff1211 0x16aa50cc5270a21) (w 0x204400b4985930a 0x27be4f780169437 0x1712410c821002d 0x119a50ec4fd0a06)) (q (w 0x4dc0be4a1f882a 0x288e392879e9443 0x289627f85030c25 0x1d7a513c24d0529) (w 0x1e5c3a14a298cbe 0xb4a515c7790e87 0xb4a516c6650d8a 0xafa517c2f50362))) (q (q (w 0xc5a15fc2c10296 0x26d418b42c18426 0x1da2518c6390426 0x1b263648a338efe) (w 0xe9a51ac7970ec9 0x28de25584af077e 0x188c51cc99b0625 0x28f60b08a309477)) (q (w 0x154451fc7430f11 0x290e51a87589483 0x29160d3822905bd 0x1e3a523c7790c11) (w 0x1e3e3be86230cba 0x2926136827305c1 0x187c525c9dd0ef5 0x263c1684a4d8c0a)))) (q (q (q (w 0x1922528c313149f 0x243408a538f0a 0x6ac0d98a558282 0x17462e8860694af) (w 0x1de252cc78d0ecd 0x112c1424a5b946a 0x196c3bc86bb0c0e 0x18e43b287670cca)) (q (w 0xa144a086068d77 0x1aec2dc844f088e 0x1e3439746bb8c72 0xaa448347678ece) (w 0x7e435083149283 0x18e410982f114bb 0x192c324800894bf 0x192e4ee875a8c93))) (q (q (w 0x1a8a530c5cf0b71 0x29963638a638f1a 0x299e15382a90fd1 0xc4c534c98f05a5) (w 0x217a535c63905e2 0x211a536c8910362 0x4542554a6f8552 0x29ce0b0828694e3)) (q (w 0x188a331c6630d9d 0x32c0964a758b9e 0x29e60b0851294ef 0x13be09e84fd09dd) (w 0x1afa53dc9450f11 0x15ac3104a7d8cbe 0x8d42e786ba94ff 0x2a0e15483169503))))) (q (q (q (q (w 0x1822523c527148d 0x256c37b4a858a4e 0x256e32f86d88def 0x2942543c5cd0c59) (w 0x1d7a528c63905de 0x256e18b875f92b6 0x1734544c2e90c61 0x2a364fc82829517)) (q (w 0x276a547c23514a1 0x2a4625389db898a 0xa12549c43f0be9 0x2a5e1898a95938a) (w 0x16d4543c56b150d 0x2a6e25082e29533 0x1d2254ec1170955 0x9e43164a9f8ec2))) (q (q (w 0x29f43994aa18c66 0x18b413c85f494fb 0x8d41684aa38c66 0x2a9e2b5862c954b) (w 0x18ba554c78d0e89 0x10ec2134aab8b9a 0x2abe2b58632955b 0x15443b4877f0e8d)) (q (w 0x198c16747698b6a 0x259e4b381f89563 0x1c0a3a2ca630e89 0x298e37087038f0a) (w 0x22f2559c5250a19 0x12fc4d34ab58b9e 0x23c0488a1a934f 0x2ae626d84ac956f)))) (q (q (q (w 0x1f02498c6391261 0x182255dc85b0426 0x85455d4abd88ee 0x246455d4abf83e2) (w 0x2b0631c8a849577 0x1d62561c56d0c49 0xc2c1704ac5939e 0x23c019812c958f)) (q (w 0xd2c23e83349593 0xd82565c46b08ce 0x11ac2338acd86ea 0x12041a58468959f) (w 0x2b4e20d84ae95a3 0x1cc256ac56d0b51 0x25445104ad78efe 0x2b6626084ac92a3))) (q (q (w 0x129a56dc4c10669 0xdc2354add8982 0x10f419a4adf8066 0xbc01b83ea95c3) (w 0x2b9601b846895c7 0x12aa573c37508cd 0x43c0964ae9877e 0x89e0a7822695d7)) (q (w 0x7dc287854b0b4d 0x11f424083348a97 0x2bbe1ac846a95db 0x11a41de83730669) (w 0x122419a4af189be 0x2bd60a482c295e7 0x16e257bcaed08d1 0x296e2e7860714b6))))))) (q (q (q (q (q (q (w 0x1d9633287650b69 0x2be62b4858f09dd 0x17da57dc4390669 0x2bf6308861704ea) (w 0x169c0fb85070aa5 0x197c3ac86a30e92 0x1b1c36586650cb6 0xbd42b682d30d8a)) (q (w 0xc1232dc1b10c72 0x12fc56d46c584de 0x2bfe23b86068d97 0x5241114b018b9e) (w 0xf7c2324223844a 0xf7e54c8550844b 0x29f62888a7d050d 0x2a6629285cd0c21))) (q (q (w 0x2c0e14e85250c2d 0x1d6435287330a95 0x1afc332865d0cbe 0x149c14386b90d7a) (w 0x152e0b08639055a 0x151232ec26d0579 0x197e30886150346 0x1af631c8a410c49)) (q (w 0x169a520ca9f0aa9 0xff44dc4b058a0e 0x20a426789929373 0x2c264a8829a960f) (w 0x234a3e6c7cd002d 0x1892585c8b109a2 0x1b82586c6650f12 0x1b86193800914a6)))) (q (q (q (w 0x31405f803f0076 0x13b2529c0f701f2 0x2952587c5970b26 0x143a588c22b0466) (w 0x26162938161130a 0x2c4e31482790bf1 0x2c5645d84d111b9 0x5a4c2c6391309)) (q (w 0x134441041438286 0x140c57e4b179052 0x13444334b198c22 0x13443ed4b1b90d6) (w 0x13842e34b1d8fae 0x2c86127829a963f 0x26bc45684cf1155 0x10fc2c6862c9647))) (q (q (w 0x134c4584b25866a 0x134c4c94b279186 0x93c1734b299042 0x2cb617486329657) (w 0x231a597c43f0c59 0x1eca598c8b509a6 0x213a599c7b509a6 0x22da59ac84d09a6)) (q (w 0x220a59bc8c909a6 0x1fea59cc881099e 0x217259dc8bf020e 0xa1c11a88fd02c2) (w 0x1b4c33286b9050a 0x2352332c639062e 0x214235cc8c5099e 0x1f6a59ec84f099e))))) (q (q (q (q (w 0x48a59fc7d9099e 0x155404b848f0926 0x1f3a5a0c6390b52 0x1f825a1c847054e) (w 0xa245a182a702c2 0x12e43124b43850a 0x18425a2c6390ada 0x133c46c4b478a7e)) (q (w 0x9e41854b499192 0x13f42764b4b8c52 0x2d3605a80e889db 0xd7a5a7c4af15a6) (w 0x106c233435f86ea 0x2d4e1cc84ac96a3 0x110c2e24b55898e 0x2d6620b84ab16af))) (q (q (w 0xbbc527ca4f0629 0x20444a788490fe2 0x130c318494f81fa 0x14fc242861096b7) (w 0x18440d1861496bb 0x2b9e573846a96bf 0x271614289c5062d 0x12ba329c6530281)) (q (w 0x93c2e54ae995d2 0x2d8e2e7894896c3 0x12545b2ca010f31 0xe2c3704b678c76) (w 0x120c2334385870a 0x129c03283a696d3 0xbfc1894b6b8956 0x17042fa4b6d8c82)))) (q (q (q (w 0x270c1894b6f84e2 0x45417049c38c8a 0x2dce323863a96e3 0xb362ab82cd0b75) (w 0x2c3624a8b0d0e29 0x15422b3c56705cd 0x100c3704b758ada 0x121c5794b778812)) (q (w 0x1d243b0871a95e7 0xb7a3a4c557092a 0xe925bcc27104f2 0x11aa5bdc3350822) (w 0x1e6431d4b7d86ae 0x16d4392876c96ff 0x24ec38e4b818e3a 0x2e0e15b86089277))) (q (q (w 0x93c2e34b858f9e 0x2e2611485c8970f 0x18ea4b6c96d0509 0x1bf43b08b8b8f3a) (w 0x2e3e1708848971b 0x2caa5c8c64310b5 0x288c3884b93838e 0x1e345bf4a238c76)) (q (w 0x187c3c5c78b172b 0x1ba63748326972f 0x1cca5ccc0e508cd 0x274e286863b13a6) (w 0x18225cdc85b0a4e 0x216c293850d1286 0x22c0964b9d90ae 0x2e864cd8624973f)))))) (q (q (q (q (q (w 0x137a5d1c7250e21 0x12e43f84ba587fe 0x10fc2218ba4974f 0x15642e24ba9865e) (w 0x2eb62c88ba91757 0x1e825d7c3ed07a9 0x2ec631d82d50cc6 0x16924dfc811137d)) (q (w 0x216c2938935125e 0x1b7c3614bb390ae 0x2ed617a87f08d87 0x2ede232803508cd) (w 0x2ea25dcc33f1099 0xbd41684ba98b22 0x2ef623b87ce9777 0x2efe5db836108c9))) (q (q (w 0x137a5e0c4830cbd 0x2e9c30f4bc38906 0x18ec3ca87970f12 0x1344430863f0b9a) (w 0x1644426885b1756 0x2eb442a83350b06 0xcc5104bab8ad6 0x21425e2c293052a)) (q (w 0xf1c1e08bab094e 0x2eae42a8bad066a 0x2eb61e383c509bd 0x2f1e2098483066a) (w 0x1c943cf863f0c75 0x213c388c4530e22 0x11b4388479f8802 0xf1c1e2886109be)))) (q (q (q (w 0x2cd442784010b06 0x10ec32f47118b22 0x1c425e4c33515e6 0x1c4642785911772) (w 0xcfc5dcca2308a5 0x216c3888bc89797 0x215c42a8bab178e 0x1dfc3cd8b728e23)) (q (w 0x211c15686090efa 0x1e5c3bc8b828efb 0x13445b9c63b0f2a 0x149c20d88510f9e) (w 0x2134245846d10be 0x2e445d5859109be 0xf141e3832f10be 0x25764ae863a9707))) (q (q (w 0x2f1e3ac89190b4d 0x215c3888b8310b5 0x2e0e2c88ba48e23 0x1c4419a84370872) (w 0x1432388cbab10aa 0x2d414a4bab8a4e 0x17ac12285c6979b 0x1b963728326979f)) (q (w 0xb4c363cb950d8d 0x1c462c78710972b 0x2efa5e8c5e70c59 0x2f425e9c4830b22) (w 0x215431f88611356 0x2f5e50a862297ab 0x2b725ecc3f50f55 0x2f6e4288add8732))))) (q (q (q (q (w 0x2f7643084cb17a1 0x24825efc1990a89 0x100c00d83850a52 0x1d6422984590812) (w 0x1dfc38687950f2e 0x1bf41ed83d50f36 0x102619f879d0ec2 0x197c37ec5cd0c45)) (q (w 0x2f64204846d142a 0x2154429880f1096 0x1e543cb87890c32 0x216c5ea88570c76) (w 0x1722204cba70e22 0x1022386c5eb048a 0x213c2c8884d166a 0x215419a8bdb17a6))) (q (q (w 0x1c4442a833517ba 0x1e76270850c8813 0x1f3a373c6e7064d 0x13842e24bd3856e) (w 0x1cc449a850d0b9a 0x1e6c3cb877f0ef2 0x1cc629386430f2a 0x17142e582710bf1)) (q (w 0x190c15b8b9c8f37 0x1e6c270885b10be 0x1df25cec8550c32 0x2e7419b846b01ca) (w 0x217c293864309a2 0x1f3c5ed885710b6 0x16444268bbf08da 0x1df62048855066a)))) (q (q (q (w 0x1644426833f13a5 0x217c2938643099e 0x1e6c270885710b6 0x213c42a84090c32) (w 0x215419a8bdb0efa 0x11b449f86028efb 0x16444268bbf09a2 0x1c444d5862d0b9a)) (q (w 0x217c293864310aa 0x218442b885b0812 0xe6454849d38efa 0x1cc6398863a9523) (w 0x25ca5cec85f0c86 0x2ef45ce4bd992ba 0x213419f884f10be 0x274c4278b3d0b22))) (q (q (w 0x1df44308a9110a2 0x102442a833510ae 0x29bc189440990b6 0x144c0c485388efb) (w 0x120c5df49d38a1a 0x298e53183269523 0x197a38ec7250e39 0x17a4197885515e6)) (q (w 0x4642574b9d8812 0x1c56493871497b7 0x249e42b895310b5 0x2f7642d8bd910ad) (w 0x137c5f0c32f07fd 0x2ea65d4840897c7 0x1cc25f2c47d0811 0x1644426885b067e)))))))) (q (q (q (q (q (q (q (w 0x2f94427846d10ae 0x2e6a398cb9d10be 0x2e6e42b884f067e 0x13243164be590be) (w 0x17142708be497cf 0x16445df8591109a 0x1cc63988ba9173a 0x2efa363c6c705a1)) (q (w 0x164459a8ba988fa 0x216a398c4090e62 0x25525f2c8571756 0x2f9a5f4cb3d097e) (w 0x2fae31e88610bda 0x1cc23bec24f0ef9 0x10245ce885f17d6 0x2d9424b44098e22))) (q (q (w 0x2d9608387318c76 0xf525cec9ab0c59 0x163c2044beb867e 0x2fb61ab84648813) (w 0x10dc5f7c4391749 0x2fc62048591065e 0x213442884d11735 0x3f43984b9b8b22)) (q (w 0x2fce426885109a2 0x2fcc1738b651091 0x213442884d10fe2 0x13042c884b10802) (w 0x218431f8bf1066a 0x215438885bd173a 0x10242e1856310b6 0x137c1f68bd897e7)))) (q (q (q (w 0x2fd6268863f17b3 0xa741568295108d 0x1e543cb87790c12 0x11b422f87cf0c76) (w 0x21442688b9b17ea 0x170c2708591109a 0x16f45ce88610c7e 0x216c29387110812)) (q (w 0x2e6e5f9885510ae 0x137c4b9c3ed12e5 0x1d64387845308da 0x1cb439987970ec2) (w 0x213c59a833f17ca 0x10045f98b9b0836 0x13842c8884d10ae 0x16f45ce88610c7e))) (q (q (w 0x216c42a87110812 0x2cd43cf885a8e5b 0x11b4427833f0b22 0x1cb442f865f1782) (w 0x21542de8b9d10c2 0x213442b84090e22 0x6540be472d8b22 0x4b20bec2950536)) (q (w 0x1e7e05c87338126 0x10940068011016a 0x2e6e2c8840917e2 0x1df25f8c2b71385) (w 0x125c0838849142a 0x1e5c3c686d30e2e 0x12c431d87950f32 0x217c38bc4cb0fe2))))) (q (q (q (q (w 0xcd420085c11782 0x1df642888550826 0x1e543cb878917ad 0xdc0be479990c2) (w 0x18ea0bec4690536 0xcd426584b10f32 0x171c2e688550826 0x21442688b9b0efa)) (q (w 0x1cb42048591109a 0x1e66493885e8efb 0x2f62493c46d0906 0x2dcc3e74bd989a2) (w 0x217c2938bd908da 0x216c42b85c11782 0x2dce42a885109a2 0xf6a5f9c0370535))) (q (q (w 0xa9c18b4bf5866e 0x211c48c87cf17ef 0x1b4c408817d17f3 0x2fe20bec7950f2e) (w 0x1e5c369817d01ca 0x134442d863b0f2a 0x249c2c8884d10a2 0x1df45b985c70b9a)) (q (w 0x102442884d11736 0x5f63968591109a 0x8a416e8bb11091 0xa4a3bec0fd034e) (w 0x21223cac2950066 0x1b3c08a8a1505a6 0x1e8442f86df0bce 0xfb407e863b17ba)))) (q (q (q (w 0x1b3e0d384c109be 0x171c367846d1771 0x13042b484ad0efa 0x2cd419a833f0732) (w 0x5f420d8417109e 0x1024200871110aa 0x1cb42c8884d10ae 0x2f54321885e82fb)) (q (w 0x5f6388885b02fa 0x962276c13d09d9 0x4dc0bd42598276 0x17d628185f482f7) (w 0x13c22fbc5030bed 0x4ec12b44f1827a 0x72609c81c884af 0x72a0e6c1390399))) (q (q (w 0x4dc0bf41cb8272 0x95609d825482ff 0x17e2367c5031301 0x4e40e745f98a06) (w 0x1636280858c839f 0x15022a1c4ff0a85 0x13fc2a2454189fe 0x151e27f85468a8b)) (q (w 0x162a2c4c5010b11 0x4ec4c5458b8a02 0x1cb60458ab68e23 0x2c3a3bec5031525) (w 0x140c5b74797827a 0x249e2218b129023 0x24d20dcc1310371 0x13dc29a49358c86)))))) (q (q (q (q (q (w 0x178e27d85e28a6b 0xe4a1a4c31b0691 0xc741c84393863a 0x6ee09881ba8723) (w 0x14e229bc4f70a6d 0x13ec2f2453989ee 0x178627d85e08bcb 0x8f211fc133047d)) (q (w 0x4cc11d423d8266 0x59e09781668477 0x15f22c0c4f90b01 0xc7c207457d89f2) (w 0x6de09881b6881f 0x5a20b5c12f02d5 0xc6c1a34169825e 0x139e09a84e6868f))) (q (q (w 0x13a2272c13509c9 0x190c10844e9826a 0x1ab609986ac8423 0xe124c0c13114ad) (w 0xc7c5bb4385863a 0x283e3208a0e9317 0x2232ac6550011 0x193400446578cae)) (q (w 0x193e32780088c9b 0x502004c6510011 0x1a0c0a046518d02 0x1a0e34281408d03) (w 0x502342c6870281 0x1a540c941418d12 0x64e34981928d0f 0x9aa0f0c69f03c1)))) (q (q (q (w 0x1adc13546898d6a 0xc9e371832684d7 0x135221ac7070869 0x1e8431d44d58e42) (w 0x19f63c6867c8c77 0x1a220f0c78d03c1 0x1e3421a46898f1a 0x19d63bf8674886b)) (q (w 0x9aa0c9c77f0325 0x1d84337426b8efe 0x1a1e3b086868cdf 0x19ca33bc7250ced) (w 0x1b7c33c46738dbe 0x19fe36f867e8cf3 0x1baa349c7850e4d 0x1e1433446958f0a))) (q (q (w 0x1a363c2868c8cd3 0x1aba34bc7850d2d 0x1e1c34c469f8f0e 0x19363c3864c8d33) (w 0xc9a340c7870d01 0x1ddc33343278f0e 0x1abe3bb873c8ccf 0x1a0a327c7770c9d)) (q (w 0x1ddc37246838eee 0x263ab80088d6b 0x19aa342c7570d09 0x1c8c379466b8e46) (w 0x195639186548d6f 0x195a36fc7230dcd 0x4dc00b46578da2 0x51e0a38016826f))))) (q (q (q (q (w 0x5a09ec13d002d 0x4ec00b41398272 0x5160a280168277 0x5a368c81d002d) (w 0x20f400b46e39062 0x1b9e41c80168dcb 0x5a375c7ef002d 0x20d400b46f39082)) (q (w 0x5e3d480168e0f 0x552007c00f02a9 0x540aa40138026 0x55619084e6802b) (w 0x13a2272c32109c9 0x13d40aa44e78642 0x139627a84e482ab 0x13c2273c4f509cd))) (q (q (w 0x13f43cb44e989fa 0x1c8621d881089e3 0x25fa391c503124d 0x11bc36f47258c82) (w 0x1904430472788e6 0x1d5e1df84de8e7b 0x2e123b0c297108d 0x191442f477788da)) (q (w 0x5f62c7817c8eff 0x216c2b68bbd1765 0x1e1631e83ed10b2 0x213a3c3c38917d5) (w 0xf8c5df47858f0a 0x218442f878508ca 0x17b42f4844309be 0x13b42e285cd087e)))) (q (q (q (w 0x2e74430478582fa 0x149c2d2856b0ada 0x1e360be885910aa 0x28a442d8bc910be) (w 0x215419a843b1716 0x2f2442f479790ae 0x137c1f687971722 0x10e42098437167a)) (q (w 0x1e1642a83350f0a 0x2eea3cbca010df1 0x13b42e247a1820e 0xc3430247a982fa) (w 0x27743bc85a70c42 0x2e2c5bf893d1452 0xb4453d86208fdf 0x18f408a88491416))) (q (q (w 0x218442f885b0ada 0x8a42e685ed0bd2 0x2d642e585c501fa 0x215419a8785082e) (w 0x1e160be885909da 0x4ea408c02f0535 0x216a40ec013001e 0x137a3c6c3ed0f1a)) (q (w 0x2e2c514878d0e2e 0x2aec4a7812c8e2f 0x118c1ac884d0e5a 0x1cb426f83bf07d6) (w 0x1c5c268884d07f6 0x1c5e05d82290802 0x2db41898a8910c1 0x18ec36e8a6f0fe2))))))) (q (q (q (q (q (q (w 0x20c617783128f1b 0x93c42487f1056e 0x1e3631d86dd0f1a 0xadc42d898910c1) (w 0xfac1e08abb173a 0x1e34268884d0e5a 0x117426e84d90f9e 0x2ec212871708da)) (q (w 0x216427688550b8e 0x21443c2832f02fa 0x1c5e42f87a910ae 0x2dfc4d087a10fe1) (w 0x20d642a865e8f1b 0x115406a8b09108d 0x2d405d89391746 0x2cf421287cf001a))) (q (q (w 0x20d42368483109e 0xcbc38b87a90802 0x20d442f47178f0a 0x171a3d4c7171722) (w 0x120c41ac4250176 0x17145c8885f0f52 0x1e1419784ed0e2e 0x2f64426471782fa)) (q (w 0x1ea626f83fb10b6 0xcbc42a879b0996 0xdb44a3483990be 0x215c276883886db) (w 0x166a41cc17d0f0a 0xadc18b483d87f6 0x1e0c36e87cf1232 0x11b442b885b126a)))) (q (q (q (w 0x20e4420c85f0b9a 0x24d241cc8510e2e 0x32c5a149279496 0x211c49e8b3d08ce) (w 0x198c3d08849049e 0x21443c987890d86 0x172c11485e710c2 0x5f438b883909da)) (q (w 0x253c17f8622929f 0x21842e684b10fe2 0x253e38b88390bce 0x13444278b8d0f0d) (w 0xfb41fd884d177e 0x214442b894f09be 0x253e0be878510b2 0x5041c785730aa1))) (q (q (w 0x142c19e86df1316 0x100c0c282a102ca 0x11544b6828908b2 0x1b0c127884701aa) (w 0x18ec4248aa91746 0x1f3c3c68b7f1272 0x11b4241884f167a 0x214c2e58229129e)) (q (w 0x215c276880f1096 0x21644288785075a 0x20e42f3886102fa 0x2ed431142a18e2e) (w 0x18c0e5433d8962 0x17e417082df029e 0x2c22201c9ab0e46 0xc2a285c00d016a))))) (q (q (q (q (w 0x7940e5478d83ca 0x253e173883985c2 0x1b4a4bfc0110172 0x21542014a4b927a) (w 0x2f9419b83ea8807 0x153c426841f0e5a 0xb4c24d84d1167a 0x198c4cf8923127a)) (q (w 0x41c17a87930f12 0x21842018849067a 0xefc4d583c30fe2 0x214419788550962) (w 0x10042e6817d10b2 0x217c3d4885f0b82 0x1c5c150885110ae 0x1b7418a433d8f0a))) (q (q (w 0x285431187931576 0x16a2201c4b110c2 0x295e48c87a992ba 0x295a537c75f0b51) (w 0x216c426856d09a2 0x100c26f83ed07f6 0x1e1419e85e710c2 0x17340be885910a2)) (q (w 0x210438b433d8e2e 0x142c4234403867a 0x24e45d1845501aa 0x213c59e84250f9e) (w 0xcf423684030906 0xcbc15084010b82 0x1cf2150c7170f0a 0x1c5c150877f0bce)))) (q (q (q (w 0xba45f887ce8543 0x215442f879b0c66 0xb4219ec5c50b9a 0x268408a884905e2) (w 0x2f0c4308b3516fe 0x137c236833d0bce 0x8a41ca83c1077a 0x17142e584a701fa)) (q (w 0x130419784ed15d2 0x100e1cd84ac867b 0x122c26f4717822a 0x130441e84de8e7b) (w 0xfec5e5884c8eff 0x210639683ea907b 0xcdc19f884d072a 0x20f641e8a2308a6))) (q (q (w 0x8a406a829b108d 0x25144e782d108ae 0xbbc57183150da6 0xcdc1b187f11092) (w 0x3f408a81271576 0xe5439684ad07d6 0x1f3c41e8b3507f6 0x1084427877f08da)) (q (w 0x215c19e84010836 0x1e1415084c102fa 0xcf6323885a8543 0x1b0c14242a18542) (w 0x1e164eb83dc8eff 0x172a41ec43916ad 0x127252bc5c70876 0x8842d44a7b9406)))))) (q (q (q (q (q (w 0x24f4549c7591513 0x2ade42d87ab0ada 0x2a7c587cb7510b5 0x2d0e1c48b139716) (w 0x2d0c5abc5951099 0x216442884e110c2 0x2cf45f6884c9687 0x21445a18b6f89a2)) (q (w 0x12fc2648439107a 0x4240db4b43887a 0x2f9c587886096e7 0x2e2c54f85510ad6) (w 0x2f8a587c38909c2 0x2144587843f079a 0x2d0c42c83cd16d6 0x5f41508855066a))) (q (q (w 0x2c4e5898858961f 0x2c3e1508b0f16ad 0x137c43083ed156d 0x2c3c2e2843f0bda) (w 0x215419a8b4310b2 0x192255bc17d0542 0x1b7c4f0869d16e6 0xd0419c81d70772)) (q (w 0x155c24a849d009a 0x1c741ec83d50aa2 0x2e2c49c8995153e 0xe24407884b10a6) (w 0x2adc21b8ba4961f 0xa8442a83351686 0x7b42c64ab782fa 0x2dde5f38b738c62)))) (q (q (q (w 0x2ade1508595156d 0x12c32a81010fe1 0xf5424e87290682 0x265438e815507b2) (w 0x212c5c58939161e 0x2142587c389101e 0x2cd4268841316d6 0x2d0c55b8595109a)) (q (w 0x215419a82a102fa 0xfb448c85a8956f 0xbf617e86589687 0x2e1607080db0279) (w 0x16925c6c41317d9 0x28a42d44b9192ba 0x24643c883f51737 0x186450a86250f56))) (q (q (w 0x213442d856d174e 0xa840be88590b2a 0x2ed652583169767 0x72a5dcc0b50849) (w 0x195c39549e793ce 0x29bc18a4bbb82aa 0x2f2e325862094df 0x2f5618b892d0c11)) (q (w 0x4c00a800f1435 0x2f7620085c897b3 0x2c3c24a84b50fe1 0x7c03c83391316) (w 0x280437f83d907aa 0x21345bf89390712 0x137c1f683fb0f56 0x21641d6880f10a6))))) (q (q (q (q (w 0x14142d6848b0996 0x2adc0be832f0542 0x5f65d98861109e 0x16a42ca83f51099) (w 0x246418a86d91452 0x15ac174885b0f56 0x5f42f38bd10c62 0x2ecc43084cb0542)) (q (w 0x394234417d956e 0x2f8e006811a961f 0x216c5f2c9191769 0x2fae3e7885f056e) (w 0x2fac5e883c51785 0x2ecc43084cb02fa 0x6b44a3417d956e 0x2c7e1148b1e9767))) (q (q (w 0xa525fcc93b0931 0x255a5fdc25101b6 0x15b43d449578452 0x2ff655d8a0c8f53) (w 0x1562a980550721 0x2ffe15b8b6d0fe1 0x12aa600ca1517f9 0x20e45954c038802)) (q (w 0xef42534839849e 0x301e1748bfc980b 0x30042f38c098c62 0x5f442884c117d6) (w 0x13445ab417d956e 0x165459a4b5790a2 0x30361ad846a9817 0xe6c0878a1b01c6)))) (q (q (q (w 0x302c20d8ae9094e 0x2adc0be8b570982 0x5f642d86470542 0x2ade03e834307b5) (w 0xc4a5abc40d0709 0x188c3c986dd17a6 0x5f442e85cf142a 0x217c25884c910c2)) (q (w 0x188a5e9c855066a 0x2dbc4284c0b8f16 0x110c21e865e96df 0x303e5e98855066a) (w 0x2c362b683891619 0x163c2ca8859109a 0x1192608c407142a 0x2182609c84f0a32))) (q (q (w 0x303c3088c131822 0x10e4264843d0962 0xcd425f88510886 0x2f4c0be885d10aa) (w 0x2dbc5e04c0f90b6 0x12fc21e8c0f167a 0x215419a84430872 0x1c7439a4b6f97a6)) (q (w 0xcfc286849517a7 0x292c5b64c0f8712 0x304e52583129823 0x30563c986dd0631) (w 0x188a60bc43b0c61 0x173c25c82ff133a 0x2cb44304c199232 0x2d0c60c8bfd0ad6))))))))) (q (q (q (q (q (q (q (q (w 0x1d6442d8b6f0fe2 0x137c0be885d127a 0x2aba596c85f16de 0x1d6418a8b4305d2) (w 0x2abe48c893d0da6 0x12e417f878f0c0d 0x2a1442b478f8b9e 0x163436b858f1256)) (q (w 0x18b417481ed0632 0x24643c788610c62 0x1e3e42d87f1056e 0x1f3a5fec2e91825) (w 0x2cb4236843f0f1e 0x217c5b78855066a 0x16d23c7c17d10ba 0x195c3a04b2d8b9a))) (q (q (w 0x306e52c85b49833 0x15f62be86df0ea5 0x1cee340873b0a69 0x114c2a88a9f0e1d) (w 0x101c1c4833f09c6 0x24d45158b748ea7 0x12b2515c5cf09c6 0x292c5ff4c1d822a)) (q (w 0x2edc0588a1a97ff 0x129c255806508ce 0x2abc6004c1f8822 0x2abe5b784df10b6) (w 0x2ffc4308bfd16b5 0x2abc21f87cf056e 0x215419a878f10a2 0xadc4ad478f90be)))) (q (q (q (w 0x137c3e789731232 0x165442b4aaf90b6 0x13444268aaf17fb 0x307c59a4aaf90a2) (w 0x28a44b98bfc97ff 0x1f3c15b89310db2 0x2abc5ff885b0f56 0x2a9c2a8497389be)) (q (w 0x1b4c2e7874310c2 0x294418989c30b62 0x217442f82b705de 0x21243f8838302fa) (w 0x1f3c07e811510b2 0x2cd425384ab17d2 0x11f421b843f167a 0xcd43c7897308da))) (q (q (w 0x1e3e42f8b6f10aa 0x21824b9c0cf0709 0x15dc4a34aa78b9e 0xbc44e14aaf8af2) (w 0xbfc5f84be9856e 0x121c5b78b8297e3 0x2e0e3c78855066a 0xcd45d2c4871749)) (q (w 0x101c3b24bfd90aa 0x138c2e6884f1526 0x215c5e4865f08ca 0xfb42ca83e30ada) (w 0x21745fe84df10b6 0xcd42438b6f02fa 0x21443d5878f10aa 0x18b23b2cb8310b2))))) (q (q (q (q (w 0x2dce2f88a9396e6 0x2dbc5c1876510c2 0x1d963c78855066a 0x16541f08bc9094d) (w 0x2dbc3b284df174a 0x215419a878f090e 0xe0c07e84ac8ecb 0x10041c184a68f1f)) (q (w 0xa742e6861496df 0xbc45064b838c46 0x2f263af85aa974b 0x26745a24bfd862e) (w 0x2f2418a4bff85fe 0x142e05d850a9793 0x2f5e5bf89dd17ad 0xb8260fc2790be9))) (q (q (w 0x1c62610c0fd0452 0x2e0424a4c239466 0x3096018846a9703 0x18ca5b3c38916cd) (w 0xf1460fc62d183e 0x2f6642a8bd8984f 0x1d52614c6dd0e01 0x10f45974c2b8cb2)) (q (w 0x3f40838b8e965f 0x2cbe5978c1e985b 0x10a2617c56d0c3d 0x30c62348465016a) (w 0xd0422c801b07b9 0x17be2f785c69867 0x103a61ac4010b89 0x30de2db85b5015e)))) (q (q (q (w 0xf6c1ea804f0725 0x30360738c0c9873 0x154261dc33708d1 0x1d4261ec3b90762) (w 0x1e432b46af8d5e 0x1d4632c874080f3 0x30da61fc35108c9 0xc0c0e54a6394c6)) (q (w 0x17041704c4185ce 0x9e42fc4c438c62 0x311e1ad8468988b 0xb8c624c26f04ad) (w 0xcd2626c2e71897 0x8a41424c4f86a6 0x314e369831698a3 0x315625680b9084d))) (q (q (w 0xcbc260839915ba 0x2c405b829498af 0x172407e89c898b3 0xad439249c98956) (w 0xcfc2294c5b843e 0x25fe05d897e98bb 0x1a4c0aa4c5f884e 0x318e2c7885698c3)) (q (w 0xc42632c21b0281 0x176455782b5043e 0x319e31286230bb6 0x31a61f785770b49) (w 0x31ae19583731861 0x31b619583511861 0x31be194832b0999 0x3192638c4010b71)))))) (q (q (q (q (q (w 0x252418b86df0ba6 0xadc29985310ba2 0x203c4258853178e 0x1b744d4892b127a) (w 0x167c18b4bc78c76 0x11b45e382b70eee 0x1b744d4892b0f9e 0xe9c25647778c76)) (q (w 0x109c00880b9178f 0xba45ad4c6596d6 0xadc4a483130b9a 0x16aa639c63b0dba) (w 0x93c1494c758442 0x2524545831298ef 0x31e62e686129517 0x31ee341869b0371))) (q (q (w 0x24da63ec0e3188d 0xe845bd8a1b06a6 0x31fe1bb8afc96f7 0x2dea640c35308d1) (w 0x12ac2568b55083a 0xe0c1ef4b7b90aa 0xf7e25584ad0802 0xa6c14c826d04b1)) (q (w 0x321607081791907 0x4b4234807517e9 0x321e14e861297eb 0x11fe242847f0669) (w 0x311a0e4c0630391 0x110c57e4c8981ce 0x315662a84a69917 0xc52646c2f10625)))) (q (q (q (w 0xa3c0bd4c8f85e2 0x11a42918033032a 0x17cc15c861282f7 0x161418186329923) (w 0x17cc18086309927 0x18cc16d8568992b 0x325e1cc8b550b06 0xb7c17180b704ad)) (q (w 0xcac1bd8afc9933 0xcac1c18c549937 0x315c19f876507aa 0x1a5c0db4c9d909e) (w 0x13bc2b44c9f8ca2 0x49c1828c4703ca 0xe6462b8115137e 0x2d5431686330be6))) (q (q (w 0x30042618beb0b06 0x32746314ca190a2 0x137c1f689390dfe 0x32764288c010986) (w 0x32744c1812716f5 0x137c1e68ca10eca 0x2dee4288c010986 0x49c4df8c470b35)) (q (w 0xcbc1de84ad18aa 0x300426184df079a 0x16d24dfcb7b10a2 0x138c623c9a91466) (w 0x185c2e6817b10ae 0xdcc2008c650c22 0x1d945b5832b06f6 0x2dec42c84e9137e))))) (q (q (q (q (w 0xf3460084c309be 0x26fe4288beb10ba 0x31541e08c070c65 0x121c24184c11802) (w 0x215442889bf15e6 0x93414d49bf97d6 0x327615c861496f7 0x185a650c2790bed)) (q (w 0x329629e8ca38576 0x329e195832f0ec9 0xfc437484710f9d 0x4b2654c84b10a6) (w 0x3f465483db00ea 0x29401086570196 0xcfc229845b0a22 0x1254029858f10ae))) (q (q (w 0x2b5c6348ba7092e 0x1d6437f8ba30e3a 0x149449e89391352 0x212c42a8afd10b6) (w 0x21846538beb101e 0x2964df885d080e 0x31a61de83bf1785 0x32a62a2814b0bed)) (q (w 0x30c41bb858f1782 0x2154052884f15fa 0x329c5f589bf091a 0x1f3c06a8846814b) (w 0x17cc30a82b91957 0x1d9429f8bd8995b 0x1d82657c5830b0a 0x182c2dc82290502)))) (q (q (q (w 0xa060ab80cb0b9a 0x26343b0c3830ad1 0x2d7c2588bd9092a 0x32b465782810c5a) (w 0xa062928511080e 0x1272655c2bb1955 0x21242b481070706 0x18cc64981e50fe2)) (q (w 0x30b43f84caf8b0a 0x32bc2588629092e 0x16e41148cab17b2 0x32b430886170b9a) (w 0x28cc22d8281080e 0x26a45d1871d15ae 0x215c277833f1272 0x21744df84070b1e))) (q (q (w 0x31d2140c0a517d6 0xfb43d5893d0eb2 0xddc4d5885b1786 0x30c405288550a4a) (w 0x213c65389bf091a 0x2f92052cbeb0502 0x2fac140c617053a 0x187a052c0a510b6)) (q (w 0x1e245d38b670b5e 0xe2442e893d1626 0x216442d856d137e 0x213a2d7c861014a) (w 0x2c4e19b833f1862 0x24845d3c3ed09bd 0x1d6442a85af1356 0x149429d885b127a))))))) (q (q (q (q (q (q (w 0xb245c7492197d6 0x3f4114831305d2 0x1734203849d0b72 0x1b4c30b829d0c22) (w 0x26a4519871d127a 0xe24490885d1272 0x2fac0528859137e 0xcdc5d78bc28593)) (q (w 0x213c636817b1356 0x215449c86ff0592 0x21641c484e9091a 0x185c2d789bf014a) (w 0x16020bdcbeb1242 0x16740eb89d30d5e 0x15442ab836f076e 0x2b5c55483d50a1a))) (q (q (w 0x24e44d48b7f0dfe 0x5ec42b84e31626 0xe2465385af0c32 0x17ec42980a510b2) (w 0x21744df848d17d6 0x5ee2028b56814b 0x3172164c03506bd 0x16be5118405880e)) (q (w 0x11b4241884f18c6 0x2fac42e89bf014a 0x41425a86e08d5f 0x33c19c87f1096b) (w 0x30cc22a8453093a 0x24e437f8ba30e3a 0x1abc42c838916ce 0xeb442787cf080e)))) (q (q (q (w 0x2942368af30906 0x214c42a885d137e 0x2965f5880f1096 0x1026204837708c9) (w 0xb7a357c5eb1939 0x172a490c24f0382 0x276c5e849bf8842 0x2c4e0f686309447)) (q (w 0x2d5e1e383c1094d 0x11fa5c7c4c717a1 0xcd25d7c41b16ae 0x93c1704bd98786) (w 0x17ac12485c897cb 0x11fc5d78b8e985b 0x13b461a8b66971f 0x25b44234baf90b2))) (q (q (w 0x30d611480cb051a 0x1fc241ac8350b89 0x185414e88611822 0x2fac052817d0912) (w 0x30442e68bd69823 0x93c5e24bd790c2 0x12241bd84de9823 0xa045f580a502fa)) (q (w 0x5f42448bd70962 0xa0642d8beb014a 0x2c3e3088377161d 0x5f424482810bce) (w 0xb9a5ebcbeb014a 0x3f408388490ac6 0x1c7411484970b8e 0x2f5c423893912da))))) (q (q (q (q (w 0x102423484010196 0x1fc430a829d06ee 0xdec26f84c310a2 0x5f424485e70c22) (w 0x10261408beb014a 0x60c27386930ca1 0x144428682fb05ee 0x1b4c56b8313062e)) (q (w 0x213c19f893d1352 0x16b440788530812 0x215c30a829d0a4a 0x179c30887f10a76) (w 0x2fac052817d0912 0x21445d785490502 0x14ec1bd84df0986 0x122414085e70c22))) (q (q (w 0x12c45f580a502fa 0x179c308837b09be 0x2940be84890502 0x10dc62a40a597d6) (w 0x10dc4aa428192aa 0x25561e0862c8813 0x197a5d7c39518a9 0x18ba5ebc32b0be2)) (q (w 0x2dcc19a4beb8b0a 0x31761bd861096e7 0x318e19a8583183d 0x31d6195834b1861) (w 0x1bb2204c43d0811 0x87c32c4c9d864e 0x5742874cab8436 0x96c356452d8a5a)))) (q (q (q (w 0x1b7c3b985e084b7 0x32be1df8ae0995b 0x119a02ac05516e9 0x1712658c41f01be) (w 0x107c2334cb38bd2 0x32de2e685c8996b 0x182257dc3bf15f5 0x8a42e34cb9927e)) (q (w 0x11ac1f284a89977 0x32fe1b7850c997b 0x2a5a20cc4190955 0x6d42ab4cc1846a) (w 0x331621b84289987 0xd5c23480b517d9 0x2e40588b7c998f 0x33265d1876c96fb))) (q (q (w 0x1cb2665c5cd0b71 0x179c3cc472d821e 0xcbc2c647998b9a 0x333e2038454999b) (w 0x270a668c40708a5 0x107c2324cd38b9e 0x24f45234cd58696 0x198633082d2948f)) (q (w 0x315266bc34b122d 0x336657984830982 0x138c2da85cd1811 0x26a442c88571466) (w 0x213c20385910b2a 0x213424484831356 0x30266008855014a 0x217a631c9ab18c5)))))) (q (q (q (q (q (w 0x21743b283ad0eee 0x211c11482928eef 0x1f3c20382ad0b76 0xa743bb8481109e) (w 0x149c287860902ae 0x2b5c519892b09c6 0x16544d4885910ae 0x216c604885f0b22)) (q (w 0x214442e80a5109a 0x301c170477788da 0x3f408382291092 0x138c20384970b76) (w 0x215c427871d1466 0x31d449c89a910b2 0x12c442885910b2a 0x137c3f8885d1356))) (q (q (w 0x215465389b90eee 0x1dde60080a5109a 0x165427687991069 0x213423684810b22) (w 0x5f46008ca7014a 0x30d45684c078eee 0x185441a85c7053a 0x5f46008ca70bce)) (q (w 0x16542768c070eee 0x3026052884d0b22 0x100424a83831081 0x21061a58cd508ca) (w 0x213c41a8bbd0f31 0x217c49c871d1082 0x16442ca84ed1812 0x26e460384df0962)))) (q (q (q (w 0x2154052884d194e 0x1ddc0be8c0110a2 0x7b42fa8b5a8eef 0x2bcc60f858d029e) (w 0x1cb41f547998986 0x26b462a84a708ba 0x164426f8799072a 0x26e460087770986)) (q (w 0x2944268855194e 0x217c2368c728e5b 0x1cb40be87cf0912 0x26e43bb84c309be) (w 0x2944268855194e 0x17cc30a40a59802 0x29619e80a48e5b 0x1c2a19ec6ff0e95))) (q (q (w 0x10dc5b547779836 0x21061fd8af28f33 0x184c4d6c43f0bed 0x30060838496977b) (w 0x301e01980b5026d 0x6ea604c35908d1 0xb8a34bc6510d2e 0x69c0fc4c1b8386)) (q (w 0x31ce1778a0c986b 0x107423583e5095d 0x335615b887887cb 0x21d266dc1c505cd) (w 0x18c09c4cdd8442 0x292e525872499bf 0x1892670c2ff10f5 0x14cc5574ce385ea))))) (q (q (q (q (w 0x15dc3124ce58a62 0x71c1734ce7897a 0x1d7e3af8ad499d3 0x33ae106820f0ca1) (w 0xc4a676c3b70b01 0xb9a677c2eb055e 0x2052678c2e304de 0x33ce43780150026)) (q (w 0x33862658ce10fe5 0x1712679c00f19e5 0x109267ac43f086e 0x9bc3184cf7886e) (w 0x33ee05786ac99f3 0x2b6a140c39d0501 0x2e42534adb887a 0x10dc5dc4cfd895a))) (q (q (w 0xcfc3c284049773 0x101c53d84048f0b 0x1274501845294f7 0x44408688149407) (w 0x2496492850e99ff 0xb82679c86f19e5 0x149c5ea4d0184a6 0x250c2884bd5842a)) (q (w 0x7ac31949438c12 0x17ac2e34d0383d2 0x2dc16f4d058492 0x32c3bf4d0785c6) (w 0x276e4ed84aa8eff 0x10f619a843d0955 0x197a645cc8b0c21 0x154a654cafd1952)))) (q (q (q (w 0x1d9c2da4d098ad6 0x119460384689a17 0x1d9e3b385b6980f 0x169c28781f30aa5) (w 0x18e4514894b153e 0x343635581f883e7 0x259e56a81b112cd 0x2a5a3c8c1f30f21)) (q (w 0xc2a54bc639054e 0x34460f48d0f84de 0xb9a689c2ef152d 0xa9c4e24d158522) (w 0x345e4e38316938b 0x4ea68cccc508d1 0x10e45ec4d1b8166 0x9525ecc4af095a))) (q (q (w 0x34762e585c504e2 0xa9c4e3c9c70625 0x2b3a68fc63905de 0x106c2e54d21883a) (w 0x171413885ca9a47 0x75452a4d258836 0x349412a85ca9a4f 0x70c6264d298836)) (q (w 0x271631c89c49a57 0x119c57483750879 0x2ba421e4d2d88d6 0x8843af8c8e887b) (w 0x18e453389c68ebf 0x34be1538d16938f 0xc52698ca6505a5 0x10dc2344d3385de)))))))) (q (q (q (q (q (q (q (w 0x2a5a69ac35915de 0x2a341684d37846a 0x7e453282ce951b 0x1d163a2855494cb) (w 0x1f3269cc3e7095d 0x144a69dc7d901ba 0xd4419a4d3d866e 0x350620085ba9a7f)) (q (w 0x52c0ca82590529 0x7da6a1cc831442 0x26745614d45842a 0x138c2da4d4785fe) (w 0x1b2636485b89a93 0x16e26a5c2170f5d 0x1ec4c04d4d846a 0x169a6a7c1f703f6))) (q (q (w 0x185429285cd1796 0x18e468b4bcb8c2e 0x354651288f29a2f 0x327618d8c9d068d) (w 0x26126a9ca590b71 0x1aac0fb4985842e 0x355e11a82829aab 0x238a343c03d0d0d)) (q (w 0xa9c3324d598b2a 0x2fde10a8bf69ab7 0x29526aec6a103ed 0x11a26afc32109ea) (w 0xa0a6b0c37f06ee 0x7ea6b1c6d31382 0x146c2764d6580fe 0x2d7c13982bc9acf)))) (q (q (q (w 0x18a46504d698c2a 0x119c0188acc9ad7 0xf1c2b44acd88d6 0x30ea6b6c399095a) (w 0xd4421e4c3b88da 0x15026b7c46b08ce 0x11b42344d719ac2 0x297e0d88a5e9ae7)) (q (w 0x243a6bac213191d 0x1f0442d890314be 0x2d40964d77911a 0x36c4c94d79821e) (w 0x31041704d7b81c2 0x24cc61a82e69883 0x2fdc4e286d30452 0x12b261ac2150c72))) (q (q (w 0x2f6c6bec4270872 0x2c00880e89aff 0x360e6bd812c9b03 0x346a6c2c4b10959) (w 0x361e14c829301c2 0x276a6c4c2ff0ff5 0x305e19584c5182e 0xbce11582f3059d)) (q (w 0x362e31c80d51a5d 0x133c3db8b3f0426 0x363e2c888d69b1b 0x36340b085950d71) (w 0x84c4fe4d8d9646 0x1d43db87fd05de 0x93405b8b39025a 0x364631c80db052a))))) (q (q (q (q (w 0x17dc6c9c5870c65 0x184c26c848715e6 0x149429388dd0c2e 0xabc2058d4e9b2b) (w 0x296449885bb0566 0x1cdc39786dd0d56 0x2d242718d950a1e 0x236c007859111ae)) (q (w 0x84c60882d90482 0x8a408d87b7167e 0x2b240b886b9052a 0x364441481790066) (w 0x36344358d8702ae 0x22644688b23137a 0x2c1a205c1f1099e 0x237a397c0e101b6))) (q (q (w 0x2c8a564c8db0b9e 0x8d46894b078b22 0x2b5458388d69823 0x149430885f111be) (w 0x1b645148b490b56 0xfb4205829d062e 0x26e431c87b70426 0x2c1e4de8b23099e)) (q (w 0x27c457183bf0751 0x164446b81b11672 0x7ec0fb8075025a 0x353e26f8b2302ae) (w 0x17342268ab30c21 0x236c27185b70b76 0x46c2ca8b210d72 0x8a42678b23016e)))) (q (q (q (w 0x2ce2226c72f0536 0x26c40fc824d0362 0x11340968075011e 0x28d44918b23135e) (w 0x24cc5838d4f0536 0xa7431c83170da6 0x1cbc3db82130816 0x363c2678d8d10d6)) (q (w 0x2c8a226c4cf1646 0x93459c49b18b2a 0x21ac0d8872f0536 0x1ae42c8816111ae) (w 0x7ec0fc81571362 0xc5c36989331646 0xa7431c87b70426 0x2882583c4cf0816))) (q (q (w 0x4b405b829b0b2a 0x32c06a886b0576 0x2c1c03a807714a6 0x209c4688b23001a) (w 0x2cfc3fe81f11132 0x84c18b86d70cea 0x102c14e86390f6e 0x113457983ad08da)) (q (w 0x8ea583c4cf137a 0x138c2dd85b504c2 0x46c1628b6111b6 0x21ac32a86b3025a) (w 0x32c22780d5019e 0x226441388d114a6 0x133c41480190ffa 0x1dc0d981f89673)))))) (q (q (q (q (q (w 0x164427688d71672 0x33dc04785950d72 0x2bcc1d68b071052 0x2c8c4de844d08da) (w 0x1b4c51a8933167e 0x84c18b86d70cea 0xa7431c84cf0f6e 0x26c435c41b38816)) (q (w 0x11dc5a48bd5089b 0xa7459f81b311ba 0x6ce26786390816 0x16a4324857b0ca1) (w 0xfdc01d80c3017e 0x18e452980f901ee 0x1b42b881e08817 0x84c0f0c2fb0356))) (q (q (w 0xe5c1b183ea8af7 0x26f45798489160f 0x2ce6591808b0016 0x195c0fd802101e9) (w 0x48405580970132 0x30c17b8689024a 0x19f436989330cb2 0xc5c36b86750daa)) (q (w 0x102a04bc2130c72 0x3142388435089e 0x173425880970dd2 0xfdc59c861109be) (w 0x209c46885a91686 0x2cfc02481f11132 0x1b6451486d70cea 0x6cc2c888d70af6)))) (q (q (q (w 0x18e418b86d51646 0x133c3fe87b70426 0x113c2238a52812f 0x179c5f38834818b) (w 0x184426e8b3881eb 0x3d446d8d490b9a 0x15bc2b689a3018a 0x235c27680970ad6)) (q (w 0x14ac29488dd0b22 0x23444d886b90a4e 0x6cc0248899104e 0x1b4c51a8b3f0ffa) (w 0xa7418b86d70cea 0x133c3db82130c72 0x294a04bcb231692 0x235a062c4510892))) (q (q (w 0x2c8c286859109c6 0x3d455e88dc8817 0x13b446d856d1346 0x1ae42c8840b11ae) (w 0x15ac1fb80c51362 0x2d2404b85a70b56 0x12444c882711a2 0x2cfc3fe8b230366)) (q (w 0x19d449586d31246 0xc5c36c8a290dae 0x1edc1098639053a 0x3d446d4097899e) (w 0x15b406289a30816 0x150c062c56b0ade 0x226441388d10b4e 0x248c59f87fd0092))))) (q (q (q (q (w 0x28a436b86750da6 0x18e414e83170db2 0x68c29287b70426 0x13b426788d7012e) (w 0x141459181b30b22 0x18e455e40979692 0x25e04b844c81eb 0x234431c80c50b4d)) (q (w 0x1242678899104e 0x164446b84ed1692 0x3d446e89b10d72 0x248c49586751452) (w 0xc5c36986d70db2 0x1ff459181b30c72 0x133c3db8213167e 0xddc1b140c58a4a))) (q (q (w 0x17cc0f780128817 0x133429f86270c52 0xe5c033805b066a 0x137c30a844307d6) (w 0x2c8c04589bd1672 0x18821cbc00b0816 0x277417f84358ada 0x197c3ad88df0b9a)) (q (w 0xff426e85ab17ae 0x88c1cb83ed1372 0x18e42c888d71692 0x14943fe8b23137a) (w 0x31415b88dd0b2a 0x2cfc59181b303e2 0x25c26787b70426 0x13742ca8b38818b)))) (q (q (q (w 0x25c59181b30c2e 0x149c5a44097818a 0x3d459185950d72 0x18e418b86d71256) (w 0x237415b87b70426 0x25e59f84cf012e 0x2b02062c37506c5 0xadc23b8317125a)) (q (w 0x166459e41b38c72 0x295204bcb23012e 0x482036c06b00da 0x16da1cbc101017e) (w 0x179c5c3444d89c6 0x15a416b8254889f 0x18b431783bf04de 0xb5c2b4457b8b06))) (q (q (w 0x2af6316862f093e 0x12b2315c62b1535 0x1574315863105b2 0x184c3888abd0ab6) (w 0xcd423f837f106a 0x171c2e280bb0af6 0x35422aeccf50bce 0x15740a9814d057a)) (q (w 0xc0c317455d8bf6 0x9b427f881d0b0a 0x18545af86110e22 0x171c2e280bb0aba) (w 0xcfc1ed455d8bce 0x18ae1fa85aa8af7 0x20d2353c6a703f9 0xcd456c8a9b8906))))))) (q (q (q (q (q (q (w 0x159467a837f09fe 0x15140a5825505ba 0x171c2e280bb06fe 0xcd46b68a9a957b) (w 0x2ce627f8cf506fe 0x52c12a81151069 0x2af459c85c70176 0xdfc2e28cf50a8a)) (q (w 0x2d4c5794abd8906 0x20d4593811515b6 0x33d42c884890906 0x2d0e1cc8ad89673) (w 0xcfc06a89d10511 0x22c43ef88c302c2 0x2d0a4e8c86f11c6 0xa844e88af3022a))) (q (q (w 0x8a424485910b26 0x184c3888b3908da 0x106c2e380bb157a 0x163c67a8a9b0b8a) (w 0x1c46323890e8543 0x171c5af865d0c29 0xf72150c2a113a3 0x2a6e45b88fb067e)) (q (w 0xb8a55ec49f09bd 0x2ac431d4b39822a 0x1a725a9c2f11563 0x1b9234ec1b70caa) (w 0x2f9e4778013001e 0x5fa6a7c11505cd 0xf620bfc2090b2e 0x4441714d6d8f2e)))) (q (q (q (w 0x128421c84289b1b 0x12e460a8ac29b1f 0x110c2fa4c1585fe 0x1b3a6c8c6330c5e) (w 0x12ba6cac5c714ae 0x9cc16f4d978176 0x366e1818c989b33 0x16326cec4390849)) (q (w 0x367e318862f078e 0x79c2c64da1931a 0xcbc22186331b47 0x2341044da19b42) (w 0x2c4e589862c9b4b 0x13a26d3c08d0259 0x36626d4c5230b1e 0x6541044d9984da))) (q (q (w 0x120c1614dab8336 0x36be0bb80929b5b 0x13326d8c4f10b8d 0xf626d9cbc3140a) (w 0x165c5674db593fe 0x36e60688a529b6f 0x36ee32c872b02a9 0x5fa6dec38907a9)) (q (w 0x22400b4dbf9b56 0xdc68c4dc1811a 0x38c6d34dc395be 0x371607289ee9b4f) (w 0xb9a6e3c1750535 0x105419a4dc98176 0x372e2418468882b 0x4b26e6c3c115d9))))) (q (q (q (q (w 0x95c1704dcf8062 0x1cce68d87329ba3 0x166a6e7c0e31b9d 0x29246e84dd38a46) (w 0x375655a88b89ba3 0x1f0a6ebc5cf1209 0x18ba6ecc7c70b9e 0x138c4384ddb8bce)) (q (w 0x377e18082de9bbb 0xb9a5eec5cd17b9 0x358c1884de1840a 0x18541bf8bde9ac7) (w 0x2f7c30b4de38c26 0x378c2fb843f0656 0x98c1da836c97bf 0x187c2d281d90316))) (q (q (w 0xdb631f85a70c42 0x8546f2c5270b4d 0x37a64d586329bcf 0x17cc31b82730c25) (w 0x37b635587129bd7 0x302a6f7c3890931 0x342c2864c0b8b9a 0x30c400683609a17)) (q (w 0x2e426f9c4291be3 0x2dca5c8c63f0ada 0xdfc2a34df59356 0x8f26fbc60f0346) (w 0x1a44359816b027e 0xb4c00e80ab0caa 0x25140fb81f9059e 0x6c418886d31266)))) (q (q (q (w 0x7e402582d2827f 0x1b4c11ec933128a 0x4fe0d88311027e 0x154a11ec1b10479) (w 0x265c0fd46b38362 0x37ee29d83349bf3 0xfe01f803d128d 0xc1e183814f0611)) (q (w 0x2e2a184c5950a89 0x2fe24a6c4e3129a 0x11dc3e94bf9820e 0x11dc3e84dfd9122) (w 0x11dc3794dff90f2 0x5d401c4e018f9a 0x962701c08d01c2 0x381613885c10176))) (q (q (w 0x137c5f0c32b17c1 0x4da703cc8b15fa 0xa4a704c10f0226 0xe6c2544e0b84e2) (w 0xddc5df4e0d8982 0x13b42e54e0f88ca 0xa4c05982589c23 0x33242dd4e138532)) (q (w 0x27ba70ac407199e 0x3944bd8111021a 0x11941bb86169c2f 0x289e06d8a269c33) (w 0xb8417181c31a35 0x38762408ada9c37 0xf342698b1b10d2 0x111404b4e1f90de)))))) (q (q (q (q (q (w 0x2ee622f8bb8812f 0x363a6b5c4431ad5 0x3946bd4d8f8172 0x323e3208c8e9af7) (w 0x207256ac63f15a9 0x18f453a481d802a 0x2b0e31f8ac294eb 0x371a667c4cf199d)) (q (w 0x13443c34dc781ce 0x31ae1bc8c6a8f0f 0x360a202c4d10809 0x4d46af4d8392f6) (w 0x379e3218de69abf 0x1e6a70cc4851c31 0xccc5eb479b943a 0x32160068c8497af))) (q (q (w 0x16ba656c4fb1959 0x191c3af45af89a2 0x1a76098869c8ebf 0x378a60bc333182d) (w 0x190c4a94de3944a 0x2d8e31e8b6292a7 0x2ffa619c4d31865 0x190451d4bff8c7e)) (q (w 0x2abe27c8aae9477 0x280a53dc4d114f5 0x13dc6724a03899e 0x339e31f8ce699cb) (w 0x336260ac6471829 0x134c6074cd9890e 0x1fbe31e87ee981f 0x33425e5c63f1795)))) (q (q (q (w 0x121463a4cd1899e 0x36de2cc8db6890b 0x35d2263c4c7192d 0x446954c978c82) (w 0x2fde3238bf69a57 0x1e125b3c4d116cd 0x19045d2478589a6 0x2d4e3208b52974b)) (q (w 0x1d4a60ac2211829 0x191c5ea475389a6 0x259e31f896697ab 0xea26bac4831b65) (w 0x171a6d9c0650946 0x3092710ca570bf2 0x5d46414c25805a 0x389617f8a3a9c47))) (q (q (w 0x138c2874e279126 0x2f8e0058be29c53 0x15bc4a34e2b825a 0xcfc2884e2d8ae2) (w 0x38c639584e69c5f 0xa52719c3bd0749 0x2dc12c4e3584de 0x9640068a209c6f)) (q (w 0x22f419f89009c73 0x38f61b084689c77 0x378a71fc9dd1585 0x2e42e54e4182ee) (w 0x36c128829a9c87 0xa541388e369c8b 0x390414c4e37825a 0x391e04686e69c83))))) (q (q (q (q (w 0x392648085271229 0x2fbe195832f17dd 0x14da03ec07d013d 0x14742e345378ea2) (w 0x392e51082988ea3 0x4da726c1371b0d 0xa52727cd8702ea 0x2442728c61304e2)) (q (w 0x241a729c8fd0a4e 0x1bca72ac8f90a4e 0x23cc0078013002a 0x396606d812c9caf) (w 0x396e46585cf119d 0x119a72ec3890aad 0x93c6ca4e5f8876 0x398e20385b49cc3))) (q (q (w 0x23da64ec4791939 0x399647988ef0b9e 0x1bcc4d285cf17cd 0x39940078013002a) (w 0x39a603981ee9ccf 0xa2c16f45898b12 0x5409e4e6b8412 0x39b627e800f0026)) (q (w 0x4da737c2411039 0x10ec2fb4e71802a 0x1f0c1fa88b89ce7 0x243c2e7890a9ceb) (w 0xe5457984de9cef 0x21dc2e788789cf3 0x39f62cb84ec9cf7 0x32a26ffcdff10d1)))) (q (q (q (w 0x149c3024e7f8886 0x45c6cb82e09d03 0x2fc061806c9b2f 0x171205fc1230242) (w 0x106c5db41238836 0x2f6e1d08bda9d07 0x192e561864b15a9 0xa52742ca2915a9)) (q (w 0x3a1e1278c770066 0xcc0b88e6f0529 0x11ac1ba8ae09d13 0x14943154ae188ce) (w 0x3a3623b8cce9d17 0x367c6c88ccd0be9 0x290e52185b6999b 0x3a3e017802d0531))) (q (q (w 0x3a461bd83790c2d 0x16e21a7c34f07d5 0x9042fb4cc99992 0x1d9c2874e93849e) (w 0x3a5605882e68ecf 0x3a5e66681eb1b21 0x39ba74cc0df0529 0x3a6e14a829902e6)) (q (w 0x3a7631e878b14e9 0x2f7624b8bdd0c45 0x24e449e871d0f12 0x3a862ed81409d3f) (w 0x173c29387910c41 0x2aba3c8c56d0c7e 0x8d41424ea38bae 0xae415d8e6c9d4b)))))))))) (q (q (q (w 0x17dc21d8bb69d4f 0xc0417045f7935a 0x18c0338ad29d53 0x1f8c48c8d469d57) (w 0x12c42cc85910fca 0x1fac756c7c90c72 0x4ac1f54eaf8986 0x1194759c49f1d63)) (q (w 0x2ffa75ac34b15a2 0x1a2c5334eb78442 0x1f440b08d17053a 0x2b443e780cb01ca) (w 0x12042cc8abb18ea 0x3ab43f589ab167e 0x16543f087df1d5e 0xbfc1108bc89d5b))) (q (q (w 0x299c51d4bc98c72 0x266c53a4eaf85fe 0xbfc10987e9062a 0x2243d187cf1916) (w 0xddc23187cd025a 0x1f2431c84b106a6 0x130457684bf066a 0x128426187eb0fbe)) (w 0x2c7420d87e7083a 0x3ab43eb84d30fb2 0x1d73 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,80273610948624),(31,16617053857904990317674203731435069449),(42,60154260313955814260865013033078472780),(54,16616688715103144019930474951534026758),(60,1012658830855501803807421095942),(62,82209907568657337390530567),(75,14630510679),(82,11677712430),(95,3166841946425577600608726120151796729356886022),(98,1035947225669755014),(122,113643491624267574021652505),(145,1099011914909573335),(155,91819019944070),(156,94018043199622),(157,98416089710726),(158,124804368777350),(159,1427402879245769241826668788674593764768342050),(160,14905419600110310195234),(161,92918531571846),(162,95117554827398),(163,99515601338502),(170,194621209362531),(179,10846928735012546469894),(180,10847144907794660253702),(181,10847144912192706764806),(189,2332724719933924086383570313297926),(190,133604085973038),(191,55012618834602977764950150),(201,127243279689435022388150280),(217,36574175471426185153871897),(219,10994520702001000833034),(220,10994736874783114616842),(221,10994736881380184383498),(228,837765199746654363),(229,1053937981860438154),(230,1053944578930204810),(231,1053944579064422538),(240,1032476148866230692937556271121),(249,8620303888645783627377463232553007),(264,13577348635934796931113),(273,1450158),(274,7969961829225159319755),(275,12148154536),(285,11289668611578937106450),(286,124825538748690652589318155),(287,11289920815357093109778),(298,837769598330101906),(299,1089971177462849682),(300,1089973376486105234),(301,282280554205729115229634494482),(309,127243722429311588778786836),(320,73148683047312037668110543),(336,9187577560622870315190),(351,16644513974),(352,1441222253261217809),(356,977398780709626007),(358,7505387856700126030729720984199195),(377,11585118260682304167978),(382,123617277192007761833295906),(387,16912982202),(388,128106997809320),(403,14499591248083033849922),(414,2974031),(419,12027664488512367419398),(420,12027736550504451858438),(423,7674777890850203615367),(431,977398780709625990),(438,34714767393885933500583382057903757640672481845282),(450,2028466290842674116885172300431366),(456,12175256455500821782538),(457,12175328519691929477130),(459,85837127803408787347546131),(495,7505387898412236316570225952514146),(498,66196621656182437750923407),(513,990912328303329419),(514,103367400792108542938767439),(516,1058466323519676623),(517,1049465171377447046),(519,12470404365078758055954),(522,8412683687543608770707),(524,990912328840200339),(538,114852675792886373922201660),(542,8412701705241055789210),(550,13651113095330943262770),(551,9335174031210079281335),(575,1121521666105204940),(578,9187568539678377894089),(602,136128400889713847613745612530154444308486),(611,9335110971468977643707),(618,1783477685281538126),(626,194620672491619),(627,194621209395299),(628,16242262243),(630,15705358563),(631,16242229475),(632,1859759),(645,1035943925054292115),(655,73450766883216111613165715),(656,1040450275608158358),(662,13208413748962376736809),(666,13282160193960348811304),(667,2434149150677748454006948261855266),(668,13282196226605859799080),(672,136355080093896),(673,136355080093864),(674,128108541313192),(675,136355079848104),(677,20106865613482366968483541731550371862),(686,9335174031210683580598),(691,8670992143371883397274),(701,100949106390486919353589774),(702,2271899778577775247328590166507564),(703,2515288693821595256373964144181282),(704,13429788193594314162220),(708,623992509487397469927956103306),(709,138554371817644),(710,130307833036972),(727,38689869442725882091987023),(744,113643749955256794804297784),(752,13724918087124272185396),(753,13724936101522781667380),(754,13724936103172250435636),(759,1139544311555596466),(762,1117027414004367540),(763,9298262528113656627335),(764,1135043461982617780),(789,111225898279992691517685777),(797,28992077918),(804,14351864145614343323654),(805,37783101309053563100954672),(806,14499438098204019736582),(807,14647012050793696149510),(808,14315123789751604543522),(809,2312442300355490579888528234397714),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,20771479611374824904953459660200058906),(814,101717040849064),(815,9187577553475574890696),(816,1562782060006162458),(817,3547451),(818,4908912629093553817875230354702358),(819,3252489),(820,3186959),(821,3318031),(823,3481873),(824,3514641),(825,3547409),(826,3449113),(827,3514649),(828,3547417),(830,3416349),(831,3547421),(832,14499591230488700059682),(833,14647165183078376472610),(834,14794739135668052885538),(835,1052280467530134745602920226833),(836,126034796609696959604080660),(837,1139547611231617208),(838,3186983),(841,3187043),(842,3187015),(843,2150183023526277184971203076702218),(844,3219755),(846,163425616307353245215308726278),(847,3219763),(848,2629935),(851,4722789847075960176654),(853,3547439),(854,282280554095039643588122443794),(855,1121529912375042229),(857,13355929156955920621615),(858,14647165200672710262850),(859,3318091),(860,1035947775424774239),(861,299616552599009877521965965362),(862,309517654766519300482801418300),(865,3547447),(866,103916332540076),(867,4722789854223926706202),(868,1418697662014308402),(869,125359158419656),(871,1135043461982617785),(872,80273610948675),(878,3547457),(879,14942313105852063088706),(880,2028448957264014187361744988487686),(881,1035908187906162790),(882,1089951383434608754),(883,80273610948720),(884,15052993570294320398402),(885,80273610948636),(889,1116972981198831736),(891,3023183),(894,14020628948305098539068),(895,3514703),(897,3187027),(899,1053922586415644778),(900,2810177),(902,1121529911972389045),(904,16912490620),(906,2842945),(907,990912328303599755),(910,3514715),(912,136355885244595),(913,136355885326525),(914,1441220604195176496),(915,122408203798455938494070850),(918,1139547609419415733),(919,8043744287073070301279),(920,4722789871818260496410),(921,7600864798369482096774),(925,2271889873848535090615370251567138),(926,9150575970139932065992),(929,3383659),(930,1364650067902414890),(932,264948790558054204299589271594),(936,1099011915244781735),(937,284758853980834210783664201807),(939,118761216123083),(943,4612194984014522048529),(944,1062978719843696715),(946,918844286824349742),(947,35063091988392191935791142),(948,35063092006408789468790858),(955,1544798451580813394),(958,1117027414004408500),(959,1950141655537868850),(962,284757342233196325944452268046),(963,100949254004974105169363023),(965,25569525854),(966,138551150149803),(967,120960976511003),(968,20771641890461717504352015853178814511),(970,101167352135815),(971,2842959),(972,70730278001255868624650444),(973,9298276039463033012434),(974,1612413468148555846),(975,63778437826938865701699718),(976,11585118278274758623261),(980,38690238422652149052342320),(998,80273610948632),(1015,37783396497502685851615326),(1032,824256598411174023),(1034,819735405792378934),(1036,837749804301860922),(1038,1026919683100868776),(1040,927821796849270862),(1042,963869287847886934),(1044,981864992377716826),(1046,125903880405126),(1048,1441222253462618141),(1050,9003105606939157643476),(1052,73450877460088965743984778),(1054,133605831188693),(1056,1121521666105155791),(1058,1135006073687965820),(1163,1094495120471548102),(1164,11677868081),(1165,196819561537603),(1166,196819561537571),(1167,136347495833649),(1168,8966176069101918019757),(1169,3383655),(1170,1445712661903589414),(1171,14056963983500848717912),(1172,846779546229465235),(1173,3449209),(1174,3088705),(1175,3088753),(1176,1441214009541328913),(1177,3383599),(1178,13872496542763753201752),(1179,118761685827719),(1180,28723642462),(1181,23287824478),(1182,27717009502),(1183,25301090398),(1184,1117021357562339383),(1185,316949223900487379383126261798),(1186,3383611),(1187,2028448957264014187371642338213922),(1188,4722911482202540408888),(1189,3481959),(1190,38689869460746878073749542),(1191,8633918497494601515146),(1192,69519986937908557633470598),(1193,4464634545523806421080),(1194,1139544860908953803),(1195,100615380738099),(1196,1094495670428688586),(1197,202868485718064),(1198,24764219486),(1199,38690090848697360352673840),(1200,120960977592459),(1201,11142297321521979711530),(1202,103366642720795),(1203,309519165923712734181814820878),(1204,1094478076094898346),(1205,1441222257086496815),(1206,4722789852024635015190),(1207,7516692539),(1208,100617260548135),(1209,136128068501605072126751667825461067702278),(1210,11142315338119512449038),(1211,1094477525801844870),(1212,8043712770668483002454),(1213,118209782169742),(1214,1396182408629731366),(1215,1053958323832209555),(1216,2170465435547780508135207559380998),(1217,118211527385238),(1218,2454451367624186462040841685164049),(1219,316949224232551299505336025136),(1220,309521583996834513706558095408),(1221,2028466291749516060052333485178886),(1222,139104596893867),(1223,2629947),(1224,1139547611231568050),(1225,963850593868234838),(1226,3481935),(1227,2744623),(1228,3449143),(1229,3121473),(1230,209465555517488),(1231,3383643),(1232,3416379),(1233,1135026967227105375),(1234,1134987379708313724),(1235,1026942225773895887),(1236,28186771550),(1237,139103523545288),(1238,1135041812513890484),(1239,119861129502799),(1240,127008224493663),(1241,3481903),(1242,1445681871819423758),(1243,16980418746),(1244,125358554357967),(1245,981902378725531702),(1246,125908712865887),(1247,1094498968963268755),(1248,3383607),(1249,544999332492312632),(1250,3505129099475332309014),(1251,9150012935513577930774),(1252,777500098112323837167787278395),(1253,16980418780),(1254,3449175),(1255,3383639),(1256,9187577560622266253494),(1257,7302553858654636807934968194465862),(1258,4722789847626051534862),(1259,2810191),(1260,1117010367546572857),(1261,9335079442422691332250),(1262,3416445),(1263,9187573042176412975271),(1264,14315123807345938333762),(1265,16980418748),(1266,133606032556210),(1267,70729097265498520043225259),(1268,842270997189091467),(1269,120409073827982),(1270,986407080079573139),(1271,824241204979908742),(1272,102814740168794),(1273,96217603424395),(1274,102816082477195),(1275,113811198787734),(1276,2580791),(1277,1139547611231699122),(1278,4722636725238720937998),(1279,3383631),(1280,3416411),(1281,27506309415048039130251290),(1282,1139547611231748312),(1283,990912328639307915),(1284,8929260079443331440723),(1285,16911933499),(1286,70375052902448),(1287,68725785362461),(1288,126456320278589),(1289,133053390143549),(1290,138550142541870),(1291,138554169442365),(1292,13208413754460270542886),(1293,783706608773414958),(1294,16309330130),(1295,972895731307430035),(1296,1035923583082487942),(1297,76473745663678469782593736),(1298,16711983288),(1299,102816686727315),(1300,3481969),(1301,309521584070648513799190675530),(1302,1860019635412615194),(1303,94905289007684416478355482),(1304,3505133601425021083662),(1305,3449203),(1306,3383667),(1307,8634062630277010899082),(1308,209465555517496),(1309,563013731270230072),(1310,31133344988682524920258574),(1311,3121515),(1312,1914089222441615402),(1313,1661892041892446258),(1314,103366642786347),(1315,38690090848697360352739384),(1316,102816753819802),(1317,4722929484504072912944),(1318,316950433453554850310979813432),(1319,4722636731286236299290),(1320,3505147117172510924826),(1321,3122240455364105195389349438561857214248787978),(1322,2028404384168011861222355525255174),(1323,133605831123122),(1324,3416435),(1325,316950433453550335714759475250),(1326,4722636725238720970766),(1327,37782879894063338901086222),(1328,13651153631026661179442),(1329,503637179181652529255754080857739783372866),(1330,18136064235226508149735438),(1331,16643465271),(1332,1445688469694529562),(1333,4612113892831339560986),(1334,9150422825756194070571),(1335,4722875449006535180336),(1336,120960977617083),(1337,11437445227251558113302),(1338,14020088512500852293692),(1339,10335928343),(1340,13208332681418425950255),(1341,284757342233196325944452268058),(1342,31435871654542306642804758),(1343,14020592919508079771708),(1344,309521584070567438007828676663),(1345,1441222257623359536),(1346,113643749955255696299327544),(1347,139102985822317),(1348,13577380161132188794897),(1349,792358097817877920942008238136),(1350,18136064262251954405949466),(1351,34760122461037761619271706),(1352,9187514494833246453960),(1353,1139544861848600780),(1354,1445686270402904086),(1355,3505151620222382448662),(1356,136903694131305),(1357,827013467077824878019646930958),(1358,990912328639144083),(1359,3481963),(1360,139104060407989),(1361,76473708765686722736128212),(1362,11585073225236054728730),(1363,9297942706013082640430),(1364,3416427),(1365,139104060145781),(1366,1103514963975757970),(1367,2535581007851665260734022372622370),(1368,4722789854223926706218),(1369,1612416766616289350),(1370,9298086821201158496334),(1371,100949106390483070995275783),(1372,120410550648986),(1373,1425457),(1374,986407079811612875),(1375,401455),(1376,113643491664804369251631160),(1377,14020088508102268911676),(1378,3023191),(1379,9298001285247925584026),(1380,9298249004114326233178),(1381,8412683686994054316182),(1382,8486470663288824971407),(1383,8486470663288824971398),(1384,118211393167510),(1385,1094495120404332698),(1386,13577366650333239574576),(1387,3449191),(1388,120410282213530),(1389,1026942225773961416),(1390,129207314825421),(1391,118211594215559),(1392,8412710711340798935190),(1393,936862535503896711),(1394,972895728220422279),(1395,118211594494102),(1396,120410617782426),(1397,120406590775438),(1398,125358889951436),(1399,968389382498336903),(1400,68916889258322026401718422),(1401,136904500256972),(1402,136351858458797),(1403,1026938926232289430),(1404,1090000867967975594),(1405,1026942225236975816),(1406,76171514204269013838266580),(1407,113643749955257344492765209),(1408,930969599781064652067789275161),(1409,136903694032953),(1410,911162558709718156508953706535),(1411,4665484110048478835620641764368518),(1412,8486326530506415587462),(1413,125908712800351),(1414,21270183513565901537836806884918157372),(1415,9187577545778120958135),(1416,16616688732438838669006218255830958086),(1417,139104597278893),(1418,1117012568180719711),(1419,8043708237934213775455),(1420,9298280542513307254996),(1421,981897980679020598),(1422,119860592631832),(1423,134156726853683),(1424,1094477526070509718),(1425,119861130412127),(1426,626468390451556083745957675180),(1427,125908444364895),(1428,7896134285344537362527),(1429,1094477526070542490),(1430,1666466560019808338),(1431,9335169527061367455961),(1432,1053959974374162527),(1433,117661569376272),(1434,963883581632667694),(1435,117661569515615),(1436,120409141239978),(1437,981902372282785819),(1438,981902378188660782),(1439,119861129502744),(1440,275403362140743659682734986254036580754165827752828943),(1441,129207314784410),(1442,940872212958198064136441004061),(1443,1121530462131003561),(1444,119861129642079),(1445,134705007009964),(1446,963886330949066886),(1447,73450324125320197769977990),(1448,1094495120471548054),(1449,563001634427650090),(1450,1139539913039519898),(1451,130306826453197),(1452,1094498968963555482),(1453,139104597270716),(1454,1121530462063894697),(1455,136905573990569),(1456,1094498968359362743),(1457,4612231017210527285304),(1458,38689094629935189986861085),(1459,4722848418613416312911),(1460,136903627784342),(1461,8634067138824709456076),(1462,175930249510941),(1463,120960976576587),(1464,120409141239986),(1465,76473745623141674552754376),(1466,13356005721448725102666),(1467,9335151508263737663692),(1468,134702725243050),(1469,842273746773524627),(1470,1040449725315375251),(1471,27918336094),(1472,287236849347507371761057022026),(1473,940909693458729988909940834361),(1474,124806851911818),(1475,1099011914909311159),(1476,134156727762995),(1477,28455207006),(1478,8966158070098450620623),(1479,76473745663674071132086487),(1480,4612194984016132948048),(1481,8966176068551893532811),(1482,4722789854223926640666),(1483,4722929496601989464156),(1484,118761685926071),(1485,15680308985535077679152),(1486,1139544861982884040),(1487,113809789468811),(1488,11843386224800560807996),(1489,3514711),(1490,68725785452592),(1491,14765719633),(1492,8486470664938361307336),(1493,13208413754460270772294),(1494,15906570445),(1495,73148129640483477639520461),(1496,4722789853673566847002),(1497,145657470096019569166547312004427082432546),(1498,70375052869680),(1499,118761685926023),(1500,119861331779735),(1501,282281160218219458583758716934),(1502,76171514204269013099806900),(1503,8486475169637500305608),(1504,9187577553475574882504),(1505,136903963369680),(1506,8486331036855090659496),(1507,70730278001249820706291850),(1508,37783101295544413486030865),(1509,616559428347343398083389521968),(1510,950360688727310483),(1511,1121529913046130869),(1512,1139547611231781084),(1513,2941275),(1514,4464621029226359226415),(1515,1139547610359202005),(1516,8412701700842472407194),(1517,1058466323049701515),(1518,517286691759710441107412338424200550645786),(1519,623997044361362754161677336743),(1520,14295900366),(1521,119859250946183),(1522,1094478076094898330),(1523,8929034874177625145458),(1524,4612231017759880208409),(1525,1139544861915447469),(1526,1040450275608510671),(1527,118761551716558),(1528,4612231017759879962649),(1529,896316943107276935),(1530,827009236169686802115452338255),(1531,1441214006856900633),(1532,38689094629935189449990173),(1533,133603012305043),(1534,4722875446807511892016),(1535,37783101309055213106495517),(1536,104575551798932480008347677),(1537,120960977158227),(1538,990912328639324365),(1539,972895730300936330),(1540,972895730904776839),(1541,9039481125595769438268),(1542,1040449725516931207),(1543,2170475350252355925755882562535503),(1544,34760122461037210118594582),(1545,70375052902456),(1546,37783101309053011734274065),(1547,1139531116543705242),(1548,13318846477486608433158),(1549,846779546028163211),(1550,120960977551547),(1551,9335169527061367455956),(1552,103366642786331),(1553,3039579),(1554,118211594018951),(1555,76473708765677925569274061),(1556,2744641),(1557,13466573562360965169186),(1558,1121529911972421813),(1559,114852675792886373922201692),(1560,8929206035155875692742),(1561,103375480398456633684475911),(1562,3793191915570621799613903627534350),(1563,916177787583101432530488442964),(1564,6775141880085588885621298107613254),(1565,118207567044679),(1566,1630361895557636173),(1567,1040450275608510665),(1568,76473192009122789901680778),(1569,76473524199153047258488986),(1570,1135043461982617789),(1571,4722888963654916227154),(1572,1089975025887764626),(1573,73146911988722182323912850),(1574,8929066404872709161106),(1575,8412683688093364576391),(1576,1396214294534086678),(1577,226507985715248),(1578,8929215044004330766538),(1579,1090000317138518221),(1580,101167351947411),(1581,11806479223655571611689),(1582,1121530462131069129),(1583,73148646126798443791212718),(1584,213862662848611),(1585,76473708765686172980248776),(1586,599233709292125307270466224332),(1587,4237577170420660731499775367793933014593404962),(1588,136903627743435),(1589,1089990971021205705),(1590,8929264583050610270409),(1591,138553297944777),(1592,1666447868389384242),(1593,576512433309745181),(1594,8929206035155875651785),(1595,1094477526137757862),(1596,136904768422005),(1597,2150183021712667094620374800023562),(1598,127008090284167),(1599,623997044361353740367232049351),(1600,972895730502123655),(1601,8929061901822569136274),(1602,1089998115900416135),(1603,136905574121529),(1604,1040450275608289415),(1605,76171514204269013838307544),(1606,1441222257891827768),(1607,175930249535536),(1608,1139547610493149365),(1609,1139539913106481325),(1610,1139547609687875765),(1611,1441220604195102737),(1612,8929070911221921120426),(1613,76171514204266814009647305),(1614,20106601897586539520666268628722851846),(1615,2028384577127457100133599765872650),(1616,1135041812513849533),(1617,1121523865061089449),(1618,1121523315305275561),(1619,117109666349102),(1620,623997044361362754163825082568),(1621,15089945614031377539106),(1622,297140974714950986839901093940),(1623,1026942225639629000),(1624,1094493471136735379),(1625,1121529913046376658),(1626,1094493471136465043),(1627,133604757094517),(1628,4722911475605470642232),(1629,134156727894067),(1630,544759813907237043329574289551),(1631,13208332681419164295238),(1632,38689869249053503781265430),(1633,13355924648406880313355),(1634,1089990971155439762),(1635,1040450275608486035),(1636,1544798451580682290),(1637,1666466560019677234),(1638,76473708765685620539818156),(1639,12618090910408166268950),(1640,12618090910408166268998),(1641,4612231017210124402744),(1642,1116992766971658265),(1643,8966104026902922125513),(1644,9187568545176204550346),(1645,1058448728716075162),(1646,100059182407697),(1647,94018647244934),(1648,995408229805039670),(1649,114852675792881974466011165),(1650,2535600816102142132265419658395682),(1651,14020088508100255383581),(1652,1058448728715903115),(1653,14315123789751940145186),(1654,13429788193594314203180),(1655,1441222253462593561),(1656,102816485294234),(1657,819754099772031030),(1658,133605831155925),(1659,981904030141407378),(1660,1139544860908757171),(1661,282280555164959807612756787240),(1662,120960977551507),(1663,842273196279382070),(1664,1094478076094660755),(1665,139102986313901),(1666,1121529913046163637),(1667,103366643761299),(1668,1630433364417462314),(1669,35063091988392191936053318),(1670,1950085030084952078),(1671,138551150141612),(1672,138551150141617),(1673,28714165179373609868795926),(1674,6899906535768877908119),(1675,3505133605823738855446),(1676,73148055835491134084399250),(1677,98416425255046),(1678,8966135548799832473746),(1679,28714165179367012799029270),(1680,69521315270132641979064454),(1681,1094498968963571890),(1682,1094498968963571893),(1683,16616688737389691836617105506075492358),(1684,73450582456316567458594962),(1685,8929066404873044705419),(1686,8412701704141543784598),(1687,4722614207239979999254),(1688,1364623676401860634),(1689,1441222253462552605),(1690,968391031765778567),(1691,34760122465543010514051094),(1692,986403781007851663),(1693,680119419028553752),(1694,1612398074918617126),(1695,8523422700980582056135),(1696,1666447868322136114),(1697,599232499111764944048062873734),(1698,1360149213027319846),(1699,38690238422652148917862429),(1700,13651113095330943262802),(1701,837731656990597167),(1702,13651113095329265180727),(1703,120409074057386),(1704,15369437304),(1705,1878064824006098994),(1706,1950085030084952102),(1707,11437499272096421175334),(1708,15369625702),(1709,4908912629093553817874680128938006),(1710,1445681871819456550),(1711,29922832695026112912244742),(1712,128107534688406),(1713,38687840089188797795139622),(1714,11142189231282564939793),(1715,15705333959),(1716,1121530462130905270),(1717,134706416558269),(1718,12802463769505168965646),(1719,69823878784448976383066262),(1720,1117020816129319062),(1721,118210788769881),(1722,616567590367932118753854750924),(1723,76170960549713329796145166),(1724,120410684416142),(1725,100615448510550),(1726,73148092724475682144600210),(1727,599229175598864247485581377675),(1728,117659959222411),(1729,824243403734728790),(1730,120410080493661),(1731,101167352037514),(1732,117656133484605),(1733,3505273217412187340825),(1734,103366643761291),(1735,133055739748507),(1736,9335169527061367193780),(1737,1139531665762648237),(1738,9298276039463032791218),(1739,986399381686542483),(1740,102816753819818),(1741,76473487157030168680571050),(1742,995415378779332754),(1743,1139544861848338604),(1744,1139539362880913579),(1745,130307833036971),(1746,792729753094504583),(1747,118209245298823),(1748,1089998668676251814),(1749,833262149740863630),(1750,977399329055998120),(1751,69823066965553753801965702),(1752,134156727500975),(1753,1053963822531436699),(1754,15237433987234829778958),(1755,968389380350853254),(1756,25577393810342749760629556947743772732714110763015),(1757,282281160255261575416230772770),(1758,100949253964441708053258310),(1759,55919534564749182701256838),(1760,96217066496016),(1761,73148055835466941607329927),(1762,968374534997622918),(1763,968374537145409671),(1764,950362337122140307),(1765,136903627686038),(1766,1067478470576758987),(1767,118210855911559),(1768,73146948904731627220058258),(1769,70730720754632786724634790),(1770,9298248997517256466510),(1771,8929278042715825545322),(1772,1135040155125456912),(1773,1139547611231781052),(1774,8486321992267675230262),(1775,1139513522210095274),(1776,842270998598467727),(1777,1121530463070388391),(1778,111225898316026438285582384),(1779,13577348635934797389871),(1780,1139540463399272636),(1781,9335174027362191507637),(1782,2810159),(1783,104576031423286146071388186),(1784,4908912642396202648349302899409043),(1785,4908912642396202648349303235002568),(1786,9335174026262411313352),(1787,15638143161),(1788,1508732266602610702),(1789,9187528014429429596364),(1790,1116994968142667834),(1791,1117010367546597430),(1792,9150242661980829327447),(1793,891813343278465159),(1794,134704335896755),(1795,76171514204269013838266574),(1796,120407731691654),(1797,1103483076057931942),(1798,986403780873633931),(1799,8597218685024632193230),(1800,1094503367748239538),(1801,8929061902373466046630),(1802,284755831186615783449415794710),(1803,968376736503939206),(1804,1121514518809747640),(1805,6936818041062713122950),(1806,1026942225773961431),(1807,8154438261760695328822),(1808,9298276039463032750258),(1809,73146875099735434166681735),(1810,563013731270197277),(1811,76169189346985196162318365),(1812,13208386729564038815782),(1813,981886983415644295),(1814,18777556488058129388781529378379333666),(1815,13208337187767973437478),(1816,224308023345251),(1817,981899631557959818),(1818,851281496925184150),(1819,74055635513298410416554126),(1820,599232499111751435999570624679),(1821,9298194954321929101383),(1822,69521204589668203077222534),(1823,15385147569556775731260),(1824,9187577528183787217046),(1825,1094498966211616915),(1826,133602945056915),(1827,788210208736362608),(1828,9298276032309361516649),(1829,69520023853914703256535174),(1830,828762946549137542),(1831,828762948495360138),(1832,9187523484988258820246),(1833,9150675058121249792105),(1834,9150639029324163661929),(1835,1116991675178483832),(1836,100615649910926),(1837,9298249001915302977622),(1838,13355924648408021327914),(1839,1103500670391722134),(1840,76171477315281164759933111),(1841,13651113095330339184727),(1842,1135043461781430389),(1843,76171477310752275358351477),(1844,71334150475618693384847498),(1845,465521978879489530049099808910),(1846,124806650757288),(1847,8412557571359201657000),(1848,68915413320611904489603206),(1849,1135041812513841332),(1850,1089984367172657233),(1851,1135040155125457008),(1852,75264044977220606186086603),(1853,9150675031733708955702),(1854,15705333935),(1855,5111783788315420777692592915284168),(1856,113643749955257346237980728),(1857,1094495120471548039),(1858,15680295474736128458800),(1859,1094477526137757831),(1860,68915671629080378624761991),(1861,111229772163807112736407569),(1862,103367622207080622914215958),(1863,101167351849095),(1864,136903225057464),(1865,9298262511619103187123),(1866,842270998262898835),(1867,76473708765685620539818161),(1868,968375087236792467),(1869,69823878640316744065187990),(1870,4612231017210527318076),(1871,4929066279031579845472555744329754),(1872,1000293335139089261252850286626),(1873,20771560760823302971371713670494355490),(1874,11437499272096421175318),(1875,1121521114201645228),(1876,1139513522210095258),(1877,1094495120404078731),(1878,121509927182360),(1879,9150148074291207790621),(1880,936862535504150679),(1881,66801232157986431163744407),(1882,66801232180508277658476745),(1883,37783101309055213106339857),(1884,995411529481052184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538128,get4 s2538128 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538128 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3aee3f485cf1d5d 0x1f9475ec3f51791 0x1e8c75d8afd0a4a 0x3ae423480e50fa2) (w 0x12fc3e4841b0fce 0x130457684c30fd6 0x134c3ec87df163a 0x3ae62588ead0fae)) (q (w 0x173475dc29d1c49 0x3b0630886171d7f 0x58409184f10f9d 0x173c17f89c70fce) (w 0x3b043f48eaf0b9a 0x32c07287e10fa2 0x1194233835106ee 0xcd457687eb1d72))) (q (q (w 0x130426187d90f92 0x1f5c58e84d3097e 0x3ab625887df1d5a 0x34ee22280e31a75) (w 0x1f32757c9b50621 0x3c3ef8013002a 0x25fc2e44eb98fbe 0x100436482d49d83)) (q (w 0xb5625684a701fa 0x1a860fc86a10621 0x1b2600a800f0271 0x54009800f1041) (w 0x5844334ec39162 0x1d144ba4ec59166 0x179c30947458362 0x39a60e78e689d8f)))) (q (q (q (w 0x22e2764c2351115 0x58453e4ecb80fe 0x3b36009801694fb 0x4c00a800f0dc5) (w 0x545f34ecf91c6 0x7e44cb83d897cf 0x35566aa863a932f 0x3b4643c816111fd)) (q (w 0x245a696c41b1a59 0x245a769c37706fe 0x383a76ac37306f2 0x145c059813b073e) (w 0x20f474189170b92 0x3b4c19a8caf0886 0x12ac5748d2d15a6 0x18fc5c54caf8836))) (q (q (w 0x7dc0268d269da7 0x256c6f34d2783f6 0x3574188495b842a 0x143c2e68b1e9daf) (w 0x266456b860512fa 0x9242f74b1f9256 0x3b6e10a83149db3 0x393a76ec2330511)) (q (w 0x101c6a64edf81b6 0x140c27f86109a9b 0xcfc1c488f89dc3 0x2e82771c3db07b2) (w 0x292a5d0c7250c82 0x19144864a4b8c82 0x15b43594ee58c8e 0x2ed61548bb49dcf))))) (q (q (q (q (w 0x15a426385930391 0x131e12785c88393 0x2a561538a9517ed 0x3ba627885630395) (w 0x1ea257ac14f15e9 0x1262775c63f07ea 0xbe417e46618cc2 0xbf6655877485f3)) (q (w 0x1782776c06113dd 0x384a777c26505fa 0x176c6dd4ef18b5a 0x14c43744dbb8b9e) (w 0x7e400e816a9de7 0x840b44ef583ee 0xaac151865882d3 0xaae5d288808547))) (q (q (w 0x3bd6328868d1de9 0x298a77bca9f0aa5 0x1e3c2ab4a63946a 0x1e3e4a2874305a6) (w 0x3bde2b68ef71da5 0x32c77cc0fd13ed 0x27044a28ea505a2 0x3f40964efb846a)) (q (w 0x3bfe110862a9dfb 0x277446485cd0869 0x190418986d51b62 0x164c463888105e2) (w 0x3c0615387d8886b 0x109221ac869086a 0x137a781c5cb14ae 0x138c6a04f058962)))) (q (q (q (w 0x164c6a0c8c7146e 0x32c07e812d0112 0x3bec75282d11646 0x27044a28a35127a) (w 0xbc432083130da6 0x231443488cb046a 0x165c44088691e02 0x153424c4435886a)) (q (w 0x28045ee4f078c4a 0x13045d74bdd93ba 0x75c0dc4baf865e 0x28dc25885490c4a) (w 0x2244c980bb0956 0x4b44fb869b011a 0xa1401080cb0c9e 0x1fec59d80ff0506))) (q (q (w 0x8a40f88823112e 0xb44167805101fa 0x1b544e0894513ba 0x1f6415383130da6) (w 0x190421a822910d2 0x169a0dcc88105e2 0x10d62938605150e 0x1792543c9b909bd)) (q (w 0x1a3432845e5885e 0x138c2cb88c49e13 0x1b160f686c49e17 0x12ac638c5cd18e1) (w 0x179c6d84f0d96b6 0x31ce1108c729e1f 0x233478786c517a1 0x23243da8221086a)))))) (q (q (q (q (q (w 0x6e44678597118a 0x1b6451486d71256 0x21a43ec82a70626 0x10d644087fb05de) (w 0x165c2c98d411189 0x3f459d812d0112 0x3bec7528aa50196 0x28d421a88cb046a)) (q (w 0xc4c36989c1128a 0xbbc43487d9054e 0x232221ac8810ff6 0x24ac30286c58a4e) (w 0x23344ec83130dae 0x18c446285cd0bce 0xbbc0dc88cf0b2e 0x350621a88810ff6))) (q (q (w 0x2a9459180fd1e19 0x251451a893d1df6 0x3c0411a83130da6 0x21a421a8d411196) (w 0x1fec17781b9119e 0x179c31844359102 0x3bee32388c89a83 0x2c8c6394435886a)) (q (w 0x130c3da85991192 0x6e446788810ff6 0x251455241b9886a 0x3bec0dc44358da6) (w 0x3c363218e808373 0x231a787c2151749 0x14e2788c8c50b1e 0x14e6287851306d6)))) (q (q (q (w 0x2312789c2151191 0x35743924f158b1e 0x15cc0aa86b29e2f 0x192432a86510e52) (w 0xb3c17982350466 0x5644a28743047a 0x1c9478b86d302be 0xd1a2b9c1b105e2)) (q (w 0x144c29783d387a6 0x1ca437784e70a1e 0x192432a86570ca2 0x270449182870036) (w 0x6a411a822b0466 0x358c75786d3035e 0x190452587251e2e 0x225c780816105e2))) (q (q (w 0x152446788231182 0x139e4348f151e26 0x15ca525cf011e2d 0x3c4c52581611e02) (w 0x225c27388c70362 0x213c43488231182 0x139e44088cf0372 0x6bc0af81591621)) (q (w 0x6c455845738352 0x195c718852c9497 0x3592296c2331622 0x3c4c0fb4ab182c2) (w 0x359627588c70362 0x17962db85e50b75 0x1964349877509ca 0x13ac2ae4e318ca2))))) (q (q (q (q (w 0x8c36285109e2b 0x3c5e05d82548d8b 0x248c29686c5050d 0x1b4c0d781a91382) (w 0x225c78983111dae 0x58432288231182 0x6c47898ed68a5b 0x584322852d0d8b)) (q (w 0x3c667898d628a5b 0x191478c82350a59 0xbbc3fd452d82c2 0x231a296c52d1e33) (w 0x2314322858f0d8a 0x213c46689d90a5a 0x1b1644088690372 0x15d424983d10721))) (q (q (w 0x1bd40aa86b30aae 0x2c4432a86570e52 0x1d0c11e893d05a6 0xc4435086d3128a) (w 0x3c4c11ec233046a 0x5642b9858f118e 0x230444b86c502be 0x14b446286451046)) (q (w 0x6e442788cd13b2 0x3c421e8c88110d2 0x3c4c188452d8a5a 0x6c416789450da6) (w 0x276432283d10a5a 0x21a40dc884f119a 0xf464408f191102 0x231a296cf0110d1)))) (q (q (q (w 0x231411e85759e2a 0x3b5c0b0815f02b2 0x21a441188c1112e 0x14bc37783d2847b) (w 0x2c4432b850f0a26 0xa1c6b280d1118a 0x6bc0d485731d5e 0x8cc4fd84e1047a)) (q (w 0x208c46088970452 0x248c4e0893310d2 0x8ce18886d3127a 0x5840d885751189) (w 0x21a41198d63059e 0x3bec18886d3128a 0x220478c852d0fb2 0x213c1e88f1309ce))) (q (q (w 0x6c478842338372 0x25146ab82cf02c2 0x3c4c18786d31382 0x3c644348235109e) (w 0x220411988cb1e02 0xa520dcc1b910d2 0xaec41242339b2a 0x6c4167423d8572)) (q (w 0xb3c055825a87a3 0x9c45ef425b85a6 0x9cc31743d39bc6 0x138c2dd44e784ea) (w 0x15141bf86148a5b 0xa5a297cc910be6 0x9142f7429782ae 0x182421885e28ae7))))))) (q (q (q (q (q (q (w 0x30ac2c045758c0a 0xece1d985808d43 0x367a2c0cf191419 0x2aa42ab46b38be6) (w 0xa4a362c4e316fe 0x233a377c26f04e6 0x2a6431042ab8556 0x35ec71189929533)) (q (w 0x2c460dc810f0226 0x2f7e3228f190629 0x384a615c2b70fb1 0x2cec5164d6382da) (w 0x6c431c83150da6 0x2cee615895a945b 0x2ebc2f88af3150d 0x230c5e8862d1857))) (q (q (w 0x8545164d658986 0x164442788c9118e 0x3b5e11087b49d5f 0x2974788c07f0f69) (w 0xaaa78ac2f10c82 0x3aba155c8c91dae 0x3abe1788b230b32 0x231c56a83f50f69)) (q (w 0x3c6e2cc85931156 0x177c063822f04d5 0x1ad43278041055e 0xe4c37886670d06) (w 0x58c28483bb07ae 0x2742d485290a56 0xfd477f81fb013e 0x1b5c178864100fe)))) (q (q (q (w 0x28a436989ff1266 0x1ed464786d90cde 0x231478a81af0352 0x231c2c8858f1156) (w 0x123441188c1112e 0x1b645148f1b109e 0x1352020ceaf191e 0xdbc1da8f150d6a)) (q (w 0x6c431085a70866 0x1042b68ac315aa 0x27745148f1b109e 0x225c64786d50db2) (w 0x123417886411182 0xaac4648ed71d5e 0x1602020c881119e 0x3b5c44088c90c8e))) (q (q (w 0x3b5c46440c79192 0x3c4478c8a5c84d7 0x3c6451642ab9156 0x16642c8884f118e) (w 0x3bfc3da43939646 0x1b642938a290777 0x13565ef88ab118a 0x232431c85910b1e)) (q (w 0x165c2cc84d48b03 0x56c12d44d58c72 0x24ac0fb84e30c0a 0x1b5c49989450f1e) (w 0xba42e683150da6 0x15ac2b886330c5a 0x165446285271676 0x18e40dc827b1182))))) (q (q (q (q (w 0x130c26a884f0362 0x160446388c90726 0xaac4408041018e 0x231c26a884f0362) (w 0x31c46486390b02 0x2c140fb42ab9102 0x1b64499878f1452 0x13560d883150da6)) (q (w 0x13522c0cc2b16b5 0x2314463856b1e32 0x16542c88d65109e 0xf7a26ac4c30b32) (w 0xf7e4658b111e16 0x179c7638b130479 0x164c1ef88c6847b 0xfb41c183d687bf))) (q (q (w 0x14245eb84df18aa 0x163c62b88c515e6 0x3c444ba81fb118e 0x149411e83df109e) (w 0x1d0c51a8a290776 0x1b4c36c893313fe 0x13544558f19062a 0xe4c26182ab119a)) (q (w 0x6e444088c31192 0x9ac06386390082 0x6c469889748083 0x8f674286d8818f) (w 0x9ae40485cf1019 0xc2a155c07f03f1 0x1e34173439383d2 0xc7c22d43bb85c2)))) (q (q (q (w 0x87418b43d78636 0x1fe226ac2a507bf 0xcfc53c45df85fe 0x17042e182a08c9f) (w 0x1a0e29f86168ccf 0x18523c6cbbd0c2d 0x1b4c16048819ad6 0x33543e84a2d927a)) (q (w 0x8545064b0594ce 0x1b2600986c89623 0x275259dc5e71069 0xbec0a049d582c2) (w 0x25ac18a82b50562 0xcdc6684bbd842a 0x279e4f382de97bf 0x29725f3c8ef17cd))) (q (q (w 0x1eb2615c21300fe 0x243a66ac7c50552 0x192a698c80705fe 0x2d9c4504d65842a) (w 0x15ea742c31f1132 0x1b1a6fcc1611bf2 0x41c3fc4eaf8452 0x13dc3014ed7915a)) (q (w 0xa7414c4f0b89f6 0x3c460fd831702ae 0x34c278ac13d1e05 0x3aa278cc31312d6) (w 0x3b32754c0131cde 0x2452766c00f002a 0x185278dc80b05fe 0x29b44834f1d8be2)))))) (q (q (q (q (q (w 0x3c7e17787a494db 0x2ed2790c36f1959 0x2c42791c645042a 0x3a4c30a4b118c8e) (w 0x1c5638a84949d27 0x3c9627681790279 0x144a717c1611c5d 0x2acc30b4f27867e)) (q (w 0x22d42b688b69567 0x219c15488ba9e53 0x33cc1548e569e57 0x3c00a86ea9caf) (w 0x543734f2d8026 0x251a797c013001e 0x3cc646888271132 0x20dc47488a3128d))) (q (q (w 0x16fe2df86129e67 0x185c3098e511359 0xcf619e8b74935b 0x241a728c1611c51) (w 0x3cd647c89031d02 0x22244468e811121 0x21fc4ba88b49e6f 0x22340d889029e73)) (q (w 0x352e6a5888c9e77 0x3cba79ec3a10285 0xcfc47d4f2f91d6 0x3b363dd8ecc9e7f) (w 0x1eda7a0c3a9069d 0x7ea7a1c8ad00fe 0x23643db8f43042e 0x3d1e79488bc9e8b)))) (q (q (q (w 0x3d2645e8f290c49 0x233c4668e5b0c45 0x3d3640e89fa9e97 0xa642358037159d) (w 0x16fe28a85be9e9f 0x242a7a8ccf50f35 0x24227a9c90f16c6 0x27ba7aac8930362)) (q (w 0x350a7abcc8302f2 0x3d662858c83006e 0x11a27a9cf531219 0x3c5844f5b86ae) (w 0x3c7384f5d903a 0x2ee42e24e718026 0x378a7afc5e70d16 0x10ec5b54f618bce))) (q (q (w 0x18c431985f50b0e 0x1df472f85f49ec7 0x85c4ae862a9cbf 0xa6401b8a2092bb) (w 0x2f1471c8e129ecb 0x240c73b844c9c73 0x15b46eb4f679216 0x3da62b68b969baf)) (q (w 0x46a796c8011e59 0xe7c7264f6b8016 0x3dbe56188d89edb 0x3dc672681791b0d) (w 0x106c0898a1d1a59 0x3dd62e185229ee7 0x1740498b7d13dd 0x2df6030809280bb))))) (q (q (q (q (w 0x32147ab8cc70f3d 0x22ea3cfc0e508ce 0x1f0a642c7c500fe 0xefc6d94ecb9d96) (w 0x32be27f8cae9b67 0x36f22bdc4d30af5 0x191c77f4dbd89a2 0x24a605989289dff)) (q (w 0x37924b5c64712d5 0x13245bb4de58c86 0x326e1968c9a96ef 0x14da71ac2731c69) (w 0x10dc5f7453789ee 0x327e0988c9e97df 0x36ea2bec4f90af9 0x94c7604dbb826a))) (q (q (w 0x1a8627c86a09d83 0x3b8a4adc64712b5 0x138c3c84ee3899e 0xf4e51283d28f23) (w 0x319a5dec6471779 0x13446f74c678c8e 0x17b62f68b769bdf 0x36ea5bbc3791935)) (q (w 0xbc45d04c9b89f6 0x133e2678e149743 0x1ea25dac6451769 0x160c0e447a98c7e) (w 0x36ee0308d7e8393 0x385607080db0271 0x22dc4598dd51269 0x24347b388fa9eaf)))) (q (q (q (w 0x10e41978bc69ecf 0x225a5e3ca37084e 0x3dde18d88a519a2 0x24344648e7715fd) (w 0x370c70b4f798fca 0x370e0728129022a 0x309661280311a31 0x21fa68cc4c309bd)) (q (w 0x1efa7bdc7af07ea 0x3df60d88f3b042e 0xe927bfc4e3099d 0x20321d2caf90b22) (w 0x2d8c7244f81820e 0xcfc46a4f839972 0x3e1e22c8ccf1f0b 0x15ea7c4c56d1bc9))) (q (q (w 0x321445d8f8b87ea 0x259a7c6c7c511fe 0xf5c44b496787ea 0x200c08388d487af) (w 0x379449789349f1f 0x3e46126813a925f 0x394a7c9c4770fc9 0x1f827c1ccb91f06)) (q (w 0x3d4a7cac8c508ee 0xfe436f4f539f06 0x181407986029f07 0x1d74339892b013e) (w 0x3e5e1fa862b0ec6 0x30f421985d7128d 0x3e6617a8ce30c42 0x12aa7c1c3f71f05)))))))) (q (q (q (q (q (q (q (w 0x2bb45df4f9b8836 0x358a7cec41b15ba 0x2abc1b64d638296 0x259e10b896686db) (w 0x3dd66fb8f750535 0x22b261fcc3f0669 0xf8c26f4f9f8972 0x3e8e06186889f43)) (q (w 0x2f524f6c0df13d9 0x80c5bc4fa5856e 0x36c47308e2118ee 0x2c82101c24f09e2) (w 0x166a7d3c24f12a2 0x2c227d4c3a1073e 0x2aba7d5c24d01be 0x39327d6c8331142))) (q (q (w 0x320a7d7c13d1cc2 0x2dea7d8c29b0176 0x12b24a8c24d12a2 0x19c5c38f030c52) (w 0x2e4c17082e709da 0xb8c1818ea89f67 0x3ece1278fb29f6b 0x3aa67da81bf1d51)) (q (w 0x29727d9c0111f65 0xb9c17081a705d2 0xb8412681389f6b 0x93c7814fb785c6) (w 0x44408686ea9f73 0x3ef628584aa9f77 0x1b9a6aecd5d0629 0x350a7dfc111021a)))) (q (q (q (w 0x35ec4f74fc18b5a 0xbf42ba4fc3821e 0x1814189831704ce 0x320c14c85ad053a) (w 0x28645d5815709ea 0x24ac133c527123a 0x1d643ae86dd1246 0x4e417342fd8ec6)) (q (w 0x2244bd475d8276 0x3f1e06d89f69f8b 0x1bca4dfc251137d 0x22e27e4c10d0222) (w 0x10dc71e4fcb867e 0x14b271ec4290656 0x3f2c47e452d880e 0x2b3a7e5cccf08b2))) (q (q (w 0xad41ef4e3d9c7a 0x24f43698a8a87bf 0x19c0088d7e9517 0x3eda7e6cb391f6e) (w 0xe846bf4c1b9836 0x17c4bd4fb78022 0x3f4609d8c409f9f 0x350a5e6c0bb1799)) (q (w 0x9c467c4fd38a16 0x33e6030812c84e3 0x34f27e1c1131f85 0x11147e14d3d9246) (w 0x390e05b8e429f87 0xa5a7eac4e31cb9 0x3f3c59c4297853a 0x255c1684fcf9f9a))))) (q (q (q (q (w 0x1b6e36d86cd0626 0x26c47ebc4831911 0x1fe4528887e9363 0x1041148fd989a6) (w 0x3847edc29d0536 0x26c408a85951ee2 0x3400581791fae 0x38dc30a49b181fa)) (q (w 0x162618385889faf 0x130c5b983fd09bd 0x3f5c15c800f0b12 0x2c2c881cf15e6) (w 0x88c0068c8302e2 0x73e2cc80e1011e 0x18bc47b865b110d 0x238c40088e7060a))) (q (q (w 0x544280885511d6 0x2ebc0e781530a06 0x16644d880fd1576 0x26e457141cf8b22) (w 0x172c14d8a57094a 0x16264d8859109da 0x350232dc639149d 0x196c1748a0b0986)) (q (w 0x3ec04c811e949f 0x32b414e846d04d2 0x149429486130c22 0x2b541da84330b9a) (w 0x28a456186210b4e 0x1b6433e89dd0cea 0x15b418a86d50dae 0x2662fd863905fe)))) (q (q (q (w 0x9a658983050c61 0x16227ebc5e70986 0x164427685c70a06 0x26444945899362) (w 0x222c3fa87d30f5e 0x293c446887d1112 0x2aec7eb85890452 0x13b40e785ad179e)) (q (w 0x26c407e80e10b22 0x14ac59b40998b32 0xa740a0803d0326 0x6bc0d482950caa) (w 0x1b5c11482310472 0x84c18a865b1aba 0x207c45c87b305de 0x225445987f910fe))) (q (q (w 0x55c26987d7115e 0x3431c8c830082 0x3844d880fd0032 0x15a20e7c099166a) (w 0x171c25285cd14fe 0x294a118c6390b96 0x11242288073075a 0x13842ac851303de)) (q (w 0x22f459882230462 0x69c0d881af060e 0xb4c76187d71fae 0x55c0b8829d0572) (w 0xa544a2892313ba 0x1b4c36a86770536 0x293c69986db0452 0x207c17787b31576)))))) (q (q (q (q (q (w 0x225445987f910fe 0x73c02084d3115e 0x3f40058639166a 0x6be04c80e11362) (w 0x8842698a4f10fd 0xa6c1148b370082 0x6bc59981751906 0x3f4006809901c2)) (q (w 0x277454c81f28133 0x15b418a86d50db2 0x6be10a863905fe 0x45404c41cf89c6) (w 0x32a45d68de88133 0x3464141f3866a 0x8c416c829a8463 0xdc1a98ee103e6))) (q (q (w 0x119c74184690822 0x26c404c80e70906 0x26ac6d9834e8133 0x8c65eb89b909be) (w 0xa6c306895515c5 0x3a246c34239852a 0x18c4319860d0b0e 0x1364579823905b2)) (q (w 0x2ffc467823109ba 0x26c42cc8abb1692 0x231c3fd88bf137a 0x1cbc04780410b22) (w 0x26404b8b230016 0x10a421d8bc08463 0xdc1a98be31642 0x120c23384691dc2)))) (q (q (q (w 0x26c404c823101ce 0x36146714099801a 0x88c0f7856b0ab6 0x69c79c8b4300e6) (w 0xbbc532893313ba 0xc1c45e86d30daa 0x84c16087f910fe 0x134c7eb800f0452)) (q (w 0xa6c59a8b271666 0xa7415c82bb1906 0xbc046808f0082 0x38409680751d1e) (w 0x264006800b0c72 0x251411483d08463 0xc540ab86d30536 0x11460d886391aba))) (q (q (w 0x12b22c4c39515e5 0xf8426f472f9cf2 0x17547514955895a 0x137c0ad84b10c46) (w 0x225445c88bd1166 0x169c77f836716ee 0x2bcc70385250a8a 0x2c9c31c8b43166e)) (q (w 0x2f1a4d8c12f1666 0x26c2527c00d0016 0xba41818a4f0b1e 0x28a40fc81a71672) (w 0x1b5436c893313ba 0x3c18b8a310da6 0x2cd455d8b271666 0xa7415c82bb1642))))) (q (q (q (q (w 0x3a3c017808d011e 0x18e4070812d00ea 0x2b62118c2310132 0x10441a9833518d2) (w 0x120c23384691dc2 0x8c604c823101ce 0x2c591808f1b05 0x26c611880970132)) (q (w 0x120c23480311b05 0x8c404b89b101ce 0x1f5a04cc00b0132 0x2cdc11082318366) (w 0x134c45d84d31166 0x26c659980990082 0x3dc2527cfd90081 0x3f44d881791fb6))) (q (q (w 0x26c6070800d0016 0x2d6c32a8ea11179 0x14407f81a90302 0x299416183050b9a) (w 0x91410989c3149e 0x2cd423b82ef0452 0x1fe414e829b1906 0xbc04687d715ea)) (q (w 0x26c409680751d1e 0x22bc44a887f103e 0x3402084d31176 0x2ccc07080990032) (w 0x26c617784508353 0x12ac532cbef084d 0x2ce418584c314ff 0x1b4c49981f9034e)))) (q (q (q (w 0x2c8459a82c10426 0x23414e8a4915ea 0x4b403a8e8f005e 0x3431c81a9022a) (w 0x6a659980e10132 0x240a534ca691a65 0x241c47c87e30366 0x201c0d987c89533)) (q (w 0x114450882ef1016 0x22240d987d295b3 0x2a6456c8891111a 0x4540208abb15b3) (w 0x6cc42d4d85825a 0x217c42b87cf1576 0x10404c85911b0a 0x6a4047812d022a))) (q (q (w 0x6a42cc859501c2 0x24540d987ea8353 0x138c3c786d29b0b 0x202c48882ef1a66) (w 0x6c4534478f8c72 0x111c2248d0a94d3 0x39867308e86888f 0x18cc6c38af50609)) (q (w 0x2bb456d85f916ae 0x287456f847d0902 0x3a0c692812316c2 0x6a404c800b0836) (w 0x11a42088c4e9a4b 0xfaa73ccaed176e 0x11a44bd84dd094a 0x39c1ac8aef011e))))))) (q (q (q (q (q (q (w 0x4544bd44a58352 0x340ba808d1906 0x12942cd8ea181ce 0x34962768d250352) (w 0x2022751c2ff19a5 0x2032761c88f14a2 0x296c7ecc89314a2 0x1e3a52dc6391d86)) (q (w 0x241c536885f0426 0x1e3e3e2889111fe 0x244c7658a5f0f85 0x1fd2761c88f120a) (w 0x28546694fdb85fe 0xa627eec85d10c2 0x106c27485231bee 0x5e46068c8906b6))) (q (q (w 0x34960d480e71a4a 0x106c56e8a1d1cf1 0xa7417483109bef 0x69c64182991672) (w 0x1aac0fd81f902ae 0x1fc77f87630dba 0x23ac3dd88b10a4e 0x18e4479885511c6)) (q (w 0x2aec2528099001a 0x39c6928df71d42 0x282c32d4fdf8352 0x1f4c15b8a5a8cb7) (w 0x376252dc65b1122 0x3d5c30381fb00fe 0x24ac36989331fba 0x2aec31c83170dae)))) (q (q (q (w 0x217c03f8a309eaf 0xa747ab87c51176 0x11b452d8229052a 0x3d64641846902ae) (w 0x318c07e81150802 0xca41978b4315ba 0x3a8455d8fdf1cf2 0x37dc04c800d094a)) (q (w 0x163c0d480e71a4a 0x327430441a99a4a 0x1b5c491892b0a1a 0x24c41fb83f90da6) (w 0x18e4293822117fa 0x138c5a484a5856e 0x13b435c8fb91196 0x23344d78019001a))) (q (q (w 0x2cfc3da88c10132 0x360c5f18591118e 0x25c0058b23011e 0x6a459185950352) (w 0x11a42098c4e935f 0x3d7252dcaed176e 0x2c8457a85ef02e2 0x2f8c743824f1cc2)) (q (w 0x264047859912f6 0x313e4d780e70352 0x6a45f1cbe312f5 0x13444594c9d935e) (w 0x2c845f14d2591aa 0x313c2cd8175011a 0x13b44d780e70352 0x34d42148aee97c7))))) (q (q (q (q (w 0x39c2cd8c4f801a 0x309269ac1a9135e 0x36ac0074c25801a 0x371c57a824105ba) (w 0x25ec64e8d351c9e 0x340058be3184a 0x26bc07381a90132 0x313c5c38c9c97c7)) (q (w 0x2f8c2818b0b011e 0x26bc07381a909da 0xca42c18b9c97c7 0x236426888b69a6b) (w 0x2f5401b8d729bef 0x327458e8b21056e 0x26458a89af01ce 0x11b45ea4d738352))) (q (q (w 0x3a3c018829d08d2 0x2c54194817d1ae6 0x296c2c88df70132 0x35ce0d489af01ce) (w 0x5d40468b211939 0x6a42c88d251ae6 0x35ce5f189af01ce 0x6a46b985911615)) (q (w 0xcbc2144d7397c6 0x11b42b58bb7074a 0x24ac5148ac11bca 0xb7418b86d70db2) (w 0x361c14d8abb053a 0x25ec64e8dc30b26 0x309458a8d251bee 0x18e45f18d73189e)))) (q (q (q (w 0x6a404c800d0016 0x1eda04cc9af01ce 0x13445644be389a2 0x3dd47b84ac99baa) (w 0xd6c0bc80e70016 0x6a4644847d0852 0x26bc04c8c0d001a 0xe7c04583ea8133)) (q (w 0xb0c245814306ea 0x1c1a0d4c2750c1a 0x18e437389a5185e 0xf4650583d086eb) (w 0x4924d7ce270fe9 0x195c12f86e900de 0x1ec0ad80ff0d5a 0x25d41e881f705a6))) (q (q (w 0x210c4848a0b1eaa 0x218440688f51152 0x282c51d89010f8e 0x10422b8471135e) (w 0x1b4c4e789451266 0x18e418b86d50cfa 0x4940df8b2a824b 0xdd4024801303a2)) (q (w 0xaec1b386d513ba 0x1b3c19a8337062e 0x127c75683eb1576 0x4ac25884c30982) (w 0x9d40d484df024e 0x26413d8639053a 0x26e406d80cb0b5a 0x10042e385cd14ae)))))) (q (q (q (q (q (w 0x17e2092c4ed0b96 0x12b426184d913be 0x2f14704814b0292 0x26409282931eda) (w 0x13b42e38a5701b6 0x325c4c783d0824b 0x56e3e289151122 0x11dc18b870908ad)) (q (w 0x217a0d4c639056e 0xcdc54c81a902b6 0x3ab426c83eb0c2a 0x26e420085c10986) (w 0x2d6425784ad1576 0x104089839f0116 0x8a4127813b051a 0x32c2768099024a))) (q (q (w 0x2ae41f5412581b6 0xd8c089839f0116 0x4920adc32d105a 0x26406d815b0b32) (w 0x56e0898b9e824b 0x56c04c813b1611 0x13b44df81250b32 0x35ec2698820824b)) (q (w 0x3ca431041a98132 0x2f3c7eb89dd117a 0xbbc69988bb0daa 0x1f5c3fc887f0366) (w 0x18e402084d31166 0x2cdc2768b330442 0x70c173425f824a 0x171c2e6825f06c7)))) (q (q (q (w 0x26fc0d481130b36 0x2bca1bac12509da 0x22ec30a84d90806 0x173445987d70366) (w 0xa34020825f09a6 0x2ccc1108375049e 0x13b44df81a90226 0x97e0928b37164e)) (q (w 0x27ca1bac1250b35 0x97c1ba8b290226 0x26427689bf024a 0x1e7212fc591024b) (w 0xa3452985c70892 0x184430a8525053a 0x188c31285cd0aee 0x2bcc49189dd0cea))) (q (q (w 0x22ec36986d50dae 0x1fe40d98a0b191e 0x207c459887f117a 0x88426988af112a) (w 0x12c42618ead0082 0x2d0c2568b931666 0x6a402483a10226 0x2c9c31c80cb01b6)) (q (w 0x9442c98b088353 0x266c67143758132 0x22f43fc856b191e 0x170c269856910fe) (w 0x2c2425884c30082 0x12b45c9805f1232 0x44c09689f3095e 0x6a41ba8b290742))))) (q (q (q (q (w 0x18e4092825f166e 0x386419a41258132 0x130c26084bf0f36 0x2641468f6d094e) (w 0x106c2e589bf143a 0x4ec2608a068353 0x287404c81a91596 0x6a620d85cb137e)) (q (w 0x2640d480e5159d 0x2bb45cc41a98836 0x28740d484ed15ba 0x102092c1250836) (w 0x164427680db1f72 0x1020d4c0971646 0x6a404c85991f4e 0x328a0d4c0971646))) (q (q (w 0xadc5fe425f8a7e 0x3940d443758a4e 0x18e41ba4449824a 0x17e64d584de86eb) (w 0x172a356c47d0d9d 0x367a367c251083e 0x1c264d58151060a 0x1fd44458bff1125)) (q (w 0x1c2432d888d1106 0x8a412285c109be 0xfac5848abb08ba 0x385c56885990b22) (w 0x22c4bd806501fa 0x4940d486cf13de 0x11a232dc4490132 0x1c2626d84dd1f42)))) (q (q (q (w 0x224448389b11015 0x284415b813e8f3b 0x227c3f088f91112 0x26c4403498f905e) (w 0x263c497888d1206 0x13641e5856b0f3a 0x2b2c2e6846d0906 0x2aec50e85c508ce)) (q (w 0x16642c8865b02fa 0x385c03280590e12 0x1b3c4f7808b12f6 0x16b404c827b0c72) (w 0x4940d4844915a2 0x2fec35685c88cb7 0x1ab6128841f1962 0x196c384c59109d9))) (q (q (w 0x24c478f87ae8cb7 0x166c4fa879d8626 0x1e0c36e892f8c72 0x2c5458e82b71582) (w 0x37dc692846d0906 0x6a4567841f13de 0x49432d80990892 0xa646d582c28f07)) (q (w 0x1b4c4918a1902ae 0x15cc58a82b7125e 0x27cc6378d7500c6 0x137c2cd8ead0112) (w 0x27bc2098df71a4a 0xca419b8acf083e 0x1e0c23483611ac2 0x4940d480990cb6))))))))) (q (q (q (q (q (q (q (q (w 0x3e940be47838892 0x11b42418481162a 0x55c57a8298925f 0x248c3178a19060a) (w 0xc5c6f286d30ad6 0x35d458a82b705fa 0x31bc1948d610c32 0x11a426f833706c2)) (q (w 0x170458e8abb125e 0x164c7d38b09048a 0x104c6fb8d250c72 0x11240d48acf083e) (w 0x1e0c092865b0132 0xd8426e8468848b 0x11240d482451306 0x916092865b0132))) (q (q (w 0x170c2de8db11611 0x11240d48acf048a 0x496092865b0132 0x2a4a0d4c24d1881) (w 0x4646bf4245955a 0x16646a144498022 0x196e6be84ae8b87 0x1e0e1ba846d174d)) (q (w 0x105656884151595 0x129c208845f150d 0x89611284a6925f 0x8544c4498f8822) (w 0x277e2cc850a9363 0x24bc25681190b85 0x272c0088099073e 0x7b47b1492f8986)))) (q (q (q (w 0x104460f858d029e 0xe02503c4c316d6 0x150e2a18a578086 0x129a55cc4831dc1) (w 0x10046a44acb8736 0x2e662408c749727 0xdd430282211bb1 0x2f3e2938639056e)) (q (w 0x30365eb89b90bf1 0x2d6a612c3e308c9 0x2cbc0a781ed0efa 0xa042c64c758986) (w 0x2ebc2618b2f18ea 0x329c0938ad88503 0x18e42cc89551576 0xa0402084df1372))) (q (q (w 0x2b6626189cb024a 0x2556261811512a9 0x2b6220cc10f0831 0x1644092828112aa) (w 0x360c1f289ee92ab 0x11140728fc3125e 0x25541f2c1250132 0x137c1f08c54925f)) (q (w 0x2ebc4978af317ae 0x130c4e5812507ca 0xcbc1e08c5487cb 0x196c0898b28925f) (w 0x156c2c6495599fa 0x25545978c75125e 0x26409284c307ca 0x307c2ad8c6495b3))))) (q (q (q (q (w 0x2b6426f83bd17c2 0x49426183e512aa 0x134c45d455b8132 0x3bb263ac8cd15b3) (w 0x2b3c09684ad083a 0x28da64bc0e51f86 0x2ca4306810f179a 0x315c1e0839b0c5a)) (q (w 0x130c4aa89cb15e6 0x36c5754c9d8132 0x164c575cb290126 0x2f5c1de8c650742) (w 0x25542ad8c9d09be 0x26426183e5192e 0xb0c72643e5824a 0x3ef22adc1470286))) (q (q (w 0x2642ad810f1f8e 0x111c4934c9792c2 0x15b430f852709c6 0x1c1c37186e50b9e) (w 0x269437389930de6 0x142c69c44478c72 0x36c0878fc7025a 0x44c1cf865a924f)) (q (w 0x2644938447193b 0x12c409283e50b22 0x136465e4447992e 0x4b44f7850b13da) (w 0x3947e1815b13ee 0x29fa223c099088e 0x111c5948113024a 0xef439e4c978132)))) (q (q (q (w 0x8c445d4ca78652 0x3e5a118c4d31166 0x22ac3ec85271cb6 0x88411888c5119a) (w 0x43c09680751666 0xf94092863901b6 0x3f3265ec447166e 0x52c0a480410616)) (q (w 0x136c11085430462 0xd941f2812509b2 0xcd40898b33166e 0x2ca464b84bf0982) (w 0x111c5938099197a 0x52457a8e4a992f 0x350c5848fcf1a1e 0x2b3c20e855b1f8a))) (q (q (w 0x111c64b80e51f86 0x111e1f281250132 0x50c50d81af1e59 0x16645798145028e) (w 0x1b94271882d175e 0x1b9c37185910e0e 0xf940928099134a 0x20620d7c961088e)) (q (w 0x1d0c32d8ee7022a 0x2b0c35e87890706 0x15b42cc8a1b05fe 0x1bac27185910e0e) (w 0x1b9c38386e30dca 0x1bae2588591134a 0x49404c81af193a 0x27ba0d7c92707ca)))))) (q (q (q (q (q (w 0x394241815b13da 0x6be2238099035e 0x138c79482ff0d79 0x22cc45c88bd0ff2) (w 0x1fec5e488ce8d7b 0x2cc435e84d307ea 0x196c25883830742 0x196e0898b370956)) (q (w 0x196a35ecb7707fd 0x38345798e070a4a 0x2ca40898b3314ca 0x2dec7d8465b964e) (w 0x24c2c98207146e 0x4406d810f025a 0xf9409280990cb6 0xd8232dc1af088e))) (q (q (w 0x3b84234841118fe 0x196c0728483159e 0x2641f28447035e 0x1e0c7d241af824a) (w 0xf962cc8b3d042a 0x111e0b1807b13f9 0x17d46cf84a505d2 0x8540a581490f6a)) (q (w 0x2cf426481111d52 0x18e42cc83e50082 0x23045a489bd079a 0x232c2c888c709c6) (w 0x2cfc46686b9024a 0x1e421f2c1af012e 0x1ae42cc8b3d1b12 0x231c09288cb1692)))) (q (q (q (w 0x268c04b88cd0b22 0x2c1a1f2c1af07ca 0x196e579848909ba 0x3aa432d825f1819) (w 0x3c4c3fd8bff119e 0x16640208b3d0222 0x2d2445f89bd0132 0x25c0458591118e)) (q (w 0x254212fc3e5035e 0x264c020810d1f8e 0x25c12f8d7b0132 0x2dc4bd425f835e) (w 0x16642358b0907d2 0xf96072809913be 0x240447e8a1119a5 0x2641f289ee87d3))) (q (q (w 0x32a21f2c25f01ca 0x385c2e1465b8876 0x3941f280110116 0x97e092809904be) (w 0x2b021f2c6390f39 0x248c29385111876 0x170e36b892b0da6 0x2e414d820712f5)) (q (w 0x2b3c71e80bb0a16 0x6bc12f8b2301ca 0x100a092c099024a 0x97e57581af8226) (w 0x2fc2201c2ff1385 0x22ec3eb87f90b9e 0x10426988b9117a 0x10423b8ad88f07))))) (q (q (q (q (w 0x37c69047838f06 0x21fc26888828f23 0x237c26888bc8f3b 0x21fc25c8ce2905b) (w 0x26d2493c8ad0ff2 0x4924b0c96b042a 0x16b453f49df8b2a 0x114409f80db024e)) (q (w 0x22ec43f82b705de 0x225440f87d70ff2 0x9ec31c804109a6 0x2ccc1108b230a0a) (w 0x2cc42cb8b35166e 0x2992228c1250b1e 0x329c1d380671656 0x12ac2568bef12fe))) (q (q (w 0x165c2c78451022a 0x97a228cb23024a 0x2c8c09280990b2e 0x137c2288af304bf) (w 0x2e824fec9df164e 0x21fc45e82b71e52 0x286e02084d31176 0xc2c5a587510ddd)) (q (w 0x20e459582e1037e 0x4542c78597049e 0x3d2c2698f489073 0x2c8c26184b10c72) (w 0x20e47e682e9133a 0x2cd410a8a1b022a 0x26431c85970b1e 0x130c2588b37024a)))) (q (q (q (w 0x27f44ef8ead1646 0x1fe4177813e933b 0x134c4d78895103e 0xa7455d8b31166a) (w 0x165c41c80410b9a 0x184430b85ad0b1e 0x2674244853b15fa 0x130c26084bf066a)) (q (w 0x9ec31c89fd0962 0x2c9c59181250a0a 0x55402a413f93be 0x3e0c35a87290de2) (w 0x28a47a48ad5097a 0x14c42ec874313ba 0x270c36986d50db2 0x8844988cd3130e))) (q (q (w 0x2ccc15b847705fe 0x123431c87d70ff2 0x22544578b371646 0x134c45e8f291662) (w 0x55620e8a9c80ab 0xc52378cacb16d5 0x12b2394cc8f1fb6 0x25ec41cc59716fa)) (q (w 0x4944ef813f1f86 0x27b477649878132 0x534161499d895a 0x148419a829902a6) (w 0x12fc26c846906a2 0x49407289870982 0x245c6454987827e 0x12fc19a83510a76))))))) (q (q (q (q (q (q (w 0x3b845e184c30982 0x4fc09289870906 0x1d402e8fb4930f 0x26431c8e17049e) (w 0xc1202ec0e5024a 0x18b431885871c6a 0x162c0e88f3093fb 0x15c79c83cb09a2)) (q (w 0x286e1d6807500c2 0x249c0e884d11e61 0x1641e5856b0b16 0x2c5c50d897b00ca) (w 0x20b435685d90bb6 0x2640be805d13fa 0x2bb41d6848101ca 0x1b4c499858f1616))) (q (q (w 0x181c2e686d513ba 0x24ac30485310a66 0x165c55d83170dae 0xadc2368639024a) (w 0x2c546fb84df163a 0x277c4c3813f1786 0x1b7c0d5814080bb 0x286e44a88b50d5b)) (q (w 0x29fe26883f50f6d 0x207c4268a1b03f1 0x39d42e885d314fe 0x15ac70b85a900ea) (w 0x1745648b2f13fa 0x3c2c2e685330a62 0x24ac51486070c12 0x1b4c36b86d91266)))) (q (q (q (w 0x165c2c78abb062e 0x3946fb80990c72 0x49457683ad08da 0x137c58e82b71616) (w 0x261c09f8bc3162a 0x174c50d405d93be 0x3b2c09884d10ba2 0x181c0fd81f71e8a)) (q (w 0x182429885331e16 0x21424fecdf70c72 0x1eca426c84d09a2 0x3ca44934a9d97c6) (w 0x235c3af8882924f 0x249e49384d107ea 0x119c008897f0f3d 0x36bc14d479f81ca))) (q (q (w 0x93c08889e89597 0x18e449349e99c2e 0x2b664cd89279bee 0x25ec00880bb1595) (w 0x119c6c784390852 0x394092809909b2 0x17409f89df130e 0x1e4c36e83e49597)) (q (w 0x27a414c8927053a 0x2a742c78df70a42 0x2645658cb1162e 0x11a41a889ab105a) (w 0x49409f80e509b2 0x277c4c3805d1616 0x1fe426887fc80bb 0x249e5b687a4827f))))) (q (q (q (q (w 0x120c57683c5165d 0x26e45768b8c930f 0x26724efc5051ab2 0x3f0c4bd84dd09b6) (w 0x2676072805d0132 0x10a2565c4dd00b9 0x165c2c7879f17c2 0x2674565846700ba)) (q (w 0x2bda3cfc12501ca 0x1e7c1fd8d5906ae 0x174092850501ca 0x2f842c78c648f3f) (w 0x49404c8955077a 0x136c3cf8b2300ba 0x1e7e092859500ba 0x4b24aacfc31f35))) (q (q (w 0x16f441c8523051e 0x3a4459486110226 0xffc210837b06e6 0x163c228825f16d6) (w 0x49404c895509ba 0x17426d879f00ba 0x20b212fc1250b2a 0xa745ce831715b2)) (q (w 0x88414d82991c0a 0x2eb454e858f0a42 0x27bc20989e9066a 0x394658898308ce) (w 0x2c2c5918acb1bee 0x1e7c02e80990c72 0x4942ca812504be 0x26631c8cc080bb)))) (q (q (q (w 0x1882092c1570a45 0x2daa12fc6391472 0x2eb45034451980a 0x69c57c479f983e) (w 0xb561de8bad05aa 0xcd43b7877f1305 0x173c11a82d514c2 0x1dfe1ca8aec85ab)) (q (w 0x255615481611a2d 0x21d43e8837510e1 0xe7c224499d80ba 0x28e61108bfc940f) (w 0x2b2e32f843b1849 0xf8c549843b08c9 0x2f0c112845087c7 0xcd2112c41b0906))) (q (q (w 0x2b66241848111e6 0x21c443981cf108d 0x21ec43b88790fe6 0xcd20e7c05d10ea) (w 0x106c50e8aed19ae 0x2bde17f8ac295d7 0x184413a81a10579 0xd3429d83810c2e)) (q (w 0xd2c4d54b0780ba 0x293631c8a4c9653 0x218a5a5ce7f0cbd 0xfa447f4a5f94be) (w 0x1eb452f884687d3 0x1fc02e887b10e6 0x17443387ad108e 0x1f4473d8bf094bf)))))) (q (q (q (q (q (w 0x17443d88790fe6 0x200c751890096d7 0x28ac3714b7d91fa 0x1bcc38386e5134a) (w 0x1bce1c1839b0dce 0x1eb443183f50ebd 0x21d443d886710e6 0x39dc69889c29457)) (q (w 0x259e03f8966971b 0x3b0c2e782351125 0x297c31c8fdd0c0e 0x22444b3890c9743) (w 0x245448387c510be 0x173c7ec49679176 0x3f743038ba11d86 0xc5c36b892b12ce))) (q (q (w 0x3f408a8a5f14ce 0x259a52fcabb0c72 0x1b5c170892b0c12 0x52418b830b04ae) (w 0x14942a38a670296 0x20e4017852316d6 0x2ba4096841d08ba 0x18e42cd8abb14be)) (q (w 0xbe274846d00ba 0x2e34560892d07c9 0x20e654788908a8f 0x151c496c9111016) (w 0x4545158a6707d2 0x1bca4b3c05d01fa 0x4b4256841d011a 0xbc2cb896715d2)))) (q (q (q (w 0x49c21e402f88da 0xbbc06346f388be 0x1eb4423886300fe 0x259e43387f310e6) (w 0x3cec6ab8f7b0b51 0x18e40fd81f71d96 0x21746ab884894bf 0x169c486484994be)) (q (w 0x55c29185250c12 0x27044958a291092 0x1b4c36b86d91266 0x2aec4b38a67062e) (w 0x13a402e86390b36 0x8841fa83749093 0x21c43d687d112cf 0x17443a886710f2))) (q (q (w 0x201c547888c94bf 0x2a3c4444b6b9216 0x24b25d0c8fd1006 0x1b5c4958ba11582) (w 0x297c5338b6b07ca 0x3f408a88490b2e 0xf045ab84ad08ba 0x1bcc0178aa30ad6)) (q (w 0xbe23e846d15da 0x24ac30389cb1cc9 0x1eec72b89310dae 0x5340a888eb11e6) (w 0x17431c802f02a6 0x359c68e402f88da 0x1bcc08a810f08d6 0xbc20d8a1d087a))))) (q (q (q (q (w 0x2b24201402f80ba 0x2a3c43f443d905a 0x286c5a081f88de7 0x17442e988ad116a) (w 0x27f473a8a7f025e 0x15ac42682e90b52 0x173455185970c62 0x3c2c69285330a62)) (q (w 0x28a456086090c0e 0x24cc3a1867d1256 0x1b4c36a86d70db2 0x10f46fb82211262) (w 0x2c5423e846d0c72 0x2c6c5338a9d027e 0x2c2c57683ad00ba 0x5844be4849805e))) (q (q (w 0x189453f8f9e93fb 0x3eb250dc6390b52 0x17642ed8a1b0ada 0x2a8e54e822105fe) (w 0x123c4f08c610aa1 0x46dc448f8866 0x4145dd85508003 0xe5c00080bf0926)) (q (w 0x207c45688b5091e 0xba42d48a7f112a 0x20b45ce86310ad6 0x14cc29885cd1546) (w 0x2b0430486071e16 0x277449586751452 0x1b5c36c87430cfa 0x88449886d30daa)))) (q (q (q (w 0xeb442485ad1bee 0x2c7454e8a6715da 0x2c6c5858b15027e 0x11b402e8639005e) (w 0xfd41108b9a805f 0xc4c6ea8dd90db2 0x2df2247c6391386 0x2d0c7ce81150a8e)) (q (w 0x2f5447148498662 0x2124576876511d6 0x11b431c858f0b26 0x2bb420d8adc8ecb) (w 0x212623e89cb18c6 0x3f408a88391221 0x202c56e8b430836 0x21243b28ad910f2))) (q (q (w 0x1740178b0508fa 0x20e62c78d248ecb 0x2a8e36b892b1582 0x11b454e8df71262) (w 0x2c6c58e82ad005e 0xbe3b28b1500ba 0xab42368aa316d9 0x2c5402e8b1b163a)) (q (w 0x387c4334765905a 0x100c4004aa380ba 0x2b6c201c8f71cca 0x2b6a56ec4c308da) (w 0xab456e841b143a 0x11f42608ad91d5a 0x2d0626888d695bb 0x2dae6fb8f290ada)))))))) (q (q (q (q (q (q (w 0x2e6e31c8e851129 0x37dc6728ac31065 0x270c2ed85d91736 0x12c436a89dd0c4a) (w 0x1b5c495860905fe 0x26ac416813f16da 0xab431c846d1616 0x2a8c7568add162a)) (q (w 0x1d946fb4baf805e 0x2c2c09f89ab175e 0xbe0178aa315ba 0x2c123b2cb411169) (w 0x375c2474aa380ba 0x38b25a0c2ff1386 0x181c2e885a90ba6 0x24ac51485330a62))) (q (q (w 0xfd436b86d917fa 0x1f1c45e82211262 0x242442188a911ea 0x18e45c68b411226) (w 0x139461b8904975f 0x97c34987030ada 0x13dc2fe852713c2 0x173c73a85a49777)) (q (w 0x2f8e31c86051bae 0x8f25ddc8a11775 0x2014110893107ea 0x201c40687f90f4a) (w 0x301609384aa97e3 0x28ea606c02f09bd 0x48c60fc2ff1cca 0x13f428188f71002)))) (q (q (q (w 0x12c426084bf066a 0x17e2630caa3181a 0xbc63084c31396 0x375477f8dd898c3) (w 0x123e247825f0bfa 0x3e8a602cc0508cd 0x209c46d8aaf045a 0x11ec25c85331132)) (q (w 0x10f4311860508f2 0x277417f86391592 0x2db436b892b0daa 0x20b402e8b1b0552) (w 0x31fe2758cba887b 0x1b544ee8b6b0c49 0x18e409f82ff16da 0x2c5402e8b1b0552))) (q (q (w 0x2c2c01785f9105a 0x325e60684b118c2 0x21347628687155d 0x11ec53f891d1236) (w 0x2b041ba85270b26 0x163c6928df70442 0x248c4ee892b0c4a 0x1b5c36c85d90bb6)) (q (w 0x3ab454e86d30daa 0xaa431c8b6d1476 0x12c458a805d1636 0x20b4606813f05fe) (w 0x3184585802f0bf2 0x1b2c39e402f992e 0x1a1e0178b271646 0x2ccc0d9c2210365))))) (q (q (q (q (w 0x134c59b80550fae 0x4545c48a4e8e7b 0x10fc2558b0501fa 0x17426f8687082e) (w 0xbc5918b270d96 0x8c42e68c7e949f 0x11dc11089c3152e 0x1f5c59982ff01aa)) (q (w 0x2e2615484d30ff2 0x1e62606c4d31179 0x1b2c26f8687065e 0x1a1e0178b271646) (w 0x22e443386f30ff1 0x45458281b909a6 0x137c21b84ab01fa 0x1f5a379cb2300ba))) (q (q (w 0x1bcc19a479988ee 0x1b2c527868718ae 0xbe0178b271646 0x200c47c8c150f79) (w 0x58423488fb12f2 0x1114142897d0196 0x187c2b68d308d0f 0x2c1431c86231e6a)) (q (w 0x305443a46f380ba 0x21ac43987f30f5a 0x17342e382290d0e 0x27044ee892b0de6) (w 0xc5c36986d50dae 0x1664276817d1576 0x12c401786390b2a 0x1a1e02e8b0509b2)))) (q (q (q (w 0x51e09d81471c41 0x5844aa80cb0b85 0x16542cc890110c2 0x17443d82a91262) (w 0x1a1c48787c70442 0x27f40be45c3805e 0x8a436985991382 0x1eec47585c71262)) (q (w 0x26ac281886f1ab2 0x1a1e276805d160a 0x25e602e8b0516d9 0xbfc56187930dba) (w 0x2454483890d1016 0x23ca2e1c4b10b86 0x170c4d585950d0e 0x27f447d45c3805e))) (q (q (w 0xbfc5a2468790ea 0x2f5446a88f91006 0x17342e382290d0e 0x27044ee892b0c0e) (w 0xc5c36986d50dae 0x13b42cc817d1576 0x11b401786390b2a 0x1742e184df160a)) (q (w 0x18242ca8e4892fb 0x243c49886d71256 0xbc31c897d0f8e 0x170c26f8b0508da) (w 0x3054486497d80ba 0x241c40587c513fb 0x2c144be88dd122a 0x22c7e8497d80ba)))))) (q (q (q (w 0x9541f582d9011e 0xf04137841f08ba 0x2e7431885c50b8e 0x16542768aed00ba) (w 0x9562cc84df1396 0x30c07d8095023d 0x4b4174823f01fa 0x6c400482df0d62)) (q (w 0x29c11481a714da 0x7dc03a80770196 0x451e8d170506 0x1fa43e288ff1da2) (w 0x20fc45388f11016 0x17343038f3510f2 0x19f4495867504aa 0x1b5436b89331382))) (q (q (w 0x5f455d83170da6 0x165457683ad0b32 0x11b4582897d1396 0x18e42d685c309be) (w 0x236a004c02f00ba 0x376473b8905182a 0x293204ac26b0b9e 0x2014401856d0a4e)) (q (w 0x25451d82ff1a62 0x248c0b2850e812b 0x392427186d3094a 0x1f1c48789011262) (w 0x244c47a887b1212 0x12c47568595012a 0x1745828445079a 0x1f7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(4,614091710363148334498626207839),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,80273610948624),(23,1117007070623236191),(31,16617053857904990317674203731435069449),(32,14362820694),(42,623992509856413385954104696919),(46,1499231),(54,16616688715103144019930474951534026758),(60,1012658830855501803807421095942),(62,82209907568657337390530567),(74,41875590789774393364241760081593204792),(75,14630510679),(76,34760122465543010581405718),(82,11677712430),(95,3166841946425577600608726120151796729356886022),(98,1035947225669755014),(99,32340979549718945017839630),(122,113643491624267574021652505),(125,41875712504040264939749353684827316319),(145,1099011914909573335),(146,1044962122311188519),(155,91819019944070),(156,94018043199622),(157,98416089710726),(158,124804368777350),(159,119860592631836),(160,14905419600110310195234),(161,92918531571846),(162,95117554827398),(163,76171477315281162008084614),(170,990912328974688403),(173,120410416005259),(179,10846928735012546469894),(180,10847144907794660253719),(181,10847144912192706764806),(189,2332724719933924086383570313297926),(190,133604085973038),(191,55012618834602977764950150),(201,127243279689435022388150280),(212,626468388938756412872705859722),(215,120960977576075),(217,36574175471426185153683473),(219,10994520702001000833034),(220,117660227911766),(221,10994736881380184383498),(228,626468692609219500911581560987),(229,1053937981860438154),(230,1053944578930204810),(231,5111766453829881993490656691740726),(240,1032476148866230692937556271121),(249,616567288062735275347752321212),(257,9298276039460415529135),(264,13577348635934796931113),(273,1450158),(274,9187573052074433929431),(275,12148154536),(280,74961887246184567246872624),(281,76171477315281164491440278),(284,344407132008025972183677077369175869145223),(285,11289668611578937106450),(286,11843372707404541722672),(290,626470808524556240240024060050),(299,1089971177462849682),(300,1089973376486105234),(301,52174511276858908223245567086349860904),(303,4612208495364166615096),(307,34349280746259093481084544600124608639971890094150),(308,1139544860908798132),(312,139102986346675),(320,76473708765677376149045455),(331,824256598410469415),(336,9187577560622870315190),(337,123617129618052973334986786),(341,11142189231282564972561),(351,16644513974),(352,1441222253261217809),(356,977398780709626007),(358,7505387856700126030729720984199195),(362,12153909676146981119512167075511916653526187946777577097986103),(377,11585118260682304167978),(380,15089999657227509891106),(382,502287681838259554976542576677974474285126),(387,16912982202),(388,128106997809320),(403,14499591248083033849922),(414,12359881541468409315402),(419,12027664488512367419398),(420,12027736550504451858438),(423,7674777890850203615367),(431,977398780709625990),(433,842270998598467723),(438,2329668603827925542803029412029136331589442111276283396130),(442,36574175471426184684109849),(450,2028466290842674116885172300431366),(456,12175256455500821782538),(457,138551150149809),(459,85837127803408787347546131),(466,73148720008353628869181578),(473,13429788193594314154028),(477,1135009922515615898),(488,11585690244223527698479),(489,76171514204267911373545639),(491,1540348726613663766),(495,1441222257623244817),(497,5132029052161148215862786401099980),(498,1441254142924021816),(500,623996742129907827409135796280),(513,76171477310779209970024504),(514,103367400792108542938767439),(516,1058466323519676623),(517,1049465171377447046),(519,12470404365078758055954),(522,8412683685344585105555),(524,120960977641619),(538,11843327642267988451354),(542,41875590750153054973469503417521250329),(547,38689426527189686833782791),(548,8929210537655118815371),(550,13651113095330943262770),(551,9335174031210079281335),(552,8634067138824709480654),(575,1121521666105204940),(578,9187568539678377894089),(583,500937519698341836231370195319592206172216),(594,164715443024510485059145055278119161831430),(602,136128400889713847613745612530154444308486),(611,1099011913835569335),(615,34760233285634986286137366),(618,1441222253194059793),(626,194620672491619),(627,139104060121269),(628,16242262243),(630,15705358563),(631,16242229475),(632,1859759),(645,1035943925054292115),(655,73450766883216111613165715),(656,1040450275608158358),(662,111829881547431942942285874),(663,76473745605103084304244904),(666,13282160193960348811304),(667,297137347494716228791800496162),(668,891425031574052344718489354278),(672,136355080093896),(673,614087780690106756606738104454),(674,128108541313192),(675,623994926674652131220318257208),(677,20106865613482366968483541731550371862),(685,1116993322700849286),(686,9335174031210683580598),(691,8670992143371883397274),(697,1139544311555612853),(698,7627107077052457967525339045756980),(701,12322888959833724805134),(702,277331515939597768003812868140),(703,2515288693821595256373964144181282),(704,5132066197011861529530559872229564),(708,9187505489833484738763),(709,138554371817644),(710,130307833036972),(727,38689869442725882091987023),(735,9187573050425635963059),(744,113643749955256794804297784),(751,113258086907965),(752,13724918087124272185396),(753,13724936101522781667380),(754,921139219441970303187357696050),(758,1139544312092729548),(759,1139544311555596466),(762,1117027414004367540),(763,9298262528113656627335),(764,1139536064547520712),(789,111225898279992691517685777),(797,28992077918),(804,14351864145614343323654),(805,37783101309053563100954672),(806,14499438098204019736582),(807,108202661326189092844003375),(808,14315123789751604543522),(809,2312442300355490579888528234397714),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,5111783788315420777692592579698888),(814,101717040849064),(815,9187577553475574890696),(816,232760536037143348928926007322),(817,3547451),(818,4908912629093553817875230354702358),(819,9187573052623585460403),(820,3186959),(821,3318031),(823,3481873),(824,3514641),(825,3547409),(826,3449113),(827,3514649),(828,3547417),(830,3416349),(831,3547421),(832,14499591230488700059682),(833,1121515067961442473),(834,14794739135668052885538),(835,93700237342129327584985135),(836,126034796609696959604080660),(837,1139547611231617208),(838,3186983),(841,3187043),(842,3187015),(843,2150183023526277184971203076702218),(844,3219755),(846,163425616307353245215308726278),(847,3219763),(848,307042983687456028022492430370),(851,4722789847075960176654),(853,3547439),(854,145657470096019569166547280476480911769634),(855,1121529912375042229),(857,9335174026259726770348),(858,14647165200672710262850),(859,3318091),(860,1035947775424774239),(861,299616552599009877521965965362),(862,9298280542511763669196),(865,3547447),(866,38689869460746878073782314),(867,4722789854223926706202),(868,1026919682631098536),(869,125359158419656),(871,1094498968694874259),(872,80273610948675),(877,129361814882706616266219546),(878,3547457),(879,14942313105852063088706),(880,2028448957264014187361744988487686),(881,1035908187906162790),(882,1089951383434608754),(883,80273610948720),(884,15052993570294320398402),(885,343044839668679909410070042734060526157919),(887,103916131229862),(888,8634067138824709456011),(889,63145956609791218825770128225417814108),(891,3023183),(894,14020628948305098539068),(895,3514703),(897,3187027),(899,1053922586415644778),(900,15436898511),(902,1121529911972389045),(904,16912490620),(906,11843233084270147420234),(907,990912328303599755),(910,3514715),(912,136355885244595),(913,136355885326525),(914,1441220604195176496),(915,122408203798455938494070850),(916,1441254143930900528),(918,1139547609419415733),(919,75264044977220606186086554),(920,4722789871818260496410),(921,7600864798369482096774),(925,2271889873848535090615370251567138),(926,76170960675831712152543319),(929,3383659),(930,32644945066125572801159182),(932,264948790558054204299589271594),(936,1099011915244781735),(937,284758853980834210783664201807),(939,118761216123083),(942,842257802512646278),(943,4612194984014522048529),(944,1062978719843696715),(946,1053962173397418079),(947,35063091988392191935791142),(948,35063092006408789468790858),(955,1544798451580813394),(958,1117027414004408500),(959,8412701705241391390923),(961,623996742129835780815851347993),(962,284757342233196325944452268046),(963,100949254004974105169363023),(965,25569525854),(966,9298280542513306992820),(967,41210976791881935502000206950693797983),(968,69521315270132644193656966),(970,101167352135815),(971,2842959),(972,927808049665204302),(973,9298276039463033012434),(974,981897980947456058),(975,42041866003513379386973345569864057038),(976,11585118278274758623261),(980,4612194984015461744688),(998,80273610948632),(1015,37783396497502685851615326),(1032,824256598411174023),(1034,819735405792378934),(1036,837749804301860922),(1038,1026919683100868776),(1040,927821796849270862),(1042,963869287847886934),(1044,981864992377716826),(1046,1135026966690234463),(1048,1441222253462618141),(1050,9003105606939157643476),(1052,1058465773024755807),(1054,133605831188693),(1056,1121521666105155791),(1058,1135006073687965820),(1060,626472621950179153080387035336),(1062,981897980142149678),(1088,9187568541327712297144),(1163,1094495120471548102),(1164,11677868081),(1165,196819561537603),(1166,196819561537571),(1167,136347495833649),(1168,8966176069101918019757),(1169,3383655),(1170,1445712661903589414),(1171,175930249510928),(1172,103366643605651),(1173,3449209),(1174,614091406360364581020833865754),(1175,8929291605748087439565),(1176,1441214009541328913),(1177,3383599),(1178,13872496542763753201752),(1179,118761685827719),(1180,28723642462),(1181,23287824478),(1182,27717009502),(1183,25301090398),(1184,1117021357562339383),(1185,316949223900487379383126261798),(1186,3383611),(1187,2028448957264014187371642338213922),(1188,4722911482202540408888),(1189,3481959),(1190,38689869460746878073749542),(1191,8633918497494601515146),(1192,69520134534379144305860742),(1193,4464634545523806421080),(1194,36573806500493921094066198),(1195,100615380738099),(1196,1094495670428688586),(1197,4464621031976144928815),(1198,38689795660254835544285201),(1199,38690090848697360352673840),(1200,508937547372871694),(1201,11142297321521979711530),(1202,103366642720795),(1203,36574175471426184616812561),(1204,1094478076094898346),(1205,175929444204591),(1206,4722789852024635015190),(1207,7516692539),(1208,100617260548135),(1209,136128068501605072126751667825461067702278),(1210,11142315338119512449038),(1211,1094477525801844870),(1212,1441288228589789213),(1213,118209782169742),(1215,1053958323832209555),(1216,2170465435547780508135207559380998),(1217,118211527385238),(1218,2454451367624186462040841685164049),(1219,76473487341698646607061201),(1220,309521583996834513706558095408),(1221,2028466291749516060052333485178886),(1222,139104596893867),(1223,66499000725604620700360911),(1224,1139547611231568050),(1225,963850593868234838),(1226,3481935),(1227,232756908816962640674497576974),(1228,3449143),(1229,3121473),(1230,8486047261693477044272),(1231,3383643),(1232,3416379),(1233,1135026967227105375),(1234,1134987379708313724),(1235,1026942225773895887),(1236,28186771550),(1237,139103523545288),(1238,76171514204269010885206166),(1239,9297996746458153828408),(1240,309521583996834513706558095407),(1241,3481903),(1242,1445681871819423758),(1243,16980418746),(1244,125358554357967),(1245,981902378725531702),(1246,125908712865887),(1247,1094498968963309715),(1248,3383607),(1249,544999332492312632),(1250,3505129099475332309014),(1251,9150012935513577930774),(1252,777500098112323837167787278395),(1253,16980418780),(1254,3449175),(1255,3383639),(1256,9187577560622266253494),(1257,7302553858654636807934968194465862),(1258,38689426680315922522431502),(1259,2810191),(1260,1117010367546572857),(1261,9335079442422691332250),(1262,3416445),(1263,8966158069548292104396),(1264,14315123807345938333762),(1265,16980418748),(1266,133606032556210),(1267,8633923006042299809964),(1268,8966085996559346000006),(1269,120409073827982),(1270,986407080079843475),(1271,824241204979908742),(1272,102814740168794),(1273,96217603424395),(1274,102816082477195),(1275,113811198787734),(1276,2580791),(1277,1139547611231699122),(1278,614056042845112086393633611793),(1279,3383631),(1280,3416411),(1281,27506309415048039130251290),(1282,1139547611231748312),(1283,8929210537655454359691),(1284,8929260079443331440723),(1285,16911933499),(1286,70375052902448),(1287,68725785362461),(1288,126456320278589),(1289,133053390143549),(1290,138550142541870),(1291,138554169442365),(1292,13208413754460270542886),(1293,517290346629707933269834021073630450286621),(1294,16309330130),(1295,972895731307430035),(1296,1035923583082487942),(1297,76473745663678469782593736),(1298,16711983288),(1299,102816686727315),(1300,3481969),(1301,9298212968724600111158),(1302,576512433108410385),(1303,94905289007684416478355482),(1304,3505133601425021083662),(1305,3449203),(1306,3383667),(1307,8634062630277010899082),(1308,4722875446807511891985),(1309,563013731270230072),(1310,31133344988682524920258574),(1311,3121515),(1312,1914089222441615402),(1313,1661892041892446258),(1314,103366642786347),(1315,38690090848697360352739384),(1316,102816753819802),(1317,38689574254271261716135983),(1320,3505147117172510924826),(1321,3122240455364105195389349438561857214248787978),(1322,2028404384168011861222355525255174),(1323,70125667467947571359842438),(1324,3416435),(1325,8966144558749073981575),(1326,4722636725238720970766),(1327,1117019165250281526),(1328,13651153631026661179442),(1329,562165746292053944971454513336003915743298),(1330,1089988771729490066),(1331,16643465271),(1332,316944991036607069319193665562),(1333,4612113892831339560986),(1335,4722875449006535180336),(1336,120960977617083),(1337,11437445227251558113302),(1338,14020088512500852293692),(1339,10335928343),(1340,13208332681418425950255),(1341,284757342233196325944452268058),(1342,31435871654542306642878486),(1343,981846847549743183),(1344,309521584070567438007828676663),(1345,1441222257623359536),(1346,113643749955255696299327544),(1347,1026941675816779983),(1348,13577380161132188794897),(1349,76472675234545006568734776),(1350,18136064262251954405949466),(1351,34760122461037761619271706),(1352,9187514494833246453960),(1353,1139544861848600780),(1354,4169211886128809058326),(1355,3505151620222382448662),(1356,74962034928219699689480240),(1357,827013467077824878019646930958),(1358,119860592631824),(1359,3481963),(1360,139104060407989),(1361,16643776569),(1362,11585073225236054728730),(1363,9297942706013082640430),(1364,3416427),(1365,139104060145781),(1366,1103514963975757970),(1367,2535581007851665260734022372622370),(1368,91277699765998297211592721),(1369,108208048306936699987705926),(1370,9298086821201158496334),(1371,100949106390483070995275783),(1372,16711983319),(1373,1425457),(1374,986407079811612875),(1375,401455),(1376,113643491664804369251631160),(1377,14020088508102268911676),(1378,3023191),(1379,9298001285247925584026),(1380,76171255841751290015031391),(1381,5050889512644078890354056552374472),(1382,8486470663288824971407),(1383,8486470663288824971398),(1384,118211393167510),(1385,1094495120404332698),(1386,13577366650333239574576),(1387,3449191),(1388,977399330868134008),(1389,1026942225773961416),(1390,614085060717733628226713673783),(1391,118211594215559),(1392,8412710711340798935190),(1393,936862535503896711),(1394,972895728220422279),(1395,118211594494102),(1396,120410617782426),(1397,8966104026352964985036),(1398,125358889951436),(1399,968389382498336903),(1400,68916889258322026401718422),(1401,136904500256972),(1402,16644513965),(1403,14020088508102268911645),(1404,1090000867967975594),(1405,1026942225236975816),(1406,76171514204269013838266580),(1407,113643749955257344492765209),(1408,930969599781064652067789275161),(1409,136903694032953),(1410,16644489273),(1411,75264155639664602552803423),(1412,8486326530506415587462),(1413,125908712800351),(1414,21270183513565901537836806884918157372),(1415,9187577545778120958135),(1416,62128715694127),(1417,139104597278893),(1418,1117012568180719711),(1419,8043708237934213775455),(1420,9298280542513307254996),(1421,981897980679020598),(1422,119860592631832),(1423,8539496120686536751460354921783334),(1424,1094477526070509718),(1425,119861130412127),(1426,626468390451556083745957675180),(1427,125908444364895),(1428,9335079443522538561735),(1429,1094477526070542490),(1430,1666466560019808338),(1431,9335169527061367455961),(1432,1053959974374162527),(1433,117661569376272),(1434,963883581632667694),(1435,117661569515615),(1436,120409141239978),(1437,76473745663672971553325268),(1438,981902378188660782),(1439,119861129502744),(1440,343044839749772381210309884313701099962397),(1441,129207314784410),(1443,1121530462131003561),(1444,119861129642079),(1445,623997044361362754164160659656),(1446,963886330949066886),(1447,73450324125320197769977990),(1448,1094495120471548054),(1449,563001634427650090),(1450,1139539913039519898),(1451,130306826453197),(1452,1094498968963555482),(1453,139104597270716),(1454,1121530462063894697),(1455,136905573990569),(1456,1094498968359362743),(1457,4612231017210527285304),(1458,38689094629935189986861085),(1459,4722848418613416312911),(1460,136903627784342),(1461,8634058124472924086367),(1462,175930249510941),(1463,120960976576587),(1464,120409141239986),(1465,76473745623141674552754376),(1466,13356005721448725102666),(1467,1135044011537080521),(1468,134702725243050),(1469,842273746773524627),(1470,76171255895747755023990840),(1471,27918336094),(1472,287236849347507371761057022026),(1473,940909693458729988909940834361),(1474,124806851911818),(1475,1099011914909311159),(1476,337600488052839080034555697266544538738743),(1477,28455207006),(1478,9298248950787408068664),(1479,76473745663674071132086487),(1480,4612194984016132948048),(1481,13651540937845836177511),(1482,4722789854223926640666),(1483,4722929496601989464156),(1484,1089990971021189321),(1485,8634058124470910681155),(1486,1139544861982884040),(1487,113809789468811),(1488,599232499111400109041227587610),(1489,3514711),(1490,68725785452592),(1491,14765719633),(1492,8486470664938361307336),(1493,13208413754460270772294),(1494,15906570445),(1495,5111766453828996121889721175965725),(1496,4722789853673566847002),(1497,145657470096019569166547312004427082432546),(1498,66526762164272),(1499,118761685926023),(1500,119861331779735),(1501,152221325455680640922420853400898023092285180266398879889012260920),(1502,1000352270272777460026809008157),(1503,8486475169637500305608),(1504,9187577553475574882504),(1505,136903963369680),(1506,8486331036855090659496),(1507,599233709255209296722970951818),(1508,37783101295544413486030865),(1509,616559428347343398083389521968),(1510,116010826260627),(1511,7626810005897304618777007541059609),(1512,1139547611231781084),(1513,2941275),(1514,4464621029226359226415),(1515,1139547610359202005),(1516,8412701700842472407194),(1517,1058466323049701515),(1518,69290938346567771454956415572857290778),(1519,12618469225971206258775),(1520,14295900366),(1521,511845829245820097465450726435554071404600),(1522,1094478076094898330),(1523,1089970077414260850),(1524,4612231017759880208409),(1525,1139544861915447469),(1526,1040450275608510671),(1527,14295916750),(1528,9298212968718492172316),(1529,896316943107276935),(1530,827009236169686802115452338255),(1531,1441214006856900633),(1532,38689094629935189449990173),(1533,133603012305043),(1534,4722875446807511892016),(1535,37783101309055213106495517),(1536,104575551798932480008347677),(1537,120960977158227),(1538,990912329042026706),(1539,972895730300936330),(1540,972895730904776839),(1541,9039481125595769438268),(1542,1135020364117303383),(1543,2170475350252355925755882562535503),(1544,34760122461037210118594582),(1545,70375052902456),(1546,37783101309053011734274065),(1547,1139531116543705242),(1548,13318846477486608433158),(1549,6936818045462168944774),(1550,120960977551547),(1551,623996742129903290273732427805),(1552,103366642786331),(1553,3039579),(1554,972895731106586831),(1555,76473708765677925569274061),(1556,2744641),(1557,4722722300228710776849),(1558,1121529911972421813),(1559,114852675792886373922201692),(1560,8929206035155875692742),(1561,103375480398456633684475911),(1562,3793191915570621799613903627534350),(1563,916177787583101432530488442964),(1564,6775141880085588885621298107613254),(1565,118207567044679),(1566,1630361895557636173),(1567,69823878770938177635631308),(1568,76473192009122789901680778),(1569,76473524199153047258488986),(1570,1135043461982617789),(1571,4722888963654916227154),(1572,1089975025887764626),(1573,73146911988722182323912850),(1574,8929066404872709161106),(1575,8929206034605582499975),(1576,1396214294534086678),(1577,226507985715248),(1578,8929215044004330766538),(1579,1090000317138518221),(1580,101167351947411),(1581,11806479223655571611689),(1582,1121530462131069129),(1583,73148646126798443791212718),(1585,76473708765686172980248776),(1586,599233709292125307270466224332),(1587,517282369375258677201055587897399556145186),(1588,136903627743435),(1589,1089990971021205705),(1590,8929264583050610270409),(1591,138553297944777),(1592,1666466566462398514),(1593,4722875441308544245777),(1594,1117010369157464159),(1595,1094477526137757862),(1596,136904768422005),(1597,2150183021712667094620374800023562),(1598,127008090284167),(1600,972895730502123655),(1601,8929061901822569136274),(1602,1117005965338992655),(1603,136905574121529),(1604,1040450275608289415),(1605,76171514204269013838307544),(1606,1441222257891827768),(1607,175930249535536),(1608,1139547610493149365),(1609,1139539913106481325),(1610,1139547609687875765),(1612,8929070911221921120426),(1613,37783396502000237560561704),(1615,247605539200129040543652315146),(1616,1135041812513849533),(1617,1121523865061089449),(1618,1121523315305275561),(1620,623997044361362754163825082568),(1621,15089945614031377539106),(1622,297140974714950986839901093940),(1623,1094502817254269082),(1624,1094493471136735379),(1625,1121529913046376658),(1626,1094493471136465043),(1627,133604757094517),(1628,4722911475605470642232),(1629,134156727894067),(1631,13208332681419164295238),(1633,13355924648406880313355),(1634,1089990971155439762),(1635,1040450275608486035),(1636,1544798451580682290),(1637,1666466560019677234),(1638,76473708765685620539818156),(1639,12618090910408166268950),(1640,12618090910408166268998),(1641,4612231017210124402744),(1642,136351656124432),(1644,9187568545176204550346),(1645,1058448728716075162),(1646,100059182407697),(1647,94018647244934),(1648,995408229805039670),(1651,14020088508100255383581),(1652,1058448728715903115),(1653,14315123789751940145186),(1654,13429788193594314203180),(1655,1441222253462593561),(1656,102816485294234),(1657,819754099772031030),(1658,133605831155925),(1659,981904030141407378),(1660,111610766213259),(1661,282280555164959807612756787240),(1662,120960977551507),(1663,842273196279382070),(1664,1094478076094660755),(1665,139102986313901),(1666,1121529913046163637),(1667,103366643761299),(1668,1630433364417462314),(1669,35063091988392191936053318),(1670,1950085030084952078),(1671,138551150141612),(1672,138551150141617),(1673,28714165179373609868795926),(1674,6899906535768877908119),(1675,3505133605823738855446),(1676,139102919524560),(1677,98416425255046),(1678,8966135548799832473746),(1679,28714165179367012799029270),(1681,1094498968963571890),(1682,1035947774887903327),(1683,3367548648892260790728930442054176270729756678),(1684,73450582456316567458594962),(1685,8929066404873044705419),(1686,8966144560948835467414),(1687,4722614207239979999254),(1688,16912351293),(1689,1441222253462552605),(1690,1139544861915775181),(1691,34760122465543010514051094),(1693,118207634554904),(1694,1860096054423994406),(1695,8523422700980582056135),(1696,1139547611231649980),(1698,1360149213027319846),(1699,38690238422652148917862429),(1700,13651113095330943262802),(1701,102258474098735),(1702,111829918476942290041921591),(1703,120409074057386),(1704,15369437304),(1705,1878064824006098994),(1706,4722789847626051567654),(1707,11437499272096421175334),(1708,15369625702),(1709,4908912629093553817874680128938006),(1710,4722636725238720970790),(1711,29922832695026112912244742),(1712,128107534688406),(1713,8929061902373466005673),(1714,37783101309053563100954671),(1716,1121530462130905270),(1717,134706416558269),(1718,12802463769505168965646),(1719,69823878784448976383066262),(1720,1117020816129319062),(1723,76170960549713329796145166),(1724,120410684416142),(1725,100615448510550),(1728,117659959222411),(1730,623996737775949259227076943920),(1731,101167352037514),(1733,3505273217412187340825),(1734,103366643761291),(1736,9335169527061367193780),(1737,1139531665762648237),(1738,9298276039463032791218),(1739,986399381686542483),(1740,102816753819818),(1741,76473487157030168680571050),(1742,995415378779332754),(1743,1139544861848338604),(1744,1139539362880913579),(1745,130307833036971),(1746,792729753094504583),(1747,118209245298823),(1748,1089998668676251814),(1749,833262149740863630),(1750,977399329055998120),(1752,134156727500975),(1753,128657693171867),(1754,15237433987234829778958),(1755,968389380350853254),(1757,599229175598796675348692066443),(1758,12322906976431257542726),(1759,55919534564749182701256838),(1760,96217066496016),(1761,73147945028910507017592978),(1762,968374534997622918),(1763,968374537145409671),(1764,950362337122140307),(1765,136903627686038),(1766,1067478470576758987),(1767,118210855911559),(1768,73146948904731627220058258),(1769,70730720754632786724634790),(1770,9298248997517256466510),(1772,1135040155125456912),(1773,1139547611231781052),(1774,8486321992267675230262),(1775,1139513522210095274),(1776,842270998598467727),(1777,1121530463070388391),(1778,13577348635934797389872),(1779,13577348635934797389871),(1780,1139540463399272636),(1781,9335174027362191507637),(1782,2810159),(1783,12765628834750780792858),(1784,4908912642396202648349302899409043),(1785,4908912642396202648349303235002568),(1786,9335174026262411313352),(1787,119860592771167),(1788,2089320948200596116642836349575182),(1789,9187528014429429596364),(1790,1116994968142667834),(1791,1117010367546597430),(1792,9150242661980829327447),(1793,891813343278465159),(1797,1103483076057931942),(1799,8597218685024632193230),(1800,1094503367748239538),(1801,8929061902373466046630),(1802,100616790794378),(1803,968376736503939206),(1804,1121514518809747640),(1805,6936818041062713122950),(1806,1026942225773961431),(1809,73146875099735434166681735),(1810,563013731270197277),(1812,13208386729564038815782),(1813,981886983415644295),(1815,108202698242195238399959087),(1816,4125806661722910743014263376384913609589063714),(1817,981899631557959818),(1818,103916131229846),(1819,74055635513298410416554126),(1820,599232499111769452597506064552),(1821,9298194954321929101383),(1822,599232500292500697545736077446),(1823,15385147569556775731260),(1824,9187577528183787217046),(1825,133605830647955),(1826,133602945056915),(1827,788210208736362608),(1828,9298276032309361516649),(1830,828762946549137542),(1831,828762948495360138),(1832,108203104088588605979025455),(1833,9150675058121249792105),(1834,9150639029324163661929),(1835,9150404814659709632569),(1836,100615649910926),(1837,9298249001915302977622),(1838,13355924648408021327914),(1839,9150688575523980214422),(1840,76171477315281164759916679),(1841,13651113095330339184727),(1842,1135043461781430389),(1843,76171477310752275358351477),(1844,4787228084062333391904306187575434),(1845,465521978879489530049099808910),(1846,124806650757288),(1847,8412557571359201657000),(1848,1026919682631073959),(1849,1135041812513841332),(1850,1089984367172657233),(1851,1135040155125457008),(1854,15705333935),(1856,113643749955257346237980728),(1857,1094495120471548039),(1859,1094477526137757831),(1860,68915671629080378624761991),(1861,111229772163807112736407569),(1862,103367622207080622914215958),(1863,101167351849095),(1864,136903225057464),(1865,623997043402050974995499638963),(1866,842270998262898835),(1867,76473708765685620539818161),(1868,968375087236792467),(1869,69823878640316744065187990),(1870,4612231017210527318076),(1871,4929066279031579845472555744329754),(1874,11437499272096421175318),(1875,1121521114201645228),(1876,76472970648196653763477643),(1877,1094495120404078731),(1878,14831837208),(1879,6604510890821396422682),(1880,936862535504150679),(1881,66801232157986431163744407),(1882,66801232180508277658476745),(1883,37783101309055213106339857),(1884,98967590600728),(1885,833234658325659677),(1886,37783101295544413418922001),(1887,1103483621920702493),(1888,9003105611335123452051),(1890,8486430115490425069607),(1891,1139547611231748280),(1892,8633913959255793655859),(1893,1089984367172116495),(1894,98967590600720),(1895,1035926881885814886),(1896,9150620988537844391975),(1897,233104854622302),(1898,1094495120404390089),(1899,981897973699403803),(1900,1139544311555645621),(1901,1441222257086529583),(1902,11437247068317056942099),(1903,828762948495401098),(1904,16711983320),(1905,827014676888993628745944915982),(1906,2031745),(1908,124806113878154),(1909,37783101309054662545375249),(1911,2434178864865948503441732438204450),(1912,6863017558368784269427),(1913,1010195646232350740450671951938),(1914,411078048925814595148352666896638757109794),(1915,4612194984015730294826),(1916,113811198754843),(1917,14362353750),(1918,10067492891),(1919,1657386792259280913),(1920,117653516001335),(1921,8966135553199758000274),(1922,14497218653),(1923,517286689427102108695301729244003095109658),(1924,10884029392041627942946),(1925,1693423836756484184),(1926,13872496542763753201720),(1927,563012082136997935),(1928,792372905794208221731897073678),(1930,73450287285873046319087750),(1931,950361788171845811),(1932,1441290427814051887),(1933,138555109081149),(1934,1139547609419653304),(1936,2434178864865653283477311055216692),(1937,544997683627483183),(1938,8634098644228005576842),(1939,13208332681419566997542),(1940,1053955570891857998),(1941,1117005969499996217),(1943,98967590600816),(1944,539769061058762446553242501160),(1945,33853022344527157685223464),(1947,931005871429762087546587136056),(1949,1053944574902657067),(1950,8670956114573656211590),(1951,1035889492785487943),(1952,4746623651983399795855580090941575),(1953,981897974504611855),(1955,1135035762783133774),(1956,940910600817528768955568209980),(1958,626472924476817994559859818664),(1959,69521167673662056447795350),(1960,9298276039463033053394),(1961,5111781311528204660937307819016248),(1962,9298212957725321977899),(1965,1040450275608486038),(1967,76473745663672971553079447),(1968,9335174031210347692199),(1970,69520577260745462375579798),(1971,916151800548492185391416082482),(1972,38690238436166247341867100),(1973,981886983751221383),(1975,114855996206814692429742140),(1976,1040432681274458250),(1977,1094495120403906699),(1979,12618662935181008764995),(1980,931007081019916737688244191288),(1982,8633913928465642807339),(1983,284758551601751309691830812694),(1984,1134975281925677083),(1985,122407908650548009959440401),(1986,8486484108109022879815),(1987,6937153602757642903437406078885910),(1988,111225787635561995961163824),(1989,100949475365900790123339790),(1990,827018908129880212049360511023),(1991,1035947767908229147),(1992,842273747645841542),(1993,66527970402391),(1994,1035945570160394329),(1996,19084608424911073897227272737965378333444705984738815713230877),(1998,601709891971126388097375912136),(2001,1032477053826637493076628840473),(2002,4464621029226359152665),(2003,73450729886136376067539078),(2004,1035948324442980491),(2005,69521167570066619963170950),(2007,623996742166607659126263726214),(2008,8929174493463661822102),(2009,626471110608410154864590667915),(2010,56523849801498869098733582),(2011,73148683042805687247913099),(2013,102814740168732),(2015,102814740168816),(2016,569508639874179046496250413171),(2017,986406528176316550),(2018,968374536943911051),(2019,932345739924947091),(2020,1116995522328051832),(2021,6937183316948720518830955654995990),(2022,599229175598801197092744413318),(2024,626468388938715869480406302854),(2025,599232500034115663481835536518),(2026,109412029908202684592807978),(2027,9335174031209609511092),(2030,76171255643546174951456814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2538128 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e345ea85991fb9 0x137c236859516fa 0xbc02e8b0501f6 0x299c4fe40fb8012) (w 0x21e446e880b0f8a 0x3ec483891500ba 0x1b4c69e83ea81f7 0x58451e82c100ea)) (q (w 0x21d431c859910b6 0xf04597423f80ba 0x1f0447d84e3047e 0x50211fc90b1206) (w 0x17442e986df03c2 0x23f442b85310a66 0x200c44f882f0f7a 0x181c5608f0b0c12))) (q (q (w 0xc5c36a86d71256 0x21620f0c6391576 0x7843f188f91f4a 0x8b4295898083c3) (w 0xa0c28780cd04ab 0x42718d2f03ee 0x202c3e288ff1da2 0x23c448389110fd2)) (q (w 0x19d443c883f114e 0x217c49989c11246 0xc5c36986d703c2 0x2c1411f85991576) (w 0x11b45768595075a 0x17431c89ab0bf2 0x607d8009005e 0x12940b280d11a5d)))) (q (q (q (w 0x18e43ef87bb0442 0x138c02e886f09e6 0x165447180fb91d6 0x447988e711de) (w 0xbc22283cd0012 0x2606e8cb48003 0x243c46c84b90129 0x4f40a341e1900e)) (q (w 0x1fac4c487e0828f 0x1644017423f8fc6 0x1f1c71287a484d7 0x9ac00044a59bb2) (w 0x51e00481468003 0x307a135c0dd0829 0x200443788f714ce 0x130425f86cb15d6))) (q (q (w 0x17468c84df0962 0xfaa20ac001005e 0x129c256845d0252 0x4017877f15b6) (w 0x3ec47345c3882a 0x16544718445079a 0x2b7447784031092 0x21bc3ef8123055a)) (q (w 0x170c27e850311e6 0xbc02e841508da 0x5740c940018002 0x88423d8aaf007a) (w 0x1ae45a48ac10a4e 0x176c2ec86250b2a 0x1b5c51d89dd1256 0x233c4bc82ff0daa))))) (q (q (q (q (w 0x1fec46687b50bf2 0x26ec4de8823112e 0x40178639012e 0x3ab402e8b050962) (w 0x32ec201403d89be 0x35423b82ff152e 0x23cc43788f71002 0x1b2c27e85031186)) (q (w 0x2c14756803d1a32 0xf6000805d09be 0x1ae446389d91361 0x2cf42ca85911692) (w 0xf4236802f0b32 0x404b88cd00ba 0xc0c2c88b2481f7 0x122c197843f0c62))) (q (q (w 0x6e407d89a31356 0xbc02e8097137a 0x122a07dc03d0002 0x13b401e800119ea) (w 0x64e01785910b2a 0x4541f485470f1d 0x122c58284370956 0x64c236805d09b2)) (q (w 0xbc2ca85910b32 0x64e07d803d0002 0xcbc204843f1525 0xbc0c984c30916) (w 0x607d803d0002 0x3472017c59509d9 0x17420b8b59022a 0x22e426888da807b)))) (q (q (q (w 0xca40718a5a81f7 0x12040a38193865a 0x30ac76b82d287d3 0x155a201c2ef0362) (w 0x171c05f84e10926 0x1fc1748629115e 0x30d41708f4303ea 0x5640af84030f3a)) (q (w 0x8a44a287430cfa 0x1b4c36a8d170266 0x24c40658127152a 0x1d945cd884d1576) (w 0x163c2cb8df708d2 0x2c6c31c8c6d06a2 0x12c4591848100ba 0x56654e813f18de))) (q (q (w 0x98432481650505 0x1dcc17485e3072e 0x15ac7c189e10c5e 0x18146f284790b9a) (w 0x225440f88ad1582 0x19f44958a29115e 0x1b6453f83f71382 0xdd436986d50dae)) (q (w 0x37dc11089310a4e 0x240c98b170092 0x2c6c1b386390b5a 0x4fc591848100ba) (w 0x22d20fac619153a 0x3b14271884d0b26 0x29fc4918a191756 0x88449883750da6)))))) (q (q (q (q (q (w 0x30c407d83371bee 0x2a740ac8d2503ea 0x137c58e84b118de 0x2c8c58a84811546) (w 0x566000832b00ba 0x8a47c782e71111 0x23ec42b8a950936 0x7d602e887111aa)) (q (w 0x11e42b88261128d 0x37944e2860507ee 0x214c29383751582 0x2164423884b101e) (w 0x1b5c495805d10b6 0x18e418b86d91452 0x192417b8446872f 0x15c436f89e10282))) (q (q (w 0x256c1fb810108f2 0x21d44ce849b1582 0x21b443588730fe6 0xe5c4aa88651026) (w 0x24ac369899f00ba 0xe5e31c83170dae 0x21e442f8ed11a2d 0x25543d543f780ba)) (q (w 0x7d41fb83970f5a 0x12403386d3133e 0x6040a18383062e 0x10042a183eb1576) (w 0x49c09584b11d5a 0x137c23281930196 0xd2c1358b9915a2 0xcb419486390902)))) (q (q (q (w 0x16642c8859506ce 0x1740008b0502b2 0x278403b864883eb 0x1ed423c856f147a) (w 0x225c4118bd512b6 0x152c06680d11182 0x1ae44638b3d042a 0x26ec4668b3f1692)) (q (w 0x16442cc8b0503ea 0x17404b81590b2a 0x192a0acc00106ce 0x39dc31141f58442) (w 0x22f2135c90f1a62 0x304444643979dfe 0xbfc32544099216 0x12943e2441587ea))) (q (q (w 0x111e553885c887f 0x37942938eff1e8d 0x1b544ee84a504d6 0x18e418b86d91452) (w 0x124e03f8a3c8917 0x39da24dc22106e9 0x233a268cdd512ce 0x2fc411088ab082a)) (q (w 0x2cc45998b370e7a 0x150e60688ce882b 0x151e3fd84d30ff1 0x152e59b8e3f0da9) (w 0x170e46584d31171 0x44c2768561169d 0xfa4570879b06a2 0x17420d8e83122e))))) (q (q (q (q (w 0x1204196832b0652 0x1fe46ea8e2487d3 0x111c24988fc8ba3 0x124c40144478b9e) (w 0x111c51d82ff142a 0x28a477f4447894a 0x28ec36c85fd1cee 0x2fc417f8979175e)) (q (w 0x17458284a50ba2 0xcc0cb80428ba7 0xd4429184690702 0x122c5fe89010a4a) (w 0x22f4487822107ea 0x129431c84e90ba6 0xfa4258805d160a 0x5642408d1909be))) (q (q (w 0x111c2e840338002 0x22f47248efe832f 0x2774514826b032e 0x2aec18b86d50db2) (w 0xcc2c7859314be 0x1745828639094a 0x346426f83e90962 0xce00081590902)) (q (w 0x241c295858f11fd 0x24345618eff155e 0x175c4ee8a290c4a 0x28ec36a86d90baa) (w 0x1f1440582ff12f2 0x20fc45389151222 0x12c41f480331176 0x18e42408d1909be)))) (q (q (q (w 0x4582815906ce 0x124c462403380ba 0x8c452f8b351156 0x1054110858f0b26) (w 0x31d402e8b05166e 0x2e2402a41979666 0x16a41fa88671156 0x186c59b82211582)) (q (w 0x12c426f846d1386 0x1745828639032e 0x24ac17f8b3318ea 0x25e436c8a290dae) (w 0x15601985470a86 0x334c53a846d1e09 0x1b544ee80550b86 0x2c142a182ff12f2))) (q (q (w 0xcc2a38c7500ba 0x65e11888c480ab 0x2b042e68a930b1e 0x24c436b892b0c0e) (w 0x2c1431c8b370442 0x34642368c7500ba 0xcc59980550986 0xce00081590652)) (q (w 0x2b442328eb309bd 0xcc1a5848102b2 0x6cc40140558002 0x1e9417f8d310ff6) (w 0x8846c241b385fe 0x1f1c118c901121e 0x304461a88928697 0x2034489886101aa))))))) (q (q (q (q (q (q (w 0xfa602e887b119e 0x39dc4958e5301e9 0x28ec36b85cf1cb6 0x2c1431c81b30626) (w 0x8c446740f580ba 0x17458284a501ea 0x8c617f825e81eb 0x231a20ac68710b5)) (q (w 0x8a420a44479532 0x6cc2e68ac30b8e 0x6ce276805d0de6 0x3ab40d9834b119d) (w 0x27120d9c4b10986 0x2314438834b81aa 0x8a420a8ac1047e 0x181c2e685c71526))) (q (q (w 0xca40d984df08da 0x270427681590002 0x24ac36a89dd0da6 0x17458283170dae) (w 0x166455d84470c72 0x15401985950b22 0x1fa406a83f68003 0x17458288cd10f2)) (q (w 0x12c407a8eac8367 0x11b45608b7c81eb 0x24ac7bc80f509be 0x17458283170dae) (w 0x2aec0d980010c72 0x15401985950b32 0x3d41408d1881eb 0x166455d81b30002)))) (q (q (q (w 0x15401981590b2a 0x197c2c78b6a8003 0x28ec4ee85cd0c4a 0xc4c2588c6f0daa) (w 0xbfc15384831786 0x2c744168b1b1646 0x17431c8b0b027e 0x34fc48b40338002)) (q (w 0x2cdc6a38b3080ab 0x2aec02a85470a86 0x3d631c858f0b2e 0x13b47558b391a39) (w 0x52479e81430616 0x18445a785eb057a 0x2b847078e19024e 0x106c74180091522))) (q (q (w 0x12fc77080f500ba 0x50e25884d90982 0x184414e85cd1475 0x3b1459a41598c2e) (w 0x22ac7a48d8b0b26 0x2f243c983f510ce 0x2cdc11083150dba 0x150c17f81590a4a)) (q (w 0x3d40a185471666 0x130425f8ead1dc2 0x17431c84b109b2 0x50e06180f681eb) (w 0x22ac65680d5054e 0xfd444a88670fae 0x2b542d384bb06de 0x19d451486250c42))))) (q (q (q (q (w 0x1b5436b86d913ba 0x2cdc59883150ada 0x18e42c785971576 0x151c17f8b3300ba) (w 0x8fe03f8fb48367 0x17431c88ab0372 0x30c01f42819666 0x219a01fc0f701f2)) (q (w 0xfde02e886909a6 0x10563eb84d30fb1 0x22ac65680d50285 0x12ec1b783f5112a) (w 0x2b0c56a86210b4e 0x18e459b82210ada 0xbfc2368b330b5a 0x1b5c33a86d513ba))) (q (q (w 0xa9c5b686d91452 0x50e2a383f7082a 0x6e42698ec51b15 0x164c08a8b351576) (w 0x10540a18b311686 0x2bcc1d681b307ee 0x137c593854308da 0x17401980f51786)) (q (w 0xce00085ad0bf6 0x34c44ee8c2f1009 0xc5c51d86d505fe 0x2ffc43a40f58c72) (w 0xa9c43588730fe6 0x3ab4258805d01ea 0x6ce1ac89368287 0x7dc09681111ea9)))) (q (q (q (w 0x1d449980cb134a 0x28f43698d170366 0x240415382c102c2 0x17340a1887b0f8e) (w 0x166455d865f02fa 0x18e400485950b22 0x3ab4637803300ba 0x50e00084d91dc2)) (q (w 0x16444638c151691 0x268c3fd87b5054e 0x50c4dd88bf0367 0x25c019805d1d5a) (w 0x22fc0d98b3e8287 0x25c0a18bc31376 0x50e019800100ba 0x6ce25f84c115d5))) (q (q (w 0x21d417f856d1795 0xa7415388730fe6 0x362a07ac05d01ea 0x2404430844782c2) (w 0x173407a887b119e 0x165455d84ed13a2 0x12c426c8ead0366 0x50c2cc859100ba)) (q (w 0x289207ac0330002 0x6ce0a9814d057a 0x21cc3f98a2f10c5 0x1f2451787d28917) (w 0x115c24580d50fc6 0x115e02e8945139e 0x18e422b86d30e51 0x1fac223890088af)))))) (q (q (q (q (q (w 0x2aec19b845710f6 0x6e41f585950802 0x3f408a8129094e 0x12240be872f0b12) (w 0x3d45e184df08da 0xcc0a185910b32 0xce02e80010366 0x18bc0a785590b19)) (q (w 0x2d7c6b489d1057a 0x17426c84cb0d16 0x149476340f58bce 0x3f5c51482730b4e) (w 0xc4c11081150db2 0xba41538b37095a 0x1054579856b0782 0x35045918b3307ee))) (q (q (w 0x3d45e184df17a2 0x17400081b30c72 0x2c1c38440f58066 0x6cc26c89d11356) (w 0xcc00085e700ba 0x1644017414381ea 0x9bc4fd4447906a 0x1cbc08a802f1fae)) (q (w 0x350424384470b22 0x3d40a18bc309be 0x1740d980330bce 0x2dac41640338002) (w 0x3d42c7865e81eb 0x1b542e689dd0c4a 0x31bc17f8b6d1476 0x13642588639105a)))) (q (q (q (w 0x2c6c153813f1616 0x386a07acead00ba 0x8d4570879d024e 0x166c6a4844d0802) (w 0x34945918b0b0eca 0x37dc49886d3146a 0x17458d82a7153a 0xb7c3ce41439d5a)) (q (w 0x7dc6ab8229034e 0x164c42681610506 0x1b4c49989c10286 0x18a46fb82211262) (w 0xddc69286110b9a 0x26ac6188c6d06a6 0xa9c07a84cb0992 0x2a7458d8b2301f6))) (q (q (w 0x3ab426c805d1616 0x50e77f87be81eb 0x18e417f8ac31e92 0x111c1cb87c6888f) (w 0x1b5436c89dd1452 0x174515840907ca 0x32846b4439797e2 0x28ac1538396888f)) (q (w 0x38c093859b1c36 0x1b2c29d8d610196 0x322c2928ead0962 0x130c25f84470366) (w 0xe5e02e84d901ea 0xbfc153854b0625 0x151c2a183f71662 0x3ab42588639072e))))) (q (q (q (q (w 0x22321cbc0f50986 0x115e3d7887f1dfe 0x219c3d68eff10e9 0x8a417084568917) (w 0x28a424589c50cca 0x17431c83170db2 0x3af443a44939576 0x21ec43387f30f5a)) (q (w 0x49c2c98493054e 0x1b2c29d8d610196 0x6cc64585251d5a 0x136426184bf088e) (w 0xe5e07a839700ba 0x22ac557815d1b15 0x189444a881f1166 0x8845e489dd07ea))) (q (q (w 0x2cdc2ea85d70daa 0xd9c29d8a3b0626 0x170c36582ff054e 0x151c599854307ee) (w 0x6cc6458525072e 0x1364258805d0c72 0x407a84c31d5a 0x304443f40f58066)) (q (w 0x1740dc84d301aa 0x37844bf415d87ee 0x12ac21380bb1af2 0x2bcc62b815d022a) (w 0x151c20a85c3090e 0x2f0c26f8b271646 0x3d6019800101ea 0x138c0b089250581)))) (q (q (q (w 0x201440488030fe2 0x2d2a1cbc6390f4a 0xcc24285f90b2a 0x40d984d901ea) (w 0x29c12a449380ba 0xa0c68b850f00f6 0x138c0b08a3d03ee 0x1ae449989c11246)) (q (w 0x16642ca86d3109e 0x231c5a482211262 0x23043da82a70b22 0x124c4dd88cb112e) (w 0x3ab407a803300ba 0x3ad43654255812e 0x6cc12a84d901ea 0x222a249c05d0002))) (q (q (w 0x169c1f486650ada 0x365c0dc8d7701aa 0x23c04581290dd6 0x149422383eb00ea) (w 0x322c65483770926 0xa9c18b86d91452 0x6cc2c88595039e 0x95426184bf00ba)) (q (w 0xcc00085fb09b2 0x3d42cc8abb1d5a 0x138c5ba43e98c72 0x222c444888f1126) (w 0x199411482e10812 0x128c09680cb138a 0x1d0c1f4838307ce 0xa9c1cb83170da6)))))))) (q (q (q (q (q (q (q (w 0x16542cc8abb039e 0x164464584470a4a 0x17ec02e86390366 0x136407a80330002) (w 0x95425f84c31d5a 0x223457b8892839f 0x50212ac7f51116 0x19540d5822d0a56)) (q (w 0x3340fb82830a1e 0x345c49989c11246 0x138c369807b00ee 0x2d2418b8a3d02c2) (w 0x165455d8b3d0d72 0x225c41186390b32 0x26ec15387b51182 0x232c463805d012e))) (q (q (w 0x3d40198097167e 0x1de00081cf1786 0x1740d9858918a9 0x137c2438bc301ea) (w 0x1dc0198001039e 0x2132000c0f50b22 0x2efc2cb8df71aca 0x20b409f843905fe)) (q (w 0x2c8c1f689ab066a 0xf0c26b84b11616 0x11e437040338002 0xba405f8a530156) (w 0x2134317815f027e 0x20b42b5856f0b7a 0x2b542d485230b2e 0x4bc69284f70a66)))) (q (q (q (w 0x19f433a8a2902ae 0x345c1ba89c517fa 0x24c436a86d70db2 0x88458b8b1d0092) (w 0x2454e84650196 0xdcc0c989831bee 0xcc1b38c6b06f6 0x2c8c1f686390552)) (q (w 0x135c02e8b1b0eca 0x2c542588b9b0002 0x41f6849a8067 0x1d6c4ee8af680ef) (w 0x14946fb8b6b0b4a 0x20b409f84430c22 0xfb431c89ab066a 0x135c2588b0b0eca))) (q (q (w 0x2fe01980010786 0x2dac30f899b1261 0xa742e685e7105a 0x3a446fb8a9d0c22) (w 0xcc05f8c6b06f6 0x431c84b109ae 0x8f449840339646 0x2a7453380bf8442)) (q (w 0x17458d800107da 0x41f680be81eb 0x37dc07a882c817f 0x32c68b40f58eca) (w 0x4c0d281570a42 0x88c201879d0606 0x2c2c5918597109a 0x149409f805d1636))))) (q (q (q (q (w 0xfb454e822117fa 0x2c5c31c8df70002 0x251413c8c7d008a 0x1b4c6928de9173a) (w 0x244988077078a 0x426e8a9d07fe 0xab46fb8b0b1646 0x17415f805d1636)) (q (w 0x309c1ff4193962a 0xcc0c9800117c2 0x3d658e80f50eca 0x2c8c06e80e3162d) (w 0x73e05f8df68327 0x2c741538a9d0eca 0x350211ec05d1636 0x119a1cbc5e71ad2))) (q (q (w 0x120c0c98b1712fe 0x8b452a43e79646 0xa1444a881f046e 0x3ed4065807b00fe) (w 0x444214825708ce 0xc141f380110092 0x31f42cb8633109a 0x13dc5f0839701f6)) (q (w 0x16a42b886d31382 0x1d9449886d91452 0x37ac15e81810292 0x149430b83ff078a) (w 0xfb454e822117fa 0x2c6c58e82a70002 0x18e411e882d1bee 0xcc07a8b230906)))) (q (q (q (w 0x2e4c548407b80ba 0x18442e6807b1a4a 0x2ff43698525146a 0x3ec6fb82211262) (w 0xa9c11e882d072e 0x3d42418b1d153a 0x2c8c00083ed0c72 0xcc02e8b1b0eca)) (q (w 0xab40e78a9c80f7 0x3d658a805d1636 0x88469281251a5d 0x20b454985bd00ee) (w 0x11940658b1d01ea 0x2c8c31c8c6b1306 0xcc02e8b1b0eca 0xdcc1bc837b0652))) (q (q (w 0x403d8a9d1bee 0x2fc41640f5962a 0x3a44635829d072e 0xde46fb8a9d01ea) (w 0x2c8c3b2803300f6 0x23e2019c00100ba 0x784486407b80ee 0x2fc04a890681eb)) (q (w 0x10fc1108bfd1c92 0x17431c8b0501ea 0x204ac00107da 0xfec4ef412589b6) (w 0x1ec48341cf8002 0x8845fe8e49017e 0x2c1400083ed0c72 0x104c612407b80ba)))))) (q (q (q (q (q (w 0x41fd89b915da 0xab405f41e18066 0x239c47b88eb0f76 0x1740f088f310de) (w 0x2c142938a3883c3 0x1fa43f087a30fca 0x41f6805d0c72 0x73e01981e1039e)) (q (w 0x1edc3e384b90f49 0x2c1407a809500f6 0xcc0e7859500ba 0x1f945338c14812b) (w 0x1f6c3f187d10f46 0x25402e87c90fd6 0x17b44e589b8812b 0x2e8207ac00107f6))) (q (q (w 0x23544018889020e 0xcc1fd83e2839f 0x426e8125012a 0x1eec03b87de812b) (w 0x26e44798d5911d6 0x2560198001012a 0x2ff42ca85270d71 0x26ec15483ed0c72)) (q (w 0x25c3da822100ba 0x233401980011692 0x261204ac097012a 0xca0f0c00107da) (w 0xbfc3e4423d8b2a 0x1b744988315054e 0xfb431c8ad50ec6 0x2b2a1bcc2210002)))) (q (q (q (w 0x3b844dc83fd047a 0x401980950906 0x231c75b88be847b 0x25c3fd87b51692) (w 0x37d446743e3847a 0x25411e89bd07c6 0x25c01983fb07fa 0x1bc40a340338002)) (q (w 0x426d84dd0836 0x34403c40958066 0x6444e3809f019a 0x1cfc29a8189043a) (w 0x181425e86df0dd2 0x39dc135847b08f2 0x2774495866f175e 0x25e436a86d70db2))) (q (q (w 0x23a44038d310fca 0x21d448688371146 0x2c141f68639116e 0x31f404a850500ba) (w 0x1e63e0800109ba 0x13740198e830129 0x12f453140958002 0x11ec23c8e250da6)) (q (w 0x2ebc73b897909c6 0x201c3f2890b11f6 0x1e448688a311d2 0x2c142228033091a) (w 0x1e6481809500ba 0x3b5420d86cb08a1 0x243a04ac0330002 0xdcc232407980f2))))) (q (q (q (q (w 0x24143af888e812f 0x12ec5dd41918f86 0x29d429885770ada 0x12345f18b41091e) (w 0x8765f882ff0066 0x8f648383790f89 0xfb45158191043a 0x27743698a350002)) (q (w 0x28a436b892b0daa 0x2c145f889790db2 0x3124173421d80ba 0x10741d380671672) (w 0x45425684ab077a 0x402e84db043a 0x87603c84450066 0x9ae3e180bf1209))) (q (q (w 0x2b5417882210f5d 0x1e044ee8a290c42 0x18e42e786070ef6 0xf8e2b6800107da) (w 0x2c141f180bf0f89 0x25410e43e380ba 0x8b417b8fa2843b 0x15c42b786e90cb2)) (q (w 0x28a429985fd0b52 0x11e436a86d917fa 0x2ebc498847b0442 0x18e440687eb0f8e) (w 0x210c484800107da 0xaa448988f51152 0x25403c805d10f6 0xffa03cc21d122a)))) (q (q (q (w 0x403c832d0662 0x10444c3879e80f3 0x130c4e584510836 0x1e6019800100f2) (w 0x263a04ac9a70001 0xff41fd833515da 0xcc04ac0950002 0x166442a421d80f2)) (q (w 0x165447184e303c2 0x23ac3dd812317ce 0x544479886f11ce 0x54c27e814d0a06) (w 0xcc02e8079043a 0x1b2c76a8b7680f3 0x120c77080010986 0x12a463483fe83c3))) (q (q (w 0x2540008467024e 0x87624181e11dc2 0x1ebc15382f10131 0x49c25643e78f46) (w 0x8742088335077a 0x120c770800116ee 0x1e401981e1044a 0xfa428c846887d3)) (q (w 0x10447708ca915fa 0x8940008b77043a 0x1e4241803303c2 0x6546d58dd2843b) (w 0xdec74885f3057a 0xe9c03383ff1526 0x4ac23184ad18d2 0x894274805d024e))))))) (q (q (q (q (q (q (w 0x254000821d08a2 0x1e40f084831dc2 0x151430b42258066 0x5240a282bd18fa) (w 0x37a43168279060a 0x12b41e281af022a 0x8944c18af116e6 0x8742288be1083a)) (q (w 0x120c770809503c2 0xcc000805d00f2 0x25617f81f480f3 0x2cc42a18b371666) (w 0x12c403c83ed0a8e 0x78601984c30002 0x20020fac8eb0669 0x239c3dd88f7012a))) (q (q (w 0x130c25883ed134e 0x12fc0f083fd03ea 0x78600083c30066 0x299c10ec0bf1665) (w 0x1e459b8b3107ee 0xa042cb8b34844b 0x2bfc7ca81b9022a 0x173439082e91386)) (q (w 0x16a42b5862d0c66 0x1b5c36c892b1452 0x2ccc49880770442 0x17431c841514ce) (w 0x2cdc63a83f707da 0x4112854308a2 0x8960f0803300f2 0x270c1148417196d)))) (q (q (q (w 0x11dc17f8a97171a 0x201c3f28a6701aa 0x243403c88c90066 0xff40fa805d10ea) (w 0x894000890f07f6 0x6c42cc817c8503 0x21d21e1c00107fa 0x22321f4c05d0552)) (q (w 0x1aec4ed8235022a 0xfa448585cd0876 0x7d414080f51526 0x2324475890d10ea) (w 0x78403c803300ba 0x411283fd07f6 0xf8c540888a8503 0x1e40dc828104d6))) (q (q (w 0x1e8a1f4c2a900ba 0xf0c535440986f2 0x12ac07e80bf0f5e 0x2fc3dd43c3882e) (w 0xff41fd83c3066a 0x165403d43c38002 0xf0c3df87e300f7 0xcc11282810552)) (q (w 0x2fc3d643c383c2 0x17458283c310e6 0x299c05f43c38502 0xf0c11e8878817f) (w 0x9aa11ec28100ba 0xfa45828dfd1502 0x17403c81b90502 0x37fc1f188728787))))) (q (q (q (q (w 0x17458283c304d6 0x8f611e828100f2 0x17443c80bf0501 0x2fe11e87c5120e) (w 0x8943e3807b0501 0x1ee05f87eb017e 0x45405fc3e10959 0x8940f0803300f6)) (q (w 0x112c752407b8002 0x181c3e887e70fa6 0x8f602e863915fe 0x24ac11e892d10f1) (w 0x6e436986d71382 0x3f408a8b0507ca 0x3d42e6843b13b6 0x1ec4e58a931372))) (q (q (w 0x8941fd83fd0502 0xcc000805d03c2 0x35469b407b80f2 0x1f944468d311216) (w 0x1f8a07ac05d10ea 0x3b241a541e18812 0x3541f3822106f2 0x17403c81b903c2)) (q (w 0x1eb43af886283c3 0x1740c881e110e6 0x30420c8c00107da 0x224c489880d01aa) (w 0x3d40c8887b0fd6 0x3d602e80790372 0xa9c598821d166d 0x10542a1807907ee)))) (q (q (q (w 0x145432f419180f2 0x10642f4803d0c22 0xcc26d84dd1372 0x6cc03d800107fa) (w 0x64407a807b00ba 0xe9c6c08cf8807b 0x17426d84ad077a 0xcc08a80790002)) (q (w 0x135c77089a681eb 0x2fc019807b0002 0x401e811501ea 0xe5c2e1403d8066) (w 0x17426e854702ba 0xf4261807b0002 0x1e603c84150066 0x41fd83fd16e5))) (q (q (w 0xcc261807b1396 0xcc07a80788067 0x1dc6924033807a 0x5742e1403d8b1e) (w 0x3afc30840798a8e 0x1b2c000837b1d22 0xf46fb407b8a8e 0x2c7454e8b150066)) (q (w 0x30c1158688807b 0x3cc42948838817f 0x17ac15e8181017e 0x184425c861b0976) (w 0x339c2bc81590c2e 0x2f241108a1b0a4a 0x120c019800107da 0x277454e813f1646)))))) (q (q (q (q (q (w 0xc4c36c8a290daa 0x2c7415382f10c72 0x2fe6fb805d1636 0x13942828dcf06c1) (w 0x195c200872b0b76 0x4bc44c846708d2 0x33406880fd0206 0x2a3c6ab87a10196)) (q (w 0x3ec63582350132 0x27044a28a35017e 0xbc4189813f0da6 0x1e7401e8483054e) (w 0x20b458e8b231636 0x1524000805d0c72 0x3a0c0a340bf8066 0xe641d08a1d15da))) (q (q (w 0x30e01989590836 0xfdc0198b89166d 0x30c0dc854318ea 0x3d602e8125017e) (w 0x17443a82d51215 0xca0a3c0010066 0xb5447e415d8b1e 0x24ac1f68147179e)) (q (w 0x18e417883130dae 0x30140ae84110802 0x51e019800109ba 0x8d46ab85070b75) (w 0x2444405890d1792 0x297c0a388ff0f8a 0xfb4602840102ba 0x3d43c18125017e)))) (q (q (q (w 0x28d44e0800109ba 0x18e417883130da6 0x2820a3c05d160a 0xa1c10c81df01de) (w 0x13945e785070afa 0x18143498703186e 0x24ac33783b913c2 0x11e423d89c1146a)) (q (w 0x1b5c36c89af04be 0x2db42e78cd30da6 0x1ebc3fa888f05fe 0x2244431888510fa) (w 0x41f68639028e 0x2fc24680330a92 0x2c1407a8783088a 0x134427240a180ba))) (q (q (w 0x100439585b90b76 0x1b4c2558657146a 0x33406880fd0206 0x8d404c8a8f0626) (w 0x2034449891305de 0x21ec42188a90f8e 0x152431c80a1122a 0x3d409280bf0066)) (q (w 0x195a050c05d160a 0x34452886e90206 0x11e423d83b9019a 0x28ec12f80991002) (w 0x227441584f317d2 0x174437823505e2 0x23dc732888711de 0x17458280a111e6))))) (q (q (q (q (w 0x300c530409981ea 0x1b4c5288a3501fa 0x2c1417883130f92 0x1f4411a87e90c72) (w 0x1fac3e987e700ba 0x49405f80f50132 0x106c2418c048133 0x1ba41b8803e8143)) (q (w 0x15e40ac86590976 0x16a467385250312 0xfb431c82211792 0x1b5c33a86d513ba) (w 0x13745b686d91452 0x151c5998b370002 0x8ac05083f7054e 0xfdc06a8d131a3e))) (q (q (w 0x134c40f8895115e 0x1054050854705ea 0x150c0dc84d310fe 0x2fc092805d0142) (w 0x10440f9403f8132 0x2ddc602815d060e 0x1e4050c0010906 0x2c9c56c8610819b)) (q (w 0x140c198833309fe 0x33420a40d18bf6 0x26401f80d10142 0x2efa01fc125017e) (w 0x2660008ed50836 0x163c03bc077032d 0x31d459b8b330442 0xf409280c3082a)))) (q (q (q (w 0x10f46fb403d8066 0xab4416813f0462 0x286564805d1636 0x119c57c81c70325) (w 0xcd421483bd078a 0x2c8c6358b0b0066 0x28458a40bf8002 0x4e2050c03d163a)) (q (w 0x17462482e7038e 0x15940718b390066 0xcc08a80011306 0x95c56340c3866a) (w 0x174061815302a2 0x104401981151686 0x45425684ab083a 0x7146158b34819b))) (q (q (w 0x298411482e7034e 0x1b4c23b8a351156 0x2ccc17f89791386 0xab401986390a8e) (w 0x170c63a85cf07ee 0x100406684150a86 0x28408a81250956 0x3d0a01ec03f007a)) (q (w 0xbfc51881590972 0x2ff409f8a9d0a4a 0x120c153821502c2 0x2c6c6928df7109a) (w 0x18e44168b1d1646 0x163c00083ed00ba 0x286019803d0b26 0x1ee06884b100f5))))))))) (q (q (q (q (q (q (q (q (w 0x158417385c10541 0x1ec25584ad0aca 0x2d0c57980990a86 0x34402e80a1022a) (w 0xcc01f803d0b1e 0x197c32d8a9080f7 0x4591848316ee 0x266019858f01a2)) (q (w 0x4545a186bd0001 0xfc01e807b0132 0x23c096403d8066 0x1ee0b081ce807f) (w 0xf404cc5910065 0x2aec1ba8b14807b 0x164c1cb8d251bee 0xcc1f6805d0b1e))) (q (q (w 0x137426d8b1d007a 0x1ec42640a18002 0xa0c01985930b1e 0xbbc18986d31382) (w 0x1e7411a8639027e 0xa9c07d805d1636 0x2fa03dc05d1636 0x163c6358be11be2)) (q (w 0x426e8b230066 0x1ee58e80a100f6 0x272c0008ed51f39 0xf4019807b0986) (w 0x2cdc03b8c748143 0x1742c983971576 0x137420a807b0986 0x163c0508b330002)))) (q (q (q (w 0x205203bc033007a 0xe8469d88191ab6 0x32c09380e3095a 0xf401984c300ba) (w 0x7240f28af880bb 0xffc5ec81f3078a 0x261c4c18af118c6 0x130c4e5800117c2)) (q (w 0x13bc01e803300f6 0x2d5406184ac8143 0x1074050812700ba 0x163c6028be11576) (w 0x272c00089870b26 0xf4019807b0986 0x3724532405d80ee 0x45462a84ab0aca))) (q (q (w 0x130c000807917c2 0x6019803d00f6 0xce75289f91549 0x1dc02e80010829) (w 0xf649e80018132 0x176321863d121d 0x242445e8def11bd 0x1e67c088de80ef)) (q (w 0x235a03dc3bf0745 0xb423440999ede 0x18fc48640a18062 0x10045b340bf8c7a) (w 0x11a405083608187 0x2e92066c0e512f6 0xb2c56140d18002 0x1c743c485551bde))))) (q (q (q (q (w 0x3b4c49c893d153e 0x3be000856d0c7e 0x265a07ac2f10131 0x38c68d40fb80fe) (w 0x2efc2008b64824b 0x47578e9e827f 0x2efa0acc107028f 0x1a9a0aec8bd0186)) (q (w 0x1da0c8c00102c2 0xbc47a440779276 0x65e17881468327 0x201c402838901dd) (w 0x6e611087be81df 0x64c0cb810701dd 0x2fc077cb7f13ba 0x30fa0c9c0010962))) (q (q (w 0x45864197943a 0x3be25880ee8393 0x31bc0668f6b06c1 0x3d2066c0e508d2) (w 0x2fc25881930f16 0xbd40ac41938002 0x2fc25887f902b3 0x12c40ac8806839f)) (q (w 0x5946af41df817e 0x33428685110fe6 0x4242bc85db0676 0x319c20f85270216) (w 0x200c0a386250c46 0x1fdc1788c5b177e 0x31bc2c787ff0fda 0x12c40ac8193039e)))) (q (q (q (w 0x2dfc4ee863b0dba 0xb1405f89a915ae 0x564405800103be 0x30e2084c0bf0962) (w 0x50446a86b70676 0xfc42bc85db0b1e 0x319c3128623064a 0x1b744ee86ff18b6)) (q (w 0x12c431d8b7f1272 0x209c46888990a92 0x2fc00082f1115a 0x64c08488dd11b2) (w 0x163c00080ee8213 0x197c17886fc81df 0x277477084b118de 0x424077800116fe))) (q (q (w 0x42e770865e81df 0x1712077c64101dd 0x2920a3c6110a2e 0x464782150b2e) (w 0x51e0a3846482b3 0x5620c9c4390886 0x163c07a87930dba 0x3d607788d90962)) (q (w 0x12c46378c0b0215 0x3d417888d90c7e 0x3be000810901de 0x12c42c7807900ed) (w 0x4077890f0c8e 0x31bc09f880c80ef 0x243c32388df0962 0x136400080ef00ee)))))) (q (q (q (q (q (w 0x1e658880a480ef 0x2012077c38916e9 0x3d60008b671802 0x2423380e51a39) (w 0x2dfc50080f48213 0x100c3db40f58002 0x3d44d087fd11ae 0x31cc3d9413f96fe)) (q (w 0x56600087f9116e 0x10040528001027d 0x4fe00081970b2e 0x1edc0e7c5271dfd) (w 0x1d6446e88d511b2 0x1004000893d01ea 0x56409f84ed0212 0x132426584b1058a))) (q (q (w 0x191445d40f580ee 0x3d677280f48213 0x119c68e80b30b95 0x25ac4b78312827f) (w 0x431d86dd160a 0x202c133880682b3 0x100424b8c011f1e 0x3942348467066e)) (q (w 0x1b743bc8ad702b2 0x18ec49e89a91402 0x12c42c980a516fe 0x163c0048619058a) (w 0x3b94000807701ea 0x164c03c88d882b3 0x56400087fd05de 0x39c640407981ea)))) (q (q (q (w 0x56610a831081eb 0x13b42e3828d13a1 0x1a2c4d5853b1ac2 0x77e2f386111dc2) (w 0x139a0f0c07700f2 0x3942ae82bd0ab2 0x3b844d581f39ac2 0x1a2c2f38b5f0c22)) (q (w 0x1e603b807903c2 0x17140f0c19709d9 0x4fa10ec32b0652 0x12044d5413f83c2) (w 0x239a112c9b703c3 0x30e4588a1d0186 0x1e403b82c50449 0x1e6582831680ef))) (q (q (w 0x2452115c0011419 0x3ba118c6410c8a 0x8f63a1879b09c2 0x9540e487890802) (w 0x224c3fa888d05fe 0x956118887f1116 0x304a12fc0011825 0x8c4133c001160a)) (q (w 0x33847918f1a84d7 0xa0613580011a62 0x32c464489e91f5d 0x165c0be84cd0502) (w 0x31bc258807704aa 0x249c3e3428189b2 0x18ec36e83170442 0x8c4582826b1a62))))) (q (q (q (q (w 0xa042cd82030002 0x80e258807704aa 0x2efa12ac5df1179 0x20f423e84650a36) (w 0x80e63782030872 0x3340528f2310c5 0x107c00080770b26 0x163c63784d9177e)) (q (w 0xa0621c8ba884d7 0x1dc448826b1119 0x1b7403c426b8406 0xab6000863b0543) (w 0x3945908ae51f4d 0x8c455f82ad0597 0x1364637859302fa 0xb561fa8bfc855b))) (q (q (w 0x80c2c782ad04d5 0x41188b7e8407 0xbfc258809913ba 0x26610188df0ffa) (w 0x5f4118c0011621 0xbfc04c88d90b26 0x31bc10188df0ffa 0x5760ae89088133)) (q (w 0x237a101c2a70fb5 0xfd404a426b8c82 0x1fd444687af012b 0xab643f888b1126) (w 0x3ea183c2551475 0x20143d2838907ea 0xc1c51d8e251a62 0x1ccc14e8069034e)))) (q (q (q (w 0x4ac09386170b96 0x119c2e685190a36 0x2afc63e814708ca 0xa9c60a40698002) (w 0x22dc3eb88670f66 0x184207dc7f9116a 0x17343df89031d16 0x28a424a86230712)) (q (w 0x1b5436c899f13ba 0x417f83150da6 0x1c544b54147957e 0x1f241c482a7060f) (w 0x51c40287f3100e 0x3ec20080010c82 0x36d4369406980d2 0xe245fb83f500fe))) (q (q (w 0x243c43d87eb0f8e 0x403488bd1212 0x3944f489ee80d3 0x31f4156806901f7) (w 0x5f42cb84830012 0x31bc03b84b10b2e 0x64c26683c900f6 0x3b6a004c0990906)) (q (w 0x2bdc0be80699336 0x2364135859705fe 0x2446f87fd11ae 0x2dfa004cc6f0962) (w 0x57203dc0010c82 0x280403d890f0c8e 0xab41dd80fd092e 0x2a4420084830002))))))) (q (q (q (q (q (q (w 0x120c08585c10bd6 0x2543db407b9522 0x237c3fe88d711b2 0x12c4004807b115a) (w 0x2604c8c6f00ee 0x445b82551621 0x1ef40b087ac80f7 0xbfc6158d5d028f)) (q (w 0x1e9403f819082bb 0x1ec0ae87f31006 0x33203dc641157e 0x1fc4da40cd8596) (w 0x1fac3e3816117ee 0x22f4480890f10f6 0x5f455f80cd00f6 0x15a42c981a718de))) (q (q (w 0x13341e3810b0b7a 0x2a44140841f15f6 0x120c77080090b1e 0x2072004cc6f0132) (w 0xb8c1708249037a 0x5e40738b2080f7 0x21fc5b3888a8133 0x57651f8ac2819b)) (q (w 0x5f62e58bb712ed 0x93c75381730525 0x1a60348ac28323 0x4e20c9c6410e21) (w 0xaa458f426b8386 0x23ec0b088748503 0x22443228b66855b 0x222c44184b103be)))) (q (q (q (w 0x132c264813f0802 0xc5a09fc88703c2 0x854165c2810dae 0x22341a5c5270677) (w 0x2942c7888902c2 0x224432282a90b26 0x18421bac00110c6 0x7ce3458b5d03e6)) (q (w 0x7844d583750bce 0x2443f813f110e 0x3c8c052413f80ee 0x1b821bac0010b2e) (w 0x12540828101070e 0x10c42e28401092e 0xa0430281650b9a 0x13b44598a470a4e))) (q (q (w 0x2dfc4958a0106ea 0x26ac1b388b71352 0x22d40848f2b10ce 0x22c445688bb0ff2) (w 0x12c44578895103e 0x30a084c0010012 0x30e46988f30c8a 0x8fa1bac0011351)) (q (w 0x85454a87bf0452 0x1f8c38389030222 0x8a47a18fb4847f 0x1f6c4f88215152a) (w 0x31f411f8b6711b2 0x11a40658597014a 0x107c772800106a2 0x26ac0f081970802))))) (q (q (q (q (w 0x132426584b10186 0x8fe004813f0212 0x100424a82a10e3d 0xe240f08215032e) (w 0x21ac437887310ea 0x12c42cb80a5047e 0x42400484c90996 0x314211fc0011dca)) (q (w 0x2b842e586c30196 0x12c45b384010c76 0x44470d42a18002 0x17145db817d0e46) (w 0xfd43df417d95c2 0x240c3df85271472 0x88416a435191f2 0x235446c87b70a4e))) (q (q (w 0x241a1a8c35116ce 0x10041a888dd0542 0x132c533859b02fa 0x30c0f084ed1dca) (w 0x2ed2061c0090962 0x30c09f417d8002 0x122a061c23f0212 0x21d42938b8b1452)) (q (w 0x3b94061887910e2 0xcea061c001047e 0x22cc29388671d8a 0x3b9445d8f2b116e) (w 0x58429382ca8213 0x238c47982151cae 0x7d40a9814d02a2 0x4fe26484cb1356)))) (q (q (q (w 0x8fe47d8ab10f81 0xd240dd86990dd9 0x7e40eb815f0716 0x16a40fd83d907b6) (w 0x43de83f500fe 0xa0629382808377 0x5841408c8503f5 0x27fc514823f0376)) (q (w 0x1b4c36b86d91266 0x11145338abb062e 0x41b380a51dca 0xaa40b0834a8377) (w 0x6ec46e88d511b2 0x3b942a48077027e 0x163c2c980a50212 0x4fe00080090186))) (q (q (w 0x85458282d50f59 0x21e443888750a4e 0x2940848ee5027e 0x4061858f0b26) (w 0x42600087308187 0x3d3209fc48303bd 0x4fc06141bb9cda 0x7cc4d5413f8012)) (q (w 0x157427e85e70906 0x30e00480c3027e 0x100444886450199 0x100418340cd843a) (w 0x42cb8197014a 0x4fc49f8f36827f 0x1f4c15b80cd0b9a 0x222c44886450712)))))) (q (q (q (q (q (w 0x26ac000888d10fe 0x12c426584c9044a 0x1dc4418009110e 0x25a407a8cde819b) (w 0x1c8c4d581e117ca 0x4fe3678b870a06 0x41c48d6d0929 0x26465880fa832f)) (q (w 0x4fc27e84ed03c2 0x33606680c30012 0x7ce5f2806312d1 0x11a422b833705f9) (w 0x2234293864501ca 0x894658858f1112 0x33444880090c32 0x3ea066c0770186))) (q (q (w 0x26ac0f08cb101ea 0x334004813f09fa 0xc0c49040cd8186 0x89458789aa827f) (w 0x30c03b88870bce 0x39b203bc009019a 0x7cc18083030322 0x107c2278099027a)) (q (w 0xa520c8c5e7098e 0x4fc753868b1772 0x93c263819109da 0x33403b85e7089e) (w 0x22ea004c0090186 0x422940779baa 0x33600084988187 0x12520c8c001092d)))) (q (q (q (w 0x422c421d8002 0xa06000845a844b 0x1272150c00108a9 0x41ec42cb8002) (w 0xbf600083da85ab 0xf72183c00107a9 0x4507433b8002 0xd2e0008b628693)) (q (w 0x25221a8c00112d9 0x43f743798002 0xe66000863a870f 0x24e21d0c00116fd) (w 0x45c543a38002 0xee60008b80874f 0x2ada1e1c0011761 0x45fa43c58002))) (q (q (w 0x29600080a48793 0x2a6a1eac0010e91 0x45a943d98002 0xf760008bf887b7) (w 0x2e421f0c0011801 0x44a643e38002 0xf9e0008c4687cb 0x265a1f4c00112a5)) (q (w 0x45cb43f78002 0x10260008e9c8807 0x1982209c0010d8d 0x477544158002) (w 0x10c60008ed28833 0x3c1a21ec0011ded 0x4525443f8002 0x111e00087a88887))))) (q (q (q (q (w 0x2f72225c0011e1d 0x436244518002 0x11560008d5488a7 0x37e222bc00113a9) (w 0x45ca44598002 0x11e60008f2288b7 0x291a23dc0011ea5 0x47b4448f8002)) (q (w 0x1256000895c8927 0x32e224bc0011f0d 0x41eb44998002 0x126e0008a2c87af) (w 0x257a24ec0011f95 0x454544a38002 0x129607e82ca8003 0x129e06a82a714f9))) (q (q (w 0xa02254cba30449 0xd9452b44d1867e 0x134e07280e106cb 0x9601880250701) (w 0xc61c48ee3118d 0x14da26bc88109bd 0x136e2d585a903ba 0x1852272c5970149)) (q (w 0x148a273c2b91c16 0xd7e29e8ca506be 0x141e3198bad07fd 0x287a121c2431d31) (w 0x39c604451781be 0x46468a82088a33 0x35842a245218386 0x14ce11087c28a63)))) (q (q (q (w 0x2b3a29ac18503ed 0x14da285c00d0a16 0x14d477a4543831e 0x1b743558f108a6b) (w 0x152e0888ce88a8f 0x1566188803d0da5 0xf0a2b2c9dd0741 0xba411543c38362)) (q (w 0x632280008aef 0x21722bcc2ff1db5 0x2044584457d8462 0x170e7438dc28b1b) (w 0xc2a2e8c24d1d29 0x1bc22e9cbe51f66 0x91618584c3048a 0xa522eac6f705a9))) (q (q (w 0x16446d945d78576 0x170c14c45db87d6 0x5fa2e1c0e3021a 0x5fe6878d110292) (w 0x177e7af8b8f0d15 0xb2a2f1c4070211 0x138c60745e9880e 0x17e662f8a708bd7)) (q (w 0xa02303cd79084d 0x3f453b461f9bda 0x28044e681910502 0xa0231cc6f90df6) (w 0x26545d1830716de 0x30c231dc6bf0d82 0x137c261859103be 0x64c7728ee11372)))))))) (q (q (q (q (w 0x3b844dc84df1652 0x2f5a0efc1931dca 0x192e77281930b2a 0x77e772848303be) (w 0x7d232bc5990445 0x794364465b8c8e 0x18dc30a827316be 0xccc2f884c91b46)) (q (w 0x64c1fe83fb0cb6 0x191c48546379dca 0x232420388d88cbf 0x8460c46618c8e) (w 0x2e8c28989d30502 0x1dac3b6838f1296 0x23ec27185b507aa 0x228c47488d91206))) (q (q (w 0x3cba010c8c9106e 0x26346cf861504e6 0xcdc0104665968e 0x64403a810107d6) (w 0x1db4355871d03f2 0x19942e685b50ede 0xd9c27183d50706 0x2364481880711f6)) (q (w 0x17ec330864703ea 0x132c26484b1034e 0x1664052819309be 0xf5659d865e8043) (w 0x16640528abf0042 0x18dc26f84c909da 0x16540c981df1dca 0x223417784148043)))) (q (q (q (w 0x105632388d9100e 0x236440381071119 0x8220ac647082a 0x102c1f540218b22) (w 0x1654005805700b6 0x185c31381ef1cd2 0x137c265861509ae 0x16403940578d16)) (q (w 0xb8c30a862703de 0x77c11180570606 0x3b9426f84cb0042 0x15e2c885990326) (w 0xf8202dc6471e5d 0x26aa26bcd4d1846 0x15c02d814d0d06 0x1cb426f81931dca))) (q (q (w 0x223202bc1931dca 0x1d417785db05c6 0x26cc36981fb061e 0x58414386bf1382) (w 0x23ec2cc80a51576 0x354308853b06ee 0x9cc15c87e510ea 0xa740108ee50be6)) (w 0x7d40ef88c900ae 0x191c40384c90996 0x31bc19309be 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139531660124684344),(4,1094496220117393614),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,80273610948624),(16,981903479915503745),(18,8560262142083443318919),(23,15705333967),(24,6774904233079173723743311811403790),(25,34758831188952601950634006),(30,3383424),(31,113809789468807),(32,14362820694),(42,601708682971479263127449272524),(43,8043753308019978862721),(45,98967590600833),(46,16912490617),(52,38690238422652148917960751),(54,16616688715103144019930474951534026758),(59,9298276038911934242894),(60,1441288232415264816),(61,73450656103665879947215002),(62,82209907568657337390530567),(74,37783101309053563033591825),(75,972895731106586825),(76,8966158069546815512711),(80,118761685377159),(82,1425454),(95,16644055165),(97,1540279456911474758),(98,1035947225669755014),(99,32340979549718945017839630),(102,1558296054712582170),(104,8389091376),(119,109412398870107956041179215),(122,972895730502393991),(125,8966085996559346057350),(132,576511335945879578),(133,1121530463070650568),(145,1099011914909573335),(146,118209513709706),(155,91819019944070),(156,94018043199622),(157,98416089710726),(158,124804368777350),(159,9335147005211651268781),(160,14905419600110310195234),(161,13577857542692556046415),(162,95117554827398),(163,1035927973007777808),(170,990912328974688403),(172,11806492730052850417711),(173,120410416005259),(174,13392899209596144156732),(179,10846928735012546469894),(180,10847144907794660253719),(181,10847144912192706764806),(189,2332724719933924086383570313297926),(190,8120623152),(191,623978908260229533159916683398),(200,1558296054712647706),(201,2064513),(203,32342160285473544417697806),(212,626468388938756412872705859722),(215,120960977576075),(217,16711983286),(219,10994520702001000833034),(220,128650444619825),(221,76473745663674068514472104),(228,2596457948433337581060219975884860),(229,1053937981860438154),(230,1053944578930204810),(231,13577348635934461648913),(239,14430101633),(240,1139536064883138775),(249,1094478076094898315),(250,116561924391024),(257,119852807692343),(264,13577348635934796931113),(270,1558296054712647754),(273,1450158),(274,1540279456911376406),(275,12148154536),(277,8590426160),(280,7583793199),(281,76171477315281164491440278),(284,344407132008025972183677077369175869145223),(285,11289668611578937106450),(286,562188345865896851137014916450586490265679),(287,91282385387625001750233135),(289,968375087236817043),(290,329432215540722745225565854967342843445387),(298,138552290164797),(299,1089971177462849682),(300,1089973376486105234),(301,52174511276858908223245567086349860904),(303,8590426168),(307,136351656706108),(308,1139544860908798132),(309,842269349062525062),(312,139102986346675),(320,1540278906820018198),(331,824256598410469415),(336,1540279456911474710),(337,123617129618052973334986786),(341,11142189231282564972561),(342,1035927977369919527),(351,16644513974),(352,1441222253261217809),(356,977398780709626007),(357,1558295504352788506),(358,7505387856700126030729720984199195),(362,1504246261309063182),(377,11585118260682304167978),(380,15089999657227509891106),(382,1504246261309030414),(387,1504246261309063238),(388,128106997809320),(403,14499591248083033849922),(413,1504245711217672206),(414,12359881541468409315402),(419,12027664488512367419398),(420,8389001245),(421,563016481593032760),(423,7674777890850203615367),(424,576491542320398358),(431,5050891987919620723782104919621766),(433,842270998598467723),(434,4706088545755149215797724698706054),(438,2329668603827925542803029412029136331589442111276283396130),(442,3440768),(444,576527280542253112),(450,2028466290842674116885172300431366),(451,4612231017761558331496),(456,12175256455500821782538),(457,138551150149809),(459,9335174031209676865718),(460,3539072),(464,3408000),(465,3506304),(466,73148720008353628869181578),(467,3473536),(473,13429788193594314154028),(476,35063091961364546388115530),(477,1135009922515615898),(481,4722848400468722704410),(482,12322888955985366491143),(484,100953275899619970961244239),(488,11585690244223527698479),(489,76171514204267911373545639),(490,626472923849583653462538723442),(491,188030850195478),(492,100953792367898544210264078),(493,68723436568618),(494,4722780864068108902429),(495,1441222257623244817),(496,12765561280206010277917),(497,563012083009781840),(498,4722884455657577693222),(499,576524531696156754),(500,544999334170386520),(507,24181431311148993462222862),(513,576529479565672540),(514,103367400792108542938767439),(516,563016481593065532),(517,1049465171377447046),(519,12470404365078758055954),(521,576493741612089370),(522,8043618156592730030122),(524,4612194984014454849553),(536,28455182449),(538,11843327642267988451354),(542,563012083009732650),(543,63145347830456800377835441619514777626),(545,4722848401019082522671),(547,563012083009585200),(548,8929210537655118815371),(549,68727060521007),(550,13651113095330943262770),(551,9335174031210079281335),(552,8458366497383761163934009743867930),(553,4722884455657577725994),(554,576487143736950822),(555,4722830383871055749134),(556,255041945181199821217651351566),(557,576493741612023834),(572,66528037232687),(573,623996742129907795524573659192),(575,1121521666105204940),(578,9187568539678377894089),(581,1657437924784668726),(583,4722911480553876947000),(585,4722929496602325114972),(586,4722875446807444709393),(587,846820508149126327687409426454),(588,576527279736946744),(589,70372502659089),(590,846824135369716858559388114966),(593,4722911480553876881456),(594,1558330689328922698),(595,31435871731111196889571353),(596,1932092624492609558),(602,136128400889713847613745612530154444308486),(611,1099011913835569335),(615,34760233285634986286137366),(616,12618036865013211848726),(617,4706088545754927845858890942316695),(618,1441222253194059793),(619,2353044268041280957057245622231069),(621,4103511361042210280158765329497078970909524002),(626,1892398),(627,1121515066753458342),(628,16242262243),(630,15705358563),(631,16242229475),(632,1859759),(643,76472675630910159806070972),(645,69521167655635012883234963),(651,972895731307700371),(652,972895730905047175),(655,73450766883216111613165715),(656,542274261241364605049249054859),(662,111829881547431942942285874),(663,76473745605103084304244904),(664,1049465171444301974),(665,133048558297137),(666,411078048925822023393198867443441444667426),(667,297137347494716228791800496162),(668,891425031574052344718489354278),(672,136355080093896),(673,297137347494716231541116469282),(674,128108541313192),(675,130872972157224901929197582),(677,129205167079563),(684,70372771168304),(685,1116993322700849286),(686,9335174031210683580598),(690,3121280),(691,8670992143371883397274),(697,1139544311555612853),(698,7627107077052457967525339045756980),(699,12684623920),(700,11806492736653476880413),(701,12322888959833724805134),(702,1089966774986612796),(703,2515288693821595256373964144181282),(704,5132066197011861529530559872229564),(708,9187505489833484738763),(709,138554371817644),(710,8486326530506415587471),(727,38689869442725882091987023),(735,9187573050425635963059),(737,7932942225992777425031),(744,842273747041968275),(745,4929195050789858443869563278016651),(746,1661872248267030542),(747,1121496924475957398),(749,8154397743114857177230),(751,626472924476817994562208727191),(752,13724918087124272185396),(753,4722884447410435317786),(754,921139219441970303187357696050),(756,12765664862997775466522),(757,2332742055024220923773504356761679),(758,1139544312092729548),(759,1139544311555596466),(762,1117027414004367540),(763,9298262528113656627335),(764,599233709292125307270466068654),(771,8929210537655790100622),(783,1364638521352568854),(789,111225898279992691517685777),(795,8043753308019978838145),(796,101252776682423326230593606),(797,770065203435651097029996232726),(804,14351864145614343323654),(805,118761551683713),(806,14499438098204019736582),(807,108202661326189092844003375),(808,14315123789751604543522),(809,2312442300355490579888528234397714),(810,14942159955973048975366),(811,1695921),(812,15089887040847405711394),(813,116561924391041),(814,101717040849064),(815,16241401970),(816,981902375168925779),(817,3547451),(819,9187573052623585460403),(820,3186959),(821,3318031),(824,3514641),(825,3547409),(827,3514649),(828,3547417),(831,3547421),(832,14499591230488700059682),(834,14794739135668052885538),(836,126034796609696959604080660),(837,1139547611231617208),(838,3186983),(842,3187015),(843,2150183023526277184971203076702218),(846,163425616307353245215308726278),(847,3219763),(848,307042983687456028022492430370),(853,3547439),(854,145657470096019569166547280476480911769634),(855,1121529912375042229),(857,9335174026259726770348),(858,14647165200672710262850),(865,3547447),(868,1026919682631098536),(869,125359158419656),(871,1094498968694874259),(872,80273610948675),(877,129361814882706616266219546),(878,3547457),(880,2028448957264014187361744988487686),(881,1035908187906162790),(882,1089951383434608754),(883,80273610948720),(884,15052993570294320398402),(887,103916131229862),(888,8634067138824709456011),(891,3023183),(895,3514703),(899,1053922586415644778),(902,1121529911972389045),(907,990912328303599755),(910,3514715),(912,136355885244595),(914,1441220604195176496),(915,122408203798455938494070850),(918,1139547609419415733),(921,7600864798369482096774),(925,2271889873848535090615370251567138),(930,32644945066125572801159182),(936,1099011915244781735),(937,284758853980834210783664201807),(939,118761216123083),(942,842257802512646278),(944,1062978719843696715),(947,35063091988392191935791142),(948,35063092006408789468790858),(955,1544798451580813394),(958,1117027414004408500),(962,284757342233196325944452268046),(963,100949254004974105169363023),(966,9298280542513306992820),(968,69521315270132644193656966),(970,101167352135815),(971,2842959),(972,927808049665204302),(973,9298276039463033012434),(998,80273610948632),(1034,819735405792378934),(1038,1026919683100868776),(1040,927821796849270862),(1042,963869287847886934),(1044,981864992377716826),(1048,1441222253462618141),(1050,9003105606939157643476),(1054,133605831188693),(1056,1121521666105155791),(1058,1135006073687965820),(1163,1094495120471548102),(1164,11677868081),(1165,196819561537603),(1166,196819561537571),(1167,136347495833649),(1168,8966176069101918019757),(1169,3383655),(1172,103366643605651),(1173,3449209),(1175,8929291605748087439565),(1177,3383599),(1178,13872496542763753201752),(1184,1117021357562339383),(1185,316949223900487379383126261798),(1189,3481959),(1191,8633918497494601515146),(1192,69520134534379144305860742),(1195,100615380738099),(1196,1094495670428688586),(1200,508937547372871694),(1201,11142297321521979711530),(1202,103366642720795),(1204,1094478076094898346),(1205,175929444204591),(1207,7516692539),(1208,100617260548135),(1209,136128068501605072126751667825461067702278),(1210,11142315338119512449038),(1211,1094477525801844870),(1213,118209782169742),(1215,1053958323832209555),(1216,2170465435547780508135207559380998),(1217,118211527385238),(1221,2028466291749516060052333485178886),(1222,139104596893867),(1224,1139547611231568050),(1225,963850593868234838),(1226,3481935),(1228,3449143),(1232,3416379),(1234,1134987379708313724),(1237,139103523545288),(1238,76171514204269010885206166),(1241,3481903),(1244,125358554357967),(1247,1094498968963309715),(1248,3383607),(1252,777500098112323837167787278395),(1253,16980418780),(1254,3449175),(1259,2810191),(1261,9335079442422691332250),(1262,3416445),(1264,14315123807345938333762),(1265,16980418748),(1266,133606032556210),(1267,8633923006042299809964),(1268,8966085996559346000006),(1269,120409073827982),(1270,986407080079843475),(1271,824241204979908742),(1272,102814740168794),(1273,96217603424395),(1274,102816082477195),(1275,113811198787734),(1277,1139547611231699122),(1279,3383631),(1280,3416411),(1281,27506309415048039130251290),(1282,1139547611231748312),(1283,8929210537655454359691),(1284,8929260079443331440723),(1285,16911933499),(1288,126456320278589),(1289,133053390143549),(1291,138554169442365),(1292,13208413754460270542886),(1296,1035923583082487942),(1297,76473745663678469782593736),(1298,16711983288),(1299,102816686727315),(1300,3481969),(1305,3449203),(1306,3383667),(1307,8634062630277010899082),(1312,1914089222441615402),(1313,1661892041892446258),(1314,103366642786347),(1316,102816753819802),(1324,3416435),(1326,4722636725238720970766),(1331,16643465271),(1332,316944991036607069319193665562),(1335,4722875449006535180336),(1336,120960977617083),(1337,11437445227251558113302),(1340,13208332681418425950255),(1341,284757342233196325944452268058),(1345,1441222257623359536),(1346,113643749955255696299327544),(1347,1026941675816779983),(1348,13577380161132188794897),(1350,18136064262251954405949466),(1353,1139544861848600780),(1359,3481963),(1360,139104060407989),(1362,11585073225236054728730),(1364,3416427),(1365,139104060145781),(1366,1103514963975757970),(1369,108208048306936699987705926),(1370,9298086821201158496334),(1372,16711983319),(1373,1425457),(1374,986407079811612875),(1375,401455),(1377,14020088508102268911676),(1378,3023191),(1382,8486470663288824971407),(1383,8486470663288824971398),(1384,118211393167510),(1385,1094495120404332698),(1386,13577366650333239574576),(1387,3449191),(1388,977399330868134008),(1391,118211594215559),(1392,8412710711340798935190),(1393,936862535503896711),(1395,118211594494102),(1396,120410617782426),(1398,125358889951436),(1399,968389382498336903),(1400,68916889258322026401718422),(1401,136904500256972),(1402,16644513965),(1403,14020088508102268911645),(1404,1090000867967975594),(1408,930969599781064652067789275161),(1409,136903694032953),(1410,16644489273),(1412,8486326530506415587462),(1417,139104597278893),(1420,9298280542513307254996),(1424,1094477526070509718),(1428,9335079443522538561735),(1429,1094477526070542490),(1430,1666466560019808338),(1431,9335169527061367455961),(1436,120409141239978),(1437,76473745663672971553325268),(1441,129207314784410),(1446,963886330949066886),(1448,1094495120471548054),(1451,130306826453197),(1452,1094498968963555482),(1453,139104597270716),(1455,136905573990569),(1456,1094498968359362743),(1459,4722848418613416312911),(1460,136903627784342),(1462,175930249510941),(1464,120409141239986),(1465,76473745623141674552754376),(1466,13356005721448725102666),(1467,1135044011537080521),(1468,134702725243050),(1469,842273746773524627),(1473,940909693458729988909940834361),(1474,124806851911818),(1475,1099011914909311159),(1479,76473745663674071132086487),(1486,1139544861982884040),(1487,113809789468811),(1489,3514711),(1491,14765719633),(1493,13208413754460270772294),(1494,15906570445),(1497,145657470096019569166547312004427082432546),(1499,118761685926023),(1502,1000352270272777460026809008157),(1503,8486475169637500305608),(1504,9187577553475574882504),(1505,136903963369680),(1506,8486331036855090659496),(1507,599233709255209296722970951818),(1510,116010826260627),(1512,1139547611231781084),(1513,2941275),(1514,4464621029226359226415),(1515,1139547610359202005),(1517,1058466323049701515),(1519,12618469225971206258775),(1520,14295900366),(1522,1094478076094898330),(1523,1089970077414260850),(1525,1139544861915447469),(1526,1040450275608510671),(1527,14295916750),(1529,896316943107276935),(1531,1441214006856900633),(1533,133603012305043),(1534,4722875446807511892016),(1539,972895730300936330),(1543,2170475350252355925755882562535503),(1547,1139531116543705242),(1549,6936818045462168944774),(1550,120960977551547),(1552,103366642786331),(1553,3039579),(1556,2744641),(1558,1121529911972421813),(1560,8929206035155875692742),(1561,103375480398456633684475911),(1565,118207567044679),(1566,1630361895557636173),(1568,76473192009122789901680778),(1569,76473524199153047258488986),(1570,1135043461982617789),(1573,73146911988722182323912850),(1574,8929066404872709161106),(1575,8929206034605582499975),(1577,226507985715248),(1578,8929215044004330766538),(1579,1090000317138518221),(1580,101167351947411),(1582,1121530462131069129),(1585,76473708765686172980248776),(1586,599233709292125307270466224332),(1589,1089990971021205705),(1590,8929264583050610270409),(1592,1666466566462398514),(1595,1094477526137757862),(1596,136904768422005),(1597,2150183021712667094620374800023562),(1598,127008090284167),(1601,8929061901822569136274),(1603,136905574121529),(1606,1441222257891827768),(1607,175930249535536),(1608,1139547610493149365),(1609,1139539913106481325),(1610,1139547609687875765),(1612,8929070911221921120426),(1613,37783396502000237560561704),(1615,247605539200129040543652315146),(1617,1121523865061089449),(1621,15089945614031377539106),(1623,1094502817254269082),(1625,1121529913046376658),(1631,13208332681419164295238),(1633,13355924648406880313355),(1634,1089990971155439762),(1635,1040450275608486035),(1636,1544798451580682290),(1637,1666466560019677234),(1638,76473708765685620539818156),(1639,12618090910408166268950),(1640,12618090910408166268998),(1642,136351656124432),(1644,9187568545176204550346),(1645,1058448728716075162),(1646,100059182407697),(1653,14315123789751940145186),(1654,13429788193594314203180),(1655,1441222253462593561),(1656,102816485294234),(1657,819754099772031030),(1659,981904030141407378),(1661,282280555164959807612756787240),(1662,120960977551507),(1663,842273196279382070),(1664,1094478076094660755),(1665,139102986313901),(1666,1121529913046163637),(1667,103366643761299),(1668,1630433364417462314),(1669,35063091988392191936053318),(1670,1950085030084952078),(1677,98416425255046),(1681,1094498968963571890),(1683,3367548648892260790728930442054176270729756678),(1684,73450582456316567458594962),(1685,8929066404873044705419),(1686,8966144560948835467414),(1688,16912351293),(1689,1441222253462552605),(1690,1139544861915775181),(1693,118207634554904),(1696,1139547611231649980),(1698,1360149213027319846),(1701,102258474098735),(1702,111829918476942290041921591),(1703,120409074057386),(1704,15369437304),(1705,1878064824006098994),(1707,11437499272096421175334),(1710,4722636725238720970790),(1713,8929061902373466005673),(1716,1121530462130905270),(1717,134706416558269),(1719,69823878784448976383066262),(1720,1117020816129319062),(1724,120410684416142),(1725,100615448510550),(1728,117659959222411),(1731,101167352037514),(1734,103366643761291),(1736,9335169527061367193780),(1737,1139531665762648237),(1738,9298276039463032791218),(1740,102816753819818),(1741,76473487157030168680571050),(1742,995415378779332754),(1743,1139544861848338604),(1744,1139539362880913579),(1746,792729753094504583),(1747,118209245298823),(1748,1089998668676251814),(1749,833262149740863630),(1750,977399329055998120),(1752,134156727500975),(1755,968389380350853254),(1757,599229175598796675348692066443),(1758,12322906976431257542726),(1759,55919534564749182701256838),(1760,96217066496016),(1762,968374534997622918),(1763,968374537145409671),(1764,950362337122140307),(1765,136903627686038),(1766,1067478470576758987),(1768,73146948904731627220058258),(1769,70730720754632786724634790),(1773,1139547611231781052),(1774,8486321992267675230262),(1775,1139513522210095274),(1776,842270998598467727),(1777,1121530463070388391),(1778,13577348635934797389872),(1779,13577348635934797389871),(1780,1139540463399272636),(1783,12765628834750780792858),(1785,4908912642396202648349303235002568),(1789,9187528014429429596364),(1791,1117010367546597430),(1792,9150242661980829327447),(1793,891813343278465159),(1799,8597218685024632193230),(1800,1094503367748239538),(1801,8929061902373466046630),(1802,100616790794378),(1803,968376736503939206),(1805,6936818041062713122950),(1806,1026942225773961431),(1809,73146875099735434166681735),(1812,13208386729564038815782),(1813,981886983415644295),(1815,108202698242195238399959087),(1816,4125806661722910743014263376384913609589063714),(1817,981899631557959818),(1818,103916131229846),(1819,74055635513298410416554126),(1820,599232499111769452597506064552),(1821,9298194954321929101383),(1822,599232500292500697545736077446),(1824,9187577528183787217046),(1825,133605830647955),(1826,133602945056915),(1827,788210208736362608),(1828,9298276032309361516649),(1830,828762946549137542),(1831,828762948495360138),(1832,108203104088588605979025455),(1833,9150675058121249792105),(1834,9150639029324163661929),(1835,9150404814659709632569),(1836,100615649910926),(1838,13355924648408021327914),(1839,9150688575523980214422),(1840,76171477315281164759916679),(1841,13651113095330339184727),(1843,76171477310752275358351477),(1845,465521978879489530049099808910),(1846,124806650757288),(1847,8412557571359201657000),(1848,1026919682631073959),(1849,1135041812513841332),(1850,1089984367172657233),(1854,15705333935),(1856,113643749955257346237980728),(1857,1094495120471548039),(1859,1094477526137757831),(1860,68915671629080378624761991),(1862,103367622207080622914215958),(1863,101167351849095),(1864,136903225057464),(1865,623997043402050974995499638963),(1867,76473708765685620539818161),(1869,69823878640316744065187990),(1874,11437499272096421175318),(1875,1121521114201645228),(1876,76472970648196653763477643),(1880,936862535504150679),(1884,98967590600728),(1885,833234658325659677),(1888,9003105611335123452051),(1890,8486430115490425069607),(1893,1089984367172116495),(1894,98967590600720),(1895,1035926881885814886),(1900,1139544311555645621),(1901,1441222257086529583),(1902,11437247068317056942099),(1903,828762948495401098),(1904,16711983320),(1906,2031745),(1908,124806113878154),(1911,2434178864865948503441732438204450),(1912,6863017558368784269427),(1913,1010195646232350740450671951938),(1916,113811198754843),(1917,14362353750),(1918,10067492891),(1919,1657386792259280913),(1920,117653516001335),(1921,8966135553199758000274),(1924,10884029392041627942946),(1926,13872496542763753201720),(1930,73450287285873046319087750),(1931,950361788171845811),(1932,1441290427814051887),(1934,1139547609419653304),(1936,2434178864865653283477311055216692),(1938,8634098644228005576842),(1939,13208332681419566997542),(1940,1053955570891857998),(1941,1117005969499996217),(1943,98967590600816),(1945,33853022344527157685223464),(1949,1053944574902657067),(1950,8670956114573656211590),(1951,1035889492785487943),(1952,4746623651983399795855580090941575),(1953,981897974504611855),(1959,69521167673662056447795350),(1960,9298276039463033053394),(1965,1040450275608486038),(1968,9335174031210347692199),(1970,69520577260745462375579798),(1971,916151800548492185391416082482),(1976,1040432681274458250),(1977,1094495120403906699),(1979,12618662935181008764995),(1982,8633913928465642807339),(1983,284758551601751309691830812694),(1986,8486484108109022879815),(1988,111225787635561995961163824),(1989,100949475365900790123339790),(1990,827018908129880212049360511023),(1991,1035947767908229147),(1992,842273747645841542),(1993,66527970402391),(1996,19084608424911073897227272737965378333444705984738815713230877),(1998,601709891971126388097375912136),(2003,73450729886136376067539078),(2004,1035948324442980491),(2005,69521167570066619963170950),(2008,8929174493463661822102),(2011,73148683042805687247913099),(2013,102814740168732),(2015,102814740168816),(2016,569508639874179046496250413171),(2017,986406528176316550),(2018,968374536943911051),(2019,932345739924947091),(2020,1116995522328051832),(2022,599229175598801197092744413318),(2024,626468388938715869480406302854),(2025,599232500034115663481835536518),(2026,109412029908202684592807978),(2027,9335174031209609511092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2538128 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4c05286c314e5 0x23ec33082810b32 0x35419b834d0cbe 0x21d43f28381140a) (w 0x3cbc15d81a10346 0x191c46481f50c6e 0x132c2648ee503be 0x15c14e819309be)) (q (w 0x18de16f888c869b 0x16ec17482ef0452 0x1c6436e8a33061e 0xb8a332c6470e3e) (w 0xf8407e888d0606 0x198427186650322 0x166455d88350cbe 0x236426484b103be))) (q (q (w 0x64c2c88903100e 0x23ec2c884ed0c8e 0x8477286110a76 0x7d41a68057053a) (w 0x137c26484cb0c8e 0x19941f0466f8326 0x16475484e3111a 0x1654039890311f6)) (q (w 0x88c55d81ef0b22 0x197c33082bd0b32 0x19bc2f386270c52 0x54432388d9100e) (w 0xa741a6814f0292 0x137c25884cb00ae 0x8477281df0326 0xfec325865a8043)))) (q (q (q (w 0x2232010c02107fa 0x9cc02d4057846a 0xd365af86151626 0x64c2f884c50c62) (w 0x192c2618a868c97 0x3b9401081931dc2 0x192e2448ee48043 0x272c57946658042)) (q (w 0x841ca8ee50986 0x9c42e343958326 0x161c60e802f060a 0x288c2f38d411a6a) (w 0x121c4e58c55066a 0x840ef8ee50986 0xe561ca81930cca 0x2f7a1fdc3fb0cb5))) (q (q (w 0x1d436683eb1746 0x41c17780c705a6 0x240c4468f3b100e 0x8a411c88748b0f) (w 0x296428985bb02c2 0xd4387870b1296 0x11b419b80c519a2 0x8e6464840711f6)) (q (w 0x8a443a80d5099d 0x22c7e8894f0352 0x8e41f5808f0252 0x2cec32f84e30b0e) (w 0x2aec2768903014a 0x16542c888fb0b32 0x191c46488d90fca 0x121c1fd865b0996))))) (q (q (q (q (w 0x11b40ef81931dca 0x8e61ca86650042 0xacc15781ab0d41 0x1b7454f830f0aae) (w 0x1da42da876f0ed6 0x23ec481840709c6 0x232441b88d90fca 0x18cc2e682e90c8e)) (q (w 0xeb41e083bf0c5a 0x121c59d865b0cbe 0x29477284ed157e 0x64c30c85990b22) (w 0xe54332802103be 0x2232010c2390706 0x191c40341df8c8e 0xe5632388d88473))) (q (q (w 0x1f92010c5950041 0x101c32f43fb8c8e 0x3bec0c983951676 0x199608a894e8b0f) (w 0xc3a337c4c318c9 0x10042e485bf053a 0x1d2c36e871d043a 0x138427685510e9a)) (q (w 0x350459d856b05d2 0x132c2418bd10bce 0x192c77284870cb6 0xe2424685490326) (w 0x5ac0c0805a8b7f 0x195417186910606 0x7ec0fc812f034e 0x3f4082812d00ea)))) (q (q (q (w 0x3ac18746758326 0x4861fd82e90242 0x17342aa8a450b71 0x48431986310ad6) (w 0x196c2658c950cea 0x2afc0c9864b090e 0x1c7c33f86ab0dba 0x32c519871b153e)) (q (w 0x273466780d5019e 0x11b4203821d0e32 0x3b942418efb07f6 0x77c0d884148243) (w 0x30cc7bb84050242 0x1c6c38c8995139a 0x16fc32f8407043a 0x3bec2368239157e))) (q (q (w 0xe242468ee50906 0x191c2cb88fa8243 0x1c644e68405082b 0x11b432f8407043a) (w 0x155677284831df6 0x15542dfce7d1675 0x121c2418121014a 0x12342a481931dca)) (q (w 0x120c2df41218712 0x15240c98ee5090e 0x191c47d4555891a 0x74055869c8b7f) (w 0x133c2ab82cd03ae 0xcfc3a985130096 0x228c47d83d909c6 0x1c3c54f894b132a)))))) (q (q (q (q (q (w 0x1c2c50082cb14b2 0x2ae1c484070542 0x11b401085970c8e 0x3bec2aa865f03e2) (w 0x3bf20ebcee50906 0x10543c28a7b00ea 0x155432f81d70196 0x3b942418efb08da)) (q (w 0xaec74d41d78712 0xb8c17383031cde 0xcdc3078522882b 0x44450181791ee2) (w 0x105407e8fbf021a 0x101c23681a71e76 0xb2a20ac5ad09d2 0x1a8c5008239096a))) (q (q (w 0xeb41fb81f907e6 0x121c325865b157e 0x1f0420a807f1dca 0x20dc45188e910ea) (w 0x33c06980d50c8e 0x196c19883fb0196 0x15240c9864b090e 0x75c05281210712)) (q (w 0x3b942418efb080e 0x14f464380f687e7 0x8e402d85cd023a 0xb8c11483030b72) (w 0x1c4c33c83fb05ce 0x3bec150870b14b2 0x325407e846d0906 0x3b94243865b0996)))) (q (q (q (w 0x6c40ef81930c96 0x75c0528121034e 0xa843858a010596 0x3bec203846d07e6) (w 0x3de1c48ee50906 0x191c55f82ab0f81 0xa8438986ab01ee 0x3bec236840707e6)) (q (w 0x75c0528ee50906 0xa7428a861281ef 0x350417485e7061e 0x121c32d81930996) (w 0x1b7455f8ee50c96 0x15ac27085510e9a 0x3dc32f8bd11676 0x121c32d84cb0906))) (q (q (w 0x12340c9864b1dca 0x3de0eb80a50712 0x1f0403f878507a9 0x3dc27685bf0c8e) (w 0x12341c481d7014a 0x121c2418efb08da 0x3de2a481931dca 0x77c07e82e9018d)) (q (w 0x315460e84ad1a82 0x64c2658abf0906 0x3b94243864b0cb6 0x1d3c6198648823b) (w 0x1aa467689cd0dfe 0x74407f81030d4a 0x31c3a2897507ee 0x18640ef8f3b060a))))) (q (q (q (q (w 0x120c77d846d0326 0x228c41b85491dca 0x18cc2fc82e90472 0xe0c1e08bd11542) (w 0x7c455f807f023a 0x3dc1ca85490906 0x196c0c984cb0f82 0x31e77284870c96)) (q (w 0x109c30380bb1bc1 0x29c408a83c117a2 0x1ddc06140ff983a 0xa9c11a8a8c8207) (w 0x393c104887502ae 0x2ba407e810f0252 0xcfc27181030802 0x7940f485970b7e))) (q (q (w 0xc142e6860d05d2 0x2a8431686330cbe 0x3bec23683c117a2 0x3fc0ef81af07f6) (w 0xe5432380c7014a 0x192c32d84cb01ee 0x64c7728483090e 0x3f5c1388db08207)) (q (w 0x3fc0818c550bce 0x132c24180c7014a 0x192c77284870cb6 0x191c0c980f7072a) (w 0x8432388b6818f 0x3fe2c980a481ef 0x55c114829310e9 0xc3c0fd85b9054e)))) (q (q (q (w 0x1c2c36e86ab14b2 0x16fa081c6470e26 0x1fc08184050b1e 0x164c0528abb0f82) (w 0x18341748395080e 0x18cc32f8c570b9a 0x240c2c18bd10c5a 0x120c77d846d0c8e)) (q (w 0x121c32d84cb07f6 0x31c0c9864b1dca 0x308c6a640c781ee 0xc1c3cb821c8207) (w 0x240a08ec33f080e 0x191c090c3890b1e 0x1ac4c541d7872a 0x280404e82cb00de))) (q (q (w 0xb5438086f90ce6 0x165c0528abb00fe 0xfb4474883703ae 0xce41a0839509be) (w 0x191c3e0833f0b7e 0x1b2035c0c70472 0x2741878187055e 0x19cc17481fb013e)) (q (w 0x1c0417186dd0d56 0x1fc1fb82d5034e 0x240c0528abb0712 0x4040ef858f0b2e) (w 0x8e403580fd020e 0x23a445188370f82 0x31c26f83ed0c8e 0x16fc1a083fb072a))))))) (q (q (q (q (q (q (w 0x1fc07f406b867e 0x1be6de82fd1206 0x1c340d181ed1cd9 0x2cec5e88d41072e) (w 0x101c32f868b140a 0x31c77281930802 0x1b8204ec445072a 0xb2c10e8105096e)) (q (w 0x34c23a8471070a 0x27414080c3019e 0x1be437d8a01139a 0x1f045f0823900de) (w 0x228c41b802100d6 0x137c1f6864711d2 0x1ae1fd8395018e 0x2762cb858f12fd))) (q (q (w 0x77c08381210595 0x8e437c8a01013a 0x31c26f83ed00de 0xd842008647072a) (w 0x2eb45e88429001a 0x11a44c1846707fe 0x1ac4648ee50326 0x845f086470f82)) (q (w 0xfda04ec0c709be 0x2aec0d3838900fe 0x165c1738903014a 0x8a41b081df0b1e) (w 0x197c6188c6b1d4a 0xe5c36182a7050a 0x38c072870110ea 0x274065806f024e)))) (q (q (q (w 0x840c987c117c2 0x31c26f83ed1dca 0x1ac46483fb072a 0x7b402d409d8c8e) (w 0x35041cb86af0576 0xcdc618868b17a2 0x1ac4648be1013a 0x191c77280210326)) (q (w 0x2d6a035c0c709be 0x3f0a04ec5f304e6 0x18cc181825917e6 0x2bc41ff84ad175a) (w 0x27b407284691306 0x31c26f88eb0042 0x16c58985e70c8e 0x3b940c9806b013a))) (q (q (w 0x3b94035809d057a 0x30a42bd41058326 0x2aec2df807f061e 0xbbc2c9858f014a) (w 0x3194649823903be 0x41477d8c55077a 0x27402d8b130bce 0xfb47728021053a)) (q (w 0x137c3e0819300d6 0x1b9a04ec647018e 0x33f462a81af18fa 0x3a441ff8545077a) (w 0x8404e868b0c2e 0x137c0c9806b1dca 0x141a04ec647018e 0x307409383051306))))) (q (q (q (q (w 0x31c26f8021095a 0x36fc6e941058326 0x66c0ca84e900ce 0xdec7488f3d0dce) (w 0x37409580e306e6 0xef457881f501ca 0x5240a58021020a 0x3b940c98b5f0bce)) (q (w 0x1ac06384df11d6 0x292082c09d0c8e 0x18ec143859302c2 0x163c06a85bf067e) (w 0x3a44651829d10ea 0xef40fa8c6506f6 0xfec0828efb18aa 0x8404e8b5f0bce))) (q (q (w 0x137c1f686471dca 0x2760c9806b018e 0x2742f8834d16b5 0x1ac77280c70326) (w 0x65c03f84e480d7 0x281427485871206 0xcfc2df853b0b1e 0x26ac2588ee5018e)) (q (w 0xe54264864711d6 0x3bec0c9806b0986 0x34e0698384813b 0x8741408471014e) (w 0x198466883fb0b72 0x2814308865f0b9a 0x12c44748837018e 0x191c47589ab06ce)))) (q (q (q (w 0x64c03584c3072a 0x34a082cee51df6 0x64414084710202 0x20dc3308cd1023a) (w 0x26ac1b384b111d2 0x130c1ca864711d6 0x3bec0c9806b0472 0xfec28684e107aa)) (q (w 0x414292853b0b7e 0x280452c89cd15ae 0x27403786f90df6 0xe5426489ab1dca) (w 0x23ac3e0806b0986 0x77a037c6470326 0xbbc43a81a712d2 0xc3c11f81f905d2))) (q (q (w 0x1cdc03f86dd0d56 0x164c28680a51576 0x14ec27084ed0b7e 0x281414e8b3b0a4a) (w 0x130c4d58ee50d16 0x31c47587c10992 0x64c03582390c8e 0x16c1748bea813b)) (q (w 0xa7415c8abb061e 0x1cdc30a85930dba 0x303c28685cd1206 0x130c1ca84b11a16) (w 0x3b9429f8525018e 0x23ac0c9806b1356 0x11c44b940d38c8e 0xf64668828102c6)))))) (q (q (q (q (q (w 0x1aac37f8ba303f6 0x23a441b87370e6a 0x18431c833a8203 0x12c42b483a50706) (w 0x1ac26183950996 0x182c70940618326 0x1614030898d0382 0x14440ab84e700b6)) (q (w 0x29455d807f0202 0x34c27189030b26 0x130c1ca83670042 0x16fc32f80c70f82) (w 0x3b9429f852509de 0x23ac0c9806b1356 0x129c43a40d38c8e 0x240c2c980d3014a))) (q (q (w 0x12c432385250bd6 0x64c03584c3072a 0x38aa069c5bf0cbe 0xd9402d81c1004a) (w 0x3b9415d84d300c2 0x1bc1f680c71df6 0x198432388eb1356 0x64c03584c30cbe)) (q (w 0x8fa012c4ef0042 0x9443a80d50c3e 0x164c0528abb00fe 0x189c2f986170f82) (w 0x197c33080d30c22 0x191c1fd809d0986 0x1ac0638ee51df6 0x138c1dc40258326)))) (q (q (q (w 0x173401289030712 0x31c2df80d30c22 0x3bec1ca84b11dca 0x197c330864707f6) (w 0x64c03584c3013a 0xcec03f80a4804b 0x87438d89950b2e 0x942c789030712)) (q (w 0x12c404e865f0cc2 0x1ac3e084c3072a 0x10a012c6470326 0xe046d481a10052) (w 0x16fc29d8a050c2e 0xfb40128337067e 0x26ac77280c700de 0x191c475819300d6))) (q (q (w 0x69c3b040259df6 0x2aec03f81f90676 0x138c4818593014a 0x1aac4ca8a330b6a) (w 0x1f0438f871b0e32 0xb840e387328053 0xe2417189030b26 0xf8410e80fd03be)) (q (w 0xe5425880290322 0x13bc2df865f0472 0x17341a9833718da 0xddc30886290c4e) (w 0x130c01080091862 0x3b9401289ab0992 0x31c32388eb00d6 0x41c01940298326))))) (q (q (q (q (w 0x21d46e881df05de 0x32c07280dd024e 0xa74014840115c2 0xddc30886170c52) (w 0x94004865f1862 0x132426583950472 0x23ac03589ab0986 0x840c98ee50c8e)) (q (w 0x383c3084021818e 0xa66f98422804b 0x314a010c02101ed 0x4447544033807a) (w 0x16e20381908087 0xf2030c4070501 0xf43ac406b8042 0x8840be406f8b56))) (q (q (w 0x31e01083a0813b 0x296406340d39402 0x841d140f78b76 0x41601083508203) (w 0xa0208ec4b908a1 0x159431041219746 0x64e01083e682c7 0xca0cbcba30201)) (q (w 0xc416a419b842a 0x6866a983a08063 0x8411541a3880e 0x77e4ca83a683af) (w 0x7d614c82c90c2d 0xe9a11cc39d095d 0x2a7c1d3423f9482 0x15b431f816284b3)))) (q (q (q (w 0xb26010845682c7 0x66a187c0bb04ad 0x29c32943418c8e 0xc4c141828704ba) (w 0x87c10d86dd0d86 0x26e21a6c0330732 0xd8626f86310be2 0xe2472e85b30595)) (q (w 0xe060a786b286cb 0x1ed41108f01062d 0xf4369802110d2 0x1cea1c2c8c90042) (w 0x9f429c4395831a 0xe762618c1c84fb 0x109211fc389047d 0xee621c84a10172))) (q (q (w 0x115a1eac0210731 0xe2416543e180fe 0x21ac4338873080e 0xfee2b2862487e7) (w 0x7ec0fe8f7d1a95 0x10560f08b2e880b 0x21e43218a8510e1 0x10960ef87868847)) (q (w 0xfbe1f883ef0dd1 0x114608382ef08b5 0xe8a246c2ef03ad 0x12a619f84a78952) (w 0xdd225ac22101a1 0xbc41fd44b78042 0x100e2e7840287f7 0x306a269c4e311f5)))))))) (q (q (q (q (q (q (q (w 0x3cba273c1751f7e 0x139c277c3010606 0x9cc14a44e782da 0x5b44758e6f1e5e) (w 0x14460ba8fbe8a0f 0xa5411483d31ecd 0x28cc36e8313053a 0x164c17483750732)) (q (w 0x79401085111656 0x139e27381770a0e 0x3efc27381751835 0x141e14c84e782ea) (w 0x139c6d58b7b1c8d 0x28cc7b3451193ea 0xca28ace9706ea 0xb5c28845238416))) (q (q (w 0x9044758e6f199a 0xdd45198f670a0e 0x2c842c985970042 0x369216bc22909ce) (w 0xb5c0de83030a2a 0x164c1ba8a331ece 0x8a42738b210b2e 0x27d412686e70482)) (q (w 0x82c6d242d78042 0x6f414e80210066 0x141c16b82bb1e5e 0x27d412686e70482) (w 0xb5e273829b09ce 0x3843738fbf06c5 0xa341b1c2d701b6 0xe6c12244e785ae)))) (q (q (q (w 0x2ac0f488d90892 0x232404484770412 0x240c0728d870fca 0x16642cb8593116e) (w 0x243427380cb03e2 0xb5c14882410ba2 0x2ae1b1824f1216 0x17440558d8d1c9d)) (q (w 0x3852055c4e705ae 0x2ae05582d70386 0x12a456b846d1565 0x141e19f84e306ea) (w 0x144606f80e70dcd 0x14562738edf05ad 0xd8e16b829106c5 0x35ac26786f111b1))) (q (q (w 0x185c309846d155a 0xb8c0f48f2f033e 0x904481859909c6 0xa4c2c982090452) (w 0x165c48588fb06c6 0x3efc04488c91656 0x139c16b80cb01ca 0x70c008800b0156)) (q (w 0x12e440240ab8a2a 0x9642ab42d79212 0xd8e010803284b3 0x133e2a581c71895) (w 0x962273c16108a9 0x15560d885158042 0x3e2221c0210885 0x3e60b58185030e))))) (q (q (q (q (w 0xc7419085511141 0x61e010845482d7 0x18842b2c4330bc1 0xf43c482f107f6) (w 0x16d62ea85a88b0f 0x4408b897f146d 0x32640328d86822f 0x71c6c645bf85c6)) (q (w 0xcac1bf8e928bab 0x904127878d0a8a 0xe621bfc28d0b2e 0x14b445545e19a1a) (w 0x22b445c88b51166 0x12a601084a88bd7 0x39cc21384370c29 0x17e610a8ad48be7))) (q (q (w 0x2f5a030c33f00c1 0x364a303c9b91082 0x26ac5b9860f8606 0x36a429e853b001e) (w 0x183e265860e8a7b 0x235a30fc0e11f21 0x2142312c8db089a 0x213c42c88571efe)) (q (w 0x84c1a4463190ba 0x75a31cc8cf0ff6 0x192e171863b85d2 0xb8c03384dd07d5) (w 0x8455f822b05d2 0x2c06281110116 0x34c232dc0e50c3e 0x1d6411586070b56)))) (q (q (q (w 0xfb4010803d157e 0x8aa32fc525144a 0xba4330c021157e 0xfac03385bf0ce7) (w 0x102c04582410cbe 0x18c432d840b8c2e 0x93c06582910b32 0x187c005828d0452)) (q (w 0xa3420545bf81ca 0x39430f800b0522 0x2942df846d049e 0x3bfa205c5950b32) (w 0x1ef466785bf958a 0x18c647e88d51166 0x3bfc28684e30f7d 0xcfc3878a291296))) (q (q (w 0x3dfc45a465b892e 0x127232dc65b115a 0x22e446d87c30b7e 0x3bfa2dfc6310cb6) (w 0x22ac3da84e31486 0x16fc46588c7118a 0xabc2b88c9e8cb7 0x2a7c18c85a91cba)) (q (w 0x1dbc3b586dd1452 0x1ed427183f50b6e 0x231c46288ab117e 0xc6601087d91196) (w 0x16e62dc84070c49 0x2e8c24e84971159 0x1e1a24bc5b90eda 0x236c73a849d13ae)))))) (q (q (q (q (q (w 0x125e24b89051172 0x23545048cc9199d 0x13dc18c849711fa 0x2ac60d82e90cb6) (w 0x6942cd820b03e2 0x10c6d480450302 0x7d423684890b9a 0xb1430b86130f1a)) (q (w 0x289408880490016 0x185451a8cca808b 0x18c477f846d0eb2 0x23f445987bd1412) (w 0x10c1bf404991f6 0xa440e18209033e 0x67e1468a250c3e 0x17342dc8a590741))) (q (q (w 0x7d612782290042 0x7d430a846d0b7d 0x39402285250092 0x102c30f82410522) (w 0x8a412780cb051a 0x240c28388b683eb 0x1494024802103ea 0x90414880e5008a)) (q (w 0x32c146840b0c3e 0x1e1a0fac229049e 0x1f0c73a8eff0dee 0x241445c88db1216) (w 0x114292804903ea 0xa4430f80e50816 0x93c12080cb051a 0x15f448540498452)))) (q (q (q (w 0x8455d822a83eb 0xb8c1bfc2e90633 0xd7c2cb881d037e 0x444274800b0092) (w 0x187c072840b144a 0x93c120828d0522 0x1fc0cf884e8093 0x1d644ff82d500ea)) (q (w 0x1ed41c48eff07ea 0x231c46488ab117e 0x102c02285250092 0x32c120824f0452) (w 0x187c0728291051a 0x164c1bf85d4808b 0x29c2022c61f008a 0x1e342f9853b0d96))) (q (q (w 0x28947d4835f0086 0xa441468241049a 0x4447db84e90016 0x93c0728a070892) (w 0x912024c61f008a 0xe6c024852103d2 0x3f346dd8449140e 0x39408880451f6e)) (q (w 0x2c120824d049e 0x10ec21440458c3e 0x67e0df81ee8093 0x3aa20dfc4871e39) (w 0x3a4429f83770bb6 0xbfc3d24245944a 0xd7e1fa82fc851b 0x1b221bfc36f0a85))))) (q (q (q (q (w 0x8921cdc1951492 0x2b8c14c440b81aa 0x81c5bd88208893 0x11840624207811a) (w 0x11860228298818b 0xd5c20f80df08d5 0xdc01a8b2086af 0x125e0108558890f)) (q (w 0x12762e881e51251 0xba4274c02104bd 0xe6c73689e48a0f 0x6541278b2b03ca) (w 0x24a409c439b84e6 0x3ba45b0452192d2 0x442e880b5093a 0xa6c1cd8be4893b))) (q (q (w 0x3e9a1cdc24f052a 0xe6c72184f10a3a 0x93c006849d0536 0x47408a88ac893b) (w 0x4fc36a88bd0ff2 0x8541748e6d0622 0x158c45b89691b32 0x147405284ed0b22)) (q (w 0x65414e802109e2 0x3f4127829b052a 0x454781411d8736 0x398430684690623) (w 0x121c1cd849d0606 0x171c13a8503001e 0x93c14d8295032a 0xc4612783108a7f)))) (q (q (q (w 0xc4428c860d0585 0x3c29f89210b36 0x6541cd849d02f2 0x171c13a85030536) (w 0x4da188c24f052a 0x1274188853f8222 0x93c08e829b0736 0x4740ba853e823b)) (q (w 0x1274127829b0736 0x3840728f14823b 0xc0c1dd8111022a 0xc4624e824f029e) (w 0x1bbc6d887511441 0x22da13cc14b04f2 0x165c2ca80a50462 0x174c09c453f85d2))) (q (q (w 0x45478a45439656 0x9e429f85430222 0x127412780e101ca 0x148213cc11d0622) (w 0x47413c81f301c2 0x21c3348738823b 0x114c271804f0a72 0x7f4459820f0426)) (q (w 0x55c0bc8d4503ee 0x17ec00c8e150536 0xe6435588b9034e 0x21e010837515ae) (w 0x22d4043810d0289 0xb7c0e082e100c6 0x2c40cd86e6810f 0x9e605280211612))))))) (q (q (q (q (q (q (w 0xa6c0ab8abf08a9 0x2f1414e827901c2 0x69c03180870b2a 0x47401082e105be) (w 0x19ba031c149014a 0x21e2618af306c2 0xb9a13cc14f1b35 0x1c5c0338a930e42)) (q (w 0x46426184ab095a 0x115623082928623 0x45404680e10259 0x148615d845488c3) (w 0x24a4096453982e2 0x150e23e8ad88a7f 0x17b22acc5e70b89 0x347d5457d865e))) (q (q (w 0x6be26081ae8b7f 0x3232260c00d0f21 0x191c76d45d18c82 0x17b61988d348ba7) (w 0x25421e3c3c7125d 0x2c4f445f3801a 0x15e632385788c3f 0x6a2312c63d1601)) (q (w 0x19141ef41a98022 0x18c64f18de887bf 0x1a20e4c63f0391 0x4c463d40698c7e) (w 0xe5627b83948c8b 0x2ff2249c63f0925 0x190c251463f8c8e 0x133e00884ce8947)))) (q (q (q (w 0x11ea103c599040d 0x8418a405d80ba 0x31601a80c488f7 0x100a247c643091d) (w 0x19041fd44038c7a 0x14be15c852e87f7 0x81a06fc0df0a15 0x17ec02e42078112)) (q (w 0x2340b7820880bb 0x19062cc80a48a17 0x196e18183011cd9 0x12b21cac20d0729) (w 0x105626184151b9a 0x140447780090c59 0x3e1445f465f8a06 0x2352018c03105fa))) (q (q (w 0x22fc3db88d91f16 0x19d60ab84548cd3 0x3e2a33cc07f0f81 0x544579467d83be) (w 0x29642dc8a088cff 0xa9c12f45b98342 0x1f4c15b88908d07 0x107c12985ca8d0f)) (q (w 0x21d4154890c8d27 0x35040f68bd08d33 0x1fd417f889283db 0xcfc06146a19416) (w 0x119659484648d47 0x512352cf3f116d 0x3543f040f581ea 0x1a9e35182a110e2))))) (q (q (q (q (w 0x1912354caf30c2d 0xb44167805103a6 0xb3e072829483a7 0x72c4b442d1853a) (w 0x3a1c7d3464583e6 0xd4606583508d5f 0x3842358c197199d 0x1ace128841f06ae)) (q (w 0x1162211cdff0845 0x241a10bc07f042e 0x2d9a22cc8731506 0x5446fd46b78042) (w 0x1ae668184cb0992 0x842038aab07cd 0x222235dc1e903d6 0x178c07e8f8f05c6))) (q (q (w 0x7a435d84e30042 0x340c26184b103c6 0xb8c44546bb8d72 0x178a35ec0fd020e) (w 0x201435e86bf8042 0x12c40f481e30d76 0x18ac45646bb9a06 0x88c01e85990eb2)) (q (w 0x149410587b70042 0x340c26186bb11b2 0x18ae01083a68447 0x18ac4ca8e750f0d) (w 0x130c46d890b079a 0x195c45c46bb9a06 0x376c47e89050d76 0x1ae411181e903d6)))) (q (q (q (w 0x1aee61888ca8447 0x115411481570ecd 0x138c2e6860b05be 0x231446383850c5e) (w 0x1aec61885250082 0x1ae44d583770446 0x376c26481e302a2 0x340c26181e903d6)) (q (w 0x219c20384d68447 0x135e456887f0ff2 0x21ac431802107b9 0x252c31543dd8fe6) (w 0x87235ece2f0d73 0x235450488890206 0x40e26b83dd0d7a 0x23f445c86bd10ed))) (q (q (w 0x38e402080a50206 0xe942c88c310baa 0x26ac29d83770b26 0x18bc1c185cd0c16) (w 0x53c292822315f2 0x12c40f181510292 0x7ac6ed84cb0992 0x40e68184c303d2)) (q (w 0x185c0f1c29d06c5 0x3e2a081c1030416 0x21c443a87ad00fe 0x88e0108522843b) (w 0x132408185f50c5d 0x53c0f581e91a06 0x7a432b800883d3 0x2eaa0f4cd030986)))))) (q (q (q (q (q (w 0x26aa1eec33f09c6 0x14ec4d544d79002 0x182e2f38b5e8a47 0x22d232bc2ef0ff1) (w 0x6c422d46bd8362 0x1b061ee86e288b7 0x1b164858eff0f85 0x22ac45681a31171)) (q (w 0xc4c2e986988347 0xfd454446c78042 0x68c57983608d9b 0x514145803886c3) (w 0xffc748837306fa 0xf3457984df0252 0x1245b4804306c2 0x183c01081510292))) (q (q (w 0x8a46838b130b9a 0x79c16f804505c6 0x3d20a2c3030c66 0x4640438b7315e6) (w 0x183c0a885f1028a 0xb8c6838c931626 0x21e181863303ce 0xc0c31981e71671)) (q (w 0x240c29688fa81eb 0x466464890b11b2 0x4620a2c59917c1 0xfb40108abb0b52) (w 0xd842ca8be086c3 0xdd41d38a331452 0x8a42b58021028a 0x18cc64981e705be)))) (q (q (q (w 0x1df426f85f50606 0x3d40a78b13010e 0x3d40938e5e81eb 0xb8c589814f010e) (w 0x21e181863303ce 0x184457a8f650bb5 0x52426c8129024e 0x149404385950b32)) (q (w 0x28a408c82150b4e 0x841ba83a71466 0x8a42cc80a50c4e 0x79c18182e305be) (w 0x21c26185950ad6 0x3d40728ae081eb 0x1324214860f02a2 0x130c0f383031a0e))) (q (q (w 0x13240a889b9010e 0xea41f540f5810e 0x185c1848377048a 0x25ac2a3829d00ea) (w 0x85436e84c30042 0x28cc08c8599014a 0x18c1cc83750452 0x5242f9804908ca)) (q (w 0x132426189b9079a 0x19fc0a88021010e 0x3d46c8862f0b32 0x183c2ca8303029e) (w 0x12402280628093 0x53c07a8d910b32 0x1262c883cd0606 0x16140e085d50749))))) (q (q (q (q (w 0x21c26183030c1e 0x2bcc081819e80c7 0xc0c307815100b2 0x7fc306845480b3) (w 0x16403981ef0206 0x18bc2cd81bd05c6 0xc0c307814f1b22 0x16d207ac04900c6)) (q (w 0xfd438388290712 0x81c6e0808d0442 0x2ac7208e6b00ea 0xb7c01080450b36) (w 0x2bd472741039a0e 0x40e68381030b36 0x235c45f83dd11a9 0x10c081414591ba))) (q (q (w 0x15ac31381eb03ce 0xc0c0a8814901ea 0x12403180870986 0x40e5768c6c81eb) (w 0x263411485cd0345 0x178c07e82e305c2 0x22e44d581031156 0xc0c3078151115a)) (q (w 0x6820cfc4c30962 0xc0c20385e31842 0x21c2e680210962 0x23240cd884e8347) (w 0x14ec30b829d0346 0x183c0a785f515e6 0x8407a85970992 0x68e04381511356)))) (q (q (q (w 0xa2c1aa853d15e9 0x341c0218f710276 0x53c0d1898d05be 0x18c07a83030292) (w 0x68e04381511356 0x26cc29a89651bdd 0xbdc1d380330e3a 0x24140fa82150202)) (q (w 0x20ec485880910ba 0x9ec0e881a311da 0x165c28284b10606 0x12403180f5033e) (w 0x36420d1c021010e 0x79c0bc83550a7a 0xb8c75481a91fa2 0x18c1818149029e))) (q (q (w 0x5444d580f50b2e 0x3d0c0fc41c1810e 0xd5429e41d1834e 0x16430b813b0516) (w 0x53c6c88af30a76 0x3d403183030c1e 0x70404381511356 0x15ac36687b680b3)) (q (w 0x74416f8d0700b2 0x8541d38a291366 0xc0c0d188d910a2 0x3d40cf85970986) (w 0x16601080870092 0x3d402c81031355 0x21c261860f02a2 0x376c57a8e8680b3))))))))) (q (q (q (q (q (q (q (q (w 0x7cc24e81e70272 0x166181805912d2 0x18e006800b1ee1 0x1f22043cad30011) (w 0x35c76e40f5856e 0xebc1db85508207 0x63c0c2850e833f 0x3b8413981ba830b)) (q (w 0x68e6a0868b0c16 0x7b46a0844f0609 0x138c44441bb8ae6 0x377443941c19116) (w 0x7ae0d8896283a3 0x68a0fac02103bd 0x38401f41a383da 0x200a0ffc11503db))) (q (q (w 0x1122103c90105fe 0x2aea122c3eb006a 0x8401982738b32 0xdec7a0428b853a) (w 0x151217bc00b0652 0x3a3c17b85410a72 0x398c46042f78b22 0x13ec27a88d111da)) (q (w 0xa2c2ca82f6860b 0x18e43da42f783fe 0x237c1a487fc8613 0x2afc01943558bd2) (w 0x16e41d043618042 0x244c7c4890486f7 0x18ba1bec8fd1222 0x103418489811a12)))) (q (q (q (w 0x98c2db85bb0b9a 0x8c4271818505d2 0x225c45f88c70936 0x29400c87b5118a) (w 0xc141d38a9f1296 0x16641d08a590232 0x4740ff85950042 0x1246cf4185879a)) (q (w 0xf3408e823105d2 0x91401684488613 0x1ef429687be805b 0x18743098914848b) (w 0xb41f685a90946 0x8c41aa82070706 0x173418481ed01fa 0xa2c17b818506f6))) (q (q (w 0xe8c38e8abb014a 0x296408c803d0eb2 0x165401085990742 0xb61e6811d03fe) (w 0x14e4648804917cd 0x2ef42b787268093 0x1244888de707d2 0x15e448983090b9a)) (q (w 0x23f446589051012 0x464016883b114a 0xe6436e80a505ee 0x2964182803d0eb2) (w 0x842ca85990742 0xb60ff83cd023a 0xa2c01682290f29 0x2aec019402d8b22))))) (q (q (q (q (w 0xa6a0c2c29d0093 0x3471141ff81c2 0xbde24185188517 0x34005811b03d9) (w 0x16640c284488237 0x137407080210b12 0x61617b802d0236 0x23ac0f6c2210919)) (q (w 0xc2644387bb1002 0x61617b802d030a 0xa74261868b0b01 0x8ac01982e90d42) (w 0xb408d802104e6 0x46e0c28ee105ee 0x3c0c05c80b50735 0x8e20c2c24f16c2))) (q (q (w 0x89a139c0b50162 0x7cc35042278296 0x3d445db42f785d2 0x107c28f846a86ab) (w 0xad4300836c874b 0x165c3f8436d8562 0x3d474088031e32 0x190c01e86d30ef2)) (q (w 0xebe40585cf0c32 0x112607a86250f91 0x2efa232c3ed1785 0xec03e4097812e) (w 0x1f63ba85868077 0x154c1ed8cab0b62 0x10c454f856d05e6 0xbc40b183990cc6)))) (q (q (q (w 0x1f6655807c8947 0x128c2d88f210b4d 0x28a4179855307b6 0xe643318431153e) (w 0xed417881630866 0x2eca179c56d07f6 0xa941da82f306de 0x28a439284470b4e)) (q (w 0x10cc1cc86dd0862 0x15b41fd82f102c6 0xc1c2ca88ba85e7 0x8921b7c6ff0a9e) (w 0x103c32a82fd0036 0x2dd424880ad0722 0x14a447f836f0b76 0x20fc374836b06e2))) (q (q (w 0x2e8c37f88f1114e 0x29642188a9f0746 0x58c21980bf0742 0x6d42b683fb05e2) (w 0x6e38286f51122 0xc9461e84e30a6d 0x10c454f85a30036 0x15b403e8cab07f6)) (q (w 0x86c0a08891017e 0x6e478821f107e 0xf8c1f785991175 0x29411a8aa50036) (w 0x8542518cab00fa 0x23c4453883f05e6 0x10cc05f83990cc6 0x15b41fd82f102c6)))))) (q (q (q (q (q (w 0x174200dc891120e 0xe6436e801b053e 0x202a00dc891017e 0x884486407d891a) (w 0x2fe44887c500fa 0x17820dac1110dc9 0x385414d42259d96 0xbf6186825a85e7)) (q (w 0x754447867503ed 0x834115885d05da 0x841d389b310ba 0x83c1598032864b) (w 0xdae010849a841f 0x15ec07c436f90ba 0x39434680f31196 0xec04f81fb0196))) (q (q (w 0x1bfc4d985470ca2 0xe6419286710cee 0x21dc48883a3074e 0xa9c15982b7055e) (w 0x22e4765836f053a 0x84476883b0b22 0x1f9c3e1885d0426 0xec73a890a8077)) (q (w 0xbf4112403b8b22 0x198c476888f0362 0xc94010820f0732 0xadc48882a710ee) (w 0xa7442e803b120a 0x3b2c0fd409f8fce 0x217401083990d56 0xa7404f845502ae)))) (q (q (q (w 0xadc48882a710ee 0x84c3e1409f8fce 0x1f0a04fc85d013e 0x1b741e6809f0582) (w 0x27e010885d0732 0x2174010819b1215 0x9340da82e281e7 0x1640fb89e7034e)) (q (w 0xbfc22a891302ae 0x8ac17488091426 0x244408d87c30426 0xa7415382b710ee) (w 0x1f9c04f88b901e6 0x8401d83990d56 0x27e2c9803b90ba 0x1b12079c3b70afd))) (q (q (w 0x84729803d0eb2 0xb9c48588b9008a 0x70c2cb85991a56 0x21da07cc1110076) (w 0xba406d87e70d06 0x2c4010803b1c36 0x22e207cc0f90dca 0x166405788fd09a2)) (q (w 0x9740ec86530b2e 0xa1c142825f0306 0x23b441d82a70066 0xe8c5d180cb0076) (w 0x232c01083990d86 0x380c07187e710ee 0x9c01a82c50076 0x165c01d402781f2))))) (q (q (q (q (w 0x3e623b840a815f 0x6d60de805904f1 0x39bc666816d0a41 0x7666cf82df16f2) (w 0x7de32385330065 0xbe40b1826504bd 0x7d46de420f9956 0xcc15387e6844b)) (q (w 0x242c3e182210042 0x236c3c386ba84bf 0xea132c0af11fa 0x3a4431842798b32) (w 0x16a414e82e90ad6 0x1d641f680330456 0xce2998021007a 0x1d640198e530d89))) (q (q (w 0x9e445c8021007a 0x2019c90b015e 0x1b12115c2b708ee 0x22e405788fd0a4e) (w 0xe0c66c42c184f2 0xcfc3c3830711b6 0x22e447784831196 0x241405788fd04f2)) (q (w 0x99217ec03b0b26 0x185c4d584c306ee 0x164c48282fd09be 0xa741608911037e) (w 0xcc01d88ef03ee 0xe8c37f803d0eb2 0x242c13c88b90042 0xcc13c8e748067)))) (q (q (q (w 0x14cc1be40339216 0x242c01e87590066 0x58a01dc021015e 0xc343ba8ac30aca) (w 0x244c476883b041e 0x8401e87890066 0x149401389ac815f 0x2bc06885a7111e)) (q (w 0x1d6414e82af0566 0x97c43b8021007a 0x17ec01989130ada 0x9c5b68808804f) (w 0x1b4c482803b0fce 0x84485803d013e 0x1262013c0331226 0x130c25640338042))) (q (q (w 0x27e2c887d68077 0x2be2d385991231 0x17343ac8b9d0ad6 0x120423683e9007a) (w 0x1f5c3f285270c86 0x1f8424187e90fbe 0x149c2b680ae837f 0x18f401e87590fca)) (q (w 0x1f8c3eb81bf0fd6 0x165424187e90fc2 0x29204fc09f0fae 0xf43ac85931bce) (w 0x2be3f486430ad6 0xfa403785d907dd 0xba431987eb05f2 0x190c3ee87d50f96))))))) (q (q (q (q (q (q (w 0x1b7418a82150a4e 0x8545ea82b50732 0x11b40578593014a 0x2424187e90c86) (w 0x12047ce809f079a 0x1f8404f83cd0fbe 0x1fac2e783e8815f 0x1fa43ef802718c6)) (q (w 0x11f4240846d015e 0x163c3f284830fc2 0x12cc1518ef2815f 0x326c24983790c06) (w 0x1de4077823f0356 0xf43ac856d0422 0x6ae32183a7153e 0x18cc36e82e90629))) (q (q (w 0x16d416a856b0e02 0x1e8c10a83f500fe 0x10520dfc6430712 0xc4408a8d3b1a5a) (w 0x1fa44d581bf0fb6 0x165c3f287cf0fc6 0x12043ef809f015e 0x11e43e841bf8906)) (q (w 0x1f9424187e90132 0xa740318b0483ef 0x1f340fb80270696 0x11b436581170e2e) (w 0x1fa43ef8aed0902 0x1f3c04f83cd0906 0xfc43564063815e 0x8fc15882b50966)))) (q (q (q (w 0x190c1a58403088e 0x2c8208bc56d042a 0x3114263875108be 0x93c24e87cd03e6) (w 0x1f4408b80270132 0x1fac03187db0356 0x165c3e787e5037e 0x11b43ee87d50f96)) (q (w 0xeb424187e908fa 0x1f8c04f87df15da 0x2722031c505015e 0x58c3f240998836) (w 0x173c04c8026822f 0x120c3f481170b9a 0x12043ef86cb0fa6 0x1f8c03183990cc6))) (q (q (w 0x18c3e982f1015e 0x105420d89da8133 0x139208bc4810906 0xbbc3e441ab88b6) (w 0x18c3e987e30356 0x1fac08b80fd015e 0x26601087df0132 0x1f24177810714d1)) (q (w 0x1f4c2cb87cf042a 0x1f8c04c87db00c6 0x18e3f28021015e 0x1e24200823d004d) (w 0xbfc57b81c90806 0x1e8a04cc56d0972 0xf43ac80af9dfe 0x1f942938643013e))))) (q (q (q (q (w 0x18c3f084830fd2 0x18e0ef8dbc807b 0x27d408885771c35 0xf2204fc0210016) (w 0xfd401083a30dfe 0xf44fb81178fae 0x1e8c110809f1a76 0xfd403141ab8fca)) (q (w 0x164c3eb83370fc6 0x4543ed859908d2 0x88404f8d3b0356 0x843f2803d0f46) (w 0xd641f087d6813f 0x1f4423482150042 0xf463e87e10fca 0x170c14e819a8357))) (q (q (w 0x1f3c01087e50356 0x34ec08687cd013e 0x24c66385be8337 0x1f820d5c0a113de) (w 0x340498cc708ae 0x1f943e782150042 0x4b40d587d100ea 0xf404f8d3b0336)) (q (w 0x6ac05087cc8357 0x34ec01e819b025a 0x22c08b40a18f46 0x192a08bc1110256) (w 0x1f6a0cdc7e5042a 0xfdc3f58389073a 0x1f941fa807f0832 0x165427387e08357)))) (q (q (q (w 0x71c3f181ab0fae 0x1f440cd81a700ce 0x4443d181171c2e 0x1f3c10a80a10016) (w 0x843f2803d013e 0x1e8c0f687c8807b 0xf601e87d30fca 0x27e0d185231409)) (q (w 0x1e8a050c2150919 0x8413341178442 0x27604e87a28337 0x6ae1788b830ba1) (w 0x22077c4e301dd 0x6fe2cc84f10246 0x9a0e3c0d31bdd 0x348c01341c98aba))) (q (q (w 0x1f9406a887483bf 0x83e26184aa83ef 0x16cc108c5cb004d 0x9a11ec40109c2) (w 0xfd410b423f9322 0x97e68d89f6842f 0xf9a132c91f1219 0x2a7c2a88b670c36)) (q (w 0x99e0108389074e 0xd0c35a8cbf00c5 0x9640db869d0d36 0x841ba8ad70712) (w 0x566010815880c7 0x240a037c02100dd 0x173c1f341b79caa 0x74a12cc021080e)))))) (q (q (q (q (q (w 0x74e0c58235053e 0x3b1213cc02106a1 0x22da151c14700fe 0x106c01342c18cf2) (w 0x926124802685f3 0x9a125c24b004d 0x171401342fd8b8e 0xc562e480268623)) (q (w 0x9a192c4eb004d 0x16f4013434392ee 0xc5e010831686a3 0x10a212bc5ad04ad) (w 0x179c01343598b5a 0xdc6010860886df 0x9a1bac0210c09 0x16b42134377882e))) (q (q (w 0xe462d6842a86fb 0x9a1ccc421004d 0x1704013439d883e 0xe8e01085a88743) (w 0x169a1d3c0210b49 0x8431043ad8042 0xede0108622876b 0x9a127c24f004d)) (q (w 0x944013425384a6 0xc4e010831284a3 0x2c621e4c0210b55 0x2d6401343e18b5a) (w 0xf9e3cd802687c7 0x9a1f4cbd1004d 0x15f401343f19642 0xde6010837887ef)))) (q (q (q (w 0x9a1fdcbfb004d 0x245c0134403907a 0x103e5c780268817 0x2dda20ac5ad18a9) (w 0x20d401344178b5a 0x106e62180268833 0x121220fc0210b5d 0x8467744218b5a)) (q (w 0x10a60108a5c884f 0x320a215cd29004d 0x113c01344318b5a 0x113e6828026888f) (w 0x34ca22bc5ad1a55 0x841f2445b8042 0x11f6680802687cb 0x9a242cd95004d))) (q (q (w 0x36c4013449193f6 0x126674180268927 0x399a091c123004d 0x2e1c013449b8b5a) (w 0x12ce4b480268947 0x38da263cc77004d 0x17bc01344c98b5a 0x13862d685f689a3)) (q (w 0x9a273c5ad1999 0x8420944eb985a 0x143e65780268827 0x9a28ccd2d004d) (w 0x3b04013451f9db2 0x10fe010843e8a43 0x9a291cd41004d 0x15cc01345338d16))))) (q (q (q (q (w 0x14ee78180268a6f 0xf4a29ec0210ae9 0x8cc01343d38b5a 0x114e01084528467) (w 0x326226ac02109a9 0x844a145418b5a 0x1762d6805c8a8b 0x38e22a7c0211f31)) (q (w 0x8424a455d8b5a 0x15967ce8026892b 0x9a2b6cf61004d 0x16b46b145739ee6) (w 0x15de36780268aeb 0x1b6a2bdc9bf004d 0x846ae457d8042 0x16062d68fd28aff))) (q (q (w 0x3ec21e3c5ad078d 0x16b462745858b5a 0x168e2d68e3c8b0f 0x281a2d2c61f004d) (w 0x390c01345a78b5a 0x2600480268b53 0x9a03cc02100f1 0x7cc01345ab92b2)) (q (w 0x1ee03d802683e7 0x9a09fc13f004d 0x15401340fb81f6 0x426010810880ab) (w 0x9a1cbc397004d 0x16b403b45af8cce 0x136e01084da80ef 0x2f1a2d8cb2b004d)))) (q (q (q (w 0x16b433745b38b5a 0x151e01085468b6b 0x9a014c5ad0051 0x156401345b99676) (w 0x16f62ef80268ab3 0x20c21a6c0210699 0x2f9401345c18042 0x133e2d684ce8b8b)) (q (w 0x129a212c0210849 0x47401344a78042 0x171e2d685ea823b 0x31321cdc39b004d) (w 0x16b466245c98b5a 0x127624e80268b97 0x19f20d0c0210341 0x8478c45d98042))) (q (q (w 0xd5e1ab80268bb7 0x9a243c487004d 0x16b408c45df9966 0x21e04380268233) (w 0x11422f0c645004d 0x8453744518042 0x179e01086cc8bc7 0x9a1e1c0210785)) (q (w 0x1acc01345eb8c16 0x17c634980268bdf 0x11622f9c6af004d 0xbdc01344598042) (w 0xe961d2802685ef 0xdea024c0210091 0xc121bdc5ad0042 0x16b414543058b5a)))))))) (q (q (q (q (q (q (w 0x68e0d180268517 0xc3a2facb51004d 0xd54013430f8b5a 0x6ee0dd802686ab) (w 0x9a0c2c185004d 0x16b40da45f79c8a 0x7662d681d8836b 0x6aa04fc09f004d)) (q (w 0x6fc01340218042 0x6ae4b7888c804f 0x209c468834d11b1 0xe2412a41bf90d6) (w 0x64416584e905ae 0x646080871d037e 0x197c738860f15d9 0x120c58281910a3e))) (q (q (w 0x301c56f84010b96 0x55c0ba803702de 0x3f4006800b058a 0x4542c9859909e2) (w 0x9941b1416f9b4e 0xb7424985cd06f2 0xe4023819d0412 0x120c240845d160a)) (q (w 0x88c0d2403988da 0x2c141ff860f001e 0xd4c01582bf1ae2 0xe4234839709be) (w 0xd64004851f0cbe 0x165c278800d17de 0x5bc6d381150b32 0x992015c08d01c6)))) (q (q (q (w 0x136458283630002 0xac5db8b6908da 0x278c0ec402b81c6 0x371c02c82d905ba) (w 0x38c6d3802b07e2 0xb0a015c16f0b26 0x36ac2988dad0c22 0x371c13682dd09c2)) (q (w 0x165c6d3829907e2 0xac04680e302de 0x89c1c985408073 0x2fbc1ac41918412) (w 0x1741e58542833b 0x11b426c84dd160a 0x162c0ce8bb716d2 0x340c881bd00e2))) (q (q (w 0x2c2cc83ab0b2e 0x38c01c816f0b26 0x369c08a802b011a 0x1edc04c87a480bb) (w 0x34c411087c50f8e 0xd8c2748a1704aa 0x1c6582835517de 0x34c46de82210f6d)) (q (w 0xd8c2748a1704aa 0x122a04cc1010dfe 0xa7430b82a70a4a 0xcdc03580990eb2) (w 0x1c4241846508d2 0xac01c805d0012 0x166427880e3007a 0xae6d381150b26))))) (q (q (q (q (w 0xb2a01cc4b9038d 0x3f4108840101a6 0x1c1c4f888210712 0x4ec09e85990b26) (w 0x17608681110056 0x33fc038c2a709d1 0x16642d180e51a76 0x444174805d022a)) (q (w 0xb7c2cb802b021a 0xac086826b0276 0xac3ae805d8222 0x110413b80c88133) (w 0xdd205ec467017a 0x37246db40c98b9e 0x26406e812d040a 0x2f204cc02b00ba))) (q (q (w 0x374129847d073a 0x5fc3148026817b 0x22401582f914e2 0xb8c1738fc508ae) (w 0x9e02e80990386 0xb8c173808902fd 0x17404c8fc50386 0x16f40cd402b8056)) (q (w 0x197c27880131b56 0x9c67884570b32 0x3f144fa808905d2 0x70c171802b0606) (w 0xb4a009c05d0132 0x41c25c82f5087e 0x369c4f98136804f 0x17658283628057)))) (q (q (q (w 0x222204cc6ab07a9 0x38a2069c88b07ca 0xdfc1d6416f8a4e 0x52c297417f8746) (w 0x222472888628323 0x1dc42f2419d9116 0x6fe11a83c2834b 0x10220e3c86f03c1)) (q (w 0x21e40e3887b05fe 0x71e3f984b10906 0x21e42368b050695 0x764000887a83b3) (w 0x21e40e3846d160a 0x337403c40018906 0x21ca0e3c06b0da6 0x69c027817f08a6))) (q (q (w 0x150432a856b0b06 0x1b40a0809b0c66 0xabc07682e905f6 0x21d4110836303ae) (w 0x183c64a8cf30302 0x71c2fd8af30996 0x21bc432881310da 0x8c03587590cda)) (q (w 0x1f4406787f319a2 0x21ac0808ba3199e 0x13e000838508da 0xacc075806d023d) (w 0xbbc08385c1084e 0x204c436804f10c6 0x1ac33d86d310ca 0x33c3f98cd10046)))))) (q (q (q (q (w 0x4045d18ccf0fa2 0x41c2846d10d6 0x8ac3e840238f5a 0x130c000838510f2) (w 0x337423d404f8046 0xf1c31982e90f5a 0x130c437804f15e6 0x403586d30046)) (q (w 0x1eb466e83488003 0x4011c87b0fe6 0x13e20083108003 0x18d2036c1e30c29) (w 0xbbc21a409b89ae 0x201444581070b82 0x9f42f240cf91ae 0x1a1432c87710e82))) (q (q (w 0x1f82075c29f054a 0x5a414140ed854e 0x57c4c0411f850a 0x16a405985188283) (w 0x1aa2059c42b03be 0x1fcc43d83e71d76 0x12ac57484b10986 0x173417c850f07c6)) (q (w 0x48e43784ed0246 0x21bc05982f914e1 0x20545ed812282d3 0x2ba423f849900aa) (w 0x2cc0ef825305f2 0x454059405590de 0x130c1f340b390de 0x2cc17c840300aa)))) (w 0x5582d2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,119309226369078),(4,995415378846400626),(7,1026919682631073927),(9,14429937839),(10,1026919682631073939),(11,80273610948624),(13,74962034730071763123576887),(16,114859759901112008570535995),(17,16912924726),(18,75264635318065312367788238),(19,940939013525403961419945697309),(20,569518312498392242719450267763),(21,7932888173449453944978),(22,963884132261617799),(23,15705333967),(24,827014676889565655717609332750),(25,66527433523256),(28,4612167953620597448730),(29,139102919409818),(30,1761304),(31,113809789468807),(32,14362820694),(33,9335079424828693086347),(34,1121499123834839191),(36,1425464),(39,134155586125907),(42,8338914727844826202166),(43,837732760126152755),(44,139100771770541),(45,12765664863547799822362),(46,16644489264),(48,103367400792108542871592982),(49,80076315231497168894443141128726043989931039884722186),(52,4612194984015327363119),(53,413),(54,136905573990448),(55,62129386946608),(56,4026982425),(59,9298276019114752237646),(60,175938504933424),(61,68915708536074926610923634),(62,136347495391280),(67,8154429267762761384050),(74,37783101309053563033591825),(75,8486475169637500330190),(76,303),(77,9335151509361906909212),(78,66528037232664),(79,9335174024613143969906),(80,62126366777373),(82,1425454),(85,102816619552880),(87,1657386792259280920),(94,968376734557823090),(95,16644522104),(97,1540279456911474758),(98,126458401448087),(99,416),(100,13872514559911175979064),(102,1558296054712582170),(103,70730204065604703808323639),(104,8389091376),(105,70730646787462470421659686),(111,8486470661088258408595),(117,33801217365467661710479232388333880489371964375074),(118,126450682765367),(119,896306371617738378730550288463),(121,2515288693821595278891962281033762),(122,8120639516),(123,63228495937586),(124,12618117929805699014681),(125,7932942225440538411122),(127,1925166),(128,428),(129,11437373171306787553299),(130,30790016974870),(132,50583642456090),(133,1121530463070650568),(139,7583703064),(140,916146359718113035512695357490),(141,136903090692231),(142,102816619053134),(143,767611684168065468537604784168),(144,1932092074401251350),(146,118209513709706),(155,91819019944070),(156,94018043199622),(157,98416089710726),(158,124804368777350),(159,9335110950026084720754),(160,17780452848008324801493788084679270418),(161,13577857542692556046415),(162,59487983428382150590640564383324520527),(163,1035927973007777808),(170,990912328974688403),(172,1441214007192518703),(173,120410416005259),(174,13392899209596144156732),(177,563013732679901244),(179,10846928735012546469894),(181,199027308986435),(183,108203325485551235583762470),(189,2332724719933924086383570313297926),(190,8120623152),(191,61146921975065661993044060364001869858),(194,8338910223695779127410),(195,26391433527334),(200,1139547610358931637),(201,63779392733266),(203,343),(205,16644489276),(206,7261682063565781206096727329161263),(207,1630361895557537869),(208,63779392602162),(209,1139547609688113266),(210,990463861641951598581708652594),(212,76473192009125538680750227),(213,12483166269),(215,14698520715),(217,16711983286),(218,1139513521807401075),(219,1117021365884239977),(220,128650444619825),(221,9335174021863827759218),(223,4243233054552609906714),(224,8634112156672665083962),(228,9335174026812032729202),(229,1053937981860438154),(230,1053944578930204810),(231,13577348635934461648913),(232,8634112154473641828406),(233,52174531574135881641439197620817240110),(235,491568),(241,1515568),(244,1139529467410391213),(245,91277847448039477437923375),(246,62126366629905),(249,846779546564911218),(250,335),(251,100063075033111),(255,100617260679303),(257,119852807692343),(259,138553900974141),(263,139102919475354),(264,124258908258418),(267,34155954825249060334985233),(270,100953792259798408720990255),(274,481935193277063238),(277,1139531660124676121),(280,7583793199),(281,76171477238696330990370930),(284,1058466323049865370),(285,11289668611578937106450),(286,97863179329587),(287,1139547609016713330),(289,968375087236817043),(290,916146359717649097129231532048),(292,102816485367922),(293,99517816004722),(295,102816619585650),(296,100617327632498),(297,102816350888050),(298,138552290164797),(299,819754100241612915),(300,4612231017210795745367),(301,52174511276858908223245567086349860904),(303,7637758287066657013894),(307,37783175096033157212422223),(308,1139544860908798132),(309,842269349062525062),(312,139102986346675),(313,1058466322848080019),(316,83016886444082),(320,1540278906820018198),(325,6863013050369096867955),(326,8389107728),(331,824256598410469415),(336,1540279456911474710),(337,8486430115488344629263),(341,11142189231282564972561),(342,1035927977369919527),(352,113257214238735),(356,463901001410535438),(357,1558295504352788506),(358,7505387856700126030729720984199195),(359,118209849516210),(360,118209782366265),(362,1504246261309063182),(363,1135035756072116315),(377,824256599820648586),(379,1135007720740372541),(380,120410953375858),(382,134155586650226),(386,1666451723256750181),(387,1504246261309063238),(388,1876154),(391,950359589014364275),(393,21475328056),(394,134154512908402),(395,21475295280),(396,1425468),(402,129208120270962),(403,14499591248083033849922),(413,1504245711217672206),(414,12359881541468409315402),(416,7583760431),(417,842271545871089778),(419,12027664488512367419398),(420,8389001245),(423,7674777890850203615367),(424,134705409843314),(427,8523364149785433104498),(428,981901281160478835),(431,12322933991431280402446),(432,458799),(433,458800),(434,7343088965789655503642497999257626),(437,3758481425),(438,34714767393886764328940354632340517085829910700066),(439,139104933027954),(440,1693419987324829752),(443,120410819158130),(445,70730646931578211273465906),(446,963886882650996851),(448,1139547610627408053),(450,14362787926),(451,4612231017761558331496),(456,981902380672106611),(458,277330306866150144393750110242),(460,120410684416114),(461,842273745968218226),(464,134704335839346),(465,1657386792527724592),(466,8523364136589078978674),(467,1657386792527921232),(470,1657386792527921200),(471,1116961434783064092),(473,13429788193594314154028),(474,1711436585663037500),(475,1711436585662906428),(476,121510397894811),(477,1135009922515615898),(482,12322888955985366491143),(484,1657386792259289136),(488,11585690244223527698479),(489,76171514150199426742018163),(490,432),(491,188030850195478),(492,100953792367898544210264078),(493,68723436568618),(494,886401642377635721902182555727),(495,175929980952593),(496,9298280537014675341427),(498,517972787932479526),(499,9298276030116244635762),(500,1139547610761887858),(503,123314603015258981840576578),(504,842273746773524594),(505,7018293144695921571928420030791706),(507,139103926132850),(509,101167351881842),(514,11142887365091109683214),(516,563016481593065532),(517,986407080079966322),(519,76473745596115128784969842),(521,32989308665882),(522,8117553798412569755763),(523,1135044009322422387),(524,9003029041347177382002),(525,76472675608380615521681522),(527,4243215057748501389391),(528,9187460451637516640371),(529,931005871429888218022766116918),(530,3948067152569081397327),(531,175925820301337),(532,270242369075757070),(536,6863013045421294633075),(542,563012083009732650),(545,481918149437308975),(547,9335174021861613166706),(548,13872514559911175839772),(549,68727060521007),(550,13651113095330943262770),(551,1121520564580032626),(552,50031738830877),(554,1121499123901980838),(555,6899902034917157068915),(556,11807033228536776048688),(557,175925820260381),(560,986391135013691527),(562,136903963369553),(572,66528037232687),(573,21475328048),(575,1121521666105204940),(578,9298276030114432434290),(579,896319142465953906),(582,3959816221),(583,544997684231733304),(584,1139547610090455154),(586,508963937799495697),(587,4026990640),(588,986407080079450226),(589,76171477031524700146016371),(590,102816619323506),(593,1099002566443196530),(594,1558330689328922698),(595,48384350666774),(596,463919145969901590),(601,846779546565165170),(602,68727060520977),(603,420),(608,8486488680436113793171),(611,842274297670320242),(612,74053569468954403721560179),(615,8670811987839701573747),(616,1139534962686836850),(617,1035891143730880611),(618,175925551767569),(621,500915584819723041118006952914951292125218),(626,1892398),(627,76473708729631534216478835),(628,491576),(629,1121511768487010418),(630,15705358563),(631,1139514622124294256),(632,1859759),(643,1548344),(645,792729753094529159),(648,968374535333167216),(650,58830449360938),(651,972895731307700371),(652,8412701704137785655410),(656,9003065053099081228402),(657,1139547609687883890),(662,111829881547431942942285874),(664,1049465171444301974),(665,1139547609419415666),(666,411078048925822023393198867443441444667426),(667,1139534962821079154),(668,1121499123834757255),(669,8338910223695174844530),(670,931043344219167655751412285492),(671,846779544618819726),(672,6936818044912748806259),(673,119311441690744),(674,36573843430029008950460454),(675,15975704609030874193934),(677,129205167079563),(679,2329664114094884505091516547099688827202001722914122252317),(682,481939041164943407),(684,1139547610090717298),(685,1116993322700849286),(686,569508639911113083534869594227),(690,581901340111458274521409716338),(691,8670992143371883397274),(694,9335174024060434964594),(697,986406525961592946),(698,6863017558368448749683),(699,1017931725567844466),(700,1441220607818981405),(701,1017933924591100018),(702,15791237168294584082458),(703,270242369075757094),(704,569516195771272647961903939699),(706,7785363769252576936051),(707,8043748803866770071667),(708,9187505489833484738763),(710,8486326530506415587471),(721,569518312461471699435135221875),(722,968376736503914610),(723,8080637788417044865139),(725,990912328974811250),(727,9187537010630480781426),(728,842273747041992818),(729,579422134970316159343226077299),(730,626468390119487666072776704115),(732,76473745587107379573063794),(734,626472923923406659102272839794),(735,8486470650642897944723),(736,175925820325917),(737,7932942225992777425031),(738,846779546565034098),(739,7505070978810781986970028349177906),(740,6899902032168378056819),(744,175930249535544),(745,175929444237359),(746,129205234262155),(747,1121496924475957398),(748,4169428079254035374094),(749,175938772336687),(751,1121520566325100658),(752,70729097265501268822294642),(753,508966136889966640),(754,921139219441970303187357696050),(755,1657386792527716369),(756,12765664862997775466522),(757,1139547609419292786),(758,139104597401805),(759,8634044614227690414194),(760,1017931725836279922),(761,69520134538887693346193522),(762,986407080079573106),(763,100616455217266),(764,13577366650333239574575),(771,9335174024063388098767),(775,139101979762861),(786,113643639274792352479641625),(789,424),(795,846774597889949754),(797,1548336),(799,508963937866678320),(800,1695790),(804,14351864145614343323654),(806,14499438098204019736582),(807,108202661326189092844003375),(808,14315123789751604543522),(811,113254932652091),(812,15089887040847405711394),(813,1139535512979595432),(814,101717040849064),(816,491567),(817,3547451),(818,8634062617630748295306),(820,100953792421997815033094158),(821,3318031),(825,1548335),(832,14499591230488700059682),(834,14794739135668052885538),(835,136351924568121),(836,126034796609696959604080660),(842,3187015),(843,2150183023526277184971203076702218),(844,136351656575033),(847,3219763),(848,16912957501),(849,12618036865563303231567),(850,1035941171509780551),(851,103371643899028217363316815),(853,3547439),(856,517963990832963606),(859,481935743771099215),(860,359),(862,8634004010904221769771),(863,517964540790104090),(864,487322567697236210098364656279447784841295),(865,3547447),(867,1441288232414707759),(868,1026919682631098536),(872,80273610948675),(878,3547457),(881,1035908187906162790),(883,80273610948720),(887,103916131229862),(895,3514703),(899,1053922586415644778),(910,3514715),(918,1139547609419415733),(921,7600864798369482096774),(939,118761216123083),(972,927808049665204302),(998,80273610948632),(1034,819735405792378934),(1040,927821796849270862),(1042,963869287847886934),(1044,981864992377716826),(1058,1135006073687965820),(1165,196819561537603),(1166,196819561537571),(1169,3383655),(1172,103366643605651),(1173,3449209),(1177,3383599),(1178,13872496542763753201752),(1184,1117021357562339383),(1189,3481959),(1191,8633918497494601515146),(1195,100615380738099),(1200,508937547372871694),(1201,11142297321521979711530),(1205,175929444204591),(1208,100617260548135),(1210,11142315338119512449038),(1213,118209782169742),(1215,1053958323832209555),(1216,2170465435547780508135207559380998),(1225,963850593868234838),(1226,3481935),(1228,3449143),(1232,3416379),(1234,1134987379708313724),(1237,139103523545288),(1241,3481903),(1244,125358554357967),(1248,3383607),(1253,16980418780),(1254,3449175),(1262,3416445),(1264,14315123807345938333762),(1265,16980418748),(1267,8633923006042299809964),(1269,120409073827982),(1271,824241204979908742),(1272,102814740168794),(1274,102816082477195),(1275,113811198787734),(1279,3383631),(1280,3416411),(1288,126456320278589),(1291,138554169442365),(1292,13208413754460270542886),(1296,1035923583082487942),(1298,16711983288),(1299,102816686727315),(1300,3481969),(1305,3449203),(1307,8634062630277010899082),(1324,3416435),(1331,16643465271),(1336,120960977617083),(1340,13208332681418425950255),(1353,1139544861848600780),(1359,3481963),(1364,3416427),(1370,9298086821201158496334),(1372,16711983319),(1373,1425457),(1374,986407079811612875),(1375,401455),(1377,14020088508102268911676),(1382,8486470663288824971407),(1383,8486470663288824971398),(1384,118211393167510),(1387,3449191),(1392,8412710711340798935190),(1395,118211594494102),(1396,120410617782426),(1399,968389382498336903),(1401,136904500256972),(1402,16644513965),(1409,136903694032953),(1410,16644489273),(1412,8486326530506415587462),(1430,1666466560019808338),(1436,120409141239978),(1441,129207314784410),(1446,963886330949066886),(1451,130306826453197),(1455,136905573990569),(1460,136903627784342),(1462,175930249510941),(1464,120409141239986),(1465,76473745623141674552754376),(1466,13356005721448725102666),(1468,134702725243050),(1469,842273746773524627),(1474,124806851911818),(1486,1139544861982884040),(1487,113809789468811),(1489,3514711),(1491,14765719633),(1493,13208413754460270772294),(1503,8486475169637500305608),(1504,9187577553475574882504),(1505,136903963369680),(1506,8486331036855090659496),(1510,116010826260627),(1513,2941275),(1517,1058466323049701515),(1526,1040450275608510671),(1531,1441214006856900633),(1539,972895730300936330),(1547,1139531116543705242),(1565,118207567044679),(1568,76473192009122789901680778),(1580,101167351947411),(1582,1121530462131069129),(1592,1666466566462398514),(1596,136904768422005),(1598,127008090284167),(1607,175930249535536),(1610,1139547609687875765),(1615,247605539200129040543652315146),(1633,13355924648406880313355),(1642,136351656124432),(1645,1058448728716075162),(1653,14315123789751940145186),(1656,102816485294234),(1659,981904030141407378),(1661,282280555164959807612756787240),(1663,842273196279382070),(1670,1950085030084952078),(1677,98416425255046),(1683,3367548648892260790728930442054176270729756678),(1688,16912351293),(1698,1360149213027319846),(1703,120409074057386),(1704,15369437304),(1707,11437499272096421175334),(1716,1121530462130905270),(1719,69823878784448976383066262),(1724,120410684416142),(1725,100615448510550),(1728,117659959222411),(1742,995415378779332754),(1743,1139544861848338604),(1744,1139539362880913579),(1749,833262149740863630),(1762,968374534997622918),(1765,136903627686038),(1775,1139513522210095274),(1777,1121530463070388391),(1778,13577348635934797389872),(1783,12765628834750780792858),(1792,9150242661980829327447),(1793,891813343278465159),(1799,8597218685024632193230),(1802,100616790794378),(1806,1026942225773961431),(1812,13208386729564038815782),(1816,4125806661722910743014263376384913609589063714),(1817,981899631557959818),(1818,103916131229846),(1821,9298194954321929101383),(1828,9298276032309361516649),(1830,828762946549137542),(1831,828762948495360138),(1835,9150404814659709632569),(1836,100615649910926),(1847,8412557571359201657000),(1848,1026919682631073959),(1860,68915671629080378624761991),(1862,103367622207080622914215958),(1863,101167351849095),(1874,11437499272096421175318),(1875,1121521114201645228),(1880,936862535504150679),(1884,98967590600728),(1890,8486430115490425069607),(1894,98967590600720),(1895,1035926881885814886),(1908,124806113878154),(1911,2434178864865948503441732438204450),(1912,6863017558368784269427),(1916,113811198754843),(1919,1657386792259280913),(1924,10884029392041627942946),(1926,13872496542763753201720),(1931,950361788171845811),(1938,8634098644228005576842),(1939,13208332681419566997542),(1940,1053955570891857998),(1941,1117005969499996217),(1945,33853022344527157685223464),(1949,1053944574902657067),(1953,981897974504611855),(1959,69521167673662056447795350),(1965,1040450275608486038),(1976,1040432681274458250),(1990,827018908129880212049360511023),(1991,1035947767908229147),(1992,842273747645841542),(1993,66527970402391),(2013,102814740168732),(2015,102814740168816),(2016,569508639874179046496250413171),(2017,986406528176316550),(2018,968374536943911051),(2019,932345739924947091),(2020,1116995522328051832),(2024,626468388938715869480406302854),(2026,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2538128 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4c1ad856509d9 0xbe4437846b15de 0x2052059c0e300aa 0x12ac03280b3021e) (w 0x3874032c2f90b56 0x44c40a40b390de 0x13b411c82730247 0x126402a82f917da)) (q (w 0x48a0b4c0b30bea 0x13b42b080870162 0x102c2fa81690a36 0x15403280b30932) (w 0x196088845680ab 0xdaa043c2ed1c61 0xa9c1b540b1856e 0x48e15483128167))) (q (q (w 0x31a090c1210201 0x606561816993ba 0x272a0e3c6b111a5 0xdb478641d98986) (w 0x22c20efc46f08e6 0x272c2cc84b10d6e 0x22c20f0c59311ce 0x78442282670b32)) (q (w 0x209476784e3080e 0x164c009859711ce 0x234c0a8814d02a6 0x78627e85030946) (w 0x11b458480cb038d 0x23cc45883e1005a 0x14b412c82670452 0x13fc1998ecf09c6)))) (q (q (q (w 0x28cc4698407108a 0x54c0a88825096e 0x13f428184a3029a 0x1adc25c8800838f) (w 0x7840e385951162 0x20944698407108a 0x128c0a6815302a2 0x77a0e3c4fd0a06)) (q (w 0x11b41f088f30936 0x107c49589dd1452 0x3b3c25b80c70c56 0x16442c788b111d6) (w 0x13cc19981c711ce 0x234c44e882b09fe 0x54c0a88825108a 0x13f428184a3029a))) (q (q (w 0x23cc2a183e0838f 0x102427f83330662 0x71c40084b905fe 0x5440a9814d108a) (w 0x13f428184a311a6 0xa7415b8d50838f 0x18bc17487df09d2 0x71e2808503038e)) (q (w 0xbc4177809b11ed 0x1404281832d05d2 0x140c27e84188137 0xa7424b41df8666) (w 0x54c1098ecc83c3 0xc22111c151029a 0x289472b41c7838e 0x5440a68153053a))))) (q (q (q (q (w 0x96604d84e8844f 0x1f7a132c1c7044e 0x141c4f142678c4a 0x24ac113826711ee) (w 0x71c0d988f3096e 0x54c0a8882503be 0x99444341df829a 0x294111817c84cb)) (q (w 0x21bc13282678026 0x77c0e381b311e6 0xaa412c88868367 0x23cc1338ab911e6) (w 0x17c72641c79572 0xb0c1268b391d1e 0x7644bd83bb0616 0x5440a68153022a))) (q (q (w 0x21bc1848ab90366 0xbfc40041c7838e 0x77e0ec884509d2 0x5440d9827b044e) (w 0x6ca113c14d02a6 0x5440a6815303be 0xccc5e6837c83bf 0x13f428184a314e2)) (q (w 0x2114111834884b3 0x54c0a8814d03b2 0x23aa111c1b31002 0x2942c988e70302) (w 0xbfc12c84b10446 0x21140ef829d1002 0x5440e381b303b2 0x89c437814d02a6)))) (q (q (q (w 0x221c04d81d68367 0x884766409b8366 0x54c0a6809b11d6 0x3f44bd409b82a2) (w 0x546073828a829b 0xe42073c0e70b0d 0x54e1e6811d0b4e 0x22320cbc1970541)) (q (w 0x2aec23d41b38682 0x65e2368196838f 0x10444dc8abd07d5 0x1d5c1d441d98136) (w 0x2c1402441df87d6 0xff42ca810b0447 0x26e42cc84370876 0x19742de42278136))) (q (q (w 0x133411184910bd6 0x7642768359077e 0x16542cc843907d6 0x117c23184df0256) (w 0x4ae04d8227016a 0xfac26f849f03bd 0x2c0478035032e 0x32c0958385169a)) (q (w 0xd62c882270802 0x4ae2cc86a10631 0x36741be84c3023a 0x2d41e684df0872) (w 0x156a0cbc03501ca 0x3ac404d839f0b12 0x65c67b8595018a 0xd407280e1016a)))))) (q (q (q (q (q (w 0xfdc17b8318818b 0x54c35041978722 0xba41508c171c02 0x100408083191746) (w 0x7640cb855a83b3 0x1040a98d7a832f 0x65a0a9c0e5016a 0x2afc21b843b00da)) (q (w 0x166404d89b9014a 0x31409381530b22 0x32c01a80e101ca 0xa741494035816a) (w 0x316153836280db 0x34320a9c3590011 0x65e0c383d50546 0x26aa0ecc09b0669))) (q (q (w 0x26c5e041df8136 0x89e04d8af28447 0x3a00ac09b0029 0x26c5ce400f8136) (w 0x99604d847e84b3 0x103a133c09b16e5 0x26c6b742738136 0x9f604d8e6e84ef)) (q (w 0x2b82145c09b1d11 0x26c28c42b38136 0xb4e04d86c8857f 0x1ea17dc09b0ac9) (w 0x26c021407b8136 0xc2604d8e708087 0x27a188c09b0c0d 0x10cc777409b8136)))) (q (q (q (w 0x58c0c084e903ae 0xae41458454813f 0x15540524163829e 0x21f40c0c321063a) (w 0x2fb401a8f5a8517 0xcc61788122865b 0xbc42e881d3191d 0xc7c18d812083a7)) (q (w 0xc7477c82ca8667 0x1ae42894335863e 0xd2e190831b02c2 0x1ec21a6c1d50d2d) (w 0x265419d835380fe 0x227c2ca88950c56 0x212c18e831b0696 0xd562c888948697))) (q (q (w 0xa2c1acc5911141 0xdb62cc834a86b7 0x48438e80cb0669 0xdd618f831b0202) (w 0xc1c2ce859302d5 0x2b5c4ca8a9f0a1a 0xc7418d84b70c56 0x228c44f834b0642)) (q (w 0xd2c2cb836d112a 0x228c0ae8b748697 0x12c426188a905ee 0xd2c4328321063a) (w 0x16c4145415d9142 0x57408984ad00ce 0x163c450834b10ca 0x21f4127866482bb))))) (q (q (q (q (w 0x22841a588650302 0x5762cb815d0b1e 0x60618383f50f61 0x1cd437f8599112a) (w 0xc8418e831b1756 0x15ac0b542f79146 0x2dd445484c307d2 0x5ae4508321063a)) (q (w 0x59c348866b0109 0xc6c28685130a56 0xd2c00280030642 0x1bfc183833b07ea) (w 0x5ac3a3874b15ae 0xbdc4538599112a 0x228c0f8831d0636 0x162c9815d113e))) (q (q (w 0xc6c31589950301 0x228c2c88895063a 0x14540d38d4e810b 0xc8418e828b049e) (w 0x2284002834b10ca 0x13141334005810a 0x5765d38306810b 0xfb4454833d060d)) (q (w 0xc6c2418bc30346 0x244518321063a 0x228408e8005079a 0x17120b5c34b10ca) (w 0x56416582e901fa 0x1d343a586dd0e3a 0x3a9c02c88a916ea 0x147442584c7053a)))) (q (q (q (w 0x5ac0c284ed09e2 0xc7c190831d1142 0x219445180051132 0xba40f041598696) (w 0x5242b6830a82d7 0x5ac5e282930296 0x140c285630966 0x212c10a858f049e)) (q (w 0xd2c43281590b26 0x93c16741499146 0x5ae0a4834b10ca 0x288401b828f1b95) (w 0x5240ac85930b1e 0xd2c432816b0576 0xdc072829a806f 0xd2c432824f0292))) (q (q (w 0x2804252839a806f 0xc6c09080c70196 0xd2c432831f063a 0x22820a4c0051132) (w 0x2eac5ba889f064a 0xb2c38d894b153e 0xc6c1cd823301fa 0x228c18f8321063a)) (q (w 0x229c1a58865049e 0x1444c88a9006e 0x21940a4889701ca 0x39443241498696) (w 0x48444b41598696 0x32c18f831b02b2 0x7cc1d28f2482b3 0xa540ca83250cb6))))))) (q (q (q (q (q (q (w 0x7ca0b5c3f1049e 0x14dc36883090606 0x5240bc816b0be2 0xfc41278295032a) (w 0x5ae1a5886502b2 0x151437f846d02b9 0x227c5d585270e6a 0xc7418d800902d6)) (q (w 0xdc45380050642 0xa5414e83f102ae 0xd2c432824f02b2 0x3ba201bc8a3079a) (w 0x196c25981f300b2 0x5240028037030a 0xfc41278295032a 0x4741a5886502b2))) (q (q (w 0xd6a01bc34b10ca 0x1444c803706ea 0x22520a4c895112e 0x534165408b8116) (w 0x155c045874b0e3a 0x22842f781b10da2 0xc7c190831d06aa 0x1444c803710fa)) (q (w 0xd2c432811b0292 0xbbc2be408b912a 0xcd407e871d0fee 0xdc43e80e51f8a) (w 0x52444a80051132 0x212c0a6c34b10ca 0x164c2f741598116 0x5740ac86d082bb)))) (q (q (q (w 0x219408d808b1096 0x22e0a488950696 0x22541ac80370515 0xd5c584414d829a) (w 0x24404786d104a2 0x22541a5886501ca 0x2eaa047c14d0292 0x3f444f82cb17a6)) (q (w 0xc7418d897b0b2a 0xd2c432831f0642 0x225400288991146 0x23c04588a70292) (w 0x88436e845a8117 0xb2c3fb87b10e3e 0xc7c18e897b01fa 0x226401b887d1146))) (q (q (w 0xde1a58865000a 0x32c50084a50259 0xdc44b8121018e 0x226418f831d0636) (w 0x7d419d4005800a 0x22c0028075006f 0x3da002c31d0636 0x22e002831f0642)) (q (w 0xda047c3411145 0x2461a9831d0636 0x30c04780f10fa9 0xc6c19981011746) (w 0x9841ca408f863e 0x64c1b183410066 0x229c3ea82b70116 0x225c196846d0906))))) (q (q (q (q (w 0xc840488895011e 0x14191831f1036 0x25c2019c84b0a0a 0x8a456b851301ca) (w 0xc8418d808b096e 0xd2c4328033113e 0x149430888a6811f 0x30c48d846d0bfa)) (q (w 0x12dc5d185cd15ae 0xc8418d81010326 0xcc44f8005063e 0x13a2019c08f112e) (w 0x1a7c340823b05da 0x6240b385ff0d1e 0x98456b85131236 0xc6c0458193096e))) (q (q (w 0xc40d889b0642 0x7c41a5831f000e 0x229c44f80050066 0x1e2cb80328007) (w 0xe01985970005 0x1844065848307ad 0x246c0ab85250536 0x8a42e68ad70a26)) (q (w 0x22c0c984b71746 0xc6c003889f0202 0xc002831f0642 0xb4a001c34b10ca) (w 0x137a002c1630a72 0x14e400740078c4e 0x22e055888c8067 0x21d448683311119)))) (q (q (q (w 0x1b4c363408f921e 0x3cac1a0409180d6 0x2c141a040c3916e 0x20c040864881e3) (w 0xb1c31b40818006 0x33ac04081fd034e 0x5f411480a704ba 0x243434c82870506)) (q (w 0x23a441b8875055a 0x12dc4cc80c301e2 0x244174862b1366 0x20e06d84c88103) (w 0xca053c59309d9 0x149c1b8403382c6 0x3de1fb85b881e3 0x4bc09a8f27105d))) (q (q (w 0x3c13e8dde8293 0xb0455d81f8801f 0x6ac274414d814a 0xc4c0c5825a82b3) (w 0x57636e866308f6 0xaf20b1c0ab129d 0xc5430a8b5f0496 0x17340b483b682d7)) (q (w 0x243c17a816b02d3 0x2ba41078227100e 0xe6408784ab0962 0x43c107416b911a) (w 0xbc427441798732 0x223434c8179121e 0xbc40b4417984f6 0x243c1cc8251062a)))))) (q (q (q (q (q (w 0x21d40b5817882d3 0x130c0b4888c82d7 0x5ac08784ab0962 0x159c10841698732) (w 0x12bc0b4800d0686 0x5ae008810f0732 0x8440b5802f146d 0x4400681690686)) (q (w 0x28da017c399021e 0x2ec008810f0b26 0x43c008800d0e66 0x5ae13b84c082d3) (w 0x110a0bcc9f70149 0x240c44681818356 0x4468d822902f2 0x43c0b48239001a))) (q (q (w 0x4412f41698176 0x5020bcc10f001a 0x13540fc81fb053e 0x1d43e08abf06d6) (w 0x1ac36988e913d6 0x294001862b1366 0x28c11c890302f2 0x21d400680111a36)) (q (w 0x43c05d8169049a 0x150417481c68147 0x164c03586d3005e 0x28c51b824d048e) (w 0x43c00880bb02d2 0x18ac4d9814c8283 0x28dc0a081a7038a 0x43c05d80110146)))) (q (q (q (w 0x9340b140a382d2 0x3f1c05241418022 0x23ec27185151e76 0xbc08782391206) (w 0x12bc1c181410b2a 0x27da0a0c10f0472 0xc640a6c0b5021e 0x2ee05d8b7105d2)) (q (w 0x266481809912e9 0x2d400685950b01 0x2d601780bb029a 0x8d42ca84d30b75) (w 0x31c52c80b510ea 0x2ec44684011206 0x50405ac591005e 0x21d411a81808177))) (q (q (w 0x240c01780a50176 0x223408780b50472 0x28c4a7402f8b32 0x8e42cc802f0022) (w 0xb82017c10f016a 0x27aa05ac10f0146 0x2ee008800d0126 0x385443a80710fc9)) (q (w 0xba40088d4f0176 0x2d60f8802f016a 0x2d40528cdb146d 0x2d6087802f0022) (w 0x165c35281f70241 0x4400680930156 0xbc20e88c90802 0x28e05180b51af2))))) (q (q (q (q (w 0x5aa05ac4e31205 0xbc08780110a22 0x3404940bb883a 0x43c096802f0022) (w 0x2f34257414181b6 0xa742cb83d90706 0x40437f802f02b2 0x232409680750146)) (q (w 0x36c08781410176 0x2ee55f80c4805f 0x31615385c1100d 0x1b4c3f2802f10ea) (w 0xbe051888d00d6 0x41c2e089570825 0xb1440381ab0147 0x1702087c06b0da6))) (q (q (w 0x3143f24141854e 0xb0a062c06b0da6 0x43a0a6c49109a2 0x43e01788d901b6) (w 0x31608780c510e9 0xadc06d85d71219 0x13bc03884e910ea 0x4343f282e105d2)) (q (w 0x71a087c0c5111a 0x1c436988750116 0x1f940878d3100d6 0x4c464408b818a) (w 0x2ec08280a503ee 0x8a47c88875054e 0x1f94008800d0116 0x2602045c0c5111a)))) (q (q (q (w 0xc4f040bb8006 0x4160018326818b 0x1932087c0030c91 0xc69341638006) (w 0x5ae001854e82d3 0x18a0bcc00307dd 0x1b0c14340038006 0x21d405282ad07aa)) (q (w 0x2941b587c080c7 0x60643a82a70026 0x1220c4c0e50fca 0x1f9448682b70026) (w 0x121c0c040498906 0x71407d8180838b 0x12602484690116 0x1f9207dc06b0da5))) (q (q (w 0x4c05240498092 0x60615387e48027 0x3672024c1890091 0xd4257415382a6) (w 0x44e1cf811302b6 0x33520adc6a10461 0x1b740eb83130442 0x43c062418987aa)) (q (w 0x123c61d8a18818b 0x71e10982aa838b 0x13a20f0c6b91c51 0xbac26d41f3853a) (w 0xd8c0eb8759031e 0x2452037c06b00de 0x13a0c7c7eb056e 0x13e49a86a30b9a)))))))) (q (q (q (q (q (q (q (w 0x1a220fac38d1985 0xac42ee80c1045e 0x58c082868105d6 0x3aa060c1670d1e) (w 0x138c176894b1466 0x75c31584b706c6 0x23a4481817d01a2 0x43c3284105906e)) (q (w 0xde19f803682c7 0xc5202bc05710e9 0x201a0fec27504da 0x2452108c80d075e) (w 0x824052401b8036 0x353a117c20b0413 0xa9c1434125824a 0x8e62c183e88467))) (q (q (w 0x173431483b71211 0xf9211dc2e90962 0x145200ec01d003e 0x29200fc05100a6) (w 0xbc40384051837a 0xa24114823c80a7 0x14d20dec1610c9e 0xddc2ef423d85da)) (q (w 0xbe01786e6848f 0x92e2e6822906f5 0x31c52c80570231 0x1ac36981d280af) (w 0x112c08cc0c71342 0x27e178809e83a7 0x204c431887310ea 0x3c2408f425b90da)))) (q (q (q (w 0x576106815c823f 0x83627b84f90759 0xbb4175821f023d 0x21d4177818884bb) (w 0x97409141898fe6 0x4bc6a2883684bb 0x344178815c84bf 0x2234474890f1e76)) (q (w 0xaa400d415d87aa 0x78c14c42618d32 0xaa423c825c84cf 0x20bc438823502fa) (w 0x1ac36988fb11c2 0x145212ec4b71332 0x179416385530766 0xbb432c87550eea))) (q (q (w 0x9b625b8a3305d6 0x76e0d681db0aa5 0x9b40c6818303c1 0x63627184e906c6) (w 0x37941e481dd01e5 0x149c15882b5061a 0x1f943ee87cb0fc2 0x15bc1d340f3856e)) (q (w 0xf04549419f833e 0x19643ba853c83c3 0x13ec27c83b484db 0xbe457382fa84eb) (w 0xa9410f831684ef 0x90e15c82428507 0x8e611c82650345 0x1562132c2bb0ae9))))) (q (q (q (q (w 0x9cc01240a7814e 0x3aa139c2f906de 0x3ae271818d03b6 0x24220c6cb030a19) (w 0x240208cc8e50232 0x100459641db87b6 0x42e5df810b0517 0x18b2075c0eb0209)) (q (w 0x17342008a9316ae 0x210a082c5b70b76 0x4c409a8833087a 0xa3e0d88804826b) (w 0x682149c7991175 0xa4c07841a18b9a 0x22dc45988bb14ce 0x22ec55a844c81e3))) (q (q (w 0x9c40342999166 0x3c5c2ac42a5921e 0x112440542ab8922 0x1e9401387b6856b) (w 0xfd421240278f8e 0x241c07c87e2858b 0x237c1fa822481f3 0x243c3e388bd1c76)) (q (w 0x5b60b680a4859f 0x2920bac1750149 0x7c4049408d811a 0x72e0f881ca8127) (w 0x2920e1c1c30149 0x224052417782ee 0x81610280a48113 0x166a100c2010149)))) (q (q (q (w 0x13c405242f583e2 0xbee0f8897e85ef 0x2c22184c1f11f81 0x115c052431583e2) (w 0xc6e0f88c408633 0x29218ece030149 0x393c052431f9b56 0xc8e0f885208643)) (q (w 0x16fa192c1f10ab9 0x7c47e8432783e2 0xcc64fa80a4865b 0x253a03dc07b0149) (w 0x7c42c6433383e2 0x37e0f880de866b 0x279a0d4c1f10351 0x2ac052433b83e2))) (q (q (w 0xcf628580a48157 0x17821a5c4610149 0x7c42f9435383e2 0x6d60da80a486ab) (w 0x292135c26b0149 0x194052402b8056 0x18e0f8806280cb 0x2920f8c2650149)) (q (w 0x54405240a7814e 0x86c175826c814b 0x5f42748779043e 0x18fa0a8c2a900d6) (w 0x11e40ac417d87ea 0x5f2132c0ff0552 0x21fc3d785270442 0x202a0bec889111a)))))) (q (q (q (q (q (w 0x9b603586d30b82 0x9ec07f821500f1 0x99403586d3121a 0x18546388e0e84cb) (w 0x9cc00443578c2e 0x3640b442398472 0x258c14481030262 0x1341a6410382c2)) (q (w 0x205c44482c912c6 0x40c4178e3084e7 0x98c139823505da 0x85411882830682) (w 0x1b0c355806b0da6 0x40e25b8a3307aa 0x98e27d84f50b6d 0x8c4141829f04e5))) (q (q (w 0x221444681b3042a 0xf54355806b0da6 0xe14241835684e7 0x9ec1a08103053a) (w 0x12dc51982630bf6 0xab40c08d568207 0x164413982350206 0x1b0c30c854904f6)) (q (w 0x40e13280ff07aa 0x14cc14e834102b1 0x40c1b785ed044e 0xf2081c26501fe) (w 0x19820c0c6a100e2 0x40e07f81030d42 0x9963f586a100e1 0x40a139c22106c5)))) (q (q (q (w 0x4bc08f41038b1e 0x355c17682eb0306 0xf5436184e906c6 0x8d425b8a3304c6) (w 0x60e10a83ac823f 0x101c14e8c790325 0xa2644688830682 0x21a156c1df09bd)) (q (w 0xd041188283053e 0x2161958084810f 0x58a12ec25d11fd 0x594054821b05d6) (w 0x3a941b184e9025e 0x98c1ea86c31aae 0xa0c25b8a33046a 0x7d4054c06b0da6))) (q (q (w 0x20dc07588fa825f 0x98c0638aa915ae 0x3ae25b8a33046a 0x1f4c3d782a704e5) (w 0x2d447d4163911a 0x1f8c0a08804816b 0x3b6076811e8283 0x130c082814109c6)) (q (w 0x12dc519806b0da6 0x4160b182350206 0x47e48084b50f79 0x9ec14c8261025d) (w 0x138c2dd80c71552 0x8d408184b71466 0x7d415380a8825f 0x31c55488bd0fd6))))) (q (q (q (q (w 0x12dc51984e30b76 0x45c0684141846a 0x46408f814100a6 0x58c08181050c82) (w 0x243c02987e48283 0x4160b181050282 0x12c42d0863b0c69 0x7c0268def05aa)) (q (w 0x10bc20685cd0006 0x1c7437f85bb0b6e 0x3f5425b8a330202 0x15442b785710ad6) (w 0xe0638aa90712 0xb2c16a842d02f1 0x196400f804d1bde 0x15c4001822d193e))) (q (q (w 0x21fc7ea83890aa2 0x40438e86ff0c82 0x221440b80c71552 0x220c44581c11112) (w 0x1b4c4468283020a 0x21fa001c10300d6 0xc44980ef0c82 0x2224445888d1106)) (q (w 0x41408180c71552 0x7e24180248007 0x960818941019d 0x120c1ab829d019d) (w 0x3543f1404d8206 0x94026838500c2 0x9ec45a88f911ae 0x28cc11a81011746)))) (q (q (q (w 0xd1a012c103096e 0x2a40b2836903ea 0xaa40b78bab091e 0x1a1434a87710bca) (w 0x31c5548ad70ca2 0x1ac369828304c6 0x12dc51984e30b76 0x13617682eb046a)) (q (w 0x4c44138fd5103d 0x1b4c09180be819f 0x5142e340bf80d6 0x2fc02684450a5a) (w 0x2b5c13d825d019e 0x31c55484b71466 0x2a2026c2350206 0x171c29681f50406))) (q (q (w 0x10042e6801f070a 0x9ec27185bb0b6e 0x31c55484b71466 0x134076801f846a) (w 0xc3208619004a 0x48a012c103020a 0x9448180eb0356 0x40c03586d30c32)) (q (w 0x4bc12e40258006 0x7c08f404d84f6 0x4143208119009a 0xe0018103004a) (w 0x94001818100ad 0xe081827b020a 0xc433483f50489 0x1a1411b81a4803f))))))) (q (q (q (q (q (q (w 0x35140ea801d0176 0x14ac2e9829f080a 0x22340d981610a4e 0x22240e0819d1116) (w 0x1b4c13d8817110a 0x2b5c1ea86ab00d6 0xc08184b71466 0x2fdc08187e2803b)) (q (w 0xc03586d31206 0xc346ab40258206 0x8d4221816103d6 0x942218a11009b) (w 0x1b0c355801d046a 0x7630c800307aa 0xfb403a83eb10fd 0x101419b8383079e))) (q (q (w 0x58453c8b750bf2 0x704445888d1126 0x1aac03587591112 0x2aa425b8ad707aa) (w 0x740018103018e 0x6c402681da80af 0x7402b8025046a 0xf5435586c30006)) (q (w 0x97a00ec4e50007 0x2fdc3e940258262 0x7403586d3111a 0x240c10a8458809b) (w 0x1b4c043890280af 0x28cc11a826300d6 0xf543558025096e 0x2b40d0862e810f)))) (q (q (q (w 0x57c025856b021e 0x35144ba865102fe 0x1b4c10a828312d6 0x28cc131806b0eb2) (w 0xf543558025096e 0xbac17481bf0362 0x11e411a844305da 0x15c025c2ef100e)) (q (w 0x1ac369827b0122 0x21c02584428123 0x141430c80910bf6 0x8d4081801d0006) (w 0x74c4844003809a 0x28cc11a82631206 0x8d400183d1096e 0x741ea8663009a))) (q (q (w 0x9bc1c040038206 0x40c13d84910556 0x153416a401d8006 0x71c2f3807f07ea) (w 0x13629381508097 0x174447a8e4902a1 0x4d400182610036 0x9ec03586d3011e)) (q (w 0x13200dc1630206 0x56450887ff0fda 0x2c1427485c104da 0x58c272806b0da6) (w 0x13613d80030c32 0x13400e84e509d9 0x139400d404d8206 0x1f2c04f401b809a))))) (q (q (q (q (w 0x14c13a87e30fca 0x994035878905e2 0x40c026805382c6 0x6e001801b0bf6) (w 0x1ac3698abf00f1 0x1e600d827b009b 0x12240ef86730a45 0x7427680878136)) (q (w 0x40c00d80790006 0xc2fd80528037 0xe00d810300f2 0x17a200dc2710555) (w 0x28cc080871d059a 0x101c0638aa9096e 0x24240dc80d0803b 0x1e6197808480a7))) (q (q (w 0x22343d7868704e5 0x108418882ac810b 0x2dc184408f8906 0x246072897b062a) (w 0x2afc1b0848d01e9 0x1f2054c641010a 0x2a4448890d042a 0xa5c6a2407d8c82)) (q (w 0xadc0ac40a98682 0xbac11e40ad8fca 0xf5411883410d56 0x2843f940b7842a) (w 0x9441cc823e8143 0x4f409d82fc8177 0xdbc08d81130176 0x2fe17484288177)))) (q (q (q (w 0x106401a8ad10445 0xdbc1fb84ed0ab2 0x2ee05d8595019f 0x190400180a110e9) (w 0x1d404187068143 0x378c6a284050362 0xd0414e8ef102ae 0x64408d8113005e)) (q (w 0x19041ea86ab0142 0x244020402f80fa 0x1734163807506f6 0x55c6f18d45080a) (w 0xd04118829d1de2 0x1aac05081910236 0xbc03e864107aa 0x1d462c8e588123))) (q (q (w 0xf541a08547053a 0x218a068c21501b6 0x102050c0030142 0x44c0cc80e50512) (w 0x393477883250612 0x6cc0e0829d01a2 0x46c2c88641111a 0x201a068c07d0142)) (q (w 0xbc46c8f3b08a2 0x3442c886410122 0x4ac03e80a10322 0xc0ad815c805f) (w 0x28403e80bb0c82 0x2da017c02f0b22 0xba03ec2ef051e 0x3f0c015402f8b2a)))))) (q (q (q (q (q (w 0x5dc2d180e50982 0xbc05280e50862 0xbc35e887e8057 0x28655f85468123) (w 0x2bd416181cd063d 0xc04880b68177 0xbc457881f10fe 0xc0c488628123)) (q (w 0xbc260802a816f 0x2244343817c81a3 0x8ac3eb40eb805e 0x8ac05740ed9176) (w 0x2be11587e10a4e 0x3be3e281ed1015 0x1d6426180ed015e 0x3ca41c340af80d6))) (q (q (w 0x149c1ee8077117a 0x245203bc62b1296 0x14c03b87c5096a 0x3ac07f80af023e) (w 0x2dc0688041005e 0x170411087a480ef 0x2f3414e808506c6 0x2940728acf0b46)) (q (w 0x1dc1ea86dd016e 0x73c3d74085805e 0xbc448887f1112 0xe3c1a280c0814b) (w 0x2eac0cf81dd07f2 0x37940eb83c9003a 0x8841ef84e302de 0xc3d988b5115a)))) (q (q (q (w 0x2a7c51480c7005e 0x149c48e83d50dba 0x50a00ec62b1296 0x149c07f801d07ba) (w 0x3bc315894b1452 0x88450881d6803b 0x74060c7bd015f 0xc143158a29014a)) (q (w 0x12dc51980850082 0x82c133401d80ee 0x216045843080ef 0x2140658f930951) (w 0x3fc48183e502ae 0x2dc06880410d4a 0x243447d802f116e 0x3e4c20f40c7803a))) (q (q (w 0x31c46c802b0082 0x22c45b88fb121a 0x7601780b7003a 0x105c04b828b1525) (w 0x120c085832909be 0x21ea063c4b71466 0x1e2425884c30042 0x74403580c70da6)) (q (w 0x120c06880ff10c6 0x31e00e802f0006 0x59c0ee82af1e11 0xf142f3836303ae) (w 0x1f4c3d7822107ea 0x34c0e0850d0a56 0x221443f833f01fe 0x28a40178003102e))))) (q (q (q (q (w 0x346315894b132a 0x3fc2e081d10319 0x443387f3067e 0x18ac4a5802f0006) (w 0x75a069c3d50dba 0xbc3d982210cae 0xc74041801681db 0x11c03a83f50c1a)) (q (w 0xdc18384df06ba 0xe0c1de8329035e 0x9a403c84150b6a 0x18ac4ca81910986) (w 0x10419f80ff03e2 0x167c0b54037805e 0x1ee43d287c70a52 0x87c10d82210a1a))) (q (q (w 0x1a8402981d709c6 0x3b40a4833f006e 0x10406880d301fe 0x1e243158a9f1296) (w 0x30400e80c700d6 0x75c11087ac806f 0x218c3f982ef008f 0x18441040798006)) (q (w 0x8ec0f740839052 0x1c1f2820100e6 0x55c4bd83291786 0xcdc1b980ff03d2) (w 0x161405c80290c22 0x2da4298846907c2 0x4412180150a2e 0x1e24241802b01ca)))) (q (q (q (w 0x1e0f8802f00d6 0x3bfc2368b0306c5 0x220c3d7841f0442 0x1ac3ac802f10fe) (w 0x1e9417780a2802b 0x132430940298f6e 0xd8c03a8525053a 0xa411085d91dfe)) (q (w 0x3b403587590da6 0x7b43db4073802a 0x1cc06580610ffa 0x1c020801501da) (w 0x740808ba300f2 0x2bc0144007806e 0x2224001887101ca 0x89200ac3d50dba))) (q (q (w 0x3fc03788f90672 0x1043de822107ea 0x20bc44485fb002a 0x1c46a802f1166) (w 0x562003c01d006e 0x129c2368617053a 0x55c29280850196 0x240c05a83e50a1a)) (q (w 0x1044a580ff0d4a 0x22c47d802b0c56 0xc00e800710ea 0x130c0dd4007805e) (w 0x15cc0fe80ba802b 0x3947a78acd04ee 0xbc001805505f2 0x3bfc23b87a2803b))))))))) (q (q (q (q (q (q (q (q (w 0x2e8c0778527009e 0x4040768a290ef2 0xae276862b00d6 0x7407f804101d6) (w 0x243200ec0c1000e 0x6a00ec01d015a 0x96c43d84910986 0x1f1a00dc5fb0006)) (q (w 0x1ebc3d387b9013e 0x1a840eb82210372 0xbdc07f85fb002a 0x12f425d8f32806f) (w 0x1f0401083670432 0x109c0d7822703b2 0x1e240c587e50642 0x123414e890f0dba))) (q (q (w 0x56400a83d500d6 0x15ec01b888d100e 0x3fc17b82470036 0x14ea00ac007003a) (w 0xadc405401b8452 0xf41108363091a 0xf5436e80e50052 0x543158a29014a)) (q (w 0x3e3c209401d816e 0x14ec01582291422 0x294276801d0082 0x1c07f862b1452) (w 0x884013401d802a 0x1b74350805308f6 0x1ac3c483d50cc6 0x532010c1010e3a)))) (q (q (q (w 0x17dc1288027832a 0x13b4010801d07f6 0x3fc3158a29014a 0x7605b8015000e) (w 0xb2c20981ad19f5 0xe2408384510562 0x2434481847b0316 0x23a444688b711b2)) (q (w 0x740d5880702b2 0x1c741ea86dd0006 0x5401780ff0202 0x8a4248401d800e) (w 0x17ec12d841310f6 0xc43187f305de 0x21ac3f984ed020e 0x1c001886301fe))) (q (q (w 0x54a014c01d002a 0xfdc0dd80f70aee 0xae07f84ed014e 0x8611080210f5d) (w 0x223446c82a51205 0xac35081d70042 0xa400a800701fe 0x1ac3c483d50cc6)) (q (w 0x7401781010e3a 0x562848494800f 0x1fc1af850903f5 0x21fc44487af1dfe) (w 0x54508401d805e 0x3b403f835f03f6 0x28a400e82ef0f4a 0x26cc4ca8661157e))))) (q (q (q (q (w 0x19840d580070c56 0x562728007800e 0x2afc160858f0131 0x76446802f000e) (w 0x854106807d0461 0x222a010c62b1452 0x24401087af0096 0x141400180250b1e)) (q (w 0x28a408086ff000e 0x7400a862b1366 0x1843f04003802a 0x322003c7d70fb6) (w 0x241c48481b71282 0x56035877910e6 0xb9c18c830f146d 0xa00ec00319e2))) (q (q (w 0x92400140218482 0xae18080028053 0xa017c3430005 0x4440014037822a) (w 0x13e16e80028083 0xa029c2d90005 0xb7c0014055821a 0x1be171800280c3)) (q (w 0xa039c2e50005 0xb9c001407985c2 0x216127800280fb 0xa028c0510005) (w 0x94c00140918386 0x27e12680028133 0xa051c3030005 0x27c400140a585b6)))) (q (q (q (w 0x2b61f88002814f 0xa057cb790005 0x325400140b585f6 0x2e620d8002816f) (w 0xa05dccff0005 0x113c00140c1888e 0x32618d8002818f 0xa068cb7b0005)) (q (w 0x2f6c00140d384fa 0x3b6494800281d7 0xa077c4a30005 0x131c00140f58966) (w 0x41627580028207 0xa083c3230005 0xcb4001410b864e 0x43e1988002821b))) (q (q (w 0xa088ca270005 0x3eec00141159f92 0x1ee03d80028233 0xa08dc3bb0005) (w 0xccc001411f9f7e 0x4ae2a080028247 0xa097c54b0005 0x6a400141318b86)) (q (w 0x10e0218002826b 0xa09ec33b0005 0x171400140ab8156 0x50e26780028283) (w 0xa0a4c60f0005 0x554001414d8baa 0x47608e800282a3 0xa0a9c65b0005)))))) (q (q (q (q (q (w 0x115400141558696 0x116022800282b3 0xa0adc53f0005 0x1724001415d8736) (w 0x5865b8800282bf 0xa0b1c49d0005 0x1640014165890e 0x59e1a9800280b3)) (q (w 0xa0b5c3550005 0xb4001416f830a 0x5de0da8002805b 0xa0bcc5a50005) (w 0x353c001413f827e 0x5fe135800282fb 0xa05ec0bd0005 0x19400140138026))) (q (q (w 0x6067c8800280cb 0xa002c0050005 0x27ac00140338066 0x3e0078002830b) (w 0xa024c0490005 0x11c43a4003824a 0x14c2508522808f 0x28e051800e824b)) (q (w 0x5b615d816d02b1 0x219a0c4c2e900dd 0x62e438886b1faa 0x516456814511b1) (w 0x5620c6c22900f1 0x14410082d30572 0x140bf416d82da 0x234096400580a2)))) (q (q (q (w 0x20c371405181c2 0x5b470a81848107 0x43c0c0416d8122 0x5540b6817d008a) (w 0x446088832082ab 0x5b625f83770955 0x130c31681e10959 0x21ec17f847a8323)) (q (w 0x62c43941958fe6 0x4ac0578d9e8317 0x3ee07d8194815f 0x49624881250ab1) (w 0x367a0c6c2e90319 0x6420ccc0790496 0xbdc07f836f024a 0x67662e8222824b))) (q (q (w 0x28dc2d982051af1 0xdc0098641003a 0x19607f801d80ca 0x6640cdc2e90335) (w 0x4c07f838502ee 0x2db4108419980ca 0x2c140cc8015059e 0xf5436e8641070a)) (q (w 0x56032801301fe 0xc41e7838901f1 0x12c426f80f107da 0x3f41f986bf0bd2) (w 0x2e8c37f8385002a 0x1ac3bc81010e3a 0x18ac4a58641028a 0x56009806501fe))))) (q (q (q (q (w 0x2082018c6a701e1 0x2078c7070d82 0x101c00a846d0062 0x2e8c3bc894b028a) (w 0xe14080806b0c56 0x4c03280ff0c82 0x83c0cd80b88003 0x2743f440158986)) (q (w 0x108c018c1f701aa 0x1ac3bc838503ee 0x13a419f820680cb 0x19409082a10526) (w 0x2e8c00a83e70802 0x2c14276816d0202 0x401b864101fe 0x21d200ac013070a))) (q (q (w 0xba4189409d8846 0x274142822900f2 0x1b0c3bc8b0500ca 0x4c1ea806b0dba) (w 0xc400d828480cb 0x2741ea86c3070a 0x4c0358779160a 0x3fc27680150002)) (q (w 0x45a000c06500aa 0x1ea00ac47b00e2 0xa842368b5f1ad2 0xe8404681850196) (w 0xe1451b802f0802 0x3604087401b8026 0x6c08d40318026 0x400e80c7024a)))) (q (q (q (w 0x4045d1803109da 0x9e200dc0ff0c82 0x1c1538071031a 0x62c046812d0196) (w 0xe140af81a702fe 0x18ac54f81011746 0x3fc32080130036 0x1c0388046803b)) (q (w 0x4b40ad80cb05d2 0x62a003c1011746 0x1e40d382e9002a 0x2a7c1ea86dd00fa) (w 0x7c2e340158c56 0x1c03a80150452 0x40437f801d0116 0x3fc00d84b71466))) (q (q (w 0x1e00983850c82 0x1f843d182c50fc5 0x80c15387d70fca 0x234096802304f2) (w 0xc429d8229005e 0x4276800701ee 0xe1407f86410036 0x26408d40158026)) (q (w 0x1c06380f7002a 0x3fc276801b0026 0x1c43eb40078002 0x101c0c9401584aa) (w 0x22cc45688b509c6 0x1edc10182728037 0x11c4062401d91b2 0xec41c587e308ea))))))) (q (q (q (q (q (q (w 0x1afc2f483650d4e 0x8dc00d801d080e 0x642e6837b0266 0x69c052817f1b3e) (w 0x18ac54f8ba300aa 0x3f4080871d07e6 0xdc25b8a33060a 0xe1400380ff0c82)) (q (w 0xcf200dc1770026 0x11ec75c87cd0416 0x2bc174802b00e2 0x5dc00d83d50dba) (w 0x1c741f980550082 0x190401b80fd0202 0x4c1c2800701fe 0x17a41c482d68037))) (q (q (w 0x80c5b6401d8d7e 0x7400fc8df0ffa 0x1b74080871d002a 0xe141f9801b07aa) (w 0x1904080871d01fa 0x4c07f8007006e 0x1f8c50b80708037 0x200c16287a4803b)) (q (w 0x741678039100e 0x1b741c28015003e 0x190400d80f707aa 0x3f401b800109da) (w 0x5600980ff000e 0x1fcc433803910f5 0x3dc00a886b10e6 0x3f401b86410036)))) (q (q (q (w 0x13b40008013000e 0x7143de400181fe 0x5d409b40078f8a 0x6e1e98158802b) (w 0xd9c455882302f5 0x77c02d80cd0212 0x76080871d0962 0x7e010805309cd)) (q (w 0x5fc096820101a1 0x402880911c2a 0x75a017c07d0047 0xa44104820b0312) (w 0xbc0c0810f0112 0x8e00080510046 0x15400a804f05e5 0xbe00080230082))) (q (q (w 0x10408a80f11325 0x1dc104403180aa 0x190401880e1011a 0x4c07f862b1296) (w 0x7fc2ad40318156 0x540178031010a 0x4011804100aa 0x3840418d7a805f)) (q (w 0x23411740318196 0xc414d818106c6 0x5414e81011746 0x1543208111000a) (w 0x13b40b780230082 0x4c017815501fe 0x7e2000c4e50002 0xa02002c62b1366))))) (q (q (q (q (w 0x1d40024013837a 0x8541068168802b 0x1d6436982310506 0x8e1ea86ab00d6) (w 0x237c48a8e8d0fd5 0xaec0b98158805f 0xae01583808063 0x13dc27c818311d1)) (q (w 0x44c0c081228073 0x3b405440478002 0xba403081a70272 0x13e0c080010462) (w 0x16409e802109cd 0x47c5fb87cc8043 0x14602a80410176 0x14e12b867300f1))) (q (q (w 0x40498d1b0259 0x44064800d00b7 0x2fa029c00100a6 0x1960be8079034e) (w 0x1bc0ad81a70029 0xac029401585d2 0x13e02786e680a7 0x72a034c2ff00d1)) (q (w 0x48c0af8257029e 0x5600a81d680e3 0x1fac3f285790f91 0x1ca03bc5db054e) (w 0x42a03cc1390276 0x3945cf8dc50b2a 0x78c098407b8002 0x226073802c8107)))) (q (q (q (w 0x22e76282330fad 0xaca046ce3500e5 0x2d406e815115d2 0x246000811300e2) (w 0x1e404cc2130c75 0x4a03cc001002e 0x2afc0cb4013867e 0x69c000858f013b)) (q (w 0x50c02d807d014b 0x60409c807c80b7 0x1f4339814c80fb 0x24c09640a98002) (w 0x2ae00880db0127 0x16e000805b0152 0x16a00acabf0029 0x14c026405b8b22))) (q (q (w 0x1da026c00100b6 0x2afc1ea80fb0dba 0x1a625c806880a7 0x1f1a054c0530001) (w 0x2be1b584e9051a 0x13405440b5853a 0x2e658280ae809b 0x2ee55f80770329)) (q (w 0x24e00880dd0125 0x27bc02f867300dd 0x17e4bd809301ca 0xbd2037c07d0099) (w 0x82018c0010062 0x2c43ec40218ce6 0x8203ec8cd0f6a 0x8600080430062)))))) (q (q (q (q (q (w 0x69c096804500e5 0x55c0fd818700ea 0x1aac174829d02b2 0x2afc1ea866106c6) (w 0xadc3e240458002 0x2bc1a482130f46 0x63c0358779056a 0x11403e80af0127)) (q (w 0x13402f806f0042 0x134055800100b6 0x23c02e40218002 0x2440548595157e) (w 0x136010805b0002 0x1340748b9f00f1 0x54000404d8042 0x19cc2734015809a))) (q (q (w 0x4d408680430296 0x54022800100b2 0xbc03e404380b6 0x2e8c55f82110692) (w 0x1e45cf80cb0202 0x1ec0228043008e 0x402d8021002a 0xb0c0e5808c8043)) (q (w 0xa5419a817315ea 0x27c72c80db01a2 0x5402280210022 0x57a008c00100b6) (w 0x1644008800d014a 0x34005800100e2 0x2841ea400b8022 0x2c070812d00ea)))) (q (q (q (w 0x1a62005c0010022 0x264030400d8096 0x409d8139002e 0x4600580550082) (w 0x4ac05b84d90e59 0x19841b082e9053a 0x562c7809d034e 0x5600a80590065)) (q (w 0xa7400dc01b0529 0x49c00a8053015e 0x2c00880010b1e 0x2c141b08000802b) (w 0x2432017c0150043 0x20c079807d1f1a 0x1bfc3ac866106c2 0x163c55f810100d6))) (q (q (w 0x15240008619005e 0x4600a800b0022 0x8440578349031d 0x400a8011157e) (w 0x31f400e8f428023 0x89c0cb80050c66 0x1840a481a703ce 0xe433082e9027a)) (q (w 0x144015801904ae 0x1b7402a80fd157e 0xdc035875907aa 0x2ec00080110016) (w 0x1600083d50dba 0x4dc00b806d06d5 0x1640698033002b 0x2c02a80410062))))) (q (q (q (q (w 0x6600280010022 0x269408f84b90129 0x4643838821002e 0x7602a8041014e) (w 0x1540208f710035 0x7407080b50016 0x1400c80010016 0x6601080058022)) (q (w 0x104000813b0029 0xa6a00ac00b00aa 0x3c0b88059003e 0x1640e5801501c2) (w 0x400880410032 0x1f2008c00b000a 0x2bc14e81310126 0x4405c80150172))) (q (q (w 0x160058001000a 0x30c1b1800d19a9 0x40437f8abf00ae 0x1d641ea86ab0dba) (w 0x1644002400d80d6 0x205405980168023 0x5e02a80410f9a 0x36841d4834f03b1)) (q (w 0x409e812b0292 0x95c00280370082 0xc44339800b00aa 0x142ca80170252) (w 0x44015800b0002 0xb4355804e8023 0x1654047801107aa 0x2c01b80550082)))) (q (q (q (w 0x52008c021000a 0xdc00880158112 0x14a008c0050016 0x2c01b8001002a) (w 0x1ca002c011000a 0xa4082855f0772 0x68c0a982bd0c5e 0x7241b785330bd6)) (q (w 0x462f682268017 0x563eb82a710cd 0x415380130fc1 0x4e56b89cd1332) (w 0xa9c009803d0fb1 0x3a9c5c2816a8027 0x409f80c10b1e 0x5e0028085025e))) (q (q (w 0xdc0be8e1502b9 0xa00cc005010a 0xafc07580e30272 0xe01b82f9017a) (w 0x8a40a3807f00c9 0x4142808b050e 0x85c3d1401b806e 0x7dc06a87d70fc2)) (q (w 0x22c009801a803b 0x219a00dc001003a 0x27044ff801b043a 0x2c05d86d30dae) (w 0xc55f8227070a 0x163c00080371686 0xa8c0fc4003800a 0x38cc2b481a71a8a)))))))) (q (q (q (q (q (w 0xd441d1812f0ad6 0x25c4998a290b5e 0x119436986d9033a 0x245fb82151786) (w 0x163c01e84830092 0xe00180050002 0x141b780110015 0xd040fb80628013)) (q (w 0x36413f80228017 0xa7c01281f701ae 0x2c35580150026 0xc1c283d5096e) (w 0x3ea001c0010b1e 0x3ea008c0050472 0x21d410a80110012 0xe000858f0006))) (q (q (w 0xc000858f0101 0x141b781908007 0xdc000800300a6 0x260008003001a) (w 0xbd2008c3410091 0x4e0028001010e 0x5603586d300ed 0x4e00080030026)) (q (w 0xba43d683f50bc5 0x77c12c85230ad6 0x141b7809b0912 0x6e0008875042a) (w 0x21ac00d806910f5 0x219c43987f310ea 0x400182f50026 0x1400840098012)))) (q (q (q (w 0x3400040118002 0x40a001c0090006 0x69c6a2400983e6 0x5c4369800f1266) (w 0x27bc056896b02ae 0x39416880df0092 0x4fc042812f0002 0x9a006c58f000a)) (q (w 0x2b414a80551e4a 0x40bc80e50246 0x3e0028003010a 0x301a004c51d0011) (w 0x59407784850c1a 0xa5402a81371e4a 0x5e40728123015a 0x4e00280850002))) (q (q (w 0x2b407a81710145 0x156c0b780e10ac6 0x4bc00b800d0032 0x360028163010a) (w 0x640be80670075 0x5e0028085006e 0xba400b800902dd 0x3400782f502ce)) (q (w 0x4002800300b2 0x120c49180068013 0x258460386d300fe 0x55c14e8165062e) (w 0x2b414a89ef042a 0x4072804901be 0x1e002811d010a 0x24cc0fd83410581))))) (q (q (q (w 0xa742ed86d3157e 0x2e14056829502ae 0x163c00c800702de 0x140008085025e) (w 0x15fc0ab86ee800f 0x7941748abf0616 0x2140be8161034e 0x502006c001000a)) (q (w 0x3e00080050ce6 0x1545c28f250159 0x340b7800f0082 0x1400480070026) (w 0x2c1c240038006 0x262ca8002800f 0x432005c5910005 0x401b8113007e))) (q (q (w 0x15640838035019e 0x14276800106de 0x2c0018015001b 0x3ea007c0090002) (w 0x4740078875042a 0x340028001079a 0x2e00580030012 0x2c140008011000d)) (w 0xf3408e80090016 0x50006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  intro h31 h32 h55 h59 h61 h79 h80 h95 h96 h97 h111 h112 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2538128 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3954 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1167,Z2064,Z3091⟩,⟨⟨Z316,Z4054,Z316,Z316⟩,Z1355,(R u112 Z2254 112),Z3488⟩,⟨⟨Z625,Z4157,Z625,Z625⟩,Z1533,(R u98 (R u82 Z2586 82) 98),Z3688⟩,⟨Z970,Z1850,Z2779,Z3862⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3994,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1202 32),Z2109,(R Z3199 u61 61)⟩,⟨⟨(R Z379 u16 16),Z4093,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1397,Z2309,Z3536⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1669 1) 34),(R u119 Z2639 119),Z3753⟩,⟨(R u82 Z1010 82),Z1898,Z2875,Z3886⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4014,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1262,(R u98 Z2158 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,(R (R Z1445 u76 76) u96 96),(R u112 Z2357 112),Z3578⟩,⟨(R u18 (R Z900 u2 2) 18),Z1764,(R Z2694 u120 120),Z3800⟩,⟨Z1058,(R u98 Z1937 98),Z2948,(R (R Z3914 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4033,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1297 18),Z2205,Z3337⟩,⟨⟨(R u79 Z555 79),Z4141,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1496 u95 95) u125 125),Z2488,Z3632⟩,⟨Z935,(R Z1795 u97 97),(R u119 Z2738 119),Z3830⟩,⟨Z1100,(R u119 Z1987 119),Z2989,(R Z3934 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3958 u78 78),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1176 u95 95),Z2077,(R Z3096 u59 59)⟩,⟨⟨(R u79 Z340 79),Z4059,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1367 u31 31) u59 59),(R u112 Z2266 112),Z3495⟩,⟨⟨Z637,Z4161,Z637,Z637⟩,(R (R Z1550 u78 78) u96 96),Z2604,Z3716⟩,⟨(R u18 Z974 18),Z1866,(R Z2800 u120 120),Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1235,(R Z2115 u97 97),Z3222⟩,⟨⟨(R u1 Z421 1),Z4101,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1401 32),(R Z2324 u111 111),Z3542⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1735 98),Z2653,Z3773⟩,⟨Z1025,(R Z1903 u97 97),(R Z2883 u55 55),(R Z3899 u72 72)⟩⟩,⟨⟨⟨Z194,Z4018,Z194,Z194⟩,Z1268,Z2175,Z3317⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R Z4120 u120 120),(R (R (R Z511 u66 66) u76 76) u78 78),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,Z1453,(R u112 Z2367 112),Z3593⟩,⟨(R u82 Z906 82),Z1770,Z2700,Z3806⟩,⟨Z1070,(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125),(R (R Z3918 u76 76) u78 78)⟩⟩,⟨⟨⟨Z244,Z4039,Z244,Z244⟩,(R u18 Z1308 18),(R (R Z2221 u111 111) u123 123),Z3382⟩,⟨⟨(R Z562 u76 76),(R Z4145 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1500,Z2513,Z3641⟩,⟨Z940,(R u34 Z1801 34),(R Z2751 u125 125),Z3837⟩,⟨(R u82 Z1113 82),(R u119 Z2003 119),Z2994,(R Z3938 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3982,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1189,Z2091,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u79 Z346 79),Z4063,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1381,Z2281,Z3505⟩,⟨⟨(R u79 Z658 79),Z4165,(R u79 Z658 79),(R u79 Z658 79)⟩,(R u32 (R Z1628 u31 31) 32),(R (R Z2619 u55 55) u59 59),Z3722⟩,⟨(R u18 Z986 18),Z1874,(R u127 (R u119 Z2846 119) 127),Z3877⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1242,(R u34 Z2131 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4107,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1407 32),Z2329,Z3559⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1740 98),Z2664,Z3787⟩,⟨Z1038,(R u34 Z1910 34),Z2921,(R Z3904 u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4024,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1277,Z2188,Z3323⟩,⟨⟨Z520,Z4125,Z520,Z520⟩,(R (R Z1470 u31 31) u61 61),(R u63 Z2396 63),Z3613⟩,⟨(R u82 Z912 82),Z1780,(R (R Z2721 u55 55) u61 61),Z3813⟩,⟨Z1076,Z1973,Z2968,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4044,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,(R u82 Z1323 82),Z2227,Z3397⟩,⟨⟨Z575,Z4149,Z575,Z575⟩,(R u32 Z1504 32),(R Z2539 u97 97),Z3665⟩,⟨Z951,(R u34 Z1813 34),Z2757,Z3847⟩,⟨Z1129,Z2017,Z3003,(R Z3943 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3986,Z88,Z88⟩,(R u32 Z1196 32),Z2097,Z3177⟩,⟨⟨Z366,Z4083,Z366,Z366⟩,(R (R Z1392 u95 95) u123 123),(R Z2300 u61 61),Z3519⟩,⟨Z664,(R u32 (R Z1632 u16 16) 32),(R u119 Z2626 119),Z3737⟩,⟨(R u82 Z1000 82),Z1886,(R u127 (R u119 Z2852 119) 127),Z3882⟩⟩,⟨⟨⟨Z139,(R Z4010 u120 120),Z139,Z139⟩,Z1254,(R u98 Z2148 98),(R u63 Z3235 63)⟩,⟨⟨(R u65 Z450 65),Z4111,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1424,Z2339,Z3572⟩,⟨(R u82 (R u65 Z862 65) 82),Z1751,Z2673,Z3793⟩,⟨Z1046,(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),(R Z3910 u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4029,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1286,(R Z2195 u59 59),Z3328⟩,⟨⟨Z532,(R Z4129 u120 120),Z532,Z532⟩,Z1479,(R u112 (R u80 Z2474 80) 112),Z3617⟩,⟨Z922,Z1790,(R u119 Z2727 119),Z3826⟩,⟨(R u18 Z1087 18),(R Z1982 u55 55),Z2977,(R Z3929 u76 76)⟩⟩,⟨⟨⟨Z304,Z4048,Z304,Z304⟩,(R u82 Z1332 82),Z2239,Z3439⟩,⟨⟨(R Z590 u16 16),Z4153,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u32 Z1513 32),(R u34 (R u18 Z2560 18) 34),Z3682⟩,⟨Z963,(R u98 Z1836 98),Z2768,Z3858⟩,⟨(R (R Z1153 u31 31) u55 55),Z2030,Z3017,(R Z3949 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3955 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u119 Z1168 119),Z2065,(R Z3092 u59 59)⟩,⟨⟨Z319,Z4055,Z319,Z319⟩,(R (R Z1363 u31 31) u59 59),(R u112 Z2255 112),Z3489⟩,⟨⟨Z626,(R Z4158 u120 120),Z626,Z626⟩,Z1535,(R u98 (R u82 Z2587 82) 98),Z3697⟩,⟨(R u18 Z971 18),Z1852,Z2787,Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3995,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1232 u72 72) u96 96) u120 120),(R Z2111 u97 97),(R Z3200 u61 61)⟩,⟨⟨Z406,(R Z4095 u120 120),Z406,Z406⟩,Z1398,Z2311,Z3538⟩,⟨(R Z695 u16 16),(R u34 Z1714 34),(R Z2644 u123 123),Z3756⟩,⟨(R u82 Z1011 82),(R Z1899 u97 97),Z2878,(R (R Z3895 u72 72) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4015,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,Z1264,(R u98 Z2160 98),(R u63 Z3269 63)⟩,⟨⟨Z471,Z4117,Z471,Z471⟩,(R (R Z1446 u76 76) u96 96),(R u112 Z2358 112),Z3579⟩,⟨(R u82 Z901 82),Z1765,(R Z2695 u120 120),Z3801⟩,⟨Z1063,(R u98 Z1942 98),Z2958,(R Z3915 u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4034,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1299 18),Z2211,Z3339⟩,⟨⟨(R u79 Z556 79),Z4142,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1497 u95 95) u125 125),Z2499,Z3633⟩,⟨Z936,(R Z1796 u97 97),(R u119 Z2739 119),Z3832⟩,⟨(R u82 Z1103 82),(R u119 Z1990 119),Z2990,(R Z3935 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3959 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1182,Z2080,Z3112⟩,⟨⟨(R u79 Z341 79),Z4060,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1369,(R Z2273 u76 76),Z3496⟩,⟨⟨Z638,(R Z4162 u120 120),Z638,Z638⟩,(R (R Z1552 u78 78) u96 96),Z2610,Z3718⟩,⟨(R u18 Z981 18),Z1867,(R Z2801 u120 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1236,(R Z2116 u97 97),Z3223⟩,⟨⟨(R u1 Z423 1),Z4103,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1403,(R (R Z2325 u111 111) u125 125),Z3543⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1736 98),Z2654,Z3774⟩,⟨Z1027,(R Z1904 u97 97),(R Z2884 u55 55),(R Z3900 u72 72)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4020,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1271,Z2177,Z3318⟩,⟨⟨Z512,Z4121,Z512,Z512⟩,Z1455,(R u112 Z2369 112),Z3594⟩,⟨(R u82 Z907 82),Z1777,Z2707,Z3808⟩,⟨Z1072,Z1955,(R (R Z2964 u123 123) u125 125),(R Z3920 u76 76)⟩⟩,⟨⟨⟨Z249,Z4040,Z249,Z249⟩,Z1311,(R (R Z2222 u111 111) u123 123),Z3388⟩,⟨⟨Z568,(R Z4146 u120 120),Z568,Z568⟩,(R u32 Z1501 32),Z2525,Z3642⟩,⟨Z941,(R u34 Z1802 34),Z2753,Z3839⟩,⟨(R u82 Z1115 82),(R Z2006 u111 111),Z2995,(R Z3939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3983,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1190 32),Z2093,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z349 u72 72),Z4064,(R Z349 u72 72),(R Z349 u72 72)⟩,(R (R Z1389 u95 95) u123 123),Z2291,Z3510⟩,⟨⟨(R u79 Z659 79),Z4166,(R u79 Z659 79),(R u79 Z659 79)⟩,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R (R Z2620 u55 55) u59 59),Z3724⟩,⟨Z995,Z1877,(R u127 (R u119 Z2847 119) 127),Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1247,(R u34 Z2134 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4108,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1411 32),Z2335,Z3560⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),Z2665,Z3789⟩,⟨Z1039,(R u34 Z1911 34),Z2932,(R Z3906 u72 72)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4026,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1280,(R Z2191 u59 59),Z3324⟩,⟨⟨Z521,Z4126,Z521,Z521⟩,(R (R Z1471 u31 31) u61 61),(R u63 Z2399 63),Z3614⟩,⟨(R u82 Z914 82),Z1781,(R (R Z2722 u55 55) u61 61),Z3816⟩,⟨(R u18 Z1077 18),Z1976,Z2969,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4045,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R u82 Z1325 82),Z2231,Z3399⟩,⟨⟨Z585,Z4150,Z585,Z585⟩,Z1507,Z2541,Z3668⟩,⟨Z952,(R u98 Z1826 98),Z2762,Z3848⟩,⟨Z1130,Z2018,Z3004,(R Z3944 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3989,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1197 32),Z2102,Z3194⟩,⟨⟨(R Z374 u16 16),Z4087,(R Z374 u16 16),(R Z374 u16 16)⟩,(R (R Z1393 u95 95) u123 123),(R Z2301 u61 61),Z3521⟩,⟨(R Z669 u78 78),(R u34 (R u1 Z1663 1) 34),(R u119 Z2632 119),Z3738⟩,⟨(R u82 Z1007 82),Z1887,(R (R u119 Z2855 119) u120 120),Z3883⟩⟩,⟨⟨⟨Z146,Z4011,Z146,Z146⟩,Z1256,(R u98 Z2151 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z452 65),Z4112,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1429,Z2348,Z3574⟩,⟨(R u82 (R u65 Z864 65) 82),Z1752,Z2681,Z3794⟩,⟨Z1048,(R u34 Z1924 34),(R (R Z2938 u59 59) u61 61),(R Z3911 u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4030 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1290 18),(R Z2196 u59 59),Z3331⟩,⟨⟨(R u79 Z550 79),Z4130,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1481,(R u112 (R u80 Z2476 80) 112),Z3618⟩,⟨Z924,Z1792,(R u119 Z2729 119),Z3827⟩,⟨(R u18 Z1089 18),(R Z1983 u55 55),Z2978,(R Z3930 u76 76)⟩⟩,⟨⟨⟨Z306,Z4049,Z306,Z306⟩,Z1341,Z2243,Z3451⟩,⟨⟨(R Z591 u16 16),(R Z4154 u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u32 Z1514 32),(R u34 (R u18 Z2561 18) 34),Z3683⟩,⟨Z964,(R u98 Z1837 98),Z2769,Z3859⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2039 112),Z3071,(R Z3950 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3956 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u119 Z1171 119),Z2070,(R Z3093 u59 59)⟩,⟨⟨(R Z321 u15 15),Z4057,(R Z321 u15 15),(R Z321 u15 15)⟩,(R (R Z1364 u31 31) u59 59),Z2257,Z3491⟩,⟨⟨Z627,Z4159,Z627,Z627⟩,(R (R Z1547 u78 78) u96 96),Z2594,Z3706⟩,⟨(R u18 Z972 18),Z1854,Z2788,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3996,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1233 u72 72) u96 96) u120 120),(R Z2112 u97 97),(R Z3201 u61 61)⟩,⟨⟨(R u1 Z417 1),Z4097,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1399 32),Z2320,Z3539⟩,⟨(R Z697 u16 16),(R u34 Z1719 34),Z2647,Z3763⟩,⟨Z1021,(R Z1900 u97 97),(R Z2880 u55 55),(R (R Z3896 u72 72) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z4016,(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,Z1265,Z2170,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z472,Z4118,Z472,Z472⟩,Z1447,Z2361,Z3589⟩,⟨(R u82 Z902 82),Z1766,(R Z2696 u120 120),Z3803⟩,⟨Z1064,(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125),(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4036,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1303 18),(R (R Z2217 u111 111) u123 123),Z3341⟩,⟨⟨(R u79 Z557 79),Z4143,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1498 u125 125),Z2511,Z3635⟩,⟨Z937,(R Z1798 u97 97),(R u119 Z2742 119),Z3833⟩,⟨(R u82 Z1107 82),Z1997,Z2991,(R (R Z3936 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3960 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1184 32),Z2083,Z3113⟩,⟨⟨(R u79 Z343 79),(R Z4061 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1370,Z2276,Z3498⟩,⟨⟨(R u79 Z656 79),(R Z4163 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u32 Z1617 32),(R (R Z2615 u55 55) u59 59),Z3719⟩,⟨(R u18 Z983 18),Z1868,(R Z2802 u120 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4004,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1239,(R u34 Z2122 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4104,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1404,(R (R Z2326 u111 111) u125 125),Z3553⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1737 98),Z2656,Z3784⟩,⟨Z1032,Z1905,Z2912,(R Z3901 u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4022,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1273,Z2181,Z3319⟩,⟨⟨Z515,Z4122,Z515,Z515⟩,Z1464,(R Z2380 u78 78),Z3595⟩,⟨(R u82 Z909 82),Z1778,Z2710,Z3809⟩,⟨Z1074,Z1958,Z2965,(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z261,Z4042,Z261,Z261⟩,(R u82 Z1316 82),Z2223,Z3392⟩,⟨⟨Z573,Z4147,Z573,Z573⟩,(R u32 Z1502 32),(R Z2537 u97 97),Z3644⟩,⟨Z948,(R u34 Z1810 34),Z2755,Z3840⟩,⟨(R u82 Z1120 82),Z2011,Z2997,(R Z3941 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1191 32),Z2094,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z354,Z4079,Z354,Z354⟩,(R (R Z1390 u95 95) u123 123),(R Z2297 u61 61),Z3512⟩,⟨⟨(R u79 Z660 79),Z4167,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u119 Z2621 119),Z3733⟩,⟨(R u82 Z998 82),Z1880,(R u127 (R u119 Z2849 119) 127),Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1248,Z2140,(R Z3228 u125 125)⟩,⟨⟨(R u65 Z447 65),Z4109,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1412 32),Z2336,Z3564⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2670,Z3791⟩,⟨Z1043,(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),(R Z3907 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4027,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1282,(R Z2193 u59 59),Z3325⟩,⟨⟨Z522,Z4127,Z522,Z522⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2404 u15 15) u48 48),Z3615⟩,⟨(R u82 (R Z916 u66 66) 82),Z1782,(R (R Z2724 u55 55) u61 61),Z3817⟩,⟨(R u18 Z1081 18),(R Z1979 u55 55),Z2971,(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z300,(R Z4046 u120 120),Z300,Z300⟩,(R u82 Z1329 82),Z2232,Z3434⟩,⟨⟨(R Z586 u16 16),Z4151,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1510,(R u34 (R u18 Z2551 18) 34),Z3670⟩,⟨Z960,(R u98 Z1827 98),Z2763,Z3849⟩,⟨Z1141,Z2021,Z3015,(R Z3945 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3991,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1199 32),Z2103,Z3195⟩,⟨⟨(R Z377 u16 16),Z4088,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1394,(R Z2302 u61 61),Z3524⟩,⟨Z678,(R u34 (R u1 Z1666 1) 34),(R u119 Z2633 119),Z3739⟩,⟨(R u82 Z1008 82),Z1892,Z2871,Z3884⟩⟩,⟨⟨⟨Z158,Z4012,Z158,Z158⟩,Z1259,(R u98 Z2154 98),(R u63 Z3265 63)⟩,⟨⟨Z455,Z4113,Z455,Z455⟩,(R (R Z1441 u76 76) u96 96),Z2349,Z3575⟩,⟨(R u82 (R u65 Z866 65) 82),Z1754,Z2682,Z3795⟩,⟨Z1051,(R u98 Z1932 98),Z2946,(R Z3912 u72 72)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4031,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1293 18),Z2198,Z3333⟩,⟨⟨(R u79 Z551 79),Z4131,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1490,(R u112 (R u80 Z2479 80) 112),Z3619⟩,⟨Z926,(R Z1793 u97 97),(R u119 Z2730 119),Z3828⟩,⟨(R u18 Z1094 18),(R Z1984 u55 55),Z2981,(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z307,Z4051,Z307,Z307⟩,Z1343,(R u112 Z2250 112),Z3452⟩,⟨⟨Z618,Z4155,Z618,Z618⟩,(R u32 Z1515 32),(R u98 (R u82 Z2577 82) 98),Z3684⟩,⟨Z966,(R u98 Z1838 98),Z2776,Z3860⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 Z2042 112),Z3085,(R Z3951 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3957 u78 78) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u119 Z1174 119),Z2076,(R Z3094 u59 59)⟩,⟨⟨(R Z322 u15 15),Z4058,(R Z322 u15 15),(R Z322 u15 15)⟩,(R (R Z1366 u31 31) u59 59),(R u112 Z2261 112),Z3493⟩,⟨⟨Z628,Z4160,Z628,Z628⟩,(R (R Z1549 u78 78) u96 96),Z2598,Z3708⟩,⟨(R u18 Z973 18),Z1860,Z2799,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3997,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1234 u72 72) u96 96) u120 120),(R Z2114 u97 97),Z3220⟩,⟨⟨(R u1 Z420 1),Z4099,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1400 32),(R (R Z2323 u111 111) u125 125),Z3540⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 (R Z1729 u2 2) 34),Z2652,Z3765⟩,⟨Z1023,(R Z1901 u97 97),(R Z2881 u55 55),(R Z3898 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4017,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,Z1267,Z2171,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z475,Z4119,Z475,Z475⟩,Z1452,Z2363,Z3591⟩,⟨(R u82 Z903 82),Z1768,(R Z2699 u120 120),Z3805⟩,⟨Z1069,(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125),(R Z3917 u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4038,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1306 18),(R (R Z2219 u111 111) u123 123),Z3353⟩,⟨⟨Z558,Z4144,Z558,Z558⟩,(R (R Z1499 u95 95) u125 125),Z2512,Z3639⟩,⟨Z938,Z1799,Z2745,Z3835⟩,⟨(R u82 Z1109 82),(R u119 Z2000 119),Z2992,(R Z3937 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1187 32),Z2086,Z3117⟩,⟨⟨(R u79 Z344 79),Z4062,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1375,Z2278,Z3500⟩,⟨⟨(R u79 Z657 79),(R Z4164 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R (R Z2616 u55 55) u59 59),Z3721⟩,⟨(R u18 Z985 18),Z1872,(R u127 (R u119 Z2843 119) 127),Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4005,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1241,(R u34 Z2125 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4106,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1406 32),(R (R Z2328 u111 111) u125 125),Z3555⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),Z2657,Z3786⟩,⟨Z1037,(R u34 Z1906 34),Z2920,(R Z3902 u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4023,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1274,Z2183,Z3321⟩,⟨⟨Z516,Z4123,Z516,Z516⟩,(R (R Z1469 u31 31) u61 61),(R u63 Z2394 63),Z3596⟩,⟨(R u82 Z910 82),Z1779,Z2719,Z3810⟩,⟨Z1075,Z1971,Z2966,(R Z3922 u76 76)⟩⟩,⟨⟨⟨Z262,Z4043,Z262,Z262⟩,(R u82 Z1319 82),Z2226,Z3395⟩,⟨⟨Z574,Z4148,Z574,Z574⟩,(R u32 Z1503 32),(R Z2538 u97 97),Z3651⟩,⟨Z949,(R u34 Z1811 34),Z2756,Z3841⟩,⟨Z1126,Z2014,Z2998,(R Z3942 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3985,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1192,Z2096,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z357,Z4081,Z357,Z357⟩,(R Z1391 u123 123),(R Z2299 u61 61),Z3517⟩,⟨Z663,(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2623,Z3735⟩,⟨(R u82 Z999 82),Z1882,(R u127 (R u119 Z2850 119) 127),Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4009 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1251,(R u98 Z2145 98),(R Z3229 u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4110 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1413 32),Z2338,Z3566⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,Z2671,Z3792⟩,⟨Z1044,(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),(R Z3908 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4028,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1285,(R Z2194 u59 59),Z3327⟩,⟨⟨Z528,Z4128,Z528,Z528⟩,Z1478,(R u112 Z2472 112),Z3616⟩,⟨Z917,Z1789,(R (R Z2726 u55 55) u61 61),Z3823⟩,⟨(R u18 Z1083 18),(R Z1981 u55 55),Z2972,(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z303,Z4047,Z303,Z303⟩,(R u82 Z1331 82),Z2233,Z3437⟩,⟨⟨(R Z588 u16 16),Z4152,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u32 Z1512 32),(R u34 (R u18 Z2557 18) 34),Z3680⟩,⟨Z961,(R u98 Z1828 98),Z2767,Z3854⟩,⟨(R (R Z1151 u31 31) u55 55),Z2027,Z3016,(R Z3947 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3993,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1200 32),Z2106,(R Z3198 u61 61)⟩,⟨⟨(R Z378 u16 16),Z4091,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u32 Z1395 32),Z2307,Z3528⟩,⟨(R Z692 u16 16),(R u34 (R u1 Z1668 1) 34),Z2636,Z3741⟩,⟨(R u82 Z1009 82),Z1893,Z2872,Z3885⟩⟩,⟨⟨⟨Z159,Z4013,Z159,Z159⟩,Z1260,(R u98 Z2157 98),(R u63 Z3266 63)⟩,⟨⟨Z460,Z4114,Z460,Z460⟩,(R (R Z1443 u76 76) u96 96),(R u112 Z2356 112),Z3577⟩,⟨(R u18 Z891 18),Z1763,Z2693,Z3799⟩,⟨Z1057,(R u98 Z1936 98),Z2947,(R Z3913 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4032,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1296 18),Z2200,Z3335⟩,⟨⟨Z554,Z4132,Z554,Z554⟩,(R (R Z1495 u95 95) u125 125),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3620⟩,⟨Z934,(R Z1794 u97 97),Z2733,Z3829⟩,⟨(R u18 Z1095 18),Z1985,Z2984,(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z310,Z4053,Z310,Z310⟩,Z1349,Z2252,Z3458⟩,⟨⟨Z624,Z4156,Z624,Z624⟩,(R u32 Z1516 32),(R u98 (R u82 Z2583 82) 98),Z3686⟩,⟨Z967,(R u98 Z1839 98),Z2778,Z3861⟩,⟨(R u119 Z1162 119),(R (R Z2060 u72 72) u120 120),Z3086,(R Z3953 u78 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
