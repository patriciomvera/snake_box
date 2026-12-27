import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2499736 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15906218125) (lf 8855378520966094717072) (lf 3342663)) (node (lf 113809185431687) (lf 12685058227) (lf 6510321741) (lf 123154966773776)) (node (lf 1269787) (lf 139100905906333) (lf 129758144315562) (lf 131957099724906)) (node (lf 56628003266567) (lf 1679437) (lf 3129472) (lf 56628003266567))) (node (node (lf 11208417415) (lf 96768768688270) (lf 7852499029) (lf 3490139)) (node (lf 1812127763) (lf 1396146674501730326) (lf 12987084341976316444704) (lf 100066027552796)) (node (lf 102264984453258) (lf 56630687899719) (lf 139104396091565) (lf 102264984453258)) (node (lf 11879653543) (lf 8707854109071898132620) (lf 3449251) (lf 11879653543))) (node (node (lf 2885902347) (lf 97318524493969) (lf 1540279456911376406) (lf 3309933)) (node (lf 117108257235091) (lf 1531963) (lf 1892455) (lf 128655075131446)) (node (lf 157232310468622) (lf 963883583378350214) (lf 132506990739632) (lf 157232310468622)) (node (lf 10994520702001000833034) (lf 113813011087502) (lf 3227941) (lf 10994520702001000833034))) (node (node (lf 918828891648401546) (lf 3691405331) (lf 123709622509721) (lf 3391869)) (node (lf 5838921751) (lf 846779546229620890) (lf 132506789404873) (lf 131955220676686)) (node (lf 88521223381137) (lf 14027399305) (lf 1892567) (lf 88521223381137)) (node (lf 3288703019) (lf 132505178595533) (lf 3211577) (lf 3288703019)))) (node (node (node (lf 9799024774) (lf 26941189316623) (lf 712787) (lf 3457359)) (node (lf 927820697673220230) (lf 12416622741) (lf 8389369933) (lf 1179664)) (node (lf 237595) (lf 3825606689) (lf 62129722712141) (lf 2064508)) (node (lf 100616656707719) (lf 6241787981) (lf 8657969249) (lf 100616656707719))) (node (node (lf 84122371432583) (lf 3288719405) (lf 14295916693) (lf 3490145)) (node (lf 5570256915) (lf 12282388647) (lf 123709890896033) (lf 123155772080156)) (node (lf 103914386186389) (lf 56630687883271) (lf 1135039063399170220) (lf 103914386186389)) (node (lf 12416589993) (lf 1504246261309063238) (lf 3383707) (lf 12416589993))) (node (node (lf 10403045515) (lf 797232803100295312) (lf 14430036119) (lf 3457393)) (node (lf 954862087250813074) (lf 1414163272303001642) (lf 1612345298024710182) (lf 113262180548666)) (node (lf 2214830105) (lf 5436416071) (lf 7852417075) (lf 2214830105)) (node (lf 96218878664843) (lf 53331750412361) (lf 3162411) (lf 96218878664843))) (node (node (lf 1140973575) (lf 102816485367955) (lf 1008925627905638600) (lf 3408255)) (node (lf 118207768879239) (lf 4094124077) (lf 131957033582760) (lf 128657222615126)) (node (lf 88521156264080) (lf 8560262142083443769480) (lf 2072701) (lf 88521156264080)) (node (lf 3288702989) (lf 114912858284177) (lf 3350935) (lf 3288702989)))) (node (node (node (lf 2617434119) (lf 1360113478899384334) (lf 118211795902611) (lf 3424599)) (node (lf 97317584773257) (lf 9002857885867424759956) (lf 139103322218701) (lf 102264782405656)) (node (lf 3959644171) (lf 1441222253261226016) (lf 13429788191944845393964) (lf 3959644171)) (node (lf 1035923583082487942) (lf 14027432139) (lf 3187075) (lf 1035923583082487942))) (node (node (lf 92919001391241) (lf 62125695688721) (lf 16443482325) (lf 3424615)) (node (lf 12013723795) (lf 3825655849) (lf 123709823778976) (lf 138548935098396)) (node (lf 8117414157133615939732) (lf 118211393167559) (lf 13577380161132188991536) (lf 8117414157133615939732)) (node (lf 15637881001) (lf 114912858300615) (lf 3359007) (lf 15637881001))) (node (node (lf 13624369291) (lf 1080961228892078224) (lf 53332287348809) (lf 3277173)) (node (lf 1677910023) (lf 103916399648939) (lf 128108608413863) (lf 128655343566906)) (node (lf 2214797329) (lf 7047094345) (lf 203416228479026) (lf 2214797329)) (node (lf 102816082649227) (lf 62127843434513) (lf 3506479) (lf 102816082649227))) (node (node (lf 5301723147) (lf 1482805) (lf 6241738779) (lf 3539327)) (node (lf 31337759301653) (lf 8389107757) (lf 1630362445917470794) (lf 128657893703776)) (node (lf 1417385) (lf 5302214667) (lf 14020102025498287898684) (lf 1417385)) (node (lf 12684992683) (lf 132506252353741) (lf 3178821) (lf 12684992683)))) (node (node (node (lf 13355786375) (lf 97318524477583) (lf 7852433491) (lf 3211609)) (node (lf 7674638256168252850316) (lf 31339772698647) (lf 139103053652125) (lf 126454038577176)) (node (lf 102814874558603) (lf 1745101) (lf 132507057873069) (lf 102814874558603)) (node (lf 3825541159) (lf 14832771277) (lf 3293443) (lf 3825541159))) (node (node (lf 1138699) (lf 7583703057) (lf 48934106587159) (lf 3391851)) (node (lf 7748434236364146507923) (lf 11511025036863824265240) (lf 7181492323) (lf 113261912113206)) (node (lf 2214813719) (lf 127008023109831) (lf 132507057856689) (lf 2214813719)) (node (lf 58827831877675) (lf 114363102478534) (lf 3490079) (lf 58827831877675))) (node (node (lf 112709673787531) (lf 3959857203) (lf 12691760790363645214744) (lf 3449251)) (node (lf 3691175955) (lf 846779546229620890) (lf 62129454243913) (lf 117661569302606)) (node (lf 6509830161) (lf 15638012103) (lf 139104664330421) (lf 6509830161)) (node (lf 837765199746654346) (lf 62128917192721) (lf 3309875) (lf 837765199746654346))) (node (node (lf 81605370723237347941498886) (lf 3825639445) (lf 190221686226970) (lf 100065222246416)) (node (lf 7969714099905612644488) (lf 103916399599773) (lf 130307900137643) (lf 128658296356966)) (node (lf 1368103) (lf 129206509478091) (lf 139104597409980) (lf 1368103)) (node (lf 11879686285) (lf 123709085524113) (lf 3342661) (lf 11879686285))))) (node (node (node (node (lf 1138823) (lf 1433647) (lf 1728595) (lf 3162443)) (node (lf 113811198713999) (lf 12148170901) (lf 8389402717) (lf 126453501706256)) (node (lf 1946378259) (lf 1135011022027194524) (lf 129207784521898) (lf 1917034)) (node (lf 100617059377319) (lf 5436448843) (lf 8658067569) (lf 100617059377319))) (node (node (lf 13355901063) (lf 96768768655502) (lf 14564368595) (lf 3539291)) (node (lf 3422740499) (lf 1396146124410372118) (lf 12987084341976316379168) (lf 102265050841116)) (node (lf 85837127663781805736280084) (lf 56630687948871) (lf 1135039063399416012) (lf 85837127663781805736280084)) (node (lf 12416524455) (lf 1695823) (lf 3482023) (lf 12416524455))) (node (node (lf 5033385995) (lf 132503030849705) (lf 1540278906820018198) (lf 3342701)) (node (lf 99516339626131) (lf 33539064487979) (lf 56631493189671) (lf 131953610063926)) (node (lf 157232310435854) (lf 1035941177416278150) (lf 132506990543024) (lf 157232310435854)) (node (lf 10994736874783114616842) (lf 1712209) (lf 3260709) (lf 10994736874783114616842))) (node (node (lf 918828892453707914) (lf 3959840787) (lf 119311441666201) (lf 3416479)) (node (lf 100615582834835) (lf 102816283967642) (lf 132506789404841) (lf 1687630)) (node (lf 123705863938201) (lf 15638143177) (lf 1892535) (lf 123705863938201)) (node (lf 4094009387) (lf 114912858316945) (lf 3391803) (lf 4094009387)))) (node (node (node (lf 1105927) (lf 25841409253391) (lf 5839151123) (lf 3490127)) (node (lf 1187857) (lf 16443187381) (lf 8389369885) (lf 138548129792016)) (node (lf 3959660571) (lf 1441184869865881632) (lf 62129722712109) (lf 3959660571)) (node (lf 100617059360903) (lf 7315529805) (lf 1056881) (lf 100617059360903))) (node (node (lf 110510650499207) (lf 3288719401) (lf 14832836821) (lf 3514795)) (node (lf 10403094675) (lf 828762948696850582) (lf 123709622460577) (lf 126454307012636)) (node (lf 121506572181645) (lf 12027664488512367419398) (lf 1974385) (lf 121506572181645)) (node (lf 11879653513) (lf 1504246261309063182) (lf 3244303) (lf 11879653513))) (node (node (lf 11476787339) (lf 1080961229026328744) (lf 972895731106496662) (lf 3482023)) (node (lf 954862087519248530) (lf 1414163272303001626) (lf 128108608643239) (lf 117660227125306)) (node (lf 2214830097) (lf 5973286983) (lf 203417436569682) (lf 2214830097)) (node (lf 129204361732267) (lf 44535523123217) (lf 3244331) (lf 129204361732267))) (node (node (lf 3154255887) (lf 102816619585683) (lf 977398781112287384) (lf 3441023)) (node (lf 118209782145171) (lf 4094124061) (lf 128108541313192) (lf 131955757547606)) (node (lf 123156108116112) (lf 1663051) (lf 68727329366109) (lf 123156108116112)) (node (lf 7315267629) (lf 132506252353743) (lf 3375425) (lf 7315267629)))) (node (node (node (lf 4764917767) (lf 1360112928808026126) (lf 14228807826) (lf 3473751)) (node (lf 6493974569610265067656) (lf 1499191) (lf 123709890863261) (lf 113259898847256)) (node (lf 221195) (lf 178126521466952) (lf 13429788193594314162220) (lf 221195)) (node (lf 1035927981128999046) (lf 14832738507) (lf 3195139) (lf 1035927981128999046))) (node (node (lf 110511187435657) (lf 7583703085) (lf 14832803989) (lf 3457383)) (node (lf 12013756563) (lf 3825655833) (lf 123709555343520) (lf 131953073193006)) (node (lf 8117414157133615939724) (lf 127007486189767) (lf 13577380161132188794928) (lf 8117414157133615939724)) (node (lf 8560118009301034123400) (lf 114912858300559) (lf 3408159) (lf 8560118009301034123400))) (node (node (lf 13624500363) (lf 1466419) (lf 53332287348761) (lf 3309941)) (node (lf 3691192343) (lf 103916399648923) (lf 15504007335) (lf 131953878499386)) (node (lf 270361) (lf 7047159881) (lf 2007157) (lf 270361)) (node (lf 129205167055019) (lf 62128917192781) (lf 3522863) (lf 129205167055019))) (node (node (lf 3154239495) (lf 3825639475) (lf 5570650139) (lf 83572547584016)) (node (lf 48932092846103) (lf 8389107741) (lf 1630362445917470762) (lf 131956428636256)) (node (lf 1482921) (lf 58829174300683) (lf 139104664527069) (lf 1482921)) (node (lf 11611234445) (lf 123709085556881) (lf 3195205) (lf 11611234445)))) (node (node (node (lf 10134610055) (lf 96218744414351) (lf 6241853525) (lf 3359067)) (node (lf 7674638256168252850312) (lf 30239992635415) (lf 1008927826794610844) (lf 131951596797976)) (node (lf 85772310036618) (lf 14228750536) (lf 139104127639757) (lf 85772310036618)) (node (lf 3825606697) (lf 15906513101) (lf 3326211) (lf 3825606697))) (node (node (lf 1812062219) (lf 91882494582086001678942224) (lf 47834326425623) (lf 3457387)) (node (lf 1220629) (lf 101717107974297) (lf 194620672491619) (lf 117659958689846)) (node (lf 2214780943) (lf 118211393151111) (lf 132507057660081) (lf 2214780943)) (node (lf 58827831894059) (lf 936862535504150670) (lf 3522847) (lf 58827831894059))) (node (node (lf 95118293082253) (lf 3557187603) (lf 123709622509781) (lf 3187075)) (node (lf 5838659603) (lf 103366643826858) (lf 62129454243881) (lf 123159127523406)) (node (lf 794657) (lf 13490512009) (lf 16913440980) (lf 794657)) (node (lf 1053937981860438154) (lf 101553901283135817486237712) (lf 3424567) (lf 1053937981860438154))) (node (node (lf 96216999387275) (lf 7852204085) (lf 190221015138330) (lf 102264245534736)) (node (lf 7969822190145161576596) (lf 139100906021037) (lf 129758144512202) (lf 131956831289446)) (node (lf 30239724216359) (lf 129206509461643) (lf 139104597278908) (lf 30239724216359)) (node (lf 15906250925) (lf 132505178546321) (lf 3162439) (lf 15906250925))))) (node (node (node (node (lf 1204359) (lf 26941189349415) (lf 696403) (lf 3342667)) (node (lf 113811198697611) (lf 16443154611) (lf 6510321693) (lf 128652524994576)) (node (lf 1946378251) (lf 4094107697) (lf 1941613) (lf 1966192)) (node (lf 96218610196615) (lf 6241755211) (lf 8658067553) (lf 96218610196615))) (node (node (lf 13356032135) (lf 96218677297294) (lf 14832804051) (lf 3318163)) (node (lf 5570224147) (lf 12416639155) (lf 12987084341976047943712) (lf 113260167282716)) (node (lf 85837127663781805736280076) (lf 47834057990151) (lf 1080994218401956012) (lf 85837127663781805736280076)) (node (lf 11342766217) (lf 44535523139599) (lf 3514795) (lf 11342766217))) (node (node (lf 11476770955) (lf 132503030849681) (lf 14564384967) (lf 3285391)) (node (lf 99516339658901) (lf 33539064487963) (lf 1612345848116297798) (lf 1490998)) (node (lf 157231907782670) (lf 1035945575462789254) (lf 132506722107568) (lf 157231907782670)) (node (lf 10994736881380184383498) (lf 53331750412365) (lf 3309861) (lf 10994736881380184383498))) (node (node (lf 1171471) (lf 11289668611578937106450) (lf 123709622493337) (lf 3359103)) (node (lf 118207768879251) (lf 1548349) (lf 132506789159081) (lf 138552290541646)) (node (lf 123705863938193) (lf 14564270217) (lf 1761463) (lf 123705863938193)) (node (lf 7315234859) (lf 123709085573321) (lf 3506491) (lf 7315234859)))) (node (node (node (lf 1543626759) (lf 1360113478899417126) (lf 5839151123) (lf 3244369)) (node (lf 97317584773263) (lf 16443220149) (lf 139103322218709) (lf 85772107743256)) (node (lf 3959644179) (lf 1441222253529727008) (lf 68727060930637) (lf 3959644179)) (node (lf 127005875364007) (lf 5436448781) (lf 1056865) (lf 127005875364007))) (node (node (lf 92919001325703) (lf 3288719377) (lf 16443449557) (lf 3309923)) (node (lf 12013707411) (lf 1515577) (lf 123709823844560) (lf 131951865233436)) (node (lf 6936696433977169445004) (lf 12027736546106405347334) (lf 62129722695729) (lf 6936696433977169445004)) (node (lf 15637815465) (lf 1504246261309030414) (lf 3490077) (lf 15637815465))) (node (node (lf 13624270987) (lf 1080961229026328720) (lf 1777753) (lf 3391859)) (node (lf 1237015) (lf 1414163272302936090) (lf 15638257863) (lf 123157785346106)) (node (lf 270365) (lf 7047028807) (lf 203417436569650) (lf 270365)) (node (lf 102815948431499) (lf 62128917192783) (lf 3309867) (lf 102815948431499))) (node (node (lf 5301739535) (lf 100067639189650) (lf 6241804363) (lf 3473791)) (node (lf 963870385950048390) (lf 8389107771) (lf 131957033337000) (lf 1753174)) (node (lf 368681) (lf 5302231115) (lf 14020102025498824900668) (lf 368681)) (node (lf 7315365933) (lf 123709085573265) (lf 3522881) (lf 7315365933)))) (node (node (node (lf 9597689991) (lf 97318524510375) (lf 1744981) (lf 3490135)) (node (lf 7674566190327676371080) (lf 31339772796967) (lf 139103322218653) (lf 117657945423896)) (node (lf 483355) (lf 1679561) (lf 139104396091627) (lf 483355)) (node (lf 1384489) (lf 15906480331) (lf 3227907) (lf 1384489))) (node (node (lf 900812294115631238) (lf 3288670225) (lf 16443416725) (lf 3309929)) (node (lf 14161240211) (lf 3825639449) (lf 1013430876934635680) (lf 1425454)) (node (lf 8117414155484147122316) (lf 113812943986823) (lf 13577380161131920359472) (lf 8117414155484147122316)) (node (lf 1400875) (lf 114912858267791) (lf 3440927) (lf 1400875))) (node (node (lf 7453250302387237781643) (lf 32439284441139) (lf 53332287332377) (lf 3342709)) (node (lf 5838675991) (lf 103916399583387) (lf 1044962122311188646) (lf 1523770)) (node (lf 6509830169) (lf 14027399367) (lf 8389566549) (lf 6509830169)) (node (lf 129204361715851) (lf 62128917192777) (lf 3211569) (lf 129204361715851))) (node (node (lf 5301723143) (lf 7852171315) (lf 190221686292554) (lf 85771570872336)) (node (lf 119309428072601) (lf 103916399665309) (lf 1630362445917274154) (lf 1835104)) (node (lf 1482925) (lf 7181262859) (lf 139104127525053) (lf 1482925)) (node (lf 15906218155) (lf 132505178579089) (lf 3227973) (lf 15906218155)))) (node (node (node (lf 11208351879) (lf 792729753094504590) (lf 7852466261) (lf 3391835)) (node (lf 7674638256168252833928) (lf 1396146674501828646) (lf 53332555800657) (lf 1245208)) (node (lf 102265051635858) (lf 1630279) (lf 139104127639725) (lf 102265051635858)) (node (lf 7046832169) (lf 15906611405) (lf 3350935) (lf 7046832169))) (node (node (lf 2885804043) (lf 97318524526737) (lf 1540279456911474758) (lf 3178861)) (node (lf 86321931657363) (lf 101717107875993) (lf 1884387) (lf 123157516910646)) (node (lf 1812127759) (lf 127007486173319) (lf 132506789224625) (lf 1812127759)) (node (lf 58827026554891) (lf 114363102478478) (lf 3178789) (lf 58827026554891))) (node (node (lf 112710479126669) (lf 32439284424723) (lf 119311441764505) (lf 3219847)) (node (lf 3691175943) (lf 103366643826842) (lf 1621353597059530792) (lf 126457662455886)) (node (lf 6509830173) (lf 14564335817) (lf 16913440948) (lf 6509830173)) (node (lf 1053944578930204810) (lf 101553901350691461164236816) (lf 3506487) (lf 1053944578930204810))) (node (node (lf 113809185431691) (lf 7852236853) (lf 1810525) (lf 113259361976336)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 129758144512170) (lf 1884262)) (node (lf 56628003282983) (lf 113263389532298) (lf 139104060407996) (lf 56628003282983)) (node (lf 12684992653) (lf 132506252353681) (lf 3211591) (lf 12684992653))))) (node (node (node (node (lf 1204363) (lf 26941189349391) (lf 5704933395) (lf 3440975)) (node (lf 113811198697607) (lf 12685090997) (lf 8389369941) (lf 131951059927056)) (node (lf 3959660571) (lf 4094107681) (lf 68727060930667) (lf 138554572243056)) (node (lf 127005338443943) (lf 7315497035) (lf 1056893) (lf 127005338443943))) (node (node (lf 7305658333200028598407) (lf 1450033) (lf 16443416787) (lf 3375457)) (node (lf 3422773267) (lf 12416639143) (lf 123709890961617) (lf 117658213859356)) (node (lf 121506840682651) (lf 56630151012359) (lf 1135037413930401964) (lf 121506840682651)) (node (lf 15637749927) (lf 43435743043599) (lf 3547567) (lf 15637749927))) (node (node (lf 13624254603) (lf 132503030800529) (lf 14430134471) (lf 3375473)) (node (lf 117108525703317) (lf 11584825526706189451290) (lf 1612345848116297766) (lf 138550679928886)) (node (lf 1318945) (lf 1646665) (lf 1085497268139327664) (lf 1318945)) (node (lf 102816082665643) (lf 44535523155985) (lf 3326245) (lf 102816082665643))) (node (node (lf 1140973579) (lf 102816619602099) (lf 123709622395033) (lf 3383707)) (node (lf 100615582834823) (lf 4094124085) (lf 131957033582792) (lf 123159664394326)) (node (lf 123705863905425) (lf 15638012041) (lf 15436791990) (lf 123705863905425)) (node (lf 4094042157) (lf 132505178595529) (lf 3522875) (lf 4094042157)))) (node (node (node (lf 4764852231) (lf 1360113478899417102) (lf 679955) (lf 3408215)) (node (lf 114908697043081) (lf 16443154581) (lf 123709890928797) (lf 100065759117336)) (node (lf 221203) (lf 1441222253529661472) (lf 68727060930605) (lf 221203)) (node (lf 127005338427527) (lf 7315628109) (lf 3162371) (lf 127005338427527))) (node (node (lf 110511187370119) (lf 7583703087) (lf 14564368533) (lf 3342691)) (node (lf 10403111059) (lf 3825655861) (lf 123709823844512) (lf 1277980)) (node (lf 8117288054694580748428) (lf 12027736550504451858438) (lf 13577380161132188991568) (lf 8117288054694580748428)) (node (lf 12416524425) (lf 1504245711217672206) (lf 3522845) (lf 12416524425))) (node (node (lf 11476885643) (lf 1080961229026295952) (lf 53332287348821) (lf 3424627)) (node (lf 1677910035) (lf 1414162721943142426) (lf 15638257831) (lf 126456320278586)) (node (lf 6509830173) (lf 5973352521) (lf 203417436438578) (lf 6509830173)) (node (lf 129205167038635) (lf 53331750412305) (lf 3457327) (lf 129205167038635))) (node (node (lf 3154239499) (lf 102266662445202) (lf 6241804315) (lf 3506559)) (node (lf 1253401) (lf 8389107765) (lf 1925227) (lf 126458870415456)) (node (lf 160532187676712) (lf 7181295691) (lf 14020102025498824769596) (lf 160532187676712)) (node (lf 11879686315) (lf 132505178595473) (lf 3547567) (lf 11879686315)))) (node (node (node (lf 11208302727) (lf 97318524510351) (lf 5973385299) (lf 3539287)) (node (lf 7674638247921714299016) (lf 31339772796951) (lf 139103053717661) (lf 123155503644696)) (node (lf 102814874558611) (lf 1745097) (lf 132507057873101) (lf 102814874558611)) (node (lf 3288670247) (lf 13758980237) (lf 3260675) (lf 3288670247))) (node (node (lf 900812294652502150) (lf 7583703081) (lf 1761367) (lf 3342697)) (node (lf 14161436819) (lf 3825541145) (lf 1859683) (lf 102266795671606)) (node (lf 8117414157133615890572) (lf 118210990497927) (lf 132507057856721) (lf 8117414157133615890572)) (node (lf 58827026571307) (lf 113813078204559) (lf 3473695) (lf 58827026571307))) (node (node (lf 86321394720907) (lf 3691421747) (lf 53332287234073) (lf 3252619)) (node (lf 47832447000599) (lf 102816351084699) (lf 1908841) (lf 138550948364346)) (node (lf 270353) (lf 14564270279) (lf 1675407238955171892) (lf 270353)) (node (lf 129205167022219) (lf 53331750363153) (lf 3277107) (lf 129205167022219))) (node (node (lf 5301985295) (lf 4094107701) (lf 190221686292506) (lf 95667175669776)) (node (lf 6789122479188201341064) (lf 139100906021045) (lf 1630361895557480490) (lf 138553498501216)) (node (lf 12081004712) (lf 12175328513094859710474) (lf 139104597410012) (lf 12081004712)) (node (lf 12685025453) (lf 132506252353737) (lf 3293509) (lf 12685025453)))) (node (node (node (lf 13355835527) (lf 96768768688294) (lf 5973385237) (lf 3440987)) (node (lf 1204243) (lf 1396146674501828630) (lf 53332555800609) (lf 138548666662936)) (node (lf 102265051635850) (lf 47834058006599) (lf 139104396091597) (lf 102265051635850)) (node (lf 7046897705) (lf 15906480269) (lf 3416479) (lf 7046897705))) (node (node (lf 5033287691) (lf 132503030849709) (lf 1540279456911474710) (lf 3244397)) (node (lf 99516071190675) (lf 101717040857256) (lf 1917155) (lf 126456051843126)) (node (lf 157232310468630) (lf 1035945575865450695) (lf 132506990739664) (lf 157232310468630)) (node (lf 58827831861259) (lf 114363102445710) (lf 3195173) (lf 58827831861259))) (node (node (lf 774704907479523466) (lf 3959873587) (lf 123709622509769) (lf 3375485)) (node (lf 5838659591) (lf 103366643761306) (lf 1621357445551554600) (lf 128656685744206)) (node (lf 2214797329) (lf 15638077641) (lf 16443408564) (lf 2214797329)) (node (lf 1417261) (lf 123709085573325) (lf 3522871) (lf 1417261))) (node (node (lf 96216999387271) (lf 12416622771) (lf 6510321749) (lf 117657408552976)) (node (lf 7969822190145161576584) (lf 139100905971869) (lf 1062978719843958954) (lf 138553901154406)) (node (lf 56628540203047) (lf 128656552321162) (lf 1139544861982818492) (lf 56628540203047)) (node (lf 15906349229) (lf 8855446076609906966728) (lf 3293511) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19de11c822f0ced 0xc6a385c3cd0751 0xd541de470d86ba 0x199c2d8470f8782) (w 0x17aa388c5eb0b63 0x1c4418747138cce 0x1c5608a813e8e23 0x17b238bc6d502b6)) (q (w 0x40416e45ed8b4e 0x1c6e08a86cc8e33 0x160238ec4630635 0x199238fc5a90cca) (w 0x1604390c6270cce 0x18ca392c4a50e47 0x1c9e26486338b46 0x1ca61df83910e19))) (q (q (w 0x199e33286670c8d 0x1cae1f183e90635 0x892396c5a70b75 0x5fc106472f83a6) (w 0x1cce11783108e63 0x19c239ac66f0b01 0x16ee2dd85810b4e 0x56c39bc1150281)) (q (w 0x1ca639483c08e73 0x1cee0ad81570d01 0x1cf6110804d0a01 0x14fa38cc2e50e31) (w 0x145427d473f8a2a 0x1d0e1f584b28e83 0x3da3a2c2fd05b9 0x18ac3144747857a)))) (q (q (q (w 0x182632586088c53 0x182a3a4c3f70965 0x17462e8860b8c56 0x178a2d0c5a10bb5) (w 0x16742fc45db8cc6 0xc6a2f1c5c70626 0x1244246874b87ca 0xee23a6c4af0966)) (q (w 0x19ac2c0474f8672 0x12441ef84b08cd7 0x1d3423384650636 0x1244246831a8ea3) (w 0x117622e871c8ea7 0x47238ec5a30b9d 0xc6a08ec11f000e 0x16942ee411f87be))) (q (q (w 0x184632c86108eab 0x110622087578b6a 0x19b2076c0af01d9 0x173e2c085cf0c96) (w 0x169c2e947598422 0x181e30886068ba7 0x16e2330c6630cc1 0x19742df45a58b4a)) (q (w 0xc4a2dcc16f0bc2 0x16742e345e18be2 0x9e42fc859d82de 0x19342a742798626) (w 0x74c280454f8b3e 0x171e331861c8b3f 0xcc41df475b8c1e 0x1d7e30485b68ebb))))) (q (q (q (q (w 0xc6a3b0c58d0de9 0x1d8e25883b90726 0x8923b2c4410285 0xbac3584767831a) (w 0x1c4c332476985da 0xbcc332c581061e 0xae62dc82b88e27 0x2142dcc1d10441)) (q (w 0x15041af84ea8ed7 0x18ac337476d8a86 0x1dbe2dd81428cdf 0x1dc61ae83630a89) (w 0x1bda2d1c5a30c91 0x1402324c6a90916 0xc423b9c1f103fe 0x19643274775845a))) (q (q (w 0xf041c8837e8c9f 0xcec1df4777877e 0xda60d883688ef3 0x1dee13f828705b9) (w 0x16f43bec65b0b1d 0x6f43bfc16f0002 0x198c3264781836e 0x1e0e0dd82128c9b)) (q (w 0x1bb23c2c3650069 0x1e2637e87878ac2 0x163e2c8858f0001 0xf041de83550689) (w 0x1e2e0f781dc8b23 0x1a723c6c25f053d 0x6ec35a42b38566 0xf9c18d478f8daa)))) (q (q (q (w 0x169e2d385e68f23 0x140a2f3c17f0991 0x140a3c9c04f00a2 0x13f23cac04b009a) (w 0x74c11047978a2a 0x1e6e28a85768f33 0x157a3cec5630979 0x394225479f885a)) (q (w 0x192c31d47a188ba 0x15f414685768c77 0x7c40fb82208c97 0x1e960d082208f47) (w 0xefa31cc6630c71 0x169c16447a787ce 0x1eae270853e8f53 0x180a3d6c4310af9))) (q (q (w 0xfac25646038cb6 0x1acc11686868f5f 0x1ec6101822f0d67 0x15c233bc6770d65) (w 0x196431846b38a0e 0x1966215831a8c63 0x13aa3d9c17504a1 0x1ed629f8543035a)) (q (w 0xc6a3dbc42d0635 0xc6a3dcc45b08be 0x5c412647bb86ae 0x1094209424d849e) (w 0x109631d84f4849f 0x83a08fc3e5023d 0xfac1dc43e58e3a 0x16a432f85708f7b)))))) (q (q (q (q (q (w 0x43be85f08b53 0x9743bf45f18626 0xfdc18d425584aa 0x12cc1cc84ae84bb) (w 0xc5418c846b07ef 0x178e2f1816e8efb 0x1efe258835d095d 0x12923e0c42d0aed)) (q (w 0x1ac33c44a587b2 0x1f1606a813e8f87 0x1282331c6630b65 0x171c33447238e46) (w 0x1f262c084750f8f 0x12f23e5c5850906 0xdc42f847cd8ac2 0x59420047cf86da))) (q (q (w 0xc6418b84ad095e 0x1f4e1ce85268fa3 0x16a623a85a90c35 0x187230dc50709e1) (w 0x11e438a861d8cc6 0x119418d4663822a 0xfc412e47d588ce 0xdbc084847884bb)) (q (w 0x14fc0fd87d28faf 0x41c09f47d98a8a 0x1f7624184788fb7 0xef23d2c7a50449) (w 0x18123efc0510092 0x41bb859b0bd2 0xa7c3aa86148c0b 0x1106220813e8eab)))) (q (q (q (w 0x19be2c0866f0c29 0xc4a334c6690b01 0x197c2b645f98bf2 0x185631586148adb) (w 0xb3c3f0c5a70ce1 0x17bc2ef47e38b02 0x160414f86710bbf 0xef400f83b8853f)) (q (w 0xd123f3c3eb0fcb 0x4fa3f4c3b90fca 0xe6c25647eb81c2 0x199c2c047ed873a) (w 0x17d62fa83128ccf 0x1fa23f7c01d077d 0x1fc618d811f06f2 0xc4a3f9c11508f1))) (q (q (w 0x18ac31045f78bee 0x1f863f085808c43 0x13f427d805306f9 0x1f863f082ca8feb) (w 0x1c862c087210945 0x1f1c23b47f78906 0x10ac25947c78b02 0xc8c38547f98962)) (q (w 0xb440f881d88e17 0x1ff603681408ff7 0x1f42252c5890949 0x161c38947d1891e) (w 0x16662cc80008e27 0x22cdc59b0001 0x165400045938b26 0x62cb80008b2b))))) (q (q (q (q (w 0x5ba2cbc5bd02dd 0x17040b745bd8b7e 0x17062e1816e8b7f 0xc4a0b7c5c502dd) (w 0x19c42c043138be6 0x160633685808b87 0x16ba2d6c62b0b59 0x196c2fd45af8bde)) (q (w 0x172632d85c88b8b 0x16f22c9c65d0b25 0x197418945bd8cba 0x165632b85948627) (w 0x17d22dfc6570b7d 0x191400045ef8cae 0x170632285c08003 0x16622f9c6250bfd))) (q (q (w 0x18942fb45998c4a 0x166e2f4859a8beb 0xeba2f4c5850fed 0x182423d8443027a) (w 0x19ac2c085c70c22 0x13ac2a245f78cd2 0x17ee29381fb02e2 0x4543e245ff8f6a)) (q (w 0x18ae175830c8c4b 0x76a322c39d0a85 0x1c7c2f54657809e 0x197633385328cb7) (w 0x1ed2336c1090fd5 0x1341bf46718a3e 0x149a3fbc3bf0772 0x1ffe29f854503f6)))) (q (q (q (w 0x20062bd81ff0a49 0x50c06f80db0b35 0x2016178859c9007 0xc42403c48b0fad) (w 0x59425848098cb6 0x76a405c49307e6 0x17ac187480d8096 0x2046283865c901f)) (q (w 0x15f427181f70491 0x204e28f853f0a86 0x205639a85a5027d 0xc3240bc40f0f9d) (w 0xd141df465b8cb6 0xdfc40cc04d0006 0x20762a4856e9037 0x1f3a40fc01d0011))) (q (q (w 0x1fd2410c325063e 0x36c3e748238a2a 0x13c431d8612904b 0xdbc19184b9087a) (w 0x14342f148278812 0x1804196450d8a1e 0x20042bb450f8b36 0x20a617686649003)) (q (w 0x20ae084848b08ed 0x157a416c28d0af9 0xdbc3e4428d851a 0x15dc146857c8f93) (w 0x20be1c984fa851b 0xc6a418c4b909e1 0x15f424bc4970932 0x20ce2ce86428933))))))) (q (q (q (q (q (q (w 0xa343e0c42b0f81 0xd641aa853e906b 0x150c1af8540906f 0x20ee14b82649073) (w 0x25241ec5150519 0xe14278483f872e 0x167431b4385871e 0x2106140826c871f)) (q (w 0x1cfa421c2e305be 0xb7a422c35d06c6 0x21260eb88478232 0x110a425c25d0961) (w 0x37c3e7484d81be 0x2146191843c909f 0x12f2146c51f0519 0x145439f87f509c2))) (q (q (w 0x21562ce865490a7 0x172e2df85cb0385 0x215e20680db0885 0x1c3242cc51709f5) (w 0x14fa386c42b0732 0xbb4186485b8a2e 0x217e176830e90bb 0x218628e82fb0af9)) (q (w 0xb6c16f80b304d9 0x165c2e481c090c7 0x19ac327854a90cb 0x21a601880fe90cf) (w 0x1cfa435c1ef0491 0x101440b486d84ba 0x21462048850902f 0x214242dc25d10b5)))) (q (q (q (w 0x7fc2bd466f8cde 0x21c6069813e90df 0x11da439c5210af1 0x1fa243ac43f0272) (w 0x11da43bc3b906ae 0x16f42ea4879822a 0x180c1bb423b8476 0x2c416e43778bc2)) (q (w 0x8c00c80fc8b7b 0x12c1de45d5868a 0x21661bc88588c07 0x21ee11982370b39) (w 0xef243ec0e10285 0xc74262487f86d6 0x220e1c986589103 0x1e42442c3950a7d))) (q (q (w 0x1f0418d479187c2 0x222628a8845110f 0x11a618a831908d1 0x17ea445c0e10e29) (w 0x22143ff45fb872a 0x17ee2fd87b4910b 0xa32446c5d704c9 0xc64292428d8632)) (q (w 0x224619a83be911f 0x10f2449c409087d 0xd5c3fb48958812 0xd5c42287f6912f) (w 0x169c1664845862a 0x226e0fd85789133 0x11da44ec39700c1 0x74416f489f8216))))) (q (q (q (q (w 0xe3420f82789143 0x494091819b03d2 0x7a60e982e2824b 0xbbc186827b0add) (w 0x43c089859884f3 0x124c247831a871b 0xb9c15a830c883f 0x8a4115816e9147)) (q (w 0xb7c14082e2914b 0x1c7c175880e914f 0x22a6267821e901f 0x88a455c2fd05bd) (w 0x91411048ad80fe 0x22c60e982de915f 0x88229ec53d0445 0x133c29e48b3847e))) (q (q (w 0x22d604283c08a7b 0x22de3d281930449 0x1812140c2810af5 0x1e2c1124605807e) (w 0x3543b2478b8446 0x22e612282228ecb 0x1d6e23d875b0879 0x140c27e839506f9)) (q (w 0x22f61f684b09177 0xef41df83930f75 0x22fe2c687348f77 0x64a460c0830445) (w 0x61c10f48c3834e 0xb7c05982da918b 0x23260fb8542918f 0x17a465c1090281)))) (q (q (q (w 0xf9c1dc405f83f2 0x233e142826c919b 0x5c60b8823f0ed9 0x1dfa468c0b10011) (w 0x74442148d383c6 0x235e0c5878a91ab 0x23660c0817d0efd 0x165a46dc4bd09fd)) (q (w 0x174c10648dd8b92 0x23860ff852891bf 0x152471c22d10bd 0xcd43d34055836a) (w 0x1ffc1ac83be8f4f 0x123c08f48e587ce 0x220c25848e78966 0x23ae199875291d3))) (q (q (w 0xd12476c3590689 0xe5428148ef86ae 0x1ac33e48f189fa 0xc8c1d648f380ee) (w 0x23de03b876e91eb 0x13f247cc0e1087d 0xf341d548fb8a32 0x13f447082de91fb)) (q (w 0x1ea42e148e191e2 0x173247fc2ed0f53 0x7060e089018b32 0x88410f8049103d) (w 0x240e13682d8903f 0x207a482c1d10011 0x71c483c2df118e 0x15e4218855e9213)))))) (q (q (q (q (q (w 0x149a486c57d1217 0x243e2a085450736 0xb6a488c79d1175 0x68c10f4913850e) (w 0x242c43041a38352 0x218a28ec2fb0a3a 0x1eb42af490b85f6 0xbe01780f88f5b)) (q (w 0x245611281cb0f15 0xb7a0b8c52102e1 0x244a48bc1c70f46 0x1eb42ae491384fe) (w 0x120c24286b08abb 0x246612e85448f5b 0xea248dc5150a81 0xdbc1d5491d86de))) (q (q (w 0x248625c86be923f 0x22ea491c39d0a49 0x74c28148bb83a6 0x249e25f84d4924b) (w 0x15ea324c7ad0c91 0x243a3d6c5791246 0x22b2491c21f03a6 0x1fc10e4929830a)) (q (w 0xc6a10ec241030a 0x126a1f9c3f307f2 0x10c424b83990ea6 0x24ae0e588fa8937) (w 0xea2496c3cd0945 0x20ea1d4c43d0c0e 0x1e6a21ec2730146 0x15f2303c515105a)))) (q (q (q (w 0xeaa24dc5790936 0x20b61b787350c16 0x5a241dc0650441 0x974256492f85fa) (w 0x24ce28a85789263 0x13b249ac36f08f1 0x1744108493786c6 0xfb404183bc8ba3)) (q (w 0x12e439385809273 0x24ee1af84ec8e4f 0x1bd249ec1ff0ed9 0x11ea49fc69d08a6) (w 0x24fc37649418812 0x12e025821e927f 0x15fa213c4270825 0x250e18c848d0a4a))) (q (q (w 0x1cf24a2c3610069 0x12c111473d83aa 0xc543ea87488097 0xfac1fe88f2928f) (w 0x6b40d382229293 0x239618a88e49297 0x1c3e18a837f0e1d 0x18a438c14910e1)) (q (w 0x1ee4259494d808e 0x254603b86b8929f 0x254e2fc806f0b35 0x93a4aac5590635) (w 0x11c44e424f816a 0x255e2b186c4913b 0x1aca42fc58710bd 0x72c45946b38b06))))) (q (q (q (q (w 0xd761ae884492b3 0x1472422c5891259 0x10ac3dd451d82ea 0x9e62c382788f77) (w 0x2352471c58711c5 0xc5442948d5800e 0x20a62c3882890a7 0x149247fc58711fd)) (q (w 0x16ac03c492d83ea 0x12e4263495b8b2a 0x9426888c292bb 0x257e18a852689a3) (w 0x1db24b0c39106f9 0x13aa4b1c18d0306 0x1c3c1a2495f92be 0x259e029859092cb))) (q (q (w 0x13f427d805303b1 0xe3e1c784dc83b3 0x14a2137c26f0555 0x13da4b4c4fd11e2) (w 0xc5c1a1496b86de 0x2e421180fc92db 0x1408d40c18182 0x25c6057811a92df)) (q (w 0x18a4b9c1cb043d 0x14842be4975873e 0x152e204854a92ef 0x21ce290855d10e5) (w 0x1aba4bcc26702ed 0x78c432497b8916 0xb7c028811a90cb 0x354449497d918e)))) (q (q (q (w 0x21de255887692ff 0x166a4c0c1d3120d 0x156a081c1050206 0x99c16c4105885a) (w 0x1fc112455b85ea 0x261608b82d89307 0x157a4c3c46b0959 0x157e3d6890d111e)) (q (w 0x892447c7ad0516 0x4642ad49898316 0x262e13582da8ab7 0x24324c6c7950e5d) (w 0x13f24c7c55f03f6 0x243a4c8c96903f6 0x68c0bb495f92be 0xbdc16e49939226))) (q (q (w 0x265e1b786da932b 0x1a52331c36f0cc5 0x1b2a4ccc0e101a6 0x1aea365c69101aa) (w 0x1aee4cc868f01aa 0x170a4ccc5a50e6d 0x5fc37e48df91be 0xfbc2a2499b8d8a)) (q (w 0x267e2c18580933b 0x26861918077075d 0x234a4d1c0e10541 0x2696108820d007a) (w 0xc3a288c5110a61 0xe7c29449a7845e 0x66413d816e873f 0x39407480089353)))))))) (q (q (q (q (q (q (q (w 0x12de25b854a9357 0x16622a5c1530d2d 0xdbc37c49ad80de 0x26be1d683ab0646) (w 0x92a4d8c58b0e09 0x6ae04c80950356 0x88a4d9c42d08d5 0xbbc4024185830a)) (q (w 0x84401e81c4900b 0x9a416e49b5841a 0x26e608b8008936f 0x8824ddc06510fd) (w 0x1ec2dc49bd83aa 0x26fe31d84f28b73 0x8824e0c4830945 0x62c11149c3810a))) (q (q (w 0x271e088858e938b 0x196a44cc8990b85 0xfb425949c982b6 0x12bc24783f29397) (w 0x202c3ea89cd8966 0x1b9c33f86a7139f 0x51c0ad8157029a 0x2702353c1530d2a)) (q (w 0x163a4e0c58307b2 0xf7c3ea49d181ba 0x246e271891a87bf 0x230a4e9c61d0fad) (w 0x47c25648c3803a 0x275e20c855693ab 0x4da4ecc3f30969 0xf642994137885e)))) (q (q (q (w 0x12c423283f293b7 0x97c3f049dd895e 0x2786117882893bf 0x131c264834d09bd) (w 0x1dc41ce831a93c7 0x4344e3439d8a86 0x27424f2c597138f 0x6ec3d449d181b2)) (q (w 0x15344eb85508f53 0x279e32a84bb13af 0x279a4d6c0731359 0xd4426e462f8c5e) (w 0x79c0f685330a62 0x137628a854283cf 0x15121cec42b0739 0x1d4c25749e787d6))) (q (q (w 0x27262c689c893d3 0xc4e189861908b1 0x154222cc06b0cfd 0x77410f46198972) (w 0xfec3d549eb8096 0x20ce419851293db 0x15124f7c3870a25 0x19921fdc4e107f6)) (q (w 0x27b424c44e1845e 0x19a431c84f68933 0x278a4f8c4b913db 0x1dc39b49f38c6e) (w 0x27de4d688a493eb 0x13d24fcc4e50635 0x59c4ee49bb9376 0x27ee241870893bb))))) (q (q (q (q (w 0xdda423c1d1108d 0x138c4ce43778086 0x27f60438222933b 0x8244ffc2230d69) (w 0x2806113806502f2 0xc421ddc31d0775 0x1e9211ac2b1046a 0xabc2cb4a03810a)) (q (w 0x260e0e98982940b 0x892503c06d0edd 0x1cc1c64a09810e 0x1c7c2f587749417) (w 0x28362c186f28eeb 0x882507c0ad04d9 0x1b12508c1c7047a 0x60c11142b38566))) (q (q (w 0x10e423b4a138482 0x1ac3434a158c42 0xbec17b8176942f 0x1d660bf87589433) (w 0x105c1c1807312a5 0x11dc23c88cb081e 0x1c8c2e3834f0e5a 0x121433487210b86)) (q (w 0x20524a9c6af0212 0x28563918735142a 0x205430a846f087d 0x17c2237c7350e46) (w 0xc8c39343d387a6 0xf343924a1b82fe 0xc3c1168688943b 0x2886241868a943f)))) (q (q (q (w 0x1ab2511c72d0281 0x163c31e4a258212 0x28a61e785e8944f 0x2052515c1151429) (w 0x200c2fc4a2d822a 0x25de18089769007 0x22642d282070e6d 0x45417687351052)) (q (w 0x28c608785f0945f 0xf4a519c5a51195 0x114450a8721021e 0xf5439243d3889e) (w 0xd2c1964a3588a2 0x171c1c18478865b 0x28de24086690e42 0x4ca4dcc1191371))) (q (q (w 0xc4b74a3980b6 0x5dc4bc899492df 0x28f614281769477 0x48600180050241) (w 0x28e251fc1150d6d 0x31c0974a398602 0x31606280f69483 0xf6a521c4810bc5)) (q (w 0x1c0a1edc5ef0c1a 0xe0c1bb4a458f1e 0x21a615e886886ef 0x26722e7c5cf0425) (w 0x161c517499d848e 0x13862c584e0948f 0x1c4a408c3cd1021 0x10cc07c4a4982ba)))))) (q (q (q (q (q (w 0x141c3704a4b8856 0xbd40bb4a4d8dbe 0x5760ae880e949f 0x203e22883c90e49) (w 0x243a0aec58d02b9 0x1c8a528c54103fe 0x12f43ca43d387a6 0x295624287d694a7)) (q (w 0x11ea43ac40910e9 0x5da52bc11306ea 0x296e0d68a5983de 0x1b463688a550d45) (w 0x1f5a52ec17f12b9 0x169c1674a5f88fa 0x16143834a618c46 0x1cdc36b45898b12))) (q (q (w 0x114c06a846e8e0f 0x11be52686e488a7 0x29360a0861d1269 0x4b409984330191) (w 0x4ce28a81d88193 0x1bb20ecc1150dad 0x75c2814a638aca 0x226e44d87ac94cb)) (q (w 0x1a8a19cc3390e51 0x940c84a678212 0x1a244ed870494d3 0x29ae4be850293b7) (w 0x24c04c8361006d 0x25d61008974806f 0x1cca100c201073d 0x5d4439439f8b16)))) (q (q (q (w 0x21ce0b089ce8e67 0xeaa0b6c16d03cd 0x5e415541e7879e 0x29b628386f0939f) (w 0x29be25987f908d5 0x4de2478137095d 0x12ca247c14b1195 0x11944254a718faa)) (q (w 0x225c5374a73895e 0xf4447a48978966 0x1bf447986e314eb 0x1df444b4a778d12) (w 0x25a60ff8968912f 0x223253cc26b0011 0x257c3b6488d8002 0x178a49ec93d0edb))) (q (q (w 0xef22f1c4db09b2 0x41c165495f842e 0x1c0c28389da94f7 0x12a4edc7050e12) (w 0x1ec4de404b8306 0xeee1e183ba937b 0x28ea53ec2e505b1 0x28ea53fc2df05f6)) (q (w 0xb720e6ca7f039a 0x125c51c4a3b94f2 0x6ae04a81ab0066 0xf8c24b8a410635) (w 0x15c03e81ab07d2 0x9ac17141ab82c2 0xbf451d43e383a6 0x3ec3c280f687d3))))) (q (q (q (q (w 0x203c1eb80788f0b 0x166c2ca85f90b56 0x25021ebc00d01b6 0xdac02a4a39807e) (w 0x1b8c30d84f300fa 0x15c28388110972 0x1abc42489db0e06 0x2924323863905ca)) (q (w 0x1c2438f866909c2 0x156382822f0dfa 0x13cc4eb850b10a9 0x6d40eb87030972) (w 0xb7416f827704a6 0x18e432682e5073e 0x1c7c33484e10bd6 0x1542b481cd032a))) (q (q (w 0x15638286b50dfa 0x15427082e51475 0x1c2202ac7050d6a 0x1364521481193c2) (w 0x14d4390841b09b6 0x191c31383d9094a 0x23644d244a58e3e 0x6ac34e80cf056e)) (q (w 0x1cdc03b80730dc6 0x1c1435a822f0e2e 0x1b5417382e90072 0x1cd42d284a50d12) (w 0xb9c17485c30ba6 0x1b540ae86af09c2 0x1c7c2f5839f045e 0x1bf440886b50e0a)))) (q (q (q (w 0x15436a87050d6a 0x136c3c7851082bb 0x2364320816f041a 0x1cdc51b806f135a) (w 0x191c4f0809f022a 0x174c39a85a50e3e 0x138417382e90b86 0x2435a822f0daa)) (q (w 0x1bf4382805502ba 0x734524870880ab 0x1ec3b587a5044e 0xf641e686890dc6) (w 0x74438284850e42 0x28440bb415d80aa 0x2704344807b0f4a 0x22ac38441ab83a2))) (q (q (w 0x156c38f86270356 0x744382815d0d5e 0x8dc286415d80aa 0x105c52482f30ae2) (w 0x9c44ca84750e12 0x284c1de817706d6 0x1b8c34480831422 0x21141e183d907aa)) (q (w 0x189c24287230e42 0x1cd4310871f0cbe 0x1bb407580b88357 0x30c23a84090806) (w 0x284c1de817706d6 0xf0c37180831422 0x270439088450d12 0x1abc1f487090906))))))) (q (q (q (q (q (q (w 0x2413587050356 0x1cd4310871f0c4e 0x1c92061c05502ba 0x11ec23f843907ae) (w 0x45439b8a2b146e 0x1bb42c8836b0e2e 0x18842d280390406 0x3ae04286d50e6a)) (q (w 0x3aa0aec4db0571 0x3ae06180550aca 0x14d4240847f0bc5 0x3ac37183cd108a) (w 0x189c33282e905ce 0x1c1437e871f0c8e 0x5da075c0c30daa 0x16ac0e485bf04e2))) (q (q (w 0xe8c03c8a130442 0x1a2403d80390406 0x203c412870a80f3 0x211423f87350c16) (w 0x1b8c531871f0c4e 0x1c5c39b800d00f2 0x89c11c8233046e 0x1cd42d2805501d6)) (q (w 0x1c1437e80c30daa 0x16441b5894080ab 0x45439b806500f3 0x1cd431085a50dda) (w 0x110a061c0c30daa 0x113c23687cf001a 0xc8c47a870b108a 0x1b8c1e68a1d101e)))) (q (q (q (w 0x154004809f0186 0x182c38f86270dda 0x1c1437e87350c2a 0x37c1e940558aca) (w 0x12142b286ed102a 0x40438281190d5e 0x17c2061c0550072 0x28ac06f80db08fe)) (q (w 0xe40808a370e2e 0x1b5451a87350b4a 0x15406185650dda 0x285437640c38e0a) (w 0x1abc242856501d7 0x30c0048101022e 0x28e42cd41ab80aa 0x1cdc06f847f0bf2))) (q (q (w 0x1694310871701d6 0x1bb439a8a37146a 0x159436a809f0202 0x15406180090e0a) (w 0x180a02ac15b0356 0x1ec45740c380a6 0x72620486188357 0xc6a1e9c3e30011)) (q (w 0x90c02543d58ce2 0x1e5c0f887328097 0xe543da41338266 0x7c63fb83b9062a) (w 0xf5e18c83e107a9 0xf661218183043d 0xa021f1c8a11475 0xd6c07e4281850a))))) (q (q (q (q (w 0x12c0e6428586ae 0x11b63c883b88873 0x129602880490b21 0x25aa1d9c3b306f9) (w 0xfbc1df450d8972 0x156e15689ce8a23 0xb940da830d0426 0x1c1358a3b05c6)) (q (w 0x1c240998a448b57 0x1ad411688e3041e 0x78c15c45bf8daa 0x298c06a827702fa) (w 0x1dbc3328211041e 0xa4c035822d0eea 0x14420bec5c30ba6 0x110c3718065063a))) (q (q (w 0x1cd430a88f70ede 0x2541ad88188bc7 0xfbc03e8591077e 0xdb422785e08b23) (w 0x1b8c4d0866f101e 0x36c06f858f0b22 0x114c34e81610bc6 0x182c01c86ed0812)) (q (w 0x1bf44a980570e6a 0x1540be86890aca 0x1ad437e800902b6 0x1ad403585be86db) (w 0x19944bc8a7c8b23 0x12c3b58227047e 0x28a4371404b83a2 0x6ac38486890096)))) (q (q (q (w 0x12e0ad81d10872 0x159403cc0790dd9 0x2404287350c42 0x1c0a21cc6d5022a) (w 0x6ac4de81b50a1a 0x18e43fe8689048a 0x1b8c39a86690b4a 0x12c36a81150872)) (q (w 0xdb4004815b0dfa 0x4f42d5404b80aa 0x120c2f180eb019a 0x1bb438486890812) (w 0x1542b283e902fa 0x56c4a9804b000e 0x170c2e9871f0bd6 0xdfa075c6fd0d6a))) (q (q (w 0x1c3c1f783bd07ae 0x1c2403286e30266 0x28bc39c89f50d12 0x174c07586d50b22) (w 0x1c7c2e185a50bd6 0x1c0ad80550e6a 0x3ae25e86b50096 0x175c00083291099)) (q (w 0x295c2a8827504ca 0x219c30a86210c9e 0x1c0c25c87350cd6 0x102414982c107a6) (w 0x1ce403280788003 0x22fc08a85a50c42 0x1bf437680010daa 0x3ac025809f000e)))))) (q (q (q (q (q (w 0x213c22140018aca 0x203c191844f0bee 0x1cd430a84090cde 0x1bf400086e314c6) (w 0x6025809f02b6 0x1e2a025c1a904a1 0x1a4a03cc18b010e 0x117c1ea40eb82a6)) (q (w 0x9220bec3eb08b6 0xd641a141ab83a6 0x9d61bc87b884cb 0x1d3c3da85170f71) (w 0xca63d7845f04ea 0x57e343815f0d35 0x18a1b6c3370895 0x18e04a809b03f2))) (q (q (w 0x6aa1eac50709e9 0x13f429f81ad03de 0x74445b41ab8a86 0x117e42082e28873) (w 0x16460ab814d0ce9 0x1b6a2d5c06d0d15 0x54c34645bf82b6 0x173e0bf85ce8baf)) (q (w 0x1a121ccc3990c89 0x5342eb45e3926a 0x180e53686f28baf 0x12ca30cc36f0c35) (w 0x19f21fcc3f902ce 0x534354462782ae 0x39407c464182b6 0x145441c4645817a)))) (q (q (q (w 0x19f615983108ceb 0x1ac2349c5870e11 0x42443846b1829a 0x1c2e34e86af0d8a) (w 0x12ca39cc18f1159 0x180c37b474f88c2 0x89c17289068c07 0x23cc1074775861a)) (q (w 0x1e3e0ab87fc8f17 0x16262c48a0d0ded 0x1bd23bac7750621 0x28cc39a480f82b6) (w 0x201c31087349023 0xe5440d48078b0e 0x20961f585430fd2 0x1ad2220c0d50881))) (q (q (w 0x1d5421f48458442 0x1d5e3ab84428eab 0x1d52424c3230885 0x740c9475581ae) (w 0x230c110484d8442 0x26bc374484f843e 0x1b453a485586de 0x2286036814290e3)) (q (w 0x17e2455c1d314d5 0x12ca22ac45508ae 0x1dc1d64457873a 0x1d7e3af83ac915b) (w 0x166a461c1070281 0x66446948e3819e 0x83c05080410022 0x174c0a181410422))))) (q (q (q (q (w 0x2322008c2770e5a 0x67c1c748c98a42 0xc44008830e871f 0x16ec0a240118bda) (w 0x23d6113866491a7 0x12d24a9c1bb0fc5 0xbcc4d349a18faa 0xece1c883b2935f)) (q (w 0x224e0c18b0e5d 0xb8a4e7ca09010a 0x10243e349db92f2 0x21b64fc886c93eb) (w 0x1c0a506c2870af5 0x90c35a4a158972 0x187630e847a943b 0x21aa513ca270a25))) (q (q (w 0xe4c1be4a29842e 0x25664ac8176945f 0x1d7e036875f1141 0xef404b804712e9) (w 0x16342c586f2808f 0x23243cf857e8b1b 0x13f22bfc24902ea 0x145443686751452)) (q (w 0x1d4c19883bf03e2 0x5f43d7848d0922 0x15843b089b107d6 0x1e5a436c6930f9a) (w 0x1a4c43588c9897a 0x21ac10b88c890d7 0xefc29f84e51072 0x1d4c3d5883703e2)))) (q (q (q (w 0x26c43b083eb0f5e 0x20c437e44e58d26 0x3f434e48318e06 0xab405d80f1019a) (w 0x184418581230886 0x188c30f85ed0b5e 0x1abc175810b113e 0x1d0c0a3849508fa)) (q (w 0x279c113835b063a 0x1d4c24887f706b2 0x1d841f586930f5e 0x1bb420486ed1362) (w 0x231c3ef811a8177 0x26c43b083eb05be 0x125443680bb0daa 0x1ebc27285150aea))) (q (q (w 0x3c64d887610d26 0x30c0ed82170e1d 0x1fdc1ac89e701e2 0x1d4c27285210a2a) (w 0x26c41f587af0922 0x76a078c6930ec2 0x7bc061837f12be 0x1234248874b0187)) (q (w 0xc4b3410b8d26 0x1fda091c1db101a 0x87c35a41db91d6 0xd6e426821e8617) (w 0x3c4349835d1361 0x16be11286b489cb 0x1bb430fc7650d39 0x21b404288130faa))))))))) (q (q (q (q (q (q (q (q (w 0x51c03280f1089a 0x139434987530962 0x187a3a5c76107d6 0x51c032844d08ca) (w 0x58c02f85428c3f 0xc6c235851f0742 0x187c376405f8ea6 0x1fa4078874b00be)) (q (w 0xef43de831d10da 0x139434987530962 0x17e4d8876107d6 0x1a4c1bc88891361) (w 0x206a1bcc05f01e2 0x26c41f5837907ae 0x139443686930ec2 0x4543ad43a180be))) (q (q (w 0x158c22f43d78812 0x1b5222fc6930af6 0xc7422f86ed07ae 0x13402883eb077e) (w 0xdfc4d8800700a6 0xc64216842b06f2 0xdac078844d10da 0xde63b083a100be)) (q (w 0x138c349857f0a85 0x5da1ebc9b10a7e 0x138c1eb823f0c96 0x220c1ca85430a7e) (w 0x26c423583eb0faa 0x1394078886d0d26 0xde43b083a100be 0x11ac046833880bf)))) (q (q (q (w 0xc5418c851f0a86 0xce63d5888681e3 0xd5c1bcc08d0e51 0x1a721d0c31b07f6) (w 0x4543fb831d0882 0x15ec17b86ed0daa 0x14840bb83a1085a 0x3c43dc88890672)) (q (w 0x113434989b1133a 0x12c40b38147095a 0x22241bf40f180be 0x21dc18b83191032) (w 0x12b44d8869302fa 0x1dc219cc0f10962 0xce4235835706f2 0x12b434989b102fa))) (q (q (w 0x3c402f84b102ce 0xfb42c640f18ec2 0xefa0bec05f07de 0xce62a18837011a) (w 0x1fdc19880bb0da9 0x1d2419c85150922 0x1d8402f875306ba 0x25f4349817d01e2)) (q (w 0x279c085808d077a 0x14542ba87f706b2 0x1d4c1ae87490672 0x1d8424a849100be) (w 0x26c4349817d01e2 0x6fc0dc8a2680bf 0x2ee02f86e2811b 0x129c34987c11095))))) (q (q (q (q (w 0x1d52078c7610956 0xacc362869d04be 0x61c0bb82f70daa 0x10241d4831d09aa) (w 0x15ec3c485630d26 0xf0c2268693097e 0x14842608761094e 0xdbc21687d50a6e)) (q (w 0x2ec25384ab1096 0x3c434985150e06 0x1bb2085c76107e2 0x1ee408586fd104e) (w 0x141428a80bb0e06 0xfc4226869301e2 0x17441d540f18ec2 0x5e434488f3045a))) (q (q (w 0x14dc41386fd09aa 0x1ad41fe805f0a0a 0x10241d4831d01e2 0x2ec1b783c30dda) (w 0xfc434988890e06 0x12fc41a844d0ec2 0x129c349845b1112 0x1d82078c76107e2)) (q (w 0x1b12078c0f104ba 0xd0206bc69d01ae 0x68422f84d5000a 0x1bf40da84e30a8a) (w 0xbdc41384f502ee 0x20d42bd85050a42 0x11ec08081150daa 0x184c307863b0b8e)))) (q (q (q (w 0x3c42168317089a 0x12fc38180bb06de 0x222422d86ed0812 0x1a4c02f842b0632) (w 0x158c06b40f18ec2 0x214437e84651126 0x116c37680bb01e2 0x11d205dc761089a)) (q (w 0x14142e3883508fa 0x214441384090c1e 0x1ee437e86ed06de 0x1b8c3b0844d0d26) (w 0xa32078c70300be 0xa84362410b8922 0x35c44986170bbe 0x13542b181790566))) (q (q (w 0x12fc1b183570dda 0x3c418d87b90faa 0x1134349810b1112 0x2ee4d887610176) (w 0x35e24a8165095d 0x1ad2078c4090885 0x1d244f4417d8e5e 0x18e41b7883084bb)) (q (w 0x16cc282853709aa 0x1d7c450857d063a 0xff40b4868905fa 0x9740a384ad0786) (w 0x1a4c4d887610176 0x1c2a146c4bf0e06 0x11f424a86af13a6 0x5e43498703051a)))))) (q (q (q (q (q (w 0x1d843c686d50542 0x1b1434e80d30566 0x1d4c2548852851b 0x15f41fe892e8673) (w 0xa3428a8339095a 0x97402f878d0daa 0x34c34980bb0ec2 0x26c436282b30d3a)) (q (w 0x1a2406b870a851b 0x1d8412e81471142 0x34c34980bb1362 0x17742d286c50d3a) (w 0x1f34411428d851a 0x18241d5836f0e06 0x51c02f88cb0b6e 0xf0c036869304ba))) (q (q (w 0x26c405d84ad07e2 0x1a240b186af0ec2 0x2ec4d8825d02ce 0x1c0a1b1c7610d26) (w 0x12a44298109149a 0x1b41b1847d0ea6 0x58c0b386890d5e 0x1d8412e814700be)) (q (w 0xd8e34980bb1362 0xa321bcc1090d5d 0x1aba146c3630aca 0x232c06a869d02c6) (w 0xd8e0a387610286 0x1e6c4118553096d 0x18241d5836f0e06 0xd8c2d985b70c9a)))) (q (q (q (w 0x17c1e183f10952 0x2ec4d8876104ba 0xe8614686ed0d26 0xe84256805f0671) (w 0x2ec4d8876104ba 0x1f5c35743398d26 0x16cc2e383390e06 0x12b423e849506c6)) (q (w 0x26c43b0825d0742 0xa3437686930176 0x25d402289068673 0x1c0c33180970daa) (w 0x1d4c06a83670aea 0x15142a184dd08fa 0x59c12284ad0d3a 0x1ad434483fd01ae))) (q (q (w 0xce4032807700da 0x9740a3828d0dda 0x26c405d86930ec2 0x2ee20486e8808b) (w 0x97608a861d0e6d 0x1b8a146c3c30755 0x502022c05f008a 0x102423b405f80d6)) (q (w 0xd8e032876e8673 0x3c21b3c0450edd 0x11432d43a18c22 0xf5e28a849a8753) (w 0xfc627d83910fe9 0xc3a1fdc6670a69 0x6b4274442b8472 0x11061728664885b))))) (q (q (q (q (w 0x110a22dc1530f89 0x11439a445f8c2a 0x11ae070881488cb 0x2022254c14d0d49) (w 0x24d405d44ab845e 0x11433487c70b8e 0x12de42a83aa8177 0x28c2272c54f0cd1)) (q (w 0x1224243847b14ae 0x1f24192831f0b8e 0x10241b785f70cd2 0x5141d38442863f) (w 0x114332414588f6 0x12263048580874f 0x50227ac3ef0a85 0x10942c0445988b2))) (q (q (w 0x251c20f8a72884b 0xb407387468a6b 0x128624184a0805b 0x4fc2a7c5a508c9) (w 0x163617c8a4e8aff 0x32a2dbc4e30a89 0x5d412540cb8866 0x7c1a045d182e6)) (q (w 0x160c38f856c8683 0x119c1fc456d8a0e 0x183e4ee875307f3 0x1c7a255c58b0955) (w 0x12542574613808a 0x187e0c78a088c2f 0x1352325c0651445 0x198e1118545076a)))) (q (q (q (w 0xd02333c1d30f2d 0x16dc11184d506aa 0x14d21a0c4e3030e 0xa544f1453582c6) (w 0x10961b78424852b 0x5040a180dd0205 0xb7432b82da8207 0x10241b7847a8b6f)) (q (w 0x1a4e35c86c10caf 0x1ba62b0844503e1 0x1c2e3f483931035 0x17c2394c3930771) (w 0x1fcc0528417007e 0x343108a37113e 0x205439a85a50282 0x1c84391834f020e))) (q (q (w 0x340dc877e8e8f 0x20540a082cd007a 0x19a42ed87350b4a 0x1d2e3dc87ae8e93) (w 0x19922ddc5bb0281 0x90c0c247558472 0x167e28a859e8eb7 0x1ab23afc4b910cd)) (q (w 0x18844a046ad829a 0x1d960ab86648ec3 0x1c4a3c6c0450cd1 0x1eec4e54713829a) (w 0xfb425883ed0106 0x1eae3dd84b08f37 0x272c1f6846711d1 0x11400885c28f77))))))) (q (q (q (q (q (q (w 0x1ef443a86a68f7b 0x19a439a85c70c2a 0x1aba3e0c47d008a 0x89c3e047d7829a) (w 0x27744e58461089a 0xef43cd86b500ca 0x1b4a3cdc7bb07da 0x15d43e946d3822a)) (q (w 0x1142c047c183fe 0x1fa627b863b0fa7 0x1ea2406c23f0d69 0x97c3f147a9808a) (w 0x2066117820c9027 0x23122c1c5830e69 0x27940a0481b8486 0x37415782b105d2))) (q (q (w 0x1dbc40486650e5a 0x165a413c0450b86 0x4f44e882cb05ce 0xa7c4e38a049063) (w 0x169c12a8831102a 0x140a12ac0450b86 0x9520eac37b03aa 0xba4158807100ea)) (q (w 0x17ac1878311104e 0x20fa413c0450e3e 0x2bc2de43918722 0xffe3e883fe8b7b) (w 0x1cfe26e81ad0e7d 0x1f4624a81630961 0x74c11081a10e5d 0x3ec1b286589063)))) (q (q (q (w 0x1341d9465981ee 0x20d6113891a8767 0x13741fa84f50fe9 0x1c341ce43f58a2a) (w 0x13d611f8176873b 0x1b62386c7b10f15 0x1e2e36f86dd0392 0x3c22a5c15b0a95)) (q (w 0xe5c4a6483f8646 0x57c33b86649097 0x24c39d415f808a 0x74c27e4093828e) (w 0x21464cc8734909b 0xe3a429c23d0d69 0xd34297435186a2 0x22443f8438f8692))) (q (q (w 0x943bb411f823e 0x1fc600184a48a5f 0x13e02787670949 0x1fba097c101025d) (w 0x1a220c8c19114d2 0xd743a944a580d6 0xd761f5874d0962 0x1d362b289b30af5)) (q (w 0x1fbe38081c90df5 0x246242ac1751215 0x1dc4498486b93f2 0x215429247718636) (w 0xc6442d4525925a 0x73e0e788fa90b7 0x269a2c3c58710b9 0x1614250485d8b16))))) (q (q (q (q (w 0x16162c589ae8943 0xca22c5c1670f35 0x1a9c22c432987d6 0x13e024804e88b3) (w 0x114a291c5250a45 0x90c1a0415582aa 0xffe18b83fe8683 0x236c2a084cb09fd)) (q (w 0x87c28c88b3009a 0xc3a026c23f0396 0xc0274453808a 0xffe18c83fe809f) (w 0xc6a265c7110281 0x21c0c244ff866a 0x14960708848830b 0x20c22a0c1830d69))) (q (q (w 0xa040bb47118f2a 0x1c4638888ba8503 0x8fc2a189610a01 0x13628c81cb009a) (w 0x14fa280c5290fe9 0x145c1f8854314b6 0x454364451791e2 0x14a643785768a33)) (q (w 0x1cde39b8a670281 0x22600280070111 0x1b6c37886030849 0xf3c39045898b12) (w 0x12143a3415982b2 0x145e28b88228c07 0x1da435182f30dad 0x13d612184f48db7)))) (q (q (q (w 0x11ea3a3c9cf0449 0x1da6204825f14c2 0x172a3cdc0451025 0xb2c164804103c2) (w 0x4961a781248593 0x3da165c2fd0bad 0x2c405682d10346 0x172e3dd89388163)) (q (w 0xffe1f983fd07fd 0x125406b87bf0f6d 0x1ee41f683fe8f6f 0x110a1ffc80b129e) (w 0x3ce204889501e6 0x164424a860f0bad 0x1fd600187768f77 0xdbc23a85c70f19))) (q (q (w 0x212602289f49027 0x21b607f828901f1 0x299a437c14d0621 0xbac3524875822a) (w 0x6ee0dd88988d4b 0x219a43bc3c30969 0x122425b44bb8976 0x219e0ab8678896f)) (q (w 0x42441c94b0d69 0x1143d8868702ae 0x1bae3f786ea910f 0x1bac3f7c22f0a65) (w 0x19ac2c0864f0b46 0x11448485630d6a 0xb6c12981fb0a0a 0x15f4290886103ea)))))) (q (q (q (q (q (w 0x1e7c25683c305f6 0x14862b281750a52 0x1594294c7f10235 0x7d417d88c705be) (w 0x243429084950ac6 0x2432375c2fb02ea 0x2ea0bac2fb02ea 0xb7c080847d0aca)) (q (w 0x148428e817503ea 0x159436c40bb85f6 0xb7c08080bb13ea 0xbec022817503ea) (w 0x2ee375852108fa 0x5d60fc80950499 0x7d649b893b0965 0x28320fcc85b0f71))) (q (q (w 0xe2c278424d8516 0x66426343838706 0x24843604199833e 0xe2e02285c2833f) (w 0xeba26fc63709bd 0x17340e2451d8c16 0x145441788228a43 0x10419385f08dd7)) (q (w 0xd24207840512d6 0x12e449a83af0706 0x18241b7891f0f92 0x1cd431085810c76) (w 0xe0e0ab8686864f 0x54c0ab85350ce5 0x208e4b182228be3 0x44c240813d1005)))) (q (q (q (w 0x11d4221849f08a2 0x110e204889508f6 0x127e1f681650ff1 0x11ea401c4d71101) (w 0x2702417c409022a 0x141c37f485b810e 0x2206035801090c3 0x108c07c422d845a)) (q (w 0x1bfc17986aa8847 0x5dc27c891285e7 0x23341bf81cf0356 0xc18a833507ce) (w 0x158c0d884bd09d6 0x6c62b181b109d2 0x13f42828531110d 0x174c323820f036a))) (q (q (w 0x1fdc2e1871f00ca 0xd7c35a8677077e 0x10b40c28315066a 0x12f402284e909ce) (w 0x8b4344418589ae 0x170c39d8045085b 0x1ad4274c04509cf 0x13ac0d6894b104a)) (q (w 0xc2b181850e1e 0x7c41f584e8904b 0x2094043801f0d6a 0x170a274c563030a) (w 0x1fe40a3842d885a 0x14e4155897910d6 0xefc0d5801b003a 0x73c42c804507d6))))) (q (q (q (q (w 0x158c25e81b1030a 0x6ae274885b0d6a 0x216c35a80450859 0x6ae0d5873b09d2) (w 0x51c04983eb0ff1 0x13ac18d81ad085a 0x6ac19a801f0032 0x21640e786b500c2)) (q (w 0x1140c284e910b6 0x1862b184bd0006 0x24e40481570d11 0x61615680450f62) (w 0x282411181c70095 0x61435a80870316 0xbc407982b88097 0x55c332870904ee))) (q (q (w 0x1cd430a82930d12 0x263c04986ed008a 0x5cc0ca82ab05a2 0x89c128831d0046) (w 0x216c11181c70eee 0x114043818b1412 0x8b2049c04b0006 0x170c35a867f0d4e)) (q (w 0x1a120c2c0450126 0x55c0d5c6830392 0x6c444081aa8363 0x19dc35a8185008a) (w 0x24c334864d0b86 0x237a0c2c563008a 0xaac0bc82db036a 0x8c3bb41ab808a)))) (q (q (q (w 0x14ba0d8c0030036 0x94c0d882ab003a 0x760258003030a 0x13f428287ef0705) (w 0x237c1e18665036a 0x5e40c4819105ca 0x1ad425e82ab0356 0x11438f86470cee)) (q (w 0x1cec3a882ca830b 0xb4c33288e1028e 0xc02282e50ff6 0x4044a041898cee) (w 0x64628182df06d6 0x6ae0da84a5041d 0x11620d8c5c30ba6 0x6c416f81010322))) (q (q (w 0x18842d286770d6a 0x740c480450e6a 0x6262b184bd0126 0x14cc16d82e502bd) (w 0x57e022850509f2 0xf0c0af81ab09f9 0x39c01183bf0782 0x740c481850036)) (q (w 0x170c38f85d30c8e 0x12c04986b50cee 0x762b184bd008a 0x11400e83eb09cd) (w 0x40402f86888097 0x19942d282e505be 0x1642049c0450e6a 0x24c0afc73b0be2)))))))) (q (q (q (q (q (q (q (w 0x89c1ca837f09f2 0x12c3f285450a7e 0x7403080030d6a 0xfac1ae88848097) (w 0x24e0a3873b0fce 0x202415689790555 0x28240e38185808a 0x62c1118243044e)) (q (w 0x21c00187770046 0x74025885b0126 0x1c9437a401d80c2 0xf0c1f6854b127e) (w 0x1a72025c01d008a 0x1542030c6ed12fe 0x43c4d2888d0986 0x9dc15b80f30076))) (q (q (w 0x13841cf845b0022 0x1a743828409045e 0x2c14986fd0dda 0x119430a85a50582) (w 0x19342e185d30bda 0x1a72049c0450cd2 0x1ad404980f382a6 0x152c3d587428127)) (q (w 0x4243464189828e 0xdac537894102ca 0x7404087e70f4e 0x11fc1ed41918d2a) (w 0x1c9439183210712 0x64449f8697112a 0x119430a86210312 0x1141d186950d32)))) (q (q (q (w 0x14ac00e80810116 0x13e412389da8313 0xdfc4b78047039e 0x29bc00c839502ca) (w 0x1f9c3d383bf0f6a 0x11e00e80810006 0x11c37681550de9 0x11402580930312)) (q (w 0x113c2214047897a 0x169430a8621112a 0x12e37686f5117e 0xefc3f2831d06d6) (w 0x24e00e83ef0102 0x1f9c29a839100c5 0xc1f7809302ce 0x7402380290102))) (q (q (w 0x24e2c5809a80c7 0x13fa0aac3ed02ce 0x21a40138469085e 0x5d412581a1005a) (w 0xa40aa80e70136 0xc7402541758102 0x39c12581a1004e 0x18c0aa87e506d6)) (q (w 0x11c00e80810052 0x12c0f7897c8097 0x89c33282e50fca 0x5d40b08147008a) (w 0x12e023801d00c6 0xb7a0c4c84b0fc9 0x25c0c481fd03e6 0x5d40b0896f0096))))) (q (q (q (q (w 0x74040802900c6 0x9dc0ae404b808e 0x8bc270839f07f6 0x17b414986fd0e0a) (w 0x1fba0aec0450b86 0x1c140ae84e103da 0x55402583c3101e 0xa4031871f0c8e)) (q (w 0x204022804701de 0x11e2b186b5003a 0x89c508854b0309 0x1ddc0118a130446) (w 0x11c0c589830006 0x261a011c01d0102 0xfb4061870b0632 0x2824001870f0046))) (q (q (w 0x62c4c185630446 0x8e00e8081008e 0x29644bc82bb0555 0x88c508802301ce) (w 0x11c0c58a091426 0x13ea00ec01d0102 0x170a011c89d0402 0x116c34d4047845a)) (q (w 0x7643e2404b8da6 0xaec06240638d3e 0x31621484228187 0x10e203cc00300f1) (w 0x1d8a077c003010a 0x1fe41fc84b311de 0x51c00283ed0ac6 0x164432085650bae)))) (q (q (q (w 0x204014809282ab 0x164538408187da 0x2403e858b0132 0x51c1f681550102) (w 0x1662c885d70c82 0x13f203ec1730f65 0xf7c257408192d2 0x155425d40938962)) (q (w 0xdbc2cc87cf0c5a 0x1943cc415586e2 0x4fc03489c682bb 0x5941ff40698286) (w 0x4dc02d894282c3 0x12c440583f30f6e 0x228c4f24137892a 0x2044c8898082eb))) (q (q (w 0x18ec4dd418583a6 0x12c20c4c5810ede 0x162c1ce419188ae 0x6860b389dd1396) (w 0x43c40a80a508f5 0x198a0d5c7350c42 0x6c627181870486 0x766010801b0e5d)) (q (w 0x5020f7c4d31255 0x1994396822702ba 0x19d41eb415d8b86 0x7f60bc89ea83e7) (w 0x83e0e380bb10a9 0x51620580db0289 0x14e1e080530eed 0x196a116c8e308a9)))))) (q (q (q (q (q (w 0x21ec402856d04f6 0x88c26883be8487 0x7ce0f984dc848f 0x2332123c2470a89) (w 0x63c4c1424b8666 0xc86462858c85a7 0x19c2199c539109d 0x101c2a84335862a)) (q (w 0x18fc2c785ef04b6 0x14b428988330c7a 0xfc00781eb033a 0x257410988df069a) (w 0x160431985c30ba6 0x27b41c386690c9a 0x122448e425b8972 0x51c30b85d686bb))) (q (q (w 0x8e40ab882886e3 0xe5625c86188723 0xe7623f84810bc1 0xf5e344806d0dc5) (w 0x3f414280190069 0x34c34e40198896 0xa161f583bc806b 0x13ac1ac83e703e1)) (q (w 0x150c41c849a86b3 0xf7e3b085dc87b7 0x1fb21f3c0650281 0x27c438143fb8dd2) (w 0xdac37e81b503a6 0x11419d80870782 0x21c19d87f487ff 0x14ec32e8704880f)))) (q (q (q (w 0x1f34203884d0a0a 0x141ff881f044e 0xcec04383bf0786 0x21ba1ffc121008a) (w 0x205440882991402 0x1c9c022871f0bd6 0x20440328777063a 0x4040e987030fae)) (q (w 0x45c35786c50dfa 0x1142b080ef0012 0x576172815c880f 0xd12205c045118e) (w 0x108e3bb870f0aca 0x16940a08065116e 0x14080840b0e6a 0x102e02284c1000e))) (q (q (w 0x1a7437a85cb0d11 0x51c0a4814f0296 0x45c20581498d5e 0x102e2a787ea8297) (w 0x1bb4214c46b0d89 0x52c37e85610ac6 0x11408081170292 0x1fac1d085b48297)) (q (w 0xf04362831d01c2 0x14402786ed0292 0x242b08119010a 0x10a2027c1010c3e) (w 0x10dc3f88009003a 0xe86022804f0202 0x12f439389250e05 0x89445a8179063a))))) (q (q (q (q (w 0x11437e808500a2 0xffc1d086ec80a3 0x14602780510012 0x50a1d0c8f50441) (w 0x1141b1442980ca 0xd8e02282e50742 0x22d21d0c7931161 0x66443284f706d6)) (q (w 0x1c0c39384b9063a 0x262c00480390742 0x160413b86330c76 0x1bf425e88090cca) (w 0x1d9c11381790316 0x80c1608221044a 0xb62110c04506c6 0x21c004814b04d6))) (q (q (w 0x8861b18221010a 0xa8a16cc36305bd 0xdac16d825307be 0x88436283630782) (w 0x207c10c81790202 0xffc37680250296 0x13c45b861f05b2 0x52c40f82210432)) (q (w 0xb640a5874705b2 0x89c22088c6804b 0x21c004821f02ae 0x1e9404186891406) (w 0xbf4357404f808a 0x1bd4391881113f6 0x3f40a3844d08c2 0x34c376869d0162)))) (q (q (q (w 0x2c602280ad01c2 0x51c0a880f70d39 0xa8c2ee85a50852 0x94c46880ad0162) (w 0x1940d188c705c6 0x6940bc80830d12 0x1e9404380090296 0x13c0c186c51406)) (q (w 0x9407086ec809f 0xbe41ad81490ac2 0x9ac0bb86c503ee 0x52c46382e3114e) (w 0x21c0044025809e 0x5dc0fb87a31386 0x9402788a705be 0xbd40a480508163))) (q (q (w 0x207c02781f702ee 0x9402840fd804a 0x5c07b80f28297 0x52442380090042) (w 0x9fc141814b028e 0xb6c3a3804f02ee 0x8601280b101fa 0x8f4344815700a1)) (q (w 0x94058881f0042 0x11441687028043 0x13e113821e804b 0x262403f87650d11) (w 0xb94420818b009e 0x13e16f8045000a 0x14602788c70011 0x1c1419384f51075))))))) (q (q (q (q (q (q (w 0x193c2a683950ad6 0xdbc27882530cd6 0x1142c0863b0972 0x15dc52f86ae8163) (w 0x1414058870905fa 0x9a4371836f09e2 0x1884028804f0012 0x154c2c0863b0e6a)) (q (w 0x193c37e84b90a9a 0x11412980210cd6 0x12f401088bb0e06 0x1c444ac8184809f) (w 0x1c2405887030f2a 0x2042028c0210dc6 0x103c0e087d700ea 0x25ac2a884f103ca))) (q (q (w 0x263438184b906de 0xbf40e686af0306 0x1604327863b00a2 0x1b8c10182c10cd6) (w 0xb7c4538039097a 0x1bf4010825311aa 0x13e1718045009e 0x229c16f82fb02ed)) (q (w 0xbe44bd856e80a3 0x229c16f817705ca 0x2c602280510e12 0xeac1c083490be9) (w 0xdac1be8555075e 0x7fc0fb87730e7a 0xd24009832e81fb 0xdbc3e483af0876)))) (q (q (q (w 0x171407e8703004a 0x9ec158859702de 0x197c151829d0162 0x170c38f860b0bbe) (w 0x130401086e30e6a 0x194171825303be 0x5e417c897b122e 0x7dc10f818d0d8a)) (q (w 0x1c22058c04505be 0x3f601086e3100e 0x8f41208a3d1135 0x13bc07e82db120e) (w 0x18ba07ec52b0d5e 0x1d432680d90b36 0xe4408878d102a 0x12f426082d30012))) (q (q (w 0x1b14389897d0a06 0x94c0bb897904e2 0x231c113823d0482 0x3f4381898105b6) (w 0x1b8c3eb81010d5e 0x74c0ae80450042 0xe602287d70202 0x167c50c89610e7d)) (q (w 0x15c40f5823a81fb 0x1c24181848b04e2 0x1dd4187819b01fa 0x16cc2d886610bd6) (w 0x26040a0804d05ca 0x1c14457824500ca 0x22c10187d70072 0x40435781d30042))))) (q (q (q (q (w 0x245c0bb4039808a 0x1360e988a71062 0x1440bb80b10e11 0x1460e988a7009e) (w 0xb8c04485631081 0x2314120804d05be 0x74c0108051009e 0x1140ab85ba80a3)) (q (w 0x2cc004807f0d12 0x144024810100ca 0x89c0ab84ca8117 0x840328089103e) (w 0xb6c17280510202 0x11434481d30116 0x2408b80388113 0x144024808900fe))) (q (q (w 0x1fc03d80088073 0x1ee29a80348093 0x1f2437e84210ebd 0x1ec36284050ac6) (w 0x1abc089858f0bc2 0xebc24787fd0026 0x18242d287050dea 0xf441e583cf078e)) (q (w 0x160439a8a070356 0x114381836f004a 0xe4371806502ae 0x9140c8880e80f7) (w 0xc844834089828e 0x141c21281b5009e 0x3cc08b860f0e12 0x2612045c0450fae)))) (q (q (q (w 0x5dc3eb826905ea 0x12410b823d0482 0xf3404586f48163 0x941e180890e0a) (w 0xe4371870300ca 0x1ec34480b10092 0x1f2420b87228113 0x44c2c7839d0bc2)) (q (w 0x16941d781410026 0x1dbc1e483c50c12 0x19401285810e6a 0x1b8c01c870306de) (w 0x1ec3448049013e 0xcba045c0450112 0x4c3e4843b064e 0xdbc2c08609075e))) (q (q (w 0x4da058c0450dc6 0x14ac243870905fa 0x2c41c483dd0bc2 0x166c0b2860d0c02) (w 0x44c35785950b1e 0x50446583490026 0x1dbc30485a5075e 0xdbc01285810e6a)) (q (w 0x27c34486e30e06 0x22404580450dea 0x19403d86890092 0xaec0bb40258072) (w 0x1a7413582ab057a 0x33407080d50d8a 0x1abc0a481028093 0x2e426c80bd0bf2)))))) (q (q (q (q (q (w 0x151c20184190e0a 0xa6c26b85510a9a 0xc741da84c9098a 0x214043800900ca) (w 0x1ee069869d019a 0xb7417281570855 0x10443d04089808a 0x224382846d07c2)) (q (w 0x1a2410b807b0772 0x34c34e84070106 0x193c31885650d8a 0x169438f85eb0cd6) (w 0xe1c282836b0e6a 0x27b42c0863b09e6 0x1bb42b086fd0972 0x21404380090092))) (q (q (w 0xe4381821b038e 0x1140128021036a 0x11cc0ab814080f7 0x169403d82530aa2) (w 0x19ac39a89ed0c9e 0x1bb42b086fd0972 0x6d438180650092 0x1a24010821b038e)) (q (w 0x21404380090106 0xe60228039004a 0x1a2401c81570edd 0x11403280250106) (w 0xe624881da804b 0x1f843e3865f1039 0x16ea024c0450e3e 0x23da03dc04500ee)))) (q (q (q (w 0x1fac3494085808a 0x55c0a986728113 0x2c608781448117 0xb2207ec8210755) (w 0x40e0cd825f055e 0xc420a2c23f12e5 0x114299414b808a 0x576022853082a3)) (q (w 0xc320bcc0450945 0x1142d44183808a 0x68e0228722831b 0x17da0d2c045053d) (w 0x11433541cd808a 0x77e02287e283b7 0x228a0fbc0450cdd 0x11439241ff808a))) (q (q (w 0x87e02287268433 0x1f82110c0450e41 0x1140b6423d808a 0x8fe02288de82db) (w 0x1d62135c0451455 0x11451b427f808a 0xa7e02288988537 0x286a11ac0450469)) (q (w 0x1144ef42c9808a 0x156022805485b3 0x217dc0451459 0x1142e74001808a) (w 0xc36022867c8607 0x42187c0450f8d 0x1144044011808a 0xc8602287488623))))) (q (q (q (q (w 0x287a193c0450c55 0x11418f432f808a 0xd6e0228810863f 0x180a1b1c0450849) (w 0x114469437d808a 0xe26022838e8703 0x12da1c7c04509c9 0x1143aa4395808a)) (q (w 0xebe02289528743 0x11a1dac04510a1 0x1140dd4047808a 0x56602281588377) (w 0x5520bac04502e9 0x1140c44155808a 0x6ae02281aa8313 0x96a121c0450485))) (q (q (w 0x1141ae425b808a 0xb1c0f08452808b 0xabc14b859705d2 0xa5e2d385ed0562) (w 0x692163c2b30621 0x147c4aa435d84be 0x1ae21dcc57d0af6 0x12e44df43c586c6)) (q (w 0x1b7436f83c78fa6 0xf161e286c08797 0xd460a8835102b9 0xeba1e6c61508c9) (w 0x93c22543af84be 0xf361e68892879f 0x1a3a1eec15b0d79 0x10cc32c43df82a6)))) (q (q (q (w 0x53435043e18632 0xffc43983dc87ff 0x31c09589d887bb 0x17404789a087ff) (w 0x219a047c033083e 0xffc07c43dd87ba 0x1f4a1ffc05d0faa 0xf741ef44058c12)) (q (w 0xf7e0b289cc87bb 0x12ba203c7bf1365 0xe6c2be441791ce 0x9fa1cdc2fd0fa2) (w 0x5fc11f441980d6 0x18dc14a89d6884b 0xac42e0859d0ca2 0x42403d4295855e))) (q (q (w 0x12542a54429829a 0x1eec320442b8bae 0x4c41418a0e885b 0xb4c004413185ba) (w 0x10be4fd86f485a7 0xce2219c45f08c9 0x19843c644398916 0x141c1e3443b8d66)) (q (w 0x110e0f281c48883 0x542118c2310831 0x45430e44198786 0x12cc2a544558e2a) (w 0x1a04510817888af 0x11662b086fc82f3 0xc4207ec0fd0759 0x40c42f43ad8532)))))))))) (q (q (w 0x10ca22dc2ed0b0e 0x55c188445f81c2 0x11ae31987d288d3 0x1002236c2eb14f5) (w 0x1d441cd84b10a6a 0xe6e24a87bf0c1e 0x502239c5730959 0x26da089c0710226)) (w 0x8e4234447f85ea 0x1cbc418819288d3 0x175c0b0808a8327 0x243c54b0903)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1035928529945018465),(8,1950085030084870158),(12,4381532852081048213366829793575056),(14,963884132261617799),(16,113812004266154),(17,76171182131347187381174413),(18,12550791311),(22,6752269527285920596103),(23,65289410570967669760229511),(26,10200997911),(27,435805674616520401644369838214),(28,76473192207307015183794383),(34,58829241442374),(35,3154378769),(36,563000534983204890),(37,10552618576337215291479),(38,1058448728514576526),(39,1035930730377855130),(40,129205167055002),(41,1053956125547126926),(42,1080990366688133217),(44,113811735674913),(47,1288055334098911249),(48,188030850891864),(49,86447494099212237502341152),(52,14352854951277199802385),(60,8634008573885799587975),(61,43433863675930),(62,131953543487632),(64,9298240006267967348906),(66,43433863675926),(68,856740954015589664296890794010),(69,10201727009),(70,2515296122368783587787465577086982),(71,68007981018575742002372745),(73,1013430876330262681),(88,12766687287315572318227),(93,1139534413333717165),(96,527418073891008798754985894024),(97,55315034689386229911437448),(98,7859263322892843270280),(100,465519862336850895076083253388),(101,995394484165582994),(107,1139534415279661201),(117,113259898847265),(118,963870386218524806),(119,8486434621845811880075),(120,188022327394326),(121,1245217),(126,100948516049636716015927310),(129,777458383419313632872713560110),(130,16913440985),(133,139104395993293),(137,157235464634379),(142,12483526811),(143,581901340000755290431814746247),(144,12483518599),(145,70730646913613844503167147),(146,47189460052425859396275059923991371802),(151,8117288054694178029595),(152,66497856896849516015362202),(153,9335137998015013798062),(155,626470204061668936626499461265),(162,1085496714558021798),(164,113811198804001),(165,175925618933792),(168,1657386792527724592),(170,309515840455367095464182824966),(172,53332488609809),(174,1657386792527921200),(175,16174415905),(176,123709487816849),(182,13578424996245335941165),(183,222104838832168),(184,1139543212312354989),(186,792299458421976331781299970054),(188,106394770293986003725320208),(190,1058448727910498350),(193,175925887434784),(194,9298240006267967332527),(196,62871780058454819286024214),(198,4612172457770182328380),(200,1085491219214500000),(201,71032878246906568029356166),(204,1612345298024603689),(207,1053968768856514614),(208,1085491219147202705),(209,53332488683552),(210,30790016974870),(213,4966318099),(216,8892371099300633370793),(221,481918149437284378),(224,17531121683048928624328710),(228,1666390692912095282),(230,391858252860178502),(231,1085496717980688557),(234,1058470171138973835),(236,1058448728514551943),(237,420),(239,32438948806682),(243,12322861933837510909966),(244,1058448728716075162),(247,8892389116445774422183),(248,8892384612298606108870),(249,1139543212648005808),(250,1080992018774425760),(251,56630755123279),(252,8892389116998886039767),(254,8633913992795529773095),(255,1441184319908610073),(256,138554573168781),(263,1139534413333651629),(268,53332220182560),(270,788223404620783751),(271,58830784872486),(272,53332488618016),(278,29319734988387194905903110),(280,508963386433069073),(282,1441182120080048145),(285,33851841631294956146851856),(286,32989308665882),(287,26391433527334),(289,123617277250579845555224608),(291,72845455409661261185933454),(293,1085494517682487497),(294,139102986379445),(295,14832787611),(298,146093548989188213653976989702),(301,307042076919425948391274004518),(302,369335855334293518),(306,1049465170840576134),(309,436899747228770336),(311,56221839838157080735432850),(314,8670983143871089336523),(316,14020966716625668972576),(319,463901001410535438),(320,1139531664017686696),(322,1085491219147604110),(326,1504317179809054734),(330,7505377955900079331787967618801708),(331,1072173342002614473207792746519),(333,53331481591834),(335,32989308600346),(345,12215058489),(348,2103172047373022330904),(355,100065759068192),(356,3948067150369521066031),(357,1139514622124163105),(361,71032915140390865211629706),(364,32989308706842),(377,1135033560404377661),(381,3959685142),(385,463901001343385614),(389,96768433111086),(390,1441251946517626912),(391,6174687258),(392,3758489632),(393,3283907800872843280408),(399,68726658097231),(400,264937304471315608136763785234),(403,1441184320109936669),(404,8892389113150259781839),(406,12027736552154121953286),(407,1441231049622675488),(409,72846525437937515333279914),(410,1139543212312625357),(412,190221686333466),(416,72846304045474638944657577),(424,911158025053400114022767263788),(428,8892384613949349945512),(429,2147721230),(430,32439351566358),(433,59380809195562),(435,2147663886),(436,65289669010057027776749704),(438,7969961829224621981831),(440,1139534415279620129),(443,32039633637626512138633243),(444,1277979),(446,53330273632285),(448,1745010702),(449,131951059927073),(450,1630361895557636173),(452,1657386792527667271),(453,432),(454,27179311110),(455,7785300018),(456,68727060520977),(458,8634112172063478898702),(460,132505983885488),(461,9335065914028267380889),(462,213311766110280),(463,1441214006924009504),(464,62126433763345),(467,4026925088),(468,4026990624),(470,247724370401951767),(471,481917599413035034),(473,14027415695),(474,3959685134),(476,9335137989766931775669),(477,932356183070220359),(482,8634004068082114805802),(483,59380809392170),(485,8634112167667311427626),(486,5906292758),(487,8154433776309922652310),(489,71031291808897980798419078),(490,13356005721448724906026),(491,13825605647),(492,1085468127255675049),(493,1139543212715114672),(494,12214255649),(495,123709554925713),(496,8154420248466060157078),(497,6936818045462168944774),(498,1914056233065988110),(499,157239759601690),(500,76471457997153916479946886),(504,1062978719844016334),(505,123709286916241),(506,9335137998015013716113),(507,123709555318944),(508,123708548259985),(509,596758736424455113903668060365),(511,557121380504172481232485064840),(514,335),(515,74055008477140435644711064),(517,47832447057946),(523,1013428677307007133),(524,1657439569421631536),(527,123709890822301),(529,70730646882075450824278150),(530,463901001410535466),(531,16443400338),(532,5301985309),(533,139103053217825),(534,139103053250593),(535,16913268829),(537,47834259308566),(540,1558314196385636378),(541,563012083009683516),(542,1378133375638200343),(544,563012083009773610),(545,10994750418568285085706),(553,175925887369248),(554,369335855334293526),(555,972891879459979297),(556,1761382),(557,792376530431646556752827498528),(558,119311441690777),(559,47834259308599),(562,428),(564,7583760401),(565,359),(566,172627285393437),(567,9298240005716868702286),(569,9335156013512968044752),(575,842272646657949843),(576,123709487775777),(579,14429650977),(587,139103053611165),(588,76473450484245341574242449),(589,1139540462124204220),(591,1013427028039540881),(592,1585335794821431328),(594,9664061455),(596,113260167282721),(597,62126165450784),(623,1837530227665338408),(624,62126433886240),(634,132503232192687),(640,76171182131347189663367340),(646,1630361895893065770),(647,30830486416546749686562822),(648,1085481322938507406),(651,9335137998015013961908),(652,113262180548635),(654,1932087675817869326),(656,14905446625006609326090),(657,8855504637148823773366),(658,12618036865013211848759),(660,8486466158036574757010),(663,8634008563437687357575),(666,132506251927705),(670,8892380109248801398926),(672,100616656707630),(677,15033630753),(685,824256598410469415),(686,134706013634740),(687,9335133493863080427692),(694,563013732679901244),(703,2147696662),(705,28723617905),(706,11806479219253095694365),(707,1441220604195176480),(708,76171182126842490523484202),(709,1013423727491358865),(710,103916399558813),(711,213856219643910),(712,10470162465),(713,216055242899462),(715,213308745809960),(716,222652312666118),(717,224851335921670),(718,224853617901608),(720,3449143),(721,3481969),(722,3514655),(723,3547451),(725,1134986279256711183),(726,3514653),(727,93469629595694),(731,8633923006042299809964),(732,842269899086766219),(734,103366643605651),(735,123159127375905),(739,3416411),(740,3186987),(744,131953543487662),(745,3547439),(746,569517707961641409315949715604),(747,10470228001),(749,3416379),(751,3547447),(753,104580717121460848860282896),(755,13208332681418425950255),(756,68725986951200),(758,3547457),(761,3318087),(762,222656742391880),(764,224306009833544),(765,76171219020333936612565192),(767,76171219020333936612573384),(770,32039412254177976394047494),(771,1139543212648267957),(773,3514703),(775,139103321661585),(776,3449175),(777,413),(778,3514711),(779,1139534415279685789),(781,13356005721448725102666),(783,1040445325121503367),(784,3514715),(786,1288077326143455257),(787,113259361976353),(788,3514721),(792,3449191),(793,3481959),(796,3416427),(797,3481963),(800,15033663521),(802,65289927079803932852248712),(804,138553498763357),(805,238053864243226),(807,3449203),(811,1558304300781395994),(819,9335137998015013806255),(822,1288077325875019805),(850,927827290380279867),(851,14362001441),(854,131951865233441),(856,138548935098401),(861,117659959230487),(869,963872585039691799),(872,104580717310647218790326330),(877,138550948626493),(884,8892384605152250298575),(885,9335137998015014084814),(899,10552672619530864033806),(902,11142914397690499817514),(903,1053956125748215946),(907,157242645815318),(908,102816283074587),(909,123157785346075),(910,3481903),(916,995409880751382726),(917,116562259992721),(918,3547423),(919,1058448728514674830),(920,11142297321521979711530),(921,139104395690157),(923,1288131758478589966),(924,1040428282691068039),(925,15033565217),(928,1139543212648317130),(930,1139513522008596634),(933,8892344074404871397580),(934,76472675635408810423017624),(935,1013428127618302105),(936,1139534414675706009),(937,139103322218696),(939,1292580927314640918),(941,1085463728806281351),(942,968388282987126926),(944,235851083235354),(948,3210066767637171748890),(949,932347939015483531),(950,76171219020333934464827560),(952,8892344074404670046384),(955,1053956125546889354),(956,968388282986643591),(957,102816753819802),(958,1013427577661161624),(959,1918659564040838266886),(960,32340684347767820887670790),(961,11142315338119445266446),(962,455612715245090992391564951686),(963,1892438),(964,835670),(965,111834272426525270594928690),(966,416),(967,157235464585233),(968,132505379938511),(969,129207784136843),(970,129207784038539),(971,1139543212648317098),(972,1058448728581857422),(973,32439284351002),(974,1859767),(975,16443449524),(976,7933045819780329840787),(978,96218677321870),(979,1085481323139809415),(980,481918149437308975),(982,9335151511563211866284),(983,1085491220020134095),(986,1085497268005109960),(988,123709622509772),(989,1139534415615197217),(990,26391433445390),(991,123709823721632),(992,130307833176253),(993,819734300642893839),(997,68725986967626),(999,3099408829990284967942),(1000,1139534414742790297),(1001,424),(1003,1277985),(1004,9298244509318241820880),(1005,1288061931168702486),(1006,1558314197057093658),(1007,114363102093451),(1012,58830449360938),(1013,1288077325875019802),(1017,190221686227003),(1019,1053956675907190982),(1022,1288072926284955665),(1023,9298244509318241714380),(1024,9335151511563212128460),(1025,1612416773058781282),(1030,132503030833198),(1031,1835041),(1033,58830046773327),(1035,373842204814802950),(1036,1360149213027319846),(1037,1085494515534741673),(1039,792729753094414482),(1041,8892393593657189851278),(1043,355816809846669344),(1044,68723436552224),(1045,190223900885021),(1047,190221350682683),(1048,1058448728514699406),(1050,9335137998015349202993),(1051,132506990485703),(1054,1139543212648267988),(1055,1540287703248658454),(1056,103916064104594),(1057,842273197286178962),(1058,96768432914478),(1060,6174728218),(1062,1062978719843836079),(1063,8597218666330316988586),(1065,97318390079534),(1066,1139513522277163178),(1067,188022327394323),(1068,1085496717980852429),(1070,1441214007192444960),(1072,9298194903193631940710),(1073,846779546498138282),(1077,8892344070006086434985),(1078,7969808679346279465096),(1080,12322934004626561294353),(1081,123705595469969),(1082,12483526683),(1083,1013430876934242385),(1084,190221686292539),(1085,224857711607857),(1086,1288077325875019790),(1087,114363101986891),(1089,128104447197230),(1090,9298244509318241714379),(1092,1139543212648243404),(1093,1288077326143643680),(1095,9335133493863080468652),(1097,188022394642454),(1098,188022394642502),(1099,70730462446173659377959064),(1106,222104838873135),(1107,102816485294234),(1108,1049465718582927530),(1109,8670987631525918793884),(1110,1504246261309030447),(1112,1058449279075868826),(1115,8486322025257252274310),(1116,1085463728604979342),(1117,8670987641421523443850),(1118,1013430876330262673),(1119,3506273),(1120,932341891634348177),(1121,1288061931168702478),(1123,103366643761299),(1127,134702389682322),(1128,98416425255046),(1130,842273197621723275),(1131,70729023460506175280332935),(1132,31131758528153741401669642),(1134,164380478373928),(1138,9298244509316563935374),(1142,1049465171377447046),(1143,1035947225669755014),(1144,129207784546474),(1148,1540279456911474743),(1150,12322934001327489499150),(1151,68723436568618),(1152,164378196393990),(1153,56826413423925238221193362),(1154,842269349062525062),(1155,846779546095444138),(1158,139104060145844),(1159,9298244509318241452204),(1160,1058459174412042378),(1162,6862977020473640075402),(1163,842269349196808334),(1164,1085495068646342832),(1169,623994626140594960057253593254),(1171,1053969871657287846),(1172,792729753027223687),(1177,1139544862318485692),(1182,76171219020333935337275560),(1183,123159664853081),(1184,190221350682650),(1186,941344690761965702),(1188,1085491219280551951),(1191,1013428127618662560),(1192,927841582420713487),(1195,1892406),(1197,23575750664013640577925126),(1198,1612347497450889254),(1202,579425459516324627911827079302),(1205,1630361895557521450),(1206,1035945026109628550),(1207,10470252679),(1208,85772310077578),(1211,1139543211641249949),(1212,842273747646120104),(1225,842274846889312426),(1226,1139513522210095258),(1227,1008919573410086987),(1229,126456051392551),(1231,28455182449),(1233,1396163716999208998),(1234,6125438744705404038538038238920710),(1236,1819518574713471015),(1237,118207768879242),(1238,222654258888719),(1242,747805852612901954708832616486),(1244,102814874558598),(1246,1058442681200550027),(1250,824255500577259655),(1252,6510051384),(1253,1013428677307007121),(1256,213858702778378),(1258,1013430876934668495),(1259,13726043990878331502642),(1262,123709823328401),(1264,563012079788089376),(1265,108816532138533191453835302),(1267,1085495068646301872),(1271,13429788193594314154028),(1273,123323641973908741550309414),(1275,234214121812410383),(1277,16912228445),(1278,932341891634348167),(1279,96768164479022),(1280,3288653839),(1284,932341341542989959),(1285,222654258962447),(1289,824254950418817166),(1290,15704318051),(1291,1080943082922696719),(1292,139100906021032),(1294,132503030800430),(1298,131951865233435),(1299,307042983687456023622700843014),(1303,121509860958346),(1310,134702188298408),(1311,102266795638811),(1314,128655344123947),(1315,68723436544032),(1317,8154420235271450837128),(1320,9298244509318241558704),(1321,129208052473995),(1322,1558304301452484637),(1323,190222692925451),(1326,13208350699117684908079),(1329,1499222),(1330,1058470170803527819),(1335,8301998717852187885720),(1339,100953792367916138141245487),(1340,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2499736,get4 s2499736 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2499736 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184c2f5885d0e09 0xe2c03b80108913 0x1c14371848f845e 0x50c505813e8923) (w 0x43c007850e8947 0x15fc21984510076 0x3e20483cd06ce 0x1e5a01dc6eb0c0d)) (q (w 0x185441f41d783ae 0x44c4e8839c896f 0x8640d185a50792 0xd2c02243c988ca) (w 0x1bfa022c49d073a 0x11c40f3449d863e 0x566232860b02b2 0x22b20f3c03b0a2d))) (q (q (w 0x6bc07d4405880a 0x2f423081630c8a 0x1e0c4fb823e835f 0x1c02238c7d30e3a) (w 0x23c1ff44bb8972 0x119e233841e87ff 0xf0c232860b01f9 0x26c047809881fb)) (q (w 0x24a047c3ed0b16 0x24e0b1841708ce 0x1c002811707d1 0x26e23e88488133) (w 0xdf20b1c7190751 0x7bc0a2414f829e 0x7be156814a828b 0xe9a1bec107053d)))) (q (q (q (w 0x8e434443e98db6 0x1d5c3f54467874e 0x3841b344c381c2 0x134613082a28997) (w 0x25ac27881e50381 0x5643c741c186de 0x11ae235895c82b3 0x184c2f580f30295)) (q (w 0x8bc4e286b489a7 0x22e2269c4d3044e 0x1e7445d44d780fe 0x1cda26ec0870006) (w 0x1cb414084950f76 0x125439b44e38716 0xa2c15d857b0116 0x1cb427182ab050e))) (q (q (w 0x124c09a428b8716 0xaec144808b0e6e 0x21c43824135850e 0x1c1c47f86c90d9e) (w 0x1194305838b0e5a 0x30c2c842878d12 0xa1c061c1470116 0x8c09a82ab04a6)) (q (w 0x1940bb828b0a02 0x12f4090807f002a 0x72c0da85650dda 0xe2c39680031222) (w 0x6c0c580870ac6 0x354339402389ba 0x12c188823906ce 0x9bc15682bd0116))))) (q (q (q (q (w 0xe2c396802302e6 0x1594376807f00ca 0x1374002801b0316 0x1b3c365883e8047) (w 0x185403185870d92 0xe2c23285eb0e5a 0x22c025c6ed0c26 0x5cc13782ad057a)) (q (w 0x94c47f41218aca 0x12c15686d50556 0x12c29a87368097 0xe2c39685650e0e) (w 0x79c09081770186 0x24440da81cb0046 0x62c0028003097a 0x21c03f801500ca))) (q (q (w 0x6e00d84dd0ac6 0x88c13781a902ed 0x30e26987048047 0x9c04880290ef9) (w 0x2462808315067e 0x162c24f85d707d1 0x1f41138091023e 0x1400189150046)) (q (w 0x15943ce85630446 0x2460c5801b0e5e 0x3c420488790d95 0x9c30a8621063a) (w 0x11f43a9802b08ca 0x1bb4048860f0502 0x1f40b982ab0aca 0x1400189150046)))) (q (q (q (w 0x62c00d872f0446 0xab415d80c28057 0xc48a80230056 0x140c5801b0e5e) (w 0xfac29d83f08057 0xd941ab80268123 0x18a013c4b314de 0x1bb41c5804b0e5a)) (q (w 0x9c0a38225036a 0x88c2b184bd0122 0x6c015872f0aca 0x13e43da40278316) (w 0xfa2025c2850f4e 0x89c01385350b22 0x12f4048804b09ae 0xac39785630446))) (q (q (w 0xec00d818b044a 0x88c11280910096 0x12f400189150046 0x1cbc002802b0ac6) (w 0x5d2011c18b0036 0xba434f813f056e 0xe340b740279052 0x4fc15b802b85e2)) (q (w 0x9dc01386910dae 0x17ac39683a70622 0x89c00586130716 0x8c07380cd0446) (w 0x9e0c5801b0e5e 0x1a7c1768115053d 0x6d401381530d22 0x1cbc01180e7044a)))))) (q (q (q (q (q (w 0x1d32013c18b0036 0x284c3df817705fe 0x22c21585d706e2 0xbec36a403b828e) (w 0x9c00189150076 0x1cbc01180cd01ce 0x165a00dc18b0036 0x21cc34d402393a2)) (q (w 0xe0c0ad81530de6 0x96c1e340278d5a 0x114422787ce8077 0x7dc20480b1039a) (w 0x188430a85a50646 0x1474232404b88ca 0x16b409240638646 0x68c11089c9074e))) (q (q (w 0x502048c109117e 0xeb4500829902c6 0x60a061c4650b4a 0x39e2ab82b504fa) (w 0x21b208fc58f0739 0x17f2090c0e90052 0x3a401741258b26 0x314209402f88c6)) (q (w 0x5dc19b8368818b 0x16e02e805b0636 0x2740d48565057d 0x51c014812101fe) (w 0x12cc39d413581d2 0x51c22b8147026a 0x58e0a38456826b 0x12d420f812b005d)))) (q (q (q (w 0x3e4063805a805f 0x1cec014812101fe 0x4d40b180e9005e 0x12cc320402f828e) (w 0x1bba017c147005e 0x9fc1ee405b82b6 0x1ad42b0856500b6 0x274032807f044e)) (q (w 0x1cec014805d012a 0x51c230845d0c82 0x12ba017c487005e 0x1cec2c88461083e) (w 0xbc1b081470116 0x1760b085d6805f 0xbc01480958a96 0x107c209836c8053))) (q (q (w 0x3e400280c7095e 0x51c240846101d2 0x32c257402f8052 0x118443680f9005e) (w 0x140a3848101d2 0xef2014c80f0052 0x51c259402f8e56 0x31e08a82d8813b)) (q (w 0xf74063814d0d45 0x183c0b086db0aca 0x6bc4a2405d80ba 0xa40a380e50c8a) (w 0xfdc20040c788c2 0x112a065c461028e 0x32c1aa8361018a 0xd72062c461028e))))) (q (q (q (q (w 0x334065c2d9060e 0x55c33d8115018a 0x22c2c880c70a6a 0x15941ee405d80ba) (w 0x164202ec80f00ba 0x203c1f6808b0126 0x1d3c39d405d80ba 0x272062c1470116)) (q (w 0x20c35a409d80ba 0x27604e880e81d3 0x25404e8461101d 0x1ad202ec05d018a) (w 0xd0c1e74095848a 0x1dec4e584af013b 0x17401481470ac2 0x2fc43680fb0066))) (q (q (w 0xa40a3800901ca 0xfca019c80f08c2 0xafc00480e507c2 0x51c2b284af0966) (w 0xcc40784610052 0x39452583f28067 0xa425784b30012 0x203c23080330062)) (q (w 0x31c2594033828e 0x118401985910012 0x12044078029028e 0x272c2c84029901e) (w 0x51c243809308c2 0x183c2c84033901e 0x6d438686b4817f 0xe2c42188d50ba6)))) (q (q (q (w 0x46429a81610aca 0x203c02e84870fae 0xa60198029000e 0xce17684830091) (w 0xde0b985d1006d 0x1f2a024c22f0f79 0x10c3f4405d86ee 0x71c35a40c58082)) (q (w 0x39648b86b4818f 0x1ad207cc8310d69 0xc7c371404d809a 0x163a07dc7030e12) (w 0x18140a040ff94ae 0x18842d2829b1282 0xc14081412188ca 0x4ae30888928207))) (q (q (w 0x26a209ac11708fd 0x37c07f41638bea 0x1024135839d01b6 0x114436a87170e06) (w 0x166445240ff8dda 0x184c2f5845a8353 0x12d20d7c78d0bb6 0x10cc22681390136)) (q (w 0x119430a8147112a 0x5ac3c2409b8812 0x1adc0a786a082d7 0x8841d28478829f) (w 0x53e0a786bc838f 0x72e03288b907ad 0x12642ae81730491 0x145439981f31266))))))) (q (q (q (q (q (q (w 0x114c41a8176839b 0x73417282ff0602 0xf244e88044839b 0x169408986c50e06) (w 0x5042bf81c708ca 0x642022c4650b4a 0x1b520e3c3fd02ca 0x158437686c51116)) (q (w 0x88e2b184650b4a 0x1bd2112c7290fed 0x14d425442458fba 0x8a075c0eb0b7e) (w 0xba4173803d046e 0x77c41383b505f6 0x1b14382825f047a 0x59445e4023822a))) (q (q (w 0x45406541df892a 0xa435380e10daa 0x32e111856307ba 0x50a111c9010385) (w 0x28c190424981ba 0x41c23687db04e6 0xea41d386af0336 0x169c23285a50db6)) (q (w 0x22f404541078716 0x1b3212dc1470126 0x6ea135c6c90da2 0x2502137c07b0d4a) (w 0xc46b427d932e 0x9bc35a827d0002 0x21d408e86ed0e06 0x9ac2d2873700ca)))) (q (q (q (w 0x159406584650c42 0xd8c1e5411d829e 0x40432b86e2829f 0xd2408f426b8002) (w 0x18541da889500de 0x47e10c81a308ca 0x934155426f8d6a 0x62c1ec81770502)) (q (w 0x9ac00181dd04de 0x68c23e89770e06 0x119431085a501fe 0xbec06d80df019a) (w 0x32c25e81e70dda 0x68e13e86f081bf 0x159437680df0e36 0x12f40f384650c42))) (q (q (w 0x28fc02240df8196 0x1b5406f86bd0d72 0x79c2328621023a 0xdf206fc0cb097a) (w 0x12f40f3411d85d6 0x45402241dd8196 0x1bd414984650c42 0x37c0ee86d50dc6)) (q (w 0x8540f782aa808b 0xb3c4118253044e 0x17b42d38065019a 0x1024311825d08aa) (w 0x1bb40da8115105e 0x145409987970aca 0x1b1425e874106d6 0xc5c1d887b481bf))))) (q (q (q (q (w 0x11f4201883d0896 0x4fc3f9847b019a 0x1bb42f285a50c42 0x6d408a8769059e) (w 0x1454444836b0f2e 0x97c25e874110b2 0x11406586d501be 0x13c40d5808c81bf)) (q (w 0xbec1da800d0fd2 0xd4c21b8312811b 0x105426280ff045a 0xf0c3c8831d0432) (w 0xdac1ba83bd0782 0x18843188639011a 0xa6c032800d0b4a 0x119425c81db0f1a))) (q (q (w 0x1c0c08a83b505f6 0x1bd429580cb0dfa 0x1b5406f80450ad2 0x340258a62808b) (w 0x1b8c38b86c5076a 0x12e23285a50dfa 0x8c371408d8196 0x11404682930047)) (q (w 0x36c090408d8dea 0xa5c1cf81c281bf 0xba42cc858f0b9a 0x1e6c16c80d9007a) (w 0x3406f8a630d8a 0x1c1438b8115076a 0x169430985eb0716 0x23437a83a308ca)))) (q (q (q (w 0x23636a84ef008a 0x32c149804b0da9 0x12c01186d48097 0x47c36a4023808a) (w 0x1bb407f83cd01b6 0x2c03c85650d6a 0x119431085a500aa 0x8c0658045011a)) (q (w 0x256c11a8254808b 0xebc3cd81b9037e 0x4541da80dd01b2 0x17ac38187170d8a) (w 0x1b5423285a50c26 0x23401183a3008a 0x45401940238dea 0x8c37a86d50e12))) (q (q (w 0x96446c84708047 0x6ec3d48111021a 0xce38186b5148a 0x12b41eb828d0dc5) (w 0x1abc24a80d70f5e 0xdac232811d0c16 0x42c27d81b51112 0x11625e85150f2e)) (q (w 0xb0c27989ef0fd1 0x1674321865513ae 0x76c32782e705d2 0x96408a83208097) (w 0x76c327854d04c6 0x6e40f584f280f3 0x5c40fe89e2811b 0x2342ce80330c6e)))))) (q (q (q (q (q (w 0xe9c113807904f6 0x12e429581990096 0x76c31886fd0e06 0x36e36a8709008a) (w 0x12c0ce819708d5 0x36c25c83a90622 0x114381878d0c72 0x32c37e80230a56)) (q (w 0x1a2022c7090daa 0x1a7434486ed01aa 0x1f442cb81650f72 0xf0c26d84b1095a) (w 0x141428d815102ba 0xc1435784950afa 0xb9417582e705d2 0x189434e404b8daa))) (q (q (w 0x1a24362860f14c6 0xe9c27082390206 0x184c32386d50096 0xe2c2d384650b4a) (w 0x101c2bd404b89de 0x125406b816502c2 0xb9434486af0c1e 0x12c1d48469064e)) (q (w 0x12e30985eb0daa 0x1fa4006803f0b31 0xb14161857f0282 0x5bc32a89d704c6) (w 0x169417382e90b3a 0xfe0ed864f08ca 0x39c2a4842110f1 0x183c32a869d13ae)))) (q (q (q (w 0x8e413d868910f6 0x66401f83a700f2 0x188430985eb0e12 0x76c327863108ca) (w 0x8dc01f40798972 0x12e403c83a90622 0x114382804b0e06 0x32c37e86d50e12)) (q (w 0x14d434c403f8046 0x19c0a040458d56 0x34406781750b32 0x5bc2cb823b00d2) (w 0x19e22683de8097 0xf400682630445 0x230c236820703c2 0x11942d2811d0fb6))) (q (q (w 0x4da01ec38b0b4e 0x784025406982ca 0x169408a8a47059a 0xbb41c585a708ca) (w 0x7fc2c388290336 0x14d434e86130bd6 0x1b54414803d0d5e 0x13bc011803f0a56)) (q (w 0x66c15a804a80f3 0x1a7429a81068097 0x23401982030096 0xea42d285eb0c72) (w 0x119430984b90f1a 0x1b5438182ed1052 0x15a401180cb0dfa 0xce03c852b007e))))) (q (q (q (q (w 0x1b542b286250dd9 0x8f423e812e8097 0x2f412c827907fe 0x12c34e82b901c6) (w 0x59400d89bd0012 0xf40d786af0d8a 0x1a244f086b509de 0x184c32f85eb0722)) (q (w 0xbb41d4819b044e 0x1c1436a88290466 0x13641c484c4807b 0x90c1c285550bf2) (w 0x141c25c843b0ada 0x18ec0cd803d0e06 0xea42d285a30c66 0xbb42c1899f1052))) (q (q (w 0x8c37e86d50e0a 0x8e01f80cb0066 0xc6a019c0450ddd 0xaca01ec72b0eba) (w 0x1d4c4ea403f8c1e 0x12e03f86b4808b 0xa1203cc2f1074d 0x1fe1f588e50bf6)) (q (w 0x1bf2046c80f0045 0x1a9c09c8519107e 0x2f601484650c2a 0x26c20d813b01f9) (w 0x212441f80b103ee 0x1a9c37e86e30646 0x119431086150b4a 0x23405e80cf8052)))) (q (q (q (w 0x3ca05ec0cb0046 0x2f4065c7d70126 0x52a011c08d0046 0x922046c2b1046e) (w 0x20c12340bd80ea 0x494195408387de 0x34607080dd01b2 0x1cc13082570f01)) (q (w 0x76c2d083670546 0x7842cc852081ab 0x4f4181827f0082 0x23f2020c0d901ba) (w 0x10e03881410086 0x2122038c459127d 0x74c35a40d78202 0x37e0c586b481b7))) (q (q (w 0x1ad2043c0870d69 0x74435a40e3831e 0x3f610d86b481cf 0x1ad207fc2170d69) (w 0x90435a4103830e 0x43610a86b4820f 0x1ad2088c76b0d69 0x22a435a41158f4a)) (q (w 0x47e29e86b4823b 0x1ad2090c8b70d69 0x235435a41259182 0x4ce48386b4825f) (w 0x1ad209bc9230d69 0x207c35a413b843a 0x57645d86b4827f 0x1ad20b8c9930d69)))))))) (q (q (q (q (q (q (q (w 0xf6435a41759412 0x62e1f186b4830f 0x1ad20c7c3d30d69 0x213c35a41978e72) (w 0x48e10181228333 0x1ad20d7c8ab0d69 0x7a435a41b99162 0x6fe10185b68377)) (q (w 0x1ad20e1c84d0d69 0xd0435a41d18cce 0x7560ea86b483a7 0x1ad20eec75b0d69) (w 0x187c35a41e19036 0x7ae3cc86b483d3 0x1ad20fbc5b90d69 0x24a435a41fd89ea))) (q (q (w 0x6c60d886b483ff 0x1ad20a2c1450d69 0x61435a40ef81de 0x8564fe86b4830b) (w 0x1ad20ecc1d90d69 0xccc35a420f841e 0x14602886b4842f 0x1ad2027c04f0d69)) (q (w 0x8435a4025804a 0x86648286b48043 0x1ad210dc2d30d69 0x52435a41938326) (w 0x6e00d86b48293 0x73201bc203006d 0x20c35a41cd8406 0x72e0e586b48107)))) (q (q (q (w 0x12ba101c0290d4d 0x8760a38617085a 0x13f41b585050319 0x254041418d8a06) (w 0x88e07488448107 0x1bea116c3c310fd 0x191c1a842358976 0x138430982af05e2)) (q (w 0x64211bc22f0956 0x1dda0c8c3fd012a 0x156c40c423b92ca 0x1e7c239423d8956) (w 0x22c0ef85d68483 0xef2121c1470ea2 0x2b40964247910a 0xb0401140ad8166))) (q (q (w 0x4b646787ac8167 0x1c22010c0210045 0x92638286fd0882 0x8a12ac2670045) (w 0xbdc011425984d2 0x97e17a802284bb 0x8a06dc0db0045 0x464011426185ae)) (q (w 0x45e08b80228233 0x8a131c2db0045 0xb84011426785be 0x9ae16e802284d3) (w 0x8a137c2fd0045 0x2cc0e2427b85c6 0x31e0638022838b 0x8a073c0e70045))))) (q (q (q (q (w 0xbe4011427d85a2 0xa1616a80228503 0x8a088c1110045 0x4bc0114287918e) (w 0x4ce0998022825f 0x8a09bc1370045 0x57401142899206 0xa2e059843c82bb)) (q (w 0x8a0bec17d0045 0x25e401140e581ca 0xa4e05989b4851b 0x8a14bc9950045) (w 0x2864011417182e2 0xa7e4dc80228537 0x8a0c5c18b0045 0x2994011418f831e))) (q (q (w 0xade4318022856b 0x8a0d7c1af0045 0x6ec01141b98372 0xae62c680228377) (w 0x8a0dfc1bf0045 0x74401141c38386 0x3e607c802283a3 0x8a15dc5bd0045)) (q (w 0x7ac01142bd8a46 0x73e0e7802283d7 0x8a15fc8550045 0x2ec01141f783ee) (w 0xb0616580228177 0x8a077c0ef0045 0x740114185830a 0x7660ec8022803b)))) (q (q (q (w 0x8a107c20f0045 0x13c011405180a2 0xb0e4538022809f 0x8a012c0250045) (w 0x4c401142198432 0xb1605984428263 0x8a10dc21b0045 0xe6c01142cb94f2)) (q (w 0x4d609a8022859b 0x8a0c9c1930045 0x75c011404d809a 0x26604c802283af) (w 0x8a0e0c0b30381 0x30c01142cf8e8a 0x10605980408047 0x19e2059c11502ed))) (q (q (w 0x1542061c6c30742 0x36405180a5033e 0xb0c07280b28147 0x1c0c1ea8708814b) (w 0x39608381fe8167 0xaaa0ffc5650039 0x192c1c542d1911e 0x1bf429286e285a7)) (q (w 0x50216ac6ed0d8a 0x1bf216bc09507ae 0xe5c04b42d9942a 0x304017803d0e56) (w 0xacc07489ab0062 0x5dc0c18467055a 0x9ac14b82e50e0a 0x31c1c585ed025e)))))) (q (q (q (q (q (w 0xc612c855e805f 0x31c017803d84fa 0x25e2b3821900a2 0x306043852f0429) (w 0xa439d80e90475 0x14409780c1012e 0x31c0188218812f 0x225422685d48183)) (q (w 0xcec13686ed0506 0xb9413580c1000a 0xb1c0a583a7055a 0xe2c23286150bda) (w 0x1ddc18e870f044e 0x4bc028809701fe 0x9bc24b81308297 0x1c3c0a581470c82))) (q (q (w 0x144097809701fe 0x295437140518042 0x188413786f50d5e 0x9aa04bc70308ca) (w 0x12f40ae80970182 0x4b2060c051025e 0x9ac06380c1000a 0x4bc25e815d012e)) (q (w 0x1c0a028c04f00a2 0x61404bc1b50492 0x1b1a028c4bd00a2 0x99a060c6bf0882) (w 0x144027413185ca 0x1abc242809080a3 0x1c0a048c2e504de 0x52e05986e306de)))) (q (q (q (w 0x8560da80db0b11 0x1ddc011831d043d 0x1bf436287030afe 0x9840778101004a) (w 0x159a011c0db00a2 0x8401182498052 0x1afc28686b88047 0x1bec28686e084db)) (q (w 0xb1e3c9815c8507 0x37402180a30381 0x1b1437182d90afe 0x1cb408087030e0a) (w 0x18ec232860b0716 0xb1c0ed864f0fa6 0x1460288023097a 0x119430a840905a9))) (q (q (w 0x8c02880290406 0x14625e82c68047 0x30a011c0230de9 0x194074836701c2) (w 0x1bb43b084648187 0xb1c097815c85ab 0x25c40ec829e825f 0xb6e0d581c083b3)) (q (w 0x8216ec46f0795 0x12f409742df81b6 0xef2170c2df025f 0xf1c1b585050936) (w 0x1c0c38780910fd2 0x6d401286fd05b2 0x1bd4170802101de 0x17a411687e885c7))))) (q (q (q (q (w 0x1c2416c8703036a 0xb8417180250042 0x8c041873b0dea 0x14140a78702845b) (w 0x2f416c82da85c7 0x1b8c381836f0226 0x1f4c31d838b0e5a 0x1a84137813285b7)) (q (w 0x1ae41368a55036a 0x119431082db0d82 0xb8411687d30c76 0x1a2403681588267) (w 0x8c09980950dc6 0x8e116838b0e5a 0x2f4089840f0381 0x1b8c38182d91026))) (q (q (w 0x18ec1c5872d13f6 0x8b401186c50fa6 0x12da011c6f505c2 0x16c2df846501c2) (w 0x8b4011820307ba 0xb1c00180008047 0xe06d802102ba 0xa6c1ad806501f1)) (q (w 0x1b9a02dc4bd030a 0x19242b2818d0812 0xb9402d81d10dee 0xa7c13186410d52) (w 0x7fc0ea818f0596 0x16e25e80db0046 0x57416387950099 0x8c25e800300b6)))) (q (q (q (w 0x39c01284228007 0x8c00181ff0042 0x13c06f829e80b7 0x29540da86af0b5e) (w 0x1bf437187030a1a 0x18ec2328621004a 0x16c00180230fa6 0x200c1df40038dea)) (q (w 0x16e25c8023848e 0x15d425682750acd 0x7f40cc89e681f3 0xb0c1d980f9030a) (w 0x1340dc85030386 0x4ce25e80db025e 0x15f421a827d0171 0x275418c82bd1002))) (q (q (w 0x1d4c2238449088a 0x2e6073870f00a6 0x159c05c80ff005d 0x157a017c0030266) (w 0xf401740b984fa 0xbe00180c70266 0x1d2c3fb83310ea5 0x14a0acc3eb0216)) (q (w 0xbc10c80870676 0xc099856702b2 0x119c01f8182805f 0x17ac13582e5007f) (w 0x1c1401e815d8c26 0xacc1a187a0807b 0x21ac0c183170822 0xa5c1728177143a))))))) (q (q (q (q (q (q (w 0x42c30985eb04d6 0x31c10c803d0ace 0x21aa0c1c0030266 0x5dc0fe844b12da) (w 0x60c12c80b711a2 0xf408585670f72 0x31c00181330432 0x574382403d81ce)) (q (w 0x2dc420812c816f 0x5dc01281dc816f 0x15e20aec0c7052e 0x57442088cf05c6) (w 0xbc01e8005016e 0x31c0da80030266 0xf60998096805f 0xf205bc06506b5))) (q (q (w 0x3c201ec003005e 0x149a0aec6ed0d76 0x4dc2a188ed07f6 0x7c404380fd01fe) (w 0x4cc01e83eb00fe 0xf601780c70006 0x27fa09bc50d10c1 0x60e487876d034e)) (q (w 0x4dc141418d804a 0x6d416e8703029e 0x4de09987d30c76 0x14d4371850d05e5) (w 0x17ac18683a70e06 0x53e3e9863b0c26 0x4dc0a782270319 0x6d4063802f007a)))) (q (q (q (w 0x5d2017c0030266 0x17ac01f403d8a5e 0xbc027403f8c26 0x1bb443e86c4805f) (w 0x1b0a027c4650b4a 0x112060c6c10182 0x36c3bb870f088a 0x15642b383e701ce)) (q (w 0x40400187ad0abe 0x16940178285018e 0x25a022c0db08ca 0x116022809781b6) (w 0x17fa099c0870ef1 0xcc43d780ff0732 0x5640f886e900fe 0xc02283eb0ace))) (q (q (w 0x1104341404581b6 0x1fe2d586870d0a 0x50403282d70305 0x1dfa09bc4650b4a) (w 0x2d4213414f86e6 0x5d613686c082b3 0xa3c0ac81730031 0x1eb4447855f0c1e)) (q (w 0x25bc04e401988c2 0x11840b089dd07f2 0xb743fe807f013b 0x22437681410032) (w 0x33423286210b4a 0x4042bf8175006a 0x246200cc7d30c76 0x9941a1831705ae))))) (q (q (q (q (w 0x46c08580b50f42 0x6429a813712de 0x15fc3768175006a 0x1694310863b0112) (w 0xa1402284650fa6 0x6d406d80c701ce 0x6601781010006 0x7ac4b781df04a1)) (q (w 0x6ba022c193022a 0xecc07c84ad092a 0x83c2b38275008a 0x12f40e18503030a) (w 0xedc4b8844a808b 0xca4090824f024e 0x159c4a7813303f2 0x70c02283eb042e))) (q (q (w 0x12f4001850311e2 0xf4090404581de 0x40402282d301de 0xf5a00cc019005e) (w 0x1bb40668035013a 0x224362857f0282 0x169401781010006 0x6409784650c42)) (q (w 0x5400b817c8033 0x3dc083808a802f 0x4a4140817102ee 0x62017c14704be) (w 0x129c44b40198492 0x51c12d84170126 0x6440af40358052 0x1a4045403d828e)))) (q (q (q (w 0x1160a382cd04de 0x31c10c80e502ed 0x20fc24e86f880d3 0x294c165407f85ba) (w 0xc00d804d0376 0xb7c028401b8032 0x1944ff401b8036 0x494344404d8286)) (q (w 0x89c11c81770a82 0xb9412f8281074e 0x640ff818b0e0a 0x159405b823a80a3) (w 0x1abc1d382270222 0x6c0ff818b05ca 0x162028c0510032 0x6c0018051006a))) (q (q (w 0x159400c40518032 0x23b407f854480b3 0x7fc07380590476 0xc1f581f10032) (w 0x276146827a8127 0x61c1ac8545101a 0xc1f580190126 0x2e2028c01b00a2)) (q (w 0x334026409384aa 0xe9c15682270556 0x13623285a50752 0x150402680bf0581) (w 0xa5c16782e502ee 0x64001809304d6 0x1662049c0c70036 0x1abc0b7835b00ea)))))) (q (q (q (q (q (w 0x8cc0bb82b904e2 0xea41d385410336 0x31c3828113009a 0x6d416e84650b4a) (w 0x4e4067407585ca 0x119430a820300fe 0x13203ac1b500ea 0x2c410c820301be)) (q (w 0x9ac1728075013e 0x18542d282dd0006 0x640da84650c42 0x1b41e8839480eb) (w 0x144049807480db 0x39434440758036 0x1b403a828d0596 0x39c049805905ba))) (q (q (w 0x6c02881b5018e 0xa3202cc0190e0a 0xb2a03ac10710a6 0x1d40fb830b01be) (w 0x94c3c5806d0d12 0x76c327856504f6 0x1c1400d805100b2 0x2ec04e40518032)) (q (w 0xb942a0804c80b3 0x31c14b826b02ee 0x15ec29b824080db 0x77400a848d0366) (w 0xa9415483db10d6 0x7f413e828d0596 0xf4085806d04aa 0x31c00c800300a2)))) (q (q (q (w 0x4343b6401581ce 0x9aa036c0c70a82 0x632026c04d05ca 0x1b4026825503fa) (w 0x14401e80c7002a 0x5600d80190006 0xb941d382271279 0x540c3805904ce)) (q (w 0xc028803d0036 0x3f416840158032 0x8642b280af0476 0x31c00d801903fe) (w 0x54142826101ce 0x25c4022857e809b 0x1b62022c101019a 0x11e41878347102e))) (q (q (w 0x188423e87530672 0x342bf405188ca 0x3623285a50282 0x144006829f0859) (w 0xb4406f82e30afa 0x4040268565008a 0x6413080e7036a 0x5414280c70036)) (q (w 0x89c0f740458006 0x25a026c9ff0556 0x15cc3b84045808a 0xf6c05582910ab2) (w 0x43415381770432 0x334026854101be 0x17b40a0857f00ca 0x42c232838b0b4a))))) (q (q (q (q (w 0xa1413080c70202 0x540018045007a 0x33402640518032 0x16940a0857f00ca) (w 0x1b41c585ed08ca 0x984022803d00a2 0x40400c801b0006 0xf9c422401b802a)) (q (w 0x11942d283a7044e 0x1141728262808b 0x11600d80150202 0x2409d802d0115) (w 0x4a412f828102ee 0x46408b81470032 0x5343578263002a 0x82016c01b008a))) (q (q (w 0x1942d740218036 0xaa423285a50282 0xb400a801b0202 0xc01080cf0032) (w 0x114a001c0150202 0x5608189ff044e 0x66357866d0d89 0xb9406180150572)) (q (w 0xe2c2f684650b4a 0x117a00ac5610dda 0x6e37686c50812 0x14a00ac01504d5) (w 0x1cec074801b063a 0x6ec0018561002a 0x59c0478378802b 0x1b1423380e10afe)))) (q (q (q (w 0x30c029831d02ba 0xc2b086ed05ca 0x6ec13584650c2a 0x522010c0150e0a) (w 0x6ec00a8021006a 0xd7c44184ec802b 0xcf404383bf09aa 0x1a41eb402181c6)) (q (w 0x169400c804f04be 0x158400a86ed08ca 0x164200cc00304d6 0xb614b82cf00d2) (w 0x189c345831f0d09 0x55c357825f00d2 0x9ac00c802d029a 0x5400185610dda))) (q (q (w 0x2f43bf40198376 0x66c15782330086 0xe9c37a86e30e0a 0x169417286c50752) (w 0x27c00a84650c16 0x53a016c26b0032 0xabc11980b3017a 0xea41d386e30e06)) (q (w 0xb9401f86c5011a 0x17b423285a5036a 0x543e9863b0716 0xb4382809f0376) (w 0x164200cc26b0032 0xb3c21685d713ba 0x18ec0da814a805b 0x1c1401681bb0fa6))))))))) (q (q (q (q (q (q (q (w 0x9ec00a8019101e 0xc740128052802b 0xc06d85610036 0x9f4063812c8033) (w 0x9f4063803101b6 0x52c382401b81b6 0x643e9863b0036 0x5606d8015036a)) (q (w 0x6615f82c302ed 0x5600a80250149 0x21c26a811f077d 0x27fa00dc0e3067a) (w 0x36c52884cf004a 0x102408484c2804b 0x3fc029831d0d5e 0x5dc09a86c5004a))) (q (q (w 0x158437680c70362 0x86413580db097e 0x6c40bb82970036 0x5406d84bf0006) (w 0x6c10c8259018e 0x5400181b102ee 0x9606d84bf018e 0xa5c2b081d302ed)) (q (w 0x3ec376402d818e 0x9401680318ac2 0xc00a80db097e 0xf140e584ca805b) (w 0x15e410c850501c6 0x74c0bb8a3d04b2 0x5400185610dda 0x36c25f80c7036a)))) (q (q (q (w 0xb6016827d004a 0x9401680310005 0x4d40bb402581b6 0x20c0cb81d30432) (w 0xf4320873b012a 0x31c25f80250052 0x9600a800301b6 0x784161814502ed)) (q (w 0xa60128003002a 0xb0c0fe811d14a1 0x660f0801904ce 0x62016c5610005) (w 0x540148003004a 0x1bb420586c4802b 0xc00a81010ac2 0x9624588488033))) (q (q (w 0x188401680890dd9 0x1902014c4650b4a 0x94358402d8486 0x86408b802d0d5e) (w 0x12fc08080030042 0x68a010c20301b6 0x56c095844d043a 0x96101810101c2)) (q (w 0xf7c23e85e30c4d 0x113410a86af095e 0x4ac0ad8157029a 0x76c310802501c2) (w 0x80c1ee802108ca 0x540808019028e 0x11f4126402181b6 0x1c40b5840908ee))))) (q (q (q (q (w 0x16cc2da812b0b8e 0x13044ab87eb01c2 0x92c1dc402d8dda 0x42c1f5837f0072) (w 0xa140738101005a 0x31c0d881770106 0x2ac08b856101da 0x36c25f801b0432)) (q (w 0xb600a80030042 0x1fac2d985c70671 0xc637686490d8a 0xd611284cd0fb1) (w 0x4140b480f50521 0xfac01a87af0962 0x45c055802d0062 0x6c2b081770432))) (q (q (w 0x40400180830362 0x541308285018e 0xa401080db097e 0x6e06d80150202) (w 0x45c04a81970431 0x6c01e86410e76 0x6e00a80030042 0x175c2c8858b0445)) (q (w 0xc0f4829f0c82 0x8600c801b002a 0x5c03e802f056d 0xa7c09f821b03b2) (w 0x1f5c00181170232 0x5e00c801b002a 0xa7c35784390d61 0x188401282030202)))) (q (q (q (w 0x7d2012c1db08ca 0x12c493873b035a 0x38c09f85af003e 0x8400b8025000a) (w 0x51c00d80150006 0x1cea002c01907ba 0x45c09f4017807a 0xf400b8641012a)) (q (w 0x6c00a8019000a 0x1a22001c0030ac6 0x2062002c6fd0462 0xc3e9871d1336) (w 0x50200ac1b50e0a 0x122200bc3670082 0x6600a80030262 0x113400dc21d0de9))) (q (q (w 0x80c070815b0256 0x7e00c83dd03b6 0x80414480ad04d1 0x53435784fd0102) (w 0x12010c147097a 0x9fc03280f3011e 0x8bc37e81470006 0x160ad80030dea)) (q (w 0x1437e82c90dc5 0x53401086af0e06 0x6410183dd0e0a 0x160018015003e) (w 0xb1200fc8dd0525 0x15fa010c1e511ba 0x1cc41d686ff0056 0x17ac04684e1047e)))))) (q (q (q (q (q (w 0x12403984ab055e 0x1f4c38e8613045e 0xa62e481c4804b 0xae12b82af0539) (w 0x17ac11383f5065d 0x12f40018613074e 0x1428a890d05ca 0xbe4cd8002805b)) (q (w 0xc6381803b043d 0x28c06e822b0f01 0x16941b3827f002e 0x1684015864f08ca) (w 0xb6414a403583b6 0x81c18883a703c6 0x18cc2958031006a 0x1bf40ed864f0fa6))) (q (q (w 0xbe0018569005e 0xc610582050021 0x14016802f0d89 0x6041c38a26805b) (w 0x1c7410983c70fd2 0x169400b402f8fa6 0x229403c401788ca 0xdac0d589ad0efe)) (q (w 0xac0ca83ef077a 0x1ac0bb86e30d12 0x194039807700de 0xc0bf8709002e) (w 0x12f40e784ef005a 0x1bf40ed85a1000a 0xfbc0bc402d8d8a 0x6f42cd89f28073)))) (q (q (q (w 0xc0c05180dd033a 0x76c327836704fe 0x1f4c319817f098e 0x1dc28886e2807b) (w 0xf4344831d00ca 0xb6438180470bce 0xf63e986330a56 0x1b1401fc0030dfa)) (q (w 0xe2002c005005a 0xc1df83c31292 0x166c26f402d80ca 0x844009834d033a) (w 0x16a01cc21f08d6 0x1944a887c307de 0x1612480048083 0x56c0a681530065))) (q (q (w 0x10e0da82c28067 0x342014c0290b2d 0x34406a4045869a 0xd340de84db091e) (w 0x87c3e9863314ba 0x1bc014404b82fe 0x206401a81e30096 0x17ac270839f0562)) (q (w 0x5fc3e9871d0c26 0xd61f287d28053 0xe9c15882f1003d 0x1f4c38e817f0622) (w 0x7e00184ef0e12 0x1dfc025c0d909a1 0x1bc00f822b0452 0x14138801700e6))))) (q (q (q (q (w 0x76c2d0817f09de 0x109200fc0030dfa 0x89c21240438086 0x9743cb81f3036a) (w 0x12f400186fd003e 0xa4a00fc019000a 0x7c362404d8b9a 0x7c01f8018803f)) (q (w 0x6dc05188d8807f 0xd41088367037a 0x76c32787d30e3a 0x1f4c3198040809f) (w 0x8a446c40418d82 0x31429582710072 0xd9c0a0804f0146 0x11942d282710082))) (q (q (w 0x76c32787d30e3a 0x106360819f0d7e 0xc7427b8031043d 0xfbc1de83bf06d6) (w 0x13c03289510f86 0x1f4c31d838b04e2 0xc6360819f0d7e 0x166446c80130991)) (q (w 0xd9c0a080a3018a 0x1f4c31984650b4a 0x1322009c1db0c9e 0x4c10482070076) (w 0x15a40188229114a 0x1afc0cf86c10082 0x7c3e98633007e 0x1413880030032)))) (q (q (q (w 0xc02180328027 0x66002801307ba 0x76c2d083091345 0x80c001803302fe) (w 0x4e00c801307ba 0x4c00280150585 0x1a740d08244800b 0x12941f783bd06d6)) (q (w 0x13bc00b80650e12 0x15fc06984650c42 0x1ec37e86e30006 0x4e00281010006) (w 0x1f7423e874b0d79 0xef41b5847905aa 0x21641f7814100ca 0x1ae433c85a50c42))) (q (q (w 0x1b1c03d804708ca 0x40425e80030026 0xbbc0104013800a 0x138411b8025011a) (w 0x17ac27786ff0df6 0x8bc02640158c26 0x122438289ad05e2 0x1f4c38e84ef0e12)) (q (w 0x16940a0857f01b2 0xc0bf810108ca 0x4040a0806f002a 0x4c23285a5000a) (w 0xd2009c6c50006 0x1e4441b83bf00ca 0x28bc21882270636 0x15f42bc81f30726))))))) (q (q (q (q (q (q (w 0x75c3a081b5050a 0x12f400187970a2a 0xabc14c89a4802b 0xe7c42e822f011a) (w 0x2344d240178df6 0x12240158019845e 0x3400b817f0e0a 0x1f4c38e86130bd6)) (q (w 0x15fc06c81db0b42 0x4040018013002a 0x131a006c6c5000a 0x18cc11a85e7008a) (w 0x1e22009c17f0fa6 0x40423285a50fd6 0xc006803d002b 0xac0144017800a))) (q (q (w 0x540bf80170026 0x1ec2bf814100de 0x11942d280050202 0xc00681db0b42) (w 0xa2c13b89d68027 0x184c2f5839f09c2 0xef200ac1db0c9e 0xfbc3ef833506fe)) (q (w 0x19e40cf80150d86 0x19403d86b900be 0x28c4d686530bb2 0x5040ed864f0afe) (w 0xe2c39680050202 0x15a4009800d0006 0xdac1dd84c8802b 0x186c105820702a2)))) (q (q (q (w 0x191c36180c10a0e 0x18e40ed86310c26 0x1b0435f819f0f1a 0x8a00bc6c700ca) (w 0x19400a801707de 0x1ec0a086790d72 0x4c0cf86bf00be 0xe2c0ed872d0c62)) (q (w 0xc002800d0202 0x1cb43f58786801b 0x6427040138716 0xe2c2e986130bd6) (w 0x12c15182a104e6 0x561c585df00e6 0x184c32384190311 0x95c15781a4802f))) (q (q (w 0x4f4039806f0efe 0x58a00cc00302f6 0x10fc1c7841d0696 0x29c0548857034a) (w 0x5c28585090032 0x185400a82090416 0x5609e800308ca 0x289400781df0de5)) (q (w 0x15843768015142e 0x4c09e80770982 0x5ba007c003001a 0x128c00ac63502da) (w 0xe7c270808d055e 0x191c2f580770dc2 0x4f41c5872d0c26 0xabc1c68014802f))))) (q (q (q (q (w 0x1c041cf84e1011a 0x13040098017001e 0x17ac0018073001a 0x832007c6130c8e) (w 0xac1588781114a 0x7b40c440178542 0xe9c344801907de 0x26b400b82090416)) (q (w 0x177c2e9806b00e6 0x43c09e80030716 0x1dc37140178026 0x6400b87028033) (w 0x3e0068003001e 0xd9c00bc0e10f0d 0x3e362800d001e 0xc00b80850dc5))) (q (q (w 0x132c3764017801a 0x215c19688f8803f 0x542f989ad081a 0xac415786150c8e) (w 0x12ac27084650c26 0x1584006401580e6 0x1c1200fc01f0043 0x1304001801f002a)) (q (w 0x1bb400b83a3001a 0x7341bc40158042 0x541c5857f0bda 0xc01086ed01c2) (w 0x3e362800d001e 0x8418e80f10dd9 0x1854314813d005a 0x5c00a84650026)))) (q (q (q (w 0x7c035800d001e 0x158c006c6c50006 0x4e2b2800c801f 0x157a00ac4910005) (w 0xe200bc1bf04aa 0x12e4062802f040a 0x7e1c585d30142 0x1d04531836b00c5)) (q (w 0x1dc25e87090dfa 0x79c37240218006 0x12f400a800d0042 0x8a400f4021801e) (w 0x21438186fd0022 0x14ac1c5807700f6 0x5401086e30006 0x2c0d4401f801e))) (q (q (w 0x1bd4217800104f2 0x44c35781c70ad2 0x4434482270852 0x17b423285a5008e) (w 0x28408086130cbe 0xe2c03b808500f6 0x3c00f86e30006 0xad2005c015001a)) (q (w 0xaec11e401186f6 0xb9413181b50012 0x56165800309c2 0x441c585d30e0a) (w 0x5a00fc1ff097a 0xb9424440178176 0xdc0644017802e 0xc0b28057011e)))))) (q (q (q (q (w 0x129400a8119000e 0xb9438485850d5e 0x17b402484e100ca 0x174c02a86f5002e) (w 0x1c14001801f0716 0x7fc006800b001e 0x1c22003c00d0016 0x17200ac6f50942)) (q (w 0x1024424844f069e 0x1bd44fd80150442 0x250200ac4650c52 0x26437686af0212) (w 0x443a0836b0012 0x2625e8565003a 0x4638480150dd9 0x684357806700c1))) (q (q (w 0x11c20486891056 0x4430a86ed0e12 0x159423286210012 0x2c1d1800f09de) (w 0x260038003001a 0x2441298733037d 0x1bb437e86f50392 0x460ed864f0e06)) (q (w 0x1bd421780d70001 0x600e80110dda 0x48c143852904cd 0x7ec3ff87c1092a) (w 0x279c29f83150f5e 0x7c4476834511de 0x4c00e800107d6 0xc003800f0012)))) (q (q (q (w 0x6a000c00b001a 0x11f443b400782b6 0xc940aa84750756 0x102405884330696) (w 0x182c2d2814700ee 0xc23286210c2a 0x3840ed812b089a 0x1c2440786e30406)) (q (w 0x76c095844d000e 0x410183dd01c2 0x641c040078982 0x410183dd01c2) (w 0x1c00281010006 0x1f5c00040058ac6 0x9c4398a76800f 0x1194305800701e6))) (q (q (w 0x140018203101e 0x26c40740078002 0x3ac19184050786 0xc00280070066) (w 0x2001c0010406 0x400180cb101e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h32 h55 h57 h59 h60 h61 h79 h95 h96 h97 h109 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u45 := (R (R (R Z4131 u60 60) u109 109) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2499736 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1121 82),Z2060,Z3651⟩,⟨Z333,(R u82 Z1319 82),(R u45 Z2331 45),Z3909⟩,⟨Z618,Z1546,(R (R Z2750 u119 119) u125 125),Z4158⟩,⟨Z936,Z1905,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z936⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1179 u95 95) u119 119),(R u34 Z2134 34),Z3739⟩,⟨(R u1 Z417 1),(R (R Z1366 u31 31) u59 59),(R Z2458 u47 47),Z3944⟩,⟨(R (R Z670 u79 79) u109 109),Z1754,Z2794,(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z997 82),Z1955,Z3333,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1214,(R (R Z2195 u47 47) u59 59),Z3816⟩,⟨Z489,Z1447,Z2594,Z4045⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R Z1794 u97 97),(R (R Z2907 u119 119) u128 128),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R Z1044 u17 17),(R (R Z2010 u111 111) u119 119),Z3491,(R Z1044 u17 17)⟩⟩,⟨⟨(R Z296 u66 66),(R u57 Z1251 57),Z2256,Z3874⟩,⟨(R u15 Z531 15),(R Z1498 u125 125),Z2679,Z4110⟩,⟨Z814,(R u98 Z1838 98),(R u127 (R u123 Z3061 123) 127),Z814⟩,⟨(R u18 Z1077 18),Z2040,Z3582,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1135,(R u57 (R u45 Z2076 45) 57),Z3684⟩,⟨(R Z348 u79 79),(R u82 Z1328 82),(R u45 Z2337 45),(R (R Z3916 u60 60) u124 124)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u32 Z1623 32),Z2756,(R (R Z4167 u60 60) u124 124)⟩,⟨Z951,(R u34 Z1916 34),(R u63 Z3272 63),Z951⟩⟩,⟨⟨Z172,(R u32 Z1184 32),(R u98 Z2152 98),Z3762⟩,⟨(R u1 Z424 1),(R u123 Z1382 123),Z2476,Z3952⟩,⟨Z703,Z1766,(R Z2805 u114 114),Z703⟩,⟨(R u82 Z1007 82),(R (R Z1979 u47 47) u55 55),Z3341,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1229 u96 96),(R u123 Z2216 123),Z3829⟩,⟨(R Z509 u66 66),(R (R Z1469 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z4053⟩,⟨(R u15 Z778 15),(R u34 Z1800 34),(R u57 Z2922 57),(R u15 Z778 15)⟩,⟨Z1052,Z2016,Z3517,Z1052⟩⟩,⟨⟨(R u15 Z305 15),Z1267,(R Z2270 u124 124),Z3882⟩,⟨Z547,(R u32 Z1502 32),(R (R Z2695 u114 114) u124 124),Z4119⟩,⟨(R (R Z824 u79 79) u96 96),Z1850,Z3177,(R (R Z824 u79 79) u96 96)⟩,⟨(R u18 Z1088 18),Z2044,Z3613,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1154 u31 31) u55 55),Z2094,Z3719⟩,⟨Z396,Z1337,Z2369,Z3924⟩,⟨(R u15 Z632 15),(R u32 (R Z1631 u31 31) 32),(R Z2778 u50 50),(R u15 Z632 15)⟩,⟨(R Z966 u81 81),(R u98 Z1932 98),Z3318,(R Z966 u81 81)⟩⟩,⟨⟨Z184,Z1192,(R u98 Z2160 98),Z3787⟩,⟨(R u65 Z446 65),(R u32 Z1399 32),(R (R Z2485 u111 111) u128 128),Z3960⟩,⟨Z720,Z1777,(R Z2881 u55 55),Z720⟩,⟨(R u82 Z1011 82),Z1985,Z3460,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1234 u96 96),Z2228,Z3847⟩,⟨(R u15 Z517 15),Z1478,Z2630,Z4060⟩,⟨(R u15 Z782 15),(R u34 Z1811 34),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u15 Z782 15)⟩,⟨Z1063,Z2021,Z3542,Z1063⟩⟩,⟨⟨(R u15 Z315 15),Z1288,(R u45 Z2285 45),Z3886⟩,⟨Z568,(R u32 Z1515 32),(R (R Z2721 u55 55) u61 61),Z4136⟩,⟨(R u82 Z906 82),(R u45 Z1867 45),(R Z3201 u61 61),(R u82 Z906 82)⟩,⟨(R u82 Z1107 82),Z2051,Z3632,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1161,(R u34 Z2125 34),Z3726⟩,⟨Z403,Z1349,Z2375,Z3934⟩,⟨Z652,(R u98 Z1739 98),Z2783,Z652⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),Z3325,(R u18 Z972 18)⟩⟩,⟨⟨Z194,(R u32 Z1202 32),Z2174,Z3803⟩,⟨Z455,(R Z1418 u60 60),(R u57 Z2499 57),Z4038⟩,⟨(R u15 Z725 15),Z1789,Z2898,(R u15 Z725 15)⟩,⟨Z1032,(R (R Z2005 u111 111) u119 119),Z3465,Z1032⟩⟩,⟨⟨Z277,(R u57 Z1242 57),(R Z2247 u60 60),Z3861⟩,⟨(R u15 Z524 15),(R Z1494 u95 95),Z2653,Z4103⟩,⟨(R u15 Z786 15),(R u98 Z1828 98),Z3010,(R u15 Z786 15)⟩,⟨(R Z1070 u81 81),Z2031,Z3560,(R Z1070 u81 81)⟩⟩,⟨⟨Z323,(R u18 Z1302 18),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3901⟩,⟨Z613,Z1534,Z2736,Z4153⟩,⟨Z917,Z1881,(R (R Z3225 u125 125) u128 128),Z917⟩,⟨(R u82 Z1114 82),Z2055,Z3641,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1129,Z2064,Z3661⟩,⟨Z336,(R u82 Z1322 82),(R u45 Z2332 45),Z3912⟩,⟨(R u15 Z619 15),(R Z1552 u96 96),(R (R Z2752 u119 119) u125 125),(R (R Z4160 u60 60) u124 124)⟩,⟨Z948,(R u34 Z1906 34),(R u63 Z3266 63),Z948⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3741⟩,⟨(R u1 Z420 1),(R (R Z1367 u31 31) u59 59),(R Z2459 u47 47),Z3945⟩,⟨Z694,Z1763,(R Z2800 u114 114),Z694⟩,⟨(R u82 Z998 82),Z1958,Z3335,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1215,(R (R Z2196 u47 47) u59 59),Z3817⟩,⟨Z491,Z1452,Z2610,Z4046⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R Z1795 u97 97),(R (R Z2909 u119 119) u128 128),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R Z1046 u17 17),Z2011,Z3493,(R Z1046 u17 17)⟩⟩,⟨⟨(R Z298 u66 66),(R u57 Z1254 57),Z2258,Z3875⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),Z2680,(R (R Z4112 u60 60) u124 124)⟩,⟨Z816,(R u98 Z1839 98),(R u127 (R u123 Z3062 123) 127),Z816⟩,⟨(R u18 Z1081 18),Z2041,Z3591,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨Z88,Z1141,(R u45 Z2077 45),Z3686⟩,⟨Z353,(R u82 Z1329 82),(R u45 Z2339 45),Z3917⟩,⟨(R u45 Z628 45),(R u32 (R Z1627 u31 31) 32),Z2757,(R u45 Z628 45)⟩,⟨Z960,(R u34 Z1917 34),(R u63 (R u32 Z3273 32) 63),Z960⟩⟩,⟨⟨Z174,(R u32 Z1187 32),(R u98 Z2154 98),Z3763⟩,⟨(R u65 Z437 65),(R Z1388 u95 95),Z2479,Z3955⟩,⟨Z715,(R Z1768 u33 33),Z2859,Z715⟩,⟨(R u82 Z1008 82),(R (R Z1982 u47 47) u55 55),Z3385,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1230 u96 96),(R Z2218 u111 111),Z3830⟩,⟨(R Z510 u66 66),(R (R Z1470 u31 31) u61 61),Z2624,Z4054⟩,⟨(R u15 Z779 15),(R u34 Z1801 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u15 Z779 15)⟩,⟨Z1053,Z2018,Z3521,Z1053⟩⟩,⟨⟨(R u15 Z308 15),Z1273,(R Z2273 u124 124),Z3883⟩,⟨Z554,(R u32 Z1503 32),(R (R Z2697 u114 114) u124 124),Z4120⟩,⟨(R (R Z827 u79 79) u96 96),Z1852,Z3194,(R (R Z827 u79 79) u96 96)⟩,⟨(R u18 Z1089 18),Z2045,Z3614,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1155 u31 31) u55 55),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3721⟩,⟨Z400,Z1341,Z2370,Z3928⟩,⟨(R u45 (R u15 Z633 15) 45),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2779 u50 50),(R u45 (R u15 Z633 15) 45)⟩,⟨(R Z967 u81 81),(R u98 Z1936 98),Z3319,(R Z967 u81 81)⟩⟩,⟨⟨Z185,(R u32 Z1197 32),(R u98 Z2161 98),Z3789⟩,⟨(R u65 Z449 65),(R u32 Z1400 32),(R (R Z2486 u111 111) u128 128),Z4030⟩,⟨Z721,Z1778,(R Z2883 u55 55),Z721⟩,⟨Z1021,Z1988,Z3462,Z1021⟩⟩,⟨⟨(R u65 Z239 65),Z1235,Z2230,Z3848⟩,⟨(R u15 Z518 15),Z1479,(R u123 Z2635 123),Z4061⟩,⟨(R u32 (R u15 Z783 15) 32),(R u34 Z1813 34),Z2965,(R u32 (R u15 Z783 15) 32)⟩,⟨Z1064,Z2025,Z3543,Z1064⟩⟩,⟨⟨(R u15 Z317 15),(R u18 Z1290 18),(R u45 Z2294 45),Z3895⟩,⟨Z575,(R u32 Z1516 32),(R (R Z2722 u55 55) u61 61),Z4137⟩,⟨(R u82 Z907 82),Z1868,Z3220,(R u82 Z907 82)⟩,⟨(R u82 Z1108 82),Z2052,Z3633,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1167,(R u34 Z2128 34),Z3733⟩,⟨Z404,Z1355,(R Z2377 u109 109),Z3936⟩,⟨(R (R Z666 u79 79) u109 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2787,(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),Z3327,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1205,Z2185,Z3806⟩,⟨Z459,Z1423,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4039⟩,⟨(R u15 Z729 15),Z1790,Z2901,(R u15 Z729 15)⟩,⟨Z1038,(R Z2006 u111 111),Z3467,Z1038⟩⟩,⟨⟨Z287,(R u57 Z1245 57),Z2250,Z3866⟩,⟨(R u15 Z525 15),(R (R Z1495 u95 95) u125 125),Z2654,Z4105⟩,⟨(R u32 (R u15 Z787 15) 32),(R u98 Z1829 98),(R (R (R Z3012 u114 114) u121 121) u124 124),(R u32 (R u15 Z787 15) 32)⟩,⟨(R Z1072 u81 81),Z2034,Z3575,(R Z1072 u81 81)⟩⟩,⟨⟨Z329,(R u18 Z1303 18),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3902⟩,⟨Z614,Z1535,(R (R Z2747 u119 119) u125 125),Z4154⟩,⟨Z922,Z1894,(R (R Z3226 u125 125) u128 128),Z922⟩,⟨(R u82 Z1115 82),Z2056,Z3642,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1130,(R u57 (R u45 Z2070 45) 57),Z3670⟩,⟨Z342,(R u82 Z1323 82),(R u45 Z2333 45),Z3913⟩,⟨(R u15 Z620 15),(R u32 Z1617 32),Z2753,(R (R Z4163 u60 60) u124 124)⟩,⟨Z949,(R u34 Z1910 34),(R u63 Z3267 63),Z949⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3756⟩,⟨(R u1 Z421 1),(R u123 Z1371 123),(R Z2460 u47 47),Z3949⟩,⟨Z695,Z1764,(R Z2802 u114 114),Z695⟩,⟨(R u82 Z999 82),Z1962,Z3337,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1218,(R u123 Z2204 123),Z3823⟩,⟨Z497,Z1453,(R (R Z2615 u55 55) u59 59),(R (R Z4048 u60 60) u124 124)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z1796 u97 97),(R (R Z2910 u119 119) u128 128),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R Z1048 u17 17),Z2013,Z3495,(R Z1048 u17 17)⟩⟩,⟨⟨Z300,(R Z1256 u17 17),Z2262,Z3880⟩,⟨Z542,Z1500,Z2692,Z4113⟩,⟨Z818,(R u98 Z1840 98),(R u127 (R u123 Z3063 123) 127),Z818⟩,⟨(R u18 Z1083 18),Z2042,Z3595,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1151 u31 31) u55 55),(R u57 Z2080 57),Z3691⟩,⟨Z387,(R u82 Z1332 82),Z2367,Z3918⟩,⟨(R u15 Z630 15),(R u32 (R Z1629 u31 31) 32),Z2767,(R u15 Z630 15)⟩,⟨Z961,(R u34 Z1918 34),(R u63 (R u32 Z3274 32) 63),Z961⟩⟩,⟨⟨Z175,(R u32 Z1190 32),(R u98 Z2157 98),Z3773⟩,⟨(R u65 Z440 65),Z1394,(R (R Z2482 u111 111) u128 128),Z3957⟩,⟨Z718,(R Z1769 u33 33),Z2872,Z718⟩,⟨(R u82 Z1009 82),(R (R Z1983 u47 47) u55 55),Z3456,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1232 u96 96),Z2223,Z3835⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),(R u123 Z2628 123),Z4056⟩,⟨(R u32 (R u15 Z780 15) 32),(R u34 Z1802 34),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u32 (R u15 Z780 15) 32)⟩,⟨Z1057,Z2019,Z3524,Z1057⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1285 u81 81) u121 121),(R u45 Z2281 45),Z3884⟩,⟨(R Z564 u79 79),(R u32 Z1504 32),(R (R Z2699 u114 114) u124 124),(R (R Z4122 u60 60) u124 124)⟩,⟨(R u18 Z890 18),(R u45 Z1854 45),(R Z3199 u61 61),(R u18 Z890 18)⟩,⟨(R u18 Z1094 18),Z2046,Z3619,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1156,Z2117,Z3722⟩,⟨Z401,Z1343,Z2371,Z3929⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1735 98),Z2781,(R u45 (R u15 Z634 15) 45)⟩,⟨Z970,(R u98 Z1937 98),Z3321,Z970⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1199 32),(R u98 Z2163 98),Z3799⟩,⟨(R u65 Z450 65),(R u32 Z1406 32),(R Z2487 u128 128),(R (R Z4032 u60 60) u124 124)⟩,⟨Z722,Z1779,(R Z2884 u55 55),Z722⟩,⟨Z1023,Z1991,Z3463,Z1023⟩⟩,⟨⟨Z244,Z1236,Z2236,Z3849⟩,⟨(R u15 Z519 15),Z1481,(R Z2643 u119 119),(R (R Z4063 u60 60) u124 124)⟩,⟨(R u15 Z784 15),(R u98 Z1826 98),(R u57 Z2971 57),(R u15 Z784 15)⟩,⟨Z1065,Z2028,Z3546,Z1065⟩⟩,⟨⟨(R u15 Z318 15),(R u18 Z1297 18),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3896⟩,⟨Z610,Z1532,(R (R Z2724 u55 55) u61 61),(R (R Z4139 u60 60) u124 124)⟩,⟨(R u82 Z910 82),(R u45 Z1872 45),Z3223,(R u82 Z910 82)⟩,⟨(R u82 Z1109 82),Z2053,Z3635,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1176 u95 95),(R u34 Z2131 34),Z3735⟩,⟨Z405,(R (R Z1363 u31 31) u59 59),Z2446,(R (R Z3938 u60 60) u124 124)⟩,⟨(R (R Z667 u79 79) u109 109),Z1746,Z2788,(R (R Z667 u79 79) u109 109)⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),Z3328,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1211,(R (R Z2191 u47 47) u59 59),Z3810⟩,⟨Z486,Z1428,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z4041⟩,⟨(R u15 Z735 15),Z1791,Z2904,(R u15 Z735 15)⟩,⟨Z1039,(R (R Z2008 u111 111) u119 119),Z3488,Z1039⟩⟩,⟨⟨Z288,Z1247,Z2253,Z3868⟩,⟨(R u15 Z529 15),(R (R Z1496 u95 95) u125 125),(R (R Z2671 u50 50) u60 60),Z4108⟩,⟨(R u32 Z793 32),(R u98 Z1836 98),(R (R (R Z3013 u114 114) u121 121) u124 124),(R u32 Z793 32)⟩,⟨(R Z1074 u81 81),Z2037,Z3578,(R Z1074 u81 81)⟩⟩,⟨⟨Z330,(R u18 Z1306 18),Z2329,Z3906⟩,⟨Z615,Z1536,(R (R Z2748 u119 119) u125 125),(R (R Z4156 u60 60) u124 124)⟩,⟨Z924,(R (R Z1900 u97 97) u109 109),(R (R Z3227 u125 125) u128 128),Z924⟩,⟨(R u82 Z1119 82),Z2057,Z3644,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1132,(R u57 Z2074 57),Z3683⟩,⟨Z345,(R u82 Z1325 82),(R u45 Z2335 45),Z3914⟩,⟨(R u15 Z621 15),(R u32 Z1618 32),Z2755,Z4164⟩,⟨Z950,(R u34 Z1911 34),(R u63 (R u32 Z3268 32) 63),Z950⟩⟩,⟨⟨Z139,Z1182,(R u98 Z2151 98),Z3758⟩,⟨(R u1 Z423 1),(R u123 Z1376 123),Z2472,Z3950⟩,⟨Z701,Z1765,(R Z2804 u114 114),Z701⟩,⟨(R u82 Z1000 82),Z1971,Z3339,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1227,(R u123 Z2210 123),Z3826⟩,⟨Z498,(R Z1468 u31 31),(R (R Z2616 u55 55) u59 59),Z4049⟩,⟨Z777,Z1799,(R Z2911 u128 128),Z777⟩,⟨Z1051,Z2015,Z3496,Z1051⟩⟩,⟨⟨(R u15 Z302 15),Z1262,Z2267,Z3881⟩,⟨Z546,(R u32 Z1501 32),(R (R Z2694 u114 114) u124 124),Z4115⟩,⟨Z821,(R u98 Z1841 98),(R (R u123 (R Z3068 u121 121) 123) u124 124),Z821⟩,⟨(R u18 Z1087 18),Z2043,Z3596,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1153 u31 31) u55 55),(R u57 (R u45 Z2083 45) 57),Z3718⟩,⟨Z392,(R u82 Z1334 82),Z2368,Z3923⟩,⟨(R u45 (R u15 Z631 15) 45),(R u32 (R Z1630 u31 31) 32),Z2768,(R u45 (R u15 Z631 15) 45)⟩,⟨Z962,(R u34 Z1922 34),Z3317,Z962⟩⟩,⟨⟨Z176,(R u32 Z1191 32),(R u98 Z2158 98),Z3774⟩,⟨(R u65 Z443 65),(R u32 Z1395 32),(R (R Z2484 u111 111) u128 128),(R (R Z3959 u60 60) u124 124)⟩,⟨Z719,(R Z1770 u33 33),(R Z2880 u55 55),Z719⟩,⟨(R u82 Z1010 82),(R (R Z1984 u47 47) u55 55),Z3458,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1233 u96 96),Z2224,Z3837⟩,⟨(R u15 Z513 15),(R (R Z1473 u31 31) u61 61),(R u123 Z2629 123),Z4059⟩,⟨(R u15 Z781 15),(R u34 Z1810 34),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u15 Z781 15)⟩,⟨Z1058,Z2020,Z3540,Z1058⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1286 u81 81) u121 121),(R u45 Z2283 45),Z3885⟩,⟨Z565,(R u32 Z1513 32),Z2700,Z4135⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u45 Z1866 45),(R Z3200 u61 61),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1103 82),Z2047,Z3620,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1158,(R u34 Z2119 34),Z3724⟩,⟨Z402,Z1344,Z2374,Z3931⟩,⟨Z650,(R u98 Z1736 98),Z2782,Z650⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),Z3323,(R u18 Z971 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1200 32),Z2170,Z3800⟩,⟨(R u65 Z452 65),(R u32 Z1411 32),Z2488,Z4034⟩,⟨Z723,Z1781,Z2897,Z723⟩,⟨Z1027,Z1997,Z3464,Z1027⟩⟩,⟨⟨Z275,(R u57 Z1239 57),Z2241,Z3854⟩,⟨Z522,Z1490,Z2647,Z4064⟩,⟨(R u32 (R u15 Z785 15) 32),(R u98 Z1827 98),(R (R Z2991 u50 50) u60 60),(R u32 (R u15 Z785 15) 32)⟩,⟨Z1069,Z2029,Z3559,Z1069⟩⟩,⟨⟨(R u15 Z320 15),(R u18 Z1299 18),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3900⟩,⟨Z612,Z1533,(R (R Z2726 u55 55) u61 61),Z4140⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1875 u33 33),(R (R Z3224 u125 125) u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1113 82),Z2054,Z3639,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1177 u95 95) u119 119),(R u34 Z2132 34),Z3737⟩,⟨Z406,(R (R Z1364 u31 31) u59 59),Z2448,Z3939⟩,⟨(R (R Z668 u79 79) u109 109),Z1751,Z2793,(R (R Z668 u79 79) u109 109)⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),Z3331,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1212,(R (R Z2193 u47 47) u59 59),Z3813⟩,⟨Z488,(R (R Z1442 u96 96) u124 124),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z4044⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R Z1793 u97 97),(R (R Z2906 u119 119) u128 128),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1043,(R (R Z2009 u111 111) u119 119),Z3489,Z1043⟩⟩,⟨⟨(R Z294 u66 66),(R u57 Z1248 57),Z2254,Z3873⟩,⟨(R u15 Z530 15),(R (R Z1497 u95 95) u125 125),(R (R Z2673 u50 50) u60 60),Z4109⟩,⟨(R u32 Z794 32),(R u98 Z1837 98),(R (R (R Z3015 u114 114) u121 121) u124 124),(R u32 Z794 32)⟩,⟨Z1076,Z2039,Z3579,Z1076⟩⟩,⟨⟨Z332,(R u82 Z1316 82),(R u45 Z2330 45),Z3907⟩,⟨Z616,Z1545,(R Z2749 u119 119),Z4157⟩,⟨Z935,(R (R Z1903 u97 97) u109 109),(R Z3229 u128 128),Z935⟩,⟨(R u82 Z1120 82),Z2058,Z3649,(R u82 Z1120 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
