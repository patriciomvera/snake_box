import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2499736 : Store4 := (node (node (node (node (node (lf 90119) (lf 3288702993) (lf 972895731106496662) (lf 3342701)) (node (lf 113811198697611) (lf 3825639449) (lf 128108608413863) (lf 131951865233436)) (node (lf 10404224881745549475850) (lf 113812943986823) (lf 7852548147) (lf 10404224881745549475850)) (node (lf 15637749927) (lf 53331750412365) (lf 3309861) (lf 15637749927))) (node (node (lf 13355835527) (lf 1080961229026295952) (lf 119311441666201) (lf 3473785)) (node (lf 3422740499) (lf 103916399648923) (lf 1925227) (lf 123157785346106)) (node (lf 8117414157133615890572) (lf 14564270279) (lf 1761463) (lf 8117414157133615890572)) (node (lf 102815948431499) (lf 132505178595529) (lf 3522871) (lf 102815948431499))) (node (node (lf 5033385995) (lf 3825639475) (lf 123709890863261) (lf 83572547584016)) (node (lf 99516339658901) (lf 4094074909) (lf 68726792478765) (lf 131955757547606)) (node (lf 123705863938193) (lf 113263389532298) (lf 139104127525053) (lf 123705863938193)) (node (lf 11611234445) (lf 5704933395) (lf 3342661) (lf 11611234445))) (node (node (lf 1171471) (lf 31339772796967) (lf 123709890896033) (lf 113259898847256)) (node (lf 118207768879251) (lf 4094042145) (lf 1974385) (lf 138554572243056)) (node (lf 10846928735012546469894) (lf 1695823) (lf 3416479) (lf 10846928735012546469894)) (node (lf 1360112928808026126) (lf 14832836821) (lf 3440993) (lf 1360112928808026126)))) (node (node (node (lf 1204363) (lf 7583703057) (lf 6510288983) (lf 3441009)) (node (lf 1187857) (lf 466969) (lf 1908841) (lf 102266795671606)) (node (lf 102265051635858) (lf 1035945575865450695) (lf 203417436438578) (lf 102265051635858)) (node (lf 15637881001) (lf 62127843434513) (lf 3162411) (lf 15637881001))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 977398781112287384) (lf 3375485)) (node (lf 5570453523) (lf 103366643826858) (lf 1630362445917274154) (lf 138550948364346)) (node (lf 1288081172622131214) (lf 15638077641) (lf 7852466233) (lf 1288081172622131214)) (node (lf 129204361715851) (lf 132505178595473) (lf 3277117) (lf 129204361715851))) (node (node (lf 10403045515) (lf 7852236853) (lf 1008927826794610844) (lf 102264245534736)) (node (lf 1237015) (lf 8389107741) (lf 13429788191944845393964) (lf 1917034)) (node (lf 1417385) (lf 7315497035) (lf 139104060407996) (lf 1417385)) (node (lf 15906250925) (lf 14363033811) (lf 3244369) (lf 15906250925))) (node (node (lf 3154255887) (lf 1396146674501730326) (lf 123709555343520) (lf 126454038577176)) (node (lf 1253401) (lf 175925887369248) (lf 1657386792527921232) (lf 1253401)) (node (lf 127005338443943) (lf 12322848423588720623630) (lf 3547567) (lf 127005338443943)) (node (lf 96218744414351) (lf 14832803989) (lf 3342691) (lf 96218744414351)))) (node (node (node (lf 4764852231) (lf 97318524493969) (lf 5973385241) (lf 3359091)) (node (lf 6493974569610265067656) (lf 1531963) (lf 7584161865) (lf 123157516910646)) (node (lf 121506840682651) (lf 1646665) (lf 958549) (lf 121506840682651)) (node (lf 58827831877675) (lf 53331750363153) (lf 3522863) (lf 58827831877675))) (node (node (lf 92919001391241) (lf 11289668611578937106450) (lf 68725987057741) (lf 3539325)) (node (lf 12013723795) (lf 102816283967642) (lf 129758144512170) (lf 126457662455886)) (node (lf 270361) (lf 8560262142083443769480) (lf 206715971371064) (lf 270361)) (node (lf 1053944578930204810) (lf 132506252353737) (lf 3440961) (lf 1053944578930204810))) (node (node (lf 13624369291) (lf 16443154611) (lf 6376054863) (lf 123154966773776)) (node (lf 5838675991) (lf 103916399599773) (lf 132507057873069) (lf 128657893703776)) (node (lf 1368103) (lf 14027432139) (lf 3162371) (lf 1368103)) (node (lf 1433647) (lf 6241820755) (lf 3342675) (lf 1433647))) (node (node (lf 3154239495) (lf 12282388647) (lf 1884387) (lf 100066027552796)) (node (lf 7969822186296669536392) (lf 1679561) (lf 132507057856721) (lf 7969822186296669536392)) (node (lf 1035927981128999046) (lf 114912858300559) (lf 3244315) (lf 1035927981128999046)) (node (lf 96768768655502) (lf 47834326425623) (lf 3539303) (lf 96768768655502)))) (node (node (node (lf 9597689991) (lf 132503030800529) (lf 123709622509781) (lf 3375481)) (node (lf 7674638256168252850312) (lf 1414163272303001626) (lf 132506789159081) (lf 138550679928886)) (node (lf 6936696433977169445004) (lf 5973352521) (lf 16913440948) (lf 6936696433977169445004)) (node (lf 10994736874783114616842) (lf 123709085573325) (lf 3309875) (lf 10994736874783114616842))) (node (node (lf 1138699) (lf 102816619585683) (lf 12839492372788570325020) (lf 3441023)) (node (lf 7748434236364146507923) (lf 4094124061) (lf 68727060930667) (lf 1753174)) (node (lf 6509830173) (lf 1486230763086635018) (lf 1711436585663037532) (lf 6509830173)) (node (lf 7315267629) (lf 8855446076609906966728) (lf 3178821) (lf 7315267629))) (node (node (lf 95118293082253) (lf 16443220149) (lf 12986944728738600517664) (lf 138548129792016)) (node (lf 5838659591) (lf 139100905906333) (lf 1135039063399416012) (lf 131956831289446)) (node (lf 30239724199943) (lf 14832771277) (lf 3260675) (lf 30239724199943)) (node (lf 25841409253391) (lf 7852499029) (lf 3342681) (lf 25841409253391))) (node (node (lf 113809185431691) (lf 3825655849) (lf 1612345848116297766) (lf 1277980)) (node (lf 1946378251) (lf 1630279) (lf 132506990739632) (lf 1946378251)) (node (lf 3825606697) (lf 114363102478478) (lf 3178789) (lf 3825606697)) (node (lf 3288719401) (lf 12617996332616565440534) (lf 3391851) (lf 3288719401))))) (node (node (node (node (lf 141838208024582) (lf 7583703085) (lf 1777753) (lf 3285391)) (node (lf 113811198697607) (lf 466997) (lf 15504007335) (lf 138548935098396)) (node (lf 102814874558611) (lf 118210990497927) (lf 7852417075) (lf 102814874558611)) (node (lf 12416589993) (lf 53331750412361) (lf 3326245) (lf 12416589993))) (node (node (lf 11208417415) (lf 1080961228892078224) (lf 123709622493337) (lf 3539321)) (node (lf 5570224147) (lf 103916399583387) (lf 58830516477995) (lf 126456320278586)) (node (lf 1812127759) (lf 15638012103) (lf 15436791990) (lf 1812127759)) (node (lf 129205167038635) (lf 114912858284177) (lf 3359035) (lf 129205167038635))) (node (node (lf 5033517067) (lf 4094074931) (lf 139103322218653) (lf 85771570872336)) (node (lf 117108525703317) (lf 8389107765) (lf 68727060930637) (lf 138552827412566)) (node (lf 123705863905425) (lf 128656552321162) (lf 139104597410012) (lf 123705863905425)) (node (lf 15906218155) (lf 5839151123) (lf 3244363) (lf 15906218155))) (node (node (lf 1140973579) (lf 31339772698647) (lf 123709823844560) (lf 117657945423896)) (node (lf 100615582834823) (lf 3825606689) (lf 62129722695729) (lf 100615582834823)) (node (lf 10847144912192706764806) (lf 44535523139599) (lf 3449251) (lf 10847144912192706764806)) (node (lf 97318524510375) (lf 16443449557) (lf 3490145) (lf 97318524510375)))) (node (node (node (lf 9799024774) (lf 91882494582086001678942224) (lf 5973401673) (lf 3457393)) (node (lf 97317584773263) (lf 101717107974297) (lf 7584161895) (lf 113261912113206)) (node (lf 102265051635850) (lf 963883583378350214) (lf 203416228479026) (lf 102265051635850)) (node (lf 8560118009301034123400) (lf 62128917192781) (lf 3244331) (lf 8560118009301034123400))) (node (node (lf 84122371432583) (lf 3959873587) (lf 1810525) (lf 3391869)) (node (lf 10403094675) (lf 103366643826842) (lf 1630361895557480490) (lf 117661569302606)) (node (lf 1288081172219478030) (lf 14027399305) (lf 7047159865) (lf 1288081172219478030)) (node (lf 129205167022219) (lf 132506252353741) (lf 3350935) (lf 129205167022219))) (node (node (lf 11476787339) (lf 12416622771) (lf 1135028616360984732) (lf 113259361976336)) (node (lf 1677910035) (lf 95509714816837451367415836) (lf 13429788193594314162220) (lf 1966192)) (node (lf 1482921) (lf 6241787981) (lf 1139544861982818492) (lf 1482921)) (node (lf 12684992653) (lf 14228807826) (lf 3260753) (lf 12684992653))) (node (node (lf 5301739535) (lf 1396146124410372118) (lf 1013430876934635680) (lf 128653061865496)) (node (lf 6789122479188201341064) (lf 175925618933792) (lf 1657386792527921200) (lf 6789122479188201341064)) (node (lf 100617059360903) (lf 12322848423588720590862) (lf 3383707) (lf 100617059360903)) (node (lf 792729753094504590) (lf 16443416725) (lf 3359079) (lf 792729753094504590)))) (node (node (node (lf 2617434119) (lf 132503030849705) (lf 6510288969) (lf 3391859)) (node (lf 7674566190327676371080) (lf 33539064487963) (lf 7584161833) (lf 126456051843126)) (node (lf 103914386186389) (lf 5436416071) (lf 958517) (lf 103914386186389)) (node (lf 58827831894059) (lf 62128917192721) (lf 3211569) (lf 58827831894059))) (node (node (lf 110511187435657) (lf 102816619602099) (lf 53332555702301) (lf 3359103)) (node (lf 12013756563) (lf 1548349) (lf 129758144315562) (lf 128656685744206)) (node (lf 270353) (lf 1663051) (lf 206715166064696) (lf 270353)) (node (lf 3288703019) (lf 123709085524113) (lf 3506497) (lf 3288703019))) (node (node (lf 13624500363) (lf 12685090997) (lf 778327) (lf 126453501706256)) (node (lf 3691175955) (lf 139100906021037) (lf 139104127639757) (lf 131956428636256)) (node (lf 30239724216359) (lf 14832738507) (lf 3187075) (lf 30239724216359)) (node (lf 26941189349415) (lf 7852433491) (lf 3424599) (lf 26941189349415))) (node (node (lf 5301985295) (lf 828762948696850582) (lf 1917155) (lf 102265050841116)) (node (lf 7969822190145161576584) (lf 1745097) (lf 132507057856689) (lf 7969822190145161576584)) (node (lf 1384489) (lf 113813078204559) (lf 3440927) (lf 1384489)) (node (lf 96218677297294) (lf 12617996333166656897094) (lf 3178857) (lf 96218677297294)))) (node (node (node (lf 13355786375) (lf 797232803100295312) (lf 119311441764505) (lf 3408249)) (node (lf 7674638256168252833928) (lf 1414163272302936090) (lf 131957033582792) (lf 113262180548666)) (node (lf 8117414157133615939732) (lf 7047094345) (lf 16443408564) (lf 8117414157133615939732)) (node (lf 10994736881380184383498) (lf 132505178595533) (lf 3326259) (lf 10994736881380184383498))) (node (node (lf 2885804043) (lf 100067639189650) (lf 139103322218709) (lf 3473791)) (node (lf 86321931657363) (lf 8389107771) (lf 62129722712141) (lf 123159664394326)) (node (lf 6509830169) (lf 1486246156249423882) (lf 1711436585663037500) (lf 6509830169)) (node (lf 7315365933) (lf 8855378520966094717072) (lf 3227973) (lf 7315365933))) (node (node (lf 112710479126669) (lf 16443154581) (lf 12986944728738600452128) (lf 85772107743256)) (node (lf 5838921751) (lf 1135011022027194524) (lf 1080994218401956012) (lf 138553901154406)) (node (lf 56628540203047) (lf 15906513101) (lf 3293443) (lf 56628540203047)) (node (lf 1360113478899417126) (lf 14564368595) (lf 3244381) (lf 1360113478899417126))) (node (node (lf 96216999387271) (lf 3825655833) (lf 1612345848116068390) (lf 123155772080156)) (node (lf 3959660571) (lf 56630687948871) (lf 132506990543024) (lf 3959660571)) (node (lf 7046832169) (lf 114363102445710) (lf 3195173) (lf 7046832169)) (node (lf 3288719377) (lf 14564384967) (lf 3457387) (lf 3288719377))))) (node (node (node (node (lf 1138823) (lf 3288670225) (lf 5973401685) (lf 3375473)) (node (lf 783705509597364358) (lf 3825541145) (lf 15503777959) (lf 1425454)) (node (lf 102814874558603) (lf 127008023109831) (lf 203417436569682) (lf 102814874558603)) (node (lf 15637815465) (lf 62128917192783) (lf 3162407) (lf 15637815465))) (node (node (lf 13355901063) (lf 1466419) (lf 123709622395033) (lf 3187075)) (node (lf 3422773267) (lf 102816351084699) (lf 1630362445917470794) (lf 128655343566906)) (node (lf 1288081172622163990) (lf 13490512009) (lf 7852597337) (lf 1288081172622163990)) (node (lf 102816082649227) (lf 132506252353743) (lf 3391803) (lf 102816082649227))) (node (node (lf 10403029131) (lf 4094107701) (lf 139103053717661) (lf 95667175669776)) (node (lf 954862087250813074) (lf 4094009373) (lf 68727060930605) (lf 1835104)) (node (lf 88521156264080) (lf 5436448843) (lf 139104597409980) (lf 88521156264080)) (node (lf 12685025453) (lf 1522263958689046546) (lf 3457359) (lf 12685025453))) (node (node (lf 1140973575) (lf 1396146674501828646) (lf 123709823844512) (lf 1245208)) (node (lf 118207768879239) (lf 175925887434800) (lf 62129722499121) (lf 118207768879239)) (node (lf 100617059377319) (lf 43435743043599) (lf 3482023) (lf 100617059377319)) (node (lf 97318524510351) (lf 14564368533) (lf 3514795) (lf 97318524510351)))) (node (node (node (lf 1105927) (lf 97318524526737) (lf 5973401625) (lf 3482023)) (node (lf 114908697043081) (lf 101717107875993) (lf 7047274569) (lf 117659958689846)) (node (lf 102264984453258) (lf 1035941177416278150) (lf 2007157) (lf 102264984453258)) (node (lf 1400875) (lf 53331750395921) (lf 3309867) (lf 1400875))) (node (node (lf 92919001325703) (lf 3691405331) (lf 68725987057749) (lf 3416479)) (node (lf 12013707411) (lf 103366643761306) (lf 130307900137643) (lf 1687630)) (node (lf 1318945) (lf 15638143177) (lf 206715971502168) (lf 1318945)) (node (lf 837765199746654346) (lf 123709085556881) (lf 3375425) (lf 837765199746654346))) (node (node (lf 13624270987) (lf 12685058227) (lf 6510338127) (lf 117657408552976)) (node (lf 1677910023) (lf 103916399665309) (lf 139104396091627) (lf 2064508)) (node (lf 1482925) (lf 7315529805) (lf 1139544861982818492) (lf 1482925)) (node (lf 15906349229) (lf 1744981) (lf 3342673) (lf 15906349229))) (node (node (lf 3154239499) (lf 12416639155) (lf 7181492323) (lf 131951596797976)) (node (lf 7969714099905612644488) (lf 696397) (lf 1657386792527724592) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 12322848423038629232654) (lf 3244303) (lf 127005875364007)) (node (lf 96768768688294) (lf 1761367) (lf 3424615) (lf 96768768688294)))) (node (node (node (lf 4764917767) (lf 132503030849681) (lf 6510288921) (lf 3424627)) (node (lf 7674638247921714299016) (lf 33539064422427) (lf 13282160193960348811304) (lf 128655075131446)) (node (lf 121508719763613) (lf 5973286983) (lf 139104664330421) (lf 121508719763613)) (node (lf 58827026554891) (lf 101553310987325458780586000) (lf 3162419) (lf 58827026554891))) (node (node (lf 900812294115631238) (lf 100617462112403) (lf 68725987057693) (lf 3383707)) (node (lf 14161240211) (lf 4094124085) (lf 129207784521898) (lf 131955220676686)) (node (lf 6509830161) (lf 58829174317131) (lf 2072701) (lf 6509830161)) (node (lf 4094009387) (lf 132505178546321) (lf 3522881) (lf 4094009387))) (node (node (lf 86321394720907) (lf 12416622741) (lf 778319) (lf 128652524994576)) (node (lf 5838659603) (lf 139100906021021) (lf 139104396091597) (lf 138553498501216)) (node (lf 56628003282983) (lf 15906480331) (lf 3195139) (lf 56628003282983)) (node (lf 26941189349391) (lf 6241853525) (lf 3490135) (lf 26941189349391))) (node (node (lf 81605370723237347941498886) (lf 1515577) (lf 57731273482279) (lf 113260167282716)) (node (lf 1269787) (lf 1745101) (lf 132507057660081) (lf 1269787)) (node (lf 3288670247) (lf 114363102478534) (lf 3490079) (lf 3288670247)) (node (lf 1450033) (lf 12617996333166656897046) (lf 3342697) (lf 1450033)))) (node (node (node (lf 10134610055) (lf 1080961229026328744) (lf 123709622509769) (lf 3424633)) (node (lf 1204243) (lf 1414162721943142426) (lf 131957033582760) (lf 117660227125306)) (node (lf 8117414157133615939724) (lf 7047159881) (lf 1892567) (lf 8117414157133615939724)) (node (lf 102816082665643) (lf 114912858316945) (lf 3359031) (lf 102816082665643))) (node (node (lf 5033287691) (lf 102266662445202) (lf 123709890928797) (lf 3506559)) (node (lf 99516071190675) (lf 68723570860077) (lf 62129722712109) (lf 126458199326806)) (node (lf 88521223381137) (lf 129206509478091) (lf 1711436585662906428) (lf 88521223381137)) (node (lf 11879686315) (lf 1728595) (lf 3260741) (lf 11879686315))) (node (node (lf 918828891648401546) (lf 9002857885867424759956) (lf 12986944728738332016672) (lf 100065759117336)) (node (lf 84023517546404981246148614) (lf 4094107697) (lf 1135037413930401964) (lf 131957099724906)) (node (lf 56628003266567) (lf 15906611405) (lf 3326211) (lf 56628003266567)) (node (lf 1360113478899417102) (lf 14832804051) (lf 3318163) (lf 1360113478899417102))) (node (node (lf 113809185431687) (lf 466999) (lf 1612345298024710182) (lf 126454307012636)) (node (lf 3959644179) (lf 56630151012359) (lf 132506722107568) (lf 3959644179)) (node (lf 11879653543) (lf 113813011087502) (lf 3227941) (lf 11879653543)) (node (lf 7583703087) (lf 14430134471) (lf 3178861) (lf 7583703087))))) (node (node (node (node (lf 1204359) (lf 7583703081) (lf 53332287348809) (lf 3408241)) (node (lf 927820697673220230) (lf 466985) (lf 1044962122311188646) (lf 131953073193006)) (node (lf 85772310036618) (lf 118211393151111) (lf 203417436569650) (lf 85772310036618)) (node (lf 12416524425) (lf 53331750412305) (lf 3211559) (lf 12416524425))) (node (node (lf 13356032135) (lf 3691421747) (lf 1008925627905638600) (lf 3219847)) (node (lf 5570256915) (lf 846779546229620890) (lf 1630362445917470762) (lf 131953878499386)) (node (lf 1288081172622163982) (lf 14564335817) (lf 7852597305) (lf 1288081172622163982)) (node (lf 129205167055019) (lf 123709085573265) (lf 3522875) (lf 129205167055019))) (node (node (lf 13624254603) (lf 7852204085) (lf 139103053652125) (lf 100065222246416)) (node (lf 954862087519248530) (lf 8389107757) (lf 13429734148749316948012) (lf 1884262)) (node (lf 160532187676712) (lf 6241755211) (lf 139104597278908) (lf 160532187676712)) (node (lf 11879686285) (lf 118211795902611) (lf 3490127) (lf 11879686285))) (node (node (lf 43431850270727) (lf 1396146674501828630) (lf 123709823778976) (lf 123155503644696)) (node (lf 118209782145159) (lf 175925887434784) (lf 62129454063665) (lf 118209782145159)) (node (lf 96218610196615) (lf 12322848423588720623686) (lf 3514795) (lf 96218610196615)) (node (lf 97318524477583) (lf 16443482325) (lf 3539297) (lf 97318524477583)))) (node (node (node (lf 1543626759) (lf 132503030849709) (lf 6510288981) (lf 3539313)) (node (lf 97317584773257) (lf 101717040857256) (lf 7047274537) (lf 1490998)) (node (lf 1286173) (lf 1035945575462789254) (lf 1024117) (lf 1286173)) (node (lf 58827026571307) (lf 62128917192777) (lf 3457327) (lf 58827026571307))) (node (node (lf 110511187370119) (lf 3959840787) (lf 53332555767837) (lf 3441021)) (node (lf 10403111059) (lf 846779546229620890) (lf 129758144512202) (lf 123159127523406)) (node (lf 270365) (lf 14564270217) (lf 206715971502136) (lf 270365)) (node (lf 1053937981860438154) (lf 132505178579089) (lf 3408193) (lf 1053937981860438154))) (node (node (lf 11476885643) (lf 12148170901) (lf 794719) (lf 1179664)) (node (lf 3691192343) (lf 139100906021045) (lf 132507057873101) (lf 126458870415456)) (node (lf 12081004712) (lf 7315628109) (lf 3129438) (lf 12081004712)) (node (lf 15906218125) (lf 5973385299) (lf 3293523) (lf 15906218125))) (node (node (lf 5301723147) (lf 12416639143) (lf 194620672491619) (lf 138548666662936)) (node (lf 7969822190145161576596) (lf 178126521466952) (lf 1657386792259289136) (lf 7969822190145161576596)) (node (lf 127005338427527) (lf 114912858300615) (lf 3211543) (lf 127005338427527)) (node (lf 96768768688270) (lf 48934106587159) (lf 3457383) (lf 96768768688270)))) (node (node (node (lf 4765048839) (lf 132503030833297) (lf 103971162662587912732344344) (lf 3252619)) (node (lf 7674638256168252850316) (lf 1414163272303001642) (lf 132506789404841) (lf 131953610063926)) (node (lf 121506572181645) (lf 7047028807) (lf 16913440980) (lf 121506572181645)) (node (lf 10994520702001000833034) (lf 101553901283135817486237712) (lf 3277107) (lf 10994520702001000833034))) (node (node (lf 900812294652502150) (lf 102816485367955) (lf 68725718491165) (lf 3408255)) (node (lf 14161436819) (lf 4094124077) (lf 1941613) (lf 138552290541646)) (node (lf 794657) (lf 58829174300683) (lf 68727329366077) (lf 794657)) (node (lf 4094042157) (lf 132506252353681) (lf 3547567) (lf 4094042157))) (node (node (lf 112709673787531) (lf 16443187381) (lf 1843297) (lf 131951059927056)) (node (lf 3691175943) (lf 139100905971869) (lf 139104396091565) (lf 128658296356966)) (node (lf 56628540153895) (lf 13758980237) (lf 3227907) (lf 56628540153895)) (node (lf 26941189316623) (lf 7852466261) (lf 3277145) (lf 26941189316623))) (node (node (lf 96216999387275) (lf 3825655861) (lf 1612345848116297798) (lf 117658213859356)) (node (lf 1946378259) (lf 14228750536) (lf 132506990739664) (lf 1946378259)) (node (lf 3825541159) (lf 936862535504150670) (lf 3522847) (lf 3825541159)) (node (lf 3288719405) (lf 12617996333166656798742) (lf 3359083) (lf 3288719405)))) (node (node (node (lf 11208351879) (lf 1080961229026328720) (lf 123709622509721) (lf 3449251)) (node (lf 1812127763) (lf 103916399648939) (lf 128108541313192) (lf 1523770)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 1892535) (lf 8117414155484147122316)) (node (lf 129204361732267) (lf 123709085573321) (lf 3424567) (lf 129204361732267))) (node (node (lf 2885902347) (lf 1482805) (lf 139103322218701) (lf 3539327)) (node (lf 117108257235091) (lf 68723570860061) (lf 68726792478797) (lf 128657222615126)) (node (lf 123705863938201) (lf 129206509461643) (lf 139104664527069) (lf 123705863938201)) (node (lf 12684992683) (lf 5839167571) (lf 3293509) (lf 12684992683))) (node (node (lf 918828892453707914) (lf 1499191) (lf 123709890961617) (lf 102264782405656)) (node (lf 100615582834835) (lf 4094107681) (lf 1135039063399170220) (lf 138554169589866)) (node (lf 56628540137479) (lf 15906480269) (lf 3350935) (lf 56628540137479)) (node (lf 1360113478899384334) (lf 16443416787) (lf 3375457) (lf 1360113478899384334))) (node (node (lf 113811198713999) (lf 3825655833) (lf 15638257831) (lf 128653330300956)) (node (lf 3959644171) (lf 118211393167559) (lf 1085497268139327664) (lf 3959644171)) (node (lf 12416524455) (lf 1712209) (lf 3260709) (lf 12416524455)) (node (lf 62125695688721) (lf 14430036119) (lf 3244397) (lf 62125695688721))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x191610481fd0c89 0xde2371c32705ed 0x772372c37d063e 0x18d42f546e780d2) (w 0x1ba624586ce8bd7 0xde2375c6350b59 0x15a42da46ed873a 0x1bbe30f861c8b6b)) (q (w 0x82417546f18b62 0x1bd621082f68de7 0x178630e861f0bc1 0x14b230ec44f08b9) (w 0x18cc2a746f78916 0x18d4319456b8ad6 0x1bee2a785df0df3 0x17ac30c46fd88ba))) (q (q (w 0x1bfe24586f708ee 0x17ba2d1c6350b45 0x1c0623e85ef8aca 0x153c37cc6f90c31) (w 0x18cc31a86048e07 0xbda382c54f09de 0x15da1cec39d0746 0x185c2ff43a38ad2)) (q (w 0x1c26264857d0e0f 0xbbc26487070b75 0x1c2e0d381f28e0f 0xbaa386c15b03b5) (w 0x18f42a7470f83fa 0x153c2b4863e8c7b 0xae434045778aee 0x1c4e17c837a8e23)))) (q (q (q (w 0x194238ac44f0d89 0x13ba38bc1370266 0x1814175845d0a56 0x1b1a38cc5ad0bbe) (w 0x165238dc6b9060a 0x9f413245958c4a 0x1c7e26684f68e3b 0x12ba390c6170b75)) (q (w 0xe942344723899a 0x1c9e16a82aa8e4b 0x178a394c28d01d5 0x16ce2d985e38bca) (w 0x11a22e2c60d0b89 0x17942e3472b8762 0x158e2b1859e8b8f 0x167e315862d0b5d))) (q (q (w 0x2a2d2c62d0b49 0x1cb634f8103020a 0x160c177855f0b81 0x10ec1cf82f68e5f) (w 0x1cc62328469087e 0x153a399c30506e9 0xe6423346398c72 0x109421182f7087e)) (q (w 0x10ec17b47358e62 0x106c37a4737887e 0x16ce2d982e88deb 0x42239cc5650b1d) (w 0xbda084c10b0012 0x18d42ce410b8732 0x174e30f85d28b3b 0x18ea2b9c5630ae5))))) (q (q (q (q (w 0x163e2a7858f0c1a 0x15a42c8473b83be 0x1a44204868c8b23 0x1cf6316862a8d1b) (w 0x1a422b3c5670ae9 0x16e4177457584fa 0x51c2af85828e7f 0x158430985088abf)) (q (w 0x12ce0d384b28ac3 0xdea2c1c709028d 0x134042470985fe 0xbda042c37b06ea) (w 0x1d06233837506a6 0x7ca3a1c4530d71 0xae4341474582da 0x1bac31947478576))) (q (q (w 0xb24319c54f05d2 0x1a8c15c867c8dd7 0x11ee245847a8e93 0x7ba3a5c46d0da1) (w 0x1d3e040874d834a 0x13ec27c8329093d 0x1d4e128823c8ea3 0x13f22bbc5770251)) (q (w 0x182a3aac327065a 0x18d42fb45658aca 0x1002305c6190bef 0x187c30a4757877a) (w 0xdf41a883428c2b 0x18d4308475986f6 0x18d6287853c8c23 0x167e29e859f05cd)))) (q (q (q (w 0x1d6e347815b0d8d 0x14ca198c1890661 0x94c155475d8c32 0x1cf430d475f8496) (w 0x1d8e2d682e68ec3 0x15e43b2c6250aa1 0x6543b3c1470006 0x18b43094769831e)) (q (w 0x154c2a880028c27 0x154e18f830e8aa3 0x1422303c73d0c0d 0x154c1bc476b8a1e) (w 0x6f40d8455386fa 0x1dbe11582668edb 0x169a3b8c15b03c1 0x14425a45698ad2))) (q (q (w 0x13425a45a7809e 0x9f417547738096 0x1dde24585328eeb 0x7ba3bcc4cd0961) (w 0xacc2a3477b834e 0x13342a1477d8a1a 0x1e0628f84708eff 0x10023c1c3e30a35)) (q (w 0x17ea3c2c6f501c2 0x7240f745fb8c1a 0x7140f7460d8386 0x5f40f74787837e) (w 0x17e631685f88f13 0xa5a3c5c3a106f5 0xf9c2a4478d8ad2 0x1e4628786b68f1f)))))) (q (q (q (q (q (w 0x195a3c9c3a508c5 0x7f43cac68703f6 0x19143ca479783a2 0x17b630f85ec8c8b) (w 0xdd230fc3e105ed 0x534111479585fe 0x13ec0c2849e8f33 0xf8c17b479b89ee)) (q (w 0x106420e82f68f3b 0x1e8619082f68f3f 0x87a3d1c40d0a61 0xf2a10fc2210292) (w 0xe7c085422187ba 0xe7e39c81dc8217 0xbbc00187650b71 0x1d961d882f68b73))) (q (q (w 0x10a4234835908c9 0x51a3d2c2f105ea 0xc9c232472f8e5e 0xf8c2a147a788ce) (w 0x16ce2d984588f53 0x14c23d5c0690c8d 0x143c37cc54f0df2 0x1ebe37d84588f5b)) (q (w 0x4a23d8c51d08e1 0xeea2b9c2670ae6 0xbcc23184650282 0xd7426e47b385ea) (w 0x1224286852c8f6b 0x1ee625c84a48f6f 0xe5417787210b91 0x109421182f68b93)))) (q (q (q (w 0x1eee24484fc8e43 0xa24175853303ea 0xeae1d587648f7b 0x1d9612882590551) (w 0x7ca3dfc0fb0249 0x1241bc47898f12 0xe0c22e47c180a2 0x1f1631b854e8f87)) (q (w 0x18da3e3c4350f5d 0x18ae2a7862b0c5a 0x1704177462d8a72 0x18de314853a8b83) (w 0x18fa2eac5e50ba9 0x153c14e85e58ad2 0x16862db85a08f93 0x16de2a782670c7e))) (q (q (w 0x1f2e1bc802106e9 0x1f2c18747cd874a 0x1c0c37b47cf86ea 0x1f4606d81248e07) (w 0x1f4e1ae835b08c5 0xbba3eac48b08ed 0x181c29c45bb8b76 0xcf43e7460789d2)) (q (w 0xbba3ebc2f70216 0x6e438345bf8b7e 0x17862f0852c8e0f 0x99a2f2c5e50a9d) (w 0x14c1a047d981b6 0xa623edc4b1095e 0xf8423445e58bca 0x1ac09347dd88ce))))) (q (q (q (q (w 0x1ece21e87b28fbf 0xa2adc55b0005 0x1554001455d8aba 0x155e2ab80028aab) (w 0x51a001c5590005 0x15ec0a345598af2 0x15ee2be81468af3 0x51a2bec57f028d)) (q (w 0x16f417741478b02 0x15fe31f854e85df 0x16122a7c63b0a9d 0x18942c445818c4a) (w 0x155631385548b0b 0x155a2bcc6270af1 0x185c2bd45578c2e 0x162630b85ba8af7))) (q (q (w 0xa2ddc6030b95 0x180c2be40038c06 0xbbe30182ee8afb 0x156a2dec5dd0b9d) (w 0x17742df455b8bba 0x166e2d5859a8b7f 0x1f422aec5ab0ab9 0x10142df45ab88a6)) (q (w 0xbe41ba45cb8816 0x52424f84fc8b9f 0x1e6c2eec4dd0392 0x14ec16e852e8c07) (w 0x159439e861909d6 0x185e2a787c50ad6 0x1cba312c35d09f5 0x123c39746278632)))) (q (q (q (w 0x13c0d7463b891a 0x1f462b585ac8c7f 0xd0a3f0c4d50f35 0xdec1ba87e3809a) (w 0x13f40e484dc8fcb 0x73426d47e789ee 0xb1c2af47e98a8e 0x1fb63e882ea8fd7)) (q (w 0xeb43f7c14108cd 0x12c0d747f18882 0x1fd62d682e88fe7 0x1fde17586f10a65) (w 0x1fe631e85670249 0x19e03382fd06d5 0xdea3e8c7d105cd 0x1fee0268005061e))) (q (q (w 0x70c26f47fd8686 0x200600f800a8fff 0x1ee2401c4cd0fb5 0x143c23686f70c16) (w 0x1c4e03087128c17 0xd4078480587ee 0x1314261872e900f 0x1fa63f485429013)) (q (w 0x1522405c2bb0c65 0x96428d480d84b2 0x12ba12cc5430a92 0x111c17b480f86a6) (w 0x157c3004445888a 0x1ea61f087a8888f 0x4ec173481184b2 0x204e25c85388277))))))) (q (q (q (q (q (q (w 0x1e6a263c5ff098d 0xbcc12c48158a3a 0xc8c18f84f6902f 0x13ec19484f89033) (w 0xd2c1a383669037 0x16242ed843886cf 0x141405483c48873 0xd5c04945db8a0e)) (q (w 0x13bc1a78706903b 0x1292383c48b09d2 0x204a40fc34f068e 0xb4c0d748138a1e) (w 0x93411d48218562 0x209615882ad1047 0x209e193832d0e3d 0xbaa414c22504cd))) (q (q (w 0x414156482b8b5a 0xeac233482d8356 0x14a6294853c905f 0x20c6417841908c9) (w 0xb9a419c4d504b1 0x20d637c877d8efa 0x12bc25a835d0ffd 0x15ec2c581988fff)) (q (w 0x20de37d845a8b17 0xfe61e180d507f1 0x1b8a41cc4cf095d 0xb9a371c3e106b2) (w 0xaec174483b8576 0xab4059823a907b 0x16140cb483f8552 0x185428248418ab2)))) (q (q (q (w 0xc407948438c72 0x211e15b8558908b 0x1512424c1cd0a8d 0xccc2e7484b89ae) (w 0x82c2bc85928b9f 0x164e05882aa8417 0xc3c012801b01e1 0xbdc2698258909b)) (q (w 0x213e025837889a7 0x2e241cc33d1071 0xbcc2244851817e 0x80c103855e90a7) (w 0x123c0ab847890ab 0x2166130852e90af 0x13f442dc1f505d5 0x217e06d812890bb))) (q (q (w 0x187a430c2f908ed 0xcf4376486386a6 0x21961aa84f68ddb 0xbda3cac3a10f29) (w 0x1ea626688270f52 0xc1439987e306f5 0xbc417a8426860b 0x1f8e17f87e4884f)) (q (w 0x1f9a2eec3550bb9 0x17743cd486590ca 0x219e2cb82308bbb 0x20ca2f0c5e108b9) (w 0xd6c17b483385ea 0x21ae17a84da90d3 0x117429984e705d5 0x15ac2f186ef0b5a))))) (q (q (q (q (w 0xdea22ec63d0c72 0xf2c200486d8602 0x2160428007003a 0x1f92269c73709a5) (w 0x209c3f2486f8642 0x1702413c2f10642 0x15ca438c2310b36 0x15a414d4573819e)) (q (w 0x21d62d0826890e7 0x14ba43bc35700b9 0x69415648798aea 0x21f60d382b090f7) (w 0x202243fc18d03dd 0xb9a248c4910926 0x1562249c2830586 0xbda440c1f703f2))) (q (q (w 0x118c441c441087a 0xad414082e6910b 0x7dc0fc8146910f 0xab412682b09113) (w 0x15ac15c87f49117 0x11fe23f81ec8feb 0x7c2446c2d50a91 0x8540f7488f80f6)) (q (w 0x224e0d382ac9123 0x7ca44ac08106f9 0x151a44bc78902e2 0xa242984899849a) (w 0x7c43b681f29137 0x227610a81f08edb 0x12d425883550681 0x22861d38466913f)))) (q (q (q (w 0xde41bd83530f41 0x228e3f887208f43 0x1fda452c07f03e1 0x5c23fbc1fd0916) (w 0x6040b84485890a 0x22a60b481ec914f 0x22ae15680b30551 0xdd2456c1c509f5)) (q (w 0x94411d48af8742 0x52410787509163 0x22d6058800a9167 0x1d9a45bc4c10a75) (w 0x69441248b9836a 0x22f611582649177 0x1d9a45fc2f908f9 0x76a0aac15d02aa))) (q (q (w 0x1d8429748c18b22 0x230e0e684de8ec3 0xaaa462c50f0a5d 0x103444d48219042) (w 0x1e2e180878a9137 0xe843f3832306f5 0x1eee1bf87ba918f 0x2326234843d0215)) (q (w 0x1b32465c86308cd 0xc8c18748cd8a1e 0x2346190830e919f 0x12d2469c46d0a0d) (w 0x192a46ac4b106aa 0xdaa46bc07300d2 0x1cc2bb436b85f6 0x236e164867a91b3)))))) (q (q (q (q (q (w 0x112a268c4d10961 0x44623184690222 0xab246ec38506d1 0x230e46a84b11186) (w 0x1e3615d878d0afd 0x65c46fc55b0b19 0x7b40248800832f 0x8ec153480183de)) (q (w 0x23860d2800a854f 0x238e15688ab1001 0xf9c28d48e5833a 0x1372473c5490a8a) (w 0x23a627c84fd06b6 0xaa2475c781113d 0x5fc0f648ed84a6 0xb4c41f417f8306))) (q (q (w 0x1e3e3c7851a907f 0x1db2017c02f01d9 0x22ca477c1f3033e 0x1e1c15648f189ae) (w 0x92c4764787833a 0x14663c785188497 0x1b323c7c3ab09f9 0x1a4a476c679086a)) (q (w 0xd7426d48f388da 0x227e0d3889e91eb 0x23de17882f30895 0x151a47cc8ed0d89) (w 0x119247ac54511ea 0x69c47448fb8806 0x59c44748fd83da 0x59c03d81ea91ff)))) (q (q (q (w 0xecc17b49018422 0x1cdc22443ad875a 0x240e1f3844506b2 0x189a482c19f09a1) (w 0x6dc0bc82450696 0x13ac29d853909d2 0x241e1c2845a8c4f 0x7f4484c48b09d5)) (q (w 0x1334406877e9217 0x15144818548901b 0xeae1d584629207 0x129a1dac3b505ed) (w 0x1fc1bc490d8326 0xb642a6490f874e 0x1c042a74911888a 0x7343a8470188da))) (q (q (w 0x102420686669227 0x1aec20a8662922b 0x12c0f64415922a 0x24561ef83ca8097) (w 0xbd421d84db0a99 0x24661958034922f 0x172025c04b03e1 0x4842a4804506be)) (q (w 0x1c8439540458236 0xedc46b491b85e2 0x6040f8491d874a 0xbc4463491f830a) (w 0xbc41a186e4918f 0xfdc17d86c68dcb 0x248e023805e9243 0x1a2a492c79f08d1))))) (q (q (q (q (w 0x145417b492780e6 0x24ae1f687429253 0x21da110c0b50441 0x9c2424877808e) (w 0x1f7e22a87de890b 0x209a1fcc45307f1 0x114c42f4327864e 0x1e861f087a088a7)) (q (w 0x241a413c44d11b9 0x2445d485f889a 0x23760e184da9177 0x229a483c46d08f1) (w 0x1372240c0270902 0xbec36d492d85e2 0x5943a8492f8d6e 0x24b424f493182da))) (q (q (w 0x24ce372830e925b 0x1b6a49ac0530aa5 0x14c0d649378916 0x5820d6c4b1095e) (w 0x8f413949398b0e 0x12c446a84de9277 0x24fe24586d6927b 0xc324a0c50f0d85)) (q (w 0xf6c078494385e6 0x41a05fc0bf0172 0x2bc08343db800e 0x251e0cf81ec928b) (w 0x12ba4a4c35f00bd 0x212a4a5c4fb06e2 0x53a28cc4d70a32 0x143c370484b8466)))) (q (q (q (w 0x253e0da8840929b 0x41a2d4c57d0b51 0x254645582ad00a2 0x238a4a9c48b0a5d) (w 0x3dc2ae4955834e 0x1ec0f940f781f2 0x256642a85c092af 0x146a4adc42908c5)) (q (w 0x146e47a88e710d6 0x239a435c8f504ae 0x12c24aec51b0392 0x24e24afc93d0392) (w 0x24b447449618af2 0x18ae3158634925b 0x2024248840b0a59 0x258e16782aa8923))) (q (q (w 0x19e24b2c19d1155 0x25a6093896781f6 0x15fa4b5c46d0d8d 0xea427e48c19182) (w 0xbec039836c92db 0x25c606d826892df 0x77c0ed803b1171 0x25d60fe82e892e7)) (q (w 0x51a1afc35f09bd 0x2a123c177048e 0x1aba4bbc0e101ca 0xc7424a46af80e6) (w 0x25e60988666863b 0x19a24bdc06d0ab5 0x9f43f6497d8262 0xf8e1f184288fdb)))))))) (q (q (q (q (q (q (q (w 0x16fa0b3c16703e1 0xa2409d497f885a 0x2606287853a8277 0x17023f5c2c30fd5) (w 0x1f0a4c1c431085a 0x10c44bf47c38826 0x261611b82aa92ff 0x14de297853709d5)) (q (w 0x129a3a6c0770e99 0x104c40449878bf6 0x2040054989881e 0x26360b581f09317) (w 0x15ac31485290f5d 0x262294c56b0ec6 0x3fc2a84763827a 0x131e2bd84c6931f))) (q (q (w 0x15fa2bdc3b709f5 0x83c0a7487390e6 0x4dc3e849918426 0xe9c234444f889e) (w 0xeb2451c8a30fa3 0x264e2348465087a 0x19dc4cac7f10e42 0x4cc09786bb0c9a)) (q (w 0x4c4331812d026e 0x21fe030887e8cef 0x15424cbc06103e1 0xe64390499981ae) (w 0x25661c589589337 0x118a453c01f114d 0x14343bf499d8216 0x4861f28120933f)))) (q (q (q (w 0x119423384230759 0x179611585e49343 0xbda4d1c1fd1015 0x269627d875506ba) (w 0x156407ec0fd131d 0x26660698998931f 0x13ea4bdc07112f5 0x26642ac49a7899a)) (q (w 0x1fbe1db87ee9353 0x118a4d2c3e11349 0xe9427e49ab8806 0x26be39b8464935b) (w 0x53a1dac3af0769 0x151210bc219042e 0x7b24d8c25704a6 0x5944d9c04b0362))) (q (q (w 0x13ec40d8902936b 0x111e22384ca936f 0xdda4dcc1fd0c65 0x180426549bb8666) (w 0x2434255855f0692 0x1c162458704937b 0x11b43e285f90955 0x270624c82f6937f)) (q (w 0x19c24d0c1431341 0x1ac22949c384fa 0x271e0fd8774938b 0x4062ab85710201) (w 0x15c637d88f908b1 0x1a1237dc08303e1 0xbe41bb48f983e2 0x272610282ea86ef))))) (q (q (q (q (w 0x1e22165c5a90595 0x69c4ab45a98102 0xb6e11982da92af 0x7ca4e5c03f03c1) (w 0x2b411d49cd8106 0x67410681ee939f 0x9f4144865c93a3 0x344039812893a7)) (q (w 0x8440b281f093ab 0x1cee0ad873a93af 0x191a4ecc3850df9 0xb9c0fd89db84fa) (w 0xb2437049dd85d2 0x10bc2e049df8d02 0x22ac08344338866 0x61410d49e1855a))) (q (q (w 0xa5614a81dc93c7 0x279635c80db0d1d 0x258a1edc00507b5 0x260a4f3c14f1096) (w 0x1c08649e98fd6 0x278c27b410d800a 0x30407549e389f6 0x211614688448183)) (q (w 0x78206ec56f01b9 0xae4321456f8b1e 0xf841f480ec8b1f 0x1acc25c86b493d7) (w 0x27be13e868a93db 0x1bf209cc1390fe9 0x23a2203c4070706 0x16e23fac4f9039a)))) (q (q (q (w 0xe0c0ae89f1877e 0x1c041f98337066a 0x10244b7836b07f2 0x174c2a785c505f6) (w 0x11c43b943358c72 0x1dce25c860687f3 0x6144f9c1bd029d 0x27de0ad890693eb)) (q (w 0x1b62414c0db1051 0x115c2b849f985f6 0x27ee4f686b68ae3 0x46408e83e90189) (w 0x15dc2e98804818b 0x47637e837f0c72 0x1b820d6c4cd0359 0x64c36f48058f5a))) (q (q (w 0x6ac25a49fd8d52 0x1d762b5875c93ff 0x1d7240bc8170f35 0x25344694a018916) (w 0xcac01b4a038dba 0x252201bc091012e 0x73c1af4949839e 0xd7e228836a839f)) (q (w 0x1f0a1b5c45112dd 0x53428c444d889a 0x1f0e09e88a28a33 0x2752451c13d1329) (w 0x115446c445188a2 0x25be50186d891b3 0x19b4360894d0f45 0x265648486ca8f47)))))) (q (q (q (q (q (w 0x112417883590f35 0xf9e2a4854507ce 0x6ba224c15104e5 0x12e436849d5837a) (w 0x11a43ee84289407 0x1d743d689368853 0x10f40908464940b 0x10f639084688243)) (q (w 0x20be2328423105d 0x1cdc398810b10dd 0x21bc2144a078876 0xe241af486f88d2) (w 0x21be3d2886e9413 0x2a49ec1cd1279 0x28144024a0b8472 0x1a7420486a0900b))) (q (q (w 0x219e00188668d3b 0x281635e840d0cd1 0x2602496c92d0ea1 0x1b0a4c0c56b0c52) (w 0x24b2506c6d50812 0x63414d49139226 0x7941bc4a0f83de 0x189e40486269423)) (q (w 0x1b1a404c0fb0531 0x1cdc2a44995932a 0x1b0420486d29427 0x285e289863a942b) (w 0x12a50cc2f90fa9 0xa243fb4a1b82ca 0xdde1bf8376943b 0x25fc3f588890c65)))) (q (q (q (w 0x1ae250fc7af1306 0x288e2048a218a42 0x289615682d313cd 0x68651281a113cd) (w 0xcd24f3ca0b0555 0x2154219433580e6 0x18cc0dd8908944b 0xf642e088550abe)) (q (w 0x280438182870506 0xe3c363856b0c0a 0x288c37e87af0716 0x69c11c82b08717) (w 0xe2e09b838a944f 0x12a507c569141d 0xacc0b2863303ea 0x12e0d282ad0342))) (q (q (w 0x15b4203839100e9 0x3542ae85570b82 0xe2c3654075801e 0xab426882da8343) (w 0xb6e0d587790562 0xc3c2ae83110865 0x4743f280d901aa 0x20cc34283350d5a)) (q (w 0x1b34215837f0096 0x1b243e387af0dfa 0xe40d082db0cf2 0x1ae420486c708e2) (w 0xe5c18887fa85b7 0x49c030806906f2 0x3542ae81010b9a 0xcd4356811d01b2))))) (q (q (q (q (w 0x18f42b3803909c2 0x1b1c23687af103e 0xdfc3e285f90d92 0x40635c84090dfa) (w 0x141424680a910e1 0x10b4287852d0a0e 0x1a1402586cd0926 0x18542fc881f0202)) (q (w 0x1f143d785ad0c32 0x1b242b5846d0c72 0x1024363829104be 0x2604366404b8d72) (w 0x20b43bc84b70566 0x43c02581ab0962 0x12e0d0847105b6 0x2242080c053109d))) (q (q (w 0x1484025407780ee 0x43e513800a8097 0x14b4143848d143d 0x1bbc28787ad0926) (w 0x6ae2b585ad0c72 0x1b3441084cd102d 0x1bf4215837f0356 0x148435c84090f5e)) (q (w 0x1b1c11c81a10d0a 0x21c216dc04b0016 0x10b42968507091a 0x9ca19ac50f0926) (w 0x19940b2828d01be 0x23c44b187bd029e 0x207c1bf83350d9a 0xa4412f87af0dfa)))) (q (q (q (w 0x1bbc2368239013a 0x15ac2d686390c2a 0x288c36387c50bf2 0x68416d810f0d92) (w 0x2722025c04b0016 0x1f8417b42db850e 0x1dfc3db871e866b 0x1bf4377842b06fe)) (q (w 0x286a1c5c6390f5e 0x6fc28c44078426 0x1e6a0d6c1ad0ef2 0x1f941ba82f106aa) (w 0x5944a581f0837f 0x53c1a0856d8426 0x1334257880d1066 0xbd41cd83348eff))) (q (q (w 0x944126854c8737 0xbec356423d847a 0x1224467847706ea 0xccc25b86c709ee) (w 0x64c23689bf094e 0x1b242f685f906fe 0xe2c31c87c50dfa 0x1a7c36381ab0d9a)) (q (w 0x6e431d41ab8812 0x202c249852d0a76 0x16b4216850f0576 0xd2c2b586290c32) (w 0x91a3dbc6fd0f5e 0x1d7423c83910b7e 0x64403b863b0c9e 0x12dc1df84a7031a))))))) (q (q (q (q (q (q (w 0x89411e850b0a0e 0x18e430a85ed0812 0x11b434f87c50bf2 0x248408e86ac80ef) (w 0x47631e85d50192 0xbe417d81bf0d59 0x47413981510e02 0x199411f828b00ee)) (q (w 0xe2c3de814f0d92 0xdfc3db86cd11e2 0x16b430c842b0696 0x1b1c2b587af0dfa) (w 0x2c20384090d3e 0x68435c81ab0d0a 0x84c0b281ec80ef 0xbec3e786ac823b))) (q (q (w 0x20cc38082f30686 0x9cc05c81510792 0x53c11a828b017a 0x1b2433280df023a) (w 0x23c41c587bd0362 0x1864215837f0d9a 0x1ebc37e87b70b5a 0x102434f86c70ad6)) (q (w 0x1a1403b80090d72 0x12c0d086b90356 0x16b441a404b8a42 0x21ec4f340df8ad6) (w 0x8f61288898846b 0x91e190832501e1 0x4144768a230f5d 0x2c081857084a3)))) (q (q (q (w 0xe2e20486b8864b 0x9440258521064a 0x1edc34f42518096 0x288c12886c70d9a) (w 0x170c19c84aa84a3 0x1d42ab876900e6 0x49c21780d901aa 0x19e435c846d0ff2)) (q (w 0x18f42b386c70d92 0x1bf41a587c50bf2 0xa1c14185210f5e 0x4143d7842b01be) (w 0x12c00580f50072 0x169c005403984a2 0xe6238804b0072 0xbe417d87e50d59))) (q (q (w 0x1b1c36486b90e02 0x9d4290827302a2 0x10ac1bf883301be 0xf9a03ac7af0dfa) (w 0x11c426687790546 0x2cc057810300ea 0x12c0d084570072 0x1dc01cca2304a2)) (q (w 0x6ac34240758a42 0x1de01c86b90342 0x143423e83f11085 0xa2c0f9825d02a2) (w 0x11b416b866500c2 0x53c3de87f9024e 0x6c408e86c70d92 0x17b41bf807711e2))))) (q (q (q (q (w 0x1bf42d686190ace 0x3d42b5863d0c72 0x288c055800904a2 0x12c03a80b30212) (w 0x148401c86b90342 0x53c4d8827280eb 0x1f6c2b6875103c6 0x2cc057877f06a6)) (q (w 0x169c25788b30016 0x1d42668779035a 0x68412884710096 0x1242a940398072) (w 0xdc41a0404b80a2 0xe609b803880eb 0xdea03bc07f1121 0x9d422441098752))) (q (q (w 0x6c61e189f08357 0x88a128c4550d59 0x20c3b643258306 0x4c4330433982d6) (w 0xf0e3c888d2877f 0x19221e4c5210e85 0xf9e17386f30b1e 0xfc6365860b0d8d)) (q (w 0xe9420c841d0669 0x1e6c1ae8602866b 0x86a203c1bf05fe 0xc8c186442f834e) (w 0x1156144870e8893 0x154e3cf835b1021 0x16d4377877d0a5d 0x1a3a2b6c60f0c12)))) (q (q (q (w 0x56c4a743c98792 0x11f429d84a50086 0x215c253822b044e 0x11b446982f9096e) (w 0x147436381bf0f36 0x17ac2fb86110e7a 0x9fc29886190c36 0x100c20f841d0cca)) (q (w 0x9443a187150f26 0x10e364850f0792 0x9441f885cf0dfd 0x1b1c23686cb0a1e) (w 0x1c54021851d1356 0x234a021c6c90e86 0x1844377847910b2 0x13a430286090bd6))) (q (q (w 0x12e4363848b08da 0xdfc1d286cb0a3a 0x1d0c38a86c90086 0x10e28783c904a2) (w 0xdd219ec33d0f3d 0x1d0c38a833d07f6 0x10c38a846304a2 0x14743a143f18d9a)) (q (w 0x163e13e83c88ae3 0x7c40a888bd0d3d 0x12bc1b884b1034e 0x12dc0fa87970d0a) (w 0x16842b284e909de 0x163c29786230c42 0x1b1c24584710792 0x10c1bf83a70ae2)))))) (q (q (q (q (q (w 0xe9436586cd0a1e 0x10e128871507e2 0x7b219ac3350e29 0xccc255818d10b6) (w 0x56c17c868506ea 0x17dc23c87d502a2 0x188c30c85b50bd6 0xcd436587770916)) (q (w 0x163c28e86c708da 0x118c2338403025a 0x10c1e482510e86 0x51219ac6c90e2a) (w 0x1a7c3a7888d12ee 0x12dc0fa86850802 0x13bc0ad82f90456 0x11e43ea88d309d2))) (q (q (w 0x18842f586110aca 0x14341ef852f0c32 0xe9c1bf83c90fd2 0x1e7c398858f0216) (w 0x1b2423680430732 0x1d0c28e86c70916 0x1c5419a83a50d96 0x1074269433584a2)) (q (w 0xfc638a84630832 0x106625b856d09d1 0x163c096837f095e 0x122c23885530e62) (w 0xe9436585710d8e 0x1d0c021833507e2 0x150a2b6c2510e2a 0x1b1c245812d0832)))) (q (q (q (w 0x1b2c398858f0ae2 0xdfc38a8553074a 0x944021833507e2 0x1dec34244198e86) (w 0x13bc34f815b03ea 0x16842b2876f04d2 0x100431186210192 0x106428683df0a5e)) (q (w 0x122c2b6837106de 0xf242c785710d8e 0xe94365810b06fe 0x1d0c19a83f10aa6) (w 0x10e12887150086 0xccc13088bf06e9 0x17dc30887b90a0e 0x11b429c86290bd6))) (q (q (w 0xd4c18242618972 0x1c541d284070e66 0xc1612887430086 0x6fc19ac2ff0e6d) (w 0x10c38a83a5060a 0xc163a1851d04a2 0x143c40982610ec1 0xf2412880430856)) (q (w 0x10fc3f142618916 0x1c5413086cd0e6e 0x1b2412887430086 0x1b34287877284c3) (w 0xdfc1cc8461140e 0xc14365848b04c2 0x10c21587150d92 0x1d0c28e86c704a2))))) (q (q (q (q (w 0x14bc244885c84c3 0x18c431785b50dde 0x1b3425b850f0a72 0x10c2158737102a) (w 0x1c942c7812d074a 0x1d0c3d888390f3e 0x278a182c71504a2 0xab425681a3034e)) (q (w 0x5042cf82bb0d3e 0x44447b850f022a 0xe94021842b0d9a 0x1e7c392858f025a) (w 0x1d0c3ca82f30e2a 0x22c042411584a2 0x4544d3877903ca 0xc1417982ff06f6))) (q (q (w 0xe9441c879f0e4a 0x1d0c3d882510e2a 0x45615f8678810b 0x56c3b8871308f5) (w 0x45434f81a70d0a 0x14e425b84b1031a 0x16442f5873d0c6a 0x14bc31186190c36)) (q (w 0x143c43188850b1e 0x1c5439b86cd0ffe 0xf2412880430856 0x191208ac6cb0916) (w 0x1a7c17588c3034e 0x188c2cf82bb0b6a 0x44428781410a5e 0x10c21586cd11ee)))) (q (q (q (w 0x163c09682f305e2 0x1c543a1841d08d2 0xafe2da870e8223 0x1dbc28480c90ead) (w 0xc161e487430456 0x69c258854112a1 0x1a14182869f06e3 0x18642d08611057e)) (q (w 0x110c245852f0c46 0x1c3a182c0430e2a 0x22f41ccc59d0b5a 0x4b436583c902b6) (w 0x13ac1a684ee87bf 0x175c2ec82ef10aa 0x1ddc0a280e9082e 0x24ac22b860f0c46))) (q (q (w 0x144402184430622 0x122c08883050a26 0x1fc3658375025a 0x11a42c783df0d0a) (w 0xbfc1bd8715083a 0x1b1c1308085022a 0x9443a187b10a3a 0x3a42da83e681d3)) (q (w 0x1a7c1ef868500fe 0x1074234858f025a 0x110c12882ff06f6 0x1b2c24581150222) (w 0x984042851d0d8e 0x10c38a87430f62 0x14041cc826481d3 0x56c15f85f108f2))))))))) (q (q (q (q (q (q (q (q (w 0xafe09686cb0792 0x3a415f83710d09 0x163c0888443060a 0xbfc2348375025a) (w 0x10c38a8115083a 0x1b2c24587b104a2 0x14743638261010a 0x69c34240e98e86)) (q (w 0x9a434f815b0223 0x14bc31185a10ede 0x3244bb866504fe 0xdbc25b84010962) (w 0x1ffc2878607067e 0x42c39883dd0d9a 0x3a41bf846108be 0x98404286cb0916))) (q (q (w 0x1c543d8851d0d8e 0x9443a180430856 0x56c38e40438792 0x1002042c6970db2) (w 0x71c02f40e98606 0x1a1a02fc0930132 0x6f42174085810a 0x13ec25884f7030a)) (q (w 0x9460d28896822b 0x190a130c0430ad5 0x196213fc133025e 0x4dc36842bf80d6) (w 0xc16097867885df 0x14a2188c1310cb5 0x56c2b7436f8086 0x4dc36243718086)))) (q (q (q (w 0xe661ac862486eb 0xd661ac835d0f35 0x1b4a188c12f0621 0x50c234435d9406) (w 0x4bc33d43b38766 0x38407643c9826e 0x133440d43dd8176 0xf9e178885287bf)) (q (w 0x1cda1f8c1fd05c9 0x274c1754407883a 0x10660b7888e882f 0x1adc35989ed094d) (w 0xd761ae86d4883b 0xb9c0fa82b311c5 0x118646b81dc885f 0x142636c815b0d2d))) (q (q (w 0x1e6a217c42f05d5 0x492294c4cd1206 0x10c09441258086 0xfce02183f28253) (w 0x49a22cc04308b1 0x10c09541278086 0x116e021845a8257 0xfd21fbc04307ed)) (q (w 0x10c38c43f58086 0xda602183688aa7 0x15da1b6c04306d9 0x10c375456b8086) (w 0x15be02187ae8adb 0x1eb22b8c0430b65 0x10c3df45778086 0x167e02185b68b1f))))) (q (q (q (q (w 0x185a2d9c0430df1 0x10c2bf45b78086 0x173e02186388aff 0x18f22ebc0430f89) (w 0x10c2a745d98086 0x17ae02187c88a9f 0x19a2f8c0430ff1 0x10c1b340678086)) (q (w 0x17de021880a86cf 0x1e32303c0430df9 0x10c38046098086 0x183e02188428c17) (w 0x20da2f0c0430bc1 0x10c38146118086 0x186e021862c8c2f 0x18aa310c04312d1))) (q (q (w 0x10c3f646238086 0x18ae02189a28c4b 0x2302316c0430c65 0x10c39d462f8086) (w 0x18ce02188728c63 0x15ca09cc0430271 0x10c4dc45738086 0x179602185e48c6b)) (q (w 0x280231cc0431009 0x10c490463d8086 0x1a1e021875c8cf7 0x68201cc0430071) (w 0x10c4ec41a18086 0x1176021845c8dd7 0x37a379c0430e09 0xd543fe40438086)))) (q (q (q (w 0x37e1d284fb0f9e 0xfda37cc1ef0d09 0x7c0b846fd8baa 0x229c0f7417183de) (w 0xd7c35c46ff83da 0x1ac50447018d8e 0x1c164d284688e07 0x16e2389c0fb024d)) (q (w 0x22e22dcc3d1014e 0x27c01f801302ee 0x4a409381df03ba 0x5de12283a30b22) (w 0xba238ac4d71159 0x5de2da82eb02ee 0x15fa38cc0f50255 0x16d42bf47258746))) (q (q (w 0x1cee390846a8e67 0x1d23a1c2c912e9 0x7fc373407586a2 0x1b9e0b5870a83ff) (w 0xac23a8c9cd1315 0xf7c509475d9096 0x94c2a34761899a 0x1dc610986848edb)) (q (w 0x25221a0c3530681 0x11e1bc8095008e 0x4041a18a11035d 0x1449a4101837a) (w 0x1a123b9c1af0fe6 0x5c40f6477783da 0x7b60f9868482e3 0x13ec40c808b06f5)))))) (q (q (q (q (q (w 0x1dee2fe84ca8117 0x11923bec43f1065 0x26ba3bfc4430282 0x984415472b8e56) (w 0x1e5603481268f1b 0x240a3d6c73305cd 0xd443ed47af899a 0x98430247b1895e)) (q (w 0x61424e47b789de 0x1f1609786748f7f 0x175a3e3c1fd0f19 0x1cc09545618ac2) (w 0x1f262e2854e8257 0xc723f1c3a909f5 0x1fac2bb852f0bea 0x246c441882e863b))) (q (q (w 0xb407187288beb 0x1ca638786c0805b 0x13f23f6c1770afd 0x10ac08d47f3892e) (w 0xfa406347f98566 0x52c0a6821c818f 0xc2e010830a8ff7 0x18da3ffc5fb0a9d)) (q (w 0x23d231bc4b904c2 0x8ea402c2b30a1a 0x10941d9480b816e 0x20564d087370767) (w 0x119240bc1a7085d 0x20ae09f881b8886 0x15123a8c75103e5 0xc2a3b2c2cf0eca)))) (q (q (q (w 0x1fcc0f88487063e 0x1892185c49702d2 0x4fc2fa431f83ea 0xacc13e87ac890f) (w 0x17d62f685ce892f 0x49c09480d701ed 0xaac31f82a881ef 0x14741fd81be8c7f)) (q (w 0x1f3c1a987fc8fe7 0x3c0c8876686a7 0x17c4093829b0076 0x175c2d285d90ace) (w 0x16b430c87bc8537 0x1f3e3cf87928f7b 0x18423fec725024d 0x8243164435886a))) (q (q (w 0x20be1098166905b 0x1bf617d86fd0bb1 0x12ca30dc50f0c35 0x228c34044b3899a) (w 0x4bc33686d30cae 0x20ce09881370266 0xe9c03f87a10fa1 0x12aa3d0c3a708ce)) (q (w 0x27941fb47ff8ffe 0xe9c21288ca906b 0xc143f648378fa2 0x1a1403087c303ea) (w 0x20dc1d383790f42 0x1f0e1a784c68f43 0x1ed60e685410f69 0x17aa421c20f0d09))))) (q (q (q (q (w 0x7f40ed45eb8456 0x213e10988a883b7 0x214e19f81a90969 0x20723e1c1b90f85) (w 0x2bc2c9435186a2 0xee63d983b88b27 0x1c7e4d381850e3d 0x119a3d9c13f0f4d)) (q (w 0x1c2a40ec443027e 0x7be0d381ef02fa 0x9ee13d81310ae5 0x3ac077832f0c3d) (w 0x136026807481d7 0x1d6211842509a5 0x1f6a269c07306d9 0x13344d383af0fc6))) (q (q (w 0x15ce37189a4875f 0x25e2230c79708c1 0x1d2c367461f826e 0x1f8e1ab89228e97) (w 0x6be04a81c1035d 0xba242cc8d30d91 0x7f435a485b93be 0x4b4048871690bb)) (q (w 0x218e0d384b08123 0x21c635487130d05 0x1f5a106c20d0d09 0x1d623ebc10b10da) (w 0x14025486d804e 0x13c3a2804a90e7 0x13e4da814e8097 0x1cc423383270e6d)))) (q (q (q (w 0xf8c2a34327874a 0x8f411d43e38a42 0x1d160a6883e8e63 0xeaa41fc9c10f1d) (w 0x136a1d5c2f70eaa 0x116226dc8dd0e8a 0x102430e47558812 0x68e0d184d090f7)) (q (w 0xd62268c1430f41 0x124025435985e2 0x136626d84d88097 0x20d2045c3a90115) (w 0x84c18543ed87da 0xee617983b88617 0xee2025c0050095 0xc0417b43b985ea))) (q (q (w 0x59e041816689b7 0x22da3d0c1f5132d 0x282436342bd857a 0x20d635c864f0d96) (w 0x1b1a0b2c1650d09 0x2236309888590b2 0x1f6a11ec23d029d 0x27d427b44df89be)) (q (w 0x235426787b109f6 0x1f6e144865e899f 0x1a7a2a1c8490a85 0x2404346218c42) (w 0xe1c3084087800e 0x1ba443c4135826a 0x9f434448498da6 0x21e613e86968d13))))))) (q (q (q (q (q (q (w 0x1ad2267c4cf1005 0xb24354488f80e6 0xfca3a3c7470ce6 0x7ec32743f385f6) (w 0x225e4fc86b49123 0x116430e83831305 0x22660d9858a8c3b 0xa6614c8297007e)) (q (w 0x18da453c2d50621 0x20dc48746378a1e 0xeb41db83b8906f 0x1dfc3d3879c8773) (w 0xe9c1dc479d8886 0xee63f889250f3e 0xc420e2c1c50a31 0x22a613f8443102a))) (q (q (w 0x1a52456c44304fd 0x122c27747758eea 0x3cc12a80ec916f 0x22fe4b3869e9173) (w 0x230636382fb0fa9 0x18ca461c40d0f79 0x1f2438048cb8326 0x1f2609986468e03)) (q (w 0x1a12469c1330c9d 0x4cc0bb48d792aa 0x1b2246ec7970cae 0x230635c88c112d6) (w 0x226e35c889b0cc9 0x159436581fd09d9 0x12dc47286850a9e 0xb4c2a484d70392)))) (q (q (q (w 0x150c3c1846306fe 0x21cc08348e5829a 0x22ac156852110e7 0x110c28f81c305a6) (w 0xb4c0a688e711ca 0xb4c0a688e691db 0x1b2c0fe89949207 0x18342a786850aca)) (q (w 0x70c4f082ad0092 0x23942218903096e 0xb4c28c851f05a6 0x71c049821e8093) (w 0x71e12b876c8387 0x129210fc2890cb5 0x1c5a252c345069a 0x1a8a2b2c12d08ce))) (q (q (w 0x1a52306c6a508da 0x1024303476d91e6 0x23ce2e3836c91cb 0x86e4d3871f0435) (w 0x200a2c6c58d0335 0x195a401c4cd101e 0x121c320480f8266 0x246e0988133121f)) (q (w 0x1f72490c93103e1 0x2182491c3a70282 0x20c37348618912 0x7ec03481768dcf) (w 0x1b4c50a860680d3 0x6be4ea81ae924b 0xb2636d82c90cf9 0x24ae3cd8217008d))))) (q (q (q (q (w 0x4540a784ad0495 0xe8445783430346 0x127c00282f10602 0x127428f818908e2) (w 0x23720c4c51f0312 0x63425884b709d6 0x1842c8860503ba 0xdec3f2857f04c2)) (q (w 0xc0419486850c8a 0x126c3df816705e2 0x59e2448471093a 0x1c5c0eec0690c9d) (w 0x37c34283298afe 0x1b9424f8185123e 0x37e002851f02ce 0x1a140df83a50651))) (q (q (w 0x59c06f80830042 0x7742bf40df8a3e 0x20fc3ee812d0653 0x7c27982731096) (w 0xe941bd8115003a 0x6240b381a31072 0x1b9c342851f08e2 0xca4342401f81be)) (q (w 0x7c38b80df0dce 0x2441d287dc803f 0xbdc0c28329025a 0xc04010801b093e) (w 0x68c342805d003e 0x59c06f86e71072 0x7e28f8471000a 0x194c32c848b0a6d)))) (q (q (q (w 0xf9408540218266 0x1242b28465008a 0x203c13f8021115a 0x4b438b82e50566) (w 0x1e342da86050c32 0x147c3cb857f04c2 0x674192402184ea 0x20c0b589cd03e2)) (q (w 0x175a010c0210d0a 0xa7c4ae88cd111a 0x940a58273044a 0x7c40ce87590446) (w 0x20c0b589cd0dce 0x86010851f000a 0x15fc34288d303b9 0x21ec36740218042))) (q (q (w 0x1a432840458d7a 0x1c5c2bf837f0c0e 0x1b1202ec021074a 0xe9402e80918812) (w 0x1a4326405d8042 0xe9438b857f00ba 0x1e54327405d8042 0x159c15982ad01ea)) (q (w 0x9fa06fc5d90c5a 0x37c085c7171236 0x7d41aa8343095a 0x1743e584fd09ee) (w 0x8400f80050d0a 0xe94193886480bb 0x37e09687170f9a 0x1e3413a884b04e5)))))) (q (q (q (q (q (w 0x7d44e6819d022b 0x940b581f10426 0x37c04180050eb2 0x7c010805d0dce) (w 0x863fb86d2803f 0x24943678a1d0ccd 0xe9c30f84150c0e 0x1a1400f837f0752)) (q (w 0x199c144802080bb 0x6dc1ec8a168043 0x14cc09d878d0a62 0x18642bf85b50512) (w 0x181c2b7834b04c2 0x105430f80210cca 0x19a4144845c8043 0x105401086d90d9e))) (q (q (w 0x115433440218c3e 0x10ec3eb40df8db2 0x23b4286804311ea 0x1eb43d185310566) (w 0x7c03e8289143a 0x37c01082610c32 0x4ee332857f0b6a 0x1bcc485834d0b91)) (q (w 0x19b4205840503fa 0xa2439441678cc6 0x37c09d8167081a 0x18142bf85b50112) (w 0x8422b836104c2 0x4c43324021803e 0x8634280210113 0x1cba06fc2610f79)))) (q (q (q (w 0xd2c0db81f90a26 0x16cc34383d90636 0x15bc30387ad0f1a 0x105406f413b8d8a) (w 0x1d7206fc6650c3e 0x11c0d184ad0432 0xd540a0834307b6 0xdec3cd84290036)) (q (w 0x1f400287cd0f16 0x17401080df003e 0x85c3b1402188e2 0x9d413982331256) (w 0x1b1409b84090276 0x9c3c5802b01c6 0x7c03e83a906f6 0x9e01086850d72))) (q (q (w 0x1f34243835100bd 0x141d480270286 0x7c010802b00fa 0x11e2688098804f) (w 0x136a02ec3a70286 0x2114014842707ca 0x70c10e817d005a 0xac02e80e30132)) (q (w 0x236c264405f80fa 0x157c2df8601071e 0x242c1a681bb028e 0xf3442d82c90de6) (w 0x1bb425682f711ce 0xc044a881af0942 0x8740b9817d0052 0x98430280e30d0a))))) (q (q (q (q (w 0x91415987fb027a 0x7d417587cb0c5a 0x4b42bf85b5000a 0xac013805d00be) (w 0x37e010801f00fa 0x1f2c06f81bd12a1 0x4b40fa862d0566 0x7c013805f027a)) (q (w 0x1f8c3e540df8042 0x72c0e082ac8277 0xf6c06f80950276 0xac013805f027a) (w 0x17e010801f00fa 0x11449281fd0de5 0x1ba2022c5d90bc6 0x37e0fe87b7026e))) (q (q (w 0x37e06f81370da5 0x17402f837f008a 0x1f4010802b004e 0x8628f8685003e) (w 0x7d44e8861f0229 0x1d6401289d703e2 0x840b58957000a 0x256a012c01f00fa)) (q (w 0xe9c080835305ea 0x273400286e5004a 0x5ac4ab851f03e2 0x9600f807d0042) (w 0x27cc425828b04e5 0x7c44e8802501c6 0x840b589cd13ae 0x12ba00fc01f00fa)))) (q (q (q (w 0x15fa010c877039e 0xa2c060402580d2 0x1160028338804f 0x176002808104a1) (w 0xecc23488d10e81 0x1c1d3851f0fba 0xf242908311025a 0xac023405f84fe)) (q (w 0x10f2023c3a700fa 0x1e4268809700ae 0xe9c02f80470016 0x9fc18883c9025a) (w 0x15e0a58798808f 0xa0c143852b0c4d 0x1e649e84b080bf 0x206233899b08c9))) (q (q (w 0x3f2060c51d0d71 0x196094812500ca 0x1782080c1410771 0x45627184e51312) (w 0x1e740908059122d 0x110c23387f1075a 0x4ee443898e8243 0x69c03c895f12a9)) (q (w 0x59e3828466827b 0x26843e884d10ae5 0x1c5428c417d8286 0xd342c141858436) (w 0x6be24189048313 0x1eba0dec3850869 0x14c3ac41c187be 0x6340f5405386fa)))))))) (q (q (q (q (q (q (q (w 0x103c124872e8387 0x1a1c29781b70632 0x16b42e786ef05ce 0x103c2b741cb84c2) (w 0xe340a3897f0b7e 0x124c16d82010722 0xe20eec2610b5a 0xdea0b6c16b02da)) (q (w 0x269a0f5c1f10902 0x7ac27e41c18382 0x1eb4149859e83d7 0x110c3d942018be2) (w 0xa242068042842f 0x86e17887e08433 0x162411483c10a15 0x111c2fe85ff0aa2))) (q (q (w 0x6e40bd84e30996 0x18bc18b803d0022 0x15fc2c8890703c2 0x175c309854f0bde) (w 0x4623687ff0692 0xc4201ec3a50f61 0x199210ec12d1036 0x20c2111c3f7081a)) (q (w 0xd2114c72b080e 0x100407882470036 0xd606786648037 0x6fa078c3a506f1) (w 0x91624f83230742 0x1f4a123c061024d 0x1c942d542498fe6 0xa4e03987fc84a3)))) (q (q (q (w 0x1a3a180c1330ca5 0x6e426343178b56 0x4cc09886408633 0xc8e49f86dc8637) (w 0x5e411582770531 0xc9610789468533 0x1a1a193c7110d4d 0x283c2f343298806)) (q (w 0xce62b8845903ea 0x167a1a6c9d30f19 0x135449443518456 0x261a1a9c5490a8e) (w 0x1acc1aac54f08da 0x25ac25343618d62 0x241a1c8c54f0bf6 0xe3c4ac43a18916))) (q (q (w 0x88611084008773 0x1a5a1e0c43f084d 0x4dc34843cd8dd6 0xf96098865c87b3) (w 0x3aa172c73305c9 0x19c2075c2f507d2 0x228c1ec43e9825e 0x23439d43d987d2)) (q (w 0x236019888300b6 0xf661f283d90f91 0x11921f2c1411325 0x1cf429d43e99192) (w 0xd6c2a443f78b5e 0x16ca1adc2d5103a 0x101e2cf822b0d3a 0x146412c82d907cd))))) (q (q (q (q (w 0x158212cc2f309ae 0x101c34e83ef0456 0x4b439586b90b66 0x135c48883c887cf) (w 0xf9c286812d0e56 0x966096872b04b2 0xbdc19681c509fd 0x135c37183e10782)) (q (w 0x53412c87830a86 0xf220a6c4d71206 0x1464096822905b2 0x18ba0a6c27d029a) (w 0x6740b841c582b6 0x125c28c41498292 0x1bc4173414d829a 0x187a0b8c27d0a5e))) (q (q (w 0xf22114c3110886 0x93c4e742599152 0x1a4208dc2ab0236 0xb661ec868b079a) (w 0xd52196c27d05cd 0xdfc27443c18972 0xf86201852c879b 0x11721f3c0450071)) (q (w 0x1842203c27d0812 0x32438c44158772 0x11a430f442780c2 0x10fe45f85f0887b) (w 0x7fe37089fd03fd 0x283222ac19306e1 0x116629785330a1e 0xacc16f88290555)))) (q (q (q (w 0x20ec14c883c85bf 0xacc0e042998576 0x9f4175832d03ea 0x11144cf81708903) (w 0x7041ef84890566 0x1e320e0c4cd09f2 0xae440443df8266 0xbac3d081288907)) (q (w 0xeea24bc5b50746 0x1cd41ad8467090e 0xd6e22187a7102a 0x26121ddc53f08c5) (w 0x8241ef449b859a 0x142c17c875687bf 0x222c0a7449d88ee 0x69e0d381ef0f0e))) (q (q (w 0x7be18881010635 0xf1c428449f8c3e 0xb861708414895f 0x6e40fe81f9088d) (w 0x25d443c87ac882b 0x5da264c2610b5a 0x7f426bc57f00e6 0x78401f812689b7)) (q (w 0x2204444899912f6 0x21413480a10486 0x18942b187390ace 0x173c2a785d90992) (w 0x21e434b81d10a12 0x1a5c22980c0810b 0x1562275c5d90ace 0x9a413289990486)))))) (q (q (q (q (q (w 0x7e427581d700da 0x1324312856303ee 0x21443c86970b9e 0x11dc18a852c810b) (w 0x200c406448d891a 0x3ba267c4cf09d7 0x107c09f83dd030e 0x75438941878176)) (q (w 0x14ae23686dc89e7 0x25a212c4251105 0xe9c2688099011a 0xfa42128080811b) (w 0x21d42bf4081827e 0x25e34b86850a12 0xbaa04cc1af0649 0xa5417441af84ea))) (q (q (w 0x159c2da8591024e 0x18ca14ac5d90afe 0x20dc188432581f6 0xe9e09683c904fe) (w 0x276a212c7470c59 0x150e31682e70412 0x1b7a2b2c22d04d5 0x4dc36a45718536)) (q (w 0x160e2fa89068ae7 0x1b0c1c3c38711c9 0x14c428182668b13 0x14dc337426784fa) (w 0xb944be81310916 0x186430285ad05d6 0x2634342450384c2 0x140e28181f503fa)))) (q (q (q (w 0x1e3416382870ab1 0x9842d684930c5a 0x14de03d889c8a63 0x20c0028781113d) (w 0x110c45486208b67 0x8f62bf83a3047a 0x151c18d84430c41 0x9cc12982570516)) (q (w 0x8f62bf83a3047a 0xc6c3108441023d 0x47e129828b04aa 0x1a6c35187030d95) (w 0x17642e386cd0c12 0x9c13f42538c9e 0x94a013c12d0636 0x8408f8273044a))) (q (q (w 0x1840a7823d09be 0x1ae4238810d00f6 0x23ac0cf818d0a42 0x147c2bf83a3000a) (w 0x16cc00e816b0106 0x15ac06886408043 0xc6c365878d0412 0x52c49d8275051a)) (q (w 0x1ae403d80610042 0x1c00e816b0a42 0x20ec34f40218b66 0x43613085ad0d9a) (w 0x24ec13a828d0636 0x894304411f8296 0x43413a87db04e6 0x4342438620821b))))) (q (q (q (q (w 0x9c2bf83a30d9a 0x84267811f029e 0x11c4475818d033e 0x1840b58007000a) (w 0x147c041807b0032 0x53a00ec01d0b66 0x860f8893b0306 0x98430c85030f45)) (q (w 0x23c01587a4804f 0x137c17883090052 0x248c1888424811f 0x7d404787d709a2) (w 0x14477802100ae 0x1e0428f81f1000e 0x5ac00e870b0a42 0x984302899480af))) (q (q (w 0x93402b8545096e 0x840fa82730ea6 0x7c4003800511de 0x5ac00e870b0a3e) (w 0x71c114878c80af 0xa2c290802704ea 0x7d428f805704ea 0x14477802103e2)) (q (w 0x1c0b5801d0e16 0xe9427a87b0804f 0xcbc190802880af 0x1b32047c4690852) (w 0x4b40f9818d021a 0x147c2388057011e 0x9c385852103e2 0x1e6a047c16b003a)))) (q (q (q (w 0x436078878b095a 0x23c243827f0849 0x1c2c0f8853703ea 0x13ac00e816b004e) (w 0x7c40f98057021a 0x11c400288ef0042 0x1c2c00380270a3e 0x4ea010c16b003a)) (q (w 0xadc3378125050a 0x18b43c6869f0bee 0x9842bf85ad0746 0x3240f881f5001a) (w 0x74385802101c6 0x84071808902d6 0x53c16b83e2804f 0xc4410e89d70f4e))) (q (q (w 0x15e096831b0452 0xacc2a3850d1135 0x110c13086190c5a 0x144778057087e) (w 0x32407380e3004e 0x1c2c01081f103ea 0x162a00ec16b003a 0x441aa40218076)) (q (w 0x9e25b83548023 0x15e17d88f30bb1 0x22616b844506a5 0x1842047c42b0085) (w 0x171c1c08369068e 0x90c17340e78bb2 0x372086c2310502 0x5d410540dd8aaa))))))) (q (q (q (q (q (q (w 0x189438e82b5056e 0xac45c411f865a 0x394017412581ca 0xc0c198402f8842) (w 0x16c02c82f7029e 0x60c290828e80b3 0xac09280f30136 0x1c5a0cfc0e5025a)) (q (w 0x10f4096819f08d2 0x4b421e419f825a 0x220c08b802e838f 0x30c02c402f88d6) (w 0xac09280f301da 0x71c072802f0e2e 0xf22017c12d033e 0xbe096802f08d2))) (q (q (w 0xf6202cc1370d9d 0x147429080590c62 0x18403d81f50d0a 0xac02d80930136) (w 0x107c37a83c90e2e 0xbe24f802f025a 0x9fc20f888308c9 0xcac096831b0e2e)) (q (w 0x404188405b805e 0x16c015861f00f7 0x220c1e580e880b7 0x3b400380c308ca) (w 0x4b40f7841f01ca 0x31c232409380b6 0x107c45c80ed0126 0x1c09681ef01ca)))) (q (q (q (w 0x37c342409380b6 0x1484147818311fe 0x1474079812506fe 0x39407680c3076a) (w 0xf2430f805b025a 0x16e01780930e2e 0x122c31e82e30f6d 0x26c28e80588137)) (q (w 0xed4419840306fe 0x16c01787170836 0xde2017c0930c3e 0x259c2f24059873a) (w 0x16c097867280b7 0x4043a3852107b2 0x246202dc07b102a 0x4b407083dd030e))) (q (q (w 0x234a03dc41f005e 0x1dc342405b80b6 0x24e03f868480ef 0x1a1202dc05b06e9) (w 0xc34110409b842a 0x1d7c3e884650187 0x16c017812d0a3a 0x2f445c80ef0066)) (q (w 0xbc096800b01c2 0xeb2019c375083e 0xa3c00580e101d6 0x4b4290846508d2) (w 0xcc1ba841f005e 0x3844f583ac8067 0xbc23284690016 0xdd420f80330062))))) (q (q (q (q (w 0x1ec2344033825a 0x107c019827f0016 0x7bc1ba802f025a 0x1f4413f402f86ea) (w 0x4b424f8081083e 0x205413f403386ea 0x634230868480f7 0x15fc41288bb0b22)) (q (w 0x41424381010a42 0xdd402d849f060a 0xbe019802f0012 0xda019c13313b5) (w 0x1fb201bc14b0ff6 0x102435f405b83fa 0x170c19d40c78a3a 0x1eec34340df8aae))) (q (q (w 0x151c36f40e18c0e 0x396215850d0a1e 0x176c45e847508dd 0x16f42f484330596) (w 0x1b5a074c1470abe 0x141c23a80c7818e 0x27a407482270e3a 0x1864072852f02f6)) (q (w 0x16842eb861304c2 0x102420784130afe 0x1b72072c1b70566 0x14bc24484e709fa) (w 0x31a074c37f03ea 0x168438e850108f2 0x14942e785ed0afe 0x56c28e86d6818f)))) (q (q (q (w 0x5d40e5838d0416 0x149428982e1018e 0x6dc072861101d2 0x103c3ba86bf0f5a) (w 0x18642d6825f0812 0x1043ff40c784c2 0x67434240e5807e 0x23e047856e81d3)) (q (w 0x1a12075c42f0d09 0x99c1fa40ed834e 0x3be37785630ba6 0x15a079c8170d09) (w 0x6c403781270082 0x17141b3838307e6 0x181c06c83a30ba6 0x15fc2e7854f0ade))) (q (q (w 0x126a02bc2fb0dfa 0x83c0a441178206 0x5261c78606824b 0x15fc342879702ed) (w 0x9842d6829882f7 0x60e31585d70b4a 0x27920c3c68d05b1 0x1a3c13e83510a3a)) (q (w 0x1ae20cec51f0d3e 0x5040b3419f8202 0x121c33241a7876e 0xdd40d8c3050262) (w 0x1a242bb86a8836f 0x72e40a864e838f 0x7be10483930aa5 0x7c61c0843108b5)))))) (q (q (q (q (q (w 0x272a0ccc8df0331 0x36c07741f382c6 0x85640a8642841f 0x187210ec6af00b5) (w 0x7c422685c1081e 0x163c037899883e3 0x88621c873f0e26 0x18448e89210d09)) (q (w 0x904050829a8453 0x5e407d84830b1e 0x1d1c3d6862d1386 0x15fc2b485d90ace) (w 0x204450831a847b 0x15c3564241825a 0x67435c838b0d8e 0x15e34785210d8a))) (q (q (w 0x133a126c2b90649 0x882129c19d08e2 0x1444035813501ce 0x1b1c42c811f089a) (w 0x159c13085df0b5a 0x173c30a85630bb2 0x1cc22a411f8456 0x1b1408f86c70d92)) (q (w 0x94c0ce869f0d5a 0x15e270853500ae 0xacc21588bf0671 0x53c294880d0112) (w 0xe4041882f0f16 0x148435c86c50122 0x1a3c23881ad120a 0x168c2d684808113)))) (q (q (q (w 0x211a08fc8bf053a 0x8fc0ab815f01fa 0x53c38e829d052e 0x16b4109859d0b46) (w 0x47c36384810382 0x63434f80890456 0x11c40d68779120a 0x1ae2044c057033a)) (q (w 0xdf41bf830711ca 0x1e2c1cd834306f2 0x224414a411f800a 0x1a1408f806100fa) (w 0x15c0ce8039008a 0x1b14347869f0112 0x15e0e18684808b 0x216423685250939))) (q (q (w 0x1ae420180c70d8e 0x7d406480db01c2 0x189410085ed0c2a 0x67413e822b0b9e) (w 0x1b1434f80450112 0xee409c8438808b 0x1bdc1c782830a22 0xd2c36586c708ba)) (q (w 0x1ae447284090eaa 0x98430c85df0a42 0x1840eb80568113 0x5d44c781270bd6) (w 0xad415b81510026 0xcb438e81f50402 0x1a3c115862504fa 0x159c13085ad0112))))) (q (q (q (q (w 0x6742e785630bb2 0x1a7c02285350d8a 0x11342078706808b 0x15e1c286eb10be) (w 0x1962044c3190a75 0x5b429085370b12 0xa1c3e140c78072 0x124c070c53d0a76)) (q (w 0x143c15d883b0bee 0xc6208fc6a10daa 0xdbc29d82870862 0xaec2fb883b0926) (w 0x18a42d686cd0a1e 0x47c250869f04c2 0x11413085ad0c52 0x14ba08fc4e10942))) (q (q (w 0x18a4207841300be 0x98430b86050c32 0x1aa4351848b0a1e 0x185c36541358d4e) (w 0x60c34741398d8e 0x102435c85210d96 0x1b340ce850f0272 0x128408f819d026a)) (q (w 0x12445104139808a 0x81c1ea828302af 0x188c3d686910c32 0x16dc0b882610bee) (w 0x143c30b848b0576 0x1a8436786d30daa 0x1140ce811f0272 0x12fc0ee8396823f)))) (q (q (q (w 0x7c4298861b0c22 0x166c2ca85bb12fe 0x184209cc5970b32 0x27a4207863b094a) (w 0x215c0e3852f058e 0x8c412f827d065a 0x123428380a90272 0x17b430a85f90926)) (q (w 0x13842da85e30c32 0x183c13085cf0bae 0x4d42bf850f0bb2 0x1a9435486a30c1a) (w 0xf9c06386b6826b 0x17f40fb84ca818f 0xa4c03980fd052a 0x1adc1d487ca8273))) (q (q (w 0x19641a483330272 0x27f4012890d0ffe 0xe400680c70d0a 0x1b6c36f846d09c2) (w 0xf12063c5d70bf2 0x34c1e9855f0ba2 0x142c28382b5056e 0xcb442b859f0fb2)) (q (w 0x31c34c822b04fa 0x16d42d085ed0c2a 0x1b7c2bf846d0b9e 0x11408f81350db6) (w 0xa1c04440c7833a 0x1eb431484310506 0xaec13085f706de 0x5b445989b28113)))))))))) (q (q (w 0x1a144c788ca8273 0x12dc0dc80890272 0x7d414182870a76 0x9842fb87ad0c52) (w 0xaec2708039001a 0x1a4c246872e801b 0xa0c14382bd0eda 0x17b4218842d04fa)) (q (w 0x1eb404486190c52 0xaec13085cf06de 0x31c287800d0a1e 0x11408f813509c2) (w 0xd833a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(6,1085490667981643808),(8,37480648475195075696345126),(13,4381532852081048213366829793575056),(14,1058469619772547207),(15,963884132261617799),(16,32038452888361113923944463),(18,3154378769),(19,130299309383722),(22,6752269527285920596103),(23,1761313),(25,100065222271009),(26,10200997911),(27,4868226491764799005373677431783558),(28,126456119214177),(30,8892393622247848026321),(33,1139531657909829664),(34,139103254822944),(35,113811735674913),(36,1139534413333717165),(37,7896138809287613046923),(38,14027415695),(39,70729023460508926341406892),(41,1053956125547126926),(43,7464798281412341473378472091574304),(44,954876934013198478),(45,62125561348110),(46,8486434621845811880075),(47,7708226811039760817520235367694393),(50,14352854951277199802385),(51,12322888955985366491143),(52,238047421792273),(58,1139539913442271385),(59,1085481321059459118),(60,9298240006267967348906),(61,1139534411253096481),(64,123708950945945),(66,1080963973643624480),(67,113259563843727),(69,8892393606853006991505),(70,68009715026031669142495374),(71,1139464037944721440),(72,15033114711),(73,113809185431598),(75,72544035498902454085812246),(76,1085496718316134573),(77,132503030603822),(95,527418073891008798754985894024),(96,1892438),(97,4665501443627175622582528554221702),(98,465519862336850895076083253388),(110,25993897478173524536410118),(111,3911052058430999183366),(112,7707625169460437423079986951520305),(114,58830448975883),(115,436892599731879950),(116,102815948431406),(117,11806758473766678151200),(118,1058448727105191982),(119,1896063827473522710),(120,1085491219147604110),(121,11806974655894640771104),(123,15090724712026558668814),(126,213858971246598),(128,123709487816849),(132,1085481322938507406),(133,16174415905),(134,792374110107909430037184716818),(135,71031291808897980798419078),(136,129205167022126),(138,2535588436701749242416280321196064),(139,102816485187731),(141,66497856896849516015362202),(142,1085468127255675049),(143,129207650172960),(144,626470204061668936626499461265),(146,8892366574258851537069),(147,157232310468622),(148,157232310435854),(149,1288072927291588630),(154,76170960747878309463277600),(157,792299458421976331781299970054),(158,9298240006267967332527),(163,222104838832168),(164,508960090112991264),(166,139104395567159),(170,31131758528153741401669642),(171,7626639134810618545133728802701352),(178,100616656707630),(179,1085491219214500000),(182,100617059360865),(187,1950085030084870158),(189,1080959577744474126),(190,1085491219147202705),(191,101716571013289),(194,9335137998013805740176),(195,8855446079358685855798),(196,37480722275687667310362664),(203,17531121683048928624328710),(204,32038231518424478720802822),(206,1892538),(207,123705595404374),(208,131956831871073),(209,1085496717980688557),(211,1085491217066860689),(213,824256598410469415),(214,9335137998015013798062),(215,175934275977248),(216,16175079457),(219,1974305),(222,4612194978516896579613),(223,8892384612298606108870),(226,463901001410535466),(229,139103321661456),(231,138554573168781),(237,1360149213027319846),(238,4612122912124752363537),(245,72845455409661261185933454),(246,93469629595694),(247,1855545175393435665),(248,15054128499941815476256),(249,50184320121860138040179832348880232454),(255,747791954910496507633370259473),(261,33851841631294956146851856),(262,97318390079534),(263,231453103939639),(266,9335065896985366331408),(267,1139534414273028249),(268,1139531657842524185),(269,1139543212312625357),(270,8265069148673967251488),(271,85772107980828),(273,1540314641283465238),(276,72846488508409026090237967),(282,6936818045462168944774),(286,76169189644257959229218848),(288,1013430876330237985),(290,8892384613949349945512),(291,157239759601690),(292,596758736424455113903668060365),(293,102816753819818),(294,3959767069),(296,47832447057946),(300,139103053250593),(304,413),(317,30239925411854),(329,43433863675930),(333,264937304471315608136763785234),(339,56826413423925238221193362),(350,14020088509751536082989),(351,1134986279256711183),(356,1135033560404377661),(357,37478951172067865624117276),(365,175924612169745),(367,93698650796019503876988961),(370,4026990640),(375,128657893703713),(384,126453501706273),(386,1277985),(389,72846304045474638944657577),(395,1288129554824822810),(396,33853944816841031007215656),(397,10201727009),(398,930968692754618008223919570984),(399,11878719520),(401,1080992568865276009),(403,1080966175620202557),(404,14563475512),(406,175925887426592),(410,9335065932723656450247),(414,8670983143871089336523),(416,121509860958346),(422,100065759068192),(425,9335137989766931775669),(426,59380809392170),(428,132506587996365),(429,9335065914028267380889),(430,9298240005718076661856),(431,12322888959833724805134),(432,8634112167667311427626),(436,1504246261309063182),(437,12322888959833657655343),(438,1504245711217672206),(439,563003285909766176),(440,463901001343385614),(442,1835041),(443,932356183070220359),(451,436896997912608785),(456,126451085828138),(460,132505983885488),(462,116562259992721),(463,1914056233065988110),(464,1612350796187099174),(465,3547423),(467,113811198804001),(469,8892344074404670046384),(471,9335137998015013716113),(473,123708548259985),(477,9335156013512968044752),(479,113259898847265),(480,563012083009773610),(481,111834936401166702297595954),(484,15033663521),(486,1657439569421631592),(492,12214255649),(493,10470252679),(495,7583760401),(496,206722749595752),(498,123709554925713),(500,1013428677307007133),(502,1540331134025130054),(504,1441214007192518703),(507,1445724207648178236),(508,129208052473995),(515,508960090045734944),(522,4575283464424284102703),(523,1441251946517626912),(524,1040428282691068039),(526,896344759624742151614636867626),(531,157240565883023),(537,1837521980522823709),(538,563003285104230429),(540,4575211411229903487004),(546,139103053611165),(547,37480832969660159670714408),(548,1049465170840576134),(550,1585320400450560032),(551,6510051384),(552,10551929466763308433433),(553,1288077325875019790),(556,13873086573695344640056),(558,508960090112852000),(573,1612350795918393382),(575,1049465718582927530),(577,172627285393437),(578,109413622153383),(579,132506251927705),(582,13873563895874768879689),(585,175930249486368),(587,15975668589030485000214),(594,1630361895557537869),(599,64987621918987124745617555),(601,9335137998013403193519),(611,33853944816841031007174696),(612,1080963970153963552),(615,1139543212648317134),(617,1504245711217672239),(619,43433930907680),(620,8855504637148823773366),(621,62127708954656),(633,86440373038948906868932637),(644,8855473083357954695207),(652,139104395690157),(653,9335133493863080427692),(660,9335137998015282348220),(661,1080992560946405475),(664,213313644789792),(667,1085463728604979335),(673,11806735941478715457568),(679,424),(680,213856219643910),(681,15200626076826246447136),(684,213308745809960),(685,222652312666118),(686,224851335921670),(687,224853617901608),(688,7785300018),(689,3449143),(690,1396146123604934675),(691,3514655),(692,3547451),(693,2147663886),(694,68722698223645),(696,41875428258099370294367663538965790738),(697,138553498501153),(698,123157516910649),(699,8389328952),(700,216057524879400),(701,1085497267669303441),(702,220455571390504),(703,432),(704,3186983),(705,58830852251686),(706,3186987),(710,14905446625006609326090),(711,1288061931168702486),(712,3547439),(713,103366643605651),(714,3186995),(719,30790016974870),(720,3547447),(723,129207784136843),(724,932341341543014539),(725,1288077325875019802),(730,3547457),(731,563013732679909480),(732,28110587807869520008265734),(734,3318099),(735,222656742391880),(736,224306009833544),(739,3514703),(741,222657078026316),(743,420),(746,3514711),(747,416),(748,428),(750,76171219020333936612565192),(753,3514721),(758,3449191),(759,3481959),(760,2147696662),(763,68723436552224),(764,3416427),(765,3481963),(769,76171219020333936612573384),(773,58830784872486),(774,1053968769124950074),(775,7785431122),(776,53332488618016),(778,3449203),(779,63779258556504),(781,8389492828),(783,15033630753),(785,8389361724),(786,3691380768),(790,4026925088),(792,463901001410535438),(794,62126433886240),(795,68727060914236),(796,1135039062928457784),(797,3874280172425214066732),(798,62129319903288),(799,8633923006042299809964),(827,14362001441),(829,12618608822715979259926),(835,6980042808),(836,102266795671609),(882,1053956125748215946),(884,1035951067181686880),(885,508960090113040416),(887,3449209),(889,62129319837744),(891,1693417239149863000),(892,96768432914478),(893,932341891634348167),(895,8597218666330316988586),(896,1035945567408742414),(900,968388282987126926),(902,11142297321521979711530),(903,1441214006924009504),(905,1288061931168702478),(907,15033565217),(909,113812808974422),(910,170427993702438),(911,1139543212648169641),(912,123709622419609),(913,1139543212648317130),(915,1139513522008596634),(917,1139543211977146528),(918,86322065752122),(919,3099395317540793450536),(920,1139531664219070610),(923,139103322218696),(924,3481903),(926,3416445),(929,11806479219253095694365),(930,1139513522277163178),(931,138550948626493),(932,1035930179346415677),(933,1053968771675086944),(934,842269899086766219),(935,932347939015483531),(936,932341341542989970),(940,1053956125546889354),(941,126456051392551),(944,9335137998014946705584),(946,1139540460647653546),(947,1918659564040838266886),(948,32340684347767820887670790),(949,203418040418354),(950,1053968768856514614),(951,1396148323836420118),(952,132503030800430),(953,70730646913613844503167147),(955,96768433111086),(956,1139543212648317098),(957,14315231909132372639788),(958,139104395993293),(959,1139534415279661201),(961,16443449524),(962,7933045819780329840787),(964,96218677321870),(966,3758489632),(967,1085495068646342832),(968,138552290484302),(969,1085491220020134095),(970,1288055334098911249),(971,131951059410991),(973,1085497268005109960),(975,123709622509772),(980,1139543212648243404),(981,819734300642893839),(982,4026990624),(986,130307833176253),(988,13356005721448725102666),(992,114363102093451),(994,113260167282721),(995,62126165450784),(999,8892344074404871397580),(1001,130307229155533),(1002,1612350795918622790),(1004,1396163716999209010),(1005,102264782405689),(1006,123709354016928),(1007,1288072926284955665),(1010,1053956675907190982),(1011,9298244509318241714380),(1012,9335151511563212128460),(1013,224858516987944),(1014,26391433445390),(1015,1085491220019650705),(1017,8892384605152250298575),(1018,9298244509318241558704),(1020,5903665253400881897533),(1023,58830449360938),(1024,792729753094414482),(1026,9335133493862006169661),(1027,4381495706021261461097490666356870),(1029,116010692018355),(1032,139104060408025),(1033,1711436585461702748),(1034,139103321661585),(1036,132506990485703),(1037,1139534415279685789),(1038,1139534414742790297),(1039,1630361895557636173),(1040,76473192009122789901680778),(1041,103916064104594),(1042,842273197286178962),(1043,12322934001327489499150),(1045,1139534415279661209),(1046,62126433763345),(1047,1085463728806281351),(1049,16107044897),(1050,100954161410922488376451086),(1053,1441220604195176480),(1055,8892344070006086434985),(1056,17531343052985563827470346),(1057,132503030833198),(1060,113647882516881594819444832),(1061,842273747646120104),(1062,569517707961641409315949715604),(1063,1085494515534741673),(1065,1058470171138973835),(1066,224857711607857),(1067,1612345298024587305),(1070,1080977165501472815),(1071,12987016787981905813536),(1072,1612416773058781282),(1073,1062978719843836079),(1074,9298244509318241714379),(1075,17531416866987303042629638),(1076,130306356682952),(1077,9335133493863080468652),(1078,8634008563437687357575),(1079,70730462446173659377959064),(1080,86447494099214436525146126),(1081,8486466158036574757010),(1084,131953610063929),(1086,1058448728716075162),(1087,96768767647759),(1088,213308745850927),(1090,1666460520423522354),(1092,222104838873135),(1093,102816485294234),(1095,1080977167783157775),(1097,1058449279075868826),(1098,932356186829086859),(1099,8855473096552094556231),(1100,32038452901873012317683722),(1101,206722548564084),(1103,8670987641421523443850),(1105,123705595469969),(1106,932341891634348177),(1107,1139514622124163105),(1109,103366643761299),(1112,134702389682322),(1114,98416425255046),(1115,1657386792192180272),(1117,842273197621723275),(1118,1396148323836420134),(1120,13208922725547043070031),(1121,15201202598601914843161),(1122,206716575481912),(1123,9298244509316563935374),(1127,1049465171377447046),(1128,1035947225669755014),(1129,1179681),(1130,129207784546474),(1131,1058449279075876910),(1132,43433863675926),(1135,164378196393990),(1136,842269349062525062),(1137,846779546095444138),(1139,139104060145844),(1140,9298244509318241452204),(1144,1139543212312354989),(1146,9335151511563211866284),(1147,138553297805468),(1148,96768164479022),(1149,123709823385689),(1150,623994626140594960057253593254),(1151,792729753027223687),(1152,788223404620783751),(1155,1612347497450889254),(1156,1657386792527913008),(1157,1657386792527913007),(1159,8892344039765488893968),(1161,76171219020333935337275560),(1162,16443400338),(1171,927841582420713487),(1174,76171219020333934464827560),(1175,9298194954321929101383),(1176,8892393593657189851303),(1177,579425459516324627911827079302),(1179,1135033558256984169),(1180,14462490573459618586630),(1184,138552827355222),(1185,1035945026109628550),(1186,85772310077578),(1190,138554572185712),(1193,1693417239149862968),(1200,16322417233370934451429382),(1201,1139513522210095258),(1202,846779546028318867),(1206,1085495067438088337),(1207,111834936554358917139660850),(1208,1396163716999208998),(1209,6125438744705404038538038238920710),(1210,1441214007192444960),(1211,118207768879242),(1213,222654258888719),(1214,126454038577185),(1217,1837537373954220104),(1224,132503232192687),(1226,1657456619703599152),(1228,213858702778378),(1230,1013430876934668495),(1232,123709823328401),(1235,1139543212648169648),(1236,2029376059480614297610),(1238,1085495068646301872),(1241,8633913992795529773222),(1243,1139543212715114672),(1245,936862535235256395),(1246,492749472607348385689250130003689879191592),(1249,100066027577372),(1250,10551929466763845304337),(1251,1441182120482701329),(1257,12215058489),(1261,100065222270992),(1262,11806735941475158581280),(1271,113261912113209),(1275,13208350699117684908079),(1277,9298240005716868702286),(1279,1058470170803527819),(1282,1035945572240769113),(1285,842273747645841542),(1286,1135030265761988697),(1292,1612398075589746786),(1296,1499222),(1298,34155733491337925092581405)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2499736,get4 s2499736 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2499736 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2044c5211419 0x19bc03e802b01c6 0x14cc37582890d6e 0xa649b80390112) (w 0x3241de84030801 0x167c285845d08b2 0xa434c822b04fa 0x1f5432c815105f2)) (q (w 0x11b449b81ef0742 0x186436d86df0dc2 0x173c30a85ed04c2 0xae08a86dc8053) (w 0x1b64397846d0919 0x10b40dc802b0c6e 0x124c1b7853b0862 0x17dc41d81790a1e))) (q (q (w 0x18a42f680290576 0x9842e785ad0c32 0x1140ce8135001a 0xf44397400d823e) (w 0xaf40bc881f0053 0x1eb43118493091a 0x186431485ed0bf2 0xaec2fb860f0b5a)) (q (w 0x143c13085cf0bae 0x1b4435086cf0daa 0x11408f800d0e96 0x6e4253400d833a) (w 0x5d42c1402b8322 0x19f42438668808b 0x20641bd834080fb 0x14a42a481e50762)))) (q (q (q (w 0x2260d484cd0ec2 0x18b40fa803d134d 0x1c8c04482b3099a 0x67423881ad0ef2) (w 0x18c093403d801a 0x334065813b0ab6 0x51c2ac820b00ca 0x196420183e480c7)) (q (w 0x123c102868700cb 0x940d386588113 0x1e340fa808900c6 0xadc243866f0512) (w 0x1aa42708747056a 0x17642b382610b5a 0x75401d88988113 0x121c3418871049a))) (q (q (w 0xa0c14482870cde 0x159c04487ad0c5a 0x1dba063c6a90bb2 0x31c36d40cb806a) (w 0x340ce84a1007a 0x31e2438678807b 0xae400682890cca 0x18c2478044819b)) (q (w 0x11633f867d0cb6 0x110c1d582f306a5 0x26cc071c93109aa 0x32c022868f009e) (w 0x159c13085ad09c2 0x7d42e785630bb2 0x31c47881d10f1a 0x11b40c989bc808b))))) (q (q (q (q (w 0x45633f867d018f 0x1fbc32a80c70ca5 0x7ec0fc81150886 0x3343c680450d0a) (w 0xacc15c82b5056e 0x17e401e84e1001a 0x11634f819d0bae 0x1c4a063c22f0535)) (q (w 0x159c33c824d10fe 0x932066c1f50bb2 0x1a140fb811509e6 0x17642b384e1019a) (w 0x1eb414382830c5a 0x26cc16b80e2819b 0x7d40ce88f1009e 0x243a027c00d0d1e))) (q (q (w 0x1fbc027868503f6 0xcb414480cd0886 0x1a7c02287ad0c5a 0x9842eb85ad0bf2) (w 0x11601e800d033a 0x3ec241822f0ae1 0xa1c33784870d06 0x2243d682830512)) (q (w 0x1aa436d857f0ad2 0x340ce803d008a 0x13bc0dd8188807b 0xa0c14382dd1212) (w 0x19b433480458916 0x1d4415404f8512 0xc9a044c67d00eb 0x13c0448075008a)))) (q (q (q (w 0x8640cf404f8942 0x19a41ef84430ca6 0x2882044c6d90cfa 0x196c338863d081a) (w 0x1e5c03140cd864e 0x14bc3bf866d091e 0x10c286840312a6 0x22406684430a8e)) (q (w 0x98430c85ad0196 0x173c2b185d90ace 0xadc15a82b90566 0xf7c10a40898f1a) (w 0x23ec02140cd864e 0x2240668443027e 0x98430282b9009e 0x93401087128087))) (q (q (w 0xf32010c5d90ace 0x2044233804f896e 0x87c221877f0282 0x7f410186410042) (w 0x19b4334848b0412 0xa2414182610c0a 0x82410a4021850e 0x8bc0cc40898d02)) (q (w 0x7540d9803b001e 0x9342c787130906 0x15fc2b485d90ace 0x38c03a808881c7) (w 0x10c3d6862d0042 0x340ce803d0942 0x940b040218d3e 0x1f5400b86430b0e)))))) (q (q (q (q (q (w 0x11b41d088150af2 0x17b419387490cfe 0xa1c332827d0b9e 0x22dc36540438512) (w 0x10c40e837f0d8e 0x181414482dd0cca 0xadc15a82b904c2 0x1d600b89388087)) (q (w 0xe84236857908ee 0x19fc245870f040e 0x48208ac3270e92 0x814031411f8282) (w 0x19b408f87970cae 0x47e08f865280c7 0x1434231804f0a99 0x122c31e89530806))) (q (q (w 0x110c03183df023e 0x18142d680cb022a 0x17642b382610c32 0xacc2e785ed0ac6) (w 0x1e3415b82b50572 0x18f4365404f8086 0x4fc23286c70806 0x10c02780cd0886)) (q (w 0x1d43ea40438572 0xe8401581fd0af2 0x19ac336866908da 0x120c06380e28057) (w 0x15fc2b4808901f6 0x18b43d682870506 0x108c4348810809f 0x4fc10b881d08ca)))) (q (q (q (w 0xa1c015804f0886 0x18b419682830512 0x1a7c01080430f5a 0x9842d6803d001a) (w 0x175c2fc85cf0bda 0xf7c0324021833a 0x18143a380450c72 0x128437086db04c2)) (q (w 0x196445186788057 0xa2410480e30cde 0x128401587ad0c5a 0x1b84354819d001a) (w 0xe52015c03d0042 0xc4c0b0829303fe 0x17342c380fd0976 0x15e42ac890909de))) (q (q (w 0x9f414382dd0abe 0x15fc2c882610c0a 0xad400b86df0dc2 0x13a2021c6a9056e) (w 0x1702027c4a50976 0x254c42a83d7062a 0xad4021878d0c72 0xe8435482610c32)) (q (w 0x1b6c36f846d0faa 0x10e37085cf0bda 0xa0c143820312c1 0x1eb4316832d0c6a) (w 0x1f5400b804f0086 0xac36f846d0742 0x8436d86e1126e 0x16b430285ed0bf2))))) (q (q (q (q (w 0x67413085cf0bae 0x5e01e800d08ae 0x1ac30d834706d1 0x19241bf869b096e) (w 0xf9427e89ad09f2 0x100c20884890c76 0x14bc3a382c703ea 0x197c3d6878d0aee)) (q (w 0x186400685350fb6 0x124c28785d90b8e 0x1a8c00b82610b5a 0x10dc18c4021833a) (w 0x18b4311853b050e 0x121c3a386730f5a 0x18a427085350042 0x3425084930a1e))) (q (q (w 0x8600b82610b5a 0xaec2fb80e11075 0x18a428784930042 0x138400b82610b5a) (w 0xfdc17340218942 0x14ec260857c8057 0x121c11887470b2e 0x14d43ed827d050e)) (q (w 0x12fc40f861a807b 0x14bc16383cf0c76 0x2a401e87ad0aee 0x18542fc84930a0e) (w 0x183c2d686190c52 0x183413085cf0bae 0xf628786a30d4a 0x13fc231848907c1)))) (q (q (q (w 0xd7c03380dc8087 0x1f433a864301fe 0x15ac3898127013e 0x159c0ce823d0452) (w 0xe941bf85d90b8e 0x131c0218487076e 0x12dc1a781b90cca 0xa0c144842b0a76)) (q (w 0x18a40fa817904fa 0x17dc3d686230c32 0x143c270853504c2 0x34010803d0576) (w 0x2882006c017033a 0x13140a380218b96 0x124c34482870986 0x16b430c852f0b6e))) (q (q (w 0x1a9c30b82610916 0x14b201ec50f0d46 0x1b6427181470042 0xf540ab40218372) (w 0x1a3c01084c70dee 0xa0c13e81790c32 0x6e4311834f0f5a 0xaec13086290a76)) (q (w 0xa2010c5f70a1e 0x1b64236860f091a 0xd3c0dc80210972 0x17b40bc82830a76) (w 0x1eb431186190c52 0x143c13085cf0bee 0x674006803d0576 0x10b431d400d802e))))))) (q (q (q (q (q (q (w 0x8603e86ce802f 0xa61ce870905ed 0x1b3c33488150ca5 0x10e40a89d2807b) (w 0x3c2027c7371339 0x18e1d288c70bba 0x25ec2a888890a61 0x9842d6849300da)) (q (w 0xd1402080de80cb 0x364033c35f06da 0x1f61ba800c80eb 0xc0433e88a312f9) (w 0x674006807d025e 0x102c202805e8113 0x143c02fc61712a6 0x199436588150d9a))) (q (q (w 0x19dc04481b111a6 0x18a430c86050262 0x3403e802f04c2 0x9e410382ea801b) (w 0x19e2e3806680fb 0x7aa044c4130291 0x1da203fc3a900fe 0x9ac038822d044e)) (q (w 0x31e2e785630ad6 0xfc0d9855b0b19 0x35c09183710c62 0x10441340cb81a6) (w 0x1ac2037c06f024e 0x5ac34240cd8786 0x20e041868481bf 0x1a12070c16f0d09)))) (q (q (q (w 0x7a434240e3834a 0x3ee0f3868481e3 0x1a1207ec1e50d09 0x84434240ff82d2) (w 0x47e0f18684822b 0x1a12090c74f0d09 0x11fc34241358f12 0x4ee45286848273)) (q (w 0x208209fc8bb0d09 0x238c342414983a2 0x57e47e868482af 0x1a120b0c9010d09) (w 0x5fc34241699002 0x5be44f868482d7 0x1a120b8c9650d09 0x225434241758b52))) (q (q (w 0x47608e868482f3 0x1a120bfc2350d09 0x1064342410f821e 0x62637f86848307) (w 0x1a120c8c1d10ee5 0x21f434241939126 0x6760e8863e8333 0x1a120cfc8630d09)) (q (w 0x214c34241a58616 0x6a62598684834f 0x1a120d6c82f0d09 0x12c34241b1909e) (w 0x6e63a686848097 0x1a120ddc7510d09 0x23fc34241c19322 0x26604c86848387))))) (q (q (q (q (w 0x1a120c2c1d10309 0x4f4342405d80ba 0x71e37d8684827b 0x1a120b6c16d0d09) (w 0x49434241e391c2 0x79624b8684824b 0x1a1204bc1d1012d 0x7440bd41e7874e)) (q (w 0x7a629b868482f7 0xda00ec01d0d09 0x1fc342403783a2 0x746017867680ff) (w 0x11920f5c1f511f1 0x7ee096881b04b2 0x112a0ffc15103d9 0xe9423387dd06b2))) (q (q (w 0x66c05088de8403 0x9a401d800f036a 0x18c438688bd04ca 0x80e0fe83f102b6) (w 0x1caa03fc09b00fd 0x1b5a102c77d0f52 0x1b4436e86b300ae 0x15e13086050bbe)) (q (w 0x59a103c52b0db1 0x1d620b3c3b70136 0x6ac0ed42099266 0x1e0c1dd41ab8f8e) (w 0x84643283788417 0x1ab417d8a050cf5 0x40432942138446 0x5b60b681e8842b)))) (q (q (q (w 0x2b605980ad0231 0x1052059c16d0071 0x16fc44441198506 0x1b7c497860a82db) (w 0xa4400641e98db6 0x86645888f4842f 0x1ffc1a482c1088d 0x215c1aa832d058a)) (q (w 0x1b6434086dd040e 0x17bc13085ad0d2e 0x3dc219421f8a9e 0xcb2110c85f06ca) (w 0x16b43488849100a 0x24c0ff42238c32 0x1a4c34a86470742 0x88c43c827d03de))) (q (q (w 0x17bc13085ad01d6 0x341e487450a9e 0xa0c512855283ff 0x2312111c2610112) (w 0x1a5436f832304fa 0x1a62114c2610c32 0x10743ff87d50442 0x9842ef846d0782)) (q (w 0x17ec2f7857f0746 0x1ac2110c0890a9e 0x6f611086db037a 0x10d43ff836301ed) (w 0x1ad4370820703e2 0x9842ef81bd0d2e 0xd5207bc57f0746 0x1a620dec6cf06ba)))))) (q (q (q (q (q (w 0x1b42110c637065a 0x8cc00641bd837a 0x8be11b800c8457 0x32119c2cf0019) (w 0x4440064235859a 0x8de152800c8223 0x3211ec2a10019 0x40c0064105820a)) (q (w 0x936154800c8207 0x32129c2ad0019 0xaac0064255855e 0x96616a800c84af) (w 0x66a133c2b10019 0x85c118419b842e 0x3a6074800c8463 0x32071c0e30019))) (q (q (w 0xa7c00642398472 0x9e6169800c84d7 0x3213fc2d10019 0x85c39642818546) (w 0x486090800c850b 0x32145c8ab0019 0x524006413f827e 0x65e10b81968293)) (q (w 0x320abc1570019 0xa9c006415f82be 0x5be0b7800c851b 0x32125c24b0019) (w 0x85c420428f9096 0xa564b1800c8523 0xb2a0b8c1710019 0x5fc0064297842e)))) (q (q (q (w 0x43e087800c82ff 0x32075c0eb0019 0x64c006429993fe 0x6660cc800c8327) (w 0x3214dc7650019 0x67c006419d833a 0xa7646b800c833f 0x320d4c1a90019)) (q (w 0x3cc006429f8b26 0xa8626c800c81e7 0x32151c8250019 0x1d1400641a38346) (w 0x6e60dc800c854b 0x32024c0490019 0x17400642a7914e 0xaa610b886680bb))) (q (q (w 0x3209ec13d0019 0x222c006401f803e 0x78e0f1800c8557 0x3208dc11b0019) (w 0xb7c0064125824a 0xabe505800c855b 0x32158c35b0019 0x3b40064117822e)) (q (w 0x36393800c81db 0x32a086c2170219 0x4d40a740cb842e 0x1a5c4168646826b) (w 0x28c3b6850a842f 0x70a15ac0d30142 0x148400f41c3822a 0xae64358272856f))))) (q (q (q (q (w 0x141215dc5750f59 0xaf63b686990a1e 0x9ec362845d0cd9 0x1e14201868f13a6) (w 0x2c438b85230802 0x24c11283731016 0x12d415582a300c2 0x44446a80ed0332)) (q (w 0xd5c04a427b88e2 0x2fc02c8029073a 0x274c04989770062 0x53c173854304ea) (w 0x3414a82b3043e 0x16d409f853504ae 0xa6074818d0afe 0x9ac018c22f0a35))) (q (q (w 0x9ec074802900b3 0x71a04ac52303c6 0x82205fc08310da 0x25401787170126) (w 0x25613d813f017e 0xc6074803103c5 0x93c1f684031099 0x1c183823b0d72)) (q (w 0x9d415982570062 0x16d41a682eb0c5a 0x7d42bf85d90baa 0x3f43ac82f90dca) (w 0x71e09f827b012a 0xf2412c84450235 0x3f437281c7025a 0x25613d813f012a)))) (q (q (q (w 0x254129825903fd 0x88c42f409584f6 0x87c4e189ef070a 0xacc12c82bb05ce) (w 0x9842ef857f0b6a 0xc412b411b8a6a 0x11c40b7818d0236 0x862018c095027e)) (q (w 0x95c0748031000e 0x11c40b7818d0236 0xc61ba8095027e 0x27bc141806f0521) (w 0xba417381b310f2 0x5cc1e4811b0576 0xa940a782b304b2 0x171c01882ab04a6))) (q (q (w 0x15fc2ec85b50746 0x11c409f809502de 0x88419686968063 0xe8438e869280df) (w 0x53c11781e2812b 0x4ec3ac8115060e 0x2540a8864f0126 0x95c112896f03de)) (q (w 0x8a4291806f0566 0x9842bf85a10b6a 0x173c30a854f0bde 0x6340de80e301d2) (w 0x2562388031027a 0x46e34983c10d31 0xbe43ac80930e2d 0x2540e8840907da)))))))) (q (q (q (q (q (q (q (w 0x6f407185d90baa 0x11c4018813d031a 0xd3c25c8438812b 0x217c0448391081e) (w 0x177c4b780cd0dd6 0x2262e7861504c2 0x12f434c807d052d 0x1b2c04482430972)) (q (w 0x15fc2da80f700de 0x4dc044c2290722 0x4f40c681bd012a 0x94a04ac4710062) (w 0x3de03780cd8566 0x4f4114857f0b6a 0x254362813708e2 0xcb434740318062))) (q (q (w 0x15fc2da80958566 0x254c09d8652837b 0x23d40a5850d090a 0x251405a84010a36) (w 0x100c05f828503c6 0x9f4312845d03ea 0x186414080e900ba 0x1ae4088826103de)) (q (w 0x2fa09dc68f080e 0x87c312828503ea 0x63402e813b0d2e 0x2fe01885350222) (w 0x1842368a190eb1 0x15fc1d181270d8e 0x1b2c02e854f0bde 0xc407a80bf0452)))) (q (q (q (w 0xbc29140bf8222 0x265205fc0bf0277 0x6f4302829d03ea 0x11c425884b704c2) (w 0x2c07d886c838f 0x6f414581570376 0xdd405f81c700ba 0x1434215854a80bb)) (q (w 0x138c272852f0c22 0x9f425b82610c32 0xe4434786cb0c4a 0xa04044853500ae) (w 0x174018818d0222 0x2fe2d3816e80af 0x6f414582190499 0x11c405f8057054a))) (q (q (w 0xba202bc03100ba 0xad40cb81b3036a 0x17c409380d70076 0x2fc02b868f0112) (w 0x173c2da83a30c2a 0xc407a84710afe 0x2304365403b80ba 0x11c405f80578d5a)) (q (w 0xec017854f0bde 0x2fa018c03100ba 0xc4362403b88e2 0x15ac06d82168063) (w 0x5ba02ec0610126 0xd82044c0bf027e 0x13438f40bf93f6 0x6a414d814f026a))))) (q (q (q (q (w 0x5a07dc111099a 0x1bbc29c852f0862 0x16c416382c30e7a 0x9f4079802b0b5e) (w 0x1a3c36386cd0a1e 0x3ec23884b1096e 0x1b140188111024a 0x5c03b8716802f)) (q (w 0x22200bc1110062 0x5e00b802b88e2 0x9e0c68027136d 0x113c0fa80eb0566) (w 0x15fc13e86250b6a 0x5c34786c70d92 0x9c07540898062 0x189415985b503ea))) (q (q (w 0x15d436882bb0afe 0x5c04486910d9e 0x260c30840278062 0xb6c0ee87eb091a) (w 0x1894196846d0a1e 0x1b1c36486cd0c9e 0x98430c857f0b6a 0x3ce03f854f0bde)) (q (w 0x3ee092818911d1 0x5c01380f30061 0x89412b40278d1e 0x1c5c01386c481e7) (w 0x1faa013c03100fe 0xcb423681f110ae 0x1ab436386c90d9a 0x177c2bf85b50d1e)))) (q (q (q (w 0x2242a785ef04c2 0xdd43628017004e 0x9e15b8038802f 0x9c0b780050071) (w 0xc600b84710d8a 0x9e00b80270d89 0x17bc35685211181 0x1ae2044c6cb0a9e)) (q (w 0x1484356864f070e 0x22405987170166 0x1b140138031002e 0x844430837a802f) (w 0x5c2018c46d004f 0x148a044c14f04f2 0x2ce2a08463067a 0x4f40e081891359))) (q (q (w 0x67c155804d0166 0xac0768193096a 0x2e2015c4710222 0x1fa42a483eb04d6) (w 0xfec4ce82f50542 0x14c39b83fd07fe 0xa2026c0e30dca 0xac291804d01fa)) (q (w 0x9ac28d4029802e 0xac02c8028809b 0x1f92014c01701d2 0xe943be87cf066a) (w 0x20c18380528167 0x148c059802903c6 0xb9a014c0170056 0xacc021c5430086)))))) (q (q (q (q (q (w 0x2e613085ad04ae 0x1e1202cc6cb00b2 0xbcc1e389d3061a 0x53c3b8883f05ce) (w 0x16b412b82950566 0x164291877d04c2 0x5c01580e903c6 0x10044a1883e824b)) (q (w 0x22d40a781c1027f 0x1e7c092822f016e 0x78c02c877d0a46 0x38c07480170056) (w 0x3405c821e80b3 0x208c10c40b98a6a 0x25412b40b98172 0x49613085ad012b))) (q (q (w 0x324011827d03c9 0xf2c1c884010d2a 0x1cdc21d84b70606 0x208c45887310a8a) (w 0x1df4291879f024a 0x15fc02c80070172 0x63400b802b0052 0x11ec349402381d2)) (q (w 0x1b341e086c88053 0xf7c10a40598d8e 0xa41d0827d0592 0x1892014c54f0bde) (w 0xbe4014815103d6 0x16b4037801700a6 0x634114811b04c2 0x63402c86ca8053)))) (q (q (q (w 0x5c015802300b3 0x7d4312868e80df 0x233c12484dc8173 0x3c407e815f09f6) (w 0xe9403181bf0106 0x3a400b802b00de 0x60447c40838046 0x145a0abc8e9125a)) (q (w 0xacc117825d095e 0x53c4bb80bd04ea 0x1dc420b82eb0c5a 0x16b407180e903ea) (w 0xca43e940bd84c2 0x59c0a1860313a6 0x126404383b70af6 0x23a449681570912))) (q (q (w 0x27143474087802e 0xbac35c89ef13b6 0x21c0fa809b017a 0x8c07481e300de) (w 0x17642b382610b5a 0x1be00b802b0106 0x1b32041c02b00b1 0xbac24389c30ada)) (q (w 0x21e13085ad082e 0x24b40a5823b0129 0x1c041808703ea 0x8c13085ad00de) (w 0x8e00b802b01d2 0xacc13085ad0085 0x8c12986cb0087 0x3dc114406f802e))))) (q (q (q (q (w 0xac13085ad00de 0x4fa037c023002e 0x2c404481c10166 0x148c3cf8007016e) (w 0x1df415182ab04ce 0x3ea003c0170056 0x8c03780070172 0x1a5a003c0170056)) (q (w 0x13a011c6950236 0x4443ac86e507f6 0x1454291824701c6 0x3d400b88f50a36) (w 0x159c003828101d2 0x1b2a015c1110bb2 0x16ac03086b90052 0x17642b380f5024e))) (q (q (w 0xac0c681110046 0xe643014029800e 0x18c17f879301fa 0x148c05981bf0fe6) (w 0x44400b8029074a 0x19541e086528053 0x55a015c2bf0cae 0x159c09380610172)) (q (w 0x2d448a404f8bb2 0x1bc0a5801a80df 0x21ac28d881504b6 0x30a00dc41f11ea) (w 0x4044d083b307b6 0x2fc3ef802b083e 0xc5c35c81270036 0xd406485d90ace)))) (q (q (q (w 0x6e07a85f10d1e 0xc34179831f0f1d 0x1df405a87850892 0x121c02783db020e) (w 0x1ae434780350036 0x17642b383170be2 0x3a407182810052 0x3d400b818d0222)) (q (w 0x18dc34b4007800e 0x3aa00dc6950d32 0x16b4003868f04fa 0x21ba003c13b04c2) (w 0x9041f4808108be 0x42a014c02f025a 0x53a015c12d02ce 0xd607481e30386))) (q (q (w 0x9ca027c2b301e5 0x25140a7816502d6 0x44412682590466 0x92c47b880680df) (w 0x41c0a784630156 0x204390817d128a 0x5141004083874a 0x4740418077050a)) (q (w 0x9340e6806f027a 0x23540d382af021e 0x5c00e8471033e 0xaba037c111000e) (w 0x74076819907f2 0xea00ec007002e 0x23e200ec01d00de 0x1eb201dc12900c2))))))) (q (q (q (q (q (q (w 0x4a4064827304ea 0x38c135820900c2 0xacc2ec8567056e 0x99c0ba82ae80df) (w 0x53c290816500de 0x7400b80490466 0x1be00382b702fe 0x484157805904cd)) (q (w 0xacc037862d03ea 0x1c00e82b702fe 0x1bc014804680df 0x11e003801d002e) (w 0x13f2037c521000d 0x1bc10488cf01fa 0x6fc00382b701c6 0x99a037c017074a))) (q (q (w 0x13f44218077851e 0x1c037811d048a 0x740238017074a 0x136115804c808f) (w 0x7d413980c90075 0x159c3d6862d04ea 0x1ec153403b8bb2 0xacc0a781650076)) (q (w 0x13412b8295001a 0x3a400e8007002e 0x1ac1c48700809b 0x74026805880d7) (w 0x454106828e809b 0x1ddc06f82ae80df 0x1ac327806f0372 0x13429082670d5a)))) (q (q (q (w 0x13600386cb008e 0xea035c04900ed 0x95c0a782b302ca 0x82a037c0e9052a) (w 0x10ec0c5854709e2 0x26dc41f81ad0032 0xa3c157826d04e2 0x1bc11581c104d6)) (q (w 0x5c026802b0efa 0x6607180e9000e 0x3a40b2811f1259 0xec159825680df) (w 0x12dc1c886c88077 0x1ab4380837f09f6 0x7040ab852100c2 0x64037803b0456))) (q (q (w 0x134015818d01d2 0x740238007002e 0x18b40fa89128033 0x47403582530566) (w 0x134015801d0032 0xae200cc007002e 0x1484057820901e2 0x7400382b703c6)) (q (w 0xa0411b80e301d2 0x3c2f8403b8032 0x3e2ec8567024e 0x17bc01d852100ad) (w 0xee00e80070a9e 0x23e413981f5035d 0xec00e8058808f 0x145429f83aa8077))))) (q (q (q (q (w 0x78c4db80ab04ba 0x37c08f826f029e 0x184064804702ca 0x159c2da81270be2) (w 0x3d43be85d90afe 0xac140823701d2 0x1c00c80170076 0x1840648046809b)) (q (w 0x17642b381270be2 0x134037857f0b6a 0x5c11b803b0056 0x6407a8007003a) (w 0x8ac11e851a8077 0x5ac2138272808f 0x8cc0a78165026a 0x17642b38047049a))) (q (q (w 0x12400e803b0032 0x1be200bc017000e 0x159c31681f5048e 0x11ec16440478bb2) (w 0x144082817905f2 0x1c15b86cb0016 0xacc126404d82a2 0xec00c80f5008e)) (q (w 0x584016831a80a3 0x8d413f814f0016 0x40c09680070226 0x19e41268019020a) (w 0xb601d8051025e 0x134025802f008d 0x3d415b81bb055e 0x17bc00b803b0032)))) (q (q (q (w 0x1c01682390a9e 0x49c03081ec802f 0x3d413885d90ace 0x1c01680190076) (w 0x11c0178056808f 0x742a785ef002e 0x8e40e08168802f 0xec00b802d0456)) (q (w 0xfb2003c019000e 0x14c17c80178122 0x17642ea82b300ba 0x1ae200cc51d0d72) (w 0x5e2ec85d5002e 0x660cc801904ad 0x24c00b82f900a5 0x1c28e80190e2e))) (q (q (w 0xcb400d40178332 0x16d415980430033 0x66412b801b8afe 0xb600b801d8d96) (w 0x5c016802903cd 0x1840f540178332 0x17642b384530c5a 0x1c5c11a80348053)) (q (w 0x5c0c380290792 0xacc28e86b901c2 0x7400381e304ae 0x8d401a88d2803b) (w 0x95c00e812f0cf2 0x1ae40148186803b 0xa540a780ff0a3a 0x5c15980e9000e)))))) (q (q (q (q (q (w 0x15fc2da82b30032 0x156a00bc2570332 0x66400d4019866e 0x5e12b80170d96) (w 0x20cc31b87f91025 0xf2405d800d0ae6 0x4b40cc82ef0c3e 0x100c1f2864e801b)) (q (w 0x4cc097820f0cf2 0xf6400681d10b9e 0x984314801d002e 0x1f64060400d84ce) (w 0x15fc2d0868f04fa 0x3400bc225000e 0xa94155814e801b 0x5e00b81248037))) (q (q (w 0x6940f18117029d 0x1c5c04d807f0306 0x5c017802b0792 0x1c08880e908e6) (w 0x2640a74017801a 0x1c00681b10556 0x4e43fa401d802e 0x6c12982ab0382)) (q (w 0x7400380170362 0x944347400d801a 0x3407a851d0d72 0xf94469400d800e) (w 0x4bc20186c50cf2 0x173c06d80ef026e 0x147c00681d107b2 0x24dc4fb4007800e)))) (q (q (q (w 0x3634c86db0dbe 0x5e284887912e1 0x153c39c875b03b5 0x1a00ec0850037) (w 0xf6400b801b8036 0x173c2b1801d03a2 0x25a00ec18d000e 0x6e06d801b10f2)) (q (w 0xa62b580cb024d 0x7400380cd0991 0xcc40a85748057 0x4c401e820313a6) (w 0xf640038133026e 0x173c2d687390ac6 0x1ba2016c2610a9e 0xf420189f703f6))) (q (q (w 0x4cc09b813101de 0xb40e8800701b6 0x173c2f78563002e 0xac0e883d90a9e) (w 0x2b412a402d800e 0x12c403c81cf051a 0x4b4238812f0cf2 0x7f448486c68067)) (q (w 0x98430280070972 0x5c0198229001a 0x158c01581d107b2 0xb42a785cf0bde) (w 0x1b1a006c007003a 0x153c39c81fd0e1a 0x89c13b8264802f 0x7d41d789dc803b))))) (q (q (q (q (w 0x1c130862d0b5a 0x133447382b308e2 0x1254297402b801a 0x1d9c20985f30a26) (w 0xf4020808f1332 0x12dc15a80cf0952 0x74c473856b024e 0x1b5c15981f703ae)) (q (w 0x9f44e3832d0c4a 0x159c0ad815902a6 0x98430c85ad0bb2 0x173c30a854f0bf6) (w 0x8b44bd402d800e 0xd644480338e3a 0x1c3201dc0110c15 0x153c39c8371006a))) (q (q (w 0xd62e78563003a 0xad406b81f90ed1 0x159c2b586310052 0x158c00e86150bb2) (w 0x754312403d8b9e 0x78201ac035007a 0x222406b876912f6 0x18940b98269045a)) (q (w 0x1b5c0a7827d0e3a 0x534016801d006a 0x158c2a7873909c2 0xb9a016c0070b9e) (w 0x239c159862d0232 0xd543ff84b70692 0xf613085ad0a6a 0x1060ec81d302ed)))) (q (q (q (w 0x144c2cb810d0a0d 0xe3b4800301ba 0x1a2c15a801505f6 0x7d40ea896d0ad6) (w 0x173c30a82610b5a 0x1a540ca80690c8e 0x11e4247848908fa 0x17bc3b6857f0082)) (q (w 0x422021c6930a9e 0x135c0bb868b00c2 0x10423e82f90086 0x1a540348647007a) (w 0x15fc01686930eda 0xac003854f0bde 0x15443bd402b801a 0xd543ff815d0692))) (q (q (w 0xb62a7873903c2 0x9a403689991101 0x9f43128029003a 0x173c2b185d90ace) (w 0x159c014404382b6 0x13c38e40298bb2 0x173c2b1815b065a 0x11e00382610b5a)) (q (w 0x9f419681730639 0x11c36d814f0a1e 0x138413085ad0c32 0x11c400681a30056) (w 0x186418e832c808f 0x1a3a025c27d0b5a 0x26a40634047808e 0x215c0088195031e))))))))) (q (q (q (q (q (q (q (w 0x17bc36f846d0c16 0x158c0ad801d0a9e 0x215c0a3404d8b9e 0x6540c7846d0ab6) (w 0xdc401482b501ae 0x18542a785ef0ad6 0x173c2b1815b003a 0x185415a8064803b)) (q (w 0x9a400e80710b9e 0x173c2b1804d04fa 0x7e4025401d82b6 0x7436d850f0c4a) (w 0x76003826109c2 0x188c29d834f0b71 0x12e05482a90486 0x12c0ae80150c15))) (q (q (w 0x159c2b5812701ca 0x185428386290bb2 0x153c2f7848d0b9e 0x188a025c2610c32) (w 0x157434882431306 0x1b449380630552 0x2a4025806100e2 0x143c34a8507091a)) (q (w 0x1a4c15e86990eda 0x18642f78615003a 0x11c130854f0b9e 0x36015800d000e) (w 0x249c3d583a90061 0x4ec006402b80c2 0x4bc0988020801b 0x6341554021826e)))) (q (q (q (w 0x63400b86ca8063 0x1a3c003800d0556 0xdfc4dd87fe802f 0x1f5437981d905f2) (w 0x1842a785ef0742 0x1361cf854e808f 0x7dc3b380d30ac9 0x1c4036862503f2)) (q (w 0x1284006823f0052 0x1b1c2e7856302b6 0xc40e24029800e 0xa6014868e8063) (w 0x5a019c1d70065 0xcb200ec029003a 0x49c4cc80f9052e 0x7e40fb80330ad6))) (q (q (w 0x14d431288891102 0x159c006823f003a 0x158c13085ad0bb2 0xd200ec0070b9e) (w 0xad40aa403382b6 0x77c2b58195031e 0x18542a78739009a 0x17bc01540358b9e)) (q (w 0x12a015c6950a9e 0x1a6401582bd0a1e 0x1db434985cf0c2a 0x104305402b8d2a) (w 0xdec19982f90956 0x249c3d583a906f2 0x15fc11f803500c2 0x1db4349854f0bf6))))) (q (q (q (q (w 0x5423e40358d2a 0xad4072855b02aa 0x17642b3856b024e 0x173c30a854f0bde) (w 0x754008847c809b 0x7dc444804d03ae 0x1a540158535006a 0x17bc00e86930eda)) (q (w 0x1c00b80290a9e 0x82008c00d047e 0x441ec80070062 0xb8c4b84017801a) (w 0x840ad85cf0ac6 0x441ec81d1000e 0x63400d4017802e 0xf640e8800d0556))) (q (q (w 0x3600380170022 0x1b1c00384a10085 0x98c4b940118d1e 0x25d40fe807d04ee) (w 0xdea00bc6d90e1e 0x194c00b83a90e36 0x18401980070d62 0xa4c0078127056a)) (q (w 0x3d42d585f10f2a 0xe8c2c882610b5a 0x1c2e786150afe 0x11a007c011001a) (w 0xd0c1bc401783fa 0x1a5c1d487c10436 0x1a54349876d002e 0xa4c34587950c8e)))) (q (q (q (w 0x3407a812700c2 0x44003857f0746 0xddc23e401b801e 0x7640ea84ed0666) (w 0x1a5c01184b90f72 0x173c2f682610c0a 0x1a4c3b685d70bf2 0x7634c80610d2a)) (q (w 0x6c00e83a9004d 0x49c323868b00c2 0x1db434987950526 0x173c1d185ed001e) (w 0x3400880f50afe 0x16ac060400d800e 0x9a2007c57f0746 0x75c312401184fa))) (q (q (w 0x1c2bf85a10022 0x3e006800f0246 0x3c2b580db0181 0x782006c68f001a) (w 0x147c006400f8ed2 0x6e02286b08023 0x6a00ec5210019 0x18143e3863509b6)) (q (w 0x35403a401b84c2 0x1b642b58127112e 0x6c44786b50d82 0x14d42ec85670b8e) (w 0x4400e84a1000e 0x1b6444b80748037 0xa4c04f84db0d82 0x17642e3807311b2)))))) (q (q (q (q (q (w 0xa1c2e581468043 0x1e3437b84c3098a 0x1aac3c8890b0926 0x1ac435b885d0d6a) (w 0x16d430286190042 0x7400d857f04c2 0x6e00884a1000e 0x860ce822b0a35)) (q (w 0x3428f81a10439 0x147c0d04023800e 0x8e00680230da6 0x192c4fd88150cc1) (w 0x1ac4012890b0512 0x98430287c709b6 0x8c00d80070022 0x148422886c0804f))) (q (q (w 0xa600388150cda 0x1b84015c04b0c1d 0x5ec2b38029129a 0x147c10386d90bb2) (w 0x9c44786b50dba 0x1c006825f0046 0x58c007401b8036 0x3e0fc88810b02)) (q (w 0x22042ad858103e5 0x141a011c1f91112 0x8c426981e10946 0x3c2ca80150026) (w 0x66c0f0400f9102 0x16140008013004f 0x7dc04f88810046 0x17642e3800e8003)))) (q (q (q (w 0x15fc2c885cf0c2a 0x2943b5400f80e6 0x15ac0388065014e 0x4e2e786150be2) (w 0xa605080a30ac1 0x5b2018c07100c9 0x19a019c5130a22 0xa4c2ec80d901aa)) (q (w 0x148436182fb11b2 0x11c403984cf0db6 0x1ada01ac4a1000e 0x6c0068035099e) (w 0x221201ac01108e2 0x52411281770066 0xe4073844d000a 0x173c30a85d90bc6))) (q (q (w 0xa4c07a857f00e6 0x72c44d40058d8a 0x1b22019c2610c32 0x1ae41b580d90032) (w 0x5dc01985131112 0x1cc2ec85c7004a 0x2364149809f0afe 0x143638521000e)) (q (w 0xbf40014005800e 0xb40e9860b03d2 0x11b40fb81f901ca 0x1436d86df02ee) (w 0x1cc46c8293013e 0x15fc2da84e104be 0xe00385cf0c2a 0x5428385130ed1))))) (q (q (q (q (w 0x74c133860b044a 0x7dc0fc802d031a 0x5dc07a809f01ca 0x159c2bf856b024e) (w 0x11b42e786150bb2 0x7540eb803a800b 0x149c0208906802b 0x8941158507007a)) (q (w 0x1e341598519033a 0x11b400280150c5a 0xc35886b70d66 0x15fc2e785ed0c2a) (w 0x6c270800d006a 0x2001c011000e 0x16442da81770926 0x27c17d80748003))) (q (q (w 0xf44263861a8033 0x8c43b583c505da 0x222444085bd0b2a 0x124c0bb81f703f2) (w 0x97c00c802d8b6a 0x173c30a85d90b8e 0xa4c04f857f00e6 0x1614013401991b2)) (q (w 0x5dc0fb888102aa 0x6400040278b22 0x97c03988d90526 0x1284003857f09c2) (w 0xfbc23a852c8003 0x784118876b0a0e 0x220401f8595005a 0x159c0938177004e)))) (q (q (q (w 0x98430c85910bb2 0x16d424985cf0c2a 0x6600980290afe 0x1e4400980290062) (w 0x97c25080010d62 0x629a800709c2 0x1cc36b800f02ed 0x2364149809f0afe)) (q (w 0x64236802a801f 0x124c00780198a1e 0x15fc2da80730a1e 0x4c0148030801f) (w 0x3c35887910032 0x4400185350002 0x1384006825f000e 0xa403240018036))) (q (q (w 0x1c436189410026 0x3e19f82988007 0x634005829f0355 0x1c31a82b3049a) (w 0x1644365801b855e 0xadc238800f0afe 0x1d2c00b805a804f 0x5e36786d30da2)) (q (w 0x19a2010c0490041 0xb241448141011a 0x11b4023402b8ca6 0x54002402d8dbe) (w 0xba431a86d90dba 0x16d429a80210566 0xdc06240058afe 0x1c0a08055011a))))))) (q (q (q (q (w 0x193c00d81050012 0xac01687430cf2 0x18d40fe80610566 0x942da805b0f8e) (w 0x16440d08017000a 0x1b2c00380270afe 0xadc00680010022 0x1fb2002c00d0002)) (q (w 0x36403281270046 0x17642b3801301aa 0x15fc2da84930b22 0x230c0be866e8013) (w 0x561d286c30cb2 0x8140c2808b0f35 0x133401c86c5074a 0x5e290801f000e))) (q (q (w 0x6e06c80650031 0xe400986cf0d76 0x97c00586cd013a 0x1af400180188017) (w 0xc00d80088007 0x5428780130052 0x7c00b800b004a 0x97c003800f0a42)) (q (w 0x984238800509c2 0xe00680010022 0x2600f80390d89 0x644145887304a5) (w 0x7243f387b50886 0x26b427b82f10f26 0x6fc467830f11a2 0x7400f8009074a)))) (q (q (q (w 0x1c00280110006 0xb92000c001001a 0x1b2c0fe827d055a 0x15fc2d081d1000e) (w 0x17642b3812b01ea 0x1ab40e880db000e 0x40db800107b2 0xc1400040038a3e)) (q (w 0x84c0688664800b 0xbc0e885d90baa 0xbc45188348013 0x171c03980050012) (w 0xc00383750bb2 0x17c35b40078002 0xefc35882b10f22 0xdd400387c50d6a))) (q (w 0x98430286190c52 0xc00081d1025a 0x2001c001036e 0x204332400786ea) (w 0xc00380050262 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h31 h32 h45 h55 h57 h59 h60 h61 h79 h95 h96 h97 h109 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2499736 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u32 Z1196 32),(R Z2218 u111 111),Z3817⟩,⟨Z342,(R u32 Z1406 32),Z2630,Z3957⟩,⟨(R Z643 u45 45),Z1779,(R u57 Z2921 57),(R Z643 u45 45)⟩,⟨(R u82 Z1000 82),Z2013,Z3495,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1233 u96 96),Z2258,Z3862⟩,⟨(R u1 Z420 1),Z1479,Z2700,Z4056⟩,⟨Z723,(R u98 Z1827 98),(R u127 (R u123 Z3063 123) 127),Z723⟩,⟨Z1057,Z2043,Z3579,Z1057⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1290 18),Z2370,Z3895⟩,⟨Z497,(R u32 Z1512 32),Z2762,Z4120⟩,⟨Z818,(R (R Z1900 u97 97) u109 109),Z3223,Z818⟩,⟨(R u82 Z1108 82),(R u57 Z2074 57),Z3641,(R u82 Z1108 82)⟩⟩,⟨⟨Z300,Z1343,Z2476,Z3928⟩,⟨Z542,(R u32 Z1620 32),Z2859,Z4164⟩,⟨(R Z938 u17 17),Z1958,Z3331,(R Z938 u17 17)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2154 98),Z3760,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1202 32),(R u60 Z2229 60),Z3828⟩,⟨Z353,(R u60 (R u32 Z1413 32) 60),Z2647,Z4034⟩,⟨(R (R Z667 u79 79) u109 109),(R Z1793 u97 97),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1011 82),Z2021,Z3517,(R u82 Z1011 82)⟩⟩,⟨⟨Z139,(R u57 Z1245 57),(R Z2273 u124 124),Z3873⟩,⟨(R u1 Z426 1),(R (R Z1495 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z4064⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1837 98),(R u60 Z3087 60),(R (R u15 Z749 15) u31 31)⟩,⟨Z1065,Z2047,Z3602,Z1065⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1306 18),(R Z2377 u109 109),Z3902⟩,⟨Z512,(R u32 Z1516 32),(R Z2778 u50 50),(R (R Z4128 u45 45) u109 109)⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),(R (R Z3227 u125 125) u128 128),(R u82 Z906 82)⟩,⟨(R u82 Z1115 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3691,(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1366 u31 31) u59 59),(R (R Z2486 u111 111) u128 128),Z3934⟩,⟨Z565,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2880 u55 55) u64 64),Z565⟩,⟨Z950,(R Z1982 u55 55),Z3339,Z950⟩,⟨Z1167,(R u98 Z2161 98),Z3774,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1214,(R u60 Z2239 60),Z3833⟩,⟨Z400,Z1447,(R u60 Z2664 60),Z4041⟩,⟨Z701,Z1799,(R u60 (R u57 Z2968 57) 60),Z701⟩,⟨Z1032,Z2029,Z3543,Z1032⟩⟩,⟨⟨Z184,(R Z1256 u17 17),Z2343,Z3879⟩,⟨(R u65 Z446 65),(R (R Z1499 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z4108⟩,⟨(R u32 (R u15 Z783 15) 32),Z1850,(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u32 (R u15 Z783 15) 32)⟩,⟨(R Z1074 u81 81),Z2054,Z3616,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),(R u63 Z2399 63),Z3909⟩,⟨(R u15 Z519 15),Z1534,Z2783,Z4136⟩,⟨Z917,(R u98 Z1932 98),Z3317,Z917⟩,⟨Z1129,(R u34 Z2122 34),Z3706,Z1129⟩⟩,⟨⟨(R u15 Z317 15),(R u123 Z1382 123),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3944⟩,⟨Z615,(R u98 Z1735 98),Z2897,Z615⟩,⟨(R Z967 u81 81),Z1988,Z3445,(R Z967 u81 81)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2185,Z3792,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1227,Z2250,Z3858⟩,⟨Z404,(R (R Z1470 u31 31) u61 61),Z2692,Z4049⟩,⟨Z718,(R u34 Z1810 34),(R (R (R Z3013 u114 114) u121 121) u124 124),Z718⟩,⟨(R Z1046 u17 17),Z2039,Z3560,(R Z1046 u17 17)⟩⟩,⟨⟨Z194,Z1273,(R Z2354 u45 45),Z3883⟩,⟨Z455,(R u32 Z1503 32),Z2755,(R (R Z4114 u45 45) u109 109)⟩,⟨(R u32 Z793 32),(R (R Z1874 u33 33) u45 45),(R (R Z3198 u61 61) u64 64),(R u32 Z793 32)⟩,⟨(R u18 Z1089 18),Z2058,Z3632,(R u18 Z1089 18)⟩⟩,⟨⟨Z287,(R u82 Z1332 82),(R Z2458 u64 64),Z3917⟩,⟨(R u15 Z530 15),Z1546,(R Z2800 u114 114),Z4154⟩,⟨Z934,(R u98 Z1942 98),Z3323,Z934⟩,⟨Z1141,(R u34 Z2134 34),Z3732,Z1141⟩⟩,⟨⟨Z330,(R u32 Z1399 32),(R (R Z2616 u55 55) u59 59),(R (R Z3951 u45 45) u109 109)⟩,⟨(R u15 Z620 15),Z1746,(R (R Z2907 u119 119) u128 128),(R u15 Z620 15)⟩,⟨(R u18 Z981 18),(R (R Z2008 u111 111) u119 119),Z3488,(R u18 Z981 18)⟩,⟨(R u32 Z1187 32),(R Z2196 u59 59),Z3803,(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1197 32),Z2223,Z3823⟩,⟨Z345,(R u60 (R u32 Z1407 32) 60),(R u123 Z2635 123),Z3960⟩,⟨Z650,Z1781,(R u57 Z2922 57),Z650⟩,⟨(R u82 Z1007 82),Z2016,Z3496,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1234 u96 96),Z2262,Z3864⟩,⟨(R u1 Z421 1),Z1481,Z2719,Z4059⟩,⟨(R u15 Z735 15),(R u98 Z1828 98),(R (R u123 (R Z3068 u121 121) 123) u124 124),(R u15 Z735 15)⟩,⟨Z1058,Z2044,Z3589,Z1058⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1293 18),Z2371,Z3896⟩,⟨Z498,(R u32 Z1513 32),Z2767,Z4123⟩,⟨Z821,(R (R Z1903 u97 97) u109 109),(R (R Z3224 u125 125) u128 128),Z821⟩,⟨(R u82 Z1109 82),(R u57 Z2080 57),Z3665,(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z302 15),Z1349,(R (R Z2482 u111 111) u128 128),Z3929⟩,⟨Z546,(R u32 Z1623 32),Z2872,Z546⟩,⟨(R Z941 u17 17),Z1962,Z3333,(R Z941 u17 17)⟩,⟨Z1156,(R u98 Z2157 98),Z3762,Z1156⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1205,(R u60 Z2231 60),Z3829⟩,⟨Z387,Z1423,(R u60 Z2652 60),Z4038⟩,⟨(R (R Z668 u79 79) u109 109),(R Z1794 u97 97),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z668 u79 79) u109 109)⟩,⟨Z1021,Z2025,Z3521,Z1021⟩⟩,⟨⟨Z172,(R u57 Z1248 57),Z2329,Z3874⟩,⟨(R u65 Z437 65),(R (R Z1496 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z4103⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1838 98),(R u60 Z3091 60),(R (R u15 Z750 15) u31 31)⟩,⟨Z1069,Z2051,Z3613,Z1069⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1316 82),(R Z2380 u109 109),Z3906⟩,⟨(R u15 Z513 15),Z1525,(R Z2779 u50 50),(R (R Z4129 u45 45) u109 109)⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),(R Z3228 u125 125),(R u82 Z907 82)⟩,⟨(R u82 Z1119 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3692,(R u82 Z1119 82)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1367 u31 31) u59 59),(R Z2487 u128 128),Z3935⟩,⟨Z612,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2881 u55 55) u64 64),Z612⟩,⟨Z960,(R Z1983 u55 55),Z3341,Z960⟩,⟨(R Z1176 u95 95),(R u98 Z2163 98),Z3784,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1215,(R u60 Z2240 60),Z3835⟩,⟨Z401,Z1453,(R u60 Z2665 60),Z4044⟩,⟨Z703,(R u34 Z1800 34),(R u60 (R u57 Z2969 57) 60),Z703⟩,⟨Z1038,Z2031,Z3546,Z1038⟩⟩,⟨⟨Z185,Z1262,Z2344,Z3880⟩,⟨(R u65 Z449 65),Z1500,(R (R Z2750 u119 119) u125 125),Z4109⟩,⟨(R u32 (R u15 Z785 15) 32),Z1852,(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u32 (R u15 Z785 15) 32)⟩,⟨(R u18 Z1077 18),Z2055,Z3618,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1325 82),(R u63 (R u15 Z2401 15) 63),Z3912⟩,⟨(R u15 Z524 15),Z1535,Z2787,Z4137⟩,⟨Z922,(R u98 Z1936 98),Z3318,Z922⟩,⟨Z1130,(R u34 Z2125 34),Z3719,Z1130⟩⟩,⟨⟨(R u15 Z320 15),(R Z1388 u95 95),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3945⟩,⟨Z616,(R u98 Z1736 98),Z2898,Z616⟩,⟨Z970,Z1997,Z3463,Z970⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2191 u59 59),Z3793,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1229 u96 96),Z2253,Z3859⟩,⟨Z405,(R (R Z1471 u31 31) u61 61),(R (R Z2694 u114 114) u124 124),Z4053⟩,⟨Z720,(R u34 Z1811 34),(R (R (R Z3015 u114 114) u121 121) u124 124),Z720⟩,⟨(R Z1048 u17 17),Z2040,Z3561,(R Z1048 u17 17)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1285 u81 81) u121 121),Z2367,Z3884⟩,⟨Z486,(R u32 Z1504 32),Z2756,Z4115⟩,⟨(R u32 Z796 32),(R (R Z1877 u33 33) u45 45),(R (R Z3199 u61 61) u64 64),(R u32 Z796 32)⟩,⟨(R u18 Z1094 18),Z2060,Z3635,(R u18 Z1094 18)⟩⟩,⟨⟨Z288,(R u82 Z1334 82),(R Z2459 u64 64),Z3918⟩,⟨(R u15 Z531 15),(R Z1552 u96 96),(R Z2802 u114 114),Z4157⟩,⟨Z935,(R u98 Z1943 98),Z3325,Z935⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3745,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z332,(R u32 Z1400 32),(R (R Z2619 u55 55) u59 59),Z3952⟩,⟨(R u15 Z621 15),Z1763,(R (R Z2909 u119 119) u128 128),(R u15 Z621 15)⟩,⟨(R u18 Z983 18),(R (R Z2009 u111 111) u119 119),Z3489,(R u18 Z983 18)⟩,⟨(R u32 Z1190 32),(R u123 Z2204 123),Z3806,(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1199 32),(R u60 Z2226 60),Z3826⟩,⟨(R Z347 u79 79),(R u32 Z1411 32),(R u123 Z2640 123),(R (R Z4024 u45 45) u109 109)⟩,⟨Z652,Z1789,(R (R (R u57 Z2933 57) u59 59) u61 61),Z652⟩,⟨(R u82 Z1009 82),Z2019,Z3498,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2267,Z3866⟩,⟨(R u1 Z423 1),Z1490,(R (R Z2721 u55 55) u61 61),Z4060⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1829 98),(R u60 Z3085 60),(R (R u15 Z747 15) u31 31)⟩,⟨Z1063,Z2045,Z3591,Z1063⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1299 18),Z2374,Z3900⟩,⟨(R Z509 u66 66),(R u32 Z1514 32),Z2768,(R (R Z4124 u45 45) u109 109)⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1906 34),(R (R Z3225 u125 125) u128 128),(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1113 82),(R (R Z2086 u33 33) u45 45),Z3684,(R u82 Z1113 82)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1363 u31 31) u59 59),(R (R Z2484 u111 111) u128 128),(R (R Z3930 u45 45) u109 109)⟩,⟨Z547,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2875,Z547⟩,⟨Z948,Z1971,Z3335,Z948⟩,⟨Z1158,(R u98 Z2158 98),Z3763,Z1158⟩⟩⟩,⟨⟨⟨Z88,Z1211,(R u60 Z2233 60),Z3830⟩,⟨Z392,Z1428,(R u60 Z2655 60),Z4039⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1795 u97 97),Z2965,(R (R Z670 u79 79) u109 109)⟩,⟨Z1023,Z2026,Z3524,Z1023⟩⟩,⟨⟨Z175,(R u57 Z1251 57),Z2341,Z3875⟩,⟨(R u65 Z440 65),(R (R Z1497 u95 95) u125 125),Z2736,(R (R Z4104 u45 45) u109 109)⟩,⟨Z777,(R u98 Z1839 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z777⟩,⟨(R Z1070 u81 81),Z2052,Z3614,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1319 82),(R u63 Z2390 63),Z3907⟩,⟨(R u15 Z517 15),Z1532,Z2781,(R (R Z4132 u45 45) u109 109)⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),(R Z3229 u128 128),(R u82 Z910 82)⟩,⟨(R u82 Z1120 82),Z2117,Z3696,(R u82 Z1120 82)⟩⟩,⟨⟨(R u15 Z314 15),(R u123 Z1371 123),(R u57 Z2499 57),Z3936⟩,⟨Z613,(R u34 Z1723 34),(R (R Z2883 u55 55) u64 64),Z613⟩,⟨Z961,(R Z1984 u55 55),Z3385,Z961⟩,⟨(R (R Z1177 u95 95) u119 119),Z2170,Z3787,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1218,(R u60 Z2242 60),Z3837⟩,⟨Z402,Z1455,(R Z2670 u50 50),Z4045⟩,⟨Z713,(R u34 Z1801 34),Z3010,Z713⟩,⟨Z1039,Z2033,Z3553,Z1039⟩⟩,⟨⟨(R Z190 u66 66),Z1264,Z2345,Z3881⟩,⟨(R u65 Z450 65),(R u32 Z1501 32),(R (R Z2752 u119 119) u125 125),Z4110⟩,⟨(R u15 Z786 15),Z1855,Z3177,(R u15 Z786 15)⟩,⟨(R u18 Z1081 18),Z2056,Z3619,(R u18 Z1081 18)⟩⟩,⟨⟨Z275,(R u82 Z1328 82),(R u63 (R u15 Z2402 15) 63),Z3913⟩,⟨(R u15 Z525 15),Z1536,Z2793,Z4140⟩,⟨Z924,(R u98 Z1937 98),Z3319,Z924⟩,⟨Z1132,(R u34 Z2128 34),Z3722,Z1132⟩⟩,⟨⟨Z323,Z1394,Z2598,Z3949⟩,⟨Z618,(R u98 Z1739 98),Z2901,Z618⟩,⟨(R u18 Z971 18),(R (R Z2005 u111 111) u119 119),Z3465,(R u18 Z971 18)⟩,⟨Z1182,(R Z2193 u59 59),Z3800,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1230 u96 96),Z2254,Z3860⟩,⟨Z406,(R (R Z1473 u31 31) u61 61),(R (R Z2695 u114 114) u124 124),Z4054⟩,⟨Z721,(R u34 Z1813 34),(R u127 (R u123 Z3061 123) 127),Z721⟩,⟨Z1051,Z2041,Z3572,Z1051⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1286 u81 81) u121 121),Z2368,Z3885⟩,⟨Z488,Z1509,Z2757,Z4118⟩,⟨Z814,Z1881,(R (R Z3200 u61 61) u64 64),Z814⟩,⟨(R u82 Z1103 82),Z2064,Z3637,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1337,(R Z2460 u64 64),Z3923⟩,⟨Z536,(R u32 Z1617 32),(R Z2804 u114 114),Z4158⟩,⟨Z936,(R u98 Z1948 98),Z3327,Z936⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3756,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z333,(R u60 (R u32 Z1401 32) 60),(R (R Z2620 u55 55) u59 59),Z3955⟩,⟨(R u15 Z630 15),Z1765,(R (R Z2910 u119 119) u128 128),(R u15 Z630 15)⟩,⟨(R u82 Z997 82),(R (R Z2010 u111 111) u119 119),Z3491,(R u82 Z997 82)⟩,⟨(R u32 Z1191 32),(R u123 Z2210 123),Z3810,(R u32 Z1191 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1200 32),Z2228,Z3827⟩,⟨(R Z348 u79 79),(R u60 (R u32 Z1412 32) 60),(R Z2643 u119 119),Z4030⟩,⟨(R (R Z666 u79 79) u109 109),Z1790,(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1010 82),Z2020,Z3500,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1239 57),(R Z2270 u124 124),Z3868⟩,⟨(R u1 Z424 1),(R Z1494 u95 95),(R (R Z2722 u55 55) u61 61),Z4061⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1836 98),(R u60 Z3086 60),(R (R u15 Z748 15) u31 31)⟩,⟨Z1064,Z2046,Z3596,Z1064⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1303 18),Z2375,Z3901⟩,⟨(R Z510 u66 66),(R u32 Z1515 32),(R Z2776 u50 50),(R (R Z4127 u45 45) u109 109)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1910 34),(R (R Z3226 u125 125) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1114 82),Z2094,Z3686,(R u82 Z1114 82)⟩⟩,⟨⟨Z307,(R (R Z1364 u31 31) u59 59),(R (R Z2485 u111 111) u128 128),Z3931⟩,⟨Z558,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2878,Z558⟩,⟨Z949,(R Z1979 u55 55),Z3337,Z949⟩,⟨Z1161,(R u98 Z2160 98),Z3764,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1212,(R u60 Z2235 60),Z3832⟩,⟨Z396,(R (R Z1442 u96 96) u124 124),(R u60 Z2656 60),(R (R Z4040 u45 45) u109 109)⟩,⟨Z671,(R Z1796 u97 97),(R u60 (R u57 Z2966 57) 60),Z671⟩,⟨Z1027,Z2028,Z3540,Z1027⟩⟩,⟨⟨Z176,(R u57 Z1254 57),Z2342,Z3876⟩,⟨(R u65 Z443 65),(R Z1498 u125 125),(R (R Z2747 u119 119) u125 125),Z4105⟩,⟨(R u32 (R u15 Z780 15) 32),(R u98 Z1840 98),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u32 (R u15 Z780 15) 32)⟩,⟨(R Z1072 u81 81),Z2053,Z3615,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1322 82),(R u63 (R u15 Z2392 15) 63),(R (R Z3908 u45 45) u109 109)⟩,⟨(R u15 Z518 15),Z1533,Z2782,Z4135⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1922 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1121 82),(R u34 Z2119 34),Z3704,(R u82 Z1121 82)⟩⟩,⟨⟨(R u15 Z315 15),(R u123 Z1376 123),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3939⟩,⟨Z614,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2884 u55 55) u64 64),Z614⟩,⟨Z962,Z1985,Z3424,Z962⟩,⟨(R (R Z1179 u95 95) u119 119),Z2174,Z3789,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1224,Z2245,Z3854⟩,⟨Z403,(R (R Z1469 u31 31) u61 61),Z2680,Z4046⟩,⟨Z715,(R u34 Z1802 34),(R (R (R Z3012 u114 114) u121 121) u124 124),Z715⟩,⟨(R Z1044 u17 17),Z2034,Z3559,(R Z1044 u17 17)⟩⟩,⟨⟨(R Z191 u66 66),Z1267,Z2349,Z3882⟩,⟨(R u65 Z452 65),(R u32 Z1502 32),Z2753,Z4113⟩,⟨(R u32 (R u15 Z787 15) 32),Z1868,Z3195,(R u32 (R u15 Z787 15) 32)⟩,⟨(R u18 Z1087 18),Z2057,Z3620,(R u18 Z1087 18)⟩⟩,⟨⟨Z277,(R u82 Z1329 82),Z2435,Z3914⟩,⟨(R u15 Z529 15),Z1545,Z2794,Z4153⟩,⟨Z926,(R u98 Z1938 98),Z3321,Z926⟩,⟨Z1135,(R u34 Z2131 34),Z3729,Z1135⟩⟩,⟨⟨Z329,(R u32 Z1395 32),(R (R Z2615 u55 55) u59 59),Z3950⟩,⟨(R u15 Z619 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2906 u119 119) u128 128),(R u15 Z619 15)⟩,⟨(R u18 Z972 18),(R Z2006 u111 111),Z3467,(R u18 Z972 18)⟩,⟨(R u32 Z1184 32),(R Z2195 u59 59),Z3801,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1232 u96 96),Z2256,Z3861⟩,⟨(R u1 Z417 1),Z1478,(R (R Z2697 u114 114) u124 124),(R (R Z4055 u45 45) u109 109)⟩,⟨Z722,(R u98 Z1826 98),(R u127 (R u123 Z3062 123) 127),Z722⟩,⟨Z1053,Z2042,Z3575,Z1053⟩⟩,⟨⟨(R u1 Z211 1),Z1288,Z2369,Z3886⟩,⟨Z489,Z1510,Z2761,Z4119⟩,⟨Z816,Z1894,Z3220,Z816⟩,⟨(R u82 Z1107 82),(R u57 Z2067 57),Z3639,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1341,Z2472,Z3924⟩,⟨Z541,(R u32 Z1618 32),(R Z2805 u114 114),Z4161⟩,⟨Z937,(R u98 Z1950 98),Z3328,Z937⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3758,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z336,(R u60 Z1404 60),(R u123 Z2629 123),Z3956⟩,⟨(R u15 Z632 15),Z1777,(R Z2911 u128 128),(R u15 Z632 15)⟩,⟨(R u82 Z998 82),Z2011,Z3493,(R u82 Z998 82)⟩,⟨Z1192,(R u123 Z2216 123),Z3813,Z1192⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
