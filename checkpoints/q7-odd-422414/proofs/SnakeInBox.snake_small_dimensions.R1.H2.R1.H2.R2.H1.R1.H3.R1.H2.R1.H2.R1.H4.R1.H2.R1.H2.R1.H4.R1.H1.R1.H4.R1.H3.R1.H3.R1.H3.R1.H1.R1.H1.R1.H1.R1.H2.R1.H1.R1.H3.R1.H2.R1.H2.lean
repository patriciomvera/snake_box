import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2521673 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342614) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1450129) (lf 66526426882073) (lf 3326211)) (node (lf 13892706443) (lf 11584834533905444192282) (lf 106390194929471083827036192) (lf 3440975)) (node (lf 101715094462613) (lf 7047094345) (lf 138004616011979) (lf 3252619)) (node (lf 88858040197222780681601030) (lf 62128917192781) (lf 16645005524) (lf 136349911810076))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 12215279762) (lf 1117012018828214424) (lf 3490073)) (node (lf 114910844559497) (lf 1548475) (lf 958565) (lf 3490139)) (node (lf 3959644179) (lf 7181295691) (lf 13429788191944845590604) (lf 3359103)) (node (lf 32438747488267) (lf 132506252353741) (lf 136905775325369) (lf 11677646894))) (node (node (lf 5033287691) (lf 101717107957911) (lf 6241820701) (lf 3162419)) (node (lf 15944596496403) (lf 1540272) (lf 1044962122311188646) (lf 3506535)) (node (lf 121506572230805) (lf 7315628109) (lf 13577380161132188991568) (lf 123154966773776)) (node (lf 1548465) (lf 5839151123) (lf 68727329235005) (lf 131953610063926))) (node (node (lf 10537279629) (lf 66524279119897) (lf 1135030266232471708) (lf 3309887)) (node (lf 10256632912558071889926) (lf 56630151012359) (lf 136905372803303) (lf 3375473)) (node (lf 53328528777241) (lf 114912858300559) (lf 203417436569682) (lf 128653061865496)) (node (lf 97318524510351) (lf 9003002018649834406036) (lf 1056863) (lf 15435874371)))) (node (node (node (node (lf 9799024774) (lf 15033213024) (lf 9799024774) (lf 9799024774)) (lf 32439284441139) (lf 103972048106303450790821912) (lf 3482023)) (node (lf 113811198697607) (lf 138001260109979) (lf 15101296856) (lf 3359063)) (node (lf 119309428007061) (lf 15638012103) (lf 138004481532075) (lf 3449251)) (node (lf 127005338427527) (lf 53331750363153) (lf 16577781943) (lf 12482723875))) (node (node (node (lf 13356032135) (lf 138554169589866) (lf 13356032135) (lf 13356032135)) (lf 4094107701) (lf 6376022043) (lf 3260709)) (node (lf 936845489248239752) (lf 139100906021021) (lf 57731273252903) (lf 3408225)) (node (lf 12550643867) (lf 99740291179273090748661770) (lf 16175177963) (lf 3473791)) (node (lf 10994520702000933650442) (lf 123709085524113) (lf 136904835801273) (lf 128654538260526))) (node (node (lf 9597722763) (lf 135802102669463) (lf 68725987057749) (lf 3424567)) (node (lf 117108525703317) (lf 680003) (lf 1908841) (lf 3309929)) (node (lf 846763051944411276) (lf 14832771277) (lf 13577380161131920359472) (lf 131951059927056)) (node (lf 1941693) (lf 1744981) (lf 14020102025498824769596) (lf 113262180548666))) (node (node (lf 25839664226311) (lf 16711622839) (lf 6510338135) (lf 3195205)) (node (lf 12282175639) (lf 98531217821732469624815622) (lf 131957033582792) (lf 3482023)) (node (lf 352291) (lf 936862535504150670) (lf 2007157) (lf 10469269532)) (node (lf 96768768688270) (lf 12617996333166656897046) (lf 2056439) (lf 16912449603)))) (node (node (node (node (lf 4764852231) (lf 136354475212896) (lf 4764852231) (lf 4764852231)) (lf 32439284424723) (lf 136903762026649) (lf 3522823)) (node (lf 44532435656719) (lf 1126003273486385306) (lf 1859683) (lf 3490135)) (node (lf 972878684850667656) (lf 15638143177) (lf 1126029664986939562) (lf 3219847)) (node (lf 126456052375686) (lf 132505178595533) (lf 13872528070710125199448) (lf 15704342563))) (node (node (lf 40133852274697) (lf 34638441930803) (lf 1558297154291318810) (lf 3309863)) (node (lf 5570224147) (lf 16980091037) (lf 1612345298024710182) (lf 3514795)) (node (lf 837755303000948874) (lf 113263389532298) (lf 139104396091597) (lf 85771570872336)) (node (lf 15772115115) (lf 8855446076609906966672) (lf 1121530463204868280) (lf 102266795671606))) (node (node (lf 13624270987) (lf 1107986675685179542) (lf 139103322218709) (lf 3277113)) (node (lf 1237015) (lf 1745097) (lf 66527500755017) (lf 3457387)) (node (lf 990895282651824268) (lf 1695823) (lf 132506789224625) (lf 10200834072)) (node (lf 25841409253391) (lf 6241853525) (lf 139105067049149) (lf 126456320278586))) (node (node (lf 9961593089371192508422) (lf 1531963) (lf 6376054863) (lf 3342661)) (node (lf 1253401) (lf 113263121064070) (lf 59930565173323) (lf 3391859)) (node (lf 1368103) (lf 1712209) (lf 8389566549) (lf 10469531676)) (node (lf 26941189333009) (lf 53332287348821) (lf 8658067553) (lf 126457662455886)))) (node (node (node (node (lf 79187223900077411688054791) (lf 16643981413) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 92484965266054652776169490) (lf 136903761928345) (lf 3522833)) (node (lf 82209907429036952849072136) (lf 68723570860085) (lf 1917155) (lf 3359067)) (node (lf 1946378259) (lf 1663051) (lf 62129722712141) (lf 3441021)) (node (lf 3825606697) (lf 114912858284177) (lf 13872528070709319761976) (lf 100067235512366))) (node (node (lf 109961364447366) (lf 11437260579666835947558) (lf 6510321741) (lf 3440943)) (node (lf 10403094675) (lf 1432179320012849198) (lf 135805190037671) (lf 3342691)) (node (lf 51131384602653) (lf 6241755211) (lf 1974385) (lf 102264245534736)) (node (lf 129205167022219) (lf 5839167571) (lf 138555311341754) (lf 123157516910646))) (node (node (lf 15944059559947) (lf 66524279136309) (lf 139103322218653) (lf 3473723)) (node (lf 47830433718279) (lf 47834058006599) (lf 62129453998121) (lf 3244397)) (node (lf 1261710) (lf 12322848423588720623686) (lf 132506722107568) (lf 113259898847256)) (node (lf 11142112670088899674126) (lf 14564368533) (lf 1139548161054703804) (lf 138550948364346))) (node (node (lf 11745239183) (lf 32439015923739) (lf 53332555735073) (lf 3342663)) (node (lf 31337759301641) (lf 5973286983) (lf 1630362445917470762) (lf 3539315)) (node (lf 30239724199943) (lf 53331750412361) (lf 112434676557187076642734132) (lf 10469810204)) (node (lf 11879702673) (lf 66526963769431) (lf 3162371) (lf 138552290541646))))) (node (node (node (node (node (lf 1138823) (lf 16107044950) (lf 1138823) (lf 1138823)) (lf 1974449) (lf 66526963769429) (lf 3350935)) (node (lf 113811198697611) (lf 103916399648923) (lf 106390194929469984315408416) (lf 3457359)) (node (lf 119307280507029) (lf 7047159881) (lf 138004481728715) (lf 3375481)) (node (lf 88859811120682653817520134) (lf 53331750395921) (lf 16913440980) (lf 138548935098396))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 12483715218) (lf 1117015867454455960) (lf 3522841)) (node (lf 792713258540826760) (lf 12685107357) (lf 1892455) (lf 3539291)) (node (lf 3959644171) (lf 5302214667) (lf 13429788193594314358860) (lf 3383707)) (node (lf 58827831894059) (lf 123709085556881) (lf 136905641238745) (lf 123156980039726))) (node (node (lf 2885902347) (lf 135802102669491) (lf 8389369933) (lf 3309875)) (node (lf 29139004497941) (lf 1507504) (lf 9076843046387410583718) (lf 3539303)) (node (lf 121506572230797) (lf 14027432139) (lf 13577380161132188991536) (lf 9664503824)) (node (lf 1450125) (lf 5839151123) (lf 68726792364093) (lf 136351656640566))) (node (node (lf 1171471) (lf 66524279021593) (lf 1135030266232406172) (lf 3350935)) (node (lf 10256777027746147745798) (lf 56630687883271) (lf 132506789404873) (lf 3408241)) (node (lf 53328528777233) (lf 114912858267791) (lf 203417436569650) (lf 131951596797976)) (node (lf 97318524477583) (lf 48934106488855) (lf 1056831) (lf 15704342595)))) (node (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 3691421747) (lf 103972048137830297449857048) (lf 3514795)) (node (lf 13892968591) (lf 846779546229620890) (lf 15101296848) (lf 3408215)) (node (lf 828746454143238280) (lf 14564335817) (lf 1126029664987136202) (lf 3473785)) (node (lf 127005875298439) (lf 62127843385361) (lf 136356019617974) (lf 704547))) (node (node (node (lf 7305658333200028598407) (lf 136355548954736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7852204085) (lf 5570650139) (lf 3309861)) (node (lf 1204243) (lf 1548445) (lf 1612345848116297798) (lf 3440993)) (node (lf 102814874558611) (lf 129206509478091) (lf 139104127639757) (lf 3506559)) (node (lf 12550791339) (lf 132506252353681) (lf 1121531563521933528) (lf 131953073193006))) (node (node (lf 10403029131) (lf 135801968320663) (lf 68725987057741) (lf 3473719)) (node (lf 85772108734610) (lf 811075) (lf 66528037642343) (lf 3342697)) (node (lf 990878240020267148) (lf 15906513101) (lf 132507057856721) (lf 136349106503696)) (node (lf 1433647) (lf 5973385299) (lf 14020102025498287898684) (lf 12482953274))) (node (node (lf 43433863553039) (lf 136901614297241) (lf 6510338127) (lf 3227973)) (node (lf 12282159251) (lf 127007486189767) (lf 136355080093896) (lf 3506545)) (node (lf 417827) (lf 114363102478478) (lf 8389599349) (lf 95667980976156)) (node (lf 96768768655502) (lf 12617996333166656798742) (lf 2048246) (lf 13825130574)))) (node (node (node (node (lf 2617434119) (lf 138553498501216) (lf 2617434119) (lf 2617434119)) (lf 3959873587) (lf 136904298930377) (lf 3326223)) (node (lf 44533509529617) (lf 1126002723126591642) (lf 7181492323) (lf 3539287)) (node (lf 972878684850651272) (lf 14564270217) (lf 1126029114627145898) (lf 3375485)) (node (lf 3288670247) (lf 114912858316945) (lf 13872528070710125199416) (lf 16107044899))) (node (node (lf 84122371432583) (lf 31339772796951) (lf 1558297153620230170) (lf 3244331)) (node (lf 3422773267) (lf 4228341815) (lf 135805324288227) (lf 3539297)) (node (lf 1286173) (lf 128656552321162) (lf 16980517101) (lf 9663963152)) (node (lf 102816082649227) (lf 8855446076609906933904) (lf 16980599019) (lf 12214362166))) (node (node (lf 11476885643) (lf 1107986125593821334) (lf 123709890928797) (lf 3359035)) (node (lf 30238247673875) (lf 1745101) (lf 66527500754985) (lf 3506539)) (node (lf 10335993998) (lf 44535523139655) (lf 132506990739664) (lf 95667712540696)) (node (lf 34637770711055) (lf 7852466261) (lf 139104664395965) (lf 128655343566906))) (node (node (lf 9731956875) (lf 34638710399027) (lf 1843297) (lf 3162439)) (node (lf 48929945346069) (lf 126457260597382) (lf 59930564976683) (lf 3424627)) (node (lf 30239724216359) (lf 53331750412365) (lf 8389566517) (lf 113260167282716)) (node (lf 62125695688745) (lf 66526426882133) (lf 8658034801) (lf 128656685744206)))) (node (node (node (node (lf 9597689991) (lf 16912449637) (lf 9597689991) (lf 9597689991)) (lf 102816619585683) (lf 1117015867454554312) (lf 3162391)) (node (lf 97316511015049) (lf 68723570860061) (lf 827491) (lf 3391835)) (node (lf 32437539397643) (lf 5302231115) (lf 68726792478797) (lf 3473789)) (node (lf 7046832169) (lf 132506252353743) (lf 136905775554777) (lf 102266258800686))) (node (node (lf 1138699) (lf 11437260579666835947542) (lf 8389402717) (lf 3457327)) (node (lf 10403111059) (lf 12685090993) (lf 135805189808295) (lf 3359079)) (node (lf 51131384569869) (lf 7315497035) (lf 62129722695761) (lf 9664225296)) (node (lf 1450155) (lf 696403) (lf 2072701) (lf 12214640694))) (node (node (lf 42333143965709) (lf 31339772715033) (lf 139103053717661) (lf 3506491)) (node (lf 47832447000599) (lf 56630687899719) (lf 108807456308923179341512744) (lf 3309933)) (node (lf 1228942) (lf 12322848423588720623630) (lf 1085497268139327664) (lf 10201251864)) (node (lf 11142112670088899641358) (lf 16443482325) (lf 1139548161054572732) (lf 13825065027))) (node (node (lf 13892722831) (lf 11584834534455804051498) (lf 106390194929471084095537232) (lf 3162443)) (node (lf 48932092846089) (lf 7047028807) (lf 1630362445917274154) (lf 3277173)) (node (lf 56628540203047) (lf 62128917192783) (lf 139104933028053) (lf 126454307012636)) (node (lf 16174686383) (lf 53332287348761) (lf 3187075) (lf 15033172054))))) (node (node (node (node (node (lf 1204359) (lf 16643981398) (lf 1204359) (lf 1204359)) (lf 16174686353) (lf 66526963769417) (lf 3416479)) (node (lf 11745222791) (lf 103916399583387) (lf 123709890961617) (lf 3490127)) (node (lf 101715094462601) (lf 14027399367) (lf 138004481728683) (lf 3408249)) (node (lf 100617059360903) (lf 62127843418129) (lf 16712130791) (lf 11677319203))) (node (node (node (lf 11208417415) (lf 131957099724906) (lf 11208417415) (lf 11208417415)) (lf 4094074931) (lf 6376104019) (lf 3522845)) (node (lf 936828446616682632) (lf 16980091067) (lf 57731273482311) (lf 3318163)) (node (lf 10537361555) (lf 58829174300683) (lf 139104396091627) (lf 3408255)) (node (lf 58827026554891) (lf 132505178579089) (lf 136905641238713) (lf 11677769774))) (node (node (lf 5033385995) (lf 101717107859607) (lf 6241755165) (lf 3359031)) (node (lf 46731190542357) (lf 581699) (lf 1108013067185733798) (lf 3211625)) (node (lf 121508719730843) (lf 14832738507) (lf 13577312604388730732592) (lf 126453501706256)) (node (lf 1941681) (lf 679955) (lf 14020102025498824900700) (lf 138550679928886))) (node (node (lf 25839664226315) (lf 11511308765289616048152) (lf 1135028616360984732) (lf 3547567)) (node (lf 10268893331) (lf 98530627489893313900199942) (lf 136904835915977) (lf 3441009)) (node (lf 53328528744465) (lf 113813078204559) (lf 203417436438578) (lf 136349643374616)) (node (lf 792729753094504590) (lf 47834326425623) (lf 778303) (lf 16107044931)))) (node (node (node (node (lf 1543626759) (lf 128657893703776) (lf 1543626759) (lf 1543626759)) (lf 3959857203) (lf 136904298930389) (lf 3547567)) (node (lf 7600842263877932630150) (lf 1126003273486450858) (lf 15101264080) (lf 3424599)) (node (lf 972861642219094152) (lf 15638077641) (lf 1126029664987136170) (lf 3506553)) (node (lf 100067236438150) (lf 62128917192721) (lf 2039929) (lf 15033172003))) (node (node (node (lf 13745036271623) (lf 138554572243056) (lf 13745036271623) (lf 13745036271623)) (lf 7852236853) (lf 1558297154291384394) (lf 3326245)) (node (lf 1812127763) (lf 2072765) (lf 1612345848116297766) (lf 3473761)) (node (lf 12550627475) (lf 113813212455051) (lf 16980484331) (lf 3539327)) (node (lf 11745452171) (lf 8265082710607389065360) (lf 1121531563521802424) (lf 136351119769646))) (node (node (lf 10403045515) (lf 1107986675685277862) (lf 68725987057693) (lf 3506487)) (node (lf 116558434312338) (lf 11953940565911115726914) (lf 62129454243913) (lf 3359083)) (node (lf 990895282651873428) (lf 14027432077) (lf 132507057856689) (lf 138548129792016)) (node (lf 26941189349415) (lf 7852433491) (lf 139105067245789) (lf 123157785346106))) (node (node (lf 43433863536651) (lf 16711622809) (lf 778327) (lf 3260741)) (node (lf 12282159239) (lf 113812943986823) (lf 136355549880520) (lf 3539313)) (node (lf 811043) (lf 114363102445710) (lf 8121131093) (lf 100066027552796)) (node (lf 96218677297294) (lf 12617996332616565440534) (lf 8658067577) (lf 123159127523406)))) (node (node (node (node (lf 4764917767) (lf 15704342629) (lf 4764917767) (lf 4764917767)) (lf 3691405331) (lf 123709622395033) (lf 3375377)) (node (lf 82209907356971112272592904) (lf 1548349) (lf 106993846205060452603936802) (lf 3178841)) (node (lf 1269787) (lf 15638012041) (lf 1941613) (lf 3391869)) (node (lf 3825541159) (lf 123709085573321) (lf 13872528070710125068344) (lf 16643981347))) (node (node (lf 110511187435657) (lf 31339772698647) (lf 1810525) (lf 3359023)) (node (lf 5570256915) (lf 4228341807) (lf 128108608643239) (lf 3162467)) (node (lf 33537319477275) (lf 1679437) (lf 16175177933) (lf 95667175669776)) (node (lf 129205167055019) (lf 8855446076609772716176) (lf 16980598971) (lf 113261912113206))) (node (node (lf 13624369291) (lf 1515577) (lf 139103322218701) (lf 3391803)) (node (lf 47830433718291) (lf 14228750536) (lf 66528037642313) (lf 3539307)) (node (lf 10335993998) (lf 44535523139599) (lf 132506990739632) (lf 100065759117336)) (node (lf 91276186993368266130636814) (lf 14832836821) (lf 139104127525053) (lf 131953878499386))) (node (node (lf 9731956871) (lf 33539064487963) (lf 53332555800657) (lf 3211591)) (node (lf 31338296188951) (lf 1646665) (lf 58830516477995) (lf 3473779)) (node (lf 56628003282983) (lf 62127843434573) (lf 68727597867093) (lf 10469687324)) (node (lf 62125695688721) (lf 48934106603545) (lf 8658034785) (lf 131955220676686)))) (node (node (node (node (lf 10134560903) (lf 128658296356966) (lf 10134560903) (lf 10134560903)) (lf 102266796662930) (lf 1008925627771322520) (lf 3277079)) (node (lf 114908697059465) (lf 68723570810909) (lf 860261) (lf 3440987)) (node (lf 1946378251) (lf 58829174317131) (lf 68727060930637) (lf 3506557)) (node (lf 7046897705) (lf 123709085573265) (lf 136905775554745) (lf 11677491246))) (node (node (lf 1812062219) (lf 11437260579666835849238) (lf 6510321693) (lf 3506479)) (node (lf 12013723795) (lf 12617973936) (lf 1108013067185963206) (lf 3424615)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 62129722695729) (lf 113259361976336)) (node (lf 1548459) (lf 5704933395) (lf 68727329366109) (lf 126456051843126))) (node (node (lf 86321394720907) (lf 66524279136297) (lf 139103053652125) (lf 3522875)) (node (lf 47832446984211) (lf 56630687948871) (lf 108807751456828358694338600) (lf 3342701)) (node (lf 10335993998) (lf 12322848423588720590862) (lf 7852548179) (lf 123155503644696)) (node (lf 11142112669538808283150) (lf 14832803989) (lf 1139548160517701820) (lf 704579))) (node (node (lf 113811198713999) (lf 11584834534455804051482) (lf 106390194929471084095537184) (lf 3359055)) (node (lf 84628054252200188107210772) (lf 4899528713) (lf 1630361895557480490) (lf 3309941)) (node (lf 56628003266567) (lf 53331750412305) (lf 138555110105300) (lf 128653330300956)) (node (lf 11879702673) (lf 66526426882121) (lf 3260675) (lf 827478))))) (node (node (node (node (node (lf 1204363) (lf 16912449622) (lf 1204363) (lf 1204363)) (lf 1466419) (lf 66526963769369) (lf 3449251)) (node (lf 13892706439) (lf 138001394393259) (lf 123709823844560) (lf 3539279)) (node (lf 119309428007063) (lf 14564270279) (lf 129207851638955) (lf 3424633)) (node (lf 127005875364007) (lf 62128917192777) (lf 16712130743) (lf 12214255651))) (node (node (node (lf 13355901063) (lf 136355146301546) (lf 13355901063) (lf 13355901063)) (lf 7852171315) (lf 6241804363) (lf 3178789)) (node (lf 936845489248256140) (lf 16980091067) (lf 57731273482279) (lf 3375457)) (node (lf 10537361547) (lf 7181262859) (lf 132507057873101) (lf 3441023)) (node (lf 58827831861259) (lf 132506252353737) (lf 136905641107641) (lf 126455514972206))) (node (node (lf 5033517067) (lf 135802102669479) (lf 8389369885) (lf 3408183)) (node (lf 86321931657363) (lf 614467) (lf 1108012517094375590) (lf 3228009)) (node (lf 121508719730837) (lf 15906480331) (lf 13577380161132188794928) (lf 128652524994576)) (node (lf 1548429) (lf 1728658) (lf 14020102025498824900668) (lf 12482797626))) (node (node (lf 43431850270731) (lf 12416639129) (lf 794719) (lf 3178821)) (node (lf 10268893319) (lf 98531217785703672605851654) (lf 136905372803273) (lf 3457393)) (node (lf 319523) (lf 114363102478534) (lf 203416228479026) (lf 138548666662936)) (node (lf 96768768688294) (lf 12617996333166656897094) (lf 210015311609918) (lf 16643981379)))) (node (node (node (node (lf 2617368583) (lf 131956428636256) (lf 2617368583) (lf 2617368583)) (lf 3557187603) (lf 123709622493337) (lf 3383707)) (node (lf 1187857) (lf 1126003273486450842) (lf 123709823844560) (lf 3473751)) (node (lf 972878684850667668) (lf 14027399305) (lf 1062978719843958954) (lf 3187075)) (node (lf 126455515504774) (lf 123709085573325) (lf 66528306077753) (lf 15435874339))) (node (node (node (lf 22541666230281) (lf 138555109113976) (lf 22541666230281) (lf 22541666230281)) (lf 1499191) (lf 1558297154291384346) (lf 3162407)) (node (lf 3422740499) (lf 16980091037) (lf 1612345848116068390) (lf 3490145)) (node (lf 12550627467) (lf 129206509461643) (lf 15906726093) (lf 83572547584016)) (node (lf 15772016811) (lf 8855378520966094717072) (lf 1121531562716496056) (lf 138550143057966))) (node (node (lf 11476787339) (lf 1107986675685277846) (lf 68725718556701) (lf 3522871)) (node (lf 116558702747794) (lf 1679561) (lf 62129454243881) (lf 3391851)) (node (lf 990895282651873420) (lf 15906611405) (lf 132507057660081) (lf 85772107743256)) (node (lf 34637770743847) (lf 5704933397) (lf 139105067180253) (lf 12483076154))) (node (node (lf 43433863536647) (lf 136351858475160) (lf 778319) (lf 3293509)) (node (lf 819738705199775878) (lf 127007486173319) (lf 1925227) (lf 3359091)) (node (lf 1315106070263562274) (lf 113813011087502) (lf 8121131061) (lf 102265050841116)) (node (lf 1450033) (lf 1777753) (lf 8658067569) (lf 13825253454)))) (node (node (node (node (lf 4765048839) (lf 16107044965) (lf 4765048839) (lf 4765048839)) (lf 3959840787) (lf 136904298930329) (lf 3490065)) (node (lf 82209907429036952849072140) (lf 33539064504349) (lf 1884387) (lf 3211609)) (node (lf 32437539397651) (lf 8560262142083443769480) (lf 68727060930667) (lf 3416479)) (node (lf 7046766631) (lf 132505178595529) (lf 13872496542763149099064) (lf 16912449571))) (node (node (lf 109960827576454) (lf 30239992635415) (lf 6510321749) (lf 3408175)) (node (lf 10134659219) (lf 4228309039) (lf 128108608413863) (lf 3309923)) (node (lf 33537051025421) (lf 5436448843) (lf 16980484301) (lf 100065222246416)) (node (lf 129204361715851) (lf 5839167571) (lf 16846250171) (lf 12214517814))) (node (node (lf 13624500363) (lf 31339772813337) (lf 123709890863261) (lf 3440955)) (node (lf 30238247673863) (lf 1630279) (lf 66528037642281) (lf 3178861)) (node (lf 1261718) (lf 44535523106831) (lf 132506990543024) (lf 102264782405656)) (node (lf 11142112670088899674150) (lf 16443449557) (lf 1139548161054703836) (lf 136351925076026))) (node (node (lf 113809185431687) (lf 33539064422427) (lf 53332555800609) (lf 3293511)) (node (lf 48930482233367) (lf 5436416071) (lf 1630362445917470794) (lf 3506547)) (node (lf 56628540153895) (lf 44535523155985) (lf 68727597867061) (lf 123155772080156)) (node (lf 1450159) (lf 53332287348809) (lf 8657969249) (lf 136353267253326)))) (node (node (node (node (lf 10134610055) (lf 131956831289446) (lf 10134610055) (lf 10134610055)) (lf 12483739827) (lf 1117015867454554264) (lf 3375385)) (node (lf 114910844559503) (lf 1423205656064065564) (lf 893029) (lf 3473755)) (node (lf 3959660571) (lf 7181279307) (lf 13429734148749317144652) (lf 3539325)) (node (lf 1400875) (lf 132505178595473) (lf 136905775456473) (lf 113261375242286))) (node (node (lf 2885804043) (lf 11437260579116744491030) (lf 8389369941) (lf 3522863)) (node (lf 12013756563) (lf 1540280) (lf 1108013067185963174) (lf 3457383)) (node (lf 103914386186389) (lf 7315529805) (lf 70926084186161) (lf 9664380944)) (node (lf 1941675) (lf 712787) (lf 68727329366077) (lf 128655075131446))) (node (node (lf 9731940491) (lf 66524279136281) (lf 1008927826794610844) (lf 3277117)) (node (lf 47832446984199) (lf 47834057990151) (lf 108807751488355205353373736) (lf 3285391)) (node (lf 18143888220177) (lf 12322848423038629232654) (lf 7852417075) (lf 126454038577176)) (node (lf 97318524510375) (lf 16443416725) (lf 1139544861982818492) (lf 15033172035))) (node (node (lf 11745222795) (lf 11584834534455803985946) (lf 106390194929471084095471648) (lf 3408207)) (node (lf 84628054252200188107210760) (lf 5973352521) (lf 138004616012003) (lf 3342709)) (node (lf 56628540137479) (lf 62127843434513) (lf 16913465589) (lf 131951865233436)) (node (lf 16174686383) (lf 48934106505241) (lf 3293443) (lf 15435874390))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c63a081f50f45 0xd62290c49f0a41 0xb52419c37b08d6 0xc141b548358616) (w 0x1c8c35d483786de 0x20e638486388d77 0x20ee40584cb1021 0x1c1a41ec115051d)) (q (w 0x1c24372483f8e12 0x210e2a488418e0e 0x1aaa31ac7230c69 0x211e38388458e12) (w 0x212e2ca88498902 0x179a426c4cb0b21 0x1652307c60f0e42 0x1a9a427c6070e0e))) (q (q (w 0x1c8c39048518e46 0x21562f386a710a7 0x1aec38148578902 0x194e391865290b3) (w 0x216e40f838d0e89 0x12c435fc6090d7d 0x214e429870290bb 0x1c8c370485f8bce)) (q (w 0x1524431c72110c3 0x1ac430b48658bce 0x219e0da81ec8c2f 0x1dfa434c17b03ad) (w 0x1cac2f3486b887a 0x21be068824e90db 0x1fea438c0e702b5 0x762439c46708da)))) (q (q (q (w 0x1c3c32048758346 0xc2425b84ea8c83 0x7cc26b854290ef 0x1664420854283e7) (w 0x21e62f685170996 0x154a41ec2951079 0x1494285487b8a4a 0x21fe20a848c90fb)) (q (w 0x1aa2440c1ff0585 0x1232441c7150e2e 0x22c0ac48858736 0x1e6404587b4910f) (w 0x222e03f80089113 0x1ac4357488d8f32 0x1a0e3748682911f 0x1a12448c3a70919))) (q (q (w 0x18f631e86858d62 0x1a62449c6070c91 0x225635386998e46 0x195244bc60b0cb5) (w 0x225c35048998e2e 0x226e34c8712912f 0x2244ec46d100d 0x2286092889f824e)) (q (w 0xafc451c1c10585 0xb343018670914b 0xe5416a48a78c5a 0x1234454c45508a2) (w 0x1c9c2f348ab8912 0x22b61c7848a8e4f 0x105420782d508aa 0x114416a48af9156))))) (q (q (q (q (w 0x71416048b188aa 0xab445ac5dd1167 0x22e60c381e6916f 0x22ee23788af0fd5) (w 0x182431d48bd88da 0x23060408008917f 0xb52461c6350e25 0x1c8c32248c5871e)) (q (w 0x182e305864c8c8b 0x1a22463c7090d19 0x232638186898e46 0x175a465c59507d6) (w 0xb54466c5810696 0x18ec3748728919f 0x23460ed863b8bce 0x234e13380e90215))) (q (q (w 0x76c31fc60d0c7d 0x231c34048d58d26 0xab40fb82c091af 0x1edc1fc87c291b3) (w 0x1a9a46ec7b911b7 0x1c5c38a48df8d12 0x4bc040815891c3 0x1ed445787c491c7)) (q (w 0x239e0fb87ae91cb 0x7a2474c2a10f61 0x7dc3cd48eb8116 0x22476c7b1056e) (w 0x199c16648ef91c6 0x23ce15682c091e3 0x239a47ac8ed0fb2 0x18b247bc7c5056e)))) (q (q (q (w 0x1592301c16f0c06 0x17aa316c6050de2 0x1fc0ac48f98b6a 0x23f6072815691f7) (w 0x6ec14648ff825a 0x240e152828e9203 0x2416040807f0f3d 0x241e097812d0011)) (q (w 0x572484c1b503cd 0x191a485c12f00fe 0x8fc13e890d9132 0x2446109827c921f) (w 0x1a9c489c7230cf9 0x245e1d388b0922b 0x1a2c48cc7170d35 0x10ba48ec42f1237))) (q (q (w 0xe6c416491f877e 0x245c3e049218ff2 0x13843ff49178f8a 0x17b440849239006) (w 0x17dc40849258be2 0x17d43e149278be6 0x23643d149298f72 0x20e4324492b9026)) (q (w 0x122a41cc1db0c93 0x22c1c7836b068a 0x24be10182c0925b 0x17bc3b14931855a) (w 0x99c45249338ece 0xf740a380ce926b 0xd9c1a282d4828f 0x51a49bc38f0916)))))) (q (q (q (q (q (w 0x4442448939816e 0x4fc067493b8226 0x24ec0ab83d90172 0x99c15f80e911a6) (w 0x24f60c381ec9277 0x7ec2ab81bf03cd 0x504067493f8736 0x2032067c0b907ba)) (q (w 0xc3427549418926 0x1caa4a1c5570aaa 0x17d4415472b8d62 0x1562493c927101e) (w 0x1b9a4a2c30b0622 0xfe43d646098c12 0x111c40946e78f42 0xb4c1da49478eee))) (q (q (w 0x167413743b585a2 0x1c1c2b585949293 0x1c8c366494b8c0e 0x2536177836c8d9b) (w 0x253e14d81a304fd 0x195c379c7090de5 0x254e1a1833292a3 0xb024aac36d06de)) (q (w 0x1c8c37749019202 0x1c8e2b585c88ddf 0x191a4abc0050261 0x256e37889598e2e) (w 0x16624aec12502ad 0x181c38c495f8e06 0x8e2303c7070b92 0x6f414946498c92)))) (q (q (q (w 0x1c3c2fc4707851e 0x5bc000862712c3 0x164a4b2c1a512c7 0x101c2ca49678992) (w 0x1bc638b86f092d3 0x8ea4b5c6ef0e05 0x25b62f2856312b6 0x55a4b7c1a303b9)) (q (w 0x16143ff4971803e 0x17e40004973900a 0xc1417945f98bf6 0x213e42787188bf7) (w 0xdb24bac8e10dc5 0x15ac2b24977804e 0xdbc2fd836a92f3 0x195438b86368bf7))) (q (q (w 0x7b40dd81ea92f7 0x25fe109823a92fb 0x26063eb81a30f59 0xb524c1c295057d) (w 0x84c1404985872e 0x183432e49878bca 0x197612f89688c1b 0x12c24b4c0d102b9)) (q (w 0x194c389498982f6 0x2636043815a9317 0x154289498f8012 0x264e2f4899180a6) (w 0xeb24cac5150a19 0xeb62aa8557061a 0x265e02780510a25 0x26661c681f50a91))))) (q (q (q (q (w 0x19f24cdc5250a19 0x19544c3467d90c2 0x26760da81e890c3 0x9544cfc2ad057d) (w 0x15a414a85da9343 0x269648682389347 0x1eda4d3c25f0eb5 0x84c2b349a98b0e)) (q (w 0x26b62c284969357 0x16024d7c589092d 0x132418b49b187ae 0x26ce37486d0862f) (w 0x26d60de81c103d1 0x26de0f680250321 0x13ea4dcc5810bad 0x1c5c36749bb8346))) (q (q (w 0x9ea4dec6470d9f 0x138c2a949bf8c1a 0x270e48381569383 0x21824e2c5150aa5) (w 0x1772302c6370c0a 0x1c3c33d486187b6 0x271e1cd84868cf7 0x21c24e4c0870011)) (q (w 0x13242cc49cb810e 0xc4c05449cd8ab2 0x273e15285da8627 0x172a4e8c1ef0a8d) (w 0x145c2a349d38a2e 0x1af638486bc93ab 0xdaa384c3d505a9 0x13ac2a949d78116)))) (q (q (q (w 0x276e1eb82d493b3 0x155a4eec0550665 0x104c16a49df8736 0x278e18382d493c3) (w 0x159234dc9590d35 0x160c2d5495992d6 0x279605f815692d7 0x10042ca49e784a6)) (q (w 0x2436486823a93d3 0x195632a87170cfd 0x7b24f5c4e90b55 0xf6c24449ed836e) (w 0x26cc27d49ef8b56 0x23161ca88c493e3 0xdba4f9c1c91165 0x16dc28549f58116))) (q (q (w 0x2fc0c7825293ef 0x24324fcc0eb02ae 0x24362f289870426 0xb3400089610ccd) (w 0x304018802d12c3 0x57c07e80ff018a 0x8241088962930f 0xa94151846493f7)) (q (w 0x27fe13782be93fb 0x562500c3a705a9 0xd242444a0380e6 0xb4c2108a05891a) (w 0x11b43f54a07859e 0x2ec0ad4a0988de 0x5ba506c1591417 0x70415f48a7914e))))))) (q (q (q (q (q (q (w 0x122c1858488941f 0x284e1eb85d69423 0x28563cf84710f41 0x1f2a50bc30d0919) (w 0x47c3ba4a1988da 0x287623687fe9437 0x1d6a50fc46d0f41 0x11b44014a2188da)) (q (w 0x289618382f09447 0x118623082d308c5 0x1baa231c38d0901 0xe8c2454a278d62) (w 0x179c42985949453 0x11f2515c56b10a7 0x24643924a2d90aa 0x28c62f3842d145f))) (q (q (w 0x28ce23385f10876 0x84c217869b0475 0x258234dc2b3077e 0x131251ac31b0646) (w 0x159a51bc30d060a 0x1eda51cc4fd04f2 0x145c27b4a3b877e 0x28fe2708558947b)) (q (w 0x29061e083b712c1 0x290e20a840f05a9 0x28024f0c40d13c1 0x7142a94a018742) (w 0x1ba434f4a458ab2 0xc8427e842d0da2 0x101c42485988da3 0x6c01c46e98996)))) (q (q (q (w 0x10c2424c0a9014e 0x1341b54a478876 0x225423e4a4980aa 0x1ac437b4895885e) (w 0x56a525c6a10ac2 0x289c3574a4d80f6 0x182e30586908d5f 0x211423e4a278476)) (q (w 0xdec2a0468d8d1a 0x293e1bc8480908b 0x1a42528c2af057d 0x179a395c5e70e56) (w 0xaa43b54a538e4a 0x295621d843d0f5e 0x1c9252bc43b1459 0x1c562f387150e2e))) (q (q (w 0x19c416647178b8a 0x1c9638985c68ce3 0x22082c1050145 0x11ea482c0bd120a) (w 0x1a42390c72110a2 0x183439646918d62 0x29662f3828110a3 0x15024c5c98b0b95)) (q (w 0x1eac265884d1082 0x199432748418f4e 0x179c11d872d0c9f 0x297606d825f14b7) (w 0x297e1b5802306cd 0x11ea530c29b04f9 0xdba531c5410d5e 0x9541614a65804e))))) (q (q (q (q (w 0x29a6327823e94cf 0x29ae1b38a5f05e5 0x63a536c85f1099 0x29be126824f004a) (w 0x199a431c8630bcd 0x199e16686b50e1e 0xfa2538c4cb0955 0xb0a539c6ab118e)) (q (w 0x19ac1664a758a9e 0x15044ba85c48cd7 0x12fc01482f094ef 0x29ee2648a79897a) (w 0x16aa53ec4ed0979 0xc642884a7f89c2 0xcac5354a81833e 0x2a0e16a88c50657))) (q (q (w 0x11ea542c371091d 0xb32543c3eb11be 0x65c26f466f8cde 0x179a0cbc4ab0962) (w 0x1ac435047218e42 0x214642885e68d43 0x2a263d38a6d0f55 0x2412545c2b30f35)) (q (w 0x15c1984905803e 0x9f2546c50d0a16 0x454217485190a2 0x2a461b88548951f) (w 0x28be2f38a2f085d 0x122c549c3d50919 0x2a5e2648554952b 0x20ca54cc2dd06b1)))) (q (q (q (w 0x13842a94a9b85ba 0x2a7e46483e6953b 0x2722550c2690b59 0x161453f49c98102) (w 0x21362f9884c94ff 0xba226dc49d09b5 0xb1c19442e9858a 0x137624e84dc8653)) (q (w 0x15e226fc49d09bd 0x5ac10c45798942 0x6060b381808433 0x147a291c49f0a45) (w 0x5a40d4451f893e 0x60e0b381828353 0xb92173c2c505cd 0x5b424a42e5858a))) (q (q (w 0x23a613388e8892b 0x27b232ec5f50cb9 0x119c52349ed80fe 0x7ce2f981f2948f) (w 0x118a476c26711d9 0x99c47a44638bee 0x243e159890e91eb 0x28d24b2c16912c9)) (q (w 0x119c52b4a35858e 0x29061648a4094af 0x298a543c469150d 0x119c44a4a638bee) (w 0x24de1678936912b 0x2374c5f50dd1 0x180400045ff8bfe 0x62fe80008c03)))))) (q (q (q (q (q (w 0x5ba00cc6110031 0x18a40b745fd8c4e 0x5be315816e8c23 0xb3215cc6610571) (w 0x19b416646278cd2 0x18a639685e6859b 0x18822f3c7290bcd 0x199430c46218d62)) (q (w 0x188e33286228c33 0x62312c6650c49 0x1c3c35a40198cca 0x198638786728c57) (w 0x18ba30dc70f0c35 0x1c44313462f8e1e 0x199638086c68c4f 0x2334c7010cd5))) (q (q (w 0x1b7c30840018dbe 0xb3636f82cc8c23 0x17fa335c6a50ced 0x1a9433745ff8d4a) (w 0x184e33186128cdb 0x1252300c6630c01 0x253a24ac49b0596 0x17c452b4663856a)) (q (w 0x19ce236869a8cdf 0x19de1fe83f30cd9 0x213234dc2d706cd 0xc8454c46a5953e) (w 0x1ad648c867e8d63 0xdc41cd86b10f3d 0xacc13487988d8f 0x1c0608f8a608dbf)))) (q (q (q (w 0x1daa120c2410439 0x10d422b842f023e 0x1c461a785568e1f 0xe841c78a151511) (w 0x1cb600f80ee8e53 0x24642e4883d085d 0x20f63078a530e26 0x190a4a7c8630a8d)) (q (w 0x23241f446438bfe 0xccc53248c98b2a 0xa8c094814c942b 0x298646b835e94af) (w 0x18c532c11502b1 0x1a841ad84311533 0xc842f3886d0d06 0xd9c0288332953f))) (q (q (w 0x26cc2f34aa386da 0x2a963d487ab147a 0x10c2553c1c90bb5 0x111c08f85cb1136) (w 0x9c0ad4aa98536 0xb7c16c89609557 0x564024814a955b 0xaac1604aaf824e)) (q (w 0x10cc2218a409563 0x19c0ac81150862 0x1cd416f82d900c6 0xdc41d5835906b6) (w 0x19e3c287a50916 0x19c414a84430b95 0x13540f786030582 0xdc42a0854709ae))))) (q (q (q (q (w 0x1e143ce87a50916 0x2ad648c8a529567 0x33253dc49114f5 0x2ade0ab814b016e) (w 0x28a255cc6010d71 0x25d42e34a2988ae 0x97c4294abb8a8e 0x2afe28b87aa957b)) (q (w 0x253a560c6cf09ed 0xe6c245494f8a2e 0x7bc14a82c09587 0x1c4c2a485c9158b) (w 0x2b1e34f86990c12 0xc641b08a650861 0x2b1c50f850b151a 0x145c3d4849713e6))) (q (q (w 0x1eac21a837114ee 0x132c16a84510f5e 0x11443d7856b0f56 0x1d4a563c7a705aa) (w 0x1e842c5840104ce 0xf1451a4ac98f5a 0x20fc56485949597 0x1714161871904aa)) (q (w 0x15ac54685150a9e 0x2b261cd84970f5a 0x1b1c566c6b50859 0x1e7c190846f077e) (w 0xb5c1ac4acf8736 0x1ea456787a095a3 0x1ebc21a85eb1592 0x1eb456387a708a2)))) (q (q (q (w 0x2a4c16a4ac785aa 0x2b2644d842e9527 0x2b4e217891b07d1 0x882563cac71525) (w 0x6ec137828d11fe 0xa6c15f82c10f36 0x1dac21a85c9052a 0x15ac56385eb0b12)) (q (w 0x114422987ad0f5e 0x1c1c3cd4ac785aa 0x159408a811f040e 0x1c4c34c86ef085e) (w 0xefc3b58435158e 0x1eb43d7856b0f42 0x2b1e16a845108a6 0xfb256ac7150b91))) (q (q (w 0x2b5e0ab82d701a2 0x158408a849114fa 0x232256cc3bf085e 0x95415f48c981b6) (w 0x2b1e50f8ac695b7 0x1ac41908ac10cfd 0x2a343d484930a2e 0x6c42864ac18f3e)) (q (w 0xa34096822095bb 0x6ec570c29115bf 0x172c14a8ae38582 0x1e6c56e87a90a2e) (w 0x2b963cc87ab0566 0x55c0ac89050e0d 0x10bc08a811f0f36 0xd445728a531232)))))))) (q (q (q (q (q (q (q (w 0x1eac3d789f31582 0xdc43d083bf0b0e 0x2f438349058ed6 0x55c0ac8ac11392) (w 0xacc08a879b13e6 0x1c4c34c860f085e 0x1ebc21a8371120a 0xefc2c387990f56)) (q (w 0x125c4f58a950f42 0x11441ed83d50f4e 0x241656382d508a6 0x2414572c5850bd5) (w 0x1b02482ca1f158e 0xb74255842d0d42 0x14a45464ae78642 0x2bae56787a915d3))) (q (q (w 0x2a5453f87a70736 0x29fc24b84350f42 0xb541ed83d5120a 0x7bc5334905958e) (w 0x20fc2a48593158f 0x172438d87190c12 0x1ea42db879b0536 0x1e9c2658a770a2e)) (q (w 0x172253bc7ab0ad6 0x2b2614d811f1592 0x1a2434c86ef15b1 0x1ea428b85c50e26) (w 0xefc564879b0b6e 0x1eac3d6856b0bd2 0x10d41b88a770f42 0xf5450f848d0f5a)))) (q (q (q (w 0x1ebc48284530ed6 0x171253bc2d508a2 0x276437985150e32 0x1ea42498acf0ac2) (w 0xefc564879b0b6e 0x1e843d387ad0ad6 0x2414229876b086a 0x29dc16a84510f5e)) (q (w 0x146c33682b895b3 0x164c2e282d90462 0x20fc38983590aca 0x1a7434c86830de6) (w 0x2a7c264842d0d3e 0xe6c3cf8a790642 0x2b243ce87a506e2 0x10d42b587a1077e))) (q (q (w 0x158427885c48573 0x1bbc28dc8e1085a 0x2a7e38187050d32 0xae42464aed8ad6) (w 0x1e6c2db87a90932 0xf243d083bf1592 0x114c3b583d5086a 0x1eb42b589050bd2)) (q (w 0x29dc16a84510f5e 0x7bc04b42b995b2 0x287c15c4a7780c6 0x1b7e36f879a8573) (w 0x47c217891914a6 0x2bbe1df8ad98f36 0x5641608a770e69 0x4dc14a879f073a))))) (q (q (q (q (w 0x172c1908115026a 0x1a64470842d085e 0x1bb437086e30c32 0x145c21a83710a82) (w 0x2bbc2db87a9091a 0x1dac3d784350f56 0xbcc1b64135877e 0x4de19980510006)) (q (w 0x2b3c573879f14d6 0x2b642db87a90926 0xefc09a8a7f0f4e 0x1dac22884350f42) (w 0x16ac26485ad08a6 0x24142f483db0572 0x10ba09ac2d507aa 0xae62e487010abe))) (q (q (w 0x159209aca1f0269 0x294c41e86f1040e 0x241628a89d0907b 0x3b44e8c0eb0011) (w 0x2b3e53e87a694ef 0x1e9a56cc1350911 0x36c1f44ae794f2 0x2b9e2648ae695df)) (q (w 0x21ba578c0210011 0x1e642b283e9040e 0x2af4378869104aa 0x15ac529886d1456) (w 0xd6c01e843290df 0x232612f88c8957b 0xd84579c0d102b5 0x1ea4344850b07d2)))) (q (q (q (w 0x2b0442685170e06 0x16244d787a71082 0x15ac4f988c90f32 0x1eba420c3710f56) (w 0xefc4208ac1916e 0x1eb409a85eb152a 0x1e84207875307de 0x1652420c2d515b2)) (q (w 0xb6451a46078c0e 0x158257bc2df15eb 0x19b43644af98ad2 0x95453a8a8c95f7) (w 0x1c0c36385950f52 0xf9c34786890d06 0x16244d787a705ba 0xe6c3cf88c90f32))) (q (q (w 0x1b1c2b58ac08d8f 0xfbc09a85eb152a 0x1e841df840f0ea6 0x29ec2c846c785aa) (w 0x1b1c56c4a758ac2 0x17aa363c8410f5a 0x19b436d48418b12 0x2ae424a451f8a3e)) (q (w 0x29ee03a815a8db7 0x3e416181ef0131 0xb74567409984aa 0x287c36340f985ae) (w 0x2ae62238ac88d8f 0xf9c2b0849101f1 0x165438186890dde 0x17a43d688a504aa)))))) (q (q (q (q (q (w 0x80c16140f98f3e 0xb6406a8a349583 0x19c567c2df1593 0x1a2434c83e707d2) (w 0x9542ca87031226 0x1e143d280f91582 0x4d41df879f0792 0xb543d0840f0ea6)) (q (w 0x15ac3638ad907de 0xa542e440678f5a 0x18c57940f9857e 0x1a0c463835b07d2) (w 0x53257ec69f0d3a 0x45408f876b055e 0x1e6c1908afd0866 0x1ebc2d985b50f52))) (q (q (w 0xdc41ec83ef00ce 0xefc09a86c70916 0x1e7c16a8ad90f42 0x2bfe57e843280cf) (w 0x2acc580c51d114d 0x1644130826309aa 0x1b8438187130b2a 0x1eac3c2879d0f4a)) (q (w 0x63a130c48b0736 0x56c53e8253010e 0xb5c0688491040e 0xf9c1f485610aca) (w 0x1e6413086890dde 0x1eb41e4856b1192 0x103c3a983ef0bd2 0xb5456c87a1077e)))) (q (q (q (w 0x1b1c24580670736 0x7bc2a44261826a 0x98e12a858f0586 0xd8c0ad82451149) (w 0x132c3d38a7d097e 0x2ace3d587ad0992 0x1b8438182630b31 0x1e9c16d867084c7)) (q (w 0xc9c18f8a7d0c02 0x10cc16b80d501b2 0x1a2434c83e707d2 0x2c0e3c2879d0f4a) (w 0x98e38182630b21 0x454582c0d102ad 0x2c0c584c3e9160f 0x1e6455982630d12))) (q (q (w 0x1ea424c879b0566 0x9843d785b30b6a 0xfbc2f487ad0792 0xefc1b8840f0ea6) (w 0x1eac16a8ad90f42 0x1b1c24580670736 0x126453e4261826a 0xf9c2d987a705ae)) (q (w 0x98c46387af0996 0x1eb4307872710de 0xe6c13087ab0bd2 0x1e841f783bf00ce) (w 0xb5456c840f0ea6 0x4d4363848b06e2 0xa841604067943e 0x1502130c203026b))))) (q (q (q (q (w 0x145c2a046c790c6 0x19c2068ad890c7 0xefc3d0406785aa 0x2a9e55385d690df) (w 0x14a42aa4ab38af6 0x111c08f82b895b3 0x2c0e50280668573 0xafa525ca4b0859)) (q (w 0x40c0a54b0b84ce 0x124c573410382ae 0xc845768a4b0b22 0x1e6c2db87a90932) (w 0x1e7c3d083bf1572 0x188c4c34a4b8ad6 0x115c525876a95cf 0x2c0c1f78067086a))) (q (q (w 0x292a586c7ad0bd6 0x1e62525c7ad088e 0x2c3e3cd82b3126a 0x40e58781290205) (w 0xd34525876b140e 0xfbc0338b0d0916 0x281a525c5eb1606 0x292c3d785b5161e)) (q (w 0x2a3a525c0670bd6 0x39c37b81570d42 0x12440dc80090ac2 0x2c362f4850b0a22) (w 0x1c745228abf0b89 0x10b42c886a10992 0x2c343d4832115da 0xefc55c879b11fe)))) (q (q (q (w 0x1eb42b587a1140e 0xd241a2834f086a 0x1c7603384570ed6 0x1ea41908afd0859) (w 0x2ae43cd88ff161a 0xefc081876b088e 0x15ac1f787a1140e 0xd2c1a183710f5a)) (q (w 0x19c38e848b069a 0x233c245410387de 0x17a408187af08aa 0x1e7c03382d31496) (w 0x13242a941039606 0x238412a80f88e3b 0x10d42b58a531456 0xefc53a40f987de))) (q (q (w 0x1bcc1f787290f42 0x122c0338727107e 0x164207cc0f90ad6 0x149c2a984c910be) (w 0x3e43d647298ad6 0xfa4119856481f3 0x28ac3cc88c70de6 0x15ac54485890e4e)) (q (w 0x233e1908a3090bf 0x1ca424587a9086a 0x19c1df885f0742 0x3e41f787a10f5a) (w 0xd2c24540f98f3e 0x98a42fc06708aa 0xb5c53e87a70996 0x21b4307868506b2))))))) (q (q (q (q (q (q (w 0xdc41d083210f56 0x16cc24587a90932 0x1eb4169885f1372 0x122a42fc06708aa) (w 0x115442f85e9119a 0xb4c08180f90f5e 0x2c0c1f7879f00ce 0x40e29184f681f3)) (q (w 0x217e21a8a550bb9 0x1802466c2af0bb9 0x10cc0218a4b815a 0x180252ac32109f6) (w 0x19c253aca35157a 0xb6416f843914aa 0x1b3c1f383e9085a 0x1c9c52988c71232))) (q (q (w 0xb543d483c90642 0x1e9428a85310a4a 0x1daa52ac7850f3a 0x10d421e85dd055e) (w 0x1e7c1df8a551513 0xd4c23d4a558f46 0x246444783e7085a 0x1c9c529886d118e)) (q (w 0xba600882e8957b 0x2afe1bd835b1066 0x1e94576c56f02dd 0x109c2b04afd8f0a) (w 0x2afc190849515fa 0x189c33686750d6e 0x150426584d709aa 0x10dc21c879d0f4a)))) (q (q (q (w 0x1a1439386f306f6 0x109e30786e110da 0x136a57ec37b0e41 0x214c2c884db833a) (w 0x1c9c41f84930aba 0x19a436286d90206 0xc8446783bb0c4e 0x1cd2081ca530d9e)) (q (w 0xdc41be8557040a 0x37453a4b0d88f6 0x1e9c33885890f32 0xfa416e82d905be) (w 0xdec3d083bf07ce 0x10e43c2879d0f4a 0x246439388c7086e 0x29d6436868514a6))) (q (q (w 0x29d43d58a550f41 0x155a52ac79f0f46 0x1cd43d48525040a 0xde41b9837d0206) (w 0x21b4447847b06e2 0x1eac3d7879d0f4a 0x2af253ac7ad15fa 0x295453a4abd877e)) (q (w 0x1ebc3cf87a30bd6 0xd6424982e894ab 0x1ea419084f706b6 0x145421387ab0a4a) (w 0x21b436786851512 0x189c33a87ad14a6 0x1e743d2843908ea 0x1eb420183f9080a))))) (q (q (q (q (w 0x443008678884f 0xd6c55f83c5007a 0xdec21684311066 0x116c22e82d48cf3) (w 0x29d60f788f288bb 0x29563d186e714a9 0x2c3236ec6030db9 0x284a544c86d111e)) (q (w 0x2c364dc8a1387aa 0xba251cca390865 0x189c1ad83590cea 0x10ca174c40508ea) (w 0x2c3e1df8b099612 0x294c48c87a10dce 0x1ea41908727118e 0xdcc0814b118b66))) (q (q (w 0x177a081c47b06f2 0x2c4452a4b13855e 0x29563cf87a30f5e 0x135c2a481990b25) (w 0x164c26584949623 0x5bc11282290ac6 0x147433686b71622 0x101420185c50b92)) (q (w 0x1bcc41f88e10c12 0x1c9c52985e715fa 0x1712588c37b0ad6 0x15ac5888b158a2e) (w 0x2c4652988e10876 0x2c44239835114a9 0x1e943ce87850f5a 0x2c5e3738afc94ab)))) (q (q (q (w 0x1ebc3d485b3084d 0x1e943ce87851622 0x28e2213cb170f5a 0xfc0d48601078a) (w 0xba4170849309fa 0x109c190883306b6 0x1a84342878507f2 0x294c36787270de6)) (q (w 0x10e433486330ce2 0x295417a879d0f4a 0x10dc3d6837b10da 0xabc16041a9962e) (w 0x14542a381ef05d3 0xb442f386091372 0x1dac21a837b14aa 0x1ea42d98b17087a))) (q (q (w 0x1e143d68b110f5e 0x5ba213c7a50f3a 0x12b42a4856f0326 0x2afc2658493109a) (w 0x1c9c41f86bd06f6 0x292a319c5e70c12 0xefc1f48433007a 0x20cc1ad80110c66)) (q (w 0x19d40d484270642 0x10dc313866d0ce2 0x295417a8b170872 0x21b434286910d42) (w 0x1e143ce87a506f6 0xa5449741a98f5a 0x1ebc2928a88884f 0x171426489c48c67)))))) (q (q (q (q (q (w 0x20fc319856b0b22 0xdc452988e10e4e 0x18ce436888f08f6 0x1724114819d02dd) (w 0x15ac515866d0b22 0x1ea446781030776 0x11ec1bc83730c66 0x223c41f88e10dce)) (q (w 0x1e94436872714a6 0x1eac3d687850f3a 0x16dc2f541038352 0x18ce10282c086e7) (w 0x24ba4e2c4950ac5 0x12f2525c7af055e 0x1daa52ac5b30932 0x40c21d843d1496))) (q (q (w 0x1552081c1a90f56 0x15620d4c557061a 0xce41ac4a4b840a 0x343004339867a) (w 0xcf61ae83590082 0x136e2c884db0b29 0x1252362c6270d8a 0x8141614a898d6e)) (q (w 0x199633286d8957f 0x2c52365c6030d95 0xc2425f4b118ad6 0x29cc23e4b17898e) (w 0x1c7638e84aa94e7 0xa4a58cc4c91495 0xc4443d4b1b8442 0xfbc3944b1d8616)))) (q (q (q (w 0x19c3d683a11606 0x3e2394c1030f46 0x2c7e08187a306a2 0x2c7a590ca010915) (w 0x2c8e08187a31422 0x159421782750b91 0x294c379891911c2 0xefc59184350e4e)) (q (w 0x1eb43d7856b0f42 0xb4c5904b238f36 0xefc4674b2580ce 0x1ca43d48b25086a) (w 0x1ca63d081030f46 0x40c3d182d11641 0x2c9421a883c964b 0x15ac3d085b7077e))) (q (q (w 0x1ebc59187290f5a 0x233c21a8b20907b 0xb4441e87a9077e 0x1ebc08187a30e52) (w 0xb741f347298f42 0x4542db828e907b 0x172421787a9052a 0x81c50884351622)) (q (w 0x1e8c58f83bf0aca 0x1bcc59187a10206 0x294c47089190e4e 0x1ebc2b587290f56) (w 0x6c428947298f5a 0x44449c8112963f 0x6c41484111857e 0x14742a049398542))))) (q (q (q (q (w 0x19a1bac3751647 0x2c9624383a70742 0x3e2593c4e31489 0x2c7444840f99422) (w 0x2cae16f8a349653 0x3441f483ed07e6 0x10b408a811902ae 0x294c4638919085e)) (q (w 0x1e143d283bf0e4e 0x1dac3d082f50f5a 0x3e421a88b108b2 0x40c3d1872906a2) (w 0x1d4c1368abe81f3 0x40e0b181610e6a 0x1ca628581bf0a25 0x137242ac85508fd))) (q (q (w 0x9a415e4b2d95f6 0x11fc44185ca965f 0x632441c44d0536 0x2cc625f84bd0052) (w 0x62c599c22304a5 0xfbc2d64b3581da 0xc1c53c4b3784aa 0x104416a4b39897a)) (q (w 0x9b416144118832 0x2cee1ed896a8833 0x2cf6270858514fe 0x20d61ea83491069) (w 0x2cfe16884e712d5 0x25aa5a0c5270aa5 0x9b415f4b4389ca 0x2d1e13685ae968b)))) (q (q (q (w 0xc0c596c19b1659 0x18c2181c5410a8e 0x25aa0c0c1810bfe 0x2d0a318c2d1061a) (w 0x1bcc2b04b438b0a 0x2c141f64b498e4e 0x94a582c7a705ba 0xcf41f6421b8436)) (q (w 0x28d43d582df06f6 0x159c2b480b314fe 0x1e1425184950ac2 0x19b435b8671077e) (w 0x10bc3ce87a50636 0x1a1434886a10de6 0xfc443687271466 0x3e41df8abd07ee))) (q (q (w 0x1e8c3d7843b09de 0x2c1c1f64b4b8f42 0x1a441df82dd085e 0x1e9c3d0886d0d42) (w 0x1e8c5a587af0876 0x16cc29688cc9697 0x2d362d98ae4919b 0x1daa5a7cb4b01f2)) (q (w 0x2d4621a843d119a 0x21ea5a9cb4b0f46 0xdec25787ab0992 0x28d419e801306e2) (w 0xfc4056831b0ce2 0x10bc21683ed07ee 0x1e941df82dd157a 0x1a4434287850f3a))))))))) (q (q (q (q (q (q (q (q (w 0x1c9c35e886d0d42 0xd0c0dd855696ab 0x14942858a8d0a1a 0x2d543d04b578b66) (w 0x2d2c5a787a716a6 0x10d42474b4b8f46 0x1e6c3878b24969f 0x2d3c216831913ee)) (q (w 0x138424b886d0d42 0xb4c29383a112d6 0x3e45a58b3f00ce 0xb4c033470f877e) (w 0x2bc19e49f785a2 0x1ae433682d907da 0xc8c0c04b258d6e 0x2bc0c98013046e))) (q (q (w 0xb741f684af06b2 0x15842b28b25092a 0x2a142a485410b7a 0x1e743d28435087e) (w 0x4e1ba83bf0f0a 0x3e44fb8b431605 0x10bc08a8b051696 0x1a8435e86f30026)) (q (w 0x1c9c37086850d22 0x1eac264860f10da 0x3e4277870f12d6 0xefc3d78b4b13ee) (w 0x55c21a8a8e8027 0x1a841f680d10912 0x1e9c16e886d0d22 0xefc00985850303)))) (q (q (q (w 0x4e3d080f91696 0x15840de84910a19 0x14ac2ee85d70ad2 0x64e2d980671162) (w 0x158429684911519 0xb3c27285ab0ad2 0x161439386f30326 0x16cc07c8b4b06a2)) (q (w 0xefc0c083bf0026 0x233a009c7a11696 0x10ec0c0c7a910de 0x64e00987a30f5e) (w 0x180211bc5b510bd 0x10cc338803d0242 0x1e8400883bf05b2 0x1e9421b82370f36))) (q (q (w 0x19e21bac7850f3a 0x233c57e83bf05f2 0xd6c28a851906ea 0x1eac1bd88330a82) (w 0x1e143ce84a309c2 0x64c3d1832101f2 0x1a1430786e10992 0x4c3d4886d0d42)) (q (w 0x69c1e2860085f3 0x8dc338879b1472 0x1e743d28439086e 0x13dc28a84fd0f0a) (w 0x1c3e16e87a08cf3 0xbe43d384930956 0x4c3d487270d7a 0xbec59642f98992))))) (q (q (q (q (w 0xdec41985470a82 0x1e9428a85330f56 0x217e251858d0f3a 0x154c25e837115a1) (w 0x20cc1ba835a951f 0x217c54787ab06f6 0xdd621b84390b0a 0x8dc3cd886f1471)) (q (w 0x1e9c24984f70a2a 0x1a8437986cf06ea 0x1c9c52986e10d0a 0xc8424c860f10da) (w 0x64c3d180130f52 0x6020c9c2f901f2 0x2a120c0c1930026 0x15742e24193886a))) (q (q (w 0x1c4c2a08193119e 0xc843078aa50dc2 0x1ea43d585170302 0x25ac26484e10026) (w 0x6044fb80f90b0a 0x1c3c38e41938f5e 0x1b3c50084f70a2a 0x1c9c5298aa50d7a)) (q (w 0x1ebc0c987a70926 0x27dc00987a90642 0x22c424441938302 0x13940c08193046f) (w 0xb5c25e42f981f2 0x233c21a8a8506b2 0x21b43428585077e 0x1ea4190818105f2)))) (q (q (q (w 0x1e8407c80130932 0x65c33285228303 0x13dc180833f0a76 0x1af436783590956) (w 0x21b43938a530d0a 0x6043d384930e1e 0x1ea419081930b76 0x3e42c687a50026)) (q (w 0x6061dd8aca8027 0x159c2b880b31469 0x1e820c0c1810ac2 0x10ec00983ef157a) (w 0x65e2d985ea8327 0x1e8217cc11502ad 0x1a4400983ef161e 0x1ea21bac86d0d42))) (q (q (w 0x1ebc1ba8321169a 0x54a0c9c0f90326 0xdd603180d1022a 0x20f20c9c1930f45) (w 0x1a443d0855d877e 0xfbc0c987a710da 0x15c433341938026 0x81c2b38565092a)) (q (w 0x36c16c8799049e 0x15741f483e701a2 0x21b439386910de6 0x1e743d285a90b3e) (w 0x1d4c4f0833507de 0x64c3d083bf082e 0x602332c01301f2 0x10b421780d905b2)))))) (q (q (q (q (q (w 0x1a8437983e907ce 0xefc43687270d22 0x199e5008b408303 0xb6451a82f90865) (w 0xf9c06880d501b2 0x1a44350843f07d2 0x2ce4248886d0302 0xd443c287a50b0a)) (q (w 0xefc20b875307de 0x4c07c81930f42 0x15720c0c4ef0cca 0x1bcc39346658e56) (w 0x2ce42488b488e1f 0x22c42eb85690b46 0x6043d785b30a56 0xefc4f0841306a2))) (q (q (w 0x1e8433287a70b0a 0x3e400983ef0326 0x1a443508b0881f3 0x3e43d4832110da) (w 0x4c1f787a1077e 0xdec28b8a628027 0x60629985d881f3 0x1a6a0c9c2a10579)) (q (w 0xa6c15c469b8632 0x1c7603d81588573 0x1a6c2164833822a 0x1a6e344869907ce) (w 0x1a841f48b07085d 0xc1c535483d8d22 0x20f4436485f86ce 0xfbc3d0883d877e)))) (q (q (q (w 0x23c433d83289473 0x45456b836694c7 0x15a413685ac950b 0xcec0cb87af0b8a) (w 0x1e743d284ef14c6 0x2a143cf4a8f808a 0x218c3d54aa58026 0x2cc2431c4c909c2)) (q (w 0x218e43185af04d2 0x17e426482e30955 0x159c2b480b30b56 0x15e255ec4930ac2) (w 0x2b2e2b08567044e 0xe5c568c57b05a9 0xc0c3d5839114fe 0x218c3d78acb09e2))) (q (q (w 0x2a941b88abd0f4e 0xc7c47882cd0df6 0x1e9454787a90932 0x4c3cf87850f3a) (w 0x1b841f883f70b1a 0x1af4348860f0e26 0xfec3a987270de6 0x10bc0228319107a)) (q (w 0xefc43686a1085a 0x13c629685d88607 0x28e43d183030f41 0x1bee1fd8aee8607) (w 0x9ae2d7826b1661 0x11fa431cab305a9 0x10ba53fc38d02c6 0x24642168319150a))))) (q (q (q (q (w 0x1e7c3938a53118e 0x2a163d083bf0026 0x9b428589050585 0xfec21687530632) (w 0x179c41e89190c12 0x24161df87ab14a6 0x149414a85cb0f5d 0xc64285892f0a2a)) (q (w 0x1aa434c88e1085a 0x44a547c47f0d4e 0x3244e5826d006e 0x40c0b2876b0ea6) (w 0x1cd44d685e9151e 0xe7c1c8839705aa 0x1e7c5428371120a 0xefc4d685e90026))) (q (q (w 0x37c1f640c98f42 0xc9c47885f905c6 0x159c2168215063e 0x1bcc48c83f707e2) (w 0x1c9c529883d118e 0xefc06487a90926 0x1e9c3c2879d0f4a 0x1e842c387990b0a)) (q (w 0x40e35785468193 0x44e2b9820b0ac5 0xc0a482c1630e69 0x3263d18a390192) (w 0xfa41f3801505cd 0x1e84373883c85cf 0xb5429589b88607 0x13c1b5483d8b66)))) (q (q (q (w 0x11f24dcc32f0a26 0x189c33a4847908e 0x28e610082c28ceb 0x12b2278c2ad09e1) (w 0x1a6a0bbc4d302ee 0x32418144d3877e 0xc641b540c98f46 0x1a6e13482be8607)) (q (w 0x1312384c3450e11 0x8041604a858992 0x21b43508430951f 0x2ace197836a954b) (w 0xcaa4c2c3911309 0x284c16a432b859e 0x106a55ec525163a 0x56220dc2cf05a6))) (q (q (w 0x155a56bc36f00aa 0xbbc1b74aef8406 0x164418086c49607 0xc0635387030902) (w 0x161427088411661 0x69e0d384fc8d8b 0x1e8c064843b0f5d 0x2c2603d836c960b)) (q (w 0x2c3e25e831114f9 0x2c12592c7030b21 0x2cb63d180c916a2 0x2d06478866105cd) (w 0x2c225a1c6910ded 0xe1c5a04b4b85ae 0x21b435386910902 0x1e743d287ab0c1e))))))) (q (q (q (q (q (q (w 0xdc45224b4f8026 0xf9c46386ab0902 0x161427084bd05ae 0xac42c085de96a7) (w 0x2d5655182d30a62 0x2c4a5acc07b06d5 0x1a2418085690a66 0x1e945aa82d707ce)) (q (w 0x10f43b584350f3a 0x2d3c5a987ad0a72 0x32421c84370946 0x1e841df8b2d0932) (w 0x4c3cf87a3160a 0x2d5612a8a508603 0xf9c5a082fb0b32 0x1a9c3558689107e))) (q (q (w 0x1e743d283710902 0xc045a987ad0946 0x2c1400984a3169e 0x10f43b584370872) (w 0x1e841df87a30192 0x1802180cb2d0932 0x2bc3388679064e 0xf9c2b3801505b6)) (q (w 0x1a8436786f107d2 0x124c4368a530d22 0x2cb43d483010f4e 0x2c143c2879d0f4a) (w 0x1e8c06484370872 0xafa16dc7a1077e 0x150428a85df0b4a 0x10d43d5860f0dc2)))) (q (q (q (w 0x9ac27084c90192 0x16141588b510932 0x1e8c064843d0ed6 0x294c3788aca84d7) (w 0x1e9c59687a90926 0x19b43a986fd04d6 0xfe437383f707f6 0xefc16d83ef08ea)) (q (w 0x1e9421c84370f42 0x16ec06487a30f3a 0x1abc2a4426b960a 0xdb2158c38d08c6) (w 0xaac49742db85da 0xc061df83e885db 0x272423ac7a115e6 0xc6443784328cf3))) (q (q (w 0x20cc03d886f86d6 0xabc092814c9597 0x1cd40b28753018e 0x1a4435086791596) (w 0x2c1423b843510da 0x9ac064843d0ed6 0x19e6009879f0f46 0x24565c3331605)) (q (w 0x16cc4e4871d024e 0x1e8457983ea965b 0xba25a0c36f05ae 0xccc5a0809f813e) (w 0x16cc1c98b2d000e 0x2d060e285de965b 0xafc160826d0b02 0xed40b28753055e))))) (q (q (q (q (w 0x21b43488b2d0e6a 0x1dac33c843508ee 0x9ac58280c9087a 0x2cb6009879f0f46) (w 0x32423b872b08e9 0x2c1404f87a304d6 0x1e8c064843d0ed6 0x16142c0409f8cf2)) (q (w 0xed415785eb0bb6 0x10d433c8b2d013e 0x2c14064843d0ed6 0x1a84437409f8f46) (w 0x4c3cf883310da 0x49c50a8008876b 0xdba23ac71d02b6 0x14003833305e6))) (q (q (w 0xed41c9839908ea 0x10f43b585b300f6 0x1e7c0648b050f46 0xf9a1ccc09f0026) (w 0x10d445b43b5877e 0xe6458280c908eb 0x1eb426585488733 0xafc160826d03de)) (q (w 0x1cd40b28753055e 0x1e9c30786e10732 0x2c141358479013e 0x1e8c064843d0ed6) (w 0x10f43b582ed0f56 0x122a04fc7a30192 0x1e7c04f89f7118a 0x3ac0ab40c98026)))) (q (q (q (w 0x15ac1df88c884d7 0x49413587990733 0x1eb41f787af1392 0x27843d08a430ea6) (w 0x19c246830706da 0x27dc46280c908ae 0x19e6009879f013e 0xb5c3d0872b0769)) (q (w 0x122c1f78465126e 0x27c4fb88c5091a 0x19e633c80130f3e 0x122a437c89704fd) (w 0x2c162098a159162 0x4c3cf89f7118a 0x20f2596c09f0cf2 0x10d4518483d9162))) (q (q (w 0xd9c1df83190192 0x231441e83070f42 0x19e4009879f13ee 0x19e2064cb2d013e) (w 0x1e7c4fb88c5142a 0x2a8a33cc09f0026 0x19e41678a31860e 0x27c4fb88c50192)) (q (w 0x2a8a064c0130f3e 0x19e61678307163a 0x27dc46280c90919 0x4e04f80130f3e) (w 0x14cc2a985a9133d 0x3262998aee813f 0x17c43d785f70f56 0x2cb62998552963b)))))) (q (q (q (q (q (w 0x17742ed853115a1 0xaf2298c4e7055a 0x15442d48ad1855a 0x2d461018554969f) (w 0x23ca5a7c533169e 0x2d4e2998b510aa2 0x17645adc3db05a9 0x152c29882ad0692)) (q (w 0x14cc5a84531861a 0x2d4c58e45318a62 0x17c43d785f70f56 0x2bbc3d54b1d8f46) (w 0x27825a8c0130bde 0x1eb42f787ab0a6a 0x2d4424680130bda 0x2d4e0098b1d16a3))) (q (q (w 0x1eba5aec2030f55 0x47c3394b5396a6 0x1e843cd80db16bf 0x9a43a982a10f32) (w 0xb04161841904aa 0x122421a84530ed6 0x1eb4500840d0aa2 0x1eac58e8b530bda)) (q (w 0x2d8600987af0bde 0x17b43d6840d13dd 0x10d457549ef8026 0x26b43d387a10912) (w 0x2d844f785e90b0a 0x2d4c50083a1081a 0x17bc2f687ab0f5a 0x27be0098b1d0f5e)))) (q (q (q (w 0x1232575c4131161 0x27bc58e8b05960a 0x2d4e00985f30f5a 0x168c5b0c2ad0bbd) (w 0x157446b86b08b47 0x1ea424c8a790f4e 0x1e843cf85e90b66 0x175c2cd85ea96c7)) (q (w 0x20d41a585a316c6 0xdc41f7830b13c2 0x17cc3d682370b37 0x12222d1c0130f56) (w 0x1eb42f485ab0b9a 0x1ac22ebc0130be6 0x2a325b2c321159a 0xefc5b287a90a5a))) (q (q (w 0x16144d687a70f42 0x175c24484350bd6 0x166c2d182cf061a 0x17cc3d68b5306e2) (w 0x4c58e879f0f56 0xc4450a459b93de 0x4c58e848d165a 0x2d822d1c59b13de)) (q (w 0x47c57f454b8a96 0x1ea43b5879b0642 0x176c55e82af054a 0x1e841df854b16c6) (w 0xdc43cf83ef07ae 0xe9c50084510742 0x175e34286d28a97 0x2804228854b0911))))) (q (q (q (q (w 0x2c744f7859b0b46 0x183413f454b8026 0xb541a785528b37 0x17d404f87ac8b47) (w 0x17dc3d585f10f5e 0x1ebc2fa87ad169e 0x27e2fb87ab0be2 0x19ca369c53316c1)) (q (w 0x1d4c3d089ef81b6 0x9a4136811f0f32 0x16d42d6879b04aa 0x1dac29884350bd2) (w 0xb542bd86d308b6 0x27c0648391072e 0x17c43d687ab0f5e 0x152c00985f50bee))) (q (q (w 0x1eac1cd8b50813f 0x4c3d7854b0bde 0x22b2064c09f0f46 0xe4620989e11162) (w 0x32404f87a30a96 0x17cc56187aa88b7 0x4c22d87ad0a96 0x19e4458809f0f46)) (q (w 0x1eb42f987ab0736 0x1e8c2a5801308b6 0x32445580c9013e 0x4e04f87a30a96) (w 0x176204fc38f13c1 0xf6c2c140c9838a 0x7bc15e445b8b5a 0x152e18884ec8a63)))) (q (q (q (w 0x118a2bdc5870bd5 0x88a081c38d0206 0x118e126825101d6 0x862369c5e31575) (w 0x15842b183bd0462 0x17f435c8641092a 0x181a118cb010c06 0x1aaa303c5e30ad6)) (q (w 0x15d458046419296 0x135411848ad8aee 0x213414e829b09ae 0x2c442e285950b22) (w 0x1bbc2f1856b0b92 0x20fc35488e10d4e 0x178c32042318d56 0x47c21746418026))) (q (q (w 0x28562c385ae9297 0x2aee2db8adf1271 0x59408185170f52 0x8040dd87530e6a) (w 0x178c36f826904da 0x1cd2561c1ef0026 0x11ec56fc38d0402 0xb0456187ad0c82)) (q (w 0x2b0e12a80130bc6 0x29a57fc2a10dbd 0x1e7c03d8b1d838e 0x58c1b8837b0e6a) (w 0x1eb4320847d08f6 0xaec155876b15fe 0x95400985e31586 0x1e82320c7ab0876)))))))) (q (q (q (q (q (q (q (w 0x9b43a98ac387f6 0x1ebc45286410dce 0x6d414946418f46 0x2bfe0fe81ea8dcf) (w 0xe4e1b783930665 0x2c02596c29b0b95 0xa4a580c4d509ae 0x15ac3e141b98372)) (q (w 0x115c22982d4969f 0x2d4e2b5856096a3 0x79a5b0c37d0e6d 0x10f444a4b6383fe) (w 0x2d9e24884bc96cb 0xdba0fdc1fb03d1 0x6440f640838106 0xed41df891c96d3))) (q (q (w 0x103433389e0923b 0x2dae09481588ccf 0x15725b6c08b06d9 0xcc2530c2dd14c2) (w 0x17a4289850d068e 0x107c16884228a27 0x108e1ce848a883f 0x278a5b7c2011561)) (q (w 0x278e1b5836d068a 0x101c1fd89a90f85 0x2dce25d819096e3 0x21662cc8859095d) (w 0x2e60a780b902a1 0x2dd605483151091 0x2dde14880bf0519 0x2d825bcc34f13b1)))) (q (q (q (w 0x2d863cc888900f2 0x52e0a581c70299 0x1cda0a6c11f0cc5 0x22331c7c106fe) (w 0x2be25bdc0bb1492 0x1af42564af98de6 0x2cee59d85aa96fb 0x25aa5bfc2130ac5)) (q (w 0xe5c1b34b8189d2 0x15844ad823c9707 0x16ac2d7856904aa 0x2f400f800892b7) (w 0x15ac12f896c970b 0x2e2631f81d8970f 0xdb25c5c0bd0011 0x2c6a4a9c9f512a6))) (q (q (w 0x20456b41b38366 0x2c6e0c684c695af 0x9fa5c6c2130471 0x68c4064b8f92f6) (w 0x2c0e0438b029723 0x9f25c8cb910f99 0x25ec13d49a5934a 0x18140ec497b83b2)) (q (w 0x63c59946058bca 0x111c14d898a9727 0x258a4c5c5e1029a 0x120a5cac17d02ea) (w 0x1ce2241c9d50d5e 0x84c2b246af83ea 0x2e6628a8510972f 0x143a5cdc9750a91))))) (q (q (q (q (w 0x19d41724b9d892e 0x18fc0eb4675858a 0xb2c24d8962973f 0x2e8e10181929743) (w 0x2cca2c1c5d30b05 0x229a5c9cb930042 0x2e9e2b68ba58ade 0x2ea60108023098d)) (q (w 0x25ea5d5c4c90a85 0x1c077497b8bca 0xdc41814bad8006 0x9340768b8a8607) (w 0x5ec405424d84a2 0x2ec627084be975f 0xacc104829904f5 0x123422988c48413))) (q (q (w 0x39c0044bb38912 0x18c0ad4bb581ca 0x2ee62818332976f 0x261a5ddc7090915) (w 0x27941274bbd8c42 0x940ad424f81d6 0x2f060048087177f 0x2f0e2468a9513c5)) (q (w 0x2f1603d839d0846 0xe444554bc790e6 0x2f260e489428723 0x155a5e5c2eb1161) (w 0xb041cd8bcd8392 0x2f4624c8b30979f 0x122a5e9c2210519 0x21cc2448bd5813e)))) (q (q (q (w 0xc2618482f297af 0xbca5ecc2551149 0x49c0ac4bdb860e 0x2eb449e82f297bb) (w 0x56c0018ad700a6 0x1644b1493d82b2 0x464060813c80b3 0x154e27385528183)) (q (w 0x15225efc2dd06b9 0x2ebc3dc4be186fe 0x2f8e0948156975f 0xd6a5f2c5290a19) (w 0x17dc4224be786f6 0x26fe4df8628908b 0xd7425781d30c1d 0x74e16e89130d76))) (q (q (w 0x1a0c2a484a906b1 0x2fa62f285e30c12 0x2fae073808502b5 0x1e62545c2b71515) (w 0x99c54588e9056a 0xdfc2ab87c097db 0x1ad41ad4bef86e2 0x2fce2f2843117e3)) (q (w 0x178c2b58a3b1571 0x1f0c3b687c50bca 0xab4155826d11d2 0x2fca51dc2c104ce) (w 0x247a5fac32106fe 0x1c8c38987cb0d32 0x1dbc0ab8447022a 0xacc07288f50fae)))))) (q (q (q (q (q (w 0x7a403f8a3b0012 0xaac0de8bed17d6 0x9b42f285e30542 0x2bc247ac2c1052a) (w 0x28ee0f481e7009a 0xacc15a81f70f31 0x23d25f6c26715e3 0x8841454bf783ee)) (q (w 0x111c5fa879e97f3 0x239c3d480631392 0x2f4c2da85b702b6 0x4a4004876b01ce) (w 0x1eac5fc8115025e 0x80439a88ff125e 0x2fa425648e78376 0xc8435d84cb0926))) (q (q (w 0x1c4c38d87bd06fe 0x111c5888ba90f6a 0x23dc3df8499010e 0x17a42da85b702b6) (w 0x39c5e981ef0bc6 0x2fe409489070eda 0x8043e0873711fe 0xadc3e181bb04c2)) (q (w 0x2fb44768bf711ce 0x9b413388f50576 0xa445bb8a3a91cf 0x17641ed858091db) (w 0x21400448f58bba 0x211e423859491ef 0x56c4c6808b031d 0x2fa607481569393)))) (q (q (q (w 0xbc25f6c589098d 0x7241464bf5962e 0x16dc4d782430a1a 0xefc55c49af8362) (w 0xa9e1538ae097ef 0x21862bf88610b01 0x2fee1be838d0fe9 0x2ff621d843d0f05)) (q (w 0x250a5ffc9070f99 0x7d40814c018a52 0x1d4a081c5e50bc6 0x1dba601c76b02c2) (w 0x1562602c75702c2 0xe343744c079402 0x1e8c3d58c0982ca 0x1eb43a987350f4e))) (q (q (w 0x222e042888a9817 0x30363e6843d0edd 0x7dc607c1bd0581 0x14942aa4c1183ce) (w 0x3056473826e9827 0x7a40f380850321 0x30661908358982f 0x285a60dc32106b5)) (q (w 0x54250bc4ed0a96 0x307622b848b069a 0x307e03980750011 0x2b362f28acd06bd) (w 0x30863d182b70f71 0x211a611c56b0e99 0xa42612c5e50bc6 0xa460978159009e))))) (q (q (q (q (w 0x1192613c1bb0581 0xe62614c489140a 0xe6620085e50bc6 0x1eaa569c5e515a5) (w 0x1e82615c7c1056e 0x2b4a616c7b7056e 0x1dac614844707de 0x27dc3d781150252)) (q (w 0x2e141454c2f8bc6 0x19046178c3182b2 0xb041df82610376 0x30ce06885e50b6a) (w 0xa3e0ac8b85051d 0x2b4c1fd8c2f1841 0x1dac3d78447022a 0x8844804b858252))) (q (q (w 0x30cc14780bb1203 0x30ce4738bad185a 0x18242648a910919 0xfec34f85ab1842) (w 0x178c569842f07de 0x2ec1104c358bca 0x124c57c869c986f 0xefc3de842f186a)) (q (w 0x12643df8447098e 0x17a42da85b70f8a 0x9c0128c37051a 0x45409489070eda) (w 0x9840dd8c2b1862 0x1d5416081ef04de 0x30b42f28c33056e 0x2be64738bad01a2)))) (q (q (q (w 0x30ae14580bd17f1 0x1ef2346c68d0601 0x6ec5e94c318926 0xb745664bd3825a) (w 0xc841df84470f7a 0x12643df87c5098e 0x2f4c2f485b70b6a 0x18c01080230f6a)) (q (w 0x2be4160815b131a 0x4a43b68907185a 0xa8457c4acd8542 0x2b365668af982ae) (w 0xdba5e9c4350c0d 0xc6451a879f010e 0xfac21882fd05ae 0x188c344869901fe))) (q (q (w 0xf041db86b30d4e 0xfec6018ad308fa 0x1e9412a85e50bc6 0x239c3a980db0f0a) (w 0x2c0948115185a 0x2b3415b812f0012 0xa94480400b825a 0x1d4c06d83bf185e)) (q (w 0x4b415b8c2d11ce 0x2e0058c21159a 0x2c2da83bf1709 0x239c15b875301b6) (w 0x22da005cacd185a 0x10d422387af0b6a 0xadc094876b0016 0x29ca005caf9159a))))))) (q (q (q (q (q (q (w 0xa3a17ec5e50bc6 0xf54232428f8522 0x188e0af87368783 0xafa359c06b0e6d) (w 0x2e00589018542 0x29ce191831b1481 0x2b36004812f02b1 0x2c57cc1f70269)) (q (w 0x2e1624c84c08017 0x308616782d108c9 0x251a617c1e10581 0x3084508494797fa) (w 0x30d605e81569867 0x30de21a83ef0911 0xb5261cc18903d5 0x7aa61dc3a30752))) (q (q (w 0x117a61ec01f004a 0xf6c22e83491162 0xec416783b288bf 0xece1bd847e8763) (w 0x43261fc4cb0a85 0x28045934c41806a 0x117c2ee4b2785a2 0x13842aa445f8bb2)) (q (w 0x311603181e89887 0x1a4a623c5250bb1 0xc842184c498c7e 0x12241ed8c289897) (w 0x17bc28b86c6989b 0x152e2d4854a8d8f 0x76a627c1a309f1 0x10044644c518c7a)))) (q (q (q (w 0x314e27282d49193 0x3156018802f114d 0x2a8a0c9c2690325 0x315e53582f3068a) (w 0x249440985f5105d 0x2c4e22e8b12924b 0x2176249885d0bcd 0x2a9615a811f1549)) (q (w 0x31663eb84010ead 0x316e3d684010f41 0x31763cc87530b0e 0xb741ae86b5085d) (w 0x10d441087f7077e 0x18c0458371022a 0x12340ab84890b12 0x100440887c302b6))) (q (q (w 0x252a62fc3ef07f6 0x31861ae83bf0d6a 0xb741b884350e9e 0x1d642468489024a) (w 0x22c3af875d0012 0xfe40268063010a 0x1d940ab815b0b12 0x31741f78c5f0eaa)) (q (w 0x2a3262fc2b50566 0x2fcc190880113e6 0x18c04581150fd6 0xdc42f4815b02ae) (w 0x1fc4be4c63886a 0x318c125c24b14ee 0x1fec502848d0912 0x16244028497080e))))) (q (q (q (q (w 0x318e3ad87b707de 0x31963e184010ea9 0x31942f2824b18bd 0xacc15a8c5d18c6) (w 0x24012897c8497 0x56c0ac8bad0176 0xefc1f64c5f8b0e 0xd7434088c701a2)) (q (w 0xacc15a888900c6 0x252a631c5e506e2 0x4943b68c67877e 0x19fc48c8c6302ae) (w 0x222c44482dd06ba 0xdc421a8c5f00c6 0x2dc43dc848d0912 0x161c4d487bd0eaa))) (q (q (w 0xfbc62e824b0b0a 0x92e15982b50bca 0x2fcc51a82df18c1 0x1eec3c385e5023e) (w 0x174c4b54b718566 0xc342d581f70582 0x174e246848905a2 0x2fce0458079075d)) (q (w 0x6f460b89b509c2 0xf6c2d581f70582 0x123424485d305aa 0xfec3db45d3940a) (w 0x1e641f785d30f72 0x13b22e9c2b3056a 0x31943db4c5d861a 0xacc3aa85d318bf)))) (q (q (q (w 0x9140f245d38496 0x7f41d741e58586 0x318602981e503fe 0x4c2631c93d0011) (w 0x3b46318c61028a 0x12340ad815901d6 0x5161f78489140a 0x2fc12981871791)) (q (w 0x9a400480eb04d6 0x1e41d781ff0586 0x514042807f0116 0x2fe1f78a05091a) (w 0x22c49e8a7702b5 0xb040ff81fd075e 0x174c1258271017e 0x2fe1f78a05091a))) (q (q (w 0x28520a2c1ad03c9 0x61401541e584d2 0x30ca015c08501da 0x9ac09281f711e6) (w 0x56c0fb81448497 0xac125800900fe 0x123405f8305061e 0x2292015c5d307de)) (q (w 0x10043ae40bf84d2 0xfec408414587f2 0x1d6a0a2c1450eca 0x51440287fb080e) (w 0x174c01580bf028b 0x94e07589e68057 0x2814244830d16b5 0xb4c1d7493d891a)))))) (q (w 0x25ac24389e785a2 0xfec3f544879676 0xfec3b0496b8eb2 0x61c4a14a15901a) (w 0x6f40e48b5b83ce 0x1793 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(5,12550848575),(9,95663820357678),(12,130868802688602808906743815),(21,788213503646752827),(44,16616688715103144019930474951534026758),(51,8301953677456122576942),(65,932356186829086859),(76,673463561990712115465021431822),(79,1121520016837714127),(92,990895282651816076),(95,2039991),(96,85837127663781805736271891),(100,1139548161054310577),(103,14832328853),(124,2535581007247940333295042699133007),(129,279807093454690238819551412241),(130,55919313100224310939861132),(136,995414277253963912),(137,1666400588180938805),(154,1532080),(155,70730646886592248752464072),(162,136354475475033),(163,121508719665298),(165,120956816408724),(166,11585118287070851620893),(183,1819509228529057826),(187,13208413748962376736809),(192,1139548161054744764),(193,10847144912192706764806),(201,136901748514992),(203,16980558059),(211,13355924648406880313355),(212,132506990485680),(217,75564763627949240576262283),(220,9224430485583491711115),(233,8376952110394068705086330764910639),(242,136904768684215),(249,13577348635934796931113),(253,132502896590990),(260,11585118260682304167978),(268,11289668611578937106450),(269,9076640358011872919699),(280,480499473734250616438069772547065448251421),(283,139103322177736),(288,837771247530205330),(293,1013420429359308947),(294,1107986675685179530),(295,135252279746707),(297,135252212498579),(304,1974459),(305,124524082331787358938792016),(309,12282183827),(327,1126003273486254231),(328,137451571470475),(339,1139548157229056170),(344,2596428235151942711924780267995153),(348,7708172398800220013483080171347997),(358,14794739153262386675778),(365,936862535436583047),(370,12027664488512367419398),(371,6937391252185562137352696987500616),(372,16979984541),(374,1974429),(380,1228827),(382,240188176162233725026115518486),(384,1540282755513507862),(385,113808983597131),(388,128108541304966),(393,8006823787225169404044),(395,7969930299079226622057),(404,12175328513094859710474),(405,1058472370229600461),(412,12322848430735546228806),(414,67963555842068352477073370509482319890),(441,16510705851),(442,1812127759),(456,139104932864207),(457,70729872118832601561677962),(460,4612231001815283851289),(470,72846488503903778604712080),(472,1080987069898670224),(473,871548477452536443168008822816),(474,1540282755513507910),(480,1135028616696529052),(520,136903761952921),(524,16711549081),(525,136354476007629),(527,136354476007576),(529,123709823770769),(531,1974333),(557,9298280544711592313016),(558,139103053611165),(559,9335178530960275210428),(560,138553499295900),(561,1107987775264055462),(570,16980590685),(577,21270183513565901648517269677773553696),(579,5111783788617578454625505022427280),(586,194620672491619),(617,124829265653041931548819543),(621,7627077366491404415415201427030088),(622,13282196222757367775272),(623,13282196226605859799080),(632,139105000128747),(649,9113750042583590322314),(653,69293514628535288417087116678217302098),(655,277331515939669829996165791810),(656,1639378441399517260),(657,1639378441600868428),(664,12617973809),(677,131957033476281),(681,1121528814205796553),(686,12618036868861905264719),(700,13724936103172250435636),(701,16779255991),(705,134705007198397),(717,15975159623998677270554),(721,8892375600151817486536),(745,819738701038346299),(747,2974031),(755,233105055793214),(764,14351864145614343323654),(765,1035941727305842822),(766,1747451634491129890),(767,14942159955973048975366),(768,15089733908562725388294),(769,1842027226665910306),(770,235226441149419614742667018254),(771,37783396389402547879116856),(772,3481969),(773,2810167),(774,3547451),(775,227057741840446),(776,1805998429646946338),(777,3350799),(779,3514641),(780,3547409),(781,3186967),(784,3514649),(785,6715263390865646919705),(786,3547421),(787,14499591248083033849922),(788,237503102304318),(789,3187043),(790,229255959691314),(791,3186983),(792,9298280544711256711369),(793,16174776465),(794,3383599),(797,166584602312766),(798,2744623),(799,3547439),(800,9298240000217162956846),(801,11326598117525976858630),(802,3383607),(804,11179006162634902224934),(807,3547447),(809,3383611),(810,2744635),(814,13872496542762679066649),(816,3187015),(817,8855256889683039871030),(818,38689426680334067081797694),(819,9187564045425740357849),(820,14647165200672710262850),(821,3318087),(822,14942313105852063088706),(823,563003285641347104),(824,15052993570294320398402),(825,27808503850348464511860758),(826,247614002861602096447494873094),(827,122408203798455938494070850),(828,9335137988118201360585),(829,3187019),(830,3023183),(833,3481935),(834,3514703),(836,3383639),(838,316941969976585270539126571030),(840,3514711),(844,3383643),(845,16711647415),(848,3514715),(850,2454458798286921186300601679102022),(855,6862837375892594237487),(856,100949254004975754436804687),(857,6715263404610951700495),(858,2842959),(861,3383655),(862,3449191),(863,3481959),(866,9224493565668646207662),(867,37783101309060161110409278),(869,1625854444552126498),(870,3383659),(871,3416427),(872,32342381659918725506785322),(873,309520072839564486373655674928),(877,262474119589653374185372729350),(878,1643868843061608482),(879,9187316319954550644782),(883,9224430485583491883162),(884,2454451367624149564049094705676313),(887,3383667),(888,3416435),(889,3449203),(893,103366736668787293322403865),(896,11585118262331840020509),(899,137451504287898),(900,121510599155912),(903,203967997657150),(904,1085489020191482032),(906,209465555796030),(907,38690238436163497690366014),(910,13892796561),(912,38689205319407381657550910),(913,14020102025499160313916),(914,15200693646216236204092),(915,230906032537662),(916,137454725906634),(917,188574834868286),(918,819738705199775887),(1048,8264925050529462878257),(1049,13892722715),(1050,14832836817),(1051,113813011112078),(1052,11474154063415671570446),(1053,9150621011627119288416),(1054,9335169523212338495688),(1055,3449209),(1056,16779108535),(1057,13909421554458692288560),(1058,13577312604388730871887),(1059,2596448045819348736855267885908000),(1060,7674746351355872551052),(1061,2596448045819348736853068325781536),(1062,13872496542763753201752),(1063,14056995511447220584504),(1064,38689094494810157191938074),(1065,38690090862203211029659704),(1066,38689205319407381120532512),(1067,38689205319405182097276960),(1068,316949223900487379383126261798),(1069,8855473062466563088465),(1070,38689574294822350798438438),(1071,1035947225267167434),(1072,1126036262728073404),(1073,9335178538107839021256),(1074,38689795660254835611516976),(1075,1058448728514674830),(1076,91277699689437103546294314),(1077,1080949679992873053),(1078,235304079048766),(1079,12802319643320634392602),(1080,10268819591),(1081,1835103),(1082,91277847263391892245962766),(1083,136355079839911),(1084,309521583996834513706558095408),(1085,1139543212648366288),(1086,9335178533710799323338),(1087,123709018415257),(1088,16174743727),(1089,2596457946921811380661609713369117),(1090,132506252411087),(1091,13892968602),(1092,819733752497750062),(1093,11745247375),(1094,6715272446999947296814),(1095,3514721),(1096,132506252411081),(1097,3449143),(1098,38689205310397982976507930),(1099,2842939),(1100,3416379),(1101,3121499),(1102,16912449631),(1103,86322065850502),(1104,10537361542),(1105,1548472),(1106,184),(1107,247613398103517356856889901090),(1108,1139534415615631567),(1109,139103322177743),(1110,20771641895413477735266988153133924386),(1111,139103322103961),(1112,139103322218696),(1113,1941692),(1114,139104999932092),(1115,16980590812),(1116,1040432131049119914),(1117,1139534411051294806),(1118,139103321661535),(1119,3481903),(1120,113809252540550),(1121,3121455),(1122,123709286916303),(1123,3449175),(1124,316949224343168704206558650393),(1125,2596448045819238029366477877346326),(1126,139103993299101),(1127,38689574254288855445921854),(1128,38689094494803559316766734),(1129,100615582810248),(1130,12654745684133082873870),(1131,2810191),(1132,2072751),(1133,1116992769656299574),(1134,1117015865104736310),(1135,2892119),(1136,3416445),(1137,13893066891),(1138,8301854572422441320502),(1139,12416393279),(1140,851282044666724406),(1141,113811266068650),(1142,9224218816400871252138),(1143,113812004028550),(1144,14315123807345938333762),(1145,2072752),(1146,1139548161323139260),(1147,96217066496138),(1148,16980558011),(1149,11745312907),(1150,10336018579),(1151,12550611091),(1152,1532088),(1153,1139548157229023386),(1154,6420115509326666539037),(1155,12550627462),(1156,1058448728581857446),(1157,102816082477195),(1158,28714165183879959147659286),(1159,18136064257745605194104854),(1160,11584834534455804092442),(1161,3383631),(1162,2892111),(1163,68010231755555856700014646),(1164,3416411),(1165,2842967),(1166,3468402265407464456218),(1167,1558297154291425306),(1168,9298172437973059895374),(1169,1121524407836917846),(1170,138555109933185),(1171,136355549806721),(1172,1117015865105063990),(1173,123153624596526),(1174,123708951339183),(1175,1974460),(1176,2072817),(1177,1135039057694302232),(1178,1499289),(1179,1013426478284120262),(1180,137454725587098),(1181,123707340300424),(1182,134705812611288),(1183,1085491219147382950),(1184,1053965465020031072),(1185,1117025214578606256),(1186,132505715417264),(1187,138553498763357),(1188,1112523810551546008),(1189,12765570287955020832797),(1190,1040445877024571527),(1191,316950433158366405036788400176),(1192,3039547),(1193,8634008580482332213386),(1194,1053956125546889354),(1195,837755303000883335),(1196,207265727135794),(1197,41377211416037468693662091008738115606),(1198,10537320595),(1199,15200693644016407478328),(1200,2028448957264014187361744988487686),(1201,247607957051741242705001398278),(1202,2170465435547780508135207559380998),(1203,13873000952519625441336),(1204,10335928343),(1205,927825092632322126),(1206,35062464758535447755767830),(1207,91277847263391892178780174),(1208,10335936647),(1209,135797739929686),(1210,3121521),(1211,936862532081139847),(1212,1666400589724663858),(1213,235226743528457478738983337998),(1214,11745411214),(1215,11437260581316170539030),(1216,9150422825756194070571),(1217,1507389),(1218,132505379938511),(1219,3122240455364105195389349438561857214248787978),(1220,13208332681418425950255),(1221,37782916841614473863487517),(1222,13892763783),(1223,113809521000586),(1224,1126029114626760843),(1225,1112518315744649355),(1226,1126029114626883693),(1227,1126029114626662539),(1228,111225898279992692725637137),(1229,9335178533710799323306),(1230,1058448728581857422),(1231,2072760),(1232,2072633),(1233,1139548159443116093),(1234,153522700935649406041897353242),(1235,684613669585625143),(1236,136905774252086),(1237,1666385743700254775),(1238,16712130787),(1239,1112518313127649463),(1240,16645005529),(1241,3481963),(1242,12685009038),(1243,8486322025257252348046),(1244,9224430507025982152843),(1245,13355929156954310008879),(1246,2974007),(1247,38689094494810157191938090),(1248,1085497268072218825),(1249,12550586502),(1250,13652184952591946137650),(1251,1085491220020134095),(1252,126457730097302),(1253,13892788359),(1254,931003754997875986706373214264),(1255,1139548161054572731),(1256,100615448510598),(1257,114852675792884724251983932),(1258,111225898334040836727767088),(1259,114363102478511),(1260,9150670557827942711496),(1261,134704738697416),(1262,128656552321179),(1263,1085497267669557424),(1264,136904298930380),(1265,8154438278260954095758),(1266,12013715603),(1267,1080981022584717456),(1268,113643749955257344492765209),(1269,75264709168105197135397064),(1270,129204361674891),(1271,27808503850348464511860761),(1272,1914089222441615402),(1273,237),(1274,113813011087535),(1275,1013427025824710702),(1276,9076834012796386697350),(1277,2028404386284037923460473700827142),(1278,995412079573180603),(1279,136352059801752),(1280,132506252378321),(1281,10335953035),(1282,15101264077),(1283,136354543018136),(1284,1687647),(1285,10403078286),(1286,1204366),(1287,1507505),(1288,15101296841),(1289,1139548160517677269),(1290,8634085116382599127127),(1291,136355549880545),(1292,12483027002),(1293,85767678812187),(1294,15435874399),(1295,11677720622),(1296,10201325592),(1297,16107044959),(1298,119310837670022),(1299,12654745688531666354198),(1300,123708816728209),(1301,38690238458673798842925112),(1302,38689205319407381657403424),(1303,4722789871817656352794),(1304,8634053621978312048841),(1305,563003285238792254),(1306,247613398214211335395356065798),(1307,1108012515953549478),(1308,1507473),(1309,792729753094414482),(1310,13356005721448725102666),(1311,1121528813870252208),(1312,247614305056154502556540813318),(1313,123709622419609),(1314,16175136976),(1315,1558314197057093658),(1316,114363102093451),(1317,132506722107537),(1318,13892763793),(1319,871548476862227118711013711904),(1320,16980050077),(1321,228707009282110),(1322,9335183040059004477638),(1323,120958829699220),(1324,38689094494809606832078874),(1325,38689094494807957900247062),(1326,316949223531480426020239458329),(1327,114363102478471),(1328,31133308239327159911006222),(1329,2150183031385254387290908018622474),(1330,1163291),(1331,1441849),(1332,15975159621249294188566),(1333,1035942277397692616),(1334,316949224343254281396377288766),(1335,9076834013346746745006),(1336,13208413754460270772294),(1337,247614305056168015007240699910),(1338,2072625),(1339,12282159242),(1340,9076843046387410649288),(1341,10067517575),(1342,74962477695182193261347014),(1343,871548477452536443168008413201),(1344,1126029664985899051),(1345,8671005666267071373512),(1346,1108012515215065193),(1347,316941969902780279295553617942),(1348,222108463186019),(1349,102266258841655),(1350,9224435015574619799756),(1351,1540241),(1352,13577744960948678754352),(1353,1013431426153545928),(1354,15101239504),(1355,132506990280809),(1356,221199),(1357,100949475365906288218857546),(1358,1121528814205984976),(1359,933445479859612890221874217042),(1360,1121531563521802423),(1361,1053956675907190982),(1362,38689094629925842594422813),(1363,139105000128732),(1364,38690238400127002747559965),(1365,13355827335),(1366,16617114724944771795730637837180223498),(1367,120956816359563),(1368,1441949),(1369,1058460275534053515),(1370,190773858123838),(1371,8117522241875204046988),(1372,38690238436155800303394845),(1373,1058449279075926186),(1374,9335178533710799249612),(1375,16174743697),(1376,1974456),(1377,783679667449479193),(1378,499761),(1379,466993),(1380,16617114724944771758837132096971137030),(1381,70730683775575143115473031),(1382,102814136254598),(1383,2028456387322359833842423351681047),(1384,16980050096),(1385,27808540869951695685369878),(1386,38690238436155800974508092),(1387,13893157003),(1388,132506923630768),(1389,1540153),(1390,1126029664987136187),(1391,6530931090557260931118),(1392,1126003273486483626),(1393,137451571470518),(1394,16779256039),(1395,4828247463051697865716831886419456869456289802),(1396,9224457533572756652236),(1397,1139547610023698649),(1398,14905514211440370974754),(1399,16175169744),(1400,100067436912699),(1401,1163287),(1402,2028456387322359833842423351623686),(1403,247614305093061503154592694290),(1404,1532079),(1405,13318999627365622546498),(1406,316946805790553202896428195902),(1407,96218408689806),(1408,20771641885508748347590385332159676450),(1409,127007486197895),(1410,139104932864208),(1411,221207),(1412,114363102445713),(1413,12617965721),(1414,9335178537559157080281),(1415,74962477695182193261486278),(1416,114852675792889122701271132),(1417,1139544861982654621),(1418,114852675792886373922201692),(1419,1108012517094400166),(1420,132505110978665),(1421,74357461319984127709397126),(1422,936852638154236046),(1423,1126029114627145915),(1424,132506252443860),(1425,111225898334040836526440525),(1426,15200693644017212915800),(1427,132506655137993),(1428,1139543212648308937),(1429,2028456387322359833842975590596626),(1430,114852675792881974466011165),(1431,136901815623856),(1432,9076843046387410452654),(1433,9076635854412245549202),(1434,9076838518045885481095),(1435,1121531563520761913),(1436,9076843046387410739406),(1437,9298280544712330551512),(1438,9298280541963484373208),(1439,9298280544712934490313),(1440,1139544860908814513),(1441,3039575),(1442,16711647385),(1443,1121531562716496025),(1444,4722888954308798857278),(1445,114363102011463),(1446,139104932946151),(1447,1116992771535577142),(1448,123709890822301),(1449,1666400589724794962),(1450,16979828793),(1451,1139543212648317134),(1452,114363102478481),(1453,74962293209700666021634218),(1454,97318456918062),(1455,27808503850348464511885334),(1456,6715258910908740976686),(1457,132502896591014),(1458,38689205292380282576674842),(1459,1108013067185733731),(1460,8486322025257252274310),(1461,12550643854),(1462,114363102445743),(1463,1286289),(1464,2029493051434371985896256970024187875702226958),(1465,1112498521582657670),(1466,8597119583838369095820),(1467,1126003273486385299),(1468,74962293182699961126068424),(1469,936862532349649030),(1470,1896072624640639014),(1471,1666395640378646583),(1472,623997044508981743849286828232),(1473,1085481323207401670),(1474,1053969871657287846),(1475,309521583443378121908913643542),(1476,15975159617400802197518),(1477,98416425255046),(1478,11437260581316170539046),(1479,11179006164834193850394),(1480,8634085135073625366571),(1481,609136019426047986247255867535),(1482,2089335797133173826437219128328202),(1483,1666395639304904759),(1484,1126029113016270957),(1485,14056995507048368701488),(1486,1062978720112394410),(1487,15975159617400802197542),(1488,29922832677008415867879430),(1489,16174768312),(1490,2454461270237289785965214901272610),(1491,299616854276976882329386811426),(1492,1108012517093924999),(1493,13577853047339735679024),(1494,100065759912075),(1495,8486511180284925698087),(1496,9187586566722344992934),(1497,123709555335325),(1498,10268893322),(1499,1228815),(1500,1130528314731618442),(1501,1013429227130282184),(1502,4783645972654636619433760449874160146444328970),(1503,11208343687),(1504,113810661851274),(1505,1013431426153570446),(1506,15101190289),(1507,13892722783),(1508,9150670531986265079983),(1509,9335092956520846581959),(1510,132505111339184),(1511,132506252337328),(1512,9076852054136756551854),(1513,66797763764710626942222392),(1514,1121520017039106255),(1515,136903963304031),(1516,57),(1517,126458401448070),(1518,10537255051),(1519,100949106390486919353589774),(1520,111225898279992691517685777),(1521,12550643862),(1522,1126032413766205610),(1523,100949475338883040650280974),(1524,12282183833),(1525,11745304711),(1526,1040455772025577638),(1527,71333338764784021524627473),(1528,12802463769505168965646),(1529,8855378519866314449039),(1530,74357461319988526896693382),(1531,38690238436155800638939165),(1532,6936818044912077586578),(1533,1080977166776803345),(1534,138548934877277),(1535,1008891537675518010),(1536,1117025214511497392),(1537,6420169582762187407393),(1538,6862891440531216744481),(1539,1085495068646342832),(1540,299615645461932319828600889361),(1541,41210936217157392798244675861810184238),(1542,1008908581582118970),(1543,1441963),(1544,11812593830),(1545,1139543212648366256),(1546,136351858475071),(1547,1035927981665935530),(1548,12322906978080524984390),(1549,12322906978080524984334),(1550,1013422628717961364),(1551,9799082127),(1552,138553297805468),(1553,1134986279055695888),(1554,299616551934913580619765579808),(1555,1540267),(1556,1135030815652741276),(1557,6936818044912077586583),(1558,100067235774527),(1559,103365838463119),(1560,1035927977034801206),(1561,138553566240924),(1562,12013748371),(1563,15100256345),(1564,1040428282691043463),(1565,123709286916241),(1566,96768768532615),(1567,111225898316026438285582384),(1568,7969898747490334834833),(1569,1121528814205984944),(1570,96768768688143),(1571,9335178535360469491900),(1572,2810159),(1573,12765628835850359529498),(1574,1135041811373031580),(1575,13355929156955920621615),(1576,12359597778953730048014),(1577,1121524415823773900),(1578,2028448957263792763382466160500745),(1579,70730646945139593865396358),(1580,9150422813659485626426),(1581,1116988371072565273),(1582,136355549880529),(1583,1116992773347287094),(1587,12765570287955356377117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521673,get4 s2521673 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521673 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5418681e518b5 0xfbc4fb8a05091a 0x79456187a283cb 0x178c2e9802b0ea6) (w 0x239c452402b856a 0x174e0fb82c283cb 0x2242015c1e50055 0x159a3a9c2cf1486)) (q (w 0x2b0e1df83011686 0x20de1678333106d 0x2d0e3e0837b0f69 0x24e22c1c3db0b05) (w 0xa45b949398b6e 0x22f645e887296e7 0x154a4eac5ef13a9 0x17b43914397872e))) (q (q (w 0x1c8e2f789d28aa7 0x2a824e9c46d0601 0x39c53d4aa18b0e 0x1ac623786b098b7) (w 0x19e22aec46f0ab9 0x21cc32046798616 0x2e860b68ba08c83 0x24da1d9c5f70765)) (q (w 0x16cc55e493785a6 0x2cd60028b34957b 0x1992531c2c714c5 0x16dc58f466588de) (w 0x278e1ea89e2963f 0x28aa536c5f314d9 0x11bc3684a2b8bda 0x2bf62fb8afc8da3)))) (q (q (q (w 0x3e2630c5851661 0x127458040f988d6 0x22b624f88ac9603 0x120a5cac1671729) (w 0x21cc60544838bde 0x26607a80989817 0x1bea07ac5f304c5 0x11b41da426388d2)) (q (w 0x1bee2358be6876b 0x2c421d9c46b0765 0x162459a4b118be6 0x6ce00381b2966b) (w 0x233a57ec46b15f9 0x17c444148cf88de 0x2476236891c9107 0x254a530c47114c1))) (q (q (w 0x11c40e94be78116 0x134e23684d283a7 0xb741be806b06b9 0x114321446988d2) (w 0x2b406c82270432 0x159c2b0842f085a 0x179424983bf13a6 0x1a0446383b481b3)) (q (w 0xb0a10cc5e506ba 0x1e640ff8227982a 0x190e2c682b3056a 0x1e642e9858d1829) (w 0x86260ac2b3056a 0x16144d487bd05ba 0x18c0158c150f86 0x305615982b51112))))) (q (q (q (q (w 0x7bc0f18a850a91 0x15c45b841e38bc6 0x1f141df84471572 0xb04155876d055a) (w 0x1b842f285e303c6 0x1ef416c82d70156 0x18c445821905ba 0xad43cc88890056)) (q (w 0x13fc24c4a858566 0x7fc2708555097a 0x1ef42f58a850f82 0xac10c82d705ba) (w 0xad43cc888900c6 0x2a1615987b70566 0x89a5b8c4470aa5 0x1ef432187c103c6))) (q (q (w 0x1edc10c82d705ba 0x1b840158a850f86 0xad43cc888900c6 0xaac15f41e38566) (w 0x78e60a81e28433 0x7ac473802501dd 0x56c0ac80bb0586 0xad43cc81f7044f)) (q (w 0x78e0f186438566 0x28d2542c9b50581 0x3441f48c15876e 0x1a243dd87870056) (w 0x222c05582df05b2 0x1794031835d06b6 0x89c44481e31226 0xad43cc8af10f6e)))) (q (q (q (w 0x11044a54c638566 0x4943b68a35182a 0xb7c0558c6302ae 0x1edc1ae835b05b2) (w 0x89c03188891116 0xad43cc85e515e2 0x244c15987bb0f0e 0x12b20f1c1e30d32)) (q (w 0xc4ab42278926 0x255e28c88a69117 0x198e0fe81ff0cc5 0x12de01484b70321) (w 0x1f04578cbcd0581 0x1e4331873706fe 0x78c1b886431112 0x78e15982b50f32))) (q (q (w 0x1232159c37115e1 0xb74257464393c2 0x2982631c6bb182b 0x231c2ae4a618642) (w 0x10bc44a869d1016 0x22562f285e3077e 0x95413485990f59 0x14cc44187ae98cb)) (q (w 0x2a5c2cc48838a2a 0x120444186ab107e 0x239c1348c030f5a 0xac2f285e304aa) (w 0xad43b582b303c6 0x88c002818e8567 0xace15982c28447 0x13ac441c2690585)))))) (q (q (q (q (q (w 0x79c2aa81a9030e 0x13ae0f181bd0392 0x300e3fc82dd1045 0xaca275c4eb0581) (w 0x19a159c4eb1562 0x9a45e68a07074e 0x178c16182c111ce 0xe9e27581e3056a)) (q (w 0x13ac1d382b30f45 0x49413542b3856a 0x13ae44181e2874f 0x28ea441c26908c5) (w 0x141424c4a3b80a6 0x12fc58b84ec8a0b 0x208c265882e962f 0x31ae03f8bdc98d3))) (q (q (w 0x55c0ad804d0011 0x12342e883c098db 0x92c50383af0916 0x1fb463180f48783) (w 0x20ec40588110ff6 0xb042f583c1101e 0x272412381710056 0x239c6368157024a)) (q (w 0xacc2758185030e 0xb0c122815b00f2 0x2ff2123c1e31822 0x223c23d82ad0556) (w 0x178c26585990e1a 0x200a1e0c2c10bca 0x17462f287f517be 0xf044028bdf0fed)))) (q (q (q (w 0x272401585e50ba2 0x13ac0c38255048e 0x9140ad80630566 0xf0660881e30586) (w 0x1a9c23d82ad128d 0x17942f183c11226 0x49412384730056 0x9140c28c6d02ae)) (q (w 0xb0460881e30586 0x58421e88948783 0x1d7c3ff87f10ef6 0x11cc4e4802b0782) (w 0x55c0928115048e 0x6140c388e718da 0x78c60882c3048a 0xf0603c815a848f))) (q (q (w 0x20ac3fb837f0e96 0x1c362f188588ba3 0x21665038a930915 0x71c160424b8496) (w 0x1d2444ac079014e 0x1fd4125880f06fa 0x92c3f6491386e2 0xb7412587fa9527)) (q (w 0x225439e4a939526 0x1c34549837b071a 0xac63689130996 0x9541b8818502e2) (w 0x9140c389c90ba2 0x91c0f18c110586 0x202a2e8c2b309d6 0x244c3f8824b06f6))))) (q (q (q (q (w 0x27244738c6d0ba2 0x91c1b882c3048a 0x61c0c284eb0566 0x19020c2c1e31822) (w 0x61415a85bb0566 0x19c5e98a10848f 0xb044738295140e 0xac2f182470586)) (q (w 0xad427581850f5a 0x91c47987ae848f 0x154a0c2c2b5030a 0x299c0c2424791c2) (w 0x17f431589c4830b 0x27542e482730452 0x128c15a87a50f0a 0x92e2f1818503de))) (q (q (w 0x1eba159c2551305 0x238412582b51342 0x182426b858f0dde 0x11ec35486a70d5a) (w 0x92e01585e30bca 0x2e92275c56f0c05 0x252c21883cd0676 0x1e743d287850bca)) (q (w 0x1a643b5811f056a 0x1aac41f85950d4e 0x11ec35686090a8e 0x6140f7802b0bca) (w 0x255a2e8c2b50bc6 0x16cc3d4856d0ade 0x1ebc2e882af0bb2 0x92c2ca8569115a)))) (q (q (q (w 0x1e943c284d709aa 0x1aac41f82b50f3a 0x1ab430485470a2a 0x7bc01585e508f6) (w 0x1902125c5e3030a 0x92c3d686df133e 0x11cc29c82b504e2 0x239c1ef80cc8497)) (q (w 0x1dac52881510172 0x190421a85df087a 0x92c0e081c3038a 0xad40c2847315be) (w 0x238458840b98a72 0x2562125c9d50dc6 0x181c2ca8273077e 0x1eb412a802b0ad6))) (q (q (w 0x19c50884350f42 0x78c13488e7140e 0x2952139c2b50bc6 0x160448e85d905ae) (w 0x1ebc22c876b023e 0x19c508843504e6 0x239c13487a1140e 0xac0e081c5057e)) (q (w 0x13240f18589030a 0x178c05c87a313ee 0x16e42f540b9856a 0x61405c8b5c8adb) (w 0x283c0c240b9856a 0x178c56f85488ba3 0x2e415a818503de 0xac2f18c648dbf))))))) (q (q (q (q (q (q (w 0x2412386c2b503c6 0x1bac44784810402 0x178c3d58adf0dbe 0xad40c2802b0bca) (w 0xd9c5dc8b0e8dd7 0x12342f5830715ae 0x1e7c503837100ce 0x18245f087a30a92)) (q (w 0x1c2c39a87ab0dd6 0x9a438682010406 0x7bc2f185d111ce 0x2e40f18589030a) (w 0x1c32375c2b50ed6 0x1b7c52886e5107e 0x1bac05c87a30c82 0x1eba05cc2b50f56))) (q (q (w 0x19c508845904e6 0x17444738269140e 0x1bac0f185e30172 0x2e60c28203056a) (w 0x134a139c2030309 0x10d41b8879f0056 0x1824508854917c2 0x281c381870b00ce)) (q (w 0x132c39a8c0b0e1a 0x9a43d682010f42 0x178c2e8825511ce 0x1e9c0c281ef03c6) (w 0xad413987ab0172 0xac0fb81848057 0x1d041bf87ec8057 0x61614d85528173)))) (q (q (q (w 0x17ea0f1cbf5098d 0x1fea139c003065e 0x15ac40342b593a6 0x1b7e19084fc8ba3) (w 0x64a375c3710d61 0x16d447a41938406 0x1cd61df85608e1b 0x60629988610301)) (q (w 0x1dae203844d1849 0x20b23c2c37113a9 0x111c3c0479f8ad6 0x1e9e2498a708f4b) (w 0x164a3d4c3db1701 0x10ac2b347ad8996 0x17942f18a7e8f5f 0x1c8c4ba89d4912b))) (q (q (w 0xa8c095828a915b 0x23ce2da85d88257 0x23ca47ac5b70a19 0x10044e948f390c2) (w 0x101c1c6884a920b 0x942425c5e50bc6 0x155a128c021003e 0x91c37145358a6a)) (q (w 0x23ce0e288f2848f 0x154a489c1c50a19 0xd7a4abc5ed0e2a 0x21ca4acc86d0d0a) (w 0x5ec3da4975891a 0xac3cd49838fe2 0x16cc4cd49c98026 0x29562da828c9337))))) (q (q (q (q (w 0x1f2a533c4e11661 0x29863e987d114c2 0x1fb2538c0db121d 0xadc3d84a7f8642) (w 0x26f411c4a938056 0xadc249817b189e 0xa9452a49bd8426 0xcec1e68afa94ab)) (q (w 0x158c17d819b09be 0x12b425884fd0ace 0x124c0d189bd03ae 0x192c4d986bf117e) (w 0x84c11c86470de2 0x79a4dec2b702f6 0x1efa56fc171033e 0x1cba57dc7b10346))) (q (q (w 0x2e325aec16302c2 0x306c3da4b818056 0x18f41ad4b8d8f7e 0x2e7c314463d83b2) (w 0x2e9605a8566973f 0x179a5dcc39f0ab1 0x258a5e9c02b0bde 0xfe0ed81d7007e)) (q (w 0x8fa428c02b10a1 0x2fd601580ad0422 0x12840ca822b02dd 0x8ae1df8b96832b) (w 0x193c2c984a71701 0xac30786290e06 0x15f44c2887a894f 0x16b449e85ae8afb)))) (q (q (q (w 0xda2d7c5e9082e 0x207204ec30f013a 0xd741ad82dd0642 0x2e5e0bd881c927b) (w 0x302e0ed88750f7e 0x306e24485cd1899 0x290a612c517189d 0x318e3ba8c4d88ae)) (q (w 0x1f22632c1fd0581 0xb6a636c02b0016 0x253a16dc8c5010e 0x10c24a7c5ef06fe) (w 0x84c3db486f90de 0x1126224866c98df 0x29b2638c56b0b8d 0x227c0ac4c738ad6))) (q (q (w 0xa3e1478156913f 0xe045914c758252 0x293e2028a4e9647 0x31c2224c44b0891) (w 0x3c0c1444b8a2e 0x2e020c1c1d703b2 0xe042904c7182e2 0x180a290c5490a86)) (q (w 0x171a63bc25d04b2 0x150a2c7c5430b1e 0x23f263cc5930b7e 0x18bc0c14c7b824a) (w 0x17445bf41838bfa 0x1de03b894c8c5f 0x31f62a385c308fd 0x13e263fc07902b1)))))) (q (q (q (q (q (w 0x10ec23f4c819366 0x32165d481e29907 0x280a643c5d114d9 0xa8c63a4c89824e) (w 0x6fe0df8c4298eb 0x322e28b8c8117a5 0x18a2646c3ab0aad 0xe74246459b8b36)) (q (w 0x12242298c3a991f 0x290c649c48d1923 0x16404b4c959452 0x394092815280b3) (w 0x172c279843082a7 0x32660b881e6992f 0x31f264dc1f71561 0x21b41c68609111e))) (q (q (w 0xac43987fb17a6 0x6f464c4c7d8bde 0xb0416182550472 0x17bc1c68c829933) (w 0xe3422688549907 0x32762f788730ff6 0x1c0264fc0d1121d 0x32643ba86471132)) (q (w 0x1f2c109802b1562 0x290a64cc7b703ee 0xc3c2ac4ca1871e 0x840c84315862a) (w 0x3296015860e9947 0x329e015827514b5 0x15e2654c43d1295 0x84c3e54cab879a)))) (q (q (q (w 0x139c6034cad8f6e 0x2c84206848889cf 0x21cc0a28852980f 0x32c60918a58995f) (w 0x2442659c3d902a1 0x103c61d49118056 0x214265ac4890916 0xab44034cb78426)) (q (w 0x32660fb82c11932 0x214265cc3711539 0x18a4327821117ea 0x68430042118056) (w 0x9ec0bc80ad0d72 0x2e044bf8911092a 0x1e2c3ee862f0426 0xd3c16a4bf58056))) (q (q (w 0x2dfa4a2c557128a 0x31842d584910ad2 0x2dfe3db84e10cce 0x259a5bacb750ab5) (w 0x19240ea4967907e 0x19261028bb883ab 0x2ee612e81730471 0x271265dc5170a85)) (q (w 0x5cc4fd49c5832a 0x38a65ec1a102f2 0x186c0eb8a5b02f2 0xafc2fe81ef04aa) (w 0x82413d82950582 0x18a431f8a531132 0x10ec4ab42098056 0x1ff405a820904ee))))) (q (q (q (q (w 0x18a43278bb90f16 0x84c3fd85f110e6 0x129c24a42098056 0xafc2fe82550c56) (w 0x24440d182950532 0x2ee432e820914b2 0x193c381862f0aca 0x18a430788990de2)) (q (w 0x20142e8821314a6 0x1edc015878b0ffa 0x21cc3e58c990f42 0x82640387fb0be2) (w 0x145440182031885 0x129e3ff85cb0e46 0x26fe01581a3137d 0x76c11f806312d1))) (q (q (w 0x5e40b9896292d3 0x193c2e4857312d2 0x294c31488bf11c2 0x7bc176880317a6) (w 0x10ec09181211562 0x1e2c3fe87dd1436 0x45410985f10056 0x21cc42888730ff6)) (q (w 0x25a610987fb0be2 0x80439f816518f9 0x200c0f7826d0eb6 0x1dd417682c1057e) (w 0x8244b482950536 0x1e843db87cb0ff6 0x8f2104c8071932 0x18c06881db158e)))) (q (q (q (w 0x8ea4b4c15902ae 0x18c0ed4c7d84aa 0x2692660c15b197f 0x18c0ea49a58056) (w 0x45413b827502b2 0x263c50441d58056 0x55c0ad804d024a 0x179c11e80d104eb)) (q (w 0x9de31c88bf1126 0x114c22b88c50c85 0x2824661cbd7131f 0x1cfc0fa89d4998b) (w 0xdc41d083a31006 0x10d4244848b13c2 0x194c3048713094e 0x2782253c7a10cb2))) (q (q (w 0x331e245848d08ae 0x2144327811512d1 0x5ec664c02b0c52 0x56c5328c9e9997) (w 0x7d45e78802993f 0x1ec0ed873f03de 0x332c5048c9f00c6 0x8fa665c17b0056)) (q (w 0x22644498911160e 0x332c666c6370c72 0x1edc109802b02f6 0x17b41098cc8999f) (w 0x10a42b24cc9900e 0x4544b486470de2 0x56c0f78cbe8853 0x243c12a80d10586)))))))) (q (q (q (q (q (q (q (w 0x33242148969934a 0x10a62e882130056 0x68412c80b51741 0x9ec5fa862f0aca) (w 0x214444c86f10c9e 0xac4df8a530c52 0x174440385ed0426 0xb0a05ac17302f2)) (q (w 0x195c0f7889318fa 0x2fd6015827b12f6 0x1adc12c849512d9 0x4842fc85ff0bfa) (w 0x18c0688bf50342 0x1f7408a815902ae 0x2fd6109878b0ffa 0x1c4c2b284250aa5))) (q (q (w 0x244432b86530de6 0x269a212c21317ea 0xfbc5008595081e 0x145c244848b1006) (w 0x1c4c2a985c7086a 0x9ec32b8653107e 0x17b4109802b0346 0xac6668428934f)) (q (w 0x109405a44298426 0x269c214817902e6 0x201c2f687b7199e 0x200a05ac8050ba2) (w 0x28241f784cb110a 0x1c0c31485950b26 0x5ec5c086450c9e 0x280440144258056)))) (q (q (q (w 0x1234301845309ae 0x12541f786b90912 0x18bc2ca85930346 0x226437887030502) (w 0x2e040ea86470c8a 0x84c015878b0ffa 0xb040f784250532 0xa5456d829b0eea)) (q (w 0x75640385ed0ba2 0x68c52d8b0714b1 0xac387862f092a 0x10a640385ed0426) (w 0x68c43a8a991219 0x25b43258495117e 0x10a413a80d10476 0x7540b986030d72))) (q (q (w 0xb043ba81ef084a 0xa5414d829915b6 0x20142f685d1016a 0x201c015878b0ffa) (w 0x333205ac7b70426 0x1f2a0eac2130056 0x200c4b482ed1436 0x5ec0ea8ccb0bde)) (q (w 0x1edc10988070056 0x326410487cb0f42 0x286c12a89a484eb 0x76c0f78ab10586) (w 0xac0ea8c9f00c6 0x271452d44258426 0x55c2ff80d10d6e 0x45409081230de6))))) (q (q (q (q (w 0x1e2c3ee88510e4e 0x10a60bc82130056 0x1ec4bd81f50e7d 0x2834098462f80c6) (w 0x684317870f82b2 0x159c1e285ff0076 0x180c0b786b9092a 0x2dfc2e488030ae6)) (q (w 0x195c32986f30e26 0x10d44c787750e02 0x20042148a0917ae 0xac3c587fd0fba) (w 0x5e42c689730426 0x9d43ff842502e6 0x1f2c4038209016a 0x15ce64c87a10f6e))) (q (q (w 0x15cc0d184a704f5 0x1edc10988070056 0x1e8410480b504ea 0x1222253c7cb1932) (w 0x12fc24c86671676 0x129c2f788031246 0x1ffc4b9842502e2 0x16343db880704ea)) (q (w 0x8243e587a1016a 0x330c3f542759932 0x193c0ed862900d6 0x9de0158b8104ee) (w 0x1b842b185bf0a8d 0x17bc393860f0de6 0x331c1b88495198a 0x1094277856c884b)))) (q (q (q (w 0x5cc4b985fd0c56 0x17bc39f827702f6 0x95417688030402 0xb0415f877503de) (w 0x9d414a829b0532 0x82410980b50b1a 0xac3c587fd100e 0x32643d087b70f96)) (q (w 0x8266098802816b 0x9d62b18cab0acd 0x18ac13bc6ff092a 0x32c2212c5fd0c06) (w 0x159c05885ff0342 0x129e0158a530de2 0x15ce11e825515a1 0x7bc26484cb0411))) (q (q (w 0x3400a81db095e 0x7bc1ba85728413 0x68c13f81d703ba 0x8244b145738056) (w 0x8e411f81a104b2 0x1ff43ee827b1772 0x84c0bd802b0f16 0x193c35e85731002)) (q (w 0x1c9c10888990c7e 0xac0bd8a530c52 0x76c0f78ad08413 0x2e0411f825506ea) (w 0x15ce01582130423 0x5bc24a856f0ac5 0x2d5452d45bf8d6e 0x17fc08b80ad0eea)))))) (q (q (q (q (q (w 0x6842b981790b7e 0x24444df827b1772 0x1bc431f864f0426 0x82452986291132) (w 0xac3c587fd0fba 0x32643d087b70f96 0x20142fa8873016a 0xba450d42098ff6)) (q (w 0x2442174c1db03de 0x18fc32782130422 0x5ec52986291132 0x200c2fb87b70056) (w 0x84442845739262 0x17dc314864f0c7e 0x13c2108c2130056 0x16cc24885630ad2))) (q (q (w 0x14545d5462f9002 0x734317850d097e 0x16cc0cf821102e2 0x1bc4370880104f6) (w 0x294c30789bf1132 0x15cc3ff89730426 0x21cc3db87cb0056 0x17dc64c87a10b1a)) (q (w 0x2d410489311006 0xdd40ee41cd8ff6 0xac314863f14b2 0x193c56d8b808413) (w 0xac40285f50c52 0x19841724211852a 0x14841bd83870dae 0xb962fb84af0a92)))) (q (q (q (w 0xfc32880d304c9 0x3417284cf0c22 0x14c4114817b03b6 0x8fc12a82090346) (w 0x193c35e86e11702 0x18a4393860f0c7e 0x163449888030bee 0x1f740bd82130422)) (q (w 0x1f2c015878b0ffa 0x16ec64c87a10f6e 0xa543fd8873016a 0x8440e6403f839a) (w 0x1f2c3db88730ff6 0x197c08b829e8423 0x8b432e80e284cb 0x42fc861d0bfa))) (q (q (w 0x1ff43ee897f015a 0x20fc314864f0f16 0xacc01585f50e4e 0xac2fa8a590246) (w 0x13ac35c40018426 0x129c05884950aca 0xac52986f10b7e 0x2b456d8a5a815b)) (q (w 0x68c0d085bf0bfe 0x5e40b982130002 0x17d452986f10422 0x1e2c3fe87dd100a) (w 0x1e843db87cb0056 0xa543fd88731932 0x9da000c03f039a 0x3403840e38d72))))) (q (q (q (q (w 0x76c2a4837b071a 0x184c3018199033a 0x8240d181a101c6 0x1ff411c823f0452) (w 0x18fc52986f10f16 0x183c37086290c9e 0xb02006c5f70056 0xdd40ec807183de)) (q (w 0x1ff430140e38056 0x9945d041998f16 0x1bfc13a81230c22 0x38c65382290332) (w 0x1edc3c587fd14b2 0x1bc42c682950b76 0x294c63786290c7e 0x2c44bf40e38056))) (q (q (w 0x125435c86010452 0x109411685630aca 0x5cc07181a30342 0x193c637800d02f2) (w 0x1f7452986290de2 0x1f2c015878b0ffa 0x73443985bb0f6e 0x32643d0803f0b1a)) (q (w 0x449888030bee 0x155a000c7fb016a 0xeac245400d8a4a 0x2c62ff85be807f) (w 0x200a071c3d51289 0x18c17441998406 0x736015811502b2 0xa5415f88bb04dd)))) (q (q (q (w 0x22fc31481cd134a 0xac11c864b0c9e 0x10a2104c7a10f6e 0x2c2108c17b137e) (w 0x296443a81a1015a 0xb04031811503de 0x34414a815b02ae 0x296c10886f10c7e)) (q (w 0x1fac2378a530c52 0x1e2c3fe87dd115e 0x5e40bd88050056 0x2c1c42840ad82e6) (w 0x1562058c02b14b6 0x29d430242118736 0x56c0ab8063022a 0x195c449823b01a2))) (q (q (w 0x9963db802b04f6 0x8ec2df80d30bfd 0x2bb2069c8930de6 0x24440908bf50bfe) (w 0x68c0d080d30cae 0x1ff43ee80b104ca 0x20143db802b0f16 0xa544ff40b18eb6)) (q (w 0x5e40b980ad0162 0x1e843db820902f6 0x26940ea81cc815b 0x24c440140b18f6e) (w 0x268440280ad0be6 0x2d464c87cb195a 0x169c24440ad8002 0x22c20e6cb4101a7))))))) (q (q (q (q (q (q (w 0xb0415f81cd146e 0x5ec3ff8973055a 0x84c2c680b102e2 0x2e02058c7b7160a) (w 0x13120eac02b1072 0x5c40bd87ff12e6 0x1cfc3f5806b03aa 0x8041ca830d060a)) (q (w 0xafc0f781cd1162 0x163405882950582 0x2b44d087b7160a 0x2d464c87a10f96) (w 0x68c0c140018002 0x189c34b8408815b 0x2d60e285108163 0x322a0e6c1a304f5))) (q (q (w 0x124c2b341d58926 0x99636e85228413 0x9d60a883df0b01 0x219213bc31906d1) (w 0x14ac1d7429f8996 0xc844dd42e58a4a 0x331c4f08c9085d3 0x278424443699452)) (q (w 0x22c21bac48b0746 0x280466343a38752 0x2e3c43a43df88a6 0xea443f44098346) (w 0x10a61568a8e884b 0x20ba253c3bf12f1 0xb5c26244af8876 0x148612a8a2a89d7)))) (q (q (q (w 0x15ce16282c907d9 0x20b2302c0891871 0xefc5174611871a 0x189e16e89888c27) (w 0x18be0e481c11885 0x1d22328c08903d9 0x194e5fd873d06f6 0x197622682311129)) (q (w 0x2b5232fc5ef101d 0x7e40f446978876 0x1b76344861e83f3 0x217237fc17b11a1) (w 0x215a41cc17b05ba 0x10ec3a6486586f6 0x5ec6288bde912b 0x24444a8822a9177))) (q (q (w 0x248e1908746921b 0x25162e2833f0a3d 0x215448c83370861 0x209a4b4c43914a6) (w 0x114194496d9302 0x18ee31d81dc8653 0x184a4bdcb010a91 0x184e4028781087a)) (q (w 0x4324d0c17b1829 0x12c24d2c3d507ba 0xefc2b349a785ba 0x271624889bb8426) (w 0x1e4c40b87e5114d 0x27361b889cc914f 0x20a2514c1c90aa9 0x1ac43de4a378876))))) (q (q (q (q (w 0x48409185fe94eb 0x159c4a8828095a3 0x5ec11349518bc6 0x1fcc2ae881c95ab) (w 0x1ebe3d784fc95db 0x2d5641489311049 0x1e025bfc4690e71 0x1f5c413882f029a)) (q (w 0x17dc2f8882c971f 0x1f540d188249757 0x1abe35787d49773 0x2a4e0058a931391) (w 0x1dd44038c9d0e7d 0x22fc5e94bf59006 0xa845474bd383b6 0x304e1c6885697f7))) (q (q (w 0x30563ad81650e7d 0x2d743a781650e61 0x30e6226878096bb 0x3146416844d0efd) (w 0x31be3b383fb100d 0x209a61ccc39105d 0x1d7a241c82b0906 0x5843b94c7d87f6)) (q (w 0x10ec3b34c8b8eb2 0x1c84648c89502ca 0x1c8623981450ca6 0x32663b181610efd) (w 0x1722645cc8b15fa 0x172640388050ba2 0x5240a783dd0199 0x32762c4837287bb)))) (q (q (q (w 0x11f444a843b0c21 0x321c3ff46118902 0x321e40281451006 0x20a264fca2b1059) (w 0x20aa653c7d90346 0x2084413896d03aa 0x20120eac7d7105e 0x308c4264cab8b0e)) (q (w 0x216e3a5885b0e92 0x132c4afc60f12bd 0x1f5460487389847 0x13c2604c7d70fa2) (w 0x16cc156852d10c2 0x25ee4bd8546995b 0x118a4ccc4cb1331 0x2072111ca6f0446))) (q (q (w 0x112e40f88230896 0x1c5a231c1f50561 0xe346284a6f8a2e 0x1c0c516885710b6) (w 0xfe45fa4c518c1e 0x2fd62c6847318a2 0x200a628ca5f0011 0x1dfa658c76307f6)) (q (w 0x200265fc731071a 0x1c8442b4a15942a 0xfec3e547218ca6 0x304c4164cc58eae) (w 0x118c4164c138e9a 0x113465f44638e9a 0x22664ca2d10ae 0x31a4231425184a2)))))) (q (q (q (q (q (w 0x33246094463905a 0x240c5824c9827 0x29ee0768a7a849b 0xe9c665cc890011) (w 0x322e6458a2c999b 0x56c026824f04a1 0x1d5a128c0e902ae 0x33242314c099812)) (q (w 0x33265ae8473028a 0x1dfc3c086e90ef5 0x28a416046e98e9e 0x144fc4ccf8406) (w 0x29c187803899a3 0xac4af40398146 0x1c0c4e68c388147 0x29e3078a2d10ae))) (q (q (w 0x1f5c3b7856b0ed5 0x1dae01587570fb2 0x11cc0a28203014d 0x99c1348b5d0ed6) (w 0x29e17688a504aa 0x56402482ab07b9 0x27361d38009024e 0x27345ae876b1825)) (q (w 0x11cc59a8145014e 0x2294134826704aa 0x2e4e5c9815a9873 0x2734076898d0e41) (w 0x29c604802b1992 0x9542398c39028a 0x29e452826904ce 0x51408a895f0c25)))) (q (q (q (w 0x30143b5461388e6 0x55c30987218056 0x132401c807313a2 0x9541768ccf038e) (w 0x29ec452826904ce 0x184e05382050c66 0x322a3b5ca7b1399 0x3ac0ad894700f6)) (q (w 0x29c309876b0e42 0x99c239814504aa 0xe2309c8a504d2 0x1cc0ac804b0402) (w 0x29c53d86130012 0x1fda053c8a504ce 0x2772309c74b00d6 0x6c04e476b868a))) (q (q (w 0x6560b38194813b 0x9f2278c5b309e1 0xac13f427d8056 0xa06015828084ff) (w 0x1c0213dc02b04f5 0xac43a47018056 0x27762388bde90eb 0x32a25efc46f1831)) (q (w 0x17bc5914c0588ce 0x11ae2358a4e9647 0x320a527c5f3187d 0xac2044c0988ce) (w 0x26662f989988813 0x21ba28fc49f0a3d 0x594425486f8056 0x299e2c28a669097))))) (q (q (q (q (w 0x32f2273c2d109cd 0xadc37f4c1982d6 0x99624f82648dff 0x302a52cc02b14b1) (w 0x17dc1584c0b8056 0x24f6236893c8563 0x1a5a4fdc16b13f5 0xac2cd46978be2)) (q (w 0x1a36233868c8b37 0xae2238c4711071 0x16d447942b98056 0xb6e16882da9073) (w 0x25ea479c46f12b1 0xac06c49598bda 0x25ee2f28a9281b3 0x11aa4bfc02b12fd))) (q (q (w 0x11bc625446b8bea 0x73601581cc88df 0x2b0a185c30b0c61 0x119c34b463188da) (w 0x11c615b847088cf 0x156a34bc2b71175 0x29a45dc34f0692 0xe342414a9384c2)) (q (w 0xe3442d44838e96 0x1524265881c90b7 0x120e241885b13aa 0x1d0c3a587330461) (w 0x216c24181f50dd2 0x1aac41f86ad0c12 0xed43ee423188c6 0x1e7c4f44463858a)))) (q (q (q (w 0x120e3b1882b1006 0x5640ab807314ed 0x1cce53d89070dd3 0x238414a868d0b91) (w 0x11f453b86a90522 0x55c06880e9028a 0xa4623989470b6e 0x270a354c5b718e9)) (q (w 0x162458b82450316 0x20fc23184830462 0x184435386ab0d12 0x9545ae8c13128e) (w 0x62e24c8473028a 0xf74118c1c30581 0x99c09482a3074e 0x9a4549818b08c7))) (q (q (w 0x1ccc05388a504ce 0xc5c16a418b814e 0x144428a852f0a82 0x8c21883190362) (w 0x194c1d884830036 0x182441f83e102b6 0x32c076898d0d32 0x1a9c35686ab078e)) (q (w 0x11f408a812d120e 0x2d744a384610522 0x107c12a8a9308c6 0x15fc2398267028a) (w 0x62c2db88a504d2 0x1ccc05340cb814e 0xa9441c40a78196 0x215c21e8cbe8197))))))))) (q (q (q (q (q (q (q (q (w 0x1a6c065418b945a 0xa4615280cb8582 0x7144304317814e 0x47c5b243b18192) (w 0x135426b8ba6878f 0x40c158884b0a32 0x1f5c39c875703ea 0x1f543e387890f9e)) (q (w 0x155a081c02b0fa6 0x267c05342b18a66 0x9d613a85de87c3 0xabc16081c50386) (w 0x40c51684350316 0x40e23981450852 0x62e39c81650ead 0x11ec1b88c510ca5))) (q (q (w 0x1a9c13a84350ed6 0x49c0c5802b0c1e 0xb040e281c307ba 0x10a45ae82af074e) (w 0x95413381450206 0xc5c053847307c2 0x29c49880a7195a 0x9d6156869a8207)) (q (w 0x512053c0a70206 0x22cc3864103926a 0xdcc4064317854a 0x1c2c3048a4f0a2e) (w 0x204441d880b0b22 0x25c09d8b1087c3 0x1bb4371861911c2 0x253c03585470da6)))) (q (q (q (w 0x20c43a087ed0172 0x25e28b856b0396 0x1c6c26986090f09 0x25c4a38b110e26) (w 0x1ddc1f08c9d101a 0x204c2b581cb1062 0x1bc428d40979022 0x12942b0413b9232)) (q (w 0x20fc37983e18b22 0xefc217891d0d3a 0x20fc1f083b4883f 0x1c4c38c86890dde) (w 0x73c25643e1877e 0x32ea0e7c49309f2 0x7d43a344ad8992 0x183a28dc1a31772))) (q (q (w 0x1b8435d86cd039e 0x2ffa0e7c517149e 0xad40688157131a 0x1c0c16e86890fda) (w 0x1fec1df884d0d4a 0x203c40882710206 0xac0818a6c8a5f 0x204c2b5852f0f9a)) (q (w 0x25a081c80f1022 0x25e3a0877702be 0x14be1518463057d 0x25e053880f012e) (w 0x9362c4824f0499 0x16240a280970eb9 0x93204bc0a70ff6 0x3a41338157025e))))) (q (q (q (q (w 0x29c081880b012e 0x15ac5ec8cae812f 0x1f3401588111026 0x94204bc0a7012e) (w 0x202c2c4809704ce 0x1dda04bc0a70206 0x2ffc1df8ab9199a 0x2292081ca7b0dd2)) (q (w 0xac49a81450a42 0x40c04b82610f9a 0x20443fd88130ad6 0x2dc43be4097814e) (w 0x132c38281cf11c2 0x154a081c56b109a 0x40c3bf844707c2 0x134c3f841038ad6))) (q (q (w 0x1c4c456837106fe 0x207c40e844b088e 0x40e08187450ef6 0x1d84127c4cb039d) (w 0x10043af876304a3 0xdc426941038206 0x293c2a48aed0b86 0xf8634484cb10f2)) (q (w 0x1dec40e84471621 0x1c2c470860907c2 0x15ac2ca87030e0a 0x1004128875e87c3) (w 0x111c54f425187c2 0x20943bf8483077e 0x40e2b5810304a2 0x159c08a82070515)))) (q (q (q (w 0x1b8434c86ef085e 0x124c54a83710a8e 0x209c16a83bf0a2e 0x40c41587a51042) (w 0x281c16081ef0376 0x25c2318c3304aa 0x90c1464251914a 0xdcc12842438bd2)) (q (w 0xa8416081bb0486 0xdc44214243914a 0x7d42008a950b32 0x1d9c4168c6905aa) (w 0x30cc121882f0e9a 0x281c452825508c6 0xdc45cd4243812e 0xb542238a950b92))) (q (q (w 0x1aa414a8c330eea 0x9464018807057e 0x16dc12889af0bd5 0x7d426581cf1002) (w 0x201439f87ff1006 0x25c5038243100e 0x9141b1815a839f 0x21641d784bf097a)) (q (w 0x22942318c3309da 0x73c2c48c9d0932 0x73e04b8935140e 0x281c121c3af10b1) (w 0x2414015872a84a3 0x2002145c7670fb2 0x201c3ff8803049e 0x1d84200841e849f)))))) (q (q (q (q (q (w 0xf862b5824b103a 0xac37289d50fa5 0xfbc5158595107e 0x15ac1f084350912) (w 0x72c08181d487c3 0x255c61b8a2a8207 0x1abc160802b052a 0x29843e4441f83de)) (q (w 0x18c1f78a2b0056 0xdc40ad898d091a 0xf8600483e101da 0x1f542418ca50e05) (w 0x45409383e08897 0x9242f543e1874e 0x93c08183e102ae 0x229412a844b083e))) (q (q (w 0x72c0ea8097126a 0x28a081c1cf0b72 0x1d9c3ec8c690802 0x112c0ea8103100e) (w 0x24d40e788a504aa 0x4c40ac40a38396 0x17a4197836119a2 0x6ec48981038a1e)) (q (w 0x6f4081850c83ab 0xebc4f981d50582 0x24d45038c3310b2 0x756076898c8207) (w 0x49c28783310012 0x7140e181bb07ba 0x40c1d382ab0582 0x25c49a8a070146)))) (q (q (q (w 0x28e0e58497039e 0x181c081cc590f95 0x90a124c9570056 0xf7453b8c330102) (w 0x70c503815902ae 0x2fdc3a742438582 0x232c127c40118b2 0x28ba1eec28b0ad6)) (q (w 0x1e943eb83bf0056 0xb5c1ee882f07c3 0x13b40688245098a 0x49c0268c3302b6) (w 0x2408a858904aa 0x1c4c15c43dd966a 0x183c3ba86a10c1a 0xac093886d0c52))) (q (q (w 0xf7440387cb0012 0x229459a89350486 0x90e04b81cf0146 0x1dbc34c8447123d) (w 0x28ac2ca802b0e06 0x15ac12743dd8ad6 0x2f4a1eec3dd049f 0xf7441587d70056)) (q (w 0x112e01588d0883f 0x255a231c1ef0fb2 0xac14d8483888e 0x107c40287cb0eea) (w 0x4540b8806308c6 0x9ac12983a7141a 0x24d416081ef0486 0x28c2c488a504aa))))) (q (q (q (q (w 0xaac6194243839e 0x55c4e8808104a2 0xac55a425182b2 0xf761ee83e0883f) (w 0x3441ee828b105d 0x454098804d02b6 0xac241428b939a 0x20143e582ab0eea)) (q (w 0x112a1f0c295100e 0x1d343ec882d03ea 0x28340b883dd00c6 0xf841458253074e) (w 0x24d41218251022a 0x16244528255166a 0x28e04b81cf0146 0x26c16141cf97f6))) (q (q (w 0x3a4133893b02b6 0x90e08f87828137 0x252a128c4470edd 0x1e943eb83bf083e) (w 0xd74595835a8517 0x179c4af868309aa 0x20b43fc84010056 0x206c41787670fb2)) (q (w 0x4541e483dd0f2e 0x24055826b05aa 0x18c039807b06e2 0x71c61980391092) (w 0xaec5038a7b16de 0x229412a8a8f07c2 0x25c051809b039e 0x6c04d80368147)))) (q (q (q (w 0x3a43a9893b02b6 0x73e49780a28137 0x20ba1eec04d0119 0x73a145c7810516) (w 0xac12843e19146 0x15ac127824910a6 0xac54b895e849f 0x93c3b387d90802)) (q (w 0xa5417681c90516 0x1dd42238248883f 0x107c40388050556 0x26c12a82bb052a) (w 0x73c04b80a304c2 0x28ac634409787c2 0x32cc24440a392be 0x290c24641cf88a6))) (q (q (w 0xf862078b208493 0x2fc04b441f8912 0xdfc0e980f4812f 0x319c3b940f58996) (w 0x1bac3af41d38fd6 0xfbc200848d0ec2 0x56c1ee81568897 0x184c1b889dc87bb)) (q (w 0xfbc225848d1042 0x267c04b43018602 0x135c26580ac8897 0x257c406856f117e) (w 0xac6568caf0bce 0x202440787cd028a 0x2d02056c8110f1a 0x1bbc4d880d9086a))))))) (q (q (q (q (q (q (w 0x1c0c45586890d32 0x132c07a85990f92 0x1e243e387d70582 0x2f2c5a040d98056) (w 0xf7445589b1161e 0x1f4458b8b35048a 0x31643e9873901b2 0xac3e587570faa)) (q (w 0x20e41338255045e 0xb041d885e90932 0x12f43e840d98396 0xed426484cb05ae) (w 0x1f5c3ea8c590b32 0x26c45a040f58f96 0xc1c56b43b18912 0xc040e944639156))) (q (q (w 0x2423188b083a7 0x2e4c06880ed03a6 0x246422c843519a2 0x3d42f3868314a6) (w 0x183c3818727118e 0x3242f4820101b2 0x32b424c84510b02 0x7bc05683b10396)) (q (w 0xb0441c822f014e 0x112c12a8267012e 0x5c41228cc081db 0x11bc23187ea83a7) (w 0x29dc50d88011162 0x2c5c1298b3301da 0x246422c843503a6 0x3d42f388bf14a6)))) (q (q (q (w 0x183c3818727118e 0x3242f4820101b2 0x32b424c84510b02 0x29c0f780ad0762) (w 0x25c1608839045e 0x29e225825504ce 0x22c445588c51461 0xab405340ad88a2)) (q (w 0x9d404b8931012e 0x28c442c4097812e 0xdfc4ee40a7891a 0x29e50380a681b3) (w 0x3b624683131091 0x327a07ac11f0ef5 0x61c58b40a38146 0x31cc40542758b12))) (q (q (w 0x1f32180c813101e 0x1d9a189c7cb07f2 0x1dba1d8c74f030a 0x1e243e687390cba) (w 0x1f643ea87cf0f8e 0xa2c402444b8056 0xac39087cc88c7 0xc5618a80368907)) (q (w 0x134e04b8af90c81 0x112c1808b5d17e9 0x26d4145814500f2 0x6f445c8483190e) (w 0xb04161825504ce 0x19042698c9b03ee 0x30cc033428b812e 0x7dc1458a07012e))))) (q (q (q (q (w 0xc041338a0e8603 0x2722180c1350a5e 0x112e04b830103ee 0xac3e5824f0fb1) (w 0x316420083b0849f 0x122421a87150b92 0xa5412780a307de 0xc0414582ab08c6)) (q (w 0xb0c13382550582 0x14140f340a38896 0x162413a81870bd6 0xc044e4844b0146) (w 0x2f244e440a3812e 0x28c10182610582 0xe2c33640a3812e 0x204c1fc8806849f))) (q (q (w 0xa2e418880e84eb 0xc0640f81f50e89 0x17121c5c38d1129 0x93a1d8c575089e) (w 0x7dc0f3424f870a 0x6162238184870b 0x272218bc3170145 0x9ea04bc317012e)) (q (w 0x28a18bc295033e 0x203a04bc09711b2 0x112e415880307f2 0x22d2189c3130fad) (w 0x2772227c459055e 0x4b4135446386f6 0x63e0c7821a8907 0x159a10dc07302b9)))) (q (q (q (w 0x8220b5c16b02da 0x6f40c04209877e 0x27620c0c5b31336 0x2a8c1b382cf068e) (w 0x13b60de899a89a7 0x15602a804d0bf5 0x2822282c3610661 0x7a44fb41d583aa)) (q (w 0x21cc2f081ef03ea 0x14be18583ae8a43 0x2040ea805502b1 0x22dc65680ac80ab) (w 0x2b643988bd140e 0x216430481f51521 0x30cc49a871b0e7e 0x2b444e8185178e))) (q (q (w 0x1f2c0ad808b143e 0x9ac092812d0eea 0x2451188730bc2 0x11b44028a7703aa) (w 0x56c04589f8815b 0x29dc0ea800903aa 0x132c056455380aa 0x154c2f485871956)) (q (w 0x11b450e8a2300aa 0x2b649880559412 0x154e26983091489 0x11922b0c48b10e5) (w 0x15be2b083d5074e 0xcac4dc8009110a 0xe6c0ea857b0aa6 0x2b424b805510e6)))))) (q (q (q (q (q (w 0x15bc19780088af7 0x154c195888510be 0x154439839b03aa 0x29dc0c74553815a) (w 0x2f6c1968b6d0012 0xe6c0ea89e110be 0x15ec2f4805510e6 0x2cfc62b418f8aa6)) (q (w 0x7542dc818f138e 0x2b402a88730736 0x2b62a9857b0bd2 0x63e19589e11109) (w 0x21cc1cd8553015a 0x286202aca0900aa 0x145c0968a1f1316 0x227402680090116))) (q (q (w 0x2fa4074815b18c6 0x75440080a7117a 0x11b4439848b091a 0xcb60408ab2815b) (w 0xe9c1338c2110b1 0x65c1968009049a 0x162424581d5015a 0x932056c87300aa)) (q (w 0x1c241b5808104d2 0x123424580ad0826 0x21ca056c87300aa 0x140c25e409b8136) (w 0x29c27182eb1706 0x221454a809b0842 0x21cc02a85890bd6 0x26e23680ad1006)))) (q (q (q (w 0xd3c2e789e11679 0x200c2b0809b153a 0x21cc23685eb015a 0x26e50480550b12) (w 0x22742e8884f0309 0x91425f84990b66 0x28644528c5d04aa 0x56c0ac8775025e)) (q (w 0x16242f08081155e 0xb5424483d907de 0x2f5c402838f072a 0x21cc1cd80551082) (w 0x2b62368a090136 0x18dc44e88e10309 0x7d424c81db0b66 0x18c1b18a1f097a))) (q (q (w 0x1dd40b881871432 0x494129812d02b6 0x2453b854b04d6 0x2f5c40280ad049a) (w 0x16240ea85e50912 0x11b4420839d0e7e 0x28241cd8a2300aa 0x2562056c09b10e6)) (q (w 0x1894304813d0186 0x1724402871f0e36 0x28640af829b1542 0x14c0978a210a42) (w 0x56c0ac80e9022a 0x1e2c1b885e10102 0xf241ce873f0fba 0x121421a839b1446))))) (q (q (q (q (w 0x1dd4458889d07b6 0xe5416a80ad08a6 0x21cc04d8a09071e 0x230c0e940e988da) (w 0xa6c55081f50b92 0x4b40c38a19143e 0x934004826b04a6 0xf6c44e877501d2)) (q (w 0x10d424288b108a6 0x288c39f82d5015a 0xe741ca838f08da 0x17942f08a090736) (w 0x1542c481d510e6 0x9544bf40558136 0x67c5cc409b81a2 0x18fc30481d90a8e))) (q (q (w 0x17942f086f90dea 0x3a63d489ea815b 0x23020c2c4010eb1 0x25920e9c36b14be) (w 0x9bc45241d5899e 0x23fc38481d2848b 0x282443988590916 0x11b402a800112ea)) (q (w 0x4b44fe828e83a7 0x29c19685b70012 0x21fc0008a1105b6 0xb44167805510e6) (w 0x74e504846d03a6 0x3f407f80c318a9 0x9ae5b9897c849b 0x2a0c168c58506e5)))) (q (q (q (w 0x21cc02a846d0002 0x22942d48b3085b7 0x275c02a8a6b0932 0x122c50484130e12) (w 0x16140e98873091a 0x104c504870914d6 0x74c439848d0916 0x2a5416d8a0885d7)) (q (w 0x21cc0e9848d0826 0x9bc16141d385d6 0xb6e244887284df 0xbae55383d71155) (w 0xb0450f828711d5 0xe6c51181ef03ea 0x40e9839d0e7e 0xa1e439805508da))) (q (q (w 0x12243ba83d914ad 0x92e1258435088e 0x17ac47c889d050e 0x44008a23118a) (w 0x11b41b88055100a 0x74c4398a090736 0xcb65a88488850f 0x4d2281c8c102b1)) (q (w 0x11b402a800103de 0x20141b8824b0a43 0x288c40080550002 0x21cc50488c50736) (w 0x92e44e81d308da 0x231412588b105d5 0x28241ca82870bd2 0x21ca125c1d310e6)))))))) (q (q (q (q (q (q (q (w 0x3bc0ad42879986 0x2c6c1b182eb941a 0x2b2a2a9c1d300aa 0x12642a98003010e) (w 0xf6c1ca838f13d6 0x2d14462809f05b6 0x22b414a82c103ee 0x1dd422383710a42)) (q (w 0xe6c511824b050e 0x20040e988731412 0x17a457042db88da 0xb040dd82db0aa7) (w 0x111c29088ad052a 0xe6c511880106e2 0x15400081d310e6 0x282412582870eea))) (q (q (w 0x16d4431428788da 0x414388071162 0x28241c783950496 0x74c02a887308da) (w 0xa1e0de8c168497 0x57216dc99702b1 0x11b40004521810e 0x1b844ac456180aa)) (q (w 0x7642b186350416 0x67c24881f5015a 0x22c1498b1f00ce 0x5645c5806306c2) (w 0x1784004812d02ae 0xe541c783710bca 0x1543db88e30b6e 0x1f743c58a23113a)))) (q (q (q (w 0x23141e4839d0e7e 0x2824439839b0ac2 0x11b42e881d30496 0x256414a8246815b) (w 0x2e1c103820b051a 0x74c1b884910a0e 0x1302123c24b0b6e 0x19c0fa824718ba)) (q (w 0x943ba8867088e 0x26345b5836f01a2 0x2014056808705de 0xe541c785e10b16) (w 0x227402a87b70eb6 0x1cfc3ee878b1446 0x23141e48373073a 0x21cc1cd856108da))) (q (q (w 0x19e0e9824b1412 0x19c4d689f315b9 0x92c2b085b706e6 0x447f88ee80cf) (w 0x282403380551396 0xb2c36d406788da 0x74c1ca8236815b 0x91e03388731412)) (q (w 0x22c412383d7139d 0x1542368001118a 0xe5412580670b66 0x1560e988731412) (w 0x17b441640678c1e 0x17bc41541d38be6 0x2b1439142478bda 0x47c14d886e8497))))) (q (q (q (q (w 0xe3e190836180aa 0x18ea125c24b13a9 0x1c42236c05502f6 0xd245bc45618692) (w 0x90605e82408adf 0x15ee391889b08dd 0xba22bfc1d3105d 0x2dbc3a242e98a2e)) (q (w 0x17161908a3c8b87 0x6a21d4c3a90919 0x17cc3fa45c98a4a 0x17cc41245cf8fee) (w 0x17cc40f45e1904e 0xdfc3a545e59042 0x91c2bf46078be6 0x1d140bd8736848f))) (q (q (w 0x1fb42f887f88aff 0x207c0bd87c08c1f 0x2eac32f88128c23 0x186602a8a2e8c27) (w 0x1541908bf10859 0x18ee02a88468c6b 0x12021f3c05507cd 0x15423e448180aa)) (q (w 0x10c602a843088fb 0x10b2217c055085d 0x15423f442d80aa 0x11ee02a847a88ff) (w 0xfb21f5c05507d5 0x1541f443ed80aa 0x10ce02a843287d3 0xd721adc05506b5)))) (q (q (q (w 0x1541ac435d80aa 0xd7e02a835e86b3 0x28aa320c0551459 0x15452d465d80aa) (w 0x1a2602a8a5c8cbf 0x214a34cc0551571 0x15431446a580aa 0x1aa602a87268c53)) (q (w 0x21b2355c05514a5 0x1542f346ad80aa 0x1aee02a88c88bcf 0x296219ec0550679) (w 0x15415c46d380aa 0x1b6e02a8aa88573 0x329219cc0550671 0x15400946e380aa))) (q (q (w 0xb9e02a82e68027 0x2a92372c05510ad 0x1544a546e980aa 0x1b1e02a86c68dd7) (w 0x2d22376c05510b9 0x15442a46ef80aa 0x1c2e02a8a6c8e0b 0x18f2386c0551719)) (q (w 0x15438b463d80aa 0x1c5602a89c88e23 0x214238bc05512ad 0x154437471980aa) (w 0x1c8602a894e8e37 0x26fa393c055192d 0x1545cf472b80aa 0x1bfe02a86fe8e67)))))) (q (q (q (q (q (w 0x25a234bc0550d2d 0x1542cd478580aa 0x15ce02a85728b37 0x308a3c5c055196d) (w 0x154537479f80aa 0x1f2e02a895e8f53 0x25a09dc0550275 0x154051409780aa)) (q (w 0x20c602a88648147 0x1ab202ac055053d 0xd1c09b429f8d42 0x4de1cd855714d6) (w 0xfaa41cc1e90025 0x289c1f4483b8d22 0x111c1b048418bc6 0x5ec46a83ea86c3))) (q (q (w 0x1c6a421c5e301b6 0x64c1114847823e 0x160c2a885b08327 0x24f44004223891a) (w 0x183438048498642 0x16d4153484b8d46 0x213640381ab054f 0x18f2427c26d1149)) (q (w 0x1232428c3210346 0xd042a3485381c6 0xe0435386e108fe 0x1ab4447847a8683) (w 0x2afa42ac5f507f2 0x2a2082c205020a 0x292054c10d106a 0x17542ad41438286)))) (q (q (q (w 0x215e03f81fa8ab7 0x33e24480cf0219 0x6e609785b70371 0x1b4a42dc0071475) (w 0xd0c282485d8346 0x1ad635a835a8a0b 0xd6a373c5b70dcd 0x186233ec9d50cfa)) (q (w 0xefc2164861877e 0x21961df843290c7 0x219e27085851671 0xfb2436c4350911) (w 0x2a74195486f81b6 0xcae1cb898505aa 0x1f521cbcb5f0fa9 0x1a8423748738426))) (q (q (w 0x22565098b2090f3 0x10b244dc8d71209 0x84c420489d886a 0x210e16e88429083) (w 0x122a31ac3bf0c69 0x116424448a39876 0x22d61df83ec915b 0x8da45cc11f1219)) (q (w 0x224411b48bd8752 0x224601e85f8846f 0x12ac36086850d61 0x10ba360c49305ba) (w 0x149422f48c1877e 0x230e001895288bf 0x142e28583431519 0x23262a480670dc1))))) (q (q (q (q (w 0x1fe2173c3bf05cd 0x6bc0fc48cb8bde 0x234634883ec83f3 0x1aaa424c84906b5) (w 0xc8433e462d8c5a 0x16dc2da8801100e 0x235634185e68cfb 0x6d40ff82a111d9)) (q (w 0x23de09688f691df 0x9a440285ed0145 0x10a410288070586 0x25a051cbfb0002) (w 0x201c2f788f9817e 0x28c40180010852 0x27c42f340a397f6 0x1dd40a9889e921b))) (q (q (w 0x1fec60a873f02c6 0xa8c5fc489f8146 0x1340278be90002 0x1dd463d889f0012) (w 0x1fec60a873f02c6 0x4fc585404d8146 0x4a400d800111a6 0x134073815702b6)) (q (w 0x1fec0b18c150eea 0x2b82026c0a30e7e 0x80c401837f0cfa 0x1cfc16081ef0376) (w 0xa8400087eb0146 0x18c00d893b0002 0x13407389cb02b6 0x4a44b88b6a809b)))) (q (q (q (w 0x25c2f981988cfb 0x666160869b100a 0x57c3ba867d0002 0x28c39f804d0eb6) (w 0x1d6c0af87750556 0x136051873f009a 0x1dd40af89350eb5 0x664051873f0556)) (q (w 0x19f661581568333 0x6ec0af87750252 0x28c39f826d0eb6 0xb0415f81990002) (w 0x240978bf88147 0x6ec000804d11fe 0x28c160819913fe 0x1360cc80010542))) (q (q (w 0x28e3a98b51083d 0x23b20ccc43b08f9 0x1a6e0d582a103ee 0x1c923bac9b30bcd) (w 0x1c9628b85ef00ce 0xeca44fc9010001 0xe3423f48d38876 0x32d421288b091db)) (q (w 0x6ec15282c0884b 0xa94480c5b515c2 0x16dc5e849138002 0x1c4399491f8bd2) (w 0x201c2f787a1185a 0x272c566493b9226 0x18c03587eb11fe 0x2fec0f7873f0dfe))))))) (q (q (q (w 0x247a49ec7a10582 0x174457086a912ce 0x30b43db893d0ffe 0x244c40385ef04aa) (w 0x227c13688050002 0x24f40cf893a927b 0x132448f8ae2927b 0x1744354883f0b26)) (q (w 0x201449e817b0ffe 0x1e8461687b704da 0x201c2f7889f04aa 0x27fa2e8c0011226) (w 0x200249ec5d10b1a 0x42db891f095a 0x17bc61685e70c12 0x17aa256c913100e))) (q (q (w 0x1c4256893d12e6 0x1e843db817b0ffe 0x249dc93b127b 0x252e49d819f15c2) (w 0x82c10a80d703a9 0x1ffc11c823d0a86 0x12b432786090a2e 0x16dc31485e71002)) (q (w 0x1ff4000893b1296 0x1e8461687b70fba 0x201c2f7889f04aa 0x24f42e8875b1226) (w 0x1c600082a100e2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12483739734),(5,12550848575),(6,1139543212648169648),(9,11677450286),(12,130868802688602808906743815),(21,516155),(28,6493938540813246103686),(31,132506252443793),(38,704545),(42,38690090848697359413002288),(44,203543699298603833271004418297796624095009789440016390),(51,27717009470),(56,100067235995734),(59,1040445877024596103),(65,932356186829086859),(75,16644497536),(76,82209907469565501607387150),(77,1396217599444344887),(78,14026924169),(79,1121520016837714127),(81,132506251927705),(83,9150639026581760762008),(84,547222695745580433061920735368),(86,32040297801453765893636102),(88,2434136767347830231678982132613144),(90,1126029113016328362),(92,8265069165717538734161),(95,2039991),(96,85837127663781805736271891),(100,1139548161054310577),(101,139100838912183),(103,8302007695911230292104),(105,1121531012490952889),(108,100949475365900790123339790),(113,1085489020795486384),(116,623997044508981743849622405320),(118,8301971678659016269964),(122,1035913683047768091),(124,309519165923820841466545766479),(129,1116994972370542650),(130,8892019777293851410572),(136,995414277253963912),(137,1666400588180938805),(149,842270998262947987),(154,1532080),(155,72846414743959527092715696),(157,126035239624321693385457746),(161,66800826086393288456257672),(162,136354475475033),(163,121508719665298),(165,120956816408724),(166,11585118287070851620893),(169,86321931640974),(181,24830951459),(183,1819509228529057826),(187,13208413748962376736809),(192,1139547061341741282),(193,411078048925834402793591721246190301675554),(194,7600743172038122463310),(197,6862873421734660751393),(199,75264524660126565499797711),(201,75264709154588897607868590),(202,222109201014823),(203,16980558059),(204,12987084357369814777888),(211,13355924648406880313355),(212,132506990485680),(217,9224214310052397531275),(220,129205167079563),(223,1121528813869990059),(230,11585037196439035723823),(231,1013427026764472460),(233,138554572284025),(241,9076838540037661704326),(242,1253439),(249,13577348635934796931113),(252,129204361502862),(253,132502896590990),(260,1666390692912095282),(264,1085495068646301872),(268,1507485),(269,84672462856331),(273,616566985646781405754427900081),(275,1612347497450889254),(277,1666395639640449079),(280,1540237),(283,139104395993304),(288,102266997989527),(289,1134992876326314011),(290,16644489368),(291,138555110064257),(292,123709018439833),(293,114861530230040104836759632),(294,25577393810344079191474197003150556801400622465041),(295,122407908650548009959440401),(296,837755300987248698),(297,135252212498579),(304,1974459),(305,12618009843415447429145),(306,37480832969660159670681634),(309,1112498521582723214),(311,136351657099416),(313,1058472370161959051),(314,1135030259722166361),(315,936862535235256395),(317,1414163272303001642),(318,1414163272303001626),(319,1414163272302936090),(320,1414162721943142426),(323,1035931830359294127),(325,8855446057364291846193),(327,137451571470490),(328,16980074679),(335,23287824446),(339,139100771762346),(344,139104395854000),(345,499769),(346,1540354224306192406),(348,114860719424489438734409757),(358,14794739153262386675778),(360,136904970133691),(365,1126029114626752651),(370,76473302905777058850865296),(371,103375185313602399407554632),(372,109412398870107954765848623),(373,100065759838342),(374,1974429),(380,1228827),(382,240188176162233725026115518486),(384,8855473062466562695215),(385,113808983597131),(388,128108541304966),(389,1135044011805515977),(393,1117015865373171770),(394,1085464276884332678),(395,1414234198319259698),(404,12175328513094859710491),(405,9187564045975697391823),(406,123709555277981),(412,1504253408134668358),(414,8296332496021207130562548075782162),(416,124524082295749764014538784),(428,1504246261309063238),(429,1504246261309063182),(430,1504246261309030414),(431,1504245711217672206),(432,562990639311306781),(436,136904298438801),(441,16510705851),(442,136904298954897),(450,11745444006),(453,9297807593624872656977),(455,37782879880563535940763677),(456,139104932864207),(457,70729872118832601561677962),(459,4868238852424332605172739830161430),(460,4612231001815283851289),(465,1139534415615631505),(467,12282208403),(468,123709555286161),(470,72846488503903778604712080),(472,114852675792889122365546525),(473,12987016787981905813536),(474,188022394642502),(480,11745280145),(483,38689205292380284388638749),(494,927837190817448070),(495,1121528813467705501),(496,1085491220020142233),(499,1540279456911474758),(500,1540279456911474710),(501,1540279456911376406),(502,1540278906820018198),(516,32340979549718945017839630),(520,136903761952921),(524,16711549081),(525,136354476007629),(527,132506252443801),(529,123709823770769),(530,139103321661585),(531,1974333),(532,2072721),(534,190221686292554),(535,190221686292506),(536,190221686226970),(537,190221015138330),(548,122408351372412926619615298),(549,1117024664016519257),(551,139104999973021),(557,9298280544711592313016),(558,139103053611165),(559,76473782548158866915918012),(560,138553499295900),(561,100949475365906288218857486),(563,563013731605790780),(564,100949106403997718168330257),(565,12987052816778052313120),(566,38689426536200734379425806),(567,1558304301116940314),(568,38689574294818503111663663),(570,16980590685),(573,12987084341976316444752),(574,12987084341976316444704),(575,12987084341976316379168),(576,12987084341976047943712),(577,12550856851),(579,5111783788617578454625505022427280),(586,194620672491619),(595,1666400589724704818),(599,1135043453593067613),(603,128106460790951),(617,74962293200719307437891782),(621,7627077366491404415415201427030088),(622,13282196222757367775272),(623,13282196226605859799080),(627,1121528813467541680),(629,1108013067185471559),(630,1139543212648317117),(632,16980541675),(641,113809789436038),(642,114912589373578),(645,9224435015574619824334),(649,9113750042583590322314),(653,594281947880267333963476230187),(655,33853944816845430664527938),(656,113809789468807),(657,1639378441600868428),(663,623997044508981732303743582352),(664,12617973809),(666,132505111470256),(677,131957033476281),(681,1112492474604372138),(685,76473450466225446849061040),(686,1540287703315832911),(688,132505983885488),(694,138554975797434),(695,9150670554528803823816),(697,188022327369750),(700,13724936103172250435636),(701,37783101309053563033845786),(702,74962440806199844895621327),(703,8486322008206566809616),(705,16443482301),(711,63145794043468081231188187460934246448),(717,576493741612023834),(721,8892375600151817486536),(727,1130540410768654489),(735,8195009592078263245186414760230946),(737,126454374121488),(738,13356005721448725102671),(740,1139543212648112304),(743,1117024662808698958),(745,1507503),(747,2974031),(752,1117024664687747178),(754,1117024664419311718),(755,28455206974),(764,14351864145614343323654),(765,1035941727305842822),(766,1747451634491129890),(767,14942159955973048975366),(768,15089733908562725388294),(769,1842027226665910306),(770,1040445325188653191),(771,9150233649832362909775),(772,3481969),(773,2810167),(774,3547451),(775,1135030265225158734),(776,8855473083357954695207),(777,138554573062273),(779,3514641),(780,576511335341735962),(781,3186967),(784,3514649),(785,6715263390865646919705),(786,3547421),(787,108202661326189092844003375),(788,28992077886),(789,3187043),(790,576524529481269298),(791,136905372786877),(792,441401147832811542),(793,16174776465),(794,3948017610773687296014),(797,316949224343182217754622492704),(798,198094285300995605387404460046),(799,3547439),(800,4722803382616941117472),(801,136904298856652),(802,3383607),(804,132506722099345),(807,3547447),(808,932341341542989959),(809,1080977169931051089),(810,2744635),(814,563016479780880440),(815,4722645736836559159318),(816,3187015),(817,6715412076177025261622),(818,4722830402015615115326),(819,9187564045425740357849),(820,14647165200672710262850),(821,3318087),(822,14942313105852063088706),(823,563003285641347104),(824,15052993570294320398402),(825,27808503850348464511860758),(826,247614002861602096447494873094),(827,122408203798455938494070850),(828,1139543211440201929),(829,3187019),(830,846779546498056346),(833,3481935),(834,3514703),(836,38690090731581227435180057),(838,38689205310397983312052246),(840,3514711),(843,255041945181199821217651351566),(844,4722929496600244346909),(845,16778748079),(848,3514715),(850,4722911482202137542712),(852,28186771518),(853,27918336062),(854,28723642430),(855,8855274904080005603375),(856,12322906983028797079631),(857,6715263404610951700495),(858,1562793056464879630),(861,38690090862199362336251929),(862,3449191),(863,3481959),(864,3948071662765778534479),(866,9224493565668646207662),(867,4612194984016132833342),(869,1625854444552126498),(870,3383659),(871,3416427),(872,3948044635120364806186),(873,576493191252230170),(877,4722929492201660964893),(878,2810137),(879,1630361895557521450),(881,27717009467),(882,4722803380417380991008),(883,1058448728716075162),(884,4722780854721253335069),(885,1558296054108479517),(886,4722848424659320815654),(887,576524530555174974),(888,3416435),(889,3449203),(893,12322934001327489499150),(895,4722830383871055749134),(896,1414199006430904349),(898,4722803382616404246560),(899,137451504287898),(900,121510599155912),(901,4464634545523806371902),(902,100953939941889616323723278),(903,102265051529354),(904,4722929496601989447742),(906,12483674158),(907,563016480049315900),(908,576493741612089370),(909,3394534208924291514394),(910,13892796561),(912,37783101309046415067316241),(913,14020088508102268911676),(914,4612208498113751007292),(915,7708172342585058639872488351555610),(916,137454725906634),(917,4722848401019082522671),(918,819738705199775887),(921,4722645732437975711782),(922,203417436569687),(937,132506252288153),(949,128657693171867),(954,24361566270),(962,4722803374368858832922),(965,576493741612130330),(975,38690090848697359949873208),(978,1116978477884440669),(979,13208413754460539248710),(980,38690238436166247341850686),(982,113643749955257346237980728),(983,111838994239001603929882651),(997,4722911475605067776056),(1048,38689795628726339617931296),(1049,13892722715),(1050,14832836817),(1051,1053956125748215946),(1052,792727002435534894),(1053,1932092624492609558),(1054,9335169523212338495688),(1055,3449209),(1056,319415129713762429200075513878),(1057,21435890738124688538264389997746659342),(1058,13577312604388730871887),(1059,3394534208924291514397),(1060,12323479009999991726094),(1061,1562817794134130717),(1062,842273197621477462),(1063,2039961),(1064,264943349838328490673727463438),(1065,1085491220087177392),(1066,4464548965584940433470),(1067,132502896590987),(1068,1117016416606290072),(1069,96768768565387),(1070,4722848400468722704410),(1071,1035947225267167434),(1072,576511335677280282),(1073,190221686333514),(1074,190221350682650),(1075,9187564043226314383566),(1076,91277699689437103546294314),(1077,1080949679992873053),(1078,15101263965),(1079,12617964804669589348377),(1080,10268819591),(1081,1080966172666945587),(1082,11142315338119512449038),(1083,136355079839911),(1084,1932103070188691482),(1085,1139543212648366288),(1086,9335178533710799323338),(1087,123709018415257),(1088,16174743727),(1089,1121531559629217958),(1090,132506252411087),(1091,13892968602),(1092,819733752497750062),(1093,102265051635847),(1094,6715272446999947296814),(1095,3514721),(1096,117570471080877648846643206),(1097,3449143),(1098,76473782548159417745637593),(1099,2842939),(1100,3416379),(1101,1508772401461272598),(1102,190230343336010),(1103,12349522006),(1104,10537361542),(1105,123709823811729),(1106,184),(1107,72539681625894416395173928),(1108,1139534415615631567),(1109,139103322177743),(1110,139103322177693),(1111,139103322103961),(1112,139103322218696),(1113,1941692),(1114,188022327394326),(1115,16980590812),(1116,4280036471257505914909),(1117,1085495068377850032),(1118,139103322177681),(1119,3481903),(1120,190221686333466),(1121,8634008580482332213383),(1122,123709286916303),(1123,3449175),(1124,4722875446807511941168),(1125,1135020364452995150),(1126,139103993299101),(1127,4722848418612812308542),(1128,1932092074401251350),(1129,12987070839973862826016),(1130,22482518078),(1131,2810191),(1132,2072751),(1133,1116992769656299574),(1134,1117015865104736310),(1135,2892119),(1136,3416445),(1137,13893066891),(1138,8301854572422441320502),(1139,12416393279),(1140,851282044666724406),(1141,113811266068650),(1142,106390195001530327400448017),(1143,1126032413765886127),(1144,14315123807345938333762),(1145,4722722307926835838990),(1146,1062978719843836074),(1147,842269347988758666),(1148,1499264),(1149,11745312907),(1150,10336018579),(1151,12550611091),(1152,139100838912182),(1153,1139548157229023386),(1154,1540297598852866070),(1155,12550627462),(1156,1058448728581857446),(1157,102816082477195),(1158,4722852930458239877162),(1159,18136064257745605194104854),(1160,1414163272303042586),(1162,2892111),(1163,68010231755555856700014646),(1164,3416411),(1165,2842967),(1166,414379550068752410),(1167,9261310487121888723118),(1168,9298172437973059895374),(1169,1053921482944110608),(1170,138555109933185),(1171,136355549806721),(1172,1117015865105063990),(1173,123153624596526),(1174,123708951339183),(1175,1974460),(1176,2072817),(1177,1135039057694302232),(1178,1499289),(1179,123708951339206),(1180,15772115098),(1183,1085491219147382950),(1184,1053965465020031072),(1185,1117025214578606256),(1186,4237315833064222388369022851401518292576829506),(1187,138553498763357),(1188,1112523810551546008),(1190,1040445877024571527),(1192,38991473613737846349578266),(1194,1053956125546889354),(1197,41377211416037468693662091008738115606),(1198,10537320595),(1200,2028448957264014187361744988487686),(1201,247607957051741242705001398278),(1202,2170465435547780508135207559380998),(1205,927825092632322126),(1206,9150639005139001606187),(1207,91277847263391892178780174),(1211,936862532081139847),(1212,1666400589724663858),(1213,12215238719),(1214,11745411214),(1215,1396148323836420118),(1216,9150422825756194070571),(1217,8486430115490425069607),(1218,132505379938511),(1219,3122240455364105195389349438561857214248787978),(1220,13208332681418425950255),(1222,13892763783),(1223,1121520017106133149),(1224,1126029114626760843),(1225,1112518315744649355),(1226,1126029114626883693),(1228,111225640025575111036100625),(1229,1139543212648317098),(1230,1058448728581857422),(1232,108202698242195238399959087),(1233,1139548159443116093),(1234,995412625906122888),(1235,13208332681419566997542),(1236,136905774252086),(1237,1666385743700254775),(1238,16712130787),(1240,16645005529),(1241,3481963),(1242,12685009038),(1243,8486322025257252348046),(1245,1666385744035799095),(1246,19940691831599649017217128282678812719),(1248,1085497268072218825),(1250,1666456662535790647),(1253,13892788359),(1257,188022394642454),(1258,13577366650333239574576),(1260,9150670557827942711496),(1261,134704738697416),(1262,12322888959833724805134),(1263,1085497267669557424),(1264,136904298930380),(1265,995414828620832910),(1266,12013715603),(1267,1080981022584717456),(1269,75264709168105197135397064),(1270,129204361674891),(1271,27808503850348464511860761),(1273,237),(1274,113813011087535),(1277,247607957310063223078670909446),(1279,136352059801752),(1280,132506252378321),(1281,10335953035),(1282,15101264077),(1285,10403078286),(1286,1204366),(1288,15101296841),(1290,1053965468308422745),(1291,136355549880545),(1298,119310837670022),(1300,132506721951920),(1305,563003285238792254),(1306,247613398214211335395356065798),(1307,1135035756072149085),(1308,1507473),(1310,13356005721448725102666),(1311,1121528813870252208),(1312,247614305056154502556540813318),(1313,123709622419609),(1314,16175136976),(1315,1558314197057093658),(1316,114363102093451),(1317,132506722107537),(1318,13892763793),(1320,16980050077),(1322,139100771729578),(1327,114363102478471),(1329,262473514573395310948597170186),(1330,1163291),(1331,9187564043226314096814),(1332,15975159621249294188566),(1333,1035942277397692616),(1336,215419702899913913437641719833),(1337,247614305056168015007240699910),(1338,827013466192358640634691182646),(1340,9076843046387410649288),(1342,74962477695182193261347014),(1343,1008919573410086987),(1344,1126029664985899051),(1346,11812593806),(1347,316941969902780279295553617942),(1348,222108463186019),(1349,102266258841655),(1351,1540241),(1356,221199),(1357,100949475365906288218857546),(1358,1121528814205984976),(1361,1053956675907190982),(1363,139105000128732),(1365,13355827335),(1366,16617114724944771795730637837180223498),(1368,1441949),(1371,8117522241875204046988),(1373,1058449279075926186),(1374,1139543212648243404),(1375,16174743697),(1376,1974456),(1379,466993),(1380,16617114724944771758837132096971137030),(1383,2028456387322359833842423351681047),(1384,14942159969718018203654),(1385,27808540869951695685369878),(1386,13208350699117684908079),(1387,13893157003),(1388,132506923630768),(1389,1540153),(1391,96768767647783),(1392,1126003273486483626),(1394,16779256039),(1395,4828247463051697865716831886419456869456289802),(1396,9224457533572756652236),(1397,1139547610023698649),(1399,16175169744),(1400,16174940336),(1401,1163287),(1402,2028456387322359833842423351623686),(1403,247614305093061503154592694290),(1405,8633913996085943459883),(1406,4169401060405654708286),(1407,96218408689806),(1408,2535600816102142132265419658395682),(1409,127007486197895),(1410,139104932864208),(1411,221207),(1412,114363102445713),(1414,9335178537559157080281),(1417,1139544861982654621),(1418,114852675792886373922201692),(1419,9150693078025170075814),(1420,132505110978665),(1421,74357461319984127709397126),(1422,936852638154236046),(1424,132506252443860),(1425,13577366650333038387277),(1426,15200693644017212915800),(1427,132506655137993),(1428,1139543212648308937),(1430,114852675792881974466011165),(1431,136901815623856),(1432,9076843046387410452654),(1433,9076635854412245549202),(1435,1121531563520761913),(1437,9298280544712330551512),(1438,9298280541963484373208),(1439,9298280544712934490313),(1440,1139544860908814513),(1441,8855364996965891448886),(1442,16711647385),(1443,1121531562716496025),(1445,114363102011463),(1446,139104932946151),(1447,1116992771535577142),(1448,123709890822301),(1449,1666400589724794962),(1450,128651182866538),(1451,1139543212648317134),(1452,114363102478481),(1453,74962293209700666021634218),(1454,702645114417979425),(1456,6715258910908740976686),(1457,132502896591014),(1459,1108013067185733731),(1460,8486322025257252274310),(1461,12550643854),(1463,1286289),(1466,72846488431829688402452620),(1467,1126003273486385299),(1469,936862532349649030),(1470,1896072624640639014),(1471,6774785364839402055363476773617711),(1472,1396148323836420134),(1474,1053969871657287846),(1476,15975159617400802197518),(1477,98416425255046),(1479,777502516148493539412450148399),(1480,8634085135073625366571),(1482,255045873673483133110011969546),(1483,8634112112688173015079),(1486,1062978720112394410),(1488,3652689535766555082758),(1489,16174768312),(1490,1666385741552508947),(1492,1108012517093924999),(1493,138554572284001),(1494,100065759912075),(1495,8486511180284925698087),(1496,9187586566722344992934),(1497,123709555335325),(1498,10268893322),(1499,1228815),(1500,8855491099955487432747),(1501,1013429227130282184),(1502,4783645972654636619433760449874160146444328970),(1503,11208343687),(1504,113810661851274),(1505,1013431426153570446),(1506,15101190289),(1510,132505111339184),(1511,132506252337328),(1514,1121520017039106255),(1516,57),(1518,10537255051),(1519,1504261104783188038),(1520,111225898279992691517685777),(1521,12550643862),(1522,1126032413766205610),(1523,1053956125547159690),(1525,11745304711),(1526,1040455772025577638),(1527,71333338764784021524627473),(1529,8855378519866314449039),(1532,6936818044912077586578),(1533,1532049),(1534,138548934877277),(1535,1008891537675518010),(1536,1117025214511497392),(1537,9298194954321929101383),(1538,1558298802887548957),(1539,136905372737756),(1540,12987070839973862440977),(1541,747786514375139103323181146126),(1542,1008908581582118970),(1543,1441963),(1544,11812593830),(1547,1035927981665935530),(1548,247607957310063223079140941863),(1549,1130538211745661084),(1550,1013422628717961364),(1551,9799082127),(1554,109412398870107956040917039),(1555,1540267),(1556,1135030815652741276),(1557,6936818044912077586583),(1559,103365838463119),(1560,1035927977034801206),(1561,138553566240924),(1562,12013748371),(1563,15100256345),(1565,123709286916241),(1566,96768768532615),(1568,7969898747490334834833),(1569,1121528814205984944),(1570,96768768688143),(1571,9335178535360469491900),(1572,2810159),(1574,1013431426757140633),(1575,13355929156955920621615),(1577,1121524415823773900),(1581,10268844167),(1582,136355549880529),(1583,1116992773347287094),(1584,9187523510829667762350),(1586,12617900177),(1588,9298276032309361516649),(1589,11745337483),(1590,113261912113215),(1591,1134990677303369817),(1592,1396207697665654839),(1594,16778748061),(1595,15089981642828732096546),(1596,62481180045575623294736281731837919280),(1597,10537345171),(1598,8486186877131357364311),(1599,11745312913),(1600,1914089222441812010),(1602,9076838540037661704335),(1604,10537279627),(1606,1085497267669303441),(1607,123709555335313),(1608,9297843639464321851425),(1609,123709554925713),(1610,123705595469969),(1612,8855139800492855271457),(1613,1433757),(1616,1013429227197423769),(1617,126456052375695),(1619,9298212957725321977899),(1622,16980574443),(1624,1080947480969617497),(1626,123709823328401),(1628,1121528814205984849),(1634,837753100084912186),(1635,136904298856605),(1637,86321461862534),(1639,1974504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521673 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194206bc43d0861 0x23dc0ab41d58312 0x8f4068890b02b6 0x224c03887b70002) (w 0x95444f42398d52 0x17bc42642398472 0x8e2256c00100e2 0x8e600084ad0016)) (q (w 0x403881ab0709 0x305a038c23902e2 0x97c35241ab83fe 0xe1603387028473) (w 0x1c440182610001 0x1c6190890c8003 0x1efc1df83210865 0x245c57744ad8f6a))) (q (q (w 0x17b43e285e90bba 0x24a43e185f30f82 0x17b429987c48a87 0x150c3e185f30f82) (w 0x1f0c2f687c5055a 0xac00587b08a87 0x19461a283668ba3 0x76c0ee851b0d5d)) (q (w 0xfc41fb86708a37 0x1e8646a86b08eb7 0x1ede3de85850f85 0x1f04426c9310f89) (w 0x17a40d9489f8be2 0x13042a88c5c8367 0x30f247bc5e915ca 0x22c0ad890b83ee)))) (q (q (q (w 0x2da425d81ec921b 0x9ac1b644bb8116 0x22c13549138116 0xd0c56b833284d7) (w 0x22c489826b06de 0x244e505888684d7 0x12ec1b7832f0012 0x245e135890d0116)) (q (w 0x6dc004808b1415 0x564486826b122e 0x47c06b426b8116 0x414f84ac81af) (w 0x12e42c289930a86 0x45402981ed136e 0x1ec4015815902b6 0x12e6506800904d6))) (q (q (w 0x2425c89070365 0x6ce0ad890b141a 0xb0415682b90f89 0x18a435087130c1a) (w 0x1db42e886ad00ce 0x1fc004812d0f62 0x12e60fb81b3010a 0x150c1608585050d)) (q (w 0x1a662b58698850f 0x122c50882e51619 0x12b437584350912 0x12e2172c3bf0bd2) (w 0x241225cc1f7050e 0x47c3e182e51236 0xb7441d86ac85cb 0xefc34c87c49077))))) (q (q (q (q (w 0xb962a187c305ca 0xb9234cc29b0e2d 0x1c32172c15701a2 0x14543568bef0d0a) (w 0x67c0f087bf00e2 0xb943d882930dce 0x9ac3da85e90a86 0x1e439b80630eda)) (q (w 0x2ed43aa8b8b0ba2 0x1fc25c81570002 0xa1a038c1b3010a 0x1a0c35689dd0cc6) (w 0x1ed42e8868f0d22 0x1ef416e88b504d6 0x34400080710b0a 0x18c13587b502ae))) (q (q (w 0x1c664d84b90366 0xfb448282dd0f6d 0x7fc3e041b3877e 0x1c43dc85f7050e) (w 0x6cc34885d10d5a 0x6ce13587b50eaa 0x21820f0c5f7113d 0x454450876d087a)) (q (w 0xa1e5da815684d7 0x7845f5826b11f6 0xa4e2e880710f72 0x56c0ab808504d5) (w 0x78414981b301a2 0x42e880710f72 0x1ac448a847a80e3 0x7862b587108367)))) (q (q (q (w 0x9ae1c1838911e1 0x200c34e88c707d5 0xd541f784350862 0x4544f187f506ae) (w 0x564245848d01a2 0xa4e031837102b6 0x122c22c8cc7048d 0x217c42187f485cb)) (q (w 0xd561f78803103e 0x1eac1aa891f072d 0x152c12a81ef03ee 0xd5640187c101b6) (w 0xd5416082a1072d 0x9a42f587c101b6 0x200c45282550b42 0x1d8c172877f086a))) (q (q (w 0x12344f08345082e 0x124c40f43558916 0x1fd42f486d1097a 0x32c0648bb90932) (w 0x13c41608825014e 0x290c21a87ab055a 0x22c4188830708aa 0xefc24689b10916)) (q (w 0xe5a065c8d91006 0x97c06d89ff054a 0x290c3b180cb0f82 0xd54415824708aa) (w 0x123417284350efe 0xa4c1b888030916 0xa742fe40cb901e 0xa763ba84fc8527)))))) (q (q (q (q (q (w 0x1c5a172c39d16b1 0x8840dc4307852a 0xd5653486288373 0x250a1c4c587012d) (w 0x84c36943978a66 0xcae293832a8973 0xa3e09482a9051d 0x1412154c9ad0a19)) (q (w 0x105441e405180a2 0x20d40714505881e 0x14ce5be86a88a4f 0x207c3a283010e41) (w 0x1faa180c81d1046 0x150e3f987f10412 0x1cba331c9411015 0xb7445a46b187f6))) (q (q (w 0x1b4e2db8be48da3 0x274c3baccb1101d 0x194c05c880e8f57 0xc02f80388f6f) (w 0x17e0da88f48073 0x1fae3ba837b12d5 0xd72307c9310c1d 0x2314663483d86fe)) (q (w 0x7dc42d48438f6a 0x56c05d80270012 0x227e4fa808b110e 0x22d61fd80db07d5) (w 0x2f0247ac22f0015 0x22c489490b865e 0x240148be6921b 0x7a402b81eb1216)))) (q (q (q (w 0x227c486808b03ee 0x227e1178c6d00af 0xadc44f800b0f35 0x25ea3cdc02b045e) (w 0x178c47c489f926a 0x221a3cdc79b0ba2 0x91a42dc1fd10b6 0x232c3fa490b8852)) (q (w 0x2d0424280a69197 0x22ac45781971362 0x91c49382ad0582 0x114446280a69227) (w 0x22dc1238927115e 0x244c12385e9195a 0x173e05f88f90b9e 0x2214245820301c5))) (q (q (w 0x23e649280e38736 0x2b02441c5cf1106 0x220c04b891384d2 0x18bc0c948838b9e) (w 0x64e1018269165e 0xd9c1a385011545 0x80c108855710ee 0x64c04b89250736)) (q (w 0x64e2e785eb1106 0x64c2c388f90711 0x249404b41938b9e 0x1d042fa874a868f) (w 0x173c49881928713 0x122c33c88b08327 0x173a280c39b1156 0x17b43fb46799262))))) (q (q (q (q (w 0x244c47cc0971107 0x64c2e786790ff2 0x19e62e788810327 0x9a447c89310ff1) (w 0x134a33cc5cf0cf2 0x155c43b81870a52 0x9a41cd8211127e 0xd8c5f6421183fe)) (q (w 0xac40c3849903d6 0x8444928397195a 0xb0c0ff8269012e 0x173c0c981ff0cf2) (w 0x64e2da869a830f 0x84604b8291048d 0x61e2e78261030d 0x9a64128209103d))) (q (q (w 0x311a148c3f908f9 0x6c436942b18b66 0x6b60d68856872f 0x21a2147c5b5051d) (w 0x17dc47645cf856e 0x6662f881988cf3 0xe3a1d8c5ed0761 0x17dc1a0438f888e)) (q (w 0x161e2c385528683 0x15ba31dc5f50c75 0xac428456f859e 0x141620b85048d37) (w 0x152369c5ef0f51 0x16dc47740558be6 0x6e600381b88f53 0x932428c5f318f1)))) (q (q (q (w 0x72c44f424d82be 0x1e7e2f9879e90af 0x782236c2b708d9 0x17dc41841e18bda) (w 0x117e2d9845e9063 0xd1a434c11f0eed 0xd1e04b89271262 0x91a43bc06b13b9)) (q (w 0x181c0654881925e 0x1d2c2f987488c0f 0x1d342f6874a913f 0x81458e863291db) (w 0x23be1a3890b0756 0x1ac0de81fb0025 0x61c49888ed1102 0x7ee03188ef0bc6))) (q (q (w 0x1ac440c8d90025 0x23bc0fd889f048e 0x7ee03181870bc6 0x25a44fc1f71509) (w 0x7245ba41fb83f6 0x18cc1618267038e 0x23be1a383ab040a 0x211a47cc20315e1)) (q (w 0x1e0c4148ca70642 0x209c4c0838e908f 0x72c42385ed0f02 0x1f5c2f687d8908f) (w 0x30457b835c9227 0x1a8c34f86250d06 0x1e5440283bf085e 0x1ad421840c19032))))))) (q (q (q (q (q (q (w 0x57c08f80c10d6b 0x2412060c7650f02 0x2ccc34e80d1118e 0x201c1df8253085e) (w 0x1ad418c850f096a 0x3042f687670486 0x23b40de88a504ce 0xf2421a891311de)) (q (w 0x11944a18589199e 0x23e41b880970742 0xbb44988261052a 0x7240c3834703f6) (w 0x4a060c2030582 0x10d4060884716b6 0x6f414a82ed030e 0x178c10182c10392))) (q (q (w 0x24c413080971226 0x93436e89048183 0x20bc3b38783100e 0x274a423c7971036) (w 0x1e04402824d0dba 0x17b43ca88190eca 0x1b76163831b108e 0x47c12185ed0f01)) (q (w 0x165c3d2882e908f 0x10cc66784c90abe 0x183448c883f04fa 0x1ad4343867f0d02) (w 0x9540fd818706b6 0x80c1608295114a 0x12241f788f906e2 0x244c42383470182)))) (q (q (q (w 0xbb4498809704c2 0x247456786dc8b2f 0x1e9450088050792 0x17b43ca88190eca) (w 0x23e4452826704aa 0x12241f788ef11da 0x244c42383470182 0x25c2cb82ed04c2)) (q (w 0x2cca33fc1871262 0x12d436e80d104a6 0x143c1e48ccf0b12 0x19fc4148a011802) (w 0xfbc2cb83190642 0x25c47680c10912 0x99c12a88ef030e 0xbb41308931114a))) (q (q (w 0x80c16081c9037a 0x844060c34711f2 0xb042c080c88423 0x32645b82ad08a2) (w 0x94e3ea85f30fad 0x7bc34d8cad0bc1 0xab446c82c10e2a 0x242c123860704a6)) (q (w 0x7ec0608211012e 0x2fc0c3834708e6 0x1e0c2f7877e812f 0x36446b83ea817f) (w 0x201c411806b1806 0x3061a885ef0e9a 0x14ca06cc8d501b1 0x2e720c3c80b0cc6))))) (q (q (q (q (w 0x10ec637405180a2 0x305a0fdc48108fe 0x1bec05c4211835e 0x175c1ad40b986b6) (w 0xd1e21d87f884cf 0x323a23fc2dd07cd 0x30cc1ce82e51776 0x8fc30583ec85cb)) (q (w 0x16262088b468a67 0x165e1ea88350b45 0x1d7a2d1c0970001 0x11fc1f487bd01b6) (w 0x181e1bd87d48baf 0x182e3fa8697103d 0x2cf233fc56b0e49 0x24422cbc4e10b2e))) (q (q (w 0x1aea340c6eb112e 0x7d434b4687877e 0x34c2ef469b80d6 0xc342a884e881a7) (w 0x11542288c52861b 0xc3424644e98912 0xfb2274c4e9061b 0x15461df86eb1236)) (q (w 0x17662ec85e90b55 0x1734452859d0bd5 0x12240e284e90bb2 0xa7c23744e98382) (w 0x1676190835a853f 0x27fa2e6c2dd0f4d 0x25c15682c109d2 0x1aee0d1859a8bb3)))) (q (q (q (w 0x226448889a30455 0x125437746dd8de2 0x25c15789fe8df7 0x9a613488028e4b) (w 0x12c23cac0970015 0x1cfa0bfc2e302fe 0x1cfe22388cf077e 0x1cfc2f782610e91)) (q (w 0x1384476473f8f2a 0x156428a8c170db6 0x18c2ce83710aae 0x1a7c0ff868303d2) (w 0x15ec23780130e92 0xa6c08f819f0346 0x1cfc39c802b071e 0x111c19085bb012e))) (q (q (w 0xcdc19f84f68d3f 0xcae169832a867f 0x1b6e3e984930fa1 0x1b9239fcc310f7d) (w 0xa446147a587f2 0xa604581ed16d2 0x122a3d3c1a30b9d 0x1af4313480596a2)) (q (w 0xd7c23686a909ea 0x258227ac2dd11aa 0xeec36f804305c2 0xd7c19f82f7078a) (w 0x1674467849308de 0x179c4d986830642 0x1d52170c6ad0d42 0x166a19fc097168a)))))) (q (q (q (q (q (w 0x2cfa1e2c7191832 0xcbc041459b8826 0xcbe2b5822a8107 0x215236fc45f10f5) (w 0x39c0aa48078876 0x594372483f80ea 0x263c244487b86fa 0x126c39a87fc912f)) (q (w 0x129c3a6449b8942 0x1a441f444a18e96 0x1cd600f8976894f 0x7823fec5f116a9) (w 0x19c353847b0a76 0x25c63b876c8a77 0x2ff2461c7690ef2 0x16fa477c7770b76))) (q (q (w 0x1eb426b8b01044a 0x230c2b585f30b26 0x1bcc28e86710cda 0x1de4354871703c2) (w 0x1b4c2f987710ed2 0x19c38182258ad6 0x1e042f98403080a 0x2c922dfc8ef0eee)) (q (w 0x23bc2df80670a76 0x1e042b585f30eee 0x12541dd86ee8a77 0x8a458086030d72) (w 0x1da43bc871703c2 0x15ac36985f30ee2 0x17cc2ca8591033a 0x17cc1c2856b0e16)))) (q (q (q (w 0x95429843858f02 0x135417f85930a92 0x30a22c9c2950be6 0x1c0c2c982250792) (w 0xfbc03387170dc2 0x15ac2dd85f3070a 0x2c02112c53b0f02 0xe163b88769087e)) (q (w 0x171c2a382950a61 0x164412a8259070a 0x122c1f783710cba 0x1c0c37084350912) (w 0x15ac2f980670e26 0x89429d80970eda 0x72428642258f02 0x122c6508488870b))) (q (q (w 0x14c61df88408a1b 0x167210dc1270435 0x1cc01c453b80d6 0x1adc2b886fa8073) (w 0xc8c19085ff146a 0x15c663e880a8647 0x231c09e80f307d9 0x10bc351869d0c4a)) (q (w 0x1742079c3bf123a 0x25c4bd413d9516 0xfec06d82fc8b27 0x7943ab42fd82c2) (w 0xac3d883bf05fa 0x25c005843b012e 0x164a0f2c0970002 0xac3ca876f1936))))) (q (q (q (q (w 0x227c2c941e583ca 0xe661cc875685fb 0x25c3d888e70002 0x1f5c2e987950056) (w 0x16fe2c987950056 0x12d450283310a1d 0x2b9c34943318a96 0x2b4c4e98335023a)) (q (w 0x121c1df83ef13c2 0x79c31785850662 0x1dbc12880db182e 0x1d5c00081c9035e) (w 0xb0420c82550556 0x1ce42df81f70586 0x1f3417e807900fe 0x1e243e787c70f62))) (q (q (w 0x16ec01581e50f2a 0x164c04b879b06a2 0x7962c28c16835f 0x122461483db0b55) (w 0x474573871e85fb 0x1f5434f857b0e46 0x20d445d80ed0663 0x1f1c3e787890f36)) (q (w 0x36c12a81af0fa6 0x1ec447387570002 0x71c14a82510ede 0xbf44f0833507de) (w 0x7dc16081bd03ca 0x16ec2c980971936 0x2c8419844878056 0x278419a84871146)))) (q (q (q (w 0x1e6c17e83ef081a 0x1f4c3e387cf0f12 0x406d8255035e 0x1dbc3d888e70eae) (w 0xa540158c9b04a2 0x16ec16081bd03ca 0xbf604b859303ee 0x6f4198c62f182d)) (q (w 0x121c5f9889e890f 0xbf42d48a05091a 0x16ec64d82c11866 0xbf62c9809703ee) (w 0x3e43ea84870581 0x6bc3e9879b0992 0x10ec2c9809703ee 0x239c17e87cd198a))) (q (q (w 0x2d9c51e40f98056 0x1a9c3e886cd0b0a 0x2a1c23d81b305ae 0x3e466787d506f6) (w 0xbf43e6843b198a 0x239c000875701b6 0xc8404b87b10bc6 0x1e6c01581af0fa6)) (q (w 0x174c2c940f9914a 0x41cc87b0835f 0x25c473802b0fae 0x2c07cc1af01f2) (w 0xa7c3f641af812e 0x47c3c041b3901a 0x9341e780fc853f 0x10fc1db88ce85fb)))))))) (q (q (q (q (q (q (q (w 0x16d44814399835e 0xf14159865e879f 0x18fc0ec81db1832 0xf1411e44878c52) (w 0xb04161829504aa 0x18a4327848703de 0x121e429848a878b 0x17ac1b7850711ed)) (q (w 0xbbc0c481d5129a 0x8f2044c0890c0a 0x172422f41d584be 0x7ac25b836c88bf) (w 0x3622f800c86db 0x12f21b6c36d0ab1 0x161451f84e106c6 0x2424651899c88bf))) (q (q (w 0x12de2c585ea896b 0x159a25ec54d182d 0x17e4334820f077a 0x148c13286d70db2) (w 0x104008819b0a7a 0x89c0ee873305f6 0x179c35f86290c7e 0xa7419d86ab0de2)) (q (w 0x1a0c5ef40418926 0xdfc53e85e705ae 0x83e24c85390be6 0x1222113c8d517bd) (w 0x2fec2974265967a 0x2e0456f827a877b 0x141e109864f0c1a 0x10e621b843911e1)))) (q (q (q (w 0x1d9c2fb89310ec5 0x17dc3dc45238be2 0x148c3ae453d8f82 0xa9404b89008a47) (w 0x12fe2c284be854b 0x1d04407869b0fd9 0x1edc3d1880b0f72 0x15ee04b89fe8a9b)) (q (w 0x164e3b180db0f81 0xad22d5c5f50901 0x1a3215ac75d01b6 0x16fe407859310d6) (w 0x24c45dc85f71721 0x17dc3fe45c78e2a 0xb0c11182be8b93 0x1724406841704da))) (q (q (w 0x172440684170912 0x243c06d80008447 0xf7c3be811f0536 0x1d8440e817b180e) (w 0x84c24c822314ce 0x25c3df81cb16aa 0x88e41285c9101a 0xfbc00080db0a61)) (q (w 0x97c2e4880d046e 0xf82301c0970f7e 0x1d843a982371162 0x25b42f68ca70c06) (w 0x20340e587d30446 0x209413088250b92 0x71424280d287c3 0x229415685d90582))))) (q (q (q (q (w 0x20a429c85e1160a 0x172440683e10bde 0xf8429c85e1109e 0x1f342f88ca687c3) (w 0xf840d181cb0b8e 0x36c44d859c8b8f 0x103c39c875700d6 0x122c59083710756)) (q (w 0x428087c9046e 0x7c046440f812e 0x25c0ab8159175a 0x180e05d80ee8bb3) (w 0x25c2ec888b07ba 0x18cc102855a87bb 0x1214521831107ba 0x103c22a84591162))) (q (q (w 0x25b41298501046e 0x68c04b8afb0396 0x18d4000431187c2 0x114461d873900d6) (w 0x274a207c371086a 0x1d5c06d859d11ae 0xfbc20b806b0002 0x103c1ba84890e72)) (q (w 0xe4458287c906e2 0x68c04b8afb0622 0x67c04b82a707c2 0x103e13082468623) (w 0x20b40608a6b1195 0x25c3e2800101b6 0x72c48f8ae088a3 0xc4420785a9012e)))) (q (q (q (w 0xaee45282bb033e 0x261c11e86450c3d 0x1d242c98611017e 0x205c3f287c10ec6) (w 0x115c13080970bc6 0xf840d28169066a 0x105c04b800107de 0x229412a8311081e)) (q (w 0x104c1ea82d50402 0x11421eac311081e 0x17bc3b38bfb0e12 0xfbc15d83d50a72) (w 0x103c2098417090a 0x232a09ac1350622 0x1ac30542bb97aa 0xf561a887c10e92))) (q (q (w 0x3043e280db0ecd 0x30604b80010bde 0x406080cb07a9 0x2ef405f40c1812e) (w 0x33411d81510c9a 0x32e1468b77040e 0x1d242c98335123e 0x205c3f287c10ec6)) (q (w 0x95404b85e305aa 0x36c19a80ca819b 0x1d9c3a689e1123e 0x17bc40d87e90f8a) (w 0x70c15d80c1019a 0xa845fd82c103de 0x104c20685a904c2 0x178c12a840f082e)))))) (q (q (q (q (q (w 0xf840d281690396 0x409a83ef08e6 0x22940cf8311012e 0x33644187f88197) (w 0xb0c2c1830d0b61 0xef41234135857e 0xa842c341a58692 0x12321a4c247061b)) (q (w 0x1d220d2c349034a 0x25921dec74d0bde 0x5cc0bc82150416 0xf562f1823d0476) (w 0x1a8421781150cf9 0x164c1df83d50c9a 0x25c2f788170fca 0x13cc216440d833e))) (q (q (w 0x193430486a10a8a 0x36c1df83d50c96 0x206c3f487671242 0x1f021eac371081a) (w 0x103604b87c50bde 0xa8416081ef07a9 0x132412a826d091a 0x69459d845b06a2)) (q (w 0x67c24484350692 0x98420685a3048e 0x32e18883e10196 0x274c3e483ef1109) (w 0x193435f86910c4e 0x6436143d58c96 0x1a4016817f05c6 0x85455f89650e72)))) (q (q (q (w 0x8fc12a825704b6 0x178c06d83d5047a 0x5ec0d187c70f9e 0x1ac1b886968033) (w 0x4d439c87c9091e 0x105c55f81ef110a 0x643ab841904da 0x40d187d11226)) (q (w 0x1f5424c8a670db6 0x2bec65389130bde 0x72c04b83110196 0x184a00cc3e10346) (w 0x642e38261054e 0x206a00cc19f012e 0x1f0a016c8170bde 0x32e04b87c10be6))) (q (q (w 0x4d640585f11045 0x5fe04b849914cd 0x1f1212bc5c91019 0x96e04b87b90be2) (w 0x159c25883e50001 0x18dc37880970926 0x18e4449823f0d7a 0xc460bd85e30b9e)) (q (w 0xf563e285ed0f85 0x8721f0c5ef0ecd 0x87604b824113ca 0x17aa120c0970cf9) (w 0x874120830d0512 0x80c12382bf0376 0xafc152821c8513 0x30d210ec2c10512))))) (q (q (q (q (w 0x25c10f82210506 0x208c2f7881e843f 0x87610f821c8507 0x1f5a10fc09707a9) (w 0x1f62144c7cd0bea 0x24921eac7cd0be2 0x2b1c5c043e58c5e 0x195c45f88930b9e)) (q (w 0x5ec109827b0cb2 0xa5412d8019081f 0x4d2228c2a107aa 0xf96497845107ca) (w 0x11463c185f10eed 0x115e00c840f043d 0x1db41c789df0f69 0x103c3e282ab0392))) (q (q (w 0x6404b84570446 0x88e14a83e50a72 0x4dc1b886c10f91 0x139c2ab84c90002) (w 0x1f4c25180971452 0xf9411181c91226 0x88e2938c06826f 0x221209bc2a1026d)) (q (w 0xaac3bd42238446 0x207411187f1071e 0x126453388230fa2 0x4dc1508019012e) (w 0x1e0209bc1cb07ca 0x6406682ab071e 0x17b441382a11226 0x88e1f28bcf026e)))) (q (q (q (w 0x9fc035865506b5 0x211c1b889210642 0xaac489853911f2 0x4dc47682231052) (w 0xa541f280190542 0x4dc0e48c8c826f 0x24c410182c107ca 0x88e13384fa826f)) (q (w 0x1ac16082050711 0x45c14b896284cf 0xe260dd8a54822f 0xe3e3ea85f70f99) (w 0xf963bf85f70eed 0x29441f2811b1741 0x5cc0bc82550452 0x18e4449823f0476))) (q (q (w 0xa0404b81370a7a 0x76431b889904f6 0x2092114c0190bc6 0x9ea22bc8290bde) (w 0xc8422b448f93f6 0x164c06d83e089cf 0xc421f0c40d012e 0x17dc40f43118426)) (q (w 0x1ebc14044fb9016 0x149e44c86cf0de2 0x47c4a883bf0001 0x14542ef845d07ca) (w 0xa022a2c09709f2 0x151436a860d14ca 0x149c31b81d900c6 0x13940f780190bc6))))))) (q (q (q (q (q (q (w 0xe3c04b849918c2 0x4dc0e5821d0712 0x294408b83e489cb 0x3c01e82c7093e) (w 0x13f427c816702e6 0x7640eb827b0502 0x1bd431f860d1366 0x15a42d285630df2)) (q (w 0x318410985e309ca 0xc4427d80970932 0x72c10e8389071e 0x45e09b801903de) (w 0x55c03180d10451 0x7bc08a812102b2 0x8741c4838f0426 0x2bcc11d41d7826e))) (q (q (w 0xafc03185e304aa 0x8741c4838f0426 0x22fc44981d9026e 0x75c14086590cae) (w 0x178c1c78213022e 0xe2409b81ef0032 0x2bac2744117843a 0x34e15f81c501a6)) (q (w 0xb0208bc2c1022e 0x45c12b80d381a6 0x2c141d18374822f 0x45c069853c83af) (w 0x34e1568137012e 0x18dc16081ef0b9d 0x124c2078527052a 0x2cc412985e50426)))) (q (q (q (w 0x72c04b85e90b6a 0x12642f080cb0032 0x4dc0698927142e 0x32c06489268197) (w 0x18f2064c13701a6 0x2314465806b09ce 0xdc40f781c3039e 0x178c1558cc70582)) (q (w 0x32430982470032 0x126463040cb826e 0x72c04b81ef0182 0x4dc0648bab048e) (w 0x30420786ae81a7 0xa8424c8a790506 0xaec06982c1052a 0xfbc2d085a9013e))) (q (q (w 0x6450884890916 0x23c3098bab081a 0x4dc064824704da 0x16144de828281a7) (w 0x10340e982470bd6 0x1f940648457005a 0x3242dc4117826e 0x23c0fa86af022e)) (q (w 0x7620e9c13704aa 0xb5c03183eb1892 0xf841ee83671786 0x104c24287090002) (w 0x72c04b85e307de 0x32430982470032 0x18841264229826e 0x9fc38d831f0cb6))))) (q (q (q (q (w 0x1e5c3f487d90486 0x1f542dc8116849b 0x4dc06482550bde 0x290435086ea822f) (w 0xc9c1ff865b00d2 0x9fc204871b063e 0x1e5c3ec8243049a 0xf2400083e1022e)) (q (w 0xb400c80971852 0x10d412a80bf08ae 0x74c11482951266 0x91c13680d30542) (w 0x324309808f0196 0xf8433941d3826e 0x45c3ec82430002 0x10d412a840d012e))) (q (q (w 0x32c123826d01a6 0x3a208bc0c9026e 0x184c12381a51606 0x247c06088ca81d3) (w 0xfbc24285a914be 0x1dac097800901d2 0xa34186812d1866 0x309c0f781170482)) (q (w 0x9b406981d30582 0x91c10e81cb012e 0x4dc06486131756 0x23e45280cb011e) (w 0x14fc41683610fa9 0x1c3c031863d0446 0xdc41ce88cb09ce 0x9b40e3803901da)))) (q (q (q (w 0x2294547820117f6 0x2fc22b80190bc6 0x91c04783bd06d2 0x6606481370c26) (w 0xe63ea85ef0fb1 0x36c16e83bf0a65 0x25c000817b0bc6 0x3d4425842e811f)) (q (w 0x301c5a884350ef6 0x30641183bf0b36 0x10d41ef86eb0ee5 0x19341df8c070d42) (w 0x3040bd808f047e 0x17a42f180db0426 0x25c00080190b66 0x247407b80f2811f))) (q (q (w 0x1db408f85510536 0x301c16e843507be 0x23c3e287b50f7a 0x25c00080190b66) (w 0x13241d58a4a811f 0x1a3c35f89a107ba 0xefc16e83df07da 0x1f243e88c0701b6)) (q (w 0x16dc0e5808f0f62 0x23e04b80010032 0x16cc270866704c9 0xe6c0c740c18032) (w 0x23e0608019011e 0x226414a811f04f9 0x80405f86470582 0xebc12a8b510476)))))) (q (q (q (q (q (w 0x2814246845b0616 0x103410985e30912 0x32608f80be8183 0x32e2068bd90a61) (w 0x9544c780c90ce5 0x122422d80c1086a 0xfbc06540c1881a 0xe400083e10182)) (q (w 0x17a42db85b3011e 0x652047c019012e 0x5e409181210bfe 0xa5411f827d0456) (w 0xafc327860d0de2 0x1a4c345816d0596 0x14c44e9863104aa 0xb02060c2130bc6))) (q (q (w 0xa5418c819f016a 0x84c48888650502 0x2dbc44b85d8816b 0x2d408a811f017e) (w 0x193432386a11132 0xfbc45282550476 0x72c2f182130182 0x23c1f0840d0032)) (q (w 0x17ac0d88348816b 0x405a80390032 0x142a01cc08f012e 0x125c58283910a5a) (w 0xe400c8b4d011e 0x22145028ae88073 0x199a05acae5092e 0x2d62f580b50b3e)))) (q (q (q (w 0xe600c808f0072 0x1d3c08f829b0d01 0x16dc21a83df0eae 0x1d9c3aa80b5180e) (w 0x25c00083bf1262 0x1d62047c0390032 0x1d7c1b8872f0d36 0x2d3458281d70722)) (q (w 0x404787631266 0x6404b80390eaa 0xa5c106827c8073 0x2d604b8244811f) (w 0x121a060c2051919 0x32e10280c98756 0x1b7201cc0390169 0x32b412340d3886a))) (q (q (w 0x225411b40e98032 0x16cc29287531162 0x3b600c80e90072 0x3ce074841f0071) (w 0x124437989bb0001 0x6f4488850f0cae 0x1ad418c82c1052a 0x2d44066884700d6)) (q (w 0x155c0d483710736 0x25c07984350406 0x6406088ed043e 0x3b407482611226) (w 0x30607480190a52 0x1400e8147021d 0x444050830f006e 0x2d1420c8489091a))))) (q (q (q (q (w 0xe4060826d082e 0xaac45c8450803b 0x2e8c15e83d5052a 0x24c412d85a50406) (w 0x25c0008569003a 0xe41018ad88073 0x29c429140398032 0x16b4208811f0002)) (q (w 0x25c5f285e90426 0x96c09a817b0072 0x114414a8ba307aa 0xd0c498801d0556) (w 0x310c15e81bd173a 0x80c00c85290aae 0x14a41018c43092e 0x1c0422840398032))) (q (q (w 0xefc131881305da 0x226432686910426 0xe5c1ea8b810c8e 0x5ec1368523092e) (w 0x14a41018c43026a 0x74498801904b6 0x25c000803904aa 0xb040dd85108073)) (q (w 0x1bdc350842d0632 0x177421a83bf0456 0xab4278852d0ad2 0x400c85b30a7a) (w 0x184c152838f012e 0x65a01cc039003a 0xb541a2887d0966 0x177415883db0dbe)))) (q (q (q (w 0x249c15685250b66 0x7401c89250032 0x764540835a8143 0x1be437a863f0d06) (w 0x27041b881ef0bc6 0x138c2be860f04ce 0x342ee83db0142 0xab415885250b66)) (q (w 0xe449389250032 0xa9414440a1803a 0x25c49485630426 0x249415682b10ad2) (w 0x7401c89270032 0x12440c040a18142 0x249c00c89250142 0x32050c01d0072))) (q (q (w 0xe449289270406 0x642768019003a 0x7401c8925124e 0x200cc0a1092e) (w 0x220200ec3ef13a6 0x2201cc5e30032 0x6b44d280a181ca 0x2fac2b08465062a)) (q (w 0x2d420f80c90146 0x4c492824703fe 0x2d601c85e30032 0x6400981f70832) (w 0x7dc00940c18bc6 0x20e2064c5e30032 0x1e5a066c5e30032 0x31417e88a70bde))))))))) (q (q (q (q (q (q (q (q (w 0xcd401780310186 0x278407f80fd07d2 0xb430980b507de 0x15cc310815f0072) (w 0x14bc246402d8d22 0x8f4326802d140a 0x184c20680b502e2 0x4c03c83bd017e)) (q (w 0x79c01c85e30032 0x326c066800101b6 0x23ac161825503ca 0x4c04b8933081a) (w 0x2d401c85e30032 0xb02016c0c90182 0x32405a80970662 0x178c00c8013005a))) (q (q (w 0x6461381bd0033 0x1ed410086b28033 0xdfc34d402d812e 0xc607c87d8805f) (w 0xfa201cc1fd0831 0x6435640b587de 0x30600c88c8817f 0x641df856b0ddd)) (q (w 0x110c28e87108187 0x2bdc1ad40c58032 0x1ac54787388193 0xab448082ad0f92) (w 0xc043f840cd812e 0x94013817b098e 0x3444498009047a 0x56c354812d025e)))) (q (q (q (w 0x126457085e902b2 0x95415b8063012e 0x2a3c1308019057e 0xd52074c02d0376) (w 0xadc25c821303a2 0x2aec07440ed8032 0x6ec13880cd012e 0x1ac4c140cd8542)) (q (w 0x299442e40e98afe 0x68c399817313f6 0x1d1c066873901e7 0x1b403787430e76) (w 0x80403181ef00d6 0x1b600c802d056e 0xadc03180f30f91 0x1a43f987ef0fb6))) (q (q (w 0x33400c873d00ca 0xb410081ef00da 0x45406880ec80cb 0x1a6031815902b6) (w 0x25c0358abb0e72 0x80401681c10376 0x1a43e4406d80ca 0x7040dd80971576)) (q (w 0xb60368065005a 0x11f2032c0190901 0x642ca406d8032 0x33600c859880df) (w 0x151a076c0190b21 0x642a040f38032 0x3e600c85ca81ef 0x152207ec01908f5))))) (q (q (q (q (w 0x6432040ff8032 0x45e00c865e821f 0x19a091c0190d11 0x6435240678032) (w 0x4de00c84da826b 0x1aa20a3c0190c51 0x6435541818032 0x65600c85e6831f)) (q (w 0xae20d2c019119d 0x6433241a98032 0x71e00c86e2835b 0x1ba20e8c0190dc9) (w 0x6437641d38032 0x87600c8be083cb 0x1c6210fc0190e09 0x6447942238032))) (q (q (w 0x8ee00c87268453 0x1cca120c0190e55 0x6437f42438032 0x91e00c8944848b) (w 0x11c2126c0190f09 0x643c542538032 0x96e00c83c684af 0x2cb2132c0190f95)) (q (w 0x6409d42678032 0xa0e00c846c8277 0x2182144c0190c31 0x6425c428d8032) (w 0xab600c883a852f 0x1e8214ec0190539 0x6414842b18032 0x7ee00c81fa8523)))) (q (q (q (w 0x18b20c3c019030d 0x6406c42b98032 0xaee00c885c81b3 0x8e215ec0191629) (w 0x6434342398032 0xc3600c86ba85fb 0xb820d9c0190365 0x6427a42e18032)) (q (w 0xc5600c83228623 0x21ea18fc0190789 0x641cc43238032 0xd0e00c87a48663) (w 0x89a020c0190081 0x642c742278032 0x6600c85be8693 0x246444c81a90f99))) (q (q (w 0x204c0d7818f11c2 0xd86449818086ab 0x87a1b3c1af0f89 0x21e405f43898876) (w 0x8fa0d7c1af088e 0x8ec13f436186c2 0x8ee08f84470536 0xc03f81b716d1)) (q (w 0xe3e1098116836f 0xe5e0ca84931901 0x17a45d881df037d 0xc6015803083bf) (w 0xe663e981e50fa1 0x8340e6822d0571 0x30421cec1470c1a 0x2b543d843a383de)))))) (q (q (q (q (q (w 0x2c4a1d5c7d30fa2 0x1f221dec76d0a6e 0xf163ea87cd1062 0x168a1e3c2130575) (w 0xac3b6843d051a 0x60a1eac5b50f62 0x3fc02a820d09ae 0x2bec15d863f0c12)) (q (w 0x1c540a38195071a 0x80464d87c10e6e 0x16cc19f87c30406 0x1ec401587870f76) (w 0x1560f782af0b6a 0x1540b282010e6d 0x1561ea82af0582 0x1f1432e82b30e2d))) (q (q (w 0xa3400041838f86 0xf5621a81150ba2 0xa321edc4550835 0x10f408743dd823e) (w 0xf9621e876c87c3 0x1ec21f6c44d0d31 0xf94204c3dd054a 0xf9600085d10eda)) (q (w 0x239421186230ea9 0x180433882d90f6a 0x9fc4328217008e 0x111422081390446) (w 0x1ec41ee811f086a 0x1ecc3c387bb054a 0x183405f86a10b76 0x1ed2023c001028e)))) (q (q (q (w 0x32d421187551592 0x4e600a87870f76 0x9940fa84d700b1 0xe4428087c30f82) (w 0x26457a87b51112 0x56c245806306e2 0x1e1c3dd875501aa 0x19c30a83ef0f66)) (q (w 0x4e439b801501a2 0x141425640598002 0x23c4328059115e 0xf7408f84350882) (w 0x5402382a50f62 0x1a8430689d3076a 0xfbc05f81470d22 0x1ee400085d10eda))) (q (q (w 0xfbc4e9404787ca 0x174400080bf0d22 0x111c17c828c80b3 0x1f143b6805901a2) (w 0x1662e88001008e 0x1efc2f4820f14e9 0x1f0c0008505161a 0x1cdc05187c1082e)) (q (w 0x20141a58371192a 0x174405f86851486 0x10545a8850d0f6a 0x10fc166408f80b2) (w 0x38418a861d085a 0xed44bc8015015e 0x1e1c3dd83bf13a6 0xcd400080f10f66))))) (q (q (q (q (w 0x2fc35086911486 0x14343da81810de6 0x1354385841516a2 0x23c3e28b4f01da) (w 0xfbc2e880670e06 0x1f0c02c80a30f82 0xd3455b408f882e 0x26343da409985aa)) (q (w 0x454450886515ea 0x5406880d50296 0x1a4435083e707d2 0xf6400080bf077e) (w 0xfbc3c387bb0792 0x16404787550ba2 0x274c4638180815f 0x52e06880010273))) (q (q (w 0x1ef426485850989 0x421081ad0182 0x84011801303ea 0x28441b8815b010a) (w 0x2c843e088a30e6e 0x122c05788c50f6a 0x174404788a10296 0x2bc04c83ef00b2)) (q (w 0x23c02c8a110916 0x11646638182811f 0xfbc0478435106a 0x177a047c0590ba2) (w 0x4d42b480999166 0xfbc15782bf04aa 0x1db40b087b8815f 0x2a3a0a5c45d1162)))) (q (q (q (w 0x58439b876d055e 0x11c1d4418382ca 0x11643b6815f0e6e 0x1d540a581830f72) (w 0x10d42e884088297 0x215400041838002 0x1f0c49887c1071a 0x10d42e88a5104da)) (q (w 0x1db422c87b90296 0x31c004420f8306 0x2ed210dc21b1882 0x117410d827f9912) (w 0x39c0a08c408437 0x86e22e821b107e 0x50e41f80750285 0x554052805d1769))) (q (q (w 0x174039828680bb 0x86c41a81431142 0x83c39b845d006a 0xd60a581830eda) (w 0x1c9202ecc5b1141 0x2d0460e85a70212 0xef2052c2af0912 0xabc099833f0b02)) (q (w 0x1ee2099c2d3059e 0xd40998165014a 0xb0452884290e6e 0x276c5a040a5855e) (w 0x4ce1578a110912 0x1efc0a7811500a9 0x1ee446688b70386 0xabc16080a50266))))))) (q (q (q (q (q (q (w 0x11c2444055806a 0x1543b681630f72 0xd601a84290e6e 0x23a2023c08f1409) (w 0xb0c16087c307da 0xd43e285d10832 0x1563dc81610eaa 0x1ee40b187370402)) (q (w 0x1db2023c76d008e 0x15665a820100aa 0x15dc3898b0101f1 0x111c09a806704ca) (w 0xb0c1608255052a 0x1f142e887b30f0e 0xfc3e083c9006a 0x122445187c307de))) (q (q (w 0x1d540b087b906ea 0xfe100876d00aa 0x1d543dc8a430911 0xfc39b815f02c6) (w 0x118201fc0470eda 0x2023c03f006a 0x174415087b107ba 0x1db4160803f086a)) (q (w 0x27443840558402 0x1234088830f006e 0x56201bc41704da 0x1232052c03f07aa) (w 0x147a088c047011e 0x74c1ae833b05b2 0x1a8430682670476 0x51c3d887130d0a)))) (q (q (q (w 0x14e41308067017e 0x20444687b513ce 0x26945da80e501ce 0x17443d98c290792) (w 0x18c21a80350f8a 0x20d4052809d06e2 0x57c3aa80010222 0xfc02380550e6e)) (q (w 0x2ed4085403f8eda 0xfc02e8158808f 0x1760638c1e80ab 0x1cc023409d80aa) (w 0xfc02a805d00aa 0xaac0548150808f 0x424083803f0402 0x11e023803f00c2))) (q (q (w 0x43202ec27f007d 0xfc023805d013a 0x307c45088fc808f 0x1540238033007e) (w 0xaac11881508067 0x140a02ac03f008f 0x1864e5805d9142 0xaac0a4409d98f6)) (q (w 0xfc0938bdd0092 0x2ed41ea81568093 0x2024c0550092 0x12243db87b9100e) (w 0x9b408482030f86 0xcc2e882bf0582 0x55c0248141027e 0xfc5da80350f8a))))) (q (q (q (q (w 0x55c08082188067 0x12401f8033024e 0xfc02480c700c2 0x1262f482a88067) (w 0x123402ac30b0659 0x23c0e281bb0092 0x210a024c035007e 0x174402487bf0e42)) (q (w 0x7040e781ef0f8a 0x324c39b80350386 0x1f02024c08f007e 0xfc244804907be) (w 0xc1c4ff4049811e 0x12424487c3086a 0xcc01a87c50ba2 0x317c09c4035811e))) (q (q (w 0x2ac401f40498002 0x2dbc39b4035806a 0x1d5401a87b902ca 0x324a019c03f0066) (w 0x3440244035811e 0xfe2e8806302b6 0x29cc1f480d50629 0x462f82df01b2)) (q (w 0x1d543d987870f76 0x1a141ae835b0d22 0xd439b85d1017e 0x22b43e282f506e2) (w 0x1ed42298a010f82 0x12342448b51072a 0x54c004403f807e 0x1e645f58c6b0093)))) (q (q (q (w 0xc52030c06300d6 0xefc14689790166 0xd6c1ae80d905be 0x1a14379800100c2) (w 0x1ed405f8181007e 0x280417a83950f82 0x10d45a8845306e2 0x22b4244848d0f8a)) (q (w 0x17443d987870f76 0x23c3e180350e6e 0x1e6403580d8807f 0x1c442187c10f7a) (w 0x114c1ef89a90b0a 0x23c456848900aa 0x174439b803f198e 0x27c5d94035806a))) (q (q (w 0x1ac122403f998e 0x186031824480ab 0xae2038c7a71015 0xe0407e409f877e) (w 0x2a60448008814b 0x1dda059c18b0f99 0x2d743a0875d02be 0x35601583dc818f)) (q (w 0x3663b781630e71 0x742080c6c9026d 0x1ee41f7803306e2 0xcc3374107811e) (w 0x23c3dc83ef0213 0x219c2ae87bc8217 0xdec3e08abd0932 0x23c3dc83ef06a2)))))) (q (q (q (q (q (w 0x2132086c7c50002 0x2d2c1da41118216 0x4443e0838d0e6e 0x4343da8001020e) (w 0x7440c088c70216 0xcc1f7808f0f72 0x4365258736820f 0x43c21a80af00b1)) (q (w 0x19bc3e281070f86 0xfbc04787b90ba2 0xa3c02c40af8066 0x88c1168578820f) (w 0x38410b81210aca 0x19b447886fd0c36 0xed421b801505ee 0x7440878139077e))) (q (q (w 0x1ec40c086f3118e 0x16340788857020e 0xfbc000841b083a 0x1ee401987b30f76) (w 0xcd416982cf011e 0x38605787c50f32 0x3842dd83670216 0x1f1408487b881c3)) (q (w 0x2fac5b0804881e3 0xfbc20e81d118d6 0x23c3dc80590066 0x72c05782d3059e) (w 0x1dda024c0e10ba2 0xadc1b3408f86aa 0x38606d8138815f 0x15ac32e82330571)))) (q (q (q (w 0x1d9c3b283bf0272 0x38407841078eaa 0x1bcc0c040e1820e 0x1f5412d877e81e3) (w 0x42646f85aa820f 0x216042818903d9 0x42e3e68cc50789 0xad2088c6b10e81)) (q (w 0x486348888f00da 0x2042093c3bf04c5 0x2e2c0ab4133895e 0x4de46880be826b) (w 0x230209fc0970aa5 0x170415c4141888e 0x84c1df8257051a 0x52628b83968287))) (q (q (w 0x3fa0a5c12f1405 0x9d4417414f8992 0x54e0bd81e482a3 0x14d20aac0971855) (w 0x3a45c441838406 0x382074c243028e 0x5e424740af815e 0x7644b7811b03e2)) (q (w 0x4c0d1806b061a 0x51c31f860d0a0e 0x26141d287ed0e82 0x1f7c16182550306) (w 0xa6c015880d1012 0x38616980970f72 0x4c08dc2130481 0xac40680e103fe))))) (q (q (q (q (w 0x25c3dc87770536 0x18c53283c681c3 0x68c0a3863f03b2 0x20340f781ff0026) (w 0x1f3404b87b90056 0x62606d81d48307 0x62e14a81150619 0x4c16082950235)) (q (w 0x25c3dc802b101a 0x1e407083ac8237 0x24ac4da81c90116 0xbb408d81cb0582) (w 0x642070c1830f9a 0x2e208dc097037e 0x18c03c80b994fe 0xac40680bf0d0a))) (q (q (w 0x25fa0c1c7ed0f9a 0x25f20c8c15b01a2 0xac0c0889318e2 0x6fe04b87b90f9a) (w 0x6cc4c6802717cd 0x4a40978bff128e 0x25c138800b0326 0x22c0c14193822a)) (q (w 0x64c07081bf101e 0x3840c1880e8327 0x2e20c1c193110e 0x98405f880f0d0a) (w 0x18c03c81830016 0x221c3f68097101a 0xac1c740b98326 0x64c05c81588307)))) (q (q (q (w 0x7bc14a83488173 0x64e12a82c3057e 0x2e605c82550ba5 0x29cc1a980df07d5) (w 0x11e41bc82890862 0x6ce05f86a10d22 0x2d4a064c0c906b9 0x1bcc0dfc2c90596)) (q (w 0x68c14e41c18302 0xac16582c70e2a 0x4241f341c38f8e 0x1cec3ef816307f2) (w 0xdc41cf839b0fce 0x1dc40f5836d0236 0xb14176808b11d6 0x1f7411781ff0592))) (q (q (w 0xd7a084c1ff0c0a 0xa74342819f188a 0x4243ed811b817e 0x1f1c01581c303fe) (w 0xb2c16382c504c2 0xb1c162811a8213 0xb2c4d5411b8596 0xac0e1c0f10592)) (q (w 0x2af41ed8b0c838b 0x1bc40df87e90a4a 0xb141f783e70d16 0x7263ee87e70592) (w 0x73e0e282a50f8d 0xfe43ef889d0911 0x1bdc34886a107ce 0x7240e787e9037e)))))))) (q (q (q (q (q (q (w 0x16dc16887e70fba 0xb1c16281c50f8e 0x42608487e30592 0x17c25e81ff0ab1) (w 0x8bc0e187c7036a 0x1f1a0dac109092e 0x153c25a41bf8386 0x6d40df849700be)) (q (w 0x65202fc109045e 0x1e740bd84b10d7e 0x1f8416582c500be 0x1ea43ce405f8212) (w 0x17c01582b70f8e 0x1f1c015811a80bf 0x17c3f181ff04c2 0x14540ff85548237))) (q (q (w 0x26cc25584f70992 0x1e6c0c081950d7a 0xb2c16382c50236 0x4243f0805f0fc6) (w 0x1e7415b81528237 0x1f8402f87e30236 0x262202fc2c50212 0x1f8a084c2cb058a)) (q (w 0x42451e87e105a2 0x6543f386bd1366 0xb2c16381c10302 0x1fa402f87e5056e) (w 0x70a084c79d054a 0x4243e3879d056e 0x46e0e287c68213 0xae01588f50f8d)))) (q (q (q (w 0x4542194153817e 0x6d616482c70dce 0x26cc51e82a70fd1 0x1f8c14e8195033e) (w 0x8bc16582c7036a 0x1a84015805f0fca 0x159a02fc10902a6 0xb2c02f820701e2)) (q (w 0xae08d802b0592 0xae01580970f65 0x2cda02fc8c50a15 0xae408b81390ad2) (w 0x43c1c5882c81e3 0x19c35380650cde 0x1dd41c6811080cb 0x19c353806503f6))) (q (q (w 0x4261b8827680cb 0xa9404b88d90279 0x2e04b800b0062 0x332018ccc50f99) (w 0xce44b040cd8996 0x8a42168433007a 0xefc1fe83f3146a 0x1a5201ec00b0056)) (q (w 0x102c1af84331122 0x1e3a08dc02b146a 0x4f60b3816d134e 0x1fda0a9c5710ffd) (w 0x2fa0b6c00b0686 0x2c0a341b58016 0x7060058066837f 0x2ab20e1c00b03a1))))) (q (q (q (q (w 0x2c08b41c58056 0x63e005818e822f 0x1d8c40787750645 0x73e1ee88028393) (w 0x2c05f86850191 0xdc44018bb703a3 0x203c45787f50916 0x111c4358441105a)) (q (w 0x205c3c980ab086a 0x23f4092877f01ca 0x241c0e787d483ab 0x23f4092877f000a) (w 0x43a0e7c00b03aa 0x2c146410f8016 0x41c241801883ab 0x200c1df880f0eea))) (q (q (w 0x73c3b1874902be 0x2d424440198efe 0x27bc32684350d22 0x10ba05ac3bf12fe) (w 0x1a44350801d10da 0xafc14a89110cb6 0x1f0408f80b504aa 0x164c5268019077e)) (q (w 0x1d8c04b88030efe 0x1f0200cc95d039e 0x2c0a3864f12fe 0x203c0b28064816b) (w 0x97c528882b007e 0x1c743a480b504aa 0x3ac3e088030ec6 0x73c00c80d10176)))) (q (q (q (w 0xc7c00940b58016 0x47c387890d00c6 0x205c00380b50efe 0x3ac3e080d104e2) (w 0x66005802b0032 0x164c05f86910f55 0x2d6005822f1006 0x2d41b489051055)) (q (w 0x164c05f86910ec6 0x2c11781cf1006 0x3ae00581c8816b 0x331a083c00b0271) (w 0xfd441581d106e2 0x56403181070802 0x164c05a874901d6 0x205c3c980ab1006))) (q (q (w 0x643fa81cf0ec6 0x1f0205ac22f024a 0x74205ac0b5074e 0xfbc1fa848d06e2) (w 0x164c3878063020e 0x1e4c05580071006 0x9c40e78763102e 0x25c05a80190fea)) (q (w 0x203c3ba83e08033 0x644078c990016 0x660e780b50efe 0x1dd404b85930271) (w 0x2d600581cf1006 0x3ae005817b0311 0x1804279801703b9 0x2c19d867114c6)))))) (q (q (q (q (w 0x309c0aa40178056 0x4c00b80f9052a 0x28141b88bf30192 0x47409b842d091a) (w 0xefc1f783f507fe 0x1a4435089d30282 0x2fc389863f0d0a 0x200c2238067028e)) (q (w 0x30cc03180d1105a 0x2ac0ac8157079e 0x73c3b188170f26 0x2d400c87d5025a) (w 0x1409a800b0efe 0x643ea812d000e 0x263c06487f4800f 0x20ac246848906e2))) (q (q (w 0x4e448283ef07ea 0x1d8c40b87930156 0x2dac03180d1039e 0x1a443428be31006) (w 0x1f5405a8007017e 0x1432003c00b0032 0x76a00bcbb3189a 0x2c0ec40198016)) (q (w 0x2d600581dc80cf 0x8fa05fc00b0479 0xac4b240c98016 0x4960058a3281f3) (w 0x19ba096c00b0cb9 0x2c09141358016 0x4e60058afc8247 0x6520a3c00b0301)))) (q (q (q (w 0x2c0d241818016 0x6960158676832b 0x19b20e4c02b0bfd 0xac33841cf8056) (w 0x76601585f883a3 0x6b20edc02b0679 0x2c00941ad8016 0x776005895a8027)) (q (w 0x1b1a0f5c02b1729 0x2c0f241f18016 0x80e005821e83cb 0x1122107c02b0a3d) (w 0x2c38b421b8056 0x88e0058242843f 0x91a114c00b08cd 0x2c126422d8056))) (q (q (w 0x8c60158ad0845f 0x99211ec00b0f3d 0xac127423f8016 0x91e00588308487) (w 0x2152126c00b0511 0x2c28d424f8016 0x78600581e084b7 0x2c2132c00b0559)) (q (w 0xac3ad40b18056 0x9ae015826a84e3 0xc0213ac00b0561 0x2c0c342778016) (w 0x8e60058238830f 0x9fe005802b05c1 0x201a144c00b0621 0x28d8016))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491030),(3,16107331696),(5,63),(6,1139543212648005808),(9,1425454),(11,123708950945945),(12,1360113478899384334),(14,188031052464150),(20,8634112168222034092202),(21,67),(22,113261576314895),(23,34155954825249060334985233),(24,1008908581313650746),(25,12214255649),(26,123707273224246),(27,1121520017105690768),(28,136900942962833),(30,471006293541822030622522963700111489777670),(31,136904298848413),(32,1382794583201389943367179211998806058018848802),(35,14765236372),(36,14564114486),(38,704545),(40,8707921675161204768911),(42,3800385093794521276433),(43,1695919),(44,119309226704950),(46,113809990762630),(47,75566571647587286674735313),(48,644071375254192175),(50,5111761499044532286555978885218336),(51,1360113478899417102),(52,32439284391951),(54,1585320401323098144),(55,1693419988130136120),(56,6125857220424669676987534625079343),(59,1040445877024596103),(65,1058459725174530187),(66,127005338452103),(68,9224430509774693851271),(71,1135030263883202656),(75,183),(76,139104597278908),(77,1396217599444344887),(78,13892821145),(79,63777513390130),(80,84122774093958),(81,132506251927705),(82,12987016787981905887309),(83,9150639026581760762008),(84,75566534736074292029702282),(86,32040297801453765893636102),(87,623996741465608849280840949807),(88,297135835857889432578000748568),(89,8264979098125117898785),(90,1360112928808026126),(92,128657894269024),(95,1396146674501730326),(96,508963937866727472),(97,563016480452173886),(98,563013732679655486),(99,1008892088639684641),(100,1396146124410372118),(101,16175079569),(102,13872496541113814548536),(103,8302007695911230292104),(105,1032518466545888694014006714394),(106,50583373832221),(107,1558298802350678045),(108,6862891436133170233377),(112,1085496168090648672),(113,16175079631),(116,569514684466248475120794722346),(117,93696215596118192817561625),(118,1693419988130267224),(120,616568491712128474677466513430),(121,1657386792527724592),(122,1035913683047768091),(123,1657386792527921232),(124,264949393471234821048244518918),(126,1585320401323098192),(127,1657386792259289136),(128,1000369195234265582234898202696),(129,1116994972370542650),(130,8892019777293851410572),(131,5906292758),(132,932353984046964811),(133,594278926303777262651434287136),(134,8892375593002977378320),(135,53332488683552),(136,8264825971336050040848),(137,1666400588180938805),(139,30790016974870),(141,2121223767992764310939105142015543998687321222513984421894),(144,1062220259160979273055004450848),(145,544983387359035417),(146,68725986967626),(147,1540284404713578521),(149,842270998262947987),(150,68727597629496),(153,1135043460572577885),(154,68725987016736),(155,391858252256100374),(156,508960090381549647),(157,15385147571206043172946),(158,1612415116274950179),(159,135802304028842),(160,1558314196385636378),(161,4612077865683789471770),(162,136354475475033),(163,420),(164,4612194984016065577002),(165,12550545547),(166,11585118287070851620893),(167,1657452763560935472),(168,1135043460572610649),(169,1035951069798907993),(170,846779545692618903),(181,24830951459),(182,74961001311562375147143200),(183,1819509228529057826),(187,13208413748962376736809),(191,1121528814071767214),(192,424),(193,32439351566358),(194,7600743172038122463310),(195,8634112177562647789606),(196,93696215524046854884212761),(197,851265548905308207),(199,416),(200,1396193953770307639),(201,114861530230044503286054969),(202,58830046773327),(203,16980558059),(204,1585335794821431328),(210,14942407690241203429452),(211,13355924648406880313355),(212,14021083914122044071965),(213,1085493966248730794),(214,56630755123279),(215,563008782595235866),(217,136129065442891748662154167121806390206490),(218,428),(219,1058472368484507787),(220,129205167112331),(223,432),(224,413),(225,53332220182560),(226,2028456387322359838346022978994186),(227,3383355),(228,1823976541990764550),(230,11585037196439035723823),(231,1824012830304206920),(232,1837523629186318408),(233,414371851608121373),(234,6174728218),(235,139104932864145),(236,1751918947952836614),(237,1012735900393213761052850970642),(238,5050929127934261315144297748938774),(239,75869282744861207026852011),(240,68727597793372),(241,9076838540037661704326),(242,58830784872486),(245,31133529438104464922918922),(248,563012083009781840),(249,13577348635934796931113),(252,129204361502862),(253,12987642818567015628832),(257,53332488618016),(260,1666390692912095282),(263,4132561623150076985416),(264,1058472368484516015),(268,1507485),(269,14942425704640249831496),(270,13577312602188029493265),(271,68727597662268),(273,26391433527334),(274,9150287690828867944476),(275,481929145895927870),(276,68727262158908),(277,1666395639640449079),(278,63140865388219903370051416335550390344),(279,53331481591834),(280,1823990286959992838),(283,139104395993304),(284,544999332492271641),(285,114860719424487788259008541),(286,544997684231733304),(287,66527433523256),(288,481918149437308975),(289,14942371661443848871953),(290,463901001410535438),(291,508960090113040416),(292,123709018439833),(293,114861530230040104836759632),(294,6174687258),(295,544988887400505424),(296,837755300987248698),(297,3948067150369521066031),(299,32989308706842),(301,747788327911460538984306098190),(304,1974459),(305,12618009843415447429145),(306,463919145969901590),(307,14020088505352482938909),(308,13651671607113933520946),(309,14315123814493300858897),(311,136351657099416),(312,15052993577442018517068),(313,1058472370161959051),(314,481941790816600143),(315,623994323983120669881689301039),(317,1414163272303001642),(318,1414163272303001626),(319,32342566154381060164829198),(320,1414162721943142426),(321,463901001343385614),(323,10336018570),(324,32342566095827116572925966),(325,8855446057364291846193),(326,563016480385065040),(327,16980074653),(328,12987052816778924843040),(329,117270416639030957860732957),(331,32439284351002),(335,1116978477548396571),(338,2072763),(345,499769),(346,103371422402995742141243447),(349,481917599077490714),(350,14020088509751939129436),(360,136904970133691),(365,1126029114626752651),(370,1135030815048302737),(371,103375185313602399407554632),(372,109412398870107954765848623),(373,100065759838342),(374,1974429),(382,544999332425162777),(385,113808983597131),(388,128108541304966),(393,1117015865373171770),(395,1414234198319259698),(399,2028404387190879880142281521676302),(404,12175328513094859710491),(405,1121528814138679501),(407,13651153631024781942839),(408,563008783132565583),(412,1504253408134668358),(416,15200626076826045120544),(417,4464548962835691454496),(419,1135020362305347662),(428,1504246261309063238),(430,1504246261309030414),(431,1504245711217672206),(432,279253416822489110),(436,136904298438801),(441,16510705851),(450,1126029114627039402),(452,563003285104476192),(456,139104932864207),(457,70729872118832601561677962),(459,486447590540820522),(460,70730646787437730873163814),(462,3947972561032108744751),(465,11745411121),(469,886435798775119776134115835951),(472,14020088512500382474269),(473,12987016787981905813536),(474,188022394642502),(480,11745280145),(482,594278926303777227467062198304),(483,481917599413035034),(495,1121528813467705501),(500,1540279456911474710),(501,1540279456911376406),(524,16711549081),(527,132506252443801),(530,139103321661585),(531,1974333),(532,2072721),(534,190221686292554),(540,14315123814493904764994),(549,1117024664016519257),(551,139104999973021),(559,75264524642109966758838415),(561,100949475365906288218857486),(564,100949106403997718168330257),(565,12987052816778052313120),(567,1558304301116940314),(570,16980590685),(575,12618036865563303231567),(586,194620672491619),(589,3031141),(592,111834936590338226538299408),(595,1932092624492707862),(603,137455598354614),(605,74658807209566260442775686),(607,1121523866068074662),(617,74962293200719307437891782),(622,13282196222757367775272),(623,13282196226605859799080),(629,1108013067185471559),(630,1139543212648317117),(632,16980541675),(645,9224435015574619824334),(646,123709823770777),(649,9113750042583590322314),(656,113809789468807),(669,12322906970383876218897),(673,13651644583315535151154),(677,131957033476281),(678,4868347825001918953402195382108247),(694,138554975797434),(695,1117025214175879373),(701,16644538520),(703,8486322008206566809616),(708,1121531562716397721),(715,9298280541963484373192),(718,1504261104783187982),(721,86),(727,1130540410768654489),(737,126454374121488),(738,13356005721448725102671),(742,108203325476540737525571663),(743,11142297321521979711530),(747,846820506821127387566534443087),(748,927837191085949072),(765,1035941727305842822),(766,1747451634491129890),(769,819740354534367366),(771,8855274878243026100282),(774,3547451),(776,8855473083357954695207),(779,3514641),(789,3187043),(793,16174776465),(797,36574286124867380446691360),(799,3547439),(801,136904298856652),(804,132506722099345),(807,3547447),(808,995409880751382726),(809,1080977169931051089),(816,3187015),(817,1053968771675086944),(821,3318087),(826,247614002861602096447494873094),(828,12987016787981905428497),(829,3187019),(831,4612231016111887859772),(834,3514703),(840,3514711),(848,3514715),(855,8855274904080005603375),(862,3449191),(863,3481959),(866,9224493565668646207662),(869,1625854444552126498),(871,3416427),(872,1540287703248658454),(877,1053968769124950074),(885,1558296054108479517),(888,3416435),(889,3449203),(896,1414199006430904349),(899,137451504287898),(902,100953939941889616323723278),(903,102265051529354),(910,13892796561),(914,139104865198232),(916,137454725906634),(918,819738705199775887),(922,114363102060679),(927,1053968768856514614),(987,1080987069696835665),(1013,72543814246047864993816657),(1049,13892722715),(1051,1053956125748215946),(1054,12322933991431280402446),(1058,13577312604388730871887),(1060,12323479009999991726094),(1063,2039961),(1064,7627097172625338603273428251639856),(1068,1117016416606290072),(1069,113811198713995),(1071,1035947225267167434),(1073,190221686333514),(1074,190221350682650),(1076,1008892084880891931),(1079,12617964804669589348377),(1081,1080966172666945587),(1082,11142315338119512449038),(1083,100949106358957873603928081),(1087,123709018415257),(1090,132506252411087),(1091,13892968602),(1093,102265051635847),(1095,3514721),(1097,3449143),(1100,3416379),(1102,190230343336010),(1103,1433742),(1104,10537361542),(1106,184),(1108,1139534415615631567),(1109,139103322177743),(1110,139103322177693),(1111,139103322103961),(1114,12618009843414642122777),(1118,139103322177681),(1120,190221686333466),(1122,123709286916303),(1123,3449175),(1129,12987070839973862826016),(1132,2072751),(1133,1116992769656299574),(1134,1117015865104736310),(1136,3416445),(1137,13893066891),(1149,11745312907),(1150,10336018579),(1151,12550611091),(1154,1540297598852866070),(1155,12550627462),(1158,13892968595),(1160,1414163272303042586),(1164,3416411),(1167,9261310487121888723118),(1169,1053921482944110608),(1174,123708951339183),(1176,2072817),(1179,123708951339206),(1180,15772115098),(1187,138553498763357),(1188,1112523810551546008),(1194,1053956125546889354),(1207,91277847263391892178780174),(1214,11745411214),(1215,1396148323836420118),(1217,8486430115490425069607),(1220,13208332681418425950255),(1222,13892763783),(1224,1126029114626760843),(1225,1112518315744649355),(1226,1126029114626883693),(1228,111225640025575111036100625),(1229,1139543212648317098),(1232,108202698242195238399959087),(1238,16712130787),(1245,1666385744035799095),(1250,1666456662535790647),(1253,13892788359),(1257,188022394642454),(1258,13577366650333239574576),(1260,9150670557827942711496),(1262,12322888959833724805134),(1264,136904298930380),(1265,995414828620832910),(1267,1080981022584717456),(1269,75264709168105197135397064),(1270,129204361674891),(1273,237),(1282,15101264077),(1286,1204366),(1288,15101296841),(1290,1053965468308422745),(1291,136355549880545),(1298,119310837670022),(1306,247613398214211335395356065798),(1307,1135035756072149085),(1308,1507473),(1310,13356005721448725102666),(1312,247614305056154502556540813318),(1314,16175136976),(1315,1558314197057093658),(1316,114363102093451),(1318,13892763793),(1320,16980050077),(1329,262473514573395310948597170186),(1331,9187564043226314096814),(1333,1035942277397692616),(1342,74962477695182193261347014),(1346,11812593806),(1348,222108463186019),(1356,221199),(1357,100949475365906288218857546),(1358,1121528814205984976),(1361,1053956675907190982),(1363,139105000128732),(1365,13355827335),(1373,1058449279075926186),(1374,1139543212648243404),(1376,1974456),(1386,13208350699117684908079),(1389,1540153),(1392,1126003273486483626),(1394,16779256039),(1401,1163287),(1402,2028456387322359833842423351623686),(1405,8633913996085943459883),(1407,96218408689806),(1410,139104932864208),(1411,221207),(1412,114363102445713),(1419,9150693078025170075814),(1420,132505110978665),(1421,74357461319984127709397126),(1425,13577366650333038387277),(1427,132506655137993),(1428,1139543212648308937),(1432,9076843046387410452654),(1439,9298280544712934490313),(1441,8855364996965891448886),(1443,1121531562716496025),(1446,139104932946151),(1450,128651182866538),(1451,1139543212648317134),(1454,702645114417979425),(1457,132502896591014),(1463,1286289),(1469,936862532349649030),(1471,6774785364839402055363476773617711),(1472,1396148323836420134),(1474,1053969871657287846),(1477,98416425255046),(1479,777502516148493539412450148399),(1483,8634112112688173015079),(1490,1666385741552508947),(1492,1108012517093924999),(1494,100065759912075),(1495,8486511180284925698087),(1496,9187586566722344992934),(1503,11208343687),(1505,1013431426153570446),(1506,15101190289),(1510,132505111339184),(1511,132506252337328),(1518,10537255051),(1525,11745304711),(1532,6936818044912077586578),(1533,1532049),(1534,138548934877277),(1536,1117025214511497392),(1537,9298194954321929101383),(1538,1558298802887548957),(1539,136905372737756),(1540,12987070839973862440977),(1541,747786514375139103323181146126),(1542,1008908581582118970),(1543,1441963),(1544,11812593830),(1549,1130538211745661084),(1554,109412398870107956040917039),(1555,1540267),(1559,103365838463119),(1561,138553566240924),(1563,15100256345),(1566,96768768532615),(1575,13355929156955920621615),(1581,10268844167),(1586,12617900177),(1588,9298276032309361516649),(1589,11745337483),(1591,1134990677303369817),(1594,16778748061),(1597,10537345171),(1599,11745312913),(1602,9076838540037661704335),(1608,9297843639464321851425),(1613,1433757),(1622,16980574443),(1628,1121528814205984849),(1634,837753100084912186),(1637,86321461862534),(1639,1974504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521673 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x892060c00b0181 0x2c18f42258016 0x2c062429d8056 0xac0058040818b) (w 0xae01584388083 0x30a113c00b044d 0x2c1a140c38016 0xaa6005867e854f)) (q (w 0x42a074c00b01d1 0x2c0a4410b8016 0x4de00581368293 0xe22156c00b0789) (w 0x2c1cb42b18016 0xae6005896e856f 0xd82162c00b0731 0x2c1ce42c78016))) (q (q (w 0x50e00581428593 0x6ca0c4c00b0311 0x2c07841b38016 0x196005806481e3) (w 0x2ec2005c00b013d 0x25c175409f8b0a 0xb361ef8c068597 0x1fea167c73516f5)) (q (w 0x85c15d42b5856a 0x1ee433c873685a7 0xdc410142d58f82 0x76c19c827085b3) (w 0x1b22138c0dd07c6 0x67428c84dd039e 0x129a0cec0ff01e6 0x8e408b81b50abe)))) (q (q (q (w 0x6d2170c25f01b6 0x6443ec42eb8d22 0x25c3e288fb025e 0x1fe0a3889300fe) (w 0xafc0c8c29504ad 0x1f6408a807f04aa 0x1fe09780970f8a 0x9f20d3c325034d)) (q (w 0x1d7a021c27b0086 0x1d6213ec74502ca 0x17f217ac7f704be 0x81413741d983b2) (w 0x223c07e837d0e5e 0x10ec09c8763036a 0x2efc004426f8ece 0x16cc48680a885f3))) (q (q (w 0xade02082b68153 0x30ba180c3f11469 0x45413d8159052a 0x9ee0cf82970426) (w 0x87a183c8730f81 0x15ac11c430b8876 0x60e12f81828473 0x84c12b82b3022d)) (q (w 0x1ce40af876e822f 0x1d240af877e8567 0x8f612f823c861b 0x163410f84470449) (w 0x1d1c0af877c861f 0xb1e5d782c682bf 0x8963c182250efd 0x5ba188c88f01f9))))) (q (q (q (q (w 0x7dc00943158436 0xc8e0de8c26863f 0x220c8c1150321 0x248c1af432d800e) (w 0x73c0b7433b907a 0x3da19ec5751646 0xcf41c3824f0b7a 0x1c0c12e825901da)) (q (w 0xfe40e0823f0dc2 0x1dc177839281ef 0x15dc18a40778006 0x93c04c8828849f) (w 0x135426b80fd086a 0xbb42b48825071a 0xfe4037823f0556 0x86412a826d104e))) (q (q (w 0x7043b0888f0e06 0x2dbc3a38165036a 0x1be02688150f22 0x3f4052838714c5) (w 0x74c114888f079a 0x216c00981b5049a 0x205441281390fe6 0x20a414d803b087a)) (q (w 0x1df40b187470852 0x4bc3e9810500de 0x5640ad81150096 0x1d840b1874700e6) (w 0x12e037877d02c2 0x4540da81b30621 0x39452681570fe6 0x1e4462d804b0012)))) (q (q (q (w 0x25c3df804d102a 0x1d1c0b08761087a 0x12e037877d02c6 0xfe441382010831) (w 0x5843a387610096 0x134037877d02c6 0x1be21e82030097 0x316c47f814b0011)) (q (w 0xdec107826680e7 0xec2148a631052 0x1cc3e9843d102a 0xa7406f88008077) (w 0x1fcc0318013146a 0x394526815b0782 0xf2c01d80090156 0x1a8406b8c05045e))) (q (q (w 0xbfc0e081b50e26 0x12c40a879100de 0x47c62d80970f7e 0xee3be80730fa6) (w 0x1be62d8c7b1995 0x1df421e810f0076 0x28da01dc04b00de 0x1be1c688251262)) (q (w 0x1d1c02581c3021e 0x213c413403b8076 0xee01d880107f2 0x7a201cc0390025) (w 0x1ce0ff81df08be 0xe34025813516a9 0x1df41578c650e8e 0x43c0e18829087a)))))) (q (q (q (q (q (w 0x11cc50a804b026a 0x1bc3a340998076 0xdc445a82d71612 0x6d40e1810f0d22) (w 0x20043b087bf0096 0x11cc01d8a15012e 0x20740bf882480df 0x285406d8265048e)) (q (w 0x1efc02584731002 0x1fcc01d8761012e 0x1efa037c09900de 0x1bc41380970306) (w 0x18ea04cc03b0ec2 0xa3c4148a370ad6 0x25c3df825f0096 0x1d840378827080e))) (q (q (w 0x2643e9877d0076 0x26406d88008133 0xec3b080970f7e 0x12c21e810e8133) (w 0x2640378827080e 0x79201dc03b0ec2 0x3c2007c00f0022 0x6b43de40118426)) (q (w 0x1984015404b8f6a 0x1a441da82f705ce 0xae0da810f0386 0x51c06d88c713a5) (w 0x7dc108404b8096 0x8c4117406f812e 0x26ec24a86b7039e 0x1f6204cc18f0de2)))) (q (q (q (w 0x207a052c313026a 0x150a082c7f1048e 0xc1c134414b8426 0x7420b0c18f0de2) (w 0xee418e81db099a 0x2a6c1bd84ab0786 0x4f416e847f13a6 0x1af40da86910d0a)) (q (w 0x2d20bfc493028e 0xab205ac16902ce 0x290409b41698626 0x3de26580f68307) (w 0x2084413837b04e9 0x1fda0d9c7f71056 0x4a0e7c3b30522 0x194455141d183d2))) (q (q (w 0x40610d810083b7 0x77e3eb82910f99 0x73e14881cf1055 0x7a624e849f1089) (w 0x8b20fbc2790191 0xac409a846b0806 0x1f643e4856b0876 0x1c4c35387cf0fae)) (q (w 0x101411642018382 0x10ec15881350806 0x1d7a108c1c10e26 0x86e405877b0146) (w 0x1f22114c2b10fb1 0x6ec006422d8c0e 0x1dca006c4ed1336 0x4a0ddc7f30476))))) (q (q (q (q (w 0x1384086422f8172 0x1ed41b88b4306fa 0x9b410c410d812e 0x6160c287f68433) (w 0x9361cd80a3014d 0x238448c88990375 0x299c03985ea8377 0x1ce2c280970932)) (q (w 0x1d5a127c313020d 0x1324275425985c2 0x122c50883ae84bb 0xee01d880c84bf) (w 0x7de0bd81f70505 0x90207bc0f70099 0xada120c20d0532 0xb8c07c41498292))) (q (q (w 0x133c10a820b0292 0x5ec1d580c9058a 0x1ec43e887890f9e 0x51c35e88930fa6) (w 0x3de07b87d88293 0x1fdc17a81850199 0x1f22066c7f50fe2 0xbac0c2c7d10da2)) (q (w 0x1d5c0c487d684cb 0xbc39c418982f6 0x1f5a017c7d10f92 0x1f443ea8757047a) (w 0x6ee0dd87f8847b 0x76c5e1836510bd 0x9a61cd88850916 0x2b606f80ad1375)))) (q (q (q (w 0x227a13ac4a30b46 0x1f40fc427980fa 0x7e60d0829680fb 0x9d613a80dd0b45) (w 0x5ec05f82551471 0x293406887d1051f 0x168a03ec07d0026 0x291a127cb4d049e)) (q (w 0x93c3ec82290606 0x6d435087cd00fa 0x1ec41981bf0c9e 0x20cc08b8a4d01a2) (w 0x1f32127ca4d01a2 0x9e40094299814a 0x292460682d884f3 0x1f4403b80091142))) (q (q (w 0x28e412a80bf02f6 0x9e40df864f0f9a 0x1c7405d80d100f6 0x20cc13c83c7149a) (w 0x168a127c24f0076 0x9e60da888f0522 0x22c48682f912f9 0x38414580708537)) (q (w 0x26c15f40718f9a 0x73408a829502ae 0x262204dc213078e 0x265407940418082) (w 0x1f542e7838d033e 0x125c3e8800d0d5e 0x3ce39c85b30026 0x2d342d183130055))))))) (q (q (q (q (q (q (w 0x18fc3e780f30946 0x3ce0e086e1037e 0x34403181f701e9 0x176c0ab8159055e) (w 0x10b42b48115086a 0xc641df822b10ca 0x1a8424b85a30e52 0x1bcc0df864f036a)) (q (w 0x3d62d98013028e 0x3d40cfcb4d1959 0x3ce02b835101e6 0x344145806102b5) (w 0x125c40582c7001a 0x1863e682130026 0x15c04b80f3033e 0x3d62b5821081e7))) (q (q (w 0xc642d183bf0249 0xc6409241cd8e52 0x2cfc2d18a6b077e 0x3d43eb81cd0bd2) (w 0xe340cc87d507de 0x1ce411487d906e2 0x13bc0da888f0f9e 0x302441141cd892e)) (q (w 0x7de0bd857f0c22 0x34415f819102ad 0x84c5c080c904aa 0x6a4176877a8193) (w 0x3240bd882303ee 0x223c3508097039a 0x6fc306864f036a 0x64600981c10e26)))) (q (q (q (w 0x1f5453384ff1539 0xa641b8838d15ca 0x73604b87390452 0x272c0fbcc7b0011) (w 0x168c0a8802a8423 0x128c1a8843b1036 0x168c1f8809882a3 0x80c13c82ff1032)) (q (w 0x2662518151021e 0x162427f8cb903f5 0x1614270809f0656 0x9b403285a2813f) (w 0x264572809f114a 0x3240b8816702f2 0x6d44478191039a 0x15c00981bf0c9e))) (q (q (w 0x26612780f309de 0x50c4dd82311511 0x5ec0bc85a3013f 0x1f343c688130192) (w 0x193c27780f30132 0x93c0a386f3037e 0x52204cc0570026 0x10dc0ad867501a2)) (q (w 0x19e41a08063001e 0x24c435787d504b6 0x1f444c484a905f6 0xd4404b86db0756) (w 0x18fc0da888f0382 0x1ce43e781470d7a 0x193c30680130136 0xac2d140f3837e))))) (q (q (q (q (w 0x128c3e687cf06a2 0xc4c4278cc482a3 0x26c3e680f302a2 0x183402b80130076) (w 0x2912079c1bf0c9e 0xa620a8c3ab0992 0xe343ea815114ce 0x1ce4079822906e2)) (q (w 0xec24c809b0f9a 0x25c02b80130132 0x1af40df860d0c9e 0xa6a04cc24f028e) (w 0xa6443802900a6 0x1c600980710075 0x7bc0ac818b0581 0x18fc15c822300c6))) (q (q (w 0x22079c1a3037e 0x20a0a8c90d036e 0x2a404480530976 0x56a029c5b3110e) (w 0x22c0a881ff187a 0x7fc5424083812e 0x252427840898116 0x35c3b68a5118f6)) (q (w 0x1ec439480090632 0x2a604b81970b66 0x35e040899302b1 0x1d5406883fb13a5) (w 0x2a44e5898d0b46 0x25c0cb849701ae 0x1c72054c0970f72 0xb541b88a4d059e)))) (q (q (q (w 0x2a43e2843b0562 0x223c35086910f72 0xa02054c097036a 0x183410682c90856) (w 0x8c416940d7837e 0xc9c06b816f03d6 0x1e1c3dd873f09fa 0x5f40ba818f0d9e)) (q (w 0x4c57d80f30f7a 0x2a406bc03b0052 0x1db2054c0970f62 0xfec60287550432) (w 0x6d401586a111ba 0x128c04b87b90f76 0x1ec41a885a3077e 0x2a605480970057))) (q (q (w 0x1f140d482ed0ed9 0x1c4c00686a10c1a 0x70424b81b5037e 0x2a4006c0970f62) (w 0x26404b87b101ae 0x25c04c802a8153 0x5ec064402b8152 0x2a64c882da8133)) (q (w 0x8a206bc07915fd 0x11d44604175845a 0x5f60da86a1022a 0x55c06880110309) (w 0x144c65683bf02fa 0x6d434884970646 0x16cc05485b30b46 0x326c5fe4011892e)))))) (q (q (q (q (q (w 0x5c406b87b70406 0x5d40df864f0192 0x208a0c5c02b0022 0x5ec4c1861111a6) (w 0x193c0da888f0192 0x64604b8175037e 0x440c8818b0025 0xbfc4ee40118056)) (q (w 0x56c01e80630236 0x34406f80db01ba 0x1b4416e81ad07a6 0x1fb42d183bf0456) (w 0x20243e6878d1016 0x1a4435086f30022 0xac0da81470d0a 0x37c06e83008023))) (q (q (w 0x6141bc8135024a 0x1a443e482290fb2 0x1bcc1df816b036a 0xdf4158403d828e) (w 0x260c3bd88230b86 0xf40648c0502f6 0x1bcc009849b077e 0x51c03786a10c9e)) (q (w 0x168c04b81b5037e 0x4da01ec49716ae 0xefc16e8143160e 0x1f3440587ed1026) (w 0x445ab85a3007a 0x402008c4970056 0x77c189846b0ad6 0x1f3c3e487d90fae)))) (q (q (q (w 0x1c0c0da888f0b46 0xc5c160403d8382 0x40600981ff16c6 0x46e05483230a25) (w 0xfe40cc82471059 0x4ce0e783470266 0x29409981c70d4d 0xac008819f0b46)) (q (w 0x344642815a814b 0xefc4dd80f10922 0x193c37980c902e2 0x5d40df81470426) (w 0x67c05285a30b0a 0x168a052c02b0022 0x4ce109856b0016 0x304016825d1079))) (q (q (w 0xb043db87410516 0x326c1558b6f0026 0x20442c280c902e2 0x183438087770266) (w 0x6d40df86850c9e 0x203c3f688130426 0xac0cf80a50f9a 0x17a408d402d8022)) (q (w 0x78c55584c6814b 0x1244060c0a5190a 0x3240b885a31376 0x51c100864f0de6) (w 0x24c429c84ef037e 0x46e008802d0056 0x20420bac4e1199d 0x46c3e688130266))))) (q (q (q (q (w 0x44016893102ea 0xb646c80128023 0xfe42a1817f0209 0x5a424d81b30426) (w 0xec04b85a302c2 0x4401581470de6 0x46e04d8012820b 0x51c379814b0f91)) (q (w 0xc9400781828297 0xecc1fb82710672 0x8b416e8a9b08c6 0x1f3c3e887d5055a) (w 0x4f40da888f0d0a 0x672007c1470d7a 0x5640f7806313ba 0x45c12a81150586))) (q (q (w 0xf441fb827112fe 0x91c1bd81e90766 0x193c0da888f0d0a 0x5fe0e086e1037e) (w 0x52c09e800f02c2 0x25c082858d0b46 0xac0a386bd0076 0x104627400f8022)) (q (w 0x4c5d781a3184a 0x203c05c880b0cc6 0x25c40487cd0f1a 0x1b3c0a386bd0076) (w 0x3e008800f031e 0x70c153817f0895 0x59c06b87b702da 0x26c064801302e2)))) (q (q (q (w 0x5a40df860d0c9e 0x4401585a30076 0x2d1c0f7814e8083 0x8b41f7810b0832) (w 0x70437087d5055a 0xe8c07f41058b0a 0x18c4be40ff8fea 0xb5c3db80ff06ba)) (q (w 0x12fc26380d70992 0x26c064801302e2 0x6d434284990076 0x1b840df860d0c9e) (w 0x10408285850382 0x3e00780110056 0x3c3e680b90235 0xec0df864f0c1a))) (q (q (w 0x25c0d5400f8022 0x4c020c1ff181e 0x10ec1ab827e8173 0x1b6c3ec89890452) (w 0x1f3c3c487c90fa2 0x10400989310d7a 0x104009809b028e 0x6fc327860d01c2)) (q (w 0x24c401e40d78076 0x5d407084a30a72 0x7fc608403d81ae 0x26c064801302e2) (w 0x193c306803d01af 0x44015803b037e 0x7bc074400f801e 0xf60bd80f28023)))))))) (q (q (q (q (q (q (q (w 0x25c3e4898301e5 0x3fe0dd87c881d3 0x4160a68b6f0ef5 0x2d0c2d984750405) (w 0x25c007802b0f72 0x46e15887c48217 0x25c3dc8b430216 0x32085c02b001e)) (q (w 0x3d415887c3021a 0x25c29c84ef0f76 0x24c43e280970f72 0x25c007802b0216) (w 0x45443285a2801b 0xc84386806302b2 0x1ed40da86850d42 0x25c3dc8b430076))) (q (q (w 0xac007800d1262 0x1ee45a182b081eb 0x3d43e2802b012e 0xaea085c097001e) (w 0x9040f58217174a 0x1cfc00981a701e6 0x1eec0ba80410f7a 0x1b3c0a386f3012e)) (q (w 0x236c09a410d831e 0x1f140858097021a 0x1ed43dc87b101ea 0xac007800d0076) (w 0x5ec00c400d812e 0x1cc43bd806b03ea 0x1b2007c7730efe 0xae0da888f128e)))) (q (q (q (w 0x1d9a035c1a90e9d 0x8ec398406d824e 0x109401740f58e9a 0x162c0cb410b8faa) (w 0x5444458886821b 0x26c5cb80c8824f 0x4d60df860d0c9e 0x4d411e83ef1155)) (q (w 0x25c0148013115e 0xbe09a802e827b 0x236400981350215 0xeaa085c13d0b46) (w 0x1f543e887d70996 0x51c35e8097026a 0x3540ca877c829b 0x40c24488ad086a))) (q (q (w 0x3341df85d707de 0x6d4348810b0b46 0x4f404b81c10e06 0x42e081823c819b) (w 0x34066ccad0199 0x34e06981d4827b 0x53e20b80370911 0x16cc12f852b00bd)) (q (w 0x1754613405f93ce 0x65c0db850b0a26 0x7520b4c5b3012e 0x5fe2ec816d822a) (w 0x125c02f843502d2 0x53c58283910b46 0x36c0c2405f83ae 0x18c0f641698eae))))) (q (q (q (q (w 0x9ec2a181711092 0x4c0b482130192 0xdc42d18161005e 0x75c1c88b05029e) (w 0x6d43488685012e 0x1bcc0df860d0c9e 0x4f4017c05f028e 0x132c4d0405f801a)) (q (w 0x1f543e887d70f92 0xa5456d8850827b 0x1f5c357830f0996 0x5ec06487d50fb2) (w 0x324085801705ca 0x1b840df864f02f6 0x208a085c1c10e06 0x60e3e88821065e))) (q (q (w 0x1bcc00985a30216 0x34085c06f028e 0x26409e418580be 0x168c0c1806f0026) (w 0x1bcc35e81bf0c9e 0x17c0c28099828e 0xa40a68012827b 0xdfc0f84185812e)) (q (w 0x6460fe80128317 0x1f4c413832f1051 0x17344dd87d6832b 0x5840ca814b0926) (w 0x1ce20a5c5a3012e 0x5863ec87c90316 0x1fe4601837f044d 0x31ac3bf418b8e9a)))) (q (q (q (w 0x1f5441680090476 0x1af40a5419d800e 0x52e0c281470de6 0x1dec0cfcc9b0025) (w 0x2074411823b05d2 0x69e3e8881f0fe2 0x18340da86a10296 0x1b3c0e08713037e)) (q (w 0x12320a5c185031e 0x52a0c2ca05075e 0x3ba09ec05f027a 0x564506815b1116) (w 0x324357824500c6 0x53c04b803f02f6 0x6ae0df864f178a 0x1f4441181a90ef5))) (q (q (w 0x1a8430687130356 0x4c0da81bf0382 0x49e04b803f024e 0x1f2439c86af00a9) (w 0xda403c870e80ab 0x1464f980508357 0x122c1a783450a1d 0x5c40f680510c86)) (q (w 0x168c0b480c904f6 0x25c0db81ab029e 0x183432781b50d22 0x14624b8127037e) (w 0x1a4442781690b45 0x5ec0648169836a 0x6fc32780510026 0x4540a141b7824e)))))) (q (q (q (q (q (w 0x53c2d185d90377 0x1440d4877b06d2 0x6fc30681b50d42 0x1f4409381c10e26) (w 0x92a028c1b71046 0xb5c0318a3d0212 0x1f643e986db04a2 0x324162825b0faa)) (q (w 0x1b840df864f0c7e 0x63c36781c10e26 0x42604b80290026 0x2074411823b0ef5) (w 0x4c084817b0fa2 0x25c01f802905ca 0x6fc30681b50d42 0x42602881c10e26))) (q (q (w 0x2eb41e0412782d2 0x4a0b4c0970356 0x213c0938169026a 0xdfc1ac412780a2) (w 0x1ce419085c5094a 0x1f643e487d302c2 0x1c043be41618faa 0x4c64d82091052)) (q (w 0x183409a82130b46 0x5840a386f3037e 0x63c3678109024e 0x49e02881b50d0a) (w 0xb2a0b0c18b1059 0x69a0b4c1591116 0x6d43508109024e 0x70438981bf0c1a)))) (q (q (q (w 0x426028818f0d9e 0x17e006805f027a 0x2ca455e83a113b1 0x1d82093c525046e) (w 0x17a09ec82701d6 0x3240c4418b9262 0x1ce20d3c01302f6 0xdc406487c910ee)) (q (w 0x69c20f856f0492 0x6fc342864f0b46 0x5ec07180cb036a 0x168a0d3c0410026) (w 0x69c0a386f30306 0x62e0c5805f001a 0x1f4c2378a990511 0xc6c1db820e8353))) (q (q (w 0x1df40e986eb04ce 0x13440d480f31052 0x2e3c0bd85a31342 0x10d402080ff0026) (w 0x63c29c841f0146 0x6fc30681b50d42 0x51c35e81c10e26 0x3cc09e41ab84d2)) (q (w 0x6fc327817b0312 0x4f60d585a30172 0x5fc1cd832b0c85 0x32c21a80370b46) (w 0x1f4201bc041180e 0x168c07f81350352 0x1040c786a10026 0x301c1348435036a))))) (q (q (q (q (w 0xde4988037059a 0x106006805f0316 0x274a02fc2590fad 0x17c109804304ea) (w 0x18fc30686f3016a 0x6d40df81470d22 0x18c009857b052a 0x1c940b483ef00a6)) (q (w 0x25c45788ab032e 0xa4a021c5a309de 0xc3c17380ed09b2 0x5c33581a5044a) (w 0x12543ab86b70c56 0x15ac06182fd018a 0x1e243ea87d90fae 0x1c0c0da869106a2))) (q (q (w 0x35411240538382 0x3b62868017086a 0x15ec14a823104ad 0x5e424a86b701da) (w 0x14c06489bb02ce 0x51c32786f30936 0x15c00985a3037e 0x14e27784a30086)) (q (w 0x3fe2d1810300bd 0xa7c08f81230e9d 0x63c07f821301a6 0x8cc4e941038b46) (w 0x125435b81a5025a 0x15ac06180c50016 0x1a443ea87d90fae 0x144c64240c3836a)))) (q (q (q (w 0x24073832302b6 0x2a42f481e2818b 0x3240b880c50006 0x26ec24881bf0c9e) (w 0x2a60a386f30b46 0x32424881710181 0x168c24d80c31376 0x6fc0a3864f0de6)) (q (w 0x32b402984ef0946 0x30e0e5818c8183 0x4a046c1cb0119 0x7fc00940c583ce) (w 0x4d60f68012823f 0x4a03cc0790025 0x25f4009408b8116 0x6264f6801282ff))) (q (q (w 0x1b120c5c1cb1661 0x72c58d418d8396 0x6ae5f58012834b 0x4a0dbc1cb14cd) (w 0x31fc00941c398ca 0x7364438012838f 0x4a0e7c1cb123d 0x72c2a641d398d6)) (q (w 0x79e0e585d883bf 0x4a042c0850025 0x24b4009407f80fe 0x1be037801283d3) (w 0x4a030c1cb00c1 0x72c03840898112 0x72e14d801280e3 0x4a0a8c1510025))))))) (q (q (q (q (q (q (w 0x20c00940298052 0x15e02b80128107 0x62009c19d0025 0x12da0cec0930122) (w 0x4d41b78509012e 0x5440ad8025004e 0x1ce2012c0970116 0x1b84327899900fa)) (q (w 0x1f443e681c1037e 0x17663d805c826b 0x943eb81350fa9 0x2060408272826b) (w 0x60a086c0970219 0x4340a8c0c902f6 0x6fc0a3864f0de6 0x4d40068025009a))) (q (q (w 0x1f5c07b87d4804b 0x3de3e787890f9a 0x6fc02a864f0191 0x193c0a8405582f6) (w 0x4d60a386f3037e 0x13408680f700de 0xdec1464183801a 0x207c41187f103d7)) (q (w 0x4340c1880b1042 0x96012800d009a 0xe7c1028bcd0c65 0x1d2c075872e8307) (w 0x51464880fd033a 0x362075c17b009a 0x272c064800918f6 0x5ec0c1808101d6)))) (q (q (q (w 0x193c31f81c10d4e 0x4340128083037e 0x5443e640eb801a 0x51c32786f301d6) (w 0x94041804d037e 0x1dea041c10d001a 0x9f40b189cb03ee 0x60c041880b0e8a)) (q (w 0x20e012800d0102 0x3ae01282051801 0x1fe407ec19d0519 0x54602687f70e7a) (w 0x5ec0a8813516fd 0x6d434281bf0c7e 0x4d43e64151809a 0x13407580b902a2))) (q (q (w 0x20c0868025001a 0x8fc1b88b1881d7 0x8141618255051a 0xdf4146413587f2) (w 0x208c3f881350e8a 0x20c075880b1042 0x340268025021a 0x1f408a80d2804b)) (q (w 0x193c0c785b30e3a 0x1f6006804d037e 0x55c23b80d1020d 0xefc18c817d085a) (w 0x1f4037872900c2 0x65c4d6818f1232 0x94006804d012e 0x294400740618b66))))) (q (q (q (q (w 0x1f4413e8c0504da 0x10a40ef8055077e 0x63c31f8919005a 0x25c4988061037e) (w 0x96012800d009a 0xa1a02ac3bf01e1 0xafc14a8911022a 0x1860df860d04da)) (q (w 0x2ec03ecb6f0261 0x20e040871d149a 0x204059821101b1 0x50a040c00d0106) (w 0x125441186b70462 0x3244dd817b02f2 0x20c04087cc8107 0x193c37983bf02d6))) (q (q (w 0x3402681bf028e 0x206037802509de 0x34421d816d02ad 0x5ac04182650fb2) (w 0x1bcc0df864f077e 0x2ebc06440d3828e 0x6fc32780970f9a 0x1bc04080d300de)) (q (w 0x3402684ef004a 0x64403c81d0804b 0xa32037c1c3037a 0x6cc03781610f6e) (w 0x25c014822f0076 0x9401680b9009a 0x2eb403e4081801a 0x71c03c815b0176)))) (q (q (q (w 0x4a01cc0970072 0x10640d581ef13aa 0x1e60cf8b5c8027 0xe40b087b70026) (w 0x8bc01d80b90102 0x18340e087130dc2 0xa40c78919037e 0x340268025012e)) (q (w 0x26c3e84029805a 0x6fc306864f04a6 0xa4012814c8073 0x3da040c93100fb) (w 0xec014800d007a 0xf439c40bb804a 0x34e0da868508d2 0x192426987350611))) (q (q (w 0x94526807d073e 0x20840f5882280fb 0x13405d881f1016 0x6a205dc081001a) (w 0x246401e87d90876 0xc2c41140eb831e 0x18cc14a80eb1042 0x1f407480bb01c2)) (q (w 0x134012803b0052 0x1ce203ec081001a 0xf43eb87d901fa 0x1340df863f02f6) (w 0x24c0488c0a8177 0x20844118745051a 0x1f403880bb0fa2 0x25c0df863f0102)))))) (q (q (q (q (q (w 0xec014800d009a 0x18c12d407d804a 0x524068815b149a 0x1f443ea87c902f6) (w 0x25c498809b0072 0x6fc306864f0c7e 0x6fc327828e8073 0x41441140818052)) (q (w 0x29343e440918fa2 0x2043e680d101d6 0x6fc3068091007a 0x9401d80290072) (w 0x106201cc00d009a 0x1f4413e81a30022 0x13404b80e901a6 0x2cc04e80d88023))) (q (q (w 0x272c02e877a8103 0xf42bf827d02c6 0x1c4008808101e6 0x1f40df863f0072) (w 0xec014800d012e 0x74c0044011804a 0x2cc06c81ab18f6 0x7dc11240258f9a)) (q (w 0xa60c481ab0202 0xa40a2826f0eb1 0xb4250816502c6 0x1bcc3068213012e) (w 0x3240b88057028e 0x9402681bf0c9e 0x204a014c00d00de 0xb443487770282)))) (q (q (q (w 0x1d740d5800918f6 0x62401488110246 0x193c48c80c902e2 0x84c02681bf031e) (w 0xa6006806f004a 0x5c40c4806100f1 0x1bc0df864f0192 0xe40cf808e8073)) (q (w 0x1bc0128029169a 0x892014c011001a 0x5c40b18101033e 0x193c10980c90942) (w 0x51c37981bf0c1a 0x1bc012802d009a 0xe60068029045e 0x29245d683710025))) (q (q (w 0x7340e5815b00fe 0x1e0a01ec0970116 0x2d7407a801302c6 0xb401e8653033e) (w 0x183448c803902ea 0x6fc0c786e10e26 0x8bc03780250382 0x4400680290076)) (q (w 0x274c119800a8027 0x1f5c3ec856b025a 0x2e0a388c70626 0x55c0e4811503f1) (w 0x45a012c0d101ba 0x125435b80250462 0x3244dd816702f2 0x193c3798cad0016))))) (q (q (q (q (w 0x128c02681bf028e 0x44277800d0026 0x98c42787568017 0x51c46387cd077e) (w 0xa6005800d009a 0x1b406881bb02ad 0x229412a826d12fe 0x6fc3278147118e)) (q (w 0xb404f8812805b 0xa4064816702f2 0x6fc0a3864f0de6 0x13bc00984a3009a) (w 0x440058b4d001a 0x22844c687c88017 0x7544328c0d0642 0x41c0688157022a))) (q (q (w 0x26c1898029809a 0x63c327860d1232 0x4c005803b037e 0x1cb40ac402d801a) (w 0x9b4018403982ae 0xec528809b0052 0x24640df860d0c9e 0x4c005802d031e)) (q (w 0x16142b64029801a 0x2c01680110063 0x1dc30140298052 0x1ec38e8a4d04da) (w 0x25c3e680811472 0x44006800b005a 0x1834327803b0136 0xf6009800b037e)))) (q (q (q (w 0x28e409c826d1989 0x1f543e480d9181a 0xb400881750f9a 0x26c01e8029001a) (w 0xec0df864f0c1a 0x32005c0130016 0x2e04b800b0066 0x10a006c2e10001)) (q (w 0x762008c00b0722 0x1540bc81730416 0x36c08c811d017e 0x22943ab814104aa) (w 0x161401f814f0ede 0x1f3c3ec80c10002 0x6d435080970f12 0x15c5e281bf0c9e))) (q (q (w 0x4e00580410022 0x25fc06d806b0ecd 0xfc0a788a504aa 0x1c4c04b80c10002) (w 0x193c0da86a10382 0x445e281bf0c1a 0x4e009800b0082 0x1f5c4e982350259)) (q (w 0xa60da86910fb2 0x940e483c307d1 0x26ec0d084950d6e 0x6403381790052) (w 0x278c014c063016a 0x122c00083ef03de 0x5d44428bcf0112 0x1bcc00880130736))))))))) (q (q (q (q (q (q (q (w 0x6fc0a386910c7e 0x2c04b84ef036a 0x131a008c0410946 0x5c416b8aa70bd2) (w 0x22a406483b507ae 0x405380ff118a 0x22bc1c888ab07de 0x6d43488499012e)) (q (w 0x10400881bf0c9e 0x94409d40138016 0x1f5c1df80170ad6 0x17ac2c2800101fe) (w 0x10404b85b9031e 0x1f4c00987d90016 0x7cc0f4402d8022 0x90c2bb824902de))) (q (q (w 0xec412582bd06e2 0x2c00b876f04a2 0x5e28b87cf0f12 0x65404d808b02fd) (w 0x1614064800102e2 0x17ac327860d0de6 0x25c2dc81bf028e 0x4600980410022)) (q (w 0x22c0e58bdd02d1 0xfac11a80188027 0x132416b8063047e 0x2f0c5c783ef03de) (w 0x662458a4503b6 0x32b2008c0110059 0x42a016c00b0722 0xce005802d01c6)))) (q (q (q (w 0x2c019803700a1 0x7bc0144033805a 0x2f3c2458bc307de 0x14c1cd8089110a) (w 0x18fc0da869109de 0xb40a386f3037e 0xcc2518011009a 0xacc3ab40298016)) (q (w 0x125401286b6805b 0x3244dd897f02f2 0xefc12a816b005a 0xfc0a78057114a) (w 0x13bc01984a30052 0x1bcc0df864f178a 0x44026800b028e 0x209c1708760804b))) (q (q (w 0x4c1f7805f0136 0x193c1c888af1156 0x2c01281bf0c1a 0x52a014c011009a) (w 0xce00582690212 0x1f5c3ea801701fd 0x1b843ec87390fa6 0xa45e281c10e26)) (q (w 0x4a00bc00b004a 0x193c0ca809b01da 0x51c37981bf0c1a 0x44026800b004a) (w 0x6200bc0170052 0x2244428bcf049a 0x6d434880170736 0x2c0df860d0c7e))))) (q (q (q (q (w 0x440128029009a 0x660af8760802f 0x21d40fa830d0ec5 0xb4031801901ea) (w 0x5d40a781690026 0xcc5e28017007e 0x1a840e087130052 0x6fc306863f036a)) (q (w 0x46008800b004a 0x20a009ccad0132 0x6fc0a3864f0de6 0x2e40d387d10f1e) (w 0x1040268013024e 0x87a009c00b09de 0x5e3ec87d7084e 0x5c450680a51909))) (q (q (w 0x5c06489c50152 0x25c20f84350002 0x1bcc0df864f0022 0x2c0608931028e) (w 0x6607f80178026 0x45a012c11f0189 0x4540528c8515e6 0x9400081e7138a)) (q (w 0x6419180c902e2 0x51c32786f3002e 0x4c06080cb037e 0x4e0058011012e) (w 0x2c01b802f00a1 0x6613685ae802f 0x8542448af51139 0x15400e82df07ea)))) (q (q (q (w 0xefc06d813707d2 0x1f3c3e487570002 0x2c00880970f12 0x760da86a10d22) (w 0x161404289c503c5 0x3212012c0970002 0x16141b48169138a 0x2c00b8ae50032)) (q (w 0x2b2014c0970002 0x25fc14b80dd0342 0x22940f38255022a 0x59c00080250052) (w 0x7419180c902e2 0x51c32786f30032 0x128c2c28ae5037e 0x2c04b8013002e))) (q (q (w 0x2a009c4ef0022 0x8e200bc931019a 0x208c11d821b0802 0x4f43e88821103a) (w 0x70438984730296 0x6fc30681b50d42 0x104026800b0026 0x21940004017802e)) (q (w 0x16740318159022a 0x1a14037873906fe 0xc8404b81b50d42 0x443e480130fa6) (w 0x961bf853a8033 0x9439c842501fd 0x2c0da86850032 0x443e480130fa6)))))) (q (q (q (q (q (w 0x21fc08140198faa 0x2e1422782f1060a 0x21458b8a170bd2 0x126400580170022) (w 0x13245c240258026 0xcec0fa821d05ae 0x343b040298e8e 0xa445e842507de)) (q (w 0x26c3f98827104a 0xc8c0b8802500d2 0x70437080110192 0x183432781b50d0a) (w 0x4c00b8097037e 0x3649880190016 0x64c0f08c370259 0x1f4c3eb87d50a2e))) (q (q (w 0x70438986e10fb2 0x660058013001a 0xbc451283050919 0x960428a170982) (w 0xa641381331051 0x3240b880250136 0x193c00884990646 0x5c00681bf0c1a)) (q (w 0x5e00c800b0026 0x16741af83770389 0x47408c815900c6 0xc8419881af022a) (w 0x25c051876f0002 0x1f3c3c481b50d0a 0x1ce407f800b0f92 0x443ec87d30196)))) (q (q (q (w 0x4c006800b002e 0x183432780d68033 0xa400c4025837e 0x640128013001a) (w 0x161400e400d802e 0x340eb802f029e 0x36c02a40178016 0x2140f140198ec2)) (q (w 0xc8c0b880190136 0x183400b82130192 0x12640df80010c9e 0x75c0178585029e) (w 0x2c04b80130022 0xc40844011801a 0x4c005800d0022 0x2c9c2cb8c068023))) (q (q (w 0x2c00880371262 0x354000400d801a 0x16424484350eda 0x343d88097006a) (w 0x137a005c00b012e 0x1b443af400d8d96 0x16dc00540118eb2 0x5e0d8800a8027)) (q (w 0x2a00cc12f0015 0xa8c005401d8252 0xa6150800a804b 0x2a016c2850015) (w 0x241c005402f91fe 0xce130800a8063 0x2a01ac9390015 0x2fe4005403786e6))))) (q (q (q (q (w 0xfe095800a807b 0x2a020cbfb0015 0x1c1c005404398ea 0x14e570800a80a3) (w 0x2a02bc1cf0015 0xb4400540598372 0x17e55d800a80bb 0x2a030c2a50015)) (q (w 0x238c005406782aa 0x2e09f800a80d3 0x2c2035cb430235 0x49419a83bf0776) (w 0x12a037c3190666 0x46008807187f6 0x1efc3e282a90f81 0xa401e40778f86))) (q (q (w 0xa418f82c0807b 0x20a46348ad480f3 0x3203dc30f1046 0x17a006c2450336) (w 0x3e203ec013070a 0x15ac0bb8563042a 0x1bcc0898283001a 0x5ec0f282fb028e)) (q (w 0x360c086bf15aa 0x5405f82551581 0x7940a38893001a 0x1d9a006c53902f6) (w 0x20da00ac82f120a 0x69453e80031752 0x55c00f808c80ff 0x30c0f1408182b2)))) (q (q (q (w 0x88402840838b0a 0x1d603a8158810b 0x1b40fd87eb0331 0x4447869100d6) (w 0x1b6129880c80d7 0x1e2044c01312a9 0xc04216408b836e 0xde40d683bf0876)) (q (w 0x1d643af876701be 0x440fd87510eaa 0x223c350869100e2 0x1b44054011836a) (w 0x22036c7ed0f72 0x514057405980b2 0x9c04440718002 0x140438521010a))) (q (q (w 0x55c0148066800b 0xf604b803c80cf 0x240ac804f00cd 0x1264041806c80cf) (w 0x18401780710002 0x42036c079012e 0x126c036806b0116 0x19c055802f00e2)) (q (w 0x40da81470de6 0x1e401a849900c2 0x1d40404011812e 0xe03c80110006) (w 0x4008c94703a9 0xc08a801d00c2 0x4843dc4003812e 0xae4a381b50056))))))) (q (q (q (q (q (q (w 0x25c000805d028a 0x23f403080130086 0x19ec194812480bb 0xe0c13583bf1182) (w 0x1a841018c6f07e2 0x51c379849b036a 0xcdc031809480d7 0x298c07d85fb00b6)) (q (w 0x10b402280bf0632 0x230406d83ff07ea 0x1ddc5d7875d077e 0x44424d806b0f72) (w 0x185c350864f0de6 0x6d40df81470056 0x251c277800106a2 0x1e402c88fd00ba))) (q (q (w 0xc38e809700c2 0x218a015c0130086 0xdbc18c81b50d42 0x21c2908027128e) (w 0xc00980430056 0x4e04b800100c2 0xc004c0690011 0x124c00680068057)) (q (w 0x4440a987550cf2 0x1840878c6f07f6 0x18fc05a81c10d4e 0x25c000803b037e) (w 0x5140c68064800f 0x161402a400d821e 0xad43ae814501b6 0x251c103800d0f72)))) (q (q (q (w 0x1c74030804300a2 0x1e40da86910932 0xc04b80010026 0x192006c02b11fa) (w 0x40878145036e 0x1d741df886e808b 0x2dc0ab40558f72 0x11e21a8bfd008e)) (q (w 0x69416b8055008a 0x1c74030800d0bd2 0x6d434884990006 0x25c000801300f2) (w 0x202a006c02b11fa 0x57403180070412 0x1444a382071716 0x1a438e80610086))) (q (q (w 0x126c01588fd0006 0x1e401d81470de6 0x3404b80010026 0xfdc037836a8077) (w 0xdc40318c6f07f6 0x7ec003810f0522 0x126c0e086a700c2 0x25c00081470de6)) (q (w 0x51406d81dc800f 0x1d7426483bf07de 0x2ebc3318187056a 0x40da86910f72) (w 0x10c02380068087 0x23f4006803b0bd2 0x1c7403080970056 0xc03480790026))))) (q (q (q (q (w 0xc04b8069000a 0x45400e80108007 0x1840008003000b 0x1040404003812e) (w 0x1e0ab8097175a 0x1e400380e500cd 0x1e0ab8159003e 0x360128c27007d)) (q (w 0x28404b8039018e 0x1c034871d1716 0xc0ab8159003e 0xc0268061000a) (w 0x234027803c8007 0xd8c2d4848c800b 0x25c0d2818b114a 0x278460d89ea800f))) (q (q (w 0x1e400382f3126e 0x17a400180611866 0x1c0398268800f 0x209a003c4990006) (w 0x5403d84470496 0x1b8438986bd00ee 0x7040a382950d22 0x15ec112807f036a)) (q (w 0xdc41cd8363065a 0x1442f48007014e 0x2eb40f380bd001a 0x104030800101de) (w 0x25c03c80350932 0x55c0ac801f01a2 0x2400240078006 0x7c003802f0082)))) (q (q (q (w 0x1603c815702b2 0x5043b340078062 0xfbc024804b001e 0x30cc04b81850002) (w 0x6fc31f81b50d42 0x309c02b80528013 0x2445280290a96 0x30cc08a8079030a)) (q (w 0x18404b8041003a 0x260198003000a 0x17a006c1410029 0x3e04b8029002e) (w 0x91426182770fe1 0x309c50b81ef0016 0x12401480330582 0x8c00d8021019e))) (q (q (w 0x316c0ad814f00c6 0x3c24c803101ce 0x1e404b800900c2 0x309a004c0050006) (w 0x26b403e400b805a 0x9c4aa400f806e 0x3c0038087131a 0x2c04b80090032)) (q (w 0xe6c42c400b800a 0x184619800b0012 0xe002801d0006 0x1a84068800d0001) (w 0x1c0da898d0d22 0x2c04b8003044a 0x1400e811500c2 0x272c01840018012)))))) (w 0x280090002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h57 h59 h61 h79 h80 h84 h86 h95 h96 h97 h107 h109 h111 h119 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521673 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4119 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u96 (R u86 Z1222 86) 96),Z2233,Z3327⟩,⟨(R u79 Z341 79),(R Z1473 u61 61),Z2460,Z3683⟩,⟨Z594,(R u34 Z1811 34),Z2734,Z3854⟩,⟨Z938,Z2025,(R (R (R Z3015 u90 90) u114 114) u121 121),Z3959⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1285 u81 81) u90 90) u121 121),(R Z2273 u107 107),Z3437⟩,⟨Z398,(R u96 (R u86 Z1528 86) 96),(R u34 (R u18 Z2561 18) 34),Z3739⟩,⟨(R u45 Z637 45),(R u45 Z1866 45),(R Z2778 u22 22),Z3880⟩,⟨Z1037,Z2051,Z3107,(R Z4023 u107 107)⟩⟩,⟨⟨(R u1 Z207 1),Z1370,(R u45 Z2336 45),Z3553⟩,⟨Z460,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R Z2643 u119 119),Z3791⟩,⟨Z704,(R u34 Z1922 34),(R Z2880 u55 55),Z3909⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u45 Z2077 45),Z3196,Z4046⟩⟩,⟨⟨(R u86 Z287 86),Z1410,(R Z2378 u109 109),Z3611⟩,⟨(R Z533 u15 15),Z1765,Z2678,Z3826⟩,⟨Z790,Z1988,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3935⟩,⟨Z1158,Z2166,(R u63 Z3235 63),Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4133,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1236,Z2247,Z3335⟩,⟨Z345,Z1492,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3716⟩,⟨Z607,(R u98 Z1828 98),Z2746,Z3861⟩,⟨Z962,Z2029,(R u127 Z3062 127),Z3985⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4161,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1299 18),(R u45 Z2289 45),Z3493⟩,⟨(R Z405 u80 80),Z1536,Z2604,Z3759⟩,⟨(R u79 Z647 79),Z1875,(R u86 Z2783 86),Z3884⟩,⟨(R Z1044 u22 22),Z2055,Z3117,Z4029⟩⟩,⟨⟨(R u65 Z221 65),Z1377,Z2341,Z3575⟩,⟨Z498,(R u34 (R u1 Z1668 1) 34),Z2647,Z3799⟩,⟨(R Z718 u80 80),(R u98 Z1942 98),(R Z2884 u55 55),Z3914⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2117,(R Z3200 u61 61),Z4053⟩⟩,⟨⟨Z306,(R u96 Z1427 96),(R u63 Z2388 63),Z3633⟩,⟨(R u79 Z544 79),Z1770,(R (R Z2696 u84 84) u114 114),Z3830⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2007 u119 119),Z2965,Z3941⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2193 u59 59),(R u127 Z3253 127),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4139,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1247,Z2265,Z3349⟩,⟨Z362,(R Z1497 u95 95),Z2488,Z3722⟩,⟨(R Z616 u80 80),(R u98 Z1839 98),(R Z2750 u119 119),Z3868⟩,⟨(R (R Z967 u81 81) u84 84),Z2040,(R Z3092 u59 59),Z4007⟩⟩,⟨⟨Z159,Z1342,(R (R u45 Z2300 45) u61 61),Z3505⟩,⟨(R u1 Z421 1),(R u86 Z1546 86),(R (R Z2620 u55 55) u59 59),Z3763⟩,⟨(R Z669 u109 109),(R (R Z1900 u97 97) u109 109),Z2793,Z3896⟩,⟨(R u86 Z1058 86),Z2061,(R Z3123 u128 128),Z4034⟩⟩,⟨⟨(R u65 Z233 65),(R Z1392 u95 95),Z2367,Z3585⟩,⟨Z512,(R u98 Z1736 98),Z2655,Z3806⟩,⟨(R Z723 u80 80),Z1958,Z2904,Z3920⟩,⟨Z1141,(R u34 Z2128 34),Z3213,Z4059⟩⟩,⟨⟨(R Z322 u15 15),Z1447,(R u63 Z2399 63),Z3641⟩,⟨Z565,(R (R Z1794 u97 97) u107 107),Z2706,Z3835⟩,⟨Z917,Z2011,(R u57 Z2971 57),Z3947⟩,⟨Z1188,Z2224,(R u63 Z3267 63),Z4108⟩⟩⟩,⟨⟨⟨⟨Z113,Z4149,Z113,Z113⟩,Z1256,Z2269,Z3399⟩,⟨Z378,Z1507,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3733⟩,⟨(R u45 Z625 45),Z1852,Z2756,Z3876⟩,⟨(R u18 Z981 18),Z2044,(R Z3096 u59 59),Z4017⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1363 u59 59),(R u45 Z2331 45),Z3539⟩,⟨(R u65 Z437 65),(R (R Z1574 u15 15) u32 32),Z2635,Z3774⟩,⟨Z687,(R u34 Z1910 34),Z2859,Z3902⟩,⟨Z1069,(R u57 Z2067 57),(R (R Z3175 u109 109) u121 121),Z4041⟩⟩,⟨⟨Z249,Z1398,Z2371,Z3594⟩,⟨Z521,Z1751,Z2666,Z3813⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R Z1979 u55 55),(R (R Z2910 u119 119) u128 128),Z3928⟩,⟨(R Z1153 u55 55),(R u98 Z2158 98),(R Z3225 u128 128),Z4064⟩⟩,⟨⟨(R u79 Z334 79),Z1464,Z2450,Z3651⟩,⟨Z573,(R u34 Z1801 34),(R (R Z2722 u55 55) u61 61),Z3841⟩,⟨Z934,Z2016,Z2991,Z3953⟩,⟨(R u86 Z1211 86),Z2229,Z3317,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4120 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 (R u86 Z1223 86) 96),Z2235,Z3328⟩,⟨Z342,Z1479,Z2461,Z3684⟩,⟨Z595,(R u34 Z1813 34),Z2743,Z3858⟩,⟨Z941,Z2026,(R (R (R Z3016 u90 90) u114 114) u121 121),Z3960⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4157,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1286 u81 81) u90 90) u121 121),(R Z2274 u107 107),Z3439⟩,⟨(R Z400 u80 80),(R u96 Z1529 96),Z2594,Z3741⟩,⟨(R u45 Z638 45),(R u45 Z1867 45),(R Z2779 u22 22),Z3881⟩,⟨Z1038,Z2052,Z3111,Z4025⟩⟩,⟨⟨(R u1 Z211 1),Z1371,(R u45 Z2337 45),Z3560⟩,⟨Z471,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2644,Z3792⟩,⟨Z706,(R u98 Z1932 98),(R Z2881 u55 55),Z3910⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u57 Z2080 57),Z3197,Z4048⟩⟩,⟨⟨Z300,Z1414,(R Z2379 u109 109),Z3613⟩,⟨(R Z534 u15 15),Z1766,Z2679,Z3827⟩,⟨Z792,Z1991,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3936⟩,⟨Z1161,Z2179,(R u63 Z3236 63),Z4093⟩⟩⟩,⟨⟨⟨⟨Z88,Z4135,Z88,Z88⟩,(R u57 Z1239 57),Z2249,Z3337⟩,⟨(R u79 Z346 79),(R Z1494 u95 95),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3718⟩,⟨(R Z612 u80 80),(R u98 Z1836 98),(R Z2747 u119 119),Z3862⟩,⟨Z963,Z2030,(R (R Z3068 u107 107) u121 121),(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z139,Z4163,Z139,Z139⟩,(R u18 Z1303 18),(R u45 Z2294 45),Z3495⟩,⟨Z406,(R u96 (R u86 Z1540 86) 96),(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨Z650,Z1881,Z2787,Z3885⟩,⟨(R u86 Z1051 86),Z2057,(R Z3118 u128 128),Z4030⟩⟩,⟨⟨(R u65 Z225 65),Z1387,Z2343,Z3577⟩,⟨(R (R Z506 u66 66) u90 90),(R u34 (R u1 Z1669 1) 34),Z2652,Z3800⟩,⟨(R Z719 u80 80),(R u98 Z1943 98),Z2897,Z3916⟩,⟨Z1129,(R u34 Z2119 34),(R Z3201 u61 61),(R Z4054 u107 107)⟩⟩,⟨⟨Z310,Z1430,(R u63 Z2390 63),Z3635⟩,⟨(R u79 Z550 79),Z1778,(R (R Z2697 u84 84) u114 114),Z3831⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2008 u111 111) u119 119),(R u57 Z2966 57),Z3943⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2195 u59 59),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),(R Z4103 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4140,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1248 57),Z2266,Z3390⟩,⟨Z373,(R Z1499 u95 95),(R u57 Z2499 57),Z3724⟩,⟨(R Z617 u80 80),(R u98 Z1840 98),(R Z2752 u119 119),Z3873⟩,⟨(R u18 Z971 18),Z2041,(R Z3093 u59 59),Z4009⟩⟩,⟨⟨Z172,Z1344,(R (R u45 Z2302 45) u61 61),Z3521⟩,⟨(R u1 Z423 1),(R u63 Z1566 63),Z2622,Z3764⟩,⟨Z671,(R (R Z1903 u97 97) u109 109),(R u86 Z2794 86),Z3898⟩,⟨Z1063,Z2062,(R u127 Z3152 127),Z4036⟩⟩,⟨⟨(R u65 Z237 65),(R Z1393 u95 95),Z2368,Z3589⟩,⟨Z515,(R u98 Z1739 98),Z2656,Z3808⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1959,(R (R Z2906 u119 119) u128 128),Z3922⟩,⟨Z1146,(R u34 Z2131 34),Z3222,Z4060⟩⟩,⟨⟨(R u79 Z328 79),Z1448,Z2435,Z3642⟩,⟨Z569,(R (R Z1796 u97 97) u107 107),Z2710,Z3837⟩,⟨Z922,Z2013,(R u57 Z2972 57),Z3949⟩,⟨Z1189,Z2226,(R u63 Z3269 63),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4151,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1273,(R Z2270 u107 107),Z3422⟩,⟨Z385,Z1510,(R u34 (R u18 Z2551 18) 34),Z3735⟩,⟨Z626,(R u45 Z1854 45),Z2761,Z3877⟩,⟨(R u18 Z983 18),Z2045,Z3100,Z4018⟩⟩,⟨⟨Z194,(R Z1364 u59 59),(R u45 Z2332 45),Z3540⟩,⟨(R u65 Z443 65),(R u96 Z1643 96),Z2640,Z3784⟩,⟨Z691,(R u34 Z1911 34),Z2871,Z3904⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u57 (R u45 Z2070 45) 57),Z3177,Z4042⟩⟩,⟨⟨Z262,Z1402,Z2374,Z3595⟩,⟨Z522,Z1754,Z2670,Z3816⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R Z1982 u55 55),(R Z2911 u128 128),(R Z3929 u107 107)⟩,⟨(R Z1154 u55 55),(R u98 Z2160 98),(R Z3226 u128 128),Z4079⟩⟩,⟨⟨(R u79 Z335 79),(R Z1469 u61 61),Z2456,Z3661⟩,⟨Z585,(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3847⟩,⟨Z935,Z2019,Z3003,Z3955⟩,⟨(R u86 Z1212 86),Z2230,Z3318,(R Z4115 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4122 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1228 96),Z2240,Z3331⟩,⟨(R u79 Z343 79),Z1481,Z2472,Z3686⟩,⟨Z599,(R u98 Z1826 98),Z2744,Z3859⟩,⟨Z960,Z2027,(R u127 Z3049 127),Z3981⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1293 18),(R u45 Z2277 45),Z3458⟩,⟨(R Z401 u80 80),(R u96 Z1530 96),Z2597,Z3756⟩,⟨(R u79 Z645 79),Z1868,Z2781,Z3882⟩,⟨Z1039,Z2053,Z3112,Z4026⟩⟩,⟨⟨(R u1 Z212 1),Z1375,(R u45 Z2338 45),Z3572⟩,⟨Z472,(R u34 (R u1 Z1663 1) 34),(R Z2645 u119 119),Z3794⟩,⟨Z707,(R u98 Z1936 98),(R Z2882 u55 55),Z3912⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u57 (R u45 Z2083 45) 57),(R Z3198 u61 61),Z4049⟩⟩,⟨⟨Z303,(R Z1420 u32 32),(R Z2380 u109 109),Z3620⟩,⟨(R u79 Z539 79),Z1768,Z2681,Z3828⟩,⟨Z795,Z1997,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3938⟩,⟨(R Z1176 u95 95),Z2185,(R u63 Z3246 63),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4136,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u57 Z1242 57),Z2261,Z3339⟩,⟨Z349,(R Z1495 u95 95),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3719⟩,⟨(R Z613 u80 80),(R u98 Z1837 98),(R Z2748 u119 119),Z3863⟩,⟨(R (R Z964 u81 81) u84 84),Z2031,Z3071,Z3999⟩⟩,⟨⟨⟨Z146,Z4164,Z146,Z146⟩,(R u18 Z1306 18),(R (R u45 Z2297 45) u61 61),Z3496⟩,⟨(R u1 Z417 1),(R u96 (R u86 Z1541 86) 96),(R (R Z2616 u55 55) u59 59),Z3761⟩,⟨(R u79 Z656 79),Z1882,(R u86 Z2788 86),Z3886⟩,⟨(R u86 Z1052 86),Z2059,(R Z3120 u128 128),Z4032⟩⟩,⟨⟨(R u65 Z231 65),(R Z1389 u95 95),Z2345,Z3578⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 (R Z1729 u2 2) 34),Z2653,Z3801⟩,⟨(R Z720 u80 80),(R u98 Z1944 98),Z2898,Z3917⟩,⟨Z1130,(R u34 Z2125 34),Z3209,Z4056⟩⟩,⟨⟨Z316,(R u96 Z1439 96),(R u63 (R u45 Z2394 45) 63),Z3637⟩,⟨(R u79 Z555 79),Z1779,(R (R Z2699 u84 84) u114 114),Z3832⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2009 u111 111) u119 119),(R u57 Z2968 57),Z3944⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2196 u59 59),(R u63 Z3265 63),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4143,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1251 57),Z2267,Z3392⟩,⟨Z375,Z1500,Z2511,Z3725⟩,⟨Z618,(R u98 Z1841 98),Z2753,Z3874⟩,⟨(R u18 Z972 18),Z2042,(R Z3094 u59 59),Z4013⟩⟩,⟨⟨Z185,Z1349,Z2329,Z3536⟩,⟨(R u1 Z424 1),(R u63 Z1568 63),Z2624,Z3765⟩,⟨Z674,Z1905,(R u86 Z2795 86),Z3900⟩,⟨Z1064,Z2063,(R u127 Z3154 127),Z4038⟩⟩,⟨⟨(R u65 Z238 65),Z1394,Z2369,Z3591⟩,⟨Z516,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2664,Z3809⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1962,(R (R Z2907 u119 119) u128 128),Z3923⟩,⟨Z1150,(R u98 Z2154 98),Z3223,Z4061⟩⟩,⟨⟨(R u79 Z331 79),Z1453,Z2446,Z3644⟩,⟨Z571,Z1799,Z2719,Z3839⟩,⟨Z924,Z2014,Z2977,(R Z3950 u107 107)⟩,⟨Z1192,Z2227,(R u63 Z3270 63),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4153,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1282 u81 81) u90 90),(R Z2271 u107 107),Z3427⟩,⟨Z386,Z1519,(R u34 (R u18 Z2557 18) 34),Z3737⟩,⟨(R u45 Z627 45),Z1855,Z2767,Z3878⟩,⟨(R u18 Z985 18),Z2046,Z3101,Z4020⟩⟩,⟨⟨(R u1 Z205 1),(R Z1366 u59 59),(R u45 Z2333 45),Z3542⟩,⟨(R u65 Z446 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2641 u119 119),Z3787⟩,⟨Z694,(R u34 Z1916 34),Z2872,Z3906⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u57 Z2074 57),Z3194,Z4044⟩⟩,⟨⟨Z275,Z1403,Z2375,Z3596⟩,⟨Z528,Z1763,Z2671,Z3817⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1983 u55 55),(R u57 Z2920 57),Z3931⟩,⟨(R Z1155 u55 55),(R u98 Z2161 98),(R Z3227 u128 128),(R Z4081 u107 107)⟩⟩,⟨⟨Z336,(R Z1470 u61 61),Z2458,Z3680⟩,⟨Z588,(R u34 Z1803 34),(R (R Z2726 u55 55) u61 61),Z3848⟩,⟨Z936,Z2020,(R (R Z3012 u114 114) u121 121),Z3956⟩,⟨(R u96 Z1216 96),Z2231,Z3323,(R Z4116 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z4123 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1235,Z2242,Z3333⟩,⟨(R u79 Z344 79),Z1482,(R (R Z2482 u111 111) u128 128),Z3688⟩,⟨Z601,(R u98 Z1827 98),Z2745,Z3860⟩,⟨Z961,Z2028,(R u127 Z3051 127),Z3983⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1297 18),(R u45 Z2281 45),Z3488⟩,⟨(R Z403 u80 80),(R u86 Z1535 86),Z2598,Z3758⟩,⟨(R u79 Z646 79),(R u45 Z1872 45),Z2782,Z3883⟩,⟨Z1043,Z2054,Z3113,Z4028⟩⟩,⟨⟨(R u1 Z213 1),Z1376,(R u45 Z2339 45),Z3574⟩,⟨Z486,(R u34 (R u1 Z1666 1) 34),(R Z2646 u119 119),Z3795⟩,⟨Z716,(R u98 Z1937 98),(R Z2883 u55 55),Z3913⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R (R (R Z2116 u97 97) u107 107) u109 109) u121 121),(R Z3199 u61 61),Z4051⟩⟩,⟨⟨Z304,(R u96 Z1426 96),(R u63 (R u45 Z2385 45) 63),Z3632⟩,⟨(R u79 Z543 79),Z1769,Z2690,Z3829⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2005 u111 111) u119 119),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3939⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2191 u59 59),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4137,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 Z1245 57),Z2262,Z3341⟩,⟨Z353,(R Z1496 u95 95),(R (R Z2487 u80 80) u128 128),Z3721⟩,⟨(R Z614 u80 80),(R u98 Z1838 98),(R Z2749 u119 119),Z3866⟩,⟨(R (R Z966 u81 81) u84 84),Z2039,Z3086,Z4005⟩⟩,⟨⟨⟨Z158,Z4167,Z158,Z158⟩,Z1341,(R (R u45 Z2299 45) u61 61),Z3498⟩,⟨(R u1 Z420 1),(R u96 Z1542 96),(R (R Z2619 u55 55) u59 59),Z3762⟩,⟨(R u79 Z658 79),Z1894,(R u86 Z2789 86),Z3895⟩,⟨(R u86 Z1053 86),Z2060,(R Z3122 u128 128),Z4033⟩⟩,⟨⟨(R u65 Z232 65),(R Z1390 u95 95),Z2348,Z3579⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1735 98),Z2654,Z3803⟩,⟨(R Z721 u80 80),(R u98 Z1948 98),Z2901,Z3918⟩,⟨Z1140,(R u34 Z2126 34),Z3211,Z4057⟩⟩,⟨⟨Z319,(R (R Z1444 u84 84) u90 90),(R u63 (R u45 Z2396 45) 63),Z3639⟩,⟨(R Z562 u107 107),Z1791,Z2700,Z3833⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R Z2010 u111 111) u119 119),(R u57 Z2969 57),Z3945⟩,⟨Z1182,Z2223,(R u63 Z3266 63),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4145,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1254 57),Z2268,Z3397⟩,⟨Z377,Z1506,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3726⟩,⟨Z624,Z1850,Z2755,Z3875⟩,⟨(R u18 Z974 18),Z2043,(R Z3095 u59 59),Z4015⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1355,(R u45 Z2330 45),Z3538⟩,⟨(R u65 Z434 65),(R u63 Z1571 63),Z2630,Z3773⟩,⟨Z679,(R u34 Z1906 34),(R u86 Z2799 86),Z3901⟩,⟨Z1065,(R u45 Z2065 45),(R u127 Z3165 127),(R Z4039 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),Z1397,Z2370,Z3593⟩,⟨Z520,Z1746,Z2665,Z3810⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1965,(R (R Z2909 u119 119) u128 128),Z3924⟩,⟨(R Z1151 u55 55),(R u98 Z2157 98),(R Z3224 u128 128),Z4063⟩⟩,⟨⟨Z333,Z1455,Z2448,Z3649⟩,⟨Z572,(R u34 Z1800 34),(R (R Z2721 u55 55) u61 61),Z3840⟩,⟨Z926,Z2015,Z2978,Z3952⟩,⟨(R u96 (R u86 Z1210 86) 96),Z2228,(R u63 Z3272 63),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4154,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1283 u81 81) u90 90) u121 121),(R Z2272 u107 107),Z3432⟩,⟨Z389,(R (R Z1526 u22 22) u32 32),(R u34 (R u18 Z2560 18) 34),Z3738⟩,⟨(R u45 Z628 45),(R u45 Z1860 45),(R Z2776 u22 22),Z3879⟩,⟨Z1023,Z2047,Z3105,Z4022⟩⟩,⟨⟨(R u1 Z206 1),(R Z1367 u59 59),(R u45 Z2335 45),Z3543⟩,⟨(R u65 Z449 65),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R Z2642 u119 119),Z3789⟩,⟨Z703,(R u34 Z1917 34),Z2874,(R Z3907 u107 107)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u57 (R u45 Z2076 45) 57),Z3195,Z4045⟩⟩,⟨⟨(R u86 Z276 86),Z1404,(R Z2377 u109 109),Z3602⟩,⟨Z532,Z1764,Z2673,Z3823⟩,⟨Z788,(R Z1984 u55 55),(R u57 Z2922 57),Z3934⟩,⟨Z1156,(R u98 Z2163 98),(R Z3229 u128 128),Z4085⟩⟩,⟨⟨(R u79 Z340 79),(R Z1471 u61 61),Z2459,Z3682⟩,⟨Z590,(R u34 Z1810 34),Z2731,Z3849⟩,⟨Z937,Z2021,(R (R (R Z3013 u90 90) u114 114) u121 121),Z3957⟩,⟨(R u96 Z1217 96),Z2232,Z3325,(R Z4118 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
