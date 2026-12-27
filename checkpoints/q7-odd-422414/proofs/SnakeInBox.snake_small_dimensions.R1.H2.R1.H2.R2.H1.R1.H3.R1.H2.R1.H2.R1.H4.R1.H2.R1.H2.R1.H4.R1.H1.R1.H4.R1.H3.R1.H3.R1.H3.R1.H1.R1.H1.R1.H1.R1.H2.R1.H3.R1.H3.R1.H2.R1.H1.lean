import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2521674 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131951596797976) (lf 90119) (lf 90119)) (lf 58827831861259) (lf 15906611405) (lf 13577380161132188991568)) (node (node (lf 43433863553039) (lf 12214640694) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849709) (lf 6241820755) (lf 1139544861982818492)) (node (node (lf 47830433718279) (lf 15705350250) (lf 47830433718279) (lf 47830433718279)) (lf 136901614280857) (lf 12765561280206010400794) (lf 3350935)) (node (lf 123155772539024) (lf 56630151028807) (lf 128108608413863) (lf 3309933))) (node (node (node (lf 4765048839) (lf 131951865233436) (lf 4765048839) (lf 4765048839)) (lf 8633913990596238000266) (lf 114363102478478) (lf 6644457523)) (node (node (lf 13892706439) (lf 16644522042) (lf 13892706439) (lf 13892706439)) (lf 3691405331) (lf 1761367) (lf 3416479)) (node (node (lf 1253401) (lf 16913465468) (lf 1253401) (lf 1253401)) (lf 846779546229620890) (lf 139103322218701) (lf 3342667)) (node (lf 1876137) (lf 1035945575462789254) (lf 132506789159081) (lf 3309941))) (node (node (node (lf 756688309946753158) (lf 15033720928) (lf 756688309946753158) (lf 756688309946753158)) (lf 15906250925) (lf 62128917192721) (lf 2040039)) (node (node (lf 1812127763) (lf 126457662455886) (lf 1812127763) (lf 1812127763)) (lf 12685058227) (lf 53332287348761) (lf 3490077)) (node (lf 50031738707979) (lf 8389107741) (lf 70925010313297) (lf 3391835)) (node (lf 127005338443943) (lf 14027399305) (lf 129758144512202) (lf 3539327))) (node (node (node (lf 13624270987) (lf 117659421818926) (lf 13624270987) (lf 13624270987)) (lf 96768768688294) (lf 1728595) (lf 70926889558077)) (node (node (lf 1220629) (lf 1876058) (lf 1220629) (lf 1220629)) (lf 1396146124410372118) (lf 136904298930377) (lf 3506479)) (node (lf 14832345243) (lf 1441222253529727024) (lf 827491) (lf 3408231)) (node (lf 12416524455) (lf 129206509461643) (lf 132507057873101) (lf 16644177936)))) (node (node (node (node (lf 1335431) (lf 10940022812) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 44535523139599) (lf 132507057856721)) (node (node (lf 9731956875) (lf 131953610063926) (lf 9731956875) (lf 9731956875)) (lf 132503030833297) (lf 5973385237) (lf 8658067569)) (node (node (lf 10268893331) (lf 2031845) (lf 10268893331) (lf 10268893331)) (lf 1116994424628641944) (lf 53332555817037) (lf 3473729)) (node (lf 417827) (lf 56630151012359) (lf 15503777959) (lf 3408241))) (node (node (node (lf 11208351879) (lf 11678277678) (lf 11208351879) (lf 11208351879)) (lf 4094009387) (lf 53331750412365) (lf 203416228479026)) (node (node (lf 1187857) (lf 737347) (lf 1187857) (lf 1187857)) (lf 102816619585683) (lf 12617996333166656897094) (lf 3547567)) (node (lf 10330573028832560988180) (lf 102816283967642) (lf 1008927826794610844) (lf 3490127)) (node (lf 1026919682631073954) (lf 5973286983) (lf 8855486620552901755048) (lf 3187075))) (node (node (node (lf 1138699) (lf 15704342563) (lf 1138699) (lf 1138699)) (lf 26941189349415) (lf 132505178595529) (lf 1892535)) (node (node (lf 5570256915) (lf 138552290541646) (lf 5570256915) (lf 5570256915)) (lf 16443187381) (lf 12691760790363645214744) (lf 3227941)) (node (lf 12550643867) (lf 139100906021037) (lf 12987084341976450695248) (lf 3539291)) (node (lf 127005338427527) (lf 8560262142083443769480) (lf 129207784521898) (lf 95667175669776))) (node (node (node (lf 7453250302387237781643) (lf 15369355310) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1450033) (lf 5704933395) (lf 14020102025498824900700)) (node (node (lf 10182981059645284720658) (lf 2031706) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12282290327) (lf 8265118743802991411352) (lf 3424567)) (node (lf 1237135) (lf 811075) (lf 1876195) (lf 3228009)) (node (lf 15637815465) (lf 5436448843) (lf 139104396091597) (lf 10939990040)))) (node (node (node (node (lf 89070240874630) (lf 113260167282716) (lf 89070240874630) (lf 89070240874630)) (lf 129205167038635) (lf 12322848423588720590862) (lf 132506990739664)) (node (node (lf 113809185431687) (lf 113262180548666) (lf 113809185431687) (lf 113809185431687)) (lf 1080961229026295952) (lf 16443416787) (lf 1056881)) (node (node (lf 100615582834823) (lf 131956831289446) (lf 100615582834823) (lf 100615582834823)) (lf 32439015923739) (lf 51133398229021) (lf 3178821)) (node (lf 1466531) (lf 127007486189767) (lf 62129454243881) (lf 3391859))) (node (node (node (lf 13356032135) (lf 12483584058) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 62127843434569) (lf 13724936101521842143284)) (node (node (lf 10035389090457605750792) (lf 16107044931) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3825639475) (lf 14564384967) (lf 3244303)) (node (lf 10268876937) (lf 4094124061) (lf 6510338139) (lf 3408215)) (node (lf 56628540153895) (lf 7047159881) (lf 59930564976683) (lf 3416479))) (node (node (node (lf 2885902347) (lf 2031651) (lf 2885902347) (lf 2885902347)) (lf 1360113478899417102) (lf 132505178595473) (lf 16712114393)) (node (node (lf 14161191059) (lf 15369683030) (lf 14161191059) (lf 14161191059)) (lf 9002857885867424759956) (lf 123709622509769) (lf 3162407)) (node (lf 837755303000948874) (lf 851282596235411612) (lf 15101272273) (lf 3408225)) (node (lf 1384489) (lf 58829979639883) (lf 68726792478797) (lf 113259361976336))) (node (node (node (lf 774704907479523466) (lf 16644423726) (lf 774704907479523466) (lf 774704907479523466)) (lf 7583703087) (lf 6107586579) (lf 139104664527069)) (node (node (lf 117110136316053) (lf 126458870415456) (lf 117110136316053) (lf 117110136316053)) (lf 3825655849) (lf 51133398278171) (lf 3211577)) (node (lf 1843357) (lf 1745097) (lf 1892455) (lf 3359083)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 8855504637150434525356) (lf 113259898847256)))) (node (node (node (node (lf 2617368583) (lf 10469810204) (lf 2617368583) (lf 2617368583)) (lf 129205167022219) (lf 114912858267791) (lf 1085497268139327664)) (node (node (lf 11745222795) (lf 12483076154) (lf 11745222795) (lf 11745222795)) (lf 3959857203) (lf 14564368533) (lf 3227907)) (node (node (lf 12282159239) (lf 16644915306) (lf 12282159239) (lf 12282159239)) (lf 1414162721943142426) (lf 68725987057693) (lf 3293509)) (node (lf 1417379) (lf 127007486173319) (lf 132506789404873) (lf 3539315))) (node (node (node (lf 9740205152083657170950) (lf 14362632278) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11611234445) (lf 62127843434513) (lf 139104664330421)) (node (node (lf 14027202705) (lf 13825163342) (lf 14027202705) (lf 14027202705)) (lf 3825639445) (lf 1777753) (lf 3424537)) (node (lf 32437539397643) (lf 4094074909) (lf 6376087631) (lf 3539287)) (node (lf 56628540137479) (lf 15638012103) (lf 1630361895557480490) (lf 3408255))) (node (node (node (lf 11476770955) (lf 100067235512366) (lf 11476770955) (lf 11476770955)) (lf 97318524510351) (lf 132505178546321) (lf 136905641238745)) (node (node (lf 12013756563) (lf 16644751446) (lf 12013756563) (lf 12013756563)) (lf 30239992635415) (lf 136903762043033) (lf 3359023)) (node (lf 10478164998020038606868) (lf 1441222253529727024) (lf 106993846205060452603936802) (lf 3539297)) (node (lf 3825606697) (lf 99739700883462732043010058) (lf 110016382146554406048989228) (lf 15369109520))) (node (node (node (lf 25839664226315) (lf 113261912113206) (lf 25839664226315) (lf 25839664226315)) (lf 3288670225) (lf 14228807826) (lf 139104597410012)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 11511025036863824265240) (lf 12765570287955625001034) (lf 3473723)) (node (lf 10537345169) (lf 1876181) (lf 1612345298024710182) (lf 3506539)) (node (lf 58827831877675) (lf 14832738507) (lf 62129722695761) (lf 10201374744))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16644243480) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90067113590792198824411146) (lf 8707854109071898132620) (lf 13577380161132188991536)) (node (node (lf 43433863536651) (lf 15369420854) (lf 43433863536651) (lf 43433863536651)) (lf 97318524493969) (lf 7852433491) (lf 1139544861982818492)) (node (node (lf 47832447000599) (lf 16107044965) (lf 47832447000599) (lf 47832447000599)) (lf 136901614182553) (lf 12765570287405265141786) (lf 3375425)) (node (lf 1335331) (lf 56630687899719) (lf 15504007367) (lf 3342701))) (node (node (node (lf 11208302727) (lf 16644276252) (lf 11208302727) (lf 11208302727)) (lf 8633913991695749628042) (lf 114363102445710) (lf 203417436569682)) (node (node (lf 113811198697607) (lf 138550948364346) (lf 113811198697607) (lf 113811198697607)) (lf 3959840787) (lf 48934106587159) (lf 3449251)) (node (lf 31337759301653) (lf 103366643826858) (lf 139103322218653) (lf 3408207)) (node (lf 1482925) (lf 1035945575865442438) (lf 136904835670185) (lf 3342709))) (node (node (node (lf 900812294115631238) (lf 1335397) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906349229) (lf 123709085573325) (lf 2040023)) (node (node (lf 3422740499) (lf 128656685744206) (lf 3422740499) (lf 3422740499)) (lf 12148170901) (lf 48934106505241) (lf 3522845)) (node (lf 10404224881745549475850) (lf 95509714816837451367415836) (lf 70925010280529) (lf 3440987)) (node (lf 100616656707719) (lf 15638143177) (lf 129758144512170) (lf 83572547584016))) (node (node (node (lf 11476885643) (lf 11677679662) (lf 11476885643) (lf 11476885643)) (lf 96768768688270) (lf 50033618231379) (lf 68727329366109)) (node (node (lf 15944596496403) (lf 15435874394) (lf 15944596496403) (lf 15944596496403)) (lf 100617327796375) (lf 123709622395033) (lf 3522863)) (node (lf 8117414155484147122316) (lf 581699) (lf 860261) (lf 3424615)) (node (lf 15637749927) (lf 113263389532298) (lf 132507057873069) (lf 138548129792016)))) (node (node (node (node (lf 1204363) (lf 95667980976156) (lf 1204363) (lf 1204363)) (lf 96218878664843) (lf 43435743043599) (lf 132507057856689)) (node (node (lf 113809185431691) (lf 16644489270) (lf 113809185431691) (lf 113809185431691)) (lf 132503030800529) (lf 7852499029) (lf 8658067553)) (node (node (lf 10268893319) (lf 16912449637) (lf 10268893319) (lf 10268893319)) (lf 1531963) (lf 68725987057755) (lf 3506497)) (node (lf 811043) (lf 56630687883271) (lf 1044962122311188646) (lf 3457393))) (node (node (node (lf 13355835527) (lf 12214255651) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 62127843434573) (lf 2007157)) (node (node (lf 26939175854093) (lf 15033172035) (lf 26939175854093) (lf 26939175854093)) (lf 819754100241744018) (lf 12617996333166656897046) (lf 3383707)) (node (lf 10330573028832560988168) (lf 1548349) (lf 1135030266232471708) (lf 3539279)) (node (lf 1368103) (lf 7047028807) (lf 9150634525732254580904) (lf 3219847))) (node (node (node (lf 1812062219) (lf 15704809578) (lf 1812062219) (lf 1812062219)) (lf 26941189349391) (lf 114912858284177) (lf 1761463)) (node (node (lf 10134659219) (lf 14362034262) (lf 10134659219) (lf 10134659219)) (lf 12685058197) (lf 12691792317210304249880) (lf 3260709)) (node (lf 102814874558603) (lf 139100906021021) (lf 12987084341976450662480) (lf 3244381)) (node (lf 8486322024707362447522) (lf 1663051) (lf 1941613) (lf 100065222246416))) (node (node (node (lf 15944059559947) (lf 126455514972206) (lf 15944059559947) (lf 15944059559947)) (lf 3288719405) (lf 6107619411) (lf 14020102025498824900668)) (node (node (lf 99516071190675) (lf 16912449626) (lf 99516071190675) (lf 99516071190675)) (lf 828762948696850582) (lf 9150562459341049888920) (lf 3473719)) (node (lf 10335993998) (lf 630857) (lf 1908965) (lf 3260777)) (node (lf 12416524425) (lf 6241755211) (lf 139104396091565) (lf 95667712540696)))) (node (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (lf 102816082649227) (lf 12322848423038629232654) (lf 132506990739632)) (node (node (lf 11745239183) (lf 117660227125306) (lf 11745239183) (lf 11745239183)) (lf 1080961228892078224) (lf 14295916693) (lf 1056865)) (node (node (lf 12282159251) (lf 16644882534) (lf 12282159251) (lf 12282159251)) (lf 1414163272303001642) (lf 68725718605853) (lf 3195205)) (node (lf 1859747) (lf 113812943986823) (lf 13282128667113555558440) (lf 3424627))) (node (node (node (lf 7305658333200028598407) (lf 13825064995) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315365933) (lf 44535523123217) (lf 139104933028053)) (node (node (lf 11879456911) (lf 2031683) (lf 11879456911) (lf 11879456911)) (lf 4094074931) (lf 119311441649815) (lf 3375377)) (node (lf 7969822186296669536392) (lf 8389107771) (lf 6510338135) (lf 3424599)) (node (lf 30239724199943) (lf 5973286921) (lf 1630362445917470794) (lf 3539325))) (node (node (node (lf 5033385995) (lf 2031779) (lf 5033385995) (lf 5033385995)) (lf 1360113478899384334) (lf 132506252353741) (lf 16712016089)) (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 136904298930391) (lf 3162411)) (node (lf 1286173) (lf 1135011022027194524) (lf 123709823844560) (lf 3440993)) (node (lf 3288670247) (lf 50033081278475) (lf 68726792478765) (lf 117657408552976))) (node (node (node (lf 918820095555379338) (lf 138550143057966) (lf 918820095555379338) (lf 918820095555379338)) (lf 62125695688721) (lf 102157552558725185994768402) (lf 139104664527037)) (node (node (lf 810733705035423890) (lf 128657893703776) (lf 810733705035423890) (lf 810733705035423890)) (lf 3825655833) (lf 51133398212635) (lf 3359035)) (node (lf 1253521) (lf 1876169) (lf 1612345848116297798) (lf 3391851)) (node (lf 1400875) (lf 5436448781) (lf 9298226494919463764140) (lf 117657945423896)))) (node (node (node (node (lf 4764852231) (lf 15369207836) (lf 4764852231) (lf 4764852231)) (lf 6862972516324592599178) (lf 113813078204559) (lf 7852548179)) (node (node (lf 13892706443) (lf 126456320278586) (lf 13892706443) (lf 13892706443)) (lf 3557187603) (lf 16443482325) (lf 3293443)) (node (node (lf 14429642887) (lf 138554169589866) (lf 14429642887) (lf 14429642887)) (lf 103916399648923) (lf 105181121517887267174711324) (lf 3342661)) (node (lf 1482915) (lf 1035945575865450695) (lf 132506789404841) (lf 3178869))) (node (node (node (lf 84122371432583) (lf 737315) (lf 84122371432583) (lf 84122371432583)) (lf 15906218155) (lf 62128917192781) (lf 1135043461982748852)) (node (node (lf 7674638247921714299016) (lf 123159127523406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852204085) (lf 53332287348821) (lf 3522841)) (node (lf 50029725442059) (lf 8389107765) (lf 6376054863) (lf 3178841)) (node (lf 88859811084653856798556166) (lf 13490512009) (lf 130307900334283) (lf 3441023))) (node (node (node (lf 13624254603) (lf 102266258800686) (lf 13624254603) (lf 13624254603)) (lf 97318524477583) (lf 132506252353681) (lf 136905641238713)) (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (lf 1396146674501828646) (lf 136904298930389) (lf 3408175)) (node (lf 10478164998020038606860) (lf 175930450870328) (lf 1053968771944571042) (lf 3162467)) (node (lf 7046832169) (lf 99740291179273090748661770) (lf 110016824868412175078228012) (lf 126453501706256))) (node (node (node (lf 43431850270731) (lf 117659958689846) (lf 43431850270731) (lf 43431850270731)) (lf 7583703081) (lf 14363025554) (lf 139104597409980)) (node (node (lf 30238247673875) (lf 15435874405) (lf 30238247673875) (lf 30238247673875)) (lf 101717107974297) (lf 104575551798932480008470554) (lf 3506491)) (node (lf 15100780697) (lf 125358554317000) (lf 15638257891) (lf 3539307)) (node (lf 32438747488267) (lf 15906480331) (lf 62129722695729) (lf 15369175064))))) (node (node (node (node (node (lf 1138823) (lf 138548666662936) (lf 1138823) (lf 1138823)) (lf 90068884478223274941366282) (lf 1695823) (lf 13577380161132188794928)) (node (node (lf 43433863536647) (lf 126456051843126) (lf 43433863536647) (lf 43433863536647)) (lf 132503030849705) (lf 6241853525) (lf 1056863)) (node (node (lf 47832446984211) (lf 16108003440) (lf 47832446984211) (lf 47832446984211)) (lf 833265998702641304) (lf 1810525) (lf 3408193)) (node (lf 319523) (lf 56630687948871) (lf 15504007335) (lf 3285391))) (node (node (node (lf 13355786375) (lf 138548935098396) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 113813011087502) (lf 203417436569650)) (node (node (lf 13892968591) (lf 13825065027) (lf 13892968591) (lf 13892968591)) (lf 102816619602099) (lf 48934106488855) (lf 3482023)) (node (lf 31337759301641) (lf 103366643826842) (lf 139103053717661) (lf 3440975)) (node (lf 1876141) (lf 1646665) (lf 9150666052579048063176) (lf 3252619))) (node (node (node (lf 900812294652502150) (lf 15435874339) (lf 900812294652502150) (lf 900812294652502150)) (lf 8707709976289488486540) (lf 132505178595533) (lf 2039991)) (node (node (lf 5570224147) (lf 131955220676686) (lf 5570224147) (lf 5570224147)) (lf 16443154611) (lf 53332287332377) (lf 3178789)) (node (lf 10537361555) (lf 139100906021045) (lf 106390194929471084095537232) (lf 3473755)) (node (lf 100617059360903) (lf 14564270217) (lf 1062978719843958954) (lf 85771570872336))) (node (node (node (lf 13624369291) (lf 123156980039726) (lf 13624369291) (lf 13624369291)) (lf 96768768655502) (lf 5839167571) (lf 68727329366077)) (node (node (lf 29139004497941) (lf 15704342618) (lf 29139004497941) (lf 29139004497941)) (lf 12282388647) (lf 136904298930329) (lf 3359031)) (node (lf 1269911) (lf 614467) (lf 893029) (lf 3457383)) (node (lf 12416589993) (lf 128656552321162) (lf 139104127639757) (lf 85772107743256)))) (node (node (node (node (lf 1335435) (lf 100066027552796) (lf 1335435) (lf 1335435)) (lf 129204361732267) (lf 12322848423588720623686) (lf 132507057660081)) (node (node (lf 9731956871) (lf 138550679928886) (lf 9731956871) (lf 9731956871)) (lf 797232803100295312) (lf 14564368595) (lf 1056893)) (node (node (lf 12282175639) (lf 16913309820) (lf 12282175639) (lf 12282175639)) (lf 33539064487979) (lf 53332555816989) (lf 3522881)) (node (lf 1368227) (lf 98531217821732469624815622) (lf 1908841) (lf 3482023))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 44535523155985) (lf 8389566549)) (node (node (lf 10035244958226898321416) (lf 15435874371) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 837768498751226002) (lf 12617996333166656798742) (lf 3326217)) (node (lf 12416393367) (lf 4094124085) (lf 1135030266232406172) (lf 3342675)) (node (lf 30239724216359) (lf 5973352521) (lf 9150666052578913616040) (lf 3375485))) (node (node (node (lf 2885804043) (lf 16107044899) (lf 2885804043) (lf 2885804043)) (lf 26941189316623) (lf 132506252353743) (lf 136354878636214)) (node (node (lf 10403094675) (lf 123159664394326) (lf 10403094675) (lf 10403094675)) (lf 16443220149) (lf 123709622509781) (lf 3309861)) (node (lf 12550627475) (lf 139100905971869) (lf 15101305049) (lf 3318163)) (node (lf 8486285992611741450374) (lf 50033081294923) (lf 68727060930667) (lf 102264245534736))) (node (node (node (lf 24740957921293) (lf 128654538260526) (lf 24740957921293) (lf 24740957921293)) (lf 3288719401) (lf 50033618214931) (lf 14020102025498824769596)) (node (node (lf 99516339626131) (lf 15033213024) (lf 99516339626131) (lf 99516339626131)) (lf 1515577) (lf 9150593986187708924056) (lf 3506487)) (node (lf 1286297) (lf 11953940565911115726914) (lf 1941733) (lf 3309929)) (node (lf 15637881001) (lf 7315497035) (lf 132507057627309) (lf 100065759117336)))) (node (node (node (node (lf 4764803079) (lf 10469720092) (lf 4764803079) (lf 4764803079)) (lf 129205167055019) (lf 114912858300615) (lf 132506990543024)) (node (node (lf 13892722831) (lf 12482986042) (lf 13892722831) (lf 13892722831)) (lf 1466419) (lf 14832836821) (lf 3162371)) (node (node (lf 14429642899) (lf 138553901154406) (lf 14429642899) (lf 14429642899)) (lf 1414163272303001626) (lf 68725987057749) (lf 3227973)) (node (lf 10773348927599370633250) (lf 127008023109831) (lf 13282160193960214593576) (lf 3473779))) (node (node (node (lf 13745036271623) (lf 13825761358) (lf 13745036271623) (lf 13745036271623)) (lf 11879686315) (lf 62128917192783) (lf 139104933028021)) (node (node (lf 14026940559) (lf 16912449603) (lf 14026940559) (lf 14026940559)) (lf 7852171315) (lf 14430036119) (lf 3522833)) (node (lf 1269787) (lf 33539064504349) (lf 6510338127) (lf 3473751)) (node (lf 56628540203047) (lf 14027399367) (lf 1630362445917470762) (lf 3359103))) (node (node (node (lf 5033517067) (lf 16912449571) (lf 5033517067) (lf 5033517067)) (lf 1360112928808026126) (lf 132505178579089) (lf 16712016057)) (node (node (lf 12013723795) (lf 128657222615126) (lf 12013723795) (lf 12013723795)) (lf 31339772796967) (lf 123709622509721) (lf 3244331)) (node (lf 51129237069837) (lf 4094107697) (lf 1859683) (lf 3490145)) (node (lf 3825541159) (lf 58829174300683) (lf 68727060930637) (lf 9664413712))) (node (node (node (lf 918828892453707914) (lf 102266795671606) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288702993) (lf 118211795902611) (lf 139104664395965)) (node (node (lf 954862087250813074) (lf 131956428636256) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825639449) (lf 52232909905995) (lf 3391803)) (node (lf 1843353) (lf 1745101) (lf 1612345848116297766) (lf 3441003)) (node (lf 32438747504683) (lf 7315628109) (lf 9298240007367613317292) (lf 10201284632)))) (node (node (node (node (lf 2617434119) (lf 126454307012636) (lf 2617434119) (lf 2617434119)) (lf 8633913991695816810658) (lf 114363102478534) (lf 7852548147)) (node (node (lf 113811198697611) (lf 128655343566906) (lf 113811198697611) (lf 113811198697611)) (lf 32439284424723) (lf 16443416725) (lf 3326211)) (node (node (lf 14429905047) (lf 16644964464) (lf 14429905047) (lf 14429905047)) (lf 103916399583387) (lf 139103322218709) (lf 3162439)) (node (lf 1417385) (lf 963883583378350214) (lf 136905372803273) (lf 3228021))) (node (node (node (lf 92918464454791) (lf 1335386) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 53331750395921) (lf 1117027413064843444)) (node (node (lf 1204243) (lf 13825253454) (lf 1204243) (lf 1204243)) (lf 7852236853) (lf 48934106603545) (lf 3244315)) (node (lf 50031738724379) (lf 4094009373) (lf 1843297) (lf 3211609)) (node (lf 100617059377319) (lf 14564335817) (lf 130307900137643) (lf 3473791))) (node (node (node (lf 10403045515) (lf 11677491246) (lf 10403045515) (lf 10403045515)) (lf 96218744414351) (lf 8265082710607389065360) (lf 1121530463204868280)) (node (node (lf 14161436819) (lf 15033172058) (lf 14161436819) (lf 14161436819)) (lf 1396146674501828630) (lf 123709622493337) (lf 3440943)) (node (lf 10478164998020038557708) (lf 175930450870320) (lf 126459139874978) (lf 3342691)) (node (lf 7046897705) (lf 99740291233316286277107722) (lf 110016824881924623227781164) (lf 128652524994576))) (node (node (node (lf 25839664226311) (lf 12214550582) (lf 25839664226311) (lf 25839664226311)) (lf 7583703057) (lf 1744981) (lf 139104597278908)) (node (node (lf 47830433718291) (lf 15436914790) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297269) (lf 12765570287955625000986) (lf 3522875)) (node (lf 15100780689) (lf 1630279) (lf 15638257863) (lf 3178861)) (node (lf 58827831894059) (lf 14832771277) (lf 62129722499121) (lf 126454038577176))))) (node (node (node (node (node (lf 1204359) (lf 10469269532) (lf 1204359) (lf 1204359)) (lf 90068884532266470469812234) (lf 44535523139655) (lf 13577380161131920359472)) (node (node (lf 9961593089371192508422) (lf 128655075131446) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 132503030849681) (lf 7852466261) (lf 25636634718)) (node (node (lf 47832446984199) (lf 2031717) (lf 47832446984199) (lf 47832446984199)) (lf 1116994424628740248) (lf 53332555817045) (lf 3440961)) (node (lf 352291) (lf 47834057990151) (lf 127008828350631) (lf 3375473))) (node (node (node (lf 10134610055) (lf 11677319203) (lf 10134610055) (lf 10134610055)) (lf 3288703019) (lf 1712209) (lf 203417436438578)) (node (node (lf 7600842263877932630150) (lf 14362001475) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 102816485367955) (lf 47834326425623) (lf 3514795)) (node (lf 48932092846101) (lf 103366643761306) (lf 139103053652125) (lf 3457359)) (node (lf 1876149) (lf 5436416071) (lf 9150666052579048063144) (lf 3449251))) (node (node (node (lf 900812294652559497) (lf 15436374118) (lf 900812294652559497) (lf 900812294652559497)) (lf 1433647) (lf 123709085573321) (lf 1892567)) (node (node (lf 3422773267) (lf 16644685902) (lf 3422773267) (lf 3422773267)) (lf 12685090997) (lf 53332287234073) (lf 3195173)) (node (lf 10537361547) (lf 103916399599773) (lf 12987084341976450695256) (lf 3490139)) (node (lf 127005875364007) (lf 15638012041) (lf 129758144315562) (lf 10939924496))) (node (node (node (lf 13624500363) (lf 11677769774) (lf 13624500363) (lf 13624500363)) (lf 96218677297294) (lf 6107603027) (lf 68726792364093)) (node (node (lf 46731190542357) (lf 16107044954) (lf 46731190542357) (lf 46731190542357)) (lf 12282388631) (lf 136903761928345) (lf 3408183)) (node (lf 1269903) (lf 680003) (lf 958565) (lf 3506535)) (node (lf 11879653513) (lf 1679437) (lf 139104127639725) (lf 10200834072)))) (node (node (node (node (lf 1335443) (lf 102265050841116) (lf 1335443) (lf 1335443)) (lf 102815948431499) (lf 12322848423588720623630) (lf 132506789224625)) (node (node (lf 96216999387271) (lf 12482797626) (lf 96216999387271) (lf 96216999387271)) (lf 1080961229026328720) (lf 14832804051) (lf 8657969249)) (node (node (lf 14429659287) (lf 128658296356966) (lf 14429659287) (lf 14429659287)) (lf 33539064422427) (lf 51133398294557) (lf 3547567)) (node (lf 1400995) (lf 118211393167559) (lf 62129454243913) (lf 3359091))) (node (node (node (lf 13355901063) (lf 12482723875) (lf 13355901063) (lf 13355901063)) (lf 3288702989) (lf 53331750412361) (lf 8389566517)) (node (node (lf 10035389073414974177288) (lf 15704342595) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1482805) (lf 12617996332616565440534) (lf 3162383)) (node (lf 14563877015) (lf 4094124077) (lf 1135028616360984732) (lf 3359063)) (node (lf 56628003282983) (lf 7047094345) (lf 1925227) (lf 3391869))) (node (node (node (lf 5033287691) (lf 16107462768) (lf 5033287691) (lf 5033287691)) (lf 1360113478899417126) (lf 123709085573265) (lf 16712114409)) (node (node (lf 12013707411) (lf 14362124374) (lf 12013707411) (lf 12013707411)) (lf 16443154581) (lf 136903762043093) (lf 3326245)) (node (lf 12550627467) (lf 139100905906333) (lf 15101305041) (lf 3375457)) (node (lf 8486322021408760414342) (lf 58829979623499) (lf 62129722712109) (lf 9664225296))) (node (node (node (lf 86321394720907) (lf 131953073193006) (lf 86321394720907) (lf 86321394720907)) (lf 3288719377) (lf 5839151123) (lf 14020102025498287898684)) (node (node (lf 117108525703317) (lf 15369764960) (lf 117108525703317) (lf 117108525703317)) (lf 3825655861) (lf 51133398278219) (lf 3522871)) (node (lf 1286289) (lf 1679561) (lf 2007269) (lf 3342697)) (node (lf 15637749897) (lf 6241787981) (lf 139104127393965) (lf 102264782405656)))) (node (node (node (node (lf 1543626759) (lf 123155772080156) (lf 1543626759) (lf 1543626759)) (lf 129204361715851) (lf 114912858300559) (lf 132506722107568)) (node (node (lf 113811198713999) (lf 123157785346106) (lf 113811198713999) (lf 113811198713999)) (lf 3691421747) (lf 16443449557) (lf 3187075)) (node (node (lf 118209782145171) (lf 131957099724906) (lf 118209782145171) (lf 118209782145171)) (lf 1414163272302936090) (lf 68725987057741) (lf 3260741)) (node (lf 1384611) (lf 118211393151111) (lf 136905372803303) (lf 3506547))) (node (node (node (lf 40133852274697) (lf 14362001443) (lf 40133852274697) (lf 40133852274697)) (lf 12684992683) (lf 53331750412305) (lf 136905641074869)) (node (node (lf 11879456909) (lf 117661569302606) (lf 11879456909) (lf 11879456909)) (lf 4094107701) (lf 972895731106496662) (lf 3277077)) (node (lf 50029725442067) (lf 68723570860061) (lf 6376087639) (lf 3490135)) (node (lf 56628003266567) (lf 14564270279) (lf 1630362445917274154) (lf 3383707))) (node (node (node (lf 9597722763) (lf 16912769148) (lf 9597722763) (lf 9597722763)) (lf 97318524510375) (lf 132506252353737) (lf 16711884985)) (node (node (lf 14161207443) (lf 131955757547606) (lf 14161207443) (lf 14161207443)) (lf 31339772698647) (lf 136903762043081) (lf 3309867)) (node (lf 10478020865789331144716) (lf 175925887434800) (lf 7181492323) (lf 3514795)) (node (lf 7046766631) (lf 58829979607051) (lf 68727060930605) (lf 123154966773776))) (node (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (lf 7583703085) (lf 14363033811) (lf 139104127525053)) (node (node (lf 954862087519248530) (lf 16644833376) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825541145) (lf 50033349713947) (lf 3440955)) (node (lf 1843345) (lf 1876173) (lf 1612345848116068390) (lf 3457387)) (node (lf 58827026571307) (lf 14027432139) (lf 1974385) (lf 123155503644696)))) (node (node (node (node (lf 4764917767) (lf 128653330300956) (lf 4764917767) (lf 4764917767)) (lf 8633859947400709554314) (lf 936862535504150670) (lf 7852417075)) (node (node (lf 11745222791) (lf 131953878499386) (lf 11745222791) (lf 11745222791)) (lf 3959873587) (lf 9003002018649834406036) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 138554572243056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 102816351084699) (lf 123709890928797) (lf 3162443)) (node (lf 1482921) (lf 1035941177416278150) (lf 136905372803241) (lf 3277173))) (node (node (node (lf 92919001325703) (lf 15033172003) (lf 92919001325703) (lf 92919001325703)) (lf 11879686285) (lf 62128917192777) (lf 1135041811574325428)) (node (node (lf 5570207763) (lf 15369617486) (lf 5570207763) (lf 5570207763)) (lf 12416622771) (lf 53332287348809) (lf 3375389)) (node (lf 50031738707987) (lf 8389107757) (lf 53332555800657) (lf 3359067)) (node (lf 96218610196615) (lf 15638077641) (lf 129207851638955) (lf 3506559))) (node (node (node (lf 11476787339) (lf 113261375242286) (lf 11476787339) (lf 11476787339)) (lf 792729753094504590) (lf 8855446076609772716176) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 827482) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501730326) (lf 136903762026649) (lf 3457327)) (node (lf 12684861595) (lf 175930450837552) (lf 128658163130530) (lf 3359079)) (node (lf 11879653543) (lf 129206509478091) (lf 139104396091627) (lf 131951059927056))) (node (node (node (lf 43431850270727) (lf 123157516910646) (lf 43431850270727) (lf 43431850270727)) (lf 97318524526737) (lf 5973385299) (lf 139104060407996)) (node (node (lf 30238247673863) (lf 15704342629) (lf 30238247673863) (lf 30238247673863)) (lf 136901614297257) (lf 12765570287955624935450) (lf 3277117)) (node (lf 15100747921) (lf 47834058006599) (lf 15638257831) (lf 3244397)) (node (lf 58827026554891) (lf 15906513101) (lf 62129454063665) (lf 128653061865496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x248e13e82710f91 0x249621a85350819 0x249e1b183690ae5 0x24a60c2818b0ae9) (w 0x1082495c3bd06f5 0x1d7a496c425076a 0x1edc381475f8f6e 0x1c36354870c925f)) (q (w 0x1b62498c27d06bd 0x1e9c3a949338f6e 0x1aac3da86868ea7 0x1d3c3db87b4926b) (w 0x24e62a589378d0e 0x1d9249dc7b70de5 0x24f62bc87658d4a 0x24aa36cc92f0db1))) (q (q (w 0x1edc3c3493f87ee 0x1e943bf49418f6a 0x176e1b685db0e2a 0x93a4a1c21504cd) (w 0x9c41af4945836a 0x239c2868820928f 0x252e3df86869293 0x20824a6c37d0849)) (q (w 0x11042a5494f8662 0x254e052826492a3 0x255629885331195 0x2554466853711b9) (w 0x255e0fe825092ab 0x5aa4acc44f0845 0xccc1ac495b823a 0x185c1ff861292bb)))) (q (q (q (w 0xe7c222837a92bf 0x1842e34961876a 0x8ec33d496384c6 0x24ec3814965846e) (w 0x25a62ef861092cf 0x17024b5c5970c25 0x29445b496d8bbe 0x25c641c801092df)) (q (w 0x1c2c3aac7570ea9 0x1c9e3c6872692e7 0x1ca24bac4e50cb9 0x1b8637087298eae) (w 0x1c124bbc6a30dd1 0xd744bcc7af0f62 0x25f63db873e92f7 0x1a9c37d497f8e9e))) (q (q (w 0x1bd63d886f48df7 0x225a37dc6fb0e8d 0x1a3447c49818d26 0x261634988dc9307) (w 0x1eb241ec83d0021 0x14dc46d498792fa 0x215c008498991d6 0x210642080109317)) (q (w 0x1b2a418c8310021 0x3a40ca86b70f0a 0xdb434f871a81d3 0x1eec34346b78d9e) (w 0x148428e837a8f77 0x218c05288b8931b 0x14e429d88ca931f 0x264e35286de9323))))) (q (q (q (q (w 0x10924cac70904a6 0x110c1bd4997896a 0x21ec29b887c9333 0x234429b88e09337) (w 0x1b963db86e4933b 0x268616f899f8e06 0x19e2353c6a70dd9 0x1cca4d1c56d0ade)) (q (w 0x1edc39749a58f4e 0x20b64168010934f 0x1a1c36f878d0f79 0x1b8a4d4c2530dbf) (w 0x269439246e38d52 0x26b614f82e09357 0x1eba4d7c9a70e9d 0x24bc39749b18f62))) (q (q (w 0x1bc43d586c68e5f 0x29413146c7832a 0x234441c81a88de3 0x26ce388836c9073) (w 0x26d62b6856f0cf5 0x215e48688570351 0x1a7e0ca869f0d9d 0x1b3e1b682b90e36)) (q (w 0x1a8635087910c4d 0x20f24dbc97306b9 0x9824dcc14f029a 0x2640b549bb842a) (w 0x424dfc14f137b 0x171a4e0c14f029a 0x2940b549c3842a 0x271e14f8314938b)))) (q (q (q (w 0x1d024e4c5330a91 0x273639889cb8f62 0x273e46b859711a5 0x1cd24e8c69311ed) (w 0x27562bb89d38eca 0x1c924ebc9a106ad 0x71c13349d98f4e 0x277623588e293b7)) (q (w 0x277e19983311049 0x1a1c1ae892f0f69 0x2072497c3410f6b 0x21ca4f0c89b0662) (w 0x246a4f1c80b0682 0xbe24f2c81f0682 0x4217cc9070d8e 0x20d400846c79052))) (q (q (w 0x20d62ab88f29053 0x2744f3c21304c5 0x25864b0861693d3 0x16aa0e6c18d0399) (w 0x27ae30a8613077e 0x1efa4f6c2c50559 0xfdc22f47bf8eae 0x27be2118425077a)) (q (w 0x23723c5c6a50f15 0x27c640b88f90a26 0x27ce11b82430b8d 0x27d62b683ff0be9) (w 0x27de1b8837508bd 0x108a3b8c7b70ee1 0x67c18349f98732 0xc9444b43078612)))))) (q (q (q (q (q (w 0xd7a184c295053e 0x26541af49fb84de 0x1e4a4cac68504de 0x1bde37b89fd8f4e) (w 0x27fe21283f707c9 0x1edc3c74a018846 0x1ede00381508f1f 0xca501c1e50519)) (q (w 0x6d44714a05872e 0x6d44ca4a0790fa 0x28263d886e6932b 0x17ca505c3970849) (w 0xb1c1924a0d8ada 0x1c0c1ad4a0f857e 0xd6c4b383149423 0xca411b821e9427))) (q (q (w 0x26c05089c1064a 0x28563d486949383 0x285e0ca80030d8a 0x185a50cc1f703fe) (w 0x1ec43c84a1b882e 0x270615489c0943b 0x1e463c887b10ec1 0x287e4aa864311ed)) (q (w 0x244c510c64711b1 0x190432188d29447 0x190c4744a239446 0x255650f853112aa) (w 0x287e12886d906b9 0xa512c29505d5 0xe8234ac6970d2a 0x26c43c44697876a)))) (q (q (q (w 0x289e01784228f13 0x1082514c29f0625 0x16e234bc4250d2e 0x1a943bb8a2b8aae) (w 0x28b611a82208d4b 0x992517c7b10db5 0xb72516c267145a 0x63c1334a31853e)) (q (w 0x200a516ca2d031a 0x259c18b4a3385e6 0x72e0c681ca92cf 0x72c50283c1008d) (w 0x22840fe8870940b 0x28de0da82de946b 0xc6251cc44906f5 0x1aa437e4a3b853e))) (q (q (w 0x22dc32188c68d53 0x28f60da85788dfb 0x28fe0c985690ab9 0x290603180650b91) (w 0x1bcc521c1f3062d 0x1722379c6ab04ce 0x170a522c05f00c2 0x18ac3124a478bbe)) (q (w 0x292e31586789493 0x284a526c03104c9 0x14a2509c6850662 0x98a527c67f0936) (w 0x293c33d4a51842a 0x18ac195867c949f 0x2956381835e94a7 0x284a52bc5df0cf1))))) (q (q (q (q (w 0x191447b4a13853e 0x21ea52dc87f14b3 0x18a252ec6450c86 0x19042ae4a5f853e) (w 0x298e324855c94c3 0xb72532c4970c79 0x1dda4cfc35b133e 0x16e437c8a678f1a)) (q (w 0x19fc16686788df3 0x8ec120826294d3 0x8dc11e826294d7 0x29be0ef826294db) (w 0x1dca538c2c50c79 0x29d63738a738f62 0x17c253bc4490845 0x155c5114a798c1a))) (q (q (w 0xcac2e5867e94f7 0x1e4c3d3877494fb 0xc4a3c9c6230b66 0x16643084a7f8d52) (w 0x2a0e0d5858a9503 0xb6a3b9ca2f0ee5 0x19fa351c6a30dd2 0x1ea438f46e98936)) (q (w 0x28be22685528e3f 0x2a1605080a50d8d 0x1f7a498c6851261 0x9c4543c86f04de) (w 0x248c5434a89848e 0x2a2e2e6866e950f 0x5aa546c1f30651 0x1812547c0a1005a)))) (q (q (q (w 0x1e9c3b14a918b9a 0x2a561ca84249527 0x108254bc49506f5 0x68c1494a99814a) (w 0x18540f485aa9537 0x1941f24a9d8c22 0x1334268837a953f 0x2a8e270837a9543)) (q (w 0x1d02552c3b706f5 0x123c1bd47419412 0xa440ce828e9413 0xa4620c816a851f) (w 0x11e220cc2950651 0x85c133448f891e 0x2aa653385b6954f 0x10924ccc4471331))) (q (q (w 0x14dc4b84aab814a 0x1fa40084aad907a 0x1aac3d6866e8fd3 0x2abe3c386048d57) (w 0xdb40018a150e21 0xd601b80350e23 0x4a409580e701c6 0x231c29c88e8806f)) (q (w 0x4a60cb801081cf 0x22da095c45706f5 0x65e4c888b90a6e 0x19e235bc6b70329) (w 0x14dc44a4a15892e 0x4f44094ab19126 0x14dc4714ab39196 0x14dc4314ab591a6))))))) (q (q (q (q (q (q (w 0x14dc3fa4ab790c2 0xbcc3f54ab98fe6 0x144c3374abb90b2 0x239a55ec6850b9a) (w 0x156a55fc8d70a6e 0x26dc2a3455b8ad2 0x14ac1ba852c9583 0x14b62c38a3e8a57)) (q (w 0x1ee22c3c9370a8d 0x1a1c27c8ac39396 0x14c4345850b158b 0x1576323855c958f) (w 0xa7c27e874105b9 0xf4c388474188d6 0xd041ad4ac9879a 0x10042f94acb8d1a))) (q (q (w 0x16e418886288be7 0x13e4355873e959b 0x1cfe2e685b28d57 0x152a567c5970c2d) (w 0x1c424d7c4ad135e 0xdea231c46d08c6 0x2a8a236c4e309ba 0x114c0954aa389b6)) (q (w 0x184412085f28257 0x1e343a245f38c2e 0x16e427c87778eee 0xc8a568c3d10f1b) (w 0x99a569c2c5059a 0x1742104a6f94de 0x25fc2a34ad580ca 0x1d5c3cb4ad789fa)))) (q (q (q (w 0x170256cc7470c46 0x1cda56dc3df0bca 0x151a353c2dd0d4e 0x1802399c7330ea6) (w 0x1efc39b4753886a 0x1ee434347bf8d0e 0x2b7e28c858695bb 0x1434439834b1015)) (q (w 0x142c2c34ae18a16 0x1ebc3d887b895c7 0xdb23d7c6690d0e 0x1eb4335471b8e36) (w 0x1ee64bc866e8f63 0x47a39bc7570e6d 0x1f024bcc16b02ea 0x1a1c18c8ae58d52))) (q (q (w 0x1bbe38786ee95cf 0x2ba634382dd0f82 0x2bae210802b0839 0x1092576c3370629) (w 0x2baa577c16b005e 0x5d43f54af1889a 0x2bd6191885a95e7 0xe8257bc6ef05c1)) (q (w 0x154a57cc41d15d6 0xccc57a4afb89a6 0xffc2a94af58656 0x1a1a57ec37b0802) (w 0x1c541b649419282 0x2bfe1ef8af88e2b 0xdb2580c37b1332 0x75c2ca47198e32))))) (q (q (q (q (w 0x1d1a0ebc5730af2 0x2b9434347478eae 0x170403383e295cb 0x2b9418a4b038b86) (w 0x1d8e4ec876295cb 0x27663438ac309f9 0x1032561c58d0c25 0xe144924b05870a)) (q (w 0x2c262cb8610960f 0x156a585c2f306bd 0x644156455b8326 0x18f62b7863c855b) (w 0x157a31fc56f0c7d 0x644155455f8326 0x86e0c7821a8557 0x88210ec18f0439))) (q (q (w 0x63c10f4221831e 0x73e0c681ce843f 0x88a31dc56f0c75 0x15b42f84223831e) (w 0x169e2b585a68be3 0x16a22d2c56b0b49 0x15ac2d645a98ad6 0x17d62b685f48b5b)) (q (w 0x27b22d5c56b0b55 0x26c54249ed8322 0x29962b78a64950b 0x298a530c19314c1) (w 0x15bc5384a638326 0x15760c9855c94e3 0xe32102c1870409 0xd941ee438d86c6)))) (q (q (q (w 0xf6e1b283da87bb 0x81a1ecc36507b1 0x158c2c94207830e 0x16562b185948b27) (w 0x1772318c5670c61 0x15942ec45dd8aca 0x11ce1b384728bb3 0x6ea101c1870405)) (q (w 0x62c2ac41bb830a 0x29e62b68a788ab3 0x2542553c099154d 0x214417c49518d1e) (w 0x28660c38a1885f3 0x2b224d7c533135d 0x1a4c5604ac986ca 0x2b8e2988ae29583))) (q (q (w 0x2b5a231c36708c5 0x1a344974ad78a62 0x270600789c0925f 0xa34dc69b0005) (w 0x1a64001469d8d3a 0x1a6636281948007 0x652362c6c90329 0x1b340ca46c98d96)) (q (w 0x1b2e389836c832b 0x1a1a1b6c71706d9 0x1ef434346cd8f82 0x1ae63d386b88d0f) (w 0x1ad2360c7570d81 0x1c3c35d46b58e1e 0x1b0e38786c28d77 0x1c72387c7a90eb5)))))) (q (q (q (q (q (w 0x1ea435747138f52 0x1b463d486d08d5f 0x1b2a369c7a90da5 0x1e943b446cb8f56) (w 0x1c763d2879c8e2f 0x1b12001c7a50005 0x1e9438a46c58f4a 0x1d5e3c2876a8e2b)) (q (w 0xdb2364c7850d91 0x1d3434d436d8f0a 0x1c663a687188d37 0x1a72356c7010d59) (w 0x634008469d8e02 0x66e0cd8010831b 0x420c9c1930021 0x63c00841838306))) (q (q (w 0x6460c88010831f 0x420ccc1990021 0x211c00847019086 0x1d6e42780108e9b) (w 0x423b4c8090021 0x212c008476b90a6 0x463e380108f0b 0x6a2004c0090351)) (q (w 0x3c0d4400d801a 0x15841b48558801f 0x15662b4855e8353 0x29e22afc49114e1) (w 0x1a344ae479d87fe 0x1e9e3458ae28f4b 0x1d023d4c0a51381 0x274c2b947418a6e)))) (q (q (q (w 0x1ef61be841c8f57 0x2c123e0c0310319 0x272c39147c787a2 0x6742d586169013) (w 0x2bb2421ca0d0482 0x240c84847827a 0xcc41ad484b801a 0x214e2008614909f)) (q (w 0x87a4aec063043d 0x27061948325046e 0x18124e9c9350e05 0x26ac2094a719282) (w 0x2b8e2f48a9c94f3 0xf92576c9cd0a05 0x2c16211841d00c2 0x184430b82411419))) (q (q (w 0x1cfc5338686961b 0x17c2587c86d10de 0xc92588c67d0486 0x248c3024b138292) (w 0x1a7a58ac427089e 0x278c1ae4b17867e 0x19bc4c384fe9633 0x261e19b8513027a)) (q (w 0x2c6e1c3837f0e21 0x87a4e9c9d306bd 0x2aec4e94b1d80be 0x2c7e381835c9577) (w 0x3400780090d8d 0x2c8e0fc86b69643 0x29c2592ca730b65 0x5ec58c4a718b9a))))) (q (q (q (q (w 0x188c4fe87249633 0x1fc1c48410964f 0x2ca62388ac880ff 0x1c8a595c80909f1) (w 0x5341554b25964a 0x2b2a596c3270646 0x1c0c0ba87eb05e6 0x21cc3228859126a)) (q (w 0xdec28f880b0a3a 0x2ada28fc87110d2 0x21c428f8b2f8c86 0x13e43a387668a3f) (w 0x2cc61e883850ae6 0xd82599c5cb0c29 0x108a3d9c7b30e1a 0x1840028b358742))) (q (q (w 0x2be459cc3e5166f 0x211c30f84fc9677 0x172c2e0461f8cda 0x2cf61a5867c908f) (w 0x2c5259fc23b0be9 0x1c0c3c3835d14fa 0x29f62278923126a 0x63258ac1030955)) (q (w 0x1c643b64b418052 0x2d1634e876e9687 0x1cd25a3c5df1605 0x12a42d98b4994ce) (w 0x11ac1e883850aae 0x175c2ea86b69697 0x175e4a086008bab 0x1fac4d28103095d)))) (q (q (q (w 0xe140ba846b0f76 0x190c435885910c2 0x21c442f86410c8a 0x2c4433c460190c6) (w 0x2aea588c6331283 0x1c0c4918a7d1632 0x21bc2278645126a 0x147c3008a2f0aa6)) (q (w 0x21a41bd887109b6 0x180619987b48a3f 0x187e289813d0c3d 0x25ee1a0897b1579) (w 0x147e4388b2f0a3d 0x18f253ec2cd0cfd 0x27f43a14abd859a 0x2b6656c84f89633))) (q (q (w 0x2b12597c58d0c21 0x2af433f4ac587a2 0xfe42e04abd8cf2 0x2d3e134835c969b) (w 0x19fa590c8691641 0x1512570c50515c2 0x1d5425484f9080e 0x2b744a589a51396)) (q (w 0x155c2d944078f76 0x172c2ef886d07a2 0x101e23584068a8b 0x1496292852706f5) (w 0x1a7c3c14b518cfe 0x285624a8a1496a7 0x2b342814b55957a 0x19b411985d896af)))))))) (q (q (q (q (q (q (q (w 0x5cc3e445d98cd2 0x2a725acc549086e 0x5b44054b5b8c8e 0xed43084b5d8a1a) (w 0xefc30943b58772 0x5c2094b5f8c2a 0x10321c3c387095a 0x1a725b0c3ef07d6)) (q (w 0x1044206804f002e 0x1c543a5851a96c7 0x103402783dc8a37 0xfac2d943dd8822) (w 0x1c5c3bf474b87ea 0x2d9634f876e8e2f 0x176638c87810bb1 0x2d9e1948349043d))) (q (q (w 0x1842597cb2f0ae5 0xb041554b69884e 0xca45b6c32716d7 0xef41e1896896df) (w 0x8640a5832696e3 0x2dce1c284a88297 0x17242e082110be9 0x2c0c2cc8a3e96eb)) (q (w 0x1e8a5bbc5df12d2 0xbb41ad4b798d3e 0x17242008b3e96f7 0x1b541024b3f8b82) (w 0x24dc2a442058d8a 0xf7438f89b28d8b 0x1b562f4867887bb 0xdea49bc5e10b81)))) (q (q (q (w 0x133c1bd4b7d8b3a 0x137c1bd44d789ae 0xff449544e789ce 0x1784308492b892a) (w 0x2e060f28b2096ff 0xd725c1c33306b5 0xd2433f4b858666 0xd1433e4b878bce)) (q (w 0x1b4c1014b898c6a 0x27f43114b8b8d32 0x1d3c5ac4b8d8f76 0x101c26087eb126a) (w 0x219443988630a16 0x2e3e21a854896b3 0x21845c8c64310e1 0x18fa5accb591727))) (q (q (w 0xd3c33f42cd859a 0x19044384b958bce 0x4143228858972f 0x14fc25f871b16c6) (w 0x11ac1c284a9095e 0x1424413885d10ce 0x190c4304b998a0e 0x21c44328b991737)) (q (w 0x218c4a587370e52 0x25a25cccb9710d6 0x10d42bb886f0b1a 0x2b245b1801d084e) (w 0x12ec06083cd0e36 0x13f427c84af097e 0x219c2358385080e 0x1cdc394882710ba))))) (q (q (q (q (w 0x1eec549894b0e8e 0x21ac5cc8b9b10c6 0x21c44328b59172e 0x2d6611a828c880f) (w 0x2e761b883750a3d 0x1cdc257810315e5 0x21ac42c83851296 0x218c23586410c8a)) (q (w 0x21c45cd8871080e 0x2bce0958968880f 0x2e7e562846b1735 0x2d5c10084710d39) (w 0x141c570871b10b6 0x209c42e88670a12 0x2d5e2d985cb0b72 0x2e7a5cdc3851735))) (q (q (w 0x101c43688711732 0x2e6c5974b9990c6 0x29cc09585b30b96 0x1eec56e8b0f1526) (w 0x21cc5cb886b0aae 0x101c43683d110d2 0x2e645ce887110c6 0x75c38b85dc961f)) (q (w 0xebc1f885f90456 0x10342b985b30b72 0x2b743948a9314e6 0x155c5cd894b0f76) (w 0x2c3c32f8b9710d6 0x219c203886d07a2 0x2ca2203c86310e2 0xccc560471788ce)))) (q (q (q (w 0x14345ca880a961f 0x10d42a54b298a0a 0x2dce2358b72972b 0x24d43a7854710c9) (w 0x4ac5bf4b998972 0x2e6e3df8b7296ff 0x2e7e09d850f0e21 0x2e025d0c2430cf9)) (q (w 0x2e0630886170bc6 0x1ef25d1c5eb0cf5 0xcdc30f47bd8796 0x12a43de84f88c3f) (w 0x2be23dec9a712fa 0x86a5d2c41d076e 0x155c2b94ba78476 0x2eae21386c49753))) (q (q (w 0x246048808b0d8d 0xf6e4d9871f07b5 0x18c2363ca3f0b81 0xad63118629056a) (w 0x253238fc4c11629 0x2c441bd494d80ee 0x152421d83da9623 0xf6a58ac4fd00a6)) (q (w 0x13f425f84bb00a6 0x2eb64be87bd09f2 0x12ec3a78b1509f1 0x161c49a89cb097e) (w 0x2174433886f15ba 0x197258ac46b080e 0x19a41768baf8c56 0x1c344d88bb186be)))))) (q (q (q (q (q (w 0x13e25d9c7590ea2 0x2eb64be8bad07d2 0x2eb438187ad1761 0x25841348bb30a92) (w 0x2bac1b8859d0b96 0x21a457c85c1083a 0x101c42f885d10ce 0xd724b0c5af10c2)) (q (w 0x18542ec82690cca 0x17662fb85cb07e2 0xe8401780250265 0x2c841538a84975b) (w 0x216c2de85e315ea 0xa9c0484a858666 0x844590828d05a2 0x108c54285c30c2a))) (q (q (w 0x167c1bd80ef175a 0x190432a864f0b3a 0xf7c4348a610c86 0x246199885b0656) (w 0x18ac32e83011701 0x1aac33489e30122 0x1fac25f84bb0bb2 0x1eb438f85470a92)) (q (w 0x25f438689a50ea2 0x13e43a487431396 0x217443389610796 0x21a4530840710be) (w 0x2c54235864510b2 0x190432188610b5e 0xd14590409190e6 0xf844b2867b0436)))) (q (q (q (w 0x17042e1864f0b3e 0x2c5404885df12d2 0x21a4530840710be 0x2eac2d7864310c2) (w 0xe2c08384ae8123 0xf3c1eb89b30d2a 0x12ec31484f90542 0x26944fe89cb097e)) (q (w 0x155c3dd8add0b0e 0x219c235809110da 0x1904435882710ba 0x190c430864510b2) (w 0x2464328b9910c6 0x24da077c05f0841 0x9ec34f438b87be 0x24443843cf84ee))) (q (q (w 0x17661fc8a968123 0x108232ac3b90839 0xfec308466987c2 0x1c7e2228a388d57) (w 0xdea3a8c36f15fd 0x21662ef8b71142a 0x210a42dc1e50c2d 0x1aac586484387f6)) (q (w 0x210e4218a9c926f 0x16e24b0c3f91411 0x142c4314a098402 0x28e6432809110e6) (w 0x17042e183e10435 0x2a162ef8b2915c2 0x1efe1be87bf0951 0x108a54bc7370f2d))))) (q (q (q (q (w 0x2bd61be8ae1812a 0x254425484270f92 0x252c3a787370a96 0x28fc542886f126a) (w 0x28e4203885f172e 0x2e4c23588650122 0x17a455e4a8590c6 0xf5c34e4aff86ea)) (q (w 0xe0c061871b16ae 0x12ac2548629003e 0x1cdc3a38a73143a 0x21ac2ab894b15ba) (w 0x219c542886d172e 0x142451c882710ba 0x11ac43280910a0e 0x2192061c8631726))) (q (q (w 0x13043f5809116ba 0x21944318b930186 0x30e1c984228123 0x1efa1c1c46b0955) (w 0x12a23dfc42308d6 0x273425747eb88d6 0x2a1c55d482789f2 0x28e6235882690cf)) (q (w 0x21c2542c1710121 0x1efa58ac09109a6 0x172c30a8a87012a 0x278c1ae866f04d2) (w 0x11ac3de87030f5a 0x266425c8b1510c2 0x101c42f8091173a 0x21cc431851310d2)))) (q (q (q (w 0xc5a3deca851016 0x2e5c57c47bf8df6 0x154c29783f906de 0x21a45ce89990f7a) (w 0x2445c8840710be 0x191455d47bd950a 0x24443781771246 0x202e438809109ca)) (q (w 0x1964341832b0f69 0x17a430a861104d2 0x26642708aa3131a 0x2443de8869173a) (w 0x248e438840710be 0xdbc1db8b711609 0x202e491880a93c7 0x19140ba817710cd))) (q (q (w 0x2aea433c8710122 0x19743228a0302fe 0x185c33885eb04d2 0x154c4c6859d0c22) (w 0x21a45ce89991016 0x217c43387bd0122 0x2192048c871080e 0x1a3404844078d26)) (q (w 0x4f43a047bd90e6 0x15342f286788e83 0x242405caa30cb2 0x194433c48678d22) (w 0xf4459587c690e7 0x219e433886e9247 0xe145b985570f55 0x165c405886b10da))))))) (q (q (q (q (q (q (w 0x17a443086110b1a 0x21a425c8aa309a6 0x19740bb8a029017 0x184430b85eb0ce2) (w 0x154c4c68a858b3a 0x217c43188691016 0x1ef40488871080e 0x182433c480b90ce)) (q (w 0x2c5639487789577 0x21842a2886d0f8e 0x21ac321867914ae 0x109c42f86330c82) (w 0x21c4434812b0a3a 0x218c3de88671016 0xc5a203c091080e 0x1a4443745458d52))) (q (q (w 0xdec20086109017 0x218e349809090bf 0x8f4433c1770519 0x18440f486590d06) (w 0x1a4443785e90c2a 0x1384551898d0886 0x2194203809110d2 0x21b643887bd10c6)) (q (w 0x26343488a8510dd 0x244436855310d2 0x21c443188650f7a 0x1ef4226880a8f7b) (w 0x218c43284070122 0x101e34d87a08123 0x19e43dec6590c21 0x90433d480b8bd2)))) (q (q (q (w 0x21b609e84fc90c7 0x2a1634c86d3040d 0x3a2587c50b161d 0x49c24482b9017e) (w 0x56427e81d9045e 0x25f41ad835d02b6 0x1d643a7870d0d86 0x122436740bf8662)) (q (w 0x5640ec822f07e6 0x51441640e982b6 0x8be10a8328824f 0x49a15cc3370cdd) (w 0x8641944127828e 0x14340b7880c87e7 0x130443d44898f96 0x1b3e08481150fda))) (q (q (w 0x19b2590c3d110f9 0x2ca619d835b0576 0x2cae135826d0d31 0x2d5e19989671709) (w 0x13ee2a4897f09f5 0x2d7619682f506b5 0x2dc6135826d0329 0x2e0619382c10651)) (q (w 0x2c7e49a8331163d 0x220c007800d1059 0xa1c1314b918012 0x2e5e10a83269727) (w 0x15fe2bf860f04c9 0x2e6653781cf04cd 0x99a5d5c2c10cf9 0x2dfc5514bad8062))))) (q (q (q (q (w 0xa1c1324b7f89b6 0x2ece05284229763 0x29e45b949ff93fe 0x2bb45b94a79870a) (w 0x27342544aed88d6 0x5344164bb58a06 0xfec1f14bb7829e 0x2e425dcc5c90b86)) (q (w 0x1cdc1c14b919106 0xfe45524bbb9296 0x222a552c4210846 0x29744454bbd8c82) (w 0x73a5e0c4c1177f 0x90433f4bc38b12 0x78c0e74bc5847a 0x2f260e08260978f))) (q (q (w 0x36619380d90645 0x2cba5e5c23d0c29 0x2a4c2ba4b2f8eca 0x8fc0384bcd8eea) (w 0x2f46224841c979f 0x188a5e9c5cb0b69 0xb1415547918f22 0x67414089ea97ab)) (q (w 0x2f66371825097af 0x23e25e6c1ab1799 0x259c1ae4bdb8e7e 0x1a14179899e97bb) (w 0x2f7e1608352933f 0xd7a4cfc331133d 0x3540c84be19342 0x73c0ce822097c7)))) (q (q (q (w 0x2e640318a2d1732 0xbcc4d0835a97cb 0x285a5f3c6850662 0x84c5b74be98452) (w 0x63c0c6826697d7 0xe540338b9897db 0x2f821cac4230842 0xa7c16d4bef85e6)) (q (w 0x2fce0fe824e97e3 0x1f5a5fac33106b9 0x9c413788f508a2 0x2f9e0818be697ef) (w 0x17025fcc1b504a5 0x15e25d3c5c9174e 0x6bc50b4bfb86fa 0x155c3114bfd836e))) (q (q (w 0x300614f862697ff 0x1a622e2ca3f0b89 0x16342ba46d38da6 0x30161fe845e9807) (w 0x2c2a603c6e3049d 0x1b641274b0b84e2 0xda42b08a168db3 0x15b430889049813)) (q (w 0x1b9416d4c0b8ad6 0x19d41664c0d8e06 0x303e12185f4859b 0x25c2608c26f1709) (w 0x1a2609c1190226 0x2d9c192406983e6 0x14005811e96cf 0x305e0da88f0982b)))))) (q (q (q (q (q (w 0x108a53bc39314ed 0x30662248b0d0772 0x2fba60dc4490741 0x9bc60ec6850206) (w 0x5dc0ba87d51572 0x27e260fc53712aa 0x17bc33f4c218142 0x308e32288e88bdf)) (q (w 0x19044744c258a6e 0x266c60f81b5156a 0x21f260fc537184a 0x155c2da4c239846) (w 0x2ab2613c1fd184b 0x267a556c1190226 0x155c472499f853e 0x11342ce8b349853))) (q (q (w 0xee41d04b3592aa 0x30b61db83a09857 0xdc4270852f0aa5 0x23a432083a106de) (w 0x307c4c781970846 0x14dc4aa81711322 0x65c211802f0cbe 0x14dc4c88c1f131e)) (q (w 0xe843208abc985f 0xdbc1ba852107f6 0x2ac4194821507ca 0x26240b28421133e) (w 0x2ab44cd80f9185e 0x263c211802f17c6 0x20540ba8ab91322 0x2adc29b895502e2)))) (q (q (q (w 0x1c0a556c197183e 0x2f9c1ad81ab0de6 0x1bce17986850662 0xd7c38187711455) (w 0x7cc10a826911ca 0xc455a826704ca 0x1bcc55889b91842 0x5c440a868505e6)) (q (w 0x108c4aa81751572 0x4d40cb84210796 0x14dc4c78aad02d6 0x1bce60f8ab71322) (w 0xfec149867f1085 0xf940f2864507f2 0xc7410a820905d6 0xc41338265063e))) (q (q (w 0x10844dc8c210726 0x185a5f3c16b0846 0x2afc4748589166a 0x2fd4134827d04ca) (w 0x2ac421187d50d0a 0x2f9c0a88007102a 0x65c0bb86f310fa 0x5ac4aa8171133a)) (q (w 0x264429b898f155a 0x170a59acc1f156e 0x14bc4b4829314d6 0xf9413189550aa6) (w 0xdbc1b883b70aaa 0x2ad41d08c2b0af2 0x99c53781ab038e 0x24ec3af831703e6))))) (q (q (q (q (w 0xcc40038b350e06 0x21f45f38ab102a2 0x2ab40b581350de6 0x5c440a8177133a) (w 0x108c1be842112aa 0x307c4c78197156e 0x3052379c9910a6e 0x19c0b5826705d2)) (q (w 0x263c21086f300ca 0x65c60f8ab71322 0x1bce4aa81750a6e 0x2ae40d58c1d1845) (w 0x113455f827d02ea 0x5dc3ea81970de6 0x2392556c9550a6e 0x2ac43c582151522))) (q (q (w 0x23ac1af899f0e12 0x266c319810305e6 0x205434286450cba 0x109c0ba8ab902e2) (w 0x9f42a8899d1332 0x7a40f287d5157e 0x5dc13382350526 0x9944aa86f3089a)) (q (w 0x263c0cb8ab7155a 0x23a44c88537183e 0x1b450b46f38a6e 0x155c312406b80d6) (w 0x263e2ce861080db 0x26462e183fb0b91 0xca50bc3850821 0x305c43f4aad8736)))) (q (q (q (w 0x2cd61a088169563 0x170a5cac68f1729 0x1a4448f4be78bc6 0x154c0b0852e982f) (w 0x24441c28412983b 0x1a3c3a94c1f918a 0x170c60783268ea7 0x29fc3664c0f9322)) (q (w 0x1b5a611c33314ff 0x20f2101c2030d36 0x222236bc00d0012 0x30be21384390c2a) (w 0x21f2404c809081d 0x1745a04c318a1a 0x22325a0c26304c2 0x30ce28285130cfe))) (q (q (w 0xc9a61ac213031d 0x3645a04c37829e 0x30ee1048c39864e 0xd0428987b31515) (w 0x19ec24d863c8f67 0x283261fc67f187b 0x2836309861707fe 0x3106084814d02d5)) (q (w 0x2ee2621c2a90649 0xb1c1914c4594c6 0x7940f08260988f 0x179c61e8b869893) (w 0xd245964c3d8692 0x1ba6374863c9897 0x3136133820d1459 0x170a5ebc5eb17ad))))))))) (q (q (q (q (q (q (q (q (w 0xc9a106c20d0bce 0x311a627c20914da 0x1ba431d4c47857e 0x10dc22088c48dd3) (w 0x142c286882498a3 0x53c0a6884098a7 0x4ac30b4c55912e 0x225c286880e98af)) (q (w 0x316e2e58c3298b3 0x73a62ec5df0c25 0x98c130809f03c2 0x318607f803698bf) (w 0x103a631c3d10819 0x27c0b54c6587a2 0x5aa634c11b18cf 0x23aa015c11b0056))) (q (q (w 0x314e62988150a32 0x2212399c7330705 0xf342314c6b8aae 0x10042f8446387a6) (w 0x31b61a283228be3 0x1722637c2151771 0xdc42974c71842a 0x314c4f84c7386de)) (q (w 0x19ec2f8867c93e3 0x31d60e482648be3 0x992606cc0d06b1 0x14a263bc027005a) (w 0x126c29283fd131a 0x31ee0f2861298f3 0x31f6132805f0441 0x10441d980150071)))) (q (q (q (w 0x5621b80b10a96 0xe62ef8a7d14ad 0x14a2058c59d0c31 0x31e433f43b387fa) (w 0x1ca42074a7d8cf6 0x31e629c83d11296 0x19ea63fc07704c5 0x283a640c635068a)) (q (w 0x154a641cc4712ba 0x177c33d4c858256 0x322631a8678990f 0x13fa645c6e30e71) (w 0x11641bd4c8d87a2 0x32463b18572991f 0x175a3c8c7910ae5 0x2c3a2ebc6890b9a))) (q (q (w 0x16d2587c53d12aa 0x1b841294c9383fa 0x113c04b84208dc3 0x260e3498982992b) (w 0x274e34982f313a5 0x24f62ab893d0d0d 0xca2d6c3bf0b59 0x325e04f8119038a)) (q (w 0x326640184c111ed 0xf4448d4c9b91b2 0x1fc426088b6993b 0x23cc26087fe993f) (w 0x328e02f82609943 0x258a1cac09d0729 0x328c1324963842e 0xe0c54b86289947))))) (q (q (q (q (w 0x78c1324a9788d6 0xdbc60c4ca583d2 0xdbc1f2892c9833 0x32a62cf8a0c994f) (w 0xaa40b5825d0651 0x2644f34cab8226 0x12b41c289dc93cf 0x84c5f14cad8956)) (q (w 0x21e2657c325064e 0x20b2658c889086a 0x2982659c1090216 0x15a45314a618ad2) (w 0x15762b4855c94c7 0x1e72379c4a10de5 0x126c166479d8482 0x123e06d848e859b))) (q (q (w 0x2f0a609c11d1825 0x19245de4bc38062 0x32ce0868cb2996b 0x2a425c2c68d1709) (w 0x44c3674a918d12 0x212e007884a8d9f 0x2a2a65bc449131d 0x14dc1c14a8b8d12)) (q (w 0x2f5e0d28bd68707 0x2dca3e3c5390f8d 0xef44f14b738a72 0x30260c58c0893c7) (w 0x30f25c7c68f171d 0x1a4c1ad4c3d8346 0xf6e1b283da9973 0xe525cdc5391735)))) (q (q (q (w 0x12545524395800a 0x80e0c38202954b 0x2b42654c19d1951 0x14ec1c34ad18a72) (w 0x25ee344897a870f 0x2bb22eac5650ba9 0x14dc5da4aed8a72 0x209e29b8826976b)) (q (w 0x2ca227dc53109f5 0x6145fe4b298d1a 0x1ece34887b297fb 0x2cc265dc6930b0d) (w 0x14d45ca4b318a76 0x5629a8014972b 0x2e3a3f5c5370fd5 0x1a345ab45358a6a))) (q (q (w 0x2e3e3468c1096af 0x2faa552c92b1549 0x1a445854beb8016 0x2b1629c8ac49617) (w 0x29e25bbc36f16ed 0x14ec4914a798a76 0x304605289fe9247 0x308a300c68d0c01)) (q (w 0x9f43d94c238d1a 0x28e629b8a388f67 0x2fa5a5c53b1695 0x20420840bf827a) (w 0x32f62998385086e 0x15d265fc585147d 0x143db4cc18aae 0xc42c08bc68f6f)))))) (q (q (q (q (q (w 0x232421b87e28b03 0x1f1421b88109987 0x331e11d8220998b 0x16aa664c5bd00ce) (w 0x328c6634ccb8c8a 0xe142bb4cc784c2 0x2a6460d8aaa999b 0x15ac2b686129837)) (q (w 0x23241c28914999f 0x67c32481cc99a3 0x71c0de89ea839b 0x335665383a099a7) (w 0x19c34b4cd79822 0xdf41e58bb499b3 0x18c5a04cdb8842 0x1704033821a99bb))) (q (q (w 0x2d942c94cdf8b86 0x338e0508a7699c3 0x3396089811917d9 0x339e3eb84391175) (w 0x289a156c2ad05d5 0x269c1c14ce98146 0xecc33e4ceb8e9e 0x26442fa43b393ee)) (q (w 0x3c5f645f58b86 0x71408c82ea99db 0x34007876a99df 0x1a5a678c9090012) (w 0x5aa679c00507c2 0xe0c4664cf58226 0xf442dc4cf791ba 0x33ee30685c099f3)))) (q (q (q (w 0x11267ec2151871 0x34c1924045878e 0x33fe2f5867e81a7 0x2e8a680c46b0c45) (w 0x912681c5eb0dd2 0x3c0c9407380e6 0x34162b48009001a 0x632683c2a51095)) (q (w 0x144c4744d09801e 0x8a45c54d0b9046 0x1560c380551717 0xb4237fc6c90dfd) (w 0x1092168c4930922 0x1952526c0a3149a 0x2e9232ac5a9077e 0x3940354d0d8aa2))) (q (q (w 0x38e0ad815901c6 0x39654587891521 0x99a0adc78b1521 0xf3c38d4789811e) (w 0x157c247867c9a1f 0x157e6238b2c891f 0x170a688c2a90645 0x1972689c5f50482)) (q (w 0xc92166c2cd0a9a 0x9f44bd4d15868a 0x200c3218ab892f7 0x2f863428be09a2f) (w 0x346608981190fd1 0x1fec006800f0fd1 0x1e1268dc7fb0012 0x2404007800d0012))))) (q (q (q (q (w 0x347e10480d89a3b 0x34860078009031d 0x3c00680091051 0x6d443c4d23917e) (w 0x139c32e4d259182 0x34a62ab88e29a4f 0x34ae45d83d111b9 0x6d46498a7505b5)) (q (w 0x2d0a53ac29f0aae 0x76c2ca83ed0906 0x16e431486250756 0x29d412785750af2) (w 0x1d944c9855703fa 0x1b9c50e86eb14ce 0x1b9e0da829f05b6 0x221a039c22300e5))) (q (q (w 0x20f2111c87503fa 0x2d0e3b488410a1a 0x3400780091081 0xa411082629a5b) (w 0x319443c4d2f800a 0x23bc6964c65910e 0x3c004874c9a5b 0x2fc2698c8fd001a)) (q (w 0xf2c2db4d33836a 0x301c3664d358b96 0x222c0da8912980f 0x34e634486869a6f) (w 0x2fa269dc68b14b5 0x2fa6129824f009a 0xb8269ec27106b9 0x35060608d3f853a)))) (q (q (q (w 0x350e4c1863513a1 0x30026a2c73719ed 0xf444874c0188d6 0x351e208840f070a) (w 0x255c44381b5121d 0x1a4448e4d4984a6 0xc041818d229a97 0x2e4e0498b929a9b)) (q (w 0x9923dfc7bf09fd 0x145438c4d4f837e 0x2c5e19d8b169aa3 0x1c6a103c04d040d) (w 0x94a28ac5170a2a 0x3542103c24f040e 0x740dd4d518a2e 0x176e1fa85da8377))) (q (q (w 0x15226a9ca670b69 0x2741314d558a16 0x28c0e282649aaf 0x356e0f98d529ab3) (w 0x35762e68d531a71 0x20e22a2c5450d99 0x18a26afc2850502 0x4d44e24d6188e6)) (q (w 0x28c418a80f91ac7 0x359614f86e51276 0x5aa6b3c16d1565 0x35940cb4d69826a) (w 0x1a341ad8703126a 0x25526b2c87b0666 0x359c5728d6b82ea 0x1fcc14f83330d1a))))))) (q (q (q (q (q (q (w 0x21ec4498d6505e6 0x19bc2d884fe9acb 0x1a242208d548b63 0x359e5598ae49aab) (w 0x31726b6c5131195 0xf0430b4d6f8b36 0xa45e343c1878e 0x35ce4cc85529ae3)) (q (w 0x18c26bac50d10d9 0x1b4434c4d778906 0xc0c2cf865c8da3 0x35ee2ce8c569af3) (w 0x1b346bec17112a9 0xbcc1ad8d7f8e1a 0x360643d816d0fe6 0x360e34981711199))) (q (q (w 0x35fc1af4d819b02 0x1fcc1798d8304d2 0x10dc029840e9aff 0x2940f988b715ce) (w 0x1a54132826100ee 0x9e45f886990356 0x1bbc39480fb01fe 0x1b344a58ae913a6)) (q (w 0x5bc4aa88cd0fa6 0x20dc46788a702e2 0x1fcc6bf829f05e6 0xcbc6c1887b02da) (w 0x35fe4498d81065a 0x24d26c0c4410c09 0x9a45fa870312aa 0x224c0ba88cd0d26)))) (q (q (q (w 0x271a6c1cd7f1026 0x3616381893b1566 0x1fcc43d82f306ae 0x35fc40983311b06) (w 0x359a6c1c2691126 0x21ec0ba8955053e 0x224c6bf88130662 0xd440cf81ce9acf)) (q (w 0x331e1218cc71a5e 0x1fcc1798d8506b5 0x204c198887b1ace 0x184a6b3c8931afe) (w 0x331a6c2c6730c9e 0x19046c2867914ae 0x361611b8350998f 0x19f431986511909))) (q (q (w 0x233446c88d7198e 0x236c46886930d22 0x359c6c18d7f1aca 0x35fe14f8ae4998f) (w 0xd5c381893b138d 0xcc413487f305e6 0x204c5598d7b02ea 0x235c291898d0a3a)) (q (w 0x1a4c34888cd11b2 0x21ec44988d11ace 0x2ace6638d6511b6 0x1082663c16f0fa5) (w 0x1b12602c92d180a 0x9c43004d658a1a 0xbcc0b987f29acf 0xccc5c7835b0fa6))))) (q (q (q (q (w 0x360e34686cd0e1a 0x15d42bc83ab0b29 0xa746a08ae49b0f 0x236a14ec6cd0dde) (w 0x21ec44989551b06 0x30326a0cab310c2 0x6d4199868d053e 0x360e0bb87d2981b)) (q (w 0x24ec5144d8984de 0x7f419987a50e06 0xbcc0ba87f29b17 0x362446d8c0d1b1b) (w 0xccc514887a981b 0x28a63d287031276 0x6540d4862f0c49 0x30434e869b0eba))) (q (q (w 0x2fc451881b3035a 0x7ec0fa89c7053e 0x1b9449d878f1452 0x233c45387a50e06) (w 0x16bc199887b106e 0x21ec6c48c0d1b1a 0x36346c5475d91b6 0x35043ae88d51b12)) (q (w 0x236c559886110f6 0x7f453f475d9126 0x29fe09f88ca9453 0x9c42c68c5d11ad) (w 0x7c129857704d2 0x7d40ca869b002e 0xc4c17088d503f6 0xbc4177829f1452)))) (q (q (q (w 0x1b8c3778a931a66 0x1b343dd829d0dea 0x20dc46788a715ba 0x6d4466869312aa) (w 0x2acc430889310f6 0x9241ac429d8eba 0x34ce319871e981b 0x35063128d770c51)) (q (w 0x1a7c38787a30352 0xbc41778d778d32 0x362c60682da9b17 0x1c34377831303ea) (w 0x2b7436686f5143a 0x20dc467829f1452 0x2acc430887b1126 0x1a4c4aa875d0cbe))) (q (q (w 0x2b5a14ec29d119a 0x18c446584870916 0x5c34d80c50c4e 0x94c3d181fb061e) (w 0xd540ca869f049e 0xa7c5f882e105e2 0x1b3450e86e30dde 0x233c45381b515ba)) (q (w 0x1a4c4aa865f106e 0x2b5e196832f119a 0xb6c1aa8bf31b15 0x232a5f9c29f065e) (w 0x29fc34d4c0d8282 0x6a40fe8ae7181a 0x1a7c38787a31a82 0x6cc0d681950d32)))))) (q (q (q (q (q (w 0x287437186ef17e6 0x2b5c14f8add0d9a 0x197c41b88cf114e 0xcbc466869312aa) (w 0x21ec449829d065a 0x6a63ae8ab310c2 0x18520d6c1f5049d 0x5c440941f58bbe)) (q (w 0x185a387c331053b 0x6d4511475d889a 0xd5c38186e517e2 0x1c3c43d88611b12) (w 0x2acc43d88931b1a 0x167c41c41a98352 0x1b2c39e84c88e1f 0x8d412085c68993))) (q (q (w 0x185c2f68b7c8d97 0x115464745ed8c2a 0xc4a2f6c5ed0e7b 0xa2441c489383fa) (w 0x191446c4a7f8516 0x19ea56bc1a91567 0x18a25bec2c9058e 0x28fc5234bf38aae)) (q (w 0x323e28688ca981b 0x3626282832b0d05 0x177222cc4591501 0xfb42ee4b5396a6) (w 0x116622c8b509b17 0x155c56e8a730b71 0x1a7c3b78d8696a3 0x204c0bd87f29b1b)))) (q (q (q (w 0x36460b687f29b1f 0x2ce26c9c5a106f5 0x56c3844d9593c6 0x365e040825082b7) (w 0xf6a6ccc7a710f9 0x10dc463405380a6 0x8dc1a943db8a92 0x24726cdc3250652)) (q (w 0x28c1324b339666 0x2b0e56188f49b3b 0x367e1b18367095d 0x6ac12682650121) (w 0x31d2126c26900ee 0x12e46cc4c758146 0x12ec21e871a9b43 0x9e41af443d897e))) (q (q (w 0x1bfc1a14da385e2 0x1bfe23589d88687 0x20426d2c4b90265 0x8543c44da78682) (w 0x90c11e896a8f13 0x12fc21789ae9b53 0x28c1334dab86fe 0xf6e1ed87e09b5b)) (q (w 0xf6c41185191241 0xf1e1e380429b5f 0x31443e884350fbd 0x1524220891c98a3) (w 0x24d438189fa9b63 0x36d634488f49b67 0x1f0a6dbc4371171 0x185a6dcc7cb05e6))))) (q (q (q (q (w 0x36ee228859f0516 0x9fe104827f04c5 0x9926deca331115 0x1ed20dec283037a) (w 0x34690428384e2 0x26a60da89a89a43 0x36fe0da83851279 0x287a6e0c4351271)) (q (w 0x33fa6e1c26f0102 0x9bc3f04dc58692 0x3da6e4c35d1b8f 0x1f5207bc0cd093a) (w 0x247a24ec7e30a16 0x251a6e5c8210682 0x1df24b9c53512e6 0x1a4c4664dcd8d2a))) (q (q (w 0x6d43708a169b9f 0x271c37b8c008dc3 0x33fe1a78cfe8def 0x106221ec69f0879) (w 0xfa427f4419826a 0x142456e86c51396 0xd6c4a38dca9ba3 0x346838d149b97)) (q (w 0x375613787ca9ba7 0x24626ebc5090d6d 0xfa40294a35946a 0x1b7e36f825480a7) (w 0x19aa6ecc3310f89 0x1a441414ddb8576 0x377621a8a708507 0x50e00186bd0285)))) (q (q (q (w 0x1bfa35eccbd1225 0x1bfe46c88230a1a 0x33326efc10b0335 0x11ac5634ccd836a) (w 0x378e1c285789bc3 0x379625f842f1271 0x34004800f0eb5 0xa7c23586289bcf)) (q (w 0x2c7e3498b1e9bd3 0x213448188b10d6d 0x184c1218a0c9bd7 0x4fc0a0869a9bdb) (w 0x37c623287109bdf 0x34826f9c5e91611 0x37de0f48df5846a 0x16e26fcc1b51981))) (q (q (w 0x2462590c5571642 0x247a6fdc8a103fa 0x245a6fec68f0d16 0x1f4a6ffc89f03fa) (w 0x3c36b4e018102 0x379e4828de68daf 0x1b5a701c3851221 0x58433f46d791c2)) (q (w 0x231c21b87e09c0b 0xf6c28589209c0f 0x201426088da87b7 0x231c21a891c9c13) (w 0x13043fe4e0b8a92 0x1f8435e88d89c1b 0x337e2ef8cde8d7b 0x13b21edc3db11d1)))))))) (q (q (q (q (q (q (q (w 0x126c31f44ed86ea 0x10fc262871a9c1f 0x8642e44e118876 0x340048d089c27) (w 0x218e43185f09a13 0x2a4262ccc591129 0x17343d74e158882 0x1f846c0891c9c2f)) (q (w 0x330c28c8cc49c33 0x200426088d69c37 0x1f9426088129c3b 0x388624f837a9c3f) (w 0x388e3f08081118d 0x2a7a712c09b02d5 0x7bc0224a9f87f2 0x3de16780f6808b))) (q (q (w 0x285a167c10d1a31 0x14e46314a178a76 0x34662988d7498c7 0x251a069c0d501a5) (w 0x14c46aa49478d22 0x27ae66789ea9aab 0x340a670c56319c1 0x61c5c54d038346)) (q (w 0x32ae0a68caa9717 0x176a6bac3711af5 0x15945a945db8aca 0x351e29b8d4696a7) (w 0x25ca2f6c1a50bd9 0x14cc6d849738d26 0x14c629887329af7 0x36ba29dc53b1b7d)))) (q (q (q (w 0x14e464645338a66 0x14de29b8a968a73 0x17b2399c68914e1 0x1af446345ed8512) (w 0x29c621b840e8d7b 0x1f1254bc437142d 0x3482646c7d50a1a 0x6ac1754daf8476)) (q (w 0x36fe2e688f29b63 0x209230cc58d0c31 0x7341754e27827a 0x10e450b41cd8582) (w 0x244c71188c70583 0x367c4534e298fc2 0x38ae12185f49b3f 0x38b640e813d11c5))) (q (q (w 0x10a717c2a90321 0x27467943c18782 0x16442c786b69c63 0x38ce220849c8d6f) (w 0x1082521ca4304c5 0x38de2e28e3584b2 0x23a263ecc7d04c1 0x173470c4e398a1a)) (q (w 0x386648e89211232 0xc8271dc435142d 0x99c14982e3068e 0x26410989e714de) (w 0x32ac1754e3d829e 0x27d2655c2a90226 0x98c2e284210482 0x38fe10b83e1013a))))) (q (q (q (q (w 0x374a075c0eb0265 0x14c2720c3270692 0x83c6e945318a1a 0x172c3404dd39c82) (w 0x7cc1958a1e8d03 0x63a50fc329064a 0x390619383250552 0x53c0a681490ed1)) (q (w 0x1b6636c835c9c87 0x39160a7814d0eb5 0x3902723c50d0a69 0x1aa45214e498696) (w 0x392e1958b7a9487 0x16d404583cb00d1 0x37742ab88c70e7e 0x386448c806f0b9a))) (q (q (w 0x29cc19588230296 0x2b74141892f0f0e 0x9c44898921126a 0x173c5bc4069923a) (w 0x24642ab85b51a82 0xadc14a81f30432 0xcac4a38325064e 0xa0c3818a73143a)) (q (w 0x241c428893515ba 0x1a432f8dd303a2 0x247443889131212 0xa0c1958e4080d3) (w 0x1a648e887100d2 0x12142c8858f1bad 0x11044a886070d8a 0x1be49a87870e9e)))) (q (q (q (w 0x1bc045c16f0fc1 0x241c459885111d2 0x208c141832d065e 0x247413888a1163e) (w 0x1a6034891310e2 0x3e40868c9b0a61 0x14f432589bf11b2 0x5bc71e406f80d2)) (q (w 0x1a40378823137e 0x9ec2ea406f91d2 0x11fc49783410cde 0xabc68a84f91242) (w 0x6f42108cf10796 0x231c3f0809704fe 0x14d42138441087e 0x214428685870d8a))) (q (q (w 0x24d43d6874f1166 0x37a0a5c94b0e8e 0x11ac23088d9022e 0x33c41e580ed09f2) (w 0x25c13f81bd0842 0x14d43f08427118e 0x24842858d550d8a 0x24740a588231c92)) (q (w 0x24d43a7876b0552 0x1bc474894b0e8e 0xac4687406f80d2 0x3744572843f08fe) (w 0x359468c835b0b0e 0xcc42868b1f027a 0x252c3a389350e06 0x1f8464d895081db)))))) (q (q (q (q (q (w 0x1d3c29e816f02da 0x23a40768823126a 0x214445989071142 0x2474034809d12b6) (w 0x141c35b411780de 0x10d429a86070a12 0xcbc1968117118e 0x241c45988510f6a)) (q (w 0x244c49a87870e9e 0x23a403788a1123a 0x45c13e808a822f 0x214447480ed1046) (w 0x1bc45089071166 0x376c1ad406f923a 0x52e04c895a822f 0x1a40dec1131389))) (q (q (w 0x12ba034c06f0ed6 0x12ec2778ac9002e 0xe1450b8b070a6a 0x231c21a8dc11bca) (w 0x241c42888e900d2 0x2364037876b017a 0x1cdc39489350e9e 0x192c48e89131296)) (q (w 0x208a037c14f00d3 0x214447480ed028e 0x1bc45089071166 0x1daa037c91d00d2) (w 0xac6034806f029a 0x214407681451045 0x23a445089071166 0x1a4037876b123a)))) (q (q (q (w 0x53c3b540698562 0x62c314406f829a 0x19c07742b18312 0x73650781cc81df) (w 0xdea298c46b17e5 0x8dc68145d595c6 0x2a7235bccdf148e 0x10741b7837707f6)) (q (w 0x11142ea4ae3960a 0x8dc66f4bf386ea 0x6445b34d0f948e 0xb161628baa9a33) (w 0x2eae1db83bb0265 0x262a6aac71f0839 0x1d7c5fd4dd38f4e 0x36de6db87d497f7))) (q (q (w 0x375e032805d0d2d 0xe0a6edc55719f1 0x5ac07c810d1936 0x14f446c86bd0136) (w 0x1a1c4d287270c96 0x21c43b588e90f76 0x326c2868cba8d7b 0x5bc0b9895b1046)) (q (w 0x23a429e86bd0112 0x326c5dd46bd8ed6 0x26f446c80f9021a 0x14f43b586bd0296) (w 0xbb46d846bd91d2 0x7cc1ad825512b7 0xaa472083290656 0x1adc51a49bd8016))))) (q (q (q (q (w 0x9bc5c782511242 0x1bfa5ddc8a110e2 0x5bc411813d0c96 0x26f44508bbb0fc2) (w 0x24d436687030dc6 0x1dc4748069147e 0x21c435e811302d6 0x10441d48ac88dff)) (q (w 0x1ca42838a7100fe 0x21444a586c51272 0x10dc48980bd120e 0x6f404988c70fc2) (w 0x44c0b580770dfe 0x37c20dec8e90d7a 0x5c40a846bd88de 0x26f64b38bf48dff))) (q (q (w 0x28b25ddc1e50525 0x2aca6d8c1c50146 0x2fb2559c64b0de6 0x26342a94ddd814a) (w 0x1f326f8c9551bcb 0x37661ad89311bb2 0xf2270cc2a916cd 0x1a146ec40418082)) (q (w 0x133426885d49bb3 0x210c2b589368bab 0x113426985d49087 0x38f637988d88bab) (w 0x1842724c2150519 0x37c2726c56b0ada 0x25542268e4d0baa 0xb9e17383289c9f)))) (q (q (q (w 0x2d52334c09b0cd1 0x39462698aa107fe 0x394e2e1831d0cfd 0x227a72ac3df1541) (w 0x25540b888211426 0x2074509889a9caf 0x318272cc95502e2 0x5d46de40018002)) (q (w 0x5d46de8aca98c3 0x302a72dcab312aa 0x243440d87d90f66 0x2d6a72ec8e11202) (w 0x24744d8866f0b96 0xd0472d87b30e0a 0x208c68587e11466 0x1a140b8817502ee))) (q (q (w 0x2acc44588e912aa 0x39725adc9191242 0x5c40ba81771466 0x2d6c559888312aa) (w 0x1c0c5fd841e96b7 0x6d44ca89fb00ee 0x22243428a9910de 0xfec5aa486f9566)) (q (w 0x1f7c488855710de 0x21be4aa8177122e 0x2fb44e2814d17c9 0x2ecc1ca83970966) (w 0x2862259cab3014a 0x15d407d82970b22 0x155c5f7824f05b6 0x1f844898d370002))))))) (q (q (q (q (q (q (w 0x241c48c88031046 0x1ae444588511166 0x21c449986e50ebe 0x2a1c1af87030e0e) (w 0x393c6de886f0966 0x5c40bb864707ce 0x37c425c84d51542 0x2acc4aa8685131a)) (q (w 0x64848b5b01ce 0x12da259c99510e1 0x228226ac3970236 0x5ac09a814d16ae) (w 0x1dac08a84b70836 0x170c4b081f309aa 0x2a7448e827d167e 0x1c144d8866f0b96))) (q (q (w 0x1f844118e5b0682 0x19a43428df11242 0x5dc0b885530a0a 0x39c3238a3f12aa) (w 0x251443446698002 0xd4449981f3042a 0x9f433d87030b86 0x1f646f3852f1262)) (q (w 0x15b44418e4d11fa 0x15bc0d2837706f2 0x28fc33481a70342 0x5d40bb8dbd0c8e) (w 0x2acc4aa855302e2 0x12c420e452f8002 0x24244aa80e71caa 0x671e80010a5e)))) (q (q (q (w 0x5aa258c00507c9 0x106c56a852f982a 0x2acc20dcb0507ca 0x1ae60b384208cd3) (w 0xc9468a83491a41 0x25a435b8a470b42 0x38b444d470786e6 0x238c4358501143e)) (q (w 0x2fe43e445018d0a 0x222a3e4cab30f96 0x25f428087c90966 0x2a1c1af87031266) (w 0x118423c80dd0e0e 0x36f463984b70aba 0xf2c03b816902ce 0x14140b881770c8e))) (q (q (w 0x2ecc582841d0846 0x1a14268838f0aa6 0x39c1b8836f1566 0x6000895502ea) (w 0x24b455b80771329 0x1f4c559899b1532 0x12ce4aa86f302ee 0x6379800111b1)) (q (w 0x222c4388d3717c1 0x9f407244d19566 0x14061a08a8a81cb 0x1c1e0008643032d) (w 0x25540ba83f90cd1 0x19a600086430e0e 0x12ce38384b315f1 0x18440f482351c91))))) (q (q (q (q (w 0x2b2a3e4c6150b86 0x177c4c483410f72 0x5dc34287c90b96 0x5c44098ab30352) (w 0x1b623dcc6f312aa 0x7cc10a8861036a 0xd0433785cb0b86 0x204c55981a90d0a)) (q (w 0x2e6236cc95502e2 0x2945d982150726 0x19dc19147d99566 0xb6c0f982950b86) (w 0x1f6443081b5049e 0x26c436c88db131a 0x1c0c38289330dca 0x1ee455f827d1262))) (q (q (w 0x1f4c17984b30cd2 0x2974511899d0352 0x1bcc3218a610c82 0x1c1c0bb80011566) (w 0x25540ba8d170a0a 0x8840ce8bc28967 0x140446d4669945a 0x140640988d511ae)) (q (w 0x6d41be8bb3156d 0x16342ab85750ae6 0x172c5848611156a 0x2afc3af89b10cde) (w 0x2b2c3d987030e0a 0x1c1c34285130682 0x1f4c0b888131196 0x266c17981770de6)))) (q (q (q (w 0x2bec0ba8ab91566 0x1d7e4aa80010966 0x190433c83fb1a19 0x2a8c3af88db0ca2) (w 0x1c1c379899d11aa 0x4259855315f6 0x1904580475f92aa 0x1d7c4aa899d0f73)) (q (w 0x2bec2a984db09c2 0x255400087070966 0x42a789548003 0x9f40ad89308967) (w 0x35820adc001084e 0x1a74381872d0f1e 0x4e41ad88a91076 0xcc407d80ff027a))) (q (q (w 0x1a1414f899f1426 0x11d425b41398de6 0x65c32180e68e0f 0x39c226891c81cf) (w 0x24620cbc00112aa 0x65c3f0892102b6 0x39c2278ab31b7a 0x486090800112aa)) (q (w 0x1f0c4008a330f65 0x20143fa87ff0fda 0x2acc0b881750fca 0x2554073844f089a) (w 0x4e2090c1210002 0x4f472c41398aae 0x5c4471881d1136 0x4e4450415b92aa)))))) (q (q (q (q (q (w 0x25540b889191046 0x4e6559888b02b6 0x16e20adc13d1425 0x1b427a8295151a) (w 0x155c3b8878f17fe 0xcac65789c4832f 0x1c0c4fd835b173a 0x4e426a8e45032e)) (q (w 0x1a144cc847d0922 0x268c5598dbd0aa2 0x153c09089410c56 0x113c3ef89170886) (w 0x2004323891111ce 0x2554073844d02ea 0x65c38144f58002 0x1f84489806f1262))) (q (q (w 0x113c09c891911d2 0x2acc0ba8dbd0c8e 0x135423e84f50c56 0x25044d189990922) (w 0x110c226854f0242 0x39c4aa80010aa2 0x23644aa81751006 0x84c5cc41218de6)) (q (w 0x65e32181208273 0x2afc46a897b1195 0x255422787d3089a 0x39c6be88130002) (w 0x2c4226ac1970de6 0x267426a88db131a 0x11342238121032e 0x255437980e70886)))) (q (q (q (w 0x2dac19441218002 0x3961a080e4832f 0x197226ac90506f5 0x6842b7856b060a) (w 0x8640c744f5834e 0x4845598b6b0652 0x181472b88888ebf 0x172c1af87090f16)) (q (w 0x2a545cc85c5150e 0x5440b3806307c2 0x4842138685026a 0x6a4000844f089a) (w 0x25540b88ab30de6 0x2a1c07c84d08b8b 0x48404d8e3f02d6 0x4073844f089a))) (q (q (w 0x1dac55989551b7a 0x2acc6de80e70b8a 0x17040d189f489a3 0x12dc24f84150c76) (w 0x5440b280cd01b6 0x1bcc0d4844d0242 0x15440b8854f1566 0x5aa066c9550002)) (q (w 0x171608d80db8142 0x45423a8291096d 0x39c2e284d10523 0x154455986f30352) (w 0x33223ac9550002 0x48407384751482 0x334484837a819b 0x111c22186470aba))))) (q (q (q (q (w 0x6a4000895501ce 0x56a066cab30de6 0x20b43b487e905e6 0x56e559883d1062) (w 0x1bcc0d486430199 0x45438340cd9566 0x8546898a5088eb 0x190c5598d3689a3)) (q (w 0x111c342851f0c8e 0x110c5ba841709a2 0x113409080cd0aba 0x18ee4aa800101ce) (w 0x5940ce8a050331 0x7cc60785f5029a 0x1c0c499863b049e 0x134428f8a8706be))) (q (q (w 0x2dd46de841707c2 0x1a142ae86430c8e 0x111c22784431566 0x39c0008955089a) (w 0x1b62066c0cd0242 0x288c46c89b114c2 0x9f449885130e0a 0x2afc3e9881305e6)) (q (w 0x1fcc43d88cb1312 0x11345598171019a 0x44aa80e7089e 0x3366b586f30242) (w 0x1c0c49d8a3b1141 0x113c2268e571bb2 0x25540b8800101ce 0x18ee559888a89a3)))) (q (q (q (w 0x10542e481f309a1 0x4d4520815108ea 0x36f40b889990aba 0x4728863b1566) (w 0x190c07381211346 0x255406684b31ad6 0x170c31c8d8489a3 0x48406686790cfe)) (q (w 0xf8423a815a8c77 0x5c44cc8d6b082a 0x4844d18e5101ce 0x12cc4aa80cd0002) (w 0x39c0b4899682b7 0x271404d821a8db3 0x56c2e486d902d6 0x13442e2863b0bce))) (q (q (w 0x40b889990aba 0x33409084b31346 0x3320adc95501ce 0x2472268c1211ca6) (w 0x245378a870c0a 0xd6c384878b00de 0x124433e832b068a 0x1a142e48415096e)) (q (w 0x2664227844d084e 0x190c7288ab31b7a 0x5940b38b871ad6 0x13442e589a30002) (w 0x255407380cd0aba 0x282c0c7463b8242 0x534268863b0b7a 0x4842ae8a4102ce)))))))))) (q (q (q (q (q (w 0x105423a44d181ce 0x419385c90ebe 0x39c2e281210aba 0x864148818e88eb) (w 0x56c26885c508ea 0x39c0008e511332 0x33409084b31346 0x18cc46c412192aa)) (q (w 0x1e2c30285cb0cf2 0xbcc4cc89310e12 0x35ac3f98ab310f6 0x113c3e9827d084e) (w 0x23444c6844d157e 0x111c06686f30242 0x1a144aa800101ce 0x23aa066c9350003))) (q (q (w 0x39e48d88c90a72 0x2472090ce2711d5 0xcdc3df415b8d12 0x1b7a148c001027a) (w 0x214a23ac001036a 0xff61fc86cb07fa 0x14e2259cdbf11e9 0x10d447344d19396)) (q (w 0xf4439f463b9172 0x1b2e2ef8b5e8d0b 0xd7a2c3c0010b0d 0x1a3449046d99b7a) (w 0x1bce6d388c88dbf 0x1f2a382c68d11d5 0x23e2383c7db036a 0x52463444b38966)))) (q (q (q (w 0x1d7e3468c168e13 0xd6c134832b1871 0x24440da88888ed3 0x37f46da88f88f1f) (w 0x1da63b4835e8f67 0x2a723ecc00113b1 0x214e4da85df14fa 0x13e2434c59f0c21)) (q (w 0x202600083d11012 0x152a254c0010951 0x42a3454b8002 0x21ae00089508a8f) (w 0x13f227fc00109fd 0x427c44fd8002 0x1526000854889f3 0x12ba256c0010959))) (q (q (w 0x425544af8002 0x140e00085028957 0x1042207c001081d 0x420644118002) (w 0x104e0008412881b 0x2b02437c001125d 0x457448718002 0x1b3600086cc925f)) (q (w 0x2b723ddc0010f75 0x44a549318002 0x1a1e0008686926b 0x2d8a49dc00115b1) (w 0x4573494b8002 0x187e000861e92a3 0x1fa4aac001130d 0x45b0407f8002))))) (q (q (q (q (w 0xf7600083dc92c3 0x24205fc001017d 0x43c640918002 0x25ee0008c1e8f1b) (w 0x24e2300c0010c01 0x461149398002 0x21b6000886c930f 0x24f22ebc0010bad)) (q (w 0x45c6493d8002 0x26560008cba9313 0x1b124cdc00113a5 0x463246c58002) (w 0x1ebe00087ae933b 0x1efa4cfc00115c9 0x469c47bf8002 0x27660008d5c93a7))) (q (q (w 0x28a22d8c0010b61 0x439949f58002 0x28160008d668e67 0x35923dac0010f69) (w 0x45a84a0b8002 0x287e0008c069427 0x1b824d4c0011351 0x412646e18002)) (q (w 0x28a60008dd0849b 0x382a2a2c0010a89 0x458f4a3b8002 0xa0e00082829517) (w 0x385a546c0011afd 0x46564a958002 0x29c60008a709567 0x2b7a1edc00107b5)))) (q (w 0x46cf4ab58002 0x2ae60008db2956f 0x3702034c00100d1 0x40764abf8002) (w 0x600081bc81db 0x2ce20dec7471269 0x113430a8af907f6 0x1583)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74961887142624318423302241),(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,3925385817382702776461946627167766142982955022),(21,118210855911559),(26,16617053857904989653505839888341221385),(27,3122240455364105195389349438561857214248787978),(28,1139543212648267957),(32,4706053881015717925517962442309766),(34,128103306305670),(41,262473514573408822846990909467),(42,247610677466957843638193053736),(52,74962256289190918019350625),(53,16616688715103144019930474951534026758),(54,1666395640982986802),(55,136351992471686),(57,321265438430319699119964784956359499186314),(63,12322888955985366491143),(69,16644284432),(72,1425454),(88,9187564045973885362352),(95,7160007532965636818155544122769437),(97,936862535436583047),(102,3383424),(105,103366643605651),(108,103366643761299),(109,113809789468807),(113,3166841946425577600608726120151796729356886022),(114,37783101309053563100700689),(115,104581381609634144050708506),(116,25942769225122153660684405521167855167062856146970),(117,65288783476244755810246792),(118,2596428233943016878787258321485853),(119,114363102224523),(123,134700644655253),(139,114859759356126424738529333),(144,1134992876326314011),(147,819741454247182390),(148,92918531571846),(149,1085492869623087313),(156,69520134529876093897367686),(161,163425615864559321056148537350),(165,968374536943911051),(173,136355549028477),(193,80273610948643),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,14905419600110310195234),(203,6973711533059496689810),(204,95117554827398),(205,99515601338502),(212,117660227911766),(214,11142099159290017587238),(221,10847144907794660253719),(222,2842752),(229,1035927981531660455),(230,467997858884264306003884032134),(231,1035927981128999046),(235,891425031278863905493223014470),(250,1139543212648169648),(257,163425616307353245215308726278),(258,2150183021712667094620374800023562),(259,747805852612901954708832616486),(262,1139539913509036205),(269,837765199746654346),(270,1053944579064430763),(271,1053937981860438154),(272,1053944578930204810),(273,8633913996085943459883),(279,1058448728716075162),(294,3288653839),(319,842269349196734606),(321,7583793199),(327,131953275027600),(328,37782326473734976247775261),(334,123709420126236),(341,100067639189650),(342,56221839838157080735432850),(344,24830951459),(346,13726043990878331764818),(348,114852675792881974466011165),(352,100949475365900790123339790),(354,139102986346675),(358,9187523507530797392056),(359,100615448510488),(360,7859263338288086687922),(371,842273747041992855),(380,74955503988154381854113816),(387,136351858475160),(388,8264988106420663017523),(417,2515266397298923014271456770277404),(438,14794739153262386675778),(449,1540281106246066198),(451,103375480398456633684475911),(453,1085496717980852429),(454,12027736550504451858438),(458,7933036814229268979851),(473,626471413208844988087312547984),(474,132506990485703),(480,8892123369431062618246),(483,1049431081818857606),(487,15089945614031377539106),(492,12175256455500821782538),(493,106394770402106483938426977),(494,454634856505781752285016908601761049657410),(505,1058448728715903115),(510,1085496717645291693),(515,13761568335255637671942),(518,1504246261309063238),(519,1504246261309063182),(520,1504246261309030414),(521,1504245711217672206),(524,102815746121755),(525,579420623591685243263486705816),(542,136129065463174158265326177157794008154129),(556,626470506366937860168507170961),(561,2028466291749516073564784185065478),(566,1026944424662892697),(569,12470404365078758055954),(570,4722830383870988599310),(580,6715051743127529766928),(583,9335169510015715664027),(590,1134986277444886544),(596,1540279456911474758),(597,1540279456911474710),(598,1540279456911376406),(599,1540278906820018198),(600,128656552321159),(601,9298240005718076661856),(612,247614909629780805311978291224),(616,15385066493217537122330),(618,1080980472493310064),(619,1121521666105204940),(627,1121521666105114777),(630,9150593986187239162008),(634,1121522215793639576),(636,1558296054712647754),(637,316941969902793787345656692762),(638,1558296054712647706),(639,1558296054712582170),(640,940910601039015845912944279638),(641,1558295504352788506),(650,123315045737123898500644930),(653,2515266406971510306941989988876316),(655,8301953677456122576942),(658,1139536064882999453),(661,138553499295900),(662,15235342503),(663,7896026203352466571403),(664,13651072556336153288754),(665,7140032177226189398194074076061783),(666,1585329197751697487),(667,3615971714397513334806),(668,12765628834750780792858),(669,38689574294818503111663663),(674,576493741612023834),(675,1585337444088905816),(676,1585337444088905808),(677,1585337444088873040),(684,1917155),(685,15705358563),(686,1859799),(687,846779546699481258),(703,8892380109248801398926),(704,128106460790951),(707,70375254491224),(713,1621353597059530792),(714,1621357445551554600),(722,1117024664621465800),(723,1117024664621465768),(724,1080992019110232232),(725,1117020816129196200),(726,1117024664621293736),(728,63145347830456800377835441619514777626),(738,118211392782471),(746,626470506145563418837789630671),(747,563012083009781840),(748,1026942225639629000),(749,307042076882487431396084695084),(750,13429788193594314162220),(758,1121528812594897041),(759,1139531665762648237),(760,9335151511563211866284),(761,76171219020335037466517712),(762,9298240006267967209642),(768,8389091376),(780,1085497266528452713),(783,940939013525417482114432458781),(792,1675407238955171892),(797,1080977166776877137),(798,136355885252788),(799,138554908508340),(810,8855486620551492485288),(820,579416089308092343225110610058),(832,1139544860908814445),(834,109412398870107956041179215),(835,3473536),(842,14351864145614343323654),(843,8486466158039661658246),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,229255959691314),(849,1896046233139953702),(850,1914088672417366058),(851,1544765462205054998),(852,3547451),(853,1085495067505434827),(854,3350793),(855,3186959),(858,3547409),(859,76473708761182573218447534),(860,114363102478491),(861,3547417),(862,2028456387020017684960776139390982),(864,3514653),(865,3547421),(866,70375254491216),(867,129758144544970),(868,14794739135668052885538),(869,1139543212648112304),(870,3539072),(871,680124364347875382),(872,10884029392041627942946),(873,11031603344631304355874),(874,1139544862318362829),(875,98967590600794),(876,11807033199947460640816),(879,16913465473),(880,255041945181199821217651351566),(881,3547439),(882,3383607),(883,2271894825910923660022378473644079),(884,1117027413601517748),(887,3547447),(888,113811266068650),(889,1135020366264647741),(890,3416379),(891,35062206468091818094813210),(892,1418692713071067178),(893,2842939),(894,13825130574),(895,1013412181142814858),(896,80273610948709),(898,16912490586),(899,8486322008206566809616),(900,968376735967191175),(902,3547457),(903,75264524651110567131840598),(904,2028448957264014187361744988487686),(905,3187015),(906,14647165200672710262850),(907,247615513981987629636415406086),(908,14942313105852063088706),(909,15052993570294320398402),(910,3252597),(911,1085492868750647503),(915,3481935),(916,3514703),(919,2810177),(921,563012083009585200),(923,3514711),(926,1085492868750647441),(927,13356005721448725102666),(928,227808473500905415388657066006),(931,3514715),(933,1630361895557636173),(934,1035908187906162790),(936,8671005660219488985293),(937,13577312604388730871887),(938,3514721),(939,3285353),(941,1080944184179867760),(942,1085495068646301872),(943,16913399937),(945,2941263),(946,3481959),(948,11806758476523108302904),(949,136349240868998),(952,3383659),(953,2973999),(955,2974043),(962,1053922586415644778),(964,8670811983992216232071),(965,3481969),(966,32342381650910976496189482),(967,8855473083357954695207),(968,4280113056093288677446),(969,4280131072690821414986),(974,130307833077937),(978,1441220604195176496),(979,68725987041368),(980,8634008574435555172495),(981,1544791853705740358),(983,576529479565672540),(984,15200693646216236204092),(985,138554573062273),(986,8590426160),(987,102265051635847),(988,616565172368750461553464697032),(989,3440768),(990,9187582063123053093072),(991,27808651491857247890653210),(992,109412615340170),(995,100949254004974105169363023),(996,72846488553454369890590864),(1004,576511335945879578),(1012,684627416971264024),(1013,1540281106246066246),(1028,32342160285473544417697806),(1029,76473745654662473696542925),(1043,27808651550416138681237526),(1044,927821796849270862),(1046,819735405792378934),(1048,837749804301860922),(1050,1053965465020031072),(1052,963869287847886934),(1054,80273610948698),(1056,1008886590141939808),(1057,623996742093032377856596467912),(1059,129207784521837),(1061,1026919683100868776),(1063,1441222253462618141),(1065,76473708761182573486997692),(1067,1135006073687965820),(1068,9335137998015148269772),(1069,1085495067505270953),(1071,72846340947973834312122568),(1073,9335151511563211866289),(1075,1013407234615771304),(1076,1121528814205796521),(1077,1585329197751664657),(1078,12765561280206010277917),(1079,8389001245),(1080,436899747295887408),(1081,1139547610761887961),(1097,11585037196439035723823),(1169,264950301641537240492568870991),(1170,12322934001327489499206),(1171,196819561537603),(1172,196819561537571),(1173,125359158403281),(1174,113813011112078),(1175,576491542320398358),(1176,3408000),(1177,3383599),(1178,3506304),(1179,9298244509318241714379),(1180,70375254458448),(1181,4280086028447740739658),(1182,576519583088295974),(1183,1026940026280878283),(1184,9335151511563212128460),(1185,1058448728514674830),(1186,11142297321521979711530),(1187,175929444204591),(1188,1080949679992873053),(1189,8296332496021207130562548075782162),(1190,113813010046991),(1191,1080949679992578107),(1192,576493191252230170),(1193,113811266068646),(1194,38690238400125353480118301),(1195,11142315338119512449038),(1196,1013423728900579470),(1197,824256598410469415),(1198,1053937981860438171),(1199,132506722082992),(1200,1504253408134668358),(1201,1062978716488294539),(1202,139104596893867),(1203,1445688469694529562),(1204,1139543212648366288),(1205,1121528814205984944),(1206,1139543212648317130),(1207,963866537121988686),(1208,963850593868234838),(1209,4169401060405050540079),(1210,9187577554574884929689),(1211,3449143),(1212,68009973379526243141140614),(1213,827016490278240978391219650574),(1214,3383643),(1215,2892123),(1216,123157785616442),(1217,16913268865),(1218,15033442394),(1219,68723436568618),(1220,70376529608786),(1221,1134987379708313724),(1222,1139536065151606984),(1223,1121528814205796553),(1224,129207784546474),(1225,3481903),(1226,6510313560),(1227,968387732895359118),(1228,1026944424327389391),(1229,53330005327897),(1230,827014676003959742973000204302),(1231,576493741612089370),(1232,1445686270402805782),(1233,16980418780),(1234,3449175),(1235,3383639),(1236,4722830383871055749134),(1237,2810191),(1238,1396148323769171990),(1239,38689205292383034577305622),(1240,3416445),(1241,14315123807345938333762),(1242,16980418748),(1243,194072392728624),(1244,102814740168794),(1245,1058448728581857446),(1246,38687840102695747849527322),(1247,102816082477195),(1248,8633918497494601515146),(1249,1062978718233223343),(1250,113811198787734),(1251,1414163272303042586),(1252,12987084341976316436560),(1253,3416411),(1254,2842967),(1255,9187528005075795230806),(1256,16644833409),(1257,28455182449),(1258,1544791853705510950),(1259,2213861520664070242326),(1260,563012083009732650),(1261,1040432130981970062),(1262,126450683011155),(1263,138548934582331),(1264,1035930179346415677),(1265,1139543211440201929),(1266,1135035759427665981),(1267,102816149790859),(1268,932347939015483531),(1269,9150670557827942449320),(1270,134702658117778),(1271,72543814295617704243101838),(1272,138553498763357),(1273,129206173802669),(1274,4722848401019082522671),(1275,1080987070167130256),(1276,1040445877024571527),(1277,1441222253261217809),(1278,3449203),(1279,8634008580482332213386),(1280,1053956125546889354),(1281,833263249520951440),(1282,68727060521007),(1283,1035927975893524519),(1284,13355924648406880313355),(1285,576514084724932637),(1286,9298244509318241452204),(1287,102816753819802),(1288,226507985748024),(1289,576519583088328746),(1290,139104060383445),(1291,12322888959833724805134),(1292,2170465435547780508135207559380998),(1293,8892375592454631850127),(1294,3416435),(1295,576487143736950822),(1296,16644890710),(1297,835670),(1298,828762947891413043),(1299,936862532081139847),(1300,576514084724908058),(1301,1630361895893024810),(1302,8633913992245169733770),(1303,1085491220020134095),(1304,1396148323836420118),(1305,136349642858551),(1306,1117021362932006955),(1307,11437445227251558113302),(1308,3394610784962370650134),(1309,106394622792125096169054300),(1310,13208332681418425950255),(1311,1884387),(1312,129207784136843),(1313,130872714015405558066536474),(1314,129207784038539),(1315,1139543212648317098),(1316,203426093613106),(1317,139104060407925),(1318,932356185352691847),(1319,9335115473968086614172),(1320,1058448728581857422),(1321,139102985822269),(1322,226507985715248),(1323,1139544862318485724),(1324,15033884768),(1325,15033172022),(1326,16710811702),(1327,1666385743700254775),(1328,2040035),(1329,1859767),(1330,136355885293748),(1331,3481963),(1332,139104060407989),(1333,130303873360014),(1334,103915594293390),(1335,96218677321870),(1336,12322861933837510909966),(1337,3416427),(1338,32644945196729962531840047),(1339,1085481323139809415),(1340,31133197558862717653696526),(1341,7181459542),(1342,9335115476167445512380),(1343,8892294512816187121750),(1344,1085497268072218825),(1345,1044962122311188519),(1346,2150183023526277184971203076702218),(1347,131953073455153),(1348,131951059410991),(1349,53330273763357),(1350,576493741612130330),(1351,113810661916807),(1352,13577366650333239574576),(1353,3449191),(1354,4722929496602325114972),(1355,100949106403997718168084494),(1356,114363102478511),(1357,1080963428250878096),(1358,74962293209726508034818248),(1359,128657693171867),(1360,1026944424662982860),(1361,1121521666642092236),(1362,1026942225639661710),(1363,129204361674891),(1364,1914089222441615402),(1365,113813011087535),(1366,4665484109443757495728421985124487),(1367,15200693639618629337136),(1368,8486511180284925698087),(1369,12618608822715979259926),(1370,576529478290440221),(1371,188030850195478),(1372,70372502659089),(1373,9335151512112900833489),(1374,1139547061006074068),(1375,576522881220673615),(1376,596757829582516449792287637680),(1377,8707872105871979651168),(1378,4722848418613416312911),(1379,563003285842837578),(1380,2028466290842674116885172300431366),(1381,175930249510941),(1382,916185040805901156987932467227),(1383,1121528813870252208),(1384,32342381650910976496230442),(1385,134702725243050),(1386,114363102093451),(1387,14362820694),(1389,1139539913509298381),(1392,114363102445713),(1393,74962293200719307437891782),(1397,114363102478471),(1398,31133197558862717653696538),(1399,932356183876026503),(1400,1085491219147604103),(1401,76473450479742294387597524),(1402,114363102011463),(1403,1950088878576943126),(1404,8486466158589753508040),(1406,8744783635362923315400),(1407,1139547061341618381),(1408,581901340111485295569820836040),(1409,1062978719843991756),(1410,1053956675907190982),(1411,100949475365906288218857546),(1412,1121528814205984976),(1413,1441214006856900633),(1414,9298244509318241714380),(1415,4612122917624927969328),(1416,626472924366164552817562976456),(1417,103366643826845),(1418,2974031),(1419,15089999657227509891106),(1420,3039579),(1421,16617114724944771795730637837180223498),(1422,1053937981860438159),(1424,109414501771908560867213354),(1425,145657470096019569166547312004427082432546),(1426,1508765255978467402),(1427,184175983083602),(1428,1711543788650594357),(1429,14315123789751940145186),(1430,846779546498138282),(1431,128457260727661745998151750),(1432,2170475350252355925755882562535503),(1433,1117007068609249389),(1434,1008892086827352125),(1435,69521130771167260804972683),(1436,579425459516329135913662243016),(1437,70730646913614396473835720),(1438,1139544860908806301),(1440,792729753094414482),(1441,8264843986837359870045),(1442,13318846477486608433158),(1443,9335137998015013961932),(1444,2974039),(1445,32644945196747556865630287),(1446,1062978719844114637),(1447,175933739761724),(1449,307042983687456028022492430370),(1450,1139547061006074073),(1451,562982392235900954),(1452,797232803033186448),(1454,1441222253462593561),(1455,132506990485680),(1458,13318999609771288756258),(1459,76473192009122789901680778),(1460,132506990739537),(1461,103916064104594),(1462,6899902037117254189202),(1463,842273197286178962),(1464,14905419600110645796898),(1465,12618036867212637823055),(1467,9335137998013806002377),(1468,13761721467540317995042),(1469,175934276632636),(1470,139104060121269),(1471,75264524660127665212891353),(1472,102816485294234),(1473,1441222257891827768),(1474,175930249535536),(1475,1139539913106481325),(1476,1139547609687875765),(1477,247606446115881703097323814922),(1479,1441220604195102737),(1480,819754099772031030),(1481,132502896590993),(1482,1585329197751664719),(1483,1058449279075868826),(1484,8486322025257252274310),(1485,4722830403664949731407),(1487,136128400889713847613745612530154444308486),(1488,1139544862049927341),(1489,1139544862318100653),(1490,8486479672687237652682),(1491,8670987639222433071242),(1492,1612347497450889286),(1493,7416487435122425118868),(1494,896312544523829383),(1495,1121523865061097589),(1496,1085463728604979342),(1497,114363102445743),(1498,27506309415048039130251290),(1499,842273196279382070),(1500,1058470171071824010),(1501,1080965627274166416),(1502,15503638582),(1503,12214517814),(1504,819708464468508697),(1505,109413622153383),(1506,139102986313901),(1507,1049465169229701254),(1508,1040428282691272873),(1509,1085497266528559277),(1510,1634898480936575074),(1511,797222905616375946),(1512,1085481323207401670),(1513,1630433364417462314),(1514,134702389682322),(1515,9335169526511208620205),(1516,1950085030084952078),(1517,896344759033901351275193958474),(1518,4722636731286102032410),(1519,1135011021960085660),(1521,98416425255046),(1523,1085496717980573866),(1524,3367548648892260790728930442054176270729756678),(1525,842273197621723275),(1526,788210208669253766),(1527,4722614207239979999254),(1528,1396148323836420134),(1529,626472622171585122908306514120),(1530,1441222253462552605),(1531,8265082711149895884847),(1532,11142297321521979711502),(1534,2089335797133173826439968242941962),(1536,13651113082135461191735),(1537,1612416766616289318),(1538,72543814313632103021019278),(1540,29922832695026112912244742),(1541,15369633904),(1542,1139543212648349866),(1544,1053956125547159690),(1545,100615448510550),(1546,963870386017198219),(1548,9298244509316563935374),(1549,72846267097939447437975686),(1550,76170628643448889009602715),(1552,127007553347719),(1554,1630362445917511722),(1555,13355929156956256165935),(1556,128649773473882),(1557,1049465171377447046),(1558,1035947225669755014),(1559,71333338764784021524627473),(1560,819708464736944157),(1561,71333560152741101678542877),(1562,842269349062525062),(1563,103366643761291),(1564,846779546095444138),(1565,846779546095444141),(1566,1139547060938694829),(1567,1139547061005811892),(1568,102814606057614),(1569,846779546565034131),(1570,8670996648620509708426),(1571,102816753819818),(1572,101716571013289),(1573,9334894774494990540970),(1574,6862977020473640075402),(1575,842269349196808334),(1576,1080977169931051089),(1577,138548934877277),(1578,1008891537675518010),(1579,8892375604000980631728),(1580,1008908581582118970),(1581,56826228627673894269403165),(1582,1139543212648366256),(1583,8486335539904828006570),(1584,136354542829625),(1585,12322906976431257542726),(1587,96217603424391),(1588,118209245298823),(1589,1035927977034801206),(1590,1139513522210095274),(1591,8670987641421523443850),(1592,1058470170803527855),(1593,138553297805468),(1594,1040445325188653191),(1595,96768768532615),(1596,4722848418062922276878),(1597,1085497268139139241),(1598,8633913992795529773222),(1599,96768768688143),(1600,1139547610761617589),(1601,8633918501343362138284),(1602,8892357587952868196564),(1603,1139544862318485692),(1604,1139547610761887925),(1605,2810159),(1606,702640713217318928),(1607,963823652813062173),(1608,1508763056686776390),(1609,13355929156955920621615),(1610,1013423729169260689),(1611,891813343278465159),(1612,1117015863091470423),(1613,1117015867252736089),(1614,9298212923638247186507),(1615,7896134288640320413774),(1616,8634085116382599127127),(1617,96768768655499),(1618,128104850071694),(1619,1053956125748215946),(1620,9298280541963685331113),(1621,842274297670394003),(1623,6936818041062713122950),(1624,8855364996965891448886),(1625,84122774093878),(1626,1892406),(1627,1121528814205788361),(1628,175928370495544),(1630,100949106403997718168330257),(1631,1859751),(1632,1612347497450889254),(1633,9298086833846011830353),(1634,7600761199081552486428),(1635,117658280968208),(1636,130305752514731),(1637,1049465170437791912),(1638,108202698242195238399959087),(1639,16175112368),(1640,9298194954321929101383),(1641,614091105974070521880817033383),(1642,579425459516324627911827079302),(1643,579425459516324614717687545990),(1644,69521130766643865874161798),(1645,4219253764885110406635521900691482),(1646,792729752087707787),(1647,76473450479738993033724076),(1648,31738066224962816010682402),(1649,132505044328583),(1650,824254949210833034),(1651,8265069165717538734161),(1652,936862533691826311),(1653,1589820702147141654),(1654,564555066033151200969620537478),(1655,828762948696924295),(1656,136351522848936),(1657,8671005660219421343883),(1658,100615649910926),(1659,12618581870388051640342),(1660,13355924648408021327914),(1661,8892389113699277291697),(1662,1058449279075877039),(1663,1139543211641249949),(1664,1666395640378908759),(1665,1139547061341356205),(1666,124806650757288),(1667,8412557571359201657000),(1668,1026919682631073959),(1669,136349911851101),(1670,8486515703133926711498),(1671,76473450479738993235148974),(1672,846779546565165203),(1673,9298240006267967250602),(1674,1139513522210095258),(1676,626468388938715869480406302854),(1677,810742502202212376),(1678,1053941280395296874),(1679,846779546028318867),(1680,1026919682631098536),(1681,927840490828922958),(1682,8486430115490425069607),(1683,75264635327079107953885337),(1684,126451018653786),(1685,1008919573410086987),(1686,1008905284121591904),(1687,70729023428980979902242951),(1688,1035926881885814886),(1689,76473745672688417816322255),(1690,1630433370859986986),(1691,1117019163639275559),(1693,123153960378422),(1694,1441222257086529583),(1695,11437247068317056942099),(1696,13726043990878331502642),(1697,134705208270977),(1698,15828315339213513621526),(1699,827014676888993628745944915982),(1700,747786514375139103323181146126),(1701,16644964481),(1702,9187406391946964574286),(1703,792729753027199111),(1704,122408351372412926619615298),(1705,1914089222441812010),(1706,8892357580805170086086),(1707,932341891634380939),(1708,932345739992227975),(1709,1914123857125269602),(1711,8892294512816187367510),(1713,113811198754843),(1716,10067492891),(1718,963839045975851037),(1719,9335137998015349260457),(1720,1049465169229701263),(1721,8412728728488490205391),(1722,9187564041576979701936),(1723,61479310086317331555417466732972146722),(1724,9187577559522083152025),(1725,871584749912737490003192111121),(1728,111225898279994891748900881),(1729,123709420126224),(1731,108816532138533191453835302),(1732,1139544861981777981),(1733,13429788193594314154028),(1734,59485224696296469153607600217912557602),(1735,1013427569674125336),(1736,117658280968216),(1737,8892380107599735521449),(1738,42041724006837904160191692072566751435),(1739,11142189231282564972561),(1740,819723858168447030),(1741,9298001285247925452954),(1742,932341891634348167),(1744,977381183086927926),(1745,1441222253194059793),(1746,6789090952341407989849),(1748,1121528813870096557),(1749,4722803379867558158358),(1750,932341341542989959),(1751,1067478468093370536),(1752,70729798237272470224715911),(1755,927820694585819217),(1756,819738704729284624),(1757,1121528812259319953),(1758,136351656902713),(1761,4722722300228710776849),(1762,1139543211641364653),(1763,136349105922095),(1764,11807033179055128543279),(1765,96723363809133164656787503),(1766,13466420430076284846086),(1767,123159664664662),(1769,76167713706561583562055768),(1770,819734300642910255),(1771,8486466158036507517062),(1773,13355924651156800397354),(1774,932341339932147846),(1775,815235655328219274),(1776,563003285842878538),(1777,13208332681419566997542),(1778,9335079445721628934344),(1779,1080962878159519856),(1780,13651032017342168522807),(1781,594245071879327059109264850984),(1782,9298244509318241558704),(1783,122407096840672632358789126),(1785,9335174030110903369933),(1786,1026919682966642856),(1787,1049464069583937707),(1788,13208350699117684908079),(1789,1117021362930966571),(1791,8855491099955487432747),(1792,7895855029178331422735),(1793,8855473044873370263623),(1794,1139540460714565787),(1795,1117005966950015057),(1796,9298122867041077305433),(1798,8486186877131357364311),(1799,138554908582068),(1800,1010193227901060130431339872281),(1801,1058470170803527819),(1802,111225787599529899735777297),(1804,626468388938756412872705859722),(1805,76169927396920719559073873),(1806,8855401009271242760281),(1807,7895909108658951888924),(1808,604183656060523893427858374804),(1809,1117005966949605391),(1810,113809789468811),(1812,827018908129880225243500044335),(1813,76171182140359338062487722),(1814,1035913683047768091),(1815,842273747645841542),(1816,8671005660219421614219),(1817,9297807593624872656977),(1818,7674777890848593273003),(1819,584378731421040985658298343599),(1820,136345952165917),(1821,100949475365906288218857486),(1823,76171182131349388753494155),(1824,6936818045460759527558),(1825,102814740168732),(1826,1080966725309087856),(1827,12987016787981838704669),(1829,175934545535104),(1830,16175112400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521674,get4 s2521674 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521674 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113455186530d55 0x2b665848af88d57 0x20456ec2630121 0x1a3446d4adf80ee) (w 0x24543d584a895cb 0x1a3444647ab99a2 0x1a9e35384aa95cf 0x2452574c68d1009)) (q (w 0x27542544afb8d1a 0x2436346890c93ab 0x1f8a148c5130521 0x2c7e34688c90102) (w 0x2cfe1c28c910825 0x285a5a8c68d1191 0x1a3448d4b5b849a 0x2d8e09e87be96c3))) (q (q (w 0x1a9a020c3a30081 0xa40e743a38206 0x182458146a784c6 0x1bec4364b7588a6) (w 0x2dfc32e46fb862e 0x9846b8826296ff 0xf446a388d4971b 0x238c50b88ca973b)) (q (w 0x2f96104824497c3 0x1c6a4dbc9b70a91 0x37ca5fdc4c5098e 0xfd43024bff88a6) (w 0x10ec3a787870a92 0x10a42848548980f 0x1a7c58b81168a13 0x17ac5e541178a2a)))) (q (q (q (w 0x303e0ee8ce09797 0x171a1f9c14f07e5 0x26c44984c1787fe 0x307e0058cdc9363) (w 0x2aba611c70d0d99 0x7cc1904aaf819a 0x32462f285c698cb 0x2542656c2690f69)) (q (w 0xd0469e4cbb83fa 0x32461ef8c9099bb 0x2c5a4bfc97f09fd 0x345e1af835b03a6) (w 0x64269cc1c51285 0x140a6a3cdad013a 0x3258cc6291632 0x35761098c4f14de))) (q (q (w 0x26ae50b89ab16e5 0x108a6b0c03113fd 0x11ac3ec4d658a9e 0x2bce6c98af29acf) (w 0x19f26b5c46b0a05 0x2e2441c4d71858e 0x155c5984d7d95ae 0x35fe0b889829663)) (q (w 0x1b7c3af890d0d55 0x190457c4d859306 0x13842698d851b27 0x243436f8aa308a6) (w 0x246a6c2c75f1306 0x16343d585570b82 0x18442358915147e 0x12e420087051612))))) (q (q (q (q (w 0x2a8c22984d315ca 0x260c3af890d0dbe 0x11ac4ea4d9f9b0a 0x16413381ab0e0a) (w 0x2dc038828d0132 0x100c2c6859f047e 0x2b9425c86110c2a 0x1b7c551845309a6)) (q (w 0x1c64c1875f121a 0x178448d8b4b0e09 0x245466880710b96 0x35fc2698ae50972) (w 0x2a8c6cf8d8516a2 0x260c3af890d0dbe 0x1772038c6df0c82 0x8ac02680b79b9a))) (q (q (w 0x29cc1c385b30b72 0x1d9c3b087290e6e 0x1eac2b98b3f08de 0x246c2ab86110b1a) (w 0x21541f384b90bee 0x24541e58b51116a 0x1c41fd8b0919a2 0x1d7c4868aa308a6)) (q (w 0x260c36f84d315ca 0x5dc3e4423f9b0a 0x1c1457681211146 0x2c2448a8a3f047e) (w 0x2d4403883cb07f6 0x2b9425c8d7f1b0a 0x1b7c551845309a6 0x1a344c1875f121a)))) (q (q (q (w 0x7947078b7e80e3 0x9645ac423f833e 0x10842e480b308df 0x2cc052828c8f57) (w 0x8fc3088241116b 0x2434517875d0be6 0x1d7c038844d0dbe 0x99c43349d59306)) (q (w 0x16f44ea84231786 0x904322823f0f56 0x11343ae86110be6 0x24345178641147e) (w 0x260c36f875f00e2 0x1eae3228ae6847f 0x28e40ba8ae90206 0xf2c382850506fa))) (q (q (w 0x1c4517864115f2 0x8fc2ce8983089a 0x219e3af86df15ca 0x40c4eac2f305bd) (w 0x2ba40488ae7036a 0x2bec0ba80a50c8a 0x2cfe4c186df0c82 0x1bbc59f88670845)) (q (w 0xf2c23584f90e92 0x8fc2ce8af90e0a 0x113451785050c82 0x1c44c186df0ebe) (w 0xfe41f1423f95ca 0x40c0ba8ae890cf 0x1a344514b3f9306 0x1aa44e387aa99a3)))))) (q (q (q (q (q (w 0x2094090886d0e92 0x1c14235868d13be 0x322c25741218dbe 0x2b9c081826f04a2) (w 0x191457487e3163e 0xe14346817502ee 0x8fc5a8864115f6 0x260c36f8ae508d6)) (q (w 0x31bc2e4809103e6 0x1414433812119a2 0x154c11f8641147e 0x1b7c572870500e2) (w 0x48466848259306 0x2cfc51c83cb1c26 0x141441287ab0e0a 0x190457d8385147e))) (q (q (w 0x1b7c03889830aa6 0x486572823f16a2 0x73c0118bc30791 0x260c0b88120904b) (w 0x11ac5988b608243 0x2b942f9858d0e0a 0x2bec282823f16a2 0x260c48685530c82)) (q (w 0x48436f875f00e2 0x12bc59f87aa80e3 0x285c090c725134a 0x2b9436f8afb070a) (w 0x1dc213823f16a2 0x1eae03886df0c82 0x2b943d5846b0e09 0xbb43158b7e8f57)))) (q (q (q (w 0x1bbc50e8a311802 0x11ac25787390e62 0x8fc486870516ea 0x1d7c3208a3f00e2) (w 0x1b7c3228ae7167e 0x285a486cae51306 0x1cd40488727163e 0x11ac30684af14a2)) (q (w 0x8fc5a887051606 0x1c4229845b084e 0x190451f8afb0f56 0x19145738b3f0ebe) (w 0x334457289830dbe 0x190436f475f921a 0x2b943af838515f6 0x33b23afc23f16a2))) (q (q (w 0x318a006c00d0012 0x1b7c382846b0242 0x109c11f8b5115ca 0x1c63af8b6100e2) (w 0x1c41c2864115f5 0x8fc5a88ae50dbe 0x4865fe820280e3 0x1c211fc1750609)) (q (w 0x34b2038c6df0c86 0xcc440b46df8d26 0x1d7e11e86de8e0b 0x1eae349869111e9) (w 0x21fa486c69317ed 0x22ac47888f30dce 0xa32373c69311da 0x69436f49839796))))) (q (q (q (q (w 0x1b7a572c1a70342 0x1c4640867b0692 0x2f2c532868295cf 0x170a574c28d0346) (w 0x177c57986cb08de 0x26341c7842315c6 0x1754517851d0a42 0x27446a5844d1c9a)) (q (w 0x1c42ae86470c86 0x1c45ac8c0c871f 0x11bc12c8c0c88df 0x108c30885a116be) (w 0x263454083b515c6 0x27442268e4d145e 0x200a237c0711a96 0x38409180f90266))) (q (q (w 0xd5c0ac84af05da 0x1d0c38686c3134a 0xcc409e886d0e92 0x23a429185051046) (w 0x1d7413483bb06fa 0x26342908b050772 0x11347268071145e 0xc2c56b8d4b13a2)) (q (w 0x23a41858ad708d6 0x2284037832682b3 0xe4c33b838f02b2 0x148423785df160a) (w 0x39340388a2f131a 0x5666a589d1089a 0x3bc10f8259194d 0x2c141dc875d02b2)))) (q (q (q (w 0x263423785eb0bbe 0x11345178e4d0a42 0x56603889d11a96 0x3bc1f28e35043d) (w 0x1a4426a43bb846a 0xeec226844708df 0x1756038851d0a42 0x19740f28b7d1a41)) (q (w 0x183c306871f0c66 0xfe456c475d846a 0x1d741dd836f0bd2 0x1c42ea87ab15ca) (w 0x184432786d48bab 0x154c1dd87ab0bd2 0x2b943ae486d80e2 0x11ba56cc071089a))) (q (q (w 0x32940f2865d0c66 0xa4c223844304b2 0x21b456c87ab051e 0xe3c03882350baa) (w 0x1474588486d82b2 0x111c221846f06f2 0x1bea571c0710f56 0x205c2358331027a)) (q (w 0x18cc4b246fb8d26 0x27466c4af380e2 0x87610e8221000a 0x184c57dc59f15cd) (w 0x2cfe09a84fc963f 0x87c58e800519b1 0x1a5c12e895296a3 0x2d444f483e5149a))))))) (q (q (q (q (q (q (w 0xe3c2228af3043a 0x21b4667871f0c82 0x23c24f4c15915c6 0x8dc3414ae38d26) (w 0x293460d4af38bd6 0x16741f28af8949b 0x185430b80ef0bd2 0x2a645a84b59959e)) (q (w 0x2d861c7807112ca 0x1a4446b846b11cd 0x12bc00e8b449837 0x1d9439b857903ae) (w 0x1e343ca879707ae 0x245c48885570c46 0x2134458890311ce 0x18ac60d869111ae))) (q (q (w 0x63c1d280bd16c2 0xf941be8aeb15f2 0x14140f980ef160a 0x2d643d585530a42) (w 0xe3c0ac886d13d2 0x760ac864100e2 0x1e3618183011a41 0x208444f83310f7d)) (q (w 0x227a436c69111ce 0x21b44738821027a 0x141454c83cb0d22 0x85403887ab0a46) (w 0x40c257486d83e6 0x10740ba837d1002 0x272c4d284f90796 0x6d412786db0dba)))) (q (q (q (w 0x235c47389111112 0x21b40488a890d22 0x141432086451836 0x7cc0ac838f0aa6) (w 0x200236dc7ab003a 0x21b617986dd82ea 0x93c499870306ae 0x1a440488a87036a)) (q (w 0xb1c32a865c93d3 0x27a410a8351033e 0x191432088891222 0x25943d581f302b2) (w 0x5c4348832b00e2 0x147433e86790b7a 0x11bc0388633003a 0x1b6c3d584470886))) (q (q (w 0x2c243a846db82b2 0x1d4665b871f06f6 0x26043e48ad9163d 0x29842e083cb16c6) (w 0x26341958817130a 0x295c33d85050a4a 0x32dc0f987510c66 0x177c1c781590d26)) (q (w 0x7600e80710db6 0x746678ad91c99 0x2b9200ec1590db6 0x29f236dce4d089a) (w 0x19740f28b7d0ebe 0x1d7e038879d0c1e 0x1bea4f4c69311e5 0x19145c6809103fa))))) (q (q (q (q (w 0x149428289e9130a 0x373c33c86db00e2 0x2c7c4c08613071e 0x190400e80710c66) (w 0x11141bd86330ebe 0x56436d844900e2 0x40c4d046fb889a 0x296c3fb8357036a)) (q (w 0xc0c048869317ee 0xbb416386df1892 0x1bec2f586090cba 0xe3c6e7801d0656) (w 0xdec3208ae30c66 0x56436d8449088a 0x260237dc44d00e2 0xbb432286e70abe))) (q (q (w 0x19743048a7c8dcf 0x1a9e35382609343 0x19143738c5f0121 0x1d7c37d89a10bee) (w 0xdec3208633003a 0x113436d8449088a 0x1904606807102b2 0x1bee00e815900e2)) (q (w 0x2cea3afc59f10b5 0x2b3c30b85e90b3a 0x1b7a42dc1f50c2a 0x2b3e0388bcb058e) (w 0x216c305865b0cf5 0x2f0c05282668cb7 0x17a41468b050c8a 0x196c4b486110bd6)))) (q (q (q (w 0xe3c42d801d159e 0x56437d875f00e2 0x19140528b988cb7 0x2c1456cc6410726) (w 0x32dc2f585df051a 0x196c5178521131a 0x216c36d801d0ebe 0x1c41c781590df6)) (q (w 0x7f46128ae28cb7 0x21fa59dc98113d2 0x1b8c12781b50d26 0x2440fe8b3b0ef6) (w 0x1b7c4f48ae3050a 0x19cc59685531302 0x191432086350ce2 0x17ac2ef860b0cba))) (q (q (w 0x2cee03882690b96 0x19fc5348bcb0dbd 0xfe42a98b4580e2 0x167c59b8a4707ca) (w 0x2c243088af9147e 0x216c32d8b3b196e 0x5641c780710df6 0x16c210465b803a)) (q (w 0x19c4122807300ae 0x26341dc865d059a 0x154c2918521160a 0x19146254057834a) (w 0x1eac00e828f00ae 0x15e03881590cb6 0x15c5828ad91319 0x1eac2a98521003a)))))) (q (q (q (q (q (w 0x1c40ac81a50cb6 0x1ce53085c280af 0x56400e80570bce 0x1a446f3405780e2) (w 0x4f419886f6848b 0x18ac5968889113e 0x168c32e8645059a 0x235c47384d51042)) (q (w 0x7402b82450d22 0x56429185210a3a 0x196c3d5855300e2 0x2a1c5fc4057871e) (w 0x1d2437186f10122 0x239c444891109f2 0xee421180770d22 0x190432a85a90796))) (q (q (w 0x18d4149865d0c8a 0x306c02b819f0346 0x141400e8159071e 0x196c3d580710aa6) (w 0xc8c3a0889e80af 0xbf440088890206 0x56415f82c70602 0x15c1768505003a)) (q (w 0x2084473838f11ae 0x1eac2a985230d22 0x28da122c65b00e2 0x2a6439c80910dde) (w 0x244460d83cb095e 0x40c1be83911472 0x7b444488010792 0x379c17f830303d6)))) (q (q (q (w 0x235c47384d5048a 0x14140ac838f0d22 0x1eac2a985210a3a 0x15c17680710cb6) (w 0x9161dc8b0483d7 0x8fc166c64502b1 0x68c02b865b0f56 0x2a1a02bc1eb033a)) (q (w 0x227a0f5c2690de2 0x28c416e85030832 0xd5c38186e512fa 0x1724195846b0796) (w 0x29844a0867d03d6 0x14740ac8633003a 0x200408182f311ce 0x110c237807102ea))) (q (q (w 0x235c3d58057088e 0x196c3488889071e 0x15e14f889e803b 0x127a00ec2cd0039) (w 0x1d7c32e415981e6 0x13843d5423f8b3e 0x1d7c56742cd9a96 0x278c16642fd93a2)) (q (w 0xe8a17fc01d00e2 0xa544458dbd08d6 0x59c0b480df0c92 0x123424c84dd1006) (w 0x2f3c30a43038972 0x13ac2f4840302f6 0x23621c8c98d06f6 0x26c3b583910606))))) (q (q (q (q (w 0x2be457888e9003a 0xbfc0388421071e 0xc0e4e8844d0db6 0x136c57c8bff06f5) (w 0x364c1814391889a 0x21fa1d1c38f05fe 0x7c20343c985e6 0x12ac39783568807)) (q (w 0x296c3fb810305e6 0x7425c8693121a 0x26141c78dcf08d6 0x293404844078656) (w 0x19f450a860d080e 0x125c22284e71256 0xe441d186410e3e 0x7417f86db0606))) (q (q (w 0x11ba181c071071e 0x2e943d583918886 0x1eac1c782ff09b6 0x19041818d4b003a) (w 0x2e92181c3031a96 0x292c31143a38c82 0x3f400f80b6880f 0x13e41fa81f703fe)) (q (w 0x16cc2dc83830fd6 0x1e5c53387370e8e 0x1a0a0ffc46b0f2a 0x184432c859f1306) (w 0x1c422285e910b6 0x1eaa20cc01d071e 0x21642378d4b09b6 0xbfc00e807107be)))) (q (q (q (w 0xbc6b144438606 0x2ecc1be8c2d176a 0x123623584478972 0x11342218bf31671) (w 0x1c44e88d4b1212 0x126618182ff071e 0xc0c24c86ab0039 0x2440ff840689ab)) (q (w 0x245c458884d0cbe 0x11ac2ab844708d6 0x239c4888801122e 0x2a8c1fd84d511ae) (w 0xe3c03885d90886 0xc0c1e582ff0972 0x126400e84e50d22 0xe420ffc6911816))) (q (q (w 0x7426d81ff089a 0x100a0ffc49905fe 0xe0c3f582b501fa 0xe4623589a513fa) (w 0x1dd42d985cb1429 0x1fdc02485570722 0x111423e84df07ca 0x12e4038865f127e)) (q (w 0x373c3d584990796 0x22ac5718985071e 0x23cc00e8303107e 0x7fc3498ae50886) (w 0xf9424684188723 0x17642218391166e 0x1eac5728dcf130a 0x741c7849903fe)))))))) (q (q (q (q (q (q (q (w 0x7fe18183cb05fe 0x7fc1c8c64113a1 0x101e0b888228807 0x19240cb4419827a) (w 0x2ed20cbc0710cfa 0x2b5c450846b0832 0x1134211837d032e 0x2c033806100ca)) (q (w 0x110c1f28d4b11d2 0xdd424b849509b6 0x7425c838f06f2 0x100c0ff83030796) (w 0x1c457486148887 0x111e6a586110b36 0x111c1408a6919e1 0xfec30a86110b36))) (q (q (w 0x1b6c226846d0bb2 0xe3c0388d4b09d6 0x7fc18182ff003a 0x227a00ec4430806) (w 0x1a4441042ff8d22 0xe3e34888e68607 0x760ff86410039 0x235a0ffc6911001)) (q (w 0x5dc00e44038d22 0x135c6ca8ba48887 0x19042ef85e91346 0x1eac6dd8071168a) (w 0x111e22189d1003a 0x1974305864310b5 0x350c33e82fd088e 0x36ec5a285eb0dbe)))) (q (q (q (w 0x7422189d10f56 0x113c3d542fd80e2 0x1972223c01d08a2 0x19dc30585d50dce) (w 0xa1c04885f70bbe 0xa2436f8d430c82 0x36ec038844710b6 0x12364e887ab003a)) (q (w 0x28fc1f2821b148d 0x320457c8b3707f2 0x1b7c320848d196e 0x1c442d8289050e) (w 0x1eac6dd844705fa 0x274432189d1003a 0x17a44f1837a803b 0x7424a8ae500e2))) (q (q (w 0x86e3d5844705fa 0x7410d86530c21 0x110c22389d10f56 0x30b42588ba4803b) (w 0x14e210dcb0509ae 0x1a4c45d42898e8e 0x2cbc39a42fd803a 0xe145a58b730b96)) (q (w 0x10cc3eb44438aae 0x12042a083670e2a 0x350418885390a06 0xa0438e86df055e) (w 0x1774048877f050e 0x318c67c81f903fa 0x1ca43a38a73143a 0x197c2b987670ec2))))) (q (q (q (q (w 0xf443d585f700e2 0x111e2b2855705fa 0x1a546f784710a05 0x7e42ee877d0f02) (w 0x29cc67c81870402 0xf443b387610e8e 0x11c41518b188903 0x8040fc80b6891b)) (q (w 0xc5c6c48538816f 0x1de435487470933 0x123405b8cf90ef6 0x188a258c3d10cbe) (w 0x1dd456889fd0916 0x2dc4d98cf908ce 0x12c40a0813f0d2a 0xe041c484811252))) (q (q (w 0x197c2b2844706c6 0xbf43d585f700e2 0x122c3c940b78aae 0x1dd44fe84f1056a) (w 0x1a4c47644478b66 0x50410084988903 0x123609f848c8933 0x119c281844709f1)) (q (w 0x123434e87a30e36 0x15cc01083810932 0x1d1c49389290aea 0x1dd43bc86a91526) (w 0x167c05b85b30ef6 0x1854308858d0cb2 0x373c26b83e70bd2 0x1c432f85570886)))) (q (q (q (w 0x274457287ab0972 0x261417e83d10902 0x1b1a05bcae313d2 0x21642ef880b07f2) (w 0x1eac4e88071016e 0x196457340b795ca 0x1c42ef896910d2 0x2bea221c7ab13a2)) (q (w 0x1eac4e886110cb2 0x12e45a58984891b 0x135c24ccdcf05fa 0x27a424685cb0bd2) (w 0x2b8c05b89810886 0x2b943d589d100e2 0x1f5a05bc9d10c82 0x110e17e80810d26))) (q (q (w 0x2b94495860d10e5 0x2dc4e887ab00e2 0x2b8c4d58984891b 0xbf43d589d112d6) (w 0x190457144b1884e 0x21644f4849909ab 0x12c42e5807108aa 0x274439e84cf1b9e)) (q (w 0x1eac25c8ae5091a 0x19644af4499816e 0x2c542dc44b18d06 0x155c1e881fd081e) (w 0x1c44c08d0f13d2 0x137e12382fd0f56 0x12c426f834b0301 0x26144d58dcf09b2)))))) (q (q (q (q (q (w 0xffc4b58ae3147e 0x1c4246849908ba 0x1eac4e884b9003a 0x2b94495842705fa) (w 0x1352246c0b7077a 0xbf425c85cb1696 0x26144f484cf1b9e 0x2dc39e845510b2)) (q (w 0x1c44e88ae50f56 0x2b9405b873d142a 0x110c22ac7ab00e2 0x322436f4443891a) (w 0x27440388281050a 0x1d8c2ba448d8f56 0x98403b81ab081e 0x133e5798a6d0933))) (q (q (w 0x328a24cc49904c5 0x7cc1108cf9179a 0x26141e884cf0932 0x295c58f89e90aae) (w 0x12c4309858d0cb2 0xffc1c88ae3091a 0x110c048845508ba 0x2dc213892b077a)) (q (w 0x27443d58ae505fa 0x246205bc01d00e2 0x231a1dec0b71546 0x110e05b801d1546) (w 0x115605b8aa31225 0x222a22ec551016d 0xb72246c8030206 0xe7224cc88b1b7a)))) (q (q (q (w 0x77c0cb858b000e 0x11540f9859b0c2e 0xd145a585b719e2 0x2d5433e85cb0bd6) (w 0x140c09a84191142 0x1cd43988a671396 0x117424b83710972 0x15641de844307a2)) (q (w 0x23a426688d908d6 0x12541ba837910b2 0x2dc26d8071003a 0xe0c324848c832f) (w 0x65c5b9845509ba 0x12e426688d90886 0xde405b84db11d2 0x141427c419786ea))) (q (q (w 0x1cc42e589cb16aa 0xf445b98b4b08d6 0x2a8422a88d911d2 0x231c05b84b900e2) (w 0x33c21bcc919003a 0xe760d381a1034a 0x222a1dec52115fd 0xe0c39c86ef05be)) (q (w 0x19240d58dbd091a 0xedc46c858b11d2 0x2a8423685590786 0xef442c837906f6) (w 0x65c25c8071073a 0x2dc5518197816e 0x13e44e68b7286f3 0x14141e8846b11fa))))) (q (q (q (q (w 0x234448088e11612 0xde42b688bf1346 0x117425c801d00e2 0xde605b819709a6) (w 0x1c41bc85211015 0xde605b819708ba 0x15ac32c898d14ad 0x1174038837912d2)) (q (w 0x65e05b819709c2 0xde60cb86411a95 0x80a1e1c6911221 0x2b341158019018e) (w 0x15e402585370b72 0x25ec2ab83851696 0x1d9439388b11222 0x140c50e873514ce))) (q (q (w 0x11ac25587311396 0x741bc869107a2 0x134c20182470972 0x80e0cb80b71a96) (w 0x29e457680771ad1 0x115632083c28887 0x12e410180f90886 0x2dc6a584d30806)) (q (w 0x29e2101c3d1032e 0x1a440bb87df0102 0x80c04883790786 0x134c20184b907a2) (w 0xe3c05b81971a96 0x1a444624203832e 0x17944394379803a 0x11bc2908691122e)))) (q (q (q (w 0x2dc1668d4b09b6 0x65c1bc820300e2 0x65e23584ae816f 0x11ac3e38557164d) (w 0xb364a180908407 0x6d417f8077122e 0x28c450b8c630356 0x1cd4377872705be)) (q (w 0xbcc08184af0e72 0xe1434886451112 0x100c23586410786 0x1a4436e8d4b0c86) (w 0x2dc2a9842705ff 0x1c42221c38f0f56 0xbfc1c7445d8a22 0xe1422a42ff8f56))) (q (q (w 0xa840dc8ac888ab 0xdc16e82df097a 0xf4c39c86bb0dde 0x40c60d8a39095e) (w 0x190444483c305e6 0x22c44268d4b0c8a 0xe3c1d285051206 0x10b420185230606)) (q (w 0x5d40ff81770fbe 0x1c4221898d05fe 0x11543d58691120a 0x352c32184031a96) (w 0x7fe14e8dce806f 0x103c1c0807b0e21 0x154c213807f081a 0x1d1c29c85050a22))))))) (q (q (q (q (q (q (w 0xb7a03dc3d10e52 0xa7c14b80490242 0x43c24c876b1b7a 0x12dc07c81150236) (w 0x118405b837d0712 0x486483888b06ce 0x115c678898d14d1 0x184c3088bd7050a)) (q (w 0x15cc69b858d0122 0x172c11581210af2 0x1bb43b385b90b66 0x208c3f0807b0ef2) (w 0xf4453d8851120e 0x5c40bb8b471232 0x27441ce83bd1226 0x190c32586470aba))) (q (q (w 0xdc05b801d00e2 0x11c4233846b06ce 0x2d1c1fb87c88243 0x7403885df0b82) (w 0x4ac319865c85ff 0x167c309861103ca 0x172c6408c4b1072 0x1de42dc85b303e6)) (q (w 0x23541e88a7b00f6 0x29843e98a2305fe 0x233c0ff81770c8a 0x236456b88d1106e) (w 0x2dc03881211b9e 0x119c2358367006e 0x7cc5b7407b88e2 0xb7c3758a670b72)))) (q (q (q (w 0x1dac5f58091036a 0x222c07c81150236 0x104c2e58b248243 0xac1cf8077076a) (w 0x48425b816b06fa 0x244c17f89190aae 0x192c323855d1b7a 0x5dc20c88a102ea)) (q (w 0x2dc00e89d111b2 0x1842015c135006e 0x193c0958c850ce2 0xafc69041218c66) (w 0xc9c192865d03ca 0x263433b859d1aea 0x2ac0ae41ff8bd6 0x109c0708357081e))) (q (q (w 0x19f42a9849f0656 0x1b0c39481ff190a 0x16cc3bd87790e1a 0x153c4c740ab8b96) (w 0x4840558679131a 0xbfc17988d514f6 0x5d43f98a6114ba 0x5c40bb88130fa6)) (q (w 0x1c46e78ad711a2 0xac3218037016e 0x1ec09a84f709e2 0x285a03dc46108d6) (w 0x7cc03b85b5162a 0x32c2ab832902d6 0x238c465814d019e 0xb2c1a880f311ca))))) (q (q (q (q (w 0x19f452b85cb0bd6 0x4ac2a7849f0cf2 0x190c3208171084e 0x118403d88e90242) (w 0x1c405b803702ea 0xcf40d88b648157 0x2a4c1ab82df03ae 0x1dec3ba870d0dde)) (q (w 0x28b419181f30b6a 0xabc15f8005013e 0x79436b8041104a 0xe1417981031406) (w 0x17ac33b82690aae 0x205443e865d0b96 0x20ec3fa88df1196 0x263c6ba88e511c6))) (q (q (w 0x26341d2859d16ee 0x4840ba80ab0aa6 0x5c42fb801d02ee 0x19043228071016e) (w 0xdc03d88e90c86 0x1ec4c2807b11c2 0x2ae11e861280f7 0x1f1c3ab83ad03ad)) (q (w 0x373c3cf8b4b070a 0x140c27c8643088e 0x1de454987290e8e 0x197c2ab85b30eea) (w 0xf4424080370bee 0x2d12070c07113a2 0x2d1c1fb83f910d2 0x274400e80710b82)))) (q (q (q (w 0x8f430c879081e7 0x373c31586df070a 0x190c33f867914d2 0x27a42ab807b00e2) (w 0xe445718a3f01e6 0x80a0aec03713a2 0x190c33c8dcf0c56 0x1c40ae842703af)) (q (w 0x3cc4f48ae3130a 0xdc4e88391147e 0x26140eb807082bb 0x28fc07989e915c6) (w 0x2da401b89d10722 0xdc4e8815d0b3e 0x150c16c8a5a82bb 0x27f43f585790c52))) (q (q (w 0x248c4138765134a 0x373c3a28743070a 0x574282864309f2 0x3cc4f483d10aae) (w 0x28fc571898500f6 0x3ce01b89d10722 0x172c2ef80e113d1 0x26141c88ae301e6)) (q (w 0x38603d803700e2 0x15b42ce86091bc9 0x576025869481e7 0x318c20788a70712) (w 0x1e6c2a984270f8e 0x62406384470a0a 0x190c314850309f2 0x1de44fe87290e8e)))))) (q (q (q (q (q (w 0xf442ab85b30eea 0x318c58d8a2283af 0x143c2888553084e 0x13e409b813b0a0a) (w 0xf4439487470a06 0x5c440e884511f6 0x33c7104137915a 0x19145b5867301ba)) (q (w 0x38b444d8329064e 0x103a067c56d026a 0x140c3a2872715be 0x109c22b860d019e) (w 0x5c40bb85530fb6 0x2782067c6410bd2 0x7941ab8305188e 0xbb462b817504d2))) (q (q (w 0x1474338865d0c8a 0x1de42db81f3019e 0xf440eb81370e16 0x172c2b681710cbe) (w 0x1ec070864101e6 0x33e03880b7006e 0x27c39a8d5b04cd 0xe144128041095e)) (q (w 0x232c0f2828d0206 0x19143218c5710fa 0xdec09586710cba 0x17ac2e5801d190a) (w 0x5dc03d80f30bd2 0x1fd432088e30aae 0x2dc01b856d02ea 0x37606780e100e2)))) (q (q (q (w 0x1c9c1ab8b5b05bd 0x1ce439a870d0dde 0xcac0818385095e 0x19f443e88cb026f) (w 0x191432182ed084e 0x18cc28e865d0aa6 0x238c0ba87f501ba 0x38432080f3019e)) (q (w 0x1c405b803700f6 0x221c09b88d4819f 0x190c17684270cfa 0x147432e85530c8a) (w 0x2cfc0ff40dd8c66 0x27c3988a2d1396 0x209402084af000a 0x7941468103070a))) (q (q (w 0x190c62b888711aa 0x1414338865d0c8a 0x374642837b0256 0x243c0bb81750ffe) (w 0x15b400e80cf11ca 0x3cc2ef85e90bd6 0xdc03d80e10c82 0x19e2067c071016e)) (q (w 0x321206ec6330a3a 0x3ce06e86790ade 0x24ea09bc12b0c21 0x37409b41d787a2) (w 0xdc07080cf0ade 0x248c68e413780e2 0x79441c86d71a62 0x184c5a380ab084e))))) (q (q (q (q (w 0x190c5be867b0c22 0x141429081370cba 0x740388a3f01e6 0xdc070807b016e) (w 0x19e2055c641019e 0x193c2ce856b131a 0xdc07080cf0156 0xa7c44540ab80e2)) (q (w 0x23641a2864b1142 0x16342d08b3119e2 0x172c33d86111796 0xdc2ab85b30c52) (w 0x1d1453380710156 0xf4427c874313fa 0xdf454140cf80f6 0x36f424684af05be))) (q (q (w 0x236432480f39116 0x33c48985990c8e 0x1d243a186ef134a 0x24642ac83d109f2) (w 0x14144c6854f16ee 0xe740ba807b003a 0x23a40708071006e 0x269407940cf8156)) (q (w 0x2b7c3f040f392ee 0x1c942db840f03e6 0x1ec32480f30eea 0x384055817502ee) (w 0xf440558a21026f 0x106422e814283ff 0xd8c1c483810096 0x140c27c8189018e)))) (q (q (q (w 0x1d1c314840d081e 0x1de42b389fd0e52 0x155c2d987930eea 0x172c1e881ff1226) (w 0x183423e89190ab2 0x295c33c84270c12 0x1ec0678553190a 0x2dc01b80e1073a)) (q (w 0x31e05588e900e2 0x109c3e3802b0a05 0x154c39387470922 0x14143ca8797157a) (w 0x1e4c0eb86230b96 0x2d1c48c83d10aae 0x2dc00e8571147e 0xdc07083bd00f6))) (q (q (w 0x18ac05588e900e2 0x20420740cf818e 0xa1439287e10122 0x33c42cd861301e6) (w 0x106445086490692 0x5d40bb807b0056 0x15640708071006e 0xae055891907a2)) (q (w 0x191c2cd80f311b1 0x1c4324834919e2 0x140c37b87431142 0x1ec53e832b0056) (w 0x1924445862b02ea 0xf442ac80cf1226 0x115c21388e91232 0xdc09586390922))))))))) (q (q (q (q (q (q (q (q (w 0x31c07080ab073a 0x183409b402b80e2 0x244c01585cb0c12 0x24641e88559019e) (w 0xdc21380ab11d2 0x2ac06789131442 0x19c4540898c8057 0x365c3f040f38aa6)) (q (w 0x270c13481f30122 0x34141f18d6f0b8e 0x228414a8b8707e6 0x23642468a3105ba) (w 0x1e6437186ef0c8e 0x177c5a385550c46 0x153c095802b0c72 0x19244458dbd01e6))) (q (q (w 0x1ec00e80cf1226 0x2dc1ce817502ee 0xdc07080ab077a 0xae063862b00e2) (w 0x2dda01bc2750d3d 0x185a03dc98d0a9e 0x2aec32e40ab8b3a 0x154c33e82c7018f)) (q (w 0x37464240cf8c6a 0xbf405b8071117e 0xac1bc801d118e 0x9bc69289d681c3) (w 0xa5c5bc40f390f2 0xd5c16e82b504ea 0x1c3437789fd08d6 0x16d43bd87751172)))) (q (q (q (w 0x3cc0488c4903e6 0x353443c87f10206 0x1bf432281d105da 0x17ac3048d230cba) (w 0xcac2ab80e10b96 0x295c33e88c11186 0x11f431986410fa2 0x154c64280cf08b6)) (q (w 0x231c41988bd0cbe 0xde417e801d117e 0x33e03880b70056 0x4d42da877709f9) (w 0x28b41338a0f03e6 0x11ac0208005013e 0x1bf432188251a9a 0x348c2e586710cba))) (q (q (w 0xa1c1428281131e 0x153c30b88b90a0a 0x23042ab898d0b3a 0x2dc067807b1186) (w 0x231c17e8071117e 0x1060158379003a 0x29d46918c831121 0x172c2f582ed03ca)) (q (w 0x22fc090898f0cba 0x10404888c30b3a 0x16742a7861710f2 0x231c067807b131a) (w 0xde445f80b705fa 0x7401588c100e2 0xac00e88c70c8a 0x7401588c70c82))))) (q (q (q (q (w 0xae0668a54803b 0x352444d89a910e9 0x1c623584fc8083 0x271205bcad51c49) (w 0x108c615802f0f6e 0x34846408d0f04b2 0x14945e583e5148e 0x19e433d8b3707f2)) (q (w 0x167c327860b15f2 0x216c5308e4d0b3a 0x14bc1f240cf8c86 0x19f445a8421153e) (w 0x18d432e82c70602 0x190c42d8645033e 0x18442f485eb12d2 0x264c02040e1819e))) (q (q (w 0x4a4343867301b2 0x244501828d0cba 0x29404d80a1012a 0x3ce134801d00ee) (w 0xeec079841b0841 0x190c42d85eb0c8a 0x33c4b486110bd2 0x2a2c40a41218c82)) (q (w 0x12bc23588dd112a 0x3e40b687bb134a 0xaac194816b15ae 0x10841f2800b15aa) (w 0x38409080f302ea 0x17a41dd8b0506fa 0x33c4b486110bd6 0x191400e885b04d2)))) (q (q (q (w 0x20c2067c6410c86 0x3863a68785184e 0x20b4008826f1351 0x205a079c01d0e9a) (w 0x48600e8897109e 0x1c7c29286330cf9 0x33450841378892 0x2fda0ebc01d0287)) (q (w 0x2e3404881ff8d8a 0x109c611821d06ba 0x34ca101c60f089a 0x9a44db42b58ade) (w 0x26d466785050656 0xafe00e89a311de 0xb2e2cf8c7b0cb9 0xbf600e86c51a59))) (q (q (w 0x109c17fc01d0d89 0x7cc1e587be8607 0x237452385c1027a 0xc0c40b88970406) (w 0xd1432e8a3f0c86 0x7417e82c7069a 0xcac213844d0c8a 0x80e33b86750596)) (q (w 0x225c46e813d1519 0x1b1400e887f102e 0xcac101834f0692 0x109c2268645003a) (w 0x3640ff80408407 0x1dc04d80a101e6 0x7436686e3084e 0x3840a88aee8083)))))) (q (q (q (q (q (w 0x4b460a40e187ca 0x3ce0028dd71c4a 0xf9407080070d2d 0x29cc020855f01e6) (w 0x26842e589310c86 0x24415a852514fa 0xafc2228449003a 0x19142138451089a)) (q (w 0x1061018a3f148e 0x1124378860d14f9 0x109c22682bf0082 0x177c53e40418406) (w 0x7845e189fe81c3 0x1d744d0826501e6 0x19140528643056a 0x2d42079c44901c2))) (q (q (w 0x3cc15a8ba30c86 0x1124101804101c2 0x106213844d057e 0x75a079c2b50cf9) (w 0x3cc063832b05da 0x50a020c041056a 0xcac15a80c705da 0x74020850501e6)) (q (w 0x2c0a020c641019e 0x19fa079c5c107ee 0x17ac52383fd046e 0x78623588b8825b) (w 0xa7c31481ff8dfa 0x191443c87bb13fa 0x7fa101c01d0082 0x2dec32e41ff8082)))) (q (q (q (w 0xcac1a48d230b3e 0x348a15ac67d1712 0x345433b83490596 0x14146b38135064a) (w 0x18a414a88b9056a 0x1eec4fe862b03fe 0x224400e80cd0e06 0x7fe02086fd0406)) (q (w 0x1bf40ff81e11311 0x23042ab8041003a 0x295a0f0c6410082 0x177c2e0806710ce) (w 0x1040f088c3148e 0x167c6568c5c83ff 0x19fc19582371a46 0x19c0ff863510ce))) (q (q (w 0x177c00e8a470b82 0x28fc02081e11186 0x3343c340418c82 0x8543b441e18c0e) (w 0x80e13e860483ff 0x12ba15ac3310f69 0xd242f742bf8e6e 0xb2e138802a858f)) (q (w 0x24c217ecb9d081d 0x743da43058d42 0xd5e393868686a3 0x114430a4379881e) (w 0xe4613e87b4871f 0x744fd81ff0121 0xf0e32088d8873f 0x151a1fecaa90d0d))))) (q (q (q (q (w 0x166c30b44038a16 0x106e0bc87f28833 0x1ec2221ca670d0d 0x111e2e68689019a) (w 0x14343588973010d 0x204c46580a90006 0x93c0a48181009a 0x3fc07d893302d6)) (q (w 0xbcc5f7870301f2 0x229c41b87f31616 0x9c4347853d00ee 0x232c3478a0a8007) (w 0x204c0b987d30882 0x21ec0da800302da 0x1d3a001c1a910c2 0x38442a440a9819a))) (q (q (w 0x1fcc1798ab881f7 0x5dc00e87d302ea 0x218443d8003119a 0x7413889a88007) (w 0xe001886110f6 0x234a22ac01d1351 0x106a001c0030786 0x21bc015881305e6)) (q (w 0x266c3f9441b90f6 0x1176220854888af 0x332165c6910595 0x29842fa4461803a) (w 0x8f41e186a688df 0x11bc0d1819d165a 0x6a400185f7042a 0x29ec601446f91b2)))) (q (q (q (w 0x2332240c65d1446 0x6541d78d5102f6 0xcfc30286031026 0x2a5433583550682) (w 0x1eec54984810c56 0x233c23788d50b9a 0xbb400e88a7106e 0x1fcc17782f111b2)) (q (w 0x1eb43c3887b05e6 0x232a19fc8db08c2 0x12e427288cd0806 0x236400e88db067e) (w 0x1d3c43d82f30fe6 0x29ec4c4433f88c2 0x29bc2948d7c88df 0x11bc46a82151922))) (q (q (w 0x11f4243847f04fe 0x10ec3e984c9012e 0x11742a388b7087e 0x233464785350a92) (w 0x7400188a7119e 0x1d3c43d82f311b2 0x204c0d4833f08c2 0x21ec17987f302ea)) (q (w 0x5ec6c088cc84ff 0x9f41ae83430466 0x9fc0a981790fa6 0x1c0c3c3833f0cbe) (w 0xbc417787f308c2 0x21ec41b88cf05e6 0x9fe00e81a90616 0xd0c3dd82b30d45))))))) (q (q (q (q (q (q (w 0xd6c1af822d04f6 0x233c0a980cd0e06 0xcfe32f830b106e 0xf5c21dc50d09fd) (w 0x5dc34d88cd1196 0x229c41b87f301fe 0x1c6207fc13510f6 0x152427e843f08ce)) (q (w 0x24c44e5850d1452 0x33e4310850288df 0x5fc466447f87a2 0x4d407f88cb08de) (w 0xb7c14a82a1064a 0x24c44bb89cb05b6 0x23540ca87d30f76 0x8b419c827b04fa))) (q (q (w 0xd6c1af81ff0656 0x20dc46787030e9e 0x9fc19f8813114e 0x6a443d8003003a) (w 0x36b207fc01d019a 0x331c40941ff8392 0x1c0c0158acb04fa 0x9fc07f88db019a)) (q (w 0x35b428040ff803a 0x236c28c850084ff 0x155c6a0433f9026 0xcfc32f864111a6) (w 0x1e8c0bc817f119a 0x9f41e787f30fa6 0x236417982ef05aa 0x233c195835b06ba)))) (q (q (q (w 0x3fc2fb887b106e 0x27f43d687030b5e 0x1b2237c01d0f76 0x19042f888d30c56) (w 0x1b22240c5af033a 0x18ac3cf85f1044a 0x121e32f86251a82 0x141401585fd0a91)) (q (w 0x172c240867f05aa 0x7cc10485b51072 0xc2fb887b165a 0x27f43438a6701fe) (w 0x120600e81a90f76 0x12360d186350be1 0x16bc2468a7b0901 0x3ec4ca44818bee))) (q (q (w 0x10fc263854a81f7 0x1d3c24088d8892f 0x9f470a448188de 0x3ec24b81168933) (w 0x266c68b827b04ee 0x1f4c0bc87f305e6 0x236c19f85cd0932 0x229c41b88cf0902)) (q (w 0x7407f85f710f6 0x1e1c3a787030b5e 0x2b2c14e40fb8f5a 0x45e43d87f305e6) (w 0x17dc0bc827f1025 0x1c0c2d7811711b6 0x236c07d88cd0f5a 0xbcc1a08d8e822f))))) (q (q (q (q (w 0x1f4c13e835f06ba 0x7443d88db022e 0x45e07d88cd0e06 0xbbc16a8a7b090d) (w 0x233c13e8da306be 0x3fc2fb887b106e 0x1eec4fe87030b5e 0x360c08b846f003a)) (q (w 0x7406680fb119a 0x45e195835081f7 0x6a410a826104d2 0x3ec46a80ff0356) (w 0x1e24149427f8006 0x1744b8819f0346 0x17dc5cb80d9165a 0x6a410a82611286))) (q (q (w 0x3ec46a80ff0356 0x19ea001c27f0006 0x291a02ec34515a6 0x1c3c30940fb842a) (w 0x8242da85cb1902 0x349c3f940ff83e6 0xbcc2f4867304ff 0x2e343b48c490c26)) (q (w 0x21ec07f8c390d4e 0x33438181a911a2 0x235c00e868714ce 0x182c13f40ff8006) (w 0x320417682f30bd2 0x9a46af835f0c6a 0x155c066870301fe 0x234443d81a911a6)))) (q (q (q (w 0xc46b801d11aa 0x6a407d88d90c82 0x288a07dc00311ae 0x139c22b40ff8ae2) (w 0x182c5bf865d119a 0x26442e18c4715a6 0x9fe6af826911a2 0x1dbc14ec2d51b0d)) (q (w 0x27f41788b170c4a 0x1eec01587b50eca 0x233c46a85570d0e 0x9fa19fc8d3106e) (w 0x235c134833f042a 0xde445b433f91b2 0x172421384170796 0x98c654861700ee))) (q (q (w 0xc46b86a7171a 0x1a6c1ea896e86f3 0x174c1508265032a 0x189401081ab0362) (w 0x15cc15785750b6a 0x20e43b28a6713fa 0x284c34387bb0b1a 0x23545068ca90aae)) (q (w 0xde40f982150412 0x20dc467801d067e 0x235c0d4887b114e 0x234c07d88db0006) (w 0x2332010c8d901fe 0xe0436288b7089a 0x185434f871b084e 0x172c2e986630ba2)))))) (q (q (q (q (q (w 0x15cc2ba85b50362 0x1a1c2c6876514ce 0x82446a8a0d0aae 0x6a41bc81f3042a) (w 0x21ec4538837119e 0x18bc469800311ae 0x236c46c801d0c5a 0x299c33285b4867f)) (q (w 0x23542ab86870f6a 0xde646981f3042a 0x19942d980550b69 0xac3da8a6705e2) (w 0x9fc46a85570d0e 0x7419f826906f2 0x234c010862f11b2 0x233c07d88db01fe))) (q (q (w 0x235c0d4830b10f6 0x28fa010c2470006 0x2362010c0210786 0x177c33d88390c6a) (w 0x20e41a2800311ae 0x3fc51f40558352 0x2fec58b8cb881f7 0x204c0bc87f305e6)) (q (w 0x20dc46785170a32 0x31a07fc87b114e 0x2364319867d1c96 0x9b407f80c791b6) (w 0x2334468873d10c2 0x141400188d708b6 0x106c06340ff8972 0x1cf4066870301fe)))) (q (q (q (w 0x12e4362850511a2 0x235c22d88cd1272 0x31e01084270006 0x11d412a8a8311a5) (w 0x23542e48b7503e6 0x1f4c04088cb07a2 0x5207fc3cb116e 0x1ab41378da31336)) (q (w 0x12141f583a90e36 0x3fc46686c51272 0x204207841106fa 0x1b8c39480c70fa6) (w 0x24d438186b30e9e 0x233c45b80cd0d9a 0xc46b887b114e 0x109c07d802110c2))) (q (q (w 0xd2c09b88d8802b 0x142c28688db1026 0x232c22688cd11a2 0x233421381a90d8a) (w 0xc46b8015089a 0x8440f48054802b 0x6a452381f512d2 0x15607d800311ae)) (q (w 0xca063ce0104a1 0xbcc07c87f30076 0xa844b882db05c2 0x9ac3e98c09017a) (w 0x20c042808104da 0xabc127857500ee 0x6d423a839b0396 0x273c2cb859d1072))))) (q (q (q (q (w 0x21ec2c688d90b3e 0x1bbc371800311ae 0x22dc34387650d9a 0x31a01dc02110c2) (w 0x185c13480858836 0x7cc10c82110076 0x236c00188d70352 0x218436686e300aa)) (q (w 0x31e00a88b70042 0x216010808510c1 0x3c431b852b093d 0xdec0bc84e702fe) (w 0x167c2ce80451072 0x16c46c847b0176 0xec002800b148a 0x9a413786170fa6))) (q (q (w 0x15446d88d1010a 0x8443086cd0dc6 0x235c5f38015116e 0x31c4c885c90006) (w 0xd5416d403b81f6 0xfbc3d7866f0c3a 0x92c5b8840f0e32 0x1b3437780cd0f5a)) (q (w 0x26a2022c9350e52 0xe04022841b1c02 0xabc2bb857508fa 0x167441c81b506f6) (w 0x163446c859f139e 0x21ec4538837119e 0x1d9400188d711a2 0x236c01088610d0e)))) (q (q (q (w 0x204c1798d90808b 0x9a402dc86f0056 0xec02280858c2e 0x22dc02a88db10f6) (w 0xc46b8be7002a 0x172c2e483cb1322 0xee07d80c70b86 0x3204200860b1a4d)) (q (w 0x288a022cb890c6a 0x29fc3e980811352 0xbb417987f3008a 0x2344134802b11b2) (w 0x273c46c405591ae 0x185c063c58d1bf2 0x235c43d81a900aa 0x1d9446a80150006))) (q (q (w 0x218445b803b0d0e 0x31c43d40558042 0x1a1c3b288610006 0x15446d80850042) (w 0x235c43d803b11aa 0x8fa01dc0150006 0xa340cf863f0746 0xec010841b11b2)) (q (w 0x185c13486110482 0x236c00a800311ae 0x235c586893706ea 0x1562d780150006) (w 0xbcc06784e70fe5 0x1542f4802b11b2 0x184401d88d110f6 0xc46b861704d2)))))))) (w 0x55802a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74961887142624318423302241),(1,117659958911062),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,657604719695413264),(10,963885231437250646),(14,129),(16,117659959418966),(21,8590393392),(26,16617053857904989653505839888341221385),(27,123616354638624696366809105),(28,1139543212648267957),(29,963883582169808982),(32,1139547611097399374),(34,5132066196709629925988871207002265),(41,262473514573408822846990909467),(42,8560253120585638174806),(43,1080966172666945587),(45,7895782993025240064048),(46,1139540460647653546),(52,74962256289190918019350625),(53,16616688715103144019930474951534026758),(54,1666395640982986802),(55,136351992471686),(56,1558296054712688666),(57,136905037275306),(61,76473450479740095162982606),(63,12322888955985366491143),(69,16644284432),(72,1425454),(84,2891904),(85,1121528812326690992),(88,9187564045973885362352),(91,114363102052491),(95,7160007532965636818155544122769437),(97,936862535436583047),(102,3383424),(105,103366643605651),(108,103366643761299),(109,113809789468807),(110,1139547610761928917),(112,76473450479740094089068732),(113,3166841946425577600608726120151796729356886022),(114,37783101309053563100700689),(115,104581381609634144050708506),(116,25942769225122153660684405521167855167062856146970),(117,65288783476244755810246792),(118,2596428233943016878787258321485853),(119,114363102224523),(121,1062978719844016334),(123,134700644655253),(139,1548336),(144,11806925115755695177784),(147,819741454247182390),(148,92918531571846),(149,1085492869623087313),(150,9335137998015013953709),(156,69520134529876093897367686),(161,8590426168),(165,968374536943911051),(172,4949452702198146668784348896100498),(173,136355549028477),(174,117570471080877648846643206),(193,80273610948643),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,14905419600110310195234),(203,1540281106178818070),(204,95117554827398),(205,99515601338502),(214,11142099159290017587238),(221,10847144907794660253719),(222,2842752),(230,467997858884264306003884032134),(231,1035927981128999046),(235,491576),(240,576522881690370096),(245,1080977721432080433),(250,1139543212648169648),(255,1040445325121503367),(257,13577380161132188794897),(258,2150183021712667094620374800023562),(259,747805852612901954708832616486),(262,1139539913509036205),(269,616564870211096046638890344652),(270,70730646913613845308473515),(271,1053937981860438154),(272,1053944578930204810),(273,8633913996085943459883),(279,1058448728716075162),(290,8634125679572349976777),(294,3288653839),(321,7583793199),(324,15827788350986566361114),(327,131953275027600),(328,4612095886679368613917),(334,7302553856236453104770742550421544),(341,100067639189650),(342,56221839838157080735432850),(344,24830951459),(346,70372703993885),(348,114852675792881974466011165),(351,1932092074401251350),(352,100949475365900790123339790),(354,139102986346675),(355,1139531665762640045),(357,7583760431),(358,1058448727910498350),(359,100615448510488),(360,7859263338288086687922),(371,842273747041992855),(380,74955503988154381854113816),(382,827014676889547573699134742542),(383,6510313552),(385,14026547292),(386,70376529477682),(387,136351858475160),(388,8264988106420663017523),(417,2515266397298923014271456770277404),(424,491568),(427,2744448),(438,14794739153262386675778),(449,1540281106246066198),(451,103375480398456633684475911),(453,1085496717980852429),(454,12027736550504451858438),(455,1085497266461343889),(456,70376327970833),(458,7933036814229268979851),(462,2031845),(463,1441281085924638737),(473,626471413208844988087312547984),(474,132506990485703),(477,8634013089031708352683),(478,1139547061341659341),(480,8892123369431062618246),(483,1049431081818857606),(484,1008906378532036633),(487,15089945614031377539106),(492,12175256455500821782538),(493,106394770402106483938426977),(494,454634856505781752285016908601761049657410),(505,129205167079563),(510,576520133112578090),(513,12987084357369814802520),(515,16644841500),(518,1504246261309063238),(519,1504246261309063182),(520,1504246261309030414),(521,1504245711217672206),(524,1085494517749383337),(541,12765583798203610013722),(542,136129065463174158265326177157794008154129),(545,2973824),(547,563013732679901244),(554,463901001410535438),(556,626470506366937860168507170961),(558,12987084350772745043985),(560,413),(561,2028466291749516073564784185065478),(566,1026944424662892697),(569,12470404365078758055954),(570,4722830383870988599310),(575,896373164474025087224644976666),(580,6715051743127529766928),(582,9335174029561348718773),(583,9335169510015715664027),(588,13577366650333239713809),(590,1134986277444886544),(596,1540279456911474758),(597,1540279456911474710),(598,1540279456911376406),(599,1540278906820018198),(601,9298240005718076661856),(612,247614909629780805311978291224),(616,15385066493217537122330),(619,1121521666105204940),(627,1121521666105114777),(630,9150593986187239162008),(634,1121522215793639576),(636,1558296054712647754),(637,316941969902793787345656692762),(639,1558296054712582170),(641,1558295504352788506),(644,12987084341976249262157),(650,123315045737123898500644930),(653,2515266406971510306941989988876316),(655,8301953677456122576942),(658,1139536064882999453),(662,15235342503),(663,7896026203352466571403),(664,13651072556336153288754),(665,7140032177226189398194074076061783),(666,1585329197751697487),(668,12765628834750780792858),(669,38689574294818503111663663),(674,576493741612023834),(675,1585337444088905816),(676,1585337444088905808),(677,1585337444088873040),(684,1917155),(685,15705358563),(686,1859799),(687,846779546699481258),(703,8892380109248801398926),(704,128106460790951),(707,70375254491224),(713,1621353597059530792),(714,1621357445551554600),(722,1117024664621465800),(723,1117024664621465768),(725,1117020816129196200),(726,1117024664621293736),(728,63145347830456800377835441619514777626),(738,118211392782471),(747,563012083009781840),(749,307042076882487431396084695084),(750,13429788193594314162220),(758,1121528812594897041),(760,9335151511563211866284),(761,76171219020335037466517712),(768,8389091376),(783,940939013525417482114432458781),(792,1675407238955171892),(797,1080977166776877137),(798,136355885252788),(820,579416089308092343225110610058),(832,1139544860908814445),(834,109412398870107956041179215),(835,3473536),(842,14351864145614343323654),(843,8486466158039661658246),(844,14315123789751604543522),(845,14942159955973048975366),(847,15089887040847405711394),(850,1914088672417366058),(851,8486322025807343861928),(852,3547451),(855,3186959),(858,3547409),(859,76473708761182573218447534),(860,114363102478491),(862,2028456387020017684960776139390982),(864,3514653),(865,3547421),(866,70375254491216),(868,14794739135668052885538),(869,1139543212648112304),(870,3539072),(871,680124364347875382),(872,10884029392041627942946),(873,11031603344631304355874),(874,1139544862318362829),(876,11807033199947460640816),(880,255041945181199821217651351566),(881,3547439),(884,1117027413601517748),(887,3547447),(888,113811266068650),(889,1135020366264647741),(890,3416379),(892,1418692713071067178),(894,13825130574),(895,1013412181142814858),(896,80273610948709),(898,1008892084880908347),(899,8486322008206566809616),(900,968376735967191175),(902,3547457),(904,2028448957264014187361744988487686),(905,3187015),(906,14647165200672710262850),(907,247615513981987629636415406086),(908,14942313105852063088706),(909,15052993570294320398402),(911,1085492868750647503),(915,3481935),(916,3514703),(921,563012083009585200),(923,3514711),(927,13356005721448725102666),(931,3514715),(933,1630361895557636173),(934,1035908187906162790),(936,616566986052672832369568940239),(937,13577312604388730871887),(938,3514721),(941,1080944184179867760),(946,3481959),(948,11806758476523108302904),(949,136349240868998),(952,3383659),(953,2973999),(962,1053922586415644778),(965,3481969),(966,9187505471138766872729),(967,8855473083357954695207),(974,130307833077937),(978,1441220604195176496),(979,68725987041368),(980,8634008574435555172495),(985,138554573062273),(986,8590426160),(987,102265051635847),(988,616565172368750461553464697032),(989,3440768),(990,9187582063123053093072),(991,27808651491857247890653210),(992,109412615340170),(995,100949254004974105169363023),(996,72846488553454369890590864),(1004,576511335945879578),(1012,684627416971264024),(1013,1540281106246066246),(1028,32342160285473544417697806),(1042,574473699432974587808892387495),(1044,927821796849270862),(1046,819735405792378934),(1050,1053965465020031072),(1052,963869287847886934),(1054,80273610948698),(1056,1008886590141939808),(1057,623996742093032377856596467912),(1059,129207784521837),(1061,1026919683100868776),(1063,1441222253462618141),(1065,76473708761182573486997692),(1067,1135006073687965820),(1068,9335137998015148269772),(1071,72846340947973834312122568),(1073,9335151511563211866289),(1075,121509860958346),(1077,1585329197751664657),(1078,1080987613143703607),(1079,8389001245),(1080,436899747295887408),(1097,11585037196439035723823),(1170,12322934001327489499206),(1173,125359158403281),(1174,113813011112078),(1175,576491542320398358),(1176,3408000),(1178,3506304),(1179,9298244509318241714379),(1180,70375254458448),(1182,576519583088295974),(1184,9335151511563212128460),(1185,1058448728514674830),(1186,11142297321521979711530),(1187,175929444204591),(1188,1080949679992873053),(1189,8296332496021207130562548075782162),(1190,113813010046991),(1191,1080949679992578107),(1192,576493191252230170),(1193,113811266068646),(1194,38690238400125353480118301),(1195,11142315338119512449038),(1196,1013423728900579470),(1197,824256598410469415),(1198,1053937981860438171),(1200,1504253408134668358),(1201,1062978716488294539),(1202,139104596893867),(1203,1445688469694529562),(1204,1139543212648366288),(1206,1139543212648317130),(1208,963850593868234838),(1210,9187577554574884929689),(1211,3449143),(1212,68009973379526243141140614),(1214,3383643),(1215,1589821252104175642),(1219,68723436568618),(1220,70376529608786),(1221,1134987379708313724),(1222,1139536065151606984),(1223,1121528814205796553),(1224,129207784546474),(1225,3481903),(1226,6510313560),(1227,968387732895359118),(1228,1026944424327389391),(1229,53330005327897),(1230,827014676003959742973000204302),(1231,576493741612089370),(1233,16980418780),(1234,3449175),(1235,3383639),(1236,4722830383871055749134),(1238,1396148323769171990),(1239,38689205292383034577305622),(1240,3121280),(1241,14315123807345938333762),(1242,16980418748),(1244,102814740168794),(1245,1058448728581857446),(1246,38687840102695747849527322),(1247,102816082477195),(1248,8633918497494601515146),(1250,113811198787734),(1251,1414163272303042586),(1252,12987084341976316436560),(1253,3416411),(1257,28455182449),(1258,1396146123604959254),(1260,563012083009732650),(1261,1040432130981970062),(1262,126450683011155),(1263,138548934582331),(1264,1035930179346415677),(1265,1139543211440201929),(1266,1135035759427665981),(1267,102816149790859),(1269,9150670557827942449320),(1270,134702658117778),(1271,72543814295617704243101838),(1272,138553498763357),(1273,129206173802669),(1274,4722848401019082522671),(1275,1080987070167130256),(1276,1040445877024571527),(1277,1441222253261217809),(1278,3449203),(1279,8634008580482332213386),(1280,1053956125546889354),(1281,833263249520951440),(1282,68727060521007),(1283,1035927975893524519),(1284,13355924648406880313355),(1285,576514084724932637),(1286,9298244509318241452204),(1289,576519583088328746),(1291,12322888959833724805134),(1292,2170465435547780508135207559380998),(1293,8892375592454631850127),(1294,3416435),(1295,576487143736950822),(1297,835670),(1298,828762947891413043),(1299,936862532081139847),(1300,576514084724908058),(1301,1630361895893024810),(1302,8633913992245169733770),(1303,1085491220020134095),(1304,1396148323836420118),(1305,136349642858551),(1306,1117021362932006955),(1309,106394622792125096169054300),(1310,13208332681418425950255),(1311,1884387),(1312,129207784136843),(1313,130872714015405558066536474),(1315,1139543212648317098),(1316,203426093613106),(1319,9335115473968086614172),(1320,1058448728581857422),(1321,139102985822269),(1324,15033884768),(1325,15033172022),(1327,1666385743700254775),(1328,2040035),(1329,1859767),(1330,136355885293748),(1331,3481963),(1332,139104060407989),(1333,130303873360014),(1334,103915594293390),(1335,96218677321870),(1336,12322861933837510909966),(1337,3416427),(1339,1085481323139809415),(1341,7181459542),(1342,9335115476167445512380),(1346,2150183023526277184971203076702218),(1347,131953073455153),(1348,131951059410991),(1349,53330273763357),(1350,576493741612130330),(1351,113810661916807),(1352,13577366650333239574576),(1353,3449191),(1355,100949106403997718168084494),(1356,114363102478511),(1357,1080963428250878096),(1358,74962293209726508034818248),(1359,128657693171867),(1360,1026944424662982860),(1361,1121521666642092236),(1362,1026942225639661710),(1363,129204361674891),(1365,113813011087535),(1366,4665484109443757495728421985124487),(1367,576522881958805552),(1368,8486511180284925698087),(1369,12618608822715979259926),(1370,576529478290440221),(1371,188030850195478),(1372,70372502659089),(1375,576522881220673615),(1376,596757829582516449792287637680),(1377,8707872105871979651168),(1378,4722848418613416312911),(1379,563003285842837578),(1380,2028466290842674116885172300431366),(1381,175930249510941),(1382,916185040805901156987932467227),(1385,134702725243050),(1387,14362820694),(1389,1139539913509298381),(1390,96768432914478),(1391,792726998207307791),(1392,114363102445713),(1397,114363102478471),(1400,1085491219147604103),(1402,114363102011463),(1403,1950088878576943126),(1404,8486466158589753508040),(1406,8744783635362923315400),(1407,1139547061341618381),(1408,581901340111485295569820836040),(1411,100949475365906288218857546),(1413,1441214006856900633),(1415,4612122917624927969328),(1416,626472924366164552817562976456),(1417,103366643826845),(1422,1053937981860438159),(1424,109414501771908560867213354),(1425,145657470096019569166547312004427082432546),(1428,1711543788650594357),(1429,14315123789751940145186),(1430,846779546498138282),(1433,1117007068609249389),(1434,1008892086827352125),(1436,579425459516329135913662243016),(1438,1139544860908806301),(1440,792729753094414482),(1441,8264843986837359870045),(1443,9335137998015013961932),(1444,2974039),(1446,1062978719844114637),(1447,175933739761724),(1448,70730646913613844503167147),(1449,307042983687456028022492430370),(1450,1139547061006074073),(1451,562982392235900954),(1454,1441222253462593561),(1455,132506990485680),(1457,27808651491857247890653213),(1458,13318999609771288756258),(1459,76473192009122789901680778),(1460,132506990739537),(1461,103916064104594),(1462,6899902037117254189202),(1463,842273197286178962),(1464,14905419600110645796898),(1465,12618036867212637823055),(1472,102816485294234),(1473,1441222257891827768),(1474,175930249535536),(1475,1139539913106481325),(1476,1139547609687875765),(1477,247606446115881703097323814922),(1478,8597218666330316988586),(1479,1441220604195102737),(1480,819754099772031030),(1481,132502896590993),(1482,1585329197751664719),(1483,1058449279075868826),(1484,8486322025257252274310),(1485,4722830403664949731407),(1487,136128400889713847613745612530154444308486),(1488,1139544862049927341),(1491,8670987639222433071242),(1492,1612347497450889286),(1493,7416487435122425118868),(1494,896312544523829383),(1495,1121523865061097589),(1496,1085463728604979342),(1497,114363102445743),(1499,842273196279382070),(1500,1058470171071824010),(1501,1080965627274166416),(1502,15503638582),(1503,12214517814),(1504,819708464468508697),(1506,139102986313901),(1507,1049465169229701254),(1508,1040428282691272873),(1509,1139543210836074669),(1512,1085481323207401670),(1513,1630433364417462314),(1514,134702389682322),(1515,9335169526511208620205),(1516,1950085030084952078),(1517,896344759033901351275193958474),(1518,4722636731286102032410),(1519,1135011021960085660),(1520,100953792403915246131601422),(1521,98416425255046),(1522,71333560175304735186067596),(1523,1085496717980573866),(1524,3367548648892260790728930442054176270729756678),(1525,842273197621723275),(1526,788210208669253766),(1528,1396148323836420134),(1530,1441222253462552605),(1531,8265082711149895884847),(1533,123314123386405014953541657),(1534,2089335797133173826439968242941962),(1535,9335174030110903509197),(1536,13651113082135461191735),(1538,72543814313632103021019278),(1539,15200693639617891115056),(1543,31738066224965565326655522),(1544,1053956125547159690),(1545,100615448510550),(1546,963870386017198219),(1547,1058460825156141226),(1548,9298244509316563935374),(1550,76170628643448889009602715),(1551,96768768565387),(1552,127007553347719),(1553,2629760),(1556,128649773473882),(1557,1049465171377447046),(1558,1035947225669755014),(1559,71333338764784021524627473),(1560,819708464736944157),(1561,71333560152741101678542877),(1562,842269349062525062),(1563,103366643761291),(1565,846779546095444141),(1566,1139547060938694829),(1567,1139547061005811892),(1568,102814606057614),(1569,846779546565034131),(1570,8670996648620509708426),(1571,102816753819818),(1573,9334894774494990540970),(1574,6862977020473640075402),(1575,842269349196808334),(1576,1080977169931051089),(1577,138548934877277),(1578,1008891537675518010),(1580,1008908581582118970),(1581,56826228627673894269403165),(1584,136354542829625),(1585,12322906976431257542726),(1586,846779546229489707),(1587,96217603424391),(1588,118209245298823),(1589,1035927977034801206),(1590,1139513522210095274),(1591,8670987641421523443850),(1592,1058470170803527855),(1593,138553297805468),(1594,1040445325188653191),(1595,96768768532615),(1596,4722848418062922276878),(1598,8633913992795529773222),(1599,96768768688143),(1600,1139547610761617589),(1602,8892357587952868196564),(1603,1139544862318485692),(1606,702640713217318928),(1609,13355929156955920621615),(1610,1013423729169260689),(1611,891813343278465159),(1612,1117015863091470423),(1613,1117015867252736089),(1614,9298212923638247186507),(1615,7896134288640320413774),(1616,8634085116382599127127),(1618,128104850071694),(1619,1053956125748215946),(1620,9298280541963685331113),(1621,842274297670394003),(1622,11879317564),(1623,6936818041062713122950),(1624,8855364996965891448886),(1625,84122774093878),(1626,1892406),(1627,1121528814205788361),(1628,175928370495544),(1629,4722848400468722704410),(1630,100949106403997718168330257),(1631,1859751),(1632,1612347497450889254),(1633,9298086833846011830353),(1634,7600761199081552486428),(1636,130305752514731),(1637,1049465170437791912),(1638,108202698242195238399959087),(1641,614091105974070521880817033383),(1642,579425459516324627911827079302),(1643,579425459516324614717687545990),(1645,4219253764885110406635521900691482),(1646,11806492736653476880413),(1647,76473450479738993033724076),(1648,31738066224962816010682402),(1649,132505044328583),(1650,824254949210833034),(1651,8265069165717538734161),(1652,936862533691826311),(1653,1589820702147141654),(1655,828762948696924295),(1656,136351522848936),(1657,8671005660219421343883),(1658,100615649910926),(1659,12618581870388051640342),(1660,13355924648408021327914),(1661,8892389113699277291697),(1662,1058449279075877039),(1663,1139543211641249949),(1664,1666395640378908759),(1665,1139547061341356205),(1667,8412557571359201657000),(1668,1026919682631073959),(1669,136349911851101),(1670,8486515703133926711498),(1671,76473450479738993235148974),(1672,846779546565165203),(1673,9298240006267967250602),(1674,1139513522210095258),(1676,626468388938715869480406302854),(1677,810742502202212376),(1678,1053941280395296874),(1679,846779546028318867),(1680,1026919682631098536),(1682,8486430115490425069607),(1684,126451018653786),(1685,1008919573410086987),(1687,70729023428980979902242951),(1688,1035926881885814886),(1690,1630433370859986986),(1691,1117019163639275559),(1692,8670811988390866698375),(1693,123153960378422),(1694,1441222257086529583),(1695,11437247068317056942099),(1696,13726043990878331502642),(1698,15828315339213513621526),(1699,62568515887658852229988495),(1703,792729753027199111),(1705,1914089222441812010),(1706,8892357580805170086086),(1707,932341891634380939),(1708,932345739992227975),(1710,68915671611061580860604555),(1712,70729798187724076016025735),(1714,1013431426086387854),(1715,576511335945920538),(1717,1558295504688332826),(1719,9335137998015349260457),(1720,1139544860908789941),(1721,8412728728488490205391),(1722,9187564041576979701936),(1723,61479310086317331555417466732972146722),(1724,9187577559522083152025),(1725,871584749912737490003192111121),(1733,13429788193594314154028),(1734,59485224696296469153607600217912557602),(1739,11142189231282564972561),(1740,819723858168447030),(1741,9298001285247925452954),(1742,932341891634348167),(1744,977381183086927926),(1745,1441222253194059793),(1746,6789090952341407989849),(1748,1121528813870096557),(1749,4722803379867558158358),(1750,932341341542989959),(1751,1067478468093370536),(1752,70729798237272470224715911),(1755,927820694585819217),(1756,819738704729284624),(1758,136351656902713),(1761,4722722300228710776849),(1762,1139543211641364653),(1763,136349105922095),(1764,11807033179055128543279),(1765,96723363809133164656787503),(1769,76167713706561583562055768),(1770,819734300642910255),(1771,8486466158036507517062),(1773,13355924651156800397354),(1774,932341339932147846),(1775,815235655328219274),(1776,563003285842878538),(1777,13208332681419566997542),(1780,13651032017342168522807),(1781,594245071879327059109264850984),(1782,9298244509318241558704),(1783,122407096840672632358789126),(1786,1026919682966642856),(1787,1049464069583937707),(1788,13208350699117684908079),(1789,1117021362930966571),(1791,8855491099955487432747),(1793,8855473044873370263623),(1794,1139540460714565787),(1795,1117005966950015057),(1796,9298122867041077305433),(1798,8486186877131357364311),(1801,1058470170803527819),(1804,626468388938756412872705859722),(1805,76169927396920719559073873),(1806,8855401009271242760281),(1807,7895909108658951888924),(1809,1117005966949605391),(1810,113809789468811),(1812,827018908129880225243500044335),(1813,76171182140359338062487722),(1814,1035913683047768091),(1815,842273747645841542),(1816,8671005660219421614219),(1817,9297807593624872656977),(1819,584378731421040985658298343599),(1820,136345952165917),(1821,100949475365906288218857486),(1823,76171182131349388753494155),(1824,6936818045460759527558),(1825,102814740168732),(1826,1080966725309087856),(1827,12987016787981838704669),(1830,16175112400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521674 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185c134805b10f5 0xc46b896911b6 0x15600a805511aa 0xc46b859711b1) (w 0x1dc211400380aa 0x16e430887b1352 0x16c1378ae10fa5 0x1a1c3b2857706fa)) (q (w 0x6d402a858d0076 0x5400188d310f6 0xe00e802110c2 0xc8a00ac3d107f9) (w 0x140a010c32512ba 0x221c01dc46b07a2 0x19ba02ac87d10f2 0xdbc122405b9362))) (q (q (w 0x2be41fc8b38810b 0x2a742dd8af8818f 0x157453085690ab6 0x12ec25f871a819f) (w 0x3ee1ab87c681e3 0x3fe218842b0e35 0x250c117802d17c5 0x6a61c1887c826f)) (q (w 0x46c08a8beb1059 0x2945f5813719ae 0xd820e5cbb7138a 0x72a11fc70d04d2) (w 0x4dc4ff41cb977a 0x152a122c0a5138a 0x223213fc4c119d6 0x266440680dd0522)))) (q (q (q (w 0x222c13f887f02e2 0x1fb40018883003a 0x28b42de887d084e 0x7cc1e5824510ea) (w 0xbc6748dad084a 0x2a3c07c811b0216 0x91600280a5138a 0x162c3078ca50b59)) (q (w 0x117c54c42af8c82 0x17942de85df125a 0x2f04587888d0cfe 0x57c0b6887f0fda) (w 0x5440b8816102de 0x914003800510fa 0x21d413282691b5a 0x26f219fc0a51286))) (q (q (w 0x25fc2a443798662 0xf2c09a887f0a1a 0x109400e887d084e 0x2ecc1228149101a) (w 0xe6e052833f0062 0xe8e0d18a6d1659 0x2e41cd844d0526 0x2ecc0df821514a2)) (q (w 0xe6e052833f0062 0x21fc3f68bc11271 0xe6c0a8817102da 0xc45d98427003a) (w 0x9140038005067e 0x1a2c28c86c482a3 0x146b08a2c867f 0x22221cdc151014a))))) (q (q (q (q (w 0x396213844d01ca 0x15243a7897d00e1 0x2234072887f1a76 0x1e743e58a7d1866) (w 0x4d444184270172 0x21f40a4880d194e 0x29413283970006 0xc46d6831d110e)) (q (w 0xe6c0a880051822 0x1a943a240e5848a 0xfec1e58c3309fe 0xc7407283bb0842) (w 0x22146d6826503e6 0x304440683990062 0x221c1cd814910fa 0x14122813502a2))) (q (q (w 0x162413340e5814a 0x19a20a8c0a51732 0x108c210815100ce 0x32d410e4245814a) (w 0x18c712820b096a 0x72c05281510cd2 0x19c1f2406381ca 0x294031842507ee)) (q (w 0x18e07281cb048a 0x2940318cb51731 0x2e4149406381ca 0x18345358a6f0417) (w 0x99c5cc85850b86 0x2940a886f11766 0x272210ec0e500c6 0x14344be874f003a)))) (q (q (q (w 0x21f4286807110fa 0x49c4068135177e 0x9f41bc424581ca 0x11343e58889003a) (w 0x2034122887f02ee 0x72c43a8135024e 0x109c072821d03e6 0x2fd409e8966824f)) (q (w 0x7443e827d0662 0x11343e5880d1112 0x91643a817702e2 0x21f43f6801d04fd) (w 0x91443f827f81f2 0x271465981150006 0x7cc0e58427024e 0x18c10e8217105a))) (q (q (w 0x4f421d412781ca 0x25a42be8c2a848b 0x11042018889111a 0x20340b787cb003a) (w 0x269c4e5874f048a 0xc256827f0e62 0x3e465981150d9e 0x21f41be882d10ea)) (q (w 0x22341958a4e848b 0x2034286829116c6 0x271213fc87f10fa 0x21fc13f8145048a) (w 0x20b40f981cb10ea 0xf2c21180e5042e 0x49c21085bd07be 0x18e031821d014a)))))) (q (q (q (q (q (w 0x49e09e83310a89 0x18c00e8171101a 0x21d410e81f310fa 0x152031c0e50396) (w 0x16140018bb9037a 0x99c53781cf0c8e 0x36f442740e580c6 0x15120e5c01d02ea)) (q (w 0xcc409e80e503e6 0x21f400e800b10ea 0x12bc5a48cf881cb 0xe1410ec46b0aae) (w 0x221c0f98bbd110a 0x45409b83290006 0x2edc0b580f917c6 0x18c43c887d01ca))) (q (q (w 0x7cc5cc40e58016 0x7443e813d0a8a 0x307a122c8750662 0x9143238979195a) (w 0x394416801d0662 0x2edc5f5424590ea 0x396072882d048a 0x22141c2821d10f9)) (q (w 0x21e409b8887177a 0x4de00180f9000a 0x7cc09b82b510e9 0x31dc00e826704d2) (w 0x18c0b5811b005a 0x20340b2802d81ca 0x8761428d4e826f 0x203401687b701c9)))) (q (q (q (w 0x14e462d85b6848b 0x9fe1e8897d0ee2 0xa462828b891115 0x221c0f983d11425) (w 0xde64428a5104c6 0x182c4c6854d1049 0xd1402e867d0f3a 0x220c5c8829315a6)) (q (w 0x38a02ec2570746 0x1b0c071c36105ee 0xd0429c87490e1a 0x221c02e888d0a26) (w 0x1f2c41588771102 0x31ba02ec269003a 0x6fc1bc805d197e 0x4c00288790392))) (q (q (w 0x21f43f6801d026a 0x1de4148828880bb 0x38a144c3d11456 0x1342071c5130682) (w 0x318c2e587231866 0xcc21c860506fa 0x37d414281e71112 0x22345de88850512)) (q (w 0x1c0c35f878701c6 0xc74134888704fe 0x99c132894303e6 0x1fb4122887d00ba) (w 0x5dc0ba87cb003a 0x4c0168135026e 0x21dc440888301ca 0x203403188791056))))) (q (q (q (q (w 0x1761988350805b 0x2bf2071c1670059 0x185c38d865308fa 0x30bc21684331aea) (w 0x285c444869f084e 0x9f413a827916ba 0x174381872904d2 0x220c066864d126a)) (q (w 0xc41588771102 0x740ba87ed110a 0x4de61181ca81cb 0x1dc43c80e50c82) (w 0x190c09b40e5803a 0x2c82072c01d01ca 0xe7c3b4888703e6 0x1a1c0668a670e06))) (q (q (w 0x18c43c8647110a 0x1f2c0728875003a 0x36f4406802d0126 0x4de03181750c86) (w 0x4ec0aa8035015d 0x144435a89cb0a06 0x202439587230a1e 0x2b1201ac3d1081e)) (q (w 0xd421385530a0a 0x2204443887d08d6 0x1dc43c882b10ee 0x740ba87ed017a) (w 0x24c3e581370006 0x26404f882d101a 0x1e6201ac063005a 0x18a46de89bb047e)))) (q (q (q (w 0x31bc2aa8a61197e 0x21f414a801d08d6 0x2be5cb822f0656 0x4dc0018175006a) (w 0x24c3e580e510ea 0xb404c80e3101a 0x10b45cf403580c6 0x154562838706fe)) (q (w 0x11ac1e887eb133a 0x21e441588771102 0x24d43a387370e52 0x1dc031887d110e) (w 0x20b405e80930f96 0x12e4001809f0132 0x4dc0018035015e 0x5d400e80e510ea))) (q (q (w 0x26404987cb01c6 0xb6031880d005a 0xb201ac27d0c01 0x74054402d82e2) (w 0x151c21b8488815f 0x2be00e80af0a96 0x20343e584371415 0x2f043f6816d02e6)) (q (w 0x740318879015e 0xb643e802d10fe 0x24e2031c1bd0a71 0xccc02d40af886e) (w 0x38e3a38d6a80b7 0xaa072c6451239 0xcac0eb413784d2 0x6f619987be82ab))))))) (q (q (q (q (q (q (w 0x72e48d8513103d 0x2db20f3c4430b71 0x1b32117c3f30432 0x190447b423f95ee) (w 0x37e439f8ac2848b 0x1eec3438a9314ce 0x191452d86a710ca 0x914478855711ee)) (q (w 0x6741a4801d11f2 0x90c11e88f30796 0x1be44494279846e 0x1a9c14f886503fa) (w 0x23c42ab864514b6 0x9e444b824511ee 0x674195823d046e 0x1eca13cc3cb11e6))) (q (q (w 0x37e40f3858d0c26 0x16e43ba8a9310ca 0x1984312427f8aae 0x225c14f81e70626) (w 0x1aa447c827f17ca 0x16e43ba89fd0ef6 0xc24312427f8aae 0x259433f862b153e)) (q (w 0x1dd44fe8a5b04fe 0x7cc11d82390b72 0x23c42ab82790796 0x79a11cc8f3048a) (w 0x225c0fe827f803a 0x19143538b2d10ca 0x23c42ab819d0346 0xf2c122823911ee)))) (q (q (q (w 0x24211cc27911e6 0x16cc0fe84b30502 0x24c453988f303ce 0x218c50e8a488513) (w 0xa0400e82891262 0x190447885570796 0x2cb444b829f11e6 0x9e411a81a30c8a)) (q (w 0xa2611c88f714b6 0x7f42dc87731289 0x225c2ab828910ca 0x190452d8b2d11e2) (w 0x9a411a88f70c8a 0x68c1e582790472 0x2964596423991e6 0x91447842798346))) (q (q (w 0x8d413c42458aae 0x37a446e4279847a 0x23dc3218a5b119a 0x225c4988245143a) (w 0x916479801d04f2 0x9e60fe829f130d 0x2874144c01d1261 0xc2631586250523)) (q (w 0x24435381f3130d 0x191433d88f904f2 0x9e63208a5b053e 0x21946498a730511) (w 0x9e42e5823b0d4e 0x23c414f85570612 0x674322864114b6 0x9e6479824511ee))))) (q (q (q (q (w 0x2194184c01d13e9 0x190452d86a7053e 0xcac11b88f70c8a 0x914479819d04f2) (w 0x24f44a688ba84f3 0x21940da853b08ea 0x26a21b0c1f30412 0x10742128bf700ee)) (q (w 0x14ec49e88bb06fa 0xd843538865036a 0x296c47888cd003a 0x67432286410c86) (w 0x91413c889711ee 0x27aa11cc8f30472 0x2542122c19d0bd6 0x9c41274279853e))) (q (q (w 0xd861428bc8849f 0xbcc3f086450f95 0xdfe42c804086f3 0x17221c3c5e10ea1) (w 0x25a21cdc3e1042e 0x250a1cfc1f503d2 0xe8e10a826303be 0x35ba1ddc4b90cb9)) (q (w 0xd2c58943c384d2 0x100610c8c3687fb 0x22da20bc2811095 0x22e446188c10a62) (w 0x10ae41a88f08837 0x2a42216c4c10f85 0xe140cb443184e2 0x10ee29083e4832f)))) (q (q (q (w 0x305a163c521058d 0x1b4472444387ee 0x1b6036881e88af 0x24d222dc26f10dd) (w 0x387447a446f803a 0x189c235845688fb 0xe0c55988b888af 0x23d2243c7370903)) (q (w 0xaa244cc5119ce 0xd043e244979512 0x12ce10a85c28963 0x12b2266c3af181d) (w 0x33a267c4c10206 0xf7c2228d550b06 0x33e1b783750716 0x30e4cc80c31601))) (q (q (w 0x30721c5c0311401 0x134661683a106e2 0x3394718821713b5 0x375a26ac0a5023a) (w 0x183414944d9800a 0x10941fb842289bb 0x137e09e88e887ef 0x245c488853111cd)) (q (w 0x13f616282aa89d7 0x185a280c1a31895 0x34c0b545298b3e 0x14de2b68dae8a57) (w 0x2f9a29ec2711bfd 0xdcc6ba45418422 0x15163468b828a87 0x11722a6c6911a79)))))) (q (q (q (q (q (w 0x1a2c201445d8d1e 0x2161df80848807 0x301a2a7c69119b9 0x2c70c45518d1e) (w 0x15f63228b2c8ab7 0x2a722c1ce4d0be5 0x26d453e45899c9a 0x8160c382048b2f)) (q (w 0x335a067c377019d 0x1a2c55a4377814a 0x166e0a78d5c8b33 0x8ba2cec3670d79) (w 0x741ae422f8016 0x16e346805a8b43 0x166a2d1c68f157d 0xc04022459b8132))) (q (q (w 0x3b634980ec808b 0x97a180c10b18cd 0x15d212fc09f037e 0x143c38c45a98ac6) (w 0xbf45f0450f8a22 0x239c16088e285fb 0x387a160c8cb0faa 0x144649c8e09067e)) (q (w 0x161a2ddc26f0fad 0x27722e8c9391c36 0x115e1828a1d08ae 0x1304704850b0fe9) (w 0x174e250854b0a92 0x1842162c2c51095 0x178407986151bee 0x2e8433c45d59322)))) (q (q (q (w 0x179e64e88ea8bb3 0x24722eac5d5168d 0x2a451d45ef8b46 0x203c1a088a28153) (w 0xa1420b45f393be 0x17d61c284a8882f 0x1722304cd4704cd 0x3ba29bc5c10a6e)) (q (w 0x5343e045c1889a 0x332430946199286 0x18860528a510de2 0xabe2df8257055d) (w 0xabc13385850b85 0x15fc55586210c1a 0x33ea157c0a51766 0x380c4624415882a))) (q (q (w 0x1254495885e8aff 0x221408187fc892b 0x1f32255c5f50956 0x10d444f45f582de) (w 0x14a614285288c43 0x188e1f5836507b9 0x2a1c3da462f881a 0x152c21785148c6b)) (q (w 0x8c434c45158a8e 0xd6c0ec866f1652 0x89c102435d86ba 0x81618a831300a2) (w 0x24ba074c3ad01d1 0x9cc370463981f2 0x144ff42738102 0x193e32280028c7f))))) (q (q (q (q (w 0x9a415a46558c86 0xa7c18242b5803a 0xad440a880d08d6 0x19ec3158bc50a46) (w 0x191400e823d0482 0x196e11a8500856b 0x155c330c01d1311 0x1904039889b113a)) (q (w 0x19ec315846b0cb6 0x8f411a82410c8a 0x1cc280889480e7 0x193c11a82b50c8a) (w 0xcc440f40738c86 0x193e1e8840e856b 0x300232dc3311021 0x287437a89c714a6))) (q (q (w 0x19ae17987f48cd3 0xdbc1b8863d1281 0x80e21c82028c7b 0x1812275c4eb11ad) (w 0x1e2c275867184e2 0x147c3dd868713fa 0xb1c00e8c3b0c92 0xc8c14a82410b96)) (q (w 0x17ac5c3863d0476 0x154c21383490cfe 0x68c2ec864514ca 0x109c35c451f8c96) (w 0x13ac0bb81eb0c0a 0x1eec34389fd0f16 0xa5454f801d0c96 0x8ec1a483270646)))) (q (q (q (w 0x7ae28f86490b96 0x7ac2a9c645187d 0x30f20f5c3490346 0x154a0f5c1eb0c8a) (w 0x1f0a2a9c3490346 0x80c4a3837986f2 0x1a1c048870d0f16 0x5dc463801d0d9a)) (q (w 0x359c47345d982ea 0xb9413085d911ae 0x141400e86450c96 0x8ec19381350646) (w 0xd242a985cb0482 0x2c211dc1eb0a3e 0x1cc28e898d0256 0x147c11d8d030bd6))) (q (q (w 0x35c2039c349034a 0x17bc47b40b18592 0x14346db423b918e 0xb262c38939198a) (w 0x1a62045c08b1045 0xbbc1788b2b035a 0x7ec0418474835b 0xb960828d3e8107)) (q (w 0x136e26d84e10f71 0xfa61f483f10b65 0x7560ee81d50ae9 0x2aa1c3c375070d) (w 0x32e2055c37b0e3e 0x155c44d43f19466 0x31ac44344e1913a 0x2e64018863e8a3f)))))))) (q (q (q (q (q (q (q (w 0x25122a9c0a504ce 0x74366457583fa 0x7d41cf828c8bb3 0x177c5a68b468bdf) (w 0x1441c487108c7b 0xe9c238846719f2 0x155c29c841307d2 0x1c9c1e8864f158a)) (q (w 0x24d43a3868714ce 0x113c2268a8887d3 0xf1e0f783c6889f 0x36a327ccd304c9) (w 0x28c69c46738232 0x23cc2158bda8ceb 0x268c162467791ea 0x242de8c46858b))) (q (q (w 0x2f441f285410f92 0x141b783930892 0x7b42b58a3f1996 0x19142d345418c92) (w 0x7b632481ed0a82 0xe4c1df80a10845 0x233a1c9c6450b4a 0x159c2b088df1a02)) (q (w 0x15cc4ee86288a83 0x244c2ab89188b4b 0x2ea446a45a58b4a 0xdf414a85a511a6) (w 0x287408c803305d6 0x7bc34389310eca 0x7465385ab03c6 0x1432486450b1a)))) (q (q (q (w 0xca2d2c0a103da 0x338c2d581e303de 0xe4c32280a10232 0x116c46d41e38c92) (w 0x20520f7c7d31026 0x116e6b588eb10de 0x24d43a387e104de 0x291c2e483cb03de)) (q (w 0x19cc09a8149063e 0x2443248a3f003a 0xbc2d3c2eb0cea 0x19142d281e30062) (w 0x78e0f686490726 0xbb40f6c01d092d 0x9941048bba8727 0x24405181c51b5a))) (q (q (w 0x115c49843938726 0xbac18f867288af 0x36b433a89ff005e 0xe4c00280a3038a) (w 0x28645e9867a892f 0x524315847103de 0xadc31286290ce6 0xa0c2ab81d50656)) (q (w 0x229c46588d51572 0x24400987d311a6 0x15043438a670eca 0x125c4988a1d09d6) (w 0x2baa0f7c649003a 0x17c454f81eb0766 0x524141832b0cfa 0x14c43ee41eb8ce6))))) (q (q (q (q (w 0x191449043b38fb6 0x2bac21386050cca 0x4d4141845b0796 0x18ac0f586730292) (w 0x2a1c04881ef08ae 0x3343c389350e8e 0x125c4988a1d09d6 0x287a0f5c649003a)) (q (w 0xbac0d5832303e6 0xbc50041ef803a 0xe2a2d2c005004e 0xa542d282eb0052) (w 0x7ae1c9800503d6 0x7bc1c5c32b0f69 0x7be00e8a870122 0x35aa18dc31b0ce5))) (q (q (w 0x172419383cb026a 0x19cc18f88e911b2 0x24d43a38a3f0636 0x7ac322801d0c92) (w 0x7ac08c81ee83d7 0x35120f5c393092e 0x191464d89351272 0xbc2118427089a)) (q (w 0x7407c80270222 0x524339411183d6 0x1b14474850d1046 0x7ac226842711ee) (w 0x169a0f7c645003a 0xa341f2864503be 0x184412083fb1406 0x4440f78aeb0c2e)))) (q (q (q (w 0x4460f581e3000a 0xbb417582a519e1 0x36b4104801d0056 0x714132828504d2) (w 0x28c00289ff005e 0x19140f581110cea 0x78e1d987d48223 0x14340f5c16f1045)) (q (w 0x742c3811111d2 0x4440bb8c9b11ee 0xbaa088c11102e6 0x7be6fa8d0705f6) (w 0x19ca088c6450221 0xa9600380050dfe 0x36c2013c027144d 0x27409c42fb800a))) (q (q (w 0x124c23c4139800a 0x82414082608637 0x17f402d4393838a 0x2a6a249c6010d8a) (w 0x38ac2e14497833e 0x46c08a876a8b4b 0x51c0a2876a8b4f 0x16ae13e87dc828f)) (q (w 0x5aa2fece0d11e1 0x19143b546118232 0xf1e1e3865c8ccb 0x22ea33ac6430005) (w 0x261a031c8f300c6 0x299c2e685b50c3a 0x1876199844713a6 0xfbc30e83af1645)))))) (q (q (q (q (q (w 0x1e94399860305e2 0x1b3438689d30f16 0x16c19984470916 0x191c56b43af8b9a) (w 0x12a639b861b0952 0x1a6c20880170959 0x13bc06483d908e6 0x244c25486290e7e)) (q (w 0x1c6c1d583b10b1e 0x1ca448388b310a2 0x274c53389350e6e 0x17dc0ad8931143a) (w 0x16c19984470916 0x1c8445082010b9a 0x155c67043d98e5a 0x17fc1ec836b0e96))) (q (q (w 0xf3c02d89d314ce 0x9dc0ca88a10b9a 0xdae483827b10a2 0x175c07f86f1118d) (w 0x7cc14f89c706d6 0x9c430e83cf0122 0x22cc42883af04d2 0x56c36686a9120e)) (q (w 0xccc223848b0bee 0x228448c85cd00b6 0x16c177854480b7 0x17dc0ad86cd0e1a) (w 0x24c131405b9142 0x24f41c28ad681ff 0x6ac0e389130c96 0x231c48c801d04c2)))) (q (q (q (w 0x28d40f982690de2 0x10dc0ba88f682b7 0x65434d801f0822 0x22cc4288dbd05de) (w 0x764060888b120e 0x2b7c0d582db05c2 0x9a437888c704c2 0x1c9c36686ef1116)) (q (w 0x137c411436b8d0e 0x32b40f980fe875f 0x28d4450830f0fc2 0x56c1b540ff803a) (w 0x7cc00e80ff0f6a 0x24640fc8a350402 0x3fe450830f0622 0x33f20adc09d0ed5))) (q (q (w 0x80610a85a51a26 0x24e4283842f0e35 0x1d542848bfb0b0e 0xbdc0154311926a) (w 0x2f2c681436b84da 0x1b0407443d98bde 0x24d42cc833f0286 0x57c70244478a32)) (q (w 0x12a636580e088e7 0x12b610480730a01 0x104224fc637093d 0x10462d18435094a) (w 0x137e212806713fd 0xe8434b8067194d 0x9942c084228b0f 0x12a625481f48b03))))) (q (q (q (q (w 0x14b6555852d0b91 0x286a2c0c5810c2d 0x29446388029178e 0x182c5c640299376) (w 0xdbc2f485888b93 0xa6c23486288baf 0x1df43bf86950e2a 0x76c2fd85dd16a6)) (q (w 0xeac027801b0462 0x1b8c6608255143e 0x287434387650d9a 0x155c0f383ed1262) (w 0x18543868b4e83cf 0x4f427f85cb0e92 0xa6e199851312aa 0x200a234c1710fc9))) (q (q (w 0xd5c63145dd8c86 0x17be00e8ac486af 0x36f22ffc9cb0511 0x182e00e802b0c86) (w 0x50a30dc27d0f85 0x1a1230ec01d1b7a 0x142c0de46378aae 0x1a160d68bf0837b)) (q (w 0xa7c5f882490625 0x23d413988ba8d13 0x2194478887f0fae 0x40c44442738912) (w 0x10dc4d7468b9002 0x11ac474468d870a 0x32342a3468f895e 0x40c67b469190d6)))) (q (q (q (w 0x9402146938fee 0x10e25b81331756 0x1a7632184a70005 0xdbc2f485970c29) (w 0x108622684208bd3 0x165a350c38311d1 0xa351c61516be 0x27f46bb46a58c8e)) (q (w 0x38e07186ec8d57 0xcd619a82990629 0x2462334c5050cd1 0x244c0f982151426) (w 0xe5c05184250796 0xe5c31f46ad803a 0x2abc48e463f8146 0x18fc25985cb0c1a))) (q (q (w 0x1ab45a082690aba 0x28c2118427000e 0x1372356c01d072e 0x157405c85c30482) (w 0x28c21186f114de 0x6f44904241872e 0x5c40b0867f11ee 0x1edc0f98cc902be)) (q (w 0x228431f824111d2 0x28c21283cb026a 0x1ba0dec6ad072e 0x32b4131424183fe) (w 0x1ab600e832b014a 0x2aaa358ca41172d 0x7545c585b90796 0x246449e855706fa))))))) (q (q (q (q (q (q (w 0x34443b580490d62 0x1a1c15b876514ce 0x244c51f802b0f6a 0x276c13481ab038a) (w 0xc2c483826304ce 0x12600e86ad048e 0x2740518d110ed5 0x2712024c6ad0092)) (q (w 0x276356832101aa 0x27430481ab047d 0xc8414a80491116 0xb8204ec01d0d5a) (w 0xc8c474829501c6 0x222c35684250796 0x96c0d581350092 0x2364018814d1682))) (q (q (w 0x2e640ff809d037a 0x2d04024825b0482 0x99a024c09d029a 0x5340248dad02b6) (w 0x2945374049813a 0xca45f189c4813b 0x38e003800b029a 0x29b46ab80a30331)) (q (w 0x2e041938cf1047a 0x13ea04ec0e3013a 0x5d447b850d08d6 0x109c02481031006) (w 0x23a446c888b0796 0x71441184250846 0x99c0ff81bd0062 0x4d4052806f0292)))) (q (q (q (w 0x23a2024c01d013a 0x27600e891918f2 0x1c5b5809f0c21 0x3643b540e3864e) (w 0x105c63f415b81c6 0x18dc331891d07d2 0x242442889071166 0xa543dd89fd0c4a)) (q (w 0x299c2ab83d10b66 0x36f20eac01d0d0e 0xfa40a180771882 0x75449086790a0a) (w 0x22cc1e885b30b96 0xaa44638851120e 0xcac071876b054e 0x18ac3438a6702b6))) (q (q (w 0x27f448985570c4a 0x7414a80490f76 0x124637891911d2 0x2e042cd40e3947e) (w 0x38e194890901c6 0x2e04193834919e1 0xd1c685866c8287 0x2e041938cf10656)) (q (w 0x56e00e81431242 0x15c4474846b1445 0xe9c38c41d581c6 0x18b4209840f07ce) (w 0x27cc4b183cb07c6 0xe320ffc243047a 0x104c25383a7003e 0x246404e83d1158a))))) (q (q (q (q (w 0x1a640ca871303fe 0xb6c0ad82bb05e2 0x1ca437787ad05c2 0x22cc49a86cd019a) (w 0x1244638851120e 0xa5447482250ae2 0x342c62780770652 0x71c44581ab068e)) (q (w 0x74193823d04c2 0x38c0a18cf11242 0xc9a066c2151702 0x38c5e482690716) (w 0x33600e8215019a 0x3340adc09f00dd 0x109c21c8b32819b 0x2464474809d002a))) (q (q (w 0x9640f988c7003a 0x1f8406680a500ee 0x5c468541c78126 0x23dc1b081431242) (w 0x2b1421c8437123a 0x38c47481d5013a 0x56c48c8077038e 0x1f8406680a5118e)) (q (w 0x782071c01d0126 0xbbc1024143803a 0x18e20adc1d9053e 0x20469241c7803a) (w 0x741af41d58e0e 0x7fe00e835883c3 0x151a102c01d0a95 0x74302423f803a)))) (q (q (q (w 0x96e00e866e8483 0x1522130c01d0c05 0x741ad4263803a 0xd1e00e86068577) (w 0x1eea1acc01d125d 0x74343435b803a 0xd8600e861e86bf 0x2fa1c5c01d1735)) (q (w 0x745ae40bf803a 0xe9e00e8938871b 0x267a1f3c01d1279 0x742d844fb803a) (w 0x152600e8a0a8a8f 0x287a2a5c01d1425 0x744fd459b803a 0x180e00e8a288b63))) (q (q (w 0x35ea302c01d1b45 0x746e14607803a 0x184600e8daa8c13 0x14ea299c01d0a65) (w 0x74546453b803a 0xf6e00e83da8c3f 0x2ae215cc01d0571 0x74034462d803a)) (q (w 0x600e800080d3 0x1b6223ac01d08e9 0x743b44637803a 0x198e00e87d88c73) (w 0x359a284c01d0a11 0x74015466d803a 0x9e600e82788057 0x3722337c01d109d)))))) (q (q (q (q (q (w 0x7400a4687803a 0x3ee00e80fa802b 0x14422e9c01d0ba5 0x742e84511803a) (w 0xc1600e83048ba3 0xb22356c01d1b95 0x7405442c9803a 0x18d600e86348153)) (q (w 0xe42093c01d024d 0x741014391803a 0x1ac600e8cba8407 0xd7228ac01d0a29) (w 0x74041435d803a 0x4de00e81368107 0x18a1b5c01d06d5 0x741f44063803a))) (q (q (w 0x124e00e849287d3 0xc4222bc01d08ad 0x743384311803a 0x2be00e80ae8ce3) (w 0x2f72223c01d088d 0x740f346b5803a 0xa6e00e829a83cf 0x1a321abc01d06ad)) (q (w 0x74348468d803a 0x164c1158944803b 0xec438c876d032a 0x264c338834707ea) (w 0x241c45988510f16 0x253c44f422b84e2 0x164e19881d687eb 0x9e2348c97706b5)))) (q (q (q (w 0x38e447b46b983e6 0x246429c88c68d77 0x11bc3a388e9037a 0x5d435d41bd826a) (w 0x1c0c0de86371046 0x9944a1826908c2 0x191c321809f0e12 0x33e20decc690c96)) (q (w 0x18de47486fd14f6 0x11e235ec35f14ce 0x17a455084b705a2 0x16ac4f28d1d122e) (w 0x95c18e86bd1202 0xac0eb81f30412 0x1c0c32184a10c72 0x36f416d829508c2))) (q (q (w 0x1c0ba8177060e 0x6ac321811b0e12 0x25dc0de81bf0062 0x18fc325802d06b6) (w 0xc6c099425798d2 0x5cc16484b9096e 0xb461768dbd11ee 0x128431c81f30c6d)) (q (w 0xd7c53384610e06 0x8c31f825705a2 0x46c38486430062 0x246432581bd000e) (w 0x2e426e40238c86 0x31bc2598bb314d6 0xc40df802314a2 0x27c002855d037a))))) (q (q (q (q (w 0x6f669586768047 0x75a0dfc50b05fd 0x190c037425785e6 0x63c5b742d18046) (w 0x8e01182d305a2 0x4540b5864301c5 0x23e2011c2d10046 0x23242f387e314e2)) (q (w 0x8c325802c860f 0xb440a58bea8047 0x1a4417040238046 0xcdc2a383168297) (w 0x2e62168c13d0a26 0xc5e0028099042e 0x1d6218dc42704c5 0x21c411f82691486))) (q (q (w 0x11e66de802a866f 0x12de1af85571aa5 0x16d22a3c8c11186 0xd7c53380151a52) (w 0x22741f3889a802b 0x224c15e83048abb 0x16ae2ec86a90532 0x98612084cd04c1)) (q (w 0x21d2266c1730fa9 0x17a644e889b1bf2 0x224231bc79f1a81 0x18fe44f88970b46) (w 0x265233bc29f0d61 0x2034348c4b91862 0x134c348887e8d7b 0x13b2269c88b101a)))) (q (q (q (w 0x168c44444ed86de 0x80c20e88788d23 0x22242e583ff07f6 0x26343e583bd16aa) (w 0x1394271846d02fe 0xdf423087871106 0x12e423787370fd6 0x1af443f887d0006)) (q (w 0x18ac330420389a6 0x114c1cf86d50a3e 0x221a1cfc52117fe 0x7cc02782610a96) (w 0x2cb434d85cb0bca 0x1ac0ca80ad0cfe 0xbd4092832b067a 0x222413e802b06a2))) (q (q (w 0x2e245c881d1073e 0x222c5518521058e 0x220c43b882b1102 0x11843c386b308d6) (w 0x1af443f87eb003e 0x80c3f680fd101a 0x21f423787370706 0x13e26980030972)) (q (w 0xbdc091806b02ad 0xcc409e866f071a 0x20ac440804f10ea 0x118435f870310ee) (w 0x3f440687eb003e 0x1cdc1c182030fda 0xc25c887d08de 0x5dc3e5401f89a6))))))))) (q (q (q (q (q (q (q (q (w 0x1af443f801f009f 0x1cdc25c81a8803f 0x1ae269800308de 0x203425c859910fd) (w 0xd041ae40ad911a 0x144c336813b0d2a 0x1fb407e810110fa 0x220403580ad09ca)) (q (w 0x1c0c40688771056 0x7c44684610f5a 0x7e44584d30006 0xe0c035c9a506b5) (w 0x3f60b8801e815b 0x1c0a080c7bd0d05 0x1c9c1af412388c2 0x4ee07f8312824b))) (q (q (w 0x11520abc5eb131d 0x9a414080910102 0x68c1a48c3e8353 0x4ac0808c848407) (w 0x69429186830c66 0x1492080c34f0bd6 0x4ae67f81a502ae 0x23cc47887c70ce9)) (q (w 0xd7c17f872711ba 0x10142828a3f0c7a 0x4ac21386410082 0x4ae67f810105a6) (w 0xd6c4ca89a50d25 0x12e426b84e70006 0x33fc28285270256 0x4060d282d30202)))) (q (q (q (w 0x406080834f1a05 0x208a095c2ef0685 0xbde17f81578d76 0x35021aec3310c3d) (w 0x1a7c3cf876f053a 0xa7617782f10d92 0x4dc0eb832b0d45 0x17dc44c882f053a)) (q (w 0x2a4c2f582250cbe 0x36321c1c35b13fa 0xffe0da839f84da 0x10760ce82090d4d) (w 0x2440da85a907fd 0x17dc0158137083a 0xd6c549822505a6 0xa7416a85a887ff))) (q (q (w 0x18940c4829707fe 0xe0c1a4867b0c56 0x17ac112865f0bee 0xb561ad89fd1526) (w 0x4b45a3840506fd 0x32dc24a412d834a 0x10446183838cb2 0x1f721ffc5eb034a)) (q (w 0x17ac35185ed0352 0x19fc33d863307fe 0xb542ab84e10692 0x6a651f812d0bd6) (w 0xb562f582031141 0x238c2f789dd1445 0x1041c188c087ff 0x19fc33d850507fe))))) (q (q (q (q (w 0x6a444d890f0692 0x17ac0d282d5025a 0xd7440e41a9947e 0x30a414e42d59c5a) (w 0x61c0f988df148e 0x19bc4e38313027a 0x89432f85f70662 0x1aa4386829f147e)) (q (w 0xd6c4fe8a930bb2 0xe0e08081a905aa 0x1b21ffc557103d 0x19ec681862b025a) (w 0xffc14e406d8bd6 0xcac11b81d7148e 0xe0c403881900da 0xd6c54989fd05aa))) (q (q (w 0x17dc51f81a9053e 0x1b608082250cbe 0x23da080c6411a05 0x19e428e850505fe) (w 0x1894221862b06f6 0xd6c4fe85550ab2 0x291c07f412d884e 0x271c1898b5f025a)) (q (w 0x36a411e82371796 0xc2c14f81010656 0x1aa403685eb034a 0x190410188a10bb2) (w 0x7fa036c5eb00da 0x286419582f104da 0xa5414b82a10646 0x11c450c40ff83e6)))) (q (q (q (w 0xb6c31482ef05e2 0xd8c1c488a101fe 0x33e42bc856303fa 0x1c342ab8df9036a) (w 0x27f454985d90dde 0x3fe1af8a6706b6 0x40616e81bb05b5 0x21fc25c8427074d)) (q (w 0x368443f412d81fa 0x119428d41a981fa 0x220444284ab16e6 0x12e4217864110ee) (w 0x3f443f801f02a6 0x135c00184e707de 0x2bd43f541bb9106 0x135c001812d10fa))) (q (q (w 0x6a40dd88791106 0x26541d3835b134a 0x7fe25c80fd10fe 0x1982101c8830435) (w 0x1f2a10dc4650916 0x12e41d3844103fe 0x80a0ffc0fd10fe 0x19040ff888910b2)) (q (w 0x6a444681bb10f2 0xe9c4ca812d1106 0x269407e887f0972 0x7a096c88b06b6) (w 0xdd41b784e902da 0x18c20ddc0fd025a 0x4fc31384fb057a 0x5e400f41ff8546)))))) (q (q (q (q (q (w 0x5e609680fd09da 0x1f2c2208aff1111 0x21fc25c83a702f2 0x4b400f852701fa) (w 0x6a444681bb0c86 0x22346cc887e803f 0x4b60a0827881fb 0x5e643c869110fd)) (q (w 0x40c0d4c0ad11d1 0x28c207ec80301fa 0x6ee43f88970206 0x35da101c14f17d5) (w 0x7241334237865e 0x327c45d423d813e 0xb5621687d6857b 0x14aa16ec2f30c59))) (q (q (w 0xe0e0a680d904ba 0x6341c1834519e1 0x19040e081c90406 0x3344a143898c92) (w 0x23a2066c3890c82 0x1dac18081350076 0xa2423c89cb1882 0x9a410188c71232)) (q (w 0x190406680e304ca 0xfbe32480030712 0xffe03783991821 0x162c30781e90b59) (w 0x1a3a0f4cc210732 0x3e4608837d00d6 0x7a461a814d02d6 0x38c133826507de)))) (q (q (q (w 0x19041c480cd0ab2 0x24432480030406 0x31d40e481e8819b 0x1614157820083d3) (w 0x8544a1823d02a2 0x18720a8c649014a 0x32bc62082af8656 0x19041ff816b17da)) (q (w 0x7a405286490406 0x54632081510ab2 0x38a0f4c2bf08dd 0x31040cd42bf8c82) (w 0x279c0e481d71b7a 0xfbe195838984ca 0xfbc1ffc26906a1 0xffc13243ef8656))) (q (q (w 0xfbc1ffccf10382 0x9a41c443ef8656 0x8f40c6438986a2 0x8544a184010706) (w 0xe261c483fe885b 0x7260e483830319 0x1d3c170853310fd 0xa541ad846112ee)) (q (w 0x3e40b6817502e6 0x26fc0a78c150642 0xc0d581c90426 0xe0e6208dde8393) (w 0xc1c18c9b0351 0xc920d4c2670426 0x222c1ac829502ca 0x5960d481751b7a))))) (q (q (q (q (w 0x116c37983d111d1 0x5ac09a81491232 0x5920d4c2891396 0x10b400181a901f2) (w 0x5960e4826504d2 0x6a4069802f0251 0x9942c5821304d2 0x33c40e08ca514de)) (q (w 0x10b42ac838902ca 0xc15f815107de 0x2b2c40d40cd819a 0xbb432284f502f6) (w 0x215c2b7856b0cba 0x6840d385d90e1a 0x55433d4151834a 0x15bc32e82ed02a2))) (q (q (w 0x23820a8c56d0ad6 0x13943fd8103015a 0xc44181510972 0x2420a8c6430c8a) (w 0x54448441658046 0x265417683ba82a3 0x1414195856b03ae 0x15b42b7867b1346)) (q (w 0x6a61ce815111de 0x23820e0c5cd096d 0x15a429b83cb1bc2 0x6a442b815111de) (w 0x7260d281a1034e 0x54447781bf11c1 0x69c0d281a910ae 0x2be445f42bf8342)))) (q (q (q (w 0x155c39f83cb086a 0xdcc48281c91202 0x34c442b815111de 0x6a41448a731072) (w 0x109c0d281a1034e 0x190c15f84271c9a 0x9020a8c9090c82 0x227a0d0c44104fa)) (q (w 0x447b41a58596 0x6a654385a0834f 0x7263eb849d04c5 0x117215fc2f30055) (w 0x1f2c43e880d0a1a 0x2f621b9c87f1112 0x7562cd85d903aa 0x26321bdc15106f5))) (q (q (w 0x544551438382a2 0x3e0a8800e8713 0x2c42004c1510011 0x544273439d82a2) (w 0xfbe0a88aa48777 0x32121ffc1511095 0x54438f442d82a2 0x114e0a88c448887)) (q (w 0x116222dc1511a0d 0x544690445982a2 0x11b60a8878c88cb 0x382006c1510019) (w 0x54403d40e182a2 0x1160a8804480f7 0x34221bfc15106fd 0x544061447182a2))))))) (q (q (q (q (q (q (w 0x2ae0a880aa8187 0x136a245c1510929 0x54420b449582a2 0xe1e0a88386882f) (w 0x35ca269c1510ba9 0x54432744d782a2 0x7be0a881ee89b7 0xaa0a8c1510951)) (q (w 0x190445944a985ae 0x15140ad8b8489c7 0xda452f44e58666 0x185a148c29106ce) (w 0x85425985c9026e 0x28fc1698291111e 0xa4444744e789c6 0x2294092840c8523))) (q (q (w 0xd8c259860d0052 0xa442138a3f06ca 0xa627182d309ce 0x15e4148c76506bd) (w 0xd8c014885d036a 0xa627188ad06d2 0xb5c259c643156d 0x22cc1ad8a930af2)) (q (w 0x138c456836906c6 0xa6014806b09cf 0x1c344d284e703c1 0x163430982690bb2) (w 0xd8c1ad8a930ae6 0xd7c53385b30b96 0x22b401488af06d2 0x28f2014c36509c6)))) (q (q (q (w 0x22b2035c36906c6 0xd6c549806b0c82 0x2a12035c85d1166 0xb6425944e38452) (w 0x27f42bc86291166 0xd8c1ad89a51526 0xb66456836706d2 0x271409a85031151)) (q (w 0xd9c1b28ab701f2 0x11bc3a3873700d6 0x1f3a035c2d90c8e 0x1034455843902ee) (w 0xd8c03588a5124a 0x1ca401488b106ca 0x1914459402988de 0x5aa014c02910ee))) (q (q (w 0x2e04006406b811a 0xb6610a83a3189e 0x1e9c4ca8e33123d 0xd8e230874f040a) (w 0x174c23e844105a9 0xb56230874f06c6 0x8c4138826d16a5 0x9ac159869e86c7)) (q (w 0xc441ac81d706d6 0xace01482f31336 0x26541d3850d0c75 0x1c0c2a6891c86cb) (w 0x34dc129436788c2 0xda6138835f1326 0x8aa259c17f1b79 0x8ec21a8535090a))))) (q (q (q (q (w 0x222c17884b311ee 0xadc1b480810fc2 0x11bc3aa835f0596 0x20648e88c706ce) (w 0xe2115c64510e9 0x5dc3e640398c7a 0x12ce10c8a4686d3 0x1cea273c16d0a65)) (q (w 0x132c209850302ba 0x21120aec0291592 0x104e0c2818b1bc6 0x812265c5fd11a5) (w 0xe426942058982 0x2422d8c6c89a7 0x23d423e80ae88b7 0x19243228068815f))) (q (q (w 0xafe54482be89d3 0x98c177833d0879 0x16c40d48605047e 0x240c42687030e9e) (w 0x118401487df0122 0x5d441088f51292 0x235c444817302da 0x12244a482fe8353)) (q (w 0x5cc0b6817511ea 0x4240d4843d938a 0x10f6084843c8353 0x310434a8685113d) (w 0x25dc03b807900fa 0xd7c1ad84551326 0x2f432389110f1e 0x22240488903109a)))) (q (q (q (w 0x5cc3ef8a870052 0x1e607281a9087a 0x1f60ba84e911e9 0x1f20d4c64900d1) (w 0xfd430f407d800e 0x1c722889f026a 0x1f44448079028a 0x1f633688e680f3)) (q (w 0xfd417989670575 0x252411f43f5913e 0x13a617985b0887b 0x191c3c782f317e1) (w 0x1bbc03c88010122 0x2e62276c8890bb2 0x29432381350d72 0x1c44484ed138a))) (q (q (w 0x1e3c4d644ed8c96 0xfd227ac10305a6 0x4d40a28b9903e6 0x13d404889c5014a) (w 0x1e4400800705a6 0x176437788d70616 0x19140d343f589da 0x13b60728888834f)) (q (w 0x19ba1fac64907ea 0x1c0c41084f585e6 0x20041fa888908c2 0x5bc15f44fb80f2) (w 0x13ec0a289c50122 0x1e440083f51112 0x244134895287eb 0x5bc3ef84e903c2)))))) (q (q (q (q (q (w 0x13d416f88210356 0x10f227dc80105e6 0x13ea21ec8f508fa 0x118438180f900f2) (w 0x44c44485d90dde 0xdc18843f587ea 0x23d44cd8605071a 0x1c0c0b781710fbe)) (q (w 0x2004481884d08c2 0xfd446288e700f2 0x2bc3ef40378052 0x231403c816f02e2) (w 0xdc444864b07ea 0x118438184f4806f 0xdc41080791002 0x37aa01bc0e51112))) (q (q (w 0x131c2148339067a 0xbfc1b58257098a 0x5bc4108949132a 0x2c00388c5014e) (w 0x5340b580791002 0x227c0118091022a 0x25415f40af806e 0x23d403c8801015e)) (q (w 0x24408a814d02d6 0x2be01b889f0046 0x1b8c1958c6504a9 0x22221fac5d903ae) (w 0x2522057c0af0c96 0x1e9c4ca891f07fa 0xdc44f88e70552 0x1e4057847d11ea)))) (q (q (q (w 0xaa434580ac8553 0x239c05788d708fa 0x95c27640af80f2 0x1e440083250656) (w 0xaa601b889f029a 0x244345802311ad 0x5dc17982bf06b2 0xaa414a8e2f1112)) (q (w 0x1e4400800b000e 0xde0578037113e 0x1a6a03cc0291431 0xa41b640af8052) (w 0xafe01487188553 0x1c6a1acc0291365 0xa434a436d8052 0x1316014894a88fb))) (q (q (w 0x2ff21eec02907b9 0xa45f444c78052 0x13d601485da89db 0x3b227dc0291bdd) (w 0xa45fd40ed8052 0x132601484c88a07 0x143a078c02901e1 0xa4074450f8052)) (q (w 0x144e014851481d3 0xc421f4c02907d1 0xa422343118052 0xa601481e6888f) (w 0x1e3c2ec86ef05bd 0x12520f3c8890122 0x34bc63e44958c86 0x146e30c82d88a2b))))) (q (q (q (q (w 0x332290c6931199 0xa8c35840238046 0x16841878250819b 0x6760ce81ce8547) (w 0x365a1acc47d06b1 0xa44660452384de 0xf2c63885e68523 0x49465e840d0122)) (q (w 0xe142b88437147e 0x1e7c0ff452591b6 0x12ec25184c50552 0xe9c07889fd097e) (w 0x103447583cd06b6 0x242c29288a3024a 0x236c1c2843710aa 0xf742d785e683ff))) (q (q (w 0x1fc206896108c6 0x12ec09282ff03d2 0xe140ff86110d1a 0x10dc46d88551216) (w 0x13144b080f080ff 0x2ec2092c105094a 0xbb4512408f811e 0x320ffc2bb062a)) (q (w 0x79613282ad03ca 0x7941328177092d 0x27c4a18005189a 0x3ca154c007038a) (w 0xca079c44d0c1a 0x5aa019c3c5076e 0xdbc1b88033183a 0x9943248a3f01e6)))) (q (q (q (w 0xce0e2809f0552 0x67c01980471559 0x23c0028c4d03ca 0x1c154864b0c92) (w 0xce0e2809f1286 0x108453b85bd0b11 0xab40ba8032855b 0x19141328a3f01e6)) (q (w 0x71413382a90c92 0x3cc1568039013e 0x31340f2826504ce 0x19143248a3f000a) (w 0x27c4a180070552 0xcac2cb4033838a 0xce08c80328073 0x2002079c3d51411))) (q (q (w 0x14418a42a982da 0x27f414e40518626 0xac2ab832f0eca 0x18041a8835f06b6) (w 0xab64268903122e 0x1f4218ac47d0d31 0x12da1dbc093014a 0x12ec56440298052)) (q (w 0x8840ce8a2c878b 0xd042238350833b 0x15e02b8888879b 0x2e5415b83b1181d) (w 0x1c0c3a785a103c2 0xf7619586b48763 0x10a420783eb05fd 0x1062206c46f0e52)))))))) (q (q (q (q (q (q (q (w 0x8cc1d8440f8516 0x52a20cc3470482 0x28b4048414b9562 0x9a430a8a88888f) (w 0x13165c9809088c7 0x1d6a02dc05b1241 0x25c0484525806e 0x149e34f836c812f)) (q (w 0x131a143c2870121 0x1c0c2cd82a30096 0xa8e2ec86e308c2 0x14de182858d175d) (w 0xf9a029c053158d 0x24200dc0190036 0xe4c04842098412 0x155662780908727))) (q (q (w 0x95a1d1c3a30121 0xe2c44245598666 0x16822b4c87910fa 0x18e4048456b865e) (w 0xb6616c80908adb 0x127624e816f13e1 0xd6c08189a50901 0x14a404844818ad2)) (q (w 0x56e1aa815a8a53 0x16822b4c9a50d41 0x12fc311456f846e 0xe1429a84350976) (w 0x224444c863f160e 0x10722bcc89f1136 0x168c48842818502 0x15c275441d9182)))) (q (q (q (w 0x1392275c289143a 0xa2437a84610e06 0x7a22c2ca0509cb 0x10d407d45998b3a) (w 0x23a448e89131232 0x14d446340fb918e 0x40636881008b3b 0x94a2d4c29505b5)) (q (w 0x13fa29ec2550a7a 0xa32204c2ff0812 0x321c22c86e9033e 0xa362ef8d0302a2) (w 0xd3c2d083c319e1 0xd36146832b069a 0x222c4908333138d 0x1f340bf87ee869f))) (q (q (w 0xf0e66d842282ff 0xec621a83b1068d 0x11660b885931019 0x10a6214851704c5) (w 0xbd434f85030a25 0x16bc27242f58852 0xec2214c921120e 0xec6381856b0f0e)) (q (w 0x140e2b185650ea5 0x2132289c1f90625 0x24228bc185049e 0x16c48e44db89b6) (w 0x18e03188dc80b7 0x159646e8d2b1ad5 0x231a00ac0150a8d 0x409a88e90076))))) (q (q (q (q (w 0x151e2b288f28077 0x15ae286833116c5 0x9fa03fc07f0fc5 0x350418685b51b16) (w 0xcbc34f87830f46 0x9fe1ad89fd065a 0x7e60fc82310b69 0x9fc0ed81d30521)) (q (w 0x8c62ab81d70056 0x164e40e817b0ff9 0x1f8a1b6c3a906d9 0x143420443a98c12) (w 0x1622204c46f0e8e 0xee62ef89690772 0x24217dc2fb0121 0x210c21045ad9ab2))) (q (q (w 0x23a22dac44d1832 0x7822e4c913032e 0x6fc45141e184f6 0x1884448427b912a) (w 0x78617881e08b9b 0x291c66f823502a1 0x7e414e42359a1e 0x246a0fcc5570462)) (q (w 0x24522eac8ff09ca 0x10641a845db930e 0xab220cc4610f0e 0x276442a41f983f2) (w 0x62e0c3818b1092 0x165a156c62b0609 0x2eb45cc45e58b96 0xf2c2a545e7884a)))) (q (q (q (w 0x22540cb88908a97 0x18ac34045eb9136 0x13c427983050b6e 0xc161448a730a0a) (w 0xa642d584f70631 0x33214cc5d90d52 0xa640ca84c709f6 0x12dc2dc85cf07ae)) (q (w 0x29cc41588810a3e 0x22140db81af0512 0xe14281862e819b 0x12fc25d84350a6a) (w 0x41c08283c4835f 0x17ac21787a7158e 0x1cdc448827b1146 0x27f423582b108de))) (q (q (w 0x10dc0df41b786b6 0xf5400d85988533 0x14d425f812512c2 0x17341c28b071c76) (w 0x226444d889f0c7e 0x104c23787550e52 0x168a18cc35b1526 0xe142678801035e)) (q (w 0x11bc3aa87370e52 0x20821eac4610f0e 0x173431d891f05a2 0x1d1c62982ff0a6a) (w 0x1764354846f0eaa 0xae2168c4610f5a 0x2a6404842b98a32 0x316422e87cc87af)))))) (q (q (q (q (q (w 0x110419f445d913e 0x227c45187cd101e 0x1f941b087f489e3 0x224421b833e89e7) (w 0x13de45187cd101e 0x17aa28cc6690cd9 0x23a22ccc7ef0206 0xd86450892106c2)) (q (w 0x24210bc2170121 0x7140484215842a 0x28e0518090838b 0x29a04fc09f0121) (w 0x99404840a7848e 0xa16142809084cb 0x24210fc247043d 0x84c048426784ce))) (q (q (w 0x26604c80908427 0x242049c0930121 0x294048425d84ba 0x96612c8090814b) (w 0x242147c247051d 0x2a9c04845ab94d6 0x17ae5cc80908b6f 0x2422f6c247174d)) (q (w 0x30440484395872a 0x18165f680908bfb 0x2d9a304cbeb0121 0x2f5c048460d848e) (w 0x184662680908c1f 0x242309cb410121 0x325c048461798de 0x187664a80908c33)))) (q (q (q (w 0x242310c9c50121 0x2ecc048462399de 0xdde1bb80908c4f 0x24228ac5150121) (w 0x29bc048462f9a3e 0x18e671b80908c63 0x1ada31dc2471639 0x38fc048463d848e)) (q (w 0x19661238d188c9f 0x73211ac2470469 0x26fc04841cd848e 0x19e665580908cd3) (w 0x242340c2471381 0x91c5a84683971a 0x3600680908d0b 0x156a345c9ff0121))) (q (q (w 0x91c010455b848e 0xb601680908043 0x242106c20d0121 0x1a9c048439b8736) (w 0x87610e80908d1b 0x24212fc25f0121 0xc04048469194a2 0x135626a80908603)) (q (w 0x24231ac2470c69 0x146c0484417882e 0xf6612383d88a37 0x2422a9c5530121) (w 0x80404841398272 0x1a4e6ce80908403 0x9ca256c4ad0121 0x137c0484273848e))))) (q (q (q (q (w 0x14b6296809089bf 0x242071c0e30121 0x160404840498092 0x1a5661a80908b03) (w 0x24219bc3370121 0xc5c04842818502 0x8f611e8090862f 0x24234dcddd0121)) (q (w 0x80c04840238046 0x1a8663e80908407 0x2420f3c24703cd 0x67404841e583ca) (w 0x23e0478090833b 0x242019c0330121 0x91c1a643b7876e 0x91e123828c869b))) (q (q (w 0x33ca048c5e70121 0x1304352428d8136 0x6ac13482648bcf 0x17643778bf10056) (w 0x1a8c0b68a328d47 0x172c0d046a5814a 0x7cc35785c3010e 0xb840d68017009a)) (q (w 0x251c0da8455128a 0xa7c20286a504e2 0x1b8c23087870e06 0x3b441185d90dde) (w 0x241c474891d1226 0x28fc45088f710a2 0x9f404987e0802f 0x13d2043c02b0d46)))) (q (q (q (w 0x50c120832f0b1e 0x21c120c15b06a2 0x20411d82ff090a 0x244c48385af05a6) (w 0x247447b88c7086a 0x176435484610f0e 0x5e32f80171142 0x18842b584731045)) (q (w 0x228447b85a711d2 0x25b41e583170bbe 0x18f43268a4703e6 0x134c1698017147e) (w 0x13d200bca3f002e 0xee431340878466 0x5c21488a08467 0xccc0b986868477))) (q (q (w 0x1c0c1f884610e06 0x2484199823b08c2 0x5e00b88a111ee 0x151211dc27d06d1) (w 0xebc1ae436998c2 0x228400b81711046 0x65a1aec643002f 0x5cc3f743f1824a)) (q (w 0x1f340d582df0206 0xac134827d04ca 0x1172214c5d90dde 0xbcc3f7816d02e6) (w 0xc230874f0852 0x5c05282d30c86 0x201c197852688bb 0x56c54583510aa2))))))) (q (q (q (q (w 0x742a084bb097e 0x1aa43a7816d02e6 0x7841ad89fd0bb2 0x1a8c17784610e06) (w 0x190c00180a508ba 0x11ce2d7801705a6 0x146427d81070159 0x1a7c0ca866b01e2)) (q (w 0x56c1a88551065e 0xbbc23987f90fce 0x78422e86a305e6 0x1aa423087030512) (w 0xb4c32180030bb2 0x117605285af002e 0x2004545816d1041 0x227c35182f302b6))) (q (q (w 0x1764354845d1206 0x1c1222ec0a50b5e 0x56c3fb835102da 0x23b4351847385e6) (w 0x1aa4052845d112e 0x14d222ec5af0bb2 0x18fc2bc85cd07e2 0x226444d889f1122)) (q (w 0x1ca4230874f105e 0xeda1f8c46f0e6e 0x1a8c13e824d0822 0x1bbc0158a3117e2) (w 0x93623787290bb2 0x129425185370aed 0x5cc24483a70972 0xbb41ad8a9305ae)))) (q (q (w 0x196c0ad8350876f 0x10462ec86a9117a 0x1d3c1db8197035d 0x1cdc39484610f0e) (w 0xec20d7c5a308de 0x140c0d7841302b6 0x1e1c2d7816d0822 0x2a4c2ec86a908c2)) (w 0xc126829f06b6 0xd7c2d30c86 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150620989089882620001),(1,14362787926),(4,98967590600839),(6,810742502202130478),(7,98967590600851),(8,657604719695413264),(10,8634112167667311665194),(11,1117021915640709175),(13,58830784421895),(14,12987210468605815431256),(15,14564114486),(16,8633923006042299793455),(17,9150625494890412605486),(19,114363102060679),(20,2515283741154743727621145616498722),(21,458800),(22,12214255662),(25,1058469619772219438),(26,68727060520977),(27,16107331696),(28,1139540462124204093),(29,7018327810643799025934051060752471),(32,1139547611097399374),(33,4381532852081048213366829793575056),(34,76473745654644329338511513),(36,1117006519592108078),(39,123707272380432),(40,1414163272303001611),(41,170158797759894530105953503904390208618523),(42,104580717400733504317603866),(43,1080966177365033011),(45,9298276037814302228535),(46,3959816221),(49,8634085146068742012954),(52,9150666050926625734753),(53,84672462856327),(54,139104395567159),(55,136351992471686),(56,1558296054712688666),(57,1139534413333717165),(60,264949393471234821048244518918),(61,9335137998014946975950),(62,1080925489394802714),(63,76170222490771708669861967),(64,9150666050928169631791),(65,3800385095994014294027),(66,128658498511049),(67,37480722275694266527842365),(69,16643227664),(71,1085458779393286190),(72,69520872489714884996612142),(73,9731956782),(75,113809185431598),(76,9597706286),(78,1117021355817689102),(79,9597673518),(81,113809051148334),(82,13892706350),(83,7600707155339020124207),(84,1117024662808436828),(85,9187564032779678744752),(86,50033685356566),(87,1823976541990764550),(88,139102986379445),(91,114363102052491),(95,874015894275579625869024706589),(97,581901340000755290431814746247),(99,70730646945142892467445960),(102,318542514434555572788670377964458587013159),(103,132506923425997),(105,103366643605651),(108,103366643761299),(109,113809789468807),(110,1139547610761928917),(112,9335137998013873062076),(113,136351992373294),(114,16107626608),(115,104581381609634144050708506),(116,386577386038335467288713041540026365878298),(117,65288783476244755810246792),(118,34155844189827211689476125),(119,114363102224523),(120,15052993577442018517068),(121,13355924648407215857675),(123,134700644655253),(125,74962256307231159883669591),(126,76171477229688580234477655),(127,74957348883259577376104495),(128,421967084667289578646179748031015021772834),(136,963884132261617799),(139,1548336),(144,11806925115755695177784),(145,321),(146,454633859523945113938808465196839636058135),(147,50031738830877),(148,92918531571846),(149,20605062326672777517428756394535043100),(150,409860005375066123),(155,1450040),(156,8486434621845811585070),(157,777501306705948848661551530011),(161,62129386946608),(163,136349979205766),(165,569520124632220564321810636822),(168,1139543212648005808),(170,1548344),(171,136354475507805),(172,4949452702198146668784348896100498),(173,777458384895053158769477689390),(174,2121223766165842655979432094595885617087930002585692553222),(178,14429937710),(188,8855446074959027961910),(191,1013412174632255504),(193,80273610948643),(197,138554169499683),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,14905419600110310195234),(203,12618036867212570648598),(204,95117554827398),(205,99515601338502),(206,4746653355894328151246808166744110),(208,1657386792527863825),(210,1080966169043075119),(211,1035951071879708806),(212,1117024661265236065),(214,7870322672225898957079418149060642),(215,2776769487340044567096268340087858969102966830),(219,41875347331521204806641897721072926775),(221,767590531065842693005772259353),(222,7342856270845887814182774099501152),(223,68725987041360),(224,563012083009773610),(226,100616522227758),(227,83016886444082),(228,12987642858152588345360),(229,9298212941231439978587),(230,467997858884264295008499187759),(231,1035927981128999046),(234,69520835506133846121111594),(235,491576),(240,175929444196393),(241,111834272426486779701772304),(242,3772981326741597458334482080841774),(243,72544035498868365467181078),(244,47834259308566),(245,16644186140),(246,131951059468335),(247,3793263735438554786575352534868118),(250,1139543212648169648),(252,33801262285482295043297147115415616116040191631394),(255,792376532571739135308892430362),(256,9298240006267967332398),(257,102816552149038),(258,1585320400987488281),(259,747805852612901954708832616486),(260,102815948431406),(261,1080978821413699752),(262,1139539913509019694),(265,102815813951534),(266,129205167022126),(267,129204093018158),(269,53882311598165),(270,1085460428459401262),(271,1053936882281431087),(272,1053944578930204810),(273,8633913996085943459883),(277,136901680382006),(279,1058448728984338571),(280,7342539319505518484144211844595746),(281,626472622171607642006022119470),(282,9335137998015013797935),(283,503638508227111580102311969406629961859106),(284,128657894252640),(285,1013412178323521585),(286,127005002620974),(287,193520556802136),(288,275398975851772050759142407672043136537040522842660910),(290,9335169526511208628397),(291,626472622171607642554435346479),(294,34155733464309180771262510),(295,1360149213027319846),(299,4026982425),(300,97318255845422),(301,1711436585126035516),(302,94019452526638),(303,792727004248072238),(304,7464206541237453734074509424951330),(305,193520556802128),(306,96768164479022),(307,93469629595694),(313,4868347825001918953385699486392367),(316,32439284351002),(317,1135009367188963386),(319,60150082105389207311419912889129304098),(320,8892366574258851520558),(321,7583793199),(322,132503030800430),(323,132503030603822),(324,416),(326,1058472370632253579),(327,131953274781743),(328,58830852251686),(332,563003285842812945),(333,72845455040316057116434461),(334,503677388511096421466243567391547475722274),(337,17115838832783799473107897694283849746),(338,1013423728095584391),(340,131951932342296),(341,100067639189650),(342,16442343474),(343,136352126910616),(344,24830951459),(345,2028481148238765635688335702958102),(346,1053928081825701947),(348,14020088505352818483229),(349,21475328056),(350,8265105228602035347534),(351,1824012830304206920),(352,827016490278277024780626026510),(354,1139531664017686696),(355,1139534414541709485),(356,927827294809759832),(357,7583760431),(358,1058448727910498350),(359,100615448510488),(360,623994322949904849967755567183),(362,5111761499046819718875755083161687),(364,1058448727105191982),(366,30239724085265),(370,11437373171306787553299),(371,842273747041992855),(378,58488567363354082089614506812867100697),(379,1117015863359971408),(380,74955503988154381854113816),(381,8634008573885799260206),(382,100953940049993599566864398),(383,6510313552),(384,84672664100910),(385,14026547292),(386,626454483339946423240492400667),(387,827020117203354891342584971278),(388,481918149437308975),(392,15052993577442152669209),(394,247603725516224686323537100806),(395,1058472368484212782),(396,326709292092749579989344011433951650857015),(397,193528073035868),(410,1414162722144362522),(411,351604291002770912147912638490),(415,68725986951197),(417,2515266397298923014271456770277404),(419,1657386792259289136),(422,792358098851404558508993257519),(423,11585690321747351920666),(424,491568),(427,481935193277063238),(428,247613398103517339262421909510),(429,420),(430,1058472370699190327),(431,424),(432,114860719424557616710762525),(433,37480722140563735369343010),(434,1080977166776860701),(435,136355548463151),(436,11807033223588973879355),(437,3154452505),(438,15052993573043636371527),(441,106394327572149130518200374),(443,70730646913613842086936622),(444,83572547854352),(445,14228750536),(447,9335174030111171772494),(449,139103322218696),(451,9187564045424532250829),(452,136904298930380),(453,463920795304517711),(454,175925820301337),(455,1085497266461343889),(456,7583793169),(457,8892172917275247042606),(458,7933036814229268684846),(461,1058470171138678830),(462,76473745650166570851860680),(463,487302960712060675306353483506986502111266),(465,1058448728111824942),(467,6510280784),(468,76167639856504654887510058),(471,136349911310363),(472,1020096748289130143426336391202),(473,916146359717779701518425276432),(474,132506990485703),(476,76473708761182573487063239),(477,136903761952921),(478,1139547061341659341),(480,8892123369431062618246),(481,515045623493168444301780860954),(482,136129065503743931046655107892832507150342),(483,75264635254997320633229446),(484,1008906378532036633),(486,4612136431718720839706),(487,15089945614031377539106),(490,4868154670688678343316414657060919),(491,114363102478382),(492,76473708761182572010143791),(493,12987642871350889152609),(494,851212768387612698),(499,58830784872486),(500,264950301936689651470370619406),(503,121510599188622),(504,39881505382415720213538466546118508599),(505,129205167079563),(506,56523849801459286612951054),(507,113813212414094),(510,139100771729565),(511,98968060395688),(512,129205234262155),(513,1585335794821455960),(515,16644841500),(516,3579078221298399395855),(518,53331616178190),(519,1085494517749325969),(521,1612415116274950179),(522,72846451619424479909306545),(523,1085466478256726062),(524,34155917976797460556021794),(525,111834272426525270594928690),(526,8855473096551423549528),(528,1085491219147604110),(532,460556615650113787313711931438),(533,1053968771675086944),(534,1085491220020134100),(536,13577366650333239574575),(541,9335106467319728660618),(542,106394327572166722704310384),(545,132505379938511),(547,8633913987295756763182),(551,1013424829015400495),(553,1058459174412042378),(554,463901001410535438),(555,1053968764427231282),(556,1013409975676370998),(557,76471457997162163891142791),(558,5132043911975608013344105029885998),(560,413),(561,1062963870932803631),(562,98967590625448),(564,123705258901528),(566,1121498023584948377),(567,428),(568,98967590600871),(569,6369231244724448364463010397741102),(570,463901001343385614),(572,136351656902704),(574,1751918947952836614),(575,896373164474025087224644976666),(576,8486430115491096485913),(579,15828342356412694454294),(580,1080987069696835665),(581,1085495068377948360),(582,9335174029561348718773),(583,9335169510015715664027),(585,563012082338594875),(586,1121525514932789455),(587,131953543487632),(588,13577366650333239713809),(590,1135030257909997584),(591,75263749811297729922900116),(596,30239791308823),(597,846820506821127387566534443087),(598,1139534413333635118),(599,1540278906820018198),(600,702640715096104976),(601,9335137998015013806219),(603,59380809392170),(610,132502560841774),(611,255045873156951779398740230154),(612,30226429398166602210934808),(613,8486511197880870289497),(614,10268393488),(615,12618009843414642122777),(616,5111736740548265718408485721563270),(617,1139543212648317134),(618,1058459724167700526),(619,1013430876934668495),(620,1035945575932190859),(621,74962293209700666021363758),(622,8744698040578771058832),(623,8634008580482063777838),(624,1053968769124950074),(625,2150183024433192946639856491315210),(626,4612163454967430438958),(627,871585959134056321372469862487),(628,1441182120482643985),(629,72544183289049821075652720),(630,411077715827796721407849408258558233034758),(632,76171181910632320853614650),(633,940939013525543597749687509016),(635,76169927532035308604104762),(636,1558296054712647754),(637,14942272559708702466054),(638,1139531664219070610),(639,1558296054712582170),(640,1139513522277163178),(644,1585320401255915597),(647,14942313110800872046621),(648,9298122869241979609168),(649,11585037196439035723821),(650,8633913992795328143406),(651,1360219032015683619),(652,126039851157201787302633498),(653,8670866033783203774510),(655,1053968768856514614),(656,103371422682249705900671031),(657,1360130521329647633),(658,131950657454192),(659,247613398103517349159771635746),(660,1121528812326428718),(661,846779544618819726),(662,8670902070828439232558),(663,7896026203352466571403),(664,13651072556336153288754),(665,871585959134056323021737304151),(666,1585329197751697487),(668,12765628834750780792858),(669,3948067150369521066031),(670,91282754872004453815599118),(672,24832032869),(673,1121528813467541680),(674,175930249535544),(675,104580717481811492354056218),(676,53332421509149),(677,111607611711530),(678,175929444237359),(679,1441220607818981405),(680,1855545175393804336),(681,8634112168222034051118),(682,842268248410013742),(684,68723436609561),(685,76473192009125537338515503),(686,8634112156669644849190),(687,846779546699481258),(690,104580348465810799044780058),(692,1896151788471115798),(694,1441254696504721454),(695,4126073443763008205071517443669364563050299426),(698,91277847448039477437923375),(702,1121499673859096746),(703,8855473096552094556231),(704,72845455409661261185663022),(705,9298244509318241820880),(706,4612194983466108411959),(707,579425459516324627913773269126),(708,9150670557827942711496),(713,1035951616198672408),(714,1621357445551554600),(715,1139540462124204220),(716,846820507706724260676295409719),(717,26391433527334),(718,12987624833856393977948),(720,21475328048),(721,62128917250127),(722,9298240006267967348906),(724,1396214294534086694),(725,130303738888238),(726,932345739991900206),(728,175925618925585),(730,623996742093032377857737351310),(731,129203757473838),(733,1008885487811043375),(736,1085491219147350155),(738,118211392782471),(740,12618689965574597500950),(744,9298086840444423774296),(745,12987642818567015686224),(746,9298212913740494856238),(747,9335169526511208890573),(748,432),(749,9298194897142962077738),(750,14429650968),(754,1139525618113151085),(755,1040431575991001113),(756,886435798775119776134115835951),(757,8486322022506594091054),(758,8670987639222432776239),(759,481935743771099215),(760,9335151511563211866284),(761,138550948626493),(762,102265117949968),(766,1053956125546856494),(767,347),(768,8389091376),(769,53332421484570),(770,657603620183785518),(771,106394622792065170369339409),(772,842273196212314158),(773,118209715044400),(774,76473192009122788559372335),(775,9335169526511208603694),(776,6862968009424483991598),(777,792727003308638254),(779,8670987641421523140654),(780,891813340661211182),(781,684626315781218328),(782,1013423729169014830),(783,32989308706842),(784,113809789468718),(785,828762948696596526),(787,114363102445614),(790,3758481425),(791,846779545893888046),(792,93469830922286),(794,131951059501103),(795,14759061659006066393138),(796,584378731421040985658298343470),(797,1053936882281472047),(798,76473708761182573218447407),(807,76171182131349388753199150),(810,2039894),(812,626468388938625793089275478063),(816,7785431122),(817,50583642456090),(818,100615112966278),(820,102814404665390),(821,83568923975735),(822,50583642497050),(823,175925820325917),(824,1657386792527724591),(825,113811735658631),(826,16711598166),(827,481917599413035034),(828,842274297670164526),(832,8633918497493259206703),(833,8597218666330316947502),(834,70730646913613844368941103),(835,1441288229864570927),(836,777520038636113978410867761199),(837,8634008580480117588014),(838,8486322025807008301102),(839,1540367417841598486),(840,1058448728581586990),(841,932341891030114350),(842,842267148361449518),(843,8486466158039661658246),(844,14315123789751604543522),(845,932325396476641326),(846,1121496368343998487),(847,15089887040847405711394),(848,8633913992795328397358),(849,639543586438176814),(852,3547451),(853,69953138559446170245179236742259343394),(854,11807051246232075173935),(856,481917599077490714),(861,136354474991645),(864,3514653),(868,14794739135668052885538),(873,11031603344631304355874),(874,1139544862318362829),(881,3547439),(887,3547447),(889,1135020366264647741),(896,80273610948709),(899,8486322008206566809616),(902,3547457),(907,247615513981987629636415406086),(916,3514703),(923,3514711),(927,13356005721448725102666),(931,3514715),(933,1630361895557636173),(934,1035908187906162790),(938,3514721),(941,1080944184179867760),(949,136349240868998),(962,1053922586415644778),(967,8855473083357954695207),(974,130307833077937),(978,1441220604195176496),(979,68725987041368),(980,8634008574435555172495),(987,102265051635847),(1012,684627416971264024),(1044,927821796849270862),(1046,819735405792378934),(1054,80273610948698),(1056,1008886590141939808),(1059,129207784521837),(1065,76473708761182573486997692),(1075,121509860958346),(1077,1585329197751664657),(1078,1080987613143703607),(1079,8389001245),(1179,9298244509318241714379),(1186,11142297321521979711530),(1187,175929444204591),(1188,1080949679992873053),(1195,11142315338119512449038),(1196,1013423728900579470),(1197,824256598410469415),(1206,1139543212648317130),(1208,963850593868234838),(1210,9187577554574884929689),(1219,68723436568618),(1221,1134987379708313724),(1225,3481903),(1226,6510313560),(1227,968387732895359118),(1229,53330005327897),(1244,102814740168794),(1251,1414163272303042586),(1258,1396146123604959254),(1264,1035930179346415677),(1265,1139543211440201929),(1270,134702658117778),(1271,72543814295617704243101838),(1272,138553498763357),(1275,1080987070167130256),(1276,1040445877024571527),(1278,3449203),(1282,68727060521007),(1283,1035927975893524519),(1286,9298244509318241452204),(1303,1085491220020134095),(1304,1396148323836420118),(1305,136349642858551),(1310,13208332681418425950255),(1311,1884387),(1312,129207784136843),(1315,1139543212648317098),(1325,15033172022),(1328,2040035),(1329,1859767),(1331,3481963),(1332,139104060407989),(1337,3416427),(1348,131951059410991),(1349,53330273763357),(1351,113810661916807),(1353,3449191),(1355,100949106403997718168084494),(1368,8486511180284925698087),(1376,596757829582516449792287637680),(1379,563003285842837578),(1381,175930249510941),(1382,916185040805901156987932467227),(1385,134702725243050),(1387,14362820694),(1389,1139539913509298381),(1390,96768432914478),(1391,792726998207307791),(1392,114363102445713),(1397,114363102478471),(1400,1085491219147604103),(1404,8486466158589753508040),(1407,1139547061341618381),(1411,100949475365906288218857546),(1413,1441214006856900633),(1430,846779546498138282),(1434,1008892086827352125),(1438,1139544860908806301),(1441,8264843986837359870045),(1451,562982392235900954),(1458,13318999609771288756258),(1460,132506990739537),(1463,842273197286178962),(1464,14905419600110645796898),(1472,102816485294234),(1475,1139539913106481325),(1476,1139547609687875765),(1479,1441220604195102737),(1482,1585329197751664719),(1499,842273196279382070),(1500,1058470171071824010),(1514,134702389682322),(1519,1135011021960085660),(1521,98416425255046),(1528,1396148323836420134),(1531,8265082711149895884847),(1538,72543814313632103021019278),(1545,100615448510550),(1546,963870386017198219),(1548,9298244509316563935374),(1552,127007553347719),(1558,1035947225669755014),(1567,1139547061005811892),(1568,102814606057614),(1569,846779546565034131),(1577,138548934877277),(1578,1008891537675518010),(1584,136354542829625),(1593,138553297805468),(1600,1139547610761617589),(1606,702640713217318928),(1609,13355929156955920621615),(1612,1117015863091470423),(1613,1117015867252736089),(1616,8634085116382599127127),(1619,1053956125748215946),(1620,9298280541963685331113),(1624,8855364996965891448886),(1631,1859751),(1632,1612347497450889254),(1633,9298086833846011830353),(1634,7600761199081552486428),(1638,108202698242195238399959087),(1642,579425459516324627911827079302),(1649,132505044328583),(1658,100615649910926),(1659,12618581870388051640342),(1665,1139547061341356205),(1670,8486515703133926711498),(1674,1139513522210095258),(1677,810742502202212376),(1682,8486430115490425069607),(1688,1035926881885814886),(1690,1630433370859986986),(1691,1117019163639275559),(1696,13726043990878331502642),(1714,1013431426086387854),(1717,1558295504688332826),(1719,9335137998015349260457),(1723,61479310086317331555417466732972146722),(1724,9187577559522083152025),(1734,59485224696296469153607600217912557602),(1741,9298001285247925452954),(1746,6789090952341407989849),(1756,819738704729284624),(1758,136351656902713),(1762,1139543211641364653),(1763,136349105922095),(1769,76167713706561583562055768),(1770,819734300642910255),(1773,13355924651156800397354),(1782,9298244509318241558704),(1788,13208350699117684908079),(1789,1117021362930966571),(1795,1117005966950015057),(1801,1058470170803527819),(1809,1117005966949605391),(1810,113809789468811),(1812,827018908129880225243500044335),(1814,1035913683047768091),(1815,842273747645841542),(1824,6936818045460759527558),(1825,102814740168732),(1826,1080966725309087856),(1827,12987016787981838704669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521674 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5409284ef03d1 0x168c29a8385160e 0x1fe43f387f1086a 0x93417981af0ffa) (w 0xb4c32180030b5e 0x11bc39484610e9e 0xc040b687b6824b 0x15fc3ad84cf1002)) (q (w 0x16bc1f88125006e 0xb4c3218003062e 0x49600b846f0e6e 0x6ec090816d0fed) (w 0x49444b88ed08e6 0x1c0c37786a908ba 0xc2d784610bb2 0x48616980170c86))) (q (q (w 0xb940c3810709d9 0x4960da894505c2 0x13427141af861a 0x20bc44d8455128a) (w 0x4944228d76809b 0xadc026829f065e 0x9c414181e10596 0x1bbc37184610e06)) (q (w 0x4961ad89fd0bb2 0x1464009814108f9 0x1d6c5f882e5035a 0xdc44f878f11ce) (w 0xa342a08125109a 0x16bc16986430006 0x1bbc37182890cbe 0x5c1ad89fd0bb2)))) (q (q (q (w 0x158431241418242 0x333445e41bb8ace 0xc092856311f6 0x2a4c32f82d30c86) (w 0x41c23e424d86b6 0x190c001830d85ca 0x2fc417081ad0106 0x227c3c788c500ae)) (q (w 0x93442689031222 0x176437786e305a6 0x5c09085af0282 0x20e0ba87ee80af) (w 0x24c3e6412185e6 0x484015842904fa 0xc02b889f0283 0x1f12126c2d306ba))) (q (q (w 0x40c04987c302da 0x28c433786a304fa 0x1bbc23087030056 0x5d423443b78bb2) (w 0xbcc0ad83510662 0x176435485af076e 0xd6c4fe829f0376 0x27c43686a2876f)) (q (w 0x9341db83170a4a 0x15c169835d0006 0x784177804c849b 0x227c0d282710506) (w 0x1b8c23087031132 0x49433a404d8bb2 0x27f40dd82d3024b 0x21b45f8435d86b6))))) (q (q (q (q (w 0x13414f835d0f1e 0x15c32f85af05a6 0x5c12685d90dde 0x203c13e85f480af) (w 0x11843818acb0056 0x5b40b984f0849b 0x227c12682f30fde 0x93602b88971146)) (q (w 0x20141a8816d0be5 0x1a8c272815b05e6 0x15c2d7835d814a 0x27f40dd85d90d52) (w 0xede126829f06b6 0x1a8c13e80930fc5 0x121412083d58056 0x232421a85a30a6a))) (q (q (w 0x139447c8915123e 0x1aa44fe81bb076e 0x17641ad874f0f0e 0xa7c02b85af08c2) (w 0x28140924241849a 0xd6c4fe81bb05a6 0x5cc400424d853e 0x247c19985590c6a)) (q (w 0x16bc0268057049a 0x9061208017009b 0x17720a0c1410005 0x5c40ba85f304ae) (w 0x15c44f8141076f 0x20120a0c2d30482 0x247c1ea82f302ea 0xd6c4fe81bb09ca)))) (q (q (q (w 0x15c2d78141053e 0x13600b804d0482 0x6cc0ca84fb140d 0x101456d837e80af) (w 0x19b425d80528283 0xeb4321800308d6 0x225413d850b0f4e 0xb4c44c88971146)) (q (w 0x28fc0a084050b5e 0xd72029c017009a 0xa7c0dd85d90d52 0x4b2120c35b13fa) (w 0xb94083847d03f6 0xb840d686430006 0x245447581b517e2 0x1bbc37182d310aa))) (q (q (w 0x27f414f81bb0bb2 0x41c33a412d86b6 0xb84060847d04f7 0x1440c382490d32) (w 0x9ac13682ef0c3e 0x18042a28333130e 0xa7c0dd8241025a 0xb4c51f814100a6)) (q (w 0x1184381804d0b5e 0x27f42ec86a90dde 0x6ba029c01706b6 0xac4a282b705e2) (w 0x176437786e306a2 0xf7c31c8614835f 0x36a120c5e1088a 0xe821aec0270f6e)))))) (q (q (q (q (q (w 0x189c639835d0c86 0x28bc1bf844d02e2 0x5c20282410712 0x5fa120c04d00a6) (w 0x203c437825704de 0x13ca1aec5f31146 0x1eb435487470ab2 0x5d423085d908de)) (q (w 0x5040b8835d025a 0x1340298241147e 0x13944644053802e 0xa7c1ad89fd0376) (w 0x22540db86748483 0xb4c44c8897036f 0x13451f84d3002e 0x6c434f435d80a6))) (q (q (w 0x95c1c68bf1065e 0x1184381831105e6 0x27f40dd85d90dde 0x1fa0d8c29f06b6) (w 0x6c440281730c86 0x215447c891511d6 0x9044fe81bb09ca 0x134c1ae829f06b6)) (q (w 0x28fc02980170b5e 0xc341704241809a 0x22640db430d835a 0x9ec05741b785a6) (w 0x187c5b882e10182 0xbbc0c381fb0492 0x15144c383330c02 0x6dc14f812d0376)))) (q (q (q (w 0x1bbc230870305a6 0x2be1ad89fd0bb2 0x190c27d81070005 0xb84177861f16e2) (w 0xa7c2a283330c02 0x23b447c88dd1562 0xb4c0578897107e 0x176437784610e06)) (q (w 0x28fc11a801700a6 0x95a057c241009a 0x5d42cc40c18be6 0x14c16986430006) (w 0x5c2378737015e 0x5c40608804836f 0x6ec26984e502ea 0xd6c4fe81b7053e))) (q (q (w 0x28fc05780530b5e 0x9241864053809a 0x261c2a28051030e 0xc09683330c02) (w 0x6dc14f81bb0c86 0x1b8c37786a913fa 0x11842ec835b0e06 0xb4c51f8053046a)) (q (w 0xaa00bc04d002e 0x614080404d84fa 0x2fc4197832d03a6 0x176437781d70056) (w 0xa7c1ad89fd0376 0x56c428856e80a7 0x139402982f105de 0x1c0c35489fd0376))))) (q (q (q (q (w 0xa7c23085d906b6 0x3060818802815f 0x15c42d780af1141 0x14b42db40af802e) (w 0x1aaa032c065042e 0xd6c17882ef065e 0x24741658a050506 0x15c42d78851120e)) (q (w 0x228414f80af002e 0x1aa434487a48203 0x4b6199870d0dde 0xbc4177826b1aed) (w 0xd34411866f1516 0x1c0c2b885af0cbe 0xd6c4fe81bb08c2 0xeba0dbc851053e))) (q (q (w 0xd3c5c787e102de 0x1aa447b81b71242 0x228423085d90e06 0x404057801705a6) (w 0xcc40bb8686836f 0xda4490834d1046 0x6dc45084610e06 0x404057801705a6)) (q (w 0x4062288ae0815f 0x6de226817707b1 0x74e08381b305c1 0x5e0578641002d) (w 0xa0c0f082ef046d 0x95c04140af8596 0x48411d802a8107 0x224418c86748243)))) (q (q (q (w 0x225c00b889d05a6 0xac2a4812a842f 0x15cc2fd85f906a2 0x137c25b837d0b9e) (w 0x29444a855303e6 0x2a4c169865f042e 0x226c44c882f06b6 0x225c450889d09c2)) (q (w 0x1184381889f03c2 0x24410b412b802e 0x1f340f983cb0126 0x228c24c81c10e7e) (w 0x228444f88970256 0xb4c44d84e1113a 0xa2453984610f0e 0x12d42c34091802e))) (q (q (w 0x9e409a8621005e 0x2942a981f309be 0xc52095c01705a6 0x6e40628277065a) (w 0x28c401581d7030a 0x6ec2ec86ef17e2 0x7841ad89fd053e 0xd5a062c4610e06)) (q (w 0xbcc47484c90702 0x2e5421a80f3018a 0x6ec230874f118e 0x27f431286290906) (w 0x29cc3a5829f06b6 0x3ec48985570512 0x246447b80a9123a 0x3ee0b6881e8153))))))) (q (q (q (q (q (q (w 0x23940d880ed0ffe 0x212448b88c3121e 0x27f414f81bb11e6 0x5bc24441b986b6) (w 0x27f4321841a842f 0xafc3d0423786b6 0xbbc0018d41097e 0x3cc3a580c50c86)) (q (w 0x120c11b8b950a6a 0xb4c2ab86290c4a 0xa2453984610e9e 0xd6c4fe829f0376) (w 0xd5c283836c846f 0x10d429a83cf0a12 0x23041d888e305de 0x8dc4228053083a))) (q (q (w 0xa7c0dd84610e9e 0x8de0dc835b13fa 0x2a4c42681f91221 0xa7c0dd828914e6) (w 0x19d20fcc35b13fa 0x8dc47888dd0a62 0x4ac05481b903f2 0xd6c4fe82d30cbe)) (q (w 0x2a6048829f002e 0x30140b1849701e9 0x19c02c826513ee 0x6740d58115072a) (w 0x3e401782e10b0e 0x17cc310816d02de 0x9e418981350656 0x2942a981f309be)))) (q (q (q (w 0x176435486ef05a6 0x2a4048829f002e 0x6c40b6880480b3 0x245446488eb05a2) (w 0x124a07ac0170baa 0x62c07a8499093a 0x1642ea84610f0e 0x3d604880170152)) (q (w 0x239c1688217037d 0x175407a891f118a 0x24400b80a900b2 0x2a402c85d5037a) (w 0x5c1448a730122 0x245401a87da80b3 0x16e00b805a806b 0x24602c8121113d))) (q (q (w 0x5c48c40a98256 0x40c0ba87fe81eb 0x3d43218003032e 0xb4c461890f11ca) (w 0x3d600b846f0e6e 0x7840dd86c90c6d 0x27f42ab84610e06 0xcbc196829f06b6)) (q (w 0x20ec6ed88328243 0x4ec30f412b830e 0xa7c00b85d90d52 0x244c09581210277) (w 0x25d2090c28914e6 0x15cc176866b0b1a 0x14c40798385018a 0x18ac32180030836))))) (q (q (q (q (w 0xb4c2ab86290c4a 0x29cc1ad89fd1526 0x1ff2062c29f0512 0x31402982f302ea) (w 0x2a432f80f50242 0x3ce00b80590122 0x197c07981f9122d 0xd2079c091002e)) (q (w 0x16402d80c502ee 0x5c07980a90baa 0xedc27540358122 0x5c16980f3006a) (w 0x10e41d9403580b2 0x18da02cc2fd0582 0x16e03c86c90542 0x14f412782290036))) (q (q (w 0x6d42c8854d05de 0x17a444e889f034a 0x20bc44c889b09c2 0x1b8c230870305a6) (w 0xd6c4fe8a930bb2 0x245a03cc035002e 0xa7c0dd82d3024a 0xd6c01a807913fa)) (q (w 0x24600b8919002e 0x6d42ba835517e1 0x93a054c29f0612 0x2a448881e100ae) (w 0xc2428b832d065e 0x6ec04881fd0cee 0x1c0c1698079053e 0x176437786e308c2)))) (q (q (q (w 0x197c01a835b13fa 0x1dc20f889080af 0xdf41e5840b084e 0x28f439f84310a7a) (w 0x227444f88a3036a 0x11843c3889b09c2 0xd6c54985d90dc6 0xd400b828914e6)) (q (w 0x93448c407980ae 0x1e401a8017122e 0x7f405485da8123 0x1e404880c5853e) (w 0x1b8c377803500ae 0x228432080358bb2 0x1e60b6882280af 0x14c09d8a330662))) (q (q (w 0x15c32080918ae2 0x61c28b40f3806a 0x1c0c057891681eb 0x27f414f81bb08c2) (w 0x176437180f506b6 0x324156867a815f 0x6cc02585cb08fa 0x93c4ab869904c2)) (q (w 0x1c0c13881e1128e 0x27f40dd84610f0e 0x176437180f506b6 0xcb4195867703fa) (w 0x12e14f8309065e 0xc144ca85e70551 0x12c47a882111ce 0x19dc184832b0662)))))) (q (q (q (q (q (w 0x15c416980af03fa 0x2082064c65f053e 0xc24025833102e2 0x15c432f80c9015e) (w 0xa7c00b80f3006a 0x161448d403580ae 0x27f414f81bb122e 0x13ec475404b86b6)) (q (w 0x78412781950366 0x261c196832f123e 0x12c0fe86770612 0xa7c0dd803501ea) (w 0x1b8c230870300ae 0x3cc1ad89fd0bb2 0x9a43504035802e 0xa74118404b8356))) (q (q (w 0x246442889130aae 0x197c2fb813b065e 0x6ec1448a731526 0x228414f835b13fa) (w 0x24402bc035002e 0x18b404540919142 0x65427d88e88117 0xc0e9808b05e2)) (q (w 0x19dc197832d0c8e 0x2284169813b053e 0x2444288919120e 0x15c00b85d90dde) (w 0xcc409d405782a6 0x15e45080571046 0x22e09d8331080d 0x744048c2970685)))) (q (q (q (w 0x14540d581cf05b6 0xac134822d0d42 0x197c00b82d303ae 0xd444c882f00da) (w 0xbcc057c5d90dde 0x19040a9816d0fde 0x2d942ca40c980ae 0x33040e883ab01e7)) (q (w 0x14540d581cf0aba 0xcf419c82690d42 0x1b42fb81d70056 0x226c44e8899105e) (w 0xd400b835b1526 0x9d43e6412185a6 0x1fbc19e817306a2 0x138409082f3053a))) (q (q (w 0x226c1ad8a9313fa 0x20bc32f85f7002e 0x32440780351132 0x242064c0570c82) (w 0xac16d822d04da 0x2462ec86ef03ae 0x4960fb826b1289 0xac0488339073d)) (q (w 0x17dc270829d03ae 0x2264417865f006a 0xd6c4fe8a93036a 0x226c2ec86e3024a) (w 0x1904048c017113a 0xa72064c0570192 0x12c015412b8a26 0x1bbc036801717e2))))) (q (q (q (q (w 0x3ea025c0350bb2 0x23cc0ad87ff1516 0x6ec2ec86a9002e 0xbcc1ad89fd053e) (w 0x155c13f812a81f7 0x29cc54985d90d52 0x27f414f81bb0512 0x271a095c2f106b6)) (q (w 0x1ff40b689e11c5a 0x1aa432f85f70256 0x12c17980350bb2 0xf9c34e82e082a7) (w 0x54c0c282b1108a 0xb4c14f804b01f6 0xd6c4fe85d90dde 0x15c32080570192))) (q (q (w 0x58e27d88e281f7 0xcb41248b7104f2 0xac0c281b50366 0x17643778bf103ae) (w 0xd6c4fe829f0376 0x1420c3c0c901f6 0xb940d7847d06aa 0x6b43218003020e)) (q (w 0x6d405482e11092 0x1aa437786e305a6 0x27f414f81bb0bb2 0x640b1405186b6) (w 0xd540ca89570b36 0x7f43588309065e 0xbc4028890f108a 0xa7c0dd818705de)))) (q (q (q (w 0x27f42ec86e3002e 0x3ec02b80c906b6 0x160200cc0570c82 0x2ba054c42704d2) (w 0x203a048c0910242 0x9d40bd8351067a 0xbcc14e817f0fde 0x2264270889b0122)) (q (w 0xd42fb8017105e 0x27f454980190cbe 0x12e025809186b6 0x75c3ed817d13c1) (w 0x2fc402585b1036a 0x1bbc23087030032 0xad2025c0910bb2 0x56c3ff835102f6))) (q (q (w 0xa7c0dd85d90d52 0x2be179835b13fa 0x21141f384a705c1 0x2bc0a981850562) (w 0x6416986430006 0xd6c4fe85d90dde 0x15c048829f0096 0xcc418440af802e)) (q (w 0x2bc028890f0b26 0x24414f804b05e6 0x190400c8057002e 0x122c36a401980ae) (w 0xccc490404b86de 0x64450813b00af 0x199c18d86148123 0x1a340f984b70b96)))))))) (q (q (q (q (q (q (q (w 0xaec01582691952 0x2be230874f0e06 0xd4405280a9067d 0x5b42f984f7101e) (w 0x2bc17987ef02e6 0x227444b889b1146 0x24400b801905a6 0x4ac48a40a9806a)) (q (w 0x32a434640af90aa 0x18044c3826903e6 0x215411840af815e 0x1184381854500a6) (w 0xa7c0dd828914e6 0x14e057835b13fa 0xb4c054829f0baa 0x5c00c80350bee))) (q (q (w 0xcec1cf40a98122 0x118438182bb0056 0x3632057c35b1526 0x49405782ef05e2) (w 0x138444d88a3036a 0x17dc4178899113a 0x2a4c2ec86e3006a 0x2be00b801906b6)) (q (w 0x14648780510259 0x2a405780c51236 0x176437186ef0122 0x20a054c0170032) (w 0x6405481710be6 0x1754029808a8107 0x17dc1698083053e 0xd405480170032)))) (q (q (q (w 0x246c0288918806b 0x1bbc3718083018a 0xd400b80190bb2 0x79200bc0910c82) (w 0x27b40e286230162 0x5840a2867d0d36 0x6631080a502be 0x23741e585ff1ad5)) (q (w 0x643db80690d2e 0xe6c106864b15ae 0x188409a80a5147e 0x6600b802d09aa) (w 0x223443e850b0925 0x5c43a888910fe 0x184424b81e4806b 0x51434d81c50b5a))) (q (q (w 0x14631080a502de 0x1edc029c06911ed 0xd426a862100a2 0x222a00cc0190c9e) (w 0xbec0294035802e 0xb200cc019006a 0x14e3248051802e 0x191402840198032)) (q (w 0x35aa00cc0190107 0x27f42378747159a 0x11ac1448a7306b6 0xf2c6b588e88117) (w 0x1d1c3258ad70d2e 0x188409a803308de 0x144052801909aa 0x15ca048c0510c8a))))) (q (q (q (q (w 0xf2c1be85b30bf6 0x1f2c30e809712b2 0x1745498a7304fa 0x22142ab835b0512) (w 0x22244438171101a 0x24400c801710ea 0x99a04bc64b0033 0x19c31080a985d2)) (q (w 0x25c34b837709b2 0x24400c80a505f6 0x24666a868a8033 0x5c43a8c6108b1) (w 0x660298018812f 0x4d413483dd10a5 0x136c450844903e6 0x177c1198a470c42))) (q (q (w 0x29451f805109aa 0x22c47940538032 0x444b842b11ba 0x1a5c04883cb09b2) (w 0x22e32582fb15ae 0x2a405b40af814a 0x10842eb83e50b82 0x6402980af089a)) (q (w 0x208a029c0a500a2 0x241c42888e9017e 0xa6a054c33704c6 0x24844748823084e) (w 0x17cc4f888f70152 0x1a6c34b81450796 0x19409a80a50032 0x14c45084d50c42)))) (q (q (q (w 0x11ac1e1406580a2 0x2d5c30c88eb082a 0x5b40f98c9b008e 0x8743db826704d2) (w 0x7142d68ce3011e 0x6456b88a100ca 0x28fc0298135014a 0x192c02884d50c42)) (q (w 0x192c268404780a2 0xcc210862707be 0x13543108047089a 0x14c05280510032) (w 0xcc2da808a8067 0x294028801900a6 0x14432480510c8a 0x1ac0b787b68033))) (q (q (w 0x326c43540338232 0x192c0b787e102da 0x23a447b80ed1046 0x3d44508907123a) (w 0x1764371846f0eaa 0x33d2023c0350032 0x23a43b58d6b026a 0x2b5c14686970796)) (q (w 0xd423787470c96 0x11c01a82a500a7 0x7ec05e84c6808f 0x228448389130ed6) (w 0x94c12882b70452 0x26c54481ed0c6a 0x11c03b80a1012a 0x11e00c85d90dc6)))))) (q (q (q (q (q (w 0x9c4032c05d080d 0x6447b88a1123a 0x93a045c03500d2 0xa54054c2cb12b6) (w 0x24746fd89190d62 0x46406d81351142 0x642ec86e30116 0x8fa023c035008e)) (q (w 0x143409e854901d2 0x1b041988a8b0cde 0x1184381846f0eaa 0x2bac69a85888117) (w 0x51c0458822815f 0x4483885111d2 0x2fe45088f70163 0x31645080b10069))) (q (q (w 0x2e3c47c8a630469 0x2e3c49040c98fae 0x31406481b70fc2 0x1c0c4508053012a) (w 0xd4023801908c2 0x192c2a5869680a7 0x31647988f103fa 0x10ec34780f9016d)) (q (w 0x192c56b8c2d145e 0x16d4210842306fa 0x1cdc02380c5089a 0x14c45080b108de) (w 0x942058c019006a 0x2de6fd87e104de 0x1b8c0588077012a 0x14e00c80530bb2)))) (q (q (q (w 0x1e2058c1710f6d 0x1f84401826f00ba 0x1d542138451040a 0x15c0ff407988de) (w 0x28421183b90062 0x46406d88a1026a 0x1184381804700a6 0x15e01a85d90d52)) (q (w 0x1804195885311f1 0x15c03c8bf706a2 0x192c56b8ce30032 0x46406d80b11142) (w 0x15e0238053006a 0x1e46fd80af1231 0x11c3258ad719c6 0x15c1448a7300a6))) (q (q (w 0x1e645080350032 0x246447b844d015d 0xa2453980791bf6 0x11c00c805719c6) (w 0x192401a404780a6 0xdfa023c04700a7 0x8aa02bc405070e 0xa8a03cc047002e)) (q (w 0xf2c6b5830f027e 0x190c56b828d0bda 0xd443a3832d065e 0x221443e827108de) (w 0x11c00b88811112 0x191451f801900f2 0x33443e40af808e 0x88c44382710b36))))) (q (q (q (q (w 0x191400c80171112 0x1e60238079015e 0x1e603c8641008d 0x11c202801f0081) (w 0xae440640af802e 0x1f2c1c785cb02de 0x18043d6826904de 0x64057888d08c2)) (q (w 0x5c43f801710ea 0x1e6023864500f2 0xcc41a881771ba9 0x6400b8875101a) (w 0x11c322807902e2 0xd42023c8c70033 0x9f40d08601010e 0x12ec25f81730fc2))) (q (q (w 0x11c2d18c9b1142 0x11843a787870b3a 0xd43258ad70032 0x27c22340798b5e) (w 0x19240348005038a 0x21c03c891c810f 0x23dc03cc083006a 0x5c322887e810f)) (q (w 0x222a03cc079010e 0x149a043c0170c86 0xadc0ee832f0aa2 0x50c23084bb097e) (w 0x2b5c0bc82cb0506 0x22246588271010e 0x5c43a882b1102 0x192c043c01900f2)))) (q (q (q (w 0x130419782f8815f 0x50c0ee82b71142 0x10d416582830b46 0x2bc56b8017008e) (w 0x1062023c07904e2 0x1e621a827110a2 0x24740438645008d 0x5c52d80870c8a)) (q (w 0x1f8413e8064808f 0x231a032c8a102ee 0x19402340878b92 0x9f40274065923a) (w 0x5c4406833106a2 0x20a2027c01710ea 0x13a057c83d032e 0x11e02380650c8a))) (q (q (w 0x19402386451111 0x9ac17a4047802e 0x2fa027c6010a8a 0xa1c1328035038a) (w 0x134a032c0470126 0x23da058c0470032 0x31600c874f07b6 0x19451f80b108c2)) (q (w 0x27c11082668163 0x183c05f8005038a 0x3140588051008e 0x2da028c06508c2) (w 0x7aa032c0191c46 0x1aa423087ad06c2 0xec48c40b18bb2 0x28fc02380b10c7a))))))) (q (q (q (q (q (q (w 0x11bc3a3864b15ae 0xce01a80330032 0x28fc02382350189 0x19447b803308c2) (w 0x176437188f70066 0x5dc019c05300a2 0xee0b88032806b 0x2741f484330a1d)) (q (w 0x134c56f81951232 0x7cc113826903b2 0x49c02e866f06c2 0x1eb43548747066a) (w 0x11bc1d788230e06 0x244c01d84610bb2 0x241c4508047147e 0x23a400c88c710a2))) (q (q (w 0x25c32480350fc2 0x2a5c3fe40338066 0xca01ac7f10f86 0x65c3fe403b8106) (w 0x11ba028c7f10fea 0xd8c1a84053890e 0x324c13f85b907da 0x8d428f88870446)) (q (w 0xdac1c6804f111a 0x1d3c533816d0fda 0x28fc230835f0e06 0x220441588750bee) (w 0x21e4023817110fe 0x190401d80170032 0x6601986450066 0x2204415808b10f9)))) (q (q (q (w 0x5c43a8019101a 0x11c0bb887e808f 0xcc41a8826f0f96 0x6400b8875101a) (w 0x191401940178076 0x1fc48a4017802e 0xce18580168033 0x5a01dc2a7002d)) (q (w 0x84400b4047868a 0x17610c8016809f 0x5a032c215002d 0xc7c00b407f829e) (w 0x22e0a480168107 0x5a04bc14d002d 0xc9c00b409d8646 0x2de19280168163))) (q (q (w 0x5a05fc34b002d 0xc8400b40c58652 0x33610480168193 0x5a074c213002d) (w 0xd2400b40ed841e 0x48618e801681f7 0x5a092c9b9002d 0x2b4c00b41278f52)) (q (w 0x4b65c380168257 0x5a09dcb89002d 0x36400b413d976e 0x4fe304801681b3) (w 0x5a0a2c60d002d 0xcc62a41479886 0x53662080168293 0x5a0a7c617002d))))) (q (q (q (q (w 0x155400b4153859a 0x57e640801682b7 0x5a019c033040d 0x18bc00b41619a2a) (w 0x5e632c801682c7 0x5a0bdc1cd002d 0x390400b417d8cd2 0x61633c801682ff)) (q (w 0x5a037c06f002d 0x15b400b41879c86 0x6566cd80168317 0x5a0cece45002d) (w 0x384c00b41a18d02 0x6ae2af8016834b 0x5a0d6cb2d002d 0xb9c00b41af87e6))) (q (q (w 0x6ce2ad80168363 0x5a010c021002d 0x34c00b41b98746 0x6ee117801681a7) (w 0x5a0dec57d002d 0xb1c00b4045808a 0x7362008016837f 0x5a0e7c691002d)) (q (w 0x2dbc00b41d18a56 0x7661fe801683a7 0x5a0f2c501002d 0x146c00b407380e6) (w 0x7e659e801683d7 0x5a09cc139002d 0x7bc00b41fb8402 0x7f66e2801683df)))) (q (q (q (w 0x5a088c111002d 0x12b400b41ff8726 0x8165c080168403 0x5a071c0e3002d) (w 0x1a5400b40498092 0x8261408016840f 0x5a0b2c165002d 0x80c00b40238046)) (q (w 0x83e71780168407 0x5a108c2d9002d 0x116c00b42138966 0x5e1fa8016842b) (w 0x85e44483910f95 0x23d448f83cd1041 0x44210cc84d1206 0x6446442218c96))) (q (q (w 0x2cd447c401991f2 0x1a4c018868a8447 0x2f542f840a38146 0x21f46ed8878844f) (w 0x29040a7422b910a 0x364113809c845b 0x8b409f814e844f 0xd942d18810827f)) (q (w 0x4fe51f813e845f 0x8c610486831419 0x4ae32e812b0379 0x20dec295016d) (w 0x1240a7822d000a 0x192c048414f80ca 0x88402480e901c6 0x3c07d81628093)))))) (q (q (q (q (q (w 0x3a6286866c801f 0x19fa07dc1650c99 0xf5c06383e507f6 0x58e0528ca702ca) (w 0x329c0b1879d0b2d 0x59405280910146 0x8ce286853882c7 0x12211ac109040d)) (q (w 0x2b2024ca3f029e 0x188407c810d1936 0x12446e88cd0292 0x5aa024c1650442) (w 0x40a7c119013e 0x22dc1198812846f 0x204211dc8d51196 0x7ba074c8b901d2))) (q (q (w 0x99c1328181050a 0x10d407281ff011e 0x1d1c11d82f701d2 0x27c0e2815308de) (w 0x1fc04b876b0232 0x59411b81350116 0x12607d88f70092 0x8442fe802f0121)) (q (w 0x59405281390c42 0x4ca048c13f011f 0x34423b8491078e 0x98c13e8c8c81a3) (w 0x167c01b8489068e 0x37c09881f10b1a 0x11b40b6816108ca 0x18ac6bc848881bf)))) (q (q (q (w 0x115c23280e585fa 0x37c14a803b0836 0x97412c846d01a2 0x1240b280cd040e) (w 0x3460b5809300ee 0xffc20d80e508ad 0x31410281e5052a 0x5b416484b901a2)) (q (w 0x1e1c3a780030092 0x27f4237872908c2 0x594047809106b6 0x3460b5809300ee) (w 0xd206fc4c10901 0x5ac06880770126 0x23c06f846f0e52 0x312068c1650006))) (q (q (w 0x3e45f18051046a 0x11bc39b820301a2 0x594001808f01be 0x11941e080ea81a3) (w 0x396103825908da 0x394118826910dd 0x122466282090a52 0x27c425c82ff084e)) (q (w 0xc1c01a816d0ba2 0x1240b580770126 0x24406f846f0e52 0x3440b28003011e) (w 0x264057874c806b 0x14408482070bd6 0xc06f803501f2 0x23c0b2846f0e6e))))) (q (q (q (q (w 0x24e06f8050806b 0x27c180816b01f2 0x23c23780350e6e 0x137201ac1650006) (w 0x19451f85c30b56 0x189c05c81cf0372 0x19605281eb039e 0xf5a057c07f02c5)) (q (w 0x109c47188e50a96 0x59400182ff0cda 0x2bc4f8855303e6 0x4d403285530242) (w 0x19601a807f0116 0x2d0c03840b9827e 0x1fc0458135024a 0x369416440d1812e))) (q (q (w 0xfe0b9846d007e 0x10f43f28e470fe9 0x2407b803f01cb 0x1d3c045848d0be2) (w 0x239201fc12108c2 0x14142e5866d002a 0x24a00ac13b02be 0x22075c0f90216)) (q (w 0x33400a803f043a 0x22c09a80e903e6 0x344075809f01be 0xc23787370e8e) (w 0x45c0d6403f82ca 0x32344a4813b04fa 0x3de24482ff0a0a 0x1d3c07b817301c9)))) (q (q (q (w 0x11423840e588c2 0x184c13386310302 0xfc0f280e5098a 0x4d407480970092) (w 0x34404f80df0116 0x19405c846f0e8e 0xfe0b28003006a 0x11621b84cd0fe9)) (q (w 0xfc4f882ff0cda 0x4d400180e901be 0x59403280350116 0x8341058626806b) (w 0x7ac0dc81cf0282 0x484057403f814a 0x4e4024803f0aa6 0x27c4336403f811e))) (q (q (w 0x5940018a3f007e 0x22c09a803511ba 0x86c0ae403f811e 0x41c0818105075a) (w 0xd5c2f787290e8e 0x23cc237842b03d2 0x21fc09f846b0716 0xe1446e883f11da)) (q (w 0xd401f88f11176 0x25c201ac1650006 0x191401a403f81a2 0x77c00640358092) (w 0x8140ad8add04ce 0x23ac0e088e4801b 0x1682024c8e711c6 0x5c4406888d0682))))))))) (q (q (q (q (q (q (q (q (w 0x2be115888680cb 0x6f205cc12300c9 0x194402540d18656 0x160a072c3890ca6) (w 0x24da042c0c7010a 0x2145178d0d0ca6 0x32fc0fd4085889a 0x35942268293025a)) (q (w 0x54c0dc81cf0c4e 0x8b40bb80a503d6 0x3ec18b8a610122 0x95c30d4091806a) (w 0x3440e340a58b42 0x3e402882f304ae 0x81c057809f02d6 0x1cdc00181d303e6))) (q (q (w 0x5941af8a6708de 0x85a063c091011e 0x3e4195805104ae 0x11bc39b816b03a2) (w 0xcac05280ae81a3 0x1c3406280b703e6 0x2961af8a670bb2 0x29414a80590835)) (q (w 0x31c01b80d100ee 0x27f4237872902ee 0x23c048817506b6 0x16601a81650006) (w 0x3e4195825700a1 0x11bc39b816b03a2 0x3c01d8160814b 0x10417e84270a52)))) (q (q (q (w 0x11bc394803501ca 0x3e0b2809101f6 0x1ff43ff82d70521 0x95c15d858d00a2) (w 0x2dc12c832b1bda 0x1c342378737018a 0x105c65440d18bb2 0x3c068803b07fe)) (q (w 0x31c01680a500ee 0x5d404781650006 0x3ec02c82090122 0x95c3f8400f806a) (w 0xf9c3fe403b8de6 0x7a40e581030952 0x214024846b0cda 0x7cc090826902c6))) (q (q (w 0x5d4016837d0146 0xc2fe83770aa6 0x22c09a803502ca 0x3c07d809100fe) (w 0x155c2358660805b 0x12646088b91186 0x239c3ea866b0099 0x130c25e8358809b)) (q (w 0x12ac1f583d30ffe 0x11ac3368d6b08fe 0xa840bb8049009a 0x4c31584570312) (w 0x7cc09082070be2 0xd7c5338737012e 0x4d4237874700aa 0x5d41ad89fd0a82))))) (q (q (q (q (w 0xc0078091005a 0x12601a820102ca 0x346c3f4826904bd 0xcac02382570b42) (w 0x1242ec870d044e 0x15404b807f0402 0x5d409a846f0e8e 0xc0078091005a)) (q (w 0x72a024c03502ca 0x1363368d6b07a2 0x23ac40a866b1595 0x1d1c01d804d00b3) (w 0xee2ec870d08de 0x7cc336866b0315 0x2409d80150a0a 0x1240b38605043a))) (q (q (w 0x1540ba803b0402 0x22c09a80350006 0x11bc3a3809700fe 0x3c01685d90e1a) (w 0x3e0b280fb0122 0x1c5a00ac1c50319 0x198c1d288b7106e 0x14141c1807109fe)) (q (w 0x51a016c46f0e8e 0x81c0c282ed02aa 0x31401ac00f029e 0x26417182668093) (w 0xd4024820f02fa 0x99201ac00f029e 0x188c04f82ed026e 0x25c00a8083040e)))) (q (q (q (w 0x126007803500fe 0x124037809f04cd 0xd403f8097002a 0x3e0078645001e) (w 0x1c2006c0e30019 0x8a00ac8e913e2 0x36006800f019a 0x3c066823d0331)) (q (w 0x34011809700fe 0x19240078641001e 0x1b4c019400d801e 0xbbc16d400f8452) (w 0x7dc0794023852e 0xce22a847503b6 0x251c178800f049d 0x942007c2710506))) (q (q (w 0x6b201ac35f1326 0x1dc01a40498b4a 0x110c1da842300e3 0x219c24d826906f6) (w 0x19fc33d815107f2 0x84c4b681f30242 0x28fc0068a470bbe 0xa601483e68107)) (q (w 0x92c01581dd00b5 0x2a4c6fc89fd0036 0x8c01481f706b6 0x6e2ec86ef036a) (w 0x6c12982710065 0x176437786e30046 0xd6c5498df90756 0x123200dc1b507ce)))))) (q (q (q (q (q (w 0xf840d24023808e 0x63c06980a88053 0xa0c195809d03e6 0x2482015c20f001a) (w 0xce47b88e90806 0x74a023c0bf048d 0x46c035405b831e 0x67458587e8810b)) (q (w 0x23e04b807f027a 0x1c341178b0b0fed 0xaac0a240918bb2 0x61a04cc005000e) (w 0x27e0a481250a92 0x2260b980890a5d 0x6b2051c00d02f2 0xa0c01a832b03e6))) (q (q (w 0x2f8c0b5807704e2 0x28c0058037028a 0x2660068099001a 0x32843f282330fed) (w 0x244585866b057a 0x1540b9843d0596 0x340b78099026a 0x11bc3aa87470942)) (q (w 0x18d2048c5d90e1a 0x26615580b70656 0x340538be302d5 0x2c0a280070147) (w 0x93a04cc00d0132 0x5cc075843d1562 0x74c02d81f300d6 0x1d5439b84a1001a)))) (q (q (q (w 0x2962ec86e308de 0x2c40e881f300e1 0x1534054c32b00e3 0x1c34052803704e2) (w 0x195400681bb0bb2 0x242052c16f0c82 0x142048c6550046 0x1cdc07c80eb0792)) (q (w 0x10243f2405188de 0x2ac46928a0701be 0x1764371824f006a 0x7cc5dc40c784e2) (w 0x5cc21e80c7019b 0x4d403f846f0eaa 0x340b78091014a 0x190451f86550942))) (q (q (w 0x7640a681808123 0x3405180a700b6 0x74c0f981d4814b 0x6ec0528007018f) (w 0x8c04c40a5801a 0x2445448641014a 0x7cc07b4099801a 0x9cc04c808b03aa)) (q (w 0x195400680911512 0xac3ad40918c82 0x24632280908057 0x74c15581a3043d) (w 0x4540b540998342 0x6ec00680a700b6 0x3405181a0814b 0x9c4054828281a3))))) (q (q (q (q (w 0x190c04440a9806e 0x38e00680a900b6 0x1ab2079c53b11e5 0x214001816f00a2) (w 0x1c34071806b02e6 0x1904048800d0bb2 0x31400580a280a3 0x19040ea81f303a6)) (q (w 0x38e00680511512 0x38c0038a89018d 0x146006864100a2 0xa0c37985350445) (w 0x27c423782190eaa 0x3402881350116 0x21f2028c6450122 0xc16a80918cd6))) (q (q (w 0x20042a787e4818f 0x38e35682f3100a 0x3260c781910191 0x74c0dd80ed0d09) (w 0x144006864300b6 0x2a600680a90c82 0x10f42de80390505 0x340b7844b07ca)) (q (w 0xefc5ea865c8073 0x27bc22f81d905da 0x3401c818103da 0xe61fb842503a6) (w 0x1c34071851110fd 0x31c55840ed8bb2 0x5bc54481ed0b36 0x9c213803901da)))) (q (q (q (w 0x11bc3aa81d303e6 0x1714050810b005e 0x2a4002800701b6 0xe6028800d0c82) (w 0x2654233899b0991 0x180c138843f0cda 0x27c3808b430cc6 0x52409e8125033a)) (q (w 0x25c045807f026a 0x112c2f28670813f 0x242054c00d084e 0x2a457583cb1ad6) (w 0x10f414182cb0656 0x1d543a3800d02e6 0xc230878708de 0x11042a4881c8123))) (q (q (w 0x2ac43838a07036a 0x1764371870d001e 0x1544078801c801f 0x8411282390d3e) (w 0x3c2d780230556 0x1c34001846103c2 0xd6c4fe85410bb2 0x18d415b832b0c86)) (q (w 0x1d541b9864103da 0x252403e400f88de 0x244007401d91ea 0x3d404f809700a2) (w 0x7413885d90dc6 0x4d404586430006 0x2052007c00d0072 0x27c433688eb0a9e))))))) (q (q (q (q (q (q (w 0xc386801d001e 0x4d404586430bb2 0x3e322800d0072 0x23da00ec66d12e1) (w 0x2042b888c700f2 0xe6006800f123a 0x2c0b980a70299 0x191c16581e680a3)) (q (w 0x389407c810f1b7a 0xdc138807080fb 0xcac03e80818192 0xe4007800d06ce) (w 0x1f8435d86068123 0x30540b6882311ee 0x1d540018e250112 0xd9c195808108de))) (q (q (w 0xe4007800d0122 0x2b416588e68103 0x42c0018c991b7a 0x20406d85c501f2) (w 0xe6007800d0072 0x23dc41186bb04c5 0x1f82040c46f0eaa 0x11e447b81730882)) (q (w 0x22c040891d04e2 0xe6007800d0072 0x1a42b88079118d 0xe4007800d11ee) (w 0x1a40d488f480d3 0x5fa034c039001e 0x1e600682830656 0xe9c21380ef0161)))) (q (q (q (w 0x3e40868c9b19ee 0xcac32580791c4a 0x3423782830e6e 0x247401c8069001e) (w 0x7cc0584069801e 0x1dc31a80350656 0x4640b5806b1512 0x1a601c800d00d2)) (q (w 0x326c0b9848905ed 0xe432588f7045e 0x247400780690116 0x25c3b58221001e) (w 0x3c01c806900fe 0x238c15987fc801f 0x1fc201cc8fb108a 0x1ffa034cd2513aa))) (q (q (w 0xb7c33582f31bb6 0x2bc0348039036a 0xa2453985d90dde 0x1a61a08cc48073) (w 0x21bc12d85cb08c5 0xbfc2138cc50682 0x1e623087ad13e2 0x1f443ed853b0fb9)) (q (w 0x24605781d504de 0x190404881f303a5 0x29cc02d81bb0112 0x3432180030512) (w 0x142c1e284f8813f 0x41c217838b08d6 0x1fc43fe87f5100a 0x24c2e987e70fda))))) (q (q (q (q (w 0x1d543a3873701be 0x40c0cb409388de 0x21fc46e87f711e2 0x298426980931176) (w 0x2a623787370c82 0x1fb43fe853b0ffd 0x21fc081814a815b 0x27f420d80ad01be)) (q (w 0x23c2063c00306b6 0x24c45d887f01e6 0x19040638295028a 0xd6c4fe85410152) (w 0x2f402886430006 0x3c006809f0016 0x27e0dd805a8127 0x5bc4908acb1045))) (q (q (w 0x11bc3aa8dbd07b6 0xe2054c5d90e1a 0x17c0b580f9021e 0x340e9805b03e6) (w 0x24c47b8647013e 0x5b470382f68073 0x17c044816b023e 0xe404981d300b6)) (q (w 0x22ec29187d6817b 0x16c05e81f30112 0x1764371800d03a6 0x7d405440398072) (w 0x87c19580d880b7 0x16c054824503ae 0x2d405986471b7a 0x16e028800b014e)))) (q (q (q (w 0x2f647c8b3503ad 0x7d447980ff11b9 0x22ec43f88f1017a 0x2d4059864700b6) (w 0x4540b580a702de 0x16e0288dbd0016 0x3f44ca804702ad 0x3c02d8c9b0006)) (q (w 0x3401c80510126 0x7f420782c48167 0x68406884270a0a 0x2cc1d3899501fa) (w 0x16c64d80030016 0xe40288093001e 0x3c02d864d001a 0x23dc00680390126))) (q (q (w 0xa6438340398126 0x6412a8a071a4a 0x3ac0b5806b00ee 0x11bc2ec87370dc6) (w 0x190c530800309a6 0x7cc007800d0c82 0x6601c800703a6 0xd412a826f0e0d)) (q (w 0x5ac03b864700a3 0x74c0f9811b010a 0x16e2ec86e3000e 0x11c2bd8b6905ed) (w 0x3c00684d30bbe 0xc64d80fc808f 0x2140b984e6810b 0x11c51f40858006)))))) (q (q (q (q (q (w 0x1d5402d808509a6 0x3c006801908de 0x1400680990072 0x132a00cc039000e) (w 0x14840cb8c9b0c82 0x1f5c035817301f2 0xc39b86e30a46 0x237402d846f0bb2)) (q (w 0x1c00681d303e6 0x6443f88bb0072 0x191432480008033 0x298c26940398032) (w 0x11bc3aa83db010b 0x191401c811900d6 0x191447b8019001e 0x19240d340398032))) (q (q (w 0x1f5429887d28127 0x106c48c84370fb6 0x191447b835b13fa 0x1ca44fe841b05fa) (w 0x1dc325846f06b6 0x1ac0d0816b052a 0x192404980050232 0x371c1a8406b801a)) (q (w 0x6401c806a8127 0x42415780d28033 0x112419580e08073 0x5ac04a83d90d0e) (w 0x17641bf870d0072 0x27c202800d019e 0xb6a035c00f0032 0x9bc1aa82950e0e)))) (q (q (q (w 0x1a1c1958071016e 0x222c2ec86ef0e1a 0x5ac04a86430c8e 0x6404f800d022a) (w 0xe8408083788167 0x9a413780ab06e2 0x34c19581d70b42 0x3c00c800d0212)) (q (w 0x1c205ac5d90e1a 0x2b1c3eb40b7822e 0x11ac2138af90796 0x1f8c3ea81c906e2) (w 0x2dc134826f0156 0xe1c05a816b012a 0x1d54035800d0c82 0x6404f800308de))) (q (q (w 0x1f82035c0b3001e 0x2dc0b5826f012a 0x27c03580390157 0x382035c019001a) (w 0x13a43fb40b3817e 0x2cc2e981c910fe 0x11bc2ec87550e1a 0xc08084270302)) (q (w 0x1714085802f004e 0x340358ce301b6 0x5aa035c00f0032 0x2ce04a8101096a) (w 0x18ec7128067132d 0xcac68180b1043e 0x2d632180b30d0e 0x2f66de862d0fc1))))) (q (q (q (q (w 0x34059810f0c86 0x5a05fc019001e 0xd543e587070b52 0x1c42ec86ef04de) (w 0x190c04c86870656 0x2fc712816b00ee 0x191c2ec870d0166 0x1ac0078019001a)) (q (w 0x1c65f18144802f 0x3404a808902d6 0x1c6038800c8113 0x3bc02084270101) (w 0x30540e9812f02da 0x6420280710016 0x1c600b806b001e 0x12c0fc83bb0301))) (q (q (w 0x194c32889e30916 0x2c2040c4050082 0x1a1c1958d03043e 0x2240388e250102) (w 0x1c340078019001a 0x1c603580170bb2 0x11ac040c05910f9 0x4041be817303d2)) (q (w 0xc2ec870d02de 0x2fdc437408981f2 0x109c13188f9102e 0x5b41d089f10846) (w 0x5a423787551832 0x3540d040b3823e 0x3432080b30016 0x1ac007801700e2)))) (q (q (q (w 0xc0c40b40b38032 0xdf40b6842313e2 0x11ac06484af0136 0x1a1c474832b0682) (w 0x2242ec870d001a 0x1cdc0598921001e 0xc038801908de 0x22600b811f01f2)) (q (w 0x2240848c9b0065 0x5c23787550166 0x9bc08b403380e2 0x1c600680110192) (w 0xa54044c26f03c5 0xd6c4fe81a1016e 0x1c400680b38c82 0xcc712816b012a))) (q (q (w 0x6403580170006 0x5ac04a80710156 0x6400680331c4a 0x140038098802f) (w 0x5e006806b002e 0x44c3b586490519 0x16ea019c645023a 0x7cc32480350002)) (q (w 0x83c03b8095018a 0x19140198e2502d6 0x13046e94001801a 0xb3c0bc8841107a) (w 0xce089800d1826 0x192434b80670361 0x47401980678136 0xce00b80190002)))))))) (q (q (q (q (q (w 0xcc712820f0341 0x6400b800d0002 0x600c80170ce6 0x1d1c26985390f09) (w 0x60c1e6846f1316 0x20a40c98b430e02 0x4d409281870292 0x5e04b808b00fe)) (q (w 0x5cc04980691985 0x27c447b82630152 0x11bc3aa86470106 0x4045800d0c86) (w 0x11c47b4019801e 0x19b447440338c82 0x19040198014808f 0x11bc3a3808b026a))) (q (q (w 0x5600080190006 0x23ac019c3cd1029 0x27c433688dd1076 0x150400a808300d3) (w 0x64001835b13fa 0x40458135001e 0x326c0608568802b 0x11a00cc00306b6)) (q (w 0xcac01084fd0a0a 0x1b400c81730d0e 0xc02a85d90e1a 0x14ca00cc46f0e8e) (w 0x6401d88f702e6 0x1d54323800300aa 0x34320846f0e8e 0x404b808b026a)))) (q (q (q (w 0x6a023c015001e 0x1ff43f3801b8aae 0x221a035c7f90ffe 0x21e4406887d0466) (w 0x34dc16d409390fe 0x75c1958021052a 0x2562ec86ef1b7a 0x123c0cf82c30085)) (q (w 0x12e401081ad0356 0x5cc34382c90656 0x1764386808b012a 0x10e03f821f0236) (w 0x23b4479801b11e1 0x190c0368043107e 0x1d1c04980170cbe 0x5e09a808b08de))) (q (q (w 0x190c03c81730151 0x5c4f880e700c6 0x4d4045846f0e8e 0x92c20682be802f) (w 0x75c2d082ef16e2 0x238a021c5d90e1a 0x16342828ccd0cda 0x840d5812b09fa)) (q (w 0x12fc25d80430656 0x5cc04882c90972 0x3a406f8413015a 0xa24539835b1526) (w 0x1504049801900da 0x2440f9835b13fa 0x3a406f80ad02e6 0xa2453980030a8e))))) (w 0xcc46f0e8e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1835162),(1,14362787926),(4,98967590600839),(6,46),(7,1966304),(8,657604719695413264),(10,129207650336950),(11,4888640139939937867713321572196399),(12,2821372338700419997662498953323491423934603290),(13,37480648475211019151859746),(14,64682918420222606066802714),(15,14564114486),(16,1053945678844493871),(17,1139547611030438069),(19,114363102060679),(20,129207784562827),(21,11142914385046251061382),(22,5132006769542598706350673698701318),(25,47152719101402260292517914),(26,26391433527310),(27,16107331696),(28,136351656894611),(29,623992509561040317834806616090),(31,104580348501865987698671750),(32,1139547611097399374),(34,436898647314653208),(35,127008627081398),(36,76171182131347188052557994),(37,9335151512112833700045),(38,856730678145897709939758587930),(39,15772000427),(40,91282385702912709257150478),(41,1035941169899167766),(42,104580717400733504317603866),(43,9335174030111171854543),(44,11807051200052318650423),(45,968373985778655279),(46,15771984011),(49,8634085146068742012954),(50,11807051237987482779696),(51,64685169125672580939866246),(52,9298167905234763571226),(53,70730646634345029886664728),(54,139104395567159),(55,16644268166),(56,693634616628691078),(57,139103321907373),(60,623989487246491276866373820463),(61,9335137998014946975950),(62,614090802967757790984314904623),(63,1269899),(64,11807051214346238754906),(65,1139543212648349851),(66,1139543212648153271),(67,12618689965582583521302),(68,916146359717779699316918984751),(69,1286299),(71,96722920826066069095497775),(75,1269907),(76,8633895966300445949999),(78,12617924778),(79,1058445978326155398),(81,7600864787373694730374),(82,71032324930152748253577350),(83,7600707155339020124207),(87,109416420787291612588195882),(88,12617859226),(89,616564867406826115728348471343),(90,792358098593118605282941026351),(91,84672260735023),(92,1135030813369745456),(94,1116992773347737647),(97,581901340000755290431814746247),(98,11946770586),(102,1058470171071561771),(104,8634004052691368624262),(109,113809789468807),(110,1139547610761928917),(113,96723363809133166267392047),(114,1139547611097473241),(115,104581381609634144050708506),(116,7600761173242358120474),(136,117661637206151),(139,1548336),(144,12684976283),(146,10402971738),(147,1053956124540297359),(148,92918531571846),(157,139104932823221),(158,100065961099318),(161,62129386946608),(162,9335106441476708581423),(164,123155705282656),(172,4949452702198146668784348896100498),(188,76473191860486407596326959),(189,57128497300358411217584175),(191,846777345595490438),(193,80273610948643),(195,10402971676),(199,94018043199622),(200,98416089710726),(202,1135006074090520730),(204,95117554827398),(205,99515601338502),(214,103366308298922),(215,15772041355),(216,100616723710103),(217,9335106444225487724591),(219,76473708761182573151510575),(221,129204831338635),(223,139103322087597),(230,15772123275),(232,103364428980366),(233,100066967896210),(234,69520835506133846121111594),(235,491576),(254,139104395952301),(258,12148097178),(263,100617327558790),(266,9334876754598251790471),(271,1053936882281431087),(272,13893034119),(285,856725237242064896876257919002),(287,193520556802136),(299,4026982425),(301,1711436585126035516),(305,193520556802128),(324,416),(327,131953274781743),(356,927827294809759832),(357,7583760431),(366,30239724085265),(379,1117015863359971408),(424,491568),(429,420),(449,139103322218696),(462,76473745650166570851860680),(468,76167639856504654887510058),(477,136903761952921),(478,1139547061341659341),(486,4612136431718720839706),(503,121510599188622),(507,113813212414094),(521,1612415116274950179),(528,1085491219147604110),(534,1085491220020134100),(551,1013424829015400495),(553,1058459174412042378),(555,1053968764427231282),(560,413),(561,1062963870932803631),(567,428),(572,136351656902704),(586,1121525514932789455),(591,75263749811297729922900116),(600,702640715096104976),(617,1139543212648317134),(619,1013430876934668495),(628,1441182120482643985),(638,1139531664219070610),(668,12765628834750780792858),(672,24832032869),(673,1121528813467541680),(675,104580717481811492354056218),(690,104580348465810799044780058),(715,1139540462124204220),(720,21475328048),(730,623996742093032377857737351310),(748,432),(750,14429650968),(773,118209715044400),(790,3758481425),(818,100615112966278),(822,50583642497050),(835,1441288229864570927),(839,1540367417841598486),(881,3547439),(887,3547447),(896,80273610948709),(899,8486322008206566809616),(902,3547457),(916,3514703),(923,3514711),(931,3514715),(938,3514721),(962,1053922586415644778),(1012,684627416971264024),(1046,819735405792378934),(1059,129207784521837),(1075,121509860958346),(1079,8389001245),(1221,1134987379708313724),(1226,6510313560),(1272,138553498763357),(1276,1040445877024571527),(1278,3449203),(1303,1085491220020134095),(1311,1884387),(1329,1859767),(1332,139104060407989),(1337,3416427),(1348,131951059410991),(1351,113810661916807),(1353,3449191),(1376,596757829582516449792287637680),(1400,1085491219147604103),(1404,8486466158589753508040),(1407,1139547061341618381),(1441,8264843986837359870045),(1500,1058470171071824010),(1519,1135011021960085660),(1552,127007553347719),(1567,1139547061005811892),(1577,138548934877277),(1613,1117015867252736089),(1619,1053956125748215946),(1649,132505044328583),(1658,100615649910926),(1688,1035926881885814886),(1717,1558295504688332826),(1719,9335137998015349260457),(1756,819738704729284624),(1758,136351656902713),(1763,136349105922095),(1810,113809789468811),(1812,827018908129880225243500044335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521674 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x27c4073804d0065 0x151c07484130032 0x27f400b80030a82 0x11bc1ad87471526) (w 0x3c0068015008e 0x404b808b026a 0x24840b98078802b 0x23dc4ca864b1936)) (q (w 0x34042864513e2 0x54000808b001e 0x663258014802f 0xce04b807f007d) (w 0x19b407484c10089 0x18c131823f0476 0xfe23787550e8e 0x23401e828b0175))) (q (q (w 0xbdc213853f0592 0x23cc2b288cc807b 0x2bfc03a803c8087 0x7f4322821f042a) (w 0xfc282804318a6 0x6423787470066 0x3c0068015002e 0x4045807f026a)) (q (w 0x262c0418784802b 0x191c69883cd0036 0x4a40cd81990306 0x4f40c381490e02) (w 0x1fc09a800f001a 0x23da00bc001012e 0x1d5404189f104c6 0x108c23783e5084e)))) (q (q (q (w 0x190c1cb83f7084a 0x1fc00b80a10c8e 0x3c00a80010116 0xcac34340178c96) (w 0x15c4fc859708a2 0x338c00680830bbe 0xf9421240198142 0x6e4fc8399088a)) (q (w 0xeec195825700d5 0x19441f7804b0cfa 0x19340208653003e 0x3432f80190036) (w 0x1764386840500fe 0xcc2a080690142 0x11bc1ad874713fa 0x22c09a800f0006))) (q (q (w 0x3e00b80150002 0x4440928b430039 0x25c00a8017001e 0x409a807f0116) (w 0x26402f81d28003 0x40bb80a4801f 0x5e1d488c8802b 0x200ac64b0029)) (q (w 0x134c544401982ee 0xe200dca3f03aa 0x76006801b0c82 0x96a00fc49f0859) (w 0x7c2828867108e 0x14c0ea84b91512 0xe43d68641147e 0x35c07c800108c2))))) (q (q (q (q (w 0x65400680170196 0x31419581f3003a 0x29c051816b03a2 0x27c0dd80030032) (w 0x73200ac015001a 0x1764371802b022e 0x5e00680851512 0x76107818f0189)) (q (w 0x171c03081b102d5 0x6bc0e68bdf0486 0x6400b801d00ba 0x7e053816a802f) (w 0x6400b800b0226 0x40b8800d002a 0x5e54480b6802b 0x5dc0068643036e))) (q (q (w 0x178c5ef40338002 0x3140d685c30092 0x7cc0284039840a 0x176437180330072) (w 0x191c51f8177001a 0x4540b580770002 0x6dc16580368067 0xde000800d1b7a)) (q (w 0x3401b8057002d 0x2f201bc00102ee 0x16f457c403d8c82 0x2a2413484630a86) (w 0x2dc326800d089e 0xdc01e8a3f0072 0xcc0008177001a 0x40b88015013e)))) (q (q (q (w 0xa653180288067 0x6540db8a890069 0x44c0f9807702f6 0x740628cf502e2) (w 0x1914014820f02fe 0x3400a81770066 0x1c1c16f40158002 0x191c05784e9003b)) (q (w 0xa2438686ef14e6 0x3e43218dbd0bb2 0x3c0e9816b03e6 0x1774006801502ee) (w 0x12c43f140298002 0x192019c62d03ae 0x5aa01bca8901c6 0x54014811f001e))) (q (q (w 0x5dc00f400f801a 0x2c00c80d0803f 0x1994007c015001e 0xe604483508053) (w 0x2c4062832b052a 0x21c07c816b00be 0x1cdc4fe864911b2 0x34322846f06b6)) (q (w 0x21ba01ec00102ee 0xfe49088231b8e 0x3c325803d0051 0x44c00f4029802a) (w 0x3400780290016 0x2a24305400f8002 0x17643868177016a 0x190c2da807c803f)))))) (q (q (q (q (q (w 0x191c038809b003e 0x3c0bb8015001a 0x3894038401f8002 0x3c0bb801f023e) (w 0x2d400b401f8002 0x5e2ec870d02ee 0x190c014cdbd0065 0x540068171002e)) (q (w 0x7c000800f02ee 0xc0bb80b2802f 0x340bb80bd0016 0x5c00f80150002) (w 0x5e40338e248017 0x2c325800d0366 0x248200bc015001e 0x7e544882310de))) (q (q (w 0x7c1be844d0845 0x26c07c81710d1e 0x11bc39b80711c4a 0x192c32288d9002e) (w 0x400781770016 0x49c67a4017801a 0x54007800b002e 0x2c02d800c8017)) (q (w 0x5654481d4801f 0x754019826f1b71 0x5c400a84d3002f 0x190451f8177001a) (w 0x1c0e981f30002 0x37401b40158016 0x11342de85d90e1a 0x30c0178027084a)))) (q (q (q (w 0x5405080db02e2 0x1c006864103a6 0x4007800b02ee 0x1c002800d0132) (w 0x2a2423c40158016 0x35bc1348478803f 0x1ec3268a690012 0x54007801f0bbe)) (q (w 0x5dc00381d3009e 0xa400680010016 0x40bb800d02e2 0x50c48e4029802a) (w 0x16fc326858b0b1a 0x1094213844d089e 0x2a3c06d802f004e 0x340e980290142))) (q (q (w 0x3c00580070002 0x140068099002a 0x114a003c00b000e 0x214544803503e6) (w 0x1401f816b00ee 0x4640b880db02ee 0x400580070c8a 0xcac01c400f801a)) (q (w 0x87c14a86490162 0xd6c4fe8073028a 0x3c32588d9007e 0x5dc00381710c8a) (w 0x4006800b000a 0x272002c00102ea 0x6640c7819b06a6 0x25c045807f0322))))) (q (q (q (q (w 0x33400d4007800a 0x2e3228641147e 0x28fc5dc81f3002d 0x3400586450c82) (w 0x64002808b00fe 0x30fc09085c68017 0x177c03d83e314d2 0x1fc006801f077a)) (q (w 0x40058019000a 0x2364714891c801f 0x21423787290c96 0x64006800f0c92) (w 0x64005803f0016 0x2e002808b001a 0x13a417981030039 0x190c001805500d6))) (q (q (w 0x1c3400c865f0c82 0x11bc3a385d90dde 0x3400281350016 0x13a42ee8002801f) (w 0x36e413780b90076 0x1764386800f0066 0x3400581350002 0x1914002808b0032)) (q (w 0x8428284fc801f 0x1f2c195853900da 0x75c3ee87d10faa 0x11bc3a3801f0c5a) (w 0x2c04b81351b7a 0x1400c800f001a 0x25c03f8664802b 0xb44744017800a)))) (q (q (q (w 0xa5422b862b0cfa 0x1684176832b05d6 0x15043f0826f0c5a 0x1c344fe864b11b2) (w 0x70c32485d906b6 0x5c0098119042a 0x400a8073043e 0x34005807f026a)) (q (w 0x2e0028019001e 0x64005808b007d 0x5d4002800d001e 0x4ec0ac400b8002) (w 0x23c061851d0c66 0x59c23d85d90e1a 0x190c02b8645092a 0x25c045800d0c82))) (q (q (w 0x3e0058001000a 0x5dc544822108f1 0x3400781b700de 0x3e0058001000a) (w 0x1fa441682dd0021 0x7c2008c09700fe 0x9401886570ca6 0x6fc1fb84d70012)) (q (w 0x329c1c1839d06ea 0x59c03f8023051e 0x400581770022 0x260068005001e) (w 0x101400080e50081 0x1b8c01540138016 0x4c00485d90222 0x1404b807f0c86))))))) (q (q (q (w 0x6400f40098016 0x1082009c009001a 0x41de816707ca 0x56005800500fe) (w 0x4c00bc221002d 0x3c0058009002a 0x5dc38680368013 0x22c00686450bb2)) (q (w 0x3e0008009000a 0x1414381866d0101 0x12540018a2f08c2 0x2409a86430c8a) (w 0x3c002808b0002 0x35ac02c40138016 0x9a43a3870d0172 0xf2c001846f0bb2))) (q (q (w 0x338c57886431582 0x4d400680110c82 0x14045800902ee 0x4c0058001001e) (w 0x5dc00f40038c8a 0x2c000800d002e 0x44432640058006 0x2846108423072e)) (q (w 0x11340018009000e 0x5d40058001000a 0x2 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h32 h55 h57 h59 h60 h61 h79 h80 h95 h96 h97 h109 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521674 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3936,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1043,(R u98 Z1948 98),(R Z2880 u55 55)⟩,⟨⟨Z310,Z4042,Z310,Z310⟩,Z1212,(R u34 Z2122 34),(R Z3228 u125 125)⟩,⟨⟨Z521,Z4144,Z521,Z521⟩,Z1436,(R Z2301 u61 61),Z3613⟩,⟨(R (R u80 Z829 80) u96 96),Z1752,Z2630,Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3957,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1074,(R (R Z2008 u111 111) u119 119),(R u57 Z2932 57)⟩,⟨⟨(R u79 Z344 79),(R Z4063 u60 60),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 Z1251 57),Z2170,Z3331⟩,⟨⟨Z565,(R Z4167 u60 60),Z565,Z565⟩,(R Z1494 u95 95),Z2369,Z3670⟩,⟨(R u82 Z909 82),(R Z1796 u97 97),Z2692,Z3848⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4000,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1115 82),Z2031,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u1 Z417 1),Z4108,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1319 82),Z2230,Z3456⟩,⟨Z638,(R u32 Z1516 32),Z2449,Z3735⟩,⟨Z950,(R u98 Z1838 98),(R (R Z2747 u119 119) u125 125),Z3886⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4023,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1177 u95 95) u119 119),Z2064,Z3190⟩,⟨⟨Z459,(R Z4126 u109 109),Z459,Z459⟩,(R (R Z1367 u31 31) u59 59),Z2266,Z3542⟩,⟨(R u80 Z701 80),(R u32 (R Z1632 u16 16) 32),(R u34 (R u18 Z2551 18) 34),Z3786⟩,⟨(R u82 Z998 82),Z1894,Z2782,(R Z3916 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3942,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1051,Z1962,Z2897⟩,⟨⟨(R u79 Z328 79),Z4046,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1224,(R u34 Z2132 34),(R u63 Z3266 63)⟩,⟨⟨(R u79 Z539 79),(R Z4150 u60 60),(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1445 u96 96),Z2331,Z3617⟩,⟨(R u18 (R u1 Z838 1) 18),Z1765,(R u123 Z2640 123),Z3827⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3982,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1081 18),Z2013,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z353,(R Z4083 u109 109),Z353,Z353⟩,Z1273,(R Z2191 u59 59),Z3339⟩,⟨(R Z588 u16 16),(R (R Z1499 u95 95) u125 125),(R Z2377 u109 109),Z3686⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1801 34),Z2696,Z3866⟩⟩,⟨⟨⟨Z194,Z4007,Z194,Z194⟩,Z1130,Z2043,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u1 Z424 1),Z4113,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1329 82),(R Z2247 u60 60),Z3491⟩,⟨(R u79 Z647 79),Z1535,(R Z2459 u16 16),Z3741⟩,⟨Z962,Z1850,(R (R Z2752 u119 119) u125 125),Z3900⟩⟩,⟨⟨⟨Z244,Z4027,Z244,Z244⟩,Z1182,(R u57 Z2074 57),(R Z3198 u61 61)⟩,⟨⟨(R Z483 u2 2),(R (R Z4131 u60 60) u109 109),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u123 Z1387 123),Z2271,Z3575⟩,⟨(R u80 (R u79 Z755 79) 80),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2577 82) 98),Z3795⟩,⟨(R u82 Z1009 82),(R u34 Z1906 34),Z2793,Z3921⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3949,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1058,(R Z1983 u55 55),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z333,Z4053,Z333,Z333⟩,(R Z1233 u96 96),(R u98 Z2151 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z546,Z4154,Z546,Z546⟩,Z1464,Z2338,Z3632⟩,⟨(R u82 (R u65 Z864 65) 82),Z1778,Z2654,Z3835⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3986,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),Z2017,(R Z2991 u60 60)⟩,⟨⟨(R Z378 u16 16),Z4095,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u18 Z1290 18),(R u123 Z2204 123),Z3385⟩,⟨(R u80 Z602 80),(R u32 Z1503 32),(R u63 Z2385 63),Z3718⟩,⟨Z926,(R u34 Z1813 34),Z2710,Z3875⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4013 u60 60),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1153 u31 31) u55 55),Z2047,(R u123 Z3100 123)⟩,⟨⟨(R u65 Z441 65),Z4117,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1337,Z2254,Z3498⟩,⟨(R Z669 u109 109),(R Z1547 u96 96),(R u80 Z2479 80),Z3759⟩,⟨Z970,Z1866,Z2761,Z3906⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4032 u60 60),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u32 Z1191 32),(R u57 Z2083 57),Z3220⟩,⟨⟨Z501,Z4135,Z501,Z501⟩,(R u32 Z1399 32),Z2283,Z3582⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z1736 98),Z2594,Z3801⟩,⟨Z1021,(R u34 Z1917 34),Z2802,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3953,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1069,Z1991,(R Z2911 u128 128)⟩,⟨⟨(R u79 Z340 79),Z4057,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u57 Z1242 57),(R u98 Z2158 98),Z3321⟩,⟨⟨(R u79 Z555 79),(R Z4160 u60 60),(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1473 u31 31) u61 61),Z2345,Z3639⟩,⟨(R u82 Z902 82),Z1791,Z2679,Z3841⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3996,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1108 82),Z2021,Z3010⟩,⟨⟨(R u80 Z399 80),(R Z4104 u109 109),(R u80 Z399 80),(R u80 Z399 80)⟩,(R u18 Z1302 18),Z2223,Z3434⟩,⟨Z626,(R u32 Z1512 32),(R u63 Z2396 63),Z3724⟩,⟨Z937,(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4017,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1158,Z2056,Z3111⟩,⟨⟨(R u65 Z449 65),(R Z4122 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1355,Z2259,Z3536⟩,⟨(R Z694 u16 16),(R u32 (R Z1628 u31 31) 32),Z2511,Z3764⟩,⟨(R u18 Z981 18),Z1874,Z2776,Z3911⟩⟩,⟨⟨⟨Z303,Z4038,Z303,Z303⟩,(R u32 Z1199 32),(R (R (R Z2115 u97 97) u109 109) u121 121),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,(R Z1418 u60 60),(R Z2297 u61 61),Z3594⟩,⟨(R u80 Z814 80),(R u98 Z1742 98),(R (R Z2620 u55 55) u59 59),Z3808⟩,⟨Z1032,(R u98 Z1936 98),Z2871,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3938 u60 60),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1044,Z1955,(R Z2881 u55 55)⟩,⟨⟨Z316,Z4043,Z316,Z316⟩,Z1214,(R u34 Z2125 34),(R Z3229 u128 128)⟩,⟨⟨Z522,Z4145,Z522,Z522⟩,Z1440,(R Z2302 u61 61),Z3614⟩,⟨Z830,Z1754,(R u123 Z2634 123),Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3959 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1075,(R (R Z2009 u111 111) u119 119),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z345,Z4064,Z345,Z345⟩,(R u57 Z1254 57),Z2174,Z3333⟩,⟨Z568,(R (R Z1495 u95 95) u125 125),Z2371,Z3682⟩,⟨(R u82 Z910 82),(R Z1798 u97 97),Z2693,Z3849⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4003,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1120 82),Z2039,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u1 Z420 1),Z4109,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1322 82),Z2232,Z3458⟩,⟨(R Z639 u15 15),Z1525,Z2452,Z3737⟩,⟨Z951,(R u98 Z1839 98),(R (R Z2748 u119 119) u125 125),Z3895⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4024 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1179 u95 95) u119 119),Z2065,Z3194⟩,⟨⟨Z460,(R Z4127 u109 109),Z460,Z460⟩,Z1381,Z2267,Z3543⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3787⟩,⟨(R u82 Z1000 82),(R (R Z1900 u97 97) u109 109),Z2783,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3943,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1052,Z1971,Z2898⟩,⟨⟨Z330,(R Z4048 u60 60),Z330,Z330⟩,Z1227,(R u34 Z2134 34),(R u63 Z3267 63)⟩,⟨⟨(R u79 Z543 79),Z4151,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1447,Z2332,Z3618⟩,⟨(R u18 (R u1 Z840 1) 18),Z1766,(R Z2643 u119 119),Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3983,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),Z2014,Z2965⟩,⟨⟨Z356,Z4085,Z356,Z356⟩,(R Z1285 u121 121),(R Z2193 u59 59),Z3341⟩,⟨(R Z590 u16 16),Z1500,(R Z2378 u109 109),Z3688⟩,⟨Z917,(R u34 Z1802 34),Z2697,Z3868⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4008,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1132,Z2044,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u65 Z434 65),(R Z4114 u109 109),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1331 82),(R Z2249 u60 60),Z3493⟩,⟨Z652,Z1536,(R Z2460 u16 16),Z3745⟩,⟨Z965,Z1852,Z2753,Z3901⟩⟩,⟨⟨⟨Z249,Z4028,Z249,Z249⟩,(R u32 Z1184 32),(R u57 Z2076 57),(R Z3199 u61 61)⟩,⟨⟨Z488,(R Z4132 u109 109),Z488,Z488⟩,(R Z1388 u95 95),Z2273,Z3577⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1719 34),(R u98 (R u82 Z2583 82) 98),Z3797⟩,⟨(R u82 Z1010 82),(R u34 Z1910 34),Z2794,Z3922⟩⟩⟩,⟨⟨⟨⟨Z88,Z3950,Z88,Z88⟩,Z1063,(R Z1984 u55 55),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u79 Z334 79),Z4054,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1234 u96 96),(R u98 Z2152 98),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u79 Z550 79),(R Z4156 u60 60),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1469 u31 31) u61 61),Z2339,Z3633⟩,⟨(R u82 (R u65 Z866 65) 82),Z1779,(R Z2671 u60 60),Z3837⟩⟩,⟨⟨⟨Z139,Z3993,Z139,Z139⟩,(R u18 Z1094 18),Z2018,Z3003⟩,⟨⟨(R u80 Z387 80),(R Z4099 u60 60),(R u80 Z387 80),(R u80 Z387 80)⟩,(R u18 Z1293 18),Z2205,Z3392⟩,⟨Z615,(R u32 Z1504 32),(R u63 Z2388 63),Z3719⟩,⟨Z934,(R u34 Z1814 34),(R (R Z2721 u55 55) u61 61),Z3879⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4014 u60 60),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1154 u31 31) u55 55),Z2051,(R u123 Z3105 123)⟩,⟨⟨(R u65 Z443 65),Z4118,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,Z2255,Z3517⟩,⟨Z671,(R Z1552 u96 96),(R (R Z2482 u111 111) u128 128),Z3760⟩,⟨(R u18 Z971 18),Z1867,Z2762,Z3907⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4033,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1192,Z2086,Z3221⟩,⟨⟨(R Z506 u66 66),Z4136,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u32 Z1400 32),Z2285,Z3589⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1737 98),(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨Z1023,(R u34 Z1918 34),Z2804,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3954,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1070,Z1997,(R u57 Z2920 57)⟩,⟨⟨(R u79 Z341 79),Z4059,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u57 Z1245 57),(R u98 Z2160 98),Z3325⟩,⟨⟨(R u79 Z556 79),Z4161,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1479,Z2354,Z3641⟩,⟨(R u82 Z903 82),(R Z1793 u97 97),Z2680,Z3842⟩⟩,⟨⟨⟨Z172,(R Z3997 u109 109),Z172,Z172⟩,(R u82 Z1109 82),Z2025,(R Z3013 u121 121)⟩,⟨⟨Z402,Z4105,Z402,Z402⟩,(R u18 Z1303 18),Z2224,Z3439⟩,⟨Z627,(R u32 Z1513 32),(R u63 Z2399 63),Z3725⟩,⟨Z940,(R u98 Z1829 98),Z2732,Z3883⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4018,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1161,Z2057,Z3112⟩,⟨⟨(R u65 Z450 65),Z4123,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u31 31) u59 59),Z2261,Z3538⟩,⟨(R Z695 u16 16),(R u32 (R (R Z1629 u16 16) u31 31) 32),(R Z2537 u97 97),Z3765⟩,⟨(R u18 Z983 18),Z1875,Z2778,Z3912⟩⟩,⟨⟨⟨Z304,Z4039,Z304,Z304⟩,(R u32 Z1200 32),(R (R (R Z2116 u97 97) u109 109) u121 121),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z515,Z4141,Z515,Z515⟩,Z1423,Z2298,Z3595⟩,⟨(R u80 Z816 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z2622 123),Z3809⟩,⟨Z1037,(R u98 Z1937 98),Z2872,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3939,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1046,Z1958,(R Z2883 u55 55)⟩,⟨⟨Z319,Z4044,Z319,Z319⟩,Z1215,(R u34 Z2128 34),(R u63 Z3235 63)⟩,⟨⟨Z528,Z4146,Z528,Z528⟩,(R Z1441 u96 96),Z2329,Z3615⟩,⟨(R u18 (R u1 Z833 1) 18),Z1763,(R u123 Z2635 123),Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R (R Z2010 u111 111) u119 119),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R u79 Z346 79),Z4079,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1262,Z2179,Z3335⟩,⟨Z573,(R (R Z1496 u95 95) u125 125),Z2374,Z3683⟩,⟨(R u82 Z912 82),Z1799,Z2694,Z3854⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4005,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1126,Z2040,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u1 Z421 1),Z4110,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1323 82),Z2236,Z3488⟩,⟨(R u79 Z645 79),Z1533,Z2456,Z3738⟩,⟨Z960,(R u98 Z1840 98),(R Z2749 u119 119),Z3896⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4025,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1180 u95 95) u119 119),(R u57 Z2067 57),Z3195⟩,⟨⟨Z471,(R Z4128 u109 109),Z471,Z471⟩,(R u123 Z1382 123),Z2268,Z3572⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3789⟩,⟨(R u82 Z1007 82),(R (R Z1903 u97 97) u109 109),Z2787,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3944,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1053,(R Z1979 u55 55),Z2901⟩,⟨⟨(R u79 Z331 79),Z4049,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1229 u96 96),(R u98 Z2145 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u79 Z544 79),Z4152,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1452,Z2333,Z3619⟩,⟨(R u82 (R u65 Z859 65) 82),Z1770,Z2647,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),Z2015,(R u57 Z2971 57)⟩,⟨⟨(R Z374 u16 16),Z4091,(R Z374 u16 16),(R Z374 u16 16)⟩,(R Z1286 u121 121),(R Z2195 u59 59),Z3359⟩,⟨(R u80 Z597 80),(R u32 Z1501 32),(R Z2379 u109 109),Z3706⟩,⟨Z922,(R u34 Z1810 34),Z2699,Z3873⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4009,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1135,Z2045,(R u123 (R Z3068 u121 121) 123)⟩,⟨⟨(R u65 Z437 65),Z4115,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1332 82),Z2250,Z3495⟩,⟨(R u79 Z656 79),Z1545,(R u80 Z2474 80),Z3756⟩,⟨Z966,Z1854,Z2755,Z3902⟩⟩,⟨⟨⟨Z261,Z4029,Z261,Z261⟩,(R u32 Z1187 32),Z2077,(R Z3200 u61 61)⟩,⟨⟨Z491,Z4133,Z491,Z491⟩,Z1394,Z2275,Z3578⟩,⟨(R u80 (R u79 Z804 79) 80),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3799⟩,⟨(R u82 Z1011 82),(R u34 Z1911 34),Z2795,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3951 u109 109),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1064,Z1985,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u79 Z335 79),(R Z4055 u109 109),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1235,(R u98 Z2154 98),Z3317⟩,⟨⟨(R u79 Z551 79),Z4157,(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1470 u31 31) u61 61),Z2341,Z3635⟩,⟨(R u18 (R Z900 u2 2) 18),Z1789,(R Z2673 u60 60),Z3839⟩⟩,⟨⟨⟨Z146,Z3994,Z146,Z146⟩,(R u82 Z1103 82),Z2019,Z3004⟩,⟨⟨(R u80 Z388 80),Z4101,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u18 Z1297 18),(R u123 Z2216 123),Z3399⟩,⟨Z618,Z1506,(R u63 Z2390 63),Z3721⟩,⟨Z935,(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4015,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1155 u31 31) u55 55),Z2053,(R u123 Z3106 123)⟩,⟨⟨(R u65 Z446 65),Z4119,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1343,Z2256,Z3521⟩,⟨Z680,(R u32 Z1617 32),Z2488,Z3762⟩,⟨(R u18 Z972 18),Z1868,Z2767,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4034,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1196 32),Z2094,Z3222⟩,⟨⟨(R Z509 u66 66),Z4137,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1406 32),Z2287,Z3591⟩,⟨(R u80 (R u79 Z810 79) 80),(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3805⟩,⟨Z1025,(R u34 Z1922 34),Z2805,(R Z3930 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3955,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1071,(R (R Z2005 u111 111) u119 119),(R u57 Z2921 57)⟩,⟨⟨Z342,Z4060,Z342,Z342⟩,Z1247,(R u98 Z2163 98),Z3327⟩,⟨⟨(R u79 Z557 79),(R Z4163 u60 60),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1481,Z2367,Z3642⟩,⟨(R u82 Z906 82),(R Z1794 u97 97),Z2690,Z3845⟩⟩,⟨⟨⟨Z173,(R Z3998 u109 109),Z173,Z173⟩,(R u82 Z1113 82),Z2026,(R Z3015 u121 121)⟩,⟨⟨Z406,Z4106,Z406,Z406⟩,(R u18 Z1306 18),Z2227,Z3445⟩,⟨Z628,(R u32 Z1514 32),Z2435,Z3726⟩,⟨Z948,(R u98 Z1836 98),Z2736,Z3884⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4020,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1167,Z2059,(R Z3123 u128 128)⟩,⟨⟨(R u65 Z452 65),(R Z4124 u109 109),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1364 u31 31) u59 59),Z2262,Z3539⟩,⟨(R Z697 u16 16),(R u32 (R (R Z1630 u16 16) u31 31) 32),(R (R Z2538 u97 97) u121 121),Z3774⟩,⟨(R u18 Z985 18),Z1877,Z2779,Z3913⟩⟩,⟨⟨⟨Z306,(R Z4040 u109 109),Z306,Z306⟩,(R u32 Z1202 32),Z2117,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z516,Z4142,Z516,Z516⟩,Z1424,(R Z2299 u61 61),Z3596⟩,⟨(R u80 Z818 80),Z1746,(R u123 Z2628 123),Z3810⟩,⟨Z1038,(R u98 Z1942 98),Z2875,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3941,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,Z1959,(R Z2884 u55 55)⟩,⟨⟨(R Z322 u15 15),Z4045,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1218,(R u34 Z2131 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z532,(R Z4149 u60 60),Z532,Z532⟩,(R Z1443 u96 96),Z2330,Z3616⟩,⟨(R u18 (R u1 Z836 1) 18),Z1764,Z2636,Z3826⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3981,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1077 18),Z2011,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z349,Z4081,Z349,Z349⟩,Z1267,Z2185,Z3337⟩,⟨Z581,(R (R Z1497 u95 95) u125 125),Z2375,Z3684⟩,⟨(R u82 Z914 82),(R u34 Z1800 34),Z2695,Z3861⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4006,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1129,Z2042,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u1 Z423 1),(R Z4112 u60 60),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1325 82),Z2241,Z3489⟩,⟨(R u79 Z646 79),Z1534,(R Z2458 u16 16),Z3739⟩,⟨Z961,(R u98 Z1841 98),(R (R Z2750 u119 119) u125 125),Z3899⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4026,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1181 u95 95) u119 119),(R u57 Z2070 57),Z3197⟩,⟨⟨Z472,(R Z4129 u109 109),Z472,Z472⟩,(R u123 Z1383 123),Z2269,Z3574⟩,⟨(R u80 (R u79 Z752 79) 80),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3791⟩,⟨(R u82 Z1008 82),Z1905,Z2788,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3945,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,(R Z1982 u55 55),Z2904⟩,⟨⟨Z332,Z4051,Z332,Z332⟩,(R Z1232 u96 96),(R u98 Z2148 98),(R u63 Z3272 63)⟩,⟨⟨(R u79 Z545 79),Z4153,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1455,Z2336,Z3620⟩,⟨(R u82 (R u65 Z862 65) 82),Z1777,Z2653,Z3833⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3985,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1088 18),Z2016,(R u57 Z2972 57)⟩,⟨⟨(R Z375 u16 16),Z4093,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1288,(R Z2196 u59 59),Z3382⟩,⟨(R u80 Z598 80),(R u32 Z1502 32),(R Z2380 u109 109),Z3716⟩,⟨Z924,(R u34 Z1811 34),Z2700,Z3874⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4010,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1151 u31 31) u55 55),Z2046,(R u123 Z3099 123)⟩,⟨⟨(R u65 Z440 65),Z4116,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1334 82),Z2252,Z3496⟩,⟨(R u79 Z658 79),Z1546,(R u80 Z2476 80),Z3758⟩,⟨Z967,Z1860,Z2757,Z3904⟩⟩,⟨⟨⟨Z275,Z4030,Z275,Z275⟩,(R u32 Z1190 32),(R u57 Z2080 57),(R Z3201 u61 61)⟩,⟨⟨Z498,Z4134,Z498,Z498⟩,(R u32 Z1395 32),Z2281,Z3579⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),Z3800⟩,⟨(R u82 Z1012 82),(R u34 Z1916 34),Z2799,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3952,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1065,Z1988,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z336,Z4056,Z336,Z336⟩,(R u57 Z1239 57),(R u98 Z2157 98),Z3318⟩,⟨⟨Z554,Z4158,Z554,Z554⟩,(R (R Z1471 u31 31) u61 61),Z2343,Z3637⟩,⟨(R u82 Z901 82),Z1790,Z2678,Z3840⟩⟩,⟨⟨⟨Z159,Z3995,Z159,Z159⟩,(R u82 Z1107 82),Z2020,Z3007⟩,⟨⟨(R u80 Z393 80),Z4103,(R u80 Z393 80),(R u80 Z393 80)⟩,(R u18 Z1299 18),(R Z2218 u111 111),Z3417⟩,⟨Z625,Z1510,(R u63 Z2394 63),Z3722⟩,⟨Z936,(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4016,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1156,Z2054,(R u123 Z3107 123)⟩,⟨⟨(R u65 Z447 65),Z4120,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1349,Z2257,Z3524⟩,⟨(R Z692 u16 16),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u57 Z2499 57),Z3763⟩,⟨(R u18 Z974 18),Z1872,Z2768,Z3909⟩⟩,⟨⟨⟨Z300,Z4036,Z300,Z300⟩,(R u32 Z1197 32),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3223⟩,⟨⟨(R Z510 u66 66),(R Z4139 u60 60),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1411 32),Z2294,Z3593⟩,⟨(R u80 (R u79 Z812 79) 80),(R u98 Z1740 98),(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨Z1027,(R u98 Z1932 98),Z2859,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3956,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1072,(R Z2007 u119 119),(R u57 Z2922 57)⟩,⟨⟨(R u79 Z343 79),Z4061,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1248 57),Z2166,Z3328⟩,⟨⟨Z562,Z4164,Z562,Z562⟩,Z1490,Z2368,Z3661⟩,⟨(R u82 Z907 82),(R Z1795 u97 97),Z2691,Z3847⟩⟩,⟨⟨⟨Z175,Z3999,Z175,Z175⟩,(R u82 Z1114 82),Z2028,(R Z3016 u121 121)⟩,⟨⟨(R u1 Z415 1),Z4107,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1316 82),Z2228,Z3451⟩,⟨Z637,(R u32 Z1515 32),Z2446,Z3733⟩,⟨Z949,(R u98 Z1837 98),Z2745,Z3885⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4022,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1176 u95 95),Z2063,Z3177⟩,⟨⟨Z455,(R Z4125 u109 109),Z455,Z455⟩,(R (R Z1366 u31 31) u59 59),Z2265,Z3540⟩,⟨(R u80 Z700 80),(R u32 (R (R Z1631 u16 16) u31 31) 32),(R (R Z2539 u97 97) u121 121),Z3784⟩,⟨(R u82 Z997 82),Z1881,Z2781,Z3914⟩⟩,⟨⟨⟨Z307,Z4041,Z307,Z307⟩,Z1211,(R u34 Z2119 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z520,Z4143,Z520,Z520⟩,Z1429,(R Z2300 u61 61),Z3602⟩,⟨(R u80 Z821 80),Z1751,(R u123 Z2629 123),Z3813⟩,⟨Z1039,(R u98 Z1943 98),Z2878,Z3935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
