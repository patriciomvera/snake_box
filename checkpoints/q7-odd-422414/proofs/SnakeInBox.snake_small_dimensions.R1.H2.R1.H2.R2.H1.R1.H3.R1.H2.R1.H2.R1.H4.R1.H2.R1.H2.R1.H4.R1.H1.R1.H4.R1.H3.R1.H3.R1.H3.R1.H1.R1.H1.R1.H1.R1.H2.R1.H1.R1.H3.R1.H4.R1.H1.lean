import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2521673 : Store4 := (node (node (node (node (node (lf 548875) (lf 3557187603) (lf 53332287332377) (lf 3522863)) (node (lf 13892968591) (lf 68723570860085) (lf 53332555735073) (lf 3424615)) (node (lf 84628054252200188107210772) (lf 7181279307) (lf 1126029664987136202) (lf 85772107743256)) (node (lf 127005338427527) (lf 132505178579089) (lf 13872528070710125068344) (lf 113262180548666))) (node (node (lf 13355835527) (lf 34638441930803) (lf 136903762043081) (lf 3326269)) (node (lf 3422773267) (lf 1540272) (lf 1917155) (lf 3457393)) (node (lf 3959644171) (lf 7315628109) (lf 132507057873101) (lf 95667980976156)) (node (lf 58827831894059) (lf 679955) (lf 14020102025498824769596) (lf 16643981379))) (node (node (lf 10403029131) (lf 31339772813337) (lf 1558297154291384394) (lf 3408207)) (node (lf 116558434312338) (lf 47834057990151) (lf 1044962122311188646) (lf 3473785)) (node (lf 121508719730837) (lf 12322848423038629232654) (lf 132506990739632) (lf 13825064995)) (node (lf 7315365933) (lf 16443449557) (lf 3293443) (lf 14362312790))) (node (node (lf 43431850270727) (lf 11584834534455804051482) (lf 68725718556701) (lf 3391835)) (node (lf 118209782161559) (lf 1646665) (lf 16712081641) (lf 3506559)) (node (lf 53328528744465) (lf 62128917192781) (lf 68727597867093) (lf 128654538260526)) (node (lf 1450033) (lf 1108004270019068102) (lf 3490077) (lf 131957099724906)))) (node (node (node (lf 1204363) (lf 3959840787) (lf 66526963769369) (lf 3408183)) (node (lf 44533509529617) (lf 68723570745373) (lf 106390194929471083827036192) (lf 3359083)) (node (lf 119307280507029) (lf 7181262859) (lf 1126029114627145898) (lf 102264782405656)) (node (lf 1515687) (lf 8265082710607389065360) (lf 1121531563521933528) (lf 126456320278586))) (node (node (lf 13745036271623) (lf 11437260579666835947558) (lf 123709622493337) (lf 3178821)) (node (lf 10403111059) (lf 680003) (lf 958565) (lf 3359091)) (node (lf 12550627475) (lf 14832771277) (lf 62129722695761) (lf 113260167282716)) (node (lf 102816082649227) (lf 1744981) (lf 778303) (lf 13825253454))) (node (node (lf 11476885643) (lf 1405154423445291032) (lf 1810525) (lf 3539279)) (node (lf 47830433718291) (lf 98531217785703672605851654) (lf 66528037642343) (lf 3375485)) (node (lf 990895282651873420) (lf 114363102478534) (lf 7852548179) (lf 15704342563)) (node (lf 34637770743847) (lf 1761367) (lf 3449251) (lf 131956428636256))) (node (node (lf 113809185431691) (lf 138001394393267) (lf 1008927826794610844) (lf 3539291)) (node (lf 12282159239) (lf 5973352521) (lf 59930564976683) (lf 95667175669776)) (node (lf 811043) (lf 53331750363153) (lf 16712130791) (lf 102266795671606)) (node (lf 1450159) (lf 1108003719927611542) (lf 3309861) (lf 16107143280)))) (node (node (node (lf 2617368583) (lf 12483715218) (lf 103972048106303450790821912) (lf 3522871)) (node (lf 82209907429036952849055752) (lf 4228341815) (lf 15101296856) (lf 3178861)) (node (lf 972878684850667668) (lf 113263389532298) (lf 62129722712109) (lf 123155503644696)) (node (lf 1908913) (lf 5839167571) (lf 1121530463204868280) (lf 12483264570))) (node (node (lf 1138699) (lf 101717107859607) (lf 9150562459341049888920) (lf 3293509)) (node (lf 14161240211) (lf 1679561) (lf 1612345848116297798) (lf 3506547)) (node (lf 33537319477275) (lf 14832738445) (lf 13577312604388730732592) (lf 126454307012636)) (node (lf 102266259726474) (lf 7852499029) (lf 8658067577) (lf 136353267253326))) (node (node (lf 24740957921293) (lf 1515673) (lf 6510321693) (lf 3424599)) (node (lf 47832446984211) (lf 118210990497927) (lf 13282160193960349040712) (lf 3473789)) (node (lf 10335993998) (lf 113813011087502) (lf 203417436438578) (lf 100067235512366)) (node (lf 11142112669538808283150) (lf 12617996333166656897046) (lf 3383707) (lf 15704342629))) (node (node (lf 13892722831) (lf 102816351084699) (lf 794719) (lf 3440993)) (node (lf 7896026202252887867526) (lf 15638012103) (lf 1630361895557480490) (lf 113259361976336)) (node (lf 56628540203047) (lf 132505178595533) (lf 16577781943) (lf 123157516910646)) (node (lf 16174686383) (lf 48934106603545) (lf 3244331) (lf 16174686383)))) (node (node (node (lf 4765048839) (lf 4094107701) (lf 119311441764505) (lf 3440955)) (node (lf 936845489248239752) (lf 12685090993) (lf 1859683) (lf 3285391)) (node (lf 1946378259) (lf 6241755211) (lf 68727060930605) (lf 131951596797976)) (node (lf 32438747504683) (lf 5704933395) (lf 68727329366077) (lf 827459))) (node (node (lf 2885902347) (lf 1107986675685277846) (lf 6241804315) (lf 3342663)) (node (lf 46731190542357) (lf 1630279) (lf 128108608643271) (lf 3375481)) (node (lf 85837127663781805736280076) (lf 44535523106831) (lf 132507057856689) (lf 10469998620)) (node (lf 4094009387) (lf 14832804051) (lf 8658034785) (lf 126458199326806))) (node (node (lf 112160656171146) (lf 1531963) (lf 8389369885) (lf 3178841)) (node (lf 10268893331) (lf 127008023044231) (lf 16175145191) (lf 3383707)) (node (lf 10335993998) (lf 53331750412361) (lf 8121131093) (lf 117659421818926)) (node (lf 96768768688294) (lf 135804250415303) (lf 3162391) (lf 128658296356966))) (node (node (lf 113811198697611) (lf 1126003273486450842) (lf 778319) (lf 3162467)) (node (lf 48930482233367) (lf 15638143177) (lf 138004481728715) (lf 128652524994576)) (node (lf 15503581351) (lf 123709085573265) (lf 66528306077785) (lf 131953610063926)) (node (lf 1466419) (lf 66526426882121) (lf 3408175) (lf 1466419))))) (node (node (node (node (lf 9518817198302440800262) (lf 32439284424723) (lf 66526426865689) (lf 3162419)) (node (lf 7600842263877932630150) (lf 68723570860077) (lf 106390194929471084095537232) (lf 3457383)) (node (lf 84628054252200188107210760) (lf 7181295691) (lf 1126029664987136170) (lf 10200834072)) (node (lf 127005875298439) (lf 132506252353737) (lf 13872528070709319761976) (lf 117660227125306))) (node (node (lf 11208417415) (lf 31339772796951) (lf 119311441666201) (lf 3309887)) (node (lf 5570256915) (lf 1507504) (lf 827491) (lf 3482023)) (node (lf 10537361555) (lf 14027432139) (lf 15906717900) (lf 100066027552796)) (node (lf 58827026554891) (lf 118211795902611) (lf 14020102025498287898684) (lf 1015875))) (node (node (lf 10403045515) (lf 66524279136309) (lf 1558297154291384346) (lf 3440975)) (node (lf 116558702747794) (lf 56630151012359) (lf 1108013067185733798) (lf 3539321)) (node (lf 846763051944411276) (lf 114912858300615) (lf 132506990543024) (lf 14362001443)) (node (lf 1433647) (lf 14564368533) (lf 3326211) (lf 15033213024))) (node (node (lf 43433863553039) (lf 11584834534455803985946) (lf 123709890928797) (lf 3440987)) (node (lf 12282159251) (lf 5436416071) (lf 1925227) (lf 3539327)) (node (lf 319523) (lf 53331750395921) (lf 68727597867061) (lf 131953073193006)) (node (lf 26941189365777) (lf 972895731106496662) (lf 3522845) (lf 136355146301546)))) (node (node (node (lf 9799024774) (lf 92484965266054652776169490) (lf 66526426767385) (lf 3424567)) (node (lf 82209907356971112272592904) (lf 11658617006051033448476) (lf 106390194929469984315408416) (lf 3391851)) (node (lf 119309428007061) (lf 99740291179273090748661770) (lf 1941613) (lf 10201096216)) (node (lf 1908903) (lf 8855378520966094717072) (lf 1121531563521933496) (lf 128655343566906))) (node (node (lf 40133852274697) (lf 11437260579666835947542) (lf 136904298930377) (lf 3195205)) (node (lf 12013723795) (lf 811075) (lf 1892455) (lf 3391859)) (node (lf 12550627467) (lf 15906513101) (lf 62129722695729) (lf 117658213859356)) (node (lf 129205167055019) (lf 6241820755) (lf 210015311609918) (lf 126457662455886))) (node (node (lf 13624369291) (lf 1515703) (lf 6510321749) (lf 3375445)) (node (lf 30238247673863) (lf 118211393167559) (lf 62129454243913) (lf 3391869)) (node (lf 990895282651824268) (lf 936862535504150670) (lf 7852417075) (lf 16107044899)) (node (lf 11142112670088899674150) (lf 48934106587159) (lf 3482023) (lf 136354475212896))) (node (node (lf 9731956871) (lf 103916399583387) (lf 123160135106716) (lf 3318163)) (node (lf 14429642887) (lf 7047094345) (lf 1630362445917470794) (lf 100065222246416)) (node (lf 1315106070263595042) (lf 62127843385361) (lf 16712130775) (lf 12214362166)) (node (lf 11879702673) (lf 1777753) (lf 3326245) (lf 16644014200)))) (node (node (node (lf 4764852231) (lf 3825639475) (lf 103972048137830297449857048) (lf 3211577)) (node (lf 114908697059469) (lf 4228341807) (lf 15101296848) (lf 3244397)) (node (lf 972878684850667656) (lf 128656552321162) (lf 68726792478797) (lf 10201374744)) (node (lf 1515657) (lf 5839167571) (lf 16846250171) (lf 13825065027))) (node (node (lf 1812062219) (lf 135801968320663) (lf 6376104019) (lf 3342661)) (node (lf 14161436819) (lf 1745097) (lf 1612345848116297766) (lf 3539315)) (node (lf 33537051025421) (lf 1695823) (lf 13577380161132188794928) (lf 128653330300956)) (node (lf 128654538793098) (lf 7852433429) (lf 8658067569) (lf 13825441870))) (node (node (lf 42333143965709) (lf 2039993) (lf 8389369941) (lf 3473751)) (node (lf 47832446984199) (lf 127008023109831) (lf 13282196222757368004680) (lf 3506557)) (node (lf 1261718) (lf 1712209) (lf 203416228479026) (lf 102266258800686)) (node (lf 97318524510351) (lf 12617996333166656798742) (lf 3375377) (lf 16107044965))) (node (node (lf 113811198713999) (lf 138001260044443) (lf 6510338135) (lf 3473761)) (node (lf 1253401) (lf 14564335817) (lf 138004616012003) (lf 117657408552976)) (node (lf 56628003266567) (lf 123709085573321) (lf 16577650871) (lf 12214640694)) (node (lf 1450129) (lf 53332287348809) (lf 3309867) (lf 1450129)))) (node (node (node (lf 9597689991) (lf 7852204085) (lf 123709622509769) (lf 3473723)) (node (lf 1204243) (lf 12617973936) (lf 7181492323) (lf 3375473)) (node (lf 1946378251) (lf 7315497035) (lf 110016382146554406048989228) (lf 136349643374616)) (node (lf 58827026571307) (lf 712787) (lf 68727329235005) (lf 15435874371))) (node (node (lf 5033385995) (lf 1107986675685179542) (lf 6376022091) (lf 3162443)) (node (lf 86321931657363) (lf 47834058006599) (lf 135805190037703) (lf 3408249)) (node (lf 103914386186389) (lf 12322848423588720623686) (lf 132507057660081) (lf 11677319203)) (node (lf 7315234859) (lf 16443416787) (lf 8657969249) (lf 128657222615126))) (node (node (lf 1171471) (lf 33539064487963) (lf 68725987057749) (lf 3211609)) (node (lf 10268893319) (lf 963883583378350214) (lf 136904835915977) (lf 3408255)) (node (lf 18143888220177) (lf 62128917192783) (lf 8121131061) (lf 123156980039726)) (node (lf 96768768688270) (lf 119311441649815) (lf 3277079) (lf 131956831289446))) (node (node (lf 11745222791) (lf 1126003273486385306) (lf 6376054863) (lf 3309923)) (node (lf 31337759301641) (lf 1663051) (lf 138004481728683) (lf 131951059927056)) (node (lf 12282290311) (lf 132505178595473) (lf 66528306077753) (lf 136351656640566)) (node (lf 32439284441139) (lf 48934106505241) (lf 3440943) (lf 32439284441139))))) (node (node (node (node (lf 1138823) (lf 3959873587) (lf 66526963769417) (lf 3309875)) (node (lf 1187857) (lf 68723570860061) (lf 106390194929471084095537184) (lf 3309929)) (node (lf 84122774184073) (lf 5302214667) (lf 1062978719843958954) (lf 95667712540696)) (node (lf 1035927981531652230) (lf 123709085524113) (lf 136905775456473) (lf 123157785346106))) (node (node (lf 13355901063) (lf 31339772698647) (lf 136903762043033) (lf 3350935)) (node (lf 10134659219) (lf 581699) (lf 860261) (lf 3506545)) (node (lf 10537361547) (lf 14832738507) (lf 16108069068) (lf 102265050841116)) (node (lf 90067113590792198824411146) (lf 14228807826) (lf 1056863) (lf 117661569302606))) (node (node (lf 11476787339) (lf 66524279136281) (lf 1558297154291318810) (lf 3457359)) (node (lf 1237015) (lf 56630687883271) (lf 1108012517094375590) (lf 3187075)) (node (lf 990878240020267148) (lf 114912858300559) (lf 132506722107568) (lf 15033172003)) (node (lf 26941189349415) (lf 16443482325) (lf 3350935) (lf 126458870415456))) (node (node (lf 43433863536647) (lf 11584834533905444192282) (lf 123709890863261) (lf 3473755)) (node (lf 14429642899) (lf 5973286983) (lf 59930565173323) (lf 83572547584016)) (node (lf 352291) (lf 62127843418129) (lf 112434676557187076642734132) (lf 136351119769646)) (node (lf 62125695688721) (lf 1108004270019068054) (lf 3178789) (lf 15704490090)))) (node (node (node (lf 1105927) (lf 102816619585683) (lf 103972048137830297584173128) (lf 3473719)) (node (lf 82209907429036952849072140) (lf 12685107357) (lf 123709890961617) (lf 3441003)) (node (lf 828746454143238280) (lf 129206509478091) (lf 68727060930667) (lf 113259898847256)) (node (lf 1515697) (lf 8855446076609772716176) (lf 1121531563521802424) (lf 131953878499386))) (node (node (lf 84122371432583) (lf 11437260579666835849238) (lf 123709622395033) (lf 3227973)) (node (lf 14161207443) (lf 630857) (lf 57731273482311) (lf 3424627)) (node (lf 837755303000948874) (lf 14027432077) (lf 13577380161132188991568) (lf 123155772080156)) (node (lf 129204361715851) (lf 6241853525) (lf 2056439) (lf 128656685744206))) (node (node (lf 13624500363) (lf 12416639129) (lf 6510321741) (lf 3359063)) (node (lf 47830433718279) (lf 113812943986823) (lf 66527500755017) (lf 3416479)) (node (lf 10403111055) (lf 114363102478478) (lf 203417436569682) (lf 16643981347)) (node (lf 11142112670088899674126) (lf 48934106488855) (lf 3514795) (lf 15033401440))) (node (node (lf 113809185431687) (lf 138001394393259) (lf 123160135041180) (lf 3375457)) (node (lf 14429905047) (lf 14027399367) (lf 1630362445917470762) (lf 102264245534736)) (node (lf 1368103) (lf 62128917192721) (lf 16712130743) (lf 113261912113206)) (node (lf 16174686383) (lf 53332287348821) (lf 3309863) (lf 16174686383)))) (node (node (node (lf 2617434119) (lf 4094074931) (lf 123709622509781) (lf 3359035)) (node (lf 792713258540826760) (lf 4228309039) (lf 15101264080) (lf 3309933)) (node (lf 972878684850651272) (lf 1679437) (lf 68726792478765) (lf 126454038577176)) (node (lf 1908921) (lf 47834460741651) (lf 16846241978) (lf 14362001475))) (node (node (lf 2885804043) (lf 828762948696850582) (lf 6376104011) (lf 3162439)) (node (lf 15944596496403) (lf 1745101) (lf 1612345848116068390) (lf 3277173)) (node (lf 51131384569869) (lf 44535523139655) (lf 13577380161131920359472) (lf 131951865233436)) (node (lf 128655344099466) (lf 102762974726248130400632852) (lf 8658067553) (lf 123159664394326))) (node (node (lf 112710479093899) (lf 16711622809) (lf 6241820701) (lf 3490135)) (node (lf 10256632912558071889926) (lf 118211393151111) (lf 136905372803303) (lf 3539325)) (node (lf 1261710) (lf 62127843434573) (lf 2007157) (lf 11677491246)) (node (lf 97318524477583) (lf 12617996332616565440534) (lf 3490065) (lf 16643981413))) (node (node (lf 11745222795) (lf 846779546229620890) (lf 6510338127) (lf 3490145)) (node (lf 48929945346069) (lf 15638077641) (lf 130307900334251) (lf 123154966773776)) (node (lf 56628540137479) (lf 132505178595529) (lf 1117028512710705334) (lf 126456051843126)) (node (lf 1974449) (lf 66526963769431) (lf 3326251) (lf 1974449)))) (node (node (node (lf 10134610055) (lf 7852236853) (lf 136904298930391) (lf 3506491)) (node (lf 1812127763) (lf 12617973936) (lf 106993846205060452603936802) (lf 3408241)) (node (lf 3959660571) (lf 6241787981) (lf 110016824868412175078228012) (lf 10201563160)) (node (lf 58827831877675) (lf 5839151123) (lf 14020102025498824900700) (lf 15704342595))) (node (node (lf 5033517067) (lf 1107986125593821334) (lf 6376022043) (lf 3342667)) (node (lf 117108525670547) (lf 56630151028807) (lf 1108013067185963206) (lf 3424633)) (node (lf 121506572230805) (lf 12322848423588720623630) (lf 132506789224625) (lf 12214255651)) (node (lf 4094042157) (lf 14295916693) (lf 3162371) (lf 131955757547606))) (node (node (lf 43431850270731) (lf 33539064422427) (lf 68725987057741) (lf 3277145)) (node (lf 12282175639) (lf 1035941177416278150) (lf 16712016103) (lf 3441023)) (node (lf 53328528777241) (lf 53331750412305) (lf 8389566549) (lf 11677769774)) (node (lf 96768768655502) (lf 118211661586583) (lf 3375385) (lf 136354877866086))) (node (node (lf 13892706439) (lf 1126002723126591642) (lf 1843297) (lf 3342691)) (node (lf 31337759285257) (lf 5302231115) (lf 129207851638955) (lf 136349106503696)) (node (lf 15503646887) (lf 132506252353741) (lf 13872528070710125199448) (lf 12214829110)) (node (lf 3691421747) (lf 66526426882073) (lf 3457327) (lf 3691421747))))) (node (node (node (node (lf 1204359) (lf 3691405331) (lf 53332287234073) (lf 3359031)) (node (lf 44532435656719) (lf 68723570810909) (lf 106390194929471084095471648) (lf 3342697)) (node (lf 101715094462613) (lf 58829174300683) (lf 1126029664986939562) (lf 100065759117336)) (node (lf 1450151) (lf 132506252353681) (lf 136904835801273) (lf 12483076154))) (node (node (lf 13356032135) (lf 30239992635415) (lf 136904298930389) (lf 3547567)) (node (lf 10403094675) (lf 614467) (lf 893029) (lf 3539313)) (node (lf 12550643867) (lf 15906480331) (lf 1974385) (lf 10469531676)) (node (lf 90068884532266470469812234) (lf 14363025554) (lf 1056831) (lf 123159127523406))) (node (node (lf 13624270987) (lf 66524279119897) (lf 1558297153620230170) (lf 3490127)) (node (lf 30238247673875) (lf 98530627489893313900199942) (lf 1908841) (lf 3219847)) (node (lf 990895282651873428) (lf 114912858267791) (lf 1085497268139327664) (lf 15435874339)) (node (lf 26941189349391) (lf 14832803989) (lf 3416479) (lf 128657893703776))) (node (node (lf 9731956875) (lf 103916399648939) (lf 123160135106764) (lf 3490139)) (node (lf 118209782145171) (lf 7047028807) (lf 59930565173291) (lf 85771570872336)) (node (lf 417827) (lf 62128917192777) (lf 2007252) (lf 11677958190)) (node (lf 62125695672337) (lf 1108004270018969750) (lf 3195173) (lf 136355548954736)))) (node (node (node (lf 1543626759) (lf 12215279762) (lf 103971162662587912732344344) (lf 3506487)) (node (lf 82209907429036952849072136) (lf 12685099164) (lf 123709823844560) (lf 3457387)) (node (lf 972861642219094152) (lf 129206509461643) (lf 62129722712141) (lf 117657945423896)) (node (lf 1450121) (lf 1728595) (lf 1121531562716496056) (lf 136351925076026))) (node (node (lf 10268778631) (lf 11437260579116744491030) (lf 136904298930329) (lf 3260741)) (node (lf 12013756563) (lf 11953940565911115726914) (lf 57731273482279) (lf 3473779)) (node (lf 1286173) (lf 15906611405) (lf 13577380161132188991536) (lf 10469810204)) (node (lf 129205167022219) (lf 7852466261) (lf 2048246) (lf 131955220676686))) (node (node (lf 15944059559947) (lf 16711622839) (lf 8389402717) (lf 3408215)) (node (lf 47832447000599) (lf 127008023060679) (lf 66528037642313) (lf 3441021)) (node (lf 10335993998) (lf 114363102445710) (lf 203417436569650) (lf 1015843)) (node (lf 11142112670088899641358) (lf 12617996333166656897094) (lf 3547567) (lf 15435874405))) (node (node (lf 11745239183) (lf 138001394393243) (lf 121510263619740) (lf 3408225)) (node (lf 118209782145159) (lf 14564270279) (lf 1630362445917274154) (lf 9664225296)) (node (lf 30239724199943) (lf 123709085573325) (lf 16577781975) (lf 117659958689846)) (node (lf 11879702673) (lf 66526426882133) (lf 3162411) (lf 11879702673)))) (node (node (node (lf 4764917767) (lf 7852171315) (lf 136903762043093) (lf 3391803)) (node (lf 936845489248256140) (lf 1432179320012849198) (lf 123709823844560) (lf 3342701)) (node (lf 1269787) (lf 5436448843) (lf 68727060930637) (lf 128653061865496)) (node (lf 1400875) (lf 696403) (lf 68727329366109) (lf 15033172035))) (node (node (lf 5033287691) (lf 1107986675685277862) (lf 6376103963) (lf 3211591)) (node (lf 29139004497941) (lf 14228750536) (lf 1612345298024710182) (lf 3252619)) (node (lf 85837127663781805736280084) (lf 44535523139599) (lf 132507057856721) (lf 136349911810076)) (node (lf 3288703019) (lf 14564368595) (lf 8658034801) (lf 14362124374))) (node (node (lf 112159850864778) (lf 16711622809) (lf 8389369933) (lf 3539287)) (node (lf 10256777027746147745798) (lf 127007486173319) (lf 132506789404873) (lf 3359103)) (node (lf 1228942) (lf 44535523155985) (lf 8389599349) (lf 113261375242286)) (node (lf 792729753094504590) (lf 135804250415315) (lf 3522833) (lf 1015909))) (node (node (lf 13892706443) (lf 1126003273486450858) (lf 778327) (lf 3514795)) (node (lf 31338296188951) (lf 14027399305) (lf 138004616011979) (lf 126453501706256)) (node (lf 10846928735012479320070) (lf 132506252353743) (lf 2039929) (lf 128655075131446)) (node (lf 16174686353) (lf 53332287348761) (lf 3359023) (lf 16174686353)))) (node (node (node (lf 11208351879) (lf 1499191) (lf 123709622509721) (lf 3522875)) (node (lf 3422740499) (lf 1540280) (lf 1884387) (lf 3441009)) (node (lf 3959644179) (lf 7315529805) (lf 110016824881924623227781164) (lf 10469269532)) (node (lf 32438747488267) (lf 5839151123) (lf 14020102025498824900668) (lf 16107044931))) (node (node (lf 9597722763) (lf 1515577) (lf 5570650139) (lf 3359055)) (node (lf 117108525703317) (lf 56630687948871) (lf 1108013067185963174) (lf 3449251)) (node (lf 103914386186381) (lf 12322848423588720590862) (lf 132506990739664) (lf 12482723875)) (node (lf 7315267629) (lf 14832836821) (lf 3187075) (lf 136353804124246))) (node (node (lf 25839664226311) (lf 11584834534455804051498) (lf 68725987057693) (lf 3359067)) (node (lf 14429659287) (lf 1035945575462789254) (lf 136905372803273) (lf 3473791)) (node (lf 53328528777233) (lf 62127843434513) (lf 8389566517) (lf 126455514972206)) (node (lf 96218677297294) (lf 135804116066455) (lf 3522841) (lf 15436054630))) (node (node (lf 113811198697607) (lf 1548349) (lf 53332555800609) (lf 3359079)) (node (lf 48932092846089) (lf 58829174317131) (lf 138004481532075) (lf 9664692240)) (node (lf 127005875364007) (lf 123709085556881) (lf 13872528070710125199416) (lf 12482797626)) (node (lf 3959857203) (lf 66526963769429) (lf 3506479) (lf 3959857203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb637a81e50eb5 0x1fbe1ad84750675 0xd323f8c2f3056d 0x19fa3f9c35105da) (w 0x1afc2fd47f58db2 0x1f1426487ca8fef 0x1fee20487148ff3 0x1f9c3e484090e31)) (q (w 0x1f743fd87c48ffb 0x1ffe08b82788ff7 0x1a7a400c6bf0d79 0x14d4401c6bd0d7e) (w 0xada403c57f100b 0x1b642fb48098846 0x203635f86709017 0x13242be480f8d7a))) (q (q (w 0x174436b85aa9023 0x205636c866c9027 0x19b440bc6d90dad 0x206e24488198b56) (w 0x1bda30ac6d90c29 0x1a0a40ec7db06da 0x208625b881f8b96 0x16ac40bc8170d71)) (q (w 0x209600e834e9047 0x1a6a413c3230fe1 0x20ae36b88298db2 0x1a4a416c5ab0a6a) (w 0xabc28e862d0d6e 0x175633b85d48a3b 0x72a417c1ab03bd 0x2014408483182e2)))) (q (q (q (w 0x72c405869a900b 0x20d622887349067 0x55a41bc6e10b55 0x11dc3da483981b6) (w 0x6840e6483b88e2 0x180e3628602907b 0x20fe17682f307cd 0x1ffa33fc8290cfd)) (q (w 0xedc41347ff84fe 0x210e21684949083 0x19ba422c1f10545 0x1252423c6cb0d9a) (w 0x15bc2d7484986ee 0x213606f81529097 0x1d62427c0df02ad 0x37c3b74851909a))) (q (q (w 0x552429c15301ba 0x37c08748558102 0x2043b64857883e 0x1d400548598ea2) (w 0x1b2242ec75110b7 0x19dc33a485f8ba2 0x1916351864490c3 0x1252431c1f50545)) (q (w 0x19dc32348658706 0x182a2ffc5ff0c8f 0x1b6432f48678b92 0x185a434c66d0cbf) (w 0x197c364486b8d9a 0x21be23b87c090db 0x48c438c1250015 0x21d6147829e90e7))))) (q (q (q (q (w 0x17ac15785c50c65 0x21e6169834890ef 0x202236ec6dd0b55 0x172c2fe44198832) (w 0x2c03b87a69013 0x21f603b800a90f7 0x21fe43d84730f4a 0x21fc23a847b0f69)) (q (w 0x5540a980d901be 0x220640586c890ff 0x220e3d380810eb5 0x1f32442c36f056d) (w 0x1b64303488788e2 0x222e2b982389113 0x19422e6c5cd0c1d 0x1b64326488d8d7e))) (q (q (w 0x1b7a447c6b90c9b 0x16ac2fe88918d46 0x432449c1cf0bfb 0x180244ac24d01ba) (w 0x195c0e786018b9e 0x22664468642912f 0x1dea44dc205045d 0x22763b8876f07ea)) (q (w 0x1d6244fc6cd0d95 0x1dc0aa48a183d2 0x76a452c12b1147 0x229400548a78102) (w 0x1d9a455c76d1153 0x18a415748ad83d2 0x1df414a88ac915f 0x5ac2e285ea915b)))) (q (q (q (w 0x171c35585508b8b 0x22c603a81548bd7 0x4a4459c0d902a5 0x1dc03a8756916b) (w 0x22e6094800a916f 0x6ac0ec48bb8256 0x4ac03a8158917b 0x164c0d58506917f)) (q (w 0x230e04081589183 0x984462c86b0c11 0x211c24548c7845e 0x232e10282609193) (w 0x18fa466c85f0c7d 0x234633688cf8db2 0x1b3433048d3867e 0x110c46bc64f11ab))) (q (q (w 0x1ef426a87b891b3 0x16d42d887ca91b7 0x1fde3fb860a91bb 0x1c6246fc23f0b19) (w 0x30a470c71d0b66 0xada0a0c3c70282 0x238e2498349064a 0x2940a048e586de)) (q (w 0x45408984910283 0x29c09d80c291cf 0x225447381530786 0x239e126829f01ba) (w 0x30a33fc67f0a69 0x23a605383c7027a 0x1b82475c49b0f8d 0xbe42a246e18cee)))))) (q (q (q (q (q (w 0x172c35042f985e6 0x1d641fa87648d43 0x1cb422c87cc91db 0x23c6195852491df) (w 0x23ce15982b50719 0x160247ac18d0541 0x23de2e486bd0aae 0x1ae447cc6d90d11)) (q (w 0x14b4401858291f7 0x23fe16b834e91fb 0x240614281a104c5 0x1ab2481c3c91075) (w 0x241e30c89058d7e 0x15142a0832b0a45 0x131c3fc87c91213 0x1aa42e886b90afe))) (q (q (w 0x1f1424d85a50a9e 0x1f2c3e685570f8e 0x243619183129217 0x1d6a487c34f06a2) (w 0x1fe40b887c903e2 0x1ae4304857f0452 0x1aa435585d10b8e 0x16a42d2854f1216)) (q (w 0x155c3e387c50936 0x1a22485c7cb0f9a 0x1fe4276852f1052 0x6cc0f887c90a1a) (w 0x9e413b81970092 0x16942d681e10532 0x15043e449118f8e 0x1532489c50b0a1a)))) (q (q (q (w 0x1a2435484eb0876 0x244c2cf86c90ba2 0x2444150827f032a 0x1f1c3e2849b0b4a) (w 0x7e43e587cd0aae 0x15bc48582050f0a 0x1ed42b98771047e 0x1b64354443b9206)) (q (w 0x1b660ca89088d13 0x4b2481c5570b41 0x1b34304490b800e 0x1aa2489c6ab1223) (w 0x153c42fc5a110be 0x24562d28205050a 0x54a48bc2d506a1 0x1ae42c149198246))) (q (q (w 0x16842e486ce9237 0x39400546bd8d7a 0x23f248fc0eb123b 0x23f62d2850d0992) (w 0x1674490c89f0d75 0x3ac45d49238afe 0x10ea492c15702aa 0x1fdc114443b88e2)) (q (w 0x6cc13e47f783a2 0x10ec2b5883a924f 0x24a623c87a68877 0x1794495c6c50b79) (w 0x68c496c16b0006 0x15642c0492f8336 0x24ce20485809263 0x1aaa49ac3450a89))))) (q (q (q (q (w 0x11e444149378d9a 0x153c489822a9273 0x15a43df493b8b52 0x24f63e087b90aae) (w 0x1c4249fc1a103a1 0x21fe3e5887f048a 0x1aac2d084330a99 0x17e42e885c70d92)) (q (w 0x9fc0f081cf0bee 0x24e40b8829f0546 0x1dc402d85a90b4a 0x15ac3e585570ae6) (w 0x1f1c2b787c50936 0x17de13f859e8b8f 0x10ec3e685c71075 0x44c1e180c28b8f))) (q (q (w 0x740a946ab821a 0x1f742b787be9273 0x15a42b587b89283 0x11c42e349419282) (w 0x16fc2de80028b8f 0x16fe17682de8b7b 0xd3a4a1c89f0d39 0x155c2a84945804a)) (q (w 0xd442df834c928f 0x185c36685f88b7f 0x25260da81de8c2f 0xa724a5c2050455) (w 0x6843b2494d851e 0x11c4494494f8f1e 0x254613f829e9253 0x25442d0843704c1)))) (q (q (q (w 0x17442e486c90c32 0x8142a786a90d5a 0x83a21bc5a90b4a 0x65c0ac827d01ca) (w 0x10d447784f1024e 0x155c21b87850b5a 0x1f1c24d856b0f96 0x15cc3b8856f0f8a)) (q (w 0x20ec44384710876 0x21fc49d44358b8e 0x15ac0ac80c501d6 0xc4a43fc5730ee2) (w 0xb541a8834f06e2 0x1f2443f88bb0256 0x1a3421a859d0a1a 0x1ab42e885c90d92))) (q (q (w 0x1e142d2854f0d52 0x15ac3e58557086e 0x15bc3e287c70936 0x11c421d85730ee2) (w 0x171c41d88871252 0x4ac16a890e886b 0x134005468d9176 0xf7c07580e506a2)) (q (w 0x7e4346815904fa 0x155c21b8785086a 0x1dc43e587c50936 0x221c49484710f8e) (w 0x15cc2e3843b0b5a 0x10d641d856f0ad6 0x10de2d4820504c9 0x187a21dc17103a1))))))) (q (q (q (q (q (q (w 0x3ac0ab45c78b9e 0x24ca30fc00b0b9f 0x3140ac468d848a 0x1ab60b884b68d53) (w 0x98443fc6150d91 0x24ce03e8156910f 0xc3c1a849538016 0x3ac072891f10f6)) (q (w 0x14221efc33307be 0x16b44aac0490096 0xa1444385a092af 0x2c09188ef0e5a) (w 0x169445d8785040a 0x221e08b87cd0b52 0x11c421a83df02ad 0x221c03e883b1252))) (q (q (w 0x155c1ef815312ae 0x15bc3b887cb093e 0x20ec49485730ad6 0xf7e23887cd086a) (w 0x1f2a21ac50b0b3d 0x1422443c56b0aae 0x14d24acc045008e 0x18fa4adc36d03ca)) (q (w 0x6ac0ed463f9052 0x25760c781129053 0x1c3a4afc8c50451 0x15ac3b74961848a) (w 0x8142a949638ada 0x259e022815492cb 0x15a424f49698092 0x25b62b8849e92d7)))) (q (q (q (w 0x1f404088bb0361 0x25be0a981570092 0x1a3a21dc5a90875 0x61c0ef468f8d46) (w 0x1240ef46a383b6 0x68427749719292 0x1a2e366868a92e7 0x13024bac5c704bd)) (q (w 0x11c43e2497782da 0x25ee072815292f3 0xccc03e847110f5 0x11c43c2497d9252) (w 0x142c29f497f8252 0x18ee362863a9303 0x123a4c1c5570f65 0x1f4005498586ee))) (q (q (w 0x20e603e8838930f 0x168a4c4c1e10a65 0x105415b498b8a1a 0x26361f483e50596) (w 0xf944c7c2ef05b9 0xb2c1f3499187d2 0x143429942cb8836 0x1a0635f86809327)) (q (w 0xada35fc2d306a1 0x20fc1f28995877e 0x2041a649978652 0x210642083e69333) (w 0x72c25984e70a5d 0x14fc0c8854289cf 0x105420d82b69337 0x267e21582b6933b))))) (q (q (q (q (w 0x19824d0c2ef056d 0x267424a46619222 0x268e4ce83e29223 0xada4d2c99d07cd) (w 0x159c2c449a78772 0xf9405881529353 0x26b605781529357 0xff42c049af847a)) (q (w 0x2316462822a9363 0x1a6c2fd868309cd 0x18342e885c90b96 0x132411686070c16) (w 0x5c42d485a5048a 0x17261dc83a489cf 0x172e2c481950b19 0x77a273c1e509cd))) (q (q (w 0x1a3c27745d1835a 0x124c1a2815489df 0x182e1b988848c0f 0x14340e688810b45) (w 0x22162d485a50342 0x14024d9c08106a1 0x62411c49b58b26 0x54c05789b7847a)) (q (w 0x81446249b981c6 0x168a462c5a9086e 0x7cc04b49bb8d92 0x18a24dfc067137b) (w 0x24ae15780031256 0x2e405a802b0052 0x2e60ad81010206 0x4060fd82031259)))) (q (q (q (w 0x13240b8867f0965 0x80e23c87b08207 0x40a33fc28d08dd 0x63414f41038b4a) (w 0xada4e1c2a11383 0x19c0aa49c58706 0x272623c876c938f 0xe924e5c4790e19)) (q (w 0x27361f383b7876e 0x274601089cf87d2 0x274e00380eb02ae 0x275624a83290921) (w 0x275e15882b50862 0x276623c84770f49 0x5544edc0a902ad 0x21de43b816a93bb))) (q (q (w 0x277e24982f30921 0x27863ab847b0eb1 0x1ee24f1c4770f05 0x11dc3ac49e588ee) (w 0x27a623b870e93cf 0x1d6a4f5c4770f79 0xb6a4f6c75708ea 0xad423649ef85de)) (q (w 0xdb4244446b88d6 0x27c633b86a488db 0x16024f9c37f0925 0x155c40bc5ab102e) (w 0x27de40c848493eb 0x11044fcc8d50db5 0x16d422789fb8b56 0x15bc24f49fd88e2)))))) (q (q (q (q (q (w 0x110c330822a93ff 0x1986148839b040a 0x280617e83051255 0x1502501c32f0a45) (w 0x23442414a0583ea 0x13aa503c35b067a 0xe444954a098a1a 0x15a42c5439d873a)) (q (w 0x10b421482b69417 0x267e213899e941b 0x14fa4e2c37d1389 0xcac2824a0f9406) (w 0x28461798827056e 0x1112509c2d307d1 0x10c1a64a15889e 0x21a42424a178096))) (q (q (w 0x19dc35848698886 0x18f250cc6670a9a 0xc18585c30c4a 0x286e03881568c7b) (w 0x14b233ac9f10ce9 0x20a4f8c4cb06ce 0x173432a4a1d92b2 0x121250fc22b0b9b)) (q (w 0x14b2328c651101a 0x494390480d86b6 0xd642444a2182ba 0x28960f982a29447) (w 0x1b862d586e10ca9 0x27da513c6db0b55 0x113c3b34a2988be 0x28b622789f69457)))) (q (q (q (w 0x1b6a517c28d053d 0x1b2e2d586cb0d9a 0x18cc15746cd8b3a 0x1b6e364859e8c67) (w 0x12c42d588910d05 0x2a341c7630992 0x120a448c0ab116e 0x195236bc6d7102a)) (q (w 0x171c37146558cee 0x22de2d58265102b 0x14b2518c87f0b45 0x1d8c26488111006) (w 0x189c30848038ebe 0x16ac11586e30c23 0x28d606782451467 0xf9251bc2850e41))) (q (q (w 0xd2251cc3e1004a 0x98251dc34d0042 0x8fc1514a3d850a 0x29060ca82a2947f) (w 0x29160fa8a438a8a 0x291e51c82dd07c1 0x29261a48a3b05bd 0x2042525c41d0b95)) (q (w 0x20ac2d54a4d9046 0x19e436286289057 0x13242584629855e 0x19c444683d0949f) (w 0x294e29d82a294a3 0x137425f81890b1d 0x18b631682ae94ab 0x295e29689430b39))))) (q (q (q (q (w 0x12f425f802705b5 0x131252dc4c714b3 0x62c2624a5d85ae 0x1622530c4bd14bf) (w 0xc345244a6389aa 0x299e15b860b14cb 0xaba534c353092d 0x6fc28e46318c62)) (q (w 0x29ae20e8a468a3b 0x121a36bc6d70b55 0x1222468c33d11a2 0x19dc33348d391a6) (w 0x205640a85aa8ccf 0x1d7a536ca4d0ec5 0x29b43af46838d06 0x29be148875294db))) (q (q (w 0x27b44f08415148d 0x224600e889093c3 0x140c280804d0621 0x29c640a826093db) (w 0x14d2539c1170885 0x27e42214a7586a6 0xefc24a49f98b56 0x9e253cc49314ef)) (q (w 0xcea53dc127051a 0xafc3f74a7d857e 0x29fe263857c8fdf 0x14fa540c2d307c1) (w 0x10c0ab4a8389aa 0xf3a543c153150b 0x93c2c64a89911e 0x261e03b89869517)))) (q (q (q (w 0x284a531c56914c5 0x16dc4084a138ade 0x134625284d09023 0x69a185c2a70615) (w 0x129426941a782ca 0x1596254856489a7 0x5da105c1670415 0x129c28f417782c6)) (q (w 0x146e253851a8a3f 0xb220d2c1650349 0xa9416342c9854a 0x12760b4849c858f) (w 0x1742346c5b90d19 0x11c450a45d180ea 0x11b62dd846c942b 0x281a52ac56914a9))) (q (q (w 0x118c2484a078b76 0x18f6153863c951b 0x24ba463c291118d 0xa9c500492f82ca) (w 0x28b62388a2c9403 0x21a21cec2a90739 0xac4472486988e2 0x17062e0800291cb)) (q (w 0x5aa001c5c30005 0x179c0b545c38bca 0x5ae2f4816a8bcb 0xaba14bc623052d) (w 0x18bc15745e78c56 0xed632583b4855f 0x16aa2f4c6e30b55 0x19dc2f045ab8dbe)))))))) (q (q (q (q (q (q (q (w 0x175e31385d68bc3 0x178a2efc6270bbd 0x1b1433c45e38c4e 0x189e36286348c47) (w 0x17ba2ecc6c50bb1 0x1b1c2f245ef8d8a 0x179e36385e68bcb 0xaba315c6b70c59)) (q (w 0x19ac2e042af8d32 0x18b633586308b83 0x18822fac6250be9 0x189400146218c4a) (w 0x128c155849c8007 0x18961498900893b 0x28b2317c475140d 0x11dc33046318b6a))) (q (q (w 0xfe41f7862c8c6b 0x198615c83488c97 0x29f2335ca891021 0x235432046778606) (w 0xddc33b87568cf3 0x93c3a8469986a6 0x47451e46b78522 0xa4407687508d8b)) (q (w 0x1b7e22484928d8f 0x1194221811d0e41 0x11e43ab46e38892 0xdf41b78a6d1203) (w 0x28b62668876940f 0x11242328a370b41 0x28f602481b2946f 0x26da53ec1890479)))) (q (q (q (w 0x1ffc2214a89815a 0x289c36488d50b42 0x20ac29947ff9026 0x18162e08604951f) (w 0x2a462c0888f07a1 0x51e1468127028d 0x16c549c11702a9 0x199c19e8445152b)) (q (w 0xc0c2d588370c8a 0xd240238312952f 0x2a043ab4a99869e 0x2a76291853e9537) (w 0x1d8c504868f0b55 0x940ab4a9f8ec2 0x2a8e15c8a609543 0x2a9616082bb1255))) (q (q (w 0x4940aa803f0289 0x111c22b839c954f 0x1740aa8117088a 0x1ba416082bb00b6) (w 0xd4c1c3833b067a 0x17639d875d0926 0x18cc13f84570b45 0x7840f385c50542)) (q (w 0x14b429986e9099e 0x1d74249835306f2 0x296a0f3c73b0eaa 0x2940604a5b8932) (w 0x27ca554c153028a 0x1140d94aab88ca 0x2abe0aa827d155b 0x2ac629989430b3d))))) (q (q (q (q (w 0x205a559c251053d 0x3744eb4ab5848a 0x14343b14ab781da 0x2aee34584ea9573) (w 0xfa2547c50d151d 0x9fc1504abd85b2 0x14d42d08abf83c2 0x199432f86a10d92)) (q (w 0xd1454984449583 0x2b0e28089ed05f6 0x2b0c4f3891f1345 0x14044f6830f0686) (w 0x127c1dc88f11582 0xd4c52b850d0ec2 0xadc3b387630892 0x2b1644f85a09583))) (q (q (w 0x155c3b184c91581 0x190a560c75f0ece 0x9343824ac7920a 0x1d943ac857507fa) (w 0x184161833e9593 0x2b361d08a009597 0x2b3e23c8443088a 0x54c0aa80eb1439)) (q (w 0x2b245658acf022e 0x20042bf8581099a 0x1b3c11f88cf0cbe 0x14ec2ce82a30d92) (w 0x1cec3ae89ed0a16 0xd4c24f87650aae 0x11e43af83870dd2 0x1102266c3770eae)))) (q (q (q (w 0xe6c34c8ac98cf2 0xddc3ab830308f2 0x153c563833c9597 0x2abc0aa81f900b6) (w 0x268c15c833a958f 0x2c33280eb0c8a 0x45c094812b088a 0x1d441488753158e)) (q (w 0xc0c56587590ae6 0x13343b0849b152e 0xee422483a90b5e 0x1d7c1a987670aae) (w 0x2b041bb875708f2 0xada266c2b70eca 0x21b422149a394ee 0x110c46b83d090db))) (q (q (w 0x133626689a294ef 0xc0c2ce88cd0675 0x9fc4e149a38a1a 0x1124563c5a11583) (w 0x2b3e3b287670aae 0x7e43a98ac3155d 0x154408b811d0932 0x197c34484430a9a)) (q (w 0x11244788acf0d92 0x15bc3ac839b0e42 0x1d943b385570b5e 0x2b3e15b84cd08c6) (w 0xf52568c6cb0b41 0x2b4e0a982b9018a 0x153408b849914c2 0x125256ac39b0886)))))) (q (q (q (q (q (w 0x2b3e15b83bf159e 0x279c23c856f1535 0x2a460678a909537 0x2acc11f870507fa) (w 0x7450e4ad7853e 0x12643b0815302aa 0x11042a681170606 0x1b2432f86890886)) (q (w 0x155c56b827f0b42 0x1d643a8839b0eae 0xe1c2d7856f0ae2 0x2a6c3b3844906ee) (w 0x2b5e11f829e943b 0x2a6c5678a1d14f1 0xee41df8765099a 0x2aec32044cd856e))) (q (q (w 0x126c28686770606 0x28763ab89ed0ec2 0x9ac55dc253053d 0x140c1a28155159f) (w 0x4a41074ad98a02 0x2aea56dc27b04ee 0x14342d18add84fe 0xa443a98ad90ec2)) (q (w 0x2aba56cc7510ec6 0x1d4c0a981551122 0x110c5618117023a 0xccc56c8a2711aa) (w 0x1d8c3b388f1143a 0x15ac3ac839b0ada 0x2aba448c72106a6 0x2b0c50e89870156)))) (q (q (q (w 0x1d4c478815302aa 0x204c2218291022e 0xd4c44886c90cbe 0x1d443b187670892) (w 0x15ac3ac839b0ada 0x1d7c24f85cb14f2 0xadc23183c5077e 0x15a42d74891899a)) (q (w 0x224626688911587 0x279c525c56b1495 0x133415b83c51122 0x2b6612985909123) (w 0x2b2c3b089ed0a6e 0x2b7e531875f06ee 0x29e2570c50b0a85 0x16bc2b5875915be))) (q (q (w 0x2244531849f0892 0x133415b83c5077e 0x22462b585ae899b 0x15fc56fc1e1147d) (w 0x1b3c35088010a6a 0x1d4c14285a10da2 0x295c28687610b26 0x1d8c2ab875f0992)) (q (w 0x128455189a295c7 0x1d8c3b285570ec2 0x47443685a09347 0x1a2456a486d850a) (w 0x1674364864d0cbe 0x1d4c2c987610a1a 0x155c2d6839b10da 0x204a551c7630eca))))) (q (q (q (q (w 0xa142d086c90d8e 0x268c2c98ad58ea6 0x1d6454083e50eae 0x11241a98ae31546) (w 0x2a8e3b285570b5a 0x14343b085930ea5 0x2b962d0859d050a 0x15fa551caa30929)) (q (w 0x13243828751048a 0x26343af80df01da 0x2a8c4f38a9b13c2 0x1d8c57286cf1002) (w 0x1c841dc83bf0892 0x155c26685ad08c6 0x2a8e15b87670eca 0x241428586cf0b39))) (q (q (w 0x126c565854d1336 0x21b43a985930ec2 0x1d7c3b285570736 0x2b9e501899a9597) (w 0x2b2c3ac8849148d 0x1c841dc83bf0892 0x1d9c26685ad08c6 0xa5a565caa3056e)) (q (w 0xaec11085130c5a 0xcec2a8857f0b3a 0x191448288010d92 0x110433286630cbe) (w 0x29641818a97098e 0x1d741a983770eae 0x1d641cd886d0eaa 0x167214bc4490aae)))) (q (q (q (w 0x227c220854d09ca 0x1aec32f868909cb 0x125254bc5570d72 0x164c3b084a1052e) (w 0x1d641cd886d0ea6 0x1c841df84490752 0x155c26685ad08c6 0x2a8c15b87670eca)) (q (w 0x1b1c3a942979596 0x2b562ab8ad48d8f 0xa8402d81e10119 0x4c4099827f02aa) (w 0x227c22285a1022e 0x192432085d711aa 0xd4c1c386e90676 0x1d8424a83030892))) (q (q (w 0x1d5c15c8ad50b26 0xa5c54083e107ca 0xee41df84491596 0x13342d684630e42) (w 0xadc3b387650aae 0x13dc1a641319546 0x3944cd8ae7130e 0x2a6c4f0898d06ee)) (q (w 0xefc551813113ce 0x13342d682b70772 0x4ce35b87528263 0x11c00282df069d) (w 0x152c22142978626 0x235427bc5a10d8a 0x204c51386c910d6 0x172a35bc11d050a))))))) (q (q (q (q (q (q (w 0x13341e281310b5a 0x295a098c2b7077e 0x127c26489ed0a16 0x1542266c5570ebe) (w 0x289c3ff893703f2 0x262628589888fff 0x278607480e30015 0x124254dca610ebd)) (q (w 0x29643af4aa38262 0x2ba606783d09597 0x2bae2ab850d1005 0x2a576c4c71595) (w 0x9145484aef803e 0x2bc606281569523 0x193428083d1068a 0x204428686b90ec2))) (q (q (w 0x25b43af8803143a 0x23c454887510ae2 0x1d9c1a987630aae 0x155c3b348038736) (w 0x16bc4018a78943b 0x10a438283eb0eca 0xadc55184150eb2 0x1af635e85809007)) (q (w 0xb04579c2bb1401 0x2bde2aa854c95eb 0x1d8411f8a5313d9 0x191435c86990b02) (w 0xafc1e786530c9a 0x1d442b8896d0ebe 0x1a661bb87571522 0x1a62529c24b0545)))) (q (q (q (w 0xfac2d78a79143a 0x1d641cd84290e0a 0x15f234cc2b7082a 0x2a8a52dc54d14b6) (w 0x1a6640187650d32 0x1a52401c5710b5d 0x146e0e0851b0c5a 0xf3c275868f0ca5)) (q (w 0xe6c18182bf0936 0x2be6023800a8d2b 0x55a575caeb0ec5 0x23ec5044afb80d6) (w 0x23ee2ab849b1022 0xf9451c80a90015 0x2bfe280876095fb 0x2a6e15c82bf1535))) (q (q (w 0x29b455a88030ea1 0x6445204b018aae 0x124420a89e69607 0x4c415b8699160b) (w 0x1d9c22c8ad48d33 0x11644364ad58b26 0x153424c8a9a960f 0x1ae43268689079e)) (q (w 0xe2c512823f0b02 0x2a6e3ab85ad0eca 0xb0415d80c91401 0x197c1e783d100ba) (w 0x160435c88cf0c9a 0x1d7454d8863047e 0xe6c3ab83a90e76 0x10a438281310926))))) (q (q (q (q (w 0xfac15b84150eb2 0x1d942ab86991546 0x2a6e13f85a080bb 0x16c5784b09853e) (w 0x1914446833d07a2 0x1d9a585c6650cc6 0x145c43b405d80ba 0x133c0f38b0d8a32)) (q (w 0x1b242c0857d048e 0x1d543ae869b0d72 0x124c1bb87630e76 0x3140fc89b683cf) (w 0x193434483d10aa2 0x155c548875103ce 0xfac2d687650752 0x1d641cd84290e0a))) (q (q (w 0x17415b8aa3082a 0x14d202ec1310d32 0x8fc2bd82a303c2 0x15f434d86b90b06) (w 0x3140a941e78d72 0xf444dbc1170d33 0x17602e8766961f 0x1740988b05056d)) (q (w 0x4c6415852c80bb 0xadc02e84271545 0x20ae1c783e480bb 0x13de22c811d09ed) (w 0x2a22551c9d500b9 0x28642204a898166 0x2c16126829e9433 0x2c460a981090289)))) (q (q (q (w 0x52c0a480a70181 0x15f424d8aec8297 0x12841818a971432 0x2c1c3a985930ec2) (w 0x155c3ab87590736 0x160411f888a95db 0x1d440968801015e 0x28dc14880430d9e)) (q (w 0x2b543a9815302ae 0x119439085570b26 0x131c5078762946f 0x2004364857d15ca) (w 0x2c4e22486630cbe 0x1ba436185df0171 0x2c12289bf0b02 0x2adc07580e50ea2))) (q (q (w 0x45c08d8153018a 0x1d841818b13088a 0x2bb420f8705146e 0x119419483310e42) (w 0x1cec3aa875d0892 0xfac3ab805d062a 0x1d942ab85af1546 0xcfc15c83e88bbf)) (q (w 0x55c436805b071e 0x164c56a88cf0ea6 0x2b8c57289a30d92 0x155c3ab845915da) (w 0xa8a436c7630eca 0x239c12689a3831e 0x1d4c1488751146f 0x2adc0938b10956f)))))) (q (q (q (q (q (w 0x55c01083e8956f 0x4941d286c70016 0x275c5548123024e 0xdf44368721156e) (w 0x177c2498353065a 0x2a8c1f5805d056a 0x29ca2efc7670b5e 0x36c35881530cce)) (q (w 0x12640d7800b0a9a 0x1b1e2d685010a0e 0x1b4c5078ab90b39 0x11042be8667098e) (w 0x1b1c3b08303152e 0xe6c5838753116a 0x1d942ab875913ae 0xca4192832f0892))) (q (q (w 0x1b4e02e84650e42 0x1d8c3b0830311f5 0x27fc3af899b0a02 0xc9419486d30ade) (w 0x16b43b2805d065e 0xc0c58584408da7 0x1d4c45a86c70ec2 0x2adc3908459160e)) (q (w 0xfac3ac89d70736 0xc8c1a987650aae 0x1b1e249832d0656 0x15bc4ff8aeb15fd) (w 0xc8c195837d0d8e 0x174369849306a6 0x1d9c2d683eb0eca 0x177e55187570bbe)))) (q (q (q (w 0x2c22363c4c70a7d 0x289c4fa889f047e 0xfac369c4490aae 0x1d641cd8a5a90db) (w 0x200448283eb140e 0x1c1247dc05d0dba 0xdf447d841f1602 0x21b42ab83eb0926)) (q (w 0x208c2be486d80ba 0x155c290853f098e 0x21b643687649047 0x24141e882230aa1) (w 0x1b744fa8751111a 0x281e2ab8a6d0ae2 0x11244fdc30313f5 0xdf441184930ec2))) (q (q (w 0x1d9402e839b140e 0x1c1455a8750940f 0x281c3ac841f0ae6 0x281e3b2855707d6) (w 0x11242328aed0e41 0xfac02e88fb0926 0x146443b48fb8aae 0x9fc2d0859f08a6)) (q (w 0x8fc12384cf053e 0x204c4fa81e7113e 0xd4c1be8763144e 0x107c38286d30926) (w 0x155c503886d11f6 0xc5439d87550eba 0xfac3b2875700ba 0x177e55185df0ece))))) (q (q (q (q (w 0xf3c22083350905 0x20dc44688d510c2 0x1b5a19ac6dd144e 0x13442be46d386b6) (w 0x23ee0fb854290db 0xf9219ac39b0669 0x15341c78a0781be 0x2a5e12882a294b7)) (q (w 0x171434b4ab583c2 0x1b5e1f586d68d2f 0x127255bcb0f088d 0x8642a7857f0992) (w 0x18b433d816b042a 0x16742d085190a2e 0x200444f840507fe 0x1b7451386d3120a))) (q (q (w 0x14342ce4ab98aae 0x113c2ab8ab915ab 0x1d943b38a27113e 0x2ae63ae87550e76) (w 0x2b8e15c838f07c1 0xe92575c9ff13d9 0xf9c1f08aed815a 0x2aca580c2cf15ff)) (q (w 0x155c2d08b0984fe 0x2c2e513889f0ece 0x2c3e3b284090e0a 0x15f42ce84c71301) (w 0x1b7440087670aae 0x120c1a98a27113e 0x1d94587883710c2 0x110a55ccab90ec6)))) (q (q (q (w 0x21445038117071e 0x2c462c985ae961f 0x153a589c1f70541 0x28ac55c4b15893a) (w 0x2c5e0fb85449573 0xc7618e83190675 0xcec01b800f0005 0x19ec24e400f867e)) (q (w 0x2c6e0fb82a29633 0x147255ec0ef1579 0x132429685350642 0xc8418c84ea8a3b) (w 0xc862e286868633 0x1a1e2d088470909 0x12fa423c55715a9 0x121258ec4c505e2))) (q (q (w 0x1b1c2584a5194a2 0x2c7e2638b168d8f 0x2c862b782d907cd 0x208a591c20f04f9) (w 0x1d941be8aa307d6 0x208e55c875b00ba 0x2ae43ad83330bbd 0x2c9e4e28492964b)) (q (w 0x2ae43ad89df1649 0x110c12d85a09653 0x241446a889f0aa2 0x112412dc6dd144e) (w 0x155c3ac839b1652 0x2cae3a987650ece 0x2c9a596c50b0a8d 0x27ea597c05d056a))))))))) (q (q (q (q (q (q (q (q (w 0x1d8459784490736 0x1d6455c875b1046 0x1d6c1598b269047 0x11243ff4b2f9572) (w 0x1d642c9839b165e 0x2cac41187650aae 0x112459347ff8ece 0x1ffc3b0839b13f6)) (q (w 0x2ae43ad88230566 0xf3a3ffc7590ece 0x164c13c4823857e 0x110c3b0827f022e) (w 0x277c22488470b42 0x2c941cd855103f2 0x2cac3ac8ab90eb6 0x227c46a86dd120a))) (q (q (w 0x155c3ff8763144e 0x26d23ffc7650ece 0x50408a4b2b8a4a 0x14b20a0c29f0226) (w 0xd561aa8b2f8a2e 0x2cc659384150921 0x123c1c1837d00b9 0xacc1768afe9667)) (q (w 0x177c20d8864966b 0xacc2b78b008bbf 0x1ffc19985de9603 0x2a722efcab90eb6) (w 0x133226bc2b109ae 0x12541a98b350b5a 0x112442387611602 0x2c94158841b1652)))) (q (q (q (w 0x177c3b18a27113e 0x1ffc3b387650666 0x1d7a266cab90eb6 0x95458d45df9586) (w 0x57c0ae86e90e0a 0x140419785248fff 0x2c960758b209573 0x121a594c0eb07cd)) (q (w 0x58437448199032 0x55448f870500ce 0x2cde3ac815310a2 0x3643ac83f70e09) (w 0x74033800b01ca 0x55259cc15302aa 0x84411e4b3b80b6 0x8fc1f5858c847b))) (q (q (w 0x28e448e83e4967b 0x2d060c68540967f 0x105e2108417056d 0x108625e82ef14b1) (w 0x26a252cc2550545 0x15a45318b43878a 0xca43f84b4589aa 0x137c4d447f1877e)) (q (w 0x148429f44df8566 0x136e26d89a8968f 0x153a12bc2570b1d 0x17140d2855f03fe) (w 0x17d639d875d0bea 0x18cc22d855d0b39 0x13b429981b70bea 0x143418382ff13e2))))) (q (q (q (q (w 0x1d743b18a9f06b6 0x1b2434d849b0eaa 0x1a2c36e89051026 0x17b22fac761144e) (w 0x26a20bbc1770b82 0x136a2f6c2b305ea 0x17bc0d244db8ad2 0x24142a645ef8b86)) (q (w 0x1a641ea49f18dba 0x2b0c34cc75f057e 0x19543338443022e 0x113c1cd84cd106e) (w 0x13325a4c75b0ece 0x2d265a487591122 0xb041ad800f07a9 0x2845318a010ec6))) (q (q (w 0x12742a685530aaa 0x18cc1cd873b0956 0x1d7417e862d0cf6 0x131c25a4b4b8eaa) (w 0x24145a58442969b 0x27f432386550cce 0xfcc1f688370dba 0x138c266839b066a)) (q (w 0x2d2e3ad8767089e 0x163c5a084f314a9 0x2bf25a7c5ad09aa 0x45c0928443071e) (w 0x199c3908487166e 0x204c41b86b70cda 0xd6c57ec759089e 0x13345a58b4f0ec6)))) (q (q (q (w 0x1d4c2d6875b0ece 0xf525a5cb490b26 0xe6c15f8443136e 0x2d3e41b86670caa) (w 0x45c59b8b390c61 0x137c523838f0886 0xd6c1ae87630dd2 0x199c266833315fa)) (q (w 0x1d7c5a78759106e 0x1d4c5a58767089e 0x1d6c5a485ad0b26 0x2ce6129858e95fb) (w 0x2cca24bc449092d 0xbec4da87530dc6 0x20dc33384970882 0xdf44d484d5093e))) (q (q (w 0x137c02e82b50a42 0x125e1cd84cd15fa 0x1b8e15982b500b9 0xaec1ea809f001d) (w 0x26d633d867d0c5a 0x54113830502ed 0xf5425a833b013e 0x15444da849d057e)) (q (w 0x29a429685970a9a 0x1d543ae844908a6 0x561aa839b0e76 0x133437184db1545) (w 0x110c08b869915fa 0x199c3408905002a 0x1b7434d86470caa 0x1d8c2638813106e)))))) (q (q (q (q (q (w 0x133427184971352 0xe6c3b38afd0dc6 0x54c2248a72802b 0x199c1ea80c50922) (w 0x1d7c15f88370caa 0x2bf41cd80150ad2 0xbc45514015899a 0x15ac3718aff1352)) (q (w 0x2bf426680150eb2 0x14342a48a56802b 0xc0c3b18a9f06b6 0x5de3b0844f13f6) (w 0xaf401c85131255 0x12c427884eb0586 0x5dc26a875f0936 0x199c340868b142a))) (q (q (w 0x1b7451383970742 0x1d543ae89fb106e 0x1d8418184cd0e76 0x1d8a0bbc4c7089e) (w 0x1674285850d1682 0x15ac2c4858f0aaa 0x204c1cd86c90eb2 0x113c3b084cd13f6)) (q (w 0x543ad876702ee 0x125e2248a6886ab 0x125c4fd85490b39 0x2a7c34d86c90a5a) (w 0x14341aa83031026 0x135400a87610ec6 0x13342b489a9098e 0x125e3b383550dc6)))) (q (q (q (w 0xafc3ac856b15fd 0x13ac28586c70572 0x2a7c340868b138a 0x1d7c24d86dd144e) (w 0x1d841818767092e 0xd5437184cd002a 0xd561cb8acc802b 0x154c2ae80a11401)) (q (w 0x2c5a24bc3550a9a 0x18c40b086e90702 0x135420b84250e0a 0x1b4c19a87630eb2) (w 0x113c00a83eb099a 0x136e08b81528703 0x28021c0c3810ecd 0x1d6a2a4c2bb01a2))) (q (q (w 0x148447d43818702 0xd4c1ae84170dd2 0xcd424187630eb2 0xfac266844f0da6) (w 0x204c336875b002a 0xe6c41143358ece 0xcd40bb87668d33 0x7dc2a341778eb6)) (q (w 0x120c0b083530dd2 0x1d6c22785f50c62 0x109438288130cda 0x20dc32a86990eb2) (w 0x5dc00a84cd07d6 0x1a2c24d84eb0a16 0xc0c1c0875f144e 0x5de3b383350ec2))))) (q (q (q (q (w 0x154424e855d0c51 0x1d4411c81f90aa6 0xf3c06280cf0576 0x1954482869907a2) (w 0x161c2c288370dba 0xc541f587550eba 0xe6c2178705133e 0x13340bb841d0eb2)) (q (w 0xaec24b4335802a 0xf3c2208443019a 0x1954333890507a2 0xe061cd88370dba) (w 0x111a24bc9c5168d 0x33415d8a0109b6 0xf441e780c50192 0xe0432a866708a6))) (q (q (w 0x15a42108499106e 0xfac199873b0eba 0x1d641cd842f0e0a 0x542668177083a) (w 0x1a6219ac4e3066a 0x241436e43818dc2 0x1d7c19a87668b0b 0x5dc20e87590702)) (q (w 0xcd6266801507d6 0x20dc32a8667156d 0xe6c19a87610606 0xfac0bb841d0eb2) (w 0x260200ac4cd002a 0x1b24241859d06a6 0x19820bbc44f0cda 0xa1427b433585f6)))) (q (q (q (w 0x13de0388154899b 0xcd42204587822e 0xcd6326865f079e 0x199c1e889b70885) (w 0xb4c25e45f58caa 0x1c448f81568c53 0x58459b86e91442 0xd241778a488d8f)) (q (w 0x1b1e1e486c69047 0x1d5c212870513ee 0x23ee1f5875b002a 0x17d61cd85f5106d) (w 0xfac47d89818eb2 0x18e415682c891f7 0xec04e80030c7a 0xf3c2208443002e))) (q (q (w 0x19b4326865f07a2 0xe3c59f42ad8906 0x1d7c24d84b08c7b 0xd2443c89a98572) (w 0x2a044d483e0936b 0xbec4fe89a9871e 0x39448c4a21936a 0x1d5c1a6898714d3)) (q (w 0x18f44fe4a73802a 0x1c8453982fb061e 0x164c3a9863d8d6e 0x16bc35bc0150eae) (w 0x543ab8a210ec2 0x288636e8681098e 0x209616a882507cd 0x1d82510ca210ecd))))))) (q (q (q (q (q (q (w 0x1d8c2d7850d0d6e 0x1b242ce850b0a7e 0x28842c485551026 0x26a422046b78ece) (w 0x2c3a4d4c9b505f6 0x1c1441b86670792 0x204c33684870d8e 0x1d6c47d86b706a6)) (q (w 0x2a35bc0150eae 0xc2a034c06d00d2 0xd22036c8af0c76 0x16324dac11715a6) (w 0x1d9c2ce855504aa 0x1d74271806d0636 0x12c2510c03b0eaa 0x16242de84c7058a))) (q (q (w 0x15342a985550142 0x85c2b24a738936 0x1d7a2b2c54d0aa6 0xc044578a7314aa) (w 0x1d7451087610942 0xfcc00a873b0eaa 0x1a0440986c907da 0xfdc38286dd120a)) (q (w 0x1104221803b0bea 0x1d641cd88370cce 0x1ade47d875b0d6e 0xa510c3f715d1) (w 0x154c3a88031040e 0xe3c070891f0c72 0x641f083e7058e 0x12c425982b905ca)))) (q (q (q (w 0x3863ac873b0eaa 0x18e61b6815f090d 0x21e44128af9069d 0x26d42214a7385a6) (w 0x223446a844105f6 0x543ab86dd144e 0x15542c849b58736 0x15ac4da8758953f)) (q (w 0x14044c482a2936b 0x110438282fb04aa 0x17d446a86a107ee 0xe6c3b18a270b56) (w 0x9fc2d187669313 0xbec2808ab30a16 0x227c51084410e0a 0x19b4337864d0cbe))) (q (q (w 0x268c08a4aa3890e 0x1c8438280bf04aa 0x16b455187ff02c2 0x1d642b6875112d6) (w 0xdd415b86e90ad6 0xd4c4c4837b06e2 0x16b400a8757136a 0x15ac3ac839b12d6)) (q (w 0xb1406983d4817f 0xc0418488af0b7a 0xfb42a98441040e 0x223448288d507e6) (w 0x126c36e8a270bea 0x1d741cd80bf0ec2 0x15a43af873b0eaa 0x15ac3ac856d0ea2))))) (q (q (q (q (w 0xc0633a8532817f 0x1d6c47d80bf0d6d 0xfa400e891c817f 0x19b432f8441071e) (w 0x106438286c7090a 0xd3c17d830d061e 0x543ab82d310f2 0x5c164437187d6)) (q (w 0x2602164c3d1079e 0xdc63ad83eb06e2 0xb4c53980ad07cd 0x23b42fa43759502) (w 0xdc41ba84198eb2 0x543ab80bf0eb6 0xdd61a986d686e3 0xd4417d8a1d1431))) (q (q (w 0x23cc1d1849900d2 0xb4c1c78aff14c2 0xab2034c7651502 0x1a43ac88ed0736) (w 0x12ac1b8835306ea 0x543ab873b0eaa 0x1a627180bf0eb6 0xab61f58a1d14d9)) (q (w 0x164c3a9863d0ecd 0xdc62d780150eae 0x1d9c2ab8a9b0541 0xdc41a9853503c2) (w 0x16ac3508a27113e 0x1d7c26482ad0832 0x1d943ad876300d2 0x29fc0bb4069817e)))) (q (q (q (w 0x5de36e88131002 0x1d941f587670aae 0xe3c5038704855b 0x1d4c0bb825b0812) (w 0xab43b385570b26 0x1a420c85af0eca 0x18a2034c0bf0eb6 0x12840bbc2d314be)) (q (w 0x106400a875700d2 0x121212dc0bf0eb6 0x18dc16342ad901e 0x156425985e70032) (w 0x29b4264836706c2 0x1d543ae87630d06 0x1b74340875f002a 0x247c1c783e886e3))) (q (q (w 0xd3c17d80470882 0x7d42a243758692 0xdd415c84b1098e 0x1d5c24183710ebe) (w 0x204c336849b002a 0x1b7434088370cce 0xdc61e487650ebe 0x26a41bac57914b5)) (q (w 0xdc41f584090e0a 0x199c24d80150eae 0x1b744828681106e 0x3821b8c7650ebe) (w 0xfac204870506ea 0xf241b883530906 0x204c336849b002a 0x1d7c36e89050d02)))))) (q (q (q (q (q (w 0x3863b084190eca 0x3821b8c5e70c6d 0x2fc3ad806904b6 0x8fc51286e880d3) (w 0x1ae4241858306da 0x1d8c26488130cda 0xd4c52240e18ebe 0x384409866d0906)) (q (w 0xacc23440e18ade 0x2fc070876484b7 0x2892034c0690eb6 0x2c2c3b240e184a2) (w 0x1d9403484090e0a 0xcd2034c75b017e 0x1a420c43358736 0xd32034c75b017e))) (q (q (w 0xae425840bf85f6 0x1066192899486eb 0xd32234c4c70985 0xc9c29f4579861e) (w 0x18a618683488beb 0x55231bc2b114c9 0x1a0e1a8863d8096 0x28122fac5f51539)) (q (w 0xc944d346b789b2 0x1b5e1fa84888d8f 0x1a2175c2eb0961 0xd3a034c75b1456) (w 0x2b454047ff80e2 0x203e169856f07ce 0x23ce05880a91425 0x15f247dc56f02ed)))) (q (q (q (w 0x195435849818d72 0x2656038834c9313 0x26a62b484dd04ad 0xdb423686750a69) (w 0xb36166834e936b 0xf3a50cc39b07a1 0x155c5364a1d8736 0x1b8c3058492948b)) (q (w 0x296e00a875700d2 0x2a4252fc0e302a5 0x1d44532c5570736 0x1d9c4c3812314be) (w 0x2834382876507d6 0xd3c4cf899d0eb2 0x119402e849505de 0x1a4371860b14b6))) (q (q (w 0x287252dc0150eae 0x266c5224a6d8dc2 0x182c20e82d30eca 0x543ab80690dc6) (w 0x29b43ac4a4587d6 0x239419782b9148a 0x125424983eb08de 0x1d5c03486e30c16)) (q (w 0x5652d8767002a 0x2ce2034c2ef1531 0xf1415b42ef89c2 0x296e2da8766948b) (w 0x13843b24a6d8eb6 0x542d987630b62 0x128434a8aca94e7 0x109c24b87590ec2))))) (q (q (q (q (w 0xfac215899f083a 0x14fc28582530b1e 0x29b43ab85ad14e6 0x16c43b285b30ec6) (w 0x1a543b04a7f802a 0x267c20e85210eb2 0x1d942d9876307d6 0x1d942ef850b0b62)) (q (w 0x29cc29f84950b62 0x1d8c536875714fe 0x177e00a87670b66 0x14f434ac2530545) (w 0x1d8c2ef85b10eca 0x14f600a87670b66 0x14f424883c515b1 0x1d942ef89c5084e))) (q (q (w 0x1d9c2d985b10ec6 0xa8a29ec01514da 0x2b2433b45df8322 0x171c1314a6d8606) (w 0xadc197853e94e7 0x18d606786348a7f 0x208a52dca5b0029 0x124c192832f1506)) (q (w 0x16c43b2899f083a 0x542d9876306ee 0x125452d875b0a7a 0x14f42d9876306ee) (w 0x296c3ad80150ece 0x14f610288c6802b 0x159a52dc36f133d 0x2a0e2c68a7f878a)))) (q (q (q (w 0x2b9254dc1e10539 0x169c5058ac30aaa 0x2ace1e085669547 0xc042364ab78b16) (w 0x38c108430186da 0x15b4564c2370476 0x2b2e3a982910ea2 0x2c32566c15f0e41)) (q (w 0x157c2ae875f0996 0x227c29a85a11546 0xc04339866f0d42 0x1c8422f815f090a) (w 0x2b2c374828d06da 0xa8c0f0818703e6 0x169c39d87550eba 0x9fc1f587670ec6))) (q (q (w 0x57c3434aa3802a 0x169c558468788be 0x1d6c551829e9563 0x1d42551c2531606) (w 0x1d4c14881871592 0x7cc3744ad3851a 0x1a1e390868715b3 0x542d3855715a6)) (q (w 0x2b4e15183eb04fe 0xdb43af84c91009 0x7cc3a886e90ae2 0x169c14687530522) (w 0x169c2ab868703c2 0xa8c569827f002a 0x1d943ad829f07d6 0xe64110820a8d0f)))))))) (q (q (q (q (q (q (q (w 0x180c24e854d0a9e 0x2c342e285c30cfa 0x180e34387628443 0x1d4c148824b0ea1) (w 0x155c35e4687851a 0x1c8422f86bd8b4e 0x5447a827f0d0e 0x19c2402c23f07d6)) (q (w 0x201430148f791ee 0x1d6c3b38aa30eca 0x158c2b08b0c8c07 0xa142678220900b) (w 0x15f44088289050e 0x1684423859d0b02 0x19b434485a70aae 0x19c4400866f113e))) (q (q (w 0x542d388f68443 0x2a8e0c8859091ef 0x133c29a4ad38546 0x1d9440285a706ce) (w 0x16842d1855515a6 0x19cc33786a1113e 0x169c39d87550eba 0x2b4e13f82a303c2)) (q (w 0x2b62572c015053e 0x169c572848306da 0x2b4a572c0150546 0x2b32569c29f089e) (w 0xdb45658487051a 0x169c0c381f30dd2 0x2b2e00a829f0546 0x102438280df12b9)))) (q (q (q (w 0x2b4c565876511da 0x54151844f15ca 0x4742214acb8ec6 0x2b4e14385a0959b) (w 0x1d9c3ad86031595 0x2b962b6858e9597 0x12140ae82510e09 0x1c84129876511ee)) (q (w 0x542d388f50d0e 0x30a343c44f047e 0x6c1f1810f077a 0x49c095800b0042) (w 0x214445a8157077b 0x1d44148875301be 0x10241fa8705049a 0x1a1c129876511da))) (q (q (w 0x1d6c3b38acb002a 0x6b428346038c06 0x10c091800a8d0f 0x23b606f870690a3) (w 0x23b247bc1ab04f9 0x11f43bd889d0812 0x2b2e2678b0c91db 0x1dba574c1af04f9)) (q (w 0x364072870707ee 0x2bf62ab877a95f3 0x2c2e2328463056d 0x762587c5570a99) (w 0x11444344b3383e2 0x28741cd88d890d3 0x109c24b899e91b3 0x2cfe0938154966f))))) (q (q (q (q (w 0x142428183270621 0x124a5a3c5ad1683 0xc944d04b4986f2 0x1dea4d0c34d069e) (w 0x2d2e20483f712c6 0x9da5a7c17903b1 0x266a5a8c27b015e 0x1c43b64b53865e)) (q (w 0x2d561b6835b0dd6 0x28625abc0570289 0x4743124b598c9a 0x1de41af86ea96b7) (w 0x2a450b800a96bb 0x2d8613f826296bf 0xa14312887f1315 0x2d8e34084b28c4b))) (q (q (w 0x23261b688c91315 0x153a5a1cb430b11 0x244c1164b65840a 0x163c2aa823f0a9a) (w 0x7400549138b12 0x91449d4b678156 0x18040e64b698aae 0x2db6040892896d7)) (q (w 0x2a21bc197086d 0x25fc095883b01d6 0x2dbe3c2815702aa 0x20ea5b8c0ab0015) (w 0x6d43514b7381d6 0xd3a5bac6a30092 0xd3a486c9b3121a 0x2db40ab48419082)))) (q (q (q (w 0x2dde28a859e9367 0x5545bcc0490d45 0x3945bec00b16f7 0x2db441d89b316e6) (w 0x2db60d48b229367 0x25f2341c0770d05 0x247c0ab815311e6 0x20ec49482d30d06)) (q (w 0x2dfe102822896e7 0x2bc5c0ca7d1115 0x3b40ab815312fa 0xa825c1c83b07be) (w 0x2d841504b85851e 0x71e2d481e1038e 0x2d86478853b1709 0x185c1314b878a0a))) (q (q (w 0xa7c13f853c9713 0x55408b847116de 0x285c24f8b868a7b 0x10ea5c3c04b0092) (w 0x1f1c0d081cb038e 0x1824404886b170e 0x14f411f822d0c1a 0x2dbc09281170256)) (q (w 0x39443d800b02aa 0xccc41d85a901d6 0x1d6c0b884ab1252 0x1f220e3c9b308e2) (w 0x7843f684c70a8a 0x202440f81cf096a 0x10ee4d9875b0b52 0xd1c21d860d1135)))))) (q (q (q (q (q (w 0x25fc05883e90572 0x54c02d897d00e2 0xf7c2d481c702ae 0x1d6c0b8883b1252) (w 0x232a0e3c9b308e2 0x8fc5bf453d8b52 0x186c29e827f053e 0xae41a3843b0c1a)) (q (w 0x45c4bf80b107d2 0x54c02d897d00e2 0x5c40e380c502ae 0x20ec49483df0b52) (w 0x1dc44d984710eb6 0x11c45b989791706 0xf7e3fc87c8838f 0x97a21dc95f04c1))) (q (q (w 0x142229ec1cd0c2e 0xb3c15b46178362 0x11641428a30859f 0x24b241dc5a516b6) (w 0x19d4245489b82e6 0x794376448b9326 0x24a610285508ceb 0x14d24afc50b0a0d)) (q (w 0x127c28249799286 0xa941b882c692fb 0x40e0f28102858f 0x284a1b8c6010395) (w 0x210616986bf1082 0x25fe15584a31259 0x263a4d9c063039d 0x263e1f483e50042)))) (q (q (q (w 0x284e00f80210989 0x14f2518c5570afd 0x159c2c5453d8b52 0x1400480f096df) (w 0x2fe1a980be96e7 0x8ec11b80e916e1 0x2486490859e9707 0x97a5c3c1710f89)) (q (w 0x7ee14881fb0502 0x12545c5c4630c15 0x36c0054b8d8922 0x11942494b8f81b2) (w 0x2e462148a0d0c16 0x162a5c9c05b02ad 0x2e562b382a30322 0x124a47fc07d11fd))) (q (q (w 0x26b411c4b978832 0x8c0ab423981c6 0x125453c89a0935b 0x1c41bc8b491733) (w 0xa8a5cdc1c71693 0x6545074b9d830e 0x2e8652d8492973f 0xb7a5d1c1c70922)) (q (w 0x1dc31e4ba585e2 0x2ea60928154974f 0x13e02780511259 0x14608c80b5026d) (w 0x14225d5c49b0a9d 0xcfa5d6c503064e 0x2e1c3b84baf857e 0x2ec60938152970f))))) (q (q (q (q (w 0x20325d9c35b0679 0x1494281480d8b76 0x25d42f44bad975a 0x17ce2e085f292eb) (w 0x1ec0ab4bb5834a 0x29ba5dcc0db176f 0x150c3bc4a6f852a 0xcf25ddc35306be)) (q (w 0x2ef62d484450cf2 0x76c0ec804315dd 0x2efe107827495df 0x2bba5e0c1a90015) (w 0xcf2577c27b16a2 0xd7c18189930c7e 0x169c490857e8c7f 0x16a42d3863e9243))) (q (q (w 0x143426489208c7f 0x2d4600f81569243 0x16025e1c07b0015 0xc0c46842ad855a) (w 0x23462d485a706ba 0xb6a5e2c0dd02a5 0x6240ec4b1d963a 0x23425e4c18d178f)) (q (w 0x1ce43d987e508a2 0xb7415983a49797 0x6240eb4bcd87ce 0xdb43d74bcf831a) (w 0x114439c4bd186ba 0x22ec3c24bd3889e 0x2f5e095800a97ab 0x1c124c7cabd131d)))) (q (q (q (w 0x29f255ec72102ba 0x3b42b9800b015e 0x2f662d3886894fb 0x2f621dbc3b71799) (w 0x10243804bcd8812 0x2a1453e4bdb8e6e 0x2f343824a7d81da 0x1512542c7650e42)) (q (w 0xd744694bcd938a 0x842469c5a90b4e 0x29f40a940b38166 0x1c11e4a7d81da) (w 0x2d44076857314fa 0x216a11eca7d01da 0x128425f485b80f6 0x1dc446886ea94fb))) (q (q (w 0x1c925a8c7770eda 0x2f3a5eec78508a2 0x394075800b0092 0xa4c3a8815702aa) (w 0x2e125e7c291047a 0x3940a9885103d2 0x1d445e7807b10ba 0x2146148823d0526)) (q (w 0xcea42ec18903b9 0x25c40aa4bcf8606 0x2f86181833c97bf 0x3940758b790015) (w 0x216a5bcc15702aa 0xa840ee828f14d2 0x1da453781e90312 0x249411ec23d10a2))))))) (q (q (q (q (q (w 0x2496094897a90a3 0x8f4492885b10a1 0x25ee03d815890a3 0x29be4678a010679) (w 0x1df43b8845f16a1 0x164c5a04b518e46 0xe8e1d182b69683 0x1d6c2048a2b0d79)) (q (w 0x8fc3b287050ece 0x2a515c27f04a2 0x263a5f1c06700d6 0x2c03e8021139a) (w 0xa543b8498f8256 0x155c37f49cd8eb6 0x554022827a97cb 0x2af45424be78256))) (q (q (w 0x2d2c0ad8bd8950b 0xa5437587070e46 0x172424889cd150a 0x15cc08b838f07ae) (w 0x1af622c86bc87af 0x2a16391877b0efa 0x1c843b386bd0ec9 0x2a1654282950d7b)) (q (w 0x15cc1eb83e307d6 0x49c47a827f139e 0x55c0a9806b0042 0x2144128823f01d6) (w 0xf5e11e892504a6 0x11ba55ec5ad1645 0x1b8c5ecc49113aa 0x5540228b2297d3)))) (q (q (q (w 0x2c095815301da 0x2fae11e892507ae 0x1de42488a031409 0x23b42ab8921139a) (w 0x1dec3be87770eea 0x2fa4515492187d6 0x2a141f58921052a 0xa340ca8189097e)) (q (w 0x94c11f85a704fe 0x12840aa8045157a 0x54c0768beb0b26 0x24941eb800b0256) (w 0x1145df8851047a 0x4ac0a9815501da 0x8f449283d70016 0x16a42d38a6487af))) (q (q (w 0x16a453b485187fa 0x1de414a87629243 0x1dbc14a87589457 0x11641cd892094cb) (w 0x11641f5892094ef 0x45c093872117b2 0x2af62d386e30ece 0x2d9e0aa8b6704f1)) (q (w 0x24841fb8abd1399 0x1c843b38459022e 0x194450c4921824e 0x2af624d87748ca3) (w 0xa3413f823f1509 0x23d4129877b07fa 0xf5c53282510e0e 0x24861cd8920950b))))) (q (q (q (q (w 0xa343b283fd0d79 0x8fc47a827f04a6 0xa5438283d714ca 0x294235ec251150a) (w 0x2d9a47ac5a90b4e 0xcac31b4a5197ce 0x2a1624f8b2b0a02 0x240c1fe8b590d91)) (q (w 0x11645428ac30ef6 0x169c391870703ea 0x2a16456827f0b52 0x124c41184bb1571) (w 0x1b8c3058bd90692 0x2a1414a81f50c06 0x29942d485a71622 0xa8c06c80c5124a))) (q (q (w 0x29ec0f980830d7a 0x2abc151800b16e2 0x12ee5b886bd14a2 0x1534162855f125d) (w 0x23e434483d509da 0xe6c24d86c90c9a 0x1dd422c850d1316 0x1dac3b987230eee)) (q (w 0x29ee2d485a70ea2 0x21443718b6f0ec9 0x29ec14a87050c06 0x7d40c88a2b097e) (w 0x61c13f828d115a 0x164c151829f0942 0x31406c84bb0b5a 0x26c35e85a90b4e)))) (q (q (q (w 0x54c005892514ca 0x2be41cd88f48977 0x1164062892514ca 0x29ee06c870702b6) (w 0x125419283bf08dd 0x29ec37546078c0e 0x273430182950e46 0x7cc04183450c0e)) (q (w 0x12ec2d488ad03ea 0xa8c146800b02aa 0x54c35e829f0d7a 0x54c00e81548977) (w 0x29ee2c98b228c0f 0x1bac3b6863f0eee 0x11402d8a2b0012 0x7d40f9815500ee))) (q (q (w 0x1af415181e1115a 0x1d82542c6070976 0x1ba43ab863f14f6 0x11403b8a85052a) (w 0x7cc515815500b6 0xa8c0f088ad03ea 0x181c25d80090d7a 0x1dcc39e83548977)) (q (w 0x257c29946078eda 0x181c22186650d42 0x18fc3bb85a90b4e 0x2ef417d82a303c2) (w 0x1db451586eb06be 0x303c15700b6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(7,67963555842068352477073370509482319890),(10,95663820357678),(39,2028404384167642876792489273040902),(40,85837127663781805736271891),(46,8301953677456122576942),(52,8634053621978312048841),(54,2150183031385254387290908018622474),(89,14161494195),(92,3122240455364105195389349438561857214248787978),(95,113808983597131),(112,1253521),(128,2028404386284037923462672724082694),(129,2454451367624186462040841685164049),(152,38689795678274732618809406),(153,9187316319954550644782),(160,995414277253963912),(163,120958829699220),(165,8117522258917835604108),(181,1819509228529090594),(187,1108012517094514895),(210,10994520702001000833034),(211,10994736881380184383498),(227,1835103),(243,124524082331787358938792016),(253,11585118260682304167978),(257,136353267253343),(261,11289668611578937106450),(272,480499473734250616438069772547065448251421),(284,135252279746707),(286,118209983750207),(299,1121531562716496025),(301,1008927826257715356),(331,579425459516329135913662243016),(342,2596448045819348736855267885908000),(343,14794739153262386675778),(355,247614002861602096447494873094),(356,6937391252185562137352696987500616),(357,9076811512392650924182),(358,936862535436583047),(359,1040449725651321031),(373,13208332681419164295238),(375,136905708413144),(380,132505715417264),(384,2596428236360868531539409442701329),(389,12175328513094859710474),(396,1630361895557636173),(398,12322848430735546228806),(400,1625854444552159266),(410,124829265653041931548819543),(426,30226208005707572233650182),(440,15975159617400802197542),(442,1612398074985767010),(448,38689426680334067081797694),(462,247614305056154502556540813318),(465,968389932053233811),(474,124523639479311455545344020),(475,609136020496085260904162279558),(478,534855083633868990706883903631),(491,14429921343),(495,9150666050929376960608),(523,136903762043084),(524,121510599155912),(528,74357498236005668777279694),(538,14020592919508079771708),(539,11585325446056640962586),(541,153522700935649406041897353242),(564,1108012515215065193),(565,15034196124),(566,106389641527148872540094481),(581,21270183513565901648517269677773553696),(587,8892389116998885998797),(590,194620672491619),(605,842273197554614335),(614,7708172398800220013483080171347997),(616,1621357445551800392),(617,1621361843598311496),(619,1085496168560591049),(621,1228827),(623,1121531563320475849),(626,69293514628535288417087116678217302098),(627,20106865613482366968483541180318138385),(631,1914089222441615402),(635,13892796561),(653,2271899778577775247328590166507581),(654,33615965075103633936962293803352315611877976113218),(655,13429788193594314162220),(670,235226743528457478738983337998),(671,8892375600151817486536),(676,16617114724944771758837143642447208454),(690,112443752373287389384835154),(700,1058460275534053515),(706,203967997657150),(707,13892722715),(725,233105055793214),(734,14351864145614343323654),(735,8486466158039661658246),(736,14942159955973048975366),(737,1747451634491162658),(738,1842027226665943074),(739,3547451),(740,14832787602),(741,136905708437720),(742,2810167),(743,14429569159),(744,129204361674891),(746,3514641),(747,3547409),(748,3186967),(751,1908920),(752,3514653),(753,3547421),(754,1769969632628015138),(755,14499591248083033849922),(756,237503102304318),(757,229255959691314),(758,1121531561642696905),(759,247605539200129040543652265994),(761,11031450212346624032774),(762,1085496168627699915),(763,14020376746725965987948),(766,166584602312766),(767,2744623),(768,3547439),(769,1080987067548942382),(770,11326598117525976858630),(771,12555674820656902771974578674701093665693586667307158676389894),(773,123709286916303),(776,3547447),(778,3383611),(779,75566534713553545852207242),(783,118207299043466),(784,3350845),(785,3187043),(786,2596457948433337581042625440620570),(787,3187015),(788,1058460275534569670),(789,14647165200672710262850),(790,14942313105852063088706),(791,34155733486843123370377230),(792,563003285641347104),(793,15052993570294320398402),(794,27808503850348464511860761),(795,8671005660219488985293),(796,871548477452536443168008413201),(797,3187019),(798,13624262795),(799,309519165923708232781210460174),(802,3481935),(803,3514703),(805,122408203798455938494070850),(806,3383639),(808,316941969976585270539126571030),(810,3514711),(815,3383643),(816,114363102478407),(819,3514715),(821,2454458798286921186300601679102022),(826,6862837375892594237487),(827,100949254004975754436804687),(828,2842959),(831,995412079573180603),(832,3449191),(833,13893157003),(835,9224435015573008933003),(836,3383667),(837,3416427),(838,13872496542762679066649),(839,3481963),(842,2039984),(843,1643868843061641250),(844,12618036868861905264719),(848,3481969),(849,11745443982),(852,10335928343),(853,6789104464789691842696),(854,13208332681418425950255),(859,16175169767),(862,842274847359090751),(863,1040449725315760270),(866,11585118262331840020509),(867,121510196502728),(869,209465555796030),(870,38690238436163497690366014),(873,316946805790553202896428195902),(875,871548477747684348347026112544),(876,132506856136880),(877,15200693646216236204092),(878,230906032537662),(879,15101198429),(880,188574834868286),(881,1013427025824710702),(1014,8264925050529462878257),(1015,100949475365906288218857546),(1016,14832836817),(1017,113813011112078),(1018,3383655),(1019,153521491862228812826698629134),(1020,9150621011627119288416),(1021,9150621011629736509529),(1022,9150666047626010296409),(1023,114363102445713),(1024,3449209),(1025,16779108535),(1026,2535600817311215543855833514786850),(1027,316949224343254281945193316400),(1028,3481903),(1029,3383599),(1030,13577312604388730871887),(1031,1040450275608486035),(1032,13872496542763753201752),(1033,227057741840446),(1034,173181672079422),(1035,38690090862203211029659704),(1036,38689205319407381120532512),(1037,38689205319405182097276960),(1038,8855473062466563088465),(1039,3481959),(1040,1914086473058533414),(1041,8486479672687237652682),(1042,9076770979996071747719),(1043,119311240405195),(1044,1058448728581857422),(1045,1108004270018576467),(1046,38689795660254835611516976),(1047,1058448728514674830),(1048,91277699689437103546294314),(1049,13613976375965979590694),(1050,1080949679992873053),(1051,235304079048766),(1052,13892788359),(1053,37782916841614473863487517),(1054,91277847263391892245962766),(1055,1108003719860527254),(1056,9076838533990414729358),(1057,123709018415257),(1058,16174743727),(1059,114852675792889122701271132),(1060,132506252411087),(1061,16779108567),(1062,14429667481),(1063,14429659278),(1064,4612231001815283851289),(1065,84672663699510),(1066,13892968602),(1067,1013428123927216264),(1068,819733752497750062),(1069,11745247375),(1070,101716638163086),(1071,13688060632172052840508),(1072,3514721),(1073,1974456),(1074,132506252411081),(1075,3449143),(1076,38689205292380282576674842),(1077,3416379),(1078,7627077366491404415415201427030088),(1079,14362312799),(1080,86322065850502),(1081,10537361542),(1082,12483756188),(1083,247613398103517356856889933858),(1084,1040449725382910154),(1085,8264798949191549976654),(1086,113809252540550),(1087,3121467),(1088,3121455),(1089,1008884938055467054),(1090,20771479611372406942638275606601916430),(1091,9113700496934939041888),(1092,3383607),(1093,968375087236792470),(1094,3449175),(1095,3088727),(1096,16779256023),(1097,38689094494803559316766734),(1098,100615582810248),(1099,12654745684133082873870),(1100,2810191),(1101,17115838850114959986196219847254360074),(1102,9150593984536427307062),(1103,3416445),(1104,117659623145518),(1105,13892796555),(1106,13893066891),(1107,113811266068650),(1108,113812004028550),(1109,6899902018972895789110),(1110,100067437412415),(1111,14315123807345938333762),(1112,11745312907),(1113,10336018579),(1114,12550611091),(1115,38689094494809606832078874),(1116,102814740201606),(1117,12550627462),(1118,1058448728581857446),(1119,102816082477195),(1120,1062978718233223343),(1121,113811198787734),(1122,28714165183879959147659286),(1123,18136064257745605194104854),(1124,21270183513565901648517269676431245329),(1125,11584834534455804092442),(1126,3121487),(1127,3383631),(1128,264948488252753762155782873102),(1129,240186966904296145429062623246),(1130,3416411),(1131,2842967),(1132,3468402265407464456218),(1133,9187528005075795230806),(1134,136354475286653),(1135,1121531563521802297),(1136,131951596937240),(1137,8301989710653403234502),(1138,1013426478284120262),(1139,123707340300424),(1140,14832328853),(1141,1053965465020031072),(1142,9150404798711757217846),(1143,123155772080221),(1144,16108069073),(1145,1040449725315375251),(1146,240188176162233725026115518486),(1147,9224430485583491883162),(1148,3383659),(1149,127008761372879),(1150,2535600816102068336287974356025400),(1151,127007553347719),(1152,113261375381550),(1153,14020102025499160313916),(1154,3449203),(1155,3039547),(1156,132506856521904),(1157,837755303000883335),(1158,8634008580482332213386),(1159,1053956125546889354),(1160,123709488234700),(1161,41377211416037468693662091008738115606),(1162,309520072286103623964014600221),(1163,968387732895285383),(1164,10537320595),(1165,15200693644016407478328),(1166,118207634555014),(1167,14429642890),(1168,3793261258651154283445223617142806),(1169,316950433453554850310979813432),(1170,14429937811),(1171,75566497644411818020651146),(1172,1666395639304904759),(1173,2028448957264014187361744988487686),(1174,247607957051759257103510880262),(1175,264949393987766175309473398790),(1176,13872528070708245995576),(1177,13892763783),(1178,8892375592454631850127),(1179,3416435),(1180,10335936647),(1181,35062464758535447755767830),(1182,1112506763557257302),(1183,91277847263391892178780174),(1184,135797739929686),(1185,3121521),(1186,936862532081139847),(1187,1666400589724663858),(1188,8633913992245169733770),(1189,11437260581316170539030),(1190,102266930856092),(1191,9150422825756194070571),(1192,1507389),(1193,113809521000586),(1194,1126029114626760843),(1195,1112518315744649355),(1196,1126029114626662539),(1197,111225898279992692725637137),(1198,972878686461304982),(1199,1126029113016270957),(1200,7895891077217273716791),(1201,136905774252086),(1202,1666385743700254775),(1203,11476877451),(1204,1400971),(1205,16712130787),(1206,16577749175),(1207,13892935830),(1208,8633913992245169840270),(1209,13355929156954310008879),(1210,38689094494810157191938090),(1211,1044962122311188519),(1212,14056995507048368701488),(1213,96217603424391),(1214,1062978720112394410),(1215,29922832695022814377361414),(1216,15200693644017212915800),(1217,113257818792014),(1218,1085491220020134095),(1219,13892731023),(1220,3039575),(1221,114852675792884724251983932),(1222,74357239909522246041436310),(1223,609131485991117909089909358735),(1224,74357424376962983069401222),(1225,111225898334040836727767088),(1226,114363102478481),(1227,9076793497994342834326),(1228,114363102478511),(1229,16175169744),(1230,123709622509772),(1231,136904298930380),(1232,8154438278260954095758),(1233,1507465),(1234,9076811512392449573014),(1235,121510196510920),(1236,136904701575321),(1237,1108004270018576531),(1238,11208343687),(1239,1107986124788383891),(1240,113643749955257344492765209),(1241,91276814245717717129936913),(1242,2596428235151942711924780267995153),(1243,221207),(1244,16510279827),(1245,15200693646215699202108),(1246,114358941237388),(1247,114358941221003),(1248,1540273),(1249,188),(1250,132506252378321),(1251,10335953035),(1252,113261912252470),(1253,113259898986520),(1254,1008906383766847551),(1255,1108003719121911954),(1256,9076766440658155200647),(1257,16510541959),(1258,15101264077),(1259,1117016417008984216),(1260,14362984543),(1261,10403078286),(1262,1204366),(1263,15101296841),(1264,12282159242),(1265,117660227199034),(1266,126458199326815),(1267,117659421892654),(1268,117657945497624),(1269,131955757547615),(1270,9224435015574619799756),(1271,977398780709625990),(1272,4722888954308798857278),(1273,123709823754385),(1274,38690238458673798842925112),(1275,38689205319407381657403424),(1276,4722789871817656352794),(1277,38689574254288855445921854),(1278,563003285238792254),(1279,16577749207),(1280,247613398214211335395356065798),(1281,15906717917),(1282,16175169768),(1283,1108004270019068057),(1284,13356005721448725102666),(1285,1121530463204991160),(1286,123709622419609),(1287,1085496168627806416),(1288,8670987647470515396778),(1289,1108012517093924999),(1290,1558314197057093658),(1291,114363102093451),(1292,1540282755513507862),(1293,13892763793),(1294,1540282755513507910),(1295,12654745688531666354198),(1296,103366736668787293322403865),(1297,871548476862227118711013711904),(1298,1507473),(1299,228707009282110),(1300,316950432568012044583183843357),(1301,1080963977804906559),(1302,20106703344301110340738612848971055138),(1303,12550865053),(1304,13872528072909483999288),(1305,38689094494807957900247062),(1306,316949223531480426020239458329),(1307,15100993689),(1308,1108004270019068039),(1309,114363102478471),(1310,128654538793115),(1311,1441849),(1312,1908912),(1313,16174940336),(1314,134705007132872),(1315,74357424381469331744735432),(1316,8486466158589753508040),(1317,136905574064343),(1318,316949224343254281396377288766),(1319,13208413754460270772294),(1320,1126003273486254231),(1321,1499312),(1322,136904701657304),(1323,316950433269073898775002185808),(1324,16711549081),(1325,1121520016837714127),(1326,9076838540037728813191),(1327,12282183827),(1328,135255434215622),(1329,1121530463808970968),(1330,963870387493060671),(1331,71032878418060948539039944),(1332,14429692051),(1333,616568496988541378628154933448),(1334,264950301715328720387034447951),(1335,562163087410092153941194414936854943088646),(1336,38689094494810157191938074),(1337,15975159623998677270554),(1338,13577744960948678754352),(1339,37782178881761938734530582),(1340,15101239504),(1342,1108014166764740774),(1343,2007261),(1344,9076838534540707905743),(1345,1121531561978298552),(1347,1228939),(1348,135254091686035),(1349,1121531563521802423),(1350,123709555384477),(1351,316950433158366405036788400176),(1352,2596448045819238029366478682644505),(1353,1163291),(1354,221199),(1355,1441945),(1356,1053956675907190982),(1357,12617973809),(1358,1085496168627699916),(1359,1121523865061097589),(1360,13355827335),(1361,1121530462130864305),(1362,16617114724944771795730637837180223498),(1363,120956816359563),(1364,8117522241875204046988),(1365,123708816728209),(1366,128654538793103),(1368,309520072839564486373655674928),(1369,2007257),(1370,1253425),(1371,1121531562716504248),(1372,9224453029973129404618),(1373,2039996),(1374,1035927977034801206),(1375,499761),(1376,61),(1377,16779256039),(1378,15385161086953331589180),(1379,1711438235534524508),(1380,1107987775264055462),(1381,20771641885508748347590385332159676450),(1382,12765570287955020832797),(1383,136901748416667),(1384,38690238436155800974508092),(1385,114852675792886372512473117),(1386,114852675792886373922201692),(1387,1540153),(1388,97318456377360),(1389,1126003273486483626),(1390,2039869),(1391,466993),(1392,132505111232621),(1393,1108004270018027591),(1394,1121523865061097655),(1395,132506856431824),(1396,9224430485583491711115),(1397,75566977480465455043428556),(1398,14228807831),(1399,9224218816400871252138),(1400,1163287),(1401,2028456387322359833842423351623686),(1402,247614305093061503154592694290),(1403,203426093613138),(1405,10067517575),(1406,1116992771535577142),(1407,1108004270019084486),(1408,127008090284233),(1409,233),(1410,12617965721),(1411,38690238436155800303394845),(1412,1253437),(1413,123709890822301),(1414,2535581007852255610590876081225762),(1415,1666400589724794962),(1416,16510705851),(1417,16174776465),(1418,13652184952591946137650),(1419,132506722107537),(1420,222108463186019),(1421,16174743697),(1422,609136323133382044985236701318),(1423,132505110978665),(1424,1040450275608019079),(1425,9224214310052061986962),(1426,127008090284167),(1427,132506252443860),(1428,1108004270018969735),(1429,8855495625551522644155),(1430,1085495067505197165),(1431,111225898334040836526440525),(1432,132506252443863),(1433,132502896591014),(1434,1108004270019059913),(1435,9187564045425740357849),(1436,136905708339416),(1437,1261583),(1438,1121531563520761913),(1439,12550643854),(1440,8670987641421523402890),(1441,1121531562716537048),(1442,1121528813870358744),(1443,9113750042583590322314),(1444,15101190289),(1445,9113511280876987007001),(1446,1612416766616059942),(1447,127005405601962),(1448,38884462646546315323013163565338329102),(1449,132505983910093),(1450,6715258919705907961910),(1451,66498447057536491931697290),(1453,11585118287070851620893),(1454,8855256889683039871030),(1455,936862532349649030),(1456,130306155167900),(1457,1896072624640639014),(1458,1666395640378646583),(1460,309521583443378121908913643542),(1461,15975159617400802197518),(1462,75564763627949240576262283),(1464,98416425255046),(1465,963870386017198219),(1466,1053944579131400334),(1467,114852675792886373519163437),(1468,14429839502),(1469,11745214603),(1470,96217066487942),(1471,11437260581316170539046),(1472,1108003718115508374),(1473,1107986675685179530),(1474,12483690652),(1475,8486511180284925698087),(1476,11179006164834193850394),(1477,1013431426220679325),(1478,123709555335325),(1479,10268893322),(1480,1013429227062796441),(1481,1228815),(1482,136905708175544),(1483,1013429227130282184),(1484,1013431426153570446),(1485,13892722783),(1486,1507495),(1487,1085496167889502393),(1488,1121520017039106255),(1489,136903963304031),(1490,1049465171377447046),(1491,13893197963),(1492,10537255051),(1493,1666395640982986802),(1494,1126031864010391722),(1495,100949106390486919353589774),(1496,12550643862),(1497,100949475338883040650280974),(1498,1338782648789837784812605715595270),(1499,11745280135),(1500,11745304711),(1501,71333338764784021524627473),(1502,27808245686013321267068942),(1503,6936818044912077586578),(1504,842269349062525062),(1505,96217066496138),(1506,12282183833),(1507,101716638163114),(1508,12416573610),(1509,4746593925703358650261533641285646),(1510,1085495068646342832),(1511,12322906978080524984390),(1512,1080977166776803345),(1513,10469777501),(1514,1008891537675518010),(1515,102814740267142),(1516,123709555376284),(1517,9150287705671201398812),(1518,1008908581582118970),(1519,1053944579131490446),(1520,12322906978080524984334),(1521,9799082127),(1522,79172958330896),(1523,137451571470475)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521673,get4 s2521673 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521673 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29943ba856f0985 0x168a15ec2bb057a 0xcfc320889f12be 0x2ef417d8607057a) (w 0x116431f835f0eee 0x169c39186eb0eda 0x28ac15181e10b52 0x14d215ec15700b6)) (q (w 0x233c352833f05ce 0xac04785d30baa 0x181e1af85a90b4e 0x18fe39d875d06a9) (w 0x4dc2d083b31401 0x197c2f186c900a2 0x181c31f84430cd2 0x2ef4086870502b6))) (q (q (w 0x1164371835f0186 0x1c8430186e90eae 0xaf414a875d0e76 0x55c499805b0042) (w 0x78400685a90b4e 0x14651582a3115a 0xaf625d89210e09 0x2f6424883c50b21)) (q (w 0xfdc1fe89cd0ef6 0x29dc39143b387d6 0xaf414a83b3115a 0x31406d80eb14ca) (w 0x9ac137819100a2 0x63c0f9811704fe 0x4ac094800b030e 0xa8c0fa84bb024e)))) (q (q (q (w 0xaf414a87070d7a 0x31407580db14ca 0x7d40f9819100a2 0x1af41518187031e) (w 0x4a40058127022e 0x9bc135827f0256 0xbc35540518976 0x14414f402f81b6)) (q (w 0x9ac0eb40518d7a 0xbf41ce41d78542 0x9cc0ef42bd860a 0x7a40eb42738b5e) (w 0x5540ebc1570046 0x5521d9c05100f6 0x181e00584bb8256 0x18fe09480d9029d))) (q (q (w 0x216c02846658c0e 0x199633288b50d4b 0x234235ec26d1791 0x233419e46e982be) (w 0x1c64390c35f1316 0x1c444eb85230a82 0x169c22c83030dd2 0x1c74386805b0b52)) (q (w 0x1af413e81ab0e2e 0xa8413f819504a6 0x7a415189250102 0x1af603786e50252) (w 0x1af41508267178d 0x1d400581e90546 0xecc332870100a2 0x1996094815484cf))))) (q (q (q (q (w 0x199413383b30c0d 0x7a4150426784ce 0x99e1338051051a 0xece15081d304f5) (w 0x2d02303c85b02a9 0x1a940aa46bd8356 0x1ba60d585088d4b 0x144005807b03ad)) (q (w 0x13020ebc6a50256 0x62415146a58942 0x1d7633281d68e77 0x1d8615882b308dd) (w 0xeca456c1d30541 0x2f4c47743b38252 0x1f341818720919b 0x220c3e387c90dea))) (q (q (w 0x24243d7472180b6 0x1e941fb81951192 0x220e0b085a711a2 0x19b415d82c114dd) (w 0x23d424288d30722 0x1f4406783f706ba 0x220c3dd87ad0e92 0x169c0b08bcb16a2)) (q (w 0x220e23e809b0b52 0x18bc0ca89090df5 0x1bc4379830307ee 0x277a317c8830df2) (w 0xe2c53c48838ec2 0x148c2a08883056e 0x242439048d193ae 0x18bc0ca825311a2)))) (q (q (q (w 0x3cc0e185a90b4e 0x1bc02d892504ce 0x6ac1d9828d04fe 0x74c15181d70102) (w 0x2342317c0510eba 0x18bc466819504a6 0x3cc0d581d30546 0x204037892504ce)) (q (w 0x75c3ae83b3051a 0x1cec0ec426780a2 0x9f405581528767 0x75e0eb812904ce) (w 0x99e02881e90765 0x75c133826d1159 0x2f22028c0510eba 0xfac24841d78356))) (q (q (w 0x6ac48442678892 0x584180462f83b2 0x6040ee43018812 0x16b42c98a7c8e43) (w 0xdfc1c282b68e77 0x7401181dc8ebb 0x162e0c5858a91a3 0x159c1e0818b0b1d)) (q (w 0xad41c443c18b16 0x234e1ad84868b17 0x6d60ee80450369 0x23be0c681891792) (w 0x135a47ac4c90a5d 0x150226bc2b3138a 0x191c19e492189aa 0x273623c8303106e)))))) (q (q (q (q (q (w 0x1112515c05b03b5 0x1c16e4a6f8606 0x4c253bc3a515fe 0x13b2098c5b30a1a) (w 0x17fc0e74a7b8342 0x2a161fe8a9094fb 0x23743e685b90fd5 0x126c41085aa91bb)) (q (w 0x1e3c1fe87089043 0x1d941fe87589523 0x1d44382856d0ae6 0xcfc33c8442955f) (w 0x1f743d8839b057e 0x2041a981170892 0x54c248857100b6 0x1f2c3bd8157092a))) (q (q (w 0x2be61f583f707fa 0xcfc1cd86791599 0xafc1a984490e02 0x1c3424a84910246) (w 0x20438a87110016 0xfd4021805b00f6 0x1c6c0a981570ae2 0x2abc1f58af90e0e)) (q (w 0x1c3a57cc2930522 0x27b257fc7070ae6 0x2ef418187bb16c2 0x45c00587a50246) (w 0x16c03d80750102 0x15cc2d6815702a6 0x2f7a5a0c44906a6 0x8cc4f085d100ea)))) (q (q (q (w 0x12542488b410467 0x127c20487b513aa 0xfac2b985710f7e 0x2d460f482a29683) (w 0x2d045acc76f047a 0xff43834aff95fe 0x8cc57c4b418ef6 0x2abc57f8b410b52)) (q (w 0x8ce14882590526 0x8c57cc1e903b9 0x5545b980a90016 0x2bfe2b6856b02ae) (w 0x2234062839b07a9 0x216402d833f0c86 0x16a41a982910526 0x1c8c1cd8acc96c3))) (q (q (w 0x23545b081530246 0x216415f833f0c82 0x112457f805b10b6 0x1dc424a849106a6) (w 0x258c3ba87071696 0x2abc11985690ada 0xa4414985a907d6 0x19062f684948467)) (q (w 0x2abe040806f0715 0xadc57fc3c50b95 0x19064ea84910c82 0x8f45a5c5df0b1d) (w 0x19043b883f70ede 0x8f6148825907d6 0x1c1c11e8b4116b1 0xa4414982590ea2))))) (q (q (q (q (w 0x93c572423d8466 0xfd41fe871096b3 0x1c6c1fb87ca96c3 0x10243874b6196c2) (w 0x7a45294b678f6a 0x26ba5dec23d16df 0xbd452249af81c6 0x291624a89d50922)) (q (w 0x2f1e15982b50715 0x2d9e5b08b670f7d 0x2f2e38683f70f49 0x2ce1f280b31115) (w 0x291a445c0b107c9 0x1c5a178c3e105e2 0x7625f4c7c707ee 0x3b441f4beb808a))) (q (q (w 0x2d643b283fd0eb2 0x275424a82b705ea 0x2ca5f6c3eb0dc6 0x1d943ac813301da) (w 0x2fb43ad840907ee 0x8cc11e8bbd0e0a 0xa4c2d3825907d6 0x3744d181128167)) (q (w 0x2d4412883eb0ea2 0x2cc12882910526 0x4ce1288b508167 0x2192119cbeb03b9) (w 0x8da11ec2b1141a 0x8de2d68ac904d2 0xe6c50c89890aa5 0x6440c581dc84d3)))) (q (q (q (w 0xac418987f28eb7 0x262627089088fe7 0x53a4d1c12b02b1 0x28ba45cc9a31172) (w 0xd6c3b649a384aa 0x65c2834a2f8ef2 0x2fae20a860a977b 0x2ef40e64bed8926)) (q (w 0x172605885c8977b 0x240a4c9c5b31325 0x16cc4c549038b62 0x2fbe23b8a189317) (w 0x2bea545c56d1515 0x11e433b4bf181b6 0x2cd61798b348cef 0x180a34cc4790d31))) (q (q (w 0x5a44bf4603838e 0x234e2dd88d292ff 0x29aa472c2b511c9 0xa9c0364a6b8ad6) (w 0xe0623c838080db 0x18925c0c5731701 0xefc4d046258b66 0x2ed60b28bb49343)) (q (w 0x27d2526c5b71499 0x16cc52b49f58b62 0x1b4e2dd86d294af 0x2b2a586c4a71619) (w 0x129c4024acb894a 0x226e0b1889a900b 0x28b2464c5bb1191 0x16cc2454a2d894a))))))) (q (q (q (q (q (q (w 0xc062dc83008917 0x2a020f3c5b703cd 0x11cc5104a818ade 0x287623b8a1c9443) (w 0x234a5d9c4751765 0x16dc42348d388ea 0x2fce3f889a0908f 0xba5b6c00916d9)) (q (w 0x11d4369402f800e 0x27ee23c89fa8da7 0x29b246cc47711b1 0x2044864a6d88f6) (w 0x2fde23b833497eb 0xcfa28ec5b70a39 0x11cc15f835d00c6 0x82c01d860497f3))) (q (q (w 0x110404e80cd042e 0x2fbc2a9854d0886 0x3362d4849b0736 0xcfc321888d1439) (w 0x155c3be420b8b52 0xa8c10bc23f0b02 0x1d4405985a703e2 0x85a302c2910526)) (q (w 0xa4405986b90b4e 0xa44149875116a2 0x1dd415f820a842f 0x85c3bd856912c6) (w 0xa4c42c805b0166 0x11a429a42178522 0x1a542d381e103aa 0xafc3ba82b90d36)))) (q (q (q (w 0x2164059805b0416 0x11a614882930ea2 0x150425e84f30941 0x11a43bc81f109aa) (w 0xae415f87750b5e 0x216402d80b30416 0x11a614882930ea2 0x1dbc320c41d0c81)) (q (w 0x240a234c29108d2 0xf5c5a8464388b2 0x131c0bc84c297f7 0x1dd4302877903ce) (w 0x1dbc10582b9057e 0x2cc234877b17f6 0x1d4442c805b0d72 0x1c1a105c2910526))) (q (q (w 0x169c24481610266 0x1bc37580b30b52 0x11a614882930ea2 0x11a43b882170415) (w 0x1d42105c66d0522 0x85e148829303d2 0x774128802301e1 0x2de410b84698546)) (q (w 0x2a414882930ea2 0x82c302c15702aa 0xa8c1eb84688417 0x11a60ab81550152) (w 0x28025bcc85d0545 0x3141e88bfb8722 0x19343b9873d0166 0x216c04d82c10576))))) (q (q (q (q (w 0x16a402d833f067a 0x11a442c820b119e 0x85c15183d70ede 0x2ff614882930ea2) (w 0x28045fd84551599 0x2ff40a981230e46 0xcf415d82c10136 0x216442d876f067e)) (q (w 0xa8c23483d700b6 0xa4c3a885a9042e 0x233c14887730e7a 0x12ca105c20b0cbe) (w 0x1448542178936 0x11a6287887688ab 0x242e0f781f116b9 0x1bac1af8a430ef1))) (q (q (w 0x181442c806f1216 0xa4c3a8820b06a6 0xa46529820b8522 0x18163d9835d0dfd) (w 0x2166373835d0e51 0x12520dac1b503b1 0xafc25a4b5d933e 0x93c2c18764896b)) (q (w 0xafc3ef4bfb847e 0x84411a4bfd8f66 0x297a5ffc007003a 0x13ec2504c018246) (w 0x1794309824889f7 0x1f7c26487ea8493 0x184e03a8ba88bcb 0x242601c06f02ad)))) (q (q (q (w 0x5f45644091809e 0x140402681b0980b 0x227c4814c078a06 0x302e11f89509813) (w 0x134a030c061011d 0x61c56443218642 0x9642b8824b181b 0x211a607c20b0522)) (q (w 0x30464c9869d113e 0x16ba606cc0d0521 0x61c11b4c138b2a 0x2cc2d38bfa982b) (w 0xa425fdc2930416 0x30341054c1783ea 0x3036105824b04b2 0x2bc60cc1870469))) (q (q (w 0x261c5fd80e314be 0x16a419a8bf30d72 0x15cc3ac82910166 0x30342b687650992) (w 0x1d8c607875f0416 0xcd62248293182e 0xcd43ab835f15b1 0xa441a984950926)) (q (w 0xcd61498c170ec6 0x1d5c30586df17ed 0xcd40f3864d0d32 0x1d6405985a70dc6) (w 0x15b43b284c90ae6 0x303c3af820b181a 0x180c1498c170ec6 0xa42059c293182e)))))) (q (q (q (q (q (w 0x2a059c0b303d2 0xd7c3d3420b935e 0xa1448142918dea 0x1f6426487e28527) (w 0x1a6658e84c4866b 0x1b7e002830f0b7d 0x1f023abcbef0f69 0xc0c27847658aae)) (q (w 0x2b6655b8b58930f 0x153258ec5731621 0xd4c4c94b598736 0x2fee232899c97e7) (w 0x1fa21ddc3bb0acd 0x116439b4c0d8aae 0x2d065a0876e981f 0x15fa60bc49b149d))) (q (q (w 0x2dc0274c1b8992 0x13e09c8137016a 0x18e205ac55f0b89 0x8d205bc5a90b4e) (w 0x250c4c9413982f6 0x164c281417b9316 0x250e1fe8bee8c73 0x8ee00f801d0475)) (q (w 0x250a604cc090d39 0x3ec0484c1d8c9a 0x20042be85830ab6 0x14d4353869f0bae) (w 0x16c436589028123 0x160e0f48b4e81f7 0x13745058ab30b1d 0x502365c2530ad2)))) (q (q (q (w 0x2ace1518491031e 0xd0260fc1ab0b05 0x1c22610c8370c8e 0x732611c0b300a2) (w 0x1c5c4be81971712 0x1c24142811d110a 0x2c372892503ca 0x16c03b80710e32)) (q (w 0x16a451d834d1336 0x1c044cc870510f2 0x267420c832f08ca 0x11244e589e90836) (w 0x2a044f44885891a 0x71c30587f10772 0x203e407800a984b 0xd3c1928077133a))) (q (q (w 0x23fc0e382d310f2 0x125247fc9e9184a 0x12540e34c25883a 0x71c4428494984f) (w 0x8fc51848858e3a 0x2004481827f053e 0x14d434e869f113e 0x2045bc469f8b4a)) (q (w 0x1a7c0f081e50e0a 0x1c74525871b0992 0x1c641e286e513d2 0xd4c1bb860b06f2) (w 0x112447f8715110a 0x1db234fc9cb038e 0x1d4a442c7ab02e2 0x1e9a47fc0150166))))) (q (q (q (q (w 0xa543b449e98606 0x7d434a4a318166 0x30ae0cb81d89853 0x269c51c4c2d82da) (w 0x1da40d08776934f 0x30be06283e49473 0x30c60af815d0dc9 0x2dfa619c5b91035)) (q (w 0x2f843b64b7f8166 0x17fc19e4be18eee 0xdc42f445ff839a 0x1dec0b887dc86e3) (w 0x2cc2d985aa986b 0x29c60598a70986f 0x86e254821b02d5 0x2dfa494c39b1251))) (q (q (w 0x1ae4308857f095e 0x30e605988130bd2 0x1ddc61dc1710fb1 0x29ea61ec1cf107a) (w 0x11945064c3f8a1a 0xa82620c41f0e56 0x1443c04c4383de 0x1f41664c458166)) (q (w 0xd7c54742cd8c16 0x20145624c478b66 0x1ef415b82e1144e 0x2d5c502844908c6) (w 0x2c0d880a500de 0x54c0aa801d16e6 0x96405987430f2a 0x18b2562c5b10a16)))) (q (q (q (w 0x155c2cf4c4988b6 0x21c643881549897 0x49c528ca5102a5 0xd861b08b2e989b) (w 0x116e22e845b0c65 0x3122511c4051445 0x1d942cf445d88ba 0x31262868c4a965f)) (q (w 0x2dfa52ec18114b9 0x90c2e24c4b82da 0x14bc2bd859e989f 0x15fc2cc852e8af7) (w 0x314609188b28b33 0x13b2629c76516c9 0x113c2434c558d1e 0x284e509869898af))) (q (q (w 0x271a62cc7651499 0xa346264c5b824a 0x143462a8c36989b 0x29ce53985e898bb) (w 0x1d7262fc3790929 0x1254630c49108c6 0x364091814e98c7 0x3140b6822e829f)) (q (w 0x168c274844498cb 0x1efc5b38c3298cf 0x315a619c7b5038e 0x231a62bc5b306da) (w 0xd746194c69818a 0x2b144dd4c338f6a 0x51422489d91026 0x275c0a98057014a)))))))) (q (q (q (q (q (q (q (w 0x2c0918c331377 0x1ec2d886f30f4a 0x7743df806f0102 0x94c5e481950466) (w 0x9fc15180b30312 0x2a5c3c18b850542 0x26ec3da4ac583d2 0x1bcc00581610246)) (q (w 0x1bc040807b0b62 0x65411981dd0f7e 0x2cc0c482531792 0x1c3c150827f0546) (w 0x7a41508a97051e 0x28324ddc783158a 0x2cc4094ac586de 0x2c9c21384909867))) (q (q (w 0x71c5b3881698d7 0x232e05988ca98db 0x124424984290eb9 0x31c61028a7098df) (w 0x20624ddc9bb0f81 0x7a434a4c7386da 0x19f40cf800298eb 0x127412f816f013a)) (q (w 0x8145bf894b1196 0x2cc3a1879518a6 0xbe419782b6813b 0x15545b242f98a86) (w 0x2cdc52a85890932 0x2c525b2c76f09aa 0xbe42494b158436 0x5bc0804c7794f2)))) (q (q (q (w 0x120a63cc199033e 0x5bc06b4c7b880a 0x8fc2ec81cb1466 0xa8414f85c303c2) (w 0x7ec12f827f0506 0x17a43008a2710d6 0x113c07d40d78166 0x1edc05180d704ba)) (q (w 0x1ed42da81c70e86 0x127206bc0b3040a 0x170c11f86231872 0x66413f8281053e) (w 0x35c45b88cb0342 0x1ae462985510d1a 0x289c409886b126e 0x1edc3df8765040a))) (q (q (w 0x1d643b780b30e86 0x16d40e387831376 0x248206bc7c10f6a 0x262c28587bd03ea) (w 0x25d20e5c7b90b46 0x1aa20fdc0b30342 0x9760e7822f00b6 0x157c12e816f1259)) (q (w 0x202444f86110b42 0x1ef461b8a270bd2 0x205412f81991852 0x48408f869503c2) (w 0x1d0c3db8795089e 0x45c10285b50166 0x71c53881c70f6a 0x2b7410287b50b6a))))) (q (q (q (q (w 0x1d643b7878301ae 0x8b206bc7c11376 0x31412ec1cf15be 0x17660aa815300b6) (w 0x73a346c23f0455 0x24860ab881580b6 0x276221dc0b30875 0x55c021812312a6)) (q (w 0x182c5ae492d82a6 0x2e8c4a9c46308ca 0x1bcc0f2899292eb 0xd4c1be837f0f7a) (w 0x11242488493133e 0x185435086c90396 0x267a0e5c7590c36 0x186e249849508ca))) (q (q (w 0x29c430881170bb1 0x5c456fc0b30bd2 0x55c5498c68986f 0xddc63b88489873) (w 0x7840f287bd18d3 0x16c03881cf0de6 0x2cc61b89d91872 0x26dc1174c3782e2)) (q (w 0x17ec43588671196 0x5c461b85fb8bf2 0x31de3b782050166 0x1f042d8820515bd) (w 0x24dc21e855095bf 0x10f608b85d90c12 0xa8c0ab81e11029 0x10ec463823f018a)))) (q (q (q (w 0x8140598adf087a 0x28c4bf443b8eca 0x15440cf81990486 0x184412f809d18a6) (w 0x17a4538886b126e 0x81405981fb144e 0x5bc3b287c10b62 0x219c34682a2813b)) (q (w 0x97c29e861903c2 0x127449d443d8166 0x17042e1867b0486 0x67c0cc811f0b7a) (w 0x54c02d80c5087a 0x1edc3ca811702aa 0x240a21ec2050e86 0x241436485510866))) (q (q (w 0x10f446586190c2a 0x10a44b04433840a 0x1ef41f589c50b02 0x112428684910926) (w 0x200436489030b3e 0x68412f86190c2a 0x10f62d882050166 0x81405985fb0875)) (q (w 0x5bc219809c8877 0x1dbc63b843d0876 0x1efc3b287c10b62 0x132442487bc813b) (w 0x16042bf89d907d6 0x222430886b90bd2 0x10ce059817116fe 0x68451989b7116d)))))) (q (q (q (q (q (w 0x2cc2c28c53093a 0x10ee3e085b1040a 0x68441e8a951189 0x24ec306849d1012) (w 0x10ec49680c50456 0x78421985c50cfa 0xa0456b82a10e56 0x27413f82850506)) (q (w 0x1edc3df85b10eca 0x8143e080b30e86 0x2cc2fd409d8ede 0x30a43de4281840a) (w 0x5c41408c370b66 0x2743b782050f82 0x26ec06b87830eb2 0x73c0f086948867))) (q (q (w 0x2cc1408c3900b6 0x2c545194281840a 0x97c062867b0332 0x171c48281530b82) (w 0x1b7408b811f0242 0x1d0c3ca8a710bd2 0x10ee0b782050166 0x1c429e81e50de5)) (q (w 0x2774096443d80b6 0x67c21e853d82aa 0x154c1d085c10062 0x17140b5867d093a) (w 0x16843de855f0a32 0x24143648b650b46 0x1cac36286190c2a 0x27645d1844912a6)))) (q (q (q (w 0x1edc3ca87bb0876 0x250410280b30e86 0x1ee4140816f0aee 0x1f0406b809d0866) (w 0x26ec3ac876f0f06 0x6840e5825e8063 0x8143e080b30062 0x35c04e84330ede)) (q (w 0xc63c189bb0eb2 0x128459b8b430921 0x16cc3de88db097e 0x2504140816d0062) (w 0x1dbc3e084330f72 0x1e0c3ac809d0aee 0x27456e89bb01ae 0x26ec3ac878301ae))) (q (q (w 0x12742ad854e8063 0xa8204ec67b02d6 0xe1c24940d783c2 0xa061df82f88397) (w 0x104217cc1f5152d 0x97a208c5e70cb6 0x126c62e44338342 0x10f624d85528877)) (q (w 0xd2a2a8c6970a3d 0x1324416434b85f6 0x161618189728abf 0x2aac30d899f18c1) (w 0xdfc4cf84908bb3 0x271430d45e78926 0x2e2441e45fb88c6 0x92c01846158342))))) (q (q (q (q (w 0xe6c4a34619944a 0x1a3622787ea8cb7 0x1ec234bc03b00d9 0x121424383f506ba) (w 0x20b657087e6902b 0x222615282a907a9 0x1fa2390c07f0e41 0x1e435148c586da)) (q (w 0x24b603f81de91b7 0x205424283f50df9 0x1cdc42c86d6902b 0x1fac30286d690b3) (w 0x1b5e40a885908be 0x2f44378835b0df5 0x117c11080b6902b 0x21662d987c88443))) (q (q (w 0x224a49dc44f15a1 0xafc410489382e2 0xd6c40d496182e2 0x25fe22786fe92e7) (w 0x26ee0b88a7d175d 0x241e46589071251 0x15f20d3c5f3034d 0x146a2f9c4a9094a)) (q (w 0x146e2ce85a1063e 0x206446a83170889 0x1f8a53ec44d144e 0xc5c34b494f929e) (w 0xc2e01d830a8d2f 0x14d22fec5fd03a1 0xd542214a959596 0xd6463d4355888a)))) (q (q (q (w 0x12d60b884b495a3 0x1eba56fc2bf096d 0x154a570c7ad0a1a 0x2d961028b158736) (w 0x1d2c3e9879f10ed 0x2e2622787e490ef 0x2f4608f81210b81 0x85a52bc50d14ad)) (q (w 0x30a43f14c3782e2 0x1bb2629c7e11873 0x2d6c39b4c5d97f2 0x2d6e3c787e30fd6) (w 0x31de2dd85b50fd1 0x31ee3c681a10fc1 0x23fa33ac6750f19 0x206a518c0511462))) (q (q (w 0x64456c4c7d86da 0x1c3420487b098ff 0x320e204878e9903 0xd7437e84090dc9) (w 0x321624284871902 0x321e38781610de5 0x30c438081610dcd 0x1c7420487ea9863)) (q (w 0x320e64187089913 0x1812645c45f0e6d 0x18162448485089e 0x3236642844f1911) (w 0x323e38e83f70f81 0x1812645cc8b0fd5 0x7cc34a4605991a 0x31fe1258c7e991b))))))) (q (q (q (q (q (q (w 0x121c640835b0ff9 0x218a640c47d090a 0x23243f14c918496 0x1f8a464c6fd0fce) (w 0x1c52245c7e70916 0x5743944c9387ee 0x113c38e4c958e1a 0x1cd264bc97f02c2)) (q (w 0x1b4c64cc71902ba 0x1d942d04c95992a 0x30264dc7c10f7e 0x3060a18149078e) (w 0x30120a1c5711621 0x23120a4c49f12da 0x1224242897f089e 0x1ef462c87b8918b))) (q (q (w 0x1fa262cc7bf16ce 0x6843f24c9d93ea 0x10ec3f34c9f8f22 0x1fac3ee87e3129e) (w 0x15c4602443b8f1e 0x15cc2b687be980b 0x1bec5f288109943 0xf9a651c6fd103a)) (q (w 0x204c48d4ca585a6 0x2422653c4c91237 0x32a60fa84d989b2 0xf6e01283db13dd) (w 0x1bf24f7ca950a65 0x2a563f38c8b18e6 0xf062b683c11591 0x25324adc4c912b5)))) (q (q (q (w 0x143447a494d83e6 0x2b2637f86f90df6 0x1f6c3ef8c490fb1 0x26d60f289b49893) (w 0x20d2639c50d0d99 0x27dc40d8ca306da 0xc02645c8130d72 0xfdc3de43018a1a)) (q (w 0xdb439a4cab8e32 0x2fa43dd4cad8dce 0x228e09288a297d3 0x32be38483f70f05) (w 0x31f637f8c7d0fd1 0x1e343c781e50601 0xc0638486ed0f16 0x1eba0d8c9690361))) (q (q (w 0x2fe415c800b0d06 0x31241e98ac912b6 0x1a84322889f111a 0x31642d58a270dba) (w 0x70c21d847d16ce 0x2cc18087908d07 0x3b40d88bad0d06 0xf0411b80c501d2)) (q (w 0x30140a48187046a 0xa8c108827f03c2 0x218c0e18c01053e 0x10244ad86e48293) (w 0x2a543fd87fd0d42 0x30141e08c8b0b56 0x524618886308fa 0x1e3c64182208603))))) (q (q (q (q (w 0x2cc3bf87870e7e 0x8842b68ad88443 0x19cc3508535098e 0x117c1b681e5016e) (w 0x1e4437687250f1a 0x26d43f440b78166 0x2dc18042218dfe 0x32b205bc8630292)) (q (w 0x5264fb881b08be 0xc062d085571191 0x88211dc23b0015 0x31f2110c7e90bca) (w 0x60c5c141498292 0x19c31e41838016 0x18f60748afa8783 0x18f4341cc5b0015))) (q (q (w 0x300434148c99802 0x232646480b68d07 0x25324b4cc9513ed 0x306205bc0b71192) (w 0x37460082a30422 0x8ee11c823a9193 0x3740a981570086 0x23264648874929b)) (q (w 0x23cc00540b7816e 0x4b2479c0430106 0x23cc0ab49b58086 0x2da479c0ed02a6) (w 0x58c10d40b78496 0x98605982608437 0x992131c0b304c5 0x2cc12f42658166)))) (q (q (q (w 0x1b1605986c484bf 0x20f2420c56f1081 0x11ec5d7483d8166 0x2b2623c8bce952b) (w 0x2aca5c1c01f17fd 0x16cc1b04ab384a2 0x288e23a8a2286c3 0x315a47ac5b711e9)) (q (w 0x2cc30a4baf88e2 0x2b462dc8ad08c2b 0xc824adc5b712b5 0x5942f74321894a) (w 0x2f3e0b38c788bdf 0x1542449c2951125 0x2cc45b4551894e 0x2ffe2c98bac916f))) (q (q (w 0x40260cc0b31879 0x16d449d410182ce 0x29ce0598a729277 0x2582328c4710ca1) (w 0x2cc266447b88f6 0xb3615982cc899b 0x27da4b0c4791841 0x11cc36b4c218b6a)) (q (w 0x1b5e2d889ee88e7 0x332027c15b009d 0x16a451840cd8166 0x252e059894a93df) (w 0x2b42511c5b91445 0x11e4537447588ea 0x10ce05984329463 0x9a2179c2f30bd9)))))) (q (q (q (q (q (w 0x16cc547426988ee 0x11c6238893a8bdb 0x31fa23dc29508f5 0xa544dd493b8ada) (w 0xd5623c83549377 0x162a048c5b70121 0x263c0ab458b8566 0x122a4c7c92502a6)) (q (w 0x328a245c6fd06da 0x13243ec4a6f86da 0x122c53789930a6a 0x29be2b881828917) (w 0x2eb413881390015 0x1f8209cc143093e 0x1d2c3de87db019a 0x78424587190f3e))) (q (q (w 0x2004180827f053a 0x197c34486a1113e 0x19cc33786710c9a 0x121411081490cda) (w 0x33623e88cd16ce 0x227c13f8a191935 0x19b43378be70c9a 0x3745b388c513c2)) (q (w 0x11f44668153018a 0x87c53780cc8293 0x254418040cd9922 0x227c5378c910442) (w 0x233464888c50cde 0x6c005422188fa 0x55c11083eb0226 0x4ac09480cd01ba)))) (q (q (q (w 0x33664880b70292 0xa340aa8aad04f5 0x6c3554149824e 0x54c0ab812b0016) (w 0x88661880dd116a 0x2dc0e18149019a 0xa7c60a82a2819b 0x15b42ef8ad88293)) (q (w 0x3360a480cd04e3 0x5540a9806713c1 0x122e31e88bb0603 0x326a066c0b7019a) (w 0x2f9c44f827f0ca2 0x2d9c24289e10cde 0x164c0a980c501ba 0x4e232fc47d119a))) (q (q (w 0x4ac2c988bb01d2 0x3244066865f0252 0x164c6264139816e 0x19be017800a8cbf) (w 0x197c11082710271 0x2dc24580b7019a 0x263c05b40cd8496 0x2de06680ed0ae6)) (q (w 0xa7a066c4510dcd 0x47443441398496 0x2d9c06e895c8443 0x1c22245c2a307d6) (w 0x20f2338c6ed02c2 0x122a339c1171676 0x294a245cb67049a 0x15cc11d486983e6))))) (q (q (q (q (w 0x3b40a981570086 0x231628687c68477 0x23d42868b110f8d 0x1f142be86c10d42) (w 0x211a3fcc7cb0ff2 0x175c44f808d026a 0x14cc55886a70d3a 0x1e9c1488c4700c6)) (q (w 0x155c0e187ed0dea 0x1a845f9408d8a1a 0x211c36486d117ee 0x50c3e3808d119a) (w 0x70c3f6872d0ff2 0x2363e587cd0aae 0x4d646a893709c9 0x28742be84ad0a99))) (q (q (w 0x1b3c32686891002 0x12ca0a1c39b0d92 0x72624d84ed0392 0x68463d81e50df1) (w 0x23e40e4881289cb 0x143447a869b0fea 0x54c4998bd48393 0x19343d38757018a)) (q (w 0x204433586b9057e 0x96424587b50736 0x2322245c7c90f96 0x2cc5268b67049a) (w 0x1f342ab848b0f0a 0x232245c7c90f96 0x23637a872d02b6 0x1f24046828d0271)))) (q (q (q (w 0x8e40c1408d816e 0x23438841398ae2 0x2dc3da857116ce 0x54c0958138811b) (w 0x1f1404680dd049a 0x3012046c0b70916 0x1f342ab8c6d047e 0x2cc24587c50f96)) (q (w 0x23605b808d0f0a 0x15c4046824d1299 0x23605b848b0f8a 0xe6c58386830e59) (w 0x60e31e830117aa 0x155c0c18c910119 0x2dc3e587b50f9a 0x227c3218732811b))) (q (q (w 0x204426486bb0392 0x50c48140b78aae 0x155c05b873508b2 0xd7c5fb87aa816f) (w 0x1164364817b06a6 0x1cc43ed87d91892 0x72205bc0b70dee 0x1c6438b81438992)) (q (w 0x2de05b83fd0e2a 0xadc0bd835314f1 0x2dc3f38c0f0fc6 0x6bc4f0896e816f) (w 0x127c05b8bad13da 0x275c441852504fe 0x32404840b783c2 0x193450e8bef058a))))))))) (q (q (q (q (q (q (q (q (w 0xff453c835303ce 0x17943ef815b056e 0x1fac37f871d0fd2 0x1e8c39c874f0fae) (w 0xa340f08883016e 0x275c0a4829f0546 0x25e2048c24b011a 0x116453c8c9b06a6)) (q (w 0x9fc441872b056e 0x1ef43e0829f0cbe 0x13240e487bb0496 0x1bcc3dc87bd03ca) (w 0x275c04887c10f7e 0x5244014091811a 0x125453c8430816f 0x24412580b68293))) (q (q (w 0x522048c08d146e 0x1c2205bc9d70716 0x240c05986c9183a 0x2a9c005418381f6) (w 0x12444ef84310786 0x250c05986e08393 0x60e0c1871d0f22 0x1ee43de81430f75)) (q (w 0x72422481830f82 0x8d421d80c501d2 0x8dc6008211180e 0x7840c38525051e) (w 0x275c14f82a304fe 0x127c048808d146e 0x1e0a046c24b0386 0x92c60240e99522)))) (q (q (q (w 0x21a4048808d0287 0x24622c8724811b 0x20a046cc910119 0x27d42f241838086) (w 0x283424a41c99236 0x12442148b2683cf 0x8d612782708423 0x60c0a9408d811a)) (q (w 0x8c4490418382ae 0x1a40a4423182da 0xd7c54a4069892a 0x1a64eb8068846f) (w 0x1cc211cc8890f29 0x72464e4271823a 0x1e0c1fa87848393 0x1ee41fe8714858b))) (q (q (w 0x10ee2ab871c8603 0x270a245cb6f0c05 0x234245454d851a 0x234441805c8917) (w 0x175e0f4848b13ae 0x122e2eb8a370915 0x294c245828d1381 0x122c0f488fe8917)) (q (w 0x2366488a53011a 0x1f021b5c36b0c59 0x232245c7cd07ea 0x1f22046c24b0476) (w 0x64163423b8fda 0x79437b42c78966 0xdb44bf45d78fb6 0x1584230859c8c07))))) (q (q (q (q (w 0xd961b2836a8c7b 0x97a149c4590525 0x1f221b5c27f032e 0x190e3f387bd07ea) (w 0x2a52162c2c50f1d 0x4a452f464d86b6 0x12ee03a84ba8cbf 0x39e10680e71701)) (q (w 0x1e44be88f10699 0x30ba106c1ad061e 0x5a42a9466b87d6 0xe6c21e468382ce) (w 0xede1db8990887b 0x2a641a483271335 0x12c02185be8d3b 0x1b3e1a283108d4f))) (q (q (w 0x24ca370c49b130d 0x1d3e4ec800513c2 0x1fd63a780ef02ad 0x27423fcc4790f55) (w 0x15cc3fa8801800e 0x1eba077c74f01de 0x11e44c1474f88f2 0x200e023834e8feb)) (q (w 0xe8e16583a31319 0x1dc07786a702a9 0x1a840f28a748d4f 0x28dc36886f30292) (w 0x21bc1498b9b1106 0x1e0c0ab808113ce 0x297c09181290e56 0x2c4f581c70b4a)))) (q (q (q (w 0x11dc3df89e101de 0x3bc4dc800a8da3 0x132436847838d4e 0x1a9c3c1856d1942) (w 0x15b623b89e513d6 0x2c52f80af1701 0x2be2b680ed01de 0x3b4057807702ad)) (q (w 0x2c452f40af8ada 0x15cc0768991076e 0x2be07780af13b2 0x2e9416f82b11539) (w 0x124c0e343b78d3a 0xefc600846e8adb 0xc3c005469d8ada 0x18dc42488230d3a))) (q (q (w 0x71c1bb80ef076e 0x267c42443b7815e 0x39c2ca46378c6e 0xc9c1a680770016) (w 0x3bc4ce899b0a42 0x15cc0e383770b5e 0x21f2073c0af076e 0xf94363834d1512)) (q (w 0x3b416580e7130a 0x3bc1bb83b70ae6 0x2764073c1c7015e 0x9fc42f8baa8597) (w 0x169413e827b03f2 0xede23c8780864f 0x267234ec4790f65 0x2bc2b68c2716a6)))))) (q (q (q (q (q (w 0x2692353c2cb038e 0xe0c1be82dd01da 0x39c16585730d4e 0x2be07781c7015e) (w 0x4a44f3883b13c5 0x10c00580810a1a 0x3740ab8c4110de 0x3bc3dd8069178a)) (q (w 0x11dc0e38493092a 0x39e03b857881bb 0x300412687610291 0x374073800b0272) (w 0x71c057849301de 0x1dc127813881bb 0x3742158419069a 0x71c05784950926))) (q (q (w 0x37464887bc81bb 0x1bc206ec9d908ee 0x5f44d7424d88f2 0x54c0ab80430016) (w 0x15c406e80ed01de 0x10c00540dd815e 0x54c0ab817d8162 0xb2e23c8728849f)) (q (w 0x15ce2d488331325 0x23cc021817f0415 0x10543ae815302ae 0x3b406e80ef038e) (w 0x93a105c0af0ae2 0x15c410583e501de 0x2764076c0ed015e 0x55409581428417)))) (q (q (q (w 0x50e10580af00ee 0x17e4437889f0525 0x16c4f381e5039e 0x1cac0b6817f13c6) (w 0x48c4d7812902ae 0x50c00589e114be 0x3bc2d48ba30f7e 0x11dc1bc86f30ae2)) (q (w 0xddc07689eb015e 0x93e06e81c70416 0x79464d88810461 0x278c4f382851516) (w 0x297c4d7812902fe 0x1cac0a181390016 0x123423183c510de 0x1bcc15b824f0892))) (q (q (w 0xdcc1b7847713d6 0x3b4105837706f2 0x3bc0e385a90b4a 0x2be06e80af0ae2) (w 0x376062823f1295 0x734299819712bd 0x1acc35786010d42 0x2672076c5a90b4a)) (q (w 0x14844ce40ef861a 0x23ea09cc9851336 0x169449141438942 0x82e0758afa82ff) (w 0x2b1a118c0af1391 0xfac2c086bb113e 0x112420f869f048a 0x8c410187f50d3a))))) (q (q (q (q (w 0x8c60e3856d0b4a 0x54a127c47915c1 0x11e43d6456d81d6 0x15c606f8c0288f3) (w 0x12522bcc5c902a5 0x1c32118c1c70462 0x8c44ec45f987fa 0x1a9e492800a8463)) (q (w 0xf6403b85af0b2a 0x1064471834d1476 0x71c24a8a790926 0x28ec43e46af8462) (w 0x3ac1f146b3869a 0x1412368c2d50d8f 0x2c44249832f0362 0x26641a4849f07b2))) (q (q (w 0x8c4077899d10f2 0xf663578c27038e 0xe8e0e380e50745 0x124c45a84190d65) (w 0x309c11881c70292 0xf6423b80af0062 0x2c16886c687b3 0x276420d82b3074a)) (q (w 0x106c24a42d1838e 0x2942357c3d9038e 0x164c00581290cfe 0x277c166806901ce) (w 0x71c42186af0062 0xf6415982b1015e 0x2ca2118c23108ee 0x61c4c442cd85aa)))) (q (q (q (w 0x2c4216ac4d5097e 0x1b2c52443d98ad2 0x124c4ec842b0832 0x8c40e38495083a) (w 0x22c409585948463 0x3940058a471096 0x269c15b83b9132e 0xca40e3848d13b2)) (q (w 0x32a4523467f8462 0x12344ec82b70772 0x1abe1188329038e 0x45c0958625076d) (w 0x1abc1c5874f138e 0xb2c34e844908f2 0x265c072800b1616 0x27644d382b70772))) (q (q (w 0x8c419481c7091a 0x189659a867f1202 0x44233fc23113b2 0x123406f88570326) (w 0xf8a088c231038e 0x3ac357c1570042 0x55402283268d67 0x2494359800b0256)) (q (w 0xb2c1dc8915076e 0x2c2c15b869d0fea 0x123422480af1392 0x80c1188329038e) (w 0x1fe423c849b0b5a 0xc9e4ec867f0ade 0x71c246857907c5 0x1d45bd45798462))))))) (q (q (q (q (q (q (w 0x240427389ca8d8f 0x39416886c701be 0x1d3c1268579018a 0xc9c1c1838505da) (w 0x80c33f856f0ff2 0x2bc4e4847913b2 0x1892168c231038e 0x276411882d10ad6)) (q (w 0x276459881c685a3 0x139e24881c6864f 0x1a842cf8abf1325 0x160435d86c1113e) (w 0x169412284e707d6 0x2bc4e4823106a6 0x54c400817c8af3 0x189606f8a07109e))) (q (q (w 0x15e44e5867f883e 0x71c34e824f0fea 0xc9c3a7820313b2 0x1242127c47905a2) (w 0xfac47e4327883e 0x91459884910e9e 0x27641188353038e 0x1a7410180af1392)) (q (w 0xc9e19381c68af3 0x272a35dc91f13b1 0x15bc3fc83270af2 0xb4423c89d9049e) (w 0x11e620e8490849f 0xb444ec81c7049e 0x5545eb8594849f 0xee41f083470b5e)))) (q (q (q (w 0xb341b7860b0746 0x93c11881c7091a 0x8c45f581c6859b 0x71c127849105a3) (w 0x9b445342cd859a 0x7840f282a113ce 0xde4379837713d6 0x2bc23b80310462)) (q (w 0xf0c0a3426d838e 0x112422c84910e56 0x21bc13685799822 0x1eec4f5860b0b5e) (w 0x2bc16687bf0062 0x93c1bb847706a6 0x1242136c231038e 0xdbc4ce82cd9616))) (q (q (w 0x1b0611881c706e6 0x2494363c87d02a9 0x1b4448a878d1176 0x11241dc87e9181a) (w 0x1b0424d84e70e6a 0x1f843ed860b133a 0xdbc05787790fce 0x1b060e3823106ee)) (q (w 0x1d7c3c1c08110b9 0x30440f081e50546 0xde43ef87d90dee 0x15bc1a984490d82) (w 0xb442738231038e 0x2045ba81548ebf 0x8c41a981029023 0x5544ee8bd68207))))) (q (q (q (q (w 0x295a419c0811022 0x8c41a986ff17ca 0x40c608877c9077 0x2bc24d883b03ca) (w 0x40e264823106a6 0x9140f28557100d 0x40c3bb86f90fca 0xde4057875f0992)) (q (w 0xf1c088869f0d82 0xee436888330dc6 0x139c224860b0b4a 0x9b42b7835305a2) (w 0x40e11881c7049e 0x9fc4a788bb14a1 0x1fac0f2817b0ae6 0x40c61a87e30dfa))) (q (q (w 0xee436888330dc6 0xb4427384490c16 0xde41a980af0b4a 0x1b040e385ad0462) (w 0x40e127826d0ade 0x794151878313cd 0x1bcc1bb89eb03c2 0x11dc11881c706f2)) (q (w 0x1efc1a9857904db 0x27ac3dd80af0062 0x71c127860b06ee 0x40c437823108ee) (w 0x12441e28a4a8207 0x107412782310c16 0x1a8a168c1c70206 0x25d40e341a98352)))) (q (q (q (w 0x277407881568ae7 0x9b456e817a8af3 0x27ac3dd835308b2 0x1cac11881c706ee) (w 0x11dc12781030ae6 0x11dc16887c105a2 0x252c4db88ca8207 0x240c36a86110b8e)) (q (w 0x1a7422482cb050a 0x2baa0bdc0af1392 0xe0c4788b350b5a 0xedc122817b1616) (w 0x2bc4ec89c90406 0x8c419481c70206 0x45c130417b8d3e 0x19c304815510d6))) (q (q (w 0x31435d838b0456 0xa14535899714c6 0xadc46f82cb0772 0x2cd41028a451616) (w 0x27241db856b1686 0x2bc2d4869d13b2 0x8c419481c7091a 0x45c21b417b82f6)) (q (w 0x31424c81531422 0x171c344894b0a9e 0x160436186b90c22 0x81427383eb082a) (w 0x169410182450fea 0x5ec0818231038e 0x2bc4e489d91396 0x71c4ec8479076e)))))) (q (q (q (q (q (w 0x25640aa417b82f6 0x1acc0058957049f 0x13243a789c50772 0x1fe44f6850b02fe) (w 0x24942d7856f13fe 0x71c224848d0652 0x276408185930462 0x5fe05789c9048a)) (q (w 0x7940e686bb1725 0x24040cb81af0c02 0x141c361874f049a 0x27143ae832b1182) (w 0x10544ce88270b02 0x71c2d485a507d6 0x276408185930462 0x1fd40bf84e70fea))) (q (q (w 0x272c4e48203048a 0x5fe0bd80af0d3a 0x164c0bf889113b1 0x25f20bdc10302f6) (w 0x554096804911e2 0x2a041f083470686 0x182c58583a30772 0xdcc1bb836f0206)) (q (w 0x2bc23b80310b5a 0x8c40e3848d02f6 0x4b44ce8490825b 0x8c40e3817b06de) (w 0x4b605784770062 0x3ac0bfc07d02b1 0xc3c48e8156835f 0xee455c86d1068a)))) (q (q (q (w 0xddc08184910c16 0xdbc4ce8231038e 0x16bc4ff81c70462 0x11dc018817b025a) (w 0x3ac499412d815e 0x2494126c00b0407 0x9b60bd812d114a 0x202c0fe869b0dad)) (q (w 0x79407681cd0a9e 0x2cac02e81970932 0x16c1a2808104fa 0x4a40a9815516e2) (w 0xd4c2d485a50016 0x22942c9837306de 0x27ac43780af0ede 0xde437987950e86))) (q (q (w 0xddc096860b0752 0x8c4081817b038e 0x3b623b826d0eca 0x9dc36b827f1811) (w 0x13f45b481f903fa 0x164c11883530932 0x2c0c26042cb8206 0x116402e81e50596)) (q (w 0x314011872b105e 0xb5c4998b3f06a2 0x15d43df80ed00fa 0x1c3c1b9836f0b4a) (w 0x27ac43780af0ede 0xde437987950e86 0x9b430583a91622 0x71c1bb812d08ee))))) (q (q (q (q (w 0x176118810302f6 0x5544788acf0a05 0x1744b58b2b068a 0x4b42c9836f1622) (w 0x5ec11881c706ee 0xf1c088405d8206 0x71c11889c51662 0x71c33f89d881db)) (q (w 0x27541888ab88223 0x4442d689ff064e 0x40c0ab81530086 0x3b406f81c7083e) (w 0xc9a076c05d13b2 0x54c1a383e30b92 0x8c420f80df109e 0x40e07681c700ba))) (q (q (w 0x40c01888b51151 0x3b402e80af1072 0x2be409805d88ee 0x3b62db85b10fd1) (w 0x40e3f28a310f65 0x1f9a088c2450e2d 0x262a096c5b10b66 0x2c2a0bdc993157e)) (q (w 0xacc23341c790ca 0x5c42fe42318562 0x2c4c375426d80ba 0xb461948b528597) (w 0x1faa193c2531695 0x23143e4434381da 0xe8e2868584868b 0x28221dbcc8d0ded)))) (q (q (q (w 0xe1424a43c78606 0x96e158825a870b 0x1baa096c12d0685 0x21321a1c6f702e2) (w 0xd143e64437824e 0xee41df8a46868b 0x1f6c0b8877888cf 0x31dc42c87cc88ef)) (q (w 0x139e02e89f888f3 0x29da2b9c5e3009d 0x1b122c2ca4708ce 0x2c022d2c29310fe) (w 0xab22d4cb0b17f6 0x1741e742ad80ba 0x122602e8488879f 0x1112242c05d0909))) (q (q (w 0x174221444580ba 0x110602e84408887 0x120a243c05d090d 0x1741e9448380ba) (w 0xf5602e83d487a7 0x111a1e8c05d07a1 0x17419e444780ba 0xcfe02e833e867b)) (q (w 0xd0219dc05d0675 0x1744fb434180ba 0x11b602e846c8bfb 0x28ca33fc05d13e9) (w 0x17451a468980ba 0x1a7e02e8b068d3b 0x17a2359c05d102d 0x17436e45e980ba)))))))) (q (q (q (q (q (q (q (w 0x1b0602e8a268d77 0x16aa361c05d106d 0x17454245ab80ba 0x3e02e800e8da3) (w 0x133236ac05d116d 0x17418e44cd80ba 0x1b7602e8c32863b 0xb2200ac05d0029)) (q (w 0x17440d42c980ba 0x1d3e02e8acc8dc7 0x2082098c05d0261 0x1744f8475f80ba) (w 0x1fd602e88188f07 0x2f823fcc05d1499 0x1742ff480780ba 0x1b3602e86cc8bff))) (q (q (w 0x3ea405c05d11fd 0x17453840fb80ba 0x205e02e8c469027 0x7ea40cc05d18cd) (w 0x1742f641fb80ba 0x206e02e8c208bdb 0x224a1b8c05d06e1 0x1744dd482180ba)) (q (w 0x20ee02e8a7c906f 0x3212421c05d14e5 0x174640484780ba 0x216602e8c7090af) (w 0x329a0e4c05d0391 0x174639485d80ba 0x181602e860490bf 0x28a2437c05d1235)))) (q (q (q (w 0x1744b4487f80ba 0x8e602e82389103 0x23209ac05d0269 0x1744b9408d80ba) (w 0x17602e855e9113 0xf4a2afc6670d85 0x287c1e848938caa 0x225c1e948a78b4e)) (q (w 0x225e2d380cf02e2 0x14de1be853713d9 0x1b12454c18b03b1 0x200245bc6690b8e) (w 0x101c3194801803a 0xae419f48c18802 0x23261408494918b 0x28e1d580a31255))) (q (q (w 0xfd436188610905 0x7d414048df8b72 0x1244474810e91c7 0x4ac2c98ae8821f) (w 0x23ce44f86c091d3 0xf8a47ac1a10da9 0x15bc16e48c5918a 0x1b3a47cca0707c6)) (q (w 0x19e419e46cf8646 0x223c4d84679888e 0x23da447c9430aae 0x60445c48f78b26) (w 0x23f61cd84e69173 0x111a47fc39b0881 0x126c3f149018736 0x245619283109207))))) (q (q (q (q (w 0xf5248dc4490921 0x76400a491d819e 0x248e102878c9243 0x98a4a6c6671461) (w 0x229a0e0c1c10376 0xafc44b48a7840a 0x253e3ae8492912f 0x16224abc39b07a9)) (q (w 0x13459142f185e2 0xcc2de404d8012 0x1e24410876892b3 0xe6c221495d9832) (w 0x140419189ec92bf 0x14d4057869a8647 0xb261cd82c892d3 0xf524b7c5b30f65))) (q (q (w 0x17ac36049738caa 0x25d620583548bd7 0x23a24bcc6450b55 0x164c283497f841e) (w 0xece0f883b28a0f 0x142c50249838356 0xa8c13f85a3032a 0x14ec5de49858542)) (q (w 0xcf417d898503c2 0x1b244c1875900c6 0x17a405786470c02 0x15024c2c3530d86) (w 0x26260fa82a3032a 0x16c44c2498d9406 0x30a44c2ca650f7e 0x164c4c182a30496)))) (q (q (q (w 0x25b44b58984931f 0x260c4c7853b0646 0x11244c685930b5e 0x2f0a4b6c7c10f4a) (w 0x25b437949858252 0x23cc4c5496d870e 0x23ce2d982a104fe 0x23ce47981e10bd9)) (q (w 0x1efc565856315a5 0x14d42d7832312d6 0x2bc35086c90a66 0xd4c3ca87430b56) (w 0x3ec3df498d8f7a 0xa84151827f04a6 0x1eec2c9898d03c2 0x1cac29287c111e6))) (q (q (w 0x1d741bc8c630752 0xca43f8844906a6 0x75c00a48f38f7a 0x75e0f081e50546) (w 0x94c49e84c90f7d 0xa84151827f0b42 0x168249ec7c10b66 0x9fc3df86d70ac6)) (q (w 0x1d0c0c6829f0b22 0x1f0449e85b30f2a 0x1b2429a84c70f7a 0x16cc2d580af0d42) (w 0x1ef437981d70f82 0xea422488f31622 0x16cc1a983bf078a 0x2320ebc7c10f7a)))))) (q (q (q (q (q (w 0xf140eb80511516 0x1f043de85b3077e 0x75c1bb896c83af 0x24f60f68b4e83af) (w 0xe1c0e588e30929 0x1c3c0ae87b511c7 0xa8c146872b04a2 0x25b630c81f71626)) (q (w 0x23cc24883eb0cfd 0x1444e380590132 0x16dc0c9823f10d2 0x1f044b687bd0f7e) (w 0x5743da869513ae 0x1c3c150828d0e56 0x18640f982a304a2 0x2c035809490d3))) (q (q (w 0x21a4095812900b2 0x1c3c0ae87b513ae 0xa3412881930e56 0x7cc34a82a10546) (w 0x13bc2d540958c32 0x1cac0a7887089df 0x1ed464386f302be 0xa345df4619812a)) (q (w 0x1145e2803110d3 0x314430c800b0086 0x321c379815f0e56 0x2c1230cc0950f6a) (w 0x6c01888950276 0x36c0a98157024e 0x57c643872b0c32 0x186604a86f30f6a)))) (q (q (q (w 0x6c09388e70061 0x186406d815702a6 0x21c4128802e90e3 0x49c49c8b3e805f) (w 0x55c1258b8290e3 0x1cac438803113c2 0x14017870f02b6 0x2aa2017c0950de6)) (q (w 0x186c572848d178e 0x10c01f8077011a 0x1f0400585b31752 0x1c3c0ad872b1802) (w 0x186404a86f311ce 0x63c64887bd005e 0x92e12582a30322 0x1e9440b897f0f75))) (q (q (w 0x4ac3de815500ee 0x2a5c00581e103ea 0x1f040ad870f116a 0x1444e1828d0e56) (w 0x254379824b0062 0x2c2c108402f805e 0x113c3e04095847a 0x92e2278484847b)) (q (w 0x1b6a30cc68f0b55 0x14342d986db815e 0x2256057866c902f 0x17a2473ca250de5) (w 0x1f042d984590ae6 0x2c13f88390e1e 0xa7c08b812b0e56 0x55459f89dd0f4a))))) (q (q (q (q (w 0x2894379806300be 0x1d643ca87430f6e 0x17e532803100b6 0x20842b9c5b30f81) (w 0x17c51286f303ca 0x326a02fc7590ede 0x1b2c05786c912a2 0x1c3e53284930892)) (q (w 0x1b5c1f582430cfd 0x2c440eb89410922 0xea40f285ed0f76 0x1d0c1bc860b0de6) (w 0x141a0ebc3530f2a 0x142c3dd819705f6 0x14cc2f681cd067a 0x17a430081e500c6))) (q (q (w 0x239c2d586450d42 0x1c3c1a981d70f4a 0x16ac350876f0062 0x1d64532805f0f72) (w 0x234a02fc7c10ae6 0x2ebc37941d7889e 0x1f04057866d144a 0xbc02f87b50b76)) (q (w 0xdb4243405f94ca 0x1efc22c80fa8a0f 0xa6414686950e56 0x299401889c304fe) (w 0x1d7a02fc7c100be 0x60449642998572 0x55c4c281528d43 0xc411680c5117e)))) (q (q (q (w 0x1aec433805f0ede 0xa8c0e188a08e1f 0x1c3e02f870f047e 0x1c3a395c0510061) (w 0x15ce018857300a2 0x762387cc1f093d 0xc402f81ab03d2 0x1a522b9c57302da)) (q (w 0x17e02f81c31142 0x1cac05786c9165d 0x16cc286805f0f7e 0x1eec4e1827f0f82) (w 0x1bc0ee405f8ae6 0x1cae52089088ae7 0xc41d981f10356 0x1aca3a1c05f0f7a))) (q (q (w 0x13d435b48a1848a 0x127c02f87bd15b6 0x13d601884a10b26 0x1efc3b285b10db5) (w 0x9fc35b86cb0a16 0x1ef43a18a6509ea 0x13d63e0849f00be 0xe1c3da823d0fe9)) (q (w 0x299402f87bd005e 0x1fd235bc74306a6 0xd4c01787b5089e 0x9b4268857e8db7) (w 0x103c0cb8765048a 0x19742c98509081a 0x18b415787bb0d0a 0x27141d482fd0606))))))) (q (q (q (q (q (w 0x1edc3e086db08fa 0x2bc35c87bd0f2a 0xcfc172833d05f6 0x1b0c32386f300c6) (w 0x1ee2172c7a506a6 0x65c13681d112ee 0x1eec2c985090a6e 0x1e9437980630606)) (q (w 0xb9437142fd85f6 0xcfc15c82fd0f6a 0x1adc3798063067a 0x17a436186010c8e) (w 0x1dbc01780310f4a 0x1d64532805f0f7a 0xc61a984f50e86 0x1fd41bb823d0f69))) (q (q (w 0xd4c3a18a65005e 0x1ef401883770f6a 0x1d942fb403180be 0x13840ca87bf053a) (w 0x150c28585450f82 0x17c0fa87bc847b 0xc402f87bd047a 0x1d0c53280af0d92)) (q (w 0x8f605786b88063 0x1f042d88c290f7d 0xc602f87bd0062 0x9da02fc30309dd) (w 0x1df213bc279147a 0x1da213cc77b0b62 0xa5a172c0b300a2 0xd2214bca49064a)))) (q (q (q (w 0x139433a42fd864a 0x18ca206c1cf03a2 0x1da2207c3ed07e6 0x9fc0cb826b1086) (w 0x25e433b44d1822e 0x1dd42b4877a89c3 0x13be3ad84c089cb 0x55c27ac1e911a1)) (q (w 0x20435145378102 0x197629b88328bef 0x276a33bc9db10a9 0x17dc0d6800b0102) (w 0x2040aa85370cba 0x13d44ee8b7c8cbb 0x13445e446b782ae 0x13460f482a10546))) (q (q (w 0x1a7a36dc69504f1 0x1b6c268469f8aae 0x224c36144d183d2 0x1a7c3be46f3857e) (w 0x1a7e13c877b0736 0x201a3a1c28501f5 0x142c3618bbb0c8e 0x65c0e9877700be)) (q (w 0x1a7c3b4827d11ee 0x19743b685ad04f2 0x1bc375805b0e46 0x3940188b7105ca) (w 0x1d400584d102a6 0x1b6a34fc6b700f6 0x19143618a951216 0x1db417286530caa))))) (q (w 0x1dd415f89570cba 0x394018869f0ad2 0x19743b68153018a 0x1ec03a800b00b6) (w 0x268c4d10d6e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725388294),(7,8296332496021207130562548075782162),(10,11677450286),(23,14362001441),(24,14362787926),(38,9224286370395684290699),(39,386577386038278515699086004265310388101126),(40,12550848575),(46,38690090848697359413002288),(47,4722852930458575421482),(48,673463562802440916150167601159),(52,74962034905761082764812440),(54,262473514573395310948597170186),(70,16644497536),(72,837755300987248698),(74,132506251927705),(78,8195009592078263245186414760263714),(81,16617236416925606785221221818539524102),(87,27717009470),(89,516155),(90,15089999666575976005666),(91,614090803336724210853124178064),(92,3122240455364105195389349438561857214248787978),(95,113808983597131),(96,6936682921528885657740),(102,702640713217318928),(107,1540145),(110,1396217599444344887),(112,1253521),(115,129206576603275),(116,9150548933144977547322),(118,16107184249),(119,8670983143871089336523),(125,563016480049315900),(128,247607957310063223078939344902),(129,12766200854577834328090),(135,8302007695911230292104),(136,8633760840166997958711),(150,16644964481),(152,4612194984016132833342),(153,1433753),(154,126035239624321693385457746),(156,72846451614926928132833487),(160,995414277253963912),(161,128658364358863),(163,120958829699220),(164,9150598488137800417432),(165,8117522258917835604108),(167,86321931640974),(181,1819509228529090594),(187,1108012517094514895),(189,114861530230040104836759632),(190,116008879775878),(191,113809789468807),(193,927837190817448070),(210,10994520702001000833034),(211,2150098843603310626698781677142022),(212,102816082411659),(215,118211392782471),(216,12483674283),(218,1053944579198673062),(224,1414190210337841178),(227,1085491220087242909),(228,614090803520804295285504720952),(229,132506252443793),(235,12987070839973862826016),(243,123709018439833),(253,4722848401019082522671),(257,14430101639),(261,14429593735),(262,8855495627750747005067),(264,132506252443801),(267,1612347497450889254),(269,1819518574713471015),(272,38689205292380284388638749),(280,15034196169),(281,96768768655499),(282,2039991),(283,100949475365900790123339790),(284,188030850195478),(285,8855446057364291846193),(286,25301090366),(292,30225248662413102389936152),(293,12987084357369814777888),(294,118211392716938),(295,1126029114626752651),(299,1121531562716496025),(301,123160135016604),(302,767614100543960663900710682638),(303,1414163272303001642),(304,1414163272303001626),(305,1414163272302936090),(306,1414162721943142426),(307,15100256345),(308,441401147832811542),(310,38689426536200734379425806),(312,1035913683047768091),(313,9076640353613826449550),(315,9224425982534224330926),(316,136351656714294),(320,1085489020795486384),(328,8265069165717538734161),(329,1711436585998180381),(331,70730646945142892467445960),(332,7342380660919489773606),(342,316949224343182217754622492704),(343,14794739153262386675778),(350,247614305056168015007240699910),(354,9150593984536695742522),(355,487301631484064890391735115939970007236679),(356,103375185313602399407554632),(357,1085470876503556112),(358,123709555277981),(359,1040449725651321031),(360,16175046861),(362,9187586566722546360546),(370,12214329398),(373,13208332681419164295238),(375,136905708413144),(376,616568497505072731240250622158),(377,136905708150985),(380,1974425),(382,995409880751382726),(384,8486466127797655748697),(389,12175328513094859710491),(396,1630361895557636173),(398,1504253408134668358),(400,36271648864101102147436578),(401,9224435015574619824334),(403,16712122584),(410,9150639029324163661929),(413,1504246261309063238),(414,1504246261309063182),(415,1504246261309030414),(416,1504245711217672206),(417,8486322008206566809616),(418,1080992568462647392),(421,936862535235256395),(426,856684733725530249477381898246),(432,13577366650333038387277),(434,122407908650548009959440401),(437,1414234198319259698),(440,4722645732437975711782),(442,1612398074985767010),(448,4722830402015615115326),(450,123709555286161),(462,247614305056154502556540813318),(465,109412398870107954765848623),(473,16174669994),(474,124523639479311455545344020),(475,136904633532432),(477,2007251),(478,534855083633868990706883903631),(480,13624287371),(483,13356005721448725102671),(487,1540279456911474758),(488,1540279456911474710),(489,1540279456911376406),(490,1540278906820018198),(491,14429921343),(492,136904970133691),(493,119310837670039),(495,9150666050929376960608),(518,6125881982250684735367682497757198),(519,123314123386405015691821122),(520,2434136767347830231678982132613144),(523,136903762043084),(524,121510599155912),(528,74357498236005668777279694),(537,11585037196439035723823),(538,14020592919508079771708),(539,118210050629785),(541,83571004842008),(542,1666390692912095282),(544,190221686292554),(545,190221686292506),(546,190221686226970),(547,190221015138330),(554,102265051635847),(557,123315045737123898500644930),(558,122408351372412926619615298),(563,74357424403987330082914504),(564,18777556488058129388781529378379366434),(565,15034196124),(566,12987016787981636993041),(568,563013731605790780),(569,7140022261010309280738903891566624),(570,12987052816778924777545),(571,8855473083357954695207),(572,16107962497),(573,38689574294818503111663663),(577,12987084341976316444752),(578,12987084341976316444704),(579,12987084341976316379168),(580,12987084341976047943712),(581,1008923972597653593),(587,8892389116998885998797),(590,194620672491619),(602,108202698242195238399959087),(605,12550791307),(614,114860719424489438734409757),(616,1112489175263969334),(617,1621361843598311496),(619,1085496168560730313),(620,132506856513712),(621,1228827),(623,1121531563320475849),(624,38689574294818503178969150),(626,1112489171572539446),(627,576511335341735962),(631,8523413684432995139726),(634,11745288327),(635,13892796561),(637,16846184619),(643,106390195001530327400448017),(653,4237315833064222388369022851401518292576829506),(654,4103505916690493054526937070523963172245274690),(655,13429788193594314162220),(667,13892968583),(670,102265051529354),(671,8892375600151817486536),(676,16617114724944771758837143642447208454),(678,1532061),(680,37480832969660159670714402),(687,23287824446),(690,112443752373287389384835154),(694,14429667463),(696,118209245290641),(697,96768768655505),(700,963870386017124486),(701,63145794043468081231188187460934246448),(705,15503581354),(706,74357424403987879972946120),(707,13892722715),(709,1008923428546789520),(716,62481180045575623294736281731837919280),(722,563016477834625053),(724,1040455223813529757),(725,28455206974),(734,14351864145614343323654),(735,8486466158039661658246),(736,14942159955973048975366),(737,1747451634491162658),(738,1842027226665943074),(739,3547451),(740,14832787611),(741,136905708437720),(742,2810167),(743,14429569159),(744,129204361674891),(746,3514641),(747,8855473062466562695215),(748,136904298438801),(751,1908920),(752,3514653),(753,3547421),(754,1117019159747502185),(755,136904298954897),(756,28992077886),(757,576524529481269298),(758,4612194984014522073136),(759,30225285546890752019488778),(761,1693423836756484184),(762,1085496168627699915),(763,13892968618),(764,7600743172038122463310),(765,1121528813467705501),(766,4722803382616941117472),(767,198094285300995605387404460046),(768,3547439),(769,648580475258642513),(770,871584748658467005222938746912),(771,11745312914),(773,123709286916303),(776,3547447),(777,11745337483),(778,32340979549718945017839630),(779,75566534713553545852207242),(780,24361566270),(781,136904298856605),(783,118207299043466),(784,3350845),(785,3187043),(786,135254427492505),(787,3187015),(788,1058460275534569670),(789,14647165200672710262850),(790,14942313105852063088706),(791,8892375581457703624870),(792,563003285641347104),(793,15052993570294320398402),(794,27808503850348464511860761),(795,616566986015756824574745510095),(796,1062978719843836074),(797,3187019),(798,114852675792889122365546525),(799,102814606057614),(800,136905708282071),(801,9150666047630171045977),(802,3481935),(803,3514703),(805,122408203798455938494070850),(806,100949475365906288218857486),(808,38689205310397983312052246),(810,3514711),(813,1666400589724704818),(814,1695919),(815,12550856851),(816,114363102478407),(818,12550561934),(819,3514715),(821,1108003719926718487),(823,828748103611990154),(824,6862873421734660751393),(825,11142315338119512449051),(826,8855274904080005603375),(827,113811198730382),(828,3025626359494231670798),(831,563016479780880440),(832,3449191),(833,24830951459),(835,9224435015573008933003),(836,4722645736836559159318),(837,3416427),(838,136347495702621),(839,3481963),(842,2039984),(843,262473514573408822846990909467),(844,74357461319992925412966534),(846,38690090731581227435180057),(848,1040445325121503367),(849,11745443982),(850,1053969871657287846),(851,118210050474118),(852,10335928343),(853,6789104464789691842696),(854,13208332681418425950255),(855,972895731106103431),(857,4722911482202137542712),(861,28186771518),(862,8670987641421523443850),(863,1040449725315760270),(864,27918336062),(865,28723642430),(866,1414199006430904349),(867,113809789436038),(869,2040039),(870,4722929496601989447742),(871,114912589373578),(872,38690090862199362336251929),(873,4169401060405654708286),(874,576493191252230170),(875,61147023406922231373257586619848196130),(876,132506856136880),(877,100067370344502),(878,27717009467),(879,8671005660219421343883),(880,1630361895893065770),(881,4722803380417380991008),(884,9224430507025579335855),(889,38689426653311919024750614),(903,129207851507887),(912,1040445325188653191),(917,16175153328),(925,1130531065322496166),(929,4612231004563995844637),(935,1558296054108479517),(939,12618581870388051640342),(942,123709286916241),(943,4722848424659320815654),(944,14832705692),(961,576524530555174974),(1014,8264925050529462878257),(1015,100949475365906288218857546),(1016,14832836817),(1017,1053956125748215946),(1018,4722803382616404246560),(1019,153521491862228812826698629134),(1020,4464634545523806371902),(1021,9150621011629736509529),(1022,9150666047626010296409),(1023,114363102445713),(1024,135254359793799),(1025,936862535571259531),(1026,309521584144435491191459954722),(1027,100953939941889616323723278),(1028,3481903),(1029,12483674158),(1030,13577312604388730871887),(1031,8523368657784717525126),(1032,128656753508527),(1033,576493741612089370),(1034,1080977169931051089),(1035,4612208498113751007292),(1036,7708172342585058639872488351555610),(1037,4612122918174683807776),(1038,8855473062466563088465),(1039,3481959),(1040,4722830383871055749134),(1041,8486479672687237652682),(1042,9076770979996071747719),(1043,119311240405195),(1044,1058448728581857422),(1045,1108004270018576467),(1046,9150521906047507890285),(1047,1058448728514674830),(1048,91277699689437103546294314),(1050,1080949679992873053),(1051,255041945181199821217651351566),(1052,13892788359),(1053,4722803374368858832922),(1054,11142315338119512449038),(1055,1108003719860527254),(1056,1040449725315334286),(1057,576493741612023834),(1058,16174743727),(1059,7140022261010161706786314215194656),(1060,132506252411087),(1061,16779108567),(1062,14429667481),(1063,14429659278),(1064,4612231001815283851289),(1065,84672663699510),(1066,13892968602),(1067,7140022271288023457899419850735648),(1068,576493741612130330),(1069,11745247375),(1070,38690090848697359949873208),(1071,38690238436166247341850686),(1072,3514721),(1073,1974456),(1074,132506252411081),(1075,3449143),(1076,6899902032168579448978),(1077,3416379),(1078,7627077366491404415415201427030088),(1079,4722911475605067776056),(1080,12550643847),(1081,10537361542),(1082,12483756188),(1083,72539681625894416395173932),(1084,1040449725382910154),(1085,8264798949191549976654),(1086,113809252540550),(1087,38690238350584107506073629),(1088,4868288383326301830103629057163326),(1089,15101141148),(1090,8486430115490425069607),(1091,9113700496934939041888),(1092,38689795628726339617931296),(1093,9076770979992514510995),(1094,3449175),(1095,38690238458669948404441110),(1096,16779256023),(1098,23690477630),(1099,21435890738124688538264389997746659342),(1100,2810191),(1101,2089335797133173826439968242941962),(1102,9150593984536427307062),(1103,3416445),(1104,38690090862199910749888537),(1105,13892821131),(1106,13893066891),(1107,319415129713762429200075513878),(1108,128104917229738),(1109,6899902018972895789110),(1110,103365838463119),(1111,14315123807345938333762),(1112,11745312907),(1113,10336018579),(1114,12550611091),(1115,1562817794134130717),(1116,8523238031402606968974),(1117,12550627462),(1118,1058448728581857446),(1119,102816082477195),(1120,123314123386405014953541657),(1121,113811198787734),(1122,827009236169939003693645553678),(1123,18136064257745605194104854),(1124,1085491220087177392),(1125,1414163272303042586),(1126,15033663581),(1127,3383631),(1128,96768768532615),(1129,12987016787981905813536),(1130,3416411),(1131,2842967),(1132,414379550068752410),(1133,113811198918795),(1134,16644833409),(1135,4464548965584940433470),(1136,131951596937240),(1137,16175079569),(1138,123708951339206),(1140,129205167079563),(1141,1053965465020031072),(1142,9150404798711757217846),(1143,128655344214191),(1144,16108069073),(1146,4722848400468722704410),(1147,1058448728716075162),(1148,534855084482648927517243785350),(1149,127008761372879),(1150,576511335677280282),(1151,190221686333514),(1152,190221350682650),(1153,1117021358502240355),(1154,3449203),(1155,4280036471257505914906),(1156,132506856521904),(1158,8634008580482332213386),(1159,1053956125546889354),(1160,123709488234700),(1161,41377211416037468693662091008738115606),(1162,121509860958346),(1163,968387732895285383),(1164,10537320595),(1165,15101263965),(1166,12617964804669589348377),(1167,14429642890),(1168,792727004046147630),(1169,1080966172666945587),(1170,14429937811),(1171,75566497644411818020651146),(1172,1666395639640449079),(1173,2028448957264014187361744988487686),(1175,264949393987766175309473398790),(1176,13872528070708245995576),(1177,13892763783),(1178,8892375592454631850127),(1179,3416435),(1181,16711606449),(1182,132506654728362),(1183,91277847263391892178780174),(1185,1540297598852866070),(1186,936862532081139847),(1187,1666400589724663858),(1188,8633913992245169733770),(1189,1396148323836420118),(1190,1932103070188691482),(1191,123709823811729),(1193,1121520017106133149),(1194,1126029114626760843),(1195,188022327394326),(1196,117570471080877648846643206),(1197,111225640025575111036100625),(1198,6125867125761287662362824324538382),(1199,190221686333466),(1200,4722722307926835838990),(1201,136905774252086),(1202,1666385743700254775),(1203,11476877451),(1204,4722875446807511941168),(1205,16712130787),(1207,113258355630158),(1208,8633913992245169840270),(1209,1932092074401251350),(1210,57491565236875469790014392609678761990),(1212,22482518078),(1213,96217603424391),(1214,1062978720112394410),(1215,1058448728984273035),(1216,15200693644017212915800),(1217,132506923262127),(1219,1630361895557521450),(1220,1974508),(1221,14020088508102268911676),(1224,74357424376962983069401222),(1225,13577366650333239574576),(1226,114363102478481),(1229,16175169744),(1230,123709622509772),(1231,136904298930380),(1232,995414828620832910),(1233,136901748301977),(1235,74357092340076004570103943),(1236,136904701575321),(1237,1108004270018576531),(1238,11208343687),(1241,91276814245717717129936913),(1242,837755303000948879),(1243,221207),(1246,114358941237388),(1247,114358941221003),(1249,188),(1250,132506252378321),(1251,10335953035),(1254,4722848412015541075982),(1255,1108003719121911954),(1257,16510541959),(1258,15101264077),(1259,1117016417008984216),(1262,1204366),(1263,15101296841),(1268,1008919573410086987),(1271,12215238719),(1273,123709823754385),(1277,4722848418612812308542),(1278,563003285238792254),(1279,16577749207),(1280,247613398214211335395356065798),(1281,15906717917),(1282,16175169768),(1283,1108004270019068057),(1284,13356005721448725102666),(1285,1121530463204991160),(1286,123709622419609),(1287,1085496168627806416),(1289,74357461319992925412966543),(1290,1558314197057093658),(1291,114363102093451),(1293,13892763793),(1294,188022394642502),(1296,12618009843415447429145),(1297,12987052816778052313120),(1298,1507473),(1301,96768768688143),(1302,2454431560583041301546289728946210),(1303,8855364996965891448886),(1304,1558304301116940314),(1308,8633913996085943459883),(1311,1441849),(1313,16174940336),(1315,74357424381469331744735432),(1316,8486466158589753508040),(1319,13208413754460270772294),(1322,136904701657304),(1324,16711549081),(1325,1121520016837714127),(1326,9076838540037728886919),(1328,135255434215622),(1331,71032878418060948539039944),(1332,14429692051),(1334,32342566118349514568499279),(1341,13355929156955920621615),(1343,2007261),(1344,1040450275608510671),(1345,1121531561978298552),(1347,1228939),(1350,123709555384477),(1353,1163291),(1354,12322888959833724805134),(1355,1441945),(1356,1053956675907190982),(1357,12617973809),(1359,1121523865061097589),(1360,13355827335),(1361,1121530462130864305),(1362,16617114724944771795730637837180223498),(1363,120956816359563),(1364,8117522241875204046988),(1365,123708816728209),(1366,128654538793103),(1367,8855378519866314449039),(1369,15101264025),(1370,1253425),(1371,1121531562716504248),(1372,9224453029973129404618),(1373,2039996),(1374,1035927977034801206),(1375,499761),(1376,61),(1377,16779256039),(1378,1013429227197423769),(1380,1504261104783188038),(1381,2535600816102142132265419658395682),(1386,114852675792886373922201692),(1387,1540153),(1389,1126003273486483626),(1391,13208332681419566997542),(1393,1108004270018027591),(1395,132506856431824),(1398,14228807831),(1399,9224218816400871252138),(1400,1163287),(1401,2028456387322359833842423351623686),(1402,247614305093061503154592694290),(1403,203426093613138),(1404,11745411214),(1406,1116992771535577142),(1407,1121531561978298581),(1412,1253437),(1413,123709890822301),(1414,309519165997517732023196090402),(1415,1666400589724794962),(1416,16510705851),(1417,16174776465),(1418,203416228519986),(1419,132506722107537),(1420,222108463186019),(1421,16174743697),(1422,129207046201527),(1423,132505110978665),(1424,1040450275608019079),(1425,9224214310052061986962),(1426,127008090284167),(1427,132506252443860),(1430,1085495067505197165),(1432,132506252443863),(1433,132502896591014),(1434,135254360334537),(1435,9187564045425740357849),(1436,136905708339416),(1437,1261583),(1438,1121531563520761913),(1439,12550643854),(1440,9150548930945954291766),(1442,1121528813870358744),(1443,9113750042583590322314),(1444,15101190289),(1446,1612416766616059942),(1447,127005405601962),(1448,1507503),(1449,132505983910093),(1450,6715258919705907961910),(1451,66498447057536491931697290),(1452,203417436569687),(1453,94909827478753528008081455),(1454,136904298856652),(1455,936862532349649030),(1456,1117015863091470423),(1457,1896072624640639014),(1458,1666385744035799095),(1459,1117015867252736089),(1461,15975159617400802197518),(1462,9224214310052397531275),(1464,98416425255046),(1465,963870386017198219),(1466,1053944579131400334),(1467,114852675792886373519163437),(1468,11812593806),(1471,1396148323836420134),(1474,12483690652),(1475,8486511180284925698087),(1476,128649974784093),(1477,1013431426220679325),(1478,123709555335325),(1479,10268893322),(1480,1013429227062796441),(1481,1228815),(1482,136905708175544),(1483,1013429227130282184),(1484,1013431426153570446),(1486,1507495),(1487,1085496167889502393),(1488,1121520017039106255),(1491,13893197963),(1492,10537255051),(1494,1126031864010391722),(1495,12987070839973862440977),(1496,12550643862),(1497,12322934001327489499150),(1498,163425616307353245215308726278),(1499,11745280135),(1500,11745304711),(1503,6936818044912077586578),(1504,842269349062525062),(1509,7896134288640320413774),(1510,1085495068646342832),(1511,247607957310063223079140941863),(1512,14942159969718018203654),(1513,10469777501),(1514,1008891537675518010),(1515,102814740267142),(1516,123709555376284),(1517,9150287705671201398812),(1518,1008908581582118970),(1519,1053944579131490446),(1521,9799082127),(1522,79172958330896),(1524,8634085150470546735193),(1526,1013430877001801935),(1527,188022394642454),(1528,10268844167),(1530,1053956125547159690),(1532,100949106403997718168330257),(1533,1013431426757615773),(1534,1035941172315086919),(1535,1080993118353318058),(1536,12282208403),(1537,11745280145),(1541,499769),(1545,16510697658),(1547,13208413754460539248710),(1549,113643749955257346237980728),(1551,129208119943343),(1553,100065759191064),(1554,136904298914000),(1556,2040049),(1557,96768768655403),(1558,96768767647783),(1560,702645114417979425),(1562,9150620988537844391975),(1563,13208350699117684908079),(1564,132506855604330),(1565,8634112112688173015079),(1567,109412398870107956040917039),(1569,12617900177),(1570,113261912113215),(1573,1396207697665654839),(1574,16778748061),(1575,123617129618052973334986786),(1576,10537345171),(1577,128650914431082),(1578,1914089222441812010),(1581,10537279627),(1582,6774785364839402055363476773617711),(1583,123709555335313),(1584,1013428677441200273),(1585,123709554925713),(1586,11437733509854981972018),(1588,132506252337328),(1589,136905372737756),(1591,123709823328401),(1594,2039983),(1595,16107184225),(1601,9150422813660022513722),(1604,1116976278793887833),(1606,2039953),(1607,963853891463290969),(1608,1974455),(1609,8486186877131357364311),(1611,684626314707836961),(1612,8855139800492855271457),(1615,1053944575707963435),(1618,9076838534540707881110),(1620,16175153383),(1621,8855401009271242760281),(1623,7896044216647773003834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521673 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5411f888f0ef5 0x1df40f486db0546 0xc45c78707018a 0x22c4005815301ca) (w 0x51234fc15500f6 0x1ade5ab8493065a 0xf544a182bf09c9 0x2aec13c44e58736)) (q (w 0x171c131827f0d76 0x65c2728657111a 0x3ac011803103be 0x2ee40ab8707018a) (w 0x1a7c08b887300f6 0xb9432e876d0ed2 0x16b42688c4d09a2 0x139603d85ce89a3))) (q (q (w 0x22ba34fc5570d99 0xf4a1b4c36306d2 0x11143de8663111a 0xfac224812d083a) (w 0x26843d78339066e 0x124c24a80c5022e 0x16c1a9815702aa 0x1b6e30d812c866f)) (q (w 0x1d6624a841d0259 0x1cee2b4873b0b5d 0x1f6c41188970f5d 0x24ec3b187790e76) (w 0x7a40c8887503c2 0x1ef41298695030e 0x1c6436d875907d6 0x12544cf8325085e)))) (q (q (q (w 0xcdc1a9812d0926 0xa242e143378f92 0x20ac22145c3850e 0x186427846db8b5a) (w 0x18661bc899489e3 0x1b523acc27f01f5 0x91437e46d5840a 0x13ac3ce475b8dca)) (q (w 0x32923b1c2a70556 0x61c41747658ade 0x1b3a0edc1ab03b6 0x1fc414046cf808e) (w 0x1dbe5b186ba8503 0x1eb43d5843d0f49 0x1efe47587c48f4b 0x255a411c3f70dc9))) (q (q (w 0x32ac3e4482b857e 0x144628885ee9067 0x1f222f7c83317dd 0x18e240ac8150522) (w 0x7bc15146398356 0x20cc1ad8bca90eb 0x1db4305861a911f 0xfdc06783d29127)) (q (w 0x239e10f8050912f 0x311233bc0810ced 0x1d4a32ec21f0cba 0x87c14a865d00a2) (w 0x8d4046465d8166 0x197632e82e50b4e 0x1eba3a9c99f0b1d 0x16c43d848eb92de))))) (q (q (q (q (w 0x8d4096808c91e7 0x10f43ed408d9922 0xfd424242358fc2 0x24b61fa87e29217) (w 0x1ba224bc2b5092d 0xa5441846e98b26 0x141e2dd85069063 0x18f2125c5b50495)) (q (w 0xddc09c463d8b62 0xab62dc82ac8273 0x132159c2b308cd 0x16cc42f404b8096) (w 0x1762db805c809b 0x23e216ac56905a9 0xaa4051446781be 0x217e004897e8147))) (q (q (w 0x7222ccc5b70b31 0x94c09640ed81da 0x21762db885c8393 0x1a7a136c29504d9) (w 0x16ec444469f8b62 0x3b62bb80ec9113 0x2dda47cc0db12f5 0x47439649398506)) (q (w 0x25060318a949277 0x254637f85b10df9 0x25b63c785b10f21 0x1cd2060c03f0181) (w 0xf4a4b7c7390b66 0x18c5fe82371132 0x16cc37f87c10fbe 0x1fb44d947c18666)))) (q (q (q (w 0x25e411b47ed8dea 0x1f143df876e846f 0x1b3e367897c8edf 0x1224243844f191d) (w 0x61c26c49778792 0x225644a885689b3 0xa4619e8bb30521 0xf3a4bdc44f0f65)) (q (w 0x2e5c62f497f857e 0x261644183790c32 0x173611785cd07a9 0x14fe1df87f10a7d) (w 0x2bfa4c6c08d0061 0xd6c3c6498f877e 0x1ebc41b87da932b 0x205e2ab8816932f))) (q (q (w 0x2aac488899d18c1 0x182c40188789333 0x200e1698a810772 0x14fe26a853f1689) (w 0x1b422d2c2050b49 0x79441b46d18736 0x11a43f1483780c6 0x1324265874d0f42)) (q (w 0x11a629a8533094a 0xe6c3a788d707a9 0x157e2af8a3091af 0x305a4d2c3030679) (w 0x68442149af857e 0x26ce24e87829363 0x1ef24dcc0ad074d 0x2340284235846a)))))) (q (q (q (q (q (w 0xd3c023880e9377 0x20962b7882510f2 0x13aa163c2c70961 0x1b3218fc317063e) (w 0x126c3c445b58b6a 0x2af43bb49c18f16 0x272e1fa86e29393 0x14224e8c1a11061)) (q (w 0x124a284c5ad13fe 0xb0c49549d99616 0xe841cb89870072 0x28c41a0831f05c6) (w 0xc0c4d289fb0936 0x199c2d5868f0c8a 0x16c427431f8d86 0x204c5e78842930f))) (q (q (w 0x278621584de93b7 0x237a4f1c5571251 0x58437149e5889e 0x131c1ba49e786ba) (w 0x128c5ac87b686eb 0x196c37f44a38952 0x19541e8465b8dfa 0x251600e89448f6f)) (q (w 0x6a2343c30f0d0d 0x199c222407980f2 0x11160ca84be8353 0x19b424185290d3d) (w 0x84c04e49eb815e 0x23462787228427 0x1c7c39787250506 0x27c65e9872c93db)))) (q (q (q (w 0x306c56582150139 0x14642ab85b70afe 0x27b412c828a813b 0x18b4310809d0432) (w 0x241428c85170c66 0x1cbc35d80fb0d3e 0x1342db87270e3e 0x2bc35c809d8aae)) (q (w 0x1cdc2db83ff080a 0x260210ac9f10e5a 0x27c410a80af13d6 0x1cdc2ab85b70e5a) (w 0x12741cb8782842b 0x146456585c50cfa 0x1cbc07d869f0432 0x1342db87270e3e))) (q (q (w 0x16dc2c0857d0aae 0x16dc11e85570ff2 0x8fc54d404d8e6e 0x133c174857f0a6a) (w 0x2f6211ec27f0b6e 0x1ae411e809d0752 0xfac05780fb0d36 0x1cdc2ab85b7009a)) (q (w 0x114c565404d842a 0x2a6a04ec7270e3e 0x2742cf853304fe 0x19fc2be823f0486) (w 0x124424983eb06a6 0x1b2435c869b0892 0x1c8c2ab85b7015e 0x1cdc0268215011a))))) (q (q (q (q (w 0x124c5628490809b 0x8561cd88a6813b 0x280433d855d1365 0x8f618283030b82) (w 0xf52145cc930f89 0x178c446813701ea 0x236422186690cc6 0x2344f740f58736)) (q (w 0x216c092861e826f 0x2a182ca690c0e 0x216c2e786a3035a 0x7bc0378b788abb) (w 0x171642887088b03 0x1da41eb82510062 0x2d444dd80b3011a 0x4dc4dd80b30f1e))) (q (q (w 0x4da2f1c13718ea 0x2d4409b460798ea 0xc42e28768826f 0x944059878f07ae) (w 0x4de09b8607011a 0x1e9a014c02900c1 0xa8a030c7c70abe 0x47439b43d791de)) (q (w 0x114c1c889fa8abf 0x64455b43918bc6 0x181e2d8887e8b8b 0x1a22310c42f1565) (w 0x2f3c4ed86639816 0x17a430081cd039e 0x8fc4ed822c8cd3 0x78415082a304fe)))) (q (q (q (w 0x19a62f486110cd2 0x13ba38fc8c90925 0x604350835109fa 0x20ba03fc07f05ae) (w 0x8b216bc023003a 0x62c0da44ef848a 0x1ba40c5893489fb 0x18a2374c8bd1052)) (q (w 0x269c407462986de 0x2444248838b1006 0xa040e34727933a 0x1cbe2ba85ae8503) (w 0x55229cc5391151 0xe642a940c18182 0x1a4c2de862b0402 0x14ac28f85510d22))) (q (q (w 0xb9c01b8013037e 0x180410b81d106e2 0x24dc2d5881f0bd2 0x126c278831b0d82) (w 0x1c6c21d87f8806f 0xfac18688790e2a 0x1c3432e841d133a 0x207c3308a4e8403)) (q (w 0x182c32e85b70b56 0x107438d84150e1a 0x8640dc8a2c85cf 0x1a3c2be859f09da) (w 0x16ac1d586b90d92 0x19fc34f8783015e 0x1c7428585570b62 0xc5438587031336))))))) (q (q (q (q (q (q (w 0x6e638a849b0e36 0x11a40f081c51241 0x65c0dd816d05c6 0x13c42598a4f09d6) (w 0x1a6c40f868f058e 0x16ac2ad855905f6 0x13243fc82e7015e 0x126c0dc87190b6e)) (q (w 0xfac1e487130e2a 0x267418a841d0e36 0x1054386860b0cba 0x6e638681430e2e) (w 0x1c620ddc2d10271 0x182c0dc81bb0402 0x6e620a899d0e1a 0x1c742ab85e30ff1))) (q (q (w 0x1c541f5871b0377 0x14844cd41c5883a 0x26740e28719138a 0x164c42541c5882a) (w 0x80436e87088403 0x155c2d8857d0d72 0x107438d83eb0e3a 0x7144ce8497098e)) (q (w 0x2b2c31682128433 0x16842cf84530a32 0x1c4c38587031816 0x241405786c90aae) (w 0x15f426785b70d76 0x155c33f80af0d72 0x138c4ce831507d6 0x1c6c2db81c50956)))) (q (q (q (w 0x1c7410c8719083a 0x2cc10087088427 0x1c720e2c1c50426 0x2e4c4b042138bc6) (w 0x131c25e82b907b6 0xc0c05786b90afa 0x128438e85570b62 0xccc20e871b07d6)) (q (w 0x15bc0dc81c50e2e 0xfac0dd42198426 0x1c5420e871b0e32 0x7fc12441bb8432) (w 0x241449c854f040a 0x155c05786bb0d92 0x126c38e85b10cfe 0x1c6c38a87130e06))) (q (q (w 0x1c5c1f587090166 0x71620e8219038a 0x7c438280631041 0x926046870703c2) (w 0xa742a3827f0869 0x2c6c26386e50492 0x1ae4364823f0afa 0xfac4dd80af0d66)) (q (w 0x271410c87150372 0x16c40e284150376 0x155c20e871b0e3a 0x6e620e871b0e3a) (w 0xa8a0ddc5570e35 0x71658d86e50492 0x6e40e288490e19 0x1c6c38a871d0b62))))) (q (q (q (q (w 0x7c448441c5847e 0x16b414c83e68433 0x168422c87008493 0x92413b827f051a) (w 0x8a411681f9018a 0x131c10c870502e2 0x1ae436481c50afe 0x84c2f480af0c22)) (q (w 0x16c40dc808d0e0e 0x6ec38a87170e36 0x71c38041bb8e3a 0x123c29d8aee838b) (w 0x1b342cf844904fe 0x155c057850b0d92 0x6ac2d789ff0c72 0x164c38e85b10372))) (q (q (w 0xbec28442498426 0x18c136833d032e 0x1c341a983870dca 0x19140dc8139091e) (w 0xc8a09cc2130b56 0x20c40f0854306ee 0x16742858503032e 0x180436481390892)) (q (w 0x16c44ff85e9015e 0x16bc109871b0e3a 0x1c1458e87070b26 0x1c742ab871b0492) (w 0x4e638a81bb0e36 0x11242d082850389 0x2bc36484910372 0x1c6c38e85b10372)))) (q (q (q (w 0x155c09c87090166 0x124209cc71b0e3a 0x137c2c241bb8372 0x4e42b581b90376) (w 0x209209cc1b91092 0x12520ddc37705a6 0x25e456441c58372 0xa1458887088493)) (q (w 0xae4124871701f6 0x118c1dc870107c2 0x1c6c2d88b310892 0x4e40dd870d0ade) (w 0x7144e283530372 0x12420e2c71d0bc6 0x4e40e28277968a 0x126c1e341398372))) (q (q (w 0x164c4258714838b 0x17b429a87170992 0x1a6c07d8abf0b6e 0x11241a9871d015e) (w 0x84c0dc8491092a 0x1c6c09c87190b6e 0x15ac0dc83268533 0xe2a14cc299053b)) (q (w 0xb9e194856b166a 0xc362d982851025 0xdcc1b783790e4d 0x1c721b7c56f0272) (w 0x6e454687010b4a 0xa64384808d0e0e 0x130a1bcc29d0e36 0xbb417a883f18ca)))))) (q (q (q (q (q (w 0x27541c542f58ade 0x18441bc875d05ea 0x84c0dc82050bd2 0x1c6c2db82990e12) (w 0xdbc0468707053a 0x5217ac1390e32 0x79412f81891856 0xa8415186e504fe)) (q (w 0x171c10283790eba 0x23438382130bd2 0x1b7434d853503c2 0xd4c26482990e12) (w 0x1c6c2db82f50e2a 0x125409c8719053a 0x10e42f541398372 0x155c10280fb10b2))) (q (q (w 0x2dfc616825e8373 0x112c22688ae8427 0xa76534800a8533 0x1c6217ac20b18b6) (w 0x16e42dd871b1852 0x814331885886df 0x1c240468c230e0e 0x55c08b812b018a)) (q (w 0xdbc005806702aa 0x21621bcc20b0e22 0x2343838b1304fe 0xfac4624399823a) (w 0xd6c36188810c8e 0x2c438683990e32 0x55c0a9805b00e2 0xde449280e50e12)))) (q (q (q (w 0x234611870108a2 0x12fa1b7c71106de 0x91438a43798ad2 0x1de21cccc3502e2) (w 0x12121d5c719019e 0x1d5a066c46d019a 0x19421dcc711019e 0xf9e3e483ab106a)) (q (w 0x30e221ac57718a5 0x10e63f087e50b62 0x10e621c85b30fc9 0x5545b9801d0105) (w 0x3c221dc08d02a6 0x10ec22a81830152 0x2d4c5984469811a 0x1054096899d138a))) (q (q (w 0x2b9c096446d883a 0xa5c475448f891a 0x234018839b14da 0x16cc21c87db0892) (w 0x11f42d983370e76 0x11b4247842b091a 0x1f0452488ea852f 0x1df401880cf0fd2)) (q (w 0xa5c38e873b011a 0x61c0c881f30832 0x12341f582a31852 0x11b4247842b085e) (w 0x1b6214bc48f04a6 0x23aa247c12d03ea 0x18c4cb44b39742 0x12f619987790df6))))) (q (q (q (q (w 0x1f043be80cf0e39 0x147e04680310b66 0xc428f83370979 0x94c24744bd811a) (w 0x14ae46789a48a3f 0xe5419e889907a1 0x24bc298862d09d2 0xac120832102d6)) (q (w 0x1a6c014808f0172 0xc5429585d30bba 0x33c031835f02b6 0x1df438e86ff0ea6) (w 0x2342d987d70f46 0x15dc0d1819b02ca 0x11841ca83b48643 0x24bc07e802b10ee))) (q (q (w 0x66c2e98029011e 0x56c031879f0fa6 0x1bec031852a8053 0x2e412080288057) (w 0xeac18a802b0bba 0x1de438c83370df6 0x1fa415b87d30f3e 0x15a450585550642)) (q (w 0x7cc25984bd0956 0x68c0b2896f0322 0x23401883eb08fa 0x109c215842f03c2) (w 0x11b414b84391852 0x147c14f828d0546 0xa40fa812c8053 0x1eca014c51f0546)))) (q (q (q (w 0x7d4395402b91e6 0x15ac29f8584811f 0x275429189888173 0x72454140fd8052) (w 0x29fc551419b8922 0x68e09681c90546 0x90637f85b30df5 0x2343be85b30ef1)) (q (w 0xc860d18490852f 0x25b2014c02901fa 0x16cc3c681a11852 0x10e40d08029193e) (w 0x11e461488dc8053 0x16c438d40298052 0x16cc38e40fd8e3a 0xe562b58640866f))) (q (q (w 0x1f6a1dac5a70fed 0x9e221cc7df0b66 0x16c43ee4279811a 0x30a4247446d8fbe) (w 0x1f82247c1f50546 0x2892291c7e50b66 0xc0c291452b8392 0xeac06783368a47)) (q (w 0x159a19bc297011a 0x644248859108c6 0x17fa29fc2a30a63 0x123425980630a46) (w 0x78430d83530a7e 0x11e401485a70546 0x123c0e4848f025a 0x12f41378ac28053)))))))) (q (q (q (q (q (q (q (w 0x188463b88eb0876 0xa7c14782a303c2 0x2140e1851f0052 0x11e4096841d07d6) (w 0x1cec5244085891e 0x10742468419010a 0x6445ce8479025a 0xa414f828f0546)) (q (w 0x123c0d1848f0a3e 0x212014c0290ec2 0xa4248849314b6 0xa62478479025a) (w 0x4b40148c8d0481 0x16cc3c84029891e 0xe6c2e640858f1a 0x5c42d380cf057e))) (q (q (w 0x110a0d1c08d0062 0x11243988271116e 0xe6c4f08c6b1616 0x1d3c39442418fbe) (w 0x31ac33384490bf6 0x68c117860f0736 0x33c102824102e2 0x23401885ad0b4e)) (q (w 0x236407c80f48347 0x1c8c08e88d7050a 0x31ac15f84490bf6 0x68c3be876d0eea) (w 0x2c5a07ac08d0062 0x12d423484c7070e 0x17ec1ea8653103e 0x31ac067839b057e)))) (q (q (q (w 0x3d43b487810f12 0xc401485930386 0x2cdc13b40f5811a 0x18da07cc02909aa) (w 0x3e401480f506ee 0x21942c2849081eb 0x3e407a841d1092 0x94c5ca40f58b5a)) (q (w 0x16b407a819b084e 0x6642e0821a81eb 0x24a40b78121023e 0x9fc117826104be) (w 0xa7c30885c7126e 0x195c32781690556 0x8545f78269047e 0x25ba07cc2050b4e))) (q (q (w 0x163208fc11d0a7e 0x5c42aa84390ad2 0x9fc08f88c7120e 0x3e41f58205053e) (w 0x3e619b81c9052e 0xa8c0f0852b0979 0x23ac308822d047e 0x10ac5f78a670cae)) (q (w 0x5c419083eb084e 0xa5c23e85a70872 0xa44488031066e 0x21401483d9011a) (w 0x234448803101f2 0x2382042cc2901ea 0x972042c0851852 0x3d62d386010c22))))) (q (q (q (q (w 0x125207cc3870e3d 0x81c0d3411f87d6 0x2454025828e8243 0x23459885090502) (w 0x12e2d7871f06ee 0xa9416088cb0241 0xcfc0b3827909c6 0x73c0e8803d03c6)) (q (w 0x1924404886b067a 0x8b407a860d0c12 0xc421d80cf022e 0x9e40e1808d0b4e) (w 0xd4c151823f01fa 0x1c7c1bb802b00c6 0x4b40fa80f912a2 0x15b201ec0850052))) (q (q (w 0x2494025800b04d6 0xa04147859311d2 0xa40fc803d1662 0x9fc042812d03ea) (w 0x14242618584807b 0x2c52025cb31082a 0xafc23684c10932 0xbec15c804b0062)) (q (w 0x191449b833d067e 0xed43068609032e 0x2342d3803d0452 0x6540c4823f04f2) (w 0x27141c183530546 0x1c7c1bb802b00c6 0x4b40fa80f912a2 0x2c5201ec0850052)))) (q (q (q (w 0x169c1158609126e 0x16c43ea404b84f2 0x22644ab40f58fae 0x81c0254121867e) (w 0xaec2608a010932 0xe6c33c81210572 0x9e407e80cf01ea 0x234018843b022e)) (q (w 0xd4c0c4823f0386 0x27141d482a3032a 0x1c7c1bb802b00c6 0x4b40fa80f912a2) (w 0x5c4236816f02c6 0xae0428279007a 0x212c2b784f3097d 0xf40b8846d0056))) (q (q (w 0xa8c0c481950a82 0x4b40fa802904f2 0x4b40fa82a1010a 0xbe40964029810a) (w 0xa601486210052 0x23740148c2908f1 0x2fbc01840298052 0x52015c3eb083a)) (q (w 0xf62d3802903d2 0xa400a88450259 0x2f40a2404b8b4e 0x2e1400588730502) (w 0x7743178bcd00f6 0x8cc10c849700ae 0x6542a283870312 0xa400a81f10096)))))) (q (q (q (q (q (w 0x1a5446e812d0b4e 0xd7c41b4029807a 0xa44e687e2807b 0xc7c0f68a2a8097) (w 0x1e840e285970fce 0x24142a7874d0faa 0xc0c27581f90d76 0xa42d5868f0936)) (q (w 0x17dc3ee87b10fd6 0x127c2fb86bd0fc6 0x2142f187ea810b 0x165c3c140858976) (w 0x16ac34784eb13f6 0x2f601483030bc6 0xb0c31582eb0491 0x13c40d28bb50be2))) (q (q (w 0xa435d86810606 0x12c1a9899a81eb 0xe841cb80f5006a 0x142c2898515017a) (w 0x1a3c0e284eb0fce 0x178c18185ab09e2 0x23dc3f1849b0fd6 0x1f543d087dd010a)) (q (w 0x17dc3d881c304b2 0x6ac60f80358052 0x3d603d88ba810b 0xd7c4164085810a) (w 0x1f8c025805f06a6 0x74c0cb87b10052 0x21404089bb00b6 0x1f9a02fc06f0dfa)))) (q (q (q (w 0xd4025835f127a 0x3d44dd805b00be 0x1bf404280810f62 0x4dc3c8403580de) (w 0xfac1e8404b8166 0x21601486c280bf 0x255a07ac02912d1 0xcd43f040f98572)) (q (w 0xe6c2ab878281fb 0x145c36641218052 0xcf2096c02908ae 0x18c376413795ea) (w 0xd0c031888482cf 0x68e5a6858e8337 0x12120d2c0290911 0xa42be41a78052))) (q (q (w 0x726014857e838b 0x14b20e9c0290a65 0xa42d141e38052 0x856014852e840f) (w 0x121a10cc0290b3d 0xa4241421b8052 0x8ce01485a08457 0x24c2120c0290a69)) (q (w 0xa42fe425d8052 0x9be014868884d3 0x2ba13bc0290d39 0xa435940af8052) (w 0xa06014886c84f3 0x1aea14bc0290bd1 0xa436042bb8052 0xc7e01485aa85d7))))) (q (q (q (q (w 0x1332190c02913f5 0xa41c043358052 0xe0601486dc866f 0x27321dac0290dc5) (w 0xa43af44198052 0x10ae0148782884f 0x1b3221cc0290fe9 0xa44b044578052)) (q (w 0x11b6014881888d3 0xdc20fdc02903f5 0xa42f943718052 0x120e014882088f3) (w 0x20ea242c0290a35 0xa442144878052 0x11ce01484728913 0x211a23dc02908f5))) (q (q (w 0xa442b448d8052 0x125e0148858891f 0x1812110c0290441 0xa443744b38052) (w 0x4d60148134897b 0x139a136c02904d9 0xa447e44c18052 0x1356014895c899b)) (q (w 0x1bca273c0290da9 0xa427844f38052 0x138601484e089e3 0x25da289c0291215) (w 0xa43b745158052 0x146e01485ea8a2f 0x225211bc029046d 0xa447a451f8052)))) (q (q (q (w 0x14ae0148ad48a47 0x1b42296c0291141 0xa44d8452f8052 0x18601480608a67) (w 0x19a211ec0290479 0xa44f345358052 0xe4601483908a7f 0xda2a0c0291395)) (q (w 0xa412440378052 0x150e014857a8493 0x3320dcc0290371 0xa41f340cd8052) (w 0xf9e0f8872a8053 0x13940aa80750d4d 0x156622784388aa3 0x178c22c894d0109))) (q (q (w 0x4a42728bd68ab7 0x11b413145518aa2 0x98e08e8459050a 0x6b603a81ad0d45) (w 0x3152236c20504dd 0xa5a2b3c31f0936 0x178c00a457b8c02 0x109c3c4457d8ece)) (q (w 0x87428d457f8f16 0xa5c2e381ff0866 0x85e2648216843b 0x1da227ec19109f9) (w 0x16363c58789186e 0x1e343c288890f01 0x167e10285228b3b 0x96a2d0c5c907c5))))))) (q (q (q (q (q (q (w 0x21cc16e8083070a 0x15bc0ab80210086 0xb761f183e509a2 0x14fc439820b0dd5) (w 0x96e3b882e504b6 0x1c1a2d1c15d04d1 0xfac20d842304b6 0x19fc60580fa84b7)) (q (w 0x1074211c77b0efa 0x169e1f5844905ca 0x199c430847506a9 0x14fc3754355810a) (w 0x15ac3838801137a 0x341aa877b084a 0x169c3b8846b10e6 0x1cf43b982b70662))) (q (q (w 0x11243b6811705ca 0xb741df87f107d6 0x1db416e825b0b92 0x1334018425b8b92) (w 0x112408b82e504b6 0x1da43a1877c84b7 0xb94224877b0e46 0xcc608e84cc85bb)) (q (w 0x107438385a30ee1 0x112416e8355884a 0xb7639182e507d6 0x1c8c1f5844906a9) (w 0xd561f584490846 0x11ae13f850b0431 0x11d61f5845104d1 0x11d22d1c2e50e46)))) (q (q (q (w 0x11d63b8815d05ca 0x1c8c2128707083a 0x82c45d884c884b 0x5740af87070dd6) (w 0x1dda2d1c7230b46 0x2c455885f0832 0x124c492805b06a6 0x15bc4e988bb02aa)) (q (w 0xb941aa85a30ee2 0x1fe459387788833 0xfac20a877d15fa 0x10943bd82e506aa) (w 0xb2a1aac4190eea 0x3ec0af877904fe 0x2bf422f86070ff2 0x1dec172872307d6))) (q (q (w 0x1dd41aa87710efa 0xb74165c4250832 0x11841238aca85bb 0x1d0c33f8219038a) (w 0x1dac39e828515fa 0x1dec172872307d6 0x1da41c086c90d72 0x105459387790efa)) (q (w 0xb2c20e841f0272 0x1c8c23a821985ba 0x2d5458d8778848f 0x57c375884f04a2) (w 0x19b422881a70456 0x1dc412387070702 0xfac16587690432 0xfac5f742198e46))))) (q (q (q (q (w 0x86401880850caa 0x136c266424785ca 0x1c8c12380c508b2 0xb9410c80310efa) (w 0x110422982ae8433 0x27c06a823d0bb6 0x2fbc50e8947002e 0x1dac39e87730736)) (q (w 0xc5420f803101e6 0x2143338655141a 0x2743b682bb120a 0x133c3fc842d1616) (w 0x1ae43be8afd038a 0x1de41f582e5015e 0x10bc3bd8219012a 0xadc1968aa8813f))) (q (q (w 0xfc049805681ab 0x1db2049c14502a2 0x21cc4808af31266 0x3140648093022e) (w 0x199c1e783d1002e 0xc4042839b0caa 0xad41d484150786 0xb941f5873d0ee6)) (q (w 0x864249809f0e0e 0x2fbc44682ba802f 0x31407580310127 0x16b44ff8500828b) (w 0x15a426141519002 0xcdc07a8775098e 0x1ddc0a880310862 0x8400a81e50c2a)))) (q (q (q (w 0x55c02d807b003e 0xadc195882706a6 0x1de44a786eb13be 0x5c305876d164e) (w 0x49c3b481170926 0xb9404f8873028a 0x52a00fc3eb0432 0xcb404f801f04fe)) (q (w 0x124c4ef8017056e 0x124c00b80d50432 0x5e04f821913be 0x11243f8861b0845) (w 0x86417283eb002e 0x7e0f58572802f 0x1684429409f82f2 0x37c3f883c905da))) (q (q (w 0x5165f8887281eb 0x1baa0a5c01713a9 0x574383815f01c2 0x1c8c0a581518ee2) (w 0x5460a887228297 0x2b2c103421998de 0x2bc25e85630d92 0x8fc13f845904f2)) (q (w 0x1dac39e82a30542 0x1de41d4877d05ca 0x253c3bd83eb0396 0x5743b885e70922) (w 0x7cc39182190e0e 0x1dc450684908433 0x1bac0ad815f0e0e 0x52e0a587230432)))))) (q (q (q (q (q (w 0xa8208ac2510229 0xb9407d42198eb2 0x9fc0a584490efa 0x7cc34a877b0542) (w 0x54400b8494848f 0x9e43f88ab284f3 0x91c375815b0e0e 0x52e0a887230296)) (q (w 0x5520a8cb8f0219 0x2f8a0a2c14b028a 0x19c0a842478176 0x52c0a28247028a) (w 0x21cc459424784a2 0x91c016814b17c6 0x63c0a8402d828a 0x9440a58a97154e))) (q (q (w 0x45617b8114828b 0xca43f8802d0716 0x4541c44151828a 0xb40a58151012a) (w 0x4560a283290fe2 0xbe419482310719 0xb40a581151716 0x11940f34115828a)) (q (w 0x91e43986c682a3 0xb2e62882799072 0x1b2c3ba42dd8296 0x237c3bc877b046e) (w 0x214c02d8a9703ea 0x112417281251752 0x1dc416e876d06ba 0x52c0a2811502a2)))) (q (q (q (w 0x54a08ac02d0dd6 0xb7408a8b8f04b6 0x2c840184115828a 0x1743b8877513ca) (w 0x1dec2488779102a 0x95408581e103ea 0xb4172829f0542 0x4f409d80bb0016)) (q (w 0x2e3c3be8153022a 0x2bf4238405d8296 0x1de411b87751352 0x9fc24881f50ee2) (w 0x41c14f81410546 0x54c42981050212 0x184c092875100c6 0x52c3be82e500ba))) (q (q (w 0x1db408a802d0dd6 0x52c08a80bb04f2 0x176322831e805b 0xb3205dc18d0a61) (w 0x2ec0a5410585e6 0x1d644e140bb802e 0x2ec248877b0892 0x2ee00b877d05ca)) (q (w 0xb9424884490431 0x24a083c77b0efa 0x41a084c0311682 0x2ec34a80bb002e) (w 0x1df4172867e8177 0x8fc3bd82f516ce 0x1bac0f98c8d0546 0x1c1c05d877102c2))))) (q (q (q (q (w 0x318a016c14b005a 0x2fb424840bb802e 0x11941b98910820f 0x422083c1071616) (w 0x554062887301d6 0x426172805b02ae 0xaf41e880c90479 0xc45a082c1046e)) (q (w 0x1c1c3b5873d0ee6 0x191c19f833d0caa 0x2ae2064c2e5010a 0x16a459a849f0b5a) (w 0x201c19e82fb0192 0x1bac17280850c8e 0x1df417083530176 0x1db423189c50ef2))) (q (q (w 0x12542488b0b06e6 0x53c00540c98212 0x18c3a88bb90c26 0x28411e410980b6) (w 0xb041cd84cd128e 0x42419e833f046e 0x191c48280f50062 0x1db404282bb0192)) (q (w 0x271417083730ef2 0x1124585846306a6 0x1dcc24884950efa 0x1bac172876b0e7a) (w 0x28600b877b0176 0x1dd43a88063046d 0x15a426888930ef2 0x41423185fb12c6)))) (q (q (q (w 0x28430d80170922 0x28605d82e50dd6 0x2ee30d8a5b1719 0x10e2064c5970871) (w 0x120a07ac78517ba 0x27443e2410580b6 0x42e1cd851a8213 0x4562b782cf14c1)) (q (w 0x1e1209dc07f0015 0x7cc51f413d8ce2 0x1c440ad872c8283 0xcc20a2cc310dea) (w 0x57c376414b8166 0x4cc405414f8e4a 0x2c8c556815482a3 0x8660958b6d11d2))) (q (q (w 0x18c211bc6850501 0xec4215423d805a 0x18c43be425b8726 0xfac00b877105ca) (w 0x8f43b84017805a 0x18fc005423d8efa 0xa0614a82e484f3 0x146a15ec0cf0125)) (q (w 0x24c2ab867f0446 0x1c1c38e871b0736 0xb0415e823c8583 0xb0648282ba847b) (w 0x1cd2109c2050425 0x77a110c78d0442 0x1672166c07b0302 0x1bd2167c785195e))))))))) (q (q (q (q (q (q (q (q (w 0x69c1dc42dd9046 0x2882172c65510c2 0x1a343e542f78736 0xcae4b980848653) (w 0x2a196c1e90e41 0xcb625d832d0cee 0x60445c866501e1 0x60413c808d03ba)) (q (w 0x6060f484bb03ba 0x65444680f90d49 0x54c15182bb018a 0x5e45a7826b00a2) (w 0x7a40468031183e 0x2342d68ada81f3 0xcc638784a084f3 0xcc434c81d50541))) (q (q (w 0x22b413c41d580f6 0xcb40c080f903aa 0x314400540f98afa 0x54607c81508303) (w 0x146a0eac45912bd 0xe6c24b84cd0b36 0x227c1754279840a 0x784241432d9316)) (q (w 0x8fc13f82128663 0xcf60628c028427 0x26e21aac4c70481 0x122c3f5437387ba) (w 0x1c8c2288506871b 0xec63b887790dd6 0x2bb415a8ba70625 0xf74187891e87bb)))) (q (q (q (w 0x21f41a8430f9372 0xc3c1b983a701d6 0x5c421340ad815a 0x4542bd84d4861f) (w 0x281208ac0150942 0x6540fa86d90a42 0xa5c0cd8b6a86e7 0xa0411e419b86e2)) (q (w 0xac45858b26847b 0x8140fd4281856a 0x16c549859e83f7 0x68414b8601039a) (w 0x1f1c0f081f1002a 0x1e1404687710166 0xad606784ee8563 0xe9e13f81170a65))) (q (q (w 0x54150827f03f5 0x2343b880b30f8e 0xa8c158878511de 0x27a414841fb8562) (w 0x191c02d806f0523 0x1e1405987c7010a 0x312c4b842b18f4e 0x1e1405982bb10ce)) (q (w 0x2fd21eec08d0ee2 0x23340308933004a 0x144093812b17aa 0x106608b808d04b2) (w 0xf743e480810561 0x1f221eec41903f6 0xf7442a81fb0562 0x1f2432382908563))))) (q (q (q (q (w 0xac402883e7010a 0x2343e3805b00de 0xa461ee88550f4e 0x552158c0b308d9) (w 0x2d42148c3dd0522 0x150a148c291047e 0xa8c14f81e104fe 0x4dc19f43dd847e)) (q (w 0xaa41558b0e826f 0x108e15d89050833 0xf9c3aa4425852a 0x109627187a3084a) (w 0x10962128c290f41 0x1d921ebc1f107ad 0xd02216ca81015a 0x13c432381971456))) (q (q (w 0xaac15382a5010a 0xaa41558964885f 0x114e05984318582 0x193c49b84190f45) (w 0xaa415283eb079e 0x110222fc7950f42 0xfd43cb84910892 0x1ac432a8667079e)) (q (w 0x1e5422f87a30832 0x164c1ec884b0f42 0xa9c15284530efe 0xf3e212879d0552) (w 0x18e429c81f10a89 0x127c218877f0356 0x10c43bf41ab879e 0x1e4c02e833a8833)))) (q (q (q (w 0xa9431c853b0dd2 0x10641a9849f054e 0xc7a02ec3cf0356 0x1d540b884b7103e) (w 0x1e6c15582a500ba 0x260c3aa405d879e 0x17405982950efe 0xc3a0d5c3e700bb)) (q (w 0x1e740d58755052a 0xa941e7879b00ba 0xaac15286ac80bb 0x1e6c1ec879c8357) (w 0x1a0434781ab1412 0x108c15d831f0f42 0x1e7c14a82ab054e 0x6ae3aa87a300ba))) (q (q (w 0x1dfc3aa82950861 0x144427841ab8356 0x15ac588879d0ec6 0x1e840fe82270472) (w 0x1a3c52784b70aa6 0xc7c4468681120a 0xa9c15282590576 0xaa400087990556)) (q (w 0x1743cf81ab0386 0x197420c83330cba 0x8e2000c79b0666 0x1dfa14ac1ab067a) (w 0x20bc3b1430f88a6 0xcec0b6805b0a52 0x1a3c25884b70682 0xaec18f86810c8a)))))) (q (q (q (q (q (w 0x6ac15582a7054a 0x1e4c02e879f0f36 0xc3c473830f0002 0x2cc473877e8003) (w 0x111a19ec0850167 0xa9c47b83cf822e 0x236c00543d98552 0x1e7427881970d42)) (q (w 0x2cc15582a707b2 0x6ac19e86670002 0x7e4160855287b3 0x2cc15482ab07b2) (w 0xf3c46142ab861e 0xaa41538239018a 0xcf433386550356 0x8e407288408473))) (q (q (w 0x18a44ce42398002 0x6ac04082388553 0x7ac21742398556 0xd7c37780b30f3a) (w 0xcf432381ab0676 0x1743cf82390f26 0xa5410082a7054a 0x114c1af877f0dde)) (q (w 0xa9411c87930676 0x402e879f054e 0x619e86550c8e 0x1daa02ec1ed03b9) (w 0x21e2000c001011a 0x155459e40b381de 0x3be28d826f0126 0x1fa202ec17900b9)))) (q (q (q (w 0x69431882690c06 0xb720bcc0af0cda 0x5e428a883306da 0x26720bcc0af0cda) (w 0xd4c1a541a593e6 0x234028804a8357 0xcc18e892a8097 0x28042348441088e)) (q (w 0x41cd83f907de 0x256432c40338096 0x28042098341088e 0x2b7c3a340518002) (w 0x1ee20b4c16302d2 0x15043d841eb8516 0x12c04241ed8096 0x8e602582968403))) (q (q (w 0xed2145c04b015d 0x455242958096 0x9be025826e854b 0x12c213822707a9) (w 0xa9e02582ea844f 0x1c643e488330a7d 0x21432381368557 0x12c13442c18096)) (q (w 0xbae02584cc84d3 0x1e3408b8b09092d 0x1de445980071176 0x32640d3430f811a) (w 0x197c014433d906a 0xe6c3e488330442 0x1c6437d815b0f7a 0x1242014c735061e))))) (q (q (q (q (w 0x183c224865500be 0x17e1cd894b0c6a 0x199c015891b0885 0x9fc465861d0caa) (w 0x8fc122829f0fce 0xe6c3bc811d00be 0x1cd436287e88057 0xa5c2e3820514d2)) (q (w 0x17e046804b0ef2 0xeac50d802b0051 0x23402f87bd0e6a 0xa648c830f0e32) (w 0xa5c308894b0ef1 0x5840bc402b8096 0x9143f380bb0f92 0x1c6427b86fb0056))) (q (q (w 0x38c3bc80e50f7a 0xc3c01480c50152 0x14d400a402b8096 0x47429e867700b6) (w 0x1f4c004802b0e6a 0x38c3bc80c504b2 0xa602580010052 0xeac04286550bdd)) (q (w 0xae025821f0f7a 0xac2ec89430fcd 0xeac04286550e32 0x87c1878a690f7a) (w 0x12c155402b8096 0x38e025809280bf 0x1f9c16083530c35 0x16c07183fd07e2)))) (q (q (q (w 0xac37d805f02aa 0x26c53487bd0756 0xc3c38c87d30e96 0x87c09180290f5e) (w 0xa460087788053 0x47456084968053 0x2343bc80290e6a 0xa4492878c8053)) (q (w 0x2341d580928057 0xc3c01587bd1066 0x5c415a402b8096 0x640e8405f8096) (w 0x18cc036800309d2 0xe000804b0636 0x540018ac1040d 0x27541a98aaf026e))) (q (q (w 0x46c1958441092a 0xe6c1f583f107f6 0x19543338bef03aa 0x21436486010c8e) (w 0x1ef422c80af052e 0x16c49280c50fd2 0x26c0aa81531106 0xc3c38c87d30e96)) (q (w 0xac014878d0252 0x1eba001c04b0e6a 0x12441a98953026e 0xfac1f887e7092a) (w 0x1d2c04d80931286 0x31418787190fa6 0x3943de8b3f00b6 0x21432a86471762))))))) (q (q (q (q (q (q (w 0xa43c6802b0006 0x2e445c640038096 0x6602581ce802b 0x742014c04b0399) (w 0x12c116402b8096 0x24e0258228810b 0x24ba057c04b045d 0x12c4fe41238002)) (q (w 0x736025867e82f3 0x9da0e7c04b0c61 0x12c36941d18096 0x88602582ba843f) (w 0xc82114c04b063d 0x4325422d8096 0x9de00085c0845f 0xaba14bc0010a39))) (q (q (w 0x431642ab8002 0xaee0008632855f 0x2c32007c001001d 0x12c19b42c18002) (w 0xc6e0008804861f 0x226a18fc04b1225 0x12c09843218002 0xcde02584268263)) (q (w 0x10e21a5c04b0855 0x402743ab8096 0xed6000845c809f 0x3ea1e7c04b08ad) (w 0x422d40fb8096 0xf66025846887ab 0x206a080c0010201 0x12c1b843ef8096)))) (q (q (q (w 0xfe6000848486e3 0x2f42209c04b090d 0x12c07644198002 0x108e025885c81db) (w 0x12f2212c0010dad 0x41b244278096 0x10ae025888886cb 0x237a217c04b0981)) (q (w 0x446044318096 0x1036025840c8873 0x13ca221c04b0d3d 0x420844478096) (w 0x103e000840e8823 0x13c21b4c00106d1 0x12c27044538096 0x116e02587ec88af))) (q (q (w 0x146a22ec04b0a2d 0x12c28f445f8096 0x1196025852c88c3 0x16d2030c04b00c1) (w 0x12c4f244698096 0x136025804c88db 0x11c6000804b0a69 0x4b20dcc04b0371)) (q (w 0x12c01b412d8096 0x414c40378002 0x92602582488003 0x1502090c04b0241) (w 0x12c40b42998096 0x66e025819a88eb 0x452167c04b059d 0x12c3a141158096))))) (q (q (q (q (w 0xcae025832a890b 0x1562243c04b0b39 0x12c196448b8096 0x12de0258566865b) (w 0x15fa25ec04b127d 0x12c10e44c18096 0xaf602582bc843b 0x32207ac04b01e9)) (q (w 0x12c13c40c98096 0x96e025825a84f3 0x3ba15ac04b0569 0x12c08540ef8096) (w 0x42e04685788097 0x612261c94516bd 0xee43da418589b2 0x2600480c08773))) (q (q (w 0x148a060c3c905c9 0x141c37542098412 0x8e2172c7790ee2 0xc7420744cd8c02) (w 0xf3606883cd001e 0x143c26982af0d09 0x1eda0e9c24103a6 0x119413782010a96)) (q (w 0x802207c245019e 0x9fc24b44d18caa 0xddc29d832289a7 0x1bdc0b087148647) (w 0x1ec4122870c89b3 0x81c0ca8b2c89c3 0x7dc15182a104fe 0x8ac1a9835d0dca)))) (q (q (q (w 0x80414588610d92 0x1c74227821f0e32 0x87e0f88a42832b 0x4ea274c9ad0015) (w 0xfb4500413b8cee 0x55413f88ac89df 0x139c102811704be 0x248c3bc425f832e)) (q (w 0x2f94204846489e3 0x155c23244f38dfa 0xb417a84f28a03 0x1ce2279c161011a) (w 0x2f6c39b8245039a 0x234016815d09e6 0x13ce12282b082bb 0x8145bf80f7015d))) (q (q (w 0x143e43a857c81ef 0x144611c861101ed 0x81424b8c0b04dd 0x146e06281170a2f) (w 0x93653488a30499 0x247a28ecc8d02b9 0x3da28fc1571752 0xa3409e86cb0686)) (q (w 0x2c30880430012 0x15ac23e88010472 0x147c534885b0afa 0x5840ae851d1862) (w 0x30c207bc08d005a 0x3ea0aec47d06de 0x1c6c38e8c971582 0xc9c1f5822a86df)))))) (q (q (q (q (q (w 0x228c386835d192e 0xdbc2b588010016 0x1b94534828b0cda 0x3dc0ae82f50a3e) (w 0x57609c871081ef 0x14421b7c56f1001 0x15f41b78511970e 0x1e14005861f00f6)) (q (w 0x2340168127024a 0xdbe07b8a6902ba 0x15f404685110059 0x147636587ca8a23) (w 0x1e1428882b1048a 0x3140ae808d005a 0xdbc0a9891f0c26 0x247c022886901ee))) (q (q (w 0x29a41b7815302aa 0x271c005436f811a 0x9644928bd50a23 0xa143e642598416) (w 0x9643c2893b092e 0xdbc396815b0dea 0x3dc0ae808d005a 0x1e3c280879084b3)) (q (w 0x26640f98b84850b 0x82c353436f84b2 0x1944ba436f86de 0x162419f82850f1e) (w 0xf8415984b90572 0x5ec3c585090a0a 0x1a6c36486470cce 0x1e443c087870e7e)))) (q (q (q (w 0x145c14582010f1a 0x124422485c9078a 0xdfc478875d133a 0x3144df8353070e) (w 0x45c09580490082 0x19c4e3861902ae 0x234016836f0782 0x10612c80f702ba)) (q (w 0x196376815b0e49 0x10c0ab80c50a2e 0x2340168117024a 0x19e02080f702ba) (w 0x4bc032811d0a2d 0x3dc0ae808d005a 0x19c0a980c50082 0x9141ca8736823b))) (q (q (w 0xb4032820504de 0x2fec554412f811a 0x5c42eb42b3882a 0x2cd42848115081a) (w 0x16a42318b0b138a 0xacc24889d5092a 0x47409782390c02 0x3dc0ae808d005a)) (q (w 0x54c06280410386 0xfc022805b04b2 0xfe0338155008e 0x11e1bb81f50e3d) (w 0x19e37d815b0e69 0x1bf43ad84230ded 0xc941f5841d10f2 0x4564888493092a))))) (q (q (q (q (w 0x1bdc5c2805b0661 0x182c20a842d0a7a 0x4143984115822a 0x182c20a842d0a7a) (w 0x4761228422820b 0x107443c87370e62 0x124c24a832507d6 0x56c0f281051222)) (q (w 0xb40238067022a 0x96407b815d011a 0x15b2082c03f0082 0x41429e808308aa) (w 0x41601f80410386 0x1e342b185610849 0x6640cf8100822b 0x8e42e382610912))) (q (q (w 0x1cfc33a81148203 0x2c00681010f22 0x270c13f847908ca 0x45614586b90d36) (w 0x1e3c3ea800d0201 0x45c13f81150016 0xa041a980d51386 0x10744ce8bfb13b2)) (q (w 0x29a41f584150836 0xbb448f83e281ab 0x12542318b0b074a 0x41453480d50922) (w 0x574046802d007e 0xfe020825901ee 0x35637f815b0e71 0x15dc07d84590099)))) (q (q (q (w 0x354033827f0203 0x10401f89c3051a 0x352082c0f702ba 0x9d413f828d01f6) (w 0x1124022826f03f2 0x60c5988155018a 0x70c00288a50256 0x456046802d048a)) (q (w 0x4be2b6808302a9 0x841f183eb0399 0x187c0e18083029a 0x4bc09385c901aa) (w 0xb412289250386 0x4540238b31011a 0x10407b815d020a 0x1bf2082c259007e))) (q (q (w 0xe5408ac73702b6 0x96402080f702ba 0x240414105820a 0x49c1468871020e) (w 0x70c12c8105167e 0xb9a004c03f0082 0xfe2b582f30172 0x7c403384850099)) (q (w 0x35401f8115170a 0x15f42a8830500ca 0x125407b815d0012 0xfe12c84910892) (w 0x21545ba820d0015 0x10b410186770102 0x154412c803f008e 0x13201fc0090afa)))))))) (q (q (q (q (q (q (q (w 0x10606a80670b4a 0x4542a88065043e 0x2340168305083a 0x15f401f80f702ba) (w 0x1cca05cc2590012 0x10206ac6f902b6 0x267408a80b906fa 0xc14032803f083a)) (q (w 0x3dc0ae808d005a 0x242be855104b2 0x310c4cc828e807f 0x15f42a8803f0083) (w 0xe12004c2590012 0x694248403f8836 0x1ce402687348173 0x734335894a809b))) (q (q (w 0x4340c7829a81ef 0x2e1c22d410584a2 0x29c1478104822b 0x37c005892518a2) (w 0x24426884f0086 0x2d1c55a84d4814f 0x16c04684370362 0x37c499884d0086)) (q (w 0x15bc427807b0afa 0x944355410593fe 0x1c06f8801020a 0x29c266884f0036) (w 0x78426a40098012 0x145a38800814f 0x4be0c681dc820b 0x134a0a6c3eb0859)))) (q (q (q (w 0x2cd4585415b822e 0xaca0c6c99d0922 0x15620f812500aa 0x2442092c0030015) (w 0xb644e7418d831a 0x12040de8206831f 0xabc0f1821502d6 0x6662b083610636)) (q (w 0xd9c218859703c5 0x1ae412181c50332 0xa2c213889f0d36 0x1dda0ccc3f5054e) (w 0x2fa4017808d057a 0x38438b847d0012 0xdb45c4822a834b 0x80443082f90fc2))) (q (q (w 0x1be40b08717037b 0x2a7c11941c5834a 0x296414f827f0322 0xfac1fa847f0fc6) (w 0x1c5c01787e5038a 0x24153889f02c2 0x1c5c12881a50df2 0x6460d286f902c2)) (q (w 0x1be20d2c4510756 0x2ba0dec0e1037a 0x8143ec854f095e 0x163c2c885690aaa) (w 0x29640f08241098e 0xa641e587e304aa 0xfac04687770322 0xbe43f0836d037a))))) (q (q (q (q (w 0xa2c34d80e10df2 0x8e430882a7126e 0x256c33b857c838b 0x1f643f1800b0f5a) (w 0x10c15c8021067e 0xf8c02d856f0ad6 0x213c06f8a07109a 0x1a6c32381c50f76)) (q (w 0x6f41f5828b0402 0xe3c17c87e106da 0x1eea021c0e10df2 0x7162b78569125a) (w 0x281c4268b2102f9 0x1f8a0bec84f01be 0x5f43dd83f5064e 0x1eea0bec3eb038a))) (q (q (w 0xc9c3f183f50c4a 0x313c0e441c587d6 0x78c06483d50a32 0x1f8c07e8405052e) (w 0x1f640c887d10e92 0x2a7a064c3ad0fc2 0x814120845f098e 0x32412a8a5903c2)) (q (w 0xbe43f0836d0a0e 0x1a6c35c83eb02fa 0x10c14581bd0cda 0x1be404687770322) (w 0x864337404381c2 0x22d40468255041e 0x2132064c5ad189a 0x1eec42780df077a)))) (q (q (q (w 0x22d406487e307ea 0x1cca064c3eb038a 0x1e2c0a98127034a 0x1eb41ae80db0086) (w 0x3f607086f91072 0x22943d6835d0529 0x32407e88b50016 0x1be40c880430f16)) (q (w 0x73c3f2404381c2 0x122c3f240c98322 0x1f840c887ad06b6 0x10c38b84091872) (w 0x62c59c40e18192 0x20457c80fd8ad6 0x2fa420487e301c2 0x1c5c23e80c907d6))) (q (q (w 0xae40d140c98086 0x2b404283e1047e 0x5e2056c56b018a 0xf941c7842f0d2e) (w 0xfac2008407015a 0x1f945c481cf0916 0x8e411086110d02 0x10c38b81910fa2)) (q (w 0x1f640b8856b0666 0x1ddc064857d0286 0xdb421a40c9811a 0x225c15c87ff0df2) (w 0x80414a865506a6 0x1eec38b87770322 0x10c0648be9011a 0x10ac21a40c988fa)))))) (q (q (q (q (q (w 0x10c0c8847d17d2 0x1f82070c0c90f5a 0x9a446983eb05de 0x3842b587ad0322) (w 0x2e24064828b0cda 0x2e242ab82ac8193 0x1ddc12281910fca 0x3243f18409011a)) (q (w 0xcda021c0430e2e 0x114a008c0110026 0x1dd2009c0390076 0x15f201cc76d061e) (w 0x87c2be40c983b6 0xb24313800081c3 0xa5432a8a1d05c6 0xe2000c20104d2))) (q (q (w 0x10642094039857a 0x2d9424e867b055e 0x1e420a1c2a7126e 0x62e162817d839e) (w 0x68e3d5842b0fb5 0x8d20d2c2050f49 0x6f6153893709e2 0xaea0e2c3670529)) (q (w 0xe4c17f800f0996 0x1fbc1ad84b1073e 0x5a415f897f17de 0x1a0410086550c8e) (w 0xaa007c49b0442 0x121a015c16502c6 0xe741954165858a 0x66626481988393)))) (q (q (q (w 0x1f743f1835b08ad 0x1ec20edc7b10fce 0x144c3d841e3845a 0x11e43ea420791a6) (w 0xddc05981ba841b 0x5360a6898c8167 0xb120ddc2fd1531 0xaa210ac3eb085a)) (q (w 0x2b2210cc42d05a6 0xed411b421f95c6 0x1e3c2898784846b 0x144c10387e6846f) (w 0x1294253880c840f 0x288c1ff83f884ab 0x155c227848b039e 0x1e1c3c787910f02))) (q (q (w 0x96614586c90cda 0x73c1ff840507f1 0xa2c364844f0916 0x6740df84ec84c3) (w 0x1cc404a8714833b 0x69c17483f8837f 0x6fc3e2421b8436 0xa5e41587dc8503)) (q (w 0x1e0214dc48b0f21 0xe3c57b42a9932a 0xab62b58a470b96 0xabe3d682630e51) (w 0x1f8a159c2910af9 0x17e43d841118222 0xddc04a80688577 0x235443582ae8593))))) (q (q (q (q (w 0x103c38442af913e 0x6460c887c685b3 0x172a021c0430f8d 0xb8e2b583e50776) (w 0xba0e2c4050389 0x1e440ccc0090332 0xb8e05682e285df 0x1e02179c2450109)) (q (w 0x134417ec7891056 0x1c2415a878e85ff 0xf437642b582e2 0x2e1201ec7890f02) (w 0x7c45c2431b83ee 0x1c2408e878e8663 0x1eca08ec7890f1a 0x2e7c15142af855e))) (q (q (w 0x72e1c381f70396 0x7bc0ee81890a1d 0x139a039c1c300e6 0x50404241ef833e) (w 0x286c062878902e2 0x2852039c0730afa 0x1e143c8829b017e 0x1c42c382010cce)) (q (w 0x286c06285870a2e 0x1e1410a817c817f 0x15f4477850e8283 0x9a4289814c82fb) (w 0x25c20a6c20110c2 0x2154040867709d2 0x7ec11d8108842b 0x37414f41098f0a)))) (q (q (q (w 0x10cc08b827f02a6 0x1ab206ec2050b3e 0x13d40054037806e 0x12446d4361835a) (w 0x19dc0ab8361042a 0x982024c8550102 0xe6c0bc42618aae 0x185c44882fb131a)) (q (w 0x2b44d5800a86c3 0x1a0411c86110406 0xbec0bc436f8442 0xdbc4c68a490736) (w 0x1e3c1b085ad09be 0x39c3c683eb04c2 0xd4c1b6824b02e2 0x1bb414d87910f12))) (q (q (w 0x15f410088610f0e 0x1f7a1b0c49f09c6 0x5c41a18477175e 0xa7c0ad815286df) (w 0x2dfc057823f018a 0x149c13040af840a 0x21840468c3506de 0x5c43e787df0402)) (q (w 0x56e11c8611015e 0x2bc0ad8c2906dd 0x804430808d06c2 0x138c2be82390c22) (w 0xa7e365814082b7 0x21b0c8390301 0xdf63eb898d071a 0xb4c534891f139d))))))) (q (q (w 0x113c451837d0ade 0xb4e255833317a6 0x10b44c683ed0285 0x5341f582e90faa) (w 0x12ac16982690756 0x2bc0b1816f0d96 0x8e4308815b053e 0x2fc27180490afa)) (w 0x287 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,30831298185885334071001120),(1,16107331696),(4,1761313),(7,4665234015631328847833804546170959),(8,58830784421895),(9,58830448975883),(10,123708950945945),(11,14564114486),(12,1360113478899384334),(15,11745411217),(20,1360113478899417102),(21,166029410197518),(22,12214255649),(23,14362001441),(24,14362787926),(25,471006293541822030622522963700111489777670),(26,1116995523670302840),(27,3992002188703876243255715755747341045317550114),(28,8486430115491096485913),(30,4665464296356433557509201751105583),(31,123709488177297),(32,1013428126142029969),(33,15705309290),(35,16175079631),(36,13893058735),(37,7785340978),(38,136355549249564),(39,47189622319123981025440951080912560134),(40,2121223767992764310939105142015543998687321222513984421894),(42,8302012232499696214155),(46,132506654728334),(47,93696215596118192817561625),(48,8634085146068742012954),(50,6862891436130552782873),(51,8855139796094808236057),(52,74962034905761082764812440),(54,262473514573395310948597170186),(57,93700237454755054611808311),(60,113812004266123),(63,1058472919918043271),(66,1396146674501730326),(70,183),(71,1974506),(72,837755300987248698),(73,1396146674501828646),(74,132506251927705),(78,123709823770777),(79,15503581329),(80,123707273224246),(81,2028471242300489109506482273075206),(83,747786514375157185350312779790),(86,59489240974911546821687636308655530022),(87,170428262178854),(89,8892389116449130209487),(90,15089999666575976005666),(91,614090803336724210853124178064),(92,123709823836305),(93,136904298848413),(94,563008783870738511),(95,8265073692409057435680),(96,1062220259160979273055004450848),(100,129205166784558),(102,106391228158818840012849184),(106,8633778867209890963481),(107,1540145),(110,11585951453001915228207),(112,16174940206),(113,5906292758),(115,129206576603275),(116,9150548933144977547322),(118,1080990362527006776),(119,75264708460953182474223638),(122,8264979100319846187040),(123,6288156108618857238332652254593079),(124,127007955836974),(125,68727597662268),(126,136903694934183),(128,702630269467631676),(129,12766200854577834328090),(130,71032730799067961723314311),(131,123709488226461),(132,411099983824879234851993737600196007092271),(133,117657945882758),(135,8302007695911230292104),(136,9150638986442740015159),(138,50183022349741564231074571301750956079),(142,614090803521065521106322407479),(143,15101198425),(144,68727597711447),(145,32342455257719094366060550),(146,131950657454192),(150,68727262289997),(151,101716570980494),(152,563012083009781840),(153,1433753),(154,15385147571206043172946),(155,6774572421924750987607332689690638),(156,123709487775768),(157,1058472919918043274),(158,8264979098125117898785),(160,74961924220789191111819296),(161,71032656976051869850198048),(162,1008892088639684641),(163,120958829699220),(164,9150598488137800417432),(165,50583373832221),(167,6862891436133170233377),(168,127007955558446),(174,118207701319704),(178,614090803299830722704764780576),(179,6862837357200896548879),(180,1612415116274950179),(181,1819509228529090594),(187,1108012517094514895),(188,68725986967626),(189,114861530230040104836759632),(190,128655343886382),(191,113809789468807),(192,86321931567238),(193,927837190817448070),(194,8892384585908045013126),(197,74961665921324612059611168),(198,1108009217821343901),(199,9076838533986589491335),(200,128657893703713),(202,684600475580489752),(204,2535600816101920748825683094159393),(205,69520835506133846121111594),(206,13355924648405873598509),(209,72544035606949261717733408),(210,916146359718095016713655902263),(211,1585320401323098144),(212,235851418779674),(213,932353984046964811),(214,15772016779),(215,118211392782471),(216,12483674283),(218,1053944579198673062),(220,563016477901807671),(221,1053963822799904966),(222,72544183289049821075652720),(223,8892366595144202551320),(224,1414190210337841178),(226,544997683828957216),(227,1085491220087242909),(228,2028456384904249917657793161150470),(229,132506856464529),(230,68727597629496),(231,68725987016736),(232,544983387359035417),(233,61146921975065359761782829085018882096),(234,1558314196385636378),(235,12987070839973862826016),(237,614090803668837661768564875351),(241,9150512868061054992466),(243,123709018439833),(245,8486511197880870289497),(246,74961001311562375147143200),(247,265742617738952715),(253,1085496168090648672),(256,428),(257,14430101639),(259,871584749913088770774127009824),(260,481917598875992083),(261,14429593735),(262,206724829847640),(264,132506252443801),(265,777520043395941468959731572791),(266,1053956124741853322),(267,13208413754460539248678),(268,1058472921126330575),(269,517287686287229437162144291390661566562336),(270,481930244065239087),(271,827018303150502095918713143375),(272,420),(275,846783329437295936797848035379),(276,424),(277,1585320401323098192),(278,58830046773327),(279,14942407690241203429452),(280,15034196169),(281,1711436585662906428),(282,511805451490984386344082396498039205986376),(283,871584749322702885673759096864),(284,432),(285,8855446057364291846193),(286,74961665777190731682340911),(288,1657386792259289136),(291,113809990762630),(292,58829241442374),(293,1585335794821431328),(294,14430101661),(295,1126029114626752651),(298,1657386792058101839),(299,1121531562716496025),(300,614080526027952026611307986976),(301,53882311598165),(302,1693419986251063352),(303,1414226501737865271),(304,37783396479484438514507808),(305,114860719424487788259008541),(306,1414162721943142426),(307,15100256345),(308,53332488683552),(310,463901001343385614),(311,30790016974870),(312,1035913683047768091),(313,9076640353613826449550),(315,1823976541990764550),(316,562997786136993818),(320,8892366527523834789912),(322,9150422778473032900633),(325,413),(328,128657894269024),(329,1711436585998180381),(330,53332220182560),(331,103372308198005245206978582),(332,544988887064903712),(333,837722862374043680),(334,118208037208198),(338,2028456387322359838346022978994186),(339,416),(340,8855364999164914704442),(341,1805998431794724936),(342,916150893189927583728709206114),(343,15385638513046738026555),(344,32439351566358),(345,128657893621806),(346,6288161051612162266237256459542575),(349,9150512885652033036366),(350,48384350543897),(352,37783101318056363772248098),(354,9150593984536695742522),(355,59485062437019639940397353020015870024),(356,74962293200716559061475485),(357,13892821145),(358,127005338452103),(359,594278926599015258521071992864),(360,16175046861),(362,1121528814071767266),(363,1058448728514551943),(364,56220658967262603589926967),(366,8264825971336050040848),(369,7261870236195257180381788319965222),(370,871582331471045670604538036256),(371,75264487703579775886540944),(373,6174728218),(375,30907005353366918305271526392668110881),(376,616568497505072731240250622158),(377,11437526291493953937430),(378,14429692049),(379,1540284404713578521),(380,1974425),(382,103371644007168484489773078),(383,8486430117690052395030),(384,8486466127797655748697),(386,14429839517),(389,12175328513094859710491),(390,4612194957624229470234),(391,56630755123279),(396,1630361895557636173),(397,132503634673809),(398,1504253408134668358),(399,5050929127934261315144297748938774),(400,255045873156951779398740230154),(401,75566756115028023770226865),(403,16712122584),(404,136354475212893),(405,47834259308566),(406,563012083009683516),(408,132503634829468),(410,14021083914122044071965),(411,58830784872486),(413,1504246261309063238),(414,106394327265887860229415000),(415,1504246261309030414),(416,1504245711217672206),(417,8486322008206566809616),(418,1080992568462647392),(421,7785431122),(426,1657452763560935472),(432,113809990819978),(434,14942371661443848871953),(436,14315123814493300858897),(437,1414234198319259698),(439,58490900162348604317835822705620082720),(440,26391433527334),(441,16174915769),(442,1612416773058781282),(444,1121523866068074662),(448,3383355),(456,563008783132565583),(460,614087779435475878840921088039),(465,109412398870107954765848623),(467,851265548905308207),(469,53332488618016),(472,871582331471045677205097463840),(473,16174669994),(475,136904633532432),(476,103371422682249705900671031),(483,13356005721448725102671),(486,454633859523945113938808465196839636058135),(487,68727262249052),(488,1540279456911474710),(489,1540279456911376406),(491,132506856145071),(492,43435675926542),(493,119310837670039),(494,114861530230044503286054969),(495,9150666050929376960608),(499,16175153327),(503,563003285909995552),(518,747788327911460538984306098190),(520,297135835857889432578000748568),(523,136903762043084),(524,1823990286959992838),(528,74357498236005668777279694),(531,66527433523256),(533,508960090113040416),(534,127008090284239),(535,6174687258),(540,15052993577442018426905),(541,7896134300738774040720),(542,1666390692912095282),(544,190221686292554),(545,68727597793372),(546,1108012517094269094),(547,463919145969901590),(553,58830449360938),(554,102265051635847),(558,8634112177562647789606),(560,74962256181087482048905248),(563,65289927305010855409819782),(564,563013732344275036),(565,1711498163213279348),(566,563016480385065040),(568,30225322453890246868385806),(569,871584748658485019619367772192),(570,563016481458970684),(571,8855473083357954695207),(573,3948067150369521066031),(577,463901001410535438),(579,72543814246066556087255072),(581,68725986951200),(582,871584748658467005220858331168),(583,871584749913088801011032358944),(587,32989308706842),(590,194620672491619),(593,24832032869),(601,106394622638973023098249248),(602,108202698242195238399959087),(603,59380809392170),(605,12550791307),(606,11142315338119445266446),(608,8634112156669644849190),(609,114363102093463),(618,747786514375157185341655736334),(619,1085496168560730313),(620,8486186900221437157409),(621,1228827),(624,9150512885651294593079),(626,14429839495),(631,16617317561422626667626391456335413254),(633,544967994196041750),(635,13892796561),(637,16846184619),(638,128658498338991),(640,563016479780823065),(643,12987016787981905428497),(648,84672194420870),(649,12987052816778924843040),(650,12987192428367037726752),(651,32439284219926),(653,85222285074487),(654,127008626376800),(661,14020088509751939129436),(663,544999332425162777),(667,13892968583),(670,102265051529354),(676,16617114724944771758837143642447208454),(678,1532061),(680,14429937839),(685,563008782595235866),(686,129207046103186),(687,1116978477548396571),(690,112443752373287389384835154),(696,118209245290641),(702,1425454),(704,1433745),(705,15503581354),(706,74357424403987879972946120),(709,1008923428546789520),(710,886435798775119776134115835951),(716,7627097172625338603273428251639856),(720,8154433776309922652310),(724,1040455223813529757),(735,8486466158039661658246),(737,14315236406131708674077),(738,1121531561709600945),(739,3547451),(740,14832787611),(743,14429569159),(744,129204361674891),(746,3514641),(747,8855473062466562695215),(748,136904298438801),(751,1908920),(752,3514653),(754,1117019159747502185),(762,1085496168627699915),(768,3547439),(776,3547447),(777,11745337483),(784,16711950489),(785,3187043),(797,3187019),(798,14020088512500382474269),(801,9150666047630171045977),(803,3514703),(806,100949475365906288218857486),(810,3514711),(813,13651707586423332159504),(819,3514715),(825,11142315338119512449051),(826,8855274904080005603375),(827,13892968595),(832,3449191),(833,24830951459),(835,9224435015573344477323),(837,3416427),(842,2039984),(844,74357461319992925412966534),(849,11745443982),(852,10335928343),(854,13208332681418425950255),(855,972895731106103431),(859,68010194627865137105731722),(862,8670987641421523443850),(863,1040449725315760270),(869,2040039),(871,8707921675161204768911),(877,104581344635086152886091802),(879,8671005660219421343883),(880,1630361895893065770),(911,132506252345520),(919,1126036261721260214),(942,123709286916241),(978,111834272426525270594928690),(991,1053968771675086944),(1015,100949475365906288218857546),(1016,14832836817),(1017,1053956125748215946),(1021,9150621011629736509529),(1022,9150666047626010296409),(1028,3481903),(1032,128656753508527),(1034,1080987069696835665),(1038,8855473062466563088465),(1039,3481959),(1045,1540287703248658454),(1052,13892788359),(1054,11142315338119512449038),(1060,132506252411087),(1061,16779108567),(1062,14429667481),(1063,14429659278),(1066,13892968602),(1071,129205167112331),(1072,3514721),(1073,1974456),(1081,10537361542),(1085,8264798949191549976654),(1086,113809252540550),(1089,15101141148),(1090,8486430115490425069607),(1091,9113700496934939041888),(1093,9076770979992514510995),(1094,3449175),(1095,594278926599015239825683587153),(1096,16779256023),(1102,9150593984536427307062),(1106,13893066891),(1112,11745312907),(1113,10336018579),(1114,12550611091),(1117,12550627462),(1119,102816082477195),(1121,113811198787734),(1126,15033663581),(1128,96768768532615),(1129,12987016787981905813536),(1130,3416411),(1137,16175079569),(1138,123708951339206),(1142,9150404798711757217846),(1144,16108069073),(1148,96217603448967),(1149,127008761372879),(1151,190221686333514),(1152,190221350682650),(1153,1117021358502240355),(1154,3449203),(1156,132506856521904),(1158,8634008580482332213386),(1159,1053956125546889354),(1160,123709488234700),(1163,968387732895285383),(1166,12617964804669589348377),(1167,14429642890),(1170,14429937811),(1171,75566497644411818020651146),(1172,1666395639640449079),(1177,13892763783),(1184,100949106358957873603928081),(1185,1540297598852866070),(1187,1666400589724663858),(1188,8633913992245169733770),(1189,1396148323836420118),(1194,1126029114626760843),(1195,188022327394326),(1197,111225640025575111036100625),(1199,190221686333466),(1203,11476877451),(1205,16712130787),(1208,8633913992245169840270),(1213,113256207982670),(1214,1062978720112394410),(1218,123708950937745),(1219,14429659151),(1221,14020088508102268911676),(1222,1753174),(1223,136905708249301),(1224,74357424376962983069401222),(1225,13577366650333239574576),(1229,16175169744),(1230,123709622509772),(1231,136904298930380),(1232,995414828620832910),(1233,136901748301977),(1234,1504261104783187982),(1239,108203325476540737525571663),(1242,837755303000948879),(1243,221207),(1248,1053968769124950074),(1249,188),(1250,132506252378321),(1251,10335953035),(1252,1053968768856514614),(1257,16510541959),(1258,15101264077),(1259,1117016417008984216),(1262,1204366),(1265,13651153631024781942839),(1280,247613398214211335395356065798),(1281,15906717917),(1284,13356005721448725102666),(1287,1085496168627806416),(1289,74357461319992925412966543),(1290,1558314197057093658),(1291,114363102093451),(1293,13892763793),(1294,188022394642502),(1297,12987052816778052313120),(1303,8855364996965891448886),(1308,8633913996085943459883),(1322,136904701657304),(1324,16711549081),(1325,1121520016837714127),(1326,9076838540037728886919),(1328,135255434215622),(1332,14429692051),(1341,13355929156955920621615),(1347,1228939),(1354,12322888959833724805134),(1355,1441945),(1360,13355827335),(1364,8117522241875204046988),(1369,15101264025),(1377,16779256039),(1387,1540153),(1400,1163287),(1413,123709890822301),(1416,16510705851),(1417,16174776465),(1420,222108463186019),(1421,16174743697),(1423,132505110978665),(1425,9224214310052061986962),(1426,127008090284167),(1432,132506252443863),(1433,132502896591014),(1437,1261583),(1443,9113750042583590322314),(1444,15101190289),(1453,94909827478753528008081455),(1454,136904298856652),(1456,1117015863091470423),(1458,1666385744035799095),(1459,1117015867252736089),(1462,9224214310052397531275),(1464,98416425255046),(1465,963870386017198219),(1474,12483690652),(1475,8486511180284925698087),(1484,1013431426153570446),(1492,10537255051),(1494,1126031864010391722),(1499,11745280135),(1500,11745304711),(1503,6936818044912077586578),(1504,842269349062525062),(1513,10469777501),(1516,123709555376284),(1517,9150287705671201398812),(1518,1008908581582118970),(1519,1053944579131490446),(1521,9799082127),(1527,188022394642454),(1530,1053956125547159690),(1532,100949106403997718168330257),(1533,1013431426757615773),(1535,1080993118353318058),(1545,16510697658),(1554,136904298914000),(1556,2040049),(1562,9150620988537844391975),(1563,13208350699117684908079),(1565,8634112112688173015079),(1567,109412398870107956040917039),(1574,16778748061),(1575,123617129618052973334986786),(1576,10537345171),(1582,6774785364839402055363476773617711),(1588,132506252337328),(1594,2039983),(1601,9150422813660022513722),(1604,1116976278793887833),(1606,2039953),(1607,963853891463290969),(1611,684626314707836961),(1620,16175153383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521673 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e45b284191631 0x5bc396824d131a 0x1f34057833502e2 0x138c0a187850e8a) (w 0x171c30882010cce 0x241414586c90472 0x50e024857d0442 0x131c15c85f50691)) (q (w 0x27042c687890d5a 0x53416a8140829b 0xa6c1a9836d0f1a 0x128406e87850dda) (w 0x1242be81430086 0x8e42e38611011a 0x12605f82210d02 0x2fe2be81090085))) (q (q (w 0x7840aa83a70541 0x180425e837100b6 0x2a084c1a10472 0x1afa0a0c677035a) (w 0x15bc425817709f2 0x39c47886868287 0x1fe33b807f0016 0x3c416684fb14b9)) (q (w 0x50c03f85ad02a2 0x55c33b81c3011a 0x23440ab407f8102 0x39e040814103e2) (w 0x13da02ec08100b9 0xb941a98a1b0986 0x1dc43be844f0916 0x50e046820110c2)))) (q (q (q (w 0x7fc10e843f04c9 0x8220a6c2390b8e 0x5460b583210832 0x1dcc00086cb1139) (w 0x2634255808d0ee2 0x61998017085a 0x1df41308c290ef5 0x23427185270ee6)) (q (w 0x2340a1815b8ee2 0x67433981c08287 0x1a2c184814d02a2 0x114c0b986010b8e) (w 0x12dc0848239054e 0x1dd439e87731392 0x20442be8a39011a 0x2343b481430086))) (q (q (w 0x12400041438092 0x2052000c143011a 0x12623083ab0ae2 0x1a520a1c171015d) (w 0x4142e7414d83e2 0x54c058899082a3 0x2d1c0a8800b01ca 0x25541274151893e)) (q (w 0x5de641848682e7 0x5dc05783991295 0x67611c8611011a 0x7a0e0c29d17a5) (w 0x1241f5881501fa 0x13940e082690756 0x5460d8815081fb 0x67207ec00101fa))))) (q (q (q (q (w 0xa6a0cec0c501be 0x32341b741ff8552 0x804430819d015e 0x2340ff82390c22) (w 0x3f40d6857d150e 0x4cc28a40fd8002 0x2bc0b6801f102a 0x8e4308820110c2)) (q (w 0x407e81ff131a 0x11dc0eb87de81fb 0x21840578171110a 0x7fc11c86110402) (w 0x3f42be419d811a 0x15f207ec001033a 0xbd4534855d022a 0x2343e683350e5a))) (q (q (w 0x171c30082010cce 0x1e9c14586c90472 0x1441748a94822b 0x3440ab803300b6) (w 0xebc06280d3019e 0x24a441582bf061e 0x1e9c08a898d0736 0x1e143a287c90f8a)) (q (w 0x199c48280fd0f86 0x80411086470caa 0x84c12c40338002 0x7c40a682a30542) (w 0x171c308852709c6 0x5c413840fd8472 0x12cc057851705ea 0x1844100886104b2)))) (q (q (q (w 0x37c614857d0472 0x3f40a88a87018a 0x15f208ac52709c6 0x1cb45c38a690aba) (w 0x18442e38335015e 0x80411c86c90cce 0x4543c287cd0702 0x9843ef4115811a)) (q (w 0x62c0578171186a 0x128c11c8611011a 0x13ba0a6c221120a 0x73c0bc80d301a2) (w 0xa6c3c882fd06b2 0x1a0c10086550f02 0x67611089050736 0x1f7c1db835d0915))) (q (q (w 0x6740578171110a 0x24142be84a3029a 0x8e411080fd0c22 0x263429384e3011a) (w 0x26dc19540fd822a 0x1f341cd82bf04f2 0x3f43c287c50f4e 0x40198115131a)) (q (w 0x288c2ab82348067 0x1e443c78237058a 0x21844c687870f02 0x3f614586b90402) (w 0x7c4599836b0541 0x2d1a0a6c57d022b 0x21320cec1730362 0x123c07283eb1116)))))) (q (q (q (q (q (w 0x21840e0800b04d2 0xbd45e941d78402 0x7fe06f84b3091e 0x21840ff8a8703ad) (w 0xcc2b789d30402 0x10ac3f441d78002 0x25ec19483f50496 0xe0433641ff840e)) (q (w 0x75c4c6818b03fe 0x62e01986cb0002 0x15bc33e8c4f01ed 0xa0c1c7898d093a) (w 0x6e44a3804b0a9e 0x184410284ab0aae 0x3de11089050472 0x1e143a287cd0a3a))) (q (q (w 0xcc271818b0f86 0x54c08b86da8317 0x9a41f5800b01ca 0x70610086670382) (w 0x9bc259823f1635 0x70454380c501be 0x21842b789d31096 0x149c12c82050402)) (q (w 0x4540ce41c189c6 0x2a8426241158b5a 0x4540ceca130d32 0x7044c68b650932) (w 0x241410280af02da 0x88412c86110b8e 0x429384e30472 0x1f2a0e0c0330316)))) (q (q (q (w 0x1e143a287cd01ee 0x62c61481c10f86 0x2692019c03309c6 0x1e041548177130e) (w 0x112c0e282c682ef 0x1ec424d84c9089a 0x1a043d587a90f5e 0x16c4d2418b8442)) (q (w 0x191c1ad816d1292 0x70627281250402 0x716543851b1161 0x15f4024818b0382) (w 0xf240bb80dd015e 0x171c30882010c8e 0x68a024c0430472 0x8141fa87a5001e))) (q (q (w 0x6f40b284a303b6 0x10c0468049131a 0xcc0008221120a 0x12606e857c801f) (w 0x28a0c5c56b05e1 0xc5428b83670026 0x105c062829504d2 0xe3c0c5899107d6)) (q (w 0x153c2a984e50aaa 0x2bc24d857d02ea 0x1d043d7820501ba 0x18443c087ab0f52) (w 0x88448282390b8e 0x4c42b240138ad6 0x62c2c4838f098e 0xd2a051c56b0aee))))) (q (q (q (q (w 0x1ad40518555043e 0xc6415682e10556 0xaa446983eb075a 0x1e1c3c689c1090e) (w 0x241410088610c8e 0x15ac153868b0442 0x10ac1f583268147 0x71400541758ad6)) (q (w 0x15f427281750006 0x184400980a301ba 0x10c00782390b8e 0x1e02009c0010066) (w 0x28e1108905034a 0xc7418380110391 0x193446983f3079a 0x121c15482bf0fde))) (q (q (w 0x191c3c387890f1a 0x1a040b4820110c2 0x2a540e940118442 0xa8c0aa81e100b6) (w 0x252c28b823f022e 0x234c1d683f3079a 0x191c215835b04aa 0x8e4308820110c2)) (q (w 0x6f40bac28b0d36 0x263405181690022 0x23400785770026 0x411086810086) (w 0xdc53d400f8066 0x15f45c381a1187e 0x1f2414887c50f7e 0x2343e187850e8a)))) (q (q (q (w 0x1a2c11086810086 0x3e019800f054e 0x12fa008c17702c9 0x2bc2be816d09fa) (w 0x171c30884a101ba 0x3c008856f0472 0xcc02182010c8e 0x5d432140138002)) (q (w 0x20540f682950532 0x15f40b68163003e 0x171c30880dd015e 0x80432380110472) (w 0x4009898d0086 0x21cc59d40118066 0x191c59280f5134a 0xd52009c7810402))) (q (q (w 0xb3c52c825703c2 0x121c15483eb0026 0xa2c34d80430f1a 0x4c43d940138ad2) (w 0x16c5ef40378f5e 0xae440a8037067e 0xde4262801f098e 0x374057857d02da)) (q (w 0x80432384a10086 0x15a411c85c70c22 0xcc00080110026 0xa44024400f801e) (w 0x18442e3800f0f0a 0x3e01980430472 0x7ea008c3d70af9 0x29c2a340138536))))))) (q (q (q (q (q (q (w 0x131c00983530672 0xecc2be858d0d5a 0x1b8427581970a16 0x1804021808d0606) (w 0x1a2c11086810472 0x27043c48781054e 0x5b40f881b48027 0x7e06e80af0afa)) (q (w 0x171c30880430026 0x15bc60940138472 0x7ec255852701fa 0x171c00f80131852) (w 0x402182390c22 0x66a007c00f0066 0x5c4084401383c2 0x1e044428108803f))) (q (q (w 0xabc3c04033811a 0x21344da884e806f 0x28bc245877c8093 0x3c0468771014f) (w 0x3c0ad80f58002 0x23b426d40fd811a 0x30a418181cf142a 0x3d404682010cce)) (q (w 0x10c3b687710efa 0x234000800f01fa 0x3e066833c8003 0x3361f5842d0ff5) (w 0x18c0f281710031 0x1ca439a86e70e62 0x218446681a681eb 0xbdc38e40fd8402)))) (q (q (q (w 0x1bfc13186e682b7 0x5a60668b6682cb 0x5d60a0845510a9 0x184406e8c3b015d) (w 0x16320bbc2390b8e 0x1e343c4878f0992 0x884340808d02ee 0x476074811c8317)) (q (w 0xbaa0d1c2e70921 0x33c17e41a5822e 0x132425a41a78e12 0x1e343c4878f0f02) (w 0x9fc56b85988383 0x1e3c33a81010992 0x5c4057878d0f22 0x72614987de838b))) (q (q (w 0x1b240e287890fba 0xa2c308869b0d72 0x2614026857d0472 0x41e10181070282) (w 0x7120e7c5370281 0x2bc08e8015130a 0x1a6c11c861102e2 0x1f7a0e2c28b0d72)) (q (w 0x74e3c487dd13c6 0x15f4083898d038a 0x41e0e78221120a 0xbb41c541c58002) (w 0x12444ea84950b42 0x73e06f841f109a 0x9042138353023d 0xa2c34d84c9048a))))) (q (q (q (q (w 0x1e3c19a87ea823f 0x47c0e4878883af 0x1345c281e103ae 0x1040e7815d060a) (w 0x11f40d684e5024a 0x8e42e382010cce 0x1e3a08fc28b0d92 0x7260578085048a)) (q (w 0x30d43c481b90fbd 0x270c13f81c902e2 0x2a1c06280df02ba 0x23408f857d02a2) (w 0x37e11c861108fa 0x97c292831112f9 0x6b4099811d13ae 0x70208ec2390b8e))) (q (q (w 0x74c08e857d0286 0x8e430880df131a 0x37e11089050d02 0x15f208ec001038a) (w 0x4c208fc8110316 0x1724233413186be 0x213405c803f0416 0x1f9201fc1cf083e)) (q (w 0x2e63c587e313c6 0x126c4d78b650f1d 0x2340de80b90146 0x4c43764143931a) (w 0x50a098c7910f02 0xfc11089050d02 0x4cc2be4151823e 0x1f643ef83a30267)))) (q (q (q (w 0x5443c487db0f56 0x54608f82a70d16 0x6e64ea838b0929 0x75c12280ed07d6) (w 0x1041828883009a 0x804333847d02ba 0xa2c36482390b8e 0x26340a181d28083)) (q (w 0x1a040c5857d0082 0x54408f8221120a 0x476000811d0083 0x285c0788a5b0159) (w 0x27740ab853d08aa 0x19d4241805b02aa 0x23405d8171015e 0x8e43088b490c42))) (q (q (w 0x1cc2056c2210d02 0x2b43c487df066a 0xa2c33385c70d92 0x5d42be82010472) (w 0x18c23840ad8176 0x10ec2be80cf022e 0x1bc29e4063931a 0x68c612406f8bb2)) (q (w 0x23c4367411f883a 0xcbc19285048287 0x77c0a18b5d0926 0x69c057825f02da) (w 0x1bc310811f131a 0x18441008655035a 0x127c05682390b8e 0x47c01e898c80df)))))) (q (q (q (q (q (w 0x5c4057878d191a 0x8e4308806f0afa 0x45c13c403d815a 0x188408f898d0876) (w 0x1bc19a87310bb2 0x8e42e382010cce 0x1e24056828b0d92 0x5ea01ec03d0fbe)) (q (w 0xae402d8a090356 0x1e443c589c10122 0x2bc260840d0f1a 0x1a6c11c86110c02) (w 0xa9c345828b0d92 0x1cc2037c8110afa 0x1e243ec87df04c6 0x26142be806f02e2))) (q (q (w 0x80433380bb1022 0xa2c36482390b8e 0xd7c19d406f807a 0x1bb418183c7095a) (w 0x1e443c0878b0262 0x31d42be40ad8f1a 0x323405681770263 0x191c153868b00de)) (q (w 0x42a056c03d0402 0x4c2085c15508aa 0x1eac3ec87df0746 0x1bc05687890fb6) (w 0x1be01e82a70d16 0x1c5a056c001023a 0x2e1208ec7e300be 0x161458585ad0646)))) (q (q (q (w 0x24444ce849f0706 0x1ada0a1cb3105a2 0x1ec24888730786 0x62414781dd1616) (w 0xa8c1508383138a 0x238c0f881ad0e3e 0x5c405782b482a3 0x1bb20d1c57d02eb)) (q (w 0xd4c05787811282 0x68c10882d103ce 0x50c3238611131a 0x11c47182010472) (w 0x68e0a8857d02e2 0x24140a181d31319 0x402381a30442 0x2c42334143815a))) (q (q (w 0x124426841f000e 0x2cc45fd81c68093 0x5dc0b384d4834f 0x2e1418d857d03c2) (w 0xa9c0d380370662 0x23402382390c02 0xad4084811c806f 0x47611c861102e2)) (q (w 0xbe401b898d0022 0x1bdc1eb8062806f 0x1cc407981cb034e 0x1f643ef8263037e) (w 0xdc3c487cf0f56 0xa2c33385c70d92 0x50c02382010472 0x2b461480ad0002))))) (q (q (q (q (w 0x2b616c878e80c7 0x5402685c30201 0x14bc24e87090c46 0x1e443c785570242) (w 0x132079c73f0f1a 0x27400a84490296 0x9fc20c8496813b 0x5bc24e867b1386)) (q (w 0x3cc0578b6502c6 0x88430889050946 0x1fc2be898d0472 0x1fe27184ab0432) (w 0x2b64c680e90159 0x8cc02682870581 0x124422485a9079e 0x155c1f584030816))) (q (q (w 0x1e343c8878f050a 0x57414586c90e7e 0x3a623e807f007e 0x63424880550015) (w 0x1562b785a914d2 0x109c1ec84cf1401 0x1ecc1f582b904ba 0xc341f283e90fae)) (q (w 0x45c00581250162 0x55c0a98a8700b6 0x252c06280cb018e 0x15402681d7048a) (w 0x3a410280af02c6 0x15bc01f89d302ba 0x804333807f08fa 0x1ae411c85c70c22)))) (q (q (q (w 0x2fba01fc28b0d92 0x19ec11781cd0446 0x484096804b093a 0x1e343c8878f0aae) (w 0x1a6202ac2010caa 0x2c600281730b5a 0x672063c25f0361 0x5b405880c7168e)) (q (w 0x1545b280af0932 0x241401f898d0946 0x8e411086110b8e 0xfe03f84e30956) (w 0x20a02ac07b0af9 0x7642be407b8386 0x2c60f8857c8107 0x15f2065c1c30365))) (q (q (w 0x7a42be40e983be 0x1d603a857c81e7 0x15f2040c0810af9 0x17442be412192e2) (w 0x50e351857c825b 0x15f20a5cbf50af9 0x2ee42be415d96da 0x5ce139857c82cf)) (q (w 0x15f20bbc6bd0af9 0x70c0c1418d9186 0x67645f857c8307 0x15f20d5c1c3124d) (w 0x21542be41b3921a 0x70647c857c837f 0x15f20c2c1c30309 0x1e42be41c58b02)))))))) (q (q (q (q (q (q (q (w 0x71e309857c80f3 0x15f20e4c2d70af9 0x70c21d4035806a 0x73e5e0857c8397) (w 0x15f204fc09f0af9 0x15442be41ad835a 0x76625d857c83af 0x15f20eec3e70af9)) (q (w 0x70c11d41b5836a 0x4be097857c83bf 0x15f20f3c5830af9 0x4ec2be41e9976e) (w 0x17602e857c8277 0x2fa0d8c1c30361 0x8542be40bf8386 0x5060a0857c8387))) (q (q (w 0x15f20f6c8110af9 0x5442be40e781ce 0xbe004802e82a3 0x21e04480870031) (w 0x13fc004808d0e5d 0x8c01280e906a2 0x4040814102ae 0x256c03986ec8047)) (q (w 0xa2c11c869b0c22 0x91a039c7890f0a 0x1cc3c6408998a2 0x1b7a039c0230f1e) (w 0x5c40e9407780ee 0x184448280e9815e 0xbc0e9c2390442 0x8e03980010046)))) (q (q (q (w 0x1e143c782ef0f19 0x2d82039c7870e7e 0x7c6005844701b6 0x7c20fdc13309b1) (w 0x5540ab80c50152 0x2a60178a9500b6 0xbc38a80cf09e5 0x1eca0f8c7dd0f12)) (q (w 0x1ebc3d887410332 0x2a20ccc7a70f52 0x74c0d681c5102a 0x80432380730332) (w 0x1ce0118001005e 0x1f7c3d5835b08d9 0x1cc3e287dd0fb6 0x8e0118001005e))) (q (q (w 0x2c4c04b813f051d 0x1c427b837b03ee 0x1bf402f86e480e3 0x2d9c64b822b010e) (w 0x17e0b8802f0012 0x2bc0058c51029d 0x2403b805f1072 0xa2c336817100e2)) (q (w 0x39c11c86110c02 0x1e1202fc0010046 0x1844482805f01d2 0x39c01782390442) (w 0x1cc202fc0010046 0x13640af88390302 0x1c402f87c50dee 0x8c000800900ee))))) (q (q (q (q (w 0x184417c817480bf 0x401781c50472 0x8c455440718046 0x1541c4858b10e6) (w 0xdcc09780e100ae 0xa8414781330312 0x15e05881ad0546 0x1bc43d9808708d9)) (q (w 0x3172039c02f0f62 0x18040b8807303a6 0xbc10086470472 0x1cc0e9878480e7) (w 0x4017807100ae 0x2c7a02bc05f0046 0x8fc236842706a6 0x1c61fa81f70546))) (q (q (w 0x1c437b835d08d9 0x1f143ee87df0f56 0xbc011805f00ae 0x15e64680238002) (w 0x8a02fc39b01dd 0xd840a740238262 0x15c0048077027a 0x106413c40578002)) (q (w 0x5bc24e87df0cf6 0x1c60578b6502e2 0x1a0c03880570f09 0x88430889050736) (w 0x138c000802f0472 0x6940a940578046 0xbfc3c880c5089e 0x18441cd868300e2)))) (q (q (q (w 0x1ce11089050472 0x2343c28b87015d 0x1cc01182390c22 0xbc271802300ae) (w 0x26bc05140238002 0x884340808d037a 0x240ed817d03f6 0x7b41598043005e)) (q (w 0x4c401180010022 0x44011818a8023 0xbe408e81f080af 0x44000802f00ae) (w 0x7c37640578046 0x1ce100864717f2 0x296203bcc8d00ad 0x1e2426c81a10026))) (q (q (w 0xbc046803300e6 0x4f4165814e8027 0x20e404487308067 0x7c1a184d902be) (w 0x2fc00980330212 0x15c11c860100ee 0x10c0088001011a 0x71c00540118046)) (q (w 0x4f40a7816718a2 0x60402640138f0a 0x7e0968167029a 0x2d9c011c1950e19) (w 0x196c0b0815f003e 0x24142e382050012 0x5b4096813b0442 0xbc11c8611015e)))))) (q (q (q (q (q (w 0x4008809f0026 0x7440998710803f 0x814017801f0f96 0x44000809f0026) (w 0x3cc0da401f8262 0x8e430880af02da 0x4400f809f0026 0x88c02540138002)) (q (w 0x1e442ab81cd17de 0x88444682c50f1e 0xce1fb82bc803f 0x16b425f84450bbd) (w 0x45c0f7404b975a 0x314068815304ee 0xac411f886280af 0x127433d80570096))) (q (q (w 0x5b40b1816f0932 0x241400f80af16ca 0x2411c82210c22 0x4c0d884ab005e) (w 0x1b2c00884e30002 0x24cc3c0401f8022 0x24045ee830310e6 0x3140a9811705d6)) (q (w 0x374162802f01c6 0xa9c30885c711aa 0x7c02180090472 0x304a009c0010026) (w 0x4c008804b8ad2 0x12645b24011803e 0x4401680008027 0x1b2c01f4001811a)))) (q (q (q (w 0x732008c00100c6 0x1e443c78bef044a 0xf4200fc2010caa 0x19ec02b8277073e) (w 0x7c5b2819f093a 0xac00c802902de 0x7844d0801f80b6 0x174249803107d6)) (q (w 0x2cc614884918d2 0x1804482801106ee 0x80411c82210caa 0x12ac000808d09c6) (w 0x24409a401180c6 0x1e3c1cd80150aae 0x15bc2b48031015a 0x2342ca82a70b5e))) (q (q (w 0x1e2c3c8800100c6 0xa240b540578022 0x14ac19683650ac6 0x1c94048863d02f6) (w 0x1e1c39f8001002a 0x4840df40158a1a 0x5b405c80dd0102 0x15bc2b480af0062)) (q (w 0x16bc30885c7120a 0x2342ca82390442 0x42a008c0630022 0x1ce04081c31752) (w 0x109c1e982250031 0x78426382b900b6 0x6ec5cc8b5b07d6 0x15a00cc493141e))))) (q (q (q (q (w 0x11c08340118022 0x30a401e40578002 0x15e0008057007b 0x2e641f581e1003d) (w 0x1744248c690926 0x1954271807f06ee 0x241411c86010402 0x12ac008802f0442)) (q (w 0x1c2200fc00100ae 0x1b2c00f406580ca 0x1bc020401f80ae 0x2b202bc001008e) (w 0x1e2c3c7878d002a 0x1a6c00487910dda 0x7c5a4828b0d92 0x1ca00ac0010022))) (q (q (w 0x2405c80dd013a 0x241411c85c70c22 0xbc000801f0442 0x6200ac0150022) (w 0x1744248c690592 0x1954004801506ee 0x8e42e386010402 0x7c02b802f0002)) (q (w 0x35438b40158022 0x79403387188033 0x16c00c8165107a 0x1884085807300ca) (w 0x2d2400a80bb1852 0x199c14586c90012 0x8e42e386010402 0x460088001003e)))) (q (q (q (w 0x1c200ac00101be 0x8e41108611120a 0x5440d187890e8e 0x138c031802f002a) (w 0xbe401f40158002 0x2e1200cc0150002 0xfc05681a703ea 0x7e00c80150002)) (q (w 0x157a02bc0b10105 0x31428b894b048a 0x15bc09c89d30306 0x1760008011034e) (w 0x4545098af10a2d 0xc40e58013022e 0x2bc0b6805700ba 0x6400f80c7040a))) (q (q (w 0x88430885c7120a 0x5401f88e30472 0x4e0008011011a 0x4c365803d0001) (w 0xa041fe85008027 0x1f743ec87df04c6 0x11f402080370f12 0x804333828b0d92)) (q (w 0x400982390b8e 0x73200ac063005e 0x14341ee844304ce 0x1e443c5878f0f1a) (w 0x4c14586c90d36 0x3dc3f240198002 0x3743e8801f8fc6 0x31c057816303ce))))))) (q (q (q (q (q (q (w 0x5411c85c70c22 0xa9200cc0190026 0x16c4d2834106ae 0x45c08d811902aa) (w 0xc418183910ab6 0x23404a80490e4a 0x1e1c39f82010c8e 0x2b201bc0010f02)) (q (w 0x1bb401b85951096 0x443c8878b11c6 0x4c000801909ae 0x5b402b4011802a) (w 0x184406380af01ba 0x7a01bc2390b8e 0x5400887d10e92 0x6400880370026))) (q (q (w 0x44025806e8023 0x4461480130002 0x199c2e383348023 0xe0410082390d92) (w 0x405087230ed2 0x604680110efa 0x2952008c4490349 0x4e2b484dd0842)) (q (w 0x560d987f305bd 0x2fba00cc5f50699 0xc045f7401f8576 0x255c00f82bf052e) (w 0x2fbc15f8300806f 0x1c5200fc01f12ae 0x12da01ec70d1056 0xfe3e387c5068a)))) (q (q (q (w 0x2020c5930001 0x49c00040498256 0x15e09480008097 0x202ec28d0001) (w 0x9f4000406384f6 0x19e13a800080cb 0x2037c26b0001 0x22ec0004071916a)) (q (w 0x1de0a3800080e7 0x203fcb110001 0x574000408397fe 0x2260b98000810f) (w 0x2048cbbf0001 0x2494000409582ee 0x2764d18000812f 0x204fc19d0001))) (q (q (w 0x6ac00040a1989a 0x2a642f80008147 0x2056cb230001 0x1e400040af8a9a) (w 0x2c60e4800080f3 0x201ac0350001 0x75c00040b3839e 0x2ee0ec80008173)) (q (w 0x205fc8a50001 0x32400040c781f2 0x32648187dc8003 0x35602089550129) (w 0x127c06a80870129 0x129c23440878082 0xe5c20840958952 0xc4c0bc83150736))))) (q (q (q (q (w 0xdd41a740d585f6 0x63200cc49b0032 0x5401380250112 0x1fc04080790296) (w 0x7fa013c0b90aea 0xa2c336803103ba 0x22605c857500fe 0xafc21e839b044d)) (q (w 0x1f143e380dd8f4e 0x223448280890ee2 0x1fc01880270442 0x52013c0b90aea) (w 0x20403c814b1542 0x27c00540898172 0x8c062816700e2 0xc4016803301c6))) (q (q (w 0x2e42ba807f0112 0x11fc1cd81e28047 0x644018802307ea 0x15d403f80270112) (w 0x3743e240238172 0x88444689050046 0x9c0c8802d0112 0x2e4018857500fe)) (q (w 0x22405881408047 0x8a013c08102ae 0x9400a4023811a 0x1e40c680010296) (w 0xe2000c0b90102 0x1d4005401587ee 0xf406c80b30286 0xc400a8153018a)))) (q (q (q (w 0x405c82010caa 0xce00a803c805b 0x1540e08159018a 0x4100802d0caa) (w 0xca000c0b90062 0x19540f480c501b6 0x4013820100e6 0x142000c0b90062)) (q (w 0x33c06882e904b6 0x8b4323866701a6 0x8043df832b0492 0x21c1cd830f0f8e) (w 0xafc3a287c30ee2 0x401387c50f4e 0x2e401880230aee 0x11d43bc4001811a))) (q (q (w 0x8e3bd87770efa 0x31401a8133003d 0x4405c815302aa 0x15c00540118922) (w 0xf44062815303d2 0x9c1cd801107d6 0x80432a80310176 0x23409880010172)) (q (w 0x2f6a000c0b9018e 0x461d5829508a2 0x30da00fc36f170d 0x9e3ef87e50bca) (w 0x9c3be402d8202 0x140c2358062804f 0x90c04940358082 0x2024014403d83fa)))))) (q (q (q (q (q (w 0x78448440298452 0x207c61b84c70906 0x250c38e40518452 0x7403d40558fd6) (w 0x28a031c15502a6 0x1ac0aa4075841e 0x1454447824a80f3 0x218432a80a702b6)) (q (w 0x11ec3e3407b8062 0x21e020890e8103 0xe6c22784ef0881 0x1c740698359061e) (w 0x1c0c383870d0e2a 0x195400a80330a2a 0x5610088610cce 0x1c443e280cf1055))) (q (q (w 0x2b0c00a87a70ee2 0xce10086550082 0x1e9c3b880810f89 0x226054800a8103) (w 0x24e05689670015 0x27e2d681850d31 0x29e0188b670479 0x212a058c0fb0df9)) (q (w 0x9404340b38082 0x1c03e817f00ea 0x15c2b7818e800f 0x114056408781d6) (w 0x23404b8088808b 0x1c436580a6815b 0x2b4000808d0112 0x1f5c04a87c28173)))) (q (q (q (w 0x1fc2ba8033119a 0x1c405680310172 0x10404480a10136 0x77c4c94033811a) (w 0x12cc056c7c90f9a 0x80414588610d36 0x428888150d96 0x32a442680330086)) (q (w 0x94c2e240b98066 0x55205dc695064e 0x15ac05d40c797c6 0xb0c1d0812281a3) (w 0xcdc01e86e1017a 0x1f143df87cb0f9a 0x1f0c3d38771170e 0x1a2c06380d10966))) (q (q (w 0x8e415388610c22 0x404680b90402 0x25c42680330086 0xeac04e8bd2807b) (w 0x2054056807b03fe 0x1a6c33682010a22 0x10c04680310516 0x404f8092813b)) (q (w 0x11ca049c4a1011a 0x24c04080af1852 0xa2c336809d018e 0x4046803d0062) (w 0x4c04040938066 0x1c405380310942 0x52009c001011a 0x128c009807b05aa))))) (q (q (q (q (w 0x24c04d8071014e 0xc41008221120a 0x401984a1007a 0x1e40314013811a) (w 0x160008013000a 0x35c0cd401380e6 0x1fc5a3819700de 0x21c000849f0092)) (q (w 0x4c105808d000a 0xf941c7842e802b 0x6c12881128067 0xcc2b5848d109e) (w 0x40c03083ef07d6 0x21841058015119a 0x45c07582010cce 0x4e00980050096))) (q (q (w 0xc400ac8cd05d5 0x1408b804b0026 0x9b42eb4005811a 0x65c43080290762) (w 0x86a009c0830402 0x10040db8439016a 0x1c6c136848306c6 0x254130877b0dfa)) (q (w 0x3f400880cd1912 0x80443088cd09c6 0x1804015828b0d92 0x65c01a40118472) (w 0x1f343e2888704da 0xa2c36480110ee2 0x127c04680411122 0x127c009852700fe)))) (q (q (q (w 0x56450d805b0166 0x10404480a101ca 0x6bc426808d0002 0xb8c40e4011800a) (w 0x218400783ab07d6 0x1a0411c86110402 0x9fc04840138442 0xfc3e4898b032e)) (q (w 0xa2c36480130f9a 0x21841d8801f119a 0x4e04680430402 0x1ff428382170df9) (w 0x1172007c00f019a 0x7c009800f07be 0x80443088cd0762 0x23402182210d02))) (q (q (w 0x213400084a111f6 0x6bc12384f70022 0x4e614800f800a 0x3341a9887d0031) (w 0x88434082690756 0x1c4435482f28033 0x1dc443d8b870f96 0x233400780130032)) (q (w 0x8e43088333048e 0x425088fb0086 0x4442681af011a 0x802007c097000a) (w 0x245c17d88cd0352 0x45c002807300fa 0x1dc2007c00f0096 0x233410080fd0182))))))))) (q (q (q (q (q (q (w 0x12ac36581690023 0x284002808d0062 0x4e459800f0082 0x257c31d830b02f1) (w 0xfb41b183690736 0x80433383ab191e 0x6611089050946 0x14c18b805b0115)) (q (w 0xbec03680ff0b7e 0xfc4220803b010a 0xe6c4af80cf07f6 0x1dc43968b870e22) (w 0x241416e84a30032 0x442ea86670c22 0xccc10082390442 0x4c46684e30062))) (q (q (w 0x3c00080891166 0x28400284f7011a 0x199c47f40118082 0x23341a882fb0402) (w 0x4403e817f004a 0xc400280410142 0x2a008c08d001e 0x660028013817e)) (q (w 0x1c1c28380510005 0x9a41fb82dd03d6 0xc4021828b0cda 0x29545b3401f811a) (w 0x17a019c26907d6 0x1c445b380cf0ad2 0x7e401987710772 0x128405080a3119a)))) (q (q (q (w 0x4400082010caa 0x3c05f808d0062 0xd600c88b3000a 0x1dc4388839b1239) (w 0x1dc05281528077 0xcc01ec44917a6 0x16b453082b90076 0x80432a84a1006a)) (q (w 0x23400780310022 0x1f12019c0191166 0x56402d801f087a 0x28c46681f916e2) (w 0x1405f84f70142 0x88448280191166 0xc400880010086 0xd6019808d001e))) (q (q (w 0xfdc1f980d50699 0x144c1a9805b191e 0x19b428a801f04d2 0x88448284a30516) (w 0xc7a00fc08d0062 0xe6c1f58b67019e 0x11741dc8711098e 0x19543b88b870f7e)) (q (w 0x7a01dc0310402 0xd42d6803b007a 0x23400c88b30066 0x2fc000801109ee) (w 0x2fc0038005001e 0x1404680010022 0x45c0258014800b 0x3c0188005000f))))) (q (q (q (q (w 0x32340534005811a 0x2a4044806300e2 0x74004808d0002 0x3e002815302aa) (w 0x2dcc0538c8d00c5 0x460a98009011a 0x2a5a00ac04500e9 0xa5c3d84019830e)) (q (w 0x20407180bb07ea 0x542d680191426 0x80432a801101b2 0x234000800f0942) (w 0x554062802f0012 0x512004c00502a6 0x364005400f815e 0x2405f84f7001e))) (q (q (w 0x140a98155003a 0x16002802f000e 0x1e5ec898f0921 0x298401b80e307d6) (w 0x80432a888305b6 0x4dc15d40098062 0x241401584a301c6 0x8e411086470c02)) (q (w 0xd4c3ae83a90402 0x275c0c980590132 0x13dc0f98c8d0546 0x2a402d80c50002) (w 0xc4020809b0142 0x55400e8089012e 0x2e046800502a6 0x434a81e10051)))) (q (q (q (w 0x1b944a186fc801f 0xa410081e50caa 0x3c0a483770006 0x65c00581cb1106) (w 0x25c055803100ca 0x402080890142 0x7402d80c5011a 0xe002815302aa)) (q (w 0x16b402e891f0011 0x2dc406580a300ce 0x23400084f7138e 0x54c0aa801d018a) (w 0x2600184a1000a 0x184404280ed1869 0xf1c3f3400b8472 0x44427087eb0192))) (q (q (w 0xf6c530800b048a 0x31401181b907d6 0x234153868b0942 0x9fc02e8883011e) (w 0x16b409c80bb1386 0x5540a980e5002a 0x40728013011a 0x140a98155003a)) (q (w 0x1a005c0090006 0x1b2c16f88e5133e 0x1e2d680051106 0xb422c817b0fc5) (w 0x1b24340802300aa 0x88413f86550d36 0x13453082010516 0xddc1a381251386)))))) (q (q (q (q (q (w 0x16b4003806906a6 0x72c05580af0146 0x2c01880f116e6 0x400184a10012) (w 0x55400e80c5011a 0x2aca001c00502a6 0x23401880e307d6 0x54c0628003109a)) (q (w 0x1e0398003800a 0xe407a81d50e39 0x6e401883eb002e 0x199c441808d023e) (w 0x1b2c11c86010402 0x323402581170002 0x2661480050006 0x199c005c1d500a9))) (q (q (w 0xe1c02682010caa 0x55c0188149018a 0x45c003806b0416 0x12c0028883011a) (w 0x55a007c0090006 0x212c075849f020a 0x1044e180b700de 0x11bc1df86ae8023)) (q (w 0x2cc407585c905a2 0x4e00280030096 0x38c50e85490e19 0x12441f58017057a) (w 0x240417586830892 0x199c48284a30736 0xc410082210caa 0x275c15b83a9011a)))) (q (q (q (w 0x340088013002b 0x220c08b800f000e 0x24001804b000a 0x220c08b8014801f) (w 0x34004804b000a 0x1fa2008c00300e6 0x13c0584013804e 0xfac106801308b2)) (q (w 0x270c0dc804d04fe 0x17840068883011a 0x1a0414586b90402 0x1fc44cd400d8442) (w 0x345988a030b42 0x55c02d80210056 0x4e410580eb010e 0x1cc11c86010022))) (q (q (w 0x45c0008009001e 0x600180050096 0x10a406182510219 0x36c0ab801b021e) (w 0xc02b804b000e 0x270a000c0050002 0x25ac041400980de 0x94487400d80fe)) (q (w 0x34003807d1266 0xc00480010092 0x260008005008e 0x1600280470001) (w 0x314075800b0061 0x80449986550cce 0x234002804d000e 0xc02581170012))))) (q (w 0x20e403940058002 0x18001000a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h45 h55 h57 h59 h61 h79 h80 h84 h95 h96 h97 h109 h111 h119 h126 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521673 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u57 Z1245 57),Z2236,Z3543⟩,⟨(R u79 Z346 79),Z1507,Z2450,Z3787⟩,⟨Z588,(R u45 Z1860 45),(R Z2747 u119 119),Z3918⟩,⟨Z962,Z2053,(R Z3094 u59 59),Z4053⟩⟩,⟨⟨(R u65 Z127 65),Z1342,Z2257,Z3604⟩,⟨(R u1 Z423 1),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3829⟩,⟨(R u45 Z638 45),(R u34 Z1922 34),Z2782,Z3943⟩,⟨Z1038,(R u57 (R u45 Z2083 45) 57),(R Z3200 u61 61),Z4099⟩⟩,⟨⟨(R u65 Z225 65),Z1397,(R (R u45 Z2297 45) u61 61),Z3682⟩,⟨(R (R Z509 u66 66) u90 90),Z1764,(R Z2643 u119 119),Z3862⟩,⟨Z716,(R Z1984 u55 55),(R (R Z2907 u119 119) u128 128),Z3993⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),Z3325,(R Z4123 u126 126)⟩⟩,⟨⟨Z307,(R Z1470 u61 61),Z2348,Z3735⟩,⟨Z548,Z1799,(R u84 Z2691 84),Z3885⟩,⟨Z795,Z2025,Z2977,Z4029⟩,⟨Z1182,(R Z2217 u111 111),Z3456,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 Z1254 57),Z2242,Z3574⟩,⟨Z373,Z1520,Z2460,Z3801⟩,⟨Z595,(R u45 Z1872 45),(R Z2752 u119 119),Z3924⟩,⟨(R u84 (R u82 Z998 82) 84),Z2059,(R Z3118 u128 128),Z4059⟩⟩,⟨⟨Z146,(R Z1363 u59 59),Z2262,Z3632⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3833⟩,⟨(R u79 Z656 79),(R u98 Z1942 98),Z2871,Z3949⟩,⟨Z1063,Z2117,(R u63 Z3246 63),Z4106⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1415 u20 20) u32 32),Z2329,Z3688⟩,⟨Z516,Z1769,Z2652,Z3873⟩,⟨(R Z721 u80 80),(R (R Z2005 u111 111) u119 119),(R u57 Z2920 57),Z4007⟩,⟨Z1140,Z2170,Z3333,Z4137⟩⟩,⟨⟨Z330,Z1480,(R Z2377 u109 109),Z3741⟩,⟨(R u79 Z555 79),(R u34 Z1810 34),Z2710,Z3900⟩,⟨(R u18 (R u1 Z840 1) 18),Z2029,(R u127 Z3049 127),Z4034⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z2222 u111 111),Z3495,(R Z4164 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1286 u81 81) u90 90) u121 121),Z2247,Z3579⟩,⟨Z379,(R u63 Z1566 63),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3810⟩,⟨(R Z614 u80 80),(R (R Z1900 u97 97) u109 109),Z2757,Z3931⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u45 Z2065 45),(R Z3123 u128 128),(R Z4064 u126 126)⟩⟩,⟨⟨Z194,Z1375,Z2273,Z3639⟩,⟨(R u65 Z450 65),(R u98 Z1735 98),(R (R Z2615 u55 55) u59 59),Z3840⟩,⟨Z674,(R u98 Z1949 98),(R Z2882 u55 55),Z3955⟩,⟨(R (R Z1070 u81 81) u86 86),(R u34 Z2134 34),(R u63 Z3265 63),Z4112⟩⟩,⟨⟨Z261,(R u96 (R u84 Z1437 84) 96),(R u45 Z2333 45),Z3719⟩,⟨Z528,Z1781,(R Z2670 u20 20),Z3877⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R Z2010 u111 111) u119 119),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4017⟩,⟨(R Z1155 u55 55),(R Z2193 u59 59),Z3341,Z4143⟩⟩,⟨⟨(R u79 Z335 79),Z1490,(R u63 (R u45 Z2385 45) 63),Z3760⟩,⟨Z562,(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),Z3906⟩,⟨Z935,Z2040,(R u127 Z3062 127),Z4041⟩,⟨(R u96 Z1217 96),Z2227,Z3521,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1299 18),Z2253,Z3593⟩,⟨(R Z405 u80 80),(R u96 Z1643 96),Z2488,Z3823⟩,⟨(R u45 Z625 45),(R u34 Z1910 34),Z2768,Z3936⟩,⟨Z1025,(R u57 Z2074 57),Z3195,Z4087⟩⟩,⟨⟨(R u1 Z211 1),(R Z1390 u95 95),(R u45 Z2283 45),Z3651⟩,⟨Z472,Z1746,Z2623,Z3858⟩,⟨Z695,Z1965,Z2898,(R Z3960 u126 126)⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),(R u63 Z3270 63),Z4118⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1447,(R u45 Z2339 45),Z3725⟩,⟨(R u79 Z539 79),Z1792,(R u84 Z2680 84),Z3881⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2016,(R u57 Z2968 57),Z4023⟩,⟨(R (R Z1177 u95 95) u119 119),Z2204,Z3422,Z4153⟩⟩,⟨⟨Z342,(R Z1496 u95 95),(R u63 (R u45 Z2396 45) 63),Z3765⟩,⟨Z572,(R u98 Z1839 98),Z2743,Z3913⟩,⟨(R u84 Z950 84),Z2046,Z3085,Z4046⟩,⟨Z1235,Z2231,Z3538,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1247,Z2239,Z3553⟩,⟨Z349,Z1509,Z2456,Z3789⟩,⟨Z590,(R u45 Z1866 45),(R Z2748 u119 119),Z3920⟩,⟨Z963,Z2054,(R Z3096 u59 59),Z4054⟩⟩,⟨⟨(R u65 Z128 65),Z1344,Z2258,Z3611⟩,⟨(R u1 Z424 1),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R u79 Z645 79),(R u98 Z1932 98),(R (R (R Z2804 u86 86) u114 114) u126 126),Z3944⟩,⟨Z1039,Z2094,(R Z3201 u61 61),(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z231 65),Z1398,(R (R u45 Z2299 45) u61 61),Z3683⟩,⟨(R (R Z510 u66 66) u90 90),Z1765,(R Z2645 u119 119),Z3864⟩,⟨(R Z718 u80 80),Z1985,(R (R Z2909 u119 119) u128 128),Z3995⟩,⟨Z1129,(R u98 Z2158 98),Z3327,Z4133⟩⟩,⟨⟨Z310,(R Z1471 u61 61),Z2368,Z3737⟩,⟨(R u79 Z550 79),(R u34 Z1800 34),Z2700,Z3886⟩,⟨(R u18 (R u1 Z833 1) 18),Z2026,Z2978,Z4030⟩,⟨Z1185,(R Z2218 u111 111),Z3458,Z4160⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1256,Z2243,Z3575⟩,⟨Z375,(R Z1521 u32 32),Z2461,Z3803⟩,⟨Z607,Z1875,Z2753,Z3926⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2060,(R Z3119 u128 128),Z4060⟩⟩,⟨⟨Z159,(R Z1364 u59 59),Z2266,Z3633⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1669 1) 34),Z2594,Z3835⟩,⟨(R u79 Z658 79),(R u98 Z1943 98),Z2872,Z3950⟩,⟨Z1064,(R u34 Z2122 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4108⟩⟩,⟨⟨(R u65 Z238 65),(R u96 (R u84 Z1425 84) 96),(R u45 Z2330 45),Z3707⟩,⟨Z520,Z1777,Z2653,Z3874⟩,⟨(R Z723 u80 80),(R Z2007 u119 119),(R u57 Z2922 57),Z4009⟩,⟨(R Z1151 u55 55),Z2174,Z3335,Z4139⟩⟩,⟨⟨(R u79 Z331 79),Z1481,(R (R Z2378 u109 109) u126 126),Z3756⟩,⟨(R u79 Z556 79),(R u34 Z1811 34),(R (R Z2721 u55 55) u61 61),Z3901⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2030,(R u127 Z3050 127),Z4036⟩,⟨(R u84 Z1214 84),Z2223,Z3496,(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1290 18),Z2249,Z3582⟩,⟨Z383,(R u63 Z1568 63),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3813⟩,⟨(R Z616 u80 80),(R (R Z1903 u97 97) u109 109),Z2761,Z3932⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u57 Z2067 57),(R u127 Z3165 127),Z4079⟩⟩,⟨⟨(R u1 Z205 1),Z1387,(R u45 Z2277 45),Z3641⟩,⟨(R u65 Z452 65),(R u98 Z1736 98),(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨Z679,Z1958,(R Z2883 u55 55),Z3956⟩,⟨(R (R Z1072 u81 81) u86 86),(R u34 Z2137 34),(R u63 Z3266 63),(R Z4113 u126 126)⟩⟩,⟨⟨Z262,(R u96 (R u84 Z1438 84) 96),(R u45 Z2335 45),Z3721⟩,⟨Z532,Z1789,(R Z2671 u20 20),Z3878⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2011,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4018⟩,⟨Z1158,(R Z2195 u59 59),Z3392,Z4145⟩⟩,⟨⟨Z336,Z1493,(R u63 Z2388 63),Z3761⟩,⟨Z565,(R u98 Z1836 98),Z2731,Z3907⟩,⟨Z936,Z2042,(R u127 Z3063 127),Z4042⟩,⟨(R u96 (R u84 Z1225 84) 96),Z2228,Z3524,(R u96 (R u84 Z1225 84) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1303 18),Z2254,Z3594⟩,⟨Z406,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u57 Z2499 57),Z3826⟩,⟨(R u45 Z627 45),(R u34 Z1911 34),Z2776,Z3938⟩,⟨Z1027,(R u57 (R u45 Z2076 45) 57),Z3196,Z4091⟩⟩,⟨⟨(R u1 Z212 1),(R Z1392 u95 95),(R u45 Z2287 45),Z3661⟩,⟨Z486,Z1751,Z2634,Z3859⟩,⟨Z703,(R Z1979 u55 55),Z2901,Z3981⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),(R u63 Z3272 63),Z4119⟩⟩,⟨⟨Z300,Z1453,Z2341,Z3726⟩,⟨(R u79 Z543 79),(R Z1794 u97 97),Z2681,Z3882⟩,⟨Z788,Z2019,(R u57 Z2969 57),Z4025⟩,⟨(R (R Z1179 u95 95) u119 119),Z2205,Z3427,Z4154⟩⟩,⟨⟨(R u79 Z343 79),(R Z1497 u95 95),(R u63 Z2399 63),Z3773⟩,⟨Z573,Z1852,Z2744,Z3914⟩,⟨(R u84 Z951 84),Z2047,Z3086,Z4048⟩,⟨Z1236,Z2232,Z3539,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 Z1248 57),Z2240,Z3560⟩,⟨Z353,Z1510,Z2458,Z3799⟩,⟨Z593,(R u45 Z1867 45),(R Z2749 u119 119),Z3922⟩,⟨(R Z969 u81 81),Z2055,Z3105,Z4056⟩⟩,⟨⟨(R u65 Z129 65),Z1349,Z2259,Z3613⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3831⟩,⟨(R u79 Z646 79),(R u98 Z1936 98),(R (R (R Z2805 u86 86) u114 114) u126 126),Z3945⟩,⟨Z1044,(R (R (R Z2115 u97 97) u109 109) u121 121),(R u63 Z3235 63),Z4103⟩⟩,⟨⟨(R u65 Z232 65),Z1404,(R (R u45 Z2300 45) u61 61),Z3684⟩,⟨Z512,Z1766,(R Z2646 u119 119),Z3866⟩,⟨(R Z719 u80 80),Z1988,(R (R Z2910 u119 119) u128 128),Z3999⟩,⟨Z1130,(R u98 Z2160 98),Z3328,Z4135⟩⟩,⟨⟨Z319,(R Z1473 u61 61),Z2370,Z3738⟩,⟨(R u79 Z551 79),(R u34 Z1801 34),Z2706,Z3895⟩,⟨(R u18 (R u1 Z836 1) 18),Z2027,Z2991,Z4032⟩,⟨Z1192,(R Z2219 u111 111),Z3488,(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z1273,Z2244,Z3577⟩,⟨Z377,(R u96 Z1529 96),Z2472,Z3805⟩,⟨(R Z612 u80 80),Z1881,Z2755,Z3928⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2063,(R Z3120 u128 128),Z4061⟩⟩,⟨⟨Z172,(R Z1366 u59 59),Z2267,Z3635⟩,⟨(R u65 Z447 65),(R u34 Z1719 34),Z2597,Z3837⟩,⟨(R Z669 u109 109),(R u98 Z1944 98),(R Z2880 u55 55),Z3952⟩,⟨Z1065,(R u34 Z2128 34),(R u127 Z3253 127),Z4109⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1426 96),(R u45 Z2331 45),Z3716⟩,⟨Z521,Z1779,Z2655,Z3875⟩,⟨(R u79 Z761 79),(R (R Z2008 u111 111) u119 119),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4013⟩,⟨(R Z1153 u55 55),Z2179,Z3337,(R Z4140 u126 126)⟩⟩,⟨⟨Z333,Z1482,(R (R Z2379 u109 109) u126 126),Z3758⟩,⟨(R u79 Z557 79),(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),Z3902⟩,⟨Z917,Z2031,(R u127 Z3051 127),Z4038⟩,⟨(R u84 Z1215 84),Z2224,Z3505,(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1293 18),Z2250,Z3589⟩,⟨(R Z400 u80 80),(R u63 Z1571 63),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3816⟩,⟨(R Z617 u80 80),Z1905,Z2762,Z3934⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2068,(R (R (R Z3175 u109 109) u121 121) u126 126),Z4081⟩⟩,⟨⟨(R u1 Z206 1),(R Z1388 u95 95),(R u45 Z2278 45),Z3642⟩,⟨Z460,(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨Z691,Z1959,(R Z2884 u55 55),Z3957⟩,⟨(R (R Z1074 u81 81) u86 86),Z2140,(R u63 Z3267 63),Z4115⟩⟩,⟨⟨Z282,(R u96 Z1439 96),(R u45 Z2336 45),Z3722⟩,⟨(R Z533 u15 15),Z1790,Z2678,Z3879⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2014,Z2965,Z4020⟩,⟨Z1161,(R Z2196 u59 59),Z3397,Z4149⟩⟩,⟨⟨(R u79 Z340 79),(R Z1494 u95 95),(R u63 Z2390 63),Z3762⟩,⟨Z569,(R u98 Z1837 98),Z2733,Z3909⟩,⟨Z937,Z2043,(R Z3068 u121 121),Z4044⟩,⟨(R u96 (R u84 Z1226 84) 96),Z2229,Z3525,(R u96 (R u84 Z1226 84) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1306 18),Z2255,Z3595⟩,⟨(R u1 Z417 1),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2511,Z3827⟩,⟨(R u45 Z628 45),(R u34 Z1916 34),Z2778,(R Z3939 u126 126)⟩,⟨Z1032,(R u45 Z2077 45),(R Z3198 u61 61),Z4093⟩⟩,⟨⟨(R u1 Z213 1),(R Z1393 u95 95),(R u45 Z2289 45),Z3670⟩,⟨Z492,Z1752,(R Z2641 u119 119),Z3860⟩,⟨Z704,(R Z1982 u55 55),Z2904,Z3983⟩,⟨(R u18 Z1087 18),(R u98 Z2152 98),Z3317,Z4120⟩⟩,⟨⟨Z304,Z1455,Z2343,Z3729⟩,⟨(R u79 Z544 79),(R Z1795 u97 97),(R u84 Z2682 84),Z3883⟩,⟨Z790,Z2020,(R u57 Z2971 57),Z4026⟩,⟨(R (R Z1180 u95 95) u119 119),Z2211,Z3432,Z4156⟩⟩,⟨⟨(R u79 Z344 79),(R Z1499 u95 95),Z2435,Z3774⟩,⟨Z579,(R u45 Z1854 45),Z2745,Z3916⟩,⟨(R u84 Z952 84),Z2051,(R Z3092 u59 59),(R Z4049 u126 126)⟩,⟨(R u57 Z1239 57),Z2233,Z3540,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z1251 57),Z2241,Z3572⟩,⟨Z362,Z1519,Z2459,Z3800⟩,⟨Z594,Z1868,(R Z2750 u119 119),Z3923⟩,⟨(R u84 (R u82 Z997 82) 84),Z2057,Z3117,Z4057⟩⟩,⟨⟨(R u65 Z130 65),Z1355,Z2261,Z3620⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3832⟩,⟨(R u79 Z647 79),(R u98 Z1937 98),Z2859,Z3947⟩,⟨Z1048,(R (R (R Z2116 u97 97) u109 109) u121 121),(R u63 Z3236 63),Z4105⟩⟩,⟨⟨(R u65 Z233 65),Z1410,(R (R u45 Z2302 45) u61 61),Z3686⟩,⟨Z515,Z1768,Z2647,Z3868⟩,⟨(R Z720 u80 80),Z1991,(R Z2911 u128 128),Z4005⟩,⟨Z1132,(R u98 Z2161 98),Z3331,Z4136⟩⟩,⟨⟨(R u79 Z328 79),Z1478,(R (R Z2376 u109 109) u126 126),Z3739⟩,⟨Z554,(R u34 Z1802 34),Z2707,Z3896⟩,⟨(R u18 (R u1 Z838 1) 18),Z2028,(R (R (R (R Z3016 u90 90) u114 114) u121 121) u126 126),(R Z4033 u126 126)⟩,⟨Z1198,(R Z2221 u111 111),Z3489,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1285 u81 81) u90 90) u121 121),Z2245,Z3578⟩,⟨Z378,(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R Z2482 u111 111) u128 128),Z3806⟩,⟨(R Z613 u80 80),Z1894,Z2756,Z3929⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2064,(R Z3122 u128 128),Z4063⟩⟩,⟨⟨(R u84 Z175 84),(R Z1367 u59 59),Z2268,Z3637⟩,⟨(R u65 Z449 65),(R u34 (R Z1729 u2 2) 34),Z2598,Z3839⟩,⟨Z671,(R u98 Z1948 98),(R Z2881 u55 55),Z3953⟩,⟨Z1069,(R u34 Z2131 34),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),Z4110⟩⟩,⟨⟨Z249,(R u96 Z1427 96),(R u45 Z2332 45),Z3718⟩,⟨Z522,Z1780,Z2664,Z3876⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R Z2009 u111 111) u119 119),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z4015 u126 126)⟩,⟨(R Z1154 u55 55),(R Z2191 u59 59),Z3339,Z4141⟩⟩,⟨⟨(R u79 Z334 79),Z1483,(R (R Z2380 u109 109) u126 126),Z3759⟩,⟨Z558,(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61),Z3904⟩,⟨Z934,Z2039,(R u127 Z3061 127),Z4039⟩,⟨(R u96 Z1216 96),Z2226,Z3517,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1297 18),Z2252,Z3591⟩,⟨(R Z403 u80 80),(R (R Z1574 u15 15) u32 32),(R (R Z2487 u80 80) u128 128),Z3817⟩,⟨Z618,(R u34 Z1906 34),Z2767,Z3935⟩,⟨Z1023,(R u57 (R u45 Z2070 45) 57),Z3194,Z4085⟩⟩,⟨⟨(R u1 Z207 1),(R Z1389 u95 95),(R u45 Z2280 45),Z3644⟩,⟨Z471,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨Z694,Z1962,Z2897,Z3959⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),(R u63 Z3269 63),Z4116⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u84 Z1440 84),(R u45 Z2337 45),Z3724⟩,⟨(R Z534 u15 15),Z1791,Z2679,Z3880⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2015,(R u57 Z2966 57),Z4022⟩,⟨(R Z1176 u95 95),Z2199,Z3399,(R Z4151 u126 126)⟩⟩,⟨⟨(R u79 Z341 79),(R Z1495 u95 95),(R u63 (R u45 Z2394 45) 63),Z3763⟩,⟨Z571,(R u98 Z1838 98),Z2734,Z3912⟩,⟨(R Z938 u20 20),Z2045,Z3071,Z4045⟩,⟨(R u96 Z1228 96),Z2230,Z3536,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1341,Z2256,Z3596⟩,⟨(R u1 Z420 1),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3828⟩,⟨(R u45 Z637 45),(R u34 Z1917 34),Z2779,Z3941⟩,⟨Z1037,(R u57 Z2080 57),(R Z3199 u61 61),Z4095⟩⟩,⟨⟨(R u65 Z221 65),Z1394,(R u45 Z2294 45),Z3680⟩,⟨Z498,Z1763,(R Z2642 u119 119),Z3861⟩,⟨Z705,(R Z1983 u55 55),(R (R Z2906 u119 119) u128 128),Z3985⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),Z3318,Z4122⟩⟩,⟨⟨Z306,(R Z1469 u61 61),Z2345,Z3733⟩,⟨(R u79 Z545 79),(R Z1796 u97 97),Z2690,Z3884⟩,⟨Z792,Z2021,(R u57 Z2972 57),Z4028⟩,⟨(R (R Z1181 u95 95) u119 119),Z2216,Z3439,(R Z4157 u126 126)⟩⟩,⟨⟨Z345,Z1500,Z2448,Z3784⟩,⟨Z585,Z1855,Z2746,(R Z3917 u126 126)⟩,⟨Z961,Z2052,(R Z3093 u59 59),Z4051⟩,⟨(R u57 Z1242 57),Z2235,Z3542,(R u57 Z1242 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
